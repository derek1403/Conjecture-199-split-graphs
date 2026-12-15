# 分裂圖上的 Written on the Wall II 猜想 199

[PDF](../paper/w199split.pdf) · [LaTeX](../paper/w199split.tex) · [修改清單](CHANGES.md) · [計算事實 3](verify.py) · [執行結果](verify-output.txt)

主文的 c 是類別參數，k 是團的大小。對待證圖令 c=κ(G)。單點圖直接處理，κ=1,2 由附錄 A.3、A.4 的團大小上下界直接排除最小反例。對 3≤c≤11 逐一枚舉整數參數，對 c≥12 以同一組不等式解析消去。附錄 A 提供本證明所用的最小反例約化。

## 重現論文

在本目錄執行以下命令。論文原始檔位於 ../paper/w199split.tex。Python 程式只使用標準函式庫，不能用 -O。LaTeX 需執行兩次以解析交叉引用。

~~~sh
python verify.py
cd ../paper
pdflatex -halt-on-error w199split.tex
pdflatex -halt-on-error w199split.tex
~~~

## Lean 4 與 Mathlib

[編譯記錄](Lean/build-log.txt) · [主要定理的依賴檢查](Lean/Audit.lean) · [最終敘述](Lean/Final.lean)

| 階段 | 敘述清單 | 內容 |
|---|---|---|
| A | [10 條](Statements-A.md) | A、Finite。整數消去及有限檢查，包含 half 的推導。 |
| B | [37 條](Statements-B.md) | B、Counts。路徑森林、旋轉、軌道、兩區塊、cap、點的分類和式 (2)。 |
| C | [60 條](Statements-C.md) | Exchange、Distances、Ends。引理 full、計數和跨列距離，受保護端點與 2r 個不同外部端點。 |
| D | [13 條](Statements-D.md) | Initial、Main、Theorem。建構初始森林與極值選擇、組合出 Admissible、最小反例法、導出樹翻譯和帶引理參數的組合定理。 |
| E | [32 條](Statements-E.md) | Closure、Hall、Lower、Upper、Final。閉包、嚴格 Hall、五個範圍界、低連通度和無外部引理前提的主定理。 |

以上計入私有輔助引理。命名空間為 Split199。每份敘述清單包括相關定義和共同變數。實際模組以 Lean 目錄為準。

### 主定理的邊界

[wow199_split](Lean/Final.lean#L25) 的假設是正連通度 c、非空的團、圖連通、連通度為 c，以及導出樹階數上界 c+2。保留非空團是因為模型顯式指定分割，正連通度的連通分裂圖一定有非空團。單點圖的 c=0 情形只在論文處理。

舊版的組合引理現名 [wow199_split_of_inputs](Lean/Theorem.lean)。最終定理直接代入下列已證結果。

1. [sp_range](Lean/Upper.lean) 從 Minimal 推出全部五項界。先由 [lower_bounds](Lean/Lower.lean) 得到 2c+1≤k、c+2≤m≤k−1。接著對每個省略點套用森林計數證明 d(x)≤m−1，最後由 Before 推出 k≤4c−5。Before 沒有假定這個上界。
2. [strict_hall](Lean/Hall.lean) 對任一不可追蹤的類別成員成立。對包含 N(S) 的真子集 A 證 |S|<|A|。取 A=N(S) 即得所需結論。
3. [low_connectivity](Lean/Final.lean) 用 2c+1>4c−5 排除 c=1,2 的最小反例。

[Audit](Lean/Audit.lean) 同時印出主定理型別和公理依賴。函數參數要從型別核對。Lean 直接在原分裂圖加跨邊建構閉包，並用森林不等式證上界。附錄 A.2、A.3 用增補二分圖處理閉包，A.4 的團大小上界則依照 Upper.lean 證明。

### 模型對照

每張有限分裂圖由兩側自然數標號的有限集和一個跨邊布林函數表示。兩側標號由 Sum 分隔。團內相異頂點自動相鄰，點間無邊。Link 僅在不重複路徑的相鄰項上使用。Traceable 要求一個原頂點列表的排列，且每對相鄰項都滿足 Link。z 以 none 表示，不在原圖的 ground 中。

ConnectedOn 表示每個在每條邊上保持相同真值的命題標記，在全體剩餘頂點上均為常數。Connectivity 用刪除後不連通或至多剩一點的最小代價，與完全圖的慣例一致。InducedTree 由單點起始，每次加入在舊頂點集中恰有一個鄰點的頂點。此定義與有限導出樹等價，因為加入葉點保持樹，而每棵非平凡有限樹都可反覆刪葉至單點。Lean 使用此具體模型，沒有引入對任意 Mathlib SimpleGraph 的等價轉換。

### 編譯

測試環境是 Linux x86-64、Lean 4.33.1 和 Mathlib 提交 0df444a360eaa60ab8c11dca51a86af692955474。實測使用既有 Mathlib 與全新輸出目錄，逐檔呼叫 lean -o。沒有以預編譯的論文模組取代原始碼。若已有對應的 Lean 和 LEAN_PATH，直接進入 Lean 目錄執行 python3 check.py 即可。亦提供 Lake 設定供新環境取得相依套件。

~~~sh
cd Lean
lake update
lake exe cache get
lake env python3 check.py
~~~

check.py 依 A、B、C、D、E 順序編譯到臨時目錄，最後執行 Audit。亦可用 lake build 建置專案。首次安裝與下載套件需要網路。本次未另測從網路全新安裝相依套件。



