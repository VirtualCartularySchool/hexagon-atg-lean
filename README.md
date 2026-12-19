# 六角形の回転と二地点のテンソル階数：Lean 4 による形式化

*Rotation on a Hexagon and Tensor Rank at Two Points: Lean 4 formalization*

Creator: MIKIYA NAKANO

次の研究記録に対応する Lean 4 の形式化である。研究記録は Zenodo の記録として公開する（DOI：<https://doi.org/10.5281/zenodo.25418849>）。このリポジトリのファイルの写しは、Zenodo のソフトウェアの記録として保存する（DOI：<https://doi.org/10.5281/zenodo.25419090>）。

- 「六角形の回転と二地点のテンソル階数：算術テンソル幾何の点別線形制限を実現するトイモデル」（日本語版と英語版、2026年12月19日）。

*Lean 4 formalization accompanying the research record "Rotation on a Hexagon and Tensor Rank at Two Points: A toy model for pointwise linear restrictions in arithmetic tensor geometry" (Japanese and English editions, 19 December 2026). The record is published on Zenodo (DOI: <https://doi.org/10.5281/zenodo.25418849>). A copy of the files of this repository is archived as a Zenodo software record (DOI: <https://doi.org/10.5281/zenodo.25419090>).*

これは、外部の学術査読を経ていない研究の記録である。abc予想の証明ではなく、その一部の形式化でもない。作成には生成 AI を実質的に用いた（下の「生成 AI の利用」）。個別のお問い合わせには対応しない。

*This is a research record that has not been externally peer reviewed. It is not a proof of the abc conjecture and does not formalize any part of one. Generative AI was used heavily in its preparation (see "Use of generative AI" below). Individual inquiries will not be answered.*

## 主な宣言

ファイルは `HexagonRank.lean` の一つで、名前空間は `HexagonRank` である。添字の型 `I` は `Fin 6`、`Mat` は `Matrix I I ℚ` である。

| 宣言 | 内容 | 論文 |
|---|---|---|
| `hexagon` | 成分の等式、T の階数 1、小行列式 8、零の二列、M の階数 4、固定した入力についての不可能性、の六項をまとめた定理 | §§1–4 |
| `entries_permuted`、`reverse_entries` | 回転の表 M の各成分は外積の表 T の一つの成分であり、逆も成り立つ（36 個の位置の置換） | §2.1 |
| `transport`、`transport_T` | 全行列空間の有理線形同型 P と、P(T) = M | §2.2 |
| `rank_T` | T の階数は 1 | §3 |
| `minor_det`、`rank_M` | 指定した 4×4 の小行列の行列式は 8。M の階数は 4 | §3 |
| `two_maps_rank_le`、`no_two_maps` | L X Rᵀ の階数は X の階数を超えない。M = L T Rᵀ となる一組 L、R は存在しない | §4.2 |
| `no_uniform_two_maps` | すべての X に共通の一組 L、R で P X = L X Rᵀ とすることはできない | §4.2 |

論文の §10 に、宣言と論文の対応表がある。宣言の名前は、その宣言の文が述べること以上のことを意味しない。

*The single file `HexagonRank.lean` (namespace `HexagonRank`) states and proves facts about rational 6 × 6 matrices: the permutation of the 36 positions and its inverse, the linear automorphism P with P(T) = M, rank T = 1, a 4 × 4 minor with determinant 8, rank M = 4, the fact that rank does not grow under L X Rᵀ, and the two non-existence statements. Section 10 of the paper maps the declarations to the paper.*

## 形式化していないこと

形式化したのは、論文の §§1–4 の、有理行列についての主張だけである。抽象テンソルとの同定、テンソル階数の解釈、行和と復元、体の拡大、長方形行列への適用、式 (7) と (8)、§6.1 の系は、論文の紙上の議論である。幾何的テンソル汎関数 H の定義・存在・二地点公式と、§§7–8（引用した原稿の論証をたどる部分）も、このリポジトリに対応する宣言はない。

*Only the statements about rational matrices in §§1–4 of the paper are formalized. The identification with abstract tensors, the interpretation of tensor rank, row sums and recovery, scalar extension, rectangular maps, equations (7) and (8) and the corollary of §6.1 are arguments on paper. The definition, existence and two-point formula of the functional H, and §§7–8, have no counterpart here.*

## 依存

Lean v4.35.0（lean-toolchain）、Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679。依存の版は lake-manifest.json で固定してある。

## 再現

```
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build --wfail HexagonRank
lake env lean -DwarningAsError=true Audit.lean > AXIOMS_INDEPENDENT.txt
diff -u AXIOMS.txt AXIOMS_INDEPENDENT.txt
lake env leanchecker --verbose HexagonRank
```

SHA256SUMS.txt は、このリポジトリの、SHA256SUMS.txt 自身を除くすべてのファイルを列挙する（検証用のワークフローを含む）。

Audit.lean は、名前のある 19 の宣言の型と、それぞれが依存する公理を表示する。続いてモジュール HexagonRank のすべての定数（自動生成の補助定数を含む）を走査し、`propext`、`Classical.choice`、`Quot.sound` 以外の公理への依存や、宣言された公理があれば失敗する。AXIOMS.txt はその出力である。定数は全部で 52（うち定理 42）で、どれも上の三つの公理のほかには依存しない（`residue` はどの公理にも依存しない）。

.github/workflows/independent-lean.yml は、GitHub Actions の上で、SHA-256 の照合、build（Mathlib は build 済みのキャッシュを取得し、このリポジトリのモジュールはソースから build する）、警告を失敗として扱う build、Audit.lean の出力と AXIOMS.txt の比較、カーネルによる再検査、証明の穴と危険な宣言の検索を行う。

2026 年 12 月 19 日に、Claude が上の手順をすべて実行し、どれも通った。そのときの環境では、依存する Mathlib のモジュールを、キャッシュを使わずソースから build した。

*On 19 December 2026 Claude ran all of the steps above and all passed, in an environment where the Mathlib modules used were built from source without the cache.*

## Lean の検査が保証すること

Lean のカーネルが保証するのは、Lean の定義から Lean の定理文が導かれることである。その定義と定理文が論文の数学を正しく表していることは、論文の §10 による読み合わせで確かめる。Lean の検査は、論文の紙上の議論、引用した原稿の論証、研究の経緯についての記述を保証しない。論文の文章と Lean の定理文が食い違う場合には、Lean の定理文が、検査された正確な主張である。

*The Lean kernel guarantees only that the Lean theorem statements follow from the Lean definitions. That these definitions and statements express the mathematics of the paper is checked by reading them against §10 of the paper. The Lean check does not cover the arguments on paper, the argument of the cited manuscript or the historical remarks. Where the prose of the paper and a Lean statement differ, the Lean statement is the claim that was checked.*

## 生成 AI の利用

Lean のソース（HexagonRank.lean）、Audit.lean、build の設定は、生成 AI（OpenAI 社の ChatGPT）が作成した。公開にあたり、ファイル名と名前空間を変更した。定義・定理・証明の本文は変えていない。この README と AXIOMS.txt は、生成 AI（Anthropic 社の Claude）が作成した。検証用のワークフローは、先行するリポジトリ zeno-scenario3-lean-public のもの（OpenAI 社の ChatGPT が作成）を、Claude がこのリポジトリに合わせて改めた。Claude は公開準備を補助し、上の「再現」の手順を実行した。生成 AI による点検は、外部の学術査読ではない。

*The Lean source (HexagonRank.lean), Audit.lean and the build configuration were written by generative AI (ChatGPT by OpenAI). For publication the file name and namespace were changed; the bodies of the definitions, theorems and proofs are unchanged. This README and AXIOMS.txt were written by generative AI (Claude by Anthropic). The verification workflow was adapted by Claude from the one in the earlier repository zeno-scenario3-lean-public, which ChatGPT wrote. Claude assisted with publication preparation and ran the steps listed above. Checks made with generative AI are not external peer review.*

## ライセンス

Apache License 2.0（LICENSE）。依存するライブラリは、それぞれのライセンスに従う。

*Apache License 2.0 (LICENSE). Dependencies are under their own licenses.*
