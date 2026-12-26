from pathlib import Path
import sys
q=int(sys.argv[1])
assert q in [1,2,3,4,5,6]

base=Path(__file__).resolve().parent
cuts=[]
tokens=[]
for line in (base/f'q{q}.tree').read_text().splitlines():
    op,*values=line.split()
    numbers=list(map(int,values))
    if op=='W':
        i,p,*ls=numbers
        assert i==len(cuts)
        x=sum(v<<(64*j) for j,v in enumerate(ls))
        bits=sum(1<<(2*j+p) for j in range(273) if x>>j&1)
        assert bits.bit_count()==x.bit_count() and bits&((1<<273)|1)==0
        cuts.append((bits<<11)+2*bits.bit_count()+p)
    else:
        assert len(numbers)==1
        tokens.append(numbers[0]+(32 if op=='L' else 0))
db=sum(x<<(557*j) for j,x in enumerate(cuts))
packed=sum(x<<(10*j) for j,x in enumerate(tokens))
pr=Path('lean/ClassicalSchur/Terminal710Prices.lean').read_text()
quota=pr[pr.index('theorem quota_le'):pr.index('\nend ClassicalSchur.Terminal710')].replace('quota_le','quota_le_q1').replace(' db ', ' db1 ').replace(' checked ', ' checked1 ')
mod=Path('lean/ClassicalSchur/TerminalNo710.lean').read_text()
stmt=mod[mod.index('theorem noCovered710'):mod.index('\n/-- The terminal set')].replace('noCovered710','noCoveredQ1').replace('Profile B','Profile1 B').replace('root_fits ha','root_fits1 ha').replace('refine closed','refine closed1').replace('quota_le i','quota_le_q1 i').replace('entry db i','entry db1 i')
root=Path('lean/ClassicalSchur/Terminal710Split.lean').read_text()
root=root[root.index('theorem root_fits'):root.index('\nend ClassicalSchur.Terminal710')]
root=root.replace('root_fits','root_fits1').replace('.card = 7)', '.card = 18)').replace('.card = 4)', '.card = 6)',1).replace('.card = 10)', '.card = 1)').replace('.card = 4)', '.card = 0)').replace('Fits root A','Fits root1 A')
root=root.replace('  rw [← ha]\n', '  have hz : H₀ = ∅ := Finset.card_eq_zero.mp h₄\n  simp only [hz, union_empty] at ha\n  have hb : L₁ ∪ (L₀ ∪ (H₁ ∪ ∅)) = A := by simpa using ha\n  rw [← hb]\n')
root=root.replace('(.cons h₃ ?_ ?_\n    (.cons h₄ ?_ (disjoint_empty_right _) .nil)))','(.cons h₃ ?_ (disjoint_empty_right _) .nil))')
header='''import ClassicalSchur.TerminalNo710

/-! Exclusion of the size 26 terminal profile with one high site and 19 odds. -/
namespace ClassicalSchur.TerminalK26OtherQ1
open Finset ClassicalSchur.Terminal710 ClassicalSchur.TerminalSaturation546
open ClassicalSchur.TerminalTokens546

def root1 : List Cell := [⟨1,271,18⟩,⟨2,272,6⟩,⟨275,545,1⟩]
def Profile1 (B : Finset ℕ) : Prop :=
  let A := B.erase 546
  (A.filter fun x => x < 273 ∧ x % 2 = 1).card = 18 ∧
  (A.filter fun x => x < 273 ∧ x % 2 = 0).card = 6 ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 1).card = 1 ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 0).card = 0
'''
closed='''theorem closed1 {A : Finset Nat}
    (hs : ∀ {pre suf : List Cell} {c : Cell}, Fits (pre ++ c :: suf) A → maySplit c = true →
      ∃ u ∈ children pre suf c, Fits u A)
    (hk : ∀ i : Nat, i < 1024 → ∀ L : List Cell, Fits L A → kill (entry db1 i) L = false)
    (hroot : Fits root1 A) : False := by
  have h : ∃ L ∈ [root1], Fits L A := ⟨root1, by simp, hroot⟩
  have h := shard_sound hs hk shard1 h
  obtain ⟨_, hmem, _⟩ := h
  exact List.not_mem_nil hmem
'''
output=header+f'\ndef db1 : Nat := 0x{db:x}\n'+f'theorem checked1 : checkRows db1 1024 = true := by\n  decide +kernel\n'+f'theorem shard1 : shard db1 {len(tokens)} 0x{packed:x} [root1] [] = true := by\n  decide +kernel\n'+quota+'\n'+root+'\n'+closed+'\n'+stmt+'\n#print axioms noCoveredQ1\n\nend ClassicalSchur.TerminalK26OtherQ1\n'
output = output.replace('Exclusion of the size 26 terminal profile with one high site and 19 odds.', f'Exclusion of the size 26 terminal profile with {q} high sites, {19-q} odd low sites, and {q} odd high sites.').replace('noCoveredQ1', f'noCoveredQ{q}').replace('Profile1', f'Profile{q}').replace('[L₁, L₀, H₁, H₀, mem_filter, mem_union, notMem_empty, or_false] at hx hy', '[L₁, L₀, H₁, mem_filter, mem_union, notMem_empty, or_false] at hx hy').replace('TerminalK26OtherQ1', f'TerminalK26OtherQ{q}').replace('⟨1,271,18⟩', f'⟨1,271,{19-q}⟩').replace('⟨275,545,1⟩', f'⟨275,545,{q}⟩').replace(').card = 18', f').card = {19-q}').replace(').card = 1 ∧', f').card = {q} ∧').replace(').card = 1)', f').card = {q})')
Path(f'lean/ClassicalSchur/TerminalK26OtherQ{q}.lean').write_text(output)
print(q,len(tokens),len(cuts))
