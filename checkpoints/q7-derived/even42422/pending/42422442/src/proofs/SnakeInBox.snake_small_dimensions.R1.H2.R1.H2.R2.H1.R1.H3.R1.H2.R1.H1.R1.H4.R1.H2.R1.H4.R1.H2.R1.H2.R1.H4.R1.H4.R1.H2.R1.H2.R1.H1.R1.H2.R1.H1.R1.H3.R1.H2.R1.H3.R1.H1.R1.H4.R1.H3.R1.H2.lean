import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 8781623064364780814404) (lf 57349)) (node (lf 7315234853) (lf 9298239956233342550032) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 918844280381472840) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 9002758780282980319240) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 110510650499207) (lf 138551552344094) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325255864341) (lf 116553870327838) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 140747891343368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 7969660050658608447502) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 139273) (lf 1008911880586788928) (lf 139273) (lf 139273)) (node (lf 417835) (lf 8855247898978539700270) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 1130494776941264932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 8707601875600417259542) (lf 3178761) (lf 3178761))) (node (node (lf 253969) (lf 7379472327789397770256) (lf 253969) (lf 253969)) (node (lf 1630403) (lf 8265096207105371308084) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1130533262130511942) (lf 7852630117) (lf 7852630117)) (node (lf 3293511) (lf 1153056755543883812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 89619861585936) (lf 9076770970644182138950) (lf 1335435)) (node (lf 1433647) (lf 900815587817930782) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1135019264605536332) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 891787498379329544) (lf 7449927727) (lf 7449927727))) (node (node (lf 3020038157) (lf 819750800632234030) (lf 3020038157) (lf 3020038157)) (node (lf 134702322458773) (lf 7527055302971760164908) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 1062934733606715404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913337) (lf 7969822180245194080270) (lf 7986913337) (lf 7986913337))) (node (node (lf 12013723795) (lf 112155958018115) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 900815588757667886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 140748495478820) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 972859988790345750) (lf 3391773) (lf 3391773))) (node (node (lf 3557138469) (lf 9297942718657935556624) (lf 3557138469) (lf 3557138469)) (node (lf 8412670172896167502018) (lf 9298023804341949300790) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 1062968269717995608) (lf 7986864231) (lf 7986864231)) (node (lf 3293523) (lf 1153040263003439142) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221568645) (lf 1135014318145765392) (lf 8781713147352444665944) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 1080962874132037662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412305) (lf 1080980466318360660) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657386792662171728) (lf 9076861008551869251592) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 918828891648401540) (lf 98966985883700) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104730989123407855638) (lf 8264961094718503436332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 137998239399950) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020088509751603462204) (lf 1153052356020912142) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 14295670933) (lf 1135023665269669972) (lf 14295670933) (lf 14295670933)) (node (lf 16980091061) (lf 1135002771931185198) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 1098969578946330662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375401) (lf 828752496758816804) (lf 3375401) (lf 3375401))) (node (node (lf 819750800901554310) (lf 9297978747454954586128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 126457193447558) (lf 8855392018564662329398) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175128777) (lf 5239505895649074839560) (lf 16175128777) (lf 16175128777)) (node (lf 3375457) (lf 8707755016679445807160) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764917767) (lf 5235040286) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 1008911876090232862) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 1153011673955860492) (lf 7852679221) (lf 7852679221))) (node (node (lf 95667176464522) (lf 1008906378532118582) (lf 95667176464522) (lf 95667176464522)) (node (lf 35737953558581) (lf 9298077842039919706156) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 1062934734143586324) (lf 680011) (lf 680011)) (node (lf 141304224555201) (lf 7969885233938512265236) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12416360585) (lf 783705503086919696) (lf 12416360585) (lf 12416360585)) (node (lf 105565935550638) (lf 9298023803242437673012) (lf 105565935550638) (lf 105565935550638)) (node (lf 1925349) (lf 891820488761327684) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 9076689887159191650340) (lf 3359035) (lf 3359035))) (node (node (lf 1400875) (lf 918813494592765968) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 8855355995265201438784) (lf 13490512009) (lf 13490512009)) (node (lf 59930564993069) (lf 675614716265152520) (lf 59930564993069) (lf 59930564993069)) (node (lf 3162479) (lf 9076870042139403075640) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286739) (lf 3441021) (lf 9076870048736472842308) (lf 286739)) (node (lf 130303739125925) (lf 864785690750451742) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 1080973869248528456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 7305739390291907379208) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13490004101) (lf 819749701120606252) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 138546787237918) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 1130484879725854732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896983) (lf 6789140487533087719438) (lf 7986896983) (lf 7986896983))) (node (node (lf 79724190736521) (lf 1080969471201927232) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548459) (lf 819750795464851502) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1130511269615927332) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 7305658333195195957270) (lf 3195149) (lf 3195149))) (node (node (lf 6510092319) (lf 774698306516647952) (lf 6510092319) (lf 6510092319)) (node (lf 46734412161093) (lf 1080962874132316212) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1130537660177088582) (lf 6778560549) (lf 6778560549)) (node (lf 3391821) (lf 9076626837863919976486) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 783715955024183312) (lf 9076897071433748742214) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 95663283355678) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465414) (lf 1080976068271849548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192058031) (lf 9002902895471056437256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000834017446539126980612) (lf 918841538044854318) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 8855220876281263800364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 698140415144149006) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716105818168) (lf 7969885230639977381902) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1220629) (lf 10939449422) (lf 1220629) (lf 1220629)) (node (lf 532541) (lf 7822338317239982850094) (lf 532541) (lf 532541)) (node (lf 6510338127) (lf 882796796832153638) (lf 6510338127) (lf 6510338127)) (node (lf 3522845) (lf 9076897045045469675542) (lf 3522845) (lf 3522845))) (node (node (lf 810742502000967812) (lf 810727102998806544) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 8855337975369133785142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 1130534364192292972) (lf 7986798631) (lf 7986798631)) (node (lf 3490133) (lf 9076897053841562697766) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 107214061027358) (lf 1153052360986968152) (lf 11074183301)) (node (lf 532527) (lf 918834384642424862) (lf 532527) (lf 532527)) (node (lf 44535388905489) (lf 1080987063388209238) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248952557) (lf 6051171644292049518604) (lf 17248952557) (lf 17248952557))) (node (node (lf 43433863553039) (lf 98966985949236) (lf 43433863553039) (lf 43433863553039)) (node (lf 101717107957911) (lf 864785692227010604) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 1071941932995690510) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131228) (lf 675621313334919188) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10256632915856606773254) (lf 131948912230467) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592311) (lf 7527091336166825705524) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 140748629696550) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309873) (lf 9002839860469435924516) (lf 3309873) (lf 3309873))) (node (node (lf 8486322024707295297670) (lf 7822284257551779889168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9298167919530025418806) (lf 40136939708425) (lf 40136939708425)) (node (lf 131956832239816) (lf 8707493781512778776584) (lf 131956832239816) (lf 131956832239816)) (node (lf 3514795) (lf 972878680488017976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 116561319460894) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 109956397858846) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1130511267736879112) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 891789697402585100) (lf 7852433461) (lf 7852433461))) (node (node (lf 1140973581) (lf 900825483422752832) (lf 1140973581) (lf 1140973581)) (node (lf 4362543159) (lf 1080958476085739564) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 140754333892628) (lf 1810635) (lf 1810635)) (node (lf 141304157438144) (lf 1098959680724140052) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 101165137297544) (lf 900799095143383056) (lf 101165137297544) (lf 101165137297544)) (node (lf 141300197728441) (lf 8265042163909842763828) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 1130522266879852612) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1098968476817162276) (lf 3350935) (lf 3350935))) (node (node (lf 11745468587) (lf 79170609201168) (lf 11745468587) (lf 11745468587)) (node (lf 14564270217) (lf 1008911876090347584) (lf 14564270217) (lf 14564270217)) (node (lf 68726792429613) (lf 738665111048454152) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309935) (lf 7969885260326791331908) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1062958370958999622) (lf 1204357)) (node (lf 130303739076749) (lf 954857684640038942) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 9298113886230101524552) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 7305793433487435923464) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2885787659) (lf 918841537910636588) (lf 2885787659) (lf 2885787659)) (node (lf 99517816152213) (lf 1135023662652096542) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 1130494775330652172) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798679) (lf 7969732108252646506510) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731948680) (lf 918844288233209928) (lf 9731948680) (lf 9731948680)) (node (lf 1564843) (lf 864786791201767470) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 1130522264732368932) (lf 761941) (lf 761941)) (node (lf 3260687) (lf 828744800177422358) (lf 3260687) (lf 3260687))) (node (node (lf 1297089473536049168) (lf 7084333429808762830864) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 97926090784102505085681668) (lf 9298239976024551850036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876133) (lf 138003205521488) (lf 1876133) (lf 1876133)) (node (lf 3359055) (lf 9076680881059448520742) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483101701) (lf 918841536031588368) (lf 1071975465952673872) (lf 2483101701)) (node (lf 131404458746023) (lf 819754091852234782) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523156041) (lf 116554004594766) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436268718) (lf 1062924286098538504) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 95117487743109) (lf 95663283527726) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772796951) (lf 810742496161595436) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 1130494775464869902) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 1071934784022380558) (lf 2072827) (lf 2072827))) (node (node (lf 5704425477) (lf 123158389325902) (lf 5704425477) (lf 5704425477)) (node (lf 8389107765) (lf 95663283617838) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 91269867634726) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 747687703466000420) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113556504708) (lf 8855247882485865283600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 8265060179407863906358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892551) (lf 1130538762238869612) (lf 1892551) (lf 1892551)) (node (lf 3424599) (lf 882806687403638840) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 100060054863902) (lf 9076897092324469669996) (lf 1105927)) (node (lf 532525) (lf 1008906378532012062) (lf 532525) (lf 532525)) (node (lf 62128917192777) (lf 698134917183275016) (lf 62128917192777) (lf 62128917192777)) (node (lf 13651122103080490516530) (lf 6051207673089068548108) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 43433863667727) (lf 1135006073083625524) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968320663) (lf 900814489246040108) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 140754333843470) (lf 123709622493385) (lf 123709622493385)) (node (lf 9335178535360133824700) (lf 738671708118220820) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159251) (lf 1080987068958376032) (lf 12282159251) (lf 12282159251)) (node (lf 4228309023) (lf 8855256909476329340980) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1130512370469748792) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 882795692287361060) (lf 3391797) (lf 3391797))) (node (node (lf 466983) (lf 9298023783451228373008) (lf 466983) (lf 466983)) (node (lf 48933703852101) (lf 900825484362317888) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 7305550239107557474312) (lf 7449976939) (lf 7449976939)) (node (lf 3228003) (lf 1107986671322398776) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355835527) (lf 123156241842206) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 1080973869248479262) (lf 16308920467) (lf 16308920467)) (node (lf 64327135158341) (lf 137997836746760) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706483601589) (lf 1062926485121794060) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 139279) (lf 105564055650368) (lf 139279) (lf 139279)) (node (lf 532537) (lf 1080958476085805100) (lf 532537) (lf 532537)) (node (lf 1827019) (lf 828747553654112278) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 9076861015148939018260) (lf 3227907) (lf 3227907))) (node (node (lf 118759605043336) (lf 79170608807952) (lf 118759605043336) (lf 118759605043336)) (node (lf 140750441922748) (lf 918833285802065972) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1130534361507938372) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 8781623046772594769956) (lf 3227973) (lf 3227973))) (node (node (lf 15772016811) (lf 8265096187314162008080) (lf 15772016811) (lf 15772016811)) (node (lf 99740291179273090748661770) (lf 8265096213702441074752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016382146554406048989228) (lf 9076536749378697986056) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506547) (lf 1153030369411907652) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 140750776565830) (lf 1204359)) (node (lf 1062944631225090188) (lf 1135001672419213342) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 8855446071655795523656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 8781532959386884407304) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 1008900885470511148) (lf 11476787339) (lf 11476787339)) (node (lf 134702859493557) (lf 1080987063388209182) (lf 134702859493557) (lf 134702859493557)) (node (lf 8117540287063797563540) (lf 891797947766325260) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259766) (lf 9076536752677232869390) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5570224147) (lf 1008916280780783688) (lf 5570224147) (lf 5570224147)) (node (lf 1466523) (lf 8855301942174068244526) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1130534359360454692) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 891795194960723990) (lf 3162391) (lf 3162391))) (node (node (lf 1368227) (lf 7822203192758487072784) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 7822284278442500816950) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 138004682096720) (lf 16443547845) (lf 16443547845)) (node (lf 3178833) (lf 972868784883367974) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 1008913528579162128) (lf 1108016358136594512) (lf 4630814725)) (node (lf 1071961176664260774) (lf 98961281417246) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412361) (lf 131948912230478) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946257) (lf 140746615816200) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918813498284261508) (lf 1135002774548742190) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 30239992635415) (lf 9297969755648862617644) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 1130511268139532302) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711436585663037532) (lf 9002983963562884136974) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14295408787) (lf 138551552344142) (lf 14295408787) (lf 14295408787)) (node (lf 12953559221) (lf 8265096203806836424750) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 1062940781927301158) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 9076545771971115532324) (lf 3326245) (lf 3326245))) (node (node (lf 6912663591) (lf 819734302253563920) (lf 6912663591) (lf 6912663591)) (node (lf 126457260597442) (lf 1008906378532208694) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040911015) (lf 1130538762373087342) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 9076680890955053170744) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543626759) (lf 107215269134366) (lf 1153056760912593012) (lf 1543626759)) (node (lf 532497) (lf 918839882200645662) (lf 532497) (lf 532497)) (node (lf 101553901283135817486237712) (lf 698140414741495816) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9224480056519836713138) (lf 738667310071709708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96216999387275) (lf 954863187500105782) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076626847213796245654) (lf 7822338316140471222316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866671304) (lf 1130511268542185492) (lf 123159866671304) (lf 123159866671304)) (node (lf 210014103650366) (lf 7305739396888977145876) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14563860629) (lf 1135030264486920288) (lf 14563860629) (lf 14563860629)) (node (lf 516127) (lf 7822284277342989189172) (lf 516127) (lf 516127)) (node (lf 876647) (lf 1130533261190987832) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 7969885242734605287460) (lf 3359031) (lf 3359031))) (node (node (lf 303113) (lf 8855337954478412857360) (lf 303113) (lf 303113)) (node (lf 13490512069) (lf 918839882334961728) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 7305577260705321746440) (lf 16040943819) (lf 16040943819)) (node (lf 3195245) (lf 8781713129760258621496) (lf 3195245) (lf 3195245)))) (node (node (node (lf 7305658333200028598407) (lf 131948912074782) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 29140480991253) (lf 112155958018078) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 1130533257969762312) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 8707836057283482812428) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44531361882121) (lf 954870336271843392) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526453) (lf 9298239971626505338924) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1071941933532561430) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 7231862349700968775702) (lf 3449251) (lf 3449251))) (node (node (lf 4093812749) (lf 6420241635954756255760) (lf 4093812749) (lf 4093812749)) (node (lf 581699) (lf 1008905279020580916) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 138001997496390) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 9076861023945032040484) (lf 3162439) (lf 3162439))) (node (node (lf 3020251149) (lf 1080943082923016208) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 1080969471202082880) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 7305658325498614562824) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424633) (lf 1098986069003206724) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 9002983993249698086980) (lf 90117)) (node (lf 4094009357) (lf 783720896249823262) (lf 4094009357) (lf 4094009357)) (node (lf 100344827939109294114947140) (lf 8855355999663247949896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091565) (lf 9076545756577952743432) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13490004103) (lf 783720904101576748) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 5772001310) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 140754333794312) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041811574325428) (lf 6051207674188580175886) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5435957257) (lf 1008911876090257472) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371881738282) (lf 7084369475098456277038) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1810525) (lf 828752501791981604) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 8781388851895389683734) (lf 3211529) (lf 3211529))) (node (node (lf 532511) (lf 7527046280379342618640) (lf 532511) (lf 532511)) (node (lf 1663171) (lf 8855392017465150701620) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1071965573368102982) (lf 7315693637) (lf 7315693637)) (node (lf 3342663) (lf 7231952430489609371686) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 107212047630352) (lf 1153040265150922822) (lf 1597579)) (node (lf 3154436111) (lf 918829986595848222) (lf 3154436111) (lf 3154436111)) (node (lf 61028331806735) (lf 954875276960628812) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449731119) (lf 7969885227341442498568) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167521805) (lf 864786796906020910) (lf 5167521805) (lf 5167521805)) (node (lf 6936804533563976614036) (lf 783720898397323308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587207) (lf 1071941932861472780) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986683961) (lf 9002839848374808018958) (lf 7986683961) (lf 7986683961))) (node (node (lf 14161207443) (lf 1080976073842098252) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 8265042160611307880494) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 140754334023716) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 1107967979624726550) (lf 3440925) (lf 3440925))) (node (node (lf 88255274414894044026257412) (lf 7084360451406527102992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 900819986267308086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 1130533263338471512) (lf 7449927751) (lf 7449927751)) (node (lf 3375445) (lf 9076861025044543668262) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 94568939094046) (lf 9003074076237361938520) (lf 10000375941)) (node (lf 385069) (lf 1135006070465789982) (lf 385069) (lf 385069)) (node (lf 62127843434513) (lf 8855446078252865290324) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194349) (lf 1153051256106614792) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 107214463942708) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 7379562415175108132908) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401685) (lf 972862741193359374) (lf 5973401685) (lf 5973401685)) (node (lf 141304224719085) (lf 9076897040647423164430) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 954862087049461892) (lf 1135023667417153620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 8855446057362144362542) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490649) (lf 1130537658029604902) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457325) (lf 7969822192339821985828) (lf 3457325) (lf 3457325))) (node (node (lf 1035927981531652258) (lf 7379562399781945344016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646665) (lf 1008906378532274230) (lf 1646665) (lf 1646665)) (node (lf 16175112393) (lf 6051162634893771505672) (lf 16175112393) (lf 16175112393)) (node (lf 3408225) (lf 9002902921859335503928) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 13086867486) (lf 4765048839) (lf 4765048839)) (node (lf 7717953587) (lf 1080969471201902622) (lf 7717953587) (lf 7717953587)) (node (lf 5839167571) (lf 828747552714588168) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 828739302619283468) (lf 8389566549) (lf 8389566549))) (node (node (lf 95667176464518) (lf 1008913531129298998) (lf 95667176464518) (lf 95667176464518)) (node (lf 3825655861) (lf 954857684640317484) (lf 3825655861) (lf 3825655861)) (node (lf 1558297154291384394) (lf 1130533258775068692) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141303419248833) (lf 8707754996888236507156) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14563844233) (lf 810727101253795856) (lf 14563844233) (lf 14563844233)) (node (lf 1581121) (lf 7527172400960118521908) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1130512371275055172) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 972867685371740196) (lf 3391803) (lf 3391803))) (node (node (lf 3154485291) (lf 8855355968876922372112) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 9298077853035035983936) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930637) (lf 6789140484234552836104) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211631) (lf 9076897063737167347768) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 1153055658179723332) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 900814488306286622) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 954873077937373256) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 828737103596027912) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13490069641) (lf 864785697394393132) (lf 13490069641) (lf 13490069641)) (node (lf 93091568025198314593222676) (lf 116554004594718) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 738675560435449868) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896951) (lf 7231862345302922264590) (lf 7986896951) (lf 7986896951))) (node (node (lf 79724123619464) (lf 1080971125838446656) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548443) (lf 8264961095818015064110) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 891802896575283236) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 9076545764274534137878) (lf 3244301) (lf 3244301))) (node (node (lf 532497) (lf 8264916043329066860560) (lf 532497) (lf 532497)) (node (lf 55531042086981) (lf 1135006070466068532) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941733) (lf 1107994370387132486) (lf 1941733) (lf 1941733)) (node (lf 3440973) (lf 1153022670817132582) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1089541) (lf 810737552788455440) (lf 1153055658313941062) (lf 1089541)) (node (lf 61026049777679) (lf 1008901980485435422) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 8855446073854818779212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436268774) (lf 9076689871766028861448) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 95117487743115) (lf 95668451000366) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857884217955877012) (lf 7084360466799689891884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1130485979371716622) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862694456) (lf 8707754993589701623822) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3556941843) (lf 5772001347) (lf 3556941843) (lf 3556941843)) (node (lf 8389140541) (lf 8265060175009817395246) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 1130511269750145062) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 1153056754604359702) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682631049378) (lf 7822230214356251344912) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 9298059833138968330294) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1099008061853302892) (lf 6912794663) (lf 6912794663)) (node (lf 3539285) (lf 1153055656166457382) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 98966985670686) (lf 9076897081329353392216) (lf 13221666949)) (node (lf 385041) (lf 100060793061406) (lf 385041) (lf 385041)) (node (lf 62128917192781) (lf 1135030259721961558) (lf 62128917192781) (lf 62128917192781)) (node (lf 140753663541484) (lf 7305550241306580729868) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 25840603750411) (lf 1008905283517022260) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015777091751) (lf 8265006130714777223212) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 1130534357884059662) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131196) (lf 9002686729286012026900) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10256777031044682629126) (lf 138546787303491) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592287) (lf 819754093462863924) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 140754334040102) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326257) (lf 9076626836764408348708) (lf 3326257) (lf 3326257))) (node (node (lf 319525) (lf 864770299064221712) (lf 319525) (lf 319525)) (node (lf 48933703852103) (lf 7527172407557188288576) (lf 48933703852103) (lf 48933703852103)) (node (lf 15436906696) (lf 6051171642093026263048) (lf 15436906696) (lf 15436906696)) (node (lf 3539297) (lf 1062950674377605176) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 10939449374) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 954873077803057182) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 891797947497889800) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 7969885229540465754124) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 900827140743299136) (lf 44531361898509) (lf 44531361898509)) (node (lf 466999) (lf 1135001672419491884) (lf 466999) (lf 466999)) (node (lf 2056413) (lf 738675561106538518) (lf 2056413) (lf 2056413)) (node (lf 141303352131776) (lf 1107966880113098772) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118757323341960) (lf 918813493921300496) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115624304824) (lf 8855337974269622157364) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1062957274601717828) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 1107975676206120996) (lf 3547567) (lf 3547567))) (node (node (lf 11611234443) (lf 1080943082922950672) (lf 11611234443) (lf 11611234443)) (node (lf 972888033719779464) (lf 1080969471202017344) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 59930162339885) (lf 7969732104954111623176) (lf 59930162339885) (lf 59930162339885)) (node (lf 3408241) (lf 8707755023276515573828) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1071965570347958342) (lf 1335429)) (node (lf 130304812884109) (lf 94563771711518) (lf 130304812884109) (lf 130304812884109)) (node (lf 990904631520952460) (lf 1008916274136924232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 882780299124572168) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5033271307) (lf 94568939372588) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573477) (lf 123151745466398) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 828747552983023628) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 8707601871202370748430) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731932296) (lf 109962102227016) (lf 9731932296) (lf 9731932296)) (node (lf 1564827) (lf 7822284274044454305838) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 1062939682415673380) (lf 8389369933) (lf 8389369933)) (node (lf 3326223) (lf 7305793441184017317910) (lf 3326223) (lf 3326223))) (node (node (lf 303139) (lf 7379481334988652527632) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 7379562420672666271798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 129752774836304) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 891803991053746214) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630585349) (lf 107212048023568) (lf 1098997064119550032) (lf 4630585349)) (node (lf 131403384938639) (lf 864790088797028382) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 1008922871206674510) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436235950) (lf 1071931485487497224) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112709673787525) (lf 1008901984982138926) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 7822230229749414133804) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 828747553117241358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056435) (lf 1098956382189256718) (lf 2056435) (lf 2056435))) (node (node (lf 5704687637) (lf 131954482479182) (lf 5704687637) (lf 5704687637)) (node (lf 499757) (lf 1008901980485697582) (lf 499757) (lf 499757)) (node (lf 6376054815) (lf 137999850012710) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 7969741127546529169444) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 9297969740255699828752) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8855355989767643299894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892519) (lf 140754334613612) (lf 1892519) (lf 1892519)) (node (lf 3490135) (lf 7969876246530466807864) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1543577607) (lf 107214597963806) (lf 1153056760375722092) (lf 1543577607)) (node (lf 368657) (lf 1080963973643681822) (lf 368657) (lf 368657)) (node (lf 62127843385361) (lf 698136016694919176) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 675616915288408076) (lf 16577896691) (lf 16577896691))) (node (node (lf 81604190059559036492267526) (lf 1135014320561684532) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7010591510958326464662) (lf 8265042159511796252716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 738675560972320788) (lf 15101272277) (lf 15101272277)) (node (lf 210014640652382) (lf 7969732111551181389844) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12282159239) (lf 1135030259721961507) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 7379562419573154644020) (lf 516151) (lf 516151)) (node (lf 876645) (lf 101165472284728) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 7969876235535350530084) (lf 3424565) (lf 3424565))) (node (node (lf 319497) (lf 900799095546380304) (lf 319497) (lf 319497)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 639585919246123016) (lf 7315742763) (lf 7315742763)) (node (lf 3309923) (lf 140749837041720) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 123151745310750) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 1135017065582231582) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 972862740790706184) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 1098955282677628940) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5435957263) (lf 105558351306816) (lf 5435957263) (lf 5435957263)) (node (lf 106115288719541) (lf 1135001672419557420) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 891797948437413910) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 9076870022348193775636) (lf 3293443) (lf 3293443))) (node (node (lf 1269907) (lf 1008885487810887696) (lf 1269907) (lf 1269907)) (node (lf 140750441922744) (lf 8265060178308352278580) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 1130538759554515012) (lf 1925315) (lf 1925315)) (node (lf 3260741) (lf 9002983975657512042532) (lf 3260741) (lf 3260741))) (node (node (lf 8633859947400709554314) (lf 8855391997673941401616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 8855392024062220468288) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 1153011673687425032) (lf 139104396091627) (lf 139104396091627)) (node (lf 3252619) (lf 972885277557784644) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 8707836089169320017990) (lf 1335431)) (node (lf 1062952877763674252) (lf 810743593928343582) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 9298167929425630068808) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210991) (lf 9002893888271801679880) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 1008913530458210348) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 1135030259721961502) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 85221547048972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577872054) (lf 747675608838094862) (lf 16577872054) (lf 16577872054))) (node (node (lf 10134659219) (lf 1135017065582231619) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 9298023799943902789678) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1130537657895387172) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543))) (node (node (lf 1400995) (lf 783705505771405328) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 864791189785149494) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 138005084799056) (lf 16443547813) (lf 16443547813)) (node (lf 3211601) (lf 1071947978161913894) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 1080943082922598416) (lf 1108019656671526992) (lf 9463472261)) (node (lf 1071952929991475342) (lf 954862082686615582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434569) (lf 1080987063388209230) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211053) (lf 8707836055084459556872) (lf 7584211053) (lf 7584211053))) (node (node (lf 7527046280383705464964) (lf 819754099167117364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 7084369473998944649260) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 891797947900542990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436585663037500) (lf 9076770939857856561166) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 117110136283283) (lf 116554004594755) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559213) (lf 8855392014166615818286) (lf 12953559213) (lf 12953559213)) (node (lf 1835231) (lf 1130533259983028262) (lf 1835231) (lf 1835231)) (node (lf 3260711) (lf 1153012775078117412) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952352403462) (lf 819734302790434832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 109964519030918) (lf 1080963973643878454) (lf 109964519030918) (lf 109964519030918)) (node (lf 16577781959) (lf 140754334629998) (lf 16577781959) (lf 16577781959)) (node (lf 3440987) (lf 1153029269094957112) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617368583) (lf 109955995164702) (lf 2617368583) (lf 2617368583)) (node (lf 925761) (lf 105558351282206) (lf 925761) (lf 925761)) (node (lf 101553901350691461298487312) (lf 738675560167014408) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007157) (lf 7969732107153134878732) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387271) (lf 100066497577014) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653869361651826838) (lf 918828887755554860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 891797948303196180) (lf 778333) (lf 778333)) (node (lf 1720439936224313406) (lf 828743700665794580) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12416376969) (lf 1135039058432458864) (lf 12416376969) (lf 12416376969)) (node (lf 12953575607) (lf 864790090273521716) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 1071957876786708536) (lf 843811) (lf 843811)) (node (lf 3408183) (lf 8707755005684329529380) (lf 3408183) (lf 3408183))) (node (node (lf 3825508361) (lf 9298059812248247402512) (lf 3825508361) (lf 3825508361)) (node (lf 110514274869385) (lf 7822338327135587500096) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 8707529810309797806088) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244397) (lf 9003074058645175894072) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1122313) (lf 138546786885662) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 1008918473160097822) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 1071941932593037320) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513980628) (lf 9076770938758344933388) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 139277) (lf 105564055715904) (lf 139277) (lf 139277)) (node (lf 105565532897460) (lf 7084360467899201519662) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 1107970730551590934) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 7305649325995941199894) (lf 3482023) (lf 3482023))) (node (node (lf 1279072875734794252) (lf 6641602564839673528336) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 614467) (lf 1080962874132250676) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 972886381565771846) (lf 1597603) (lf 1597603)) (node (lf 3211591) (lf 9076870031144286797860) (lf 3211591) (lf 3211591))) (node (node (lf 7315234859) (lf 1134986279256768528) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162629) (lf 1135012667535835200) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 747672310303211528) (lf 139104396091621) (lf 139104396091621)) (node (lf 3449251) (lf 1107993268392165444) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 9076770969544670511172) (lf 155653)) (node (lf 7315234829) (lf 810742494416699422) (lf 7315234829) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 109956934778952) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 1153012773199069192) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731907717) (lf 878297596391964716) (lf 9731907717) (lf 9731907717)) (node (lf 93089501971846011145191444) (lf 123151745400862) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 698136016963354636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 675618014800035854) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 1008913531800387648) (lf 5435957257) (lf 5435957257)) (node (lf 1564861) (lf 7379517380278345973806) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130504672546062372) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 9002749780780306956310) (lf 3227913) (lf 3227913))) (node (node (lf 794655) (lf 774698305979777040) (lf 794655) (lf 794655)) (node (lf 1728707) (lf 9298113875234985246772) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1130534361642156102) (lf 7315693605) (lf 7315693605)) (node (lf 3244363) (lf 7305739406784581795878) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335443) (lf 774708755769425936) (lf 9003074066341757288518) (lf 1335443)) (node (lf 7449468967) (lf 95662746484766) (lf 7449468967) (lf 7449468967)) (node (lf 61028197556295) (lf 8855392030659290234956) (lf 61028197556295) (lf 61028197556295)) (node (lf 110620845065368920025317422) (lf 8707754990291166740488) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217707533) (lf 900815593925050414) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 783720898934194220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 1098963530625744908) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852466233) (lf 9076626824669780443150) (lf 7852466233) (lf 7852466233))) (node (node (lf 14161436819) (lf 1135019267223158860) (lf 14161436819) (lf 14161436819)) (node (lf 4362575925) (lf 8855337970971087274030) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 828753601303609382) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 9076770944255903072278) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499013) (lf 7379508356586416799760) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 900819986804178998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 140754334449752) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 9076870032243798425638) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 95668450738206) (lf 9076861052532334362712) (lf 11074117765)) (node (lf 3154485265) (lf 864791188308672542) (lf 3154485265) (lf 3154485265)) (node (lf 53331750395977) (lf 9298167936022699835476) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 9076870015751124008968) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 25840603766799) (lf 954862087988478004) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 7527136367765052981292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288983) (lf 1130522263255973902) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719069) (lf 1153056754067488782) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237015) (lf 123151745466435) (lf 1237015) (lf 1237015)) (node (lf 1135012671898681516) (lf 9298167915131978907694) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 141302345474265) (lf 1107976778201088038) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457327) (lf 8707691955289546227748) (lf 3457327) (lf 3457327))) (node (node (lf 1035923583015338118) (lf 7527136352371890192400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 1080963973643943990) (lf 44535120453701) (lf 44535120453701)) (node (lf 131956832239816) (lf 6124949611188743929864) (lf 131956832239816) (lf 131956832239816)) (node (lf 3440993) (lf 9076689898154307928120) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597689991) (lf 116559171977246) (lf 9597689991) (lf 9597689991)) (node (lf 7717969971) (lf 1135012667535654942) (lf 7717969971) (lf 7717969971)) (node (lf 7718215763) (lf 1130504670667014152) (lf 7718215763) (lf 7718215763)) (node (lf 8389566517) (lf 8781478918390379118604) (lf 8389566517) (lf 8389566517))) (node (node (lf 95667109314694) (lf 1080963977066709046) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655861) (lf 94563771990060) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 1071941933398343700) (lf 1827037) (lf 1827037)) (node (lf 141304157569248) (lf 972858889278717972) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14564139157) (lf 819734300642754576) (lf 14564139157) (lf 14564139157)) (node (lf 532537) (lf 900818886755680308) (lf 532537) (lf 532537)) (node (lf 1876163) (lf 107762542051396) (lf 1876163) (lf 1876163)) (node (lf 3506491) (lf 1062939679261327396) (lf 3506491) (lf 3506491))) (node (node (lf 3020251147) (lf 9298077826646756917264) (lf 3020251147) (lf 3020251147)) (node (lf 119310502109321) (lf 954868679756595264) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 7231862342004387381256) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244399) (lf 1153056756886061112) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1153056757691367492) (lf 1106053)) (node (lf 103915460010125) (lf 918828887084204062) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 8265096218100487585864) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 8707691939896383438856) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 900799099506311300) (lf 918828887084204067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716973740197) (lf 1008922871206674462) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 1130493675819008012) (lf 134704738771141) (lf 134704738771141)) (node (lf 974935) (lf 7305649321597894688782) (lf 974935) (lf 974935))) (node (node (lf 79724123619464) (lf 1135012670153392192) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056381) (lf 8855256906177794457646) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1130512369127571492) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 7231952421693516349462) (lf 3162383) (lf 3162383))) (node (node (lf 794641) (lf 9297933711458680799248) (lf 794641) (lf 794641)) (node (lf 46734412128261) (lf 8855446060660679245876) (lf 46734412128261) (lf 46734412128261)) (node (lf 2007269) (lf 1130538759688732742) (lf 2007269) (lf 2007269)) (node (lf 3457357) (lf 882796791798988838) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 864780748316999696) (lf 1153056757825585222) (lf 872488965)) (node (lf 91277957943849737030778894) (lf 1080959575597105182) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 9298167931624653324364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 1153030365385375752) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112709673787531) (lf 107214061289518) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424645268) (lf 7379508371979579588652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 738675560569667598) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716105588792) (lf 9002902898769591320590) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 5704425491) (lf 13086933070) (lf 5704425491) (lf 5704425491)) (node (lf 4094074925) (lf 8855355985369596788782) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 891803996086911014) (lf 6510338079) (lf 6510338079)) (node (lf 3408159) (lf 6789149506826970382372) (lf 3408159) (lf 3408159))) (node (node (lf 1026915284114751620) (lf 810727103535677456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47834058006599) (lf 7822338321638029361206) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958119) (lf 1130537662727225452) (lf 1958119) (lf 1958119)) (node (lf 3359063) (lf 1153056755678101542) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 98960543219742) (lf 1153056759033544792) (lf 13221798021)) (node (lf 925743) (lf 954863182198259742) (lf 925743) (lf 925743)) (node (lf 53331750395921) (lf 1135039055815114838) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 639588118269378572) (lf 1990771) (lf 1990771))) (node (node (lf 43432789794827) (lf 1008913530995081268) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717107859607) (lf 7527172396562072010796) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 1098963530759962638) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345000124) (lf 7231862348601457147924) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10256777044238822162438) (lf 1080987063388209187) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 532543) (lf 7822239241346715402292) (lf 532543) (lf 532543)) (node (lf 140752589668568) (lf 882806692436803640) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162419) (lf 1153022670682914852) (lf 3162419) (lf 3162419))) (node (node (lf 3825524773) (lf 8265006115321614434320) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453641) (lf 900825483825446976) (lf 44535120453641) (lf 44535120453641)) (node (lf 16108011720) (lf 6124958618387998687240) (lf 16108011720) (lf 16108011720)) (node (lf 3162467) (lf 1071957873766563896) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134610055) (lf 5771911198) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 109956934729758) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 1130512367248523272) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 8707754992490189996044) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140973577) (lf 918839888039215168) (lf 1140973577) (lf 1140973577)) (node (lf 4362543157) (lf 8265096202707324796972) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 1130493676490096662) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 9002983966861419020308) (lf 3187075) (lf 3187075))) (node (node (lf 118759605059732) (lf 79170071937040) (lf 118759605059732) (lf 118759605059732)) (node (lf 1153027620231151800) (lf 9298059832039456702516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130533261996294212) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 140748494864420) (lf 3178821) (lf 3178821))) (node (node (lf 15772000427) (lf 1134986279256702992) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1135012667535769664) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 8707601867903835865096) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457393) (lf 9002902928456405270596) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1098987168514834502) (lf 1597573)) (node (lf 846771849111306380) (lf 1008900880973791262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 1080973869248593992) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007367613317292) (lf 7969876220142187741192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9597722763) (lf 107213927071788) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 131948912230430) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 882790748511567884) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 8781388847497343172622) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 109956934729795) (lf 1204243) (lf 1204243)) (node (lf 2056383) (lf 864786791738638382) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 1130533259848810532) (lf 761933) (lf 761933)) (node (lf 3195157) (lf 882787995705966614) (lf 3195157) (lf 3195157))) (node (node (lf 319523) (lf 7527055287578597376016) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 7527136373262611120182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 138004547862608) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 7969885243834116915238) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630618117) (lf 1008895936393117712) (lf 1108004263508508752) (lf 4630618117)) (node (lf 131404458745999) (lf 900818886352863262) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 1080980466318344270) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407344877742) (lf 1098953083654373384) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112711552868493) (lf 1008913530592428078) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 8264952087519248678956) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 1130504671069667342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 1107963581578215438) (lf 2056427) (lf 2056427))) (node (node (lf 10182981059645083369476) (lf 138549404860494) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107757) (lf 1080959575597367342) (lf 8389107757) (lf 8389107757)) (node (lf 778319) (lf 972868789379727398) (lf 778319) (lf 778319)) (node (lf 3178785) (lf 8707610890496253411364) (lf 3178785) (lf 3178785))) (node (node (lf 3691372583) (lf 7084369458605781860368) (lf 3691372583) (lf 3691372583)) (node (lf 98531217821732469624815622) (lf 9298077847537477845046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 1099009161364930670) (lf 16577847527) (lf 16577847527)) (node (lf 3178841) (lf 8781532985775163473976) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2617319431) (lf 105564055535646) (lf 9076897093423981297774) (lf 2617319431)) (node (lf 925741) (lf 1135007169977434142) (lf 925741) (lf 925741)) (node (lf 62128917192721) (lf 1130481580922486792) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 7231862344203410636812) (lf 16577880243) (lf 16577880243))) (node (node (lf 81605370723237347941498886) (lf 864791194952532022) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653869361651925158) (lf 8855337969871575646252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 747682760227078164) (lf 14564368585) (lf 14564368585)) (node (lf 210014640652350) (lf 9002749779680795328532) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 100065692762246) (lf 1135030262339436640) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228243487) (lf 7527136372163099492404) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 138001057972280) (lf 942181) (lf 942181)) (node (lf 3506485) (lf 9002893903664964468772) (lf 3506485) (lf 3506485))) (node (node (lf 3825524745) (lf 900799096083251216) (lf 3825524745) (lf 3825524745)) (node (lf 48933166948361) (lf 8855337980866691924032) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 7969633025762309292040) (lf 16040960235) (lf 16040960235)) (node (lf 3342691) (lf 8707836081472738623544) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 123158389325854) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 112155421147166) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 1130522262853320712) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461493) (lf 1107962482066587660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5435957263) (lf 107215269249088) (lf 5435957263) (lf 5435957263)) (node (lf 12416639157) (lf 8855446056262632734764) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 972862741730230294) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 6125057705276382412822) (lf 3326211) (lf 3326211))) (node (node (lf 1269899) (lf 1080943082922557456) (lf 1269899) (lf 1269899)) (node (lf 140750441906360) (lf 8855355988668131672116) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 140754334285892) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 9076770951952484466724) (lf 3293509) (lf 3293509))) (node (node (lf 1417261) (lf 9298113855443775946768) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 9298113881832055013440) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 6789149491433807593480) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375481) (lf 1062957271447371844) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 8781623065464292442182) (lf 1597575)) (node (lf 8707709974640019669132) (lf 819750793317302302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139655) (lf 9298239987019668127816) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960495) (lf 9076680864566774104072) (lf 7449960495) (lf 7449960495))) (node (node (lf 7453250302387237781643) (lf 1135001675037114412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 1135039055815114782) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 137998105182220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577773750) (lf 1153012773601722382) (lf 16577773750) (lf 16577773750))) (node (node (lf 12013707411) (lf 112161125417036) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 900815588220796974) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1107975678689460260) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 8707754997987748134934) (lf 3277079) (lf 3277079))) (node (node (lf 1466531) (lf 8264925050528321617936) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 8265006136212335362102) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 138005219033168) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 8707836071577133973542) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 1134996725959720976) (lf 140753863868496) (lf 10000343173)) (node (lf 1071961176664260750) (lf 98961818288158) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523123217) (lf 1135030259721961550) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211025) (lf 8781623031379431981064) (lf 7584211025) (lf 7584211025))) (node (node (lf 918828891648401546) (lf 864790095440904244) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93694038668630720082395158) (lf 7379517379178834346028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 1130512367651176462) (lf 1777753) (lf 1777753)) (node (lf 1711436585662906428) (lf 9076861011850404134926) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 12147925125) (lf 1008922875703066708) (lf 12147925125) (lf 12147925125)) (node (lf 16980123837) (lf 1008901980485763118) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1071947981182058534) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 7231952429390097743908) (lf 3309863) (lf 3309863))) (node (node (lf 100617059360903) (lf 8264961079325340647440) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 1135007169977630774) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 140754334679156) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 891813886658396216) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764852231) (lf 112163272884254) (lf 4764852231) (lf 4764852231)) (node (lf 925713) (lf 954868679756480542) (lf 925713) (lf 925713)) (node (lf 101553901350691461298454544) (lf 1130493675550572552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566579) (lf 8781388846397831544844) (lf 8389566579) (lf 8389566579))) (node (node (lf 783705509597364358) (lf 107214598225974) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653868811560468630) (lf 8265060173910305767468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 85222083919892) (lf 761939) (lf 761939)) (node (lf 141304224686305) (lf 7969876226739257507860) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14563860617) (lf 1135039055815114819) (lf 14563860617) (lf 14563860617)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 1130534360702631992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 8781541981979301953572) (lf 3424567) (lf 3424567))) (node (node (lf 466953) (lf 918813494055895056) (lf 466953) (lf 466953)) (node (lf 14564270279) (lf 918839882871832640) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 7231799291609604079624) (lf 1941613) (lf 1941613)) (node (lf 3309933) (lf 9076861034940148318264) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9740205138888510980100) (lf 138549404860446) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638464533) (lf 1080976068271767582) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045589) (lf 1130534357481406472) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980596) (lf 9076861010750892507148) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5435957261) (lf 105558888177728) (lf 5435957261) (lf 5435957261)) (node (lf 516157) (lf 7379508373079091216430) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 140754333909014) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 738672807629848598) (lf 3514795) (lf 3514795))) (node (node (lf 2080563215) (lf 6715389541134645952528) (lf 2080563215) (lf 2080563215)) (node (lf 680003) (lf 1135006070466002996) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1130522267014070342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 9076897052742051069988) (lf 3227975) (lf 3227975))) (node (node (lf 59926403964941) (lf 8855446040869469945872) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 8855446067257749012544) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 7969741112153366380552) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539321) (lf 140750642348100) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 9076861041537218084932) (lf 155659)) (node (lf 90673421238057828838834188) (lf 819749693805658142) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 1008916274136858696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 7231952413996934955016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 110510650499205) (lf 810742501865848876) (lf 110510650499205) (lf 110510650499205)) (node (lf 93091568025198314593337380) (lf 131948912164894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 698139315498287116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974963) (lf 6125057700878335901710) (lf 974963) (lf 974963))) (node (node (lf 663569) (lf 1080969474624847936) (lf 663569) (lf 663569)) (node (lf 1548467) (lf 819750794927980590) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 882795697320525860) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 9076536757075279380502) (lf 3326217) (lf 3326217))) (node (node (lf 4362330129) (lf 7822194185559232315408) (lf 4362330129) (lf 4362330129)) (node (lf 1613893) (lf 1008905279020646452) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1098987171132375110) (lf 7852564549) (lf 7852564549)) (node (lf 3375437) (lf 8707691956389057855526) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 878296495001272336) (lf 9076861042636729712710) (lf 1597587)) (node (lf 7449468943) (lf 954858784151683102) (lf 7449468943) (lf 7449468943)) (node (lf 61028197523471) (lf 1008918473160179788) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 8781541966586139164680) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5167751181) (lf 918829992434565166) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 8264925065921484406828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 140754333827084) (lf 65426915254343) (lf 65426915254343)) (node (lf 206716105818200) (lf 891790796914212878) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 7748434236364146507923) (lf 116561319460942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 9298059828740921819182) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1130504672680280102) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 9076861016248450646038) (lf 3490077) (lf 3490077))) (node (node (lf 125906229502117) (lf 7527082309176361648144) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 8265042165009354391606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1071986464089030764) (lf 7986798663) (lf 7986798663)) (node (lf 3424597) (lf 1153052357631524902) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 95662008287262) (lf 9076870059731589120088) (lf 13221601413)) (node (lf 7583686701) (lf 900819985864507422) (lf 7583686701) (lf 7583686701)) (node (lf 62127843418185) (lf 9298239993616737894484) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952559) (lf 9076897037348888281096) (lf 17248952559) (lf 17248952559))) (node (node (lf 43432789811215) (lf 954870335466537012) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107957927) (lf 7822284272944942678060) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 1062934733740933134) (lf 5973401673) (lf 5973401673)) (node (lf 141304224653533) (lf 6051207677487115059220) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 47832447049751) (lf 123158389325910) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 7379517383576880857140) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1130538757541249062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244337) (lf 8781478931584518651940) (lf 3244337) (lf 3244337))) (node (node (lf 1035927981061849222) (lf 864770298527350800) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 8855446061760190873654) (lf 48933166964805) (lf 48933166964805)) (node (lf 16108011748) (lf 630578719991365640) (lf 16108011748) (lf 16108011748)) (node (lf 3490145) (lf 1153030368606601272) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 116553870237726) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 918844280247222302) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438002440724053245970) (lf 882790748243132424) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852564533) (lf 7969876222341210996748) (lf 7852564533) (lf 7852564533))) (node (node (lf 1187857) (lf 1135007172595253302) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 1008900880974069804) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643)) (node (lf 141304157569216) (lf 1062930883168305172) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 14564139145) (lf 864770297587548176) (lf 14564139145) (lf 14564139145)) (node (lf 141300197744825) (lf 7822320306140008218676) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 138001863278660) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 1071946878650286116) (lf 3522875) (lf 3522875))) (node (node (lf 7181017131) (lf 954842291477528592) (lf 7181017131) (lf 7181017131)) (node (lf 13490495625) (lf 105558888267840) (lf 13490495625) (lf 13490495625)) (node (lf 62129722466349) (lf 7305649318299359805448) (lf 62129722466349) (lf 62129722466349)) (node (lf 3285391) (lf 891820483728162884) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 972886377069412422) (lf 1138821)) (node (lf 130304812884133) (lf 94563234840606) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 8855392028460266979400) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1153022668803866632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1006739467) (lf 918828892922937388) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025331) (lf 1080980466318344222) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 747682759690207244) (lf 119311307415701) (lf 119311307415701)) (node (lf 974903) (lf 738668409583337486) (lf 974903) (lf 974903))) (node (node (lf 9731948684) (lf 1135012667535679552) (lf 9731948684) (lf 9731948684)) (node (lf 1564851) (lf 7527136368864564609070) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 972867689868099620) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 7305739397988488773654) (lf 3244303) (lf 3244303))) (node (node (lf 794689) (lf 6715398548333900709904) (lf 794689) (lf 794689)) (node (lf 97926681115943860034904130) (lf 9298167918430513791028) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876165) (lf 140754334302278) (lf 1876165) (lf 1876165)) (node (lf 3490125) (lf 7969876236634862157862) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 878307490117713936) (lf 1062968266563715152) (lf 1409359877)) (node (lf 96218744414351) (lf 1135002771930857502) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 9298239989218691383372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080995317913796782) (lf 972852292208951304) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552835723) (lf 954858789453594670) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 747682759824424974) (lf 65426781003799) (lf 65426781003799)) (node (lf 206715971371064) (lf 972855590743834638) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 3556941829) (lf 123156241842254) (lf 3556941829) (lf 3556941829)) (node (lf 499765) (lf 954858784151945262) (lf 499765) (lf 499765)) (node (lf 6376054863) (lf 1130512369261789222) (lf 6376054863) (lf 6376054863)) (node (lf 3440927) (lf 7305658340891777351716) (lf 3440927) (lf 3440927))) (node (node (lf 1026919682161262724) (lf 8264952072126085890064) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768226848834) (lf 918834385313693750) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2023655) (lf 1108015261108060268) (lf 2023655) (lf 2023655)) (node (lf 3408215) (lf 7305793459875714990136) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7231862348606289805445) (lf 107214463729694) (lf 9076870070726705397868) (lf 7231862348606289805445)) (node (lf 7583834159) (lf 100061329932318) (lf 7583834159) (lf 7583834159)) (node (lf 62127843418129) (lf 9298240000213807661152) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986913395) (lf 7969660049559096819724) (lf 7986913395) (lf 7986913395))) (node (node (lf 25840603750407) (lf 1080962877555081268) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802102669479) (lf 900814488709169196) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 1107970730014720014) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513899808129212) (lf 7305649324896429572116) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10256777044239291965446) (lf 1080987066810892384) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309039) (lf 8264961099116549947444) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652184) (lf 891813891691561016) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375413) (lf 7305793448880598712356) (lf 3375413) (lf 3375413))) (node (node (lf 2617548809) (lf 8855301925681393827856) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964745) (lf 7822320312737077985344) (lf 48933166964745) (lf 48933166964745)) (node (lf 16107995336) (lf 6789041405042750504968) (lf 16107995336) (lf 16107995336)) (node (lf 3195235) (lf 1098979471933440056) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208351879) (lf 13086933022) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 1008916274136809502) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 85221278613512) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 972854491232206860) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973577) (lf 918841539252813888) (lf 1140973577) (lf 1140973577)) (node (lf 466997) (lf 1008900880974135340) (lf 466997) (lf 466997)) (node (lf 1827027) (lf 747682760361295894) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 9076770943156391444500) (lf 3195139) (lf 3195139))) (node (node (lf 118759605059720) (lf 954842291477135376) (lf 118759605059720) (lf 118759605059720)) (node (lf 1153027620231151800) (lf 7822338320538517733428) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 1071964473856475204) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 8707836070477622345764) (lf 3195205) (lf 3195205))) (node (node (lf 11745452171) (lf 954842291611795472) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 954868679890862144) (lf 5302231115) (lf 5302231115)) (node (lf 110016824881924623630630956) (lf 9002749773083725561864) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3482023) (lf 9076689904751377694788) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1107994367903793222) (lf 1138823)) (node (lf 1062952877763674276) (lf 1080958476085461022) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 1135017065582346312) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 8707745983091911983112) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 94568939438124) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 138546787303454) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406084) (lf 1130511268005314572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577872102) (lf 9002749776382260445198) (lf 16577872102) (lf 16577872102))) (node (node (lf 1543675923) (lf 1008916274136809539) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 8265006131814288850990) (lf 1466539) (lf 1466539)) (node (lf 1024093) (lf 1071946881670430756) (lf 1024093) (lf 1024093)) (node (lf 3277077) (lf 7969876227838769135638) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 783705505234534416) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 864791189248278582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 130852286480464) (lf 15906676901) (lf 15906676901)) (node (lf 3539279) (lf 9076689888258703278118) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630683653) (lf 1008885487811190800) (lf 1108015258624950352) (lf 4630683653)) (node (lf 855780147877691534) (lf 918833285130780702) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523155985) (lf 123151745466446) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 1107960283043332104) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 1080959579020197934) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424767508503) (lf 8855247897879028072492) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511405016791359471638) (lf 882790748645785614) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072701) (lf 8781623034677966864398) (lf 2072701) (lf 2072701))) (node (node (lf 12147925139) (lf 138546787237955) (lf 12147925139) (lf 12147925139)) (node (lf 1024061) (lf 1135002771931119662) (lf 1024061) (lf 1024061)) (node (lf 6375989279) (lf 1130522264866586662) (lf 6375989279) (lf 6375989279)) (node (lf 3244321) (lf 9002758795676143108132) (lf 3244321) (lf 3244321))) (node (node (lf 3691307015) (lf 7527091316375616405520) (lf 3691307015) (lf 3691307015)) (node (lf 98531217821735768159698950) (lf 100061330128950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 1108016360619688046) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 9002893914660080746552) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 105557613084702) (lf 1153056760509939822) (lf 4764803079)) (node (lf 7583834157) (lf 900825483422728222) (lf 7583834157) (lf 7583834157)) (node (lf 101553310987325458780586000) (lf 698139315229851656) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16309182643) (lf 7305649320498383061004) (lf 16309182643) (lf 16309182643))) (node (node (lf 81605370723245044590043142) (lf 100066497511478) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9076653869361651925142) (lf 918828887218683948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 882790749048438804) (lf 15101272265) (lf 15101272265)) (node (lf 210014640521278) (lf 9002758786880050085908) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10134659209) (lf 1135030259721961539) (lf 10134659209) (lf 10134659209)) (node (lf 516143) (lf 864790089736650804) (lf 516143) (lf 516143)) (node (lf 827427) (lf 1062950677531951160) (lf 827427) (lf 827427)) (node (lf 3522869) (lf 891802891542118436) (lf 3522869) (lf 3522869))) (node (node (lf 466981) (lf 8265042144118633463824) (lf 466981) (lf 466981)) (node (lf 48933703852041) (lf 9298059838636526469184) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 9076437670186895654920) (lf 15906726059) (lf 15906726059)) (node (lf 3178861) (lf 1153040264211398712) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13356032135) (lf 131948911812638) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 954875276826345502) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 1062934733338279944) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664330421) (lf 140746884251660) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1140957193) (lf 954868685058244672) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 9298167914032467279916) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1062934734277804054) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 6789140491931134230550) (lf 3350935) (lf 3350935))) (node (node (lf 172045) (lf 1134986279256309776) (lf 172045) (lf 172045)) (node (lf 565315) (lf 9298077846437966217268) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 108862053679174) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 8781713118765142343716) (lf 3342661) (lf 3342661))) (node (node (lf 3020251173) (lf 1008885487811346448) (lf 3020251173) (lf 3020251173)) (node (lf 1053954476615417994) (lf 1008911876090413120) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873069) (lf 7231871349203642138632) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408249) (lf 1071964470836330564) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204363) (lf 116561319460899) (lf 9002983994349209714758) (lf 1204363)) (node (lf 1062952877763625100) (lf 864786790262095902) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806791) (lf 1080976068271784012) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927759) (lf 1153029265873731592) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 810743601377476654) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 7084333445201925619756) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 972862741059141644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913369) (lf 828740402130911246) (lf 7986913369) (lf 7986913369))) (node (node (lf 14161191059) (lf 112163272900684) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 7822320302841473335342) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1130538757407031332) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 9002902903167637831702) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 8855220860888101011472) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 8855301946572114755638) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 17181925456) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 9002983976757023670310) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 1134986279256612880) (lf 140753998102608) (lf 11074084997)) (node (lf 1071961176664227982) (lf 1008905279020367902) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192783) (lf 1008922871206690900) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194641) (lf 1153040260990173192) (lf 7584194641) (lf 7584194641))) (node (node (lf 918828891447050372) (lf 918833290969448500) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855654) (lf 7527091331768779194412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 85221681266702) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585126035516) (lf 9076870019049658892302) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14295408773) (lf 1008922877850550356) (lf 14295408773) (lf 14295408773)) (node (lf 12685058221) (lf 1080959575597432878) (lf 12685058221) (lf 12685058221)) (node (lf 6510288977) (lf 1130534359494672422) (lf 6510288977) (lf 6510288977)) (node (lf 3326247) (lf 7305739405685070168100) (lf 3326247) (lf 3326247))) (node (node (lf 127005875364007) (lf 8855256889685120040976) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 8265096208204882935862) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 140754334695542) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 7969885253729721565240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 10939383838) (lf 2617434119) (lf 2617434119)) (node (lf 11216124835161132335120) (lf 105558888153118) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 101553901350691461164236816) (lf 747682759421771784) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852679253) (lf 9002749775282748817420) (lf 7852679253) (lf 7852679253))) (node (node (lf 79174434898054) (lf 1008906383028650038) (lf 79174434898054) (lf 79174434898054)) (node (lf 1515577) (lf 8855355984270085161004) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 137998642053140) (lf 778323) (lf 778323)) (node (lf 141304224686273) (lf 891794095449096212) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 14564139159) (lf 774698303697960976) (lf 14564139159) (lf 14564139159)) (node (lf 12819292335) (lf 8855301945472603127860) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 140754334187576) (lf 1892581) (lf 1892581)) (node (lf 3506487) (lf 9002902910864219226148) (lf 3506487) (lf 3506487))) (node (node (lf 1333096278577676296) (lf 7822338300747308433424) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 119310502125705) (lf 8265060184905422045248) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478797) (lf 7305586267904576503816) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342701) (lf 9003083065844430651448) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9731907719) (lf 138546787147806) (lf 9731907719) (lf 9731907719)) (node (lf 64325255864357) (lf 1135019264605519902) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1107970729612066824) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 6051198666989325418510) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5435957261) (lf 107215269314624) (lf 5435957261) (lf 5435957261)) (node (lf 516147) (lf 8264952088618760306734) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 7969732112650693017622) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777367054) (lf 7084324422609508073488) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 954862082821095476) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1062958374113345606) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 1153055656032239652) (lf 3260743) (lf 3260743))) (node (node (lf 3020201997) (lf 9298167898639304491024) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 9298167925027583557696) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 8707610875103090622472) (lf 132507057823917) (lf 132507057823917)) (node (lf 3187075) (lf 8707836088069808390212) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p30693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169c002469d8d3a46148cac5b3232d1dbe0cc81c68d3b465c8ca919b0d3a3dac8d08f511ec616c47b28199038e464c1578f41059a3bf4255876e8d3b46847a880331ec6468c798805503aa3d0488d869ca34b1c0c03e51a38b6246760cc919d038d46862d883d9233f163c2e5476f80a60ddc019807d0e061c0440087ff0ede1c648af8393072a05347b4840108de11dc08a8e591da2010c14f8142a33b0b3c8ce511ba23601f28cec1dd1e81466e8be9194a3331e0431287bf0fd146567ab81dd1e8246548cbc1d31e61001602b8379095200141da519580ae0de40cc85b3059a071c77e82af059e3dac8ab84b1000b1de43bf87ff0fce1c0438e807d000a05328c2c58b2309464e3518f6aa3230894312518f859e071a8c6c6430b5a18ba8c5c64321a5462604f8112a2e70dfc8b951878c8618ba8c2d1810b8d460e8b0860aa30319247b6469d86ee00cc1ca915f08ee1a747b4829f1da145fe0f88320a237446c3b7469d80660e548af846f1ed2163434e46c58b620f02249c4930d8a19ea8bec5b107020f741de517b8ca61a5a8b9c04b22e545b62ae864722d945e62d982cca2ef0b4434d5175805600cc0178ed11ea2123c1bf858f22e70f8c1d351719ece191c7b6516f8c8e171a8b6c5d11ecd45ae1bc85a7094e0ed28b4c00d003a166424683a68e7b1efc39e516782ce05847b18ed10952045c8ad516589e210428b1c60d22c315c433d515f86ee161c23a8394a2bb44d474750d180ee43428acd15722b20532886c599091a4432318c37f0c61456e1bc83b502964566555877ea2af169c25883b4877f16ec16dc06b077d0b6616c830f05b502ee01d8109017545562c685caa2a71fcc387515187020ee2555c7e70e390ab603883bc85530ab418382a8864f0c9c5b0833515550c9e1958325064e2ae2341c197008a06a233fc5190c2b13442a446118d06158c33f45618c2a1584308514f8a3a1b742a5474390161fbc3a1514d8cca19a45fa514b8dce15328a4c59d036118b62ea862ca28f025405b51458ca619f28a1c51d0dcd45061af82d2a27f16542078614a27b041c07880fb1c9902ee04a80ba903b1ac4374469d8ca61a0234dc69b0ad61a722a7c35d219515362a784e50a991d9e40e83030ed61d9a89dc2c1102e1d763fd875ca273025405c513782ea02e2234c4690cb144d604a80dea267066c0f58028a26316b4315512f86ba0daa896c01b0af944ae2d583b386f20eca894c37900c60ed2893c2690641449615281650555448e0cc85b90af944861f385c4a23f088c4cb49aba23e26cc33189aaa23f199433489f4a23b122c886511b90021c0a3a3c7f30e8d4466880879890231de43ff87008f47204440987a2a22f006400f80de93b306044ec511583d208da889c42113a5339e099866319cd437e19d90dea223120440487a78ff61e9a887ca8f030227ca886c37f07ca01041d3510b939e44260c18974a20f27f40c08a98a20b16b42e347f990121aac37cc6f90ff1440e1bb8392875f0de41d751018ffe1de287fc4ed09fe104a87ec2370c5d43ee2d685c4a1f319dc36640c187de141c20240bd817a003c06050f78ce619b42be50f58d1a1b4a879c3350bda1afa878d0b30e5d1b3e29186ce86eb065c01f859b053a06ba1b9c375060a0dca877c04b074543b683087c0a1d7163c1d042cd83320b340e350e98b66071a873c58d0b8d43961378320a1c7147c20b50e186fe065c0268028a1bf07a410a471590021c523f0c7ff0fc133266658cc90a0143762ce804d0749436e3df87748e73047419046f78dee1ce204ec17501390eee1c083baa1b30e041de45bf8b6e16fc11c50d18702434286bc3090479435600f8154a0db185c11e4795a0da1e52869c5d50c5543462df83bc839306640e447918f22204c3e050cf827204fc01450cd8ae219f2865c1e90479432628f849887830e041e050c7870216fc1e0470b8ee21fcc38550c5867a0dc2861c8130f2143063b987178fce1c5a3edc7f30fb542fe329867a8eaf146c20946ff8dfe1d5a85ec51d068242ee35886cea17320043b747ad90261eb285bc7210f851bee37d8794a16b20143e147b38f921eca859c6f90f6142c63d987c90ebd42be19d90868e471d4c3fd8722a15b05d406f50ab8cca0cc435e50a98baa1832853c2df06d542963a987fb1011428e40888130e9d42860f48238a13f16bc2e245cf8abe1a622e6c5cd0abe173a84ec56b0ae218aa84dc55f0ac218aa84cc53520cd425e37e880c8fdb1bec3f6507b866641ea84ac6d7212741844015091902a423e4029080a11b14d430c86d2a1170cec1b55081865e420282ec2f920b942260cd819d0641421e0f4821aa10b1ac41a186090da1420e032808d001e037a840c5170cca1af21a4c34920e51c8640387208ea3201c3a8507f8986118c242507d88c612d283dc5170bca1afa83cc26920ef07a419f8320a0eb0cfc10d507384c20b02838c5170d7941be0a081708c6716342e246318b320e9a071c6310ad218ca070c0e1002e038a3e6c6190a6a1a3c36946ed8dda1f342ae506d8fde20623a2c7ef0e8941ae30d90698a721b62833c6190db1419608d8028900b201c402472b90261caa831c81b0e631f2439850619026204282fc30705a9417619c836a8e4f0cfc10b46fd8dfa1c9a1f9c3f30821416e2ed831d0a01) (ReplayFast.packedGroup 6 0x1f4c2ae47858fa21572271c7bb09c51d8e3db84e28e9b1ef427146f18f72138a233c7a108cd0fc63c283f086071d8c18142678e9a099a005c6f100151bce379800a8deb1bd400550718d86164c8b14f6d8b56018c21083b2829701740a54f6b879e466a156c38105593da60cb914888d31acc2344f6780c644aa367c6b10d9d3d961bf90ee9ec70d748454f5786fe43aa093c173024d1966359865883e7066c0f941c5833207120e1c19903850fde1c183f68363065c0d841af832e06ba0d5c197035506b60cb81ac838306640e043a386fe0e8a1d4c37f0751176e35a85da8d9b1ac436646cb8d621b2a364c6b10d9109ce0ce82728353065c0d446d18d621b427a8c33720e10e961bf83a487430dfc1d04f4180e645e2798c37f21b93bf629190848fcf01740318e868e3b0c5c18882d4843f154c312421984320c2410f47118e3a1f9c3884ed187b643623b2c4e306061d943de43df8b6e43621dfc3df07020efa206c59508193a3e1af90788ecb1f243b24e5980d21ed239fc7690e7d37a61fa8416858f0b1c19045b58b6a1a5a3f2c77d22a6035a3dac1990f691e9640387a48fc701dc863439586ee0e523ecc34106411ec627187b10ff61eea3e7c07107811ed62de918e8f0716f434b4761822e053239dc07522f91a762ae87e310021f3a1dcc51f09350b6e2d8800987020b6a002c005001216c41c083c30771124e40087d880133d5c002800909263d8c1e783c70d3a37a47a88f31235e065403185ab0b5a16bc0ad81611ece3dac77e8ed1094e045c15d814d0e3a1f9c39d822503751c363ff870c8e331fcc3f2449382ce124a387c2050b0610048d444939bd246546f4800507860f2424946ef803e0392249d19f1ea10b362c782cc801300242494007800e052234ec005079e0f1c6f491b11ea100262d98f41000a0f0c00485b3000a0f0c8da448f8786172a166c48f22e5071e4098761060500267b5915523590016004800500d637a403b9196800b00247ab81c7000a01a4798806500ce01447478efd0b560b32066c5af0b96158c34c40058012001479881d31bd100160e38051003601cc0378e8f1dfa16cc6f48f57019a469c0768efd1bd23a3c0668f630b66044400282af038608848b8870e800b3bf4747817d000a3dac1678964819b45d40b28ed101da045c03e80cd09623dac167869a838f071c03484928ab7162c2ea86430c1d133e140847f0269052e2d184270765033638087ff0e321c1c3b487830e0620043778379076a052c1d8855b019a002a0e3cf4103ba37a2004c69d1bd20ef434e8de90012133c073815b02ce1ed404683e7038d1ed634e8de90012133c0ad81670082071e0e38f508ef30fe489c44cf8ef20fa42678f411ec6464c8dd44cf9e821de41f491bb1e823bf47ab8f630b6606640e2822101ce4574267477981ce023401d84cf81f63962004c69d1bd200241dec3810b620f841de44a1833243a224ec49d09ce12821c9c33b0429002634e8de907263d5c00483e907ce3d440ad81c79ec61a746f48f571dfa071c2d584a906f201841da87790ffe1ed40b091671da211dc0c284ce838f3d5c7b18efd0952018434e8de906f23cc40cc85b3038e058415782cf1da23dac08b91588eeb163432391048e1f01741bc84a902fa0ed48ad877d000e1fcc38780d2801300243ba808c801300240ad8efc8eeb00f401d8f688013002479885ab00c63d943ba8e589ed34614768477582c21dd21d3c37f074d3d960848e8f059b05f48b340098b9a0de40cc85b3059a071c2e591551dfa0abc167857f0b163da40308f6b1eca193c2d384b122ae1dec3bf88010fce1f3c38e814d001245b47b643939e820e4c2bf91b907d20f9c7b18f510b0646f47b251c58766470e06a91530ef946f63518f6d1ed619248df51b98b9616cc24943939e820e4c77e91b9237a46ea8e0c58d237f16bc2e351bd87d23d8c8c9c1990b66464c0e351b9a37606642d981c70b960b442c68f6b235b1a847b4477582ee3b421c9c39309273cc40e88f4087273d5c03091b91cb23d041bc81990b6646c40e381c51ea20abc1c983e91ec612a48d68ed101163d8c1af85b306ca3d4472c82ef0d4a1a8c7b48f6b1eda163432984930b8e19247b2841b0802271482e89a68e93171c2be81f10c4e08f21c9d1b11ea200d42d98199038a08841bc85cd0b9618dc2c58f6508020e4c3ba87bf0e9208141b2825ea3733d048dc91bb83a23cc28dccf41033216cc0e391b907d23d8c8dd8efd23270b448c951bb9eae46e41f48f630b6606640e282211e82022c8aec4a900c20de43528f691eda16342e386370c92191c7b28f670b4617441da87810f7e1fa4312842722b946e62d98199038a071c1af803b1e8202342e581090b1a3a3c7b4836523723bf416886a11ed546e60be8a5720ba0bbc51a51b7861208da8dac5cb0ac61a5a8d9c35b05a60c1c1b551718b4645c28d8c5b3235f0f9c8cf51ad806e11dc08b8395029a1db48d5c7ff0e311a76080869c881b0dfc023840ca35317442f851a78b8e468e2e6919d8b1e0faa8c0c56d0ade00a239ec73d0f01103620783a48817103420585008d3b1a748cb857f033216cc0e385c70b960abc8ce8f6b03ba3d041668efd23463d442c191811ec9468e1f183d91ec600147ab519d8b6646728cdc05722d546160bb8e58800b)) (q (ReplayFast.packedGroup 6 0x3a5c1408a3516a643a4403c18516d11fbe74481d11d0d1f9638a816702c60b6c07e87ef000a1f9421088070b6645548ca82a923262d92403c005084246544ea47e59df63b3c79f817d229216cc8aa82a91ebe0a0451a471585b61c5474687ef1d063a4425480fd000a14fc609854d180a43743e847c78b1e163477c8f050e3700dc8af471585b603f43f780050e2a1c6c0b08e5912d21f1a38dc0050e3610848ca80051dfe3bdc29f8365180e43a45e6471b800a3bec79f871b02fa0d948748a568e2b1fbc07e82db0e2a039c002880702c21f1c210805d16963954799817d1eda088c3f24e55a2fa00125a5c4211dfe3bd429f90f51ed91f1e77d8ecf0f8e05f42d79155235e12747af8f4f08fe29aa403cb4b100e3d0a5a5c005229245f44eacef703a23bd24b4c421180a1ffc8be881389623dd23ffceff094e3c1a3e3cefb1eb245e40be8a6c8e371ffc7ac4715800a1c6c0be87148e373bec07991128e2b03cc4b440fd8fde001407e87c702c6059c16d912b13aa01640be8e55102601a42d9876f22aa0abc1548b4b08423d3c7678f5f022e00dc140847f029204d438a871a96970bbc51c48138f8e059c16d912b10262d2c766c5af23692d2e72a89d5225605f416c8b4a9cab3cfc1e28f3c96970bac52548138842452207ec7ef000a03f474182db1d1a0f2c748816302ce44348d88e7f1d123a5c1548e8705020acc40987d1169520065988147160d1f562d7917a856b26fc0a389f881fb03f41bf803b000a0b6c15a816302c245c42c783a7074a04e43ea807f015a20040cc80288fab00143f7916d02fa03cc8b942b585b603f401d87ef000a0ad40b3910d0b1e0e9c88e84d30fa92d2e5a582d91ca316bc8d747d58b1e1f5401d83a506fe05f4728807f015a172c2b785ad00523d740938307061e0dac52d818f150939460be80f322b11f5677b8f050d42172c2d78f068fa709b409342b585b603f41bf803b0fde00148b680f302fa163c1d383a5056a204c7ae42b582da217c15a807f12d90ad628f803b011a02b4014846b024e126c183830f04da09c413582fb0b9a19f436f837081fb03f40b187d5000a1fbc15a80fd02c61f4c16d9175230a46524ebc55122051f4e16d87d3078a39540bb8ecc93ab3bec1e28ef881fb0ad407e80050f8e275207ec2db000a0ad43e387ef01fa3d6477f8421232903f600280fd05b60ad43e387ef1ca205f45348f5d13ae466e86e854c9ca300147288efb1df214fc21083fd180e30048cbc51b0826463e2788548a2fb10842548c04a2f312a42558f609c931e743b847ff82fa14fc53747c785b61f1a15ad1791c921ffc8bc82b513ab3a443f78e8305b63a34254800501fa043c4ea5179856a001416d917902c6463a8bcc2db056a00148bc854d21ba3d748be519582fa29a28c9cec71dee0a047825175a2ea39428c7d17d230b10843e9517d800a03f408789d2a2f3001407e82b513af043c4eb517582ee3b1a4ebc9d72226459e29f8f589ebb108c2108f5ca1f3125431842b5800a0ad472482db1d1a0f2c74887ff82c643e215ac0410b1e0e9c3f7800522ce01fc03580690ffe058c0b3910d09a603f48d785ad0b5e0ad48ac515b8486265a3ffd16700d201ac3ff48138b5a46ba3ffc0050ffe0584409515992da10e44b942b585b20aa48ab915922b60ad421089b8902745c44099148a2b7395c7678f5d1ebe03ac211915aa2e700144b6843b0872108c210897512e63d74323854ca2e33cfc1e58f42a2db3bfc1e58efaa2cf0104087808ca2c70fd404e515d9a163434280515b850226a28acc17d1de9455e0be8ef6856b0acc15a8f069da7440c2a883b28fdf455c03383bb1da600f401d87ef0009455e03383bb1da60104002815d0f8d452679781d11e7d44ae74683c51d1543e60bb8e7e8fdf02143f74ed380ce001476983bb011a0574073815b1e863a2479f853f07961084603854d21ba3d1c0a590f58b9a1df4875c63721d543be8428f66a1d71e7422e5085a232117283cc58b0b89416e2ca83a49da70b7c03380050776057476990850a9a43a483c90dd20b543a63f985cca10b0eec84290e908423a4429f8c1303a2129c74391771d3143a616f8e8d1eb20d94211853f17a63d741b990dd8c8e1732842cc07030a29a283cc2f11799416e3e88e8d08463d72769c0050f8e46c4400c80110270f2c403c1d11e6520060e88f2e8fff1f4c1e58ed302ee396a3fdd09d0b691fce37183728fe316b486947ef81fa274c3e984210fab39fc0bb8e488fa7395c0bb8ece81fb03cc07e8e488fa3108420f8e948f9316e40e247c78f8e3d641e28f528f8f0f441e58f4e8f7f019486c47bd80c2456a3ddc6b520b51c3e31d870e8f730de48ab47b78d6243e23b5c53121e9030621980c08347064c0d1438f86ee0e3a1c8c37707210e5e1bb839686930b841a441bb832a06ea1dac37907690ec61bc83b0876f0de41db47338ed61cca394c76b0e511d363e4874c8f531f243e3478f8f921ea23b4c7c90f1d1bd63b486f48e971da43a547138ed21c4a383c7690e0d119e3df84668de71efc37947818f7e1e023c6c7ef0f191d4e3fd87528de3201c3784303900e0c0a3c4c8070f111d8e40987628eb3204c3ac43f18fe60fc23cec7f30f391cde3f987368e13200438442678ffe099a328c7f10ca115763ea855c8f43) (ReplayFast.packedGroup 6 0x262601f80690ffd204e2c881ac81a7034c81b46558536204a069d02703f2020402c8f79007e36c46d787ff0b223e8c0d780d308bf07447ee40d387ce401c0fc83c300b23de48228375053641447788587006e0e543b691011eda3af4084898880b301641f381f90caa40dc02c8109033e086473e81ff13d2034c22f49e980ca0f6c1dd46558caa117e22f8f268cab3af402c9045206e0f9c4f49195079619524f4c4210ca9034e822902709520f2c568405988be3c9c822900703963e8c03485b30ede0abc0e2822103ae3f7401c8589033e07e481b83d100b23af40848e7d043210540ff83fd01162b3202cd04507a207e4073817d000e1db41ca81611de1001e02c870d2356001c06949e18a32126438dc4ef0a9107e638d81f893ab0f2c81b498982ee39f21cac47707291de6033841a8e37019c6d88daf08be3de401f815b1fba07444c4445f8396075c7d18f411fb907e60fc8e7d0076117c2eb902688bf1c6c8228f271d7a117c81b471b83f239f401d8f27208a019404683c30ef23e8c02f83e1204e12a42d583b50ef642e40e88fdd02c23bc40e58f7906ea0f9c828871b200d1de603281f91cfa00ec04689e100ca08c482781f91cfa00ec04683c31e4e41146d88daf00c212a42d183b50ef642e41f387ff200e3de42c480390ef2440a0fcd04503f23af44ea8065013e0234020803f200e3de410c81ff13d203ec4c049e987a240da4eac9d513c30f8481349d5a08a3c9c07d84a9013e0f9c8039037082a0ff44f049898ffe3e8a409c1771de11ffe2d985910f931dbc0e281af1d1e06b23e3c59d035d07e6074809f1e4e05dc778803d02c23f741b2817d12ce07e4158c33b06d6080e188821a83f303a4793817d06ca259c3e38f7912be080c0fc82b120ba06a2158c34706ba0d6c4b08965044e0ac43b386d48f8f03a404f819f03fe08644af47138b3a06b2388c03f0351195616d90268baf01ac1f0808c877b01ac1de445f81e6108474b441b80820f9c0464415882a13a420d438f806e3c12118c2330f9103f63ff84a91025035e2368655024d016e02d81070009016e07e80d708be035c2eb8e8301fa022c1c78e8d00b601a400284bd0a7e12a44f489f70fa215342dc81c50ede08c432389f904aa096c4c489cb06761a4617b836a8baf035c02d815d02b645dc7488e890d463a6204bc20b0bae025a1b6c35b06d916d601a83fd076311643cd87992172440476941f380ba052c11391c283e316f40e2414f83e215f206bc05b029e39640f9805d000a108407e83c307d23d0406b877d07660ec434887ff09523dd206bc0690b6607141108f4101e6454c3ce85b50f8e035a2dace8b02b63bfa22ec17d09622a0a0a7c00503e6108402d806901fa0f0c07983e90b660f9c0e2876f04420d7c15789d50d0a45dc22e86171d8e053c7a98eff1ede3a2c1fd863f0e1a1e6422c414f81e60174210853f029e3cf47a2915707f61c4a0a7c05d0d4a16d40be84a91d161c440a7445d84420014210823d06120dac22e8f431dfe0d940be8a5a88bb03cc210853f08ba39242c5877d21d6171a4eac0fd0786016c0f983e907ce16cc00280f300ba108474a8ec71cfe3d4c7ba8f6f0b4e0fec31f89d5076539fe763853f1d9e3d2c79e8f4522d60fec31f8e7f0ef93b3e35286a31efa3e042c6916e9d2b03f402d81f307d201a42d9876f038a0d7c00280f300ba108411e830906d63a547a18f7506ca1a345f34e95878614fc74a8f4b1e8e45ac31e90849d2b0d9404589c688bb03cc210853f1c921df48a9879d1d16117478186391e01392602e814b076212a47814495892a0ea239bc5690c1507ce07e87371c91025e04b81f28e6f016c07e838f07ce12f41e1808b0e6e1a943518f5f0faa3d8239bcf3f1e82058439b4e93a2f23bea745c05921e939261f083e91eb10e3e02d8069218d016e002810700b603f41c7845f87d23a421c7c00501fa0f0c02d8e8707c23a3472485ab0fce14fc87787d107ce3a2c7638e9307f6160c22f879b0f3242e4880838f09860ed2724c63f0c7a3a4c7638e948f8f1f1c29f845c8f8f18fc31e87c702fa3b1c78047c782fa3c0a385c583011e00d410280a90e16440a22bd09b2209016e07e808b000a03cc02d83e907c23ccc797842113d212a42538ef51e72056c79686a50faa3cda02dc00501e603f404583c300b6115c0b3815b02c20f841f3873708423db43be9153223200147b6877d0f3a1dec85c84210f8d1cde00280f31df6459c7ac8ecf1e9e05f423b803712da3d747638f5b07f60e4472487369d8f16b48c5473788be0e4412d87710e6e064222bc00501e603f41e183e907c20f9c8a484211eda3b1c3be879d08ae14fc0e88f4288af001422b845d07f618dc0e8863d1e8a1fc47a351199dfe088c87ac17d01ad3b1e0e88f3c8f8f001487a845d0c6e27a425487ff1d8e16bc3e385c69e0f11bc01b83948b6b16d4783511382fa25b287ac4c513d1115e7b3911908ad3c1623b83909df3162c2e34e97895227a273fc79d08bd16d678185b51e0939562ca83a8980f0d741b74b658a3212625a5c51b0821275688c84588ca704ec09345b58ca616d24b4c58707291fbe02087e58b1e0e92389c63f0e251e7e278854a8e2b16bc2e5471381ae116c389879e81fb03f438a816302ce1f9473f8e8906ca1fbc2d991550552))) (q (q (ReplayFast.packedGroup 6 0x13c420b520d8f4e0fb4240920b870e104a904c72b02fd481e20992058b2a0e9a901c6930691480637f87aaa3ff14e482751fd816a044a8fdc3ef080547e68fa865b0cc647de5e781410e36126a8fac5190a3a2f3c3318bd6a3e712f42698bd1179e14cc0a3869320f91cbe1a88533028e1a4c0bf82c10eba1cba8e3c51d238d47c62cc83a49d97051c0998ecaa3df1a3c36b91eda2561aa28f5c1830302270a8f4c46b024d479e0de80db046d47963d586ff0515478e19784bd09a6059c5e88bcf022604cc231809f090a05ec8f0c7290f55472e2a48525210246168c28bd0a38f1b748e351a78dba153287cc68d0dad416640190aa9de714dc068817e983308542cb81ae982f202435e41eb96d207aa608c33b21e92da631b85cc83d707ac29c835906762da4782837106e60d7416f82f91746201c5b18b6d830a2c8a5b4c1eb182207ac5b682f705f22e8c5b48ba498231b7c606c18518312db65b68ba4975719a43554b6d96da0cec1b5835b17462da629c904f102a20140c2908116d12db619d836b06b62e8c5b68ba5830a306a5d1c185174d2db619d836b061e14e48278815100a45640c28c0d1ea22d9e0a08b278cb60a9a4d2c1b5057d07ae4d281eb164d2d8e130868f036a0afc3ae8817209d2c9e593833b1e0a0dcc17c8b478a9a134c0af869b0c222d8c5b38b4720b12d8e5d58b6d182e304434781470cd23ca2593c33b1e0a0d8c35b851d2176180c5d491a70d1e0dcc2a682f902ca134c5b5869b181e43e407181331de507ae0c0833b134a3c1429c835906762d8c40a8817100a1d7437c837305be0be40f5851d0d9a196c5938b478d1a1a3c5d24b278d5612f42a641eb86762d1c34781eb16da098417290f5057e06d459341eb867607aa5a3cbab21022d1a5b1c6d90dae186c34790f51609269629c83590dc21b8c8e582f705f247744d286d90dae18643478ba2934b205440285390dc21b8c8e582f705f2477416f833b030207ac5b68bab102e1d741ac868f04c20b040a38c1683d70cdc28b90810d7e26942ee85e316c602d4843821b021e044c0f591df80fe03928eecc1d17522dac848904ea3971b8c37085390676472c60e836b061e0d6c5d4904f102a20147a890810cb6198c5b582a70282303a8e5cf630a720d648ee91cb0db147763708815100a09347b1833b164e3d44840865b0cc62bf458f91dba0ba47660a0830f054d475e1f7842ca3ab463c20b51d38a26178c8e8c3370d7d473e0a082a6a39b01bc01451cb8c36186458e4b678cc619945b351c980ca03928e3c6032175470e40687a90a8146f630291bb816a086a8dcc50f215546d60c2818317a546b61ab83591441469e60e8bd50f2f0cf487a47338b764542257c0d10a6e188c21687930f2e1bec3788733103205fc25786da8f2b1e54214519f8a6a0fbc8bb5195866219ac09982890eaa1d4c37e880902f61b0404f85dd0435464e31186d8a30b1a3484a5157a2ae10a28bec81522f3201485551778db21e54216517585560c5c10b5173870e45cc2ee8402a2e70e1c7988405013e08628b8c09f02f545be34786630a6a0d4c8b6c6d722cf424c7a8515f8a1e198c35e51598cc63d428abc7950db5454e84986bca2931aac895c6f9102d447623186db22331d3440d50f99812188c59250f586ba0dc2877c4c7204143ae1ae823ca10b414c3a750658d2a1b5a829d061209d414629a904f86a6411634786d6a06f13bc24b5027865a14340539007826605ea7eec5b303853e8e3548f818df220227bcc7b310351da63b4880c9eeb166c0d54f6d8df21aba7b0c3f70a013d7e405878d080d3b760bb8edc9ebb0bbc5b54f47809206a279fc35902fe1b5c0a2868505ad3cf60538a169e5f16440d54f2795d2029c60f4f0586b60bdc1b74f038b223c0601f81ac9dff01b483247d98d0219ec13487d89d33025408946ef80da1bbc0aa43df80e20f7a74ac5910b8d25a623f8968846301bc1184e41808a06b24eac59d1d2901660248e8c80573a6402c8e41005627542c891049deb010c0a14ef18092166c15081ae9da7011c1d14ecf8b3a01341d44ebd86b6417274cc02b0c8e414a003c17d000d3a5602683a69d23012c87c4e8d8b223a2e14d81ae9d0701d41dd4e7f84d20b5a156c5b1055939f62c78db187c6172a017c5b107b24552015d04f00b239040178db1005639f402289d4871f16442e5402b8056003402c8e4103a607740ec80f71f463f747bc8f41009a012479390071de2014c03e8703217240dc02c8e411b5e0e3c81343dd8b620f742e5438f877640dc1ee83fd071e41126d8cdb11ef216441e180591c82074c7d18e498b66172a6d8c05903b239026d7c5a300ae00b420f80f913d320441d9402f80b2390401789d583b23de20a5c275034500be02c8e4102963f7401781d31f45052e02c81dd1c8100be827903700b239046d88daf020a16443ff81af00a201dc037829b204e3af477883cd005e052c408c81100f9016602c89d502ce3f724eacdb11b5e075c0e88f7913123e8a32ac03f0119117e2cd81ae83f30cfc8434059877a0162069c0b508290166813904513aa36bc6d880591ef226247d1803f0b2206bc0fc80d31d7a042422f8e7d00b219547bc40d3a06e36bc6d880591ef226247d1859101a6409c0fc80e7208a108429f90ef0c6e18f42e485ad209d) (ReplayFast.packedGroup 6 0x45cc8e584d3179d201e0c184068e5f2b0c5a98bd717961ca45e742bd880e07ac5b48807057a0cf419c872f0dc6260417b8b469303101c0f58b69057a1cbc3f988068e5f0ce419e8309060a0c1c4038b6b183a19944c08ad50e5e090c592498186722dac19e82f706d22ea42a684d302ca057c60786111d963052397cc1d16d64204401853923ba1cac8308f3f14ae41a215ec1eb080e2da440382bd05f21cbc3f98a4720b91cbe0f5840716d2201c15e82f90fe6090c56a42bd83d6101c5b4880713020af437190f50d221fcc2a682df02ce0444061899304862bf4582872f1641264e55e8aad15a21cbe130872e857b201c56a8f5d16d60ccc0d082bd0dc214e434891dc857b3c1487a854d17522c942698351036a09846078c150266051c14282bd0eb21d3a4c0cb69080e27640f5840716d2201c37190f5132606041218980932706044c94b6d8c2e06cc591c35d04712b4e3118fe0900f2db45698339100e2e940c2908110060d6429c8c1295a72db45698ba706ba06141218b22974f1a441b5905d05be201c196818518362e9c332853904c206848428286974714248554b6d95a6303419e86910dbe0dcc87a837105f20d1c4038b6d17460cb429c92589827418436b868d182549660f19220a4af00f40465255867a1b8478250a786ba429a929c33d2175494619e86e106e129ce29c83590d2a29ca927c33905f20dba926c06f038141a61ac9068a497134c2a652478dca0dca3fec7fd0d5d491617b912ea0d70d54835523f865a0684177828aa44b165c0d64ad3830a2b4a407c35d20b91ca619990270cd61ca4407923ea447144c35f52218d1e09843b386d6a43f1a34836c7f91ea1418e355912b0dad29ce0a386db14df418c0bf4a6b81a21cba52bc0c320d9291e1ae8b24946b165c0d54407948e0b7c5358a71244a295c9228a4714d629c42038a73244a295c28482df0a560bbc51a8339243e2054402922284f309e40bd4a47a49620243a9880320c207ac9128a57080e29cc5358a71248e29bc2958a0b209e291c1ad833520ba28d40d08665050e0bfc910524b94d629c49128a5703d6282c2038a73248e29bc9258509215628d419c9222a497142419a82f905ee28d45238261034219948559249a14a0a1a923ca0b066a1b8c3f982f905ee28d4523826103421994143874f0ea64184404923f14ce146c2a58525209d49163f98a6e94d707ac535440783d6282c1998406a4831b7c1b94407a44a295c20381eb2481490e28284c90a81490636f8a7114d709545054a698356166c2cb86d094430be41b94407880e489452b833d0d9e18042e64407a44a299c203881514d629bc52b86e1067a3c1452383530d1e0dc41ae8a210daa188c5344a6b880e20549128a57067a1a442388a46880f07ac50580a7244a295c3c48a6b0dc21b7c5378a710a0e179c225840694d71c840f58a0b244a295c19e837324821b342908a6b204e0be451a524183d6282c9128a57067a0dcc3a8865b05be3c1417c8a47146a09840d08286a47f17b428986c0a47b418484c52398a2643ca91ac30103ee0a1a203c40707de29a2916c3ef080d48960f582511415471e26186630d55465623184c3096907ae8ca81eb246a07ac8ca9239238e29cc91686650cc628d45358519244948b6539922d1ea148e60f5923923291ff637f87fca47706f48a0523984b629c291bc4d32295471e8ca81eb0686471c91ac18f14dd48ce2ff92318bee15f2917c085022548969128a6b22b248b6401906114da48ae1a690f98a6243e2910d2210dad48962698141244a152440a84ef2453201424d92278cb63d42912c4d30a9229b4292868d235b0d3436b519583d6295c19d919514de1a4452383530a56142c34786d7102a20145b48a7124460be48d68a351442420487a86df14e5488e1b9836b0dbe0c3c53990ab1ea2456491151ad86a60b7c17c8b6314691a461ad8690a32b07ac52b833b232a29cc37091c70a3a29c4366865b235a3c1452351ad9822288430d91ad0d1e1b5440b86f906e60b7c35452218d1a29b28cac1eb14ae145c19d922114e21b8c3f98f0506e20b7c17c854d148e0c4451a84d304c2465453552218a2e0cec9108f6306d628848d6830f06b6186c523868f0daa205440291591ea24204911ca6b0cb6473c51a522185be0bdc17c8a47146a1a3c3328fa32155487e75e904f148d48767bc84b488e314ac82741eb83d6060c238521588c6130c34684850f461b5a238d1b508e248545eb921d0fea14741a184d3179e14445e884630a6612f41ac868d0dae2054378921f0da2196c353521f8c1246145e5521d97a2486e299906124330d6487c521589a62f3c8b98bd0a30b0fbc5e651738a660d643469095a12a45624e1c343238d11c60c089c3236a11c48b98bd50a9a1b741ac853917ae0cdc28b91850d7947d628d8548a2e711c48b991f4a3ef02c490a51f597ae0cdc28b86bd100641848338bcca2e711c428e921117962f3428a843507de14e430c9067102a205c40c86f10df21bec2148bd10d1a128c353447188e22f5c32d866523ea198c8fb8b52a0cf14dc1ac906688e3196c1a1851d238e48443688bd5179617745e68515086a0fbc1ac85390c321b6440a87890de2100c8b9846108e2125c5e752178c361b6290ac0ab0051484e13482a6a42302d430491d4a41f)) (q (ReplayFast.packedGroup 6 0x1064446c17719ad106627684ff0082106401e803f040a10040bb8cd319ba18fc07f8adf1306021c56681cb078a335466d85b9160a0712385c4ff09da3144020803f007a10645a385ad0e162e9444683e922a922366438c9509da13ec64f849908ee2b62385cc871916325418584ed063213ec65282ab093e303a2b8c70b005e2b5c2d68b6900260054185831d04360c4c0e981d903ba323c645888d038a16442b84ad782ea039411981d3191d2a8608989828e170764385807b174e08145b4830b063a086c27f817309da13ec0ba90e10092164420c81dd154206ac24f81d31a5233546a0840108fe2b62550c1d31a491c2e0ee802f0b5a03dc1028b6900260054185831d04360c4c11881c51542164438585718ae21d22550c23100f61eee185831d043613fc2768417021a00141ff89828e1708c42d6801502e605d4870859122461d2c6598d4d0802123c385474b863213ec3da8c0c805f2da4009801506160c7410d84ff09ea0c4c276831909f61eec550823915ae07640ee888d005e345c3a58d5a911b0c6427d8c8b19261d2e2c885b30f6a304a017c4ed09fe2da427a84fb0f760c741898aa104722b5c0ec81dd005e106400980150616086c07b888d174a08144c1874b218e35823a5c205141a18ec38787df0e96306a56dc7dd21b6440a446c5a306f208142e885b315b6340c6a685910b061c3c200857d0fae223432686ec95b716cc18c84fb1e821ed456d8591182715f4606c1ab0cb12b6e6838ceb1a3a10042588ada805f004c00a831909f601346458d030b66163c3da857d0cb2455401783c31a1636bc0024ad7863a0c4c550823909da13d427f84fb0f762da400980150616086c18c8c0d182631441028c1d070e2b5c0eb8c630b66163c7a087b50afa316463f8659005e31ac63784b1083e2b9260ecc1318a20814185831d04362da41898aa1047a303431d84ff09da05d420c8c670e1e10043ef8a0d0e96037c60dc22101ce060c12f4c1396d202140ba831d06262a8406f823c981f11fc1418ab2981b328c63d803d18392b5e56b804d0082316a56bcc67007e341a550caa1181e2f445d34aa1981e2a8464581cb18252a8627684ff16d2010420c830b063a086c6078c1b168e01045508ad71a0d2a8602081cb154210046064c1b9a2e072c60d4d6581ca3322607cb690092303c6518c1d82ee339260dcbd11a79303e27684ff02ea05cc870841916d200fc185831d0436303c62881d318272f446474c0f840a303c56bc40115432a843118ad6981f319c0e98c0d9a522f462d981c4968f2f3c5a38ca0979f07fc1028d12979b2f3411382231a792f3627f84f509da13ec657822519912f2e0ba80e4975705cc0ba8baa96d7323c0e5881319152da65b5830b063a086c0b9817516d208041028bab19152da65b5830b063a086c27f84ed16d210645d2888e975706b40cb85650051223e0b98175111e22440144ba5974a0ffc1fd8c94974b326c2008d6496d30c2c18e821b16d205cc0ba90e1174a2ea61f38ba7974e072c0ec8c5e974f33fc0e98c5a974b05d40b9837f0052159c27f84ed174d2dae185831d04362da40b981751a722dac014819717492e9e20b83a496d70c2c18e821b16d234e45b58ba58396344a5b5c56503592da627f817309da05d40cc802906fe159420c8b6919422dac0d68d1296d70dfc6b581ff11220ff46c94b6989da13fc1bf841916d213b427f837f083208044488b6b192a0fec64d4b6b86fe2daa5b4c56506fe2da4102889116d710041ff8d6496d306b4645488582e605d4442888300512d1e1008c8a8f6f14841a087b683570a740d54b058c5243622fac5f50bfa15f257ec52b0a161bc2568c1ef047919d61bf8383082117ee283922c8be717ec2f9857c8cdf19bc33a857c958715ac2af86808d8b1b141f54a6f831a1cbe0c28966880f0f141e98e08857b0d6453741eb857a101c0f591b4847f4294145423b847e0c4411d45038a0e470c87941eb857a101c0f5872f03062b0c57e85030a362f2c28e8bd70a322f3c2f680a706662b44401880b101a1e3437e817b179a14dc1f7876308e6102257ec18315862c145a38afd04aa2f5257ec183234e2f5c57e8bd0968f060c2698bcf17a2118c28a853306b21a3436b8815230a1bc2582c18317962c145eb8ac306662d1c8d3818317aa09545614b4783060d645e88533097a134c5e7851108c61a3436b8815102e1c8437890b30df20fb48f98b93168e1a9a5a9c60108212d1e5e785110cb619a45a9834104d20a9c15286d1025204f42cb817b074e027c2094b0583062f445618afd95a2486c4014ad58a664862568c5170666060c35e8ad1215647e45a94ad18306134c8ac8bce957b118c3b14aad8d0a0b5252bc0c302fd1c7638e8238948f1b5c89582ed17552766346919493271ebc40291588e5f101c15e872f13260bd429c818317ae2e4c8278815102e20148598f5123e647e24c9c72f057a101c17a8183172614745e8853906822f342e686dd0a9a42ec3db91f30c022f3c8598bcb0a22118c1f784e2900f1b742e6472f857a101c403872e93031a3423183ef0a1a446436b480783062d4c8f588070b991eae28881330cd2130c23184850f561bfc91f48078dba15342698bcf0a2219a48f1472f857a101c0f5880716a62f5c4c0851b0a321cba4c0cbd106b2) (ReplayFast.packedGroup 6 0x34b207bc4ff09ea13b427d83bb193e024e0e5915c811f024407b4055812203dc189831d029208dc27f80930616024410a805500a600bc27681ab03e6104c0bc83fd043e023c0ff8acd010e1d22047c0ff19fe1f9c65685ab0842023c11191c4843f05cc0ba8029111e087c48e41f386260c7411b81ab02e605d40208aa1005215d40f986351799087e0ff8421195907ce5d488a4835705cc0ba83c502f2010455080290aea461c5e68883115607fc3e841799a0e32dc69481ff0842088c5514149829200bc185831d01220854029858b0e96156c321912121fd052618e8313190d03de64781cb1915024e049830b063a024410a802f09fe13b41bf841306262f2c2ad823881270c2c18e8091042a00bc27f84ed06fe104c02a8313046e03dc0a4855b1799024602a8053005e13fc18e8173062613b40ba819721c200fc2098aa100520244049823701ee05245e686430c59052645488ad07fa108465b40f7991e3214074c421044622b2049c05502ea05cc87084ff09da104c0cb8053007e00a4048802f012632541e290ad011607aa049c17502e6065c01f802921c2165c0498d29007e03a40d7829b111903a60e88d4c812703fc1fe83c51062022c48840918702014c1858313193235841fe885d02ee060c66d88ef02c20daa02acd311936072c0e880051aa601640bb8cdc80a70c7418981750126014c6378d7701ee01546cb8091047234c40728225021a32fc2138996812316cc02a831d062607140f9823c80ab3b1c017405381d2087c0298093005e05e40a481ab07fa326402a80908357358420f84211ade32dc2ea86430b5a18bc11981d31a51052602980e9043e05e41fc8093005e13fc18e8173061613d427684fb02ea438410a855b0292107c0d540918122326210fc17302ea30348708c1c82f303a4049817919320f3407b802f043e167c2d1918b1945087e02b89e882f3024c02983fd02f2087c0748d61079a03dc01782670c86097a133c02f0b1627ac086874b0b8d087e01786370c7a1fc46b7417981d2014c1fc8093005e0c740b9830b02ea438410a855b02f23c9c31e81ab83b2345a0bcc17502e6438427f84f509da13ec0a4864902ea05cc87083cd02f207fc690417982ea05cc870837f09ea13b44498acf00520f8c1ce854715c6076457384c91a1d03a602983f9012600bc18e8173061605d46288c6b07fa319c870821518b6156c0ff8c7b0c7a107c6528ae880a700bc049817302ea014c62881ab18b643846338ec718d60f1401a80ff02ea31ec31e841f0b4603a40bc8c530f361e6407290b90fc2088410f91028357014c628809318d600bc18e830b033e07fc10a81d7174e318c7a087b518b231fc2588ec715ca107c63d40a98b1602a2029c09309fe05cc27a84ed09f605d402983cd07a63584870814983b24572054c64321f5014e07b802f0126162c0b9817500a6326402b81d303b2323c64590e11836307464a86370c860ec4048c41f194501562108ad71909014e0ec802d01ee024c27f84f509da13ec029915d00ae0774408805480a7014c07b802f0126162c054817502e643846b0802d03a607746968d4f0b6607143b78f4100b2306c11082af19e6336c31b8090815300b407b80571022014c07b802f03ba015c0ba817321c200b40a481ab0152099c7b383b313ae34a2133c41f08423b1c27f831d09ea0c4c27684fb02ea08e46b240a980ae05d40b990e1005a162c2d981c50ede3d0460d8221055e18dc321825f0b6a107c054809119f1097e6d78d6e8357015c88d414980ae05d40b990e1005a35340e98d25029246920bcc63d083e11620a4d0b90e12440c20c855119660ecc118841f1ab5014e01680f7005e024c2c584ff02e613b40ba81f503fe014c38187010e0a42e4880879d03ba015487084130ab605d40b990e1175601240a4863d08b2107c6a78d6119b606ac4b48d86829335bc0548d5b12d206ac6da405589fe13d427684fb22ba340c02b8ba71e821ed467587b91a39014e049814900ae01540298d2d19e63d040a6c1dd1a9d052601680f700f902a668b8d5b00b23392049d0c716510246029811700fa1c0c380870521721c248d5874722060e44054814d0292097c2aa855708f611cc0998093012205e4299834b04ce1d92669c5c7194b19246404b29994a317c6378c51005e162c27f831d02e60c4c27684fb02ea07445d38c6321c201641ee841318ce315c24c8c7307fa11dc763823918f608945944ca5805e162c27f817309da13ec0ba80f703a607745d38c8f1a623494870805907ba104c694849919aa34d41fe84770226277a64fcd311a5233fc1fe81ff1599321e11c8bca983b00b40198c94983716cc2e34c13959606145044c0fa19a1832606c031005a322a07bc10501ee326a0f9c113215903a604780e9084e07ca5d2c5d522452da61678698960b069410a490190e2060c4804adfa35e2a860b9817523011d2e18e831302ea16b42d9823901c91c2e017858b0b9500be5b4802f19421c2c01e8c768e9303fc1fe8982807b00f40bb8ce08e1700bc185831d04362da4009801503b2344c2c884ff063a0c4c0e981dd1a72355c2d981c50e9615f42ed82310e9115c60ec8c768833023c07480a8805f0c2c18e821b16d200bc2b8870b040a13fc2768419082e31bc1ff80ff154110663858041007a)))) (q (q (q (ReplayFast.packedGroup 6 0x97e18e83130b1616cc3b781c505ee171c76385cb04be022c89a823c81ff0ef407f422b906a060443840ff848203fc856821d8212014a07fc241043a022c0448aa10b1605d407f8052843b162c0ad8167063a0c4c18c871505ba08740428aa115be41e43218237072208ac6968d3501d634a210ec21d011909060b3815b01060194034806b063a0c4c18c858b1d8e1c5412082dd072208ac6a28caf1a5a34f4213845c8457155c65d8d8b1b0635ec11582bb09562c222abc4f509fe13b427d85571b6e332415d84b102fa293a2abc5511986333c25482bb1612188c5db45518456109c4008a2487230c74189824119ea32a46778cf319f233ec253822b072111ce23f8b2e81ef084407b421d8076014a0d5c17302ea06aa07fc5c7226e181405b40eb878e07aa017c02f1b2503a601d808c805f03a410e802f007b0f9c0f5402f81d6331c0178d7f084203a410e803d1a260c2c18c83cb1b4244341668dab055633841418a39118205f407f806719ed00be10e802f1942011c07483db00d611ca074c0eb007a00bc650831d0616085c08880e8843b00f4689802f194213fc27684110ae20c7418581750076085c05f40eb807a344c0178ca1063a0c2c10b80e9021215c2074c4ff09da05d405e80b7008e104201ec02f194213fc0b984ed02ea011401e8d3901d64384208913701d2042410e40e9805e32840ba804502e603ac0cb8029070235fc01e8d39063a0c4c663823701d103ae075874b19ed03ae2ab8d7f01d600f469c831d062605142a88cc7084208dc07a870b223d154603285508e9700f469c806704391c2e18e8313018610841118079046e020458e455780d6154663b803d0aa103ae0758c77079a0f5c6bf8da10b220f72075c0eb078600bc650804506160c640358d7f078a0f2c6b58da10b220b348b481af07c3059c15340eb805e3284022819702e605d48708029070235ac1e28d7e807b00bc6508045007a01bc034807700e6331c63b8d7f084216440d785b301d60f840ee8d5687c3164467b8d7f09da13ec02c829d1b6233846d5849b1b4212a423c8c3081d700bc65084ff008a13b42088111226d00f601e817502e6065c0178ca1008a00a41c08d7f198e10844318565154206bc3b781831d7a23d201ec02f194205d40228173032e00a41c08d7f0aca2a8411881af1b4e1dbc20f8ebd029100be04f803d198e03ac017821d83a631da075cd3900de014a017c03d198e027c017403d8e1631dc01e84230842369c6bf85b700d60f8486c403d8e1631dc07584ff09da027c20b831d061600f403580671afe33dc3a58d6b0eca155c10e8f3107ca3a5c6d0476581021fba3a5c3fd078a27740408c00807b1c2c63b84ff09da027c20b817302ea1d2c6b583fd123a00f23a5c09f063a05cc185817501fe438448e821d014e224a01ec91f007a00a2385c0eb018613fc276809f082e0c74185807b0aa2014c10d810d00ee1d2c6bf455183a634e2239caa121b1097e385810f00a6003420c830b063a086c1a5870b09fe13b420b831304be11cc034806b046e2dac2a88765198e0ffc10289828ecb10846bf8d2d07fe088c4ca474b8842155a239c053001a0c2c18e821b08e6204c5a3425f88320c2c18e821b0696364c64d820504bd1c2e20c831d0616014c10d806500de1c2a017c065005d1d2607380e08e8f0034072470b80a600345b58053001a11cc4098bce8e13061452c462f80de039220cc4190c8618ba382c51723a11c0e0e98d488e03074c69e462f863a0c4c029806f04720194316c11301c116d621184211b05156e42f88f1031224ba2abc985014e27722aac4ff09ea13b427d8cbf1992107c65d44198c860c741898053069608f420c8069021a15442aa8991030625822aac4ff09ea13b427d824912ce03443118cc88aa3265c12489c688330c743218313047a0d2c2a88159021a074c5e68caf1a7a106469845518696014c27a84ed00fe059c2a481f383e6063c0c1897288e705641a58053001a076423988131916344c03787ba88f70774692415980a600340ac8c5300de0c2c18e847b043611ca23dc05302b2314c038806f00da162c62f831d06263b1c63d8239044a11ec2d78cd288f7316462f8c6b06260c6463f82dd09620aec584447390262e9a20cc423132d0566029815918d601d462c807718be088c18980c3063a08dc20c415980a605640398c5901860d2c637810d0842444a20cc0c30696042c0be896082b3106463983ab0186014c03c8c5102ee056462b4419818631441a58053001a042c20c807318be2e9c0e8817718c63a3462b441998b205f425489708723109c598434b80a6040407d80f118a20194642429b830a2122133c823030620ba12fc97f043f060c4af41f394de27320d5c5650ace00a20bccebd0edd014e0178ec700a50526431818311e903de01f8baa811f0f140f540558116172a029c31d062601542d98053038a08f40ba80df0116023a049c1851209024632485c6811f01542d9870a80ab052418e802f062608dc02a8bcd0baa463202ac08f06260c7411b80550616024410a8053012615bc44181ff014e342c4538ed121fd024e02a809100a603fc07b83c309fe13d427684fb0776024a07fc17302ea0dfc020802881ef023c18e80550616024410a805309fe13d427684fb082603dc1f080938126) (ReplayFast.packedGroup 6 0x15d43154d4d8a6214d461b4c8f8a62323a114c2610451352684b91b8885b0fbc21b842c99a704cc6694d458c322cca69ec26d05ad34e619d837084531a3c1144d358c021b22698c309195d34b633086670ab934a60998669051134962d8857c99ef196c67b4d2188c6120a68ec2e9169d1bd61a986952276155a097c12b025e1bd2607c593181d345e10a859719f5344e0de82369a1f09b41904d0b83d2421c683c2171a0701143804cff82a247a267dc03f035d33e6401908099ef067c1434cf5a102424c87c4cf18f8e0862677c58d0b8e15ac33e4ceb8b220862672d08f0e5933862d9885c99bb157c33e4cdb8a2e335e8be91fe8f8f01343e34cd58b1a19f2669c7230511333e10d82171993011422f4cc78042004c05c4cc398c61baa65fc04500860a8a5e5c68f179532ce33b8141196632a265dc35d092932de1a69098996706ac1544caf847a08e40379134995b306c11c4ca9868219dc29086d0994b1d0c01f82a2994715ac2e34ca1867244ba64fc5ed1855326e2c8858d0551326603484a0992b0e648644c6f8336066411c4743854631bc0d642078e86081a649c0652269323e34a86da99171ad48bf4c878ad21832642c53520a532060218045055131fe11e82370b721dba32ec65d0dd931ee7bc84b298ef31bc72082a298e7200c8af4c6f8546166c1534c67866a457a631c5230c021b4262fd0610ae108a61a790610eb208a40e34ae78db6188c5734c5b808e451a62cc51f0821315e34984630986051c25a4c538dfa206a628c53522ed30c60328069046d30760a9923a981b0ea4767804704292f3e2b685730c552f3630c8be897971a345e14bb786a648f25d5c26905a5087610e82149753200c830855696d719ec1524b478b5e1a62594c35721f12c9e7c58e0503b63cea574c23d046e16e4572c0690edd069e2ff81a695c7144c1ff86be95bf09ac08d82a295bb0cac35e4ad783d20d0430186d1053a085a114c2290da92b3e0a082a8959b181410c46cf8c021b3a550c535232529be023849893d30194036816a93af13949074995861e2c9a4c2c0650119260e0b8816d00ce0232114c30104520afa4b4c17304d641da4a8c4bd02dd029691c87690149253e84b8f50834b069489c492f8a3e204248ec3990829029628985ed014924462ea8216829f0c5c184831d029d22ae15282a7009206b2454c94f12a215f2453c5e515b9229628f83990fde125a447c3ef17d122360a0880090df08e442e823c829f42240a7832090bf011440947b580de1ed242ec06f0edd173e2b185ce8fe30cfc3f84849808e0ea241ac069038120461cc841090030e6426a849c8fe3085c146c28d0641029605284372459176e0f685da8fdf13dc20847e78bc6488a3e8c1e90e4d069e19f81a70f7707a410b47b98c4e18a42be479d86a647ba3b2c32d24691d2e28e92108e270d5c90b448f8a4e123a2fdc4330bf51c2e1e68dae872b00dc1ca446786fa119a1f8c37b07e115c629c85708aaf0d4c2ab4703806e25a2380c591035d1966213863b0b46089c2e886248363165c0d844198b321062316c04d0e2517261f387ee8b6b01347b4457186b21b5a2adc341028219dc15345578a6241922a3c51b0a8d155618884bf860a085a24ac6df2189123e25f907c88f708e411e809523991176195915e858b182436741b1808a08440d842c3858a0bfc1614419809612521a5cdcd0396372a07bc17302ea03da18cc59323050c4e30c8b0685cf01b40aa426780da0392120c18317bd08ae05a860a843b181405c4159803a44b20a6c64920e103de0cb8045005101e600690ac80ef00bc016cec7043a06ac07b8159045600b40ee8d5a805b03dc10e81ab02b208ac029824100ee053403c82e700de099c213802c85cf16bc2c5848e84cf0774659402d8b4603dc10e81ab02b208ac133802d00a601441a589e884cf0774649422b80f2162c10e81ab00a600340d791bf08320bcc34d407980f203dc10e81ab02b2014c039807500da3b1c38082670456074c696426783a632ba115c05300da0c4c039831d046e0d2c2138bcd0216265a03cc21d0356014c07b831d062608ac2d885b30b5a01e411c862c8483074c23d422b843a06ac029800d1026162c0d7801d01ee0564189831904560b5c12085c70c921c0a120c31d062601bc0e18ec7047908ae0cb858b063213ec14e86592462171a0d5c0450355087607b8ba70b6608740488c80843b03dc5d381d90b663484048c58b012103fe05b800d226903de07f831d0626155c07b806500d208dc03f821d19e232cc69280f102fa088c4b0421d81ee01fc07f83190626155c03482d300ca0c2c1b58241043a05f4078896705ce259210ec1d1195d06ae2cb82110359052634b82d681ef014c01d81ab15420c4c07f830b06d605cc27a84ed02ea0524014822b011a172410e86490c86152c1dd855b01ee15542da84271b2d08ae1f4822a82930c4c07f830b06d60e0422e8267011607ac07b8571075a05222b8c57110dd024e0c180928ae3060c47f40f781fe03dc6a7455780ce014c01d81ab15420c4c07f830b06d6057411585ca872321640c78874845705cc27a84ed02ea022c2a481f3072208ac014825f830221d207bc4ff09ea13b427d805303ae03dc8ae424183a233ba07fc24104be03fa22ec181031621621c8c18d03e5)) (q (ReplayFast.packedGroup 6 0x31560248e8a8cbb19743b64b0983a6352a046c3c3011a2c247988c5518ef31dc1e683c91acd31de63883c518d1315604683c316123cc46928c6d23de358a584c08d1a4a0f0c18f830d062a0f8431691c50b6616b42e691bd0472038462a8b091a5d315618f8315047231dc6388c7d18c231541128cb098ef0f340e98d329613074c63643e189fa13ac20981ab0821023601f8701011a01fc69283e11ad20c54359830d0d620c6c0b381630b220dac15391dd0cf50f860468069070e16748e28c77161201940338cb507c12c2669983cb1a6e059c58443e187860c5418f8237063632ac66083cb198a059c38a85ad05a60f8265acc77011a471403f8315063e01940348237044632c465a84270b5a366265ac99704b2074458882f91aa932c621080f5132d31de692808d238a01fc18a831f00ca01a411b8d79197a34bc11180f5132e16b42118d8496130c3418d8d371a56058c88682a687c30f8465881d119690f861f08d271a8e34fc25882b7044e2c221f0c55103a23572046c03f1a4a02341bf85650ada06bc1e1830d063635a48aa83e0811b0c3418d808d1afa47e43e3408d878600fc0469211003e3494186831b032e35a40b1816719b247dc63b81a899b300fc1e18d2509fa0c7c04692111ad2059c0b1815d062a027406c92151cfe485c66c83c51a5e07446a84cd9992e05dc66c52179aaa07446995211807e0c6c27c8197005248446bec3c3007e0234692831f061a35a43168f31237a17326b4cd69242e35f41e28d90a42f0f441e38d789ad3358c6b383cb1ad1485618f830d035206bc2cb821aa42305740b18126a3f344341f0c16307c11cfe0ca864f0576157439f81ba9a4b065c2c88d24a3e7434416e47838d661e0a2ddc6b30b761a5a8f7c3d31af10af629c82bc9a4b1ad435983811a4947ae2009102a3c71a3458448dd8d1a23725a3c6b3168d1246248867aa3bb134c4e6c72f1b4e25cc0c189cc903b152440e51d18abe1a5a8e2c6b50d66065c1bf859d0af9396e19e91c49993080472d4001878a0fec2c183b30002440a593c29d1991073659381d5039a37ca894c5ab22512b6e200803515b61c3a8e7c3ad17d947360028fcf1db70a0c76d51cb902a20143825059a12646b26c1cd83171903a682c80e883b7076c6f68e0d039a37fa0edd1cb03b6075479a51cb9e8a073c7c351c58dc21b3285ac5170a8242d47a851c385f2491a8dac26905ea473a8d5c7f915b9469619d8690a3270cf436f86cea31b1a3481a518b834200128c3c5b122a1461629e82c58dd60b123b3c1e30ece1c4a8c1c06f17a146061ac817ea2ff1a3425c4c578a66315a720c3511c8135362958d4c95430d5c5505177863a01dc2ee830b043500c601880049e7f14e479f447b98de11ea8bac531242945a61a99220895f0d6425743b1878a0ec2523c34d148d09c60b98270a2c30a9474882a2a24314f4890515d860a0b5a89bc557148942160c79084a25b005c00680bea243024c0c78858a23f16641d44103820603cc6eb40ed9c6e03b475a5059802e003405b4849881e21226ead059223e04146ea511fa0b23aba88dc3410da1444e2f68e70a1ff072c0ec8dfaa12f065c84b41a5867e085c0d2821aa1f706fc34b50f3802209ac09d87428ca711ac32950e188d6055286cc6031951425e0cd82169ebb3d7412c9096a19b275420a4e7fa49a07c473f4f65840207fc73843a19e620e847b285990551164e2c991610c2543262c685910549431e2c783a69e4b1a4c7924f33898a13245454db7820e36da6f5c523082119e633c8dfd039637aa33cc1d903a63cca1d2c499093619e41d250c5997e02fa856c0b30051194e1358652a14b0bd483750998b2e3c02793c185031e3c9a150cf310541425e4af82511eb90a8624c82a1092d19c6338849aa11f1e942405085830a215283ec0bf02251c260c78708a0f30cfc8ba48498b2a21227b4c26b0555269617889a49da33b447b450719392198c4e8465580d6195214ac0a1014e25aa146c295051941961358137024d3b2e2c88714975701b40378baa8e5f06340c7872e9d2f3b2c74b505981de03d47174e979d2e2a7c12989909d97096476550538ad6157c33d4b6b832e06745b550078b860ea25b5c5790ace2daa7b4ca1f048628227aeca0904a6259a4d2c2eb14890d3e1a789a49e4f131452f4ed1849209445014ecb849209444bc4e978496090c4bf4e8d803200340a14e418a66051c0bf4dcd849a09545534b6385c62d8a51ac62d146a372e34184149b8f424c35f4db184c235ba6bfc1a11e9135866bf8d61171d35fe3328d7e85cf36c41734db7820203ec6e34db5801e003406f4db1803e006406e442d8a6a03242164daf865e144480341c1838220d403981689aef35dc82c4dab83162ffa6d3c18b030229826d0d12b0d59365e0c08a2a9b270bdc1b94d8b828e1bd26c3c2e306ae2d8a647c353191d360e0d08af49aff198c5c04289864a0a221a4c145069135ee19586be9aef0cc41144d6f83c60cb41814c9f8a2642aa216c62308591b0619886c0914f229c6168af70bce313a453cc9f0bc6229a64fcc9f15e90b161a182c49ad70d0c1904d658b2e182a6abc5dd1aad35863348c449ab70d0c3048ccf1df9355e66786ca9a3b355c68e8b5c9aaf0bb41728b9c9aa7098414342718d6609c41904d4f8ade) (ReplayFast.packedGroup 6 0xdfc1c2852109311c36331870c8e7b09a417982a68e1b1994463470b879207aa383c707031a097a383c839030a208a381d061211917c6876854088e710cc47a439187060dfc5a942598d1215642a686e307020dfc1f5839110b20964045882287231a242a683910c9211cc371801d00461c0c06f85f111ea23bc41788ff086e031c3468eb48e0715641d7c38106fe0eba344c5650ada171a33ac2611b1519763348eec8cb3060441c46398d621b9a307c35d222917c60c581831045177e0e88f988b3f0f0c2ac459d83fe39e22acc56d0aca172a2a9c9430cd2234a1dbc73d076d124e051889088e7146c33a44598ada15942e243e1a0c22a821d9caa112610ec629a8930875f022c1f543918ada15dc34b42cb8596247c2258932859710cc21f8922858f11fc1cb423194fa060c5f041a585960b1a0acc55f0ad2183a06ac6772369024e24c91f10935023679880b50c5901f6222870880a342dc2a0403d8a32152201ac37306d60cf4372403381260e42001c51d1cb5000600180331b2200048e287c7007a355414e8d9b0d3e00d201ec6a3006b16bc6ce4033806600041f38033006a00043e3862d1e62275401e8141061a0c6c153910d0b9a181465a8d590d46368a01ec00113aa3cc4019859d09f20dd462a8167077100ce019803d1a4a00048e285b300a100f60198d2518d900ce00080330b664712019c001238a00f4019863d0b5a31f2019c03d0c7a00cc00085ad238900f60468001238a00f42d6803503a634ec69f81ab0e16324201ec31f062a31842d6823918fa107c1128b1d0b822cd201ac001006a47142cf808d1a4a16b42d9863f007a31b463e8c610ba2107c11291991ecd017627984eb103900d62ee80351a4a0004316831f061a086c8e2808d0b5a16cc2e08f31016a017408289d280bb00cc20f805183a634ba01ac00300024714692863f0b5a16bc2d9803303a634bc69b841f195630e2019c1d31a7d000e00083e3011a07aa000cd2500a200046b1803300060f8404681970b2201746c0858307f6440c3b887db006a07d402b8d8500fa18dc88240578c7246a201ac0011ac6000c02e8d8107f60144019808d0b06440c3b6859106ee1ad435981971e5e204c00a857d0b6600d46978d8903aa0a746a8405180060f84000808d0d6a0c7c359830d032e16446928d6318da3c0c02b805d1b02086c1fd807d1b0a30042a9805080fb1ad435985ad0afa248c3238d8e80bb000469283e1034a19246c740578002349400183e10c6e18fc0d28d8080a3108c65e40358b3e16b42d785b31b0a363469785d10c9e06543764003800234946bc400180020f842c88cb10b22000402883e1011a1ad418f86b3062a13ac27c81971b2a000c6cc85a30ba2015c2be85af0b6636746998035193a08e411281d303a231c46aa855306ea01646608d9b19be127c2138472806b06542c18379006a1db488086ed0d1244a202bc015102600046ca80031b3217442d180510b060f841bc808d063e0c3427586b109f2086c02b8d5500b22c9c66f849f1b3611fc3818943103e197202bc01d063e0c540ee81d118e234cc2a9823d17a1000e00080030c8e367a001c6b52261000602883e1011a1ad4359819700ae16442d6857d002a204c001862b002a0c7c18686370c8e086c02e83fb000233441188b090766320a02ec6471b65000e35a86b10c86182a000c58300ba108407a845907621e6c3cc8003092642e4880870d000203542ac82430be1015e0ac83af00ae36a43248dba80af0564028808d0b060fec2ef8c7d00ae00cc88187770e0e041403e45df80a20fec2ee83af02b20f8431b808d0d6a0c7c359830d032e16447818c010842332c10d8553807e0ece0849138875f056402883e10d6a1acc0cb81a51b520fec2c8863f124615f42d78db90d1a30a20acc3e102b201420d2c6b50d6235920acc41f0b46023435a86b3032e16441d9857d02b2247c1fd83fd0bbe18dc0d28659038a08842a983af0d1a1e0c015455387f600540d7808d0d661ac43bd877d21721c6431285530f0236b4778867b1e0e32223c0c6b1127202343818663191205044934659863e0c5469d8239044a22b22efc63d12650ece2c8841f0d6a1ac42d983b30c16196418f83150472177a32cc3fb0c72307a2efcd3b0c7a089459a43b38b66164404686b5063e1acc18a81970c6e170460083fb07fa069469d8239044a2c720d2c1ab194d01461f086b50d6216440288d6d0c1619246ba40519ace1ad402886370c7244c46b840519ace06946b8841f034a35c42d186590b22359c1f0808d0d6a1acc0cb8c010bbe0ffc3f48c970f0202541d9805100ae31a408480de834b19642ee85910d6a0c7c359830d032e16b42be8015035a086c2c881970d661ad42d6857d002a06bc0d682311a560f8418f81d318d204240d245df8b220f8404686b50d66065c60085df0b3e16b42d98d711a5617448c845df8d6a1acc358857d02b224e449985df1aea191c6b885a30c4a08841128bd11a55300660f8c01123e17042be46599ace023465c8421198a19643be4cc580ba1acc1d9859f0b4e1a5c6b946598d6a1c6432c8d710b5a18ac3238d74996b1f540154cb18d6a1ac4658860a806b00d48f54cb18c92367a653c649194d32261fd83fd19c606ac6444cab894e351a212c4250ec52da635985bd16d1))) (q (q (ReplayFast.packedGroup 6 0x542cb8ba481ef005407b8052859305c4164816a870b0e141d78e6f07f6399a1d7c3ff08023fca1c2d02f1cf20ff47ff42418e12090453d425f830a063c50442598d1a291a00ac559002a09641d940158ae615941d780150ae623fc47a825904be15b42bb84bd09aa1a5c47c868d084a11cc21f88e312160e143744573802a167c47545058f4e1e2a212c53108c614142a087c120c21eb436984250965159600a882f030221622a9c6630a1e45d2249c7b721b21baa14dc4b11b7d072622885f10e2500ce0ec8c7c804f0cdc0bd40238a561c4a00ec35d2141005600a833b006615b4348801d06ba07a4437401d804e097c00a833b0d22072400e802301ca21a42b685770d3200cc14d818510a6188c3478ebe839300742b681c90aee1a64019829b030a214c431868f0c46088c7d244918be211c21c0c6190ed50dfe1bf8f4503ba37b21bfc1d703b23832165c3570ecd05e633290b4802b15941c080150aee0dfc0bc85590596022c1f584bd09aa1a248c9867b035a124c19c84912249124e013825f0a16124c3488323119a154c35e88090df21abc1778185109d124e2b685770d2e00743b788b50aca15dc33d85530ee21162165c0270e0d08d606f913c82f315643448179002a008c05f82cb075d05e611a86df002a05e42b281ad000a005401180bf1cee07fc2498826846b005401180bf02f20f0c11a83e91e0600142e285730aca184c0eb857a8b8b15b42b2857706fe0bdc17c81610d3219f424e8553116a40ea2bdc03306fe3f2c7318fcd1f62161456d423582f208d400a8023017e36da117c22f03490b2e1f4811282f3009c12f8179106220cc226891e82f305e41f48881022505e61e1802704be00540118179067a0b2c2bd86df017e043c00e802321ea03920bcc5730aca184c1bf838107d63c0c1e1802704be00cc2bd870d02f217142198891112a107c1008f58912b08047b84179806615b41c0801d2082406c7b7841f112a06840e588c302f23e722bdc2cb0c6e15ec2b985650aee20c4600844d106524160008d111a1211d468d48318866110441848ad8002080400245c59272247c2f68894804f009c37185c484b3135c12c4551863e22b2013c919116a009c482801d02aa15b42bb86970f2e154248cd255120b241449c8863125a09648b984d3124d24162e2856d0aee1a5c47788b511c523be17b87f291c700cc1c0903f20ae107c81645c584b215b42b284d70b89104e05a84128aa300742b681c900460394019838120ae40b47958ec50aa23eb2420d0ff000900ce019825f04b2135c2ac48239e5a074c6f147e986ca3f4a11ac023002a02e442088310ae615944138613014e444a019c8230ab215b42b98bcf0c6a238c11a80330c8e1fa489048e38ada15cc31a88e306ba4482471c0330ada15cc31a810f002a008c05f801d03d231fc89088dd85ee3d8a440c015004602fa434c18510c51c3625e83ae89230c3c82e438389220a8a1b6c33906d900ce5e7838306fe0e143868c59082a061404f853d0ae615b431a8033101e2204434884f1a9236ba469cdc720d11c365e786450bba0e1438688cd830a2202386c705030a4484401837305ee418423888528aa71c342a948c79e0a1a6a45ac68f11b922b600082169153000418f830d042d208e0c28822913709a43a14823831a208a43ac08b0221207e2a091790f8520767bf81cb1f551fa600a8023011634e483e447388e623ba12fc3b304be24123e4c43507de3d7a3bbc0010f910ece1b1803287631444334907e87230d0c30186ca870b148c1c8425f903e0ecc1c0837f04be05840b2877684bf0ec440e87e9119a097c2b68565003a00540d781c5070a21d476b81cb1da921d62b285770cfa1a0429088398dbe180c92943b1903a20e21c2c37f070a196c332866912b20ec449f48399136090c45a43b387662564920881f8aee15942b685731152207412688b487671fa44668517103a22d4855880320c20eca40ec81d0fd2233412f881f12b2199484088090ea6304491f889a903f20743cb47bb8c061eea40ec565002a1fa40d788cd065e097c40e89590a2e19948408809101a1d4c37e923f02f6226c04f90de903b15942b686df0b8d1fa619c8691003a15b440781c5116a0be42bb88e3036a1a64175868f1f111e6e37283708f071b7c3db47778b3e0fac48c436d85e60db239ec3390e79097e12f80328cb30aec7e243b18a42127a12fc25f0cb21ddc1d847818d1a1df68488570876325642b280150aee0ec43488ebd0676233433e81af113619941778d7e876315b400e857711c61a643b7868f05d60ec47c4880f036a22d23bbc9590ada159400e80150aee059c17c82f7119a19f4471876f035e199422c86990d1e1dc60ec8e4688b33cdc0e98dee84bf097c32c856d0aca007400a8577067a1b7c65d8f05116a238c0e48a2106e606bc34c8167036a1a3c79c81d91c050ec64ac85650aee233433e866505ca3f8a12fc3b104be20e21d8c5770aca15b42b988a90cb212f40948771127e04cc46682f9101e22d422c808b0762251c0b4871308c61a340a2921c8ee315942b6865909aa171232cc0330ee221d409485650aee0dfc32c8275026624fc33e849c8cb3167c48c88cd05f219623b8c1290ee224fc099859f123221d43bb86598cb21dee04581708eef233417c80328ee3) (ReplayFast.packedGroup 6 0x65c33c46878cca1a1a11ac077211208d434e836903b715d42b38199032e0aac0ed469d86720dcc17b87b9110e1d9c0cc819b039609540ec8243119e37fc34e889e8ecf22ec2b78199033615e40cb82550486233c3b3889e8f730dcc17b87130dda06842b78199033615e40cb866511ce0954121877111721d9e11c87670d321a3c6f847678332065c0e986431e691c4e2b385790cfa06640cb84598e26116211ac077211208d419c856f0ace1ee41b48055104a20ac2b38579032e19f40d087671efd1ee63dc882b05de0dcc2ba85670332065c1558f4503963e1a3dcc56f0ace015211ac0130042039c05b80e70036008411a477f8026006c01080b700a500b60cd819d0676425c01683208ee3233c332895a8edb232c33289548ecf20f4332882a8ec318241a190968e774214480471383b2072c700421d8676004c0cd81970042087484b470f81ce1c1c0c588548e1b146c8ea45478a3a151c300920e81fb03f47498f588e0f060c0c0882c8ddb221c332889c8d3b190c11c468991a219a44a042d3860a0b4a343c663118919be21a91d68c7316c43e746138c263f5434f8fda8c271a8435190428aa311542208a8688f7000418f8551042a191423d45f5802e003405c45f3828e0b94349835120e517a613482f5054d17561d690ee8b8b022c08945bb89960e242868488883b19a48ba43af883a107c37888150da5083e0f490cb046e421c1d782148413082410783208b3f02240418028802b025402180148afb18b484c8414897f07a425f90a0820717542db83b481db040c076457b8a36152a2bbc15102a60eca2b9c04710920ea42cc86d0802b005477f414f802a053a23dc01508f515b600a92328acb00543dc4559802a433a27cc0150be511e600a85f48847005433743ff802a47da1f0c01522650f7e00a9122878b005487b43b5802a15f2014c01500510c6e18d8eb70842407218dc41f08463aa218ac0490ffd0a6e02083a2832b0f844014149a12615c202ec4d3135500ce019805d00c300040308c6503ae3172030c00103b20774682405d80c200cc02e815d076901760308033062a0c341b5805d062a1ac40308033061a0dac37481490b1e010426983a68293018418a8033061a0dac31c82db029216bc2d98194829301840198315061a0dac31c82db0d660c6c0a48b4715ca065618f86470c92000418682170c6e0a6c2ac8194876b0c54186836b00b90e562c582ab8c9218320e1c8450486210a05dc8ad1b2900ce00a806100021ad418f86b3061a00cc0cc85b30afa173404891550b1e191c10b81c303d613ac27e8411072a359c6b683b501760aac1ff8c96876b31dc8688d62872b005427584fd08221acc35a81990afa15fc5b483951b2a366c6ce864f1b320004002819306ee17442d086ed0fae1c3c64e81d9017631c21cac3c507a60e5463c87bf1b010e561fd82ab21a231b2155c00109d613e40b080bb093e0aac100820519190aae000831b061a0aac3588ad915c2339c55741c3806616cc03085cd063e191c18a823d03862f440348001061a024410b81110d223a5a019c0610d6a0c7c18a8395006616c41ef864721f900ce2d8856522aa468416d831f062a08e423c8033076a15b46c883d318e915b61ea83d118e10ed61da84f909d6125c0008d01120a089458f45658b761cec2d88001063e0c348d0809122aa172c10b857f0ab234646808d151a3e33b46848d1b044a16942e8805f06ee1cfa2acc4eb09fa104418d831505ba072c6998d471a7634ac10083fb0d1e2afa23ccd2b03a631a21cac39502ce11e20cac001063e0c3410b831504720de43588d19000a340468a8d1f0b46107c0ca82250ba22a8c59b86250d0e17a434e447980020ed468081d318b90ed60e581d918c100ce00080331a310e5603083b5072a0a6a1e3c3c70c46186459f43c79662186c61c439580020c7c18683150b9a191c3248239042e0e546998d371a8e34fc1e5841f094e30121cac3950002072c1218d11000a347c25383cb16410e5600081cb1a22346468f84a7044a2a9214dcd2f0002072c68640618002348c23c8d8f0ab233a40308d750b1215946d283c7072a1db4880829b1a96018c8b583b51b7d0a6e2b984791b1e15946d2855919d2000469180611aea16241e383950eda44042b68c8308ee13e427584991e82396467e829b181515b60008d23039e3dac6a58b691b7d15960008d230aca0764641456582ce15ca030c0011a46018473e85b30ad9018600a84791b1e15cc2c787151b7e169c2ac8ce90002348c35a86b31b4a129c2b2806112261dfc2be8aab0b66352c0e780631906056c67e82bb0ec115966d284791b1e000469185650adb072c6a543b58d6615b2030d129076a352c0308f4119f911e62ac8ce90b7636fc0008d23061a0c54275831b09f216c48aa8dbd05560a0c23c8d75093e11fc34f8da50e761a3c8f98b4c88f3005467480011a4636f4141831b061a0aac35a86b309d613e42c78e7d0afa369424d8479118915ce6af800103ae348a2b6c5af0d2d0e0e00086b3061a1ac418d858d070633522b2c01503321ad435983c71aea16cc2c7857c8ab30004691855903ae357a2acc0011a4607640b08c8288e700541af81e904d23a3c4b4817522ee32fc0148bab1a25097e12f8425982610060c18a148767005405690ac875f)) (q (ReplayFast.packedGroup 6 0x228444f8cdb09fd08760fb86ed09d608ac165821d116e097441444eb8332066c182833b09d61d8617988a28d130d0c34442e1816a2b320fbc1f70dd90b2e38382f310a907de0fb819b032e1cec38989c305e624341708815100a1c1484085dd0e4e22f20cac195210107de19d90970e2619240cb819b0676425c10a87130c06181466385dd06e60dc41a3835b0596472c1ad81f71652236a0fbc199032e06d479d864303b207dc0848e04859721f4473853905f22d8c16541f783ee3b041118fa68e1f1ac46b5421d8332007410e8d4e8ddb006c4458183108508ae2ba85670336065c10a822b212d1a7626b854c8d3306640cb8823039607646fa402d805a006a170caa111e10a26170826105111a2630190968d0f0d0c3dd468186ba00b2319c68d11f5107628881330839185638786150336065c19e8215003518560738013004202dc3b080b88c1b0bcc45e44ff908a0cec0cc801d1d8e425a11ac2f9046913ae6a7823885e70bcc2bc856f0d2e06640ce84eb05be0bb416a8305046a060c4254235833a065c11a44eb89d6060c43e44eb89d6060c43544eb869a1a3487c82e3102a20147a881830cb6065c43284eb02820bd415442f3869a0bcc87c88db20a224a2179c1830336065c40a880510fa1c147a885dd09d61c9c128884285c7143c33184c3235508d6151814116d5070e01e8519206d01564028ba280a714ac36c401b80360be4029857906b615bc34c80550332065c34782eb1f12072c7a5405580a60d6c444835b06ba015200dc05306ba0d6c00d888900ab090c450401b8ace15e400d86b70cfa014c1ad856f0d3201541ae81970386220c44f81a10d1e3df20e1c5670af21adc33e8199036a1a3c7d4401b80a60d740e1853900aa014c1ae835b068e006c441889f11420cb413081a105c60a1c3a79061208a228200dc23500a60d741ad8347059615e42b786990aea006c010863501ca0bcc46b88db0c4603443468ebe85e709846b788930556225a165c8bb11822324155c62301a229ca11ac53900a60d6c1a38815046a22ec34786db0c46230211ac05306b608d4029835b0556205429c8053068e4112155c5670af2239c00186e124961a0211ac539030a226417988de83ef089c1128e9c80ab196c029835d06b60d1c11a800300aa221c4448883113214ac5b14055846a15e4029835b0ade1a6432d800306ba0d6c18282ab03ee1b34290852b00aa06144254055865a19a4457805511b107de1ad835d0cb6000c15586df06ce07dc4728247114107de295819703ee227c12388ce83ef1a3c19682e522d207dc7a542ab90e2237c45980bb119508d6029835d06b61bb411a82ab0bba0d6c275860d0a72472c82742ab8af20d6c2b7869906ba13fc3b882cb0bca0aaa165c8d110fa239c45c8539065a098416544ff86b60d7411a84eb09fe06143b6460d8cca22ea27fc5750ade1b8c31a864a89f7122c20544eb8cca212a179c32d00a90aae01586650d1e22ea11ac8d110fa239c45c80bb865a14e402ac1e322d1014e2b3857900a61ac4275830d09fa015433e823505560dc401982f309f61a1c27f860d1022249405d84331269183602986b1061a0dc42ba839489ff014c02a85670af21ac433e8235061a0dc415586e509f619941798509066a1a1c01984fd09d6065c27f860d0c2a3452306c6650d621a1c01984fd09d6183430ac5ed102222fa306c199039634ea27fc1990336177432286bf0472200c44f90611652232227dc6b10aea065c68d8201072a36b2179c5670af21ac433e819711961db40d08d1a8557014c1868371046a01542b380530d6215d437180330c1a0bcc155895b0c7e02ea179c5670af21ac433e84f309d636b430a86868557159c2bc86b10cfa065c2f287710402346a11ac19700aa159c2bc80530d6219f43768d1b0332072c6a1405580a60c341b582f300a615e42b786990ace171c0cc819700aa352c0e58d2280ab1ac42ba85670332066c0cb8647055608e402a8d191a02347c112868f114101560cc81cb1a8e34ec34782011111014e02a833d00a60be41b5405380aa004c010801b0336067419e832100a602fc8c984ed00ee177436884ff0ade159c2bc86810c660e646f540558d121ee427d833902c21efc11a85670af2059c33e80550d0e1dfc24e40558ace15e433e856f0026065c010869d00aa02da3bfc6890ade46ba27dc7b90d1208d42ee85670026066c00d8579033a008419084fb09da13fc029877f017e104417c81610cfa059c04583b9074d1efe3dc82f90f721a242b381990026066c00d8579033a1efc19080530efe19f40848237110a1bb46a0822319991efe1b48567033215e40cb867d0dda20723dcc56f0ace0dac3dc85c70672221c44e8199033606741b987f30c8e22648408239100614ac441906106ae11c436b8aad11111ee6344836b067208d40cc819b0af20dcc66a87130c8e08e43dc824311711ee62b791af0ace172c2ee8013004217b43dc88bf082a022c05b47b9832e15bc2b385cb0026008404580b70cca1a72389c56f0ace171a34ec2050402397a344c2350d121a7419c87130332065c37682010ecf37cc0e98f3a8d3b0dc4344c19b033a1a24190819703322e9a344c369067215e466a8197033211642b785670b96171c3f988410eda14fc34e84d50d0f1a1c344469d8332) (q (ReplayFast.packedGroup 6 0x14742b386898d12252a2b3c54d097a108a284c71310ae1c4c47e853106fa0de424488e9098e1422239c7130ace1eb4411885706f21c4c24488e9098e11ca3d6c4890ace20943d6882c904b14c41be837b0a2e20923d6c5670d1a14c4244837d06f2000c32d81eb098e12cc3d687f50d4d20b62b3848906f2246c43f84c708e6108a2b3c93b10da1c4c47e8489122a134c49585670fb2252240ec4891039209621186f1098e205456a885a90471c4c24488e911fa131c21144bb86fa0dec29887b10975207621187ff898e07aa211c37d06f20dec29884228acf14e41bc837b0876159a3ecc6e30a991a2626586888e271f641a68713030621b23fcc669090d1f6624481ea8f2b06b4014839f09311db633b8efc8ecf011c3184713898e1c4a282c5351255100e2018505090115e621a84288aef0df41bd85312232155a244c57704b612242bc88608ec314c487c8f79097515e63b0848910fe14d42bb834d09120df41bd85170de220542bc4761891221e42bb834d0912469c43684bd0e270df41bc87128e771a3463d90f88e271a3487c853118f5156637885588c2b10d46284577891218542bb87078dc21a7234cc65b0d7e177445243778a2e0ddc1be8663090118562bb861510fd1a2628b837706fa456433191108c671b8c34e46158a2e12241be837b0c2a219c8ac88030ec614d4430461589120df41bd84d10cfe1534292886d0dc621843a6868d10f2206c846459f8dc634e22bcd0f910d915de24488568aeb0fcc048448989120de41bd85390d3a1b8436e8183121223cc47e861920ce205c40c90b30df612ec0be842e89770df41bc868d0975159e83386190f29156640a90f8891312242ac853906fa0dec28b87630de2200c40a85671ea115be3b18c728acf1a7c2b84559926e252c26b854d15aa206437d8567107e022c2ac856d818604422acc54d15aa206437d853706f20dec217861912ba1b8c2ac45678a6e0de41bd80c70856061c221890f0dc625722acc183121d12262ac894b0ab2060c26b853906fa0dec47e892b0a2e1d3440d854d20ce1b8c4a44473891211ca2b2c53306fa0de41bd84238de2108a2acc53306fa0de4284c68d09bb12cc244d0b3102e2b52211c7af0845121e24384dd091113e627c80c9018a2a1a27ccb35018e28b226dc1e9060e09b410b9087008a00a223cc37b06fa1bc2239c4dd09b6108e34684b287ff147436843c580fa07aa1dac50922fa11c20eace451fc207547d243b383de0272024c0490e01083e05a89d68027004c107439580261db21c9c0130ec100560098014861b004c2cf42f3802615da081c01302050826009847283ef004c1d941db802615b20e7c0130ac906b60098558833b004c27c419b802611e20ccc0130845065e00983fe8123004c1e2402d80260ed2014c0130051009610481ac8043271400dc18312d5004e41786150aea159c010802d0026006c1c99097016a07dc324860a802700940168197002618542b785670af2067415182a50252050432d867b0b8e1b7c36e88f70ffe073c8ba88fa805b00840cc8197002618542ba856f0ace066c2bc830506160c340168091067e0d0444583950b96022c34c81db05d61fe446a86890fb21cec22c4091860a0c340168025917a0084009856f0ace172c04582ef0d31008640e801b0041004e0128197033615bc30a80910e4e004c41187070043222c129882c8027065c2b78567004a172c045819b0c2a024439387131046004c0108113017e1a2431982f28d13050426a868885e7159c0cc8579032e19ec22c82f30e77243433188f6804b208c417802504aa241c12188a31046185432382fb06be31ba344c92f09ee3252319c6dd0e75185638986330d121854412856f0ace172c0458766905f0944012482b8a4634d23b3c1990ece072c414c1d91c091d9e0cc81970ecd209e0e98df2904b006c416825110490d2e1a581d303b23a1a319c6331047006c40ec1f5004918ce0cc81970c6620740e881d71e7520760cc81971e9a072c7c5463385be15bc2b3802504a2172c486833510aa18cc2b88815102e201437c915f24721aa447b88ed0cb6223440e481f8a1213342948439103d20862f6802a903b199445e481189a600f2383c18b06c61c1c41047ff869a0d6442a43938336065c1c9801a8ff324342f688ec839f142c288893c839b07347c58f4d039e383a3ebc45d100641849154777a2a62b522cdc5230da101a6034803f0b361dda3dfc07507811eee28486650ff242aa3dcc58d0b161b223bfc2f70d351dc614e845e8edb02ac1ff855919fd1d860b983ff22ed1bb63e384148d6b04a40bd468186be07a411b90cb0d661ad445483df0bfe426a107c35f03d208dc0de86b10686083c1ff81731a1d083e1a186b106be07a48bb90e5041d1836298917e8413000410445478dba151a18ac00106290ec609983b0858f00dc16344ff8676301a06ac34101a913ae2c6914488f714e48c0414f8622053a18fc00113110b2e2c88cfa851b00041464235831a369a0a7c31f029d08ae1368151228108761a1860923750096376802503ef1a24389402583ee1bb40cc819b043a0094182833b067e1d8430682390c2e0bcc48688550a2e45f48344025a12e177401282f3121a21543828633029100960098025045643d41ae847b0d0108ae45c8691046a) (ReplayFast.packedGroup 6 0x23561f7861491a31a342f848cf961e2a845ec48cd84a2285a465c21719ee1b42464c56910dd23160f788b691870c5c18482a691831ac4747820909da2b5a3f5c5e70fd522fe2ab8b2914392176294885c8883110461048bd870e0faa45dc1970b0d1fae22586190bf61e243f586409173285c2f68a9c8b5318642d448b786be449a45ac0a712bd22b621988ac9167124452a48b181b2036c01448af871247ea3b7c0010edd16a606185a8915b112c54343918dbe0cf41c8860304362c9c10b48a3888a07aa450c4330921227e26685408da710cc44845f18a5617c4369489d85be0b0a226c44d10c522660c68976912f0d5c6d8488986221252438ca7d087e29d2113c4911439088e1118227044a3a6a434c5e30bce2862426c619144920be81882271d5d088e7cd82231d611fc602588708bf300342fc439b86ae0e6a2cbc353105d069632481a4804b165c01244cf806e133a011c05f004516a6219888888ab1154434458786862132163c587058d0a367b181e906ba45dc19d828c875f14d41d740238b52008a30fc8a90fe1082619f820889ff0d0c30186d0871b178c6bd438b871a0e2c27f446788ce187a44ac5dd0c81224e0cb810e91230d5c31185f10db122364f5861b132d222e30d8bea864f0cbc193476f83d21dba443c8870c69222629491d687c30f8410a488783da244213fc27f1db51dbe0de826f01ee0c82363ca89076a292a2fcc0110edd108e36385f91ec109be13781bf084522163348a90851b0a3410a48838b1633aa440c4e522c921fe18b812707c1177e2ef8fc890fb0fac2c7910490f30be468148739d3e03bc7054871a0b63a4436840c7818a031a412cd0704351f2e020911e8e7307a419d8c19215d1cde2af8736818f031c59b460f82e61ce22a7ce3f03a63e821efc35d0676153c30787cb213a426c64583de8f970d740f48c7f0a9e006441246c1a4921b0237fc6ff0f9521b65cc8b9507122e4a3f7c4e70fdd10ae29483ef086610aa435c6a1207d214e42980af005121a6434843f0866278a434c9eb08962772433c3eb10cb163c1d4486393da10cc4f24861818a031c59745d98bb2026c1fb485d8a5a29d242dd14d16c2198c5ac476f84e615ac3b7485992de259c22e897690af13244b7485390a600a242ac6630909115622a8441089a307a429c3e122c521462388b96909f11c45de484d8c06421a425c26d0e1d211e2648a5c908b0bac1a74843887e25b241fd05d0cb6476214ec4950c061b7c1c88311042e0dcc14e8cce907b1f1441bc2ef1ed920ce238868f05ca4522418c5290866490a417c68f227611c2414c8291e751a262b287850dbe1b841bd868904ba3122416c5391b0d1ff60e7864a8fb70e6426883ea8e33132c33486ae8acb0dec2b2871904a62bca38cc7190aca0dec3fe835d0fb6167c41647db8aca1f6a416c25d18991ff61258b408e331ff42b2c37b0e3206042b2481d8d1e2e6a38cc71906f61e1440e835d0b3e060412e8a94904b4274139481d86f6060440e479b8d1e2f123c2c7850f360dea38cc37b0e321a24411c25315dd1c6638c837b0d12092c59e880f170e424419d86911786414461b481d849628a2248c52b09211ff61bd818b17f51f6e3448c4a8f5b019c0aa47a18bea44d23cdc18114bd1e4e332866316fd17a619f85e88e331c643c2c18b06f51da638991a88e330dec0c68bf689ff13fc30f46998c4a1c6434c46b38d6643923b0ccb715051cfe09380288e271f6c34c402380461cfa379c0231a5904be011812e8017008c005469980461e1230fc0230f411576011855c89ff008c37941a58bba01dc2c5833b09fe07a42a7801d0bee16cc42e802d0d6606922d3c387090111ce30f86d30b4e10a2216c47308591a260c6837a8aef1a6435e456786ba1e6a2b2c253142514263478a4e8a0b092c1298aa489b748fc17787fc86f70dec4e5818312e10dee1bd84db0dc249441b9897106b60d7429c89bb13360be46c389ac89b727ec28b833709b626b419c8ebd20ba0be44dd830f12e247fc40a880522b21af45b389ee89b725c41bd9081100641843958cdb20d226ec30b835b0d220bdc18383090fe63cfc4fc80c320d608f44cd44c1a102199425dc8090ea648fa244c7690bf5108e0ed84da8737188c219919e86f70dec4fb437da2be424c238437b830a25c21bbc39b0d89008e1bb818f030a142c1be837b10ae14ac57e874d102a20342388851004621fc19b90811ea2457c426865b10ce0ce48da402386ee06140c7885706fa0dec57e881508e2214417b835b067a0dbc89786df108e008c43c437786ee21cc1bb84230306240a211c4c10a0a0ddc4a28423097612f42638145122e022c0b782f7091114161bb89450a2e255c27188e106a61d840a3887289c70cf434844c186ee20dc1bb818110e512262bb88e088f302540b589e9007600a2239c6fb10322a821bcc1b505850dde24481eb06ee11cc28884c108450dde27183770a1211cc1bc837b0a22141423c8793125610ac21480c30c2e188c458835d21ae43d2271c50908e61224370856508e61444271437788e614441bb85090dc211cc244881d0acb1a2448a44e38986108a1bbc4890a9a12f41bb89150aca216a1bbc5670a9614942a684bd08461424239837d06f624ac21d84311292248427191930f4e0ddc4a5456788e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109454c8c3b168630ac1f7862301a20bac6288e6507fa3ed2212c24d090e28aa105cbc7049a2c2a0fdc05f0686098c34881fb0162082c21281e906ba085c0d784958abe426c43744258416017c04f83430d2210942fc849506a6249c34786d5102a1c8429c82eb0f3a196c36885210b6a2bfc6d78b388b6b14e41a98d870b6917e65d88a5116162ee41ac88ec8b6b2dcc4768b788417017c05583430d221ac42ee820b00ee169c1ae870f07be036c0cb81250a76108a2d3c425090e294424aca85147e28ac29a8d86890f249c83488190fda09343208b2b086a2cca162c52111c107ee02f834304c61a448bb81fb00be0d0c162821b03c2017c1a182630d22125454c8bc7090e2e3224ac24d14562c2c57f84878a722392162c26300be0d0c34882c5084b2a645a18bc7105a2e32162c92700be0d0c348824d165628ac5998b0b15fe14e41ac88d511ca030c0f08d170215098e02f82c504c50e4636f834f86e622241c842b9973a2fc468e889716b907ee0f4835d0e721c3c00885f904e6427400e405f83f60d041a7805f18c6196c3008ca9232610945308bf106b214441f88bf6845b0d640f1862301a20c0c15c822c884b017c1a781fb0682318c32d860119520d340c18a8d152614441f8c5310986118c87c8559102a0fb43d285a71bd5002e1f8800a869f0d3c0fd805f080210921a7c05f03f60d3c200c6df14410d3e2008495069e29845ce81fb0f6e2fc4347853906a21b5c40b90b3090d12562008243162e0d3c5ce8a610d1e0d4429c86d710361cc440b90b30eba017c0fd848717e232a45fb8645028e3904061823b021e06cc44e8cb2890f315c5fb434f880229840fd80d517e20d6429c834f17ed10266528168869f2f7c44788f283f7017c0fd8ab5069e1b7c19e8373092a43d43488a1505be0d1c5538ac1036a14e4130868f057e1d7440b8ae6869f097c0fdc05f03f60d3c36f833d21ea23fa1a7c91503f70d3c290805f03f61b7c19e8373092a43d434886cd05be0d1c32d8409065a121c51581a11aa61d3c3ac85f31679121e3478261065a078c3ad440984862c2a0fdc1fb1a3a09445308b9d04c2362c5fb41fb84860d3c290805f04a22c5c1af81fb0c02068420484870b6a1b24179826d073e036c0de823b046e189c31483090122318a364c0050c0210545f486472342397420f8e568b6b0014300809f040a10545f4864723423ddc20f8f5a890f16d46e544098a421b2432586730cda073a0fdc251069e298417781fa858344b448d41fb97be2fa41f780a70a2a0cb4243871f0f0e1fd4160893102520d6429c832d0a4215c440a86f108c21aa432d827b093e0c0c1c381fb081124c63468bf6923702fc0d68a6e921b0364568448786b2418487c8bf685a70c1c169426d84da04e48f4434f80be121c36f833d06e6464c87a869105be0d3c47fc24315fd1d6e181875b10890d3e1a78b2b16162ce4053889784c224321a7c8ff04c2225c347875b069d23fe5d888ff177d121e243891584a22d7220ec34d0839121e02f89150c0209445f88669026648fc3aa878f0dfa36bc04f841502260e1c045848709962f4a48ac40117e22f7c47fc669204e04cc391439f83ee0e7a160c8ff0a2a05ea02fc91512362ff402f82f9101e2d0c4988bc705d61a3c61d80e30d362b4a02fc91b171a2bd46c18931178e2a6413083530d1e0bbc196894d0a7215c48b48815102e079c0f287510eba0a1c14282c1057e199c02f812f837204ba498c91b122a138c5fe491b92360cf46e6880f225e1a4416f8255156a2b041308a151b162bba496c6830e22042a495c08b09aa05c248dc915123524a6099866923ca0ec2452c4d511491c8e391923e924f186c6a2492589aa0e64362492387624804487491f898e1ab21cfc415082e0e7c1fa8028922714cc29b8c36920b315c8788e4091971d4418181e11195234e0c186ca8de71a348a48b288d970924515440184a210022aec1ad02d50e36480816884c70e34120412f825e15743798263050d0e361c68a610d960e345ff8bfd066e178c2898bcd11a50e36365818315322a6c289838d1226200a365c905123e2484530853906b207a41a18bfd0dd6248c5ce868f05d615c43ce88170cb61be436686cb0d5a14843038bf1181a11d48df900c9247004c061861517d1248658b824d17f9247e5fe891b84aa2b2a482c25b120924661248b42922f118c88c8c8e922b096c1288af49227418465b8a8492231a4c175814718ae42c41bc490f865e34a2486c32f1b5e19a4669490b97ee24266d791e10761241e56190e6920b060c54c490380fe00a2144c2890e4636ba465c34311950a260998288920304dc09e8028851319a414448ff814e2b2a47ec2e51aed12b61f78623095923ee33283310eed23e6298868d1326465247ac8f5022512b6286868d223910be256842e91ef0ec48f0902691eb44b404a80e490ab118c42a456f88c615ba30ac3ef0c321852471c52f15791e8e87c87a311c523ce286855891db186c1f7843511d90ae615c847a91e304a48b848ed81a23142475c301045923a628c849a91b7236c8a8419d833a42ea2acc4630ab1239e62990f891cb0cbc8b448e3898634823cbc6e10f2d23861a186d11952333a46fc3430c0e163436848db855a2362425c1e906be212a46cc5b721a208ea46bc5b107d5) (ReplayFast.packedGroup 6 0x1ba42c943c5897a0f122c9c68d1fc90f160c78a450eb6124206ac18512161004295853d04be035416f82f50b26232c0f583c5099a18aa465c08b0222044c06d80d9094202fc02288a18cf214fc42045938b261c22315c5410f8a1be435682510d1e29122c9c4bd031e0e3652288a114b503562008185121614f412f80d51e4e14ac1c68269183a164c01989190c560d04493462b8c5623540b84593811605c44908110871b061420080d512160e341e28f27134a3f220e6c18f108d03562008185121614f412f84bd0a56232c134825511da073426c891901aa249a0e6c08b09aa044c08880d9218a02fc1a08c81008a1ba42c981cd0466192a476c18f14c5232e29584bd0a7a100412f890b030a0e3426c83c50a8223b433b8ca9159e4264465438d8116044408980db01b20e340cc912d21aa02fa493c18f14c9248606c8900827b04f40448170921710043974081813a0202447c471102e1be434786ac8803203c39f840105f20ce40c2905d0d220c3c48583370486223a48ed09322b1246e0c6895e8803203c39f824308011e0e0c6896e8803100417c8185143228440c681410f0614ac4af892b142e284c40781eb098a072439f440188de061413a8a190d16203c200873f0eaa285c30d868d0be210fc50749198e120f142814915813a222c06d81f7245e00a2485c141120710240cc874288eb051c23a48ff9432456450848f197f6051c5d048ed8f821f0c830880511c248e4524855714f1238652a8557152d235613482f50c563292152c2a5000218aa469d15914b923463748fd68143028c0508a0c8c5709a460e862b1201232e0a08ca90cee05a41548199244923167de84b11fa118ae0ba88c4899f0b1c86084ce8ab3464c2ac409d83de03641fa80ad0139020604081110226036c0fb43f387e618aa3e7c25512fd16fe2df87ce918308ec11b85ad029d22ae86488aa833717040cd85c30ff922ee79084b1201d1f8e2ac86e88b6f1f8c2db823a913f40142588f16911322244f645b7846e427484d85b7029d22760f4833f1609225e0a38f248eab119419c88971d7a0be4200905d061e061454b8a4f066e0df423887551515225e3a38185049a2a52447ca0706fa2842445c111021e01fc0fb48898872276a425c18d12e9210e0428902802b00540b7481d950e1ec6294843911211e76311861b150d08b655088151032206c3a2873104591e5606880c513d91e3e05a85c50b0d1da60c78a5e8d17132450846358b5a18d232fc10f2392044a328c815154111960c7818514bd099632f84650d160994328475b94c610fc52d45518aa2210c4ba47478e7e061450d473f8e7e1d1c0c282f906721a4450e905d061e0cdc1be8471144e1d5640a8141100a489c153473f8e8e1cfc0c28a2e8e7f100439f474f830a06344b0473f830a1cfc3a78ebd14391d3e285872709211d1e0c2818f143d1cfe2628a288e4f28b421f8a2486270c4c21f8b0708e20bac6d0431389220c4c2f846ed898a1242365c56b19b9195e55b8b7524722e42139c65704e51b261268bc48d0f188c445466b8d1a2072314c1f70225189e1d784b28c0f423c3d745f987de2bf425184288b6b147c4978399123a13dc478849e85d314a421c889e85c70ba417145a7898a23422c3c0b50c0a433417045778d1a1e6a2b7c4330a810b8e34982e28ab700ec8a34559868219dc66187b6890f20142bb44758d2a155c7bc848e88bf17443b44425816a181437682e084f3145c19680a7040e48e4401880d038e1bf413c435586aa3bca1cac51f0f290c96179826d03ed081e2f680a7040e48e215cc08502c21cfa11fd1b90cd604cc11f429d82a234f20fdc50f0add0666008800d02a9021e50a81a1147d003e00787468103021c040802881231ac40098e8f01b60e4a02fc92104b62462026c05f068607ec30180911dfa0b848de81ed01a6013486c81990b822752026c1fb00be0244170860301a6013422f8efc8123017c0fd8343053a017c0fd809121b20ae4460832517be2fc45ce8a6117d2145429c83ef17ee0dd623187b118ad0c9602f81fb012243641a68183150a29ec546853507de14542ac8a928573017c0fd809121b2234c58b8bdf17e20d5c5f48535095a2fda14fc17b025205b40b4808b09b10a260b7829f02d5024602f81fb0c060244343819f04163474144852105722d745ce8a610d1e0cbc1a9826106ea15c215cc1fb00be13fc32d818314a22a1451f8535064a1a3c6a990a323590a2602f809103f6082c2c3809f0572060c51f8a5105122a32105c01301b622ec1c9884a81230244105428b872a48ba048c28b00be07ec30182c503da148427f809106b2060c58b8bdf17d20fbc068862318a210c42e08bd28517082c0c18b5d17e20a2c04f890a8517017c0c18b5d17e204cc33482ef065e2f7c0fd86030432067c14587550f1e16ec2e28bd286eb232c40a426382a605440cb420b8d9629820fdc26303f6017c30480b504323bf41588375022507ee02f826306861a440fd8c1106e20dcc18882f91aae169a0fdc05f0686098c34881fb101e0be482e830f06220d1c2ad80e3084a1c9c767820b08ea2a6461d8b4318560fbc31180d105d631447ec83fb1f6911d634789270daa205c37c868f05d609343548fb50d5a11d459c44258686177430386c3181a0a9410880e30416)) (q (ReplayFast.packedGroup 6 0x28da0f2c0510a1600440f2805103c6142c113823d122a0a141218a24850b133440f87b1145d089e36381e7899a207c21c88b283cb1da426687b108721d1c2488915047a28c20f1c137025e014419e86df2326148465d86910d9a196c0f184cd0a0607aa0f1c4750975013e0d486831e8e013a0e4c613005504be12a812f090604dc54e853d0dca364c1da8a52825f120c09b805100220cf4290812f04aa28b429581e311ca294c17b8a6903420bbc2e684d51e86131454a41b78a5611440e48226825f04dc19e8483225e1a4416f82550a560cb443b8a5303420984238868f11ca0d4c4688815102e07940f386670ea21d7414282bf036e04ba241c01109050146028868b030a2842345c18500a2004450286690d161e0c47f883710111e0e0088a05026e0cf43488833140d136e3918a3a80a3014426d81850f051f8e30c89e68f571e7442646d380221b4a26dc18d030a0144008885712c619a409984da8ef7061444c475b830a212a2cec59d040a33222cec59d1edd1ca60c286d3831a258a00ac01502e1148e04580150ef5140e04588f510e901460c28f3300a11216451850288eb20cc1218a1c84bf14ac0e481ea80a3061409b805108ea004412f85230e5212145454523952223dc54b4051826e0cf40288cbb0dbe1a441b982df0976061429587230cd21b4c2914723944e361c52644bb84861d1a028c18508ea0044241805104aa2a52028c05104aa2a3a028c0511e7a2422028c5270a0e112c028448384aa2902028c051204d11d609b801108ea097c24184bb030a2a2a25dc185090b12145484483826619a40c28483152e12ec5d144838cd20ec43d287f70d1a1a9a12fc50b0666120c12f81851475120e0c28a3c84bf061429e8a4304be202440687a70dfa21540bb837d14620bdc14f814511f111d609b8011067a120c8c9869108ea061453c87ab14ed11d65a48a3716de11d45b84483830a120a339c2e50ce9120e3398137067a142c3488483151e2a2c5268693087e2a02241c483026d1b4e19681a11251120e33484830a4720cc52744838cd20cf42008463076229243d285230d1a120c3fb86ab214e22fa339c011030a142c5208a3d0d1a10fc51c466d95aa2fea2bac011140a286440f8a0e893f13540b5448985de0a1a12fd15f148506261828d30829f46fc16e41378e5e053c061818f0a1600443d18185026e1c2429e825f014e035c0c4839b143e036406d848903d6022c26a8113017e011c362448985d21f04861842b075a11920c4c88d0e421f0c423856e826f14ac008818501ae04dc0c48927091206140c78a1f002206543d14489924e1cbc3d18915047a0ed40cd4189826e062439781850a16063c2ba81eb087213342488891148a09b450f41378022061409b87a30e5e19a4099853d04be1f8c21c81eb0b8a027c3918dae84db245411ec15104d907361cd80d6829f1cbc0c2814f12421c240c7852b143e035c2838f270da5053e490853d04be00443d1832d031e06240e6818510ea07ac38485070a56296c05383ef0912249c29084cd05d20e343e087c306be1d8c390878908c205ec0608129070e127c339866d039e08ec11e81bf029d12262f68489247115d604584d50732235c28f86010aea22922f3c4cd0da514fe533885d14fe08ac0bcc4cd02f106260c281891412298c2f3853f0e12035c05387ea8bcf06242858a63141214ac3ad87090bce112c05385410f861e2448c475b83121d6a29fc53f115506260c488ed0a7a095c12f41cd830a248400887a30a7a097c0e6890a924300443d1853d04be28d40d0805b022124662fd80d68eb71d6c455490b8e12142c09b90270e421f0c06b856f8a5215ba46ac52b0eb61502468c4712146354a455c0110fc522366d781368fc71e8c29e825f146a462a3d1c18f030a28ca3b4c1851471013e1ce849d1eea013a1cac4ef07291cfe79190350952405a364c1e304f1165e17282610b2d17e629385f880ab0154594462b811624922f8c52b1b0e1b2202ac0551029164e44686230c32267a26cc2ef0d51123e5db8802890b1994177921e887f10fc30c85f0890704cc40a87210f4a2bf46d7848307da027c9054313961a478c189440184c20b9449140118a160042115c445087229d2008c18508020044793873f045607ac3d880d6878b04a43d1422b830a10044858f27045609a417a846d078a04da236c14112550f1613a80110e7e1d545948817216620543d2868d1216022c1ab818508023c9c231848f028a05a40948553090a249c32d8341115508ae13a80110eaa10040c2822b01ab149c06a881b0f52150440b90b303361a5429e869b209a035c21986270e12118c3f18136845709d400887550a4e061420080d510361ea42a088172166066c34a84d5026e118c25983af01ad066e0c78a44826f063c52e40d7831e296a06ac18f226d004648580d5013a004406b826905ea3074480816d02a2245206bc01101aa0614485853d0802097c48a826b026e3c9c3b4819b05be094406b419b82e232944d2834111a1004606a8185121614f4200801105ea057c1e2891520ca194c27b846d09b2066c374860107c637aa06bca450d1a36842ab40119216035404e801104d20d7c60e8901122a0a740a8822b01ae43ea008c0d5030a242c29e8401122a004413581370ed21a6c4d287430682) (ReplayFast.packedGroup 6 0xbd4030820881030044029804f031e28cc0f4850b0a7a08740488a590926211c1c6404f831e013c5329081101a1bf403e808b010246244464081831e013c53283b5148a420440687a9047a01f4029808114b2296c793832c809f063c00880530a1604ac52e88470cd220cc0cd820b14c623543c8804e82570044029818f068601f4045850b0a7a135429081cd0dd6298c85d85dd00ee07a410e8a59089609d40f38a4505f604aa0f3c1e906be004c38780d901b606b416441cd83d2119a086c10d046e06f40cb413781b6022c26a823d11620e7436240d5816a1712060d2430dfe243a029c18501aa030403e874706ae14ac008808b0a161e74029881b0f52035c2a084c5026e093452040d7915a044c05a887081ab061406b832f002203548d280c10a1617c4295827500221c9c5128a2d143a18641da91690f9a124451781e11032132426d82c50fda225206bc185098a004406a91a50182142c06b835706a60c4a06bc01101aa4694197807d0116142c87c88150e421e941d881110226027c05580d702f505e60a2844c81af04a4293827504ce05ac26a84da81ab061423280c10a1613140c78a630d1a10fc06b40c1830a004406a80c1234a01f404581110186044c05580b5013e05e4285853d04ce120c3178337039a079c82e82f9026e0d1c473829e83cf28c41be8a3a839b022c088811309aa148c43c88a081ab0cbc00880c1234a01f404581110186044c05580b5013e05e42858267090614ac07290810032203437e8daf02f61c8c09484d508f103060c7817900fa142c06087470f46249c09b84c516522054402825f11a60abc26a80d48183004403e808b022602d4060811082f301f4008808b0a7a0e44088851f018605e43a381cd0e1105e6008807d0116044c29e851f02220e44060c0c3002202ac04f818f00fa022c0f3826702f21c7c392872120c2430c3c687c3119e030442841e7813e063c045801104c605e438f87250e424184861878d0f86233c25d80c1865a10ac06084bd075622f20bcc32f0a1636bc0bd839b0252127a03ec1eb002205e403e853d03ce0cec1158566888b00447b182df111d08ae00881e9043a203c8d2852b0a1614f42668185045611442488541149228c43e187a5090a0f7c526422b94a6111453e41e78a5605e403e850b099a079c22884910a821f0c402822b04bf00440c78185124e291484088d31ea21e8c0a0865b0bd108ae285852b0a821f04861849100fa013e35b8011031e06140278a45002616a452d41e7830a23b20dbc52109361fc424b417982f201f400891a5030a133428581b7103a28b20bcc07d099a142c0c7818514c6097c50f407d83d60044019850b031e0614281807d05c205e48d2880f1462111451b417994b21e8c2668473071901f60088507030a142c13a84250456079c0c2818f14ca14ac03e81788a07004429482e1030a13343a380110456140c8d2852d14ea1114525452d8a56142c44845298a0e0614008850b04ea1094115850303cf46940f3852b0a1613342a087c10f8641844029081109d141e29e80110a3e06140c7850b0a0e32ec1058a59099a0e3228fc78f0ab21092283c0110722140e2958185031e142c52d8a1f0bce2962242c133090912ee5888b2917cd0e6e5898be507362f6a242c3890ff1120e5178a7f07362a2223ac33b234a43d4323835d03d21704437444d89aa1572222c4450a0e1132239c2f50411119e30182c4889b133424842e18c0a1e3c05a82e121c6043c08983f523bd0b8630282e1052a02d40fc412b8b2e04ac24843df83d208741ae8c11101e469416285dd00ee1c3c1ef812501b214ec0284259898609621cfc51f073d08fe197823e840f0cd4103443986be1c72219c50f10a9108e1fc844c84df06f413743818eb6441a196c5070add0ba629889d8852b109451a41a58c860692142c0b1113909ce2968912844f1d1c57f413784ea1d52092c12504e501463588422809f14f41208185031e29948c28011809e0a1409b822700a2004404584d510ea044c29182f71196140a008c01103d6013c0c28574850b061448d4011830a04dc19e8227009e0044502850b12362834507843307de14a4196838103d60a1450b861905d2205c40c881b0eba1bec2148295140e098417285970d1e0d4c15f85ab0f7a04643a642e98f9a2a841744381809e04dc5078529044e2834219850b099a22442488a03140e32ec14a432d809e089c5068a0f086604dc28584c50ade1f0483084c5141e14a41968891142e32ec501432d8702283a174ca07248a280a113c04f030a004409b80511236089c5058a050a16283c40f82e914321f048c99061052a11c45034295942e0cf417b912f049a280a142ccbb0a05089e43a81e5811613541cc81e38c720faa097cf650009013e0c2804e825705144a8404f809e04ac369832d0a1604bc33290ab10062024830875305de068414382ff21f21592097c04f113204ae027813700a204bc8c98295017a1b7c3698521067a004453481a11cc1013e008805102561354045813710ea044c291804f05ee3384450412b83d61334008805103c6142c23781e5044e14ac2668333045614fc2a080a7090a1f043e187c510f62a2483090c30e421e2437c82ef07de05ec2fd86af0d5a11cc3b1812b0bc217ac330868d08cd089e2958a43090a))) (q (q (ReplayFast.packedGroup 6 0x20600882ed0c6e0d3434690f9102e1be40408183153648dc06040818cca1aa2030c01100c2004c01e83490c6e1b9c040834d21f2205440291d30e0a060c2ee8a37140a06de107857a807b004c01e81b70022093c0c18a92849f00441a68cf503062a6a0dbc01100c3060c51f403d802600f40db8061069108de458889300fe04420f3c53106aa188c068842e80c30b24194834d21f220544028721084a01842698519102213bc04085170d7a35ec32d85dd0936070c094817b013e33c2040c1831485018603087d7030628ea030c34d0a6208da01ec013007a0e6c1a68cf50306286201ec08100c2079c269803d0a4a0d340c18a9715064204401906120a21b645508a4f0c2e28a411e81e906be432c11c890d01b622c4137828a83cf10940c182b114f22a5c54590810266202440687a70dfa16ec6d781eb013e1712030c0c109a6079c21280c1069a43e440a853119ea060c5448a7f07de1454378824f00c207ac46d84c7075a10c4807424f869a43e440b86f90eba1a341768a552406129435641e7869a33d40c18249145d03062988259069a33d40c18a9081030e742988259246e0cb2009c2c5058602041a48011036e013406084d3069a1a3487c881510321bec0f3801300221a6c298804d0e96060c51c8a370c3214541f784350de210a4251903483cf093c0f340c181820d260c18a3c81830d24060834d030628e42988a3b130228da1a4c24903cf060c50d41b783062902009c011009a134c11e80128103020412d839c81030044176804d06fa134c3a5834d0d1a14c487c881710321be437d81b7049e247c0f5808b0cfe044408984ef018602c40f381830101079e008804d09a6147445881390936196c3544081810228943378a22836f004402684d30e9608c40c181b68027004c45880db010a0e4c0f341b780220d3487c88170eba2054298868d05da0134269874b06862a1c28a83ef0de211841da81b714e2022c33f811109ea036c06c81e7089a0d2452941b78a621a341e184c7036e196c83143b5849228b21bec011009a0df41ce83b507be135c045874b03060d345418a790ada18521dac37d07690f7e0c18a6c876b0e740c182ed15161d848958718873b060c54a437d80220bb41a68343009a147434690f9102e1be448f81eb09ae022c3a58111022615cc0f1432d83062a3a161c2c9065a0b0c008804d0a3a134c01e854d09de13c41c6837d0737060c509438d873224bc361849686fb0d3487c88170df21a34176891f03d50cb61a682c30306284c34690f905da205c37c832d123e282a196c011009a134c28e854909de022c0888113012a0b02161c183142614c416142c5802201344e1914f234e149426982c48627180441588810ece275a162c2c50593060c50242c583060b0e5098259142102960528a64830f216c4d5818705630ac451d866314850ac63328884810f0044043410590e603d40828dce853f041c819425f8c922092016c5db005908de5be8b7713022e12114c71b0771029652c8a5b014a28220fdc53303f5082e261906283371a341ac9062831f2ea435e418d85ca08a203ec01100f906160088bca80fb0684560405584c20b94535404f97d200460c7801100aa08dc7b182df101e0634027837b00fa0614105896280ab08dc008833b0d220634027837b00fa0cdc0c2874f12ca22fc02a837d102a1ca44b7880505f241740a089951ea101f60c68011009e01f40cd82371822237440789b31976097a0cdc18d009e00441bd81850a1614f43a389cd0ef61ca41ab82f924821d6c30d85a7089625ac77e86090eda196c1f8896e80fb0634027801106f6142c13a832f00fa08dc60888dd04be1b7c4e084c508e210042488833102a27d40cd88890cb61c8430285b484bf00440f4818d009e0dec285853d0dca356c22a825f0dda26fa12fc18d009e0dec285868d098a10fc24889b8846f013c397407d80fa013c008877b0e9e0e440c6804f030a1d6c30d837b0a1615442d3407d831a013c4e88011009e06344c8807d06f62ca426288150f4a0ec44e4852109fe196c17786f280fb013c0c6801100fa46144e2407d809e06344e7837b0a4e142c225807d138d082e34684c50f75073e343820a837f07a41af86b3039e07a41af86b3214206fc3b781db042d082e58c86191621032640d90f8818b25dc0628a2e818f031c10540c581920314544422b93e624144df421d8b660b62105c7951341082675a8e8509623a9a024c4e509de1f1c0248498839b3ad475781b3894e3a9a0cdc8630846110209bcac322a904ae183915c823339ac0bb8ee0821b138421440d787de238c3c388ae818302d43048343210d01f6311889100fa2a82048c8050e420cdc382817b0bba027c15840818f3a1eac516407d902a206437d85f8809f0614027406186be07a4045823d026e0432029c18316bd013e008807d0116014c027880f08ea035c7b182df01aa0cec87a91a5078614f437283df00c228c451d84c908890186295850b00c209840608471151e29dc5408815102e2064347859706a6124430c83ef0de21d7437d8119098a0afc21481b90f7901865268a4b149219a4264883d1061013e0088053009e063c519808114ca01f4045853d0dd201845228471066e0df452e814109aa205c3ae868f08da05ac16f8145058606cc793854e80c3) (ReplayFast.packedGroup 6 0x2a1a098c4d701160fac0b58387078904b6026839d0fae15b2067c04d0ad9002e005897481970cdc28b8665031d002e065800b1401032e065837b22160cf406790f5133d033e885856f24aa190c4df400b8a2e0dec47d800a81970dec885800b0ade1b843c08a008017442406789bf139e002c0658817216615bc029837b18ae27cc17c814109a605c40b687790939033e0298ebd139d032e02991ff0195002e00589ce81973af44df400b8cb615bc1bd800b0dc22b548b38a0080170dec346865b06b214e4029836d137e0ad432b8a010cee27cc11582e90f5e42cc3d987a5102e099436d84c308c6014c1b689bf0a7220ec927835d0a22267c83f837509020aac06580cf0c421874098812d0716002a32bc9bf22ce47fa321c2ab13d5186e12d82551825185602387e48c2732940b8460da1f22f9a303c54d22861522247c48f20f5180e31f90388bff011c08945fb88b6013423242a584d20a9490945f9821200522f8d0310ff640d22f5c6650cc62aca2f2c18109c114360c0853c895b060426d44a583021152250c5170d810fce49784f10cfd0c762af8c868617434c1f9417590d228342f28a7e81ef22e453e407981ee0bdc18e835d00f208e42d9886e80f301e42e6835d0616191c1b841738dc643d207bc35d06160daa03cc30b06ba0dac0b98175061a0bdc03c80db01ee12845d3407985f205cc0ba830d00f200a40378701174d0966026833504ea145c12c44718692136c06882268807060c25d43a78992060c252426f830a0134137854109c215441bcc7810bb509be026837904de140c66d848286f30cd42cb84db0a2e23f2137c04d04e60d640a3837904de15d21bcc2df036a0de4785875f02b61cc452b811086df414c8aa42b987be06d42a741c582b60ae206bc07f038902061f38041074d017e25e83410d9a196c85d85dd00be2fac5f98be117f2118c04084d717a902061f7850d071210c4201405f897a0d0417c925509ae231c1b783a1068e0d7402f8a8f186a31045e082ab1675017e02f847101ae29f40408a7088e3038c614879b182a0f1c1c4900881af14dc06b8bb3095a2c3206bc90503d6034459680818862035a02fca87183e302461c8bbb0a1a0e24231860718ad014e5208471030226c4029854d0102134c02f8b9081032e240c18b5f08e21e5c92a808116f5017e5c1917317110046008805e809b004402645e98022208a2f3c0111ac1178600888a68bb700445e145bb8022254a2dac011137916a6008899c8b4f00445534597802228aa2bac011168915be00889fc8adb00446274567802230b22aec011187d15660088b0a8aa300445a7454f80222e722a0c011179114fe00889f08a7b0044546453b80222efa297c01117e114b60088b388a570044622452980222bba293c011186d148e0088a928a3f0044613450b80222fda283c0111891140e0088c4a832300440c844ff802229ea270c01114a1136e0088a3e899b004453044c980222a62262c01112e512ee0088bfe895f00445ef44a580222ff224fc0111569124e0088b72892300444d7448580222e02241c011170d11d60088b5c88e300445c6446780222e3a232c011131511860088ac088b7004457b445580222852228c01115e9112e0088aec888b004422d4441802230f221fc011187510be0088c32885700445dc4423802227fa209c01116790fc60088b4287bf004458b43b5802230aa1cec01118850df60088bc686ab0044542434980222de219ac01115350cb6421816a81032c041558b5080a7014c5c18b89010200445c686e122e62e42029c053065a2902029c053148102060098b5e80a700445c6851909a62dec02986e11722152419b8517171213bc1ac877721f2196c040881509360cec8d28721100a04a45a8870502f60aac2ee809f210e2c02196c1811361020632d8b910cc62e0c5c4868d0102200c8308571148102060088b8d156e2e4419a86570a2e1c142ee80811602027448a8019045102060088b8d1712146459488150e42134c04042298a32134c0d682288593050433b849a858b134476741bf8bba17fc03b81be83cf29940bcc0c903022742064cbfb14ca03245eb91cf03ce12f40bc90b3102e19b2086c3590c321a3429786db102e206485986fb021a12ca105d0490ff641320f3ca6517f62fb429780c917ae0eb41058be306b2131c34690f9102e206440d90b30df61cc4259860d09c2118c0f388f117ea09b458d420b81922f5c5f6843117f603245eb8bed075a131c346900f0e6640d2064c0c914c905e6008868d0a662ffc259846309a62fd2064cbfb06b20324008817917ea2ffc3d9808b09ae0ba45fa83590a620514478816f05ea0b7c42d868d041505e60088bff0e620d6429884d10cfe15342788bed22961a340bc8b1b058a2f8c324892e82f3022c43a80c301b603640bc817e858b0d641f785310c461b6c40a881910361bec39881e70a2a1bc2101c30504050b0e0088daa851700446cb426f99b6089a12cc0111456294451f88fd1535093e0088cf517fd035e28a83ef01ae12bc12740d7964a035c59d424f94e2035c547420f8a2614cc060c3ef1542205440c881b0de21bec39881e68027094400940818e1a027c35a822880c3022c2e6403d8a36104a009c013007a018404080c103062a5a060c0812102200c0c190610ec1)) (q (ReplayFast.packedGroup 6 0x40e06782df006a0df428386f5006a0df40a384c8819f0e041d380cf0a0e00d41be83530aae2054390880502060fc44078f6300a60cdc22882610a2e1c147a8830303fa13240bd82810ce9040e283803506fa10fc15584c8806b040c1d3835b0069040e17b83a681b3198c261906c81ab0fbc21b840480132364004403380660d7404381e9040e1b8c24a833b0216203c26b85c5011603540588111181a22c40d78ce107d609c410b8103047100ce0f4808706ba203c019811f15d100ce1038033101e0d7404381e90dc612547b1833b0216044403c80db0642049406c81ef02d604840aa41ef8c1e315477a821481b303640f485430a8a044c28080b50bb223241fb410b840e1b8c08583c30b99047e04281090e71042e08581e9040e1b8c1ae808709a6125408f81eb011621f40e2cc1b0039047e2df85b682170d74085830906d607bc18b8519040e1b8c269846d023e01fc0e2411f83de044408980db058218ac2e6410b8216146410386e306ba4944043880f09a611b424d84990d96166433e909d10dd042e1ae810b013a047c61881ac823f042c0898207023e0444268803301b607dc1ae860f06d243a209fc68d0a1104ee015863b0c05047e085811101b6044c0fb811f02760d7428c82070dc6494409f913f181e125a09fc3f30b99042e1ae8287027e036c618810a827f0d740438139027e22c463f428786ba021c021912d017e036463f420786e615340b381111822021c670835d249e0a1a0dec56323a1021e1ae808705ee0dac18484e90fe63d8c167820724a206f475e823305fe1fec4868239047a06b426982d106590bfe308832305de3d2417f81a115f21e0457843238cca19a462342cf837a16bc31b826d8d2e158c2e3420785ee021c1ae9251037a1a1475e8f6306d61fcc191830900a613a4103826d157215c440a88050fce3d44557865b0bd60274114426d84aa014a11fc4d70b8a022c2fc8110840f290c502907b100641848468a38810f0b3c0de86851d7a021c26d8571102a201410391a509cd081e1678ebd037a1a1426d8571102a20148ac826d0909021e21c8395059e3af410384250942021c11f826d0a7912860de86850ae220544029081059d081e16781bd0d0a081c3be84fe840f0b3c64f91a5100641840de8685040e15c422a4207872a0b3c0de86851d7a200c83086650ae217b4198808709420c0410344e7893e48e42494439809a1b946c9439585be3d8c16781bd0d0a3af417784db093e15c440a880518ce48e4242826d09250b3e21c8ebd009a119c348833b08b606840de84e7009a0b4419a82cf08ce13ac1778f491dee179c0be823d1d1222c4042813f0729139e3488309037a0d7411c8d930c8e1fea21cc69106763af4797439585a20b3c0b4437f8d1a2e2a17fc0530342285a15ec51d00990a1e79788290396209a0dec2f7037908ce0d48683007e044a0e4c6cb22a906f60e4912f061243ac061835f060e0b5c0a2833d06e60af40de8233066a11ec398881b15aa140a119c1450dc62a7423d873110362b5462641bd857a08cc0e4912f061243ac061835f060e0b5c0a2832306e63d8c21c81bd121a0dfc37186652102200c404872b0ea611ec50b81a105de08fc1438765151e0bfc13c881109a60a741ca805e86ff0724897830906be0c1c16b90eb018608cc1918f631d7a0514332908110062024395875308f6021c177828705fe0b5667a8522857b08cc0e4912f061243ac061835f060e0b5c0a2833d1ec63af415e82d519ca11ea16ac2d504aa283a16ac6190c6e19941778cef1fbd0af616a82bd04aa286216ac25515d508ce0e4912f061243ac061835f060e0b5c0a2833d06e63af411986e300a60b5452182bd16f90b5675e837304661b8c0298f6305aa095450242d59d7a0dcc11986e300a60724897830921d6030c1af830705ae05147b182d515620af615e906685ab3af41b982330dc6014c0e4912f061243ac061835f060e41ec401872b20c23cfa119c1c9225e0c2487580c306be0c1c16b81451d7a136c23d873110362b5424141c986e60d7c897830705aa0b5c11981c9013a0bcc14e884302150726897830706be0b5411981c90dc6018408841c99d7a0d7c897830705aa08cc19d892d067a191c2f084e706fe1dd42e683e9039115b60eb805a89d30d7c8f344e78c8a15821e4cfb11f7a0f2470544818b8e235c2e643ff893639541ff446d89ce1c6a1e2d2050e190b161628f30876b308c34a8bac8757468403a86c4873b178c3e491d2845708ac52d412d825a3102171c2e309c103065318beb0a6e017c58c8beb14c62fe428a80c087170924511437589d21e7a174c01310b50ad628d857b13ae13c4903426589d2463a118ca59161e2f745ec82ab172908ae5cb8b1117ca24445f3405f84620994029822b00bd0996132836304ea004c132818b001509961da8be1056a2ecc92a8c2f04ca29f215acc2914fa0ed42f9875f0f66315c61284d30a9a09943708c2e84cb1e04614405f80be002c0c08a7c80bf0ed41b18bb3056a30941328c2f0a3a1b8402f854c856b2ecc1da868f05f2134c236906f180630a434d82db0baa307a132c517066e198c0c78c2884573af4118412d830604b2098c4c308c61cea096c12d151e118c2618511069a14c434690f9102e42cc17484b3028a0eac0988a71075a) (ReplayFast.packedGroup 6 0x22c16d419f838e033c03d82f9009a022c0e441259ee6072c7cf407b85f6071c0678351009a01fc042808b02b6059c0b0833f00f604e43298f6905b618c4092407b82ce056c0e380cf0116013403d865313aa0b6c092c6e90d360614816904d01d6403203dc1c7019e021403f8351042201ec0c182490b2d01ee0e380cf00fe0d4402680850116056c0b08281066e0bec19f840700f613340928571102a20148af87050a5e17743298197210d01ee0cf804f0a9e0b7c03d82b903be32143a04407867e013409c865306de3da21a8c351080e108e1288454880f060c1a8c2fb038e033c1ca804d010a056c140854f1826133464c8351018622c4329850b120a14ba1a8c54f099a0d4411d804f0c2e14dc36c8815100a319c91c852f095e194c4454395872a304c12183de838f094c0e343d58122420424f41eb87aa07aa202c44903d5100e21e81ea87ff10ec0f543f7886207aa1f8c4cb03d50f8e22981ea87a70f4c0f543d787ae07aa1e7c3cf03d50f361e681ea87970f2c0f542fd89860bf212fc50f04bd04c61a6813080c716ac031432d87c60cb20e3c1c704690a9617a82a48593148416443e18212156a1e8c5b31d290f268a7804c8787469c026428181922742130c28104c102062c78080876f1e5c02642d185a2446a1d6c5310c4d0e9e29888f286ef00341bb41bb8a62245a031c063076e06ea063c4d108da3252062c0c701890e761e881ea872b094412485a687231a243c292530ac90e260c189c88703060c4da437d8306271a1b4c18114c50d4e0c08a58869f417419c814105f20c3c3094343a052407c78f84ab0f0a000c2b2432d89a63d5a17ec5530866198c28782fd0f4e305a0bac1eb098e463207bc17501ed0af60c18bee850f22c411d405180a201344e180608423065c458810e8273065c1f040ab87ce1732028c2bd11be01344e180510b62171a028c051015601344e183eb0b9902ae02689c30155030614381ea8157135c2e64077803e0064072405180ee014424680aa80ef01dc08840ab82260af41a180b50ae501de03b8015022501de08982bd065a3bf41a1857301620144026811108da0ffc03b8139116101de196834300a23bf405882bd009a11b41ff86d1042215cc00189c303ea050400980c1108202ac21a8076815709345874077849a2c42028c2bd06861b442ee80770d9a3bf40268543022602ac2b9848b00a10cb615e8343065a12348fe857302250cb615e8343022602d42b984190cee0cb40b5826305f50cb602683238dc21532181c44703d504b60968bf285ff0fa42e642e583963e22130c04d04c10b4615e851d04c10b3e1d681ea83c307842ba42c3958645ec77742bf811621d426b85c501b61b14023900683ff07fc72b82011cd907fe0ff82051eb5032e21580cb06910a1e1e484071c0e0f347d7428186821b743674261819e27340e382f9048a0982138c38903d509be25c84df096d066e299819a84c33284145425f8cc6063a050c0a1116a25aa12cc1111399080e23188031012483447141e18b2e1e0420941c7812212920e2c33b1a163b1c2c581c4832b04040838e368123024406781c7095a065419d832f0302078401a86df0d220cd42f281fd831a33e20f0c09104ba033a0e3c091101e071c0674091867646940f082f920ba0c3c1a3809100fe07f431b810304b2080c0558901054e061432d8d4d22d909660ca864903f9085e1aa8aa10b2d024602681950dca078482e91a50c6e040c28b880f05f206543248203022202ac00a8267097a05a409482170ab2024421542178a2e0bac10b40918122194210bc68f0d5a02443fb41e1832a0cec0f0908b0622097c0fec04d0dca06520fac113022202ac31741e1809a06543728195067607840f4825e83c346940fa883503c107d68d28111249a078634d826e832b0784067833b1e0a013487a837305f2065411385970ab2336c2ba419586e60be4026833b1e0a07d40ca854083eb0cec1b8834706e60be487a804d1e0a07d419a882d08cd07d60fe84db0a2e07d20feccdb04b107d634788fd23fe0d242388817103206d4311875d0e8a23ac42241958aa2065421541e1867643d40e3c24b05150636347835305ca09848308759031a071c36a82bf0b2e07845b640cf898a27340fa85b503fa108c19e80cf0b520d7482e836b09220b7c33a837a819f07f40fa824d019d07f619b851703ea16d44e684c519ae47fc248881506720be440291590d7a20fc29f41f5939a131417b835b1d7a0dac248833d08461e041bd41f38d1a0dea0f7c32300a506e628b839c835f060c1aa41258d1e153a081c103019e00d40d283910249069612984a4824b08d4067412189861e12081c0cf0586040c17c8ca10241040e01a80cf0586040c19d812103d2049401a80cf0586119c2a0868f020604840fa81e904c20bac0f7835d065e0d4c2dd81a5036201140d7857f0abe173c437802b0c2e110429a86db102a205c3a883030eba354c2e982bf0cc217bc0dc8712834b069485741ef83d20cec0cf8125834a085a090c24b0ae9040e129845a819f033c081811f88060cd2081c0cf0a821104081880f0aea0cd415585028207119c17283350cea140a067c035019e1b7c1a7804d08ca090c65d85a8819f01340f94035806a0df4067805304c2040a067c0cf05f20e9a085c3630025)))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc2a686e10d12184406a825d03e63ca482585d709520d0a06ac2b1030226aa041c0cb0106022c03d816702c2106c4f040cb8b9a027403d81670fb1028e0518a58813b03cc04e807b02ce058401085150242027c05e80cb0302062c06c851905721e144f0838701aa11b43c3878b0936418437c865b226e0bd434684d91465036604f87850642062c0c0851505be0ae41f780d914660bd452286930532270c1b48619037503661f785151b5e238c38f40cb81e6027409080bd00f60b7c161878501960c8414389c312ee1a3406c40cb81e61e141618967019601ec0b3816105be1464194849b0cb61a348f6922a865313bc33f42c38306048404f80f302b6059c16183210f0a130c48489a305ea0e0434d8896858703cc03d816702c20b7c19487848243027407980cb011201ec0ad816702c20b7c0908785058606040c1835113460bd4194818107021e1419083a90986173c44b435186521f2c19084c302661972194c46d0a32126c32d868d23da2b52161c0f302ce056c03d809d0042032c09083db0f0a0d444b383290a9a0584161817706c20d4c4b643619dca3b242548ede86a7259c21a800b0dba25dc915909315c50b0e236878506a2259c2a682c312da0fbc21a800b0dba25dc1a683a724560c8440a851924510d460c580a3058610dc52d42c39cd239bc2548e52824303cc03d816702c204844f08320850f0d844b3412182420604079815b02ce0a1c17a83810f0a1a6c261889682f314e41ac8183212a05e2143c121030603cc0c089a3026611bc0b381610cd21e14261868d05863bb2090c28706a20484079896312ce10743c2412186a603cc1a8809d00f6059c0b082f512ca0484050896708de0e2442c880320c241444b6438993860d8612d800a86a703cc1a88167026605dc23b896305ea0d4c4b24351813a03cc01081670316028c1a8813308ee28cc17a8a4506a70d4c349869b1cf50d4e079878486a303cc0b08167013a008405181218242393a143c16102ce0a1c079812081970b6c0654321833e0e244b7419f8302067a010c02103160d4a143cedd1ccd08ae11d8e968197027403d816702c211b406581198082024c1d140cb82ce01ec236816116ca059c03d854d100e059c0ad807b013a03cc065836f0249032e2a682df0f0a046417a822b018e173436e869b01960a1c0c5868d14ba0a6606c8a64850f0084138896e8457153440382118302060c83841198a9a201c0c340f3813a01ec0b3816101160214079811908da0b6c04982e905361844092c12504223fe4075903284230f2c0479002824b407c7f6839d2029024e28c809282330f0c2e640f38116059c0ad807b01e60bd403f8085013a05842a6846d20ca04648cd8c990b9a19241e18125050e08440c1869b0cd6032441082308423060c0648ac9153e08ac107823083bf04bc2ce83cb03fd04960cb887f20e903ce17a869b0116059c16d80f314b6297c34687ff042103ce03d816708da0bd403f80850116027403d815b02ce058483288430a9a173408c80c70536099464c90dd0c9204940798385071504960cb810904763b4208cc519074903ce45883b2818f1ffc1f88a8a813b01ec0ad816702c2146c063808b010a01fc8fa84ef0a9a0b6c04e811902164194079884303ee19246f44119a3ea13bc52d8a5f059e04940fb8118813b01ec0b391f509ea13cc277807f010a022c28d815b02c2077c1e182e1024a210c0fb809d1bd2066c1ac85dd0936043c32d809905320bd4009832701921aec40190610c1a2b545508b1485330bec1b0828f05320c820efc07b02ce01fc042808b02b60584079419b878a465a079d1f509de452c07981f7024b41943e982fa81e715348fa84ef0a36465c38686c309364812063c16700f6031c07981250302002c0cd870d0c12452a0cdc1830f9d04963c285470e1a17740c08ad5102a20140c18705050103ce063816700f61c34079870d229618247ae41198ffe0462079c6051eb9031e0b3807b02c200ec079812512ce25b43c2819b018e25bc20e87d704b6258c4bb82610015066e4c282db0ffe0b3c81190dd0636403a092c78502ce01ec079837d0076056c0b082df03360b6c3ff82cf024a05f478d419b86fa14dc04180c7226a0e2423184c303361a3456a8817216612d40be8e811d5e11f41d640f3830203ca092c98505b61ffc1678ea881e7059c03d815b02c2049417a81df01e50ae60c58a5a81e711b483287850d3611e4346903501e63aea0efc07b02c21e143ff84c3018e067e0c58a5c824b059c03d81250a360b7c2a685490dba14943c2868d033e3d7477e865b20c61aac1a687f514b61c0c1b4419f80f61e140b0819f018e1ffa0cfc16700f604942a68265033e1b0c56191af1bd5067e77e8f5c824b0bec01d816700f6056c0b0812523ea13bc3e98479033e020c4298f5c833f47d4277851b01d2181444080810392126a092c167229601ea065c89f1fd102ee4c78997133245bc4d0407b80f60bdc4e6807b05ea013407382f702160a0423a850b0f02133203dc167038e033c045804d00f6024417c8711017618442f380cb19320492065c3f10ffe157205dc1c7019e01ec17c80910116059c0b0819f093a077c2e685c91ca218dc1dc810308d624540c280bb0ffe032c108c2cf204102ee2ed85290906148c05d841283bf) (ReplayFast.packedGroup 6 0x4047fe42258c76174411285a50c4907ae0f58ff31c260f3c7f341eb853e07ac385900e853f38840758e2e85170a2c7fa42999f1a1c2c7c9427d84fa3fda145d0110e1638c209cc13915890a1e143808f079a385a143cfeb07a63892142c0e702160a020f1c4d703c509f638583d32025098671d83cd2035095e3858f1884a7060c38280c883232e6c5f38a5f159208b458a400782fa001c39a8190848f091c04783cd1c3d091e71683d31fe1082610490151c6a1c2c7fc405595922b1c55d8a0912222a7a029cbf914c62fac5cf8b1900aa014a122cc9b0552414c2e54119853606b408c420b8b0a16247fa4031800a00c401c8e12841308247f683cd1c3508261e9820a83b7253c01341b79da60a6c089417982f20c820d9d09315b9013602684bb0e0a456491c85dd0a5e12bc11e839e820f01340674011804a0042080ce390e16406207dc6050dc606da07ac305236d00b60ed802c81df03bc07a8e368033039c00c40658e7e22ec25584a71e3100ee13e8ee8803b13ec863401983023d72006c00d020e03ec0788e4d020203c4083800d1ba6003408380f101d2039c03d803b06e63abc34d86890bae06cc75a400d801a03a44f480e7222e44d46db807b02aa05b2006c0e7001a006489a801d24ae36da00ec0e7038e003400c863301c2037c1ae8099048d006608380f104ae01ec64c8e9f03a23a6a006c10701e204040e38019001a0074032814305f21fcc2e68019002e0c346e94065820e03c4080806500d6374a032c0e9038e146408380fb01e2040434d80650412019c6ea8dd1094e375a032c1c701ce15941c8868924a20dcc1ae807b0a0a370430485f4803b03ec08081c701d2039c032806f00da05bc00e8dc500b2072c6e1401d80de00348a3833b01c200740b98456834b0694351869f1d45069676186a51d4903fe87088e881d303a426b80e7139a03a426b809101fe1294122828a81ff03a426b84d506ba417407f80fb0a1a242425640ff81d2135c04885e881d303a407f8091034903fe07480ff02ce43a207fc10701e2040407485cd0dc6039c6db8dd30e92025460880fe81d303a4129425d83160da212bc10701e204046e94253820e03c40808dd301ce1e1412582ad059e388211ace1d011e38aa106cffb202e1c2c71b420b9c52023c71a40e984a6039c11a878509a6059c0ae816301e2041c10582570552420c32a913d01d20834909869b0411095e073908301ce44f407489c306dd094e11a84d301e203ec083820b026e039c3c290831d66061c4e1824b05b603a41678e4a8497060415c41f583ea2f92113c25d0496094c55441e183c2089a123c49508ae32b211bc6950a9d082e0c5825d06d107d61388bd8837f10d40ddc37d12d906d6167834882c30b6c156811082b70a1411b413983062832090c91d21f10096134833f22ee07a414281f906be009410a410d9f021a9a079c62d169606ac3ab40d9813a062c4b740d5813a0c8404e896f0a7a035454786e301b230441258a2681b3284404e825312dd035604e825d12dd02760008a8f01aa297404e8a91076e0934513409d81aa297404e8a1100022a3c1238a27010e29342478a8081ab0004547809d04ae284204ec0010a7a0274513803301aa297204ec001049a2a3a000c53d013a28440008a5d00661b8c2cf8a2706b629340da868f01b21a6c7d640d9906a07d204ec53d013a094452e82070486289a04ec53d0dc6094452e400186c60c8402880d501b2027400080f30492289a079ca4d0d1e2a0453b853d15160afc34d9187059e0fdc80b40d981aa0d8c3c7832081ab096c547409d86c6004c190400186c60c8419f8249144e07a42748285072622dc00088a90272085400f80b5037e0c641524089a1f2142a041c09d019e259c1ac837b138e1a3406c80831392022423184c30a2245cc14085470016186487c85f1102e42cc1d64083819e259c1bd80d505022b5440a880509a6020a06cc09f01e62724067837b12ce134c06c809f01e6272406ac0cf09a6469c06a40f381aa02741bd896722e624241408261134503561bd868d12ce0d644e385250016186487c8817216603544e4808908c6130c25985f10a220eba06ac00b019e0dec4e3896701aa12f426882cf07fe043206ac9c7001618641bd868d013a13c427284ef01aa082c2f886e7071a0ffa06ac0cf12ce0d641bd90f9102a201404e84f109ca13bc3ff808305020e342a6409d819e259c1ac837b138e14944e283ef01aa02740058619086a1a3487c83a722ae206c4e482cf09a217c425185150e99035606789c7138a0fbc4b3835906f61494346851501aa002c30c843521f20e9c40a881913921bc437d842909460b3c26885f081ab27141bd89c707de259c1ac80d5074e272206ac0cf06f6259c26980d501b30a0456a90930105035606784d306f61a344e389c30dba25fc053869d0ffe0b3c73587331cf5027606780d51392134c04e40d5938e27141f7896706b20e9c1bd409d813e2714067837b12ce13bc05e851513860a0456a8337102a1ddc390865b02f604a447440899392033c25e837b08c6259c4e385250d1a135c16784dc8107033c2778f512102196c4d1814111d101ee03d809d01960224041808b0c660be40b38707001615940f78611053e130c887408980f6027406580830116022417c815b02ce)) (q (ReplayFast.packedGroup 6 0x153400440d98a96002206bc5490011033e28e8008814f146c0044091801201f48fa807b01162044053836521d2024413887ff17dd029e00481b71fce0d94874808907ee02461f88bda81130fc45f2407d801247d403d808b00fa20447de81b7010f0e747d7407d801247d404583cb01d6002403d808b102206dc7d8404f82da01ec0b5403582b2014439b402585860c0c00d40118fb6002601281c7020e00248e18009038e033c04881070022021c01a845b08aa118424f83d510061d642f98528806b009412a80348023071c08381e1004a093401a40098012022405381c7019e047c0128035009e06bc1488241016a0042027c1c7019e047c012804f00fa0042053c1c7020e033c08584cd0a1611d41ac824e80fb009401a81c7019e027c05a807c8113009416d407d837212ba013c35b20be1a42012c02500fa0d6400480270c6e040c19b81c7019e06141398091101e022462f880322b2112c296853b045a10ba044d05d061e0be419c8141069e0a9c204865b028a05747a881111006030c904407d804a002401383390c6e040c03e8f510cb60364149407d804a138406b8802804f18dc0128103066e002401384e103fa136a013c637004a040c00480270122118466d849e804f18dc0128103004e04a403e9081100641848ff837880fb18dc012810300fa071c08384930aa21a3c8ff8815102e20148598f510cb6179c40080890906051c0da826e81131ffc24140278c6e040c28b84c10aa247fc40a8721100a009c102870480fb009400480910112203437e880320c218dc01281030a2e0cdc00480a7004e04a406d807d09c2063426d407d8c6e009408185170112203437e880320c2029c013812901b620243a9833706b247fc2a884610cca09e4180807d0911029e1fc8319014e47fc23040db804a002419c82f920ba0c3c481408987f200940048637020642047a891592472196c04484e708960ce406cc2f923b5035e830905106a9022601280910011013631a864a804b013475e81c7020e0134067808703c20d5c012808901ae03642fd8567014e14540e38107066a0cbc1ab80cf05ee140c56a8909102a14ac3908d6f02f604a413d827712561ffc37940d985aa036436487810a3d03663c0852881af02240e38107009a033c04380d7066a056c84040d7838e041c02680cf010e07841ad830510360bdc398836b01ae043c088888b05e607c414e40d7860e071c06780c300ee11ec0a282d305ae01bc2de80d70c5102260e38107009a033c04381e1004a090c24f404d804a03646098237009a071c2668359019e0224088404d899a0d640e380cf00fe0132044c0db009b01348498088846f0e54012c0d9038e041c8d284cd06b2009423a824f0a1500960e380cf234a013c266810705020b84257802507be083c2854025867e0bd42398025054a1a04131810907060a2210bc06f0629056e849821681b3060c1b181c70012047c06785230fae48ac34680d9102e1be417886ad097a1ffc04590a50215002611b8009038e033c12c811f0846145c0ad810a84b3002412d8034846f060c004c54f009e133428582ab07be08dc19481c7019e041c37480890d36206c81f87311c82030c210887504b2002481641a79d3221d208fc1c7020e047a0adc1c7019e0cdc08386e9030606bc270824920a20a8440a81a702b6201413586bf15ba1a6c16285dd0cb611a43fe4361a18e0d4e02085fe86a3023c6ef430386060b0c005425d84ba002a1a4c59d070a04e2198c2ad020108762e5871504390b8e1eb83cb073a38420f8c07b05c601fc04381f123650ac64d582b10cc62182080c2470201067636e819c80bb0c8c00580cf0fe60be416f863306621b8c067837b03e61a6c3ff904d00ba41b2198c323001623bc067432380360a4419b87e7100641844b68ad506f50a4619b87e710161fb42f184350c32190200dc96b0a720cc44f28349136e413c40a88051ea2456432d89df0646269c00d89c5019e0be40a084d3052212721a4c323134e006c75e89c486630c8c4d3801b138a033c370833106da26da198c323134e006c4e280cf0dc21edc4ef896b0d1e15c440b90b318ae0dea191c96b0646060c4e2432392d6033c19889df09a60dec3c0832313c90cc60678349136e49544f2833122be20243d383b106f50d26200837a8687406412385ff218d087e4e282711391048610c80ff86f6087c4bf834312f603fc4c3812106da0d244be835d12f224444af4121819e1b844c6812106b2257a1a4c343249e25ea07fc21f12fe0d0c4bd895f15aa205440280cf05f2134c0a0816d02e20c8c033898d1ea2196c39e80fe86870d0c4c6878112bd0d0e067925512fa19cc4af40d1937203444c7419d8a3a067218cc455014e13fa150c31907bd0126150804886530d641a684cc8633060c2cb430d86ca3f1a182c3571a9a2a8436b868d0a4d0b8e0e380ce858b035426682e30a450a8e1b28fba8527198c06a4291819e0a4426b84d307410a4614882930546012c43242a385521f2c0b8429382820a4475e8339054605c413587ad02d90a460678ecf058a0c14148829308da23a2182c339060a033c1628ecf07ce41ba182cf3122c10a2e3318976850f0a1c14542db8c3600d2161c3e3080a017a15ccebb0d423ae214fc97703060a0213ec27d1c650a6614c8dfa8203) (ReplayFast.packedGroup 6 0x51c047815b037602a41fb816d02ce0ef41b9830d03e905b60a38161028e0e1c099c1bb048d02a60a381bb070e02a4086c161048d02a60a381bb02ce0dcc042815d02c61774047815b097a05842c580a90b9608742d98133021a0244028830f062e04e411c8251046104361b9830d021904ce0a381bb011e042c0b6816702c60dcc5ed8b5502660bbc0b08ed882db042c0a381bb07a6023c089809f036205b41038d931fba05846f381cb1bf1068e0a3808f007205841a1416d97ba2f6c4848b5480af015c04783d31c11015e70383cd1f5d00e60a38111055a051c1b0811121ba007407c8039011e0f3470c85d1083e168c02b8de5032616142e68137023e041c104885b03ae072c1248e071bee1a643da864f03d5015e681811280730d8408980391c2207646818f4e80730d8408990dd003a160c1e983fb1c4e173408f8611041205b41c781d31bce015c01c87dd0fbe436c37b83970cd2068a0b6c5b31bf2340c0df40f98c6e011e0a385cc805f051c0b5401da30e0a1c1068f57014e431c02389d7003a00bc06c401d803a461c07c9011079e40ba07cc01d230e0f5c130402fa30e0a1c1068f57014e431c023841709fa012c4ea801d005e05b410c83cd1cda03e40ff42199ce205dc773420d841a00741e683cf02b640ba106c01d230e40441eb815b04c107fe10c81ff01fd05b60b6836102260d4c245840b0fc900768c382871c4a38c41e58261059a31e401782251c8605b41068047003908968c382871c4a38c41e5827304c108366e481771bb508161f2829a83f308340f5c23507a60f347f741d39c4a08046f3408d80920232031c41f00c5073e08380da811b023408841bf8396379a046c1bf01b60d4c0898095081a05842c787e507f2173431b8647011a073c0f581d31c923e520f5c1bf0b1e0f3472481d31f31073e0738e2f1c7638f471185d10b46107c22287990fc208943128dfd044218ba046c0db0b9a041c08981bf06a605843f280b5081a07ac046800503f20f3c0e78e3083f340440e7c201039d02360df808d022507ae0df811302c2036c2e6810706a61f9405a840d07ae0f2c71281cf040202346f341cf8ffe0e6c56441c982b2029c76941bf80920584077407d82b603a403e410d81922f745ed850f0cc61a3408686b8837719242e641ad83361a2416787ff201d0696324909e8337100c1fb801a81df07ac17181eb01de38540478e228323431c040804b02e1061e837905282333c2c2548f96820b03ac30c825c81df07ac1e683d31fd103ae12581ba81a313e4005406980420c84138861100d2061c80140c783022a1a01dc27f0075024e52d844314c5022e0d282b91d41022606880ef020a1a8c6ea4087810e002c0df801a810f008421b824a80fb0844145832080d30fc4190404980d2185c03d81190bf2022c042807f035e01242e490c7011a02d40568325040a016c64c87d50476075c092866b05c90126045807b00d204642fc807f00fa0eec06380490112016c0eb80930796021a049cfb101d63ef2044c08b00fe01f41dd807b023217e403480c7009206bc30b84f505960c7c049823b039d01260d7861709ea0a44024900f105e3abc2138b110476075c18f800480930a440d7861701b613d427284ef0c7a0c6c5f583c30c92075c04488810092016a063c07f01160eec03d819b0216022c2e68093811601ec0d780db00fa13bc0428649018e2204049406981b601fc045807d077613bc03d8085035e0184324806900260644440819b018e024e0a0809283370d94148419180d2036c08c808b00f606bc03090dd0bf217248d882e1047604960c18ed080d3036c03e84f10232022c03d81af00c219241e190dd0bf201fc1dd84f509de0214064806905c209bc19b90c723623944192823b0cd606443ff904680d301ec3f2812501b606bc063806905210466045807d010a046403083c301b613bc32489d70fca049604981c30282072208cc0610786036c083808b010a066c0db810f0232026403f83bb0c920dbc09282e920ea204c06383488233043c06d807f011601f41dd84ef00f602140728061020e0f0c32489d7023206b41b7812505d224040fc824519363c02063c0c70ffe0fc415e41ad835a024a048c05106821d0a03ec3bd00fa07c403d808b045a035c0db84ed019e0a440d7809085233efc7e4808f1f6502460db80db01130d940648069a1ba01a40eb81d101120c7c7ca808f0bbd0226002808f1eb101a67f98fe92002107c5f2866303ae07440928f531f1e414c034407d80f6022c03e8091045a06bc1b28089059e0fc45f7400991de00220cec19d00110a0685e80088233046400441e383c60022079c0f3001109ee31980088127024c004427996ca002207dc0fb001109de15f800884e70cb4004426f969600220cdc19b001100ce0198008847f08fc0044207840e0022132c3f30011096615a800882e705cc004424f86ea0022126c46d001109061328008846f181c004422d90220022114c69d001108161148008807b00f400441fd8b3e00220f8d1f50011078638680088387070c00441c78af60022001c003001106e64e18008836b452c00441afa1d200220c6c7f30011061633f800882f71d5c004416d8a8600220adc4d30011056628c8008828f135c004411f8dba0022083c6e30011040e370800881b7))) (q (q (ReplayFast.packedGroup 6 0xcc486e864910be00c2004c5650d1a018c2b2814702b6023c04381950d36002407583210a620b3c2018131202a08443318a64811f051c8c3408780c615940a3815b00f200240c6869b05f207e44d589d51cfa16cc22c407981d60c8429882cf026205e44b34063828e017c030c15b06dd017e0a3815b014e047c18980d880bb009402e805f12da01845ec82290809018653a827b0809017e02e818b12d901760c0802501d601740678839067a03fc0b9915a80bb01744f640578206036a012c025028e036c043810300ae006c02f8443030229d202bc05700c2031c0054061889e0c8c4f64057886a10dc005404da01640ac047903c807700ec8e6403980723c5412b8de0807300e41e683d31e25011e67790e705f2061a01ec5931356415201ac33b06e60dc41888a21104a01ec2c580db028e09cc1ee8100806700ac0198111021e00d42c881ab007a036c1f482ff0b9615a4026403d820e018201ac02b0222043c05a807b067606341b585550b16011a015c03500ae038401e800f012a099c317810901ca01c40158063013100d602b80e1007a003c04a82670c5e04240728071005602d42af85ad006a01e42e6814702d612040a083a880f3041c3254035816a00d4031c2f9031900ae05a833b0e0201e40158825006a073c0008840805701e42d7855f0ad60cec0318051062e0c4404b82dd03fa19f42e68147005602a405583c701fa19e40e5811881573dec0e58fa4815315dc31f8840805700ac04dc6790d3e116203cc0b500f20c440fe80998b9a171c0a3919c80f301e4028833b104a162c30581cf028e172a03cc33b03da20942fb8ef880c716b44434057807a0cec019835d00f207a465780571d8e342a02bc1e906ba3284763861e807b0cec01e803303d236d410a828d0e0100f619d80e10cbe220c089809b0132086c01e8047039e059c0c64047806a171a01ec0fb015600f2022c06f01bd00e61a88ddc806f3b340fc4031803a0014018827d0326082c10085a108be46a4326864f0fbe082437b858d029619f2003c2a705520cfc7814001828e056c000803700720d840b08047031a001c0b1815d19320334022866b00ae4374151405785e23c347d78fb51f06092415d84b100c501161b08fb906ca063402285af03a23e42022c5cb22aa16440228c9b0151001e01b8047031a051c0b0815b06c200e402b8365000d00e601b8047031a00040ad814706c200e40b1815d043a163464d8591008a042c054c85b1eaa075c7db4045819e047c3dc4039828e05840ad8361006e000402b8045043a164401c404582b6051c1b0800102c200dc02b8113022202540a981510052011401cc1dd03ae379201bc14702ce056c01b81b702c202b401c82f50d3602a40f5403982b6051c01b81b702ce05840998039048d02b60ad8147006e06dc0b38047020e043201bc1670226056c0a380b3218e00dc0b38111028e17340838330806f051c2e68037028e059c089840d02c21924123403782ce044c059815b028e431c01b40a98cd6060c09f4053825a2e7c5fc890514c500de0b38147022602d40af815b04de1fbc127816100720bd48328915024a001e766866b03d500060ad8147070e023c1e9803702c2000420a80d30fde001c0b3815f0346419417c82f5122a217c09281d300a9001e1c38037000209bc1f68415016602b444087ef01a6051c0b083d3011e001c70488130229001e0ad807f02c605740848843024e41943e98307061e0c5c07c81a902160dac63f805b00a601540d083c906662d645ad8b6103f628ca000c001028e056c01b816107a6023c0038113015205946ec813502560be40d14135870e011476587711a0607ac10482f508fe0ed2095c0a902ca051c047803702b60584000800707a6074c09c805103460dbc83c40a98002051c047803702c2001c1e98e09015204560eb8de6815300040a3808f006e056c0b080a9000e18fc02f818d07a638241b28bdd0226044404a8c6b008a04540b48ddf025621b415982171bf104ae0a3808f006e056c0b08001000e04440898095015218fc02f818d07a638241b28bdd008a04542c8821c822b2f6c061806d005229640a8890510d9001e0b3815d000e33cc78781d703a23bec18f8f08800f051c0b381af02c6056c08a85630abe163464d8135029a051c0b381af0b9a02140ae807f02b63b3407382d902562f440ce822106be042c1748007053a22c4756414d969221b45d682ed0cd23f0a09ac2af1932173c09a4115828e059c0d785cd02ba056c2e58715043a16b42d9864b023e045409ac135056e0acc7cb41358cb23e1208ac86d175a2ebc3eb8bb48153056c0a3801d02ce058c0ae8fc11dc63c740d78365022e133c175902510da163410e4001828e056c01b8161011e0fec1fe8271003a39b40ae81091e3a1734755817d000100de0a3816102da044c05483f9028e0f4c0478387029a08240d28dd9006e0b1c23f87730e2e04540af8ddf022e04d413a82830362379a08acdd90222044c1fc81691c1201b4267811503ed06960a3816d070e053410483d3011e059470483870b1606ec0d286a103d506ee1c38246829b05b40a383870152044c05a815b029a091a0b6c1470b9a02a40b1814702c202140ae8167011e18042fe8605031a48940ad8147043a0dbc38a824500260ba433590288153) (ReplayFast.packedGroup 6 0x3ad200cc013000209ec002800701ce1e8400c8009001e028c52c8a5b086e0054052842d143e1a6c1af8647219500661148000802b001400380e7023e06e405e8e7680270024000827b000a001c0a380db023e003c53280130c0a0062009c517028e090405382650822067c1c3846322b2198c2619110801f00140c08006801300140c58006800b000413d87850b8a027c11f8147049a0f0c02481a710ea002417a800f02160a140ac81e50582297c5ad851704c61994017812900090026000827b0f0a051c12683c30012004c15e878503060324335814922b1004e000827b0f0a051c1e1824d009221d4004823f05f6171406181a702b206140f282c1028213cc27a85250162013c24d81450dde1dc414787d120ee17741a3817f0e5a201412940098f0a08fc17d82df028e2a5c2848a5f0a2e002404e8159030a0504292849b235a196c0d9400988ba198c7d140078002051c13d8007078608fc16f8009001e0bd434d80150fea200c00988172166006c04e801d08c6130c22e868d151240d428883ac803b032433591c68037000413d8147078608fc004800f05ea21d4061801310361cc412685c50092069c720847b028a00bc8328043120222c403888670f1e049402a824316050056830801395aa027447087d7226d003e00085c5028e0f0c43a804904f6184400780a705d209dc8c18d0308b1003e000827b047e0bec0a383c30c2221d402480d709e613d40078277084a0a541748345045e1162007c1470092069c00780e500ee050c4f440098002051c06d8241049a171402481a7047e0f0c43a827b02b2079416080b10b8617040f18647005a00243e382fb0026098c11e80c9005e1134458841900de11643328a3316aa2d5c1078afa801305640a08670800f000413d8009053e00740c1801d002a0024000827b028e09341a685310656006c28981f3235a205440286bd0cb6001c0ac849b19ea05044b1401d800209ec4b3808322e608b44e440158002051c13d8015010607c200ac01506560004004814704f614c428b818324561a3440a8487000d0056000800904f60a7a004c001023e08a2000c0150002002406d9187019603bc32481e11b6e3cc400e4015831a005200ec08d03be048200ac015000200740468009048205ec0108983007e093413c80db023e0914034402181b6023492b806b035a03aa00ec0ef1d0605ba00ac001002a012c000824101b600240c887e50c92438a00ac08d02e201044c1400980023b340049187011a036c083868921ba324c01081748013461c004808d01de072420683910b1e1c540ba4009811a461c077840d0012036c86e801d015e008c0709135008a12fc4f480590029008e8c380db21ba041c04680ef039210341c88021811a03ac3ff831a803b461c06d90dd020e0234077858f18b6172c2d9822a80131854077400792ce416442c40058306076c0644003817a010c0d380be80030014000800300be0022001c0050002051c0ad8273230e001c083818d05f204dc0018035017a36dc4d58208800f00043c28147230e09cc0ad8007023e0072003c0010f0a051c8c3827302b6001c075802106420b3c1388fe6803b008419080eb04e20b3c7f840058002001400e8022800f001c3c24023828e3b3401180050002056c040814702ce06343c2868d02b6057479181631dd6045c7e883f91ff6133c1b7903a804700040b3818d0062008c0ad820502ce1e140a3815b0d1a3f447fd80e906ca087a011c03102b600140008167031a1e140a383bf037a42fc01182cf00fa4052018c001028e066c011c167031a03aa00ec167031a1e140a3815b000f1a34075840300f10016000814702b6033c08f80d9062600140cd805c800b047c06780d902ce063400087e901d2020a000c14702b6000400e816702ba058c042818d004606dc00383bd006e033c00287b91d9a04dc10e8031007100160dc8091050209a49128005031a075c01cc69b1fa21fa43354037828e007400383bd02b6008c0db8167000201847668fd3006321ac0264007828e056c00e816702c60574000811f00620424003861102c20b2c766803700b600ec1bf81d71f9e3c444628792806f0b2c766805b03ae3f42003c01d0062047c0b3807f02c6018415480071e0609ac0cb4031828e192408f815b003a059c0c6808502c600c41b782a9118641d4409403182b6000430882e91dd205dc7394023803a059c0c6808500fe058c0ae8001028e056c25e80a70b0e008c08f80310afa001401b861100260c9c174803b01922d645ad8b570a22080c8af4037810a058c0ae8167028e056c154863102f613dc1fa9065108500c60b1814700fe05740b3815b03ee00c483284f701e60912018c10902ce00040ad861105d208cc2b68fce804700040a3815b038e0964277831303ee1f4c832869b0c22004c174866b207500760a3815b003a008c08f83130791008e0a38161028e056c1b08147003a00c401b401d828e056c0db8161003a018c104401d803a051c0ad81b702c2040408f810705d100760a3815b036e0584080814702b606dc0b08001020e4374324827d003a17442c0814702c204440008ecd03f21a84060815f05ea00e43358ce10492008c14c4063828e056c0db816100c2047c0804061828e0182018c15b028e058408881130b0e0fe400083610c6e)) (q (ReplayFast.packedGroup 5 0x2436191c10eea241c02882f5001e060c12d88cc801f002c02481110186001400080530cd604ea006c00b0092044404685c5001a003c16880119092078a007c00b000a00040da400d80160124088806d000e02340d3800505f60544014835303c50016002800b828e003a004c001002233bc2c680130cf5001600280490002003400580090d220cec12a80fe80130014024800d00f60dcc0f9869b002a000400586890206164c07190471fc2038475f8009018a42343529166802b0014024800d00f63d8c07f800100920954005400d802a029c06b800d002e0004113401786ba0054002807b06d63d8c05380490002005c1f0818901ea16e48d8830a802f0d7400a800500f60dac1848f6306e613c4081800102f607842ca90a923622c8a00ac005009201ec1b9810300020054012913d01c23d8c0c08561014203dc7384015800a012405e800d86761a4400640118ac6328a002c00100360074002835b05ee138c14e800702e21a4475e802706760f442e68011017a15840128db7025e03fa008c01106ee050a002c01b003a036c08180010b9a011c01091051836001482e8017002212043e380150b8a103c04d8018802b417400085cd09021f1c1bb85c70ad6306c06d8103008e007c18e81e1228e230400a401f800207140158014802f006c00e80db00021734010800520ba306c24087c7002e007c2e2803306a602fa00fc001004a210200bc001002e007c0d381550d120094032400586ba0d9c002816e8043000400d91a2803b16bc000826c803716c400d87bf02dd006e00783ab001e0f640008057008e070c2d882f9009e3a341e04019827607bc22c40158696116415880c48027003c0ad801305f204f483783390282013c00a889b21e61eb200ac00f00260be40ad814101b6013c7b191a50d360012009c15b0002036c373824d0591003e00085cc8013040c4f683370a2e00244d482f906723af482e89b9061e097c0c78b6713cd00263c0896c800f08fc0464005847e0b9c11f8689028e001c0b8811b02aa01d40398107028e038c1f5858f02e208fc08180470b8e00241cc80250e6e073411180048013038c094808b018a034434682fd01da1f8c0ea4007847e051c12080670f5a007c06e81570382048c0cc8103020e0f9c0718279000e05ec13780b7042606ac77c8adf20a600340f9803c800f009405c8223227a02ea002c0e301a204ec347808914390006002800104f60024007868d0026296400380a314b610dc00a8a65014a10b450f8019193a39d434d81bd08e628cc8a286651ce50066009800104f600140038009001e1a3452c8a5b086e039c3d0801901e2) (q (ReplayFast.packedGroup 3 0x205440c881b100a1bec0068083012617c43ff84c301aa004c519908103ce001c52c838d0451001e28a83ef000e128c3a6400d8006000412d825c8013060400181830105001e1f785788007002c024808d034e093408885c5000a0004001815903ca06d402882c08007002c024808d034e044400385c5000a0004004804f0086000c1448901052e01c41f588671092166c0da4003801602342e28049022200440058009009e012404685c50086050c08e8e8d000e001408881a704820034001826f01ca163c17d800106be306c0a7400d801601240468009009e17140218111016a18e443340098016036c0038001001a) (ReplayFast.packedGroup 1 0x58005000208dc00280030002002400587850a4a13c427284ef04ba03ac082868d0ed6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30693 : (runProg 6 (evenMask 217) (s30693,get4 s30693 0) p30693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h24 h60 h63 h64 h76 h78 h79 h80 h84 h88 h103 h104 h107 h116 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,Z7750,(R u1 Z3 1)⟩,⟨(R u24 Z1108 24),Z4899,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,(R Z5753 u103 103),Z1943,Z1943⟩,⟨Z2774,Z6815,Z2774,Z2774⟩⟩,⟨⟨Z174,(R Z4248 u79 79),Z174,Z174⟩,⟨Z1323,(R (R Z5285 u79 79) u103 103),Z1323,Z1323⟩,⟨Z2157,(R Z6026 u64 64),Z2157,Z2157⟩,⟨(R Z2996 u124 124),Z7046,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4534,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u29 Z1477 29),Z5517,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6352,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,Z7315,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4803,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5633,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6584,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3649,(R Z7566 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3982 u79 79),Z7780,(R u65 Z29 65)⟩,⟨Z1148,(R Z5225 u79 79),Z1148,Z1148⟩,⟨Z1984,(R Z5794 u103 103),Z1984,Z1984⟩,⟨(R u63 Z2805 63),(R Z6848 u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u14 Z261 14),Z4374,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1353,Z5422,Z1353,Z1353⟩,⟨Z2188,Z6082,Z2188,Z2188⟩,⟨(R u60 Z3056 60),Z7121,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4599 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),(R Z5545 u107 107),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R Z6398 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3452,(R Z7370 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z894 20),Z4824,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1759,Z5661,Z1759,Z1759⟩,⟨(R u49 Z2586 49),Z6634,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3704,(R Z7617 u64 64),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,Z7823,(R u65 Z65 65)⟩,⟨Z1200,(R Z5243 u79 79),Z1200,Z1200⟩,⟨Z2039,(R Z5839 u107 107),Z2039,Z2039⟩,⟨(R (R Z2861 u52 52) u64 64),Z6876,(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4438 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1383,Z5449,Z1383,Z1383⟩,⟨Z2244,(R Z6140 u104 104),Z2244,Z2244⟩,⟨(R Z3183 u61 61),(R Z7169 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u76 Z501 76),Z4666,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1533 93),(R Z5575 u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u64 64),Z6438,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3508,(R Z7514 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R Z983 u84 84),Z4847,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5689,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u116 Z2660 116),Z6713,(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3758,Z7700,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4223 u79 79) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R Z5263 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u60 Z2950 60),(R Z6958 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4495,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1414,Z5479,Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6214,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3306,Z7258,Z3306,Z3306⟩⟩,⟨⟨(R u76 Z605 76),(R Z4770 u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5606,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2507 113),Z6534,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,Z7537,Z3589,Z3589⟩⟩,⟨⟨Z1042,(R Z4870 u107 107),Z1042,Z1042⟩,⟨(R u116 Z1854 116),Z5721,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2744,(R Z6771 u104 104),Z2744,Z2744⟩,⟨Z3818,Z7728,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,Z7764,(R u1 Z15 1)⟩,⟨Z1128,(R Z5211 u79 79),Z1128,Z1128⟩,⟨Z1949,(R Z5764 u103 103),Z1949,Z1949⟩,⟨Z2780,Z6830,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z182 76),Z4322,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1330,(R (R Z5290 u79 79) u103 103),Z1330,Z1330⟩,⟨Z2162,Z6036,Z2162,Z2162⟩,⟨(R u60 Z3002 60),Z7084,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z380,Z4539,Z380,Z380⟩,⟨(R u93 Z1486 93),(R Z5526 u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6364,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3373,Z7323,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z787 16),(R Z4807 u107 107),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1723,(R Z5639 u107 107),Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6592,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3672,Z7586,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3994,Z7794,(R u65 Z34 65)⟩,⟨Z1161,(R (R Z5229 u79 79) u107 107),Z1161,Z1161⟩,⟨Z1998,(R Z5803 u107 107),Z1998,Z1998⟩,⟨Z2820,Z6853,Z2820,Z2820⟩⟩,⟨⟨Z270,Z4388,Z270,Z270⟩,⟨Z1357,Z5427,Z1357,Z1357⟩,⟨Z2198,Z6106,Z2198,Z2198⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7138,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4626 u103 103) u107 107),Z459,Z459⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5552,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2384 45),Z6410,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3458,Z7395,Z3458,Z3458⟩⟩,⟨⟨(R Z930 u84 84),(R Z4830 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1763,Z5668,Z1763,Z1763⟩,⟨(R u49 Z2590 49),Z6676,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3713,Z7630,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4200 u79 79),(R Z7829 u64 64),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z5249 u79 79),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2043,(R Z5853 u107 107),Z2043,Z2043⟩,⟨(R u116 Z2877 116),Z6887,(R u116 Z2877 116),(R u116 Z2877 116)⟩⟩,⟨⟨Z310,(R Z4446 u107 107),Z310,Z310⟩,⟨Z1389,(R Z5458 u107 107),Z1389,Z1389⟩,⟨(R u60 Z2254 60),Z6154,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3205,(R Z7180 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z533 u12 12),(R Z4679 u107 107),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1554 29),Z5589,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6446 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3550,Z7519,Z3550,Z3550⟩⟩,⟨⟨Z988,Z4852,Z988,Z988⟩,⟨Z1822,Z5700,Z1822,Z1822⟩,⟨(R u116 (R Z2677 u84 84) 116),Z6726,(R u116 (R Z2677 u84 84) 116),(R u116 (R Z2677 u84 84) 116)⟩,⟨Z3763,(R Z7705 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4228 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),(R (R Z5269 u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z5992,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2962 60),(R Z7001 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u24 Z356 24),Z4515,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u60 Z1420 60),(R Z5484 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),(R Z6232 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7269 u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4774 u79 79),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1645,Z5612,Z1645,Z1645⟩,⟨(R u113 Z2511 113),Z6544,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R Z7543 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4877 u103 103) u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u116 Z1864 116),(R Z5727 u103 103),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2752,(R Z6798 u104 104),Z2752,Z2752⟩,⟨Z3824,Z7734,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R Z7771 u104 104),(R u65 Z21 65)⟩,⟨Z1140,(R Z5215 u79 79),Z1140,Z1140⟩,⟨(R Z1971 u104 104),Z5772,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2784,Z6839,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z200 1),Z4336,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R Z5296 u79 79),Z1341,Z1341⟩,⟨Z2178,Z6052,Z2178,Z2178⟩,⟨(R u60 Z3007 60),Z7088,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4556,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1490 93),(R Z5534 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6376,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3386,(R Z7345 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),Z4815,(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1734,Z5648,Z1734,Z1734⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6604 u104 104),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3680,Z7595,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4016,(R Z7799 u104 104),(R u1 Z38 1)⟩,⟨Z1192,(R Z5235 u79 79),Z1192,Z1192⟩,⟨Z2031,(R (R Z5817 u103 103) u107 107),Z2031,Z2031⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6858 u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z285,(R Z4399 u107 107),Z285,Z285⟩,⟨Z1363,(R Z5435 u103 103),Z1363,Z1363⟩,⟨Z2209,Z6120,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7148 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4632 u103 103),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1507 29),(R (R Z5560 u103 103) u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6418 u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3465,(R Z7493 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z934,Z4834,Z934,Z934⟩,⟨Z1787,Z5675,Z1787,Z1787⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6684,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3719,(R Z7689 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,(R Z4207 u79 79),Z7846,Z88⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z5253 u79 79),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2047,Z5954,Z2047,Z2047⟩,⟨(R Z2916 u61 61),Z6918,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z320,Z4462,Z320,Z320⟩,⟨Z1406,(R Z5467 u107 107),Z1406,Z1406⟩,⟨Z2279,(R Z6168 u64 64),Z2279,Z2279⟩,⟨Z3209,(R Z7207 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z541 76),Z4696,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1565 29),Z5594,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6500,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,(R Z7523 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z4857,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1829,(R Z5711 u107 107),Z1829,Z1829⟩,⟨(R u49 Z2682 49),Z6739,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3769,(R Z7710 u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4234 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),(R Z5273 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2144,(R Z6000 u104 104),Z2144,Z2144⟩,⟨Z2982,(R Z7011 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R Z4522 u103 103),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5495 u107 107),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2319 109),Z6250,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,Z7285,Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z4778 u79 79) u107 107),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5619 u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6556,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,Z7548,Z3635,Z3635⟩⟩,⟨⟨(R u93 Z1083 93),Z4884,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1894,Z5733,Z1894,Z1894⟩,⟨Z2757,Z6804,Z2757,Z2757⟩,⟨Z3840,(R Z7740 u64 64),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R (R Z7775 u64 64) u104 104),(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),(R Z5220 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,Z5779,Z1975,Z1975⟩,⟨(R u63 Z2795 63),Z6844,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4350,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1346,(R Z5303 u79 79),Z1346,Z1346⟩,⟨Z2184,Z6066,Z2184,Z2184⟩,⟨(R (R Z3047 u124 124) u127 127),Z7093,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4572,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1494 93),Z5538,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6388,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3422,(R Z7362 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4819,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z5656,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z6616 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3689,(R Z7605 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R Z7813 u104 104),(R u1 Z45 1)⟩,⟨(R Z1196 u88 88),(R (R Z5239 u79 79) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2035,(R (R Z5824 u103 103) u107 107),Z2035,Z2035⟩,⟨Z2843,(R (R Z6862 u64 64) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z295 u78 78),Z4414,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1374,Z5441,Z1374,Z1374⟩,⟨Z2214,Z6132,Z2214,Z2214⟩,⟨(R (R Z3179 u61 61) u64 64),Z7155,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4644 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1527 93),Z5567,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6430,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3496,Z7499,Z3496,Z3496⟩⟩,⟨⟨(R u20 Z945 20),(R Z4841 u103 103),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5682 u103 103),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2614 113),Z6696,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,Z7695,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4212 u79 79),(R Z7852 u64 64),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z5259 u79 79),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2053,Z5966,Z2053,Z2053⟩,⟨Z2942,(R Z6951 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z329,Z4486,Z329,Z329⟩,⟨Z1410,Z5474,Z1410,Z1410⟩,⟨(R (R Z2289 u107 107) u124 124),Z6196,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7239,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4704,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5601,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2495 49),Z6516,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3572,Z7532,Z3572,Z3572⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z4864,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u116 Z1847 116),(R Z5717 u103 103),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2719 113),Z6755,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3811,Z7723,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z139,(R Z4239 u79 79),Z139,Z139⟩,⟨Z1315,(R (R Z5279 u79 79) u107 107),Z1315,Z1315⟩,⟨Z2152,Z6012,Z2152,Z2152⟩,⟨Z2992,Z7017,Z2992,Z2992⟩⟩,⟨⟨Z366,Z4528,Z366,Z366⟩,⟨(R u76 Z1451 76),Z5504,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2323 109),Z6278,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z7310,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z688 14),Z4799,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6572 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3642,Z7559,Z3642,Z3642⟩⟩,⟨⟨(R u24 Z1098 24),(R Z4890 u107 107),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1924,(R Z5739 u107 107),Z1924,Z1924⟩,⟨Z2769,Z6809,Z2769,Z2769⟩,⟨Z3860,(R Z7745 u104 104),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,Z7751,(R u1 Z4 1)⟩,⟨(R u24 Z1109 24),(R Z5208 u79 79),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1945,Z5757,Z1945,Z1945⟩,⟨Z2775,Z6816,Z2775,Z2775⟩⟩,⟨⟨(R u76 Z176 76),Z4314,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1327,(R (R (R Z5286 u79 79) u103 103) u107 107),Z1327,Z1327⟩,⟨Z2158,(R Z6028 u64 64),Z2158,Z2158⟩,⟨(R Z2998 u124 124),Z7054,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z371 16),Z4535,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5521,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2329,Z6358,Z2329,Z2329⟩,⟨Z3352,Z7316,Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4804,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5634,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6586,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3651,Z7578,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3984 u79 79),(R Z7781 u64 64),(R u65 Z30 65)⟩,⟨(R u24 Z1154 24),(R Z5226 u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1987,(R Z5796 u107 107),Z1987,Z1987⟩,⟨(R u63 Z2807 63),Z6849,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u14 Z262 14),Z4378,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1354,(R Z5423 u103 103),Z1354,Z1354⟩,⟨Z2191,Z6086,Z2191,Z2191⟩,⟨(R u60 Z3062 60),Z7125,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4608,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,Z5546,Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z6400 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3454,(R Z7375 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z908,Z4827,Z908,Z908⟩,⟨Z1760,(R Z5664 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2587 49),Z6636,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3707,Z7625,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4194 u79 79),Z7824,(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5245 u79 79),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2040,Z5843,Z2040,Z2040⟩,⟨(R u116 Z2867 116),(R Z6877 u64 64),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z300,(R Z4440 u103 103),Z300,Z300⟩,⟨Z1384,Z5454,Z1384,Z1384⟩,⟨(R u60 Z2245 60),Z6142,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3195,Z7170,Z3195,Z3195⟩⟩,⟨⟨(R Z510 u78 78),Z4668,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1535 93),Z5577,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2467,Z6440,Z2467,Z2467⟩,⟨Z3531,Z7515,Z3531,Z3531⟩⟩,⟨⟨(R Z984 u84 84),Z4849,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1818,(R Z5693 u107 107),Z1818,Z1818⟩,⟨(R u116 Z2666 116),Z6717,(R u116 Z2666 116),(R u116 Z2666 116)⟩,⟨Z3759,Z7702,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4224 u79 79) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1261 29),(R Z5264 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2084 45),Z5986,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2958 60),(R Z6984 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4496,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u20 Z1415 20),(R Z5481 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6216,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3310,Z7260,Z3310,Z3310⟩⟩,⟨⟨(R u76 Z606 76),(R Z4771 u79 79),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1606,Z5608,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6536,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,(R Z7539 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u29 Z1044 29),Z4872,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u116 Z1858 116),Z5723,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2748,Z6795,Z2748,Z2748⟩,⟨Z3820,Z7730,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R Z7767 u64 64),(R u1 Z18 1)⟩,⟨Z1131,(R Z5212 u79 79),Z1131,Z1131⟩,⟨Z1957,(R Z5768 u107 107),Z1957,Z1957⟩,⟨Z2781,(R Z6831 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u76 Z185 76),Z4326,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1333,(R (R Z5292 u79 79) u107 107),Z1333,Z1333⟩,⟨Z2164,Z6046,Z2164,Z2164⟩,⟨(R u60 Z3003 60),Z7085,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4540,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1487 93),Z5527,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6366,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3375,Z7330,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4808,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1729,(R Z5641 u107 107),Z1729,Z1729⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6594,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3674,(R Z7587 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z35,Z3998,(R Z7795 u64 64),Z35⟩,⟨Z1167,(R Z5230 u79 79),Z1167,Z1167⟩,⟨Z1999,Z5807,Z1999,Z1999⟩,⟨(R (R Z2834 u103 103) u127 127),Z6854,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z276,(R Z4390 u103 103),Z276,Z276⟩,⟨Z1358,Z5432,Z1358,Z1358⟩,⟨Z2199,Z6108,Z2199,Z2199⟩,⟨(R (R u60 Z3075 60) u64 64),Z7140,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4627 u103 103) u107 107),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1504 29),Z5554,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6412,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3460,(R Z7397 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z931 u84 84),Z4831,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6678,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3715,(R Z7631 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4202 u79 79),Z7830,(R u65 Z70 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R (R Z5250 u79 79) u103 103),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2044,(R Z5855 u107 107),Z2044,Z2044⟩,⟨(R (R Z2890 u88 88) u104 104),Z6892,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z314,Z4450,Z314,Z314⟩,⟨Z1391,Z5459,Z1391,Z1391⟩,⟨(R u60 Z2256 60),Z6156,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3206,Z7185,Z3206,Z3206⟩⟩,⟨⟨(R Z534 u12 12),(R Z4687 u107 107),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1556 29),(R Z5590 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6448 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3551,Z7520,Z3551,Z3551⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z4853 u107 107),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1823,Z5708,Z1823,Z1823⟩,⟨(R (R u116 (R Z2678 u84 84) 116) u124 124),Z6734,(R (R u116 (R Z2678 u84 84) 116) u124 124),(R (R u116 (R Z2678 u84 84) 116) u124 124)⟩,⟨Z3764,(R Z7707 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4230 u79 79) u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R Z5270 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5994,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z7002,Z2965,Z2965⟩⟩,⟨⟨Z357,Z4516,Z357,Z357⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5486 u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2316 109),Z6238,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7270 u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4775 u79 79),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5613,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6550,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,(R Z7544 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4879 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u104 104),(R Z5728 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2753,Z6799,Z2753,Z2753⟩,⟨Z3827,Z7736,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7772 u104 104),(R u65 Z22 65)⟩,⟨Z1141,(R (R Z5216 u79 79) u107 107),Z1141,Z1141⟩,⟨(R Z1972 u104 104),(R Z5774 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,(R Z6840 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z201 1),(R Z4338 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1342,(R (R Z5298 u79 79) u107 107),Z1342,Z1342⟩,⟨Z2181,Z6058,Z2181,Z2181⟩,⟨(R u60 Z3009 60),Z7090,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4566 u107 107),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1491 93),Z5535,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6382,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3390,Z7353,Z3390,Z3390⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4816,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5653,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z6610 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3682,(R Z7597 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4020 u103 103),(R Z7800 u104 104),(R u1 Z39 1)⟩,⟨Z1193,(R Z5236 u79 79),Z1193,Z1193⟩,⟨Z2032,(R Z5818 u103 103),Z2032,Z2032⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6859 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z286,Z4402,Z286,Z286⟩,⟨Z1368,Z5436,Z1368,Z1368⟩,⟨Z2210,Z6126,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7149 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4636 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5561 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2395 45),(R Z6420 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,Z7494,Z3467,Z3467⟩⟩,⟨⟨Z936,Z4836,Z936,Z936⟩,⟨Z1788,Z5676,Z1788,Z1788⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6688 u64 64),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3722,Z7690,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4208 u79 79),(R Z7848 u64 64),(R u1 Z90 1)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R Z5254 u79 79),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2049,Z5958,Z2049,Z2049⟩,⟨(R u113 Z2921 113),(R Z6924 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z321,Z4464,Z321,Z321⟩,⟨Z1407,Z5468,Z1407,Z1407⟩,⟨(R u76 Z2281 76),Z6178,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7208,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4701,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5598,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2491 49),(R Z6502 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3566,Z7524,Z3566,Z3566⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z4860 u103 103),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,⟨(R u49 Z2688 49),(R Z6740 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3773,(R (R Z7711 u64 64) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4235 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R Z5275 u79 79),Z1304,Z1304⟩,⟨Z2145,Z6002,Z2145,Z2145⟩,⟨Z2989,(R Z7013 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z362 16),(R Z4523 u103 103),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1440,(R Z5497 u107 107),Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6258,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,Z7288,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4779 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5620,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6564,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3637,Z7549,Z3637,Z3637⟩⟩,⟨⟨Z1091,Z4885,Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z5734,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,(R Z6805 u64 64),Z2762,Z2762⟩,⟨Z3854,(R Z7741 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,Z7777,(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),(R Z5222 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),Z5781,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2796 63),Z6845,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4352,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,(R Z5305 u79 79),Z1347,Z1347⟩,⟨Z2185,(R Z6070 u104 104),Z2185,Z2185⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z7099 u104 104),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4583,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z5540,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6392,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3424,Z7363,Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4820 u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,(R Z5657 u107 107),Z1751,Z1751⟩,⟨(R u113 Z2557 113),(R Z6620 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3690,(R Z7608 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4033,(R Z7815 u104 104),(R u65 Z62 65)⟩,⟨(R Z1197 u88 88),(R Z5240 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2036,(R Z5828 u103 103),Z2036,Z2036⟩,⟨(R u24 Z2844 24),Z6864,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z296,Z4422,Z296,Z296⟩,⟨Z1380,Z5443,Z1380,Z1380⟩,⟨Z2215,Z6134,Z2215,Z2215⟩,⟨(R (R Z3180 u61 61) u64 64),Z7156,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z495,(R Z4651 u107 107),Z495,Z495⟩,⟨(R u93 Z1528 93),Z5568,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127),Z6432,(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3503,(R Z7500 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z962,(R Z4843 u107 107),Z962,Z962⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5683 u103 103),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2615 113),(R Z6700 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3737,(R Z7696 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4215 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z5260 u79 79) u103 103),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2054,Z5974,Z2054,Z2054⟩,⟨Z2946,Z6952,Z2946,Z2946⟩⟩,⟨⟨Z332,(R Z4490 u107 107),Z332,Z332⟩,⟨Z1411,(R Z5475 u107 107),Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z6198,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7240 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4714,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1580 93),(R Z5602 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2498 49),Z6518,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3574,Z7534,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z1003 20),Z4866,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1848,Z5718,Z1848,Z1848⟩,⟨Z2731,Z6759,Z2731,Z2731⟩,⟨Z3813,Z7724,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z141,(R Z4245 u79 79),Z141,Z141⟩,⟨Z1317,(R Z5280 u79 79),Z1317,Z1317⟩,⟨Z2154,Z6014,Z2154,Z2154⟩,⟨(R Z2993 u124 124),Z7020,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R Z4530 u107 107),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5510,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),Z6286,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,Z7311,Z3335,Z3335⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4800,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5628 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2520 113),Z6574,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3644,Z7562,Z3644,Z3644⟩⟩,⟨⟨(R u24 Z1099 24),(R Z4892 u107 107),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1936,(R Z5741 u107 107),Z1936,Z1936⟩,⟨Z2771,(R Z6810 u104 104),Z2771,Z2771⟩,⟨Z3861,(R Z7746 u104 104),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,Z7752,(R u1 Z5 1)⟩,⟨(R u24 Z1111 24),(R Z5209 u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1946,(R (R Z5762 u103 103) u107 107),Z1946,Z1946⟩,⟨Z2776,(R Z6817 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u76 Z178 76),Z4316,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1328,(R (R Z5287 u79 79) u103 103),Z1328,Z1328⟩,⟨Z2159,Z6030,Z2159,Z2159⟩,⟨Z2999,(R Z7060 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u24 Z372 24),Z4536,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1484 93),Z5522,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6360,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,Z7317,Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4805 u103 103),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6588,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3665,Z7579,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3990,Z7788,(R u65 Z31 65)⟩,⟨(R u24 Z1155 24),(R (R Z5227 u79 79) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1989,Z5798,Z1989,Z1989⟩,⟨Z2810,Z6851,Z2810,Z2810⟩⟩,⟨⟨Z263,Z4382,Z263,Z263⟩,⟨Z1355,(R Z5425 u107 107),Z1355,Z1355⟩,⟨Z2193,Z6090,Z2193,Z2193⟩,⟨(R u60 Z3068 60),Z7126,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4614,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1501 29),Z5547,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6406,Z2382,Z2382⟩,⟨Z3455,Z7381,Z3455,Z3455⟩⟩,⟨⟨Z926,Z4828,Z926,Z926⟩,⟨Z1761,(R Z5666 u107 107),Z1761,Z1761⟩,⟨(R u49 Z2588 49),(R Z6652 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3708,Z7628,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4198 u79 79),Z7825,(R u65 Z67 65)⟩,⟨(R u24 Z1204 24),(R Z5247 u79 79),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2041,Z5845,Z2041,Z2041⟩,⟨Z2868,Z6879,Z2868,Z2868⟩⟩,⟨⟨Z308,Z4442,Z308,Z308⟩,⟨Z1385,Z5455,Z1385,Z1385⟩,⟨(R u60 Z2248 60),Z6144,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3196,(R Z7172 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z512,(R Z4675 u107 107),Z512,Z512⟩,⟨(R Z1552 u78 78),Z5579,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2473,Z6442,Z2473,Z2473⟩,⟨Z3540,Z7517,Z3540,Z3540⟩⟩,⟨⟨(R Z985 u84 84),Z4850,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1819,(R Z5694 u107 107),Z1819,Z1819⟩,⟨(R (R u116 Z2675 116) u124 124),Z6718,(R (R u116 Z2675 116) u124 124),(R (R u116 Z2675 116) u124 124)⟩,⟨Z3760,Z7703,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4226 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1267 29),(R Z5266 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2089 45),Z5988,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2959 60),Z6988,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4498,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u60 Z1417 60),(R (R Z5482 u103 103) u107 107),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2313 109),Z6218,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7265 u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4772 u79 79),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5609 u103 103),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2509 113),(R Z6538 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3595,(R Z7541 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u29 Z1050 29),Z4874,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1859,(R Z5725 u103 103),Z1859,Z1859⟩,⟨Z2749,Z6796,Z2749,Z2749⟩,⟨Z3821,(R Z7732 u64 64),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7768 u64 64),(R u65 Z19 65)⟩,⟨Z1138,(R Z5213 u79 79),Z1138,Z1138⟩,⟨Z1968,Z5769,Z1968,Z1968⟩,⟨Z2782,Z6834,Z2782,Z2782⟩⟩,⟨⟨(R Z190 u84 84),Z4333,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1335,(R Z5293 u79 79),Z1335,Z1335⟩,⟨Z2176,Z6048,Z2176,Z2176⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7086,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4546,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1488 93),Z5528,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6368,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3382,Z7343,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4811,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1730,Z5643,Z1730,Z1730⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6596,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3675,(R Z7589 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4006,(R Z7796 u64 64),(R u1 Z36 1)⟩,⟨Z1174,(R Z5231 u79 79),Z1174,Z1174⟩,⟨Z2001,Z5809,Z2001,Z2001⟩,⟨(R Z2835 u127 127),(R Z6855 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z277,(R Z4392 u103 103),Z277,Z277⟩,⟨Z1359,Z5433,Z1359,Z1359⟩,⟨Z2204,Z6114,Z2204,Z2204⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7142,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4628 u103 103) u107 107),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1505 29),Z5555,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6414,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3462,Z7490,Z3462,Z3462⟩⟩,⟨⟨(R Z932 u84 84),(R Z4832 u107 107),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1770,Z5673,Z1770,Z1770⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6680,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3716,(R Z7632 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4203 u79 79),(R Z7832 u64 64),(R u65 Z71 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z5251 u79 79),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2045,(R Z5858 u107 107),Z2045,Z2045⟩,⟨Z2893,(R Z6893 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z315,Z4452,Z315,Z315⟩,⟨Z1394,Z5464,Z1394,Z1394⟩,⟨(R u60 Z2259 60),Z6158,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3207,Z7205,Z3207,Z3207⟩⟩,⟨⟨(R Z536 u12 12),Z4693,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5591,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6494,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3553,(R Z7521 u64 64),Z3553,Z3553⟩⟩,⟨⟨(R u20 Z991 20),Z4854,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1825,(R Z5709 u103 103),Z1825,Z1825⟩,⟨(R (R u116 (R Z2679 u84 84) 116) u124 124),Z6735,(R (R u116 (R Z2679 u84 84) 116) u124 124),(R (R u116 (R Z2679 u84 84) 116) u124 124)⟩,⟨Z3765,(R Z7708 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4231 u79 79) u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R Z5271 u79 79) u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z5996,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2978,Z7004,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z358 16),Z4518,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u60 Z1426 60),Z5489,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),Z6240,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,Z7275,Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4776 u79 79) u103 103),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1654 u88 88),Z5615,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2513 113),Z6552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,(R (R Z7545 u64 64) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4881 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z5730 u103 103),Z1871,Z1871⟩,⟨Z2754,Z6801,Z2754,Z2754⟩,⟨Z3829,Z7738,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R Z7773 u104 104),(R u65 Z23 65)⟩,⟨(R Z1142 u88 88),(R Z5217 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u104 104),(R Z5775 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2786,Z6841,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z221 65),(R Z4340 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,(R (R Z5299 u79 79) u107 107),Z1344,Z1344⟩,⟨Z2182,Z6062,Z2182,Z2182⟩,⟨(R u63 Z3018 63),Z7091,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z406,(R Z4567 u107 107),Z406,Z406⟩,⟨(R u93 Z1492 93),(R Z5536 u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6384,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3413,(R Z7354 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4817,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5654,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R Z6612 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3684,Z7598,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4030,(R Z7801 u104 104),(R u1 Z42 1)⟩,⟨Z1194,(R Z5237 u79 79),Z1194,Z1194⟩,⟨Z2033,(R Z5819 u103 103),Z2033,Z2033⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6860 u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z289,Z4404,Z289,Z289⟩,⟨Z1369,Z5438,Z1369,Z1369⟩,⟨Z2212,Z6128,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7150 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4642 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1509 29),(R Z5562 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6422,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3469,Z7496,Z3469,Z3469⟩⟩,⟨⟨(R u20 Z941 20),Z4838,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1789,Z5678,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z6690,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3725,Z7693,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4210 u79 79),Z7849,(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z5256 u79 79),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2050,Z5960,Z2050,Z2050⟩,⟨(R u113 Z2934 113),Z6949,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z323,Z4470,Z323,Z323⟩,⟨Z1408,Z5469,Z1408,Z1408⟩,⟨(R u76 Z2283 76),Z6182,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7212,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4702,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u29 Z1567 29),Z5599,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),(R Z6504 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3569,Z7528,Z3569,Z3569⟩⟩,⟨⟨(R u20 Z997 20),(R Z4862 u107 107),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1833,Z5713,Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z6741,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3774,Z7713,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4236 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,(R (R Z5277 u79 79) u103 103),Z1307,Z1307⟩,⟨Z2150,Z6004,Z2150,Z2150⟩,⟨Z2990,(R Z7014 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u24 Z363 24),(R Z4524 u103 103),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u76 Z1442 76),Z5499,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2321 109),Z6266,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,Z7307,Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4780 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5621,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R Z6568 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3639,Z7550,Z3639,Z3639⟩⟩,⟨⟨Z1095,Z4887,Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z5736,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z6807,Z2763,Z2763⟩,⟨Z3858,(R Z7743 u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,Z7778,(R u65 Z27 65)⟩,⟨Z1146,(R Z5223 u79 79),Z1146,Z1146⟩,⟨Z1978,Z5784,Z1978,Z1978⟩,⟨(R u63 Z2802 63),Z6846,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z244,Z4362,Z244,Z244⟩,⟨Z1348,(R Z5308 u79 79),Z1348,Z1348⟩,⟨Z2186,(R Z6072 u104 104),Z2186,Z2186⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7106 u64 64),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4590 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),(R Z5543 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6394,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3427,Z7365,Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4821,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,Z5658,Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R Z6624 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3691,Z7613,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R (R Z7816 u64 64) u104 104),(R u65 Z63 65)⟩,⟨(R Z1198 u88 88),(R (R Z5241 u79 79) u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2037,(R Z5830 u103 103),Z2037,Z2037⟩,⟨(R u24 Z2850 24),Z6865,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z297 u78 78),Z4426,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1381,Z5444,Z1381,Z1381⟩,⟨Z2242,Z6136,Z2242,Z2242⟩,⟨(R (R Z3181 u61 61) u64 64),Z7165,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z499 76),Z4654,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1530 93),(R Z5572 u107 107),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6434,Z2435,Z2435⟩,⟨Z3505,Z7512,Z3505,Z3505⟩⟩,⟨⟨Z979,Z4844,Z979,Z979⟩,⟨(R Z1814 u103 103),(R Z5685 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6708 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3739,(R Z7697 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4220 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z1220 20) 24),(R Z5261 u79 79),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2055,Z5976,Z2055,Z2055⟩,⟨(R u60 Z2947 60),Z6955,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4492 u107 107),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1412,Z5476,Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z6202 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3304,Z7250,Z3304,Z3304⟩⟩,⟨⟨(R u76 Z600 76),Z4715,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6520,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z7535,Z3575,Z3575⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z4868 u103 103),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u116 Z1852 116),(R Z5719 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2734,Z6769,Z2734,Z2734⟩,⟨Z3816,Z7725,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4246 u79 79),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1321,(R Z5281 u79 79),Z1321,Z1321⟩,⟨Z2155,Z6016,Z2155,Z2155⟩,⟨(R Z2994 u124 124),Z7029,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4531 u107 107),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u29 Z1468 29),Z5511,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R Z6292 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z7312 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z729 16),Z4801,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5630 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6576,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3645,Z7564,Z3645,Z3645⟩⟩,⟨⟨Z1105,Z4894,Z1105,Z1105⟩,⟨Z1937,Z5743,Z1937,Z1937⟩,⟨Z2772,Z6811,Z2772,Z2772⟩,⟨Z3864,(R (R Z7747 u64 64) u104 104),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7761,(R u1 Z12 1)⟩,⟨Z1120,(R Z5210 u79 79),Z1120,Z1120⟩,⟨Z1948,(R Z5763 u103 103),Z1948,Z1948⟩,⟨Z2778,Z6829,Z2778,Z2778⟩⟩,⟨⟨Z180,Z4318,Z180,Z180⟩,⟨Z1329,(R (R Z5288 u79 79) u103 103),Z1329,Z1329⟩,⟨Z2160,Z6034,Z2160,Z2160⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7082,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4538,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u93 Z1485 93),(R Z5524 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6362,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,Z7318,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z785 16),Z4806,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1712,(R Z5638 u107 107),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6590,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3671,Z7583,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3992,Z7789,(R u65 Z32 65)⟩,⟨(R u24 Z1158 24),(R Z5228 u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1996,(R Z5802 u107 107),Z1996,Z1996⟩,⟨Z2817,Z6852,Z2817,Z2817⟩⟩,⟨⟨(R u14 Z267 14),Z4386,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1356,Z5426,Z1356,Z1356⟩,⟨Z2197,(R Z6100 u64 64),Z2197,Z2197⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7137 u104 104),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z455,(R Z4624 u103 103),Z455,Z455⟩,⟨(R u29 Z1502 29),Z5549,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6408,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3456,Z7390,Z3456,Z3456⟩⟩,⟨⟨Z927,Z4829,Z927,Z927⟩,⟨Z1762,Z5667,Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z6674,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3710,(R Z7629 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4199 u79 79),Z7828,(R u65 Z68 65)⟩,⟨(R u24 Z1205 24),(R Z5248 u79 79),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2042,Z5848,Z2042,Z2042⟩,⟨(R u116 Z2871 116),Z6881,(R u116 Z2871 116),(R u116 Z2871 116)⟩⟩,⟨⟨Z309,Z4444,Z309,Z309⟩,⟨Z1388,Z5457,Z1388,Z1388⟩,⟨(R u60 Z2250 60),Z6150,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3198,Z7174,Z3198,Z3198⟩⟩,⟨⟨Z531,(R Z4676 u107 107),Z531,Z531⟩,⟨Z1553,Z5588,Z1553,Z1553⟩,⟨(R Z2482 u104 104),Z6444,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3547,Z7518,Z3547,Z3547⟩⟩,⟨⟨(R Z986 u84 84),(R Z4851 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1820,Z5698,Z1820,Z1820⟩,⟨(R (R u116 (R Z2676 u84 84) 116) u124 124),(R Z6723 u104 104),(R (R u116 (R Z2676 u84 84) 116) u124 124),(R (R u116 (R Z2676 u84 84) 116) u124 124)⟩,⟨Z3762,(R Z7704 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4227 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1278,(R Z5268 u79 79),Z1278,Z1278⟩,⟨Z2107,Z5990,Z2107,Z2107⟩,⟨(R u60 Z2961 60),Z6994,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z353,Z4506,Z353,Z353⟩,⟨(R u20 Z1418 20),(R Z5483 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7267 u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4773 u79 79),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1639,Z5610,Z1639,Z1639⟩,⟨(R u113 Z2510 113),(R Z6540 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3596,(R Z7542 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4876 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u116 Z1860 116),(R (R Z5726 u103 103) u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2750,Z6797,Z2750,Z2750⟩,⟨Z3823,(R Z7733 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7769 u104 104),(R u65 Z20 65)⟩,⟨Z1139,(R (R Z5214 u79 79) u103 103),Z1139,Z1139⟩,⟨Z1969,Z5770,Z1969,Z1969⟩,⟨Z2783,(R Z6838 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z195 1),Z4334,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1337,(R Z5294 u79 79),Z1337,Z1337⟩,⟨Z2177,Z6050,Z2177,Z2177⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7087 u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4547,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1489 93),Z5533,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6374,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3385,Z7344,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4814,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1733,Z5645,Z1733,Z1733⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6600 u64 64),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3677,Z7590,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4008,(R Z7798 u104 104),(R u1 Z37 1)⟩,⟨Z1186,(R Z5233 u79 79),Z1186,Z1186⟩,⟨Z2003,Z5812,Z2003,Z2003⟩,⟨(R Z2836 u103 103),(R Z6856 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z283,Z4394,Z283,Z283⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨Z2205,Z6118,Z2205,Z2205⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7145 u104 104),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4630 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5559 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2393 45),Z6416,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3463,Z7492,Z3463,Z3463⟩⟩,⟨⟨(R Z933 u84 84),Z4833,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1786,(R Z5674 u107 107),Z1786,Z1786⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6682,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3718,Z7688,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z87,(R Z4204 u79 79),Z7844,Z87⟩,⟨(R u24 Z1210 24),(R (R Z5252 u79 79) u107 107),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2046,Z5864,Z2046,Z2046⟩,⟨(R u49 Z2895 49),Z6910,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z317,Z4454,Z317,Z317⟩,⟨Z1395,(R Z5465 u103 103),Z1395,Z1395⟩,⟨(R Z2264 u12 12),Z6162,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3208,Z7206,Z3208,Z3208⟩⟩,⟨⟨(R Z537 u12 12),Z4694,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1564 29),Z5593,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6498,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3563,Z7522,Z3563,Z3563⟩⟩,⟨⟨(R u20 Z992 20),Z4855,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1827,Z5710,Z1827,Z1827⟩,⟨(R (R u116 (R Z2680 u84 84) 116) u124 124),Z6737,(R (R u116 (R Z2680 u84 84) 116) u124 124),(R (R u116 (R Z2680 u84 84) 116) u124 124)⟩,⟨Z3767,(R Z7709 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4232 u79 79) u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R Z5272 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R Z5998 u104 104),Z2136,Z2136⟩,⟨Z2979,(R Z7009 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u24 Z359 24),Z4520,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5494 u107 107),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2318 109),Z6242,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,Z7276,Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4777 u79 79),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1655 u80 80),Z5618,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z6554,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,Z7547,Z3633,Z3633⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4883 u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),(R Z5732 u107 107),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2756,Z6803,Z2756,Z2756⟩,⟨Z3830,Z7739,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R Z7774 u104 104),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),(R Z5218 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5777 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,Z6843,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),(R Z4346 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,(R (R Z5301 u79 79) u107 107),Z1345,Z1345⟩,⟨Z2183,Z6064,Z2183,Z2183⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7092,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4571,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z5537,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6386,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3417,Z7355,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4818 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,(R Z5655 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R Z6614 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3688,Z7603,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4031,(R Z7810 u104 104),(R u1 Z44 1)⟩,⟨(R Z1195 u88 88),(R Z5238 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2034,(R (R Z5823 u103 103) u107 107),Z2034,Z2034⟩,⟨Z2840,(R Z6861 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),Z4406,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1370,Z5439,Z1370,Z1370⟩,⟨Z2213,Z6130,Z2213,Z2213⟩,⟨Z3158,Z7154,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z488 76),(R Z4643 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5564 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2397 45),Z6424,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3471,Z7498,Z3471,Z3471⟩⟩,⟨⟨(R u20 Z944 20),Z4840,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1791,(R (R Z5681 u103 103) u107 107),Z1791,Z1791⟩,⟨(R u113 Z2613 113),Z6694,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3733,Z7694,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4211 u79 79),(R Z7851 u64 64),(R u1 Z92 1)⟩,⟨(R u24 Z1216 24),(R Z5258 u79 79),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2052,Z5962,Z2052,Z2052⟩,⟨(R u113 Z2939 113),Z6950,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z325,(R Z4482 u103 103),Z325,Z325⟩,⟨Z1409,(R Z5473 u103 103),Z1409,Z1409⟩,⟨(R u76 Z2286 76),Z6194,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7224,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4703,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5600 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2494 49),Z6514,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3570,(R Z7531 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z4863,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1836,Z5715,Z1836,Z1836⟩,⟨(R u113 Z2714 113),Z6746,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3810,(R Z7717 u64 64),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4237 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1310,(R Z5278 u79 79),Z1310,Z1310⟩,⟨Z2151,Z6010,Z2151,Z2151⟩,⟨Z2991,(R (R Z7015 u64 64) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u24 Z365 24),Z4526,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u76 Z1445 76),Z5501,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2322 109),Z6274,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z7309,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4782 u79 79),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5623,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6570 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3641,Z7557,Z3641,Z3641⟩⟩,⟨⟨(R u24 Z1096 24),(R Z4889 u107 107),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1920 u103 103),(R Z5738 u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,Z6808,Z2764,Z2764⟩,⟨Z3859,(R Z7744 u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3946,Z7779,(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),(R Z5224 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1983,(R Z5792 u103 103),Z1983,Z1983⟩,⟨(R u63 Z2804 63),(R Z6847 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z247,Z4370,Z247,Z247⟩,⟨Z1349,Z5420,Z1349,Z1349⟩,⟨Z2187,Z6074,Z2187,Z2187⟩,⟨(R u60 Z3055 60),(R Z7120 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4592 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),Z5544,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6396,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3451,Z7367,Z3451,Z3451⟩⟩,⟨⟨Z883,Z4822,Z883,Z883⟩,⟨Z1756,Z5659,Z1756,Z1756⟩,⟨Z2575,(R (R Z6628 u64 64) u104 104),Z2575,Z2575⟩,⟨Z3696,Z7615,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R (R Z7817 u64 64) u104 104),(R u65 Z64 65)⟩,⟨(R Z1199 u88 88),(R Z5242 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2038,(R Z5838 u107 107),Z2038,Z2038⟩,⟨(R u24 Z2856 24),(R Z6868 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z298 u78 78),Z4434,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1382,Z5445,Z1382,Z1382⟩,⟨Z2243,(R Z6138 u104 104),Z2243,Z2243⟩,⟨(R (R Z3182 u61 61) u64 64),Z7168,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4656,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1531 93),(R Z5573 u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2453 16),Z6436,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3506,Z7513,Z3506,Z3506⟩⟩,⟨⟨Z980,Z4845,Z980,Z980⟩,⟨(R Z1815 u107 107),Z5688,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2617 113),(R Z6712 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,Z7698,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4222 u79 79) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1225 24),(R (R Z5262 u79 79) u107 107),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2056,Z5978,Z2056,Z2056⟩,⟨(R u60 Z2949 60),Z6956,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4494,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1413,Z5477,Z1413,Z1413⟩,⟨(R u45 Z2302 45),(R Z6204 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3305,(R Z7257 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u76 Z601 76),(R Z4769 u79 79),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1590 93),Z5604,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z6532 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3578,Z7536,Z3578,Z3578⟩⟩,⟨⟨(R (R u20 Z1013 20) u52 52),Z4869,(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨Z1853,Z5720,Z1853,Z1853⟩,⟨Z2742,Z6770,Z2742,Z2742⟩,⟨Z3817,Z7727,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4247 u79 79),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1322,(R Z5283 u79 79),Z1322,Z1322⟩,⟨Z2156,Z6022,Z2156,Z2156⟩,⟨(R Z2995 u124 124),Z7039,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4532 u107 107),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1473 29),Z5516,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,Z7313,Z3339,Z3339⟩⟩,⟨⟨(R Z750 u13 13),Z4802,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5632 u107 107),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6582,Z2522,Z2522⟩,⟨Z3647,(R Z7565 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R u24 Z1107 24),Z4896,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1940,Z5745,Z1940,Z1940⟩,⟨Z2773,Z6813,Z2773,Z2773⟩,⟨Z3866,Z7749,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30693 ok30693)
