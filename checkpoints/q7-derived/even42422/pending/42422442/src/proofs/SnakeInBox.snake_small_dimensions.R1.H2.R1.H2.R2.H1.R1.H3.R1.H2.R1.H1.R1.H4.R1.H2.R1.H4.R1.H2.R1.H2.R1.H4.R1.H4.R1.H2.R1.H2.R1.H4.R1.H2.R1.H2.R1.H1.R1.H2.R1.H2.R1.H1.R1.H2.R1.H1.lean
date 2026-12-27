import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 100067235512366) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416017) (lf 138004279984232) (lf 5436416017) (lf 5436416017)) (node (lf 66528306159701) (lf 1153055655092715542) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 40133315338245) (lf 13423108168) (lf 40133315338245) (lf 40133315338245)) (node (lf 7010555477762724118670) (lf 9371954895824997842998) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 680011) (lf 140754334629998) (lf 680011) (lf 680011)) (node (lf 8121147497) (lf 9003056034351061729318) (lf 8121147497) (lf 8121147497))) (node (node (lf 10134659219) (lf 11543085072) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 1044920334828765192) (lf 516157) (lf 516157)) (node (lf 1925315) (lf 1153055654153191432) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 140753326932038) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 7896107270340352737310) (lf 12819095703) (lf 12819095703)) (node (lf 1026930679425286276) (lf 1071941933398343700) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117020816129425608) (lf 9076536755975767752724) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260741))) (node (node (node (lf 1335435) (lf 117660831105040) (lf 1335435) (lf 1335435)) (node (lf 3020251147) (lf 1144009971320356910) (lf 3020251147) (lf 3020251147)) (node (lf 8929188018558074372242) (lf 1044942876092203076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028021) (lf 1071953479344177188) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9597722763) (lf 917571) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 136353804124246) (lf 16308936883) (lf 16308936883)) (node (lf 9224371956932425629850) (lf 675614715594063880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 134152230699078) (lf 1040507) (lf 1040507))) (node (node (lf 117110136283283) (lf 963870381587218448) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 1130494775330652172) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 9076545758776975998988) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 9076870070726705397868) (lf 3244303) (lf 3244303))) (node (node (lf 88253503491431971867082756) (lf 9150395800859894513704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1130531059885998102) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 1153029266679037972) (lf 8389533805) (lf 8389533805)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 900812295390167080) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 7896107282434980642868) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269653250196) (lf 130852286480454) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440377399) (lf 8781587017975575740452) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 11543879818) (lf 1008922877850550356) (lf 11543879818) (lf 11543879818)) (node (lf 846776247694688404) (lf 9150548940839411433544) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17114587351) (lf 9002758780282980319240) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513900345131196) (lf 140753461706862) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84023517546408279781031942) (lf 1117009263874179088) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980091053) (lf 1130538755796418572) (lf 16980091053) (lf 16980091053)) (node (lf 7449927751) (lf 1153055654421626892) (lf 7449927751) (lf 7449927751)) (lf 3490077)) (node (node (lf 8412526040113556504708) (lf 7896161319033439420456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362699776136) (lf 936838890701586468) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826572574823) (lf 8560027923010472411158) (lf 69826572574823) (lf 69826572574823)) (lf 3309923))) (node (node (node (lf 1543626759) (lf 954870335466537012) (lf 1543626759) (lf 1543626759)) (node (lf 34637770711055) (lf 109963377180726) (lf 34637770711055) (lf 34637770711055)) (node (lf 8120885333) (lf 1130534363923857512) (lf 8120885333) (lf 8120885333)) (node (lf 140204310421719) (lf 1107982276497424422) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 96217938911367) (lf 783713199668314128) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418967) (lf 1130480481410842632) (lf 135801968418967) (lf 135801968418967)) (node (lf 942181) (lf 936823494653034504) (lf 942181) (lf 942181)) (node (lf 9445881521099197104318) (lf 9003074065242245660740) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1220745) (lf 98966650126366) (lf 1220745) (lf 1220745)) (node (lf 581699) (lf 1130485979774369812) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 1044931880103510030) (lf 66528037642281) (lf 66528037642281)) (lf 3244331)) (node (node (lf 8486285992611741450374) (lf 9371756731943835041836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1495239061718728716) (lf 1044926383417786406) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1657386792662171752) (lf 1071953478404653078) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3277173)))) (node (node (node (node (lf 548871) (lf 3473791) (lf 548871) (lf 548871)) (node (lf 97318121808009) (lf 9371765740242601426990) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192777) (lf 138004682637422) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329169461) (lf 7674593222366639472676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79791760605864921497911300) (lf 14227767363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715618958) (lf 13422690376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810635) (lf 792710509358055432) (lf 1810635) (lf 1810635)) (node (lf 8121131113) (lf 9076870032243798425638) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161207443) (lf 1135001672419213328) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 1130534357481406472) (lf 516139) (lf 516139)) (node (lf 1876069) (lf 792714907673067532) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 8781695128555888640080) (lf 3326211) (lf 3326211))) (node (node (lf 1835166) (lf 963857189192777758) (lf 1835166) (lf 1835166)) (node (lf 12027664485213765386246) (lf 140754333892628) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1117020816129196200) (lf 747678906701889556) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 136347495456784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 7896026217641687826484) (lf 15772000427) (lf 15772000427)) (node (lf 7852433429) (lf 1071964473856475204) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461525) (lf 882795691616272420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624270987) (lf 16644595832) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 136354475212896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138553499295956) (lf 7231862342004387381256) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056435) (lf 1062963873080770640) (lf 2056435) (lf 2056435))) (node (node (lf 117110136283269) (lf 14362001424) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056363) (lf 882790748511567884) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 1062946278478807052) (lf 15906676933) (lf 15906676933)) (lf 3490065)) (node (node (lf 88255274414894044026257412) (lf 116559507521576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028805) (lf 1130537656955863062) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 9002947938064399990804) (lf 8389500973) (lf 8389500973)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 963862685005709347) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 9298059832039456702516) (lf 130304007577741) (lf 130304007577741)) (node (lf 7986667543) (lf 17181139014) (lf 7986667543) (lf 7986667543)) (node (lf 113039213253971786519461942) (lf 9003056033251550101540) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 17043571204107) (lf 1008923977362178134) (lf 17043571204107) (lf 17043571204107)) (node (lf 9002857884217955877012) (lf 9372062992111659581512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114587295) (lf 96766150623240) (lf 17114587295) (lf 17114587295)) (node (lf 2089087) (lf 936856480001867844) (lf 2089087) (lf 2089087))) (node (node (lf 10671546503) (lf 138546787516432) (lf 10671546503) (lf 10671546503)) (node (lf 4228309023) (lf 1130485979371716622) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 792716007318929422) (lf 6912794663) (lf 6912794663)) (lf 3473695)) (node (node (lf 88859811084653856798556166) (lf 9150593959243499175976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1062939682415673380) (lf 1663051) (lf 1663051)) (node (lf 17114718443) (lf 1153011674626949142) (lf 17114718443) (lf 17114718443)) (lf 3260777))) (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (node (lf 11142328842320922066958) (lf 12214730806) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510256201) (lf 140754334580840) (lf 6510256201) (lf 6510256201)) (node (lf 140204310323383) (lf 8781532975879558823974) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 783713206178758790) (lf 86868935032848) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107989974220161190) (lf 1130485978969063432) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 843811) (lf 1107960283043250184) (lf 843811) (lf 843811)) (node (lf 141304358969569) (lf 1153055658179723332) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1269899) (lf 100066161770526) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 1130494775867523092) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820840) (lf 6051207677487115059220) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457327)) (node (node (lf 2751782949) (lf 117659287601196) (lf 2751782949) (lf 2751782949)) (node (lf 16040730767) (lf 1130534359494672422) (lf 16040730767) (lf 16040730767)) (node (lf 1657386792527921232) (lf 1153029266813255702) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3277175)))) (node (node (node (node (lf 1204357) (lf 286736) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 123156980039726) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15034097864) (lf 138005219508342) (lf 15034097864) (lf 15034097864)) (node (lf 139104933028083) (lf 9002758795676143108132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11342520455) (lf 14362001475) (lf 11342520455) (lf 11342520455)) (node (lf 11879694508) (lf 117661971955796) (lf 11879694508) (lf 11879694508)) (node (lf 1827019) (lf 9076437670186895654920) (lf 1827019) (lf 1827019)) (node (lf 136905775554793) (lf 936856486444400708) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3556941843) (lf 12080021520) (lf 3556941843) (lf 3556941843)) (node (lf 1548467) (lf 140747891343368) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 792716007184711692) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 9076861048134287851600) (lf 3383707) (lf 3383707))) (node (node (lf 417827) (lf 94569274638376) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 1130494776001740822) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 96766955929620) (lf 15906726091) (lf 15906726091)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 10603749406) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 134705007206597) (lf 140750642962500) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 936838887815823396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3020038157) (lf 16913031292) (lf 3020038157) (lf 3020038157)) (node (lf 7852171301) (lf 16912449648) (lf 7852171301) (lf 7852171301)) (node (lf 6510338079) (lf 9002749773083725561864) (lf 6510338079) (lf 6510338079)) (node (lf 1711436586065756220) (lf 1071984266475061352) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 47830836371475) (lf 16912449552) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074925) (lf 1130517865075179532) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 1153029266142167052) (lf 15369543845) (lf 15369543845)) (lf 3277077)) (node (node (lf 99517145063557) (lf 138549740404776) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436416009) (lf 1130494776941264932) (lf 5436416009) (lf 5436416009)) (node (lf 1135037413930598572) (lf 9076861015148939018260) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 11544059948) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 9150539922645040398388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135254830145746) (lf 1130533262801600592) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905775538391) (lf 9003083054849314373668) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 25840603766799) (lf 1135024766928781398) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691405335) (lf 9371909876321398472788) (lf 3691405335) (lf 3691405335)) (node (lf 15101321425) (lf 1107982274484158472) (lf 15101321425) (lf 15101321425)) (node (lf 14093884496544902398014) (lf 1107993268392083524) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14429642887) (lf 6715371534432717832222) (lf 14429642887) (lf 14429642887)) (node (lf 8523341855) (lf 137998239318030) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 738668408912248846) (lf 16577847527) (lf 16577847527)) (lf 3195173)) (node (node (lf 96218610196615) (lf 9372062974519473537064) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772246155) (lf 140754334023716) (lf 15772246155) (lf 15772246155)) (node (lf 140203773452463) (lf 8560036930209727168534) (lf 140203773452463) (lf 140203773452463)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 963870386754863158) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155303) (lf 7822320307239519846454) (lf 105015240155303) (lf 105015240155303)) (node (lf 12691900407449786155080) (lf 1130537662727225452) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9372063017957968363702) (lf 1044926379994955814) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 44531361882121) (lf 819747494782369808) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 1130494775062216712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 9002947931467330224136) (lf 1990885) (lf 1990885)) (node (lf 1157564759124410592) (lf 1071971067906097222) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 19059408916) (lf 109961766567966) (lf 19059408916) (lf 19059408916)) (node (lf 6778691653) (lf 1130511268542185492) (lf 6778691653) (lf 6778691653)) (node (lf 108807751488355205353373736) (lf 6125057704176870785044) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3211577)) (node (node (lf 7046766631) (lf 138550008840236) (lf 7046766631) (lf 7046766631)) (node (lf 122059750981774) (lf 140754334040102) (lf 122059750981774) (lf 122059750981774)) (node (lf 16577896691) (lf 140747555258390) (lf 16577896691) (lf 16577896691)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 109962102112272) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957384) (lf 139649654702126) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16309199059) (lf 107762541969476) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 96768029671460) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13490266249) (lf 15033172035) (lf 13490266249) (lf 13490266249)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (node (lf 2056403) (lf 9002677715489687502856) (lf 2056403) (lf 2056403)) (node (lf 136905708437736) (lf 114361021104198) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5704687637) (lf 1135006070465789968) (lf 5704687637) (lf 5704687637)) (node (lf 1564851) (lf 1130484879725854732) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 7674584201973245181964) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 9076861061328427384936) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 6715425583125804515368) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 1130511268676403222) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1107982275289464852) (lf 1941613) (lf 1941613)) (lf 3490125))) (node (node (node (lf 4630618117) (lf 774711505823563816) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 136351522422836) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 990909030104334484) (lf 127553751547974) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298262528114529304756) (lf 1107975676206039076) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 368653) (lf 963880284506996808) (lf 368653) (lf 368653)) (node (lf 134702322573477) (lf 139654889193596) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101321431) (lf 7231871349203642138632) (lf 15101321431) (lf 15101321431)) (node (lf 141304224653533) (lf 1099008063262589036) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10256777031044682629126) (lf 109958679560208) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107757) (lf 1130533258238197772) (lf 8389107757) (lf 8389107757)) (node (lf 7986815079) (lf 9076734909961325903884) (lf 7986815079) (lf 7986815079)) (lf 3326231)) (node (node (lf 6641602578041397330052) (lf 900812291967615016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455598217) (lf 1130511269615927332) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554371768492) (lf 792723704437309462) (lf 138554371768492) (lf 138554371768492)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 11677491246) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 9298167918430513791028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135254830145686) (lf 140754334384208) (lf 135254830145686) (lf 135254830145686)) (node (lf 140204444672183) (lf 1044931881714122790) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9961448981879698046982) (lf 1135030264486920288) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633258023) (lf 9150593984532266614870) (lf 65424633258023) (lf 65424633258023)) (node (lf 17248821469) (lf 8560172030501967134728) (lf 17248821469) (lf 17248821469)) (node (lf 141304358953151) (lf 9002947964452679057476) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7896026205551422750854) (lf 9297915704756752678942) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 1130533258372415502) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 9076536752677232869390) (lf 1908841) (lf 1908841)) (lf 3162407)) (node (node (lf 100617059360903) (lf 7379508371979579588652) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436383245) (lf 1130511269750145062) (lf 5436383245) (lf 5436383245)) (node (lf 62129856946281) (lf 96767090147350) (lf 62129856946281) (lf 62129856946281)) (lf 3482023))) (node (node (node (lf 747680011046158471) (lf 1116999922186387510) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 131403519221903) (lf 9371846809433940754486) (lf 131403519221903) (lf 131403519221903)) (node (lf 1549304248956272712) (lf 140754334613612) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9372058511608756486326) (lf 8560226090190170095654) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1225023080250851336) (lf 1116985074618007568) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8120606761) (lf 1130511267736879112) (lf 8120606761) (lf 8120606761)) (node (lf 1990887) (lf 9076861008551869251592) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1071984262045827142) (lf 3162371) (lf 3162371))) (node (node (lf 1288081174635470870) (lf 10604118046) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 117111478853765) (lf 1044920335634071572) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835899593) (lf 7674584206371291693076) (lf 136904835899593) (lf 136904835899593)) (lf 3350935)) (node (node (lf 57727112224777) (lf 954857686519414828) (lf 57727112224777) (lf 57727112224777)) (node (lf 130856783528078) (lf 16845766726) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577880243) (lf 9003056025554968707094) (lf 16577880243) (lf 16577880243)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 97318121824393) (lf 7896026214343152943150) (lf 97318121824393) (lf 97318121824393)) (node (lf 7584096337) (lf 129754184507500) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867093) (lf 792724804888477732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 40134926016521) (lf 13422362691) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959783715651750) (lf 116561655005256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1558312547588390986) (lf 1130538762775740532) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 8121147497) (lf 1153049059096592422) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013707411) (lf 900814488306286608) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 1130531058946473992) (lf 499763) (lf 499763)) (node (lf 1925283) (lf 792711609138135052) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 140753863868486) (lf 3285391) (lf 3285391))) (node (node (lf 14966579351) (lf 9150485867354883948574) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 1130534358286712852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129425576) (lf 1153011674492731412) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293509))) (node (node (node (lf 1597579) (lf 123158389325840) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 100067638165556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 1130531062973005892) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 1098975077108449316) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11476770955) (lf 1597552) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 1153003977105915912) (lf 15101305045) (lf 15101305045)) (node (lf 1007731) (lf 135251742343238) (lf 1007731) (lf 1007731))) (node (node (lf 12147925125) (lf 1116992771199516688) (lf 12147925125) (lf 12147925125)) (node (lf 1466523) (lf 96767426265100) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 882802293383659532) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 9076897092324469669996) (lf 3375377) (lf 3375377))) (node (node (lf 88255274414894044227608610) (lf 7379517376979811090472) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4899528713) (lf 1062934734277804054) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930605) (lf 1044916484390305812) (lf 68727060930605) (lf 68727060930605)) (lf 3293529))) (node (node (node (lf 10000343173) (lf 900827139132686376) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 8265042163909842763828) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 138004682096710) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 9002947946860493013028) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 94567463469188) (lf 116561319690324) (lf 94567463469188) (lf 94567463469188)) (node (lf 1098981675319574692) (lf 9298122893429356281928) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967038111) (lf 9076545756577952743432) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513900345000124) (lf 1108019660563857524) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671546515) (lf 1135023662652096528) (lf 10671546515) (lf 10671546515)) (node (lf 138551150149804) (lf 140747891376140) (lf 138551150149804) (lf 138551150149804)) (node (lf 7449927719) (lf 1153056753933271052) (lf 7449927719) (lf 7449927719)) (lf 3522845)) (node (node (lf 1368103) (lf 954855487496159272) (lf 1368103) (lf 1368103)) (node (lf 127556839309448) (lf 1130517866685792292) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129856897071) (lf 8707601875600417259542) (lf 62129856897071) (lf 62129856897071)) (lf 3342691))) (node (node (node (lf 2617368583) (lf 1008913530995081268) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 116560447045686) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510272585) (lf 1130537662458789992) (lf 6510272585) (lf 6510272585)) (node (lf 140204310421687) (lf 140749300875302) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671480967) (lf 10603446288) (lf 10671480967) (lf 10671480967)) (node (lf 135802505322663) (lf 698139315229851656) (lf 135802505322663) (lf 135802505322663)) (node (lf 827459) (lf 1044909887320539144) (lf 827459) (lf 827459)) (node (lf 9408965512754617893054) (lf 9076861041537218084932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10067542152) (lf 7822230222052832739358) (lf 10067542152) (lf 10067542152)) (node (lf 614467) (lf 738675560972320788) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 140749300678670) (lf 62129453998121) (lf 62129453998121)) (lf 3457325)) (node (node (lf 8486322021408760414342) (lf 100067101294636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1495254455284219916) (lf 1130531060959739942) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 13577312605488510992464) (lf 1107982275423682582) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3309941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 109962840309806) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843385361) (lf 134152231018612) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434676557187077582258228) (lf 8560036937906308562980) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9740205152082650513412) (lf 14228676692) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959233624260750) (lf 136352864600136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056413) (lf 9076428662987640897544) (lf 2056413) (lf 2056413)) (node (lf 991349) (lf 9076897053841562697766) (lf 991349) (lf 991349))) (node (node (lf 14161436819) (lf 1144008871808172048) (lf 14161436819) (lf 14161436819)) (node (lf 417835) (lf 1130537656016338952) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 7674512144379207122956) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 9003056057440805912656) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 9371909846634584522782) (lf 303139) (lf 303139)) (node (lf 12027736542807803314182) (lf 738675561106538518) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020815994978472) (lf 8560036929110215540756) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3227975))) (node (node (node (lf 1089541) (lf 138546787147792) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 8264961099116549947444) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 1130534361507938372) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 7674728330355460833316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7453250302387237781643) (lf 16912449571) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 738665110377365512) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 1098992670099800144) (lf 2056427) (lf 2056427))) (node (node (lf 954862087049461892) (lf 15033171984) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056347) (lf 1130511268005314572) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 1098975075497836556) (lf 15906676901) (lf 15906676901)) (lf 3522833)) (node (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899512329) (lf 1130538756467507222) (lf 4899512329) (lf 4899512329)) (node (lf 139104127639725) (lf 9076734914359372414996) (lf 139104127639725) (lf 139104127639725)) (lf 3473755))) (node (node (node (lf 11074117765) (lf 963877533915988008) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 9371846808334429126708) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426781003799) (lf 17181925446) (lf 65426781003799) (lf 65426781003799)) (node (lf 113038991888536552793096246) (lf 1153049058962374692) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 25839664226315) (lf 117655261069379) (lf 25839664226315) (lf 25839664226315)) (node (lf 1098981675319459988) (lf 9372081006510169096264) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1843297) (lf 936845488643768328) (lf 1843297) (lf 1843297)) (node (lf 69826975227999) (lf 1044942872669372484) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282224791) (lf 139646433361936) (lf 12282224791) (lf 12282224791)) (node (lf 8523341879) (lf 1130494775464869902) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 6125057700878335901710) (lf 16040927463) (lf 16040927463)) (lf 3490079)) (node (node (lf 88859811120682653817520134) (lf 1116985074618597416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614411) (lf 1071946881670430756) (lf 614411) (lf 614411)) (node (lf 140203773485231) (lf 792724803948953622) (lf 140203773485231) (lf 140203773485231)) (lf 3309929))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 136351656640566) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120967253) (lf 1071986464089030764) (lf 8120967253) (lf 8120967253)) (node (lf 140204310192311) (lf 9002893904764476096550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9346855575561) (lf 1116979577059786768) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161174) (lf 738675560167014408) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106994141370981130044981282) (lf 140746615734280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224751841) (lf 1153056757691367492) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 4093812749) (lf 7379517371482252951582) (lf 4093812749) (lf 4093812749)) (node (lf 1728707) (lf 96767426330644) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 6124994653782087483412) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506479)) (node (node (lf 22542605918217) (lf 123156845821996) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040681615) (lf 1130537658029604902) (lf 16040681615) (lf 16040681615)) (node (lf 1990771) (lf 936831191234428950) (lf 1990771) (lf 1990771)) (lf 3309943)))) (node (node (node (node (lf 1335429) (lf 1335312) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957412) (lf 11677859886) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1728595) (lf 17181311131) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 9076545771971115532324) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13490004103) (lf 14362894422) (lf 13490004103) (lf 13490004103)) (node (lf 11879694504) (lf 123159530176596) (lf 11879694504) (lf 11879694504)) (node (lf 2056415) (lf 6124985639985762959368) (lf 2056415) (lf 2056415)) (node (lf 141303956300009) (lf 1044942877501489220) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5704425491) (lf 900818886352863248) (lf 5704425491) (lf 5704425491)) (node (lf 1548459) (lf 140754333794312) (lf 1548459) (lf 1548459)) (node (lf 7852630117) (lf 1153003977374351372) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1153051260938453072) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 774711502401011752) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 96767426347030) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 936845489449074708) (lf 16040943819) (lf 16040943819)) (lf 3375437))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 117659824472116) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330671253) (lf 140754334285892) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513076) (lf 1044925280483328036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 139277) (lf 17046986878) (lf 139277) (lf 139277)) (node (lf 7852171285) (lf 17046683760) (lf 7852171285) (lf 7852171285)) (node (lf 8523604055) (lf 9076536749378697986056) (lf 8523604055) (lf 8523604055)) (node (lf 1711436586065690684) (lf 1099005864239333480) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 30238650327047) (lf 17046683664) (lf 30238650327047) (lf 30238650327047)) (node (lf 499765) (lf 1044920335097200652) (lf 499765) (lf 499765)) (node (lf 9003074085041038983332) (lf 140746884169740) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293461)) (node (node (lf 125906229469349) (lf 139649252048936) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 96768030367780) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833233580) (lf 9076897043945958047764) (lf 130307833233580) (lf 130307833233580)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 900814494413422636) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 9298113875234985246772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122060220809366) (lf 1130534362313244752) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905775538359) (lf 9076897052742051069988) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 25840603750411) (lf 123156241973344) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691307031) (lf 1117009263874408532) (lf 3691307031) (lf 3691307031)) (node (lf 17248821471) (lf 140749300629512) (lf 17248821471) (lf 17248821471)) (node (lf 14093884496544365527102) (lf 140750642266180) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14429905047) (lf 92369580261406) (lf 14429905047) (lf 14429905047)) (node (lf 12819292335) (lf 1044920335231418382) (lf 12819292335) (lf 12819292335)) (node (lf 16040911015) (lf 7674584203072756809742) (lf 16040911015) (lf 16040911015)) (lf 3260709)) (node (node (lf 127005338443943) (lf 95669054717996) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315529803) (lf 96768164585510) (lf 7315529803) (lf 7315529803)) (node (lf 16040911023) (lf 8707610882799672016918) (lf 16040911023) (lf 16040911023)) (lf 3375473))) (node (node (node (lf 10134610055) (lf 963877534855512118) (lf 10134610055) (lf 10134610055)) (node (lf 97318524477583) (lf 7896107283534492270646) (lf 97318524477583) (lf 97318524477583)) (node (lf 1549291054145634376) (lf 1108015261108060268) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9372063017957968232630) (lf 1098969576328708134) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1224988445433233416) (lf 11274616848) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3691421737) (lf 96767426232328) (lf 3691421737) (lf 3691421737)) (node (lf 1876163) (lf 9076734907762302648328) (lf 1876163) (lf 1876163)) (node (lf 141304291885280) (lf 1098992666072973382) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 19059408908) (lf 116558836432926) (lf 19059408908) (lf 19059408908)) (node (lf 5704818693) (lf 85222083837972) (lf 5704818693) (lf 5704818693)) (node (lf 136904835915977) (lf 792723704303091732) (lf 136904835915977) (lf 136904835915977)) (lf 3277113)) (node (node (lf 57727112241161) (lf 139649520484396) (lf 57727112241161) (lf 57727112241161)) (node (lf 130855844003982) (lf 107763951951940) (lf 130855844003982) (lf 130855844003982)) (node (lf 16443662547) (lf 8560226081394077073430) (lf 16443662547) (lf 16443662547)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 109964249595920) (lf 1335431) (lf 1335431)) (node (lf 1044931881915941000) (lf 7822320302841473335342) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14295916691) (lf 138001863196740) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 936845490522816548) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 900812293645844612) (lf 15033983072) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3557187603) (lf 139652204838996) (lf 3557187603) (lf 3557187603)) (node (lf 1728667) (lf 9076464691784659927048) (lf 1728667) (lf 1728667)) (node (lf 140754200477928) (lf 127555160834118) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182981059645083369476) (lf 1144013269854748688) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564843) (lf 738675560435449868) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 8707601870102859120652) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 1153051262549065832) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 7379508369780556333096) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 137998776188950) (lf 5436416071) (lf 5436416071)) (node (lf 7584194667) (lf 140749300727828) (lf 7584194667) (lf 7584194667)) (lf 3539277))) (node (node (node (lf 2483200005) (lf 810740302842593320) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 138550545711156) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1098999269653364884) (lf 138004279394374) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040562678857908) (lf 140748494782500) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 94567463469188) (lf 1144024269602144328) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702322573461) (lf 7896161336625625464904) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843423) (lf 747672309632122888) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 1108015262517346412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10256777044239291965458) (lf 1117002666804314128) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1024061) (lf 1071941932861472780) (lf 1024061) (lf 1024061)) (node (lf 7047274567) (lf 1153049057351761932) (lf 7047274567) (lf 7047274567)) (lf 3375389)) (node (node (lf 8412526040113757855906) (lf 9150485872852442087464) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595131529) (lf 90170355925028) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 7231862349700968775702) (lf 1957999) (lf 1957999)) (lf 3539297))) (node (node (node (lf 1543577607) (lf 819754099167117364) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 1135006070466281524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108007568553951382) (lf 1062977065811017832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440087) (lf 1062946280223637542) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 96217938911371) (lf 138546787516483) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 9372062999808240975958) (lf 65424633159703) (lf 65424633159703)) (node (lf 17248821457) (lf 9002893888271801679880) (lf 17248821457) (lf 17248821457)) (node (lf 140204310388927) (lf 9076734940747651481668) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1237141) (lf 94568603549726) (lf 1237141) (lf 1237141)) (node (lf 17114325167) (lf 1071941932995690510) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642343) (lf 9076545759876487626766) (lf 66528037642343) (lf 66528037642343)) (lf 3260711)) (node (node (lf 127005875364007) (lf 7822230229749414133804) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315529741) (lf 91269867552806) (lf 7315529741) (lf 7315529741)) (node (lf 62129856946257) (lf 936845489583292438) (lf 62129856946257) (lf 62129856946257)) (lf 3506545))) (node (node (node (lf 1122313) (lf 1135014320695902262) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 963870383332311094) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549304248956256328) (lf 1130537662861443182) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2039929) (lf 9076734924254977064998) (lf 2039929) (lf 2039929))) (node (node (lf 1225023080250834952) (lf 1144006672784883728) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1405189058061565992) (lf 85221278531592) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1892547) (lf 1153051256106614792) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 1099005860212703302) (lf 3195139) (lf 3195139))) (node (node (lf 1288081174635470862) (lf 136350046027806) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 125908377182341) (lf 1130531059751780372) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835899561) (lf 8560027921910960783380) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)) (node (node (lf 7046766601) (lf 9298113870836938735660) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 114361021718608) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 1153049058022850582) (lf 16309182643) (lf 16309182643)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 128104984289447) (lf 8264961095818015064110) (lf 128104984289447) (lf 128104984289447)) (node (lf 6510223377) (lf 138004548419692) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867061) (lf 7231871364596804927524) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9740061023700435124228) (lf 13423370312) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781442908838841073806) (lf 117661166649416) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1827037) (lf 140754334679156) (lf 1827037) (lf 1827037)) (node (lf 991351) (lf 9076861025044543668262) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 94565516541968) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 1062934733338279944) (lf 499755) (lf 499755)) (node (lf 1990851) (lf 9076437672385918910476) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 140753998102598) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140077751713934) (lf 9298059819944828796958) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276495052932) (lf 1130537656821645332) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1049465172316979368) (lf 792724803814735892) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342661))) (node (node (node (lf 1335443) (lf 7516741648) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 7379517383576880857140) (lf 11745468587) (lf 11745468587)) (node (lf 7852433477) (lf 1062957274601717828) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205941) (lf 1107982276363206692) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624254603) (lf 16644333688) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 139652339056726) (lf 16308953267) (lf 16308953267)) (node (lf 16980386013) (lf 6125057697579801018376) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 17181311046) (lf 2072827) (lf 2072827))) (node (node (lf 14295408773) (lf 13422362640) (lf 14295408773) (lf 14295408773)) (node (lf 2056371) (lf 96766419492876) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 96766419058700) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 1153055660864077932) (lf 3408145) (lf 3408145))) (node (node (lf 88255274378863047984037892) (lf 819747498674798632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 1130533258909286422) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194605) (lf 1098959680724058132) (lf 7584194605) (lf 7584194605)) (lf 3342681))) (node (node (node (lf 11074084997) (lf 954855490918711336) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 900818889037381684) (lf 130304007577765) (lf 130304007577765)) (node (lf 7986667591) (lf 138005084799046) (lf 7986667591) (lf 7986667591)) (node (lf 69827109511223) (lf 9076734923155465437220) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11543879812) (lf 1135023667417153620) (lf 11543879812) (lf 11543879812)) (node (lf 1098981675319574676) (lf 1135017065582559304) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2089183) (lf 1153012773199069192) (lf 2089183) (lf 2089183)) (node (lf 9445872513899808129212) (lf 140753864360052) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282159251) (lf 1117010363385823248) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 140754333827084) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 6051198666989325418510) (lf 7986798663) (lf 7986798663)) (lf 3359007)) (node (node (lf 30239724216359) (lf 9298113868637915480104) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557309112456) (lf 1044925283906158628) (lf 127557309112456) (lf 127557309112456)) (node (lf 69826572574767) (lf 9002749780780306956310) (lf 69826572574767) (lf 69826572574767)) (lf 3178857))) (node (node (node (lf 4764852231) (lf 107214464221236) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 117659958689846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8120967255) (lf 1130538761970434152) (lf 8120967255) (lf 8120967255)) (node (lf 135805995245751) (lf 882796791127900198) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11745222791) (lf 900806791724777488) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 1130484879457419272) (lf 135801968320663) (lf 135801968320663)) (node (lf 827427) (lf 1062924286098456584) (lf 827427) (lf 827427)) (node (lf 141304359002361) (lf 1153051260133146692) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1302683) (lf 810734801861902366) (lf 1302683) (lf 1302683)) (node (lf 680003) (lf 1130493676355878932) (lf 680003) (lf 680003)) (node (lf 66527500509225) (lf 9076734911060837531662) (lf 66527500509225) (lf 66527500509225)) (lf 3506477)) (node (node (lf 8486322024707295297670) (lf 109962706092076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495254455284170764) (lf 1062940781927301158) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1657386792662171728) (lf 140749300744214) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3342709)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 116559910174766) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 138005085290612) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434528969722038816768052) (lf 8707610890496253411364) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9740205152083120300038) (lf 14362001443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318524526761) (lf 138551887888456) (lf 97318524526761) (lf 97318524526761)) (node (lf 1810587) (lf 1152998479547695112) (lf 1810587) (lf 1810587)) (node (lf 991337) (lf 1153055656166457382) (lf 991337) (lf 991337))) (node (node (lf 7748434236364146507923) (lf 11677319184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751533025017898) (lf 1107970729612066824) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7852597349) (lf 1153002877862707212) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 9076843033735778336848) (lf 3482023) (lf 3482023))) (node (node (lf 319523) (lf 1134993975838375966) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 1130493676490096662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 9002758786880050085908) (lf 7449976939) (lf 7449976939)) (lf 3260743))) (node (node (node (lf 872488965) (lf 138551552344080) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 9150404814656219037748) (lf 15772016811) (lf 15772016811)) (node (lf 134704470319301) (lf 1130537660042870852) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 8707745998485074772004) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1155085) (lf 16912769148) (lf 1155085) (lf 1155085)) (node (lf 3557187621) (lf 139653010145376) (lf 3557187621) (lf 3557187621)) (node (lf 6510338135) (lf 7674584199774221926408) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 1107999869354557520) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 917520) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 137998105100300) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 140749300662284) (lf 16443547845) (lf 16443547845)) (lf 3358995)) (node (node (lf 95119098552453) (lf 123156577386536) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 140754333909014) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 9003056024455457079316) (lf 139104127590573) (lf 139104127590573)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 1135014319756378152) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 8265096207105371308084) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 1130531063778312272) (lf 65426780905495) (lf 65426780905495)) (node (lf 113039213253971785714155574) (lf 9076861023945032040484) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 17043571204103) (lf 117660831318102) (lf 17043571204103) (lf 17043571204103)) (node (lf 1499191) (lf 963886876006727764) (lf 1499191) (lf 1499191)) (node (lf 193520556818512) (lf 1071953477465128968) (lf 193520556818512) (lf 193520556818512)) (node (lf 69826975227967) (lf 1062957271447289924) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14429708439) (lf 1135043453861691408) (lf 14429708439) (lf 14429708439)) (node (lf 4228243487) (lf 96767426281486) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 792723703900438542) (lf 16577798375) (lf 16577798375)) (lf 3522847)) (node (node (lf 88859811120685952352403462) (lf 1134999473396514856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1925323) (lf 1130537657895387172) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 747680006213517334) (lf 16040943791) (lf 16040943791)) (lf 3342697))) (node (node (node (lf 9597689991) (lf 900819991971561526) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 138550679928886) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120868937) (lf 1130534364192292972) (lf 8120868937) (lf 8120868937)) (node (lf 135805189939383) (lf 1153029267886997542) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 44531361898509) (lf 1144001175226662928) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107986125593821334) (lf 1130493675550572552) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581)) (node (lf 1157564759124410592) (lf 1044949469739221062) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 156134677839884) (lf 7896026205547059920926) (lf 156134677839884) (lf 156134677839884)) (node (lf 1613893) (lf 96766956363796) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 792716007721582612) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424567)) (node (node (lf 57727112241189) (lf 11543642156) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845455) (lf 1107976778201088038) (lf 16040845455) (lf 16040845455)) (node (lf 7986913395) (lf 1044917583901933590) (lf 7986913395) (lf 7986913395)) (lf 3342711)))) (node (node (node (node (lf 1597573) (lf 548880) (lf 1597573) (lf 1597573)) (node (lf 8560081976655523119240) (lf 136351119769646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7718215763) (lf 17181311099) (lf 7718215763) (lf 7718215763)) (node (lf 136905641320629) (lf 1153012775078117412) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11342520453) (lf 15033172003) (lf 11342520453) (lf 11342520453)) (node (lf 11879678120) (lf 14227996756) (lf 11879678120) (lf 11879678120)) (node (lf 1826971) (lf 7231790284410349322248) (lf 1826971) (lf 1826971)) (node (lf 141303956283625) (lf 1062957276011003972) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3556941829) (lf 954862082686615568) (lf 3556941829) (lf 3556941829)) (node (lf 1548443) (lf 1130481581190922252) (lf 1548443) (lf 1548443)) (node (lf 7315693637) (lf 792723703766220812) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 9076897076931306881104) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 9297933724652820332584) (lf 1368227) (lf 1368227)) (node (lf 4899528773) (lf 138000521674774) (lf 4899528773) (lf 4899528773)) (node (lf 16040943787) (lf 1062946279015677972) (lf 16040943787) (lf 16040943787)) (lf 3391821))) (node (node (node (lf 1409392645) (lf 107212987826206) (lf 1409392645) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 123157382692916) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 134704470204565) (lf 114359611818054) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618382004) (lf 1062939679261245476) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3020038157) (lf 17046683715) (lf 3020038157) (lf 3020038157)) (node (lf 64324987297813) (lf 138555109113976) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376054815) (lf 1153011673687425032) (lf 6376054815) (lf 6376054815)) (node (lf 141304224719085) (lf 1108013063494090856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 47832447049751) (lf 954873077803057168) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 1130531059214909452) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 8707800028486463782924) (lf 1892455) (lf 1892455)) (lf 3162391)) (node (node (lf 99517413499013) (lf 7822320299542938452008) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028745) (lf 138000521789476) (lf 7047028745) (lf 7047028745)) (node (lf 138554371817644) (lf 1153055654958497812) (lf 138554371817644) (lf 138554371817644)) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 954857689941966892) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 8265105214304626065460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108007568553951382) (lf 1130537660848177232) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672231) (lf 882802295128490022) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9961376916589078724614) (lf 123158389456992) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7986405415) (lf 9298276022413756923988) (lf 7986405415) (lf 7986405415)) (node (lf 141302345474257) (lf 882780298453483528) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457101795695841518534718) (lf 8560226106682844512324) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100615985488019) (lf 7379454321087469649950) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 1130531059349127182) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 8560027918612425900046) (lf 16577781927) (lf 16577781927)) (lf 3309861)) (node (node (lf 100616656707719) (lf 7822203208151649861676) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315480645) (lf 138000521805862) (lf 7315480645) (lf 7315480645)) (node (lf 17114718383) (lf 1153012774138593302) (lf 17114718383) (lf 17114718383)) (lf 3408241))) (node (node (node (lf 11208351879) (lf 1008913531129298998) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221927) (lf 9150485880549023481910) (lf 131403519221927) (lf 131403519221927)) (node (lf 1549304248956272724) (lf 1108015258960576620) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9150697582724241866934) (lf 1107976775717666854) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389073414974177288) (lf 900812289282998288) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8120623157) (lf 138000521560072) (lf 8120623157) (lf 8120623157)) (node (lf 1876131) (lf 1153035862943596552) (lf 1876131) (lf 1876131)) (node (lf 141304291852512) (lf 1107999865461932102) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 1302559) (lf 117658348077086) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 137998641971220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915945) (lf 7231862348601457147924) (lf 136904835915945) (lf 136904835915945)) (lf 3359035)) (node (node (lf 2751766537) (lf 7822320301741961707564) (lf 2751766537) (lf 2751766537)) (node (lf 1071978771065159822) (lf 138001864065092) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16443662515) (lf 9076734915458884042774) (lf 16443662515) (lf 16443662515)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 116561319460880) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 7896107279136445759534) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 936856485035114564) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 1044931881579905060) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1138699) (lf 917539) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 2056395) (lf 1153002877594271752) (lf 2056395) (lf 2056395)) (node (lf 140754200461544) (lf 129754184122438) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12147925139) (lf 12214255632) (lf 12147925139) (lf 12147925139)) (node (lf 1564827) (lf 1130493675819008012) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 1153011673955860492) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 1153055660595642472) (lf 3162383) (lf 3162383))) (node (node (lf 29140078370853) (lf 7822230227550390878248) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 1130517865746268182) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389501035) (lf 7674728321559367811092) (lf 8389501035) (lf 8389501035)) (lf 3178841))) (node (node (node (lf 4630683653) (lf 11274616867) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 139650057355316) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098995421161226388) (lf 129752774836294) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 8560226089090658467876) (lf 2023543) (lf 2023543))) (node (node (lf 9463480452) (lf 963886879429279828) (lf 9463480452) (lf 9463480452)) (node (lf 103915996881045) (lf 9150539933640156676168) (lf 103915996881045) (lf 103915996881045)) (node (lf 17114603743) (lf 8560036922513145774088) (lf 17114603743) (lf 17114603743)) (node (lf 139104664527037) (lf 140753327489132) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10256777044238822162438) (lf 963886874261880848) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 1130534357749841932) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 9076861010750892507148) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 8412490009117514285188) (lf 9298059825442386935848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035209) (lf 137999715713060) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574827) (lf 738672806958759958) (lf 69826572574827) (lf 69826572574827)) (lf 3195235))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1144013269855240244) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 1130533264412213352) (lf 6510272597) (lf 6510272597)) (node (lf 136905775440055) (lf 1071953479478394918) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10671480971) (lf 1144050657881211000) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730988573316399126) (lf 1117015860944175200) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1153045214564942032) (lf 9076680864566774104072) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099734106334) (lf 1153035866970128452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10134659209) (lf 95668115193886) (lf 10134659209) (lf 10134659209)) (node (lf 17114325151) (lf 1130534357884059662) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642341) (lf 96766553276430) (lf 66528037642341) (lf 66528037642341)) (lf 3309863)) (node (node (lf 6715398561535624495238) (lf 810742498443296812) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315431437) (lf 137999849930790) (lf 7315431437) (lf 7315431437)) (node (lf 62129856913489) (lf 1044931880640380950) (lf 62129856913489) (lf 62129856913489)) (lf 3391859))) (node (node (node (lf 22541129293831) (lf 1144021519950659638) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384971431) (lf 9371909859828724056118) (lf 131403384971431) (lf 131403384971431)) (node (lf 778315) (lf 1108016360619688046) (lf 778315) (lf 778315)) (node (lf 8121147509) (lf 1153035864956862502) (lf 8121147509) (lf 8121147509))) (node (node (lf 1543675923) (lf 783720896249823248) (lf 1543675923) (lf 1543675923)) (node (lf 171531867439144) (lf 137997836664840) (lf 171531867439144) (lf 171531867439144)) (node (lf 1892515) (lf 9076870015751124008968) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 140753058463814) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777367054) (lf 138549069316126) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1026937276696404162) (lf 1062934734143586324) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474212521) (lf 8707601874500905631764) (lf 128108474212521) (lf 128108474212521)) (lf 3178821)) (node (node (lf 97318121824421) (lf 1144008871808729132) (lf 97318121824421) (lf 97318121824421)) (node (lf 6510223433) (lf 138002669371472) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 9076861016248450646038) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506557))))) (node (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (node (lf 128104447402121) (lf 9150404811357684154414) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965201) (lf 130853696135278) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 747687702794911780) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9740205138888510980100) (lf 14228414548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715651726) (lf 123158724870216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1810643) (lf 140754334695542) (lf 1810643) (lf 1810643)) (node (lf 8121131113) (lf 9003083055948826001446) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013723795) (lf 1116987273641295888) (lf 12013723795) (lf 12013723795)) (node (lf 1007677) (lf 1130533257969762312) (lf 1007677) (lf 1007677)) (node (lf 8929278100447367282850) (lf 1152999579327774732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 8707908152260916215888) (lf 3318163) (lf 3318163))) (node (node (lf 1843359) (lf 954849989938020382) (lf 1843359) (lf 1843359)) (node (lf 12027736550504451858498) (lf 1130538756333289492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9150634525732254580904) (lf 7231871355800711905300) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162439))) (node (node (node (lf 1597587) (lf 13087146000) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 7822239241346715402292) (lf 11611234443) (lf 11611234443)) (node (lf 5704818709) (lf 1130533261996294212) (lf 5704818709) (lf 5704818709)) (node (lf 136905641074869) (lf 140749300858916) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11476787339) (lf 16643981379) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 15033303136) (lf 16308920467) (lf 16308920467)) (node (lf 16980353237) (lf 792723703497785352) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 1044949474571255888) (lf 2089211) (lf 2089211))) (node (node (lf 14295670933) (lf 14227767312) (lf 14295670933) (lf 14295670933)) (node (lf 1400987) (lf 138000521592844) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 936845488912203788) (lf 16443613413) (lf 16443613413)) (lf 3457297)) (node (node (lf 88255274414891845003001860) (lf 109962437656616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 1130534358420930582) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 140747421040660) (lf 8389501029) (lf 8389501029)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 954870334661230632) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511117) (lf 9150485879449511854132) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839052823) (lf 138005219033158) (lf 5839052823) (lf 5839052823)) (node (lf 69826975031351) (lf 1153035864822644772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1171471) (lf 1144030866671910996) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 9298276015816687157320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826975) (lf 882802293115224072) (lf 1826975) (lf 1826975)) (node (lf 9335178535360133824700) (lf 140753998577782) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429642899) (lf 136347495825424) (lf 14429642899) (lf 14429642899)) (node (lf 4228309039) (lf 1130484879860072462) (lf 4228309039) (lf 4228309039)) (node (lf 7986798631) (lf 6051207674188580175886) (lf 7986798631) (lf 7986798631)) (lf 3408159)) (node (node (lf 56628540153895) (lf 9150548923247225389096) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249731208) (lf 1130531060825522212) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13503521126143666995246) (lf 9076536757075279380502) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3211625))) (node (node (node (lf 2617434119) (lf 1116991674574110772) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 123157516910646) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120885321) (lf 140753058881640) (lf 8120885321) (lf 8120885321)) (node (lf 140204310323415) (lf 7674728331454972461094) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745353871) (lf 954849988058529808) (lf 11745353871) (lf 11745353871)) (node (lf 855784546461073558) (lf 698140414741495816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942183) (lf 1098953083654291464) (lf 942183) (lf 942183)) (node (lf 141304359002337) (lf 9003083072441500418116) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1269907) (lf 9150395795362336374814) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 747682760227078164) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 9076861011850404134926) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359023)) (node (node (lf 1384489) (lf 116559775957036) (lf 1384489) (lf 1384489)) (node (lf 14027415695) (lf 1130533259983028262) (lf 14027415695) (lf 14027415695)) (node (lf 1657386792662138960) (lf 7674728322658879438870) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 107212987154448) (lf 1138821) (lf 1138821)) (node (lf 128104984289417) (lf 117659421818926) (lf 128104984289417) (lf 128104984289417)) (node (lf 15101206729) (lf 135251742646390) (lf 15101206729) (lf 15101206729)) (node (lf 112434676557187076642734132) (lf 8781397866791225835556) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9740205152083120300036) (lf 14362632278) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 97318457409704) (lf 139651399532616) (lf 97318457409704) (lf 97318457409704)) (node (lf 1827027) (lf 792711608869699592) (lf 1827027) (lf 1827027)) (node (lf 141303956300021) (lf 107763951255620) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1220629) (lf 954858784151683088) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 1130538755527983112) (lf 1564861) (lf 1564861)) (node (lf 7047258181) (lf 6051207673089068548108) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 9003074071839315427408) (lf 3514795) (lf 3514795))) (node (node (lf 352291) (lf 1144001175227334686) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 747682760361295894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 9076545763175022510100) (lf 16040960235) (lf 16040960235)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (node (lf 15771984011) (lf 109963242962996) (lf 15771984011) (lf 15771984011)) (node (lf 117112149942421) (lf 1130538759554515012) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 1153029267752779812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1140957195) (lf 16912449603) (lf 1140957195) (lf 1140957195)) (node (lf 3557072917) (lf 16643981424) (lf 3557072917) (lf 3557072917)) (node (lf 8523620447) (lf 8560027915313891016712) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347516) (lf 140751448440912) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 30238650327059) (lf 16643981328) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 936833944040112140) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 7674728317161321299980) (lf 16443547813) (lf 16443547813)) (lf 3195157)) (node (node (lf 125905692598437) (lf 11275206696) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047094345) (lf 747687708499165220) (lf 7047094345) (lf 7047094345)) (node (lf 138554371817700) (lf 1153049057888632852) (lf 138554371817700) (lf 138554371817700)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 810742501865848876) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884109) (lf 954862084565925940) (lf 130304812884109) (lf 130304812884109)) (node (lf 135804116164759) (lf 1062963871671484496) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672243) (lf 1153051257985663012) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 25839664226311) (lf 1117010368419266646) (lf 25839664226311) (lf 25839664226311)) (node (lf 3691405351) (lf 9150548947436481200212) (lf 3691405351) (lf 3691405351)) (node (lf 141302345490641) (lf 1098975075229401096) (lf 141302345490641) (lf 141302345490641)) (node (lf 14093884496544902529086) (lf 1098986069003124804) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282159239) (lf 1144052852273938448) (lf 12282159239) (lf 12282159239)) (node (lf 8523341871) (lf 1130511268139532302) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 7231862345302922264590) (lf 15638257831) (lf 15638257831)) (lf 3178789)) (node (node (lf 100617059377319) (lf 9298275998224501112872) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663115) (lf 1130538757407031332) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 7674593214670058078230) (lf 17114718439) (lf 17114718439)) (lf 3244399))) (node (node (node (lf 10134560903) (lf 900827140072210486) (lf 10134560903) (lf 10134560903)) (node (lf 97318524510375) (lf 139650191573046) (lf 97318524510375) (lf 97318524510375)) (node (lf 8120967241) (lf 1099008061853302892) (lf 8120967241) (lf 8120967241)) (node (lf 9372063017957968363734) (lf 936839987327451174) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 44531361898505) (lf 810740295393411088) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220062870) (lf 747682759421771784) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925349) (lf 8707800026287440527368) (lf 1925349) (lf 1925349)) (node (lf 141304291885304) (lf 1062963868517138502) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 19059081228) (lf 819742001116659742) (lf 19059081228) (lf 19059081228)) (node (lf 5704851525) (lf 138000521658388) (lf 5704851525) (lf 5704851525)) (node (lf 108807751488355205487591464) (lf 9002686729286012026900) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178809)) (node (node (lf 2751782921) (lf 136350985551916) (lf 2751782921) (lf 2751782921)) (node (lf 130856783577290) (lf 1130538757541249062) (lf 130856783577290) (lf 130856783577290)) (node (lf 111830139851395719213236274) (lf 1062931982679851030) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 109955994902544) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 138550143057966) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430150867) (lf 17181925552) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 882802294994272292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13490004101) (lf 15033720928) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 1728715) (lf 666607516339306504) (lf 1728715) (lf 1728715)) (node (lf 140754200477940) (lf 140750643134532) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5704425477) (lf 1116991671687872528) (lf 5704425477) (lf 5704425477)) (node (lf 2056381) (lf 698139315498287116) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 738667309400621068) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 1153055658985029712) (lf 3260681) (lf 3260681))) (node (node (lf 1400995) (lf 7379481348182792060968) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 882790749182656534) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 1098975076034707476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457357))) (node (node (node (lf 2483134469) (lf 1135014319085289502) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 12080513076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098999269653364932) (lf 138002668585030) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150688575524852891828) (lf 1098968476817080356) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 106501) (lf 954873085252239432) (lf 106501) (lf 106501)) (node (lf 99517816152213) (lf 139654620758136) (lf 99517816152213) (lf 99517816152213)) (node (lf 8523603999) (lf 792724803009429512) (lf 8523603999) (lf 8523603999)) (node (lf 141304224719069) (lf 140753059053672) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10256632915856606773254) (lf 963880277192015888) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499757) (lf 1062934733606715404) (lf 499757) (lf 499757)) (node (lf 7449944167) (lf 9002947933666353479692) (lf 7449944167) (lf 7449944167)) (lf 3277079)) (node (node (lf 125906229502117) (lf 7896107275837910876200) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 882795697320525860) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598572) (lf 6125057705276382412822) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490145))) (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 1008905280094470196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135254360342678) (lf 1130538760359821392) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204444672215) (lf 96768163889190) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9961448974183116652550) (lf 1117015865977405536) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7986405399) (lf 9372062998708729348180) (lf 7986405399) (lf 7986405399)) (node (lf 15101305041) (lf 7674728314962298044424) (lf 15101305041) (lf 15101305041)) (node (lf 141304358953199) (lf 8707800059272789360708) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118209782210711) (lf 756691606333358110) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 1062934733740933134) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365787996326) (lf 9002749776382260445198) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3326245)) (node (node (lf 127005875314855) (lf 98967589650476) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315529797) (lf 882796796832153638) (lf 7315529797) (lf 7315529797)) (node (lf 1144045712696983726) (lf 882802294054748182) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3457393))) (node (node (node (lf 11208417415) (lf 107214598438966) (lf 11208417415) (lf 11208417415)) (node (lf 105015240155279) (lf 9298059833138968330294) (lf 105015240155279) (lf 105015240155279)) (node (lf 1549304248285167688) (lf 1130538762238869612) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957162926262) (lf 140748629000230) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1225023080250851340) (lf 954855485616750608) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8120623145) (lf 882790748243132424) (lf 8120623145) (lf 8120623145)) (node (lf 1925351) (lf 1153049057083326472) (lf 1925351) (lf 1925351)) (node (lf 141304157634784) (lf 140751447654470) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1288063580368977934) (lf 123155906297886) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125908377215173) (lf 1130517865612050452) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608430249) (lf 738671707447132180) (lf 128108608430249) (lf 128108608430249)) (lf 3473723)) (node (node (lf 7046766629) (lf 7896161321232462676012) (lf 7046766629) (lf 7046766629)) (node (lf 130856783577230) (lf 11812429894) (lf 130856783577230) (lf 130856783577230)) (node (lf 16577880275) (lf 1153035863883120662) (lf 16577880275) (lf 16577880275)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 117653516083216) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 9371954891426951331886) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 1130517868833275972) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028053) (lf 1062946280089419812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1006739467) (lf 1335408) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 14362214486) (lf 12148170899) (lf 12148170899)) (node (lf 1663131) (lf 6124994647185017716744) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 130853695766598) (lf 1024123) (lf 1024123))) (node (node (lf 14295408787) (lf 900819985864507408) (lf 14295408787) (lf 14295408787)) (node (lf 2056383) (lf 747682759690207244) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 792724803277864972) (lf 15906709733) (lf 15906709733)) (node (lf 3211535) (lf 1153056760107286632) (lf 3211535) (lf 3211535))) (node (node (lf 29140078338053) (lf 7896017203845363302440) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453641) (lf 1044920335768289302) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194661) (lf 9076680871163843870740) (lf 7584194661) (lf 7584194661)) (lf 3211609))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 7822320306140008218676) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 138004547862598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511283) (lf 8707800041680603316260) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 94567463469188) (lf 963886881576763476) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702322458773) (lf 963880278936961096) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827031) (lf 8781397851398063046664) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 1099009162774216814) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10256777044239291965446) (lf 116555749425168) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091061) (lf 1130537656284774412) (lf 16980091061) (lf 16980091061)) (node (lf 7986864231) (lf 1153051256375050252) (lf 7986864231) (lf 7986864231)) (lf 3473693)) (node (node (lf 8412526037914533249156) (lf 9371846801737359360040) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127557309112516) (lf 936838892849070116) (lf 127557309112516) (lf 127557309112516)) (node (lf 62129856929839) (lf 7674584207470803320854) (lf 62129856929839) (lf 62129856929839)) (lf 3228003))) (node (node (node (lf 4764803079) (lf 900818892459933748) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 9372062981116543303732) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167561) (lf 1071984265065775208) (lf 5839167561) (lf 5839167561)) (node (lf 136905775308983) (lf 1098975077242667046) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745222795) (lf 1144052856904466556) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 129752774959212) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 1153029265873731592) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 1153049061109858372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1237129) (lf 783713204097630238) (lf 1237129) (lf 1237129)) (node (lf 565315) (lf 698140415546802196) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 936845489046421518) (lf 66528037642313) (lf 66528037642313)) (lf 3326247)) (node (node (lf 8486322024707362447522) (lf 9297969755648862617644) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1495254455284219972) (lf 1130517866820010022) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 62129722695761) (lf 1062946279149895702) (lf 62129722695761) (lf 62129722695761)) (lf 3195253))) (node (node (node (lf 22541129293829) (lf 13422362659) (lf 22541129293829) (lf 22541129293829)) (node (lf 131403384938639) (lf 9150593966940080570422) (lf 131403384938639) (lf 131403384938639)) (node (lf 1007711) (lf 1130538762373087342) (lf 1007711) (lf 1007711)) (node (lf 8121147509) (lf 8781695105466144456742) (lf 8121147509) (lf 8121147509))) (node (node (lf 10109185075051545919507) (lf 819749693805658128) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 171531867422760) (lf 1130517864806744072) (lf 171531867422760) (lf 171531867422760)) (node (lf 1990891) (lf 9076897037348888281096) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1108015258624950342) (lf 3227907) (lf 3227907))) (node (node (lf 10671546511) (lf 139648580960286) (lf 10671546511) (lf 10671546511)) (node (lf 954873085387358340) (lf 1130533258775068692) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835670185) (lf 9002749779680795328532) (lf 136904835670185) (lf 136904835670185)) (lf 3195205)) (node (node (lf 92919941079177) (lf 98967723868206) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965257) (lf 127555161251944) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 1153051257046138902) (lf 2007157) (lf 2007157)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p30556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1514222838ca12f1a4c723438986c2111c1c4508f84ea3ee2830c05102c539be02b908f195a01bc038806d1c6236fc7048e6f1aa60e840f8818d06c2111c1c6878f0f5e1d743e581c90ada098c33d9060a11f07ec1da908e8f9b1f343af50518eb24142830ce4120c2391a84ac53d05a61a348288fff2111423e8478e310a76015c849d077011542463f887130115423e718802f1af214ec1b080570d1a410c3e287f10f0e0e34223815b1b7d091e123823f065942363d7875ca0c306340e5906103920b34722825d0aa21b5c812908b89fe175a71fc00d002e142c71f8249017d4226285856ca10f42042b650858ada420e80890819fde1f1283fc02f02b635e283ec4ff0c6141ee1af8519084a0dd283cc2051c3541de38d87790f22404283ac361071111661b0878d0711115e22b848f08b141ce20b8454a0e317c42968506a0df05846bc506d884e0dd2835d05920d3416c09e4f4986ce3d22833c05b027a001404550658066022a831c0492041418616d90508f9b1de43e68568a0bf00c40168d18a0bb0d841c6813920b70b2c3c650598a8a11341c65057a086017c82ac7cb01160bbe3d7871885db0bb418c82eea0a701048144fe583163f92828c18d2095413e3f38720a09b06340f781c92007400c045504b8a7a019c0e55049831a03f416981cb027a411e3ad82cb8fa21cda163c2cb06220b1a822cf3502f13e0625f84508c770d6c7c04635876e148c2c045b98c7613c431a45b58b7213bc2da47638fb21d8a303c6050c0e2a62054c3f707de02a407450438a7615b2820c21f04d540fe29881c0885f10bc250503d8be218ca81dc5f10a5a18ca81cc35305cd40ce3469032a06f13b427785d6a06b14a42dc50338d163c2a818c7790f9940be3f88787202139be29d853d1cdd06960c5803704660692816c5f1204940ae05080e8a053028405f46778d4e1a9437846738ce613e433b5027832a07962aa81e4870b0d9c25183848fdf201c3b6c7ef0ed940962a886d70ce1089e129825b044e02f2811c6710cde0b942295021814202f280fc1690179407620c85fc8fbf1fcc3ef4fc58d1a3f1280dc197044e00a280cc6d70bad3ff602f8ffca02f0b540e550158036141a809c54920230d841c5500f84f20a4a806c36100d60e32805c7530fc31f443f05009853a0cb2803c1950aa6141a802c1cb20073d14389494389760fc248cc9431232180c48a49438c0a181c4a147518ea240063f987149fff3d143e24ffd86c20e2c7fdc0891ff31e1c3f887129fef0ecc1ce8afc9feb0abc5c24f3b8d3e3cea7f9c54b0b053fc61b083869fdf1fc43c34fed85aa268a7f5c18b03491abe34f86ae9fd31a7c19a86ae9fcf1aa42f984a09fcb0abc288803b034d3f8e28783a90ad93f860c6806705a607243acc2fb0eb21fc43b74fdf844a029c0744fdd8c5a1b0a7edc14d09860612062c4c906ba1b82060c0c1001e03127ecc40501ed3f5e35384c10cd61b7a7eac6290c2e141a7e9c3390b521aca7e8c6a5094e187c3634fcf8b423cea7e6c42902e13f2e1e686ab098a1724370831b0b2d1b1635286c30d8a17c429385069f9301441bf46fd8e2a1bee00586fd0df53f1e26686d31f2b3ccc3d84009801200047ca4fc58d0a3ad27e1c35b0dc53f0629282010b091cce28881a48e0f1c1c3994fbf8cd61bd27dec4cb03113eee2a781e29f7306542a7820503c109ee053827b01d13ede29085829f2f00240008f969f6b189c34c4fb3853a0ba2786c68d0d0a3c323d0cf9b0ee11c0e38187a108ed3ec611882908dc71a9c37147738fa21dca7d7c36707093eb61b3819300a600a27d5c42308ed3ea6291837c9f4f14a41be4f6d8a520e125aec00700023db2397c7f30e5d1f8e38387e296b72d745ad84a09f4b3e6c3e34fa38a62014c1c04fa18f5e1e0a7cfc4db03113db608d8f6d08ed3e763cf8f9b8fe61d423abc4cb08f11c2e3858756815705a40554f99881e06227cbc50f0ada3dac1ba4f9588ee3dbc1ba4f938f923e463e887a09f1f0acc5284f85835a00a23a2cf850e891c463a287110f6213327c6c6a703ca154c2aa86e29f1715540f14f89832a07927c3c225051a0a1a7c2c8030f613e0e08f812500513dde7bb84cc9f031a9c26285d50dc11cc63e887309eff17c43184f6d9eda1cba7bec6a50d893dee3f9877e9ef31ca43d94f778fee1eca7bac7830f5e1d527b9c57f078d3dc623b8f6f8efe3db63f9879e9ed71dfc3f987c69ed30d3c5054f678fa617927b2c2250505162e2a685808b131624276858a9ec71d043fe48018aa219c23ebc5e70fa7200440187d28e1b1c343eb4f53866e3d4a7b0cf330fe93d5e1998f569ebf0c841454f5d832e06641964f5b844a095a7acc5610bcd1ac634f86b09eaf1a7c30286b08e7b1c3439380f68e531fe439e470f8e1e1ca27aac1ab067a094240dc36906d6128240cc81b103200a279ccf390bd13d4e2d186b29ea30a747a7c225067a0cb27a6c2571e9706ac1494f498a5a0e0a7a3c74f1e8b1fc43ac4f4390121da63ec87688ecf200c3b34f41820200a279fc41708753cf60d882169e7717943598f398faa1fde3fc87f69e6f200c3a24f3590161d2e3dc874a9e67200c4004f31867a094a3a0c70f0e813cbe05881731e5b03dc795c73d0ff21c92483c0b90166241a794c597064e1282793c3cd07dd) (ReplayFast.packedGroup 6 0xc2ac83c51c361fcc2238e0917862874139910486eb0d7c1ba4e3f831a072a326c18d0a7a19325e1c25d000614ec1b08cad00be0e343c387f10e260234045800520be417471f817501a22f0a882c27507e5440e19f832ca147063486282632145440636b866e9cdf03ac04441e580ee065417281e49c7f386c0018e3f1cdd43fe38d87790f22000c87ec53b202143ee2868687208543e6017808aa1ef037c014507fa0fe022a879c53b210543a62c884a0a0631c6c818856a9f8f40c438d4e418baa3f0a71ecbc10115354e03390488fdb01441c0467f83de01742a3867f0fd912462578fc6800738c487490f3195a01c47048549031a01b46a9806f1b7e015c1b08e3d05a6000c2a5854d1c823914131844d0921000e8798cad1c62000c1c88e3d072a38ac70d852321eb083c2c250f39c620e8c00150f1856619fc87650e99c62000c1c88e3d07460e546568e2b008e386c107809a892343a40e643f786ce148c023838087e70fcc24883f6a1df1464215860ca1db07bc16a8759202d43ae06b871d8fe21c723e7c7e70f9d43a63af87790f220e3a873c09d01ad1dd640187750619438e39b87d10e2d2efe2bd85068007000c5df8e3ca1c303f486dc427007a046a869c4bb09b943262f8866ea18f434c8624bbf9c622efc0388e090a9201bc6df82d306c2015c87047f3888e1fca85cc5ed04e141ae28f808e977f32b47188057177e01dc704815b03de35e468cc02f21212efe6568e3100ae36fc5df84470fe6346470447f386c21fca68cccad001a005c03a8d5301d602f468c4fbb889a0b5c8354bbf9c622efc6df8cad00ae111c7dd867b20ea1e1c3c687f10fa21c4c3ce8737010e11e400284cb027205d40c44fbb9c6232b47dd8e090a9e432283cc33f05811fce0f787f2a0df034409f4fbb83de15248024bbf9b7e0d8402b81e7088e41e470487f38a92436c3bfc2d321511cd61af877e8883019c2a390488007000c6568e3d02be38c439a83bb1c5602646df8069088e11043f9867b21cd1fce7188735013236fc220844700d20eec71583610fe641ba220c2cd05a611023f9d0e50d9a14248634735977e01a439a809b0026011c0218e2b1af21fcc33d90e31c12111c2a781e3059a43923f9c7350136010c6bc80471c56004c0348361088e1fcc70482d3217243923f9c54f03c6161c16685090d991fb680b85ed0c961fb43af47eb8cbe0bb2220ce09032a3eea21ec43d090e11023bfc427007a11dc3cf87a30fe61ebc3bf87eb06ea1384325407d80d601f2873d06f21cb03f4213813d08ee1ce639c87790f49438e169854900d20d84870c447071a1e343e88737027a03f483750df8cbe115a86ec3670705436e846838ca1af4044869c0d7209e1e2a863c6852136391285cc68b0d0a390c72290b58a42426e2a68582a12f125c24884508e6b01a41b081e7040e38240c6854905a61cd40e54bc3a056354a5dfc15f1b7d1d5e2a4806b06c20b4c85487358ebe1de43c88721888e0e32366c03d084e03f41ba813d0efa0e2e3f88734800738f4001838a8d97012409544e589ca137c326c2d303950b7e1b3804d070109c63c790b90c95091e2a7858280fb426484690168007000c70d81ef1c12426c8698d1903ce01f4718854f032a078c166908f1c823ee4138867b218e1e3c3c387af0fe21fac3ce82471c8a111423c86490d961b34326424797862efc16f82468007000c7184247848e0a52001d09b212e391400190b51c11000e84d8e1b212e391402f867b1f72434412e90c71aa61e1c3c587f10fce1c4c3ce872100be022c00180d902ea11143ab8188a16b017416a90b5215143363bf84270fe61e7c23d50b58ebe1de43c890cca137426c86b90b4a1b303f409e50d7a136153c0f3807b2191405e2a3818d202d426e84d8e30a1ab106c25050d381d6386c6a990d184e63ee2867c4fb09fa00a2866c05f2025426e02f909b1c8a433470482db1b7e41fc02f90cd2122382216dc36105b64164854908da11a1e3a866c07b0a9e386c10290c98b06162429183c0a143016c045509b9c62426c704805d2142017486450cb897e1282864c08b000a432483f8dbea19301741698447027a116639b87d108b1427602e9091a02642443c3509b9c6206542a6805f20f2078c16682e51b7e42740458005088e04f439b87d10f1a426a84ec05f2139431e8478e41218b150480850c3809202f2860c64f0a0d42fe02f9098a17b131437150bb8d6a1bba84fc2df05c60cb21c5ce3d0716427a3f6c7790fd91ef63f987bd09d542e63d787eaa16f147c0f385828fc706540f147838fc61e0a85ac1ef1c110e2e718805f06c2079c0f78e091c3606542a781e1211e09cc12e8e411aa615041c587870f161fc43f387130e42035c0018086a167063402e8547202d023e2c785b2811b0234000808ea1630d7c0198374a0fb41f42d750018e521d1a723c22d06592f06800877e8c9b2f0472346498c9a139c3244bc197821a5472185ed0c96192429f8fc6a15f00cc83d509fa13e38f2856c54f215708142c150a9831a15240e55005831a0b4c802808ca14f0d840c6854903960e34852c2cd088619d2851c78f211a072284fce31213e382402f808d21431c6c3bc87912025427e718805f011a427638d87790f22426e84c8e450a9e06541c48dbf05ca41e40f1509986c2)) (q (ReplayFast.packedGroup 6 0x1f9c0b090a70006083c8688065088e41d449b878d1f22162455f867b1c8543463f3815f200a058488680411ea2429c6b48db720261e247bd90d12237148c2908dbb1b8a441e01e907aa14f386485390d18f860fca853cd770a461484714843d058e429c71b47e7a00a4434020815f00061f9c03890d11a8e35546a8853b088e01a41c6878d1fde3e443e29107013624dc0f3840d0d1a15ba883c68d08f143463f38071200a4434020815f0006026c0f382031c3236e40328447126e41d43c68fef1c3a3e443e2868d0ade390e20684789b8f11146e347e7a00a44340af81610fce351c6a28d551a96390c6a84fff888e354a3f3c003220e01843f38e071c16111c3469075126e1e347c88479081a2afa3f3c06105a61f9c0f88e331af6404c223878d059643623f3c2d3217e38cc6bb868d0fce43447ff51079b7a35a46e08db70d1a07c429e90130e323fbc6dd87c51af242246e140a5814a02f2802c003200a41327a8c2071ea143262a686912191401600190050a460fcc3e19106a22706542a987e300520a8c08646ffa09e1bfa886c003221a41340af91132236111c49b8407157d446e714911987b2345a88bc20300e2415a88ac447126d444e68783d91b75444622384491c71443e1038584a21b011c0b08fdd211615c61c0837f0a5a10ea2b7c57109be15ba885c44720ea1e3416590d91ae5390e0f882d3088e390a7a4c4351e9125ae4aa896b05ee260a884c1610875441e1cd8e18a20b148c1c051018992061287fcbbb177a128287dc2cb001543c637c877ca1db4314287803d0f8e3dec1ba50d19af238d2862c50f0ad542fe80990aba11a412a854c69d0be21a6a853c427056628fa851d07f202542562948380a117123c24b83f0a10f0b3433c507f8f2241c63af81c8a0bb387482cc1f11c05415e13a90558aa60782826c3a7073638a27eec4851fb9408e398800aa00b0ebc1cd8e329fbb12241f84fd380d6429a084c81b02111fb61b387ec9f9f15548114f8d80d241727a9c05d20993cbe1d290569e5307bc8024e2b8d3e3f3a401c3371e5d1fe629e90548867154421947f38a82428a3f8c05d21d91fa603587f28fcf07c484a47dd832a3e323ecc6ab1e511f461d090fa8f87152c87a467f85aa19fa3e0c05d21e1139603384e48f7f147c85547b986ce41c216dc06b05b51ede1b090588eff01ac3bf473383161cca3d7c69f1fa51eb63528fdc8347062c0d141a9831606a20d0c18b0341069e0c581a6839b06340e6438d86c20e320e4c18d03911b3e35086ce8dab1a8436a46d18d421b423d5c69f1ea50e3e1b0838e8d671a7c35946d38d421b4a3bdc3a91c551d363bd874c8e871dec3a1472b8ef61caa3ccc7b90f6d1de63dc87988e131de4384471b8ef21c6a382c7af0e091e8e3d787a28f1f1ebc3c747978fb21e5a393c7d90e4d17be3fc85ee8e031fe438047958ff21e52396c8030e5903fe40180fe8f531f443f442238fce088a37cc7f10df117be3ee85ee89d71f0c27547a78f8213aa3bbc7bf09d5120e3d684828ec31eac241472d8f4e120a380c7a909050c363bb830c84471d8411140ff8e5a03fa005c70100151bfe37f800a8df31be400547058e0a002a384c709001541b603290c4a09701ac854503f874642fa80ec193207d145e354901c834b145c0d2501380d6404a7edc1651fb53f960fb8fe49f930d9c7e44fa786ce3e9a7b6c3671ed93ea61b38fa89f83153c7e0427b80ea09ea086c167021917f635485fc8dbb1a9c36e46df8d4e1b7a370c6a70dc107860ca81e083bf06540ef41c1832607020dfc193037d06ee0c981ba837b064c0de41dd832a07721bfc36706fd165e35585968d871a9436146c18d4a1b0235fc6a50d7d0aa60cc82a88373064c0dc418582ca0612363c6a50d8d412619d86b087030d9c1c0437d86ce0df27c5c0771f1539062628e40a08f01d48684fd786ae3f5a062c6a701893e8e1b38fa29fff381c714853d0e313f0e032806b1a953dae190831b05d10e1e29d8361210e0e1a718c41708a136fe0a180288e330ea47b540038e32057c00141cb8a7a06347ff81ca800736fc00180691c613eee0388195040609cc0f0425b879e128212ac2550626096a7a8c071013539162ec85669c87019c0c690d9208e412a50ec3a9143938ae01e8a1c9c13163c2d74d798a520b7a3c3c3531ea11d7e3bc875e8c9b07c432640038e32058400147378aa244021c1c58f1e4d078e2608fc2800735e40018e310a76078c70481f120da41220f1ce3100061a341d08d790a760d8438c819500e241b46df80fd088e3eec1c68e450f0e1e342aa87f10fa21e7439b847721b2108c2148427059a390c71581e30a5a0d9c0238099070541b60af8718a09336fc2239048a0bf163c2834f6b807a3f8c7b58a1ca0ab07c434190171fff3ffc2b64f8b832a0b947c54fbb86c23eea656c6fb0f111c660018cad03f61c6239cc73902791c666568003076a1c6250ec35f0a1e41b238cccad00061a3450e84430ab238c41e283610a76017c1c687190f1e1e1c71587af0fe21f2c389856d0116142416f905e8e430d843904719806641547f144218f5e02cc38c808c82133f9c2508109084140d612490349c3702ec00f812a978704142504433a11619ba217c433085d28766568e3100be28746df90ff20fd28766568e3100be) (ReplayFast.packedGroup 6 0x2fe82a8dbd1e220e74050804100da026c1c880bf1c9a14446c18ee306ce3bfc29d856b0f8a3fbc88e826f1d0a37f40ca827302aa07726c1c0bf1c9a01b4020809b072241546de8f11073a360c8298e850a6a3eea05fc041014202fa82ac0a1008241526dec0a1008236f482ac1f71c9a02fe12180be9b7b01b402090551b7a026a829c03f0a2215ac3e38f9b1fd608c4829505587d23c8429b839107723bfc7718fab9f563fbc137900f82be37f27d5c50f0f8a38d634690429b7b080c74282091c9a3bfc1d0911d0eae1d3c6fe8fe502ba36c21cec5dd1e423aec88b8e8503e23aec2ee8f21222e3a1477f839d20261e3c3e5853d201e36ee1048e4d0d1a14442b64d838a7a36ec6c190c49b771f1c3e28f7b1e8a1dec6d8815d026e37f26c1c5dd1e42351e8078eba9a2f0f6469e4abf8a7a07cc0e447e784fe154c7c4473584fe41520aac02902aa03a2390c1dd01d20b340ba814084fb38347f8426f80d21c82127c6850e69034e12780d307e6445c6a6424f81a636ec10380710a9e1f8c16687e70722000c0b0815f04fa03b4127806507e6423c8858db8849f081c038854f0fc607841dd83911c5235dc6de8e191a8e0184137824e84fb1f9c1c88dbb01a6081c038854f02c2057c13e809703c209741f9908f1b72111c032907510421e2c845904f21ce444a13ec15f02c21f9c04b80d31b76081c03883bb04f9093e68b8bbd17760b348729111213e0f5c060824f1c6909f66de8d771c52153c0f087e304ba0e4400183f304fa3eac3458abf1b053eae213803d00c20f6468b80fd177a2eec16690e52222427c7d5871f1ef61cbc83d837502360f5c71b8509055638d434885f10d7a18ca7d5c0d7013a02f26ddcdbb1f56019400187e707220efc0238e1d0d1a14ec808878d1fde3e443e290351c3e14a47d7842302be11dc2238db8a0df0a741604fc38aaa07827dbc2a50a2d3eae6dd8e189f1b08b42834dc7891e125c1fa4dbb81a636de038820320ae0fca6c1c67b0d161a147db8e529ab3125424f83f09aaf10d47d74d558a76143c8424d5189ee16ba49ec4c70309034e069893d1a99353e31384369a8b1a4c713493d81a6380c3f3839102be35440698db9225205846a783bb2026385c3c4878d1ef63e442238d731a9624f46a24d5181a638626a7c39120ba38646dc87571c052b362a589458a3e160a069d12901a6251433d868d0d161a146aa8d57216a35624a2c0d30fce0e444a283bb159a381c702806502be36dc22390750f121e3439782cb02c235c487082f521b12b364a280d32252018c3f383911a8e404c3c4878d1ef60b2c7c887e707760e440af81611b7624f433d80031aa22b342398425084e35fc342852121363602566c46b081a353c566493d8cf6000c49e83d71aa211cc1f984271fe6147c6be4d51888e371c6b4854d2236160a49ec46508d624f46a7cfdd211610e26a5c54906c2018c0c680fd007a1bec0648f8c9a8f19ec34586851c6e42d471c494581a625143f34abf9c6e448471d49458722057c0b08abf128a404c3c682cb00c61a348864abf8d1a382a4a2c68d1c65034e3f38391157e0eec0698d4b1aa2353c7e1854902be351c223838d0f1a3e444a24d45884e11da4a2c16108ee109c6a240d38fce2afc1dd839101a6381c702806502be36dc22390750f1a3e440b08477084e35c2069c7e7157e0e4400180d32256057c0b090130f221d7c3c68f9105961e247bd854900c625148988d6905a6111c83749459f56111c4a28477084a109c6bf86951b053eae6b4803d084e41ec23d8dc91b8a100c7d5512b8fce0e44809878d0596018c1dd8dbb82be05848958dbb1aea44ce22390d8a2631e347c88427080a11ea88cc521047f153411f4fab8d2a251a11fc6910b05034e3f38abf077638a489483911f56057c6de806302c235dc169803d084e03f487280d3222211ec2658e3b0d261bd414a829306b61b5c11f828a9f571f9c55f83bb1c5244640014d0f86ae0cb255fc7e70722343c6a58d551aa22afc7e1815f1a8e111c1c687910ebe1932706cf910f190e2e84c84450715343e3f383bf008e0e440018d0f1c16381c032853b20221e347f78f910f8a40d4706852902be36dc2238fab1f5d44be25286bea25b3f748694d0f8fce0e44687912d1c6541be83781cca25b404c3c682cb00c6057c0b0910d9b8235ec2238e42a06b142c2ef85669a1f1f9c1df815f157e000c89680ed072207c489787c51a1e1d5c169910d1a2d343e6de90351a1d44be0318f451fde19348098dbca25b44a40f888f287171e347c88478826f019c32640d386be018c0c6879f0f3a3dec37d838b1e8a0dd409b84df01a60732866d0cd0ef544ae1698dbaa25302643f35127894610e2892d11f0add448e09886faa24317c43478736a23f1f1488ecfef202540d61c8868d0fa242246e28dc31b921ad481a510d80c6072c71f910d0a1a1d743c790131c6e40d435a8e3aa21b018c0e58e3f0a161d7471a878f20254346287868d03950486090810ca14f1434344856ca0b714641ba5005898e0d540c246ff8dfe035a55fc53d0a9238ca3f3d005221a01040af87e7157e351c6a8844700d205846a28f511a960b4c2a490d920b60e3255fc7e7200a4434020815f02c23d448538abf1b72019422390750f1a0b2c7018d731c870b4c86c4abfa00a))) (q (q (ReplayFast.packedGroup 6 0x1c76026837e81ab035475d44e980c6023467c43898a62014c7d740d59ace0e242a182750aa6079c0f08077001a018c67c912b1dfe0d846fe81e700c633e402c910b03ea393487d8d3d005a027c07580870e2a1c4c7f7871d202241d406a84e922450e262a185531ace3ee478c908f040a01dc77f8dfd2216454c3898fef1dfe018c67c8d6700b20e22885c06319f20e441cc910b0b093ee66b3806319f23ee48a983a51dfd454e0318cf900b239bc69e915322ab3934018808aa2a7018c67c81fd0486012c0de853120ca3b8a7dcc06319f2359c02c8eff0e263fbc0318cf9074a43f2147c273051d39be01680591cdd150e8a585431f71452e0318cf921d7017c77f4fb9a29643ac69e8fb900c633e48a8c0b30119453e3468fe29e43014c86e45438e263fbc8a58f210a863c6429b914da0223bfa818c02d0a6e03c42ee90310111452e0318cf90a860ed478c50eb8a863c640318cf9076a43aa6decdbd034d451e1318abea1d73bfc8a3804d009601247718e4d1b623c842a18f1900c633e402f853721d6150c78c850f1f721d54865514780c633e402f8f211f72451c6b3906d0f221e3c38d87cb0116150c78c8fb900c633e40188033005e39347718db10a623ebc21a87d11e45451e0318cf9228e00c4726902904863aea8a3c5431e32018c67c805f1e4214dc8a351498a3a390a2a1c5431d75451e7dc9092a05f40bc3a751458a460edc16f514380a23d228a0c3e30ec31e5c3b0413d840204f289cc2b1227144fe29086950b0144f6031808519f144e628d81a6a26f0abc4cd5129873240422a1d12900c633e42a18d3d005a44e47dc8f211dfe1504849511b8a82446a89ac3b70b09446e01680f11ff9439e09382c49b6f0a74175454380c633e489b8543005600c48738e4c8a8744e47dc806319f2446c74285430e2644d22a1cf210a8644e47f78eff1b6e404288dd1391f723c840318cf9208e359c89d911b011544ee6db8efe8f431e8417d513980c633e402e80591d0a411c6b34dbd9b7a046a89bc2051d0a018c67c805d041639340188fb91dfe36dc848511da23a1c4a89ac08b07220eac771804d220936de0318cf91b6e0e640268ee29f633ec40d0511b8e263fbc8368efea21b018c1d88cf8a217148c7714fb980c633e488691291f7234f4025910a9f733aec88d8f19005600347dc91319d0a018c0f78cf8a1d71e3c8084fb980c633e48238fb91ace097402c809f01d6021c8758712a237018c0fd8cf8a21b3c848868d3d223644a60318cf907463bfa88dceff00c633e488d8d67225244ae0fd8f18a253018c67c8ebb208e07bc742511b805a03ac87251138a82017c01680f122234384808510d80c633e487d910b83ea39326dbc06319f20e441cc8db6a1cb016487250fb83ce018c67c81fb1d763c64873c2432045439683690e19ff2021a865c03d055e069a862c06705a638fa85ac52f037d3e9601f8397034e3e948215085853a0d4c1755055867a3d6a829c1271e7d413e0a3810ca04714940de500f882e432a7ffc03f0a3a390c15787850e16069a721c42706e9018e0318eba9b6f44147714a1d888e0e6c1c6478b8a96160209ec54f0a4a035e3f181e1037e1e1c0de40bf8a6206fa031c0631d0a01c410180bf1b6e3d1c39040bf80c63a1488b8f21040601c405f8d671dfe0194836878b209e390c69e809f143a3c4407680d704ba0774166815f027a37f250ec0631d0a01c41018f471dc605846d88e431a7a00d405f8d67222e3c8477f906d0f123dec2138a1d06ea3c64284854f077a16127a3c0470772026a721c0bf1ace018c74291171e423bfc83687891ef6080c03881611b62010404d8db7077a0ee478c877b1dc536de0318e85017e36da6ddc531037904f605f8d6700c63a1488b8f211dfe41b43c682cb02c236c407e8065088e04f26c1c0fd21f604f21cec2430379018e0af8dfd1dfe05846d8839d017e359c031854904de111c3c682cb1c85345e13784470e071c0c3c64cad81fa027c01a8361195a09ba1cec39d1f563c621cec39d0e433b8c1ca8efe8c9b00f41af80fd204643821cec39107ed02fe390806d017e079c1ce8ee310923c64023809b1dfe360c1c8815f1bfa01a4223826f0f1a0b2c86c82cd03e23a1413981dc873b02fc0f3839d1c9a193478c81f11d0a09cc149464d817e079c022864d077a149478881bd0486345a390c1611b61193605f81e700da026c0228e4d073b07dc0f48f19208e3a1205fc721041e3c6405f8ee3073a0e5c77f439d817e0e7477140bf8e42083c78c8d8304063a1405f83911dfe447c6dd40bf808e1c841048e4d041e3c6405f8d3d006e14441018e851ffe36c47a4815d1e4637f41588067034e3d1c3264fff8e42083c78c82091c9a360c7f28f9b0f8e36ec7d5c3a11dfd36f639887528e4301b40b08db10e423c644248ee3007a36f40228e4d0a3a0abc0d387530e6243848074dbd80da026c1c8839c9093011c1dd809a8e43057c6c181611b621a3438c8ee300da011c04d8eff06c20e4405f8d3d006a37f422b80fd04de01a42238dbd0f121e344248e850df60b2c139809d0e410e761ce8f19208e3a1477f8dbd8a92057c0b08dfd1ffe36c26c1c5350a7a3eec742439d9dfe14ec7d540bf9b7a3c441ce9055017e080c1048e851c9a0ebc288853d0ad61f140aad11d1dfd) (ReplayFast.packedGroup 6 0x46be18a832704ae300c59191af176608cc0b3816907b60f745fd8bf306ce00a40ca84f517a60e041dc83b715e608540f58838a35f2c8c601816702d23eb41ee8bf2965f059c0b481bd032613cc0144b29965e0f6c1eb8b28965f2cbc1ee8c1ca35b0e647fe47ad894e0cfc3d64703888a1c0c84c51ab817205ca49dc46908d624ea8d4c097012a23d28d3c36b08a546962948527086d468e35585938b261282094c1290c4e10f28d0c4af0d421c028cfc4170871467615f918aa33718643158506a33312b42578aa4a32f13e42768636a32b463c3ddcf79099908ee39587ba846f08ec1828236a3273ccc79b835122ea05ec2dd9191818e0fe28c7c337016205ca8c6c35d0de9462e29781c0a3130d6c144c65709821b7a142c28906360a128c3c1cf05d945de3359176a30b1f542f35183897a1ba48c0c35b0dc145fe3228a60a2fb15540ef417d896e0d44323817ca2f701d40ee51798b4a02e411c517782a60baa8bac351096e1b4a8b9c3cf015545c62018f66a2df14ac0de4fc7821e3f1a0bec1350daa3cd40be476b8e961daa8b6c5c50d9d45ae10f8238a2d3074401451678dd6459631086c2a2c7076481c51038966440a8b0c5ff20911ac619a86090d613dc67b385e508fa3dc43ea5123894a0d0425e86e706ae3df436f86e10b56448a742c4b506a2190c7428ee2a2bf097c176515d83560b028adc5c50da5456614e82c4a2af187c8a75155896e3aea8a7c3410dd61de625286c287bf1de41ef47ef8fde1b428a5c127087544f62968380a277154c0ef47bd8f7a1e22898c6e71ef9448e2a886c4a21b106c08651038c861b42875c5610bd1424635a8252a0b706ac1614ff9882e114a7e3c5ff05893ec62e28f669f57054422b4f75880e38aa7b3cf670da53dc63ca83e29ec30d443688f3502f53d262a8866e9e470c841294f19882e10da788c6030d613bfe23e83e29dc7180c8244ee18c8e1b4275dc34b0c8a1b42726ce4d07c13a167b086d09c9b1e5c39f47798ef21ff26fec52f037536c621d84371acf014484a4d478a4e18cc27f85ae9a7b04b431e82ea99f3073c1404ca18a4a06ea64fc7270e9131de63b8ca100d601a464f4ca198ee32ec0338ca098ef016c02e805f1b991fb602e83a30a92022c7fc838c8e6b109c23d8f91007a1e047214543884e00f47b88374885f149402281bc87d744e415887a0861b148439a42618a42148c77040d5807e44e47ba907a80c70c343f680d50a86018c67c8c7718e60fb41f58261005600c4019802f1c9a3b8c6d88525085e4372130c54301aa3bfc0318cf907d23c441cf8260820b0414014430d872209843f6830d00c633e40188e4d04163aea63ac54903912afe31b8631053a440a130cebb0fda03548238e85229609840318cf921223bfa3f6c06319f243ac77f8f190a76018c67c83a5157e00ac0198ee3005e36c40168d3d2022018c67c8f19074a14ec3c787cb0fda39342988f19061a098406a8063214e3c8c15f81c10486086403a80a106ce064c014811f07112afe0318cf91e320e9429d9077157d1f9e03a87e6957f0984031808b19f109ae28880310e2a1c4c7cd8f450e66069c55f8331043e09aa3f6c06319f23c6477f83a50a76017c01887ec84d714f402e8abf04d638fa186c0d51a8e150a135c299068e09ac3b4830c8fdb098484947358a961a542c14721897a1b7a274ce3d20f5138e0bf8158859f10ac82d426181aa150c0f3913104bf01d439a41558a7a453a06ac06319f2055412f80d51d0a056c6fe87e91dfd097e390825f01aa44c212fc25f1a7a359c0318cf904c23c648a28f1101de4434167426184c2097c69e806319f2359c02c83b51d7603041219154859f13a4130c0d51d0a018c67c8d6700b21c4c7a282cf1e3214f413042cf8e263fbc12f8d3d01aa3a148a28f11221a456212fc15500a203547428d6700c633e412f8f1903e614f41678f491e4614341da86871cde3f1c2b642cf81aa3a140318cf904be3c6429e8d6703e60e4473787131e8a0164130ce3f01aa3a140aa82d302b637f212fcd6700c633e4075802d01aa3a1402c8eff0a920e8c12f90e12245097e0aa85230fd905ae01783ab1c8505560aa84e309be36c40318cf901aa3a140f7802f031a359c02c8ebb02d6022c7a9871504ba3e6c14982910462097c7268243035634f404f80eb0df60444488425f855e06820b5cebb1b620554284806319f2035474281ef005e359c2a183911f563c642a5913b0b0a1c54389820b1f363d14726915b055e09747d841559b62018c67c80d51d0a07bc0178d6700b244f478c8155076a022a0aac0d51d0a44f478c853d02aa3aec6d8806319f207bc6b380590a8616ec63a87150e260bbc7cd8f450f963f9455f8e3f1c9a097412f8261059e0a441218d3d02d60c343868eff074a17942b5513d9d7636c40318cf901aa3a140f7802f1ace44ec38a87131f363d148ab825d22b544ee0318cf900b244f404580eb227634f28adc0d51d0a018c67c81ef1ace01640e485491dfd05560318cf907620354742806319f207bc6d8802f1ace0164077808502aa1c4a8acd0131dfd455e1498291041608c47f58e4ca2a7108c790c5311e4145363a881a6a25717d4154512380c633e402c83912299035e298805301ad442e0f087870fc543ee17780849f73013c29782bf037d)) (q (ReplayFast.packedGroup 6 0x41fc5f24955987a09ac62d853b206230942878169017a03040158041009608c45828bc900be07e47f589550e9d40c6026901e9f430c9c18a8169017a03040258252965f017c3be89559fde44a2135d03112aa2c141358ade92ab030c6279031228a30940b280331f4245245f2805d165e30f41cc8549202625547fe87910ebe072412e80d120562d5a597c1eb18062f240258243165d45267948c029f4340c460181e70186313c8a28c250066082c5e4851d22921d547d0816b16fa012480f51498a3a05a47f590cb04622df402480baa06330f42108b3702d205947948be500d6152481890130f121e447bd875f0e3645240e4825d01d22d5c7378b0504d6026c8d480d112a945260f381ef160a026c4248161005601146128b7d22922f22818c3a3160a09ac424839518493ca624f8495208e423c1fc4adf8082026a135c327062a05a4106820f011e094c02080ba8187127c24a83fb07e2300c0618bc907f609ac0368b0500ea2f940f58c3d07f6300c135806d160a030c5e4803100e647445d1426b893e12540b4816523d603a2061c26b166e030c1218c028187012c0b480c2876707ec046426b87f602b48f48b5704d60ecc5f28075084207f48ee43b384d6477c58280f123d22d5c1fd816702d20ecc7d691e4876701740e180731e5109ae8ef8b05005a03c48f48adf1792479c62d83b303f214448f78be500ba40c41358088a3df47a45ab80ad02d2059403a842123db09cc07451dd80ea415c8ee51e7a3d22d5c05691e717ca411c03a808ea3cf2f248f691df160a07ac8f351eda3be0ec458251e7a3be2c1402e802d01e2479c04451dfa3d22d5c1fd849f015a125403691df084247ae13c83eea3d3031c1fd8d58a3cf1c4c7f79013187947961ec8c24a3c707bc5f251e1896e05ea8efc16902ca01b4074456b8a1607cc2b551dd893e12541f751db86761aca8ecc1650311475e1cf911a9e532f945d18c3d189e15241cf8f28a3ab163c18e83230a3e2b34803865305d5474e28f8584a3a3111c3f651cf8a920e3a8e6c5491aa547260478327092a0c7424d8b2323922d340758af300de01c45c9828117ee114c22391cb97a62e4c18e832302ca0b9c169896d92da034450151c980da01d40398af317ee2f4c5c987e987461fa28e3d1c90752471a8e4cc19074230828e3c39518714716294804707720e028e1c447117d47060a9865f05d546fe0b3816906ce011c01449038172240a7b0c4b71ec146f60a98162a3770c541918ca1165e013c16251b987460eac60c51b7806200b458d519d809e46727fdc05f1ff640fa588c6931621435e2128846a0bf019486b4f9980be0e32131c58f200d023e2108b23011e2ffc3468f9915e600b40fd83b522a21c541778f7b1f361f2c131836717e62fdc605c53b1fc5098e346826317e6143c83d81551fc627546058bd30a6a14dc60785270be2065482f8c0684c7059c0b48fad04c62ecc0148511032a15b429e8bd29f33023c5ff8b23064e0c547cc8193032a09445d9821303ee02e441c4f99811e2ffc2108f99236e1a340b3816900520d9c5f98bf70a1e05840af8b6b1726111c2a151b7808e01140218bf317662dac0fb8ffe9f330ea47cc83910752443e84a8bf29f33011c5f949d58a721a042b6426380a601445d98fe516d5023e591816702d2023c4ea802906ce2fcc8db8b2302d2059c04789d50052140413184210a3e0c9c18a8f99221d433e02f81f501153e665fb836717e600e486781651f3146be0f7808aa19f0e542c285811f82079c1068bd315e601ac8d8808a93ab10840c98315064e0944281851f0b65098e0b38169219d023e2108b23064e0c74015808f17e6098c0f389d515e60eac8dc91bb0a96153c2a68bd305062fdc607805d235e4386870903ea377147c0b28f990b0946c61d587150e263dec7f790af207e302c3488c0e93ab1084047826303ce27528d6c4f70b6d27565f9804316d62c8c246849b084e10e48db851f092a126c1de85850a9a2fdc6078451072a111455d42638842147c193831504c6163c4ea8af3008a443e12885b293ab098c2a584210a3e004c00a858f0a0e023c5f98b2307562fdc8a8890f80be0eac38a87131ef63fbc8579099181617c46074263811e2fcc1318af3075610845918327062a243c027825122a21c547bd90af181616d435a8c12921f023c5f9826315e60eac0158b23064e0c74246849b16d6015421c842722a21c547bd816b09be23dc1008283235a2fda47bc0b311ed098e0478bf30842147c5918327062a123424d8045008609445b58439084e46e41de82630a9e443a131cc07064e0c745e9828323622d3413189d50162243a8dcc08f17e62c8c8dbc3d917f546b68d791ac811f10845918327062a014c023825117662bcc0fa808ea35f05a40b280eb01d22d324ccc2d51331023e0238af30056023c8d7854f0a9a2f4c5fb8c0f222711143f6408f808e2bcc28f8391076e2fec5fb9113011e301a8d7c04715e601440298bb3091a126c8d786351f5216d430f843aa35f00ac5fd80f10762023438a8f9b182644fc89c8c0a884346bc6018b23236e2fcc0238af308420e8c5fb4421808e2bcc0298bb303ea10840d251b796460f7460151b58722023287dd0fb0ea910862108754a36746cc029804715d546ce57b8045176d46c60b4816501d1) (ReplayFast.packedGroup 6 0x2bc5c58b63175e46cc21382d3012e29c41ca90fe815f126c246843902ca062c0f48b8f16ce2f5c58f82af084e289c48a8963026602bc32642cf859e0104022804700561c1c022807b03ee2e2c5b191b30a1e1a341d48543088e2eea383c31506460b045cf8b79178a2ccc07e82af184214745bc848d093610e486d84270e0e24543aa80b103510b3e0f38167062a1234191849b02d20b3c5bc8bff01860b045e281e9055e2f840ca8071237e00a46108439084e2182167c2cf10a607c45e9485380e2205e80f808e88430efc04d42cf83ce030c0fb849f02ce1254246849b02d22e2c5b181f1175e065403891bf005210e45db91a7084e470c87f40c3808a01e2040c16702d21404281802880f309148b740398186313c01c808117920b3c58283bd18b607dc01c80c3189e0b3c5828c3d077a316c03c8c2501022f2428e839108423dec3e38e34884300e40618c4f059e2c1461e83bd18b601e461280811792147401f839102ce0dd4721842316fa010c09582ab0d1a3e92167cc3d00f230940408bc9007e00e41c8849509360b3c5d18453219e00e403d8079078630f461280811792147401f8391062a123438a87131ef63fbc8578375207e09bc637842318e6150429085f10d22432463586310dae3df2167c2cf010207d45e442cf987a017c03c8c2501022f2428e803f00720e440ad8b7d1c862f0487c4081987a02040228b0500be013c5be800d0096108459b802b00f2309401c8391091a126c21383c30872082c40b82cf010e03ac5ab904723c50b3e040800d0096108401c804500f20f0c1058525184a013c5be8427160a017c01583910e2a1c4c7bd8fef059e40fc6378c7310a6426a40bc081009623dc59b408180f2309401c83910186313c0408c5b077a2c1461e803300be205c47a8fb903ce0804489808a91eb030c62780390102316c1de8b05187a017c1c88b7d11ea079c10090f9122744745f248f580720e440408c5b0186313c61e83bd160a017c40b8b7d00f2309421388530a4a239484d8c7291cb1a1438148538cf61a443818062902f020462d80390186313c61e83bd160a0e4403c8c2518de42bc3be8fef207e31cc3c2871b0f023e44212805f00661a2c8d7808b08ee2f940f3844710a502060c98079184a00e40b38495091a126c0b48081160a30f440b8c6f086e1094472809302ba00a45d191a72385239601c8081160a205c637868700f2309461e853b0a1e064c1c88167062a0c8c0b48b7d007a390c38c877d03ce3fbc1378ba300de00a427982c5037d205e01c8081160a30f429d8079184a143c1c8868d102e2df438c854303ce07c4222844717ca31cc429cf8b1745205e04c8fb8810301e403d8559078600e203cc8e50186313c01c83b9160a0edc62d81fb0186313c01c83b9160a00b461e805f076e316c29d8391212500e601c881700f22d5c036808084d7146c15a8dbc80f3205c01c8079174601bc040cb05074630f203cc07910a6205c1358c25010240c45828b37006a244a429c853187a04b45f28495063a0c8c24d845305ce111c169892080f300e403c8b05187a0d844298be5031a09ac612805720622cdc04f816116fa111c1698d8291cb40c459b407990a604b401c80c700f601e2429c81704d6309401c80c3189e01c461e8b05074a316c291854f226a081460148178072255461e836100ee2e8c03a8b57126e2c14429826b184a015c0b29031166e00b40758e6f013e239440b88f50e2a075437d812f123d255649b8b0510a609ac612803917ca25545ab8073206230f45d18b37005a47424aacbe5126e2c14429826b184a30f42a49031166e00b40758ffc926f214c0b2803900ae125424d806d00e201bc5ab8be5187a2e8c2298549088e09bc4c089370f220344838485384d6309401c805710a62c14036807100de2d5c5f28c3d174640c40b0818d0a922cdc6568b7c90a707ec62d81e704d630940618c4f0a4644d42a791e284d7300c1358039092a126c4298b0500da01c40378b5717ca30f45d184530a92111c13789370f12352c489c16116f9214e4298be5122607ec0fa8c5b1f822f22489c03910a62f94019826b00ae022c3898fef007201dc5d18c3d092a126c223826f08a614ec4db820518b5214e019826b0072015c0f791af0e2a1c4c1778f7b1e8a3fbc3e58c3d215e405c0aa8c6f18e6316c2a685f10d223f4a40cc52504161612135c395187900e61358c5b10a630941d48955166e09ac62d842110a6309440c8fad16ae027c287803906be0c9c18a89f5160a03ac481881704b2013c0da8b7d12260464088837500b243c24fac81910a630942468955166e0c9c18a849b0086011421c8b7d04b2109c05c89f49f5b030c627816902ca0fa40748c6b04e630f429b8be5072e01ac83f81f303da2c140228bc89033214c6128955084209ac62d816902ca20640748c3d04e614ec1cb8be500d641fc0f381f301362c1240cc853184a09ac62d8b5710320e5c61e481990a630944aa8421166e059c0b4881901d62c1404d81e7041205845e48fff16f9214e4aa8b3704d6316c1938167062a05a41b38fad04b244a40148c3d074220640588852a0ff05a40b2907ea25305a40b38fad179209ac62d8047160a07e41938955062a09642108b3702ca30f429d83a500be240c0758b5720ff03a412e82732022)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c5458a8d163e2c340568a89124a136c20385a1016a3aa403189e505261a0412c820b1e0d2c7e39187251e6e1fdc0bb812d08aa105c7718a82961b282c4b8892501a22c7a575cb0d15ce2b3454384bd06b60d744b88345061e3df45758a8c963f24945448b11880e03da575ca0b124a034426e83fb151216845754b0d959a2a1c25e835b14160d744b8892501a20d1424384a3094a2a0c54680b3067605cc39d87431e6e1ffc0bd8177096a04b454284550cae3c445454b0581662c0619d8af382e61d0c3ff86b295df195c34b4ae795ce16641ad8a0b06ba25c449280d1068a2bae05980f70e461c9479b87951dfe05ea573c925080e2a22571c075204d2b361ae8fbc94e3172428347118e2205ea513c0b302e527d632a90c093030d74880496380e2080c04d4955809609340e049378066143c29d808b1e5e1c543898f7b1fde0dd42308f98923f00c42888f2e922b012470d4103820644aa489c0511aad243e2858e4490c315543f1481783e2434206bc0710aaa035a24ac52720f9074616981ca82b3187c361408f80e60562044c089011e2bca057c0af186a0e9c60c40af872a0e6c60e408f90c2205c0498039092a126c487808f239201bc22980af17fe2fdc5c99115238e47141d78bfa815f243c0478039015e0742487c861203d21c60af845490c30034020808e8e0f01ac38347f380d61fca193c03f0a3a3faa0e8c49f092a01b41fc41bb803a4052057c01b003a147c193831d0b1e152c28385850b0206ec2eb80af07d2074414041bb892a0c74191849b0c9e1b7c89f85fc815f127c24a89130bad02260448bfb007221845fb8871037602bc487808f23922c8c016911b1ff6301c607854b1826127c24a823f122703941f8490f90c2407a044c03910c22fdc43881bb0a3e02bc45e8bf3203e00cc5fb805f092a126c04791c901123fec38991b1121e303c7a28fef0a9a3f4c2c18bd303aa01dc2298674917b0edc84a487187220e648874861801a023c0268bf307560034047804916d6012c5d9804d17e602bc7ff47078a92428a1d9c51d219506ee01c83b30e0e0e446bc81ba8e0f1c1c5ff4733a106429a383c3b317ee017c80f802b0a7602bc0258bb3018208c4817873287672fdc047805723922ffc29d83a520ee0eca11fc58f203106ee5ff83ad17e504ce7bb86b2815f00e409981bb015e2bca0ddc1bb03f62ffa0ddc1e7062a123428f88610376163c56686930d2208fa0ddcc07015e06ec579870717ee21c41c88fc090e3150405781e70376030c5798b23005a023c02b91c92221218643080af03ce06ec0618af3011e01dc383486190c202bc579854f0e0d21860f3851f0376030c047800d037e00740578af303260c9c18e832309360bac85b870700ea077c143858f0a0e18542fe470783de2f4a061c04b018506ee0578af303ea2eca099c0390e0e04cc0dd80af10e106ee09981e700f2013c430851f048a06ec39ac4f70b6506ee28f82450376160c31085b4847f1b0c2d741338266079c49b89130a3e153c2c1823f0d2222f403c8245001a46ea099c91303ce24dc62082cf0e6a127c099848d092a126c5ad8391047e24548db891e926f153c82b8275003a01dc8ea81de923f016459d8c7d01d6438248ac2cf072204cc24f8495091a126c03c804f0a8e00348478b5b188231f45c08c2900b2109c47249138266127c24a88f78b760fe245ec1f5179508fe11f80af117a2b9c03b8f28917b079c11f854f0266127c24a88bd03be23d613a83f8917b02bc0f3812d0a3e08fc2a78583063a0c8c58882ea847f02bc11f8163015e079c45e423f815e079c11f88bd90e2214e0278078847f02bc0f3823f10e2151e0298078847f02bc571851f03ce2bdc429886110e201e4006823f15de059c18e832302ca0ba4586815905aa151c221824e90c302bc0f38315064621c416282451941214e057839515f51c1e3838038826701d4099473584920302383c0af0e6a1c1c4298b008e6b02bc43081e702ca066c03c8245009e012c006802b00a6415c14788bd23662b8c580850f0d1a0ea47de8734917b22f447a81fb166630841d580eb21ca30e2430c861160207c457748f583f6317a45ec1fb16a521c64388aeb03d22bba3c1c78321dd21c60fa81ef175d1c1e0fd870690c307ec0f78be090a707dc0fd8aea8e0f2c040fa8bc4859f153c8e9413382d205948f640c38a5609340de40af82be058416780af02ce125424d816910a60ef41dd84530266065403880290e0e21c424d848d0872079c5af8b97084e2e4c18a832301851c1e24d848d0872079c18a832316e630642138bf70187030c38382c1055e2182438c49b091a10e40b4816700e206540148447117e3ca45b5842717e51c1e061904701a504ce24a849b08a6079c18e832305ce1c1c09982d303d222f4223809310e122f624f8495091a126c5fb80c321fd21c60b3816910e221cc01441338936123421c816702d22d9c5ed813317ad214e0f380af0a3e127c24a8f51013601b442987c317a5214e38384950936114c191831d05ce0c9c169885305022fdc5a6844723962482429c51f093e12543e1c7c307f11c1e0f38b8f03d22e4c0618b8a8267109c22388bf117a024c01440af83ce02bc28f854f012e1612057c49b091a011c21c8041062a0c8c02282c100f6127c24a831d05ce) (ReplayFast.packedGroup 6 0x2ab40628b370aa21a9c0b2833d065a0a8433a8aa715560aac7ed8669018e2a1c19d8f4d08161c9407c50c981ce0a02044c0890f0d406e19e832d2192048c80d4f35844a0a047b280c70b763cd48f051dd80e23f0a8eac0710fc5472e1c8856ca3931aa428351c38b8a39bc79acf3522e946fe2598be4a3770d647a741578cbe055c17551b787b61aca8d9d08b08a546c68be81dd00ee115a0f6ccb503da33da8afc29d219e1e1c354915ea35f402c30647dd89920d743ee51a982960d5482d8184a2ef056c4aa516f9a5a03ac6b1516d8c8a45b28afc29d0f0e0d4c3558c389f43189c7d0515b8c4e452e09382c6986b0cf461a82c0a29301ec0b151478c4a06cc1635135845a3f4a7d2cfa508a544a61e685c90b2d44768008a26a237206c362511583620b1a3f3c35b0ba20a0c2aa8d828fbb1f743f38d82a22306ac1ae90b717b60b1c14f905b1f59443e18d8258a20f073c591510182460b0287bd0e1031143c62bf869ca1df41145c94d3d972634f40bc50a3824e0a7c85150e582be26040c44fc783323f1a870c14d12a92bce0568af2a0ab1fdc3948bc50d6602b42cc90549ffb17547fe4f4d8fee1ca419e8b8f02e22f1482486b30642043c05685ff1e99434635582290659433e19e81b70c4a0b0a737c4b71cdd0b6616c82669b7f05246df50cd80da026a7a6c5991e99432e0b082c6a1930cf419682c1036a406a863c1b70c4a0b1a860c4c50dc11cf639e8748a147050c886505b81c6416a849cfcb13e919a651a866915591eae1a6817a8cd319a44f587ab154d039607290f69ff7059c14f8f4e838f0b740e38f529e472f6c72ec2c11cb717fc0878bcb86762d7e84781708cd3062419e889711361a9c0b284c906ba2f2c14e8b5f1646052c196898105d608a407186590cd2198c0f086f70afa2f6c37087b907d20efa5e5c89711362f2c2ea8ffa9797299c1ae84c917961f9c2e485cf1cb62cdc37b90a3142226b414981c51cc20b5c6e5814d153a111472b4e5b912e226c36b8e1b013206ac10b857d0a0e0a842f88bda9c3728444d682931c352f2e533835d099203146c18e5d0dee1f743499093154e28444d68293038a39645e585d91cb6030c7914ffb82ca0d743538f4f053e089426480c51b061bdc34790b7203a3fec0c2501d81c2407285bc1b502460b1a851c57f21253976533835d099203146c186f70d261f7472e9093813206ac10b4e5d942226b414981c51cb9352e068834d1a95423e7b19048a1071d8c39f507f831241f60a589549f430b1c5dd843c811302248e485991f4141de0968162a0e305340c4505b81ba00a23eec1e50fba01d44c047e78fce1f7403b8184a0b308741965031898a1b7a7a6cf4d058d40be0ad82c6a03f0c8418982c2a03b036c014501982b60b1280ac2a10bf91e0e3c1910691ab013c0de48d391a623542834ffd86b6360c11280e712aa3fee7c38f8b0515078e32b81e29fa70f342cb4fc7853e00a27d8c4c9029206127d6c4c902b60612331c6690cc53e9624b83ee9f1b08ac1454f779eba3e341964f4b8096408a794c0750fc53c8e0598d1e9dc30a841964e6f81a205ea722c4f109da19d2164cc350591390e1b483ee9c6b01347d745f78bee141a70dc1c51cc536f603881dc9b7716ec3714d8389920d743714d578ba2141a331c6630a0d355620c84368a670ddc2994d4b896a05ea67cc35506590e76025839c995b0a745914ca18e52289a63ec13518eb12d40bc4c738b42101c79c8c6a98df1fdc635c5a10d65317e093843c98b71ff43a08a26989f1ca48c747afa31e1d0c3ff87ae98830a7461ec14b05d51eae3d58f63231d30e6283865303b60ba261ac32104b130a60878170984b095412c82250525194e329865d0a0d30861a78fb087270e4c8794c1380a602ea248c6a1092124de1cb893681af07fc06b456b8a7a15aa607c05d235d301e1d190ce980701948634bfb8a3a3e925fbc3a92199205e1d4881697e70e5c6aa4be5869e456a487c537121d2f861ab917682ab07c40aa4bdb867a416a5ebc049014928760348a1c97a701748a346a3807a390a2f7c6a30bdd2f2e0fb90588447063c1114bc9866e46aa5c9c4b717252df61a58b7c963f0cfc58f4bc5867605ca566c4c5159908fe2a8823e859f08141674bc180d631d2130c51f04c12dce1d590ae8f7f153c3df47b780d21eda4aac4c716e50aee295895482070aec08149138a5a244a5ddc0531b7510be106842e87ef0eec1fb4bb780a640725d7c3511e6e3ccc25b8b9302f22e8e31e812d08a92e7e20184cc972f136c2084b9386a21b425c7c33b0e521fdc0b88fc720912e2e19f81270c5a0b125c0c1cf20712df62598ee096f312f41ab86de96e70d64073818496d7189c21d4b678a0e1aa41508f4e96c71bdc31d4b5f86aa0a740a58b2313020bac13f86590dee03125adc15720092d5e14e833d0f0e3d2c16042d99e661b3c16c877496a713241ae86e30296457c4c04b4d9f2a1b4259dc35319f12cde264835d0dbd2cce313914a9647052c1aa82e6963f18843604b0d86420c440d5825295d70cf479182c295cf0cf40d58f2320b52b362e786550db91a06566835d12e20d141ad8a0b124a03443408a85096a05ec3a4872716192b3605989248d032b9c5668a87097a0d6c505835d12e22494068834506360c3c57586e90db2)) (q (ReplayFast.packedGroup 6 0x60419e89ad142207745798a67038a0bdc5548621216e397c0c480b31a3e408449e815b058e361412684291fa22a4a0efc6b31a460c640c0831b219e077a18dc9ad2192299a0efcaa7135a299c50881c506322e2c549831b067a18843728aad1e7617140ef8e55084a397a691c31b067a060475887ad1e760c644d68a67202a348c695c6212191348e19e87ad15260b0c12680b31a5610946915015935a2c7c8644f89868e45b279dcfaf071201341284f358aa6175a794c5cf23353ac619e862b0b5a1b02666c33d0c422c7c2d685ab048a0b0c150869d0a0e153434b41df83be44ec6de854f199a07ec7584f238c7a04b48774f1b8a9a424c33841d5816605ba0c0c1d503023ad61ac818890c3115c03888609c9f16ec8ba418183aa06041ae81888303075418c8aab067a06040d58f2283030a4c0c046b386aa06220c0c9ad0d662ab40ea818906aa060453381df22fa36f42a78457153a191c66881fb1d69386e3218f609b77043c4bbc33b02e11ace5568a1103aa0d145558aa7222225dc1aa8a670d66478c55446b38d6606ac55581d5155a0cf418c82c114222a9c0b082170ab217146dd46b3852607540c4835514ce1acc3798e1a9abf10743288615202930f67e9850696bf0cec51347e782be37920f1c15f08ad075672781d51abe1a9c04481d51abe175455581d5187a393c6af8225050e1f9c4bb8a670692078c54e84b51e511f9e5af87e69abf2ab478d8977096e0d4472781d5044a2aac79482870b76357c8ba4f2992ee031c794817a9e37393c61e8897113607540b28f1b053a076c0e7808922be3cec4d68677036e47ac8f44f1b955a299c1a58e4f03aa08945558f35050e16ec78d8aa90c8a1b3c6afcd5f10093c6e72781d5044a3cd47c4828683c7078c26086f72301393e0c48c3d03aa09cc13a828d1c9e26047c58d829c9f05940ea828d135a30f4139889711362aac19e86f31c9e0a740ed878721a2124c35481850a0e057c8f591e69c9f0a343798aa7135a09cc13a889711362554263807707f21f8c24e83cf079a13b42a78ffb0b4216bc0148f1b036a07dc7274cad8baa0a2a61ec1d5195a3d9461e89770baa35845564c3d83aa32b461e4f5586a212dc8229174995b06247aa8cad14ce075414689ad20aa432617b8aa8a0ab07547c4c89711362d9e0b289550b9a174c0ad90c716cd3d560ea822501ce0a2a650c33b19413cee04486a90d56141a794cd5f0e8d1f9e0b282250d4e1f9c3c3910b1e5201dc4c04f3581ce07526b0c3511e69357e19d90549a070a741734c3d844a4322168c40707c508768b78cd283ab075410e81dd187a075c0c4833d053a05948688bdb0356225c44d82d10296086c7aa82ea987b06240ea821d03ba06ac1688d0283bb3cec0ee81890fab1f5414e81e10aaa30f20eeca11135a077c0ee917b0a9e01dc6b080d1127a25da10ec21d14ce2bce6568188843b075410e86b383560844168c1ab15560cf40b08af3058108760c489ad142207140ea821d05a119a682d893c85a30754731421d955626b40e2833b05ee2aa41a3869f05561acc79986691b960b4416b87751cc208746af466982be053465b8a9d01062df43348a869abf26b444b889b067a1a4c3478e59216e07ec0868cb69a07086c2a787d51f11323e6478d0301e2357a8fcc48509120fe28f5c33d23d535866b08c8ea3ef2bd40fd8c009e7736f4038829d1e751f5603a87d49997323c64480ed199547d624e83f89ac307ec6b04f558be214842834b5f83560cf419d8af317b60b042ff810f16bd2bce19d8321161a3d542cc8af2a2c32f540f78af48d670cec19e873b0fea05c45e291610d66043c05682c50b320c8412b51f39fe6160c815c54d0dc53f7e7ef902b04ad32060968c808fb71d043ed51f18c8a3d828f7c4bf07dd47b6068897683db07b46624fa5897e3e928f5c1b70a420b0a8f4cc6903ee2f428f3cc6903f62c4a8f2c55500ea07828efc54d0ce129c62628acd14e21b828c2c4b506a22df409a9044a2230d348e1509389e2160a80dd093166d3cee0f0855502be0baa0eac1d5052532060878162986b33140fa8e14821b05940af8161127a416c14f810d09320cb23eac077127907560c487d5040a2a9c508889b03560cf40b28b57155a1bcc2e28c35053a07540eb82c121a204742eb8c81203530d655686f31556299c61a8f3b0d362aa279dca11069e478c5534b5782ca1a9c3ee8b57053a075408e901a986b0794571893c8fab06246568aa7142206ac55591df15521f542e28c3500f6085c2ac8dbb8afe461261ac7d50d921bcc5538a110b8a477c5548a67068e06ac5558c35041e1a6c7a6863d100a1b3a61ac217198a15642bf82d5150e1b3c20587d68fab2ab426491df15522a9c0d58aab055630d43348a871e9a102c39287d51e7601ec10b85590d2636ec2f34f3b912e226c0d580f9018e2604888815f0d2a085a61acaad154e06ac55582ab018a16ec3348a8706763d342058f3b0e4a1f542cc85e70ab2085c03d816101f602b461a51df9422299c1a38aa71556477c8f1d16d100a3d3619d8f4ca3bf19ec37b889711362ab459b80c523c6477c0d5807b042e1564556867b0dee03142dd8aa715560aac3349185950e0cec7a6840b2309478e2a881ab067a0c84114901f058217c4283852102c2085a8efc67b0dee) (ReplayFast.packedGroup 6 0x3cdc799907722ea031c11040f38132058a02cc0f3022201640c440d9874615247a9405982ea02c419b825d011228d444a8899154e299c14c91ab0b4a101c39d873f10061c9c3b1879720b208dc11c83e300b2067c06c42ad84421b52088c111031108862dd828a822341f407940ff8be219c206cc221090203644aa871f025a1bec08880fe852f0ccc0598a27080e3cb2134d11d1cdd03ce0798188846b169469540f381e627aa0cdc61f0d39055e30f86be81e703cc0448a3481e7284410f80b1066e055c1488297068e26b45538a6702962604063819b02da043c15782350eca1c3c8a480f28337087c05883370e761cfc3b387270ec603dc07982350472176c03d819b15e609a214bc21f01620cdc1ae918f0e7e1d8c11a82af135a2db47d6821f0e760ab43b38b25018e40a4132804b00822bca0abc089146a305437a8a110662087c8c78fb10e763ccc5538aad0b8a1a848df82d90eea2a74533829702ad30565088291043e3ec48c780b118292db65b682ac982b3054156c33105593ec61a78aac950345ac84191aa943f129c31b4a05950228141a58a1e9e9f15fc10c430b85462e02156c73b0e7e1dd43b1830b055a08d25a9c65916a5145e29281be84db184c28b426984da0c241344f3b8cbe054c22b4f298a4a095275ac6230c2604226abc6230d3932f6199811902e131f61a48c7c802f005c00680bc989f14848f94ad986b23ca2403c54d0cf102fe02980be8f5f148431946b794ce0bcc51a460f8c46141a305c021002602f2270c36b06ce10da18dc6450c8e2b62168c60f09c2182a084c5cb1aad02263d7833f0d4a32f4044818902ca0d647ae89eb113602c479d8eb514ce0c6c0848d23100e0c8414f901d1fb62a7416886f51f623d3c01442d1811227ac3d786e5155a2df4627880482132a9c04489eb016232f43d786a50c4218b435b86f5231e1cfc3cb84c902ca2554870810907921694168431b997a062479d808913d602c444d83590f5e0cfc35281651eba463c39f876306361b0c69186c1100e12142cc829f046e40740cd902f03090c6e3d787ad152632f43108aa921c20c6a79dc08913d602c444d8cbd03120d643d7833f0d4a05947ae8295221626b40c48a672192022414a89eb016232f41ac81650f5e0cfc35286211e76201a885c29d2216391c8cd8806a2770144160511b867e00548cd9115858a013c161510b853a076c68182e902fe1544142510183624402877c4b706a205e2849c33f0c5a129c363508f8082258a83bc35123c13e3627d85511f1a00a2662c1f11989416620380b501f51ebe04487aea0ab149429082c6a08b12fc8d944ff89fe13dc33a502b845645ca80fc0e5050245cc8b450158a5616c23d7c9eb0f5e2aaa7c4c29d0c4a185461c4e478d56391a7b8c5cd0ba6141a7a7c0c122e53cee1908f2981ce2554770cccb00ee0a0275ac29d220d3ac63548ee08093012402582c699970a1c14085530fc5323e6658c8f01d603bc693415786aa055a69ec4b706a23cdc7998d3c9cb30b0429782c48307060c0844cf9853a33e2357c5a10d5d201e82c88069a570cdc058821f231e420c11c42d9869e1d9c16c4d2382464452666c65905d5316e19d8c5b18530cec6354807866e0b0c162819b100e30a265eccbd01620cdc5088aa7231e1cfc3b185a522d532f604489ea994b169469a4be18abe17a25c5c5a51a7d2a061a3834f15012d9e2aa867096af0a745f046fd8dfa022a586d08f231d2bce0e18210900f420c11a476d83ee39623b4cca503ee32f2359c48508710ae624c848b0871060639f8763046d04362a5902a811302240d581811136225c0868bdb216e0b1c150810f024e2a9c20380b303aa2a4c39f8797057216642d685ab07ca3ebc283836f150e02642bb83c285730604086808903560b1c08781d50e7e1c9c0598aa7080e2f6c18c901f216e0ae419e8aeb0d82096414686f5204203dc5088fad23d9077e112828d04a504360c481650302225c44d808903560cf455380b3021a16642d586b50d76466c0ef8aad044e284414681d306b23d942a58212844f101c1a785c51ee104360598089154e101c0c482b91552225c44d81ab067a0434160810f024604740ad81d5044e1cec39f828d1e661c9c50880f7018e260455684c71f1246a4533410d8166101c0c0862d1526225c44d808903560cf418c8321053a2c34533828d14221acc51383050ed22ab45ab87d50eda085c04a810c8fab1724794476d9b0615347e9919a8ed30d1c7c485c510121c9c3b4870d01f6099c2f3807b0386156410b46b38e7e1c9c07b80c71fb60c6e2308a9c857302240d581810c422f6c85b82c706320a7c44b889b063606220e3cf2b01f5022604481810d4a0ae40e3829d031205945918f4f0fa9071e04482b9135a1acc55381810d4a3fec12e8a67112e226c0c481651e9e0a5c57990b7203a02cc2038fdb153a432444b889b030233343728aad0696191c5be8805100e2024394876d0e4e05bc07d810f005e01ec0419077038d2bce0c08d2b14cd1ace14980888637056c33442b983120d6414941dd898e206a044c1dd03021a9404482b8829f053c8b142b994ce26b40c081dd0572432444b889b0d4a3fec1128621216e062480e8b67050d0ae675a81dc849b0c8415c825283bf1a9459b80c50992154488d41dd83be))) (q (q (ReplayFast.packedGroup 6 0x45ec0f48e76a35305846804dbb9b7610f28c9c4af169946060fa8e2ea2fb000c1588f1683c301c40f0500b884a3b924cac5a513290b4680582d0a2f738ec1ca8e2ea2df128c79f50e9a34a16bc35590e8a2db25dc8b5d00102f145a614e90e6a2c7188480d515f8ae60efa89ac351220540b619981709f8b47947e2493780be24da48fc1f9123d301e0188c068d6f0d0435b502b8d1e40b206fc0df205544ae2e69134a23b00c40014d4f896e464a366c35f0d9904861bc8121005113861a58a008253197c22841058c4e13840948d4f020a10f2885d14305813e860938fa0a20f0c3c1754fad866e3eb2871c1b5058143262318469117d42a681783ee9ac304746b04e55998e07bc72a498b895e12c4256898aa10714b47d747ab81a21eaa2c3cc6f0b0d41662578b8f209f1ecc2664c3d897e114a52ac48f14a91d163a284cc9597066461e4a77887610e431782de930b26145618acb230a29da61ec321054230f22cbc22f0b2d0b26164837ea05f125c244843aa03f1ca4687501b867e1b1a49dc93b10152d365a684cca00b2a3c2348a9a8e1f0d543874fc59f1640148be4fc386320c3c1614f7580ea3dd27d8c493093a0fba7d6c33b13e1048620d812099f3059467c424d867a06d485b824d0581012602490289ac3107c6b04f87a1c604e27bad17b1f8636da7b2c3ab01a93d6e7d1837d1f9214b41634f538a4214941614f238a4643723f7c6450c8e2a8216ec7ef05b92b6e05989328593014c164424d867a093256bcad708ca11ac5684ad795b6117456b4a67890a299a637c19318dd3b067d182c69cdf06c402a4e358702004c2834e0b98fa223a6bccbc912b5048614f81209ac30a7c8274d5d89da46b215fcf8b0509003e7d1800e81d32eec007c439057e10da006c00f001a03a2687cbc913dd32be5368c7d154531be0ca821096531ca45e44039965200e260ac5291c691d163a2817897c30e241634b81808a43325b6c6a7053a343a592c06703a11da659281fb03e21da2592cb2503d207d43b44b259c1607bc6574abf82fe058a556c123023a416a164c33d009a014416441b7836e14845754a5794ae2a842358a909553047409180e4950305342294a7f98fa247249dc799099924d649d894108de24d2533c48907dd296652c8a9708d22a2a52cc46f08d62a0a52bc46508ba2a5a52ac49707f1293665e8613a00231f2307c6130c1d290e1ff8be0946b129c2628fcb0d7e3df47ea830f0b9e1b820abc4a702ad060605c85a503022f22515c0b90b4a2a0250fcbe518de20124d6c19d146909ee13d909e8fcf0b4c3f3471f888e3572047c41107e5006600c808e8d9f0fa475742e18bbe3aba083c2e1020d1ae602090208033007c00c80e88bef206c2fb84a08d6f16b430e86c08427084c10880990b01041e08386518bf20aa22fac4a7086d0c2e0a2830a8113189c87340278312009c044871f0d6d071e05981c7144d170e1a78e6e8ab712fc5d7452b8ca21074228431b8786104215dc353039e0d4425b8b811e460ba20efc3410c221b0a02cc3410659009e01380590682077a153c52d0c6d098e29585ae804f009c0c4419f8a5a2afa00dc021003603a209fc5c30ab6179a013c089146a0ccc51381df0e3e009c5538a670112067c372813e833f1cfc386889b06ba1a9c0b28f5d018a16ec20385e5033e166455486c10c3a406a10dc65720e5077e5558c5b154d009e55689ad004e062209fc13f146906be14681cf06a63582081c28d039e0d4c7b2402780b21b3c0138341065e0c4488380e706b23e1c2dd8fdb0112305452c8f7514ad009e0b286cf06b2016411281af0d4a0cb4081828d01121bd42fa85ad20fa009c0738f870502098c2fc8fdb1d8e305418d8a2a835f1b3c1ac8059051a06bc0ef80e71f0e163c4aa815f0436147c2d741af80b21b3c14681030de205941ac8b2520fa226c11281af16da3e1c14081d304020a9c1ac8f710bf23f6c15d831b1d8d0aee7e28a7e854f0d640b28e4723920cb2081c6cf06b2059402c828d044a022450f86a5065a3d740818f5b04a216ac2d681ad20fa009c0738f8705020a9c8034103811205941ac82250d4a0cb483e80271eba0a34073828103a6040c2d585ad0576141c30885fb0bf225540af8fdb02b6086c34b857f0d7235e421f8c15149a295422f8a42982b281439d8f3314ce2df454e4103851a08941ac828102ca1a9419681df035a08040ff8103017a007c15485f90d31040e8958103020e058a153c2a7203d2db607386ce943f1b3c1ac816500b20a343798b251136287a592cc171eb9287e37986cf06b20164146822501ce3e1c140828d12aa17340af8a1f03be086c2bd85ae943f06bc10090a91ee10a9e35482a70659009e28280270551004600f8011017917d60ef86c11efa06bc2fa8a1e95e71ca45024a1181320f02502c333144d1b3e367818884d30cec1a68268827f299c17a8aa8827704fc003813a8d9f2844556871f140a022451a8a6706662a9c2e28a270e763ccc5be86cf153a18f449ec14d08ad225665e8f630d611d961e483f88e3f0d540448a35154e0ccc0598a27080e1cfc39380f7018e1c3e0a5893c8dab064c0ca821289030fa449e43318cbe1a6a0acc4a702b10b6602080bc847313b42eb423785460baa110c5c51d81016602c89ea833f022417a8a348223) (ReplayFast.packedGroup 6 0x21e60c98325063e0b9c0ff82190a4a3a5435586a91cfa3f34283487390fa21cc32188789f9b0c9418f82e703ce3ea47e6857f0926126422d900d17222f745f7844505ae21ca806cfa90926126422d900d175601f45cd500d8d4e0b4c43e887310f2190c5878c47185e00cc8e84fcd8926126422d8325063e0b9c353886f117222ec3238bef05a62eaa7d4cfa915f20e8c60d4fa9872a0eac57e4e958d561aa424986a70a9a19e48d3850683ff08240ff8e9507422fe27a5c3a9075e307a792c683190d3c5e1d083a918353a56104820d180115be0af8ba083ff15bc10481ff1d292f7e5ef806b186d3a565ea8fef20262fe2604c3d7180915be10481ff041a079c0c987c518022f5474a8c110a7a429c60686ab02aa1a345fa856f21121ee46028551238a30242ee8bfc9d2b01f45fc4e7d8d561aa40c983670a62141a71ac4db0dd938b629d853d17b936ee61d8c2307322c0a6bec50f0a1a30b26a2c071008a07fc04d49498a5a45ba099c4030b4204ca325c5a50b522522306c4250a3218322a2c4450a8a192a68dc53d0ad93406034844d071d33d62a5858495531a4481e478385661e0a4d6c5c509211c4620680d10e210ce619c85a302651c46258871084431624110854d0b091f9e19f84a522cd1f8639487f71f9a41223efcd17088e139c23b879f8c1a1f7c3cf47719afa26b467540378d2636ec01b87711d2e083c8d447718d2636ec01b83ab072a33ac1078d1a89cb0ac427240379b761a4c01b87710fc20e6c67a82071ced1f8673e82051d5d1dc601b8dbb03ce0e4427786910d2633d4023820d21ba1dc48be8f17084619ec272815f1bed1dc601b869319ea36ec107839b1d49139616982fb0ede1dc47a284e48ee31dc43b787df1e8a2aa22f5c0510393011c0b14037a28a36ec34981c9041e34b40e48dbb041e1a4c74a8e63039236ec106820f0d2617ac01b8e268bd707246dd820f0d261a440f385eb1d8a19ec3f383ea8bd736ec106820f1a89072679286930cf61a442778dbb03ce3a547a58d0106ce0e442a68fa907023e8c211802b00a238b41f591391b6a40bc28d82cd0e9e1d4c7a287e10c1a139c2f581c91c693d2e1d18e76839301740e4825d082212ec8b786790b92031400683f89e4b1a4c3488d010cf636ec8a281e7072215346468cd3103238b4158851b006e069c3a9877305fd1d663ac904a9d2b081c1028e949a0334041d18f029d2b334c1d18ea499eb33d41d183b11ded33d667a839b19d538b665a83a31c7530d661a81ef23c52f5e5eb8ef7074e3b4a6dac2af056236d268dcd1b1d4936ee277854d072216126bec3950746337a68dc3951d2d2f5e1cd8d1a91eb082c47a4aeb84862eea553c44708ed23d61218f4a8d63152480644ef91ea1ac448a84ef04422a9c2bd85230a4a1424348854d0d2619ec8bd8293052a09741188aeb1da63ba415881a30e9e1d4c7a2877317820bec5eb8e6c9a373b741ca8ef697af0b348ea46b18442148c28f86930d6213bc1108aa70a46149434886930cf645ec74b8aeb872a3c0c2d082d09553183427390c493d700fc89c491589de088455385230a3e149434886930cf624544f58aa91a0232d4168c03f084a0ac4168913895531a4c29191a9044127ae1d189ad87563b4a48ac5a119f60eac77244ef89de2a9c2d088f58442148c28f86930d633b941ca8f0089df245435884ef044215ec291851f0a4a13d427986910d2627ac4988293052a020c4d68aab09a223d432f8aa308be2a648ad8a3b196a0ac48e448f5844a24c40418a6d05e628ec163833d22b632d45548259153207a45eb836f11ea32e24f5c91504422a9c291852507fe000c0fa91ec922b13bc11085230d2246b448a8a9914760bcc536865f08be2a8a4d6c46908c62a64551915b0cbe28ec1798a6c8d6313bc11085230a3e149434889ad0d6227c45758a3b05e629b432f8aa308be2a648d68ca70562333a4d6c1f50756385a48ac5250d22432a0d4c03f03511ac61108aa70a46147c2d28e95072a3a72277c221154e148c28f85250d221a4c58f81570d6e1afc25284ef13ce11a44f544ef89de28c40cec19d030113be2d2836f1c5a11a44d64221954e15ec28f85250af21a4c1108a8d134e2c7c0ab86b7145e2a0c4f28119033a02e42d28d7d122a346a110caa70af6148c28f85250af21a442a686931e4a18f451791810cb22a3c11089711726201439487f70d6236ec5414221951e13bc0a589551416175c1498220a303269c51782f314c13c968ad8a830b423c92553c57915121a4c34885250a462a9c8c090cb2353337c1d18ed2a30346043488525154e0b1c34983ab084a46a28c0caa70af614941ca83ab2302456c4e151818d261a442bc85250af62a9c16385230a4a46ac675807123c12a9e51b857915121a4c34885250a462a9c8c091e6a3c3010c04d5181887a47840b09180a3c310f41d5816123c1479e2bd89ae954f1a4c34885790a3e148c5538ab1152a18248f34aa782ae1afc2528aa7151211a454a51fb894610da8f9ce77072a39b28f6ccd723d70e546704f95896213347ca8b9299b70ac466d4ca999520e5465551e786de3ba28c0d18119bd478e0f48cb4a3c3337c1ca8ceaa393336c1ca8ce6a36712e47fc500b891e137249ccf0f084a3b5a1fec40507fa24e2792d00b1e4946b60b0843ca357)) (q (ReplayFast.packedGroup 6 0xe5461b41ff98360e6c60f41c1984e280c5fa40498bda1e0a016c049005a07f45fc4049805a07f40ff804915e904062228ff0809300b40fe8201180200b40fe81e70a760e9402485310d061a3484486ab0d4a16bc6024049820200b40fe81c1181a143c019805f03ce1aa4352852f05fa3cbc38a867b1ef618c42118048838300b40fe8bf482d71aa4353855505ca19e2080c3a50a76017c0f38732810b1aa435385550cdd01ce3438c2c8093143c1d690b0805b07fc0428049072e15ac10c8be30aae19ec0398c650382014c016816b02022dea016c1e718ca42cc3ae82ef04862cd40168fa30722303a0e0c073184600cc0f38c6521661d74177805d0756022a0b5d19d0d3104063e087f118c60aac8c5407398760e8c0b58c231cfa154463087cd03261aac1b38c3b0cb6194c02e81e703821fcc5aa80730202138a2dbc05d038334645bd416b8f9a07fc1b680331b76070460787151ef616dc62e851510de05ac8ce8b7a8b6f1aac35285b683831f3435586a5038231742dbc2450b6d07063e68317064a21bc80c81c100961fe2437c2430ff30f7459a47cd80ba07fc0f386a90d4e13b42988c23006630ec6dd85490f9a38fc166867908861fb23e6c03320051ede35486a70cde19c422182cd0f6d155e024856b0d4a1a9c2ab456b872e124c18f83250932082c2b585750a9a15dc17487cd08a21a9c3fc886f10e629e45398643190d21ce3538a8f0fde321a437c6a714ea2b245608647190d1fe635287d18d4e1bba3e6c3a317f115ae0c9852504160e5c04281ff0d561aa473e85070ad6306c0198fa903ce1aa435387d10f9a1a4c62547d197ba311c859875d05de303a2b5c493063e1a9c19284990ad60e643e882e918221fe42bf88bb10de191c22888b88ff31a9c3fc88730d0a2372439c4930932191c3228451119d1fe6192831f05d2124c353849908a221ca3e8c56b0732122c24c87d10d261a442bf8437116e109464247d18d521a9c3e6c66f02a619c23dbd0ab0d6115ae0f386a90d4e2f642a4856b185e1edc337867108860b347d4904b211a3e623dbc693186515ae5ec81e721661d743c7903e872f01240ff8b0304162bd20e5c693162501260ff804903962bc457c8afd02aa0e5c03590f2839701240ff85590432079c34681cb00be2fcc1d2853b0ad61a0e1d2805f21e5072e02481cb183515ae8448a03184d072e34681e7075a143c0198bdd1a361f2c17781ca85b738f485840498d1a07fc2ac821905b615ac34181e700921edc285850d140631c23dbc02d1e5d1a0e3418435071101260ff85590432012473e86a50a16143459f8c7104863572024c1e703fe156410c82db0ad61a0c02483a5223e346a024c3a51cfa1edc0168b2104862edc8ce8beb0fa21f147f7903f17de15445f4906d00922d2a3dbc7cd1e5e0914286919d17d51a0e0f3868316d21a340178a030f991a0e0f383a51cfa014c3db802f0d06090c03e9029170e2d1c2a887f317051f365f3850b1e5d1ede1d2909c8d0700b40178b188ad70b6c0ff855904322bc40ff8e7d03ce0e84346807d161e15445848a0922490b6e0ff8afd03fe156410c82db140630fa16dc50b03ce07fc2ac821905b639f429a8bdd0d06311c2a88c430ad61f143e58f4505de2f4c5a883b522a22cb412180a1182515ae1da856a8d071a0c3e690b285b739f45018bdd187e017428585d91886154462383b50ff1072e1da8c0e810b21e410581ff03ce072c16d87b717c60174859875d05de021461180331b76022a2abc6ef18d102160f3820b17c642cc3ae82ef0c7a39f40428bb705561a143f8408584162f8c02e81e704862cd4016808501d603c45aa8c4d07d2155a3dbc1cb10f20b6c0f386830a72280c53d8be71722142c53e856d0f8a3fbc3db8bdc94fb0e945ee4a038d561a945014a7b80ba405c7a287c50eba0bbc34185390fe20aac1da87f901164544844850900560704122824316710b6e10581ff03ce2c0c5788ae915fa0e8416d4a098d561a942ec8b071407091480a42fd875a41920e5c87904160c9418f82e703fe079c17e8e7d1f5231dc35486a714f6280c5818af1161e2be416986710a1e19ec0e54a0394f628245014a7b8d521a9c5d08bab17362e6471686790ce2110c33d838d2102302a504c2d314121dfc09b8c3a94131aa4353875b0eba0b2c17790670116110c0198679185d280e35486a717c62f745f78bd90ce2143c019867b1e5d0bf60ff8c7710f2082c0f3853505fa2f8c5788b9117ba0e945048a030e2528261d2915101162c84017824316d246745f590a7140f1f14501cfef04dd0bf629a81ff18ee21e410581e705fa15446328b0f1756311c1d281370eba3d1417787c522a2022c8538b41005e320c121919d170d0bf629a81ff18ee21e41058325063e0b9c0f386a70aae0bf41698ae917422e6c1d28a070ce643cc5014a078926126422942fd8926126422982fc8ad3142c2ec856885fb079c29a8e3f0eb61dcc17e4a0395d22e841d290a7175a1a3c5d442fd8d4e19cc33d82fc90f30c9418f82e703fe079c2498499032608642928e9510f214d42ba854b08b6280c5878bef17561fa46234a0398ee0c7c19282e717f20ca418f82830d4e281c5c88be905ae11345018a7d0b8a29ea503d0170eba1e3c6808b949407281c5018643141121f661983991625) (q (ReplayFast.packedGroup 6 0x308c581805f039611c47dc8b7b084e058c3818c6503de3e2c5f14471839604140de8c23000a2c0c01982fd005a318c2128b730efa1e043c28fef1f221c6c81f8aa718ca2e847c583e9981e2f8a0e5c105037a19ec0e0868b18c507062978514837b14ec082800505fa00b40fd81f10d1a47dc57c8af1039606f4297839d07ba2b820decaf90786122c24c84371616109468b8abd15d23e2c34c4005805a0114002852f1f7206f40e083e916de280c1218b7f07ba2c620e0c02d05fa04140028fb90a5e14541b0853b0cf607040f88bd917ea445c615890f0f8a3fbc1378b991f16040461743e985fa00b40828045000a3ee42978515216a0aac1b0877b0efa3fbc3c0873121b6001c87e43618cf6308c5bd842702be2e842238d1709be150a0a0c44516ba2392002c10505fa00146118c630ade1a2c28c84470a8605845bd4005800a0bf429d836104de2ea401681f117d630347c58a03222e31c40a08c7a86c30bf43c787cb03e21a345f58c0d1406445c638890f18f50016002836105fa14ec34381f117b2109468b4361800a057c0ddc1f1172100163438d7d0a761264245843705fa00140dd826f0f1a1ea41b08425185e17b416b854486c30bf468b4009888a002438141bb8926126424584371afa00142288687020a0bf434c83e91406445c23883610f1e1f2c48781ba87d30fa46084471820a1a64249849908a21a1c24584371406445c1b08141037731fc61584450375050602282fd005a0c5c192906d0282057416281bf037213b41218fbb162a0f745a74141863e0c941758b4904e636f2002c53b05fa00b42aa8f8b000a09bc5ca91171f762e9c8368b48800b00b42aa91d5059a12642498f8b08a618f4343853b07f60bf435387890f1a1e3c7bd82cb1f221f2c2b3847100d2155c0e0842520f600140a045578d0e14ec2ec8d17084a30ac88b8bf488e300b47c58557172a176488b8ba68283111c56884711f2a05022abcb9514062e92289c2430181138e7f786ab0d52210c283855520262f6222dc9bd136a18244cd428385d207bc7f642758d561a9c13a8f348397155c583418d83f62c1a082c2830a4a06340e581050a2a0fa624c848b086e124c31e845117ea138c60641bb884a2b3a082c493093218f42288525005a1aac354848b032615cc28381bb0046005428b810517ea111445f8427084a2dbc7dc8c0c8397063414181cb0a4a0bf401686ab0d52122c0c983e90ae6141c0dd8023002a145c0828bf5055619ec03d8c110d22116c7c58c0d22c2435a22dcc0d172a146421287de87d314940c6802d213630420c6c525005a280c1f485830a9a14540c683618932122c21b849308a231c461384e300c5063629285150396280c0168ff30b06153422d8535048e0d842c68683185a2f646178513031a40fc2f687bc8d07149401685830a6a1a0c5978b728d071a943538e351909145601686a90d4a3ee415c863088b70bf40168c2b18da31fc0198515207e1e247bd907b0d4631ec7dc8b8287d3280c14181cb0a4a0bf401686ab0d52122c35281930ae6141c0dd8023002a06f428b8243020a1a0c383845b0e661d6c35285a1109a0fa459e905703de2c821f4c3dd01d630ac1f48b4e8eb7168441647338d561a9c6368b3920ae0fa42eb8be716b209742a4809f01d6417a383c02d0d4a1a9c46f88c70b42309c213842516fe3ee4638468389261264413868308a223342228c2f00c60f745a046838d2602cc5a2445b8a8216ec02f85c520221e247bd845b0d261a4461990af1909116e249849908a2127424986a507f2103c823845b118a234422e88d888b71c1c2d081ef17cd0a0e0e5852505fa00b424e8493032633d422d8283140620642c4822109f61a0c1fc47078b421c1c5f346838526039c1498493093211443998a890d4a1a9c34185a113091cce35586a9063e0c9461c4683972e31e2141c02d0a4a33d403d82fd06520c7c3538fc1050645842b5c9bf137217144cb445b805a149467a81cb00be0bf42c48221082219ec63f84cb0715072e01681cb077a2e0422d41cb8396155e5018af48397155c0e58b068aaf1494016849d09260ef467a8b8107f1116e249802d0a4a33d48fa41cb8a4a00b4249848b09322be428a845b1616072c2c1854d086e114458784e3884a19f42228ace8397138c0e58b0e89c72c2c57c852505fa1aac3548493091612640c9863d086e11442128445157622fc2b9850688b72be429282fd005a1aa43528fb915ca0ae4318867b0d222c3c222854285fb0e4417e8fa31f51113635586a50b5d0e961d28afd076230da1d2c3a307362bfa1cbcff715fe0e9461b42fd805a011417e8517017e0e5c78b8c3a85fb0bf40368493003a1aac24e86a903260e5c2268c3b0a4a138c283444d85fa01bc5cd807117ba01b45a882ab005a124c18f83251c5a06140f882d305ce23c44a880d11fc2157c4d2439787420bf4036806f00e2015c1cb855717c62e84226825d0a920b4c0e6875b059605848998b7a889b2e845f18b55063e124c0c286ab0d4e0c9424c856b0bae15441788c6508b6113416a896d124115ae24991f48aaf0bf40368391093a124c29287c2872f0bf40368493093a0e5c60084e38a960fe21cbc2fd003a1aac35481931cfa141c292839518450bf601680450722026a10cc3af073630ea0ffc1ff074e) (ReplayFast.packedGroup 6 0x122c192849907722e046a2809b1e422ccc03789bb1ff20b9c0dd8185158229d409a896a84c706340168005017e014c17e84930916126413183b901363c84599806f1ff219dc5608c4b088e2eb2131c02d000a39f417e826315fa30ec1db80c284c700141c4802d000a02fc0828fb91cfa0aac17e842304c60edc5bd8b03028231942aa8be303de16da0e5c423071106360168005017e04147dc8e7d05fa0e243138fa307720edc0e5818d0846132c155828305722b9457e8b07028211ec58787a30aa21f2c4878b0885731a940fd89cf1396168426d8c7885072dec5818c3b005e017c472847b18ca1e942aa871b07d106360028fa3076e136c0aac68d18d104160028389005a001405f8317064a439a039c493093211445788b0f15fa0b542228a728097001473e804b07f615447d8404b831a012c2ac8005005a02fc24984991f6a0a0c039868d08a2271a039c3fb1f62012c08280051cfa0bf4016855302aa151c0394283820a001401681bd0a8e09e661f844500c50706621844518fd06f65fc8445182106361c4800480e72fe45ea82831821012e0258105000a00b413183bb18ba151c600404b820a01cc08283fb000a39f4016804b1f462bac2a38b07167206f463691d7031a07bc62e854f17cd06f62a583c48097012c082c3fb000a39f40e0800507f60e2401680bf062e124c24586a50d4e0c9408284dd01121bba082c02d000a02fc1c486a50d4e041431386f30d3904160028e7d0d4a1a9c37681bd020a154413c8add080a251a141c1f100f909e67928c6884c73e8c00241bd8bbe31a2082c3fb1f61030e18f83250a9a153c623828317b90016061800518362fe41ee8513165904060b08b7481870014039cc3f14062fe2025c1cb18090016002804b00e62cc45fe849d09260412039c00500e6012c06183dd18a1030e5018bfc809701cc00286ab093a124c35381bd009614942a5844d0bae0fc413c8c08809701cc01683d707b2012c62e80c31669012e08081bd00e60f640254101837a01cc1eb8101000a00b424e849314060ae462e815583e22f9a025c005093a124c1f8802d04be2c9c5ea804b0202001401681f304c62bd2082c04b048640a41f840738d561a940398c230a4a04140aa43618bae09e41f841bd800a3ec2082c005183e04141ed8b2a820b00b40398c230a4a0412039c005183e0bf4016853b06c22d3c0de878f0f962fd45018c27206a0f6c595839d0a5e01ca1b0c55902020014016836115f207cc5ec825f1f610d86022826380da10820dec06521f905562d78c268203040435586a502aa098c6134155800a040460f82fd005a06f461185df137206f40aa42b984be0fc20e0c54b1f6106f601680050202149460f83db165604161ce8bf4820304141eb81bd0a4a0414080810f000a0bf401681c105721aa435286310c7219ec34882ab18ae109c0a041c1821e122c3528499087e31542158370837b0414080810f000a0bf4016848b0d4a12640de852f087e070429d83d718aa10ac4e285a121d906f608283d7020a00140168361073a06f21b0c00517f907061eb8c4c837b0f5c1ee8b30820b001435586a5020a098c62841058202043c00282fd005a1aac3548193057206f429781c1084e26d44238104837b040408782b9000a0bf401683d906e610ac4da83bf03960d82080c02d091612640808fb9086e06f21b9c02d18e2030c59f41bd837a040400281cb18a200b47dc8c550d4a10941b8c9c50b42270a0e5c6ab0d4a098a0dec10107ae0f640e581bc86c3149401683611671072e027802d0a4a072c0618361873a30120e5c02d167201e459341bd87b20f5c0168fb905fa05544da837106e605840de8b3f166a2b84344805f0726302a0dec02d1f72030c62e8c71160e1a247974155800a0efa080c00505fa00b418b86a5064a064c15c81010a5e149472c8b85077e116a080c6ab0d52124c24c810108a22e1c2228685109626dc4e38105a2be141a080c105088e04045b085491f162da2082c2b90d561aa42498499020a114c7c58b69037a1ac45bd878f0f9605520dec6ab0d52153428387b7108e1a442128b84820b212c4db85070a9a0efa080c6a90d4e110c2238b611f162da40359011217e1e3c16687cb0cf205542a68b7a800b0bf40168005037a14ec0e58fb9038219ec0828fe30e321f147f7826f16c204045c38f8b20262da2080c53b020104160e5852f0d5200b47dc81bd0a76001417e86ab092612640c98b71020a114c5cc8069088e09bc3ab884b0f1a2f6428382cb0aaa436416b8c2e820b072c297802d1f72064c17e8105000a2dc40af83c315f2017c87c87131fde138c81f8c2e839706f429d8005020a0bf401686a909161a943538499032610dc6be836100e630b42b687c50f923fbc3b9826f1732072c2148b7102ba0f0c57c845b207e3e641558c2f0886138c17d84ed210d072e6168499091610dc17e802d062e0c944da83c302ba072c5b84361837a001449b853b05fa0d84212842716162e14346815d1fc6281c5d44361837a001417e853b0d1a3e5c5f941bd800a041417e802d0926122c24c8c23037a10dc6318425136a0f0c1b0815d08a62e8422389c086c3318c18b832516f6072e16282b3133906f60828c23000a0bf40168fb903820ae45bd8427136a0d841e14005820a0bf40168005037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb722a1c4af17c914be2068515869e26b2289c4af02f907e60f681eb03f23a0a282c1fb03ee32d2280d05d03d21db227dc0b31a4d13ce0028bb9084a2f32226c3290899133e08c8d0a889b00141294431867e4592215c337145510262b08d3a87fb202c3cc8b9e87d3100c1fe43df96521eca1cec3411ef90dae1ae828886d33cdc63e436786aa31021a4cc6b0b421fec3cb83e484ff188419f82c484730a741ab8ccc83ff130c54041bf83560b1a0bec405099904a63138c5e8047005444d88a3004622c420184a7111612141b5846b08ba22a44498a8108a604a4419812d069221aa01cc20d037d005600a840f097600e426e84a5003900e600a840f06ce0f040ff84fb09e605f4375803882fb005420783e909760da41f884fb0a0208e42eb827f01ce16ec0638367078207fc27980390d26057c22682ed004620dc46f88d102fa21ea131c4a5097a1b9c26e423983fe13ec27983670dd21604508858283ff0d9c00a818d881e0efa00ac015110902be25c8452803b008c4584015831a0e6c05780150a0a0d9c1c88239003a3a4200ac01507222e5a0c6c391002a02bc1b38c19183607fc057801504720e4427d84f306ce141476482630b0a160489f820d040e1a4c76783df1cca3b4415882d508561024431839d10e902be0c68015015e0ea41ca8239072213ec1b3836b02be058474d913f087a30f4267418d874e0ea41ca801504720e441b3801d238e30ec0ff8eec803b13ec27990f4802b08e41c8801d002a026c21881e704720d9c05785131da60ea40af81611dfa37c46d3820d040e109c8bd91f3031a0abc1d982d308de1e82289c1e706ce0e541d08edf02be05841038de91b4247348f9443188c6119c22180af099e235c218802311b106361b388c1031a2322282c3670a0a3b2c1d78ec88a0b0e841cd8ed489c712e426e41ff83fe104226ac68f01890f7e1b3904d000508e61b383df09a208e41c8850109f613cc1d183ab0b02161433d8771006e44fc7688ecf09c6113426784310b5e135476644e38bda079c1d583a306ce118c234867f1cca080471480310a3644e415891ae89a30e8c1da83ab1d9512ae1ca83a119b110c630f84d087bf0d9c21884fb07220f7c1ca83a90956338a26ac50109f613cc28288d30b422362218c3df0472140427d84f30a0a10c4221839508c6133c46984d10b5e23642d08ce489a30d9c1b585f488630f7c11c850109e60d9c1b5839509a2133c21b84a70b5e10c467244d189e613ec1c883df072a0ea4671858119ce0d9c1b584d1086e121401b845089a30f7c212888a899f4324464845f118112ae89f8770889b0dac7c04431919a168446843df86ce331c1c884f309f60d9c66a83a119b216141028819197232a41b3839109e613ec66a83a119b216140f385810cf61dc401b913f19ba336c1ef423986ce3ea411c844d072a0e8c57b843088e30ea4671444d84720d9c7d4844d15f610c2226c23906ce3ea48dc843186d20dac218443f8b42018a1a4c4b106921d12094c36b02510fa625d8e4283ff0da41b584cf09aa1282057c26306ce07fc1f480af09b60e5462441ff84c60d9c0ff84db072a312a1f4c36906ce0dac1f48bd70863135c26884a084c70da41b3836b04c60fec5eb84d909a607fc05784a08857219443b839d9f863eca11cc23906ce0e721efc2d50eb10e761ce8cd50736335a1cec3a723d508e61d5823886e30dc44bb4393853a0cf48ae42fd88562d7a141c34d0e21008e1c982830046207462d88c280470bf41ce839300461ecc39487f7178a0f748ed40238046133425584b1095a0dac1ef8a81101e316c41a43df919a316c41043938046098c1ce8393104e2d7c05983de885702cc72644218afe0fae04c83c287bf1cfc39487970f66133423e83e087270cec0998c6b0b4211f41ef42638726136c26b826287270d9c76e8c1f183a0fa201cc0990b05008e1c986ad0a0213cc00a80230b5e02f41b9839d097600e21cec50109f613cc282882318b6234a01cc36707f600e41f583db1dca309c1ce43eb86ce34c4595839c87d3134c1cec4d910350e4e2018405104d0dd68db8bc486e70f641eb8b0086e33d8c8ed42fd86ce0dac25182fd1cb610e217ec36706d647ea141c425084e2f2a131c367186230cc268881a84730d9c1d883a31d9107962f881e505ca19d433c868f0c75072e27687348377027c0758c02831b105c3598ff8823718b48b44105887244f421d40878d120faa025c52706fa10c421686b521d2133c208402d8b1e08e42d74007807e0dd2002c0050396041402580051cfa0bf40038c4d0a9a153c0164007820a012c0028e7d05fa001c62985530aa200b661b8bdf11ca315a003c04b020a2ff40258105005a06ec7dc8b77031a001405f82ab05fa2bac2a38b3118a200d448787c70f961cbc177811b0166001c07e8087173a057c57f41bb8096041417e80051cfa00b405f818d062e0c9416285590a6a30dc68b8b9d02ba0f147d1418d809604140028e7d0d0a1a3462b854d189904160028fa3000a0edc082867b031a19dc0aa41058376098c0c6802d000a02fc0828fb9009639f4298805305fa0a0c7d742b98cb61142141c2ab062e1a9435383250846189c14189c913a241644e7428383f607c45728afd15e205042aa8b0e8377098c0168005017e014c17e8493063e) (ReplayFast.packedGroup 6 0x31c206cc0b913b501f603e85a90b42277203ec9df0b4a296a039c2190086015c002831709161a94192849900fa2bb40398589003a1a5458782c316160ac406c854f059e16145838523086e2be4212815514a50366587800515da0c7c1928af105d2030e0f4899880e700143548317063e1a94192820501862c2c2b7913f058215348a182e91f5201ca061c01515e2001457686ab0d520c5c18f83250bfe1a2c15882c301862c3c349854d148e219c28385231f51030e00a863d05aa0ba442d838f145901f610c80570086030c10281e701b201f400283a3177901f60028bb1093a124c245849921fe01f40de8bce81b3086402b8043018608140f380d9035200c40e08c4517ba44e43a88c0e838300c402f8c070e2a1c4c7cd8fef227242645f58c83037b1a4c33f41a98432010c35286a70d2a1bba06cc0d90085030e2c4801d0d2a030c0d483b10932124c2288005064a0c5c16181f5133626dc1588c83088a31120d4c005064a0c5c16185890cf61274249848b0d4a12645e68bcf0762114487f805f088a1c0c52086091585030e00286a50d4e030c1cf80028187007401881bd0a4633d42c280d903ea030a06cc6a50d4e0e7c1d240c3864a0c7c2a782e90932124c22886a7137e030c4db89a30c8e07045f781a901b106f60fa85890d2a1a94353839f18aa3d9460f40578432015c35286a9008609e42b7848b0932161c0de8523086e30341198af517ea10941d58a3e837b1aa4355858d037a13f42c241bd802a1aa4355858d0d261a9413c856f0926126428384510a9e08cc0de9161133d163600a8c6f071d161e35287d1008509e600a80050d561aa418b832505863d4c34a82790a0e153c108858884f313f42c34233800a2ed41588c0c80af086402180050d520c5c18f86a5064a057c0b082c1046601047a882e700ae09e42b8856f8d2a1eba13cc499092611540028325062e0b0418f832505ce2e5460882d7089228a2119c005064a0c5c16086ab0652122c352849904a215bc11983f7087209e4290857113b2276c1b78c2d08522dc22b8c0050ae109e635286ab0ade09e22b8c571179a0acc5b242798d4a1aa40028325062e0b0424c848b087218e413c84f30ae227644ef89dd06de1684613457185623fd213cc0150d561aa424986a5093221544fc89fb0a0e16842a6845304f227da2b7c51f0b6108ce0028bb5164e08cc602456b85ae2fba1c7c575177d0d860028bcf055e2e1a02bc69300ad0866600804304320e3c02182190ad62f8c0028bc7160607d410b867718ca1a9c352839f0d56127424986a71f6215441b0456b800a2f1c581803103ea1a9461d805f071e022c38a87131ef63e6c7f7913918c615ac611851d2162069c21182ab0b721a3c84c8c648ad700540ca8005178e1aac35483170d4a0c948a1852d05822dec28386330c720abc2aa867b08460504632438f8d4a1a9c1cf838e843300145e38043062e0c9422d8c4d02c2057c1608b7b055e2e842498499043230ec22984471481116e35286a7073f136c379438b80be0e8c1c54397800a14442868bcc871f0e5c6268b03073e30ea110c48b093215c20d4c25d0d4e15aa0aac5ed0a3619f430687e50e16293c2d181a880870e3c634822102aa010c589800517a2247c625438f844205540028bd100862c4c18b8325071e116c64282c30d2e0ac452383a31895116e00a838f190e010c589800517a207d401886ab0d52148422d85070a9e312c8898bf088b70e3c6438043162608840aa800517a206545f882d50fe221b415783ab1712450c619438f802a08840028bd10d561aa418b83250a9a015c2778691006e141c64282c30562217a0aac67b02aa015c3428c868443312c00a8221032a1aac354845b18d2153c283838f040a305a22dc221000a2f440218b130d52124c18f86a7064a126422d82eb123e19ec7e7445b800a2f440218b1304420b94792891e84430b340028bd100862c4c0fa8bf11896412c110875c871f00145e88043162607d418b83250a42148c7a98c8510fa0ac44cd422185de301a021c043182d015e35486a723bd010e1108043041e31a41d08c4a808715bc5f8845b0086015c0378c4b175a15243bf875d0f1e111c1c7404388b600145e88317064a2b7c021809a8adf116c0028bd1062e0c94847820312c6010e5a2804317120b0415780b311dd116e22d80050ade2f42110c45b000a2f44110856f83ce47a40f48bf1211e01c41678f470b1908860028bd1062e0c941108bf10406258c0218b89058244da110c1c30d0631a410786770442321a29cc4ed0cdd116e00285b708b647a4634856f190e14e42fa456f802a316435586a90d062fc40ca908f0aaa141c5a2856f0a520f646194683800a2f44288853d0d1a15b43e387c51f363d147f28137171205745d645f5800a2f44288868d0ada1f1c7cd8fe502c22e2222dc0150b6e00145e886ab0d520c5c24586a5064a126410785f517e207a44208677190e153428385211ea6148c642843708b519fe2a687b68cef0c7c192863d05d23fb22fad08f059e15ba2dbcc590b6e0e9c61945b798b20fdc1d78c688b1b30cc63c83dd168915be63c8c5907b62d120eec01504ae094c0508f8480470c8418982c0803b16242a689150b09005600e86a5002a06240b2802303b9155e37a87ac8a8f12f436e42dd8532)) (q (ReplayFast.packedGroup 6 0x28d213cc0150c1d09d600a8dbe84e700547c4426f802a3dc2084c015021108ce00a8eb4844300543ea4219802a29c20e8c0150cd1039600a80e48383005482d41bd802a40720d4c0151eed069e00a8662834700544fa416b802a30e20aac0150ca5036600a8f8280ef00548cd4075802a448a039c0151fa9015e00a86c4809700542834029802a00a2021c05b01fa3e1c0b54039808a00e200fc04706fd001e02b868d01b2001c0aa807300ae1564021801f00961a640f3807504ea47dc03881a680eb079c24e849307f20fbc03a91e504e63d1c8fb404b802a079c0ca8559000a1aac194849d0d520cac18b84930d4a0c942969143200e141c16085350c72108c0d1807707f20fbc02582df04b20a3c8fb81a7808e026a0d2c00503ee2ef20d1c005093a124c245849903ee43fc68b8b8c803f001c00286a9062e1a94192801f0a5a450c1608632803f00540038155000a0c9418b82c3148e15c40288073032a007c0d180771e81068e0aa8005064a0c5c1618a4701b20c7c0d182eb05e629d20d1c4930d4e01cc35484991f9d007e00a800702aa001419283170586291c2b88051021e1a9456386a7159201cc0ca8493063e126400f815b0cd2260c0d18085175e1cec4bb41a3863e055424986a715920c9424c845505d62b048c28a7482d700c485040d9802a001c0aa8073032a015c2ac80050d56127435484930916126434680d921fe14ec080816b0556068c2aa85070f7214242b890430f8a3fbc1378f99171a057457641a3893212740028493091643fc08086a90d4a114456086990a5a18e4211827d08ed05ae03980d9093212740028493091643fc08080570d1a001c0aa8559062e0c940b5863d08a22b04520910b0d3105ae00a807301b2126424e80050926122c87f810100ae1a340aa81950d561aa45e785550a0e14241c34101800a110c2228447179e05ac5c640d9802a015c039868d000e05540ca80050d561aa418b84930d4e0c9424c851101b214b48a18507058214d42aa856d08a21f1c7cd81011336292c52081a703ae00ec5128647170d040600a80570a2201cc34681550d521aac0ca800701b214b428391430aaa0d840808445070d04061578b7481b3005402b851100e61a340038155032a070c2ac80050d561aa418b84930d4e0c9424c82c3020214a428385350aaa15b422886990f8a2b044dd8ac9148e3fbc25981d701b209bc53a844506960b72080c005064a0c5c16180570a2201cc34681550ab2040461f8c710a76410c15887c70f8a291c7cd8fef0d32069c1378001174a0e34221816a8203015c288868d02aa040406c85710a76410c3e287cb1fde0bbc13782b1180e2ea40ae8b0a8203001419283170586015c28880730d1a055408081a313b23e6c22687c704ea410c4878c42820305543528a490b462912003c15500e6015c02181a50a221a340038c1b03ee14ec82187c70f8a1f2c7cd8fef05de3f941378c0716e22e640ae8af8800f144435484930d4e126434681f701aa04040d48937188a06f401f85110d521a947bd8f9b000e0c9c0d38423055618e42938c3f0b4a16a456241a98a221aa424986a509322bf45858bfb20860aac3e38f7b1f36001c19384230c7216e4293868f160e114458785a9088a2b0a080c1f7035204020dec7c713aa311c3478fce82033ffc08041a983ee3ffc06a868d0a222fec82182ab0f8e3dec003842302c206a48478b6e83531aa43528b85163218e41ee852716fd0696002849d0926122c24c8bb921fe116c00181a915da06945da41a983f624da0d2c005211e0f6458e415580ae3c5c02b80730d1a00141da83a1075e2ef457e8c3703ee471461f8155188614dc2b487c71f360694596908f17f1055613a8bf880e7015c0398155076a0e8457e415580ae15640028073042e269c03ec00503ee07c45d8407380ae010c039815f00f9030e34785b9207610e203ec07d03ee030c5c8868d02aa05845b441558d4a1a9c7f282af0ea61dcc37782fb0d1e15aa061c07d03ee030c0aa816116c1055634686a50d4e3f9415787530ee61bbc17d868f05aa2eaa061c68d0a22019c0e880c3008e450c11040c38d4a1a9c1cf8f4a80fb001418b832517621a340f8807d0582450c0ae8bb9171a143c1d48b2480fb00145d8807d02be2e3203ec53d03e2001435486a505a6019c40b8bb9228614b45b286331aa61a3c2248bce80e7015c002849d0926122c24c839700e62ec434681f1018615c40ae8b8d00ce01f40e840c3800a2ec40f8868d01862e341699050818700145e68325062e0b0c24e8493091612640ae843b16ca10a451f807d874243fa039c15f063e0c94173805703ee0e5c2ac80430d52124c24586a50d4e126422986ef0cf61a6433c84ed00e6030c78b40739c5a15b43e28f451fde01f40398137173501f65ee807384de404c5c840578086086402b8073041e162434a807d02c215c206cc2b1188901f610c8057008601cc10785890d2a122c24c807d0a46030e023910921b901f619282190086015c039820f0b121a4c34a807d000a0c5c161848b093210dc5188325063e0ba40028317058613cc06c842517d6030c64140d9864a0c7c1748bd9018630ba03ec005064a0c5c161820f06520c7c24586a50932153c84791d5059e161412c82eb0a46057421b857100fa309c59c80d9084a) (ReplayFast.packedGroup 6 0x212473242d78a9a153c73a8dcd05da0b5c33446838d2a15342a78e571d4607a416a8e190cd200e421782ed053a0cf40ae82c48cff07bc72b43fd87fa150a33ec6e90a8d19de2ba8573134d19a62b98a608cc7111485c90988cc310348ca46538a9a1a4c2c041978a4e1644025401b8036065a1c7c01b071d113600d844c89e7006c2794569803615a202bc01b00ad077e00d81de8927006c2494037803600da0eec01b03b9005600d80148bef006c2fb428f80360a3a13ec01b04f909e600d827884eb006c13a4273803609ca126c01b049909be00d826e8213006c0844233803608ca110c01b0441086600d821883a3006c0e840e5803603920e0c01b038106f600d81bc834f006c0d341a38036068a0b5c01b02d5055600d815481b3006c06c4077803601da03ac01b00e9192e00d87b880e7006c039404b8036012a014c01b00510fb600d858f0aa20fb42fb4503885200ec28141f9867e18da0f9c1e91d0507b60fc81ed1c2a07cc72546338996183e7fe81888037006c44f881318b622b21bac37509990ce620683388c1b103c1fa401b8036204a305c359004917d65dd804f0879178e375912e859f06d416745b781fa018437c409f80c2027c37f45b18d6a125228dc51b0062301c15881f52299140e07e826a89fb13bc6ab42db80660b6a274c033075613a218fc6a9063d13d60b291ba83cb15540f244ab874612aa271c0c7191d035e00280d6827b001409e445b8946138a1d2c4a3091506660cc83a4873f129c2d8432589463c6208dc33f02350bc62908aa885931ba419240398a4a00e2152c005176909ce2aa8f8c82d70d4c0b5424d86a609ca113c123049907ae7d382c88027004c88d41b78a3e06da0cbc4c109e61b7a0cac2a50bf9064e20b8c3c81771b940ac40598546051481c40378dce116a012c6a500b1008684b91ee8037006c3528021068200948ec8f5c804b00940108341032e064c178835903d6101430582590b3222cc42b889f095e3082012c02106820e7c17840218026008405d82f1044e0e7c059833f06ba07ac0128195032e00dc20280f7018e32b414842f180360622113c1eb10a222cc44f918f095e1ca43d98b9e83d7006c44b40378e4a1ca401b918f109d00de5798724804b00dc012816103d6089c0598195032634540f48d1e844f064c41c883b016a34541578d0883d706640c99078804b00dc05981eb107d006e17880b30c1634b444f82f10c16129400d8f7d068221440588b8a803700941a0801a804b140c27a85b280370094178860b0b32140c27a85b3051a02cc42b8227073e20bc00d85b6804b0094452889f05e2182c27e84f50b0620fc2b080b31a7516de0688d0685e3061c26d86e7004a2294459882f06a216dc1788b931ec2202c063874b21de04b42f1850f0c1d178e0ca819920710bc60ca81990c7a19143218869111e054c1a982f0844f02cc113889e804b1f9c01245b790ae204c44f882f238622ca2d1c0d10e7915be32b893c88831ba4144439f82ca1a9c1ae8f5c806f065427e84f5006e064c10940378daa00dc3498c6f032a057c176839710d100de36a857f18de079c0b0815f032a00dc3488de51cc63b1c6cd8449088100de0c982c70d2e064c01b885f1b6a389a1cbc39f072d123672e82c283d706540c98d1f191207ac68a42e983de380a113c22711650ab66c684251b0d00964098025115a316c44f40bd8dd20daa012c187105e2174375848d004a12f419282890dc216ec307826307f61bac3a387490e521c342f18157033616642db4025891a21743528013004a064c0108813055a453c1a0861f017a3d7409580b3162e0abc58d42ad902606540cb82e9116612dc1a8885110d20ccc058856f0e763cdc79990ef20ee170c16b80c7055a215a2b7c0130bc605b408785a285d3004c40986eb032a066417382e902b6057c2d185f50026008405d819503260a5430687690ade211408c8d088c1b129427e84f5091616122fac6eb094a140c27a81950326085c34885b30d7d123642e802500261bac187815902561bac1878159091a17d4306860f9c1621a2306c353111e204c6a588568beb1d1c39485e2891b1bac252830f1efa056425c84dd0bc61cec79b848c8bc732f4443448d832a17241a284f500261cfc386848d10d222cc44384b7023205e4169840f1f5e361c1b788808b93054c3f5448d87f6166432b848d0d3616ec2dbc5590bc6227a2d8c61f1e7d168e37584a502ae187c21e869d087622f4805421b8982086a2c6c2af0f423f922c3c6f51ef915c618782e68adf02c441c456d8c5a414a11dc64b120a168448440f981f208ec266456b895633522b4c04b0a960efa29bc1291f46456a288cd6d088e3642287d04507e604b42dd8f548a0f14847bf44f38cce1984025449d89621eaa249c6570c221134246c4c10db9122e20790d288ef1b9c19f86c288b712f425286df00ae1b82226c5cf0b92012a1d2c54d0bf2012a1cfc2d705a639821cbcde305aa372a1c7c097012600a21c3c6c3090a123436f8f5d03450d868458f80811b0eac04641df8682077c35b8f7d0b56012a02bc5511efa163c02b43258cb22de218fc3250d4a0c5c00282c10c710bee25c8e3085d719d45b6866e85bf013460a8faf024314b43634015802a048216ec01515950b3e00a8fc6851f0054556427d802a))) (q (q (ReplayFast.packedGroup 6 0x19260b887048bcf05c437d45db816612322d1c6091fd1164e7968bc481eb41dc64f80f48aeb1cf483b45178dd218ea246c0d101ee1c8c3928f370f2a3bfc3d543df954a283c2978a9e85d73ac41754335866a04ca1bac341006d0866262821886cb0db421e43638dca1adc10cc6df0c9e086218ac33d03560a742464307959a077a156c3df173d05c62ba817108ca224415682b70aea05c4235888882e305c445342b7882e07fa0b8c5a3116a0ab42b781710a2e15d20b8c2ad04360adc2ba85db06ca0d8c18a872d060e0dd43d9872902e2164a1bac575099a2e7c2028824862b15d439d87b102e20c5215bc57506ca0d8c34f833b0bce0adc256872d0e761ec43fa83748bcf086c15645db895a22422c9ca2710551306291844c862b2e7c46d401b8982105c25386a50d7e3df4314830f062a006c2c986e0891f14b41be41718c3e129c37280bb02ae0c3c1978171021e10f421d8529091e1b7c370858f03450ab615681888b4715d41b28363095e46843d98b9f0a2620922adc4170ab515d615688988a8b16b43634535879a16ac3ec421b829a086a28ec0950616024401445198cae115a010c6d30da216ec31e80208a2f224422e888886bf0d747ed42fda1aa0702179c6e70c750ab615682f3116a0d7c1b18815030e02cc17e883107c222bc3cd86e70e5618ec42c88a10a1f034458842ad855a220c200881485e71a841568883030e20544188401096e0d7c1b2836301660bca17ec35f06c60bf227cc4b920e510be2248b92872f0df47d3852d0d7d0cb618e8315006d0b5e1ad8036855b0ab40c38830855b103c15682d704c622d216bc2ad094a122c196840f05ad0cb615686eb065a12dc350836506c61c044028829226a207a196c6a1096e0d7c1b2836301661cb43c983e1080e2282179c76107c10b5e25b835105ab143c063817b1ec21d2c31e880b1c9e103c01042ad855a22ba15ec6571f010ade4658c5b103d0ab640a8c5b114109de335845684e3031c287424f897a1ba426e424189863fe211ec51d07560b6a0fac29d1cb205546db41e9837a06120f1ccf703de3a0a0e6c0b30b461eaa0ddc51302d73de450241418bce1f4c8ba406f894a1b1a024c1e9202d00e61468b3a801300240b5806f0d2a19dc2b985750a9a153c2a580491d1607a40f78e5319fe1a8c01c40498cee1a54037816b001208f402485730a9a153c2a585350cf611140e68141058e38440fa82af1982078c5204141888a08f42b9854f0cf606ec17981410846109c7908e6a837715d42a785350cd2093c73580bf03762eea0e6c44500d607a416a86b111ca093c3c6879108461ea43af8649039a17147288f211dcd08f62a6854f1b1a36cc0f481ef05aa35fc64c8669007210bc0ddc24122b1002603780490cee15cc2a6854f0a6a19ec0dd800907ee08f46c781ef193508f611e8c9300be07d46b8915311c908f603584450bda0b541384009837605ac03780490d2a19dc2a6854f0cf610f413b80090a9a07a411e84251aea367c01c842f05aa09048ac8668847b07a4035854d047a00e44728d8084ef09dc004c2ad1b1e00246c3427784ee109403581ef11ca326a13bc1ef192908f616385730aea153c2a5842f008a08f412090cd22b20b143348319038a0a2c50d41bb885201bc15986950ae606ec21e8a8283773b04517416b80de012434a854d0a9e19ec0dd8e611cbe05ac6c241bb80de012434a86770a9a14d433d81bb1b323b0c21481ef1a2e33440af8de28377012434a854b0a6a19ec16a806b088a42643c687910f521d7c2a28649039a17b42e28ebe82d710a4159814080df012434a86770a9a153c29a867b00de05ac03581bb03de0b5433482ed02ba198c667427184e242620ddc16b00de19dc2a6854f03de06ec668416b80de15342a78e6100de012434a86770ae615342a784ed0cf605ac0ddc15d05da0e5c334416b82d632da004c519001105ae02f867f1cbe239421184251e423952037c0490d2a15cc2a6854f02c205ac03784f90a2d01be2a5854f0a9a15cc33b8695009205840b582d7000e15d427688f500de235415b82bd047a0a4c12e84f919862fb4690832d037609dc6ad44f982b6115c2228a8485af3a2474382d7197e017c4728423084a3c84734416b82c2012434a86770a6a19ec0f481ef0bb60b54334816b00d6198c658416b8aea13dc27684f900de0adc0b582928bb719dc0f781e90ae6058400385750a9a152c2768cb319fa214c03788d500c60adc14985db09ea3e7c679467f80be07d43818e1108461094702805121b9145e6618e130a363a2a16bccbf03ea383a037c04f0a2d01262a7867700de19fc344804902b60b5a344c68903de19da344c54f0cee01bc33f80490ae6001c2ba854d15f632ec67481e905aa32ac334804f0a2e408c3c382928cff19fc664404980de1a5433b85730a9a153c33d8689197639cc73a8d8903ea01247038fa31cc91a2633b806f0d1215d414986950a9a153c2a5867b03d207bc6738ce9192e32ac16a80490cd233547b5814506a6014c072828a8d1301bc0b1468386323d7a037c6950cee15cc2ba854d0a9e152c33d868300de0584359803907ee1a22359c2c70d4710bc11e833d058a0c645c0828b05251a260f48e391c6e35dc0248e2880df19ec2a7854d0aea1a547398e7505ae05740378d890092) (ReplayFast.packedGroup 6 0x946112860a83db144c54c4141912a2a3209dc51315190356023909480873edc2cf4025804a00ae26582b703110096265802b01aa00940c4814d0086013a012c4cb0056035409d8025082a12c40a084cd173e13aa0a0c7b30e52249c2358cbd122d04ee37b83410dea05940a6918d03fe0d7c22b8487083a107c06e86670cd619442cf838f21a21b1c279852104a104e648c8941122e22544a640d58056009449a402b899606242cd802506d605340ff829b090e077c204402589961464012802b0312010e0a984570cda30f420f841d21be0b341c8844302ea43841aa8b5b03a2037404b80d51f4a04e47e2829318ee010c31a85830a4a147c28482552186050409d8de48283369c6f886cd1da504e604b82cd0722079c0d6816300a20f0c2be86370272050409dc13b00d211620a0ce011946146c6e440d5812e0d542409061078100ae0128519099600ac2de8189009f30f420e8457072205d40278b67100219c452a854d0606037404b8042809f30f420e8497018a0d7c1ae84810606025c260402b8996062487080250b7a14642658405053630f424381df0056115c32b841f097e14ac2df402b82ea30f422b839108863e9452a8ae306060374015809700860bc41db8163009e30d42e081390eae3a3470a80d51cd904e67818e3b01aa3b4a021cc77005612fc2218141071201440f685c1008641d43c6879105961c6c09c808b01fa3272021cda71c76010c67545c19be237543f68ca28b7f40dc2eb802d0c7208a487882930d3a3abc24083bd061e058c3658256804b132c012815321be3efc22b4025897e132c2cd86f50dee0d042de8c3d08ae121c24b849b083a107c33386d90ca21b5c1fc90d10b3e009427986c7014e148432581408b37132c2de84570b36195c37945bd899641c22a2c3410c3a15122aec15304ed146652c84cb0312053486f84cb0312053428c90e107d224f431e855d0b7a2a3a2aec4690aba2a6a2dec4af1ed22d322cdc341097e14ac61e8457090e1a3c32d859f0d8d157625784cd0f623ccc1ef86d08a6b0f1427ac3c10a463eba260d1ef078213041e244eb835e11ac49f44e1869a2432075cd3919e603ac6b241419f4a114c208841f028111be2378a39156a182454b446f8c0e28ec3018a3084e309c47b0441591ce11ac4754409926624b44988911095e0cd2128c64b078507ee112828d04a1078e0fd81e287bf0d3c270430383820b6e20f8c3c853f15cc2bc804a8537196c22b41e986b207a212ec41d08a9051e0a88146844716b431b41d9854600920a3c147005106be201894682830e3c1e140cf8e762812065c02321220b1a039d12b00e502d61a0815880ff0a7c4ba82db12522a7c20380cb0b8e01fc4f480b50b4a033c5508bc910061cfc06387970e1a0f8c1e484bb0bca290c2dd8302819f2a7c49485c701960b6c14f897500fe27a42d280b5080e129437587e71466281439f87270f2e03ec1f2848b07562a1203fca9f06820b5c55284b706a2089420384a507be2a8403f8f7d0b323d9c2dd80b30aea031c0678353035e0a2c14389ab0f7e092420440cf954a299433987ef019e350a03fc34105ae2a9420383df15420d443508225046212ec12e888d094a02cc2ba80c7019a032420a8353035e26ac2b081410b76170414581db0b7a07642378a330666281439d873f1e661c9c3868b9301f6157431f807f0cc619a4324822305361dd2237c3530d4a1e1c14e8ffb02d2126c0148535002510561a082d7154a2a8453286730fde136c756828d05ee26aa1efc34105ae2a9425d84a50dd61f9c0ef81591efa28cc2e98a910b3202cc50285750e7e031c3cb83e507c60dbc1e483038c1a2a1216dc929153e101c2e380cb094a283c14f8975039a10ac25b85db13d22a942cc834122610a7e0c380ca85071adc0d1413f853a13d4387814b06aa3dd459140cb953a2a7c494840d0196466426687b30e521ec47998929232a27a41ef8aa50b8e06ec51381d514660c0408784910da216ec09f87ef20fe299209fc2250682188485b82c7058a0c6414f80e5050e09148fc9162819f092476340cb953e24a420680cb13d202c48c791950e7e11f43cb85a507c5032e3078929080a2a7c50780cb085627a2065ca0f153e24a414189290b8e1ac455080b301962e7c52b846f08d611f4542813f1466281439f87270f2e1c3407b80fb07c2157406782f905b504fe25381272146424c31685ad087a10ec1bc84190382113452a40cb925202cc44685c70f661ed439487950e4e1c3450281d5144e03dc07d813f0b361574519802f0606031c06780cb0e1e299420a8a91212616fc2cc836d07c91056089867f09d6180420a86410bdd1ac61ae84c906c5002e165800a860f1b9418346a38c9e04222dfc1270c5a10f22cfc5ad0b56012a141ca9f141e0a0c4ba455d8aba167c2f4459b8b7e166c2f246798aaa19e22e3c5c715451a7e1998172893b127479b87b1096205f233bc91302c517b60a58b530cb2461a289c5ed0a2507d619e8165053a052c1aa870f21a20a3c0fa41fb83f6331211cc14b047117b665087b28b8f2a7c62d89288a7f14fc2f685c68b2702cc2c945c78b8e1f3c33445b78cee1d3a0b8c1710b6d027e0b8809e8d1305c437e400b82e2002a33fc1710e1119de0b886f88cd305c43bb466382e21e9a275c17109d5)) (q (ReplayFast.packedGroup 6 0x5e46408976816f02dc08b816e85531174300427f8246058a133c33b04cb10143dd8a26847300b47de423582a602263368456805b00b44ff890d080a022450c8239046a00940fa807f14020f7c3594239942a1adc11ac089143212bc4868405232a274a044c90d046a02241c38a1718b6284a11aca150d6e02264e98a13121a10348ca8803095a031c1af8a0e805b00b44888089005a08d43008a370472119451c423986ba0d8c62d8a3a846b0224012802d146e28f48cc840d1276150a044c02d122200b404489d7146e10344019195018e12b41af8a32830b17ec1544129812a3dca044c02d147a09944eb402d82520614016807f046a08e40448465125d08e6016807f08ca08e2122c7ad024e0cf41224239846a049c016807f095a08e4358862d21262abc2cc840d016613343d9879506ca0f9211cc235011208e2122c245019508e655a8c5b155d02268518127067a13240448627218e42dc150902f038211341fc4235805a295c016807f095a0e1c22e8927152a2a642068f4d209d04a60c28235005a04a403f84ad08ca24bc4f78aaf1a560ce42cc9093156908d60c2802d14ae04a6148802d06ba08e43ee8129046a18843728b3708b20862094d15b02523e8c2108bba846b01fc11a824188ba249a11ac4ad08ba279c54a8339153100b60a68241004a15bc1af80c7038a00b4215846b13cd071649789ef155e070e2068802830b06140e1892f0d6e24cc496834f0d8a24020e1c1c3156e1adc559823513e5070e2978aaf08ca18040e1418587fa24cc559840d085627cc01281f5233229bc26683470f621ecc3da87670e521c9c2638f4d1572188485b8adb144e075407b8305021e031c13f81bf063226cc0c281c504ea099c1e788f687fb1b34012807f03ea12bc36583fd12591b2e1a7852f0d9629a2366c34f03862404362892c83870d3c257852f13da087c8c7919503861cec1fd8a691e662df4010807e8d9710143594265895e1b2a122c62d212609148a541c3869e0a7438783671646031c31e81c30da23d0c13246cb880a4652362c4af0b8a16948b846c188ca01fa35bc4650c011ace32391928ce3189c04491690d3a1a5c15088068903120410c438786ba0e1a32dcd95055e0acc70f918b1d7119661ab8659046f051411b402b8ce200ac32d4671874e0ebc1d88cd88cd333b41d08ce08ae33e9c33442a3862215c208fc2a3023e44322c3c33f22c6161a308c76b2081181e7e08fc285071b941414229845244a20cdc27d0176066c187906b2181047608e8123005117f620b8610860f158433842838d6e0d045668363060e0c641418fcb0c0e1b02141c4870b56167c35d82830bf90646294843c831f063c0c88774836b06d40144037867e00da33fd0010f5519de251843a834f069c37146718bc20f6c7ac466987120962331c3410b5a1484363465b9daa0eac67641d9844a0d4c0ec456b89a215aa328c6e92311192e32b867c8c93103c0104641845600a21c3c33d0d4e1b943108b1f0d6e16ac1c3463f8456183231cc32106260b1231acbc91201184625391a50035183e2d28ab08c1b0d4c804460b8e1a43aa304c12d22d5181e308804a8adb3ccc79b84bf1a9e43bc5c9849717451316202856c817302cc05c890a8447105c11141af880a06ba181c3030b110a0e372828286c713141b1458d8d1a1632300c02500fd00e611280388a0f1a4428343878dca0e1a2b4c58f0ad116360fb858c84d700ec135408783ee021a168c68b05a1124e37284928bdf031c6e38bae83db0fcc0f6855106c1179619f80770d85175e5e489f28927187424945c181fa027a2cbc0b912010f461e885968b7f3eb40b945bd82b6064a099c33b0265166e0238fae83db35640f641ff80e2057c0ff41ed897e0fcc7ee908b03d915b6201894a82a3054461e45158a2a160a167c0cd01921922055c0ab059e09622a5c55d236114ae28f8f288a2b153422b44eb878a0f042918ff28987167c33682ec832b10740ca40cb8356032a234c57d1f5d065633281948187030c21d443188ae1074812442181323d3a1a2c345084a109c0b08da8868b3b640b084291b390c0e32d84ef0b090ae62a591ee844f011c84141f383e607c40fb8e1483e707cc725422189da35420ffd02708ad07b68d185d683a324bc48e804f85ea2442015c3b50752335a012c02b004900b62358a94804b132c0c4802d044200940278a58805b14ac016413f867611a2016c13f005a04ee4868515125900b60128d5f044200b421884eb090e121415c402d89960624012813f1ac204ec0ff81d1005a0c0c52a41d1880a08840128d61029a07fc0f68293044e07440e0834514aa16ec2488ab315720cec71541ed8842026433b90f0827707b409d413f899604fa09dc13b151d07a6261814d03d114ae26590f688d31f8440241ed88d207b4802451b894e15b228cc3bf008e0f1228ac933051f100c28a42218b36132c01286f503120d7c8c686f7051e0882275c59f163d1206312845989de1a7220ac54d078907ae1be852d03d508860a68d6103a206d485b80230c56088435a8fd309e6360a181c0dd071e105209fc56f0311013e19e814d03fe013c24c829d16b604fc8808302882b05fc1478162881319ac176436b92e632f44b043559e420952178ca83197a28ba111c341090e107436182231ef9) (ReplayFast.packedGroup 6 0x2ac40be89308373099c49641b1866a24c2071c1b1035e01fc25680e3125d06ce154802083631b040d7c025004106a630080208337153c176419982aa1a6a0cbc6570d3506461889106831318542264185952a117454f418398fa29a2099cab902662aca0bfc403232505ae29b81ea828b1c742b84143880e0732095c16703b104a60b282508217042c0c240ab864202aa065c33d0195049620287ba823f0394341411d8ada1cea083c5a90c1d00f601e818b0b6e0eca07cc145023d038e202816a804300847de40dd894e10ea06cc73b1e6e3ccc21790ee818b04ac0b38bc2817702cc48140559d7a34b4059823a804300840628055035e0adc36040558182008406283e90996004c08e810707f60a44016835d0176038c06e80d901f216d402a865b080a08ea02ac379012e04a402a40f98dca187c13e8191043102ee060810705221c3c8728981191e1f740ad8f4f00aa09d48b98313017616d411d865a818b132c0098021023a041c14880f9024a050c37b86cf0189050e26486a702ca132c25382b700fe05fc1f3814305f905fe06081968287038c06e80d90822025c55f412581f204741af807f095a1194266901f0f6503e608e802101f2052c32c8b530e1e070404a812502c503e6010811d0996004c0838291043601fc25680c10306050c07c81988287132c0098021023a041c10d807f095a0a440a181830fba16d40608411031203e606380e301ba05fc07c80d9229106268728981043a056c7a7805504ea06e48b98321045e066c34781890345066e6c1826d0b9e113414f82790a6501561bc843d1bfa01520c1c4cd0f661ca431a41438dca066a083ce410baa18ec073917712aa030408381490286037c01481830dee06a45cb83f28353129c1bc8a550871060e1ae86a702ca1b940c1864f0caa0d0c21e837b035106668728c8e832f349c232890683130ddc21e4183830608cc6c141838466135208ec021023a0adc03f414d8b4227c208ec4ad002604740c1814d037610148ca89dc829b19840a641838026060c52e82ad13c1060e0be89fd098a46520bec40d02d705ac266411d895a05f449684ad173e0ab414788fd023a41f447f417d92960ab4485414d802606ec4eb411d8f623ccc5be8932821b376c2238e98821337d42238ef4804300840848927021a0d7c4f380c703862a52086c109021a249c03f89e7095a19842328ad2821b008408684ad0ade01fa086c10913ce0424493866115290426010814d06be031c235856f03890086010810900262a6c0dd8a308213249c010c10d095e047465e873b0e523ccc3d9845d099a0fec084807f080a24341a78020823b0534870802c821b004c086873f0e4e117408e817d00fe2d6c49989f3018e02c47ec417d8026043439487b3147a0ccc39d8a19126627cc537821f05320d1c3ba847f02f9053622e807e823b1174084410d997a246c8c789e08213438403f40e99572461453640138556004c11c40e1930e11744c440db853e1a62047c285071d01de14e814f023a008e0b4863e8027132c0c480230026039c03b85ed06b226040a4815b058e18e4047914701b607f4105828b0d461a6206dc2870502172c10081a30d31023e14a8cca80ef18541b240238026008c26580e721c9008e00980db067e008c074808f1302050c0a4815b01c204246c185d10b9601dc16282c7054206ca084c98102b60cfc72284ff02120434691836300ed04360a4814306b2059413a827304560baa084c33f09920d640868199058903864c0833f06b20a54210862b0c32042415f40db8672004a047c0db01c2047455f4023853a052c0a78981157e036c08e4013a0fa004c26580c100462554870917701be057c13a8d23036239bc04786150c4e085c2bf8f5a811f008c4aa80c101be09d4691917702be39bc87080e70996295c0f48379011d03a60a6827f03a5008e8bb80230c720a5456c4023802625540af819722ee438407384cb00463e8425486250c2a0c7c1378183079a012c0748573011d03a603f84ad0d3607940f180e907e5065e26586f281d30fec0cb402381822554870917701be057c13a8023058e17d452b4023a1c201fc256867312aa05248bb80e70026132c378835914ae0f7c074802305161f8c2a783f307f60b740cb40e9a1c2295c1ef80e714aa47e407442dd8a0a3c7c2228efc842f085c379845883d343841ef8a5683a735840f44197832e1332009c6a5067e004c14e814b029e33e481c822b03b604741624013802618840e98d2312aa09d4142c0c101bd074e0098621067e0d6407389550286052414a8420832f1ecc39487b11e660e1c8c7899080270cfc352835909961bd43d690e100260304073895501be09d469191010c561864190826f0516074c16e81970d76060a116cde508923b1a009c295067e0d6426580e712aa45dc56c81430292057c190822b045a008c21080291cb2004c5dd861904de0a141f9854f06350b0e14e860d000a0b0a238c56b09a212ac23843658c4a0d9408480c4898f37dc2238ef688b319e434d43658c4a18543478364836706cc08444219996108419091148843190466543fd8aee15f402543df8c5e186c137418382ca060a1c3c8f116fa23ea162c35902ca391c03b82c4857f0afc6c143658212360a1b1c1d31e790ce62658b62860b1fd43fe8f370e82)))) (q (q (q (ReplayFast.packedGroup 6 0x6ee0dd8a8a837b316c56a41bba2fe2a3a0dcc1d70b3e07720d9c187002506c686683f0835f3f240e4837e830b2df42e287d6806b0cec0c28034835b12ec0854035896e1a8401a41a983520ec41d7839b19c506a633483b507463bb20d3c357034d0666187910e831f12943314185896e287a0bfcf2122760dfa0bec3ff0b42052a02bc1cf06a643bc02b907682f746cc0ad839e82b31bac0ac417983be151427b865d033606620b8c4a508ed05b6313916e82cb357c32586570d361a5c290844c82ab3af41708eb6829f3e9c1aa40358b4200d202bc0c7025a461c173831100ae1a0a016c40f0059052e79c91da81f703ec795816c8293101c0e3413f869a03443088d4a800b00141604035867630a41b88b010fea00d479b818f02f217040bd413d8442474a09dc3bb008e4372095c68d025504ce214826a8037105c25286a509720cb400d85fd094216442798e30801300241c5412b80122fda094c00908e5044600484748203002423c40f5801211ea041c0091525010e0048a868073049c316843a805b12dc16a401783ee0402008c01100720c2c07240118206004414681cf035a0954704851f012a0852008c0390022092c14681cf0d720842008c28d020600e40e782250142005c008902105b207740d68e090a3e0852007c97d12620fec0078aa301ea2a340038ab1025204cc55c80e90256031c059802d007226c404180fb0e461cac0888042825741dc7b087470c7a1ca41a98931046e2f2450289f1004628ea094c97d096a24c40a18a1681eb00242078aaa801f0024555800f081e2a32007c00912fa04a409d822507222aac25c8931016604cc55c812b09ae03d454c84170ab61cec5138a0503aa0cbc51d810f001e29dc12c8b4321d103d649880b302520e4421180f51e421c741be8fc90a5a07ac68e8d411a1a0ad451d40f5926202cc1fd839106de11b409488ab1a62005c09e8de9027e01ec0b08adf05b203d46d081e7013a046408b81710ede0bfa09fc93119be020c4d8828d1d2d04f60af8770827725f455883fb142e00244988aab0166050c287847d0e4a1ca43ca81d507c2043c1b6836f1532128c8cf41338c7604ae00484db155504a64f88931016200b60048aab018216d401684db1a7d049628f8e0882230024555818712fa3cdc83b80c721de12ec79984b706a21a842ad86d30da22a8c2dd844b0eca120a085c4a50dd61372073c6a90d56012a071c61316bd036e25a8142803312f4207824f09120fc412784870af2036c2bf829305921ba425e8219057a0d7403f8019045a068c36d8f2681b71ba406d80e2804f129401340e386b61c8206dc6a3230502d6292820d0b0902ae8b687470fee0acc357408b87fe38aa042c61f1b62055a03cc6d707a213ca021c45f153100b655885a513e1009e37581de804b0e4404540138012009c495400980f20214265814f0d5a1bcc2898009002600b411280251f7a0d6402181a9067a053c48e8b7d08ca04fc4978671124d021603c8009002600b411280251f7a0d6402181a9010a02ac55880b514d902ae04280790012004c0168225004a3ef41ac804302ca06a42568405099a1ec43d98f330e522df40ea8a27021e0c0423284912326039c4aa8a6b0b7618f40a4862105161a6485b813d058d021603c8009002600b411280251f7a0d6402181a9125a24741a5864702fd01e603c86ad035212b40a7813280f30024009802d044a00947de8359008606a4256833d029e132c55c893315661a94094840d1ff62b6c26687b30f6a1ca439381d5021e021431090b7037e0b1c0de80fb00f6058c0a48ee1048601e405584890b0d02160048013029e0094265855715ad010e19e81f519f2052c1b380851a050086352812b0045002602180090a26038a004c0090086038c51d81a9095a036c0048405099a1ec4799802116fa288a071c0091221010e00480e2804306a4010802d008641f4004896080870d0401683531e6608940048b93226a044431e80431471038e0a78a3c81b700240d98a308013036c0dd800901b6038c0d484ad036206e2071c1bb1261036e19981a9095a002406d8267001206a425683330382036e0a78265129d00260718125001200b401081a9004a036c253861f02aa04a4085813a82ab06ec48e918511c5036e0d4845d14c606bc0c280b58696191c20691928013049407180210352118c1a0817d094e02d47e8861f0a8a16ac0aa8fb70d32036c2cf8009151105f60d4845d0376249a092c125035104ee8bb843a824b12b4092404383b6187c0218fd081c3461448e402d8276038401681bb02f906be01082410c0104960a7812482fb053c0108601095a038401681259266053c56d81250d3d03860be81c5029e263c0e181cd01c207140be81af1312053c4c781c3080a257c1a791930c8e25bc08d81bb12c90736289898c81c305f40d780e1038b053c0e181af13162e7c3d98729140a08e20e1c17d029e23b4474828f11c105f609d849d02fa06ec11c417d847212c40a7817d144107060a7891b066a252a09dc14f027506d653f88e281970a34065414f8382070c319801280ef089419e828b0aaa0fe424f82ea80470cf40118077053a41bc0a781b4838307040e2896103863ff401041c582ea3ef20e1c2390383008430081c1095a0cd40dc41c18042038c1418601095a) (ReplayFast.packedGroup 6 0x404034813e81c7111c0ae8db880f738640eb8e1d037e0fdc70b405f888e057c6dc403382c235ca004c1db001200cc0f3824300f6004c02f826b00ad017e01981e70012017c88c8e2280bf017c34580f4806700cc7118213049636e4223868b02021e747f78264806700cc70b8213049636e4009800900be01ec1528bb30a5a17c40718435076e153434885070c6e061c00187e90402098c19f8e03236a03fc13d80ef1a99084e009821304d7136c713424b84ce056c109c05f1ae600bc01287171f22084c71184290495084e004807b082a00cc70b80570a46017c100c5f10d221c4c7f782010426160a133c40f0025099602f815b1b72111c100425f83b202ba128c68d0a76040409fce0d042903d6080879d1fde0802019c033001338943428008806701ec1b683c3006619ec3488e23084a2dcc7b780f4806701ec1b683c30a9a004c019805f054a2ecc12881e70afa13a40128e230e261c5c2f88fef1f22012c10987ed042a04a470185410846388428386370b1e1654252833f027e427c81542138886111c33a8db905ca084a128c07b06da0f0c88c8e23084a2dcc3c08f9104971a2c07a4243888e36e47c582e8848315042a48e2104be380a11cc5a5046d008e1a98022846f02dc0d085e8809f013c230807e809f004c3738237094a12f402785470e420c3c7be852708a217cc226404f80261b9c7eb891d046e1294211867b0be208e409f862b009d08e62f8866700261af42cf82d7120224b4215890c846f004c37381711222118403f8fd705ea24720b3c16902ce0e3a119c3410b3e30920fec1fd034223e2117c04703990416023810506fd08b611681c9037e3b62116cecf017a3bca082c4a30209087e68884471a49087674981bf1d35086e0eb8e8e84333c140df8eea842f0e442b34129872204a2080c391020103d61c880f4842b0e441c6421187223fc2100c39120e9006e1d5801a83fb158c00d41f9875a006a0fac3a9003507ae200801a83d311b400d41e58816006a0f1c3b10035077e233801a83bb117c00d41db8746006a0ebc3a1003507261cd801a83830e6400d41bf872a006a0ddc3b5003506b61d7801a8353159400d41a18abe006a0cec0b31261053e38e814e8073129c01c40cf894e033a0cbc0850bc904ee291813a82e305c4009417d810a406a0b2c7e70025039e07385f682831c7c6a440bd874e006a045c1410026110418e86a70cae192c84b81bf02ca124c0ce86e90b7602f432881970ab2006400d808b02fa28ea045c333011625f450b81c91261067654a8a37112a2ac20b2c0130dd22bba0a0c0130dd2059209fcf7d03f21afa097c447088a378a089c40f1fba122a07dcdd908923a8a071c9130785033e30b8d54805700ac1e3801a8193006c2c4802a816f0ffc00d4085894a004a02bc3c50352006a021c471003500de1b7801b924a006c0e08a888037010c02b8a8f0dce00dc3d68a2f066624940c3801b144e25c4542873b096a3cdc3d581d6806f2a0c0218057151e1b9c09f8a8b010a28bc3408036810b015c54782f508c229847eb8a8480c31664582405780c20504546808500ae033c4b840858086015c0bd808480af010c02b818712e101860c3804280af2a0c4928043096e038c54284b900ae2a2c0308a8d0c06001c7718895161a1fd451789e51e6e3ccc5d785c31d76126c0ee8a0a80c3015c54589251512444450586c906a212dc541887f00c2463c1788cbd03aa02dc4f2810f022607ac0108a61037647c436880cd01920b3c40587550e960bdc87789a70342032c0d5864d1c5d01860ed873a80af038c5428925150621fc0218141151a1bac25287e7035a28bc1788a8907f60ccc08c873b0e7e3cdc3cb85c321de41dc505812d00c2032414d80b3004e27942d2819d01f60f944d3803300ae1a240978a608283249462d8a8881c72a0c0718a610886249402181e3025a077c40287470b86282c0f28a8b172618f48428a2f010a05020f2c8052269077e54180e314c22494394918f05e227940ef8a8b0c863a147b08a8d01a2008450541df8e520bc419e829d03be010a0f1ca8301c62984492804321de1d1c394918f05e211844f2829d15160cf40efc7e7171e2a32071c92502ea010c5268461145e2a2c3f380e3151907763c38a6083b73ccc25b83510d0a1b42067c0431516033c5308645230a2e4c03f880b0972105c3a590ef025a114a067ca8b0086033c49280d11ec218f4321807f02a613e2067ca0b03b6001c1a980cf145e008c4f240cf924a010c54580cf017712dc1a88f371e6643bc3689135025a02ea0edc04316521d1c877812d100a12dc1a88a8b226a1b4405dc63d09f201fa011cffb004502160c38a8912e212dc25286eb0fce24945178a85140a050c042873b1416293479b8a6121de015c09689a702f206744f2408586661bac09f84a5096a2a3c3508a8302ae455c04285990826076405d83fb151221fc4f28925228206745e4880302920f2c39d80cd030200c479b8689026243ba071c0e312e10766243900a83a70df47d381d2827f04fc0ebc63b141504fe0c384bd0d0225c449286e106ea0a242dd89e5027e01fa0e9c61d0bc507361c0894906fd07260688296838f32f47b185a2838b13c429c41c3838616844ca41c3932616a44e641c198b62a32090c37d1f4e04820dfc4a3201d)) (q (ReplayFast.packedGroup 6 0x75408780cb05ee26a2044c927140a28c2013c083124e0d0416b8a9b06a212dc79b8f3321de41dc04480c722ea2e4c2dd80b3004e1bac54b91350c8a2a445318649000d009e041892714620ccc513873f0f2e2a5420384bb068212947be86c30b3216b41f183c907ea103c0138a970c6e465c0d08fe70b02319a013c12d0106129401381790536298c09a8a90811305940108a9722aa298a036c7db04710156355832906560c5c12682c28087061c041400782a6004c0f1808900822e5c036819b000e010c02a80a1052606bc09f8161072616e407181c08143053c75b81f51d2d01565cb80c10b6a0a4402a404389ae2e5c25f839700860d043bc8f7d0b3e17c412e40438522084a003c15300260104036819b09ae2e5c0f180a1072e001c06080df014e0a5428e8042814f010400984d703c62e5c050839702a601b40cd8212800f0284009804100da001c26b8b9702a6022425f80230682088c7be84550cca167a050c153008201b40cd8b9703c6028406085b501be029c14a8d2d1d7a241c75b81a90385029e28e81af027d028600380230082004c0f18b9700da054c0cd85b9038209040b080e280db01045cb81530112078c2e4865f066206bc34b85210b0a081c102824a80833cec0204045816e09ea020c06d02a602240f180a1012a011c022804104ca029c05786ef018a0d0461282330b620652062c29500c902be0a9866b081239042a540a180da054c05080a782a6066a050c5eb005501b60a980a11f56197c7d2904500b601b2050c013015e07640f1815301420a7405385c90cbe47040c8812f02fe058413a86950c0d029e5ab801303b2054c0cd86ef00ae0cfc0b0812e8143004c05781d903c604e437580a101360dfc06440a182a6004c05781d902721bac0cd848703c6126424b84bf018a107c014841d02c609e405080a706fe09f41a0825904ae06e426142598682258c10482ed04b219b42cf427d81ca0a44032427982a6411209ccf3b02a6066c09c423b80663acc2c68d968273078c2dc837f047604e4116423b83c616e40f5846f0475099600984bf04ca137211dcf0b03ea3b62057c01302a602ba0f1c1530325066e2c480310335038e071868703ae06dc6d340e381c636ba0e0cf0303ae3c720ddcf03037e3ba209fc13f0376006c76f419b8362066c2c041bd83c6072405e8cd4836f10a47c741b18b1200c42c5412f853a04bc0bf82350972054c8de915920de396426d8d4505da1994025913f008a0f340d88209042504be25c81531ff100d61a8803481f737c42248f04811b09bc8f7406580ca02f40fa8ea680cb3a440d68e9280b71624018878a809304bc07d403f9f26085a018c57d0062148c28f803f1d7a083c0e0403f8062149429185210afa15ec0f3803f036e06f4004808d1d4a092c3a78065040e3d147f78e630092016c76341bd836e00c42be803f0a46358c12586b907ba34b20dbc0310a4600fc74b408d801227ac762403f806215f4107803e80b713b4278904b214a0a1a01fc523051100c600984db0532004c290851f04fa09e429285230afa15ec0f38003037a00c402d803f04fe44e43aa82ef04763b5c0468cee80b709f4107823b1d5100c62bd857d0a42147c29182790532004c0de827d053e00c410781b702723aaa018c57d0a42148c13c827f04621494001850903ce00fc7f5875505de0a7c2bd851f0532004c0de827d02720b1c57382050542335c0ad805b00610a86496800303ce023416885a119dd0a7e29085230026128c21e8437211609e4291857d20c60a04107852a837b09f4150829f037a07a4152cc5b153106f60de89390b422ad2150c2a1064a01fc0ef8aae85432a540f48aae853f10f40b0828085330a6413c85250a46147c290857b0dea1bbc35684db03ce000c76b82d11e1d0a6614c84db0af61bbc29182990a4a09e400185210af6079c356818f01820a7c48383dd0d163b6214fcd3705a234ba14cc57b0de90a3e06084fa84ff09fc76c428b9d2e06fc7524031806243ec89c42898512076c00d8ed2851333ac0df8cde850f01ac8e7405b80ba016c6e742818502335c0ed8ec88503006c0df8ce084ff006c678427d8dce44ba13cc2790afa09ee0f5892c84f315f405b41718c5a05c213ac4db0055055e375815684e72abc2d289ee84db0f042348056838333ec78081c11dc909ae78381d71ddd00fe001911d007e335a132c153090e1214229424b9d2e3a940e08cd28483015c26d80f581ea076c12042438be20a9a120cceb03763bf210ec67f231d086e0ed81bf198d084e10e81f5043508466f284471d49037629485af01ba166a100c4b91e6e17bc83b4109821211242228dea82bb0abc6d4406d80da015a09fccf703ea337a07accf703ae33aa071c4290d163e3a052c0a51285034e2fc866e80f71d7c3d2405f8e720402004c033194e002470c403380f600cc70c83bb1c3a14ec02f868d01e900ce0698e1900f6038c1df80330a8215247108e03040e1a2c711830d1c4d00ce70c813f0f1a3e4470b805f00f600cc213812881a7017c03d8e1901a603d609f80f50f1904fe02f821100f5034e03d80e3077e38642a48e03040e057c120904501a503d67c8810080bf017c70c40e380f60ef41dc8e1d1c32385c0958d7301c601ec1de8e1d0d1a0ee470b8e190a7604ac6b9815d1b72) (ReplayFast.packedGroup 6 0x10241dc806104820e2483782a70d8e1bba000c15f007a004c61e841d0936126422b863d032604ec16d804702c206cc22180d700e221848ee82e301363d1c01482cd0cd63cec1158061013a067c163800b0d1a14ec080879d1fde0854000806900be16340018dc51b86177c286803e80bf35a40438d6e8017110c0058dad1af61a2c158896704e2297a005c00b1b82392403480fd0d16017a005c2af001637e4021c68b08522942005c06901fa002a01dc0690085002e86c818b0076002a033c0670a9201ac0af8013032604ec0b0844300f608543c682cb1f220404345868d00fa0b4c86c82271b5901f60c9813b044e37e203dc01302c208ba033c01302c208bc009815f032604ec0b08443077201840338ded1bde1a3429e81f10a1601f40804067832604ec221806705a601ec6d180fd00be1a2c1138efa80f71a3409b807b020100fe2148687007e04a2021c0fd20d20852009c091015e057c16d8091187a121c22b803d02fe15341de806101c61a4c28a9119012a1574377806f0026023c021409581220ef40af8457187a121c0bf80e30d26125c20e902523dd02460af8457007a0c0c040c06501c2010604081ad0081020604081c9017a3b2a032c0b7037e07d477e403d8132024404a8065005203fc0b081cd007a028c109406582be0b6a01ec099000e07fc03280e101fe02540b081cd0122079c0af811104120b6c014809d016e06fc0fa8ded1b4639c471980fd00ce00f2088c0ff013202540b081cd042503fe03280e1013202540b081cd041e0a2a05bced303ae3b7a054c1e912e502363468d3a80cb058404c8095039a0964046806481470a3414240658152058404c8095039a01140b082590132001c0af80a31b3a379c05b89411246046416989171cce006c03240b783d2249a054c0a9125a058404c8095039a096404640a982c2026404a81cd04b202dc05440c382fe058c20b81a902c221c403c8b6b018502de04c8061016e168400f80a31dad02a60bf810b011a24c2051c08d013200dc493408d8132007c0f3806103d60234107820d00063a4401b80a90462095419382d9014609343a982531f220d0422181110cf61a2c2dc822c815302640f5808d041e0a3a046c099003e07ac04680a901fe080c74840ff813207ac0f384431cce14f40b0815f1b3a354c6f340a9813207d2046c099003e07ac046406584060192046c09901033b540df8eec8083075c0fa8ec88037020482a8081008201e4030801b011a153407f81b11e3605f4054408d803606cc03c806102fe115c228909702be076420e86ef02fa05448f78361011a0c34006826c8037020403c817f032a048c22b845102be107431882c702a61624790801a82a705fc228841d212e1302091c1950a9a06c42c180a9813202a41e0401b8416006a054c50717c1020603c812302c2056c27a824e808301e4020808102c2048c27a4081846a054c82a80f30b0501e62de81a9082e01840c882330a5a02041bc80a9032e064c2a68153028e01e407f40a9882e098a040c41704be098a030c061010202a40b68fa702a201140159033068a2a5a0a8c25f0062125c15c40a9810205b403081b302fe095c13a838302a2114c228851f04ca16cc0af854d010a0d041e0894501c60e2460a81fb047e02a213ac25704c5099628f81250b5e16448f74263987a057c02b425f82fe06c42284257883a125c040816d00c205fc8f7838304ba057c013809904ae02ba12ec3c507fa13aa0b6c5bd03210206030817f0a4e05b40b184170352054435a85b51a8e16bc874833d024e020419190e282db16c424a808501c501860d9817f021601844be808b02fe042c0308ab906a2018412e817f02161664016820102da2ac2100cf3322ea16ec100406180c209720b6c7930e76079405981d5140a0f940878a3b006e05b4152425d82fe042c0d9892d011624c447180351265096620b823284af147c28a424f8362115a126c0c101463cc2125c1c9017a3a3a0c7c18f035a075c778418f9df207247844013831e004a0abc157002508be11780128483097c0094105820a004a119d1270025088e8968012814b029400941138226004a100c201002502ee05d801282db05b4009421b8cee004a0ecc1d9002507360e68012840b250c00941d383a6004a0acc1590025078e8ab801282f705ec009402d805a004a00cc0190025042e085801283c30bcc00941c38a2e004a0dcc67d002501be0378012835f093c00941a988b6004a0d2c3a50025066e1648012832f0bec009419584c6004a0c8d16f002506368a7801280eb01d40094187870a004a0bfc4b9002505e625d801282c7128c009414f897a004a09fc6e7002504e63758012825f1ba400940e389ba004a070c4db0025032e26c80128193134c00940c581c224ca03ecf932395005e0d2801700f902be0c68012814f16844bc40a18916004a044c241002500c62c480310b01006e00d821b1d1d006e10d801b1991020e11089448087057c0f082a2804f14a42cd4021808625cc0418a95124e0d04252802115361b9c16b8f7d141a101c2cc85da804325cc0418927096e2a541a084a5097602247be80b30b3216ac2038143141a009c39d8793140a0f8c51883c902ca00840cb8a9714c6174c8c891f08113020c4938a9522222834013873b0dd62a5c044802114c6))) (q (q (ReplayFast.packedGroup 6 0x2641c788f301be005a023c179126224b44978c290ffa1d043fd870d00ce099c31a82290b421fd479b8079125206cc0da803d0ab2011c0a585e112220dcc2dd860504c2069a033c92d1262168411b4011813224c44968c290ffa1d043fa8f370366238c31a81b5096a00442708304803324cc00c82830125006649689310b42023c4938019038e244200cc9310676024c09781b311c6025418c90cf003206e40c486968033024c04a8319219e022c494819b123a04bc49681a31f960da43fa86af0bfe2f6c34e801900cd025609784812061023e0e1890d1262022c494812f0336023c48881a50a6d023e48e8347067624b40d988e3011e06d425a80aa812724b448085a500a6030404985b51a52070c1484093925a10ac0f0890c81230284048407b810a028403d80918026057c144408784ce021c03c800980020022001c099052a000a044c25f0111021e13381ec80fb099c260407b810a0482038c2671f4901a604282de80cb099c1f9405f84ce47ba02bc0850739015647183511265014e059859680a3004c0af8c8d03b634ca025c1ab067a0c647e181990582049c24a404981c234d2002c7430e9a02cc51381d5028628142df832f021e32bc50b8a3b053a00140114047867a053c1ab8315189e45a201ec267078900c602a8022805b18ec14880c10006322413381db1a49009e0198a26803b0d440164013802600f40324013808e00f400e801300fe01240188207007a011c00e801300fe01240d88691037600c410681e7004d012601e8219088a03ea023c03d003a004c03f8045098d00f600e803d02c20764082403d803a00f40f38f4700e23e8c1fb81f2807b0074000807f07f6011c8828fa3070214b40e0802712c60272013c02703ba077c2238e7709ca38ea00ec0f5003a0a24013844700fe064c2f58f22803b009c01e828900a2014c6d38e3b009601fc07d81b100920072025c027049e115c18180498d22079c2818f02807b44141444027804e37dc133803d1bf6075c6f8403d804e37dc01e83bd07ee37a40df8df0807b009c6fb82671946076c6f84027809637a4024804b1bd2017c1fd851900ae06941118027204200f202fc05f035a37ea02fc04b009237a2025c3d71bfe0f6468980c104923792024c3fb02f2038c0428523030e299c0268125007b344c1ed8dfe80670cec558401783ce0a4c001401581d601a468280ef191500361e0803c8013003429a400382be058404a809900120fec043804b077e000403f85110092000c49681b3012e024c0b3809b002e017c166858d002a00ca02fc09b012a0264000807f009600241fd8087077e057c0248017000624b40d980970126059c0488501002b02fc5dd8531030e0cf41fd838900f6005403e83cf01be3f7c1f6805e8137021c0af8001014601fa04ac009010e07240d68e9a809702544d78003808e00241fd80870136012c0b38bff000607940fe409b82c6032c7b681548097021c004815f000201fc02481610422032405185df0bba026c2238de11bbe1544294858f0096002c2cd409b82c23a7474f85290b1e154489080e7092e037204ac09b010e00241fd83be8013021c0b0809d012a099c00440a39d36111c6ee409d80120ee40af8001021a01fa004c08700123a9c0eb8e988013027404d8161008e04141bf8419085a0e047d1800102be058416384ed001201fc043851101c213f433a82cd04761a2c15a8a38813b000404e409b8426021e04d80a5010e028c1254087814a05840af8511009204342a681b100621a4405a81e70012021c6ec81bf07ee375a052c15f07760ef404b80a5021a01ec1ec821e814b3a3c2238dd681470fec1dd813b0a46000c03c858b013b01fc0af80488137000403f40959d223a9c0958d92812347542aa8048811f247409a88e280b319cc1a9903900b2007c08f4031877a15340188584810f111c07e81331d4101f6086821f01da050203dd021014901ae000802a80d303ac07680f11921007e33985510cde17e4173400b883217c410d4003808e007c06a91051f460e0429b816302ae188c0d780c300fe05840af843b205e106c0228003001628dc034903701ca0812034c26b031e176477684471be5019e28f813d0b0a06340e5405f82f20fba018c4ed09de00c202dc17901c5010e8df8b9312b900fe070806101c2032401f805f00b6010c01e8d671f4e00c411086b52151017e070803f0a3e032409c83830b5d010e01f851f0ca60384022804180fe057c084403f81c2010406a8088807b06f4140403b886230f2014c17f028e113c0b4825a80170ac40ae4001807a004c0af819300f60b6c1c783890002019c61e841d0936126409d845702c2110c005886123ba0b8c1668f3b0456067c16380291c6635dc71b868d036d00a60148da31df60abc02140298d1a16340fb8da505622682005ce711b12381c3468fe51f3a0402000c01302c208bc221816102be004c01e81930276019c0008029001630f420e82db08ae0ee41c780610482027401f8e791ba200ec26f84e70a8239fc812902b0cf63a0408082b308521e7a01dc0fd00d200ec50e87890f1a3e44080812905ee20f408b85e6807f1a3429d81010f3a1e8c7f787cb042a01a46e78dd30bbe142c10b40299ad6362c034825103ad002e000815f002630f420e84870326058400385c90546) (ReplayFast.packedGroup 6 0x654060800300c2007405c8ab3001227ca001c005001a0304133819500fe000c00a800f0846004c05c8175156627cc2eb80310b4a024c0c0873f004e1e5c386805507ca43ac11e40158026013403f86431c36031c0458015052a0a44339841501a60aea007c01308c22a6a006c0c10b6a014c02480a50146026a004c03119490016026800f001a05d400280171562284c044804f012a0d3439d8ab31e6e01d40bb85c7025a002403882770075005e1338019142e013c04884b5012e171c00d8a3a800b003c00b8013003200341338005003a2ae42ae8a6d00360bd451d4005802600640188037001a171c25a8005101a44d455c86a70baa00a4011810314760be44d84029802601341ad85d51c8200346578a6d0e920bd43938a3b013e01da00bc013001a003c1338175156200cc00b80890d4e1cec3a18f370ffe3d5c7888a37152a00f42e380230305003e0268013001a05d402281df03d2171c014800f152a005c03c8b970c75003e0268175001d00a602681750052003e00c8a99001e01e2014cab11426013c04e400d801a0d0403280370043004c02680e10d4a077c0f4807f0042105c12f802901190196026808500b600fc037803902a200f4247806a8073004c0ef807e801b004c1a08267032a00dc006807f096a020401080391566024450c8069011e0bd439f8a6f0f2e1c34039806f0c52185c1378065018e025a039c013156600c42cc85ad07ca43ac1b689b3019e15a4081406980262acc01884b50d4a01a451e8c7d212609143a485990c1626ca01cc013010a0284133819500fe020401084b5006e1a841a880bb0c86461470d91350e76031c027880510161a7c0b7874b021e31d4096803900ca174c2a9855105da280201cc04d068200e420984191b8e1c047a4859f00c601bc1e983d5085a3b6a01cc04d0072086c4ff90bb00e50206230801280d32acc5378a3d0122008c50c400d806e099c0ca801d00c200f400d800115362acc006806f147a00c40348913099d00f602680788013069431d82670012044a00dc04d0002006c01e404d8cf6004a014c41702c6065c61e8081009a00a2049c337013101660e78059230d009e02980270e4a1ca46bc80930bad00d601a80a2802706cc00940498b6a00d402440a593e22ac42d2804980620122051c10713d9027e06380268093012469f40418212115c03f401180020102002c005002102762c9801081372c1400840998292004204bc297002101de0bc8076812b09a40084015802a0042049c575002102460a18010811f2814008408b89c60042044cb5f002101d66a5801080cf289c008405798e6004202ac0cd0021013e0688010806f02cc0084031880e0042013c0f70021004e0088031155e25e40098ab30116066c0e1807f14d2284c25a8c7d043a1d1c4f687290506009a009c01112f21b241a884b7002e02140b28139146e02845028609002500d62d2814c806300440188035006e013c0598011080e015409f863b00ae28542cc848c80ab00440bc8ab70d4212dc8888a1500aa28e4502873b1e6e3ccc8778b930ada01fc225872d0792353a02ac22506821a940118a6b230a01fc00e851b028a01ec070815100d5013e01b80350062013c1338195156e007403f80d91a1d013e00881e513de02c419b82731a1e052439f87970e1a0f940fc85e8806f00c40428139006e0284060804780a6014201bc1e30272021405081d3012100d60bc8011006202144bd81650272042c1fd803503c6015c01080b306d6166439f879707ca028401b403582720214008895b016203040508050806300440188c5b12f900c60088019156a003c01a8ab900620004100801d0e76067450285bf147605ac0064031806a2ae403f80e9002206742038031018216d465289f0806300448888a17006228ec06c8a04806b004404581c300fe036c50b401998b6004200bc01115622acc4bc82690022316c5828b5f113a2acc4bc859d0b4e1cec3a184b706a23ccc3ff86d30da214fc8244011802224b400b8019125206cc4718035126204e449781df008e004400c8929002e2044364892d0366238c02a8035126204e44978e1b22062014404880b0e521c343a5846121de249c096813100722444816869f022a043c04f85c5060e03cc479404780220064494801701c224b40d988e3006a24c409c892f1c36031c8454019802e0384008892d0366238c01a8931027201e4493892f003a07a200bc0170032249c02384170002069404440479252005c4978019124e06940ef4019802e24bc00c8461125100660d988e300220064488811d19790066008892d0366238c01a893108460cfc03d4017802e249c008892d0366238c01a8931010a05944888cbd0e763cdc877812d0142004a00bc0110d9224b40d988e3006a24c40ac817b03c60c4418789290c6a031469e873a80230064499892f125a004402781e1124e24340b8891108560bd44808075123900464978931125a30a43fd870d00ce099c3fa8f370b42023c03c81b312522c040da80ad01f2004400b803c802324c4496892f18521fec386806704ce023c03c8929008e0044041408f925e24c44968c290ff61c340338267124e118403f8001007a157400d81d0808f24bc498892d18521fec386806704ce1fd479b85a100f206cc4948b01036a02b407c8047002f)) (q (ReplayFast.packedGroup 4 0x1e41a0806f003601342f8863704861484015400b809a000c009897f12f201fc2598031003225f40078461001a25cc339811b0016258404783330e761cfc799876300861b44184917912b6040c17c8952801f099c0ef8012801700f4009804d02c6016c36b86ef000a19cc8908737038a10cc067800b06a60de40ad801f20660164123400d80261a1400681950366003c0088015002e018c09290bd1d5a004c02685b50492012c3458d471e29005e0018979000616844be4015809a000c0418959087e255a008c1e71d5a3904149400f9e1a004a006c0131e1a000c009800f08c206cc4b9816300b60054008800d008100563428012801b01340098003000a11844b986ef02b615646d58cf31d5a00bc3458f150c5242b473d805d03de00943898f451dea412c5e0800d030a25fa007c1b3009a01fc0028f81212e107402f800f000209742e68086801f425c7c0841d08ae057c03e400d800606cc4bc4005800a00f401c40058026000c0d980a880070014001800d00a601140608051027e00fc5cb80351a6900360608047009a1bbc0068053001e0054402872902e60cbc5cb8064802b004c89a8b9300fe191400389e2801f004c19b80670e761cfc799870d226a2e4c11c807f0c8a001c534400d80262acc4f9806d0bad000e0028267001a) (q (ReplayFast.packedGroup 2 0x15642b081a106da0fac4a94001806e0004042813f032a0284010802c8003004c342800b0002099c0018979003225f40038969000a258419f851b01c201ea002c2f500250006001897900620134001800b00c2003400280010dde25f40538f12800b0184001803712f2256c060800880030134002800100c2) (ReplayFast.packedGroup 0 0xd98013000625e401b8031000225f419d80570692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30556 : (runProg 6 (evenMask 217) (s30556,get4 s30556 0) p30556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h32 h38 h44 h64 h72 h76 h80 h92 h96 h99 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R (R Z5521 u32 32) u96 96),Z1019,Z1019⟩,⟨(R u38 Z2043 38),(R Z6472 u24 24),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2949,(R Z7396 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z154,(R (R Z4514 u32 32) u96 96),Z154,Z154⟩,⟨Z1195,Z5701,Z1195,Z1195⟩,⟨(R u45 Z2306 45),(R Z6700 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u44 Z3060 44),Z7620,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4802 u32 32) u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z6006,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2516 113),(R Z6882 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3323,(R (R Z7790 u64 64) u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z756 80),Z5271,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1761 u102 102),Z6218,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2675 u120 120),Z7213,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4028 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1050 29),(R Z5583 u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2133,Z6546,Z2133,Z2133⟩,⟨Z2985,(R Z7508 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4539 u32 32) u96 96) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R (R Z5740 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2328 109),(R Z6770 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7657 u24 24) u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z495,(R Z4843 u72 72),Z495,Z495⟩,⟨(R u93 Z1493 93),Z6052,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),Z6969,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,Z7844,Z3385,Z3385⟩⟩,⟨⟨Z904,Z5349,Z904,Z904⟩,⟨(R u44 Z1826 44),Z6272,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u38 Z2748 38),(R Z7256 u64 64),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4274,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1132,Z5611,Z1132,Z1132⟩,⟨(R Z2188 u108 108),(R Z6586 u99 99),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3003,Z7542,Z3003,Z3003⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4656,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1354 u92 92),Z5776,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2420 109),Z6815,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3206,(R (R Z7684 u24 24) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z538,(R Z4886 u72 72),Z538,Z538⟩,⟨(R u93 Z1535 93),Z6096,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2587 49),(R Z7035 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3456⟩,⟨⟨Z934,Z5397,Z934,Z934⟩,⟨(R (R Z1866 u99 99) u108 108),Z6371,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2792,Z7314,Z2792,Z2792⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4444,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1165,(R (R Z5653 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u44 Z2245 44),Z6660,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3037,(R Z7576 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z343,(R Z4770 u72 72),Z343,Z343⟩,⟨Z1402,Z5956,Z1402,Z1402⟩,⟨(R u49 Z2492 49),(R Z6848 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3261,Z7760,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5236 u32 32) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6172,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2646,(R Z7112 u24 24),Z2646,Z2646⟩,Z3521⟩,⟨⟨Z985,Z5442,Z985,Z985⟩,⟨(R (R u38 Z1946 38) u46 46),Z6426,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7339 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1027,Z5531,Z1027,Z1027⟩,⟨Z2047,(R Z6480 u24 24),Z2047,Z2047⟩,⟨Z2965,Z7493,Z2965,Z2965⟩⟩,⟨⟨Z164,(R (R Z4527 u32 32) u96 96),Z164,Z164⟩,⟨Z1199,(R (R (R Z5713 u32 32) u96 96) u120 120),Z1199,Z1199⟩,⟨(R u109 Z2315 109),(R Z6719 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u28 Z3067 28),Z7628,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4811 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),Z6016,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2522,(R Z6905 u24 24),Z2522,Z2522⟩,⟨Z3327,Z7804,Z3327,Z3327⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z5299 u120 120),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R Z1787 u39 39),(R Z6232 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2679 u120 120),(R Z7218 u99 99),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4039 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),Z5592,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z2152 44),Z6554,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2989,(R Z7522 u99 99),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4544 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R (R Z5744 u32 32) u96 96),Z1304,Z1304⟩,⟨(R (R Z2381 u78 78) u102 102),Z6796,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7662 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z505,(R (R (R Z4853 u32 32) u72 72) u96 96),Z505,Z505⟩,⟨(R u93 Z1497 93),Z6062,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R Z6977 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3397⟩,⟨⟨Z908,(R (R Z5366 u32 32) u96 96),Z908,Z908⟩,⟨(R u44 Z1832 44),Z6284,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u38 Z2754 38),Z7269,(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4289,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1137,Z5615,Z1137,Z1137⟩,⟨(R u44 Z2199 44),(R (R Z6598 u64 64) u99 99),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3022,Z7554,Z3022,Z3022⟩⟩,⟨⟨Z302,Z4676,Z302,Z302⟩,⟨Z1358,Z5787,Z1358,Z1358⟩,⟨(R u109 Z2424 109),(R (R Z6820 u24 24) u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3211,(R Z7733 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4899 u72 72) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1565 29),Z6108,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2591 49),(R Z7056 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3464⟩,⟨⟨Z959,Z5409,Z959,Z959⟩,⟨Z1871,Z6382,Z1871,Z1871⟩,⟨(R u103 Z2827 103),(R Z7319 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4470 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1171 u24 24),(R (R (R Z5659 u32 32) u96 96) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2253 44),(R Z6672 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3043,Z7593,Z3043,Z3043⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4780 u72 72) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1408 u92 92),Z5968,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2498 49),(R Z6854 u99 99),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3296,(R Z7767 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5247 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6184,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2650,Z7174,Z2650,Z2650⟩,Z3540⟩,⟨⟨(R u28 Z991 28),(R (R Z5458 u32 32) u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u103 Z2013 103),Z6436,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7361 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4005 u32 32) u72 72) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u92 92),(R (R Z5537 u32 32) u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z6488 u24 24),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z2973,Z7498,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4531 u32 32) u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z5732 u32 32) u96 96),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2319 109),Z6746,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3080,(R Z7644 u24 24),Z3080,Z3080⟩⟩,⟨⟨(R u14 Z465 14),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1485 93),(R Z6026 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2526 49),(R Z6920 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3341,Z7810,Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5316 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,Z6244,Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R (R Z7229 u24 24) u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4211 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R Z5601 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2179,(R Z6566 u64 64),Z2179,Z2179⟩,⟨Z2993,(R Z7531 u99 99),Z2993,Z2993⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4548 u32 32) u96 96),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u28 Z1322 28),(R (R (R Z5748 u32 32) u96 96) u120 120),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2386 45),Z6803,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7674 u24 24),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z525,(R (R (R Z4857 u32 32) u72 72) u96 96),Z525,Z525⟩,⟨(R u29 Z1505 29),Z6072,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),(R Z7000 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3417⟩,⟨⟨Z923,(R (R Z5371 u32 32) u96 96),Z923,Z923⟩,⟨(R u44 Z1836 44),Z6352,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2782 u120 120),Z7285,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4326 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,Z5635,Z1142,Z1142⟩,⟨(R (R Z2236 u99 99) u108 108),Z6612,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3028,Z7561,Z3028,Z3028⟩⟩,⟨⟨Z308,Z4688,Z308,Z308⟩,⟨(R u28 Z1363 28),Z5842,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u80 Z2470 80),(R Z6827 u24 24),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3234 u64 64),(R Z7739 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z5196,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1569 29),(R Z6136 u99 99),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),(R Z7086 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3489⟩,⟨⟨Z968,Z5416,Z968,Z968⟩,⟨(R u109 Z1917 109),(R Z6400 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2831,Z7326,Z2831,Z2831⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4490,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1179,Z5665,Z1179,Z1179⟩,⟨(R u44 Z2263 44),Z6680,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3047,(R Z7599 u99 99),Z3047,Z3047⟩⟩,⟨⟨Z366,(R Z4787 u72 72),Z366,Z366⟩,⟨Z1412,Z5980,Z1412,Z1412⟩,⟨(R u113 Z2508 113),Z6860,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3313 u96 96),(R Z7772 u99 99),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R Z5258 u32 32) u96 96),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u38 Z1729 38),Z6196,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2654,Z7202,Z2654,Z2654⟩,Z3582⟩,⟨⟨(R u28 Z998 28),(R (R Z5462 u32 32) u96 96),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z6448 u64 64),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u113 Z2921 113),(R (R Z7369 u64 64) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u92 92),(R (R Z5541 u32 32) u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z2115 109),(R Z6534 u99 99),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,(R (R Z7503 u24 24) u99 99),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4535 u32 32) u96 96),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1255 29),(R (R Z5736 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2323 109),Z6761,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7652 u24 24) u99 99),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4836 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1489 93),Z6036,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),Z6951,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,Z7835,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5340,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,Z6256,Z1822,Z1822⟩,⟨Z2734,(R Z7236 u24 24),Z2734,Z2734⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4254,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1119 u24 24),(R (R Z5605 u32 32) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2184 u108 108),(R Z6578 u99 99),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2997,(R Z7537 u99 99),Z2997,Z2997⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4568,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1342,(R (R Z5752 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u109 Z2409 109),Z6808,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3198,(R Z7679 u24 24),Z3198,Z3198⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4864 u72 72) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1509 29),Z6084,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2577 49),Z7014,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3430⟩,⟨⟨Z930,(R Z5378 u120 120),Z930,Z930⟩,⟨Z1857,Z6364,Z1857,Z1857⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z7308 u24 24),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4379 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z5645,Z1146,Z1146⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6628 u64 64),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3032,(R Z7572 u24 24),Z3032,Z3032⟩⟩,⟨⟨(R Z326 u39 39),Z4704,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1375,Z5854,Z1375,Z1375⟩,⟨(R u80 Z2477 80),Z6842,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3244,Z7745,Z3244,Z3244⟩⟩,⟨⟨Z564,Z5206,Z564,Z564⟩,⟨(R u93 Z1593 93),Z6152,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,Z7093,Z2628,Z2628⟩,Z3498⟩,⟨⟨Z979,Z5433,Z979,Z979⟩,⟨(R u38 Z1937 38),Z6412,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2841,(R (R Z7334 u24 24) u99 99),Z2841,Z2841⟩,Z3830⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4504,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1184,Z5671,Z1184,Z1184⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6688 u64 64),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3051,Z7606,Z3051,Z3051⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4796 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u28 Z1428 28),Z5992,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u113 Z2512 113),Z6876,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,(R Z7783 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R Z5264 u32 32) u96 96) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1753,Z6210,Z1753,Z1753⟩,⟨Z2668,Z7207,Z2668,Z2668⟩,Z3613⟩,⟨⟨Z1005,(R Z5490 u120 120),Z1005,Z1005⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z6460 u24 24) u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u113 Z2934 113),Z7385,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1021,Z5526,Z1021,Z1021⟩,⟨(R u38 Z2044 38),(R Z6474 u24 24),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2958,(R Z7489 u24 24),Z2958,Z2958⟩⟩,⟨⟨Z160,(R (R Z4515 u32 32) u96 96),Z160,Z160⟩,⟨Z1196,(R (R Z5710 u32 32) u96 96),Z1196,Z1196⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6704,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R u28 Z3061 28),(R Z7622 u64 64),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4803 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),Z6008,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2517 113),(R Z6889 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,(R (R Z7795 u64 64) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z757 80),Z5274,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1762,Z6220,Z1762,Z1762⟩,⟨(R Z2676 u120 120),(R Z7214 u64 64),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4032 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1065,(R (R Z5587 u32 32) u96 96),Z1065,Z1065⟩,⟨Z2136,Z6548,Z2136,Z2136⟩,⟨Z2986,(R Z7509 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4540 u32 32) u96 96) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R (R Z5741 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2356 109),(R Z6778 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7658 u24 24) u99 99),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4846 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1494 93),(R Z6054 u24 24),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),(R Z6972 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3392,Z7846,Z3392,Z3392⟩⟩,⟨⟨Z905,Z5353,Z905,Z905⟩,⟨(R u44 Z1827 44),Z6274,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2749,(R Z7259 u99 99),Z2749,Z2749⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4276,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1133,Z5612,Z1133,Z1133⟩,⟨Z2189,(R Z6588 u99 99),Z2189,Z2189⟩,⟨Z3005,Z7543,Z3005,Z3005⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4660 u120 120),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1355 u92 92),Z5777,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2421 109),Z6816,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3207,(R Z7685 u24 24),Z3207,Z3207⟩⟩,⟨⟨(R u76 Z539 76),(R Z4887 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6098 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2588 49),(R Z7036 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3458⟩,⟨⟨Z936,(R Z5399 u120 120),Z936,Z936⟩,⟨(R (R Z1868 u99 99) u108 108),Z6372,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2794,Z7315,Z2794,Z2794⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4452,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R Z5656 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u44 Z2247 44),Z6664,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3038,(R (R Z7577 u24 24) u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4773 u32 32) u72 72) u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1404,Z5962,Z1404,Z1404⟩,⟨(R u49 Z2493 49),(R Z6850 u99 99),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3263,Z7761,Z3263,Z3263⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5240,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6178,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R (R Z7117 u24 24) u64 64),Z2647,Z2647⟩,Z3531⟩,⟨⟨Z986,(R (R Z5443 u32 32) u96 96),Z986,Z986⟩,⟨(R (R u38 Z1948 38) u46 46),Z6428,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R Z2863 u24 24),(R Z7341 u24 24),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,(R (R Z5532 u32 32) u96 96),Z1028,Z1028⟩,⟨Z2049,(R Z6482 u24 24),Z2049,Z2049⟩,⟨Z2969,Z7495,Z2969,Z2969⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4528 u32 32) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1200,(R (R Z5714 u32 32) u96 96),Z1200,Z1200⟩,⟨(R u109 Z2316 109),Z6729,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 (R u28 Z3068 28) 44),Z7630,(R u44 (R u28 Z3068 28) 44),(R u44 (R u28 Z3068 28) 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4812 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1477 29),Z6020,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),Z6909,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,Z7805,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5302,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u39 39),Z6238,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2680 u120 120),Z7221,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3645⟩⟩,⟨⟨⟨Z35,(R Z4043 u72 72),Z35,Z35⟩,⟨(R u93 Z1082 93),Z5593,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,Z6556,Z2156,Z2156⟩,⟨Z2990,Z7523,Z2990,Z2990⟩⟩,⟨⟨Z244,(R (R Z4545 u32 32) u96 96),Z244,Z244⟩,⟨Z1307,(R (R Z5745 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2382,(R Z6797 u99 99),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7664 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4854 u32 32) u72 72) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1498 93),Z6064,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R Z6979 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3399⟩,⟨⟨Z920,(R (R Z5367 u32 32) u96 96),Z920,Z920⟩,⟨(R u44 Z1833 44),Z6288,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2769,Z7270,Z2769,Z2769⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z5616,Z1138,Z1138⟩,⟨Z2205,(R (R Z6600 u64 64) u99 99),Z2205,Z2205⟩,⟨Z3023,(R Z7556 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z303,(R Z4679 u120 120),Z303,Z303⟩,⟨(R Z1359 u92 92),Z5788,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2435,(R Z6821 u24 24),Z2435,Z2435⟩,⟨Z3228,(R Z7735 u99 99),Z3228,Z3228⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4900 u72 72) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1566 29),Z6120,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),Z7082,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3465⟩,⟨⟨Z960,(R Z5412 u120 120),Z960,Z960⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6386,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2828,(R Z7320 u24 24),Z2828,Z2828⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4472 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1172 u24 24),(R (R Z5660 u32 32) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2254 44),Z6674,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3044,Z7594,Z3044,Z3044⟩⟩,⟨⟨Z354,(R Z4781 u72 72),Z354,Z354⟩,⟨(R Z1409 u92 92),Z5974,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2505 49),(R (R Z6855 u64 64) u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3302,(R Z7768 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R u14 Z688 14),Z5248,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6186 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2651,Z7175,Z2651,Z2651⟩,Z3542⟩,⟨⟨Z992,(R (R Z5459 u32 32) u96 96),Z992,Z992⟩,⟨(R u103 Z2019 103),Z6440,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2893,(R Z7362 u99 99),Z2893,Z2893⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u92 92),(R (R (R Z5538 u32 32) u96 96) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2083,(R (R Z6490 u24 24) u64 64),Z2083,Z2083⟩,⟨Z2975,Z7499,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4532 u32 32) u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R Z5733 u32 32) u96 96),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2320 109),Z6751,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3083,(R Z7646 u24 24),Z3083,Z3083⟩⟩,⟨⟨(R u14 Z466 14),(R Z4828 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1486 93),(R Z6028 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2527 49),(R Z6931 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,(R Z7811 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5323 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,(R Z6246 u24 24),Z1819,Z1819⟩,⟨(R u113 Z2719 113),(R Z7230 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4212 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5602 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2180,(R Z6568 u64 64),Z2180,Z2180⟩,⟨Z2994,(R Z7533 u99 99),Z2994,Z2994⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R (R Z4550 u32 32) u96 96),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨(R u28 Z1323 28),(R (R (R Z5749 u32 32) u96 96) u120 120),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 Z2394 45),Z6804,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7675 u24 24),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z529,(R (R (R Z4858 u32 32) u72 72) u96 96),Z529,Z529⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6078,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2574,(R (R Z7008 u64 64) u99 99),Z2574,Z2574⟩,Z3418⟩,⟨⟨Z924,(R (R Z5372 u32 32) u96 96),Z924,Z924⟩,⟨Z1837,(R Z6354 u24 24),Z1837,Z1837⟩,⟨(R (R Z2783 u102 102) u120 120),Z7290,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4330,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,Z5636,Z1143,Z1143⟩,⟨(R (R Z2237 u99 99) u108 108),Z6616,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3029,Z7564,Z3029,Z3029⟩⟩,⟨⟨Z314,(R Z4694 u120 120),Z314,Z314⟩,⟨(R u28 Z1368 28),(R Z5847 u120 120),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u80 Z2471 80),(R (R Z6828 u24 24) u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3235 u64 64),(R (R Z7740 u64 64) u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5197 u32 32) u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1590 93),Z6146,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2614 113),Z7087,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3493⟩,⟨⟨Z969,(R (R Z5420 u32 32) u96 96),Z969,Z969⟩,⟨(R u38 Z1927 38),(R Z6402 u24 24),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u103 Z2832 103),Z7327,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4492,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1180,Z5666,Z1180,Z1180⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6682,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3048,(R Z7602 u99 99),Z3048,Z3048⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4788 u32 32) u72 72) u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u28 Z1415 28),(R Z5982 u24 24),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2509 113),Z6861,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7773 u99 99),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z5261 u32 32) u96 96),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u38 Z1730 38),(R Z6198 u99 99),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2662,(R Z7203 u24 24),Z2662,Z2662⟩,Z3585⟩,⟨⟨Z999,(R (R Z5463 u32 32) u96 96),Z999,Z999⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z6454 u24 24),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u113 Z2927 113),Z7371,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4012 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1041 u92 92),Z5544,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z2116 109),(R Z6536 u99 99),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R Z7504 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4536 u32 32) u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1260 29),(R (R Z5737 u32 32) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2324 109),Z6762,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7654 u24 24) u99 99),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4837 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),Z6046,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),Z6954,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,(R Z7836 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z883,Z5342,Z883,Z883⟩,⟨(R u44 Z1823 44),(R Z6260 u99 99),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u38 Z2737 38),(R (R Z7237 u24 24) u64 64),(R u38 Z2737 38),(R u38 Z2737 38)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4262,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),(R (R Z5606 u32 32) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2185 u108 108),(R Z6580 u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2998,(R (R Z7538 u64 64) u99 99),Z2998,Z2998⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4588,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1343,Z5768,Z1343,Z1343⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6809 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3201,(R Z7680 u24 24),Z3201,Z3201⟩⟩,⟨⟨(R Z535 u12 12),(R Z4865 u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6086,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2578 49),(R Z7026 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3451⟩,⟨⟨Z931,Z5379,Z931,Z931⟩,⟨Z1860,(R Z6366 u99 99),Z1860,Z1860⟩,⟨Z2787,Z7310,Z2787,Z2787⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4422,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1147,(R Z5648 u120 120),Z1147,Z1147⟩,⟨(R Z2241 u99 99),Z6654,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3033,(R Z7573 u24 24),Z3033,Z3033⟩⟩,⟨⟨Z340,(R Z4715 u120 120),Z340,Z340⟩,⟨Z1380,Z5861,Z1380,Z1380⟩,⟨(R u80 Z2481 80),Z6845,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3255,Z7746,Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5211 u32 32) u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1594 93),Z6154,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2633,Z7105,Z2633,Z2633⟩,Z3503⟩,⟨⟨Z980,Z5436,Z980,Z980⟩,⟨(R u38 Z1940 38),(R Z6414 u99 99),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2843,(R Z7335 u24 24),Z2843,Z2843⟩,Z3831⟩⟩,⟨⟨⟨Z141,Z4508,Z141,Z141⟩,⟨Z1186,(R Z5694 u120 120),Z1186,Z1186⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6692,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3052,Z7610,Z3052,Z3052⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4798 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u28 (R Z1437 u12 12) 28),(R Z5994 u99 99),(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u113 Z2513 113),(R Z6877 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,(R Z7784 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5265 u32 32) u96 96),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1758,Z6212,Z1758,Z1758⟩,⟨Z2669,Z7209,Z2669,Z2669⟩,Z3620⟩,⟨⟨(R u28 Z1009 28),Z5492,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2030,(R Z6462 u24 24),Z2030,Z2030⟩,⟨(R u113 Z2939 113),(R Z7387 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1022,Z5527,Z1022,Z1022⟩,⟨(R u38 Z2045 38),(R Z6476 u24 24),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2959,Z7491,Z2959,Z2959⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z4516 u32 32) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1197,(R (R Z5711 u32 32) u96 96),Z1197,Z1197⟩,⟨(R u109 Z2313 109),(R Z6708 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 (R u28 Z3062 28) 44),Z7625,(R u44 (R u28 Z3062 28) 44),(R u44 (R u28 Z3062 28) 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4809 u72 72) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),Z6010,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2518 113),Z6899,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,(R (R Z7796 u64 64) u99 99),Z3325,Z3325⟩⟩,⟨⟨Z776,Z5275,Z776,Z776⟩,⟨(R Z1763 u102 102),Z6224,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2677 u120 120),(R Z7215 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4035 u72 72) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z5588,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z2150 44),Z6550,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2987,(R Z7510 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4542 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R (R Z5742 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2358 109),Z6793,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7659 u24 24) u64 64) u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4849 u32 32) u72 72) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1495 93),(R Z6055 u24 24),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),(R (R Z6973 u24 24) u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,(R Z7847 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z906,(R Z5359 u120 120),Z906,Z906⟩,⟨Z1828,Z6276,Z1828,Z1828⟩,⟨(R u38 Z2750 38),(R Z7262 u99 99),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4286,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,(R Z5613 u120 120),Z1134,Z1134⟩,⟨(R u44 Z2197 44),(R Z6592 u99 99),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3006,Z7544,Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4668,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R Z1356 u92 92),(R Z5784 u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6817 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3208,(R (R Z7686 u24 24) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z541 76),(R Z4891 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1553,(R Z6100 u64 64),Z1553,Z1553⟩,⟨(R u49 Z2589 49),Z7039,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3460⟩,⟨⟨Z941,Z5401,Z941,Z941⟩,⟨(R (R Z1869 u99 99) u108 108),Z6378,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2796,Z7317,Z2796,Z2796⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4456 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1169 u24 24),(R (R Z5657 u32 32) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2248 44),Z6668,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3041,(R Z7588 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u103 Z345 103),(R Z4774 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1406,Z5964,Z1406,Z1406⟩,⟨(R u49 Z2494 49),(R Z6851 u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3291,(R Z7762 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5243 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6180,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2648,Z7150,Z2648,Z2648⟩,Z3533⟩,⟨⟨Z988,(R (R Z5454 u32 32) u96 96),Z988,Z988⟩,⟨(R (R u38 Z1950 38) u46 46),Z6430,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7342 u24 24) u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R (R Z5535 u32 32) u96 96),Z1031,Z1031⟩,⟨Z2050,(R Z6484 u24 24),Z2050,Z2050⟩,⟨Z2970,Z7496,Z2970,Z2970⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4529 u32 32) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1228,(R (R Z5715 u32 32) u96 96),Z1228,Z1228⟩,⟨(R u109 Z2317 109),(R Z6730 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 (R u28 Z3072 28) 44),(R Z7631 u64 64),(R u44 (R u28 Z3072 28) 44),(R u44 (R u28 Z3072 28) 44)⟩⟩,⟨⟨Z455,(R (R (R Z4815 u32 32) u72 72) u96 96),Z455,Z455⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6022,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2524 49),(R Z6916 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3335,Z7806,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5308 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,Z6240,Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z7224,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4044 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z5595,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2170,Z6560,Z2170,Z2170⟩,⟨Z2991,Z7526,Z2991,Z2991⟩⟩,⟨⟨Z247,(R (R Z4546 u32 32) u96 96),Z247,Z247⟩,⟨(R u28 Z1309 28),(R (R Z5746 u32 32) u96 96),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u45 Z2383 45),Z6798,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,(R Z7665 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z512,(R (R (R (R Z4855 u32 32) u72 72) u96 96) u120 120),Z512,Z512⟩,⟨(R u93 Z1499 93),(R Z6068 u99 99),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3401⟩,⟨⟨Z921,(R (R Z5368 u32 32) u96 96),Z921,Z921⟩,⟨Z1834,(R Z6292 u64 64),Z1834,Z1834⟩,⟨Z2778,Z7280,Z2778,Z2778⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z5633,Z1140,Z1140⟩,⟨Z2209,Z6608,Z2209,Z2209⟩,⟨Z3024,Z7559,Z3024,Z3024⟩⟩,⟨⟨Z305,(R Z4680 u120 120),Z305,Z305⟩,⟨Z1360,(R Z5839 u120 120),Z1360,Z1360⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6825 u24 24),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3229,(R Z7736 u99 99),Z3229,Z3229⟩⟩,⟨⟨(R u76 Z545 76),(R Z4901 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1567 29),(R Z6122 u24 24),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),(R Z7083 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3467⟩,⟨⟨Z962,(R Z5413 u120 120),Z962,Z962⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6392,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2829 103),(R Z7323 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4474,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1173 u24 24),(R (R Z5661 u32 32) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2256 44),Z6676,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3045,(R Z7596 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z357,(R Z4783 u72 72),Z357,Z357⟩,⟨(R Z1410 u92 92),Z5976,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2506 113),Z6857,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3311 u120 120),(R Z7770 u99 99),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5252,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1712,(R Z6187 u24 24),Z1712,Z1712⟩,⟨Z2652,(R Z7176 u24 24),Z2652,Z2652⟩,Z3575⟩,⟨⟨Z993,(R (R (R Z5460 u32 32) u96 96) u120 120),Z993,Z993⟩,⟨(R u103 Z2023 103),Z6442,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u49 Z2895 49),(R Z7364 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4007 u32 32) u72 72) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R (R Z5539 u32 32) u96 96),Z1038,Z1038⟩,⟨(R u45 Z2089 45),(R (R Z6491 u24 24) u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2976,(R Z7500 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4533 u32 32) u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z5734 u32 32) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2321 109),Z6754,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3089,(R Z7647 u24 24),Z3089,Z3089⟩⟩,⟨⟨(R u14 Z476 14),(R Z4831 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1487 93),Z6032,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2528 49),(R Z6947 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,Z7815,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5325,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1820 44),(R Z6248 u24 24),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2720 113),(R Z7233 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4240 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1116 u24 24),(R (R Z5603 u32 32) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2182,(R Z6570 u99 99),Z2182,Z2182⟩,⟨Z2995,(R Z7534 u99 99),Z2995,Z2995⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4551 u32 32) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1327,(R (R Z5750 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u45 Z2395 45),(R Z6805 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3195,(R Z7676 u24 24),Z3195,Z3195⟩⟩,⟨⟨Z531,(R Z4861 u72 72),Z531,Z531⟩,⟨(R u29 Z1507 29),Z6080,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2575,Z7011,Z2575,Z2575⟩,Z3422⟩,⟨⟨Z926,Z5375,Z926,Z926⟩,⟨(R u44 Z1838 44),(R Z6356 u24 24),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z7291 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3761⟩⟩,⟨⟨⟨Z87,Z4342,Z87,Z87⟩,⟨Z1144,Z5638,Z1144,Z1144⟩,⟨(R Z2238 u108 108),Z6620,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3030,(R Z7568 u24 24),Z3030,Z3030⟩⟩,⟨⟨(R Z322 u39 39),(R Z4696 u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u28 Z1369 28),Z5850,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2475,(R Z6839 u99 99),Z2475,Z2475⟩,⟨Z3237,Z7742,Z3237,Z3237⟩⟩,⟨⟨Z550,Z5198,Z550,Z550⟩,⟨(R u93 Z1591 93),Z6148,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),Z7089,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3495⟩,⟨⟨Z970,Z5424,Z970,Z970⟩,⟨(R u38 Z1930 38),(R Z6404 u24 24),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u103 Z2833 103),(R Z7331 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,Z5669,Z1181,Z1181⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6683,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3049,(R Z7603 u99 99),Z3049,Z3049⟩⟩,⟨⟨(R Z375 u16 16),(R Z4789 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1417 28),(R Z5984 u24 24),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u113 Z2510 113),(R Z6862 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7774 u99 99),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨Z724,(R (R Z5262 u32 32) u96 96),Z724,Z724⟩,⟨Z1736,(R Z6200 u99 99),Z1736,Z1736⟩,⟨Z2663,Z7205,Z2663,Z2663⟩,Z3589⟩,⟨⟨(R u28 Z1003 28),Z5466,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u103 Z2027 103),(R Z6456 u24 24),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2928 113),Z7375,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4024 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,Z5545,Z1042,Z1042⟩,⟨(R u109 Z2121 109),Z6538,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2983,(R Z7506 u24 24),Z2983,Z2983⟩⟩,⟨⟨Z194,(R (R (R Z4537 u32 32) u96 96) u120 120),Z194,Z194⟩,⟨(R u93 Z1281 93),(R (R Z5738 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2325 109),(R Z6763 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z7655 u24 24) u99 99),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1491 93),Z6048,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),(R Z6958 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,(R Z7841 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z894,Z5345,Z894,Z894⟩,⟨Z1824,Z6264,Z1824,Z1824⟩,⟨(R u38 Z2742 38),Z7249,(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4269 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1122,(R (R Z5607 u32 32) u96 96),Z1122,Z1122⟩,⟨(R Z2186 u108 108),(R Z6582 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2999,Z7540,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4650,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1350,Z5771,Z1350,Z1350⟩,⟨(R u109 Z2411 109),Z6812,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3202,(R (R Z7681 u24 24) u64 64),Z3202,Z3202⟩⟩,⟨⟨(R Z536 u12 12),(R Z4883 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),Z6088,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),Z7029,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3452⟩,⟨⟨Z932,Z5380,Z932,Z932⟩,⟨Z1863,(R Z6368 u99 99),Z1863,Z1863⟩,⟨Z2789,(R Z7311 u99 99),Z2789,Z2789⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4426 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R Z5649 u120 120),Z1148,Z1148⟩,⟨(R u44 Z2243 44),Z6656,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3034,(R Z7574 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R u103 Z341 103),Z4728,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1386,(R Z5863 u120 120),Z1386,Z1386⟩,⟨(R Z2482 u108 108),Z6846,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3258,(R Z7747 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5224 u32 32) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1595 93),Z6156,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2639,(R (R Z7109 u24 24) u99 99),Z2639,Z2639⟩,Z3505⟩,⟨⟨Z983,(R Z5439 u120 120),Z983,Z983⟩,⟨(R u38 Z1943 38),(R Z6416 u99 99),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2846,(R Z7337 u24 24),Z2846,Z2846⟩,Z3835⟩⟩,⟨⟨⟨Z147,Z4512,Z147,Z147⟩,⟨Z1187,Z5697,Z1187,Z1187⟩,⟨(R u45 Z2303 45),Z6694,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3055 44),(R Z7611 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4799 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u28 (R Z1438 u12 12) 28) u32 32),(R Z5996 u99 99),(R (R u28 (R Z1438 u12 12) 28) u32 32),(R (R u28 (R Z1438 u12 12) 28) u32 32)⟩,⟨(R u113 Z2514 113),Z6879,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,(R (R Z7786 u64 64) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z5266 u32 32) u96 96),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1759 u102 102),Z6214,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2670,Z7210,Z2670,Z2670⟩,Z3632⟩,⟨⟨Z1016,(R Z5505 u120 120),Z1016,Z1016⟩,⟨(R u38 Z2041 38),(R Z6464 u24 24),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2942,Z7390,Z2942,Z2942⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,Z5529,Z1025,Z1025⟩,⟨(R u38 Z2046 38),(R Z6478 u24 24),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2962,(R Z7492 u99 99),Z2962,Z2962⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4526 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1198,(R (R Z5712 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u109 Z2314 109),(R Z6712 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u44 Z3066 44),Z7627,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4810 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1472 29),Z6012,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2521 113),(R Z6900 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3326,Z7803,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5294 u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1786 u39 39),Z6228,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2678,Z7217,Z2678,Z2678⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4036 u72 72) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),Z5591,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z2151 44),Z6552,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2988,(R (R Z7511 u24 24) u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4543 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z5743 u32 32) u96 96) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2361 109),(R Z6794 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7661 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4852 u32 32) u72 72) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1496 93),(R Z6056 u24 24),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R Z6974 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3395⟩,⟨⟨Z907,(R (R Z5363 u32 32) u96 96),Z907,Z907⟩,⟨(R u44 Z1829 44),Z6280,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u38 Z2751 38),(R (R Z7264 u64 64) u99 99),(R u38 Z2751 38),(R u38 Z2751 38)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4288,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1135,Z5614,Z1135,Z1135⟩,⟨(R u44 Z2198 44),(R Z6596 u99 99),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3018,(R Z7545 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z300,Z4672,Z300,Z300⟩,⟨(R Z1357 u92 92),Z5786,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6819 u24 24),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3209,(R (R Z7687 u24 24) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4898 u72 72) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1564 29),Z6104,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2590 49),Z7054,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3462⟩,⟨⟨Z945,Z5405,Z945,Z945⟩,⟨(R Z1870 u108 108),Z6380,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2810 u39 39),Z7318,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4458,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1170 u24 24),(R (R Z5658 u32 32) u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2250 44),(R Z6670 u64 64),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3042,Z7589,Z3042,Z3042⟩⟩,⟨⟨(R u103 Z346 103),(R Z4777 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1407 u92 92),Z5966,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2496 49),(R Z6853 u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3293,Z7763,Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5244,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6182,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2649,Z7165,Z2649,Z2649⟩,Z3536⟩,⟨⟨Z989,(R (R Z5457 u32 32) u96 96),Z989,Z989⟩,⟨(R u103 Z2007 103),Z6432,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7354,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1034,(R (R Z5536 u32 32) u96 96),Z1034,Z1034⟩,⟨(R u103 Z2061 103),(R Z6486 u24 24),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2972,Z7497,Z2972,Z2972⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z4530 u32 32) u96 96),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5716 u32 32) u96 96),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2318 109),(R Z6736 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3079,(R (R Z7643 u24 24) u99 99),Z3079,Z3079⟩⟩,⟨⟨Z459,(R Z4819 u72 72),Z459,Z459⟩,⟨(R u93 Z1484 93),Z6024,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2525 49),Z6918,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,Z7809,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5309 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1791 u39 39),Z6242,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2708 113),Z7225,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4210 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),(R (R Z5598 u32 32) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2171,Z6564,Z2171,Z2171⟩,⟨Z2992,(R Z7530 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u14 Z249 14),(R (R Z4547 u32 32) u96 96),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u28 Z1321 28),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2385 45),Z6800,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3180 u64 64),(R (R Z7666 u24 24) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z524,(R (R (R Z4856 u32 32) u72 72) u96 96),Z524,Z524⟩,⟨Z1500,Z6070,Z1500,Z1500⟩,⟨(R u113 Z2557 113),Z6993,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3413⟩,⟨⟨Z922,(R (R (R Z5369 u32 32) u96 96) u120 120),Z922,Z922⟩,⟨(R u44 Z1835 44),Z6350,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z7282 u64 64),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4318,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1141,(R Z5634 u120 120),Z1141,Z1141⟩,⟨Z2231,Z6610,Z2231,Z2231⟩,⟨Z3026,(R Z7560 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z306,Z4684,Z306,Z306⟩,⟨(R u28 Z1362 28),Z5840,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2469,(R Z6826 u24 24),Z2469,Z2469⟩,⟨(R Z3233 u64 64),(R Z7738 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4903 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1568 29),Z6132,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),Z7085,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3488⟩,⟨⟨Z967,Z5415,Z967,Z967⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6396,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2830 103),Z7324,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4476,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1175,(R (R Z5662 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u44 Z2259 44),Z6678,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3046,(R Z7597 u99 99),Z3046,Z3046⟩⟩,⟨⟨Z360,(R Z4786 u72 72),Z360,Z360⟩,⟨(R Z1411 u92 92),Z5978,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2507 113),Z6858,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7771 u99 99),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z5254 u120 120),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u38 Z1723 38),(R Z6188 u24 24),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2653,Z7185,Z2653,Z2653⟩,Z3581⟩,⟨⟨(R u28 Z997 28),(R (R Z5461 u32 32) u96 96),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6444,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2916,(R Z7365 u99 99),Z2916,Z2916⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4009 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1039 u92 92),(R (R Z5540 u32 32) u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2110 109),(R (R Z6492 u24 24) u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,(R Z7502 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4534 u32 32) u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1254,(R (R Z5735 u32 32) u96 96),Z1254,Z1254⟩,⟨(R u109 Z2322 109),(R Z6755 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7651 u24 24) u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4835 u72 72),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1488 93),Z6034,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),(R Z6950 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3355,(R Z7816 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5330,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,Z6254,Z1821,Z1821⟩,⟨Z2731,(R Z7235 u24 24),Z2731,Z2731⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1118 u24 24),(R (R (R Z5604 u32 32) u96 96) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2183 u108 108),(R Z6572 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2996,(R Z7536 u99 99),Z2996,Z2996⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4564,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨Z1341,(R (R Z5751 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u45 Z2398 45),(R Z6806 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3196,(R (R Z7677 u24 24) u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z533 u12 12),(R Z4862 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6082,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2576 49),Z7013,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3427⟩,⟨⟨Z927,Z5376,Z927,Z927⟩,⟨Z1856,Z6362,Z1856,Z1856⟩,⟨(R Z2785 u102 102),Z7307,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R (R Z4378 u32 32) u96 96),Z88,Z88⟩,⟨Z1145,(R Z5643 u120 120),Z1145,Z1145⟩,⟨(R (R Z2239 u99 99) u108 108),Z6624,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3031,(R (R Z7569 u24 24) u99 99),Z3031,Z3031⟩⟩,⟨⟨(R Z323 u39 39),Z4700,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u28 Z1370 28),Z5851,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u80 Z2476 80),Z6840,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3242,Z7743,Z3242,Z3242⟩⟩,⟨⟨Z557,(R Z5204 u120 120),Z557,Z557⟩,⟨(R u93 Z1592 93),Z6150,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2626 u99 99),Z7092,(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3496⟩,⟨⟨Z971,(R (R Z5432 u32 32) u96 96),Z971,Z971⟩,⟨(R u38 Z1936 38),Z6410,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2835 u120 120),(R Z7333 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4500 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1182,Z5670,Z1182,Z1182⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6684,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3050,(R (R Z7604 u64 64) u99 99),Z3050,Z3050⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4792 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u28 Z1422 28),Z5990,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u113 Z2511 113),(R Z6873 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7775 u64 64) u99 99),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5263 u32 32) u96 96),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1752,Z6204,Z1752,Z1752⟩,⟨Z2664,(R Z7206 u99 99),Z2664,Z2664⟩,Z3594⟩,⟨⟨(R u28 Z1004 28),Z5488,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z6458 u24 24) u99 99),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u113 Z2933 113),(R Z7376 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4027 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z5580,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2122 109),Z6540,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2984,(R Z7507 u24 24),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4538 u32 32) u96 96) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5739 u32 32) u96 96) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2326 109),Z6766,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7656 u24 24) u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4839 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),Z6050,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),(R Z6959 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3384,(R Z7842 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z900,Z5346,Z900,Z900⟩,⟨Z1825,Z6270,Z1825,Z1825⟩,⟨(R u38 Z2746 38),Z7255,(R u38 Z2746 38),(R u38 Z2746 38)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4270 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1124,Z5610,Z1124,Z1124⟩,⟨Z2187,(R Z6584 u99 99),Z2187,Z2187⟩,⟨Z3000,Z7541,Z3000,Z3000⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4652,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1353,(R Z5775 u120 120),Z1353,Z1353⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6814,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3205,(R Z7682 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4885 u72 72) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1533 93),Z6092,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2586 49),(R Z7030 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3455⟩,⟨⟨Z933,Z5381,Z933,Z933⟩,⟨(R (R Z1865 u99 99) u108 108),Z6370,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2791,Z7312,Z2791,Z2791⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4430,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,Z5651,Z1160,Z1160⟩,⟨(R u44 Z2244 44),Z6658,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3035,(R Z7575 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R u103 Z342 103),Z4732,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1401,Z5935,Z1401,Z1401⟩,⟨(R u49 Z2490 49),(R Z6847 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,(R Z7758 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5231 u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6170,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R Z7110 u24 24),Z2645,Z2645⟩,Z3506⟩,⟨⟨Z984,Z5441,Z984,Z984⟩,⟨(R (R u38 Z1945 38) u46 46),Z6420,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2852,(R Z7338 u24 24),Z2852,Z2852⟩,Z3843⟩⟩,⟨⟨⟨Z153,(R (R Z4513 u32 32) u96 96),Z153,Z153⟩,⟨Z1193,Z5699,Z1193,Z1193⟩,⟨(R u45 Z2304 45),Z6696,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u28 Z3056 28),Z7619,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4801 u72 72),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R u28 (R Z1439 u12 12) 28) u32 32),Z6000,(R (R u28 (R Z1439 u12 12) 28) u32 32),(R (R u28 (R Z1439 u12 12) 28) u32 32)⟩,⟨(R u113 Z2515 113),Z6881,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,(R Z7789 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5267 u32 32) u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1760 u102 102),Z6216,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2674,Z7212,Z2674,Z2674⟩,Z3633⟩,⟨⟨Z1018,(R (R Z5510 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u38 Z2042 38),(R Z6470 u24 24),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2946,(R Z7391 u64 64),Z2946,Z2946⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30556 ok30556)
