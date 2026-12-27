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
private def s32369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139646432993296) (lf 57349) (lf 57349)) (node (lf 1044931881915957384) (lf 9297933719155262193694) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 64327135043605) (lf 1130517864806744072) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511255) (lf 1153029266142167052) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9740061023700435124228) (lf 900818892459933748) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7717953587) (lf 9297969753449839362088) (lf 7717953587) (lf 7717953587)) (node (lf 6510338135) (lf 1071941933398343700) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 9002749780780306956310) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7748434236364146507923) (lf 1135024764781297750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056371) (lf 810743597954924590) (lf 2056371) (lf 2056371)) (node (lf 16443547845) (lf 129754184507500) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 9076861023945032040484) (lf 3408159) (lf 3408159))) (node (node (lf 1351843) (lf 963865983540641808) (lf 1351843) (lf 1351843)) (node (lf 7047028805) (lf 9371846809433940754486) (lf 7047028805) (lf 7047028805)) (node (lf 138554371817644) (lf 140754334679156) (lf 138554371817644) (lf 138554371817644)) (node (lf 3195235) (lf 1071984262045827142) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1335435) (lf 107212987826206) (lf 1335435) (lf 1335435)) (node (lf 1351139264859291660) (lf 7379517371482252951582) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7986667543) (lf 1130493675819008012) (lf 7986667543) (lf 7986667543)) (node (lf 140204310421687) (lf 8560027918612425900046) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 13624254603) (lf 900819991971561526) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319574692) (lf 1008898683024703528) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 193520556818512) (lf 1130531059885998102) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445881521099197104318) (lf 8560172038198548529174) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 30238650327047) (lf 138549404860528) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341879) (lf 9371900848231422787630) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 1062957274601717828) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 1153049059096592422) (lf 3359023) (lf 3359023))) (node (node (lf 99517413499013) (lf 954863182198259728) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925323) (lf 963880278936961096) (lf 1925323) (lf 1925323)) (node (lf 62129856946281) (lf 1153011673687425032) (lf 62129856946281) (lf 62129856946281)) (node (lf 3252619) (lf 9076861061328427384936) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 963862685005709347) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 9371900839435329765406) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510256201) (lf 1130537656284774412) (lf 6510256201) (lf 6510256201)) (node (lf 8121147497) (lf 7674584206371291693076) (lf 8121147497) (lf 8121147497))) (node (node (lf 11543879812) (lf 1144014371850010678) (lf 11543879812) (lf 11543879812)) (node (lf 135801968320663) (lf 9371729710346070769708) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 936838890701586468) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 747687702794911780) (lf 3260675) (lf 3260675))) (node (node (lf 14429905047) (lf 963857187447488528) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 7896026217641687826484) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 138004682096710) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 1098992670099800144) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 1117009263874179088) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040681615) (lf 1144030862041284692) (lf 16040681615) (lf 16040681615)) (node (lf 9224480056519836713138) (lf 936823494653034504) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441023))) (node (node (node (lf 2617368583) (lf 1008913530458210348) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 8264916056523206393896) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810587) (lf 698140415546802196) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 1044916484390305812) (lf 2072827) (lf 2072827))) (node (node (lf 11745353871) (lf 1008922875703066708) (lf 11745353871) (lf 11745353871)) (node (lf 1405189058061565992) (lf 954857686519414828) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 7852597349) (lf 1044926383417786406) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 8560172045895129923620) (lf 3408145) (lf 3408145))) (node (node (lf 19059081228) (lf 1144006672784883728) (lf 19059081228) (lf 19059081228)) (node (lf 12027664485213765386246) (lf 963869283820683316) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943819) (lf 1130534363923857512) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 8707800059272789360708) (lf 3408215) (lf 3408215))) (node (node (lf 57727112224777) (lf 1144050653250650128) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750363153) (lf 129752774959212) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028053) (lf 792711609138135052) (lf 139104933028053) (lf 139104933028053)) (lf 117653515821072)))) (node (node (node (node (lf 548871) (lf 810737553727979550) (lf 548871) (lf 548871)) (node (lf 90068884478223274941366282) (lf 8264925058224903012382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 1130533257969762312) (lf 121510330671253) (lf 121510330671253)) (node (lf 113038991888536552793096246) (lf 8707800028486463782924) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9740205152083120300038) (lf 963869287243235380) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12282388627) (lf 819747498674798632) (lf 12282388627) (lf 12282388627)) (node (lf 6376054815) (lf 140754333892628) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529086) (lf 747680006213517334) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981059645083369476) (lf 1144031966183538774) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150015983770) (lf 7822239238048180518958) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892455) (lf 134152231018612) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1107982276497424422) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 1135002771930857488) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 963870383332311094) (lf 5436416009) (lf 5436416009)) (node (lf 69826572574767) (lf 792711608869699592) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211625) (lf 140753326932038) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1089541) (lf 1144003926154002462) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 9297978755151535980574) (lf 103915728511117) (lf 103915728511117)) (node (lf 135254830145746) (lf 138000521592844) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204310192311) (lf 140749300678670) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7453250302387237781643) (lf 954870335600754742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 1116985074618597416) (lf 1499191) (lf 1499191)) (node (lf 141302345474257) (lf 1130537656955863062) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358969569) (lf 1062931982679851030) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10256777044239291965458) (lf 1135043458626453624) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819292335) (lf 1008901981559586862) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 1130537660042870852) (lf 16577781927) (lf 16577781927)) (node (lf 3211577) (lf 936856486444400708) (lf 3211577) (lf 3211577))) (node (node (lf 8412490009117514285188) (lf 1116992771199516688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315480589) (lf 9371954905720602493000) (lf 7315480589) (lf 7315480589)) (node (lf 1657386792662171752) (lf 8560036922513145774088) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3449251) (lf 1153055660595642472) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 92369916395560) (lf 11074117765) (lf 11074117765)) (node (lf 11142112669538808283150) (lf 1008893185466564638) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12691900407449786155080) (lf 1130484879860072462) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 991349) (lf 9076536755975767752724) (lf 991349) (lf 991349))) (node (node (lf 25840603766799) (lf 954873085252239432) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107986125593821334) (lf 810742498443296812) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925351) (lf 1062939682415673380) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1153012775078117412) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551422750854) (lf 1144001175226662928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6778691653) (lf 9297978767246163886132) (lf 6778691653) (lf 6778691653)) (node (lf 136904835899561) (lf 17180876870) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 1099008063262589036) (lf 3293509) (lf 3293509))) (node (node (lf 8486285992611741450374) (lf 117655261069328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130855844003982) (lf 9150593984532266614870) (lf 130855844003982) (lf 130855844003982)) (node (lf 66528305913909) (lf 1107960283043250184) (lf 66528305913909) (lf 66528305913909)) (lf 89620801110032))) (node (node (node (lf 4765048839) (lf 810743601377476654) (lf 4765048839) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 9371720700947792756776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1826971) (lf 747682760227078164) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 1153035863748902932) (lf 2072701) (lf 2072701))) (node (node (lf 44531361898505) (lf 1117009266760155220) (lf 44531361898505) (lf 44531361898505)) (node (lf 1414197357364789290) (lf 963864885774172204) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 7315693637) (lf 1130534359494672422) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 1062939679261245476) (lf 3277077) (lf 3277077))) (node (node (lf 1288081174635470862) (lf 900814488306286608) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 8389501035) (lf 1071986464089030764) (lf 8389501035) (lf 8389501035)) (node (lf 3293529) (lf 1153049061109858372) (lf 3293529) (lf 3293529))) (node (node (lf 128104447402149) (lf 7379454321087469649950) (lf 128104447402149) (lf 128104447402149)) (node (lf 15034097864) (lf 698140414741495816) (lf 15034097864) (lf 15034097864)) (node (lf 136905641074869) (lf 792716007184711692) (lf 136905641074869) (lf 136905641074869)) (lf 123151745310736)))) (node (node (node (node (lf 1204357) (lf 900827138461597726) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 6715425577628246376478) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653364884) (lf 1130538755527983112) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538359) (lf 1153051256375050252) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11342520453) (lf 1008913530995081268) (lf 11342520453) (lf 11342520453)) (node (lf 3557187621) (lf 9150485872852442087464) (lf 3557187621) (lf 3557187621)) (node (lf 17114603743) (lf 1130494776001740822) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953199) (lf 1153012774138593302) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12147925125) (lf 1117015863829921888) (lf 12147925125) (lf 12147925125)) (node (lf 138551150149804) (lf 9150404811357684154414) (lf 138551150149804) (lf 138551150149804)) (node (lf 7047274535) (lf 17181311131) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 1153029267886997542) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 954862082686615568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 9150593966940080570422) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718443) (lf 675614715594063880) (lf 17114718443) (lf 17114718443)) (node (lf 3244399) (lf 8781695128555888640080) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630585349) (lf 810740295393411107) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884109) (lf 900806794409476126) (lf 130304812884109) (lf 130304812884109)) (node (lf 135254830145686) (lf 936833944040112140) (lf 135254830145686) (lf 135254830145686)) (node (lf 9372063017957968232630) (lf 6051207677487115059220) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 139277) (lf 1008906383028650038) (lf 139277) (lf 139277)) (node (lf 7986405415) (lf 9372062974519473537064) (lf 7986405415) (lf 7986405415)) (node (lf 1153045214564942032) (lf 1130494776941264932) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157564759124410592) (lf 1153035863883120662) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10671546515) (lf 1144052856904466556) (lf 10671546515) (lf 10671546515)) (node (lf 17114325167) (lf 1116988373153480750) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642281) (lf 140754334285892) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473723) (lf 114361021104198) (lf 3473723) (lf 3473723))) (node (node (lf 88859811084653856798556166) (lf 963880277192015888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315431437) (lf 9372081006510169096264) (lf 7315431437) (lf 7315431437)) (node (lf 1657386792527921232) (lf 936845488643768328) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3391869) (lf 9076897092324469669996) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 783720904101576748) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 1116979577060458526) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956272712) (lf 1130511268139532302) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 141303956300009) (lf 96766955929620) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 9961448974183116652550) (lf 1135017068199903304) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421737) (lf 7896026213243641315372) (lf 3691421737) (lf 3691421737)) (node (lf 1990891) (lf 140754334023716) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 1044931881579905060) (lf 3178761) (lf 3178761))) (node (node (lf 1220745) (lf 819747494782369808) (lf 1220745) (lf 1220745)) (node (lf 117111478853765) (lf 9150485879449511854132) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117020816129425576) (lf 1130533262801600592) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227975) (lf 140753998577782) (lf 3227975) (lf 3227975))) (node (node (lf 2751782949) (lf 123152819290128) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 9372062999808240975958) (lf 1712209) (lf 1712209)) (node (lf 112434676557187076642734132) (lf 9002947931467330224136) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 98966985670672))) (node (node (node (lf 10134610055) (lf 954858789453594670) (lf 10134610055) (lf 10134610055)) (node (lf 97318524526761) (lf 9371729708147047514152) (lf 97318524526761) (lf 97318524526761)) (node (lf 2056395) (lf 1130511268542185492) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 1153055654958497812) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1225023080250851336) (lf 1135023667417153620) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548443) (lf 9150593961442522431532) (lf 1548443) (lf 1548443)) (node (lf 6778560549) (lf 107763951951940) (lf 6778560549) (lf 6778560549)) (node (lf 3293463) (lf 8560226089090658467876) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140077751713934) (lf 94565516541968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 1144013269855240244) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501029) (lf 1108015261108060268) (lf 8389501029) (lf 8389501029)) (node (lf 3539291) (lf 1153056757691367492) (lf 3539291) (lf 3539291))) (node (node (lf 97318121808009) (lf 9297915704756752678942) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295916691) (lf 747682759421771784) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 7674584201973245181964) (lf 134705544077493) (lf 134705544077493)) (lf 7516741648)))) (node (node (node (node (lf 1204359) (lf 963877533244899358) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 810734801861902366) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1130481581190922252) (lf 1761367) (lf 1761367)) (node (lf 136905775440087) (lf 792723703900438542) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1138699) (lf 1116991674574110772) (lf 1138699) (lf 1138699)) (node (lf 7852171285) (lf 954855487496159272) (lf 7852171285) (lf 7852171285)) (node (lf 2089183) (lf 1130511268676403222) (lf 2089183) (lf 2089183)) (node (lf 140204310388927) (lf 1107982275423682582) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 954862087049461892) (lf 1144037461594194016) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516127) (lf 8265042160611307880494) (lf 516127) (lf 516127)) (node (lf 7986798663) (lf 936856485035114564) (lf 7986798663) (lf 7986798663)) (node (lf 3309867) (lf 8560226090190170095654) (lf 3309867) (lf 3309867))) (node (node (lf 95119098552453) (lf 1116991671687872528) (lf 95119098552453) (lf 95119098552453)) (node (lf 114362699776136) (lf 1144014369366868022) (lf 114362699776136) (lf 114362699776136)) (node (lf 140203773452463) (lf 7231862342004387381256) (lf 140203773452463) (lf 140203773452463)) (node (lf 3482023) (lf 9076861048134287851600) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 900827139132686376) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 8265096195010743402526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8120885333) (lf 1062934733606715404) (lf 8120885333) (lf 8120885333)) (node (lf 2039929) (lf 6125057704176870785044) (lf 2039929) (lf 2039929))) (node (node (lf 9463480452) (lf 1116992774085738550) (lf 9463480452) (lf 9463480452)) (node (lf 93696104730988573316399126) (lf 8264925065921484406828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 942183) (lf 1130511269615927332) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 1153051257046138902) (lf 3162371) (lf 3162371))) (node (node (lf 12282224791) (lf 810734797835190288) (lf 12282224791) (lf 12282224791)) (node (lf 581699) (lf 9372062977818008420398) (lf 581699) (lf 581699)) (node (lf 108807456308923179341512744) (lf 138004279394374) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408193) (lf 135251742343238) (lf 3408193) (lf 3408193))) (node (node (lf 96218610196615) (lf 1135017065582231568) (lf 96218610196615) (lf 96218610196615)) (node (lf 1495254455284170764) (lf 9150593983432754987092) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16443662547) (lf 8560172030501967134728) (lf 16443662547) (lf 16443662547)) (lf 3539325))) (node (node (node (lf 1543577607) (lf 954857689941966892) (lf 1543577607) (lf 1543577607)) (node (lf 97318524477583) (lf 9372062969021915398174) (lf 97318524477583) (lf 97318524477583)) (node (lf 1827037) (lf 1062934733740933134) (lf 1827037) (lf 1827037)) (node (lf 140754200477928) (lf 882786895523250196) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 11745222795) (lf 1144024269602144328) (lf 11745222795) (lf 11745222795)) (node (lf 8120623145) (lf 9298059827641410191404) (lf 8120623145) (lf 8120623145)) (node (lf 1990819) (lf 1130511269750145062) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 1107982276363206692) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 1008898681950502928) (lf 1269899) (lf 1269899)) (node (lf 1026930679425286276) (lf 954862084565925940) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117020815994978472) (lf 140754334384208) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391821) (lf 1098986069003124804) (lf 3391821) (lf 3391821))) (node (node (lf 7046766631) (lf 136347495825424) (lf 7046766631) (lf 7046766631)) (node (lf 7584096337) (lf 9298276029010826690656) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576213) (lf 9076861008551869251592) (lf 139104664576213) (lf 139104664576213)) (lf 109964249595920))) (node (node (node (lf 1122313) (lf 1135002774548742190) (lf 1122313) (lf 1122313)) (node (lf 11879678120) (lf 7896017203845363302440) (lf 11879678120) (lf 11879678120)) (node (lf 16980386013) (lf 1044920335634071572) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 738672806958759958) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161191059) (lf 117655261069379) (lf 14161191059) (lf 14161191059)) (node (lf 1564827) (lf 9372080991117006307372) (lf 1564827) (lf 1564827)) (node (lf 15638241445) (lf 114361021718608) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 9076734923155465437220) (lf 3473693) (lf 3473693))) (node (node (lf 303139) (lf 810743593928343568) (lf 303139) (lf 303139)) (node (lf 7047028807) (lf 8265042165009354391606) (lf 7047028807) (lf 7047028807)) (node (lf 139104127590573) (lf 1130537662861443182) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473761) (lf 1098992666072973382) (lf 3473761) (lf 3473761))) (node (node (lf 792726454291169416) (lf 7895981169550786134046) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1744981) (lf 882790748243132424) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 140749300662284) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 138549404860432))))) (node (node (node (node (node (lf 90117) (lf 756694358199435294) (lf 90117) (lf 90117)) (node (lf 1044931881915941000) (lf 9371720695450234617886) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 134704470319301) (lf 1044920334828765192) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511223) (lf 936825693676290060) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9740205138888510980100) (lf 954862087988478004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 9371756729744811786280) (lf 12282405043) (lf 12282405043)) (node (lf 8523620447) (lf 1130534358286712852) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 9076536757075279380502) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 1135024762163740739) (lf 1220629) (lf 1220629)) (node (lf 1400987) (lf 9150395804158429397038) (lf 1400987) (lf 1400987)) (node (lf 16443547813) (lf 138004548419692) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 9076897052742051069988) (lf 3473695) (lf 3473695))) (node (node (lf 1368227) (lf 1008901980485435408) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 954863184077553718) (lf 4899512329) (lf 4899512329)) (node (lf 1135037413930598572) (lf 140754334695542) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3228003) (lf 1099005860212703302) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1597579) (lf 1116982328389730334) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 7896026205547059920926) (lf 97318390292621) (lf 97318390292621)) (node (lf 65426780905495) (lf 747682759690207244) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 9002749776382260445198) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11476787339) (lf 900827140072210486) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574676) (lf 9150593959243499175976) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 141302345490641) (lf 1062934734277804054) (lf 141302345490641) (lf 141302345490641)) (node (lf 9408965512754617893054) (lf 1153029266813255702) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 47832447049751) (lf 139648916504688) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 963865985285799982) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 1130533261996294212) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 9076861025044543668262) (lf 3457327) (lf 3457327))) (node (node (lf 125906229502117) (lf 963870381587218448) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663115) (lf 9150548940839411433544) (lf 1663115) (lf 1663115)) (node (lf 62129856946257) (lf 7231871349203642138632) (lf 62129856946257) (lf 62129856946257)) (node (lf 3277175) (lf 1153051262549065832) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11074084997) (lf 963877533915988008) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810447) (lf 963857189192777758) (lf 61026049810447) (lf 61026049810447)) (node (lf 8120967253) (lf 1130538755796418572) (lf 8120967253) (lf 8120967253)) (node (lf 991351) (lf 8560027921910960783380) (lf 991351) (lf 991351))) (node (node (lf 1171471) (lf 1144021519950659638) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 7379508371979579588652) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990885) (lf 1130517866685792292) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 7674593222366639472676) (lf 3285391) (lf 3285391))) (node (node (lf 100615985488019) (lf 86868935032848) (lf 100615985488019) (lf 100615985488019)) (node (lf 1728707) (lf 8264961099116549947444) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 138005084799046) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 140751448440912) (lf 3178821) (lf 3178821))) (node (node (lf 127005875364007) (lf 1135023662652096528) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845455) (lf 9298276022413756923988) (lf 16040845455) (lf 16040845455)) (node (lf 2007157) (lf 1044909887320539144) (lf 2007157) (lf 2007157)) (lf 3506559))) (node (node (node (lf 4764852231) (lf 1116987276527599660) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 774711502401011752) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827027) (lf 1130485979774369812) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 1098959680724058132) (lf 2089211) (lf 2089211))) (node (node (lf 783713206178758790) (lf 1008922877850550356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516147) (lf 9150539918246993887276) (lf 516147) (lf 516147)) (node (lf 7047258181) (lf 1130531060959739942) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 1153029267752779812) (lf 3457297) (lf 3457297))) (node (node (lf 1302559) (lf 783720896249823248) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 9298122882434240004148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 1130537662458789992) (lf 16040943787) (lf 16040943787)) (node (lf 3178841) (lf 9002947964452679057476) (lf 3178841) (lf 3178841))) (node (node (lf 7046766601) (lf 1144052852273938448) (lf 7046766601) (lf 7046766601)) (node (lf 62127843385361) (lf 1130480481410842632) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104933028021) (lf 792714907673067532) (lf 139104933028021) (lf 139104933028021)) (lf 117653516083216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752982736926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 783713204097630238) (lf 11745468587) (lf 11745468587)) (node (lf 134704470204565) (lf 1130534357481406472) (lf 134704470204565) (lf 134704470204565)) (node (lf 113039213253971785714155574) (lf 9002947933666353479692) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 9740205152083120300036) (lf 963869282075697204) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308953267) (lf 7822320299542938452008) (lf 16308953267) (lf 16308953267)) (node (lf 8523603999) (lf 738675561106538518) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902398014) (lf 7674593214670058078230) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12147925139) (lf 123156241973344) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 7896026214343152943150) (lf 12685058221) (lf 12685058221)) (node (lf 7449944167) (lf 138005085290612) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 140749300875302) (lf 3260709) (lf 3260709))) (node (node (lf 29140078338053) (lf 1144009971319816208) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874249) (lf 9298122883533751631926) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324271) (lf 1152999579059339272) (lf 69826438324271) (lf 69826438324271)) (node (lf 3260777) (lf 140753863868486) (lf 3260777) (lf 3260777)))) (node (node (node (lf 872488965) (lf 1144021518340046878) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 9371765731446508404766) (lf 130304007577741) (lf 130304007577741)) (node (lf 122060220809366) (lf 882790748511567884) (lf 122060220809366) (lf 122060220809366)) (node (lf 135805189939383) (lf 7674728318260832927758) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1155085) (lf 963870386754863158) (lf 1155085) (lf 1155085)) (node (lf 3691405351) (lf 1134999473396514856) (lf 3691405351) (lf 3691405351)) (node (lf 15101305041) (lf 1130538756467507222) (lf 15101305041) (lf 15101305041)) (node (lf 141304224751841) (lf 140747555258390) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10256777044238822162438) (lf 1144050655733727352) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292319) (lf 9150593962542034059310) (lf 12819292319) (lf 12819292319)) (node (lf 1108016365787996326) (lf 1130538759554515012) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3277113) (lf 1044942877501489220) (lf 3277113) (lf 3277113))) (node (node (lf 8412526037914533249156) (lf 1135007169977434128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7315529797) (lf 1135017065582559304) (lf 7315529797) (lf 7315529797)) (node (lf 13577312605488510992464) (lf 1153012773199069192) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3187075) (lf 1153056760107286632) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 1134999476013858856) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 9150593953745941037086) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1549291054145634376) (lf 1130485979371716622) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 991337) (lf 1153011674492731412) (lf 991337) (lf 991337))) (node (node (lf 25840603750411) (lf 963880284506996808) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107989974220062870) (lf 9297969755648862617644) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990887) (lf 1071946881670430756) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 882802294994272292) (lf 3482023) (lf 3482023))) (node (node (lf 1237141) (lf 774711497837576208) (lf 1237141) (lf 1237141)) (node (lf 5704818693) (lf 7822320306140008218676) (lf 5704818693) (lf 5704818693)) (node (lf 128108474212521) (lf 17181925446) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342661) (lf 1108015262517346412) (lf 3342661) (lf 3342661))) (node (node (lf 8486322021408760414342) (lf 1117010363385823248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978771065159822) (lf 9298167937122211463254) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727329169461) (lf 140746615734280) (lf 68727329169461) (lf 68727329169461)) (lf 86865915133968))) (node (node (node (lf 9597689991) (lf 810743594935025710) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651726) (lf 6715398561528040243240) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728715) (lf 1130494775867523092) (lf 1728715) (lf 1728715)) (node (lf 1711436586065756268) (lf 9003056024455457079316) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 44531361882121) (lf 1117009268907638868) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564861) (lf 9150548925446248644652) (lf 1564861) (lf 1564861)) (node (lf 7315693605) (lf 1130537658029604902) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 1098968476817080356) (lf 3293461) (lf 3293461))) (node (node (lf 10551960982613777367054) (lf 954857684640038928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120453701) (lf 9371954894725486215220) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389533805) (lf 1130534364192292972) (lf 8389533805) (lf 8389533805)) (node (lf 3342681) (lf 9076861041537218084932) (lf 3342681) (lf 3342681))) (node (node (lf 97318121824393) (lf 8264898036627138740254) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 1153003977374351372) (lf 139104664461525) (lf 139104664461525)) (lf 123158389325840)))) (node (node (node (node (lf 1335429) (lf 954852741804097566) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 7379508364282998194206) (lf 15772016811) (lf 15772016811)) (node (lf 1098995421161226388) (lf 140747891343368) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672231) (lf 6051198666989325418510) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 13490004101) (lf 98963563118627) (lf 13490004101) (lf 13490004101)) (node (lf 3557187605) (lf 9298059825442386935848) (lf 3557187605) (lf 3557187605)) (node (lf 1827031) (lf 96767426347030) (lf 1827031) (lf 1827031)) (node (lf 141304358953183) (lf 882802294054748182) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14295408773) (lf 1117015865977405536) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 9297978763947629002798) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 17181925552) (lf 7986864231) (lf 7986864231)) (node (lf 3260711) (lf 936839987327451174) (lf 3260711) (lf 3260711))) (node (node (lf 88255274414891845003001860) (lf 963869282075574288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 9298167919530025418806) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485231) (lf 1153003977105915912) (lf 140203773485231) (lf 140203773485231)) (node (lf 3285391) (lf 9003056057440805912656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 810740302842593320) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 9150485867354883948574) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108007568553951382) (lf 1130517865075179532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150697582724241866934) (lf 6124994653782087483412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3020038157) (lf 1008913531129298998) (lf 3020038157) (lf 3020038157)) (node (lf 7986405399) (lf 6641611587432091074604) (lf 7986405399) (lf 7986405399)) (node (lf 843877) (lf 96768030367780) (lf 843877) (lf 843877)) (node (lf 141304291885280) (lf 9003056025554968707094) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12282159251) (lf 756691601501437968) (lf 12282159251) (lf 12282159251)) (node (lf 17114325151) (lf 1135002771931398190) (lf 17114325151) (lf 17114325151)) (node (lf 66527500509225) (lf 114359611818054) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522875) (lf 127555160834118) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120682653817520134) (lf 1008916274136809488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495254455284219972) (lf 963886876006727764) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1990771) (lf 140749300629512) (lf 1990771) (lf 1990771)) (node (lf 3416479) (lf 1153055660864077932) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 810742501865848876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318524510375) (lf 1134993975838375966) (lf 97318524510375) (lf 97318524510375)) (node (lf 1549304248956256328) (lf 137998239318030) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 141303956283625) (lf 1062946279015677972) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9961448981879698046982) (lf 1135017065582231619) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8120623157) (lf 8264961094718503436332) (lf 8120623157) (lf 8120623157)) (node (lf 1925315) (lf 96768164585510) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 1062946280089419812) (lf 3211529) (lf 3211529))) (node (node (lf 10067542152) (lf 900812289282998288) (lf 10067542152) (lf 10067542152)) (node (lf 125908377182341) (lf 9298059832039456702516) (lf 125908377182341) (lf 125908377182341)) (node (lf 1049465172316979368) (lf 1130534362313244752) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260743) (lf 936856480001867844) (lf 3260743) (lf 3260743))) (node (node (lf 22542605918217) (lf 1117015860944044048) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223433) (lf 9372081014206750490710) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028083) (lf 9076734907762302648328) (lf 139104933028083) (lf 139104933028083)) (lf 100066497314832))) (node (node (node (lf 11208351879) (lf 954858784151855150) (lf 11208351879) (lf 11208351879)) (node (lf 97318457409704) (lf 6715425583125804515368) (lf 97318457409704) (lf 97318457409704)) (node (lf 1663131) (lf 85222083837972) (lf 1663131) (lf 1663131)) (node (lf 141304224719069) (lf 6125057705276382412822) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1225023080250834952) (lf 1144030864524427348) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 2056381) (lf 9298167914032467279916) (lf 2056381) (lf 2056381)) (node (lf 15906709733) (lf 138001864065092) (lf 15906709733) (lf 15906709733)) (node (lf 3326231) (lf 8707800041680603316260) (lf 3326231) (lf 3326231))) (node (node (lf 1843359) (lf 1116987273641295888) (lf 1843359) (lf 1843359)) (node (lf 5436416071) (lf 9372062981116543303732) (lf 5436416071) (lf 5436416071)) (node (lf 7315693613) (lf 1108015258960576620) (lf 7315693613) (lf 7315693613)) (node (lf 3318163) (lf 1044949469739221062) (lf 3318163) (lf 3318163))) (node (node (lf 128104984289445) (lf 9371702681051725103134) (lf 128104984289445) (lf 128104984289445)) (node (lf 16309215443) (lf 1130494775062216712) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618513108) (lf 792724803277864972) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 13087146000)))) (node (node (node (node (lf 1335431) (lf 1008913529518686238) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 9150395795362336374814) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839151127) (lf 698139315498287116) (lf 5839151127) (lf 5839151127)) (node (lf 136905775440055) (lf 7231862345302922264590) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1006739467) (lf 1135006073083625524) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 9298113868637915480104) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826975) (lf 137998776188950) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106334) (lf 140749300744214) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1237015) (lf 1144037463741677664) (lf 1237015) (lf 1237015)) (node (lf 1040447) (lf 9371846805035894243374) (lf 1040447) (lf 1040447)) (node (lf 7986798631) (lf 1130517868833275972) (lf 7986798631) (lf 7986798631)) (node (lf 3391789) (lf 1153035864956862502) (lf 3391789) (lf 3391789))) (node (node (lf 125905692598437) (lf 1135006070465789968) (lf 125905692598437) (lf 125905692598437)) (node (lf 127556839309448) (lf 9372062982216054931510) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040911023) (lf 738665110377365512) (lf 16040911023) (lf 16040911023)) (node (lf 3195253) (lf 1153051260938453072) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4630683653) (lf 954855490918711336) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 954849989938020382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510272585) (lf 1130533258238197772) (lf 6510272585) (lf 6510272585)) (node (lf 8121147509) (lf 792723704303091732) (lf 8121147509) (lf 8121147509))) (node (node (lf 94567463469188) (lf 1116999922186387510) (lf 94567463469188) (lf 94567463469188)) (node (lf 135801968418983) (lf 783720900679024684) (lf 135801968418983) (lf 135801968418983)) (node (lf 843811) (lf 90170355925028) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 1153055655092715542) (lf 3195139) (lf 3195139))) (node (node (lf 14429708439) (lf 819741997224149008) (lf 14429708439) (lf 14429708439)) (node (lf 614467) (lf 9372080992216517935150) (lf 614467) (lf 614467)) (node (lf 108807751456828358694338600) (lf 129752774836294) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473729) (lf 17181311046) (lf 3473729) (lf 3473729))) (node (node (lf 127005338443943) (lf 1144024264971190288) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040730827) (lf 9298167936022699835476) (lf 16040730827) (lf 16040730827)) (node (lf 16577880275) (lf 9002893888271801679880) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 2617319431) (lf 963864889196724268) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 9372080983420424912926) (lf 131403519221927) (lf 131403519221927)) (node (lf 1810643) (lf 1130533258372415502) (lf 1810643) (lf 1810643)) (node (lf 140754200461544) (lf 7674728321559367811092) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 96217938911367) (lf 963886879429279828) (lf 96217938911367) (lf 96217938911367)) (node (lf 434217) (lf 9371846803936382615596) (lf 434217) (lf 434217)) (node (lf 8929278100447367282850) (lf 91269867552806) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162383) (lf 140749300858916) (lf 3162383) (lf 3162383))) (node (node (lf 19059081228) (lf 92366493253648) (lf 19059081228) (lf 19059081228)) (node (lf 8412670170696942895236) (lf 9150539922645040398388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 1062977065811017832) (lf 7449976939) (lf 7449976939)) (node (lf 3457357) (lf 1107993268392083524) (lf 3457357) (lf 3457357))) (node (node (lf 57727112241161) (lf 138546787516432) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223377) (lf 9372063005305799114848) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576181) (lf 1153051256106614792) (lf 139104664576181) (lf 139104664576181)) (lf 116559171977232))) (node (node (node (lf 22541129293831) (lf 1135002771931029550) (lf 22541129293831) (lf 22541129293831)) (node (lf 1466419) (lf 8264952085320225423400) (lf 1466419) (lf 1466419)) (node (lf 16980353237) (lf 1130531059751780372) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131196) (lf 7674584207470803320854) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013723795) (lf 117660831318102) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 6715425586424339398702) (lf 2056383) (lf 2056383)) (node (lf 16443613413) (lf 138002669371472) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 1153035864822644772) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 819750793317302288) (lf 319523) (lf 319523)) (node (lf 4899528713) (lf 900819988549009462) (lf 4899528713) (lf 4899528713)) (node (lf 138554371817700) (lf 1108016360619688046) (lf 138554371817700) (lf 138554371817700)) (node (lf 3490145) (lf 1107999865461932102) (lf 3490145) (lf 3490145))) (node (node (lf 1044931881915957412) (lf 8264916051025648255006) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7852433477) (lf 1130511267736879112) (lf 7852433477) (lf 7852433477)) (node (lf 9298262528114529304756) (lf 882782497476739084) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 138546787147792))))) (node (node (node (node (node (lf 155653) (lf 774708756708950046) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 7379481342685233922078) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 1130531058946473992) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 1044912086343794700) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 79791760605864921497911300) (lf 954862082686738484) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12148170899) (lf 7379517376979811090472) (lf 12148170899) (lf 12148170899)) (node (lf 6510338079) (lf 1130537656821645332) (lf 6510338079) (lf 6510338079)) (node (lf 69826975227999) (lf 1153011674626949142) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3556941843) (lf 1135024766928781398) (lf 3556941843) (lf 3556941843)) (node (lf 2056363) (lf 9297969756748374245422) (lf 2056363) (lf 2056363)) (node (lf 15369543845) (lf 130853696135278) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 1153055656032239652) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 95665028186128) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 9150539923744552026166) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554371768492) (lf 792710509358055432) (lf 138554371768492) (lf 138554371768492)) (node (lf 3309923) (lf 140753058463814) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1335443) (lf 1134996726899245086) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 8264961087021922041886) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038389123694614) (lf 1130494775330652172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323415) (lf 9076536752677232869390) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13624270987) (lf 954863187500105782) (lf 13624270987) (lf 13624270987)) (node (lf 1098977826827436180) (lf 9298167911833444024360) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101321425) (lf 1130533258909286422) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002361) (lf 936831191234428950) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10256632915856606773254) (lf 139646433361987) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8523341871) (lf 9298122879135705120814) (lf 8523341871) (lf 8523341871)) (node (lf 16577847527) (lf 1071964473856475204) (lf 16577847527) (lf 16577847527)) (node (lf 3424567) (lf 1153055656166457382) (lf 3424567) (lf 3424567))) (node (node (lf 6641602578041397330052) (lf 1008906378532012048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772246155) (lf 9298122893429356281928) (lf 15772246155) (lf 15772246155)) (node (lf 62129856913489) (lf 747672309632122888) (lf 62129856913489) (lf 62129856913489)) (node (lf 3309943) (lf 1153052362060709992) (lf 3309943) (lf 3309943)))) (node (node (node (lf 13221568645) (lf 1008898686447255592) (lf 13221568645) (lf 13221568645)) (node (lf 34637770711055) (lf 9298122870339612098590) (lf 34637770711055) (lf 34637770711055)) (node (lf 8120868937) (lf 140747891376140) (lf 8120868937) (lf 8120868937)) (node (lf 8121131113) (lf 8707601874500905631764) (lf 8121131113) (lf 8121131113))) (node (node (lf 17043571204107) (lf 954873083104755784) (lf 17043571204107) (lf 17043571204107)) (node (lf 1107989974220161190) (lf 7822230229749414133804) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876163) (lf 1044925283906158628) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488007) (lf 1116979577059786768) (lf 100615985488007) (lf 100615985488007)) (node (lf 1613893) (lf 819754095744565300) (lf 1613893) (lf 1613893)) (node (lf 128108608430249) (lf 138005219033158) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195205) (lf 1099005864239333480) (lf 3195205) (lf 3195205))) (node (node (lf 6715398561535624495238) (lf 1144030862041055248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130856783577290) (lf 9372062998708729348180) (lf 130856783577290) (lf 130856783577290)) (node (lf 68727597867093) (lf 1062924286098456584) (lf 68727597867093) (lf 68727597867093)) (lf 3539327))) (node (node (node (lf 2617434119) (lf 1135001675037114412) (lf 2617434119) (lf 2617434119)) (node (lf 7010555477762724118670) (lf 9150359772062875484200) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1827019) (lf 738675560972320788) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 140747421040660) (lf 2056435) (lf 2056435))) (node (node (lf 9346855575561) (lf 116555749425219) (lf 9346855575561) (lf 9346855575561)) (node (lf 516139) (lf 9298113870836938735660) (lf 516139) (lf 516139)) (node (lf 7047258149) (lf 1062940781927301158) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 936838887815823396) (lf 3522833) (lf 3522833))) (node (node (lf 1288063580368977934) (lf 810742494416699408) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 98531217821732469624815622) (lf 1008905280094470196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 1130538761970434152) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211609) (lf 1153035866970128452) (lf 3211609) (lf 3211609))) (node (node (lf 97318121824421) (lf 6641584558137745408030) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192721) (lf 698139315229851656) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641205973) (lf 8707529812508821061644) (lf 136905641205973) (lf 136905641205973)) (lf 117660831105040)))) (node (node (node (node (lf 1106053) (lf 900809546275553310) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 9297942726354516951070) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269653364932) (lf 1130537656016338952) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672243) (lf 9076734909961325903884) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11342520455) (lf 963877534721294388) (lf 11342520455) (lf 11342520455)) (node (lf 8929043885775664726162) (lf 7896107275837910876200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101321431) (lf 1130493676490096662) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 8560036930209727168534) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14295408787) (lf 123152819290179) (lf 14295408787) (lf 14295408787)) (node (lf 16980091061) (lf 8264961095818015064110) (lf 16980091061) (lf 16980091061)) (node (lf 7986815079) (lf 135251742646390) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 882796791127900198) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 819754091852234768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028745) (lf 9371909859828724056118) (lf 7047028745) (lf 7047028745)) (node (lf 69826438291503) (lf 1153002877594271752) (lf 69826438291503) (lf 69826438291503)) (node (lf 3309929) (lf 140753998102598) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 774711505823563816) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 7896107270340352737310) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951382) (lf 1130511268005314572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968363734) (lf 9076861011850404134926) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1140957195) (lf 963870381587324982) (lf 1140957195) (lf 1140957195)) (node (lf 4228309031) (lf 1144006672785473576) (lf 4228309031) (lf 4228309031)) (node (lf 17248821469) (lf 140754333909014) (lf 17248821469) (lf 17248821469)) (node (lf 1157564759124410592) (lf 8560226081394077073430) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10256777044239291965446) (lf 1144050657881211000) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325175) (lf 9298167915131978907694) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 140750642962500) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 1062957276011003972) (lf 3359035) (lf 3359035))) (node (node (lf 8412526040113556504708) (lf 1144014369366392848) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436383245) (lf 1144024264971518024) (lf 5436383245) (lf 5436383245)) (node (lf 1657386792662171728) (lf 882802293115224072) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3219847) (lf 9076870070726705397868) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 1135014319756378152) (lf 11074183301) (lf 11074183301)) (node (lf 11142328842320922066958) (lf 9298167906335885885470) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1549304248956272724) (lf 1130494775464869902) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141303956300021) (lf 747678906701889556) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 25840603750407) (lf 109958679560259) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653868811560468630) (lf 9371756731943835041836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 1130537657895387172) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 96768029671460) (lf 3514795) (lf 3514795))) (node (node (lf 10134659209) (lf 783718697226534928) (lf 10134659209) (lf 10134659209)) (node (lf 97926681115941660810297348) (lf 7896107282434980642868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835670185) (lf 1130531063778312272) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162439) (lf 140753327489132) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707295297670) (lf 1135024762163740688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130856783577230) (lf 9371954913417183887446) (lf 130856783577230) (lf 130856783577230)) (node (lf 112434676557187077582258228) (lf 8560226073697495678984) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 107212987154448))) (node (node (node (lf 10134560903) (lf 819750800632234030) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 7379481348182792060968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2056403) (lf 96767426330644) (lf 2056403) (lf 2056403)) (node (lf 208915598884980) (lf 1153049057888632852) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1224988445433233416) (lf 1135023665269669972) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1548467) (lf 9298122878036193493036) (lf 1548467) (lf 1548467)) (node (lf 7852564549) (lf 1130538757541249062) (lf 7852564549) (lf 7852564549)) (node (lf 3162391) (lf 1107975676206039076) (lf 3162391) (lf 3162391))) (node (node (lf 10671546511) (lf 963864884028997648) (lf 10671546511) (lf 10671546511)) (node (lf 4899528773) (lf 1116991671688364084) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930605) (lf 1099008061853302892) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359067) (lf 1153051260133146692) (lf 3359067) (lf 3359067))) (node (node (lf 128104984289447) (lf 756691606333358110) (lf 128104984289447) (lf 128104984289447)) (node (lf 14430150867) (lf 738675560167014408) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 792723703766220812) (lf 139104664461493) (lf 139104664461493)) (lf 7516479504)))) (node (node (node (node (lf 1597573) (lf 954870333990141982) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 7822230222052832739358) (lf 15771984011) (lf 15771984011)) (node (lf 9003002017000365523092) (lf 140746616168456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672215) (lf 6051207674188580175886) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 13490266249) (lf 98966986162228) (lf 13490266249) (lf 13490266249)) (node (lf 3557072917) (lf 9371846801737359360040) (lf 3557072917) (lf 3557072917)) (node (lf 17114587351) (lf 138000521674774) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953151) (lf 96767090147350) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14295670933) (lf 1135030262339436640) (lf 14295670933) (lf 14295670933)) (node (lf 516151) (lf 9371765740242601426990) (lf 516151) (lf 516151)) (node (lf 7449927751) (lf 107762541969476) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 1044926379994955814) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414894044026257412) (lf 1008905279020367888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035209) (lf 9371954895824997842998) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943791) (lf 6125057697579801018376) (lf 16040943791) (lf 16040943791)) (node (lf 3408241) (lf 1153049061915164752) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483134469) (lf 819747502097350696) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 9298059819944828796958) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510272597) (lf 1044920335097200652) (lf 6510272597) (lf 6510272597)) (node (lf 9372063017957162926262) (lf 792716007721582612) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 368653) (lf 100066497790006) (lf 368653) (lf 368653)) (node (lf 65424633258007) (lf 6715398563727063498796) (lf 65424633258007) (lf 65424633258007)) (node (lf 942181) (lf 138000521789476) (lf 942181) (lf 942181)) (node (lf 141304291852512) (lf 1153049058022850582) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 14429642899) (lf 774706000279355408) (lf 14429642899) (lf 14429642899)) (node (lf 2621502) (lf 1144009971320356910) (lf 2621502) (lf 2621502)) (node (lf 108807751488355205487820872) (lf 138002668585030) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 129754184122438) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952352403462) (lf 109958679560208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061718728716) (lf 9150548947436481200212) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7986913395) (lf 882780298453483528) (lf 7986913395) (lf 7986913395)) (lf 3473789))) (node (node (node (lf 1105927) (lf 819749701120606252) (lf 1105927) (lf 1105927)) (node (lf 131403519221931) (lf 1144001175227334686) (lf 131403519221931) (lf 131403519221931)) (node (lf 778315) (lf 1044920335231418382) (lf 778315) (lf 778315)) (node (lf 140754200477940) (lf 1098975076034707476) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 96217938911371) (lf 1135017070347386952) (lf 96217938911371) (lf 96217938911371)) (node (lf 450601) (lf 7822320301741961707564) (lf 450601) (lf 450601)) (node (lf 1925283) (lf 138000521805862) (lf 1925283) (lf 1925283)) (node (lf 3260681) (lf 1071953479344177188) (lf 3260681) (lf 3260681))) (node (node (lf 1302683) (lf 954855485616750608) (lf 1302683) (lf 1302683)) (node (lf 1026937276696404162) (lf 9371846808334429126708) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9150634525732254580904) (lf 1130537660848177232) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293511) (lf 1044942872669372484) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241189) (lf 1135030259721961488) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965257) (lf 1117015860944175200) (lf 7583965257) (lf 7583965257)) (node (lf 136905641320661) (lf 1153035862943596552) (lf 136905641320661) (lf 136905641320661)) (lf 109955994902544))) (node (node (node (lf 11208417415) (lf 963865983540813870) (lf 11208417415) (lf 11208417415)) (node (lf 11879694508) (lf 7379508369780556333096) (lf 11879694508) (lf 11879694508)) (node (lf 9224371956932425629850) (lf 137998641971220) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664527069) (lf 792723704437309462) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1543675923) (lf 1144030866671910996) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 9371954890327439704108) (lf 1564851) (lf 1564851)) (node (lf 16443580645) (lf 11812429894) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 8781587017975575740452) (lf 3375389) (lf 3375389))) (node (node (lf 1835166) (lf 1135001672419213328) (lf 1835166) (lf 1835166)) (node (lf 57729796874311) (lf 7822320307239519846454) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389500973) (lf 1130538762238869612) (lf 8389500973) (lf 8389500973)) (node (lf 3375457) (lf 1062963868517138502) (lf 3375457) (lf 3375457))) (node (node (lf 128104447385737) (lf 7379472335485979164702) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430134419) (lf 96767426232328) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513076) (lf 96766419058700) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 136350381572112)))) (node (node (node (node (lf 1597575) (lf 89620801781790) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 9297969747952281223198) (lf 59926403915789) (lf 59926403915789)) (node (lf 7986667591) (lf 1130484879725854732) (lf 7986667591) (lf 7986667591)) (node (lf 136905775308983) (lf 738668408912248846) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9597722763) (lf 1135014320561684532) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 963862686750916648) (lf 134702322458773) (lf 134702322458773)) (node (lf 17114587295) (lf 1130517865746268182) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106302) (lf 882787995034877974) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 30238650327059) (lf 136350381572208) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309039) (lf 954858786031042606) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 1044942876092203076) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 8781695105466144456742) (lf 3457325) (lf 3457325))) (node (node (lf 99517145063557) (lf 1144013269854748688) (lf 99517145063557) (lf 99517145063557)) (node (lf 127557309112456) (lf 7896161336625625464904) (lf 127557309112456) (lf 127557309112456)) (node (lf 17114718383) (lf 7674584199774221926408) (lf 17114718383) (lf 17114718383)) (node (lf 3277173) (lf 1153052360450097232) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630814725) (lf 954855485616971816) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 9150539910550412492830) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120967255) (lf 1071941932861472780) (lf 8120967255) (lf 8120967255)) (node (lf 8121147509) (lf 7231862348601457147924) (lf 8121147509) (lf 8121147509))) (node (node (lf 11543879818) (lf 1135007172595253302) (lf 11543879818) (lf 11543879818)) (node (lf 135801968418967) (lf 9150368781461153497132) (lf 135801968418967) (lf 135801968418967)) (node (lf 106994141370981130044981282) (lf 137999715713060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 792724804888477732) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 900806791724777488) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 7379517383576880857140) (lf 680003) (lf 680003)) (node (lf 108807751488355205487591464) (lf 138004547862598) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506497) (lf 1044949474571255888) (lf 3506497) (lf 3506497))) (node (node (lf 100616656707719) (lf 963886874261880848) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027415695) (lf 1117009263874408532) (lf 14027415695) (lf 14027415695)) (node (lf 16577880243) (lf 9076680864566774104072) (lf 16577880243) (lf 16577880243)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 963864884029186092) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 6715389554328785485864) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810635) (lf 1071941932995690510) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 8560172037099036901396) (lf 1024123) (lf 1024123))) (node (node (lf 10671480967) (lf 963886874261880899) (lf 10671480967) (lf 10671480967)) (node (lf 991285) (lf 7896161321232462676012) (lf 991285) (lf 991285)) (node (lf 1876069) (lf 137999849930790) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 882795691616272420) (lf 3211535) (lf 3211535))) (node (node (lf 2326548) (lf 1116985074618007568) (lf 2326548) (lf 2326548)) (node (lf 1026937276495052932) (lf 9298113875234985246772) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 1130533264412213352) (lf 16040960235) (lf 16040960235)) (node (lf 3490125) (lf 140750642266180) (lf 3490125) (lf 3490125))) (node (node (lf 2751766537) (lf 139646433361936) (lf 2751766537) (lf 2751766537)) (node (lf 7583965201) (lf 9372081019704308629600) (lf 7583965201) (lf 7583965201)) (node (lf 134706483601589) (lf 1153055654153191432) (lf 134706483601589) (lf 134706483601589)) (lf 116553870237712))) (node (node (node (lf 40133315338245) (lf 1144009973803499566) (lf 40133315338245) (lf 40133315338245)) (node (lf 3691421747) (lf 810740299420041256) (lf 3691421747) (lf 3691421747)) (node (lf 138553499295956) (lf 1062934734143586324) (lf 138553499295956) (lf 138553499295956)) (node (lf 9445872513900345000124) (lf 8560027923010472411158) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161207443) (lf 1117010366271782998) (lf 14161207443) (lf 14161207443)) (node (lf 1466539) (lf 7379508373079091216430) (lf 1466539) (lf 1466539)) (node (lf 15906676933) (lf 127555161251944) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 9003056033251550101540) (lf 3522845) (lf 3522845))) (node (node (lf 352291) (lf 900815587817930768) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 9150485880549023481910) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 1130538762373087342) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3514795) (lf 140751447654470) (lf 3514795) (lf 3514795))) (node (node (lf 8560081976655523119240) (lf 774706004842872862) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5704818709) (lf 85221278531592) (lf 5704818709) (lf 5704818709)) (node (lf 9298276040562678857908) (lf 7674728317161321299980) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 138551552344080))))) (node (node (node (node (node (lf 155655) (lf 783715955963707422) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 7895990176750040891422) (lf 3154485291) (lf 3154485291)) (node (lf 134705007206597) (lf 1062934733338279944) (lf 134705007206597) (lf 134705007206597)) (node (lf 113039213253971786519461942) (lf 8560226075896518934540) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 9740205152082650513412) (lf 954870335466537012) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 8264961092519480180776) (lf 16308936883) (lf 16308936883)) (node (lf 8523604055) (lf 1130538756333289492) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227967) (lf 792724803948953622) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5704687637) (lf 1144031964036055126) (lf 5704687637) (lf 5704687637)) (node (lf 2056347) (lf 9371756733043346669614) (lf 2056347) (lf 2056347)) (node (lf 9003074085041038983332) (lf 138004682637422) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178789) (lf 1044931881714122790) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 1116988373152940048) (lf 1466531) (lf 1466531)) (node (lf 7047094345) (lf 9371900852629469298742) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 1152998479547695112) (lf 1957999) (lf 1957999)) (node (lf 3178857) (lf 1108015258624950342) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7158066364012550996100) (lf 1135014319085289502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 819742001116659742) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804116164759) (lf 96767426265100) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323383) (lf 936845489046421518) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13624500363) (lf 954863182198366262) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319459988) (lf 9371954888128416448552) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 17248821471) (lf 1130534358420930582) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002337) (lf 1044917583901933590) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10256777031044682629126) (lf 1135043456478969976) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523341855) (lf 9371909855430677545006) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015)) (node (lf 3178809) (lf 107763951255620) (lf 3178809) (lf 3178809))) (node (node (lf 8412526040113757855906) (lf 100063074762768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7315529803) (lf 9150593976835685220424) (lf 7315529803) (lf 7315529803)) (node (lf 62129722695761) (lf 7674593206973476683784) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342711) (lf 9076897090125446414440) (lf 3342711) (lf 3342711)))) (node (node (node (lf 10000375941) (lf 1008913530189774888) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 9371909846634584522782) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120967241) (lf 140754333827084) (lf 8120967241) (lf 8120967241)) (node (lf 8121131113) (lf 9002749779680795328532) (lf 8121131113) (lf 8121131113))) (node (node (lf 17043571204103) (lf 954873077803057219) (lf 17043571204103) (lf 17043571204103)) (node (lf 1107989974220161174) (lf 8264952087519248678956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876131) (lf 1130531060825522212) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 8707610890496253411364) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 1134993975837704208) (lf 118209782210711) (lf 118209782210711)) (node (lf 5704851525) (lf 9150404814656219037748) (lf 5704851525) (lf 5704851525)) (node (lf 136904835899593) (lf 17181139014) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 140753059053672) (lf 3260741) (lf 3260741))) (node (node (lf 8486322024707362447522) (lf 1008923970718318608) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 122059750981774) (lf 1008923971792142422) (lf 122059750981774) (lf 122059750981774)) (node (lf 68727597867061) (lf 1098953083654291464) (lf 68727597867061) (lf 68727597867061)) (lf 98966985793588))) (node (node (node (lf 4764917767) (lf 1144008874291871788) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 9297933724652820332584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2056415) (lf 1130493676355878932) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 9002947938064399990804) (lf 2056427) (lf 2056427))) (node (node (lf 44531361898509) (lf 116561319690324) (lf 44531361898509) (lf 44531361898509)) (node (lf 417835) (lf 9371900847131911159852) (lf 417835) (lf 417835)) (node (lf 7852630117) (lf 1130533259983028262) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 1044925280483328036) (lf 3195157) (lf 3195157))) (node (node (lf 1288081174635470870) (lf 819749693805658128) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12027736550504384708614) (lf 9150593965840568942644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613)) (node (lf 3277145) (lf 9003056050843736145988) (lf 3277145) (lf 3277145))) (node (node (lf 92919941079177) (lf 6715371534432717832222) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206729) (lf 1130484879457419272) (lf 15101206729) (lf 15101206729)) (node (lf 136905641205941) (lf 6051207673089068548108) (lf 136905641205941) (lf 136905641205941)) (lf 123156241842192)))) (node (node (node (node (lf 1138821) (lf 900806791725080606) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 9371729702649489375262) (lf 15772000427) (lf 15772000427)) (node (lf 990909030104334484) (lf 1107970729612066824) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538391) (lf 9076861010750892507148) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 13490004103) (lf 1008905283517022260) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 900812291967615016) (lf 1482805) (lf 1482805)) (node (lf 1843423) (lf 747682760361295894) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 8707610882799672016918) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 117110136283283) (lf 123158389456992) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 819750797209681966) (lf 16980091053) (lf 16980091053)) (node (lf 7047274567) (lf 138005219508342) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 7674728331454972461094) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044227608610) (lf 900818886352863248) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107132035269) (lf 1008906379606097974) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503521126143666995246) (lf 6124994647185017716744) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3342697) (lf 8707908152260916215888) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 783718705078321192) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 8265042151815214858270) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254360342678) (lf 137998105100300) (lf 135254360342678) (lf 135254360342678)) (node (lf 9372063017957968363702) (lf 1153051256509267982) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3020038157) (lf 963877534855512118) (lf 3020038157) (lf 3020038157)) (node (lf 3691307031) (lf 9298275998224501112872) (lf 3691307031) (lf 3691307031)) (node (lf 17248821457) (lf 747687708499165220) (lf 17248821457) (lf 17248821457)) (node (lf 141304291885304) (lf 9076734915458884042774) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 84023517546408279781031942) (lf 1144052854756982908) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226783) (lf 9371954891426951331886) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642313) (lf 140750642700356) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 140750643134532) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 954873077803057168) (lf 1368103) (lf 1368103)) (node (lf 7315529741) (lf 9372062992111659581512) (lf 7315529741) (lf 7315529741)) (node (lf 1657386792662138960) (lf 96766150623240) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3375485) (lf 1153052362329145452) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 1144006675268616232) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 9371954882630858309662) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549304248285167688) (lf 96767426281486) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 136905775554793) (lf 8560036929110215540756) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9961376916589078724614) (lf 1117002669690388552) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 450613) (lf 7822239236948668891180) (lf 450613) (lf 450613)) (node (lf 1892515) (lf 1130538757407031332) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 936845490522816548) (lf 3547567) (lf 3547567))) (node (node (lf 1237129) (lf 810740295393411088) (lf 1237129) (lf 1237129)) (node (lf 125908377215173) (lf 900818889037381684) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129425608) (lf 1062963871671484496) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211591) (lf 140753864360052) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 1144031961552699408) (lf 1384489) (lf 1384489)) (node (lf 130856783528078) (lf 1135024762163953750) (lf 130856783528078) (lf 130856783528078)) (node (lf 112434528969722038816768052) (lf 8707800026287440527368) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 92369915805712))) (node (node (node (lf 11208302727) (lf 819750794189783086) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 8264925063722461151272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728667) (lf 138000521658388) (lf 1728667) (lf 1728667)) (node (lf 208915598884972) (lf 9076861015148939018260) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1225023080250851340) (lf 1135023662652096579) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1548459) (lf 1008900882047959084) (lf 1548459) (lf 1548459)) (node (lf 7852564517) (lf 140754334040102) (lf 7852564517) (lf 7852564517)) (node (lf 3277079) (lf 140748494782500) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 1008900880973791248) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1135006070466281524) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194605) (lf 1130537662727225452) (lf 7584194605) (lf 7584194605)) (node (lf 3391835) (lf 1153055658179723332) (lf 3391835) (lf 3391835))) (node (node (lf 128104447402121) (lf 9150341752166807830558) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309199059) (lf 1130493675550572552) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 738667309400621068) (lf 139104664330421) (lf 139104664330421)) (lf 10939662352)))) (node (node (node (node (lf 1138823) (lf 963859941058854942) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 8264952079822667284510) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098999269653250196) (lf 140754333794312) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672183) (lf 6125057700878335901710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 900812293645844612) (lf 107214464221236) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852171301) (lf 7896161319033439420456) (lf 7852171301) (lf 7852171301)) (node (lf 14967038111) (lf 882790749182656534) (lf 14967038111) (lf 14967038111)) (node (lf 141304358887615) (lf 936845489583292438) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 117110136283269) (lf 1135030264486920288) (lf 117110136283269) (lf 117110136283269)) (node (lf 516143) (lf 7896107279136445759534) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 138001863196740) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 140748629000230) (lf 3326247) (lf 3326247))) (node (node (lf 99517413531813) (lf 98963563118608) (lf 99517413531813) (lf 99517413531813)) (node (lf 127557309112516) (lf 1135007169977909302) (lf 127557309112516) (lf 127557309112516)) (node (lf 17114718439) (lf 792723703497785352) (lf 17114718439) (lf 17114718439)) (node (lf 3457393) (lf 9003074071839315427408) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 900812295390167080) (lf 4630618117) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 9371846796239801221150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167561) (lf 1130531059214909452) (lf 5839167561) (lf 5839167561)) (node (lf 9372058511608756486326) (lf 9002686729286012026900) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 94567463469188) (lf 107214598438966) (lf 94567463469188) (lf 94567463469188)) (node (lf 65424633159703) (lf 7822203208151649861676) (lf 65424633159703) (lf 65424633159703)) (node (lf 827427) (lf 882795697320525860) (lf 827427) (lf 827427)) (node (lf 141304157634784) (lf 9076861016248450646038) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 10671546503) (lf 783713199668314128) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 9298276001523035996206) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 127553751547974) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375425) (lf 134152230699078) (lf 3375425) (lf 3375425))) (node (node (lf 100617059377319) (lf 1117002666804314128) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495254455284219916) (lf 9371909876321398472788) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 16577896691) (lf 7674728314962298044424) (lf 16577896691) (lf 16577896691)) (lf 3506557))) (node (node (node (lf 1006706695) (lf 900814494413422636) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155303) (lf 9298275992726942973982) (lf 105015240155303) (lf 105015240155303)) (node (lf 1558312547588390986) (lf 1130531059349127182) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 136905708437736) (lf 140749300727828) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671480971) (lf 1144024264971190339) (lf 10671480971) (lf 10671480971)) (node (lf 991287) (lf 900814490990870572) (lf 991287) (lf 991287)) (node (lf 1990851) (lf 882796796832153638) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 1098975077108449316) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 963862685005709328) (lf 1269907) (lf 1269907)) (node (lf 954873085387358340) (lf 8265096207105371308084) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1117020816129196200) (lf 1130538760359821392) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342663) (lf 1062957271447289924) (lf 3342663) (lf 3342663))) (node (node (lf 2751782921) (lf 1144037459110920208) (lf 2751782921) (lf 2751782921)) (node (lf 5436416017) (lf 1144037459111051360) (lf 5436416017) (lf 5436416017)) (node (lf 136905641320629) (lf 1153049057083326472) (lf 136905641320629) (lf 136905641320629)) (lf 109962102112272))) (node (node (node (lf 747680011046158471) (lf 1008913530592428078) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11879694504) (lf 7822230227550390878248) (lf 11879694504) (lf 11879694504)) (node (lf 15101305045) (lf 1130517865612050452) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527037) (lf 7231862349700968775702) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 1144008871808729132) (lf 1564843) (lf 1564843)) (node (lf 15638241477) (lf 16845766726) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 9002947946860493013028) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 1144008871808172048) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 7896107283534492270646) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639725) (lf 140754334613612) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408225) (lf 1071971067906097222) (lf 3408225) (lf 3408225))) (node (node (lf 128104984289417) (lf 7822194193255813709854) (lf 128104984289417) (lf 128104984289417)) (node (lf 8929188018558074372242) (lf 138000521560072) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618382004) (lf 936845488912203788) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 136347495456784)))) (node (node (node (node (lf 1204363) (lf 86868935335966) (lf 1204363) (lf 1204363)) (node (lf 1351104630041640972) (lf 9371756724247253647390) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839052823) (lf 738675560435449868) (lf 5839052823) (lf 5839052823)) (node (lf 140204310421719) (lf 7674584203072756809742) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11476770955) (lf 1144013272338382900) (lf 11476770955) (lf 11476770955)) (node (lf 846776247694688404) (lf 9150548923247225389096) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1843297) (lf 1044920335768289302) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 7674728322658879438870) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47830836371475) (lf 136347495825475) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309023) (lf 9150539919346505515054) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 1130531062973005892) (lf 16040927463) (lf 16040927463)) (node (lf 3522861) (lf 9003056034351061729318) (lf 3522861) (lf 3522861))) (node (node (lf 125906229469349) (lf 900819985864507408) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249731208) (lf 9150539933640156676168) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144045712696983726) (lf 8560027915313891016712) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342709) (lf 1153055658985029712) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9463472261) (lf 954870334661230632) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 9298113863140357341214) (lf 1433647) (lf 1433647)) (node (lf 8120885321) (lf 1130534357749841932) (lf 8120885321) (lf 8120885321)) (node (lf 8121147497) (lf 738671707447132180) (lf 8121147497) (lf 8121147497))) (node (node (lf 94567463469188) (lf 1135014320695902262) (lf 94567463469188) (lf 94567463469188)) (node (lf 135802505322663) (lf 9297942734051098345516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892581) (lf 936838892849070116) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 7231871364596804927524) (lf 3227907) (lf 3227907))) (node (node (lf 14429642887) (lf 954849988058529808) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 7822239241346715402292) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205353373736) (lf 130852286480454) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522881) (lf 1062963873080770640) (lf 3522881) (lf 3522881))) (node (node (lf 127005875314855) (lf 116555749425168) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040730767) (lf 1135023662652325972) (lf 16040730767) (lf 16040730767)) (node (lf 16309182643) (lf 1153029265873731592) (lf 16309182643) (lf 16309182643)) (lf 3408255))) (node (node (node (lf 1543626759) (lf 1008900885470511148) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 7379472340983537303592) (lf 96218744414351) (lf 96218744414351)) (node (lf 2056413) (lf 1130534357884059662) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 1153029266679037972) (lf 1040507) (lf 1040507))) (node (node (lf 11745222791) (lf 963886881576763476) (lf 11745222791) (lf 11745222791)) (node (lf 991273) (lf 8265096202707324796972) (lf 991273) (lf 991273)) (node (lf 7315726437) (lf 1130517866820010022) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 7674728330355460833316) (lf 3244303) (lf 3244303))) (node (node (lf 2326540) (lf 1134999473395925008) (lf 2326540) (lf 2326540)) (node (lf 12027736550504451858498) (lf 8265105214304626065460) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726091) (lf 1071984265065775208) (lf 15906726091) (lf 15906726091)) (node (lf 3539277) (lf 8560226106682844512324) (lf 3539277) (lf 3539277))) (node (node (lf 7046766629) (lf 1135043453861691408) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192777) (lf 1135043453861691504) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104933028069) (lf 1153056753664835592) (lf 139104933028069) (lf 139104933028069)) (lf 116561319460880))) (node (node (node (lf 40134926016521) (lf 819754099167117364) (lf 40134926016521) (lf 40134926016521)) (node (lf 3557187603) (lf 9150395800859894513704) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 1130533258775068692) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 8707601875600417259542) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161436819) (lf 1117010368419266646) (lf 14161436819) (lf 14161436819)) (node (lf 1466523) (lf 8264952088618760306734) (lf 1466523) (lf 1466523)) (node (lf 15906676901) (lf 138004279984232) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 1153049058962374692) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 954858784151683088) (lf 417827) (lf 417827)) (node (lf 5436416069) (lf 9298059833138968330294) (lf 5436416069) (lf 5436416069)) (node (lf 130307833233580) (lf 1130538762775740532) (lf 130307833233580) (lf 130307833233580)) (node (lf 3539297) (lf 1062977062656868422) (lf 3539297) (lf 3539297))) (node (node (lf 1044928033423917192) (lf 9150359766565317345310) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7852433429) (lf 137997836664840) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 8560172032700990390284) (lf 2023543) (lf 2023543)) (lf 139648916504592))))))
set_option maxRecDepth 524288 in
private def p32369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd82895c25b209d43fe02781529e2701548958d9d00da01bc0358ee51cf63b0c7898e1f06f207640bd8339083e0d943aa87730e2a1e340d8853b048e18e487f512b83c60e34895478f8f1e1c5a877c71121dd43fe77a90ff1df544c628882af0c9643bc84c9126a25744ac772850f00aa44be88a8086a25b1eac3688086a2573b940168e410a1e0ce402a864b21be1e1c3d5874d06ca107c0a58e7a845308a41118308a2531dcc38a50ff82f606cc87f81b105523be411f85250d224304268859e9de7003400b84df1de608ac05d512789be14ea892d11f0a75448e29d9121a15a447e8448786a23b00b40a58e40a23713442f95119866e13b41fd834ca22f07b476751158db21cd43ab90aca2270ce41b0443186721d4c1b0442f885e118c218511187da10b2887c5b70a02136a886c1511c81442e1fe834ca21343dc883d0f902553f7619f8fdca20b01640958005010d440e0188086a203011c85e50ff856e43ba3c7c7350f1e14da87ec02f005637c287dc33906ca049c87cc2a70ea543de28c842306c943d686f805d21e71e3404382cb8ee61b5a164c2c905ea0b2a878c03f218542060bc9080a1df05ec87450ed8f421b7a875c17b03ae06c484fd09f010d43a628880650365439e0bd80f5055e06cc09590e58e260a9e3c986ee854b0a9c17682a4a1c73f3c0b350e1892610a280cc331203117f61c784f70a9d17de22f8459065a1a7a2c2c5fd098617da2c0c585098216023dac65d016641c42ba82210f6a1c763cc871c814b0f341e280a501c51c7e3a0871ea1bf143c29d50dd840e093a86dc505035910162028474a1b316dc2fa50d78b6e14042fa50d586520b0a867c64b219d434e25f84c10b3d434627e8584a19f19247c950cd8e6a1e3a865c4fd200143263d5874d21593c4e28785111e2506460bc8035043a0642863c5b72181431604e80e2a187027405d47c18cc6198435846358b6e17e2318c631099618d23d4c183039b14a40e6435d867e11dc1ae47338f8a0ba43a087328e4b1f043d48724a1831494348862ea17f18bc31682c1085542f604e80b8a177056405c50b987de17023cdc7ad0f3542de0c2820d004d42d6348859ea12f017484b50b3856206ca858c01b09b542be28e90ad86720d8a855c25d04ed42a619c806906c9429e385879d8f261e72852c2830611428e0c1852709b542860d9909f8e7e1b4284ec48f078d270e4e1899b0b8a26424e1c5c70b92270a384c70921371eb436950998e7e1e1a84bc33906c6425604290938e9a1eac368509187160dd45ff508f852a32123cac65d0f29423628f8550a1170ce41af50898f561d32843c2b1150942160bc81908cd7197433550838cca16e423a5081852a139401c8192a0ff138c1c0853aa0fb05ec03282af03621c4617087110f561c9a83dc5ef0cf941e609d849702e1030624e83330d4102f605e800f018141de33184950c521a7a83ac317066941ce2f585d909b541c62ba866ea0df1204836c4a120d70cd43bd877d0e7941a6330847b0bc21a02833c56b0f2941961ff815ca0c70e8433384990b221a8417b85648cff198433e867f0b6e13ec26d46bd809e0d5a35dc00b0d7a1aea830c6630c1a1a7c23185c0a0bf1284346905d8f761dd282dc3310d45416627c81e90aa51bae27281908d8f1b1c37550578c521ad282ac403080e11d2829c49f02e9414629181caa09f060c29181ed03914136051825f01c540c627a8550801300240009030a09717a432b504985060b123b3d0370e511b0e3618767089d411e10c82748d47198c351472b8f261caa822c33f06b9410e19f818100a2009a820c3f9089d40fe27b8354a00b13f41aa4c5f800e000480246e78f5a1b9a62ecc5f18ba11d281ed0370f1140ee282805106b11d263b98748a00b0424802844ea0731d9481bc7ad0e111c3e24f84508d931b24387503589560fa2054c159015140ce1f38174a063138c29d9003069940be3c5902d8f261d9a815c29916b540a60cc8026a04f161c13550258cc6073429385290d45408e29481caa043060c0e6501f841609c4135501d8b3a0384135501b821a044c013500fa01e128280cc6630932167435046e98f261ba280bc5b70be5401680286e6a02b198433f50138f5a1d12808c6f70eed1c6e3d9871aa01f1ec43bb500d8e921dcc386500b8a9a0e7a804c44f200f1d14802c7ad0ec91a76331869ca0071d143d68788a00315742be4fff8416099a2acc5210a9d155e2ab84bf0ab13ff636687b69ff7149431747979fce15b43da85ad0d971b2c3cb4ff98f761eba7fbc2fd04dd3fd60c2818706113fce10582389fe314c42d7466d8cba19b27f7c7390def1ecc37b4fed832e0c2c1194feb86820d0c23a47d78fb21f5c0134fe98206170c2084fe78ada19ba7f2c2831fc7082c18583089fc31ec439c4fdf832e09da7eec50106b53f6e383873f8f561c42367c6cf0e7d1c8e3cc87228e431ef43904fd981ee009a7ebc3ed08213f560ce81fe8f2b16b433787950f631ecc3d84fd386320cd40b48fd18e6e1bfe3de86fe9f9f1f0c382c77d0e091eee3de87ba9f9b0c2c11a4fcb866a3f263dd87bd0e6d3f1e18b8fc5866a02bc37dc73d02be1b3636686fa9f8702bc0af8fc181de3efe37b87b30dc13ef605a80b112e53eee2428fb98632059a7dbc565060611d27dac3a10789) (ReplayFast.packedGroup 6 0x102607c8474880b1024202470f9b3a3b9402e870f1cf6463c88e470f9b3a3b9402e80030a5a0e747678745083e3b0c3878b1704b246521a6c33706993bce0bd81b284af05ec28882568e1f08fc001850f0672367402e83650e9a1eac3688089010e001487e90fb1de6058c064870ea32b096c1e45193861a0c2289fc17b22b2091c89f51918d2218b2789c0e50109073603a818305820732779cecf00063bcc789518f8db21cd43ab8003231b143c856518b89c2191486f5189805a021a8c3c0d9004d447688e8086a307143c890517b8abe11d2866c6d9219a14e282fd0cd0db13bd62ce905a9de333040434e1f80ca439a3d3c04f06b118f60eb805b0a3618f43d344658906417a001cee522f6460c6ce806f1d8614740bd806b1c3e01b473d805506723bc415780030a3e148477a8ef9048e108c2324003a3063674772800306d23bc41b68edf1d9e13dc8c2c1f70aa5460e772837b0005460614c863d22fd45ee772800306d23bc41bd836d1b3a3b7c0228ecf03ee025a232d17b03690f3619f84f7008a0d621e4c3c908ca0f328bfc1d722fb0ac438890b28f43034436dc7ab0db51e463d08790a2f71c5c39a875706cd45e604c80d08e5b1ef439682e8a2ef1bbc3c986d49be3152426d4003800637c4778517381ea45c61fe803b0211095612a8308a2cf123c258515d8b6e18b26f8cee51be201bc761851d00da39ec157833900aa45c23a2c41f0e894436279808a9be3367477280551be201d4761814b03ae3904828c02d225937c66ce8ee500aa39ec828841f0e8a37c4761474586721d126f8cd9d001a005c0398e1f01ca02e46f8510988460acc88450519dca414473d8d9d00aa107c886863922261d343a987ab0f261b443b186ef01061144002849f024e45360b18174a21b3b946ce910d1d86148c8ae5137861a0a7a3a2c1d70e89445e064812ca21b075c28e90a0a0a339ec19c8055039e107c88b8ec30e8b14748b386ed855e4512343c3370e89105e032851b21cd000e0018d9d1de2053c772868707263b7c04a8e7b00ce107c20b86ed0c7245da376cee50d0e025473d8417083e019c1c98edf06721bb4886441785520abc20b46eda2ea182c26e914c8d0f1bb40338687012e004c02280411dbe3904828863922e63b0c20f852303960aa48ba50518d0e025c0208e41008a3b7c00980670672107c8288ec3055e44dc8ba50518a46072c2aa82a909ba182a3d3d0b30b6a18243d387168f5b187416444179d86060c82844138826116c20b474587fa00ec22787650ed21eb43b987450f4a0d3425a860880f701a403d5177a21a45d607a83fd0256113c379c6f30e6a1daa8b9c2af0a3a019c19c9171883e0d943a987930dde04ac07a910ca2df1874217516b867e0d6a8b3d12906c9456e85680d121da1d428a6c64319863be289bc6490c863bdc77c913389ea330e2908550997f11ac23284288d0f019c19c81cf03de3b0c0bd851d055e1a1c0d9470fa18a387a376c14f1cf51b7e28e806906720abc8a286878e2e1cd43ab8685883e0d92305c03b07fa03d41a6812b0e860d8e3d586ec80073bc40018362896f011c08c42bb896e12cc12bc2af036508a619f804b06b1034e291855080f744d489490b28007000c76781d71d8644dc8b38df1039e01ec77285230306072c154912b1dea413c12b863922b61d543a687730f561e943b180d31df2107422886070d0a1a1c30540d3998632fc15d80d28007000c77240d3845209e2001d13722663be4001914d1d85000e89b8ecf22663be402e8639209e459411f915b1c3e1d343a887ab0f421b443b186df00ba021c00180d302c610743878174a29b016c158914d228945863a283fd0f5a1d94229514d8e2e1cd43ab9160a26f44dc8b5914ca2db03d4095516ba26e148c0e7807922b942ce28d817b216544de89b8ee4a2d30fc423a516781ca3b3c70f916584b2413a8b1c4cd099e009a8b0c05d215d44de02e91371df2458476182b71cf6447402e9161225a3b0a15bc339056e43dc8a29129a2521d528b0c0790a463b3c0f6915d8aa2155c27b8398a27b016404351379dca44dc761805b227a016c8ae515f892611d28aec087000a457488e8e7aa2bb016c157841f025610c63778793086144e602d912da15e44b43a651379dca060c290805d222e072c15482c11cf644e40438005083e04ac37787930ea644da89cc05d2271456e8958ef522b314548565157808e02e28aac60d09b5454e02e9134a2770aec15f830886c73bc41b1913a8f4f1cd43d347818f5a1e0425e515189e6073c2a8514f8306072a8a6c1d71d850d8e772805d0672073c0eb8ec31d9e060c29181c92256096411f8ef51c3e14541b1874d0ea21eac3d086d10dbe03440018082a29705ec02d851b2165022e2ae857e81130224000808aa2930cdc018834ca237446c2bd509b8dee1c0277dc2130611330684d87448c17330477d46078c1612e43034cc19982194c77b85b50c12181c289905ea28f00c488c513ba2763bc28a2c17b0a3a06ca850c17b055e42840445143867205ec28e81b306ca450615484190c6544fe3aa9129036144ee772913b1d860174044913d8db21cd43ab90aea2773b9402e808922731b6439a8757226f44d477c852303060d8473d82c1222e072a89ac3390a3210741b251338ca23bea1b0c339083e)) (q (ReplayFast.packedGroup 6 0x43e6276834ca1d7126c19581708d7f1afc0684ef98a22147477347aba1d6467c01f814f0f563be470a8e1d083e019c0a88e1321a2385c157851d22da43e41b24ef98f5643ac8cf803f029e054486891431df239d4031841f22261d4c1538ebd1c7645fe157916c9df343ac3d581512286000c0fb917f00c6107c88989b10ea640b42ab8ba10c723be28bfc7ab029e43ac0a8919f007e43448a18e311ce642bc3a7901322fe46b627b84f51cee3a0401d9118a2873b348a1917f8f0a0f228a1ce3f09ee13d476e8413054a450c77547aba1d6467c01f814f00061eac037917f1c2a388470e850f083e019c1b28753211240b43c391ad012e26c40e783e50c9614f28d6c64b08a145fe3d5806f21d6467c01f814f0006025c0e781eb1d9a39d4031841f1362444c3a990891da240b43c3864b0a7a3be61f284509d07107474147aba1d6467c0a781510f5638547098e211c2e3be470e5099883e387a3d5c003235a017c3d58ec11d8a107c325911313621d4c816845107ca2e823d5c05f055e1eac0ec8ee71c8642bc20f8753054e45b23d5c2af22b23b9c71f864b0f5645fc84c51ad9cf238c473e8e730c96076428890af0e1e422473b87871c82449c73f40a1814202e2875c00321d643d2868c1ef21a14576290864f22b9466617e82c2a1d7000c87584f707921e148cc51a58306149c8a780270512040235fd0ed0d7d467e001919f21ea053c8d291ad083e26c41ee8ba0a35b3b748d5c3ad1bdd46a60f5806f21f5469e20f89b0a34b379c1d68e76a347107c2108eeca34307bc2a9519f808a054485f91250a7f0d641ab8501082114f629f84b30a79467620f91130ea60a9c8b68e3a9df30764157841f1df13f762058fdc85b327a451082d91465466e0a88410a3330dcc766519789ee0d628cac49d02e1464665d8cbd08e9463e153800aa3171ae43a15181a2ca138c01d878920260d328bfce411dd145962718538a2b342bc8a9d12921cd451632d85b70cb1450e1fe8299169544fe88790aea26313f41ac512588c611ac1e3511d855218da887c75722171bbc0d850fd9da2076475e50fb84b643de29381c8a1eb0dfc1b98edca17f116485f50f38dd2002a875c38706e63b9a85fc45d078d428603491429d9f3fac76747a7867e1e9a83dc529217d41c603390faa0cf016c875502586fa43d27f3c1d721413ede32e90668f2f19743cb4edf8a2243f23dec515227d1ece02d917e8e8b01a43a247ab83b244c23d1c18320491e663338fb68f270de48c547858a3e461231ec2b10c791e0e02d91808577019415d477d867e443a15bc069056d1dee19c90f68ddb01a437646eb82f21baa3b9c65d20e11dc6330907a831f05e40c7419582f206520c6c1790319064e0bc8192836b05ec0da436586720d920d8c17b03611a2632f86888d1f197c347468b8cbe1a2a3b7c65d1fcd0d9e19c83668cdf1974337468d8cbe1a323a0c3811dbd1bf63a086fc8dcb1d04372475d8efa1dea39ac77d0eb91b6639a86d88d8b1dcc36247698ee61da23aac7730ea91bc63b986f08eb71e643ad46e38f321b8a38cc7b30e311b063d986c08eb31ecc3ac472f8f7a1cba3b6c7930f451ae63d586b8897b1e1425e47318f0612f222bc77108ad1cbe3b684568e331dbc22b42e98e620ba2360c72f05d1082638c820880171b0400546bf8d7e002a35cc6b900151b16362800aa1d3018c8ac50e780d2451286dc37b22a542e60c090da89d7199485c419189d60642857c069215d41e60aa9078a103077c84046bd867e1af2802c33f200940fe19f903ea0b3148c82c504d80e64132080c1570201170633285c0842f061410b469b8cc61a6a34fc6630d3d1a8633186a08393060c0e441c78306071a0d6c181035906ae0c081aa834f06040d341a9830206a20e2c18303890d5e19f83568acb199c2b2467d8cc219f233dc6610cf519e63308678851b061c14643f786860fda0d2c181034905c60aa81708d0319843404359867e0d621aac33f06a9408e03a90229deb126477a50e580e6459283bc32d20ed030633180c0a0770cfc81d50999d823b74288870ea007018c0348e1686bf143c19c912506bd3b961f684289cf704c4013470f8702400a001c70f029e000a0d9c51102f642640d940039cf6000c0338ee4847b01bc0c181eb04b2072211bc23705de08f2868c06f012d3f962d085349df301940bd916d21ca43a277bc38121a13b7e01d90d09d8715742bd4e4189fa08a23a6c2771fc609e238bc3291fc91bbe39a871684af076412b40038e1e0544001435b8a4a46420e5c55d1f69000e72080031dca143c0e58ec303b2442c87341cb9dca000c32583791c82143c19c870f030601bc8858e7b01ea107c87983651df21d343a985290f561e4c3b186ef089e45b41fc83ff07fa0aa477b8edf0396140419f8045012a0d6a885c14f0e1d439e73d841f21cd44262ae84daa00700ec83f900321a143f60ec86412166426684c853aa047060c1609022a1e70ce48844d9d8d761d3a387c0031b3a078c38746f38de604aa387cd9d00060e3438750d1866e138c885470f9b3a000c325870f083214b4772839d0672143c02e836521a21d543a68edf0ee61eac3c686d10a76021c26e822921f91a1619c8684a1a300c4879907e8daf1dcc05886d701113b3e841847501fa0fda58bc22b21a1) (ReplayFast.packedGroup 6 0xdd480180bb03d607c47918f01070e139428885390f0e1a168d88f868177400c75f8f9906ea027401f806b012e0da405d8f0109ca391c7b5833f1f0e143c29c8787211246c41298f231d6e060c12c86850389391e05d8f0100d600fc04b836920063afc7cc83751c8e40847918509047902ee01f809d0175400e04e803f20053afe04e803f1d7e400e0ef8f010177089405d4ebf80d600fc8018ebf012d408601e84e50a721e2481b9085043243c2801c3bf1f5a142c1b483911f0e3dac776ceed2112094c781c14f1d6d3bb627187871dd3192c86f4ebf83d63c8c0f88f011f0e0de48d886df0e0e3adc840814d1cdd0dd62d28fad1e9646a479181d91e9616947d691a91e463e1c1ba90af0eaa1e3428890ab1cf307c4780864b09ca14ea723c5111cf2391c8b24e798f121e1c809873f0e8239bc0a683631d6d391e2d28fad1c7b42ac7a54e13875a383a6f7c51103b606c26f3c05b03b646223d5c9cb13a610d44e046dd84c6149c810468784c643da342c0270286038a33bc1c501c60aa40b1812e84c34104845425380ce1a12118c6430d0d04961188125079246a470c4231824a391c0f7806f0a46453c15487ab06d2000c0a8814f04c2039c1188063079244ac8ce8e74846307bc0378523229e07241c983691dba38fc73c8ecd1c26017c129823084c31eac1b48e47024a07bc037852302a2053c1308093039208fc1e4912b1cea107c03191130fca1d4489290ed22f24692130c14f02a21eac04981251c8e07bc037839304c108c66f78cbd19760aa48ba91a322760eac05e82311dd1098673c8e3f1dba148c0e4914f047e0da400183c904c219dc3248de71c7919de1fe803b00be0eb46f780f5197a32ec1549175234644ec75f86dd20261b9c88c834d02120eac77584dd051e3ba432785b70cee17d275fc0d1013202e2725c71d05d1391e7238e4b00c6000c3d58369072e0114768864b0a1e42b43a99089205a1e1c58b8ed309fa41141fc814f089e107c73a4e8385060a7a73bc529039139ce14584ea9c97391c7664e498426136a1e5c46308d60f2a723c1251c8b01bc0f590fb079138f631c86490c8640c47814e3988d211cc1e34e2588164112711c50f09c6448a710c4c90af5387616d89989767126c0b84125824a2ecc70c4e1b8bd2103270bc6511db52ece0928ebd0f560da40a78e17024a39d48df815117660e4c8578ecb0e9e1d4c809902d083e38ec70a8e1b1c95385e0928ecc97670da487e8ecd1cea1b7c75e49578a3e0b4e2798550824b46fc09282d30c72192c32486431c42388c8998e2485a704943d5836912ae0e4c5d98ec11d7e018c0a78e73083e444c3a787530dce0a9c0a88e3922e60b4c8b64bb392ae04948df80610f560da470990af0e9e1d4c80982a7205a1eac1c98369029e054471e8e1b0c72000c70e8bb308960fec1fe8e470c8613d46618e489767110c1f28e171765386e31c80031c360eac70e844b07920ff484684f31c89387620f8e831c6214848d685509c3710f422189bd1c2f42fc892840e9c2b147419c806102f603d401d86bb018a41c2709c6390c92190c77591331dd9255e09289570f55379e77591b51ddd255e1b4814f02a2384c4ab90af0ea60a9c030864b1bcd384e3258ec492af192c77341258f560da44ab8393024a385c70e8e1b200614740a78e15083e0d943a9902d1c25392e1fe844e9c27054422783fd1c2504963d5895707260da40928ec11d7e018c0a78e73083e444c3a9902d02a2113c1fe8e38824b1eac4ab83690006049473b814f02a242bc3ab86ef0ea640b4153874f202614740308e4b239238c4157841f222d392e8d5841f1396113c1fd83fd1c8e194c72551ab9c6200ec1fe911908a63a1474083d9235539de3d58369215e1d4c1538061072638f60a78151238239dc71e91cb883e45b28e4c753205a0ff41ed8452a38b13d4111c521044546ae32989d88447193c2a841258f56255c1c98edd237e0da48d5814f1cf201840a88e3f055e00ec1fe80f522ea04948d18453093e3bbc32886b504f209dc1988691044609ba8d5c7ab12ae0e4c76e91ab00053be6196830892af1eac1b489571c2e388470e8ef92006053c70a841f06ca1d5c3778256a08340b43a94ec7a26a10748e249578f560e5c02283690006255c7628ec100c6143c8568753211240b43c38b171d8e13f40a78e73083e410482251c788f219e28d7d0bf22cd255e3d5836912ae46bc7735117a22e06d28d7d0af0ea60a9c030814f02a2379e73e8e43083e45fa58bc4df0b4e14d24abc7ab072e053c77c800312ae039c1b481d9238e1e1c58b86df055e46bc6f74b179cf22c5c6f351c780c21cfc8448257215e39e24abd1bf000607644ae8957079242fc2c391c712b205cc24784b112661aa4244831912c20cd47e4868ca38f0f644ad51c58ea640b4228436380ca095a092c33700c205ec3b2876320261aec1b1873f069a049425980cb0369470e39786f4a2c345843a051c1855e39da8dfc0950f5546f623b840ea37746d476a51b9a36614f28dbc11f0d7546d62db864d06b546ce3c391b1a11242ba58bc3690c961e4c8938e811cfe3a143388b16a35f01840d98ef3235e138438a8755215e3bac58b86711ddd46be03081b31de6137c38a8ee90eaa42ba8cfc4e30c9606ca087c10f0201450e27086470a75))) (q (q (ReplayFast.packedGroup 6 0x42147804fad8a0a3eb28dbc709032546760308dd900ae0da48e9515f8a0a0144095513385960202789c04d0a060a740d546db80960d5a067c0cf1e9512ee03080891bb10d8628280512089033e71683610a2e096c29381cf039201d400680611bb246747c383391d6e073c0308dd900ae457c0ee8f012266383c015809b01ca020c36986d121121b6c8569113019e12ec8db43618a2e149c7168f131f4244ac0f680751f0e3adc8af91d90da242247c380611bb238b402b8360a2bf01846ec836906e2457c2a94f139c5a01846ec8f1323b20df47c351d980c2376402b87a11c1e47648edcf01005e021a8ecc0611bb207941128049035214148818f6a9e2701846ec8e2d00ae3e1c368908900c237641be918c84e7096413947a18056015c7894517a3a2145c3d051d180c23764827c05d1f0d1e868e8904f1c1e1e840308dd923af02c404451d58c9641fa7d6c05122d5145e368908923a23eb428b8fa10a16474e8568f86a19b00ac28580eb0b4a433404251d180c2376428b838d1f41413e28b8fa100c237641c6904e9d7f3afc0c951cd848e37ba827cf87239a012c02480471ed63c047378fad0a2e3e840308dd900ba142c82785171f42138c3d0870d21ed47360308dd900ba3eb43d091cd1c5a43a43ab87550db21e3404385171f421e840308dd9005e00c40168f011ed639bc282904508161e4c7d851cd80c237648e6802f1e02430c1128f4aa39b145c7d080611bb201747d6850b2399473e2788ef68a2f145c7a551cd8f4244ba864d0c90e0d472627b838f045147060278fdca35b0a5c8d651bf89ea194c2a751b580c202046ec51ad89de064a8d5c29514e9463e1b890ac8a2f463c0308dd90a2e383c01591ad0f423eb47c38515225d41c628a9070a2ff0e3c2a95071805603ac84b5047822a0a8a722c283058d145e0308dd92356145c014802f20e23c0228bd1ad0f4201846ec917f1e46145c36890468a2f3eb428b91ad21123e1c72290aca2ff46b43d08fad00c237648728e2d236245fc04351b19c8a3e1a3b3c76705c146b60308dd900b6015c79190e51c593afe75f8108a35707b479180611bb2016c0f98f01005e1e847c38e45225946968d886d0a08f021c1b483831ed6012c8cb4e4580c23764722837100963daa0c6d047031945fe368908921d23e1a8b2c061071237628afc4f71ed51e860308dd922ca463c3d08e0f0092457a3d0cf4b22fe3e84014800d0f42468e791806103ae3762827c75521591e860308dd921ca413c716823f00ae026c07280830f421b428bfc06103c637628b2cfad22ca383c8bf918f80c237641bd8f86a2ff3e1c0308dd922fe38b48c7919d83c63e828c7c0611bb23d2c87281d71e4545fe01580e5224545e628a805d005603ac8bad117215945960308dd92266457e0ee8f009c8b01846ec836906e23912891c057224544ce0e780611bb2078c7a58fa120e308948385123a1d2445e8498082a1ef00ec14a8192a1e301941578ef2a1db140c0d5503d807a0dbc0c9903d21bd3fce1858ff2a15704547eb5099826a0402838c4f9035140861f6915ea00700f42788ef7052a3c0e3a586c903253bde1fe834c80c301847a54e45a32e3daa3a8c41f06e60d92399c51f0a9d04ae8a781c903561c5c0d440d18a0a06aa05dc7330d1101860308f2300de07ac05d8e451fb619da05dc0611e4646a47d681eb00de02ec7168f8700c643a43a890ed1e06383c04d8ef71f32039c068823f038a0aa40a7812b1d6d3bde0308f2300de07ac7ed8f6b02a239bc7818e0f006602ec71691a91f5a3e1c874874f20260ff477b834d1f42137429183950aa53f6e0228391012d3c0e05d8e2d00c23c8c8d48fad1f0e43a43a7901303d601bc0a88e6f007e025c722839507223e843a08f6a9c8b018479180bb1c8939e628281a8825702ec71680611e4646a47d68f8721d21d4c15381511cde03d4031841f0255391e07a918f0255095e11281a880c3053c75b8f8702a239bc12b80bb1c5a018428e8253083e1d4c153917e9c27094c20f86c38d861d4a6cec0f5013600cc19c8d9d04a5095e12b8eed1f41095e12b86779ed60db47c3437580760cdc07a90f322e5095e1b483cc817719dc03580bb039e095c7b588411f42011404b8f871c8e0da40a78eb700ce107c1298753054e45b415481d91e4609640e242578176073c12b8f0106ea3e840ec8f2304b209da1bac0bb039e010c1ba839509f23e640d482251c2519de0a88e6e86eb02ec0e7806b012e010c780825783be07447d090e51e4502ee33b81f71f4202ec7b5825706de3e1a12bc0bb06ea3daa05dc67703ee3e8472381eb1e4602ec1b48f87236639e205dc0450cee07c478081f71f4202ec707803509ca07ac7918f031cde3f740a68fb11d6e0a5c03281931fb6095a781c67703ee3e840f88f011c8e420481b87891cf23bb61bc8f869d7f1ba4385467780d6054473786771f4221047b5803b1d7e010c78084f1052a064c38586e922e63c0a75fc06b012e0da41ba4841808a0e4c04b4677829e391c0a88e6f0c961c3c7b5806b008a025c7c3833906d202ec70780331d6e10bc07a825300ce107c75f874f0ea6210479186bb054e096404c867686eb0dd47d090e51e463e1c75fc51d029e054475b90991cdd391e2848511047a3c8a1bacf870a1e3bb205dcebf1f32) (ReplayFast.packedGroup 6 0x33d46869179883a1c8a045c04517ea13cc1b4838f19f233d48bc808b1a0948b60228bf5009e0144659846108de48b42fe903f0b021784208522d805233e4075838901121b4c81b8d11237e46b468446d7a45a3404613923519e201145fa86d706f633d236bc04517ea014465981dd0dae064291acc2707623402919c369011144ce899870c8daf1b5c3865231a46201440228beca4632fe40218cb6a45f05640aa80e2a45b0bc418182391a02309c9168cb3043a055c0ac83af076233e4678833f004e060c2638cd306b20e441c78bf503fa074c416522d984e34040ab815920860ec46784c3182ae05640d48181098a009a615cc31075e0eac6154c3198620ec468c522b86e2425a3b8c47b061a1dc2361c41d0d8644d2914c0b502bd489e08a8152a44b110422189b6a447024c0488952a4430d0c215521f89fa13ec206521d8cce15862b08474822f045c2f48412a437120c32f8718a4330fb42075217853a482290ac5db0bda136a265c4cb097e17e2791c3211e45484e9069211a0221282372c6e50efd483e03f80f2a41b02bc0af520b86661ad2904c5030359481e198826d8c2a125434f426984da0bdc1345205836e0b228fac62923e9480e9018b5105ae2cf2901c2dd059e2df2900c4910d5247fe19886a0a3fb3f2434551fb8a52071a0b5c48b064e18140b551f980e607128fbc58923e547d60a082c6a3e70c9c245868ca3e314c47a343a385221cb2054c3a3015147be27f81a8a013040c804416b82461a3c7e7816aa04f030c81351ed8bc60a828f5c6170d3d47a62c486889e47120c79151e7840e08828f2c6ab0bc619f28f1c5870d1907060e090d4a25b121c89651e18b8619b28efc31b0d1547762e5866ca2cb11e418784910d4e0cb480a869f0d4215dc8b251db89760b228ecc197053d47562c4868ca3a70a0c15151d18bc246c27f0cfe10cd946d62ff811b059146c618786ab234711e433e47358e6a0eca392c7250d15467608a8410a32714041ac47818f021d3a8b2c5250cfd04061f88100a25b180434550f98ace19ba849c197209e417e3388234a09f065c150500d87da10aa804c5c305453f7609f842e9f630c9c3458fcf02d13e8617e82349f330fb42064f878b8a19b27b5cff90cd93d2e302868a9e47180c3454f01876a1d6c37c47358e6a1eda778c503034d3bb61a283b29d1310442068e6f809e44c26f7c4fb0bea13442bd4dd9823617fc1634d91836e09926c7c4f9034d35d66ba8d9100d2019c6c74d919aea36940328d909aeb016402d805d1d111c8e02d837b0a3a021c84983648cef0ff4229902d00761d1c77b451787fa00ec804834c880b13e402181a8878746b414b8766878313d477640cf807a46b4806911880c31c8c6f780cf0a2e01846ec8d751ae20f0c1e08677005200bc018802d1e023dac73784f9080a45aa33bc517019e3e1c0308dd9077e3e641bb867681f303e4013472386d219dc6f7872300c237640178f0103e63d2a71ec51d0361383e2fc85f30506464a33bcf4b1bde033c8728f2323a219dc0308dd9225a3e1a6f7c0611bb2413c7c38fa10a1e01846ec837d1bde00a40188f6b005a39bc0158e0f215a01846ec8fa106fa143c3aa878d1c7a3c042828fa10e4619dc067806122863ec414e81ad044a0804039809d067e0604013810d06c137be0308dd91f420df428791151bdd1b7603986dc9bdf19dc03080871bb10ba6272802f0da61b4481b873f0dd6064c6f7820705d138f60308dd91f423e1c1be850f00ba00bc77842e98a22016c6f782e91de51c8e0678e3d0a2d0ba613e831d049e1c8c1744ef18cee44ba776c51f1d6f194c2a84e2d89221a7a6b9cef122311e9e0b681488d0f100487c4677819e145c0e791a3097701cc343418d8a224752067c0611bb2063425d80cf1e46052c75b87451f0d12ee33b84bb019e468a25dc7a71c1e38b40308dd91ae63e848e48f9901d2459425d4d739ae61e9c70780611bb238b402b838d1e9602f411291da897712ec6b9c0cf1e4601846ec8e2d00ae1b4439f8eed1f4214446b94eed8da242243d38e0f019e3c8c8e48f9922ca47623d3c18d009e033c7918e2d00c237643d38fa103b614447768fdd1f6213841c686450f42417c29d4eed819e3c8c0308dd90f4e3e842888e2d03b60da43d086d10e7e015c6b9cef3019e3c8c0c682af02963ada3d3ce2d00c23764072802b019e3c8c02b8f870a3a0dec3d3911723391e9e0c685ad89ee1e9a122c02d07063bda0c6c5ad096639bc0308dd9019e3c8c0eb802d1c5a015c6b9818d010e419c3688241048a1cfc77982ab0e5a1a1639b8334831b3d2c73785ad09ba01846ec80cf1e46075c0168e2d0a2e0da47768fa10a3e46c42a986d30da207cc81b873f1e02477414a823f031916b673780611bb2033c79181d7005a38b402b91b51f4216b41c680868b5b033c79191b51f42144434280611bb2075c71680570a2e161c6b986d105961cfc3c68def1de6090412282ab05d21b2c7c3837d0b5a14e28dacf4b1cde01846ec80cf1e46075c0168e2d23621b4c36890370e7e474c11f91dca36301846ec8057236a021c07291b11c1d47760678f2300c237640eb8e2d00ae06c428e8f868d0b01846ec8389019e3c8c0308dd903ae39bc0168e2d00ae03a404086850da147668578f86a3a709dc13a81f30432)) (q (ReplayFast.packedGroup 6 0xdbc69d47d790ae34843a486d71872055c0ac87d701ca301c04b81cf03e20544664900318f9215e3a48c3905d2356c181815705e2056419f9043047643340138d3b06f21f5c0578856a18b05640aa90c4a19b05640ab904319920ba46ad8045180e0784181874905e208ec36b8c3902aa34ec287837d00ba25a40728c59218b038c11f8259215a443c67247499a760ba46ad850f186234842718159017202f4014803f009208646038cc900ba078484287490e0d30c602590ba93d30c0c1788159017202f40248234908301743a18749a112463a174c8410e92301c1748be08e9302fc6a78841239234840aa80310e924334672805b186234ec1b8851d215e27a484b87570dde06c411f80c9218a3162618c1d31a0233240248225186143367f38d008e93210468081cf017e353c8e48d21006207cc66484f1219a1c343a4824518fa011c85d50cd89e2056484290f7043231f402380b6908334ec36b8c3902b205547f38ce500d2147486690af0e9e1d5c80986ef0db221040d8823f01c631643d08c0705d2025c91180c913d121060e781d7180e025c42081510052010c6908c7d239e3322866c37b180e0ba4420836d1a413f9e239846921ca44ac1e74be1807e025a174c30305e205640fa81f7011608d401f80b6817f11cc23483d1078e340405f8cc907a20ba40358c0700e633940e98d3b07a23404174806b180e02fc664802f00e2496c65142e988e611a40ac815524ee038a05fc2e9187202fc1128d00817f01240ac80be8717078c04442e987a202ac93a8c5905d20e2c67280730dae0794933438b85d249a460380eb24ea31641e8815702b20e2c82192708717016c0d780711fcd0ba69348c07005603ac93a8be1199249cc6ad838b03c2139493d8ce500b643341748084a4f749d462c80ab02b2055403986d724f30964071526780e643ec9335273a4ea3164055927319ca4394039808aa4e7332493c9269180e074c9395279a4d20e246035273a4d2301c02d802b01d649cc0425269a4ea31641e88473015611a403592690dae49de12e83c4a4eb030c1e88e38a4e71b4484490af1a7549c61d68d20a4df075c672526d86d2020a935c48b02d149a60ac815500d6038a29cc4df03b614e2933c47308d20f12932c15502e9498e1bb90709fcf33946518d3b1a9e14741bb8fe6a1e743cc08452618aba0be417f84f312ae428c30882c6a4bf13cc2a9525d8c2a10a292dc41f0e45496628e8366a4af147470f525381160c0c23482f908de309c9298c4f01ca2fd4036806f1926099467a842b083e49566698c9305f20bfc0aa82c3055e288e51180c91615494e035807300e22fd467a8cd319261d161bd8744a4a3494c1c09250a4a734541bc8d1ca4a30db469b524f89fa01141c88358a49b107c46f524b82821874163524982ae056419f8045004d25a605a89689f63122c7d852478282054a922c2f105fe363c618804d0545490e1bd83831a294906017802b183d485e0269216a12b017484a90daa4771f9421a87dea46b1944609516387f620fa8adc06322b5442602e83649a131574851408b8dae309c0458cfd0c96458c5fa802b03c60e348eb86d30596404c81b878d1a120cfc6788cf52067143c83f4d098c9640cc67884e32232063483f863f1a12334c284850b1a1a13ec2db818322123412819c15702b2410c8198cb3004e13940c1853b0a22334a8b1c08b19fa309c18182f122c606040c18233196607ec0ef80b51059458e0458cfd0dae458c91a864b02ae0564013833f19e233d42718151029e31b4649841f0a2d48d60228043008233c46598c6d03be400a8b1c38122c648d291cc33f073548d61b48381234344c46785163808a33c231fc50d0c7e14ea819c051009e32cc8408c6c8117309c0ab815901164684013833f19e248d4613815902ae022c8d0802709a6458c36b84f306060bc4819923aa45b01740ee8086a06733d419f8cf1006e48b40aa9032a46f075c043522d86da154c2a79059039e07d46698bf500d248fc04351a18dae0604178830304661354279857ea2c7055c0ac916281171b5c613830305f200a40458cf12342073c91c8bf5070648dc920851f0a461484669826719ea343402d922d222f445c86d524189e605548198552a47f0e0c36986d1202642248a390db1a12193c68652398dae022c8d081cf247148f62648582a47333c40208c6d184e118423783fd081e48d4279846908de0e542a9852119ea3434214836d083a2e728d0c6d709e60c0c17891a10aba48e45fa8043247708cc2bf5239a342147c36b84f3002600542ae84db011633c4613838319ea475c915c05d07061b4c36890132112451c89a8d090b6e34328d0c08b19e246845fa83830dae309c18182f12456013411991d70da6404c8a38d090b0219c4688522b811633c48d08bf5070600a4613830305f211842378c6d00a6103c1fe91d70da6404c12284b3245e07a4133922b19e948be0588954a343022c67886d709e6309c18182f108c211bc0218041046631b420783fd246e0e549178523234148be682830305f2334c133922f189e091c55b80af12fd48de0458cf1184e48d61d68cf8a45748b4915408b8dae309c18182f100a201141198cb317ea0774045522d82b2055407280e3189d29ce1588a72811701145fa8029011648b4291852119a6) (q (ReplayFast.packedGroup 6 0x1e860e780ad09e611cc23490d1012e01ac3d0878519a51e86363846908de10ac17f82f905860c0c15787a104ca33d4627841f24aa268a3d0c4f308e611a43c2c785079d1b1e0e78c8f03a2324c0828c8a86eb0ff420f88df11b6023c01340ad839e02b427985230126154a056c46f08c20114207803f05e20bfc021829f00f211cc23482f9058602b46458c65195e48c41fe82af01262dd41b69190815b11bc230840f02aa05e40e88c8f18d2335c611829507fa2cfc4c88a15024202b41ba46878d0e00fc021804500521b1c021807903be322c632923109c6192c1c08517083e32ea363c2f105fe0a7c64f8c79198a30d407a82951a3a13c463c846108de103c8b883fd0d8e264438680af03291a1e0e7815705e2118417f846f02b21a1c63c8cfd020a0a7c66281d1052a33840c1806f2492009c68e840f07fa221a343c6870f42076466947a180de1b5e85d808a8d770e5c04b4687839e04140ef847302ae11a4230846f02b2322c63281d9195e060c0379249004e103c65b922107fa49348c84105808601da05fc15702b2134c26a802680ef089c8f74037817e353c01b810519921a1c60383951ab6077c01b80bf1a9e1a1c6038d3b072a356c03b8d21020a332427883690d76404c3c48ee88d7700dc05f8d4f0d0e301c69d83951ab601dc6908105199213c401e836902ae0d3477b83f918fa010408c828f0c9640f2343cd3b00ee34840828cc9007a00dc1b4846908de1a1c651842b245a00dc03c8077073634ec6908105199213c401e836905e2118436986d1202642248a3834d21b6094c6b683f91ae2145427a85b70c9e45746b485f30d224052343c687020a077466446879a76017403b8d21020a3324278803d006e0da40a58c7d1dee33048c441059a7604140218c0700ba013463e800d00921b5c61c802900ee348401b836908c211bc1fe839b081e07cc35d86870106039462c90e524dd1a1e082800d00921b5c01b804300ee0e6c0f984f91a42013463e83fd180e017401483690da61b4480990890d0e436c6b68d710f42330a35dc105009248bc61c410580ee348401b8369017e353c0828d5b072a301c69d803100ba1aec3eb8f13039e07a442b80868faf02fc6a78037020a356c1ca8c071a7601741b48c7d0fae073c0f4918910af469467247d7806e0da40828d5b017e353c69d8395180e017435d8c7d00ee34841fe87a109f21f546618d708fab190c36147a18c72193c36180608d7704146ad8037017e353c69d8395180e0da403b8d211ada451c3a1908921b635c43a586d90e8e40b41fd805d0062192491b8087089e33940e7841f0f4104160c080771a4200dc0ab846908c211bc0ac8105180e34ec35d8d6d081a0fec3ea808f029a009c651922124991f5601b8105180e1aec6b6864500ee348469d850f09c606041b4815705e20bfc0ac8c7d00763bdc3878743039e42241298ca300da009c26282a303551aee01b8105180e34ec28780771a42138c1b4864b0d7631f43878517039e076420e841f19ca35c43d0d02319451aee04a8f12820b01dc03c852d073600da03bc7a1017e353c01b8391180e0e3c6ad81e3017e353c01b8391180e00ac69d805d071e356c2878369225d00de01b86bb00ee316403581048e9313bc14d8ebe80ef1aec01b8077194601b4082cc0706f634ea03bc0770e921aec0828d2100fa30c46038c3900661f5a3a4c7491a76046c672846905f20bfc237842b0586107c15789a280ef00dc03b8c071a760ce43a48ce502f604146908055186230e404d815118fa107c1578e468f4330c461c40778e92046c01b80c300f201da3a4c6bb020a348401b80bf1a9e01bc69d8c0706fa356c27b852322fe07b468046bb806e28b469d833900ea328c0398c5910ae301c3a481051a4201540aa8c31187200ac07287a1013624f43ea89530da606f435d811d133d28b642b8c070e920414690803719ca28b462c8071186234ec6518c390056496a516cce510ae301c3a481051a4234ec28e8c31187200ac072909690af1d240aa803700aa11a4237806b00de01b462c8ce51a76328c215851d083e094c51689b10eae03248854749820a348401b80550e92301c035806f00da31646728d3b194630c40a8817b0a3a30e46ce8c7c8e93078c6ad81cf020a348405f8d4f09ee45fc291926e820b3404082803708d211bc3a48c0700d601bc0368c5919ca34ec651842b0a3a107c12989b10e9e38543ebc15118f91d263a48ce50fae078c0ee8d5b20b233223ebc0370e923394018810500aa021c3689089006e01d46518d3b08d211bc20f82530856143c54681ed1ab51d260188105006e01540eb92370da61b4416590130e7e42243c68d3b228e42cc0c68d6d1ae2356c29085b70c9e4282174c4f903e6154a082c36d1a7500de1748d5b10ae34841c0874918720ba46ad86d710ae34843eb904318b2026c2718037066e0c0c17890c5180e03944b487d5047601340d08c7d131e041c082834d00ae462a862c7d710ae3484230874918720c0c178846f0082010c2078c7d04760ff405a8ad4a08702fc6a7815902aa0efc0718d6904b234ec2858ce506de01a486281db03aa301c0218cc88faf215c69087490dae0ba46ad815902aa1f5c0718d3b04b2143c1b78ce500d243140e781db012e301a3ebc8571a420ba46ad8c590fae) (ReplayFast.packedGroup 6 0x4752516c50b1459344619691f4831b07640c64d0d8616413a682c38d1bcd1d4603387509a03016c8e64cfd80763bda104c17d0411336e1388cda9993122c6644cbb864232ea630c30d18c1313e24c8c4e838f14940e3437583da0dd267cc0691c7933d61c191468ef7019c3bd4ca38936328a5bac50116e933c60288e78880b07d420243cd87260f32672c0512171338619386ff0f76122c66481670bfe046c2164cdb866216640dd8ffe99af0f642504cd3895e0fa2665c7b90d9e41d2664c3270d15331637b87b102ba40243364cc1836e435265dc4871e9532de248832d0d3d32be24586ff0f76059c159868a99470cbc0708170993f17a42084c978d6e4062649c14721d5323e141830b0e2e3f7c14f4c8b893a0ccc351813923b6300a640c09b006643ca63ec0c302d131e682e868a98e70ca46c84c6d893a0ccc34f4c698bd24672632c13906560b0a630c5e30cf5317617e82ed032e08d262cc30b1f420a8262ac30b032e3e848274c4f8b2e184c34d4c3d816230e60af8c358dfa1ee43374c318c2a1952613c0730f51308e2c884da981f02c40af4c078c264552601c33323292fd603781eb012d2fc602181f100ed2fb627d8d0897d300c4271850f010e409436986d1202642241a6843922112f9601784e520492dd60278e24945b137c7f249578a52453a443c03d09e20d3242bc1d9233d1f5e037852922bd146e0ab81590a351ef627d911a8dd70abc0d946d78bc219f20d3c0710291021604281a717e90c0e1818d3306fe3452181c36d06e634620d3c6eb0dae023c01b846908de1ef4045925300da10ac0d38cfd19ea324c8d39251249e0e1c67c41a78f7a022c01b81a706051ef637590ba8f43053c21646eb801a00fc045422f80d208ba343c0690f7919de01e84f121090c0e239846900d60f3a0dcc01d2161069e00d801d09e60c0c17c855d0a3e136c2a9854f0cee167c0d383bf0372099233bc46905f20bfc237860d0d3e46fc2e041a788e611a43d0859e810b021467c80370cee33d434381a700ae1bac0459253184e00ac83890951a0a343428f8d1108e611a40e387a181be0f1a375c6772175021601b867719ea1a1c0d384f300ae1b1c67890bb006233d402e846908de022c9298085212a1b4491f922b1a1a1cfc84485212142154466981bd00ea10ac31946c7871e44c2343c36906e2468233bc00d0116012c6788383001a022c0238c6d009232cc0258cf100ae400a117c51d227d088e27890f6834f00dc111822f06d239040d3422f845e33f228dc1810092009a1c5d121228508be1118cf500ba42ec014850f00ae012465980bd04324324375422399ea022c02a925319fa143c1be91150715071e2ae90b4834f33f41c28cf0815b403c3374057806e015c0d380ad17e9069e0d381e319f9069e0e782f108c213cc0e381a70aba255c328864f0445069e68280ad034e2fd41178cf50a360da482c451b8a2a02b40e781a7020a2fd4613802b011601549299174838f071c05681cf034e04145fa808b00ea08ba0e3c1c7015a2fd4291822e838f073c27981a7020a022c00681ab003a02b45fa818106060be417f846f058e45441178073038e09ac2ae84db0bae1702117c1d719a504160248104834f02b45fa81dd1965015e01b867700ae069c05687d6834f015c0e78077009a1e842798227034e13242bf41a789e6089c0d385510bc61602111c67d0af5015e02b81cf110e1b1c27985230aa2088c327851b00ee089c006924480af1b1c0e788871a7e0dd43438473045e1184234846f18ba0da411188572482015a443c52321f6096c00e807524c2071a02bc057187a35ec072911690af0dd41b4822f08e611a4230846f00ee0134118800d2256317469f8d7b1902349402b83fd0fa91b1e117847308d2161c1e7451b83ba332a111c223015a146c5f480751fcd146e0e782230a4608bc23984690a36071c12d83ce8a3702b40e7811b09e6088c291855105f20bfc91a82c6844702b41118153015a073c28d4223815a073c111851b8fae013403b4223815a073c11187d70463014403b4223815a2f9427981cf17f21b1c3d087d700ee00341118bf102ae0be417f8155058a303c0a482b10a36106411847a1815a073c17882ff0fae0a8c1138d8e8d8f02b41b68bfc8cef19dc01b422f80e608ba343c22b017919de05686770d0e1b1c6014677815a1e840e78155031201dc113804d00920034014805121f609cc42b923117ca300c271864b0702414c33b485790ae221c0f18c351a3a0e0c07291231a6d1e863d08c0303b22fc2443c1e31abd215e0f18c548faf1f5c5f681d117e11f5e0ee81d7195d1a1e0f186868f43078c0eb8ce08d8f077c0f18bec8d0f300c0ee8cc486eb148c92f422f82b2055493c410589fe08bc0d440ad829e054434380ad02ae11a423781590f420e541c9842b06ea060c03780270d8e1f5c2378461081e073c6308c9707fa324c17882ff02091b1e2378461081e073c17882ff18e634541fe8cf5020b0414363829f052a221a3ebc46f08c2103c0ac815700de060c013841f11be3f9c63683fd19e11b1e08290e502490dd6234846f0856073c17c82ff05861b1c1ba82af03a2215c20f808f0fad215e239846908c211bc67a810523211f5e0ab8159115622bc013437588de1184207815702b231a466d837519ad))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3609c8ca288e73f4419a41bd854a33c4209412ba09e1d3409584730d6e06f40608a0909320cd4350873905ea0bac6624a49812a046c0a94a09862e0c6450441bd837a217a4fdc13b02e9217e88586939f420cd20dec85f0d321adc33182830c421a4c0de827513f61ee43679075157215b42c08f4c93f716047a6856d15722bc418b907505be3e1c39b8a6115be1bfc04a9227023604e44fd80c902c906f6141926506163fd4184820f149209dc6478e410f721b3c83a833510ee0c645048c65021604440de90b6949314945248e410f721b3c83a88771656136c16f84f520b629ba524c30b1a1a0a8415181a302a2136c84692388d272ca483a87390dee1a4c524485f8d6e31b40ba4697866a1ce4349c30b198911ce095904f0e9a11cc88b885f0d2a1a4c32686510d2d2f1e06b80268f4707343d18a2580e6300a34bc85f0c2e442c19a87390f621854720910b066a1ce437b87370dfe1a5c5128a49a41a2bba512ca2504ee02540cb81ff054a1e8c0399122944b353c830485fa16205d234bcb2914922e3c5e380c9219911ce095904f0e9a11cc34886970a8e179c32b46978e9a413c09584730d2e1a442c38a2522ba442c19a873b0d96217c7f0852d0a9a16a42b68ad305aa298236ec6dd0f4601d40b8485fa2160cd439c87b110bd457e2a68656a2bb161c14182c7058a06bc2938075039215345f6865723c21ee43679075227f1dbc55c4bed95de2ca418b820720ea357c1254a258d2e1a442c38663061628945f6910b066a1ce439d86f70d963f84296854d0b5209dc2b3912fa07a41c617e8cc4a07b40f411c4fe1a2160cd439c87b123c2195a5f6c30b05060b1c162852700ea07240cb8d0d0a9a0a7c2eb8bed029a48e25f6c52703062fb426d820f061208ec02380be944b0c2c59490750e721ec4260885fa3c2195c2a6906089830a0c662447390be131426384c108e5217e7f0900102ea09d41998c6d144a14948388f4d0ada164442f50718b22242a7f0c30b1fc205d42a6866302aa0ccc6368ff50c2e193c2c8912f20e141865c782d515413f8632d85d70cb21a6493285250616198c7fa85c30b22136c43b8fe120e904ae3a6812b192d243e5ea876f15e104ae830874d209e3bd40ba90190c9a04ac198890f01c2328c89f8279033e052c152515585fa0bbc150515181aa009a82dc19f012a080a487d0190d2604ac82d890f01c245446038213074216042b2515186820f3a89fc26b05fa0bbc895c14b0545425e14385c0a0c316743a64861862a0cd242fc85f10c2136a487c76f10bd242e485890f09b5416e3da8aee944b0a1c2eb90608257167409590190d6e159c2348ef50c2e289480fc66f0f333f9c3dc4469866242c410580e11946407c811826e82571674105830b0256068c11d80ab08d21adc2f382a1054a0a0c081912b144a0cd439c86f702b511a626084bf098e131426183310cc647fc34e8469092a1c5c31984738bce41c2095c59d06160cc4331812b04e2406435b909708de0bfc230846908e61e6482d86170c9a44bc1508181180d425e3318331025609c418587171fea44bc84b820b13d30e842b2412b84160c2c7ff826b1fe608d40c1809d00e627a40cb81a102563f8c2668285004d44be45982d5108d448e24e9122a257011c198849d217a448e0a58170a243030c076511b8aea19bc3db86cd2451445e0608174a12b189c84a511588d60f12887c21104dd39267fa8e490611289618c83151449442e18b8315161943de1438308a1e703240b450cd82460592864c4c3097e18ca862c341078942ee0259044a173126434d50b580de0712858c49d06661a8a850c59909b5425631084daa09f1d345b4904f0d6e2d9480c9094a09f413c5b45097980e3bd2827cb65209e425657f8ebf9d7e41d2827d04f16c941c632d86550a8e301a827ce410f721b3c19a83151686410e30b8ef4a07b02ac0af500f9f4241d2283c34f0a0d402624481688e9b1d345b547b58ee61ed43dc82e51fcf1b3c19a4fe586560c223a6c74d17b63e847f242578092095a7f2d075066a0b7c16b8b2f06322a9c5ca81b7149e0a0c6324fa18e723d2e37b8c0e9def048c774c48902cd3afe39c8e798f623902723c103082539062b5866e9c7b04542094e258f6e1b346074e23862a3f126f3c7ad179924661418139058d1d365ee86b317ae1d34711891915ea1dbe3b78ffd241924662b3865b0caa13cc2a68aa700ae379c185891b12320a0c6b88cc50cce1ce438b9075165d388e48d89190bce175c8f087b70f721b343679075066a2cbc1898319062a293c5ca81550506367433387171c2b483457a4d9d89b635c40e182c49b230bf411d474d9b3a2f5c32d854d0a8e2a9c6c88e1505da0bac17882f306161d326c8c313062e0c6418a8d91165d385619a8739198a0a0c6f3c2d5172936762f391e10f721b3c83a8335165e0c4c18c83151b23293c5ca815502720a0c5eb891b123233041638d710cce1c5c3a6c74d15ea15b47a64d8f820605726bdc2370476082c13b4d718c22186c26d4d6d816608826b4c27b0545357e39087369ab71c741104d4f812a065c101436b86d6460a69fc051016d119632f846497d30dbc5f447d783ce1f5a29cc5110a7134ee02d92369a6f0dec9164d3389e240f2692c38122c1215e1c088569a430dbc7114d1d864a) (ReplayFast.packedGroup 6 0x46762ff811b2339490629092410c5d255e217806f12ad49f62c391f2a12f0fcc30785d7212d27a64f484daa4f7053c74d52798b3a09ba871c3270916438c8f94c7d891231f2907c327241d49de14182c28cd71ee43354d8f9b1e36ca713c14f03f137865e38bb29b1336246f080eb1c4d49d622c845d079d36c65fb81e319fd039e6c48d8501ce36c2939c5f3054149c623883cea4df33540eb8bf6a4d3148435140bb855602ea933c493078907560ea8daa8497124c12552619ace077c668525f8a5201cc0e45255a04612ec60152538aa24234290869ca49b1484317524987ee11d2611c499189e308c350524589120c9c65d812321c549062618550a04f303c7fe902681770c741588241017548fe10789e8a47336ac0ee8ec8a46f0a0c30b82c4a46b15340ff520f841609947ff80c30b0e483c935523180de39da917c06f229d48b628f859ea4570da429d5227840607ec03787a8a41f3f3c8f951f58c2e31b28f4c4871a393f8e1978fe2a3c318748edc147058d46561d7866ea24344942155115a3f6071403a842e83ab36840ea8dd6a127429c2e746dd893a0ccc36e4fed8636469270ad04f0e7136460a58ca29b1f37e40728e2899b7180c8f44c8f80f244820dec5e90379217e2f487a3822a0a922fbc30b1b220a7a102c07902a504ae81e82050bee1e8c095885f15ea0c342f180af1e961ce48e78b9505060a8c1508d8f03121be438e821f0e2f0b9419a412b840a17dc3d1885f025647d48e7871717292bbe886865a90bf1a9480c47a38bee08140958bdd06621e8c1418617058e04e40ba47a38256473c5c945f7840a04ac42f82830f46178c18682a3020617dc5978ab9862e46922fbc6a50c2e17dc33e47a397ba2cb41968d110c2e0c5c5e582c70272293423991228ce7179c0cf82a484bf0f5c907424ba22a10aa10bc3a10b221592102c12b23ea1e8c14182170652336c186871704962bd45eb80af241a499437c83090e3a08142b7822084970a0c18681750652055409c8c650612097c60142178f4604ac8fa8fed049638543398283061a05d41968155027203041848c030ac6085a125c12b23ea1e8c7f6824b201e2cba125c67302ea0cb4186828302aa04e463280c118da3fd41848c03035e14a42c38563040a12ec0cb8d0d053e4854081887702ba0c5c647824a944b12247e946738ce61ad40ba832d05060c340aa813918ca0c2460181af040a030c5128aef066a0c5c55c83dd1f852bbe39b87390e421bdc8ca8317049128965948fc715dd19ce35a8175065a0c3414181550272319424e8ff506120b1c294820f144a34343398feb24293fb63d18283025647d45ee8b2d065a344418b8bcb24ca478419a830b0e6e0c2437f8721040a476a6b6cfeb0cfd336e64b8bdc8f471e8c9138c0f0df21bdc38e8739066a0b9418a8ad318bb15bc6b64a87833a0a923d1c85f0f4640645ca82d717b51e8e35b86b504160c2c3d18a8719b63fb48498c5d030e0a1c2bb86710af2136c8b0802301711e8e1388a868dbb1e8c36e90b09f8302c47e05227971e0b5c5ea522385ee08ea8fac6630cc22f728f7c1b718c947865ee8b2d15e6344418b820717960cd439b86ff0e42476e8918a4d0272319460181af018609225f6c111053d04ae5f68af1025547563b78bd69c47153432d4bed97da475471191cca3ab2b4c8e7c3150d2547363b78b8ea34f046c161519da1c633226ecccc91bb2059a8aecc6502e944fe18c8adea1e7053c6018174a04f3904550469786361a5a7f9d1f3204e49aa7f7c13b19452fb681e812b17da2bc45ca8315066a1ce47f7827105aa2a9a7f7c7b10dee057c33780ab0ace3fca5f6c175025611a62ce84688e2f499438b412b82562fb470a831b1fdd385659790750e721bdc70a4bed82562fb4830cb2f207b0c6c3494bed97da217a7f0c667041e0c2273dc30b0346179c1504bed862e3f82504c48b21e51a5e65787ae8c4f04dc73d45af80d6025a095c12b2339093e5f68d5f227d04ae095824f0506282434b424f865a0a0c18586630cd2055463281390c4e3fd418481af0a4e300c2c3820d144a030c06e8197053e357c085811110ee009a095c175093a0ccc09580c302e2052c885830b066a1ce437b87b123c240f417e82a282570ccc24e90610dba161c8858669051e1a0c095824f16522c641f183350e761b8c36580f10b5e01e403f852d22ba29ba127d0610b0e442c1278103234b2b7c0ae424fa2160cd439b87390e421bdc3d8824f040a40f2830c333093a19a485880c10f461adc328864d234a442c19a87390f623904830503d86164784152819704ee43e481e51a5832e07fc8d0c1510549357e18b82511abe41d28cfc4990d41467680787b51571189e185832d0506198c0aa90b102723fd430b86270c42300c51281971a1a0a7c0858111022a2f1c26285f2a32b483455c4bc781ba2f1a821d043192d461e191816881bf037c8c3518f82ae0a147f1518b853e45fe2e1810322eb445c0ae515181b645428b0c1a102220a928aec19703fd448e0648323201128966328139144a072288bcffd0cd9433638e86f8a0b7030c6014a87a0b62a1c551505b85be0b545c8504f8dee057210bc0d7042d3fbe19a87390dee48346a74fe185061a5a6a7d00f1571323e39086f4950f0b5c5434af18e9a05d256fcfef0669)) (q (ReplayFast.packedGroup 6 0x7ec0fc80950a9d03ee07d92f6a5f3067404881f8a5ef16f414652f188f610328cec2951db5243e099890e852717a4823429185220a4c0b04b6b82364352553c12b207a2dac8ce82db154d126e058849b181d28261928a089b53467409592f114f62b1c0958175015e36a457f874d258109461948250a5e30b6c0764b578b8a2d5a8cec1cf25e1183e30783f308511b0610386c0a03b124c1e749eb87360fa210fc329036e0c9c2458cc1233a0b12076d01d01da27ac096c3190d2503b6096821f08d203b280ec17501da04b410f820b04e2407297ac30f0ba619f2979c30f06114bc60969019043d4bbe9628700a5db4b143704de78a0217e210fc175025a04ac6f3821f201e2cb47128b28a54713fc2bd4e0f8a02383a6f3d00f15fd087e807821e97b715dc2bc909485cf0ccc33181551fea2f6c80a424985ce09ec95182489adb185488846a38c2e1a8a6afc1af1abd2f7609c82c897b715dc6b64bbb8b922eea5cac567046d2e4624c84db212a165c351424d835e161c1264a4f8c524442096c0ed025604b481e8aa716d62f6c0958b6b181e1bd437f8a4f059e2e52527c271041606dc639874d0186293c18c816902ca122408d8de696872d0c5ee8b90a5d70a2c162520f84e206dc194920e9fff09c40db83291ffd2f5e00f801101712c3604a8398825b2c340ba4129825a001c0944b0d82562f5c8078aff059e2c321d1c15d0cda040c1d151dd827610ba7fed2cb1ffa47725ebd03d17ae0cac0588c0f07ba1be437180ef01864ba609c8bb2a5cf02c407752e58302060c0fd52e3816237e2970c3bf17654aae30e86588daf11ec36b528d807e02e2569c4bf0b3d093e14482c681db093c076817502562b1c3a68ad297bb0b3c971424fa51a4aac127812b25c21a945ee8b4396864b8e16b8b6697bb02bc7d0833505ca0b745ee4b9185ba2e42970d28d1f8a4b7e18a831b17294b7604a8152a0b704e482d52ab81da4a3495552db86f6147483352aba5560c54963cadf24514aae60786f70e724a649554fc99f920cd25edc2dd17b54a360ba874d01d94736060825d219b04e460150618b6e18ba725c1c304dd03b607681749a9f177c33c40ed81da353a6d4c3170df71bec19a4d5b8bc2196a647c5e10cf103b66478275049e04ac6ad8a7b16ca04ac57f888f11220ccc6d48b430dba0b5c5b386a518da183407680c31806053c6118549040136a609c8c03018603b6076920c9ab7323c1278fc7043f0b741678b2b161a062635291f481db081c05786f50df21c84371871d01de03b410f82210b4601e40c4928d0499323e7e3906085270a541498e4b043d322e8f390cd24512f765ea8c0f0df215bc6ad424f849e05d2579c54d04010e8e2e18fd6849f093c579812b16d236a41d18bdd19160b745ec4c8b82562da464582cf1725322e30b8c8b066a0c5c59681392409322e39c873b0dee1b8c0ad81030272054c6478c0297bb4a545ee4af5840e0c5c12486c1035e09ec6324ad3859e2b4a487c2891981093e1d192c7049e0b74487424fa58e093c16791cc849f0cac09c8af5093a185c60186a3240a0b240618587035e093a57ad2c715ea2a9694c8a6fa58a1ce2148c6f50df21cb438e82e70522087a530c61719150e8e0ba9027154a298490686f90e3a1bd4057865d025629ec3a68a6f062e081c1d1821ea5b313e40d54ff3851613ae2ea84ea84a31bfc3dd8dd905fa3fca126c25105ca093296bc61d25ab050421752d389f208da968c5e50baa4282967c4f50bf54b362f2865aa04f4b348138aa4a59b04ac96052cb820e05727f9c3271fe53bde7fe8e40863f0c7c77b4017802e003405c4255865e09540608c6d04ba16f4601813105194a9e19792a6a593148431b52c782562b1c3b78b6481a3014406852c58dee1ec40ae82990cd94b0e27a85f4a5830b5416d8b42a57f179426d466b8cd6057a2e8c021002602e22e6c343067e103225ac5d1096a173280ec32f203942862c990a0a57b013c14f52bb861a005490a92b98546013415052b79be60abc6f44bed833a2fb2657ccaf0de94ad6245832702cd4ace18685ef08f61a02958c327195d4abe01f8bf4a4d70c9c935510f899a14948878026a55b07646d5425582aa198c12a80c0a55740645ca51d589f213d41524af5a3aa2bd2890c4932241134626884c90c654aa627d857c9df70844054459b89fe15f22cac6671df505162ca859b09b5050e0a28143004d4a9e0708ca31b1201d413252a5850647ba15ac3210916332415a8166a1ef199487b4047808e01241524d8984d60994293914e81cf039c6c480e501d237da951c1af0585478619591e09f933f2465d4dd989160c9c37f87bb1bb147ae19691ea9d9f0a7c28182a282df05bc7674fe585063f92950c7bb19914a7e906929da19a088294dc4ff20012a1e0888a86a5330c6c19a52978c2e0b1a712ce251c814a5618d8fc4a3b70a0c8ed52938a5e16c2948c5290c5d4a3e1418d10a22f445c906528d835e07e2945d0cd043d47368e68ad2a513052c14f4f0783be3c1a335c6fd0cd536a60578af29b2b36540ef8da8a50f1164207528588da117c20752698a3e49a27dfc20b04e208d224dcfbf01e5070624d8fea827b04f40e04d6d8cc231b4060849d0a4a35b2941c15103f1336e18e8cdaa503149c2cf527f89321a8434f85912129) (ReplayFast.packedGroup 6 0x43449b14b4994be47545a4861d086e2d8a25ac6510c9e13e427b8a5f172e137431c84b50ca2193c2a38a5f158e13dc27c93431742010486881d126c52e8627b91d508260b6c5ae4195807a065225ad34d070636846ee803d05b612d48538194972f152410c827914be2a7427b84f30ade3cb41b68f3496ff3b8c1fd8f04958f297c54e854909e6193c3288c61191e386c33c8479158e15bc13c8f4c958f2b1c16d8ac4958f0b6c2208ac694bf2e8454e854909ee13cc2a3864f0ca22dfc5498c8f1c362a2c5d88a5e96ff1944327854709f213cc27b8a9d1742152416d8ef718c22a4c16a8b7f0bfe187430b8b969def2d4c6478e1b16962b0c5d8c56f1f652e5e63082a5174a2ec40818b9696ff2dfc6308b3c97432a742a484f90a8e193c5d08ef7234229d416a8b3ca3433bdc2a3854905b63fe61678a849def2a74327854709f215245d085ff0c3a185c77b8ff905b62a527fcc5ff0c9e151c27c8549153a2e8430e86171dee3fe416d8a8c9ff317fc5504ef796aa2a845a64bad82063fb25d0c2a502063bdc0ae4aa18636121c8fe9298953b152427c85470c9e17fc54e82a502062a8454782d516f6187430b8ba1172e2eb2550c6510c9e13e427b8a9d15424684556cdbf06f63d72550caa10c9e13e454e82a50ca20e0c1fd934e95432a742a484f906da0e0c550885f15312a86328864f0a8e13e42a48a9d054a13dc27c93511b9601bc5564a9d8c9e13dc2a48a9d14fa2a8420981030bfe0b545a2861d0c2e2d845b88b97890e477c82787be95432a745ac8547153a2d3c2a48a7d05aa2d1430e843716c12a762a38549153a0b6c5474a9d8ca2193c27c84f726a62a8454e4aad8082025a550c413154205449a64aa188260e0c0a8935a953b2a74328829709ee13e49a14a9d8a92193c328854709e62a845cb85ff059e2a2430e8617153a2ab4243866d1ff2477a9a9c6510c9e151c27984f70a922a845cb935305b62a629a9c5cb26c12a866308c8f0cf211e45508a8f05b62d3a550d35315422a629a9c2db26a62d925cbc54909f2151c5558b97177e217c16d8b6e972f2eac21b8bcf0c3a0b545cb536588ee10329b1cf1706da3c4282ec36d1b81369e0e88da69b771214250905d1991366e14b8dba9b3336641b68d9aa6c30d1c7b7535fa69a0fec6ee81dd1e094d369a68dbea6bb07446d0535b9b7e0db46e553598aea2b829abc48d20194d5623184b0a68f3e5c1fd8f6087a70f6c1e989b49f674d1c7d9535388822d629a8d34303a23c5a9a7c1511bb931e62418c78a69b0774771534b80060a5c7cf534980de07229a3c3fb1ed92a862208aa094cf15bc5335345a14e12d29a1ceef06da3b8a9a0c4771fad45ee90f857b0cce45ea99fc283208d4bf62b6901e8d3b0cc434e50eb8a820e5a863c32722593bee92f90ea97d301745f44be583c22f9269bc02f1a6d386e18792fc8c17193486340d981b23bea2e6c02f0005045e19b860a81f317a42e681171c3603e4209533d86360c5c18a8b14a677470414f41bd822a06f299cc2eb058d4cde99988cb086a232299ac1a1053d4cce21d844111bd4cc699283c4a133042c84c532f890612142408a46a65b140482250718dee057c055830b20e208e28c3c0c9230d15569758554998b120c662877709414cae249842aa09b118c82649e9830e27a2994ca35174a2ec49228b7e93d30bf414389e88acb08542b25327890641b2992c46b08ba1042991c30d0d0131e663c84a0a5d3120c8ef51fb86564ba2875d02321d647ea990c2f505d60a8298fc483263b0c6c836531783024c5a98dc31b08c947e603991f8a633119c23883c4821f0fc40874fe582aa3f9298bc1850469011e02390c2a1330fd484c5177a2ee049a8fcd1f91cee391298ac14124ed4c4e1c180cea62340ec1aa86bd0a020a92987c4f509f20a82392c4f722d50ae639282b8a61b0c6c3cc4bd197a210f42218bb697a32f4421a8bc4a6170c3490a8680a4ab116492a52eb83024baa984c19d00a54c1e1ac801309b50a16141832d0585043e142810ea1330a1484c523d897e48f2982c31906694c0e8118268853b33c4207829d0819003e007800d01c54c0618582a2a5d7060c0fc4c2b8dee48a201bcc2b006d42ee27e90ba8c430cb431092eaa5ff0c5c96352c186c20a9277cc0430b5d3b1633182831df1367e03286ea9b2b367c0f181d91b29367e6cf81d103ba36526cfcec503ae367a95fc16d02a54a4e088810b178d31660d184f518b149ee09d842aa44b48944e08447135d49ce24284a0a0e706040c39072a4ab11741e2525380e201ac0a947998f3219b2839c4d9098e49ca826c46b079d17562ea92bea04f0f54949500188f612648318679202a41cc17585970d41323e23d8c8e9cf302d42b78c8a972b1bdc3d8815f0cde02ac5ca4bbb9a3a39e43df46c184fa1b025b4c4f320012d5e5ab8bbb16d12d5e2e38b569c5f413489d4e11855e49ea6d4c3e31eca0e0c6ea41a787d20f2200cc019034d2a9e1df8f42857b169c7a140fb857a03ea12ace1101ca38ba076c17501da073c12a8aa718da0304199902724aa36a28e6c03f217936a678581cf03a2076476d8da91e8d409e55380ed025647d49604da989f2494a00cc01f0032038a12ac17501da073c6d48aa704ee473407681cf0256409c1878254a5fb15e42ef867aa5f7))) (q (q (ReplayFast.packedGroup 6 0x73c5cb8f3521b235d43328663223e3e7c6028bf318222fec157862f09c618e40d94f9fa23e44147cf511f8cca198c6508cab1936326470b86370c5e106431c8365223e40ca882c2af220a1bb41b18d38a20b199433187130e2a0a9c1659105010e106401886371a553e7e332866319c633746768cd90c5e138c018863920492e5e0f38d75118607cc0e78509172e338c5f98c9119ba0df48a18f9f0da1450e1be91d7010e3094016822518d6485c675914320cf1e1c7cfd08904a52e5e28481e71aea230c0f981cf172e14946b28c11195635141be83630e2a1cfc165878723ae021c8a18c43005a35fc1129217190d2e5e28481e71aea230c0f9830105f60b0c0e786630a562e5c1578beb1942326c1be90670c62460c7cf506788ce11b42154b9788ce11b421581cf0a123bcc39f87870e261cac25f81f303ce199c33086630c6218e48fe8b97047e09c42be906723ca30146058c090a6f137c2d08536a0cf14240f381cf20ce30148938c08a0cf12fc284906723420b828fec50903ce073c69c91fd2286352c3268d42a3fb0e345ff4b978cc618c40e785091de61cfc3c3871505961c4c15381f303ce2e5c7cf51e583ce073c1be82e11c220a3c67251a1851e00a40d64f9f97d632841be9143195a19346544b97972e0da436f4b978cc62e5c7cf8c0b1ac20df48828aa117013e7e3318f9f083e2e327cfc589083e2e225cbc41f1615230e18082fb0586079c0e7846708da060410084f91f3e230c28485430a3e10cc5cb8c1119da32ac3a28d44972f35d417d8301058633dc18282fb04ce198c5cb8c9119d20acc21191a1171a16245c44b97a1661c543aa8b97192946865888b0b0c022c52878cd3106e2305a461c18106020bec16181e7040213e47cf86670cca3cd487884da9177230c4578601117543c618082fb0586073c86c90f10a9a119c23684332342324466e8ced083a0acc45751a1a1b2119c2368433234232ac03d8c9aa343198c15788c3115e22ec3008c111a8a34ac018925aa1e3119c236843306020bec16186631146232c46c860519da0abc65550d9a1b22fec1bd8d16a1b30db41c18bfe9f3f199c33284670cc6148431b922109b5079e0f881e71f3e0de467b50a787020e1c68d50358c82360a7d9c3790702345a7cfc1f103ea33fa29ec14f1941079e29e81f103ce3e7a66fccdf00d234d27cfccd5211242bc67b4d078756340a29ec1f103ce07d40e781810f0e33fc66a8f9f1a1e14448a18d0b0cce06343258cf30a7a449c3be8d030a4a493c68385a519f53e7e03d8cf69e6b199c3328181067e141426d4f1b895e1ab270bc50f0a223372708cd391a3e0dc46024d8b89c613846944d8780de010c0f3809699f314049a049af820e26ba60ac3d90ad602b2304c56f0aea276a2e7c3fb09da173a28cc41d0a3218225d8c5110a752e5e033842306cd2ab628f855294bf193c86c44658b1211923cec319090a41b23cdc56d01591d962ab8a5f0a42154a394c30d08f24792393c7390dee1ec4832866c8b67384c20f84b9089e0aee2e7879b0ec90ab67d98b971b9500d632890a7006a0ab479781f715590ab632890a7006a0e0c1b68dcb03ee3cd2155c297055500d68538651006a0ab415d8373234207bc78b42bb9e3607b47a142ad806a429c0e78369096a193c32891a1008a07d48b582ad26963e7c1fc86390556053c75842ad806a19448d090a703ee0dcc79d42ab855e0b8439382ab0e7e0aea155c7290e4e1e6c39f8bb08483013c0d8c04502a500d68e490a70ca206c40fb8df90362429c0fb865123fa3c2c0d890a703ea07dc3288241006a3b6a120c1b1214e07dc328864f039e09047a786391c220f0a120d0a703ea07dc70b41b18482194431c864f096a429c0e791fd055648e419f83690a4240fc1ac903b07f200a402790f1078646b4738932509de0aa4383870b0e7e1e742e784b90b6606c498342ab86f63c5a0d8c05b036208fc1f4848f268218dc2c880c1001e0f3a120c6510c9e48e431c84b5214e47f48e481cf06d2148460a8c171826361c6d58dcb1b660ba4878829709de00d4388819305520aac15682af0e0e364c39f8cf9047e40fc1ac804f264a41d439b90350e5a40841208d8b02da0062388c71121cd47f60f781ed23f948e66ee837b1f1547f66d9837b1e7546868d0837b07123df28d0cdd506e6372a878cda106f63bba854d23903ae4d72796cf2d1efa0dfc7ae4e71852a0a5c7384f359e6a3cea853c4b50a420da42a94fb386da0dec6df4f3586da3cba796c3731e593c1641a82cf10653bde0e88f0a969308946784ac7883e113a54ec51d215112d65a48ac716c612d452f8a9d0a9213dc27c84dd0c9e14843288639268609dc13c823f04323bdc7ae8f6f052e063c383870b0e7e1cac67c82e11e0a3c42796cf6506da3df2782c2a9245d2b1e52f84f709e6194456384b514be2a7427b84f90c9e194431c93431e5e3bde1b68f8b0ad63b8a5d8c5cf097243c25d0c03d23592d8e25a8a5f153a13dc27984f90c9e194431c8b6317422ec46ee8da11dc700f41fd8297268a46b25d8c65109ee2ab452f4ba186f62e5e1c18f5c96ff429c0c94b638ad6376c1c18f6c896b12d454e856b1693297c27b84f30ca22b1e7b6836d1f1112d6328864f0a8e13e427b8a5f158e12d49af8b7f05b60b540e88b490082) (ReplayFast.packedGroup 6 0x35f424f8ec6836700ac0d983951df20df20d9c1b30717166c5fb41b3871606cc604438b89f200ac2388467072a2ab477c83ce86fb119c01584f9155a49c20d9c4f90056119c22f846d17f613a41be8c0d03661544290840d085230441c2c3fb0c7610745da41b3870a06cc6084385981a2fec27c81b50cce1994233845f08da06042ff840d08520fec20e8b9d11be150426d437d97f613e40da802b0cca19847898be7250a17cc31c864f1822107428b41b586d206d481d90d886df199c330857a856f0adc5ff83891a690ade1bd8373180109168488c0106fa34d20dac02b0086091496c80d1036a3ecc69c4245848a01ac233801d0cce11c43328181036a0adc69c84f906de136a15bc24500da326c0378cdd00d6314c147802b08ce0bec1808e1702e2076415782c312a2279c064907d0a5e2a220dac379048a01ac036806f00aa0adc1c28ce319420e2c11f851d055e06d438982a702a2472c63d438b9942338c62b82fb08ce05c43338663060211b41c5859f0a4a0b346b2843308460ac451189a28717119c9384385848a01ac1b4847108ce13e43c242b7848a01ac2338471056e33fc1b7c51f079d0ade122801d0cce19940c08f3509b613e41b68d1e848b00ac0218369012d08061c383731a71079e0f3837f06da34d20f3cd1706e6346a023cd230b3633ca015c0470056079467b4047805607940f3804717ed03de20e908a808f00ac0f281e919fe00ac0f281cf0a1e0df402385050a56192c89386670cc215ec681404781ee00ac0f282011a16138c018805d039e19943308503172e40943698639202617cc1fc8046840300ac0f28cf2835b19943318529058218da07bc37d0a1e01740e7838a81d7199433185290c5902063228d28808f138c1c291488057079c0408047056e0dbc1008ce301d618e407b8d650c0601440158245035a31ea015c1cf1aca452c38a82cb044a30dc015903b06d234ea301c0f71a3e00c40e78d6522961c54165805b0706021a122d2170cad06b63c187b31ac60a3c90440f79a720dec0d68d1f1e6a14946b086030302199c19f8d390c3235c402d81cf048a1a1c62b807101ee1e9a2c1c05b048b414463d41ad8c06079c1a280311c2206b469d86d32026160c6ae84e90f1e091490b8c7a8b07199c3308582835b180c3338661035a35742c1c2270b0506b630182f306021e3c89581ad00921dea3c7c2250ef70ec461b460380b6079c0e786650cc612fc2828d1f006234e4708851d0c063bcc154863708321c8a301c031213d14e633286630c5a18bc20c82a90a7103ae023836f0cc2198c075436f856e119c17d830108da07cc1b785430a42151416286030852198c3bd878f05ae2e045bb86011b051e3e3318b7d175e2e8c3028d828ef71984320c6630d5d180e1bd8cf686df060427c81f3056e02040f386670cca3cd426d836f1a2e00c486c81cf0cca198c30186410ca2352a301ccdd1a8a452c38a82cb1a750dbe23382fb0cc60c04236836f06e21dec1628d0f0c06153446c88a30c0a10a446546038cc61e3c30186431259180e233846d0c0a180c21488fe8f1f0c0417d82c508ce198c236842911751dee1b7837108be11b43bd86510c9e153420688c907f636023bdc6650cc6190631681410c5d14e68a98a9c86df073c332866319b214741b78d2b0a7218b43178419055243648739129221114e63288d3086df33640e7914b0e2a1d5486d42b7808e079c60281f317ed06ce3288c16808f079c02381b317e62fec5ff818d06de01a48c141b3808e079c2968201039e192c0d9805d1a420df428782b70a570df402e91828367011c0d98d16856f449c2cd8d228367192c0e7838509c600c466e8bb10f1a0b2c0d940478c96079c2968201056e14ac29c81cf008e190426f84e10b3635ba320c02b204914e629c840b06c1011e0f3852d0402011c79a866109be13846208d6f044a48f2023c1cf03ce14b410082b70a5614e4023837d23662ec2023c37d1e6a19040158c25044a339490b8ceb0f261e1c84490db19da149467490e9008e3132320c77b204a089c270921719d514e60e7853918d6192c016859b0ef514e60e7837d1e6a0144320802d0a72089403d90c3190e3124292868719051dee67384df204919061be91388a7300ac0168c1c8a570adc0f3852d04022fcc0f38f35039e0de4325807b182214946058f9f23710ade0f38bff03ce14b410082b70b3634f215bc4df039e079c2968201056e3cd42848cdd0a5635142928d410a721e1c3c6873f05963404629838d23ae30bc112809d1a7d14e61c685388a5719043c7914a856f3cd42cd8cdd1a7a016c26f85a11a8214946a2838d1dbd06ce1c68d3a8103230c0f981e7039e06cc15b877b19c6016c8a587150596020468f80311c22021a075c6af1acd02060e781f319c6452c38a82cb0bfe3cd40408ce5051e190c3d9408183e6338c02d81cf044a30dc015808101ca03ac62b8d4d077e14aa3bdc1b311860adc0e786410a1a166c8818ce71922137c882853b0f0e42243bd8cdca20b0df466e459b8cce19842cd510380b642cc39f87870e2a0b2c320850d0f660a3c1c68edf010e475c89384dd005206b4113822518750ade0f981e7039e30145f98beb17fe0de415b4f9f8cce19842d08c090b37089c2cd4b97870a440a0d9c8c303e60c0417d82c303ce)) (q (ReplayFast.packedGroup 6 0x34c54e8c7b0eaa1e340c640d38cce199429084db0a7220fc32783fb1909011e4218a8d09b614841cb40098cca198c20c841f18c6408c6358069215a45643aa82a90f1a18dc0c6852118f500160da802b000a011c28780091e2603e431c80d320fe1c3c3c3908904a6318c07b8c87204642bc63540f78a1e03da069c0090a0619940158f13008e143c00281b50cce119c236818118e2034c2158c9900ce107c12986df10861d4c66c84db054e14a48b682b31a55034e004850300563c4c0c081b501a60014638814f07362fec02e91890da242241c290db1a550026023850f000a034c0da802b0cca117c330866308da06042068d8b00120204694853b0f0e1e2c844872b04a632640d483ff18e205341cd8bfb04ce436c884828f1a5610641c282e1097e44720d4cd2908da117c20681b500560bcc1808a8b073605340d48c708013011c0028be90a1e06d400483fb07fa3034642864b029a41fc8338ca88013011c00281b50a1e192c0048d20808f001406981b50056119c22f846d1a3e011c2068d6307f62a2c1cd81b3029a10ac650841f152d06ce6b182f3060231ec0d4c2a3053229da023c0d31a3e00140da802b1e2603e49428c7b07fa2a2c0d9839a800b034c0da802b000a011c68f8c0500ba06a411e8f1318f60ff40a986c31aca075c8118ce2847b06a406980471a3e00146028031036a00ac6b183fb19ea1d0c3a3874b211240b436c90db158e35946509023037334ec67141a981a6011c31c80f90c92358a07cc50306f9011e28780d3000a06d401581e303b2192c6d88bfb17e603e4023850304ae0ec45f1404797f60e6c22f846d081a30341fd8e13173e2fac8118656800b00ac02180050a063c4c0d48047037231bc2cd822518fe0ec460e4047805606d406980051e26140c1be81b30a1e18e402381d919b233cc8d48d27145a1e1c84482531932408c07b8d2a837306d401580d300860014789850306fa43b414781b30e821d0c84487470dd245c4003918c836718e468f8c7b07fa053c650841f1c2612cc28b412f883a317c3ea400581a606d40028d1f1ac614f432484ed083e145c0a88c7a800b00140da850f0366094c654802b03b233ac68590230b3646a46b7812f1af106ce0da87550f1a07643258ceb1a16166c8d48d6f145a35e2002c005036606d4287864503b233641fd8e12836700140a7817b83b23242002c6451b16143c236845f081a06d4002817b04a61d4c3b681b307f634ac2da82b30a3106ce0da8e1282f7119c236845f081a362c00284290c8a034c0da86570372166c8d4823d02f61d543c68a2d036506e60dc8d0e847b034c32b846708da10a4322845f081a166c8d4817b025e06ce6be8d27083a06ca097c043036a00ac179830121d204bc0a682a30356069425f8225047a30641d88c50825f0bec18082c71896096485a40058a1e06d40158529204600141298c95235208f465390e9189500160158529245e0aa42368467204610ac2ff86450a1e0f440da86630e9e1d4c3aa9013054e40b43c68535077e019c219804707f64464002812e8867191428785a11c260fec69391a919e50efe0159023077e32542d091a9194d04be20f8bb7089236ec09743bf992a166c652438b844a02f21c2d0890cce199441c84db0a5242bc66c426795262a2c2e58a7484b70b140eb9086845f199c331825b250103e61c58c0881cb078c60440d384ce13e406980e501f20df40dcc46d08be103423385ff085233cc1c28d0a83670fec5da40f988ce11b42ff842909f200ac333866508be06042a084db0372008c00a92d901f233cc20e88df07fa0fec6378f131a1503960698267036613e40da802b0cce199422f818101ca150426d81b90046005496c80f919e60a3c31c80791a1e193c11790231a1649bc8b1422f9a16325427683fb0b65039627c80d30056330c68740d389f200ac2cd80e50aa214841be80d302f711b422f840d08ce10a46b78d23070a0182069c4f906fa06cc2cd802b211a1544290822f0a12034c19c855b077e34a466c8d2b09ce05ec86d85b50f010efe27c802b0aa214241df884119e90efe33086631e3636021bec02b0cca198478992850be508be0da802b1a4e35ac6be803109d2436c3a79013223233f46bc8f13190503962cd8267036613e40da802b0cce199422f86610302150426d81b9004600540d492d9044a03e41be8433045e14ac30186610ad621340728c3f21f6075c61240e58762039469383bf18a1180e2b587fc8a57199c3318d6b187643ec1df859f19ce316c11f851d013603948ad443380561984331893111ea15ac69183fd07f631fc7898d6e86fb119c23687f306fa10a447d841d1a5601841d88c4286fb19440588c46845f14542c3805d0b1242b43a79013045e19443278d31228e3602117c46708da10a423884670cc20f3c1f390e5045e23c44828435122d08be117856b03ae339a133c1b309f206d4015847108ce19843318181155a0df4133859b05d2155c3b29059099a0f3c2198a9515262a3c2c4822f8ad608bc673443384ee038413b846708da10a4295843305aa2dea219c6610cc610cc2b593288a57199c33282fb06023672219ccd31aed099e01584f9155a01e40da830505f6198c82c826724de108e54a8a8f0b1229b21bec02b09f22ab40d9805d036a155c3b283e90c72) (q (ReplayFast.packedGroup 6 0xf641ed87f284bb10d422188fe84b7237c21e88ea84af1bdc3d8823da32a057a118c3ad075630e20e6c33f068611dc0e6917f081d073619f834326c906e62b380ab187106d61fd83fd22e9063619f8d2d1a6212947f5417b867e0e241bd8f52824716dc0e682c10c6618dc3269018821313bc01e8b7f0b9d03de1f69287201903962f7933e8107103c8c984108103191c1e1402b89f60d5420384030ce245ec25183e880131574569857a800f00f41a64005800a03dc0408009000a3cd40da80071a9a1484291802a800f020400480051e6a06d40038d530a4e1494015cd3519be1f546ab40078012020467d8009010200ac0918f1318ee039400280d1051e06d45a48231186635440198a2d0f121e3437382cb021202c400380f5010632740a78c008247002404081b5000a3cd401580d101ca0bcc18082a30a5a142469a8e13193a05341ce903a81cb002404080051e6a190c3258d570a423532040c005207600141c780810c7203943e080d28103048c0c680e50056001406880811e26002479a850500a206d40bd9044835304ac4ac417b851e0bcc330866306020fe42f4817b15462ac46628aae82f7078c0ec8be717fe2fcc09785291821048e0c6802b000a034402881b508ce0bec22f830108da0e4477c8d87012e3eb4634806d15224034161817b02e22e8c5be812305b10636072802b000a034402881b508ce117c236818d0722025c7d68c6900da40343e08ba31a96107c656418d8056001479a81b5031a2ffc69c838f0091063600283610056001406880811e263cd414781b507f206341c78c7b180a04bc6b2852919c6075c2c140f787f20d82072c02b000a03440408f131e6a06d41b085e920760e441c780f701ca0fe424f828f035206e45f38bff181204bc2298c110ed214943c68a2d181506e633081e3155e2aa42b584af1aed06a663d8c051a7200b402e87d508a635943b585290db206e2072c00520760e3c25780d38c96359a040c00506c200ac00280d105e60c04823404788ce11b42148bf318222ffc158841d16ed00260028f3500120f44292931880130394004852d000a00ac068846708da412c0d480470c9610a454f404787a24c6400480d3000a3cd40da802b0a4e020411880468353034c002802b01f208c4030cd3d083a0182082cd41083a35f207cccf7083a343a072c3610009011e67b8cd5047a343a004c00901a60014015818d072635741188cfe8013034c02380d307a2001479a802b001240ec5a48231181230ec07c8d6b24c603940eb8d5d0a46339a07cc51f0739002600480d387a2001479a80f9000a0f441b0802b01a20bcc233845f0cc2198c18080d309620a4c35740d38056001406883610cc2198c06985e90d66196a069c0051e6a198433186ad020a034c29281a917aa0f6c4ec423d83b201ea0d4d0351acd063681d8004820b169c6b340d387a24c62024c2fb060214842918d4504b63372002c049000a345c67b83b1071630ba03bc15118e9012600280479a7a166c67b400981ee340a002c0050012011c6198cfb08e2119c03b4047800a011c004804907623542024c59b19f5002602380050cce11c4233866301a6002427c851f06de167c1e3825d1a0d0026023802b07560eb40048d5d020a30da004c00901a6011c1d680488013034c02383ab00120014015847108ce166c0c68d5d010307646734049800a11c423383c7005612ec6148cd500920024002802b03b606a45fb40778092089486183c6808f199c33080811a3e13e402380768367167c12e83c681a7001498c4047800a346c02383af1859011e01580811a3e13e40234081800a346c0da802b0a1e06cc62880d30eaa1e34679859b1a462c5c1d78c2d04ae140c04041b38a5a0024002802b03662fec0ed8cd909764c620d9c043035301ac35d40d380c6463203bc57b1a45002600486670cc201dc9518d2280ef00140048d1b036a00ac03b8d1f0b4e2a3c03b80d2831b12ec1e340f98a3e4c6203bc02b000a002427c8d1b075e30b4023c25719e5002602383ab00ee13e40238009020600140da802b01f24a1433286610be617ec31c864f051e355c1fe812e81f3040c22f866108da10546aa8401035101de0238009020600140da802b08be198423680770a06105407c850f075635542008a9b0ad6460203bc0470756011c002802b031a095c03b418d800a33ea07cc3ab1a9901de1d583b11865011e00286670cc2011c9518d50808f00240818005036a00ac333866503024a1403b850301f20ff4545883f008d01de0048103250a00140da802b075a06cc2008a8b072e03dc0c640098056117c23680091e26103403b41b3805635bc0828c4080ef01dc004800501ee35440158f131aaa19841fd81a9953615ac54c40f78cce1984951407780120eac1d6807701ed063627c802b031a30ea03bc04d005613e403b8105031b095c6814077805630ec03b8c2881ef0eb41d5802b1e2606d40698a8b06920d2c0a880f7188230dc5f1864700ba0dac81940f780563c4c0828d5d1ade3024323902481a700141cb4009800a06d401582f30cc20c040c092850012140c27c8ecf190a0e5c13340098cce1994233846d001210a4643841d0c86210c5468a9f008f43ac26d4009808e107c0048c630a3a408c6354047a50a199c332846708da011c215902318d6) (ReplayFast.packedGroup 6 0x145e24181aa83c307540e981e11e4114160f181df1b41140e87e81d11e0d13b62418481121113a610e8f3e870b02c46fb437d800a32e41fd8ccc84bb0c1412e433f802a0d22174c3d10b0e4c6a12ec0050469096e12e825a846313a417484ed02120df411888df119212041c28303107e1dfc36782d5066a22a418c91f5102908c627482e906fa4cdc27482e909da0df41c2843510860cfc37b877705aa0c0c45791f504610cfe19f92cb02ba22341ff83fd0bc63dba274c03706fa241421a8037021223541c2884d067e23c407b84e889db00dc08486a5004723541c2884d004613a616d889c89af0f643ce43d387b20f4a269c75b0ef113366158776898b0c3c80a44a9806e24a2251c33304d9105671382c2880f0cac48c43b586860d321a4c3b512260d2470a82d7066a22cc16f82dd062e0c64423889110ee4a9440d43b5876a246c18d834923490ed601b89170d4a03b43f5436f85060cb494b434b8d6a03b21a4c4e902060d24471810706950d3624b927a86930cfc1a1847b081d0d060cb82a486070d242504263832e025a118c47f09061214240836e83cf0cb491b41ab87b612820b5c11b1f75008e01188f1088624a421a890525ae22fc08488d5070a0b544264023867e008c49480f78bd238f2011c33f087a241408a80f702820b5c45f401d83ea06aa00ac48f003a0d04011801507ce0f1c0b581e7203205cc07141e7802a0f9c247816b096211e41a083c701860d3426984cd0b3e038401b882703ce24c20b5c01507ce0cfc1cc8303099a13140b586ab046105ae00a83e7069a123c1a083c7099a134c1da859f04c603842c380c3067e0e6418184c5046219440a78415059200dc4138931120a05ac45f440188f2124435384b0876b0c0c26684c5067e1aa42a78b0d0aa10c0e19f8015031b0f9c1cb401582120c0c00a84070cc2063200ac4af002a008c3ec80b901623112181c341091e0f1c061834d0212007401181731022038c2ce88d903cf122c7e9418d806e23520bdc48d085504260bd837303ce0634254833f06d204242768f28831b135c1b48cd282f70da426b81e7067e345468b830303ce135c0848369099a131419f84a91ea606342a9854f237e07d40f786511eb205ec7868f5b052e0ac420083df11220ed445941e78a06135c0f3838106da04241b484cd067e0d0c0a781511e6646fc209932b0945140e1bf838106da135c0848369067e13b49288d3906063dca276c4cd098a461226bc10906d2007400a809709da073c084833f03ce140c7ae8381029e05447c28eab1cca07d40f783fd26864d8c26b829504460abc22387668a07073c19f836d06f23da40a7815103de3a8c72f925726c513b621d843f0832079c251891305d213a601b891689af0cfc47180f711ed12a619f84a91eaa0e1c7a944a986f20dcc7af44a5891a12c2181c30307d10ab632680c082f70cfc87a800282130cfc084844902f60da426984cd098a0dec1c1854f0aa618e41568035237e3d6c7ac84a9082a128c174857b094a3d5a254c5b5039e0e0c1bd833f0876110431e8f0d03d23b7401784ef235a0a5c849444986f60e341c18f54877f0db41bc8db885d317841df4109867e0424266836905d20db41c084491b85129626984cd098a135c485856b122d0426174817b09a6133426284d7021210641b6843b0946242c1df857b122e15ac6e243bf867e0d0c978410985d205ec26984c5067e0d0c1b681090946103423d857b077e3712084c4c5099a0da4174836d0702370c2a78dc7067e0d0c084840d08b200d42144109898a13341b482e906da0e046e1854f0aa60fec96b88a9039e18e41b683811b860cfc16780351b9216d415881091b4a07a46cc44a3a66623dc21b88e2889346fc1564415868643821dfc8fb0ad62412174c33f1b5a0da426284cd067e36d41bc8db90aa607b41748da3077e36621bec49906f90efe19f8369098a13346da83791b72154c0e7854f0c720ab401a91bf1b7a366c1df417b867e43640bd841506da0dec5fc840688670e046e1441582f60cfc86c841517fa101a20ac17b067e4364921840786820d0c203434d891e4312181c3410686128c254847483cf063419f81e7069a0c0c257836d1a8d079e0c6833f03ce12bc1b68d4a869b0d0419f8343069a3cb4203c4ab094a11d20c6c341067e0d0c0c683d11e5a12b425381e7060611d2200c897116e0ed6990904882f705ec19f83b4877f0ac438843b5876a36d41b98db6876b0dfc82e417b870605ea1b5cc3502b90b66141830b23b107362448fb8836b1cd4337403785b206d401b87df1c4a239a01bc1cd006e0daa1bec34324b900de16c80370eee1bdc3d8815f076219ba01bc037094211fc242848106860df493d87cd1c4a20821bec8fb1c4a1f921b7c34306f90b6601b818d06d60b643f98c0f01620dba1c5c0b11e010e1619f854d012a0e6a1bec81924ba20aa1b7c6f90dee1d6c3bb84a108aa0ed216ccc151c8215ac22a8734831b0b6425784ab03190b6619f8f651a3634641a64231812a154201bc2d90cd2134c2628015004615ec05c823106d6123c01b436b89a6133426284d70fd63894485434b8fd604ac4484037867e0f4401b836b075e3db4691834a86d70cfc7008c2d06950d36253834b895a3faa1a4c34b069223ea1a5c43511ce0d261f2923a85b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46fc14f852123820b1486c804680c300545f9800517de199c33282f305f60c042e18649052e0a840308c110ca214845a8889909b613dc86c4061802a17fc15882c510fe08045a34049825e0154020804903da073c030807b000a0dec65e407b800a32c4238846708be11b48c8807b01f2333a030c12f00aa010402481ed039e0184069802f020a350c66e91ad0e1234ea082c02f00ba34dc36986d1206e42248d6913519d635fc07cc6510951034e09780410cc2198c32986ae80c3034c02040498aae0424329804900c20e2423684670852001418082f30542077453a8a8d052e35fc20e8d4280c3001418082f30542155c31c847108ce117c330846d199a333c1c484292322017420e86c3169a172c5d24049800a198433180490686000a024c109005e018427b8aad0aa6034c0ee804881a719843318343056d012618082fb0a460b1423684670852198c54a8049151a2a14302810519da034c96d406183ba155c32986610cc60d0c6aa93131a35015609780550cc21994020821d06ce117c23683b501f213dc2068d0b00c22fdc67983fb07062d2a07cc6650cce108c07c84cf0aa503e600a86650cce108c3288661043a0d9c233846d09b610a4291806101f249bc53c4423802a4bac10043b58cc21904020421d802a0014333866505e60c04150930f0ca6087426d852303f2155a10ec4cf0aa901860028cb5052e342a02ac12f0082001433282f305f61984180814f02a20a7c030803f21a20b0c02a821d06ee0d9e32992c2843b11b4233842d000a0c04179829f05f60c041618c951a1e0acc2108b4080c3001418082f3053e199c182845f0cc211b41198367043a0f34207806109ea0ddc5618ac5068e34a41ff8c7086ef00141bb40618cc2199c1b3806086ef0ddc666829918cd01863308665000a0c04179829f08da117c20785fb00c20df41bb8ac315962b241a3856b1a450dde14b908e80c30054333866508ce1984236885915c22b9426d856b0a4210ac0308adc86cf13cc2be421d800a32d4614821d1a0509161598cec8403150c6f841b3800a333c14a8c8680ab194402a412f99fe01041008245008208040978ce3000a331c60281dd03fe0ed46b286630cc20d0c333847108ce198c98c8525036504be0028cc7180a00bc0ee86611a72017412280870da61b448099037211246b46b1812f1a3e13c48a4819307f20a3c2c2864d226a3592097c0150306001466386670cca0bcc33083012382140414f8c7b09b617d42fd82950a5218e41fc812f1ac90916330866306860912100c005198e01041798301069235340a8814f053e31ec14a8ca108ce11b41008d390856107c5a643498cc2198c1a1c4af0d650cfe02e837b1d8d0c0e00284e509c23332122c2451a9a30141bb8d3884cf117c236853e81a708fc331842280db16d4277863b0b9e1e7c3648b590ada0652020c2671ace01b40698041182e00146688be51a95099e03680d3000a33440208c1705e60c0413383031b020a8432a829716a20dec6a54303802a099c6c18041182e001466881dd005e199c33284f50606136c2918d4b22f233ba181c2671b06010460b806d01a60014668818319de0ac43d988a1052a0e0c64491c11a61099e00a806d000a3344333866505e60c042908055096a193c01a84db1b020a8414b888081a718e406980550c86360a036cd4b002a01b40c186670cca0c0c6b3852309b6099c0f68d12860701b40028cd10082305c332846705f6198c180846d06060b1c5f2863920f50c0e0028cd10082305c03682c1206a2f92036c2a9000a33440208c1703ba33bc6a590e700da1c52133c00519a2010460b81dd05e60c0427a84f7261e3604878829714e901b61658d368083010468940558cca198c9264041860601040fb8d6706f2352a020c33f19de099c020805500da352c656851d0dda1c543aa841f06cd0106133800519a20bcc1808be10082025a19fc267000a33441798301255e07ac5fa8041988e0104644829f052a02c44a7426784ce001419f8cd08607099c0028cd106060cfe0e7926103a233bc957806f06ea3f6c19f4303800a33441798301060633bc0f58bf50082322414f91aa860706bc2768d6703ee0ed43b28d8284cf00141a1826724c2359c1818d830a1a0d22181c0151ab2199c33284ed19de060c957852909b6311c18184fd075a34c2276c00519a21394288864b0a761e243c390370e7e42041b18c89029a32b21a4c00519a21394325853b0f1240dc84081511911099e00a8343000a3344333866505e6117c330830108da07dc1a48cef03a220dc1da8d830a42136c27a930f09ee360420682668953148429c43b585f60c042ff82c5210d0d26957837506050d0e6ac834306fe34c21a1cd59079a0e1c6b3433f9a6235dc1d88c46860735dc6ac83af188d096e83a8fd1141108c61f2906c80e3005411c8235013a40a201bc20b18e60ca41848cc1010a01c42b380370469070617e82ef053d04262ab852116c6154a01bc0150a36022a011c0150c42428200ac01502ea0cfc011803703820ed44824023821200dc21e81c1004612a20e0c23102aa198423d81c0846305cc1a48231076a13b412d831b20d60c0a12dc349121210d447a42318686127493d8173069208c412d42b989221a6a13ec27d057114ae2418d1c8a4f0f9428cc32508c9) (ReplayFast.packedGroup 6 0x1cc92f82591fb636c2015c015039e060c29680050cce0c142388665060e0bcc2338661060214048e090a309b60a7c28485fb07f203e403a83cf078a00ac114823b04e636c4082c045012d03e6002847108ce117c23681df2322384c646401f800e001433282f30cc20c0400f850123820a7c2fa401f802a001c02a800506020bcc1508b5106ee013c0248183003e03e403a8fd881f30154002830105e60a845a8806d05f603e416382d116f903e6233866300921994236907a803f00540038055000a0c0417982a116a20ddc02781030cc62ebc024818308ce0bec236801f0296378451980f901d6338437a815c81f30bec02a84670cc62ebc180846d085a0b1c5d1924516f9034e73b82c7038901de017913c80db005400380550092060c023852d000a199c238866508ce117c236864b00da4644287807701a60a3c07c852909b61df426e837721be1e1c8448253221232340a68bee81f311b4238800508ce117c8c880770cca19842148ba30cae14042fd83f904c2113a069c04900da11b4238800508ce117c8c88077008e192c00380550a5a0bcc18080d30bfe10a45d18b4d2676195a069c015009201b42368471000a119c22f919100ee011c32580550306199c3328ccf0a52136c26e835e80ef001420c841d083e333c0d68c8c80db005402380490c96001c02a8183000a199c33282f308ce198c180846d09ca01b428091c109b60a7c28485290a7610a43c4903700ee29d45aa8b4d032606fc01c8b3d0c0a321a03bc015008e1394024864b00aa19943338183000e01b428084db238214a40d98077083a0d7a03bc29518e901b600a804709ca0124325800700aa060c0d7852d000a199c33282f308ce198c180846d054201dc27e84db0a1214a429d84290cae1e1c5d18a91175e2d448448487037e01b41298b7d083a0c8413e4077800a0c0417982a1008e1394024864b00aa14b403b8d3d1ade143c86f82970f121e1c5a890372112195c0c98253000232941b28419035901de02384e50c96015403b806d06ee143c86f87870f1a42241658253052e34dc654814d181901de002830105e60a8402384e50092192c02a8077031e2b0c81b825d0f1208bc86f8a2d1a8101de02a866116a615b45a7400780aa0124023804101a6139432580071a2e077c28790df0f121e1c3c6903721120b2c84082531a6e31c464c814d17f5001e272866508ce198c236864b03be033c03b80f917d2350c082803d09ca19943309013206e001c33b819307f20a3c2fd84fb1a7a15bc2ba8baa81f3139433284670cc211b45ff8c0d1a66437c1478789202640dc003867707f217ec2c284fb0c9a30242148c110aea10745d2407783be03e403b41058f1218fc6a2864d20f501de801807681f3077c80180cf0c96139469990df051e1e24809800707f2054407c92af18dd03e63328661190a30742fd83b109f631fa069c00508e2119c22f846d197246441a4800301f22fbc0698cb481f3078c5f440d3800a4abc1d68c2080ab011c7d980470092192c002838d06f20e1c65e8bff1a6a077c9278d3d00aa350428585370f1240dc0c88c2f255e33da02ac22f19ed0126023804900aa0e341bc8bfe80ab011c2968005009207fc3318055152a1984549804105e60c0435780d314ea0a842e1930c81a7011c2968005009207fc02a8ff9008e14b4002804903fe198c02a8a9505f60c04162861d0bfe2a84546407b8cc61aca02ac00503be07646584049808e0104024814f00a90186326858521ae103a02ac05503be0184648864b00f60544635407b8cc2198c84082950e161cac35782e10c9a0912030c05503be018403d815118c501ee32586610cc6420414a870b0e561abc170864d056232aa030c64b09ca01943758061008a470413340618cc2198c1a190a680ab001417983011962192c0ec8055053e47040a68cb9191a138c1c08d9e80ab00146588055029e323202ac51103b200143328661055e019442b8cb92382140463385f51c3e19342108cce8093011c002847108ce117c2368303009232c432581d900c20ddc0a68c8d00ca01543754061800a32c40ec864b00c2323415790ee80c30014666830105e60a84238846708be11b40a6841118ce0ffc5a5805586f24642024c14f05f60c04161804703be0c0c29680410cca119c22f86610cc611b421586af0c72195c31b84bf009201847d940499c2e14ec3c3873f2112015402483631935015666e804984a642bc6484047808204bc02a804703ee155c329804902a20dda036c2971a85012609780550082011c0fb85570ca6117c236804909ee0186022919b22d50126180812f0082015402381f70aae194417d865300920b1400282f30542117c236840d00c229dc16a8b3e80c30c0417d82c5000a0bcc150837d00da0fec67580611afd01b618082fb058a33640308d2a8093001418082f3054207dc18282fb08be19842368523255e48bc1ba855304760b1c27b814d081a0ddc0248d23187601b41fd8d6e80db02d45624049809215d42b58ac880932b2c2b78b6e808f04bc0208055000a0bcc22f8661060211b40248bef008e155c084865318220a84606829700f6148c1ba8553181213dc2068bfb07f601b45ae407b982200145f782fb06022fcc162806183a229ca023c0050cca0bcc17d8661060207b40308c0d06ce)) (q (ReplayFast.packedGroup 6 0x4bf438986c88e6b1b3416280b903021c5698685c3175a0a92162c0b90306061c480892f090e0c6c0b98825058a1c5439a82eb06160b0c432811b02ce1c0437b920d0ff11cd605c818703020a7c081815d25421bd238ac92f1202491445e47138616219a162c4870306061c0c085ff0c0a22f416482c502360bac0b3829f08461c02366c4cf09b218b438986cd06361c5447e8487124e060c0c382c9058a046c175832b0da6208c44c92ef02cd1c56366831b09b2133c3168183030e0b7416482c502360bac19586d3101222248968fcf25691b3626c84cf0c5a24ac0c1818703020b7416286cd113d1c4e389871511fa22e43028aa08e2b0b5c45586018c022a82389c8c105ae24aa387c183030e060493b86cd85d61b32384cc650fa5105e0aa84168e070c6418a880a8ddb05742bec1032681105e33183331fe900d60c184cf098e00d40c092fa806b4b9401a86530ca24bac0c1818102a2053c15282c90562105c05c887f0fa622c42be86a511821bae18d8483046115f642a84d5098e06042be86ad1e920a5c7694035a5ca153497581cf02a2053c01a441783060b2415888b4856718e40c181811d363c2c76d8e5700ca0abc14a803922fa0f0c7a8864f1e9d00d60c180350c9e3a6c7858f511cae108420b403583020a9432a8181006a22047388eda85630acc15846e78306060477b8eda8dcb110c44146d3830e0604366c29f022a41ca364c18703021b1e8c582a08d871a342d184a08d7715d42b789208d5b22f42b688b483a7060c0c08df31b0a074c6f6467f8cfe249c44d85c911d919fe33f88830b8a226234dc65105891a1e0eb8ebc8cff171c2e588e88cd722841f088b08c8f244444785c7122917562bd823a82b718fc44f40b982e602e4081815b0cfe1f220adc17302b6191c05c810302e61754335867f154a20a417d82cf101519fe18c91a48cd71aa4333c5b30d2502e60ad80b90ff205cc323c12d104919060b987c8817317540ad81730c821f2405c881c8c830c6431dca6f066902e626a84c7002600842b580b1017215ec6f282990cd5189e18a831710d91826664889e8b670c6418d88288b57060c0c3832b028e1874166416588ee12c20adc1730baa1aac0c1818102b6059417586d710260b3c16d880b100614b440b8437101a025491a4165859e0b6c4058803030e060c16282c3029e060c0c081ff0c76193c8d8415b8baa1aac304815b09220bec13686a10b0e059416787d31156448c80c886c82cb10041e886ab05f61c0438186f70d9616ac6478d5b0ace05920adc6090baa1984009802503020084313815b23620c3c2f080b91fea046405885b28c7b046c95a45b398360a5460f415b8c4e18f41678855015e44fc00985ab02b6040c2d9463f859e230231ec0130c4e1aac0c1818705860b140a5814f0b6618ec0098021016e060c0c082790c7a365429b883b020e378a31ec479099e131c1bb85528c771aac23c84d5098e060c0c081ff0c9e15fc33c46278306061c3ff82cf0632122c3e982c30236187e23981668c13175435582eb0dae0c4c23986090dee1ce418983348c1316ac17d8329259623cc3ed8a0910e116ae16792cb114914b60a087ac82cb14b42d582cf02c917560b98809227e1752301c7392609175660787d08b9f12240c18187063e059c8d3887e8b7b17847eb45b38d5611e464785e10826196c20886c726a9166e412832f10f1160e24a8d6c806f09c401b4555899e060c26c818705860b24196862c8a7f233c44085c711a114f614a8767210114ee40480c910d114e617582c28a6f02bc416451b8bde42aa286c1b72091142e30489710ad625d207cc26b01f20992284c0f10dca1282276c3bf1b6903de07b903b10bd0df618c8473230d05960b28b890d52289c4d384e522460df2272cf4b0e01059630a86a918da289c1368331161e0c4c4d380c9085e046c607909b02c9138e71a841f1ca1136e18c8fca89a70f6c3ce44a98192046c0b24471a2420f2408d858721c5119e27a901688c3189430f804088bf12148c3444f815e4a7a1dac6150ba60d0c1da44238206413a1e2c4d307650ed624a869a86fb4064587437787ce459a1bac6f70f6205747f4866c86cf0f9c200435f8d4e0c3433e4349892211e434f80470d410d0e2cb859100810c8629085bd00810ace15982af1e110ac674c82b11d0d0c1e07687e6811f024c0478026860b19f422c84610d3e3fd40824303a24a4382044c38301110c0618792f51c3640542bb8040808f149480a855d008d0bee30b8cb685e71ebc3db86ff0d9a05a4168c15d1902057a15bc3010cc20bcc002829f0bf509f62468ee484e718cc762862c84c314043404015802a4c2a12ec01513d1096600a929284a700548004245802a1752117c01517b5050e00a814284530054313421d802a2e420a2c0150289080600a90a0838b005496841b3802a308a0d7c0151bc106b600a927e81bf005406f4193802a2f1a0c8c01522a1063e00a8e48825f005484a4105802a301a07cc0151a1101de00a8d7080eb005480d406d802a485202ac01522c9012600a90b6808f005433f4041802a136a013c015004d00ae02c80f522ee01da00ec0430039007e0228356800f011c325806d000e015402480470a5a010400f802b0cae073c03a822f1b6201bc0824075839e11c423383cf078a) (ReplayFast.packedGroup 6 0x22e00d8183030e1bb4045805702961fd4161871385ae1f4a376c183030e1f4416782dd0fa61fd463286ec8e1f0cbc20d419b83363efa381ccf1009a104a376c0b902e91afe02f809b0d7d1b9633887bc89df13bc0178d37052e07748db46e181ea1d22145c61105160b1a369c4b525991b3601883831ae519962b58c388c83125432044e989d237da15bc665056d19fe0aa8fe2824714a409143bf86f60efa333c1d31e0919060a08a4e800b00143eb4057861a015a252c4770949182623b83768643061c19045bd88f616f22eac4771f31039618680e4832b13c40ca42fb89ea297a171c6a905f5007627c801c848f001465a40bb848e02ea124c2e304911746294910e843b0cb410e45cf80264aea12fc0b304bd16ae2798c5885cf0c3c17341ad865a06b22bec49508c21a7a29dc28b0b8114de1f6932a88cb1a9436b43498d4e0d2220dc66125e50a1665f926680af061c0c091ec8037015c330801b061e0a149328ff48037004c01080b70035056e18a88c0803714dc0ad80b10666119400d8183030a106c1ed80ef018649e413a453780ae05d20adc1550a6e119400d8661030a061c0ad830d06120cbc13a415b830e14ec8f7832f07b64c7c4338183030a3f0c061826f0b0e4c6c0ad453b85e61a4a29bc2790035119602b812b111e060c0c38175059e3194458441b9e961b820e9c2db05aa21fa00dc0350036054404581d301620e9e0c181811bda07446f941d3830220b441980b31bda0a546f1408b830e060489b401b806a006c04580570cc206041d380b102ea378c6f681d3108a0f6c20d830d052a20ca20dcff5082e0c4c23243a7874e106a232c845264e213a20dc0350306052c20d8835105a02cc95b441b8162074a1d3c0570747060c0c3915c85e70c6c18b887c853f03240bbc3dd1f82303a02bc17302ee0c3c2e88185030208cc02b829f04e214ec349429f825a200a02bc177061e06140c085d10476159c330818700ae0c24142c3130d2505de14285d102ee133c263818303020a7c13a80351bf215442818536853f05cc14290190ccd0a1635381730ccd05de39480b882d70f942324147830e0604185829e804b00941fc81cd111e226c0a3857d050a1dd43bb86ff0dee1ec40ae866d0206170c0b5888909021f1c0bb85d510120c640b48fbb00be047c16842858afa0fe41d182850b860bcc33643a38306040c0ae85d50dea14b440486ff0f76222418c8fbb0b9e10841968608850b15f432e828502be1bd437e86ff0f7205ac3378889090212842ea88091f760e9c20d872e850b15f414286f50dfa1bfc3dc83a302d716ac1f68fd70c3a202422c816b08590a162be83f905e60a1433742f38f8e060c0bb87af0dfe1754296880911120c6424281691f76017c08f82f28afb21fc18a8335203e1ce439e86f70f621d740af8285850a0e8e4448481232a1282142c3a308b20a1440483af24e50a1609d900c828f00941fc81cd111e226c44c86490f8e05dc8ba866d0f5e1bfc21e82d7111221fc0a38809063212140b48fbb00be03d417941478306061c1958147058500960e68025050a223c3728898850b009416e8284804b060c2be802511da226c21a8901059e14b445e4025804a220c32088090baa21fc18a867f23491b2630a91dc8cff190440485d510fe0c541ff87988c830c642d9c727066900960128013023216ca2eac183030e31922d9cffd0306061c16d883b258a0b3c38088a50a5a319446d881308763eec52488c48afb073448a888f1ffa23822aac5c30af90a1649388991ffa23a20e6c26d039a13542d98927050a15522d9c26d09aa07340c381730baa15542d98d110e05175616e889a8aab131c26c85f5066a1e6439c867f0dee1bb226ac26d039a060c36982eb262a135449382d7117913560c181cd04da1b4c175931502e61c0c211c181058b0cd4211879884db05cc0c181cd017214b4381826d09aa0c2c162426d8d5209b2162c2c510ca3f143fc426d830e060430a826d05d64a2421744d58e06061c0c0829f0d92040c4978825117a32bc0ae42c583021c5438941e78d5209b20e6c4d503ce0734162453b86320c5c0b98806850b0c640b98822839b0a1447e891d0a76218c35d8899258a0b3c38088b902e61554411811b039914ee3b787f4850b0b5c16f82dd0baa0a1410c853b105e212430fc31725f914ee26784c70306060413a92fa850b17540c1853b10a2216c4298855062e41d414281730e6e046c40286ff1dd114ee35d88890fa205cc29d8a25101117562ea861f0c8220cc35dc30b0d91190626784c70306060413892fa8c3f060c42d885310aa20b414292a50236201418c84890c3d17562ea8641112a22d43f792a51f8a0c6440e4641a5fa1dbc18c86408bab21243b787ce89ab0b14354849103ce05cc2ea86a10172006c33180210d920bc480c80e309aa42fc25845d581720bac36444d5877602e401284d9030212ac42f924883cf079c05c889b05ba249a110cc0f0ff1079e48082c5030608841858417104a0c6424484d50dea1bfc18f8167117a046c0f3870e89ab135426381850302057c05585d48443219491480b5258e1be4172871d0d760882211c5c30e72108c15242c58d9a060c0c382c50e6a241c3ff874102e616cc4148489181e1bd437f912302ce2dac43e47418172230418a87139246))) (q (q (ReplayFast.packedGroup 6 0x19b2263c48d22210e2e4378875251e21aa1b3c42119910c061808367119a1fc41eb838a87670d5480285010cf106d619b833b03690c061d9816306010ece26781730f950c062d983010c6a0ecc18c86931002197c24584c687670c6419b833b08021a9c1e881910ace0ecc7f3875e88af0be417881ac86030d9c22b862709160d9c18088d707aa0e2c400430186ce0cdc19c86a706023d7222bc5f506320d9c19b833d067618d435383011a5e115a31ac3670c4f234c1ea838b0ff517d618c8693098e197c40044c78632131a2d9c3670b6617462b58319203d16ce19b833b101e0f540da436786ce05cc3e5836707160f7440f44d5923e133e1ee838a895b0a0c8f04367895a0d9c267438b866e0cec1c58c0e899f1354256847906ee16cc1f384ce8b6712b435585b30916197c19e833b0e321efc3fb90c70fc516ce32f848b067a0cec39786f5181d140e914885c899f122c193847188e2030c0b48fb10e0a17fc3e1927d07ce0a12256c503099e122c25684d5825a2002256c319095a13522cdc61521c113562d986090d261f72256c319095a16cc26a453f8b8a1e62256c4af095a122423f853f0afb23e471287e28a7f0fb4870853f201a0e840a581c50822140490c453fa4ce1a448704503825a1fea278c629085d136634987e289ab1f7471288e4899f0c6432e84c7867a0cec22bcfe708ad06d62b581b488c3030c238442389221aa42584417865a06b220ac2831d9e01b47224171810a05c2087c10f0171075e6eb81d71e410ed628b83a7a022303a1d1c4790d010d265ab8b671772172c5ec41d183a242ca1a1c27118e50c0623c90050572353c1aa42b988f2401480a867905d60c3428086351c59006e01e801a8567190c3248f6b25d1086e172821b0df50a86141930084db082c137425985ea3fda129c73d0eba1cdc3dd831b09061b0c80f42458d520ae2117c3d920d908a62b5901e843b0f9490942018a4219442a741e189f6157c0124013802615f2047c013011d074e0098342838b004c23040478026011a0d9c013060106be00983b4835b004c1a44071802601c2011c0130045005600980148327004c12c41918026094a0c3c01304890616009822e8287004c0a14183802608a20c0c0130439051e00985d0828b004c0a2412f80260802082c0130389037e00981b28173004c0d740b7802606b2057c01301bd022e0098192810b004c0c84077802604ba03ac013020901b6009807680af004c03a4055802601b2020c01300a9009e009877c804b004c02040218026009a00dc88709e23c0a009c01301720bac0458183004a06042818085030e0b7c16d81d30d362262009c057003602e4012808b0306004c0c380210616135405b83a702ea02bc63282d510a9015e0c1818700ae1fe437684d5084605d418a87088173009405c814700360b6c3e84147810a051c13686b3082e05d20a3c1810116060c0128503099e073c26385508173022c0c180250302140c04281cf099e131c0c38eb705410216012808b0dcd01ee20e8f3a806b0ffc01c86e0804b009404581e1006a060c0c081f902a2051c03d801b0b361f4203dc1830302078404581f902a2053c01280850566022c0f08035030606040fc8151028e025401280b9098e13642fa8f4f0b36191c29f84471131009605c808b03c200d403d830f004a1ada042c1e101164b92012c08b03c200d403d830f0616009417580b90306061c0c086b303f607e420a90f30a9a194403c814f01860ac43e9866b0e9e22f203dc0b90116078401a8185030e4c5c2b3808507463fd420d807a8747022c0f08035262e0c4c2b381e10116133c2638183030207ec0fc814f25f6194416482b10fa6006c1d1459b811606048ce8e568747407c45e40b983c2022c26784c70306060497d808b03c200d40c1818101724a0c0a343078c2a42c20f0c59b0746212c0c18187060e078418a8c6510690c1e2cd830710950e8e1d1859b80361f3a1d1c8030632212c0f08307a23620b20f0c08b03020cd45ca873883b70c342fc41d5816a322a0e6c0f500661afa0b5c1d11e41056e0f081d51d92076c77f408b82d6022c0e6815b0ff208fc26988250b360e8c49780e1060d0e8e0c1818509060c6c19a873701c21eec8f1826e860f060c0c2833124f1056e0e6849f02d6022c0c3818102ea0c1c13c91ef02b6105c18882c505ca0c543e988550d5a113a0adc18107460094162871502b50e8e552863e860f073424f817502d609c43a686bb0ccd0bce24f822188d205d20e6c16b0116133c26384d9030e07343a086b324ca1f9c09586630662063c0ba8469062107363a0830682d708841d1808b02d6230443688b520ea073439b88b10f7614aa0b5c08b04421d04359830705e6189c3fc8879125e05ac490462785e6407c3cc83350b861cdc3dd862709064ba4791931f0d1a17fc2d186551239189e17983350e721ec472089228443022c0e6827502ea105c045830b004a0e8c31383350e721bdc31d82208e9f4bb407843a387461d0604581cc84db022c136423d847a128239ac5c70f311c9e3dd86ff09161c9c0b3471d87ca1e6a389c30b1d89022e00d80578116015c3fa871d06561c4a38ec01b01160c4c0c187c90e3a1f4c19687ff066a1cdc37f87bb256a1c9e8da8cc88e3b006c02b82d70fe9015e00d80570dd9) (ReplayFast.packedGroup 6 0x886141867f23f604e419591f918c903be07781cd09aa03b4110903d179908860958b5f0d4a0b745e440ef81de073426c86930dce1afa077c1cd0b6603bc110846915d23f1418a80e123f62e22110c4d3148503be0e6822101de02cc1fb40ef87ca02c40af86f90dee1b8c39c80ef066a030c18a8c03027202cc5684221844216ce0e686c3039a05d4349817720b616ca34ec6bb0d2518fe06191fa8b771a9470d81b325ea04bc309869c88ab0a9c00544258d4a10921fbc4d313f10ede306812e81670f94059856f0b76335c22a83b70ebe1b3c38f83f68b771ddc3bf871b0d9e0fde38b8c5c81fb16ec07e83f68c6f15e42bb80248a5314a431b44d5839a18fc382863f0d4207345e58bcf07ca2bb426a8fc3148a3f14061831523f62e2a350c63f0d420734382c693063205cc522445f88be1bfc3ba848503551a8631f81cd17962f3c35084d314891a861f2900f164a4c7c2348bd28c7f18fc35046ed82e61afc349463f839a05cc096863e89b3136434946c3a01e2c8a350c1750d42073436186930dcf1d3437346c3839a1bb405886650d851bb623486a08d8f04e453086172409136618d84d88b670c5c2d946a1839a403c35046c5839a02f497144bd8d8a12f2104c6c50411163e37b912e882b0c2c0aa828302720cac8fd8fe1032610522b8c1e325590dbe09c836e8ad3122c18c8229203e1e6419a85710ad21cdc3dd91df23e6144c2da858f0f221b1a373c31b062a2e3235fc31b0632291a35cc6b90e0d140e281916a836b06d435f42d1836a0b42005c1b500151ae60da86b88d8f06d439844bd836a12f2362c1b50d891b0e3da8ae88d770c6418b8a068d433894591463f9c4a290a1e5c59d07960fc405745b3862a2c2a26cc317164d09ce87b827289ab12145e7821d15d911fe05a91e688c7159c0ea4339861e06b206fc49901bd07360e6894102e607344a0846306660ce423f89c709aa272426c896d08d2260418b91a5066a040c39c875907b215f44e58443137a16cc16e89928b6711542f792b30826159c776457d8d4a386c06f450380220fda26cc9c909af4b1c2b780b524520b9494e44d588c607344a089cd223625b423489811d7e272206fc69f0c1a037a231c339039a25044e7848308c5133e185819705061b1a266c31b1f963472231c173138d0ce619c89c7039a05cc4a0438b862e41b219cc38b139207344a0833912da11a44c0843b862e08ba1c5c9cf13920cf61ec931c839b0e2c0e6833d0d4e271c26b89c8867b0c6419e838b061e07348a68479202a27242b383350e761b2c21289cb204e0ddc4d84425989e06ca1c5c9cd0ba2272219ec319258e25b20e6c9cf039a26044e491f70f8a1b3c1938334856b0c9c32f86ff0f760ad4396433b8506087a129c253253107360e689ce8673272419bc4cd19ad07360da823f064e1f8419a87370e721bfc37b92b524d6057c0e6815c86030bac6ec41b58d7606d421e833706020ce48fd82d711590ce619b86bb036a10f43f1830101c2403c43a433786020ac435d81b508860c043ee8fef201e21ca0dac1b50fee06d426a42b187da0d320dac1b50d86249436181b5099e20020dac3010d9206d211ec2a90dba0ac20dac23d071606d435d88a7086a22b20dac23d0d760b3c19d843511ca06d411e86bb059e0cec21a88ef06760ce411e86a50d760cdc2b3843518c2221219dc339036a1aec481888b0d4a31842b3833711f10ce61c586bb090222b418a84d8836b118c2ff838b047a06d435d83390902218445643398cba1aec19e8339067616cc397871902061bd43d787610cda419446e88a70876109416a88c702364b7441e4463871608f40da8301067a0cec63690b10d4a118c32e85030e5e1bd43d7866d20ca218445345038d7612042ce863e871708f40da83010d760aa40c486172162118c281848111ba16747fe90750715140e0da83010312185c85884630cba08f419e833b0e5e1bd43d7813914c219b4902906520ea21ca231c59d20ea21ea11ec3010b0608f435d8463090223e426787e288c7140c3bb86f708c61a82281c6bb0942335c1ed87f0847b1aec19e833b0cba140c2be84810e5e1bd43ba87af0479140e2c18300836b1ce437b87370d760cf419c833b036a1b9c37686a50a0612046a4872e8a070c0435284a301820ccc33188dd2596057444581030bc6318418682a50aba0c140d185028ddb0c0435d88ef086a1b2448146e7836a1ce43d886f70e6e0c0435d833d06761974336815d0e5e120436483ff11b906d639c86f70e6e0c0435d833d0676160c23186e70cba1cbc24081b511f11b9e39c86f70d43303c3fd4561865a18a432342f189ee074a009c49507da11ec3308679202a17ac17582f10026158435046e18a020d52231c5e108f61a942328c8f05d605740818413082213f4231869f0d42157403a4301860205d2361c6bb067a0cec241921b0eee335c28b87f08b670cf419d85b28d770c044868301099e1fa2356c5790d01160e09d85828c8f1264323469b8122243c04680208cd718542174251866a094439b43c587a61282142c68d0d16161c2ff8284866f0cdc19d83d9078a335a333c3330c52476a323c6b70d3d06d61ec81b48c7f41d443a4635866641e2128c2510e4e06dc13c4627a2d2022a2fac6a7203116ce8e1815c8aab1ec437b815d0aaa)) (q (ReplayFast.packedGroup 6 0xd3618c834c8e2f0024077434384160d0a233c64f08cd1436194850c860b1a9418240bb8cbe02ea29ec1df0a791c5601c87488103077c04045258c923b8a0d7c6a5035d0c761e4831d0a4a0c0a2efc31706360c645074565862e0c6c4c541af8bbe06ba0dac0f503690e961d285648e1f052c29b458f8f62163a378c0452089163e87c858e863b38e418e443180de053c218431d89260f2485f912506391b7e1ec89dc8d8704fc99546258c4a1542356c55d24591a762e48a3e8d2b13c488a462f89e64b4a312c521085d18661ce839909ee4232307c6370c560b2229dc3f30a750fde0cb83f68c0f152c822453b8c4614ea030c061082117f600181dd1b4d167e2cf83fb07fa0544733459f9ec605441ff8e5a8ae3186425a85528a37147c9334519808a4cb20b5c16b03b2077c764416b82d63bfa24bc4bf1c4110c63d4842e863b48742cf42e9a1064b3a110c38d070236da0b8c497027605c20c9c47b0a35033e1cb8045073901361ec8518804f0c5418b897a8013009c00440158a420e72004c04d093e00240c9817502760fa4067932b0d6e1ad4905842f08b60fcc97086250029064e026849f02ea00240c980cf02ea04ec35a831d23b9064e02682212449013624f81751fde127c004843102ea04ec84c8221009a0fa499586ed08b611ac2b881b303260f4480e82e90b0e27747db89e28ae31cf4359404d8442127c004843102ea04ec84c804d2242064e06b808f032510c636481748443127c0ba82b1093e08840ba434d86360c5451542219fde08841a68fa1066a0c6c18b874108862ce21a6c009251e08841a68335062a0c5c584844316210d3611087390dee0574081873b0dc6127c31a80c3001205b41a683d107a610c4067434d840a03c2110c009095a1b2499e8692819f0c2c09d834d019e11b41418c9304422fb438a419382da064c0a944ef8c520b2226ccfad046d12de187845b07e619f436190148947082c38744418d4a128a1d4d2cb13810bee1d487188253011489841179f2a16847cd402ba01e2cc2004c009004f127c15881748013127c0048117004e05d409d802b019d009e24f8009022e0bec0138128886310bc18ec691049504a638b84850252128466b871e82531ddc37b812908864b2c4cc42fb8d6e0c3c35a81550276482c1a68635085e116c1f983f501ae189431492f70c6e023c7f08681038a13d42b8415b938627044cc8ffd13bd04a64c8812785ba270208bc009004e4892004c49f02ea045c96b84930c1e1ab4013849f09463fbc09d834d0dda002422d846b07a206cc93390d30bf6388c26c4117893e05d409d8fef004e19ac026c3d3009a11044e289bf0a3225fa026c97d137614644da4027893e0c74013804d02ea00ae0a0842f0c564cac1fa83f322de0aa41b4841902c63fbc1958c930172035c049815b0496049c77d82771aea00ac2fe855109f213cc26e823722ae045c0948e9a822f399475581171eb9049e04982a906d2073c0cc8153009e0e6c2a585f9024e0bec094c12900ce10c217dcebb1b2613bc742415b81260cac97090ff07310136013831d093e01343038175019f4cac1f9842f06d2058c06792911ff618bc82685210e2a035c049802a819f4cac1f9846b018218d419992e10e2a024c178404d893e05d47f780270c0e0c7424f83db00131bb4995845b03660134217861507ea124c3078008809b058c995842f06d21064125904d184e1c5406b8029012600ac17d838f02a6013485484b7024e1b7c7928ec9019e3c42093cf8b1dde033c7ae402b9aea00a424984190d3a0d84027815b096e00ac88987530eae0a9c36c8127010e03d46c6402b9cca3bbc0158dca896f3aac74887231b250026869859f001217ec1078e2304ee196c7a192e1072a0bac0a984b70471009e24f8027028245bc82b842e804f124c24f86ad0d6a1adc1878607265610bc22d846b08de0fcc1fa86250d2a4bdc34883cf1fc218dc20d81c50d02028c27a80270d391ab624f8607085e1cf430a86b28c0f127c4fd4447861e177c356431d8832127c1e983e90e9e1d540ba81631fde04ec758831d055241dc09486f10f4a181c398844708820ed45e246078c864c7c30347558e9e127c35a831d09e30504278431d893e1d3c0ba8fef2406111c2208b85163e0c74349474f893e05d409d866b1fde0f4c8ee85ff0e9e1cc6398900f16351d3e22087310e83403c590473d861e124c307932b085e116c32686190c6e1a02398c48309421dd43dd91de8e5f0e74393c39909ee4112178d26707320bc41ce471f8d42110c4df44d98e3e13644a7471f85b60b544c640158c6e48fc00a469d849610ac1f483f50d391aee35d8a3c859b12ec166446188c23ec238bc93f08862512166c283059915c6013839a8467082c138823283af15c40eb471581161c261fa932a8e0b15042a380248ddb18642174171865e05c2373c3f308590ba6995904d05d24492362c289058504d609f81348d8715e42fc46bf8512106a35dc5cb0b8a286a09ac13500411a861ec89d88d3b023c1cd44d9859e25421fbc1c120be0a92173c30f0dad03be0e684d501de0b9c1fb90190dd90fde35386ec85cf073426a80ef09b240f40e6869d09aa03bc23c81cd0d420b9c1fb46a184ea1b1226cc6a709b119fe70d80748b67110c56e4517a022145a1fbd00f164d) (q (ReplayFast.packedGroup 6 0x1b7497c8a6a821f02cc12985391f8a4a5488b8313267a0b7c2e185c5027229c4543810f1641094e55f82b3158101de056807302aa127c59b82530666191c35b8b3101820f942c385970f2a15b455e800906161c5c139848120de128418a877716221ec403b866d0b864552129c073015a0ed459c40ada01e01cc056823d087a1c5c149423da01e2662056d00f015a01cc11e831704a610f422180ef03264b1c4b54253862e3ef437d423d862e1c5c21e87170902068e350906c815b01cc80780ad062e068c38b84810357095c19a41a3815a0c5c14040ad93be02b4059c43d0e2d02b618b92c712e901ce03980ad0e2e02cc0d589790836068c013897b13161d2411e41ab80e602b405981ab0e2e12044cb84cd041e26720d5c5e30836068c38b848103560e2c26686de83571c5c4d38435137e0b5408a834112b502ce056871700e6403c059848116020f94118931f062a2c1c0c48afa8167120420d81a307b64cf4118933d161e08f459a40ad80e606ac05680b309ae258a059c31701664b1c4b240b38bc60c3418b91a5066a040c39b8739054a0a8c3dd86f7050e14ac0af87190d4a03046368c610c26157427f8024815b06ac03980ad04a602cc559425387ca094c98f82c484a7178c12942c595823f147e1863f267902b618b80ad0a4e08c47e28481159a110407742538d4a03045778c60815b178c186831704624694240810301de0a94151909902760bd405641ab835626140d5807304a60a4e97f896484a7178c186831712e2081c12986a508c5094e4ee8335234a197c39b81031ad21cb211ec60518f106ae039900f160208f40778abb241a1bdc3bb8481035508f622084ad15764cf47e240ad82a6010c05c4073852608f41628717090201cc60a899a80e712041f28307160a094c83780ad09422c1c18983150ace1ddc57d86f70c2e04e453082f7058e300c16482ed05fa057c03980ab00e2079411d42c5852608f416289651336187c4bc42c5852608f41628b050ede2aca162c3e5062e41d439b87bb0a560b1483792fd01de1b2456642c5a0ea1ce437b920d159508f611e841506de11fc01383350e720c2c1628fdf0b1d11fe38b848107ca02b425085670eee1bdc3d8907102ba19b413b81030b860d021b7c23d0e2e12041b7843b887626221b7c41509020c1c5898323862a08c2183c4810b1508f6191847f0b1a0dbc11e8963004e4bf211ec32306de09d423f858d07ca08f426a848120de1c7418a8ab4847b4a3c09d8615060e08f42c38797156916364c48abf07ca1634909447f862e08a418b83350e721c6c2e9847f12e9174e191858b0b1b1b2424084d48b170f941c54323864614e41298ac10ede262a29cc989157e4a5459d4323862e0cd439b87390f761bdc295822915f248344f1429385262c044c28323082a473c5874323930a2aec7e2831b062a2cd41b78b0e85270a4c8078996859b18447f9429386460c5c80789db05260b344d385390ae7065c162453985aa256a149c30b00121c5c24f86b3052610d44df42938bd20a4c99f865b0caa0a1c96442578e72095c8364323a01e0c5c4ed82818a16407a13fc9c5197626820d1c333034509ee729829505323b4c9048f488197122c32f8323040e48a437a86ff0f761cb495a827b050209fc08d82c70bfe1a3c2c6858b01950bde1968617049f04cc127424981860922008c011001a0522110c2f704421d9a17bc37f070e0e246dc418b9b9a0de46e040d381a60b0a086c2f7233104061768538819b0a2408681008197081c3a0877924d615cc0c580cd019612f2148c207052116ee36087be82ff174c0bf8b66816f19f480a84fb016d15be37f863d1981118e2318c6080171cac005447f8ade11fa212d0592641085e35285ba841f1a94212418188f61a040c0820f042d19ee19686a28ba70b6c16e8aa28b8306442328d5b05d644348cf410b8216044401045bb866216ec22c91ff0d3e164c33f45a987da1d5a2becbed004114c629885a8884b386c1878c4f0afa109417a85c120c6174c33d45c188b615dc31b86750cfe17023bdc4fd082505fe16f8a7a82fb05f40bf872c8343068401041ad861a06b23bcc0b5251648a2148c0b5052116a62d483af1fe11dce1f383988edb0c3c2bc84f50d011d9e7af83831b99066e187857903351afe10583290d7d13b622484ec8ecb0c7c0e642d181ea0b423b0c6a9240d091630a82448e274ad40da926a898f046c263469786161a5a2f5c34d0d2517661388c54830317642f58180859b0a0c0aa82cd0e26083c73d85d703011d7e10880208ebb4064580430594a611a459942cd82aa1c4c03b9154841b4d645df41a38616198c35285e318c2386c2bb830480ef065c331830b1fca0834196828302aa3f840d181a100ee050c85882cd180506162bc86710aee061473981808eab08443aa4685a0ea2c5220dc2830656055420d820d06163f84342475b85fa0bbc1514697832e08ca342c5e31cf64ae403681431c89086e18d86850d2e0ad410d866e8eaf11ec90f80128eab0ca4852474f863629620b0c161068a391a3a4c3d907b626123a0d229016a4a72360c3250cbe1b0239eca530ee627f22e9c5d300491cc691489708e3f0f6c36f4719816202d44bb44b787da12da350c3db0d4115c62b885568cff1a9433f457d893215f229ec64b0a79) (ReplayFast.packedGroup 6 0x1834309831108260d4c0c741ffa1e6039a0f2cdf7087a3ef20ebc34f082504160eb81052161075e08282ac804f009c83641c380ee070c15880ee838712040e183b504a62bdc38f92128387120406a81c303ae265c4b882cf25fe269c3a6898483af120406a8337009a25944b182cf0e9a259a0e1c9dd066e25da097c3d9263d049e74b841f1e61048e757841f1ef501de0918077025e049c0e1900f156d070e00d8fc705ba2c7a093c127003504be0e186c9024601dc0778481025e25ac55b831704622b82097c481025e08747e38b1c825f4bfc4bf41239fde01dc077848103ae048c0978fc5062a10f43a68b8483af01dc0e186c7033e075c567832315c1075e7e2821d062a2e0a0cfc19f12d501de0f281c30c6a030c0eb801b0d924b2c37b8739088607fc83a8abd00ee2cc20ffd075130d07a616e897283c31ddc3bf86f70d9e41d416e8226838707840f481c3076a07fa0e1c1e9038607844bf89c5064a41d4241873720da1eec1e8828483870784077848103d2006c0e181ff06364a541678ab7159e41d409c832b0e6e46948368bb30f76040c1f080d725d2054c56a85ff049e023a0ffcae71f8e2c820e1c1e9003607844bf856512d6271483a82070386197c39b872d02720cac8fd8721049107a60f080d503d207fc94a8ac5059e1d3456741ff95ce3f1418a874d170d07a60f080d513220b3c3a689a083cb10d407741e183ae006c0838fed00364b2c37b843501de1ce416781070d0a324c06181e120ea2b041ed8fc283c315948d241d7886a3fbc07741c3938a26842dd827e83830c0426041bd8d42128206ac28f01aa0a4a0ddc315145105be1418cc0825f04bc2d9816e834f1c1432b4171865205c20cfc4d7137d06763b289aa82e306dc98a416f825e2baa0a3c449011d04be21a843d15c5048e24f80ef087a1eaa085c283027a042c06dc1590ea9035624f817501aa048c07080db0d8e0cbc601813702960a943ad812f0ce6051c0f281f304de0edc32b414784d609942c981e900ea195a097c2791b11036e2eb834081ab048c06a849f01c243ca06ac12301b60c340b8816f01aa300c0988137029604bc0a390b10b32164c02a82a3054a0a1c0cf41479806052c18690c909a206740a38a87060e01520a3c13702620cbc0aa8183028e0844139419d861a1274197926906420a8a097cc03061a0cbc13c84410bda176c097836e81b70bd409140d581aa036c08592be82e30a0c09c813d18064afc06a810a82471d340dd849f017a048c6518fef1b2203640a78183150e067498481710bae17a40ff854d262105c60918ca3017a03640c18a871b22053c9848fef01c2127c10981e106a2069a0b7c13b05a205c2091cd9102461d6c13c92a6824706ec651814f04ba36447f780e1093e07040de847d0bce175c15b814502de0e8401281230a82069a091c0ef0902196409181d703860f2212ec49f0d65070e1e8825d0941070605e8ca31fde364406c814f030607041528703042507067f780ef090218c465181371b2203840dd849f0d620cbc10983f7053a0704137914f0a460f241e883df03850a767f7821307ee0384826927505390f7e2828fab083a3e1212ec7770dee1dd43dd83df241a29a465d8a5c83ff07fc359844e83c33fbc1fb821282e342640b841c383c212820ddc661061a06ec1418139027a3f9486a82110386042c15141bb8376178c12e8a871946060c224c0bd01b109760dd85e3061a0cbc0708ca3026204dc13c844083c31ddc37b87750f760f7c90681e0842703bc24f8bd1087a10d418d87ab1f8a2b8a0f0ca5d05ae29920ddc30d0cc20cbc24f86b50ee23fbc10980bd01c2328c06c8183150e2fb42f685db05fa051413781bb04ba078433a816e84d33a6c2108f50842709e4186832f093e03846518d91254e04c409b814f05fa084410981c10882008476785cf19e2176c0a282690792148c4f5443386364bf21dfc4ed08920efc21943418bce0d0409780c088c73ac420f8f7c889f14a432c43418bce175c3268340833f067c09744419b12110417e92b888831d7c6c4407b80f63d4220dc5450a9600921fbc5f10bba05120b7c15502dd0f7e4a88cbb12c10a8e19781550b2a0154151436fa60642c21a0c12f21610c1e0dd8fd485eb127c64b42e58566059a168c11102a50b161ed810e8567017c168815c8527006c829428d8282095e315842e844f483455e40b98b7e0a32056c091201501ce3b88115061601cc1fb407787ca3f0a039c5ef2566089c3d1401b815a01cc00d8b0300ee02cc5594077815a006c4bc8fc5062a2bec58091fb07ca030c7e1401b815a01cc03b801b130e0a040c9844312fd006e056807300ee261c00d8009087a135200dc077015a01cc4c389890566262c4b18989130e127c35b898504ea03042b68f4d0b0e16445b4929b2552432c3ca91f11db63d3c79783df0b8a006a03bc0ad00e601dc05c8717087a02e438b84811662094e1f2810fa422303a05cc10f04a602e412b8281887a03ba12bc19308862ada05cc27506663f1418a82df087a03bc84c813b251e02e2129c253076a2b02129d29507b60b12087cabd252a3f1459c82e5062a113c58885670cce4acc0778435163d01de056807300ee02cc13a810f157e389455d410f821e0ccc24f8fc5062a0b7c21e80ef213204ec2b080b98172))))) (q (q (q (ReplayFast.packedGroup 6 0x1a441d281c481d703ac50a85c5143903ae2e3869c81b7192432586431f4d03560a084ee819b00244ca82dd13a502e635d8a56816f0ca40db9205021a18841ad826e815b0c6c89640878636094202bc6ab0365009e004812a80470da4043401b89120df2004c0230636075c7e48023015a1bac01380d50036082c0049053065e015c28b80b6815b008c18d81d71f92008c18d802703ae035400d820b0012414c1978057090208bc4d3402383ae120401180ad0e3e043a056c023015a0c540eb84810dbe41b2056c02701aa006c105800920a60cbc02b81d70902008c4d682531731015e18584151fca04e420380eb24ed013633081570165009e02b80b903ae120401383db09421dd43dd80ad1976013205cc05703ae1204013833d132d015e0eb8481004e008c4ce8b71020a015a056c1d70902006c269874d004e061202bc023181e2672026c98d0dd62d12013c027076a009c00d849f15e2015a013c1d709020b1401381d70902060c01182c513c5009e013804d076a015e167812f134d009e0268027061e015c056847b20d21784223857700da39cc0d383d3263d02b60eb8435025e0ed44df405783ae10f4026831b0906068a026c1d7009a10d421e8481019a006c01380db015a04dc05c805708f617846c8841080af120401181e500ae0c8c5e040db80460b3c5cd40cd83ae0134240801b0e9a02b6011894904a62952026c16309a6013202bc023086a2e1a026c02312921b7c3ce401b809a006c3a4931e809b006c0118b350046006c013871713161204129401b80360ed4056401b803602b419284830355006e05680270e2e10f4241804d0036042c0b684cd059e269c8fd80dd01ae10d44df85e1019a015c95f808b008a104a056c0270e2e1204056871709020682056c3db0715013606d80ad004629541da804c81b7008c02681e1265e094a026c0ad004625244a1804d126d02b609980ad08be0ed4242802304a62cd2056c485015a036c60a898481b7036c0564183804630544ee40db83c2073421e816d0cd21214011849f0d6606840c184cd0f3a332c1e9866d0b860b6c711895a815b07840e684850046036c4c5898519ae02b43ba40db81b6042c0de816c83cb008c21a89c4837b009c18781e1039a12140d0804d248a265c21a879d137e0f4c83485e10aee0b6c4d3857900da457c4ad41a180461b7c1c5416d8046278402689d88217008c4f1804d13b5036e0f0843d039902de60789a68047008c05b82f301a902ce18580db02160a0c741813d0341008e01380b70166008c4cb84d308d22862011c02700461c5c24080b702da02cc24f8469208624e41918a1082db1c5c24080b3004602dc24f831908e608c418f90431319008e0f080ef090202dc0598027042e05b40118469030b0e9c0c240238166009c10b899905be0b5c4a78023131905b605981e101de134c0b64183932e3afc4cd416d887a266205bc2930167414c0138717090202dc0de81e5058a009c05987170902060c1e2816d03ff0b3c4d341e5837a009c38b843509020b144df41bd816e009c38b8481182902de01380b3041e058c05b89db201e0c1205bc0270e2e1204059820f08d202dc18b8253131102de118843a816707fc01381e101de06f43bb86f7181e02cc16781e5016d07fe0f080ef03ca06f43bb86f7181e0ea205bc0b7135107960f082808047066c01141e18012009a0ddc319037503ee18c80fa8167009c00480ef09020b1401380b3001203bc2408c1503c102ce01381e50166277c8078469166d079605989df09a6295a0dec481087a06f2011cfff036e008a0f0c43d13b1075e38b80268387148c16441a580da19620c7c6150cb1061e176933881831274060867b0d6d05b624c816c830b335c50c4183a58a1dda0c0c2d7168905b630b867b0b22165c0c38e73034d02de187847b016e0614187818082af055c35f413782aa128a07fc29315fd02e607f80b882670a3c14941318d4e0ae208cc4e9000504161f2921081f70c5c506403b807605e435c822281cf050412540cd82660332013c02720a502b637f87bb06ce4ad2054c11902ae102203bc0b112d1014e7a68df90162142a013c077004e014c35082b10501014e05e8077004e0f4c24f80d5038603ec1e8827500360ccc05480dd01ae015c073858100a609ec1ed850a80a70d4404980ad00a5039e35285e103221dec06f40a9817a03ec13a91fb21e6300c07386dd02962bcc029818301520bbc23285810a1609ea013c49f01aa01dc0e180fb04ea041401381310d6e2a9c0604131893a198c0aa849f08f60ac40778137077a04c43134137817a0792098c0dd01ae015c1f48093257d009e082849f01aa01dc0e180fb003647ec31a80ef0902009c0f084a0820b070c03b810502720bdc53091fb011602440898152820b01dc0e1849f01aa03ec13a858301de120405e8027020a04dc0ff4105893e035403b81c301f6160c077848104ea041401386dd0b0202f41f48131026f030c06e80d702da142402b8204826343cc6018d8f02962bcc0298183034a02a417e8215026219340eb8074826342c4275859703a61c140c3850680a70d442098ef100a5041635285c081f73bd42ce901901c2364465180bd01f604dc09880d90042041435b818f19a60f220c7c47b06a2413420741058666198c0aa86a5020a) (ReplayFast.packedGroup 6 0x69602381a503ca009c167800a834b05d43a68047201e07f20a1c1430d8a00820c5c12102e906162e385c9177d060e0c1856b14cd060e5318575155506061aa900504c1045e23b9020819b033408b85a30b4a3e8a0bfce25178505b618d8317037901c60df863700e104860b9800902e63fbc09092d704fe1a4a0b4c5af078d04ee35e81b106ad04860b986c91fde09bc0eb85650276011c2c483350e6e1eec34485ff085d031e090848b0cbe031a0b3c16707120e1c1b98dc281bf1aa406f416783160e341bd8f7282c70bac911415788f21db2090c48b1775047e32a81090cb503fe7d692bd06ad03367d78fa50b4e3e72065d357029616f202fc6ab0dad011e023894302e609a2023c0cd023e09a402f89db0d5603340ff805f13b603fc4ee80cd0fda011c4df86d705ce0bb417589710e620b6c06586f512b615bc4c2404784d2017c4ed847901fe277406692cb0dea1bfc95a926b0236030c090897102ae058c4c29205036e011c660416381fe277432f8319052203320abc0cd05b6256a090c1b3088e132430d81c3034903fe06680ff023f0b744ec40ff84d2033417181fe819b03fc4ec80cd05be256a066c11f12e2002c06689dd01fe276416b89a7175a0b6208fc0cd13ba0c9c96340cd819a09a400580ff13b20c3420b82d7134d047623c835e81ff002c1348729019b017c4ed409ba12e091430a86590caa13d40e9405f8fda0c6419a8799203e1cdc39c84e70dfe1eec37b815f02ba00cc06689dd09161a2c8f992b524d6144c2da855b00be03d404d84bc819b0c6407f83350e721bdc39b86ff019a09a43f6811d039a122418f8a2502ce269c15982e30a7e276208ec3350e721e642e182690aaa26fc29f8c3113b103fe18c80cd04d23ff439a89bf13b203fc4ee849123d607fa066c269019a277435489d905ba0c643f6853f066a26fc39b87390aaa1bfc37b81cd021f402424482e4819b1fb419380ff137e3ff40058335203e1cdc39c80cd0dfe1eec37b89a7256a49ac8f9815f02ba047409082b50436026c2ad80330486082207fc327091609a423b865d066a407c39c86f706ea057c1f582fa81e73d3415e8f4681d7401426c40c78ad6031a06ac17312690336141873703821ce2023c2ed008e0962064c3e702ad02de1ee849a80ab29442b58a56806f03ac05c400980aa03cc01b80cd0012403c06481b701aa1d3405b403780aa03cc3318283004e081c13482df09ae06a410b830b032e00dc741826f02062ae205bc0ef01e60154066800901fe03b418c848906fa032419a87370dfe40240b380c3023602da07fc22d05ba089a079c28101e6043c140405580aa0a0407f810f804e081a07fc055050203ce16b802704e5015602a8287019903260fc82dd01fd0156013820705be08540eb828324ca05d41958c65254a06fc13780c9042e0c2c0cb8d0d1fc23a0c2e18055020645d410240c98cbe41d439b87390e4218fc57a40c79c820dac61c87af00661bfc0be8167036a05a2062c393008a45aa03ec64b04f5015e1ff87148017002c0c18a18801705b4005401387da11e4330848d08ae004c2d484750abe0714772400b80ae2db40058b6102c62dc483b818080af265c272810f00162d8403e8ac9018a2dc495a811b0dda015c0c28b6e818b265c0058b610632043c3b0866b09522c0203ec997021e002c5b08c0f0dea1c8418c807d16e21d841228b010b0e032203ed03d132d002e4cb8319021e224c244817f16e20a745049009063e059c58080c3018a031c5a2811b023e123c1948c0f01621bd437c87bb0dc644b45b6828b05462b2488d8b6f08f201d41bb83d1169e03cc12f807d00160b82151cb010652043c449820b0ad22dbc70d8057028a392a14ec4e5132d05fe244899709ca265c8c3875c801300240bf429380120d220d4c00903510a3e004833e850f00241a540ed801203b2142c00925bd0a060048b4284ff0024885427b80123492139c009134909be004898284d70024596426980122742132c00908950976004844c84a7002422842518012114a127c00916f109260048b928463002451c422f801228ba116c009142d089e0048a4a843b00244ca4217801225ba10ac00912b1084e0048aa2840f00244e94205801227520fec009165107e60048b2a83cb00245c741e1801229320ebc00913ad06f60048b2e835700245d441a780122e9a0d1c009136506860048b188193032486e4199864e122c2aa87bf0e0233240b385ff098d05b60048b6502da2db435586a916de2dc40c2c99704b6224c2b44183801205cc5b2416d80122d940b68b710d4e2dbc4cb83191f8a2b2416f8a7d030204dc580801b0a7e2d843208b5882db18e40b1c32709162db44cb818106fa3f145808ac9241e0b7c53e4157891611c209bc1370686243c05741379ffe04dc13881b7033208dc76184f3012207f209bc343026e08b413881b7239a07e209bc2711ffe0d0c0db820b013a005c5eb90bd251a01c40cc8ec309e607f2099c4f31d8501d623c86ab0961006624883e7084611741e3842308b6151c099854d04ee0b8c354849101be166c19980ef003209a403a86991f6904ce3548133026d015e23c8056826f0cc47164133876e4802097c009134a0b3c4ca406d80da2f72095c4f903ea154a087c00916c904362f08e89191d042e2798732820b)) (q (ReplayFast.packedGroup 6 0x78c0a5801580ba38ec01680230daa40b400a8ed707fe09ea00ac1b900f200540188ecb02ce13dc02e821b8b6e193c3689089043609fc2a841e380623b2c1c783e703c5084e02e814b1cea107c10d4203836a05ea0f1c027083e39d40dc80791da2080c32581e32046084c75e82810f1a0b2c682814b1c750a063c98ed70c9a3b6a013c1b900623b2c02e8079004e0e3c768826f8c9609ba013cedb02ce13dc328821b0ea640b411782430c920fe40138ed684df143c117822da082089a110c22f0ec6422410d40278b6e009a018c03103733b64321828e806301e41a2839b006218e43278ed707f633d4803822c806301e41a2839b0a420884018805d048e32cc13781cf0a961b340118ed70da21b542db9089205a009413f8723044e090c75e851507f23b5423385f90aba158c23c830d037244ec305427f8832107c3198e7505824bea137c079068a0e6c8e28ed707f633d43a3902d04f5088603c8345073600c402e82210e861d1c3a59089205a1b6486d802324da3b640e7852104de40c476b83fb04f719241164273883e39d4811868684df1944076422180f20d141cd8cf51dae088431c864f051e3b62110c079068a0e6c67a8ed70442073c1374027804e17e2137c4f50aa2471476c841d21b61d4c816824307f2009c265422199ea3b5c018805d00461b4484490db1db23b6c110821b0a2a10648dd426b8a2a147476a84bb1d7908c61398a3f046228ec1378a4109ae09ac4fb8313067109ce49f8c0f0dfa1ee47208a3a84df0c6c13540b3865202ca0dec1a1037a16c2135c693127d09a618786371af50996022818881070114041835684c309840fc81e51ec509867ac81171ef1020e23b808284bf3b9c0f28ee084b7045c7b342599bd2107c6fa42539e560794799425183fa3c9a127caf104d509267c681e51ee109161b4853484870da4132422f86d2094a116c36904a1089e1b4836484430da4856421d86d2422a10dc369222501de1c18076842f0e0403b407f80fe01da10ac3d700ed083e222807684170f8c03b4209871201da103c43f00ed081621b807683ff0dec03b41fd86f201da0fcc37300ed079e1b8807683cb0db403b41db871a01da0ebc38700ed074e2998076837b14bc03b41ab835604ca0a1c32b028503ae36d80ea80271a9c00940fd884e03f2062c4f70189047608e80268337066c99141af8e52009a08bc37f00ed026e08b81af0316079c189809b031f1a4c023411783161aa4618409b8b86062c0f382f90cc6185465f81170d5219ac18982e3013612540a7818f037a006427a84ab00ee0d543cc8da913360b3c4d541c18d4a03b204dc0270d52026a0dcd01503b619e20dbc41f083a3a620d8ce9508423ce20d6cb75073506ae28f910d061e18dc2dc867c835301dc2148559077d069e110839f00ed068e03b8557044106861ea8076833711e40134167873a059c03b410f877e01da060c34700ed021e2b38c3c80ef01dc0db8087062e030419a87390dee06c2060c087201e043c0d380c10342066c19681ad05ba263a0d0c1a1021f030435381a8810f021c0d181b91409038619a87370cba05f416e87390dee1bfc087408783a601dc04380c102e628da043c0e1010e28c449e81ab0ede28d20d5c5f50181021e04380c081c3068c03b80c101c22b6c0d585f515b106ae0d58ad681c303040e08331067203840d181d31462389451a41d3825a03820e0c077036d038603b89bb018217d40d180e10e724c1449e40e181c226e20d5c5d113e903863d88e41008d021e80c80e10b3a12bc1e44077a07a011c043831b018240f411489b900ee0b7c0d340878636021c3498952810f021c18d822906361a4c4dc4087818201dc043831b03461a4c49e41a382e60302043c48b0342066c04384cd0371021e907808683430b5c0d340c183461a4c18a831b062e0c640cd81ab0342030411741bd8caa0ba432c41b9825a25f20d3c9b7034e04b451941a782e6069a059d18f016501de18d86ab0c7219a403b82e715be0c6c349815d135e06e203bc31b00ee1bea0dcc9b9131e1ca44db41b7835605cc51b812d137506d622d93548367096c2b441b1981e26e4114804683531ca4171819b035240641678afc835306c439481a9001506c60b987290352263c14f8a1283530b8c167819b849e066c0b98a2083370c64349899e83130d6467c835682ab06947128084825f38941244027804e021207cc0ed0109030607090cc810b00240608273036205d40978085059e0872042c2d5042a0c2c0db826f010a08140cb8fbf037208ca042c155065e0c2c10590f70cc2178c8c79161010a03e416a821481f3082c185819704e2066c07c8fbe825f083c1028273062a04bc16a8573042903060ba80c10e9a06940c481d7035206d2060c1750182075c0d481b3034906d6266826e836713343a6826e818305d43638617219a03041378bdd0186161c6af41b1836206cc13741b182ea06c40da8205031206de0eb81a9099a06920dac217036a09bc30f81a4836b085c0d281b102ea0384866843303ad06ce57881b184e60c5413981a5042e05d40d881d725321cdc09087bb197607320d8d2fd040a1a9473c901904dd02e614981b102e602e20d8c319066a1ce437b815f016226620c2c00b030a2f7c2e58bbc8353121c0d440a7814e0c220d4c1210399) (ReplayFast.packedGroup 6 0xfcc0a980db013a028c1ab815b061e05b411c80710c1d05b61878bf503e20b2411d862b0c6d056e057827500b1036e0a0912081734b5c0a080e10171008e0118f450a7a395205cc1210b0a04e41ab80b902b6098205cc1a7024216140a0816d0c5213bc10a80db1b0e000c0a18297017105b60c586af036905560c5849302aa12c20a1cf93042e3d8a09cc18b028205ea090c1410a6d03862ab802b01c103a6074864503fa035c73240e981d239b2089cf8b03fa3ea207ccf8b03ca3dba078c1ad03b601dc7b440e181aa070c2a740dd841207e408b8db481af0ffc81540d58aae00ac2ac40d38506034c07f828d091a050492391d31d063b3c2578d870592188c01291bf00860e840b481f103c5034e24681412019031e19380c681133aac2108f8c80db01b431d899c80db02140b98949223625dc18584c10c05018e042897300c6073406b806d12d602244bb86a712ea3ff44b2928f01a501b64b98063039a03540c9806c81ab25cc03181cd010a03744bb89750332035206ec64101a5035e03181cd12e602244bb907701a70b5c4b34089810a05cc49a848b05ba0b5c4b28967008e13344b182df0676252a036c2dd12c9018e4b9806312ea01b449a831908720382031c1e912ca25cc042830d00c6259c20b860112ed01b60b9808480c70b5c4b9405b828a499a02cc059022e085c79e40599e52075c795401b80b20cac0d280850272006c143874d23f6035c06e80c301f2016c03192e707a2082c036854d02cd01b606e80d70e9a07245ee81430ca2033a031c07901e2082c04a808f0512034a02dc16d0dc61cec19a4059824203bc3a6808500360a1c09c84bf0992186c03681bf04ee00f202ac55700561cca01ec1b7036100be81782448057152c01584f709e600bc7a681f703c100be01584f909ee13d42a58549039e00bc02c805b002a015479d821d0e0e018c0f7873f21123c2c0e8803d1ea1016e02c802b0a9600bc27b8e29043a47341d88df880b300ac27b802f1e5d015600a8ba11e9d00be015854b03ee00ba01ec4bf0986439c8a0805a805f13dc13d402b852612bc145829309ea13cc129824f09f213dc2a58549039e000c015802f00aa00f413591ad0e1a0b2c2858f610112373a02ac25303ee142c79f402f8a92152c27a84f309ee13e4127828b052600ac1298055005e07dc2d5815b1e8100be2a584f509ee093c135821909f2000c26e81cf007a421438682cb00aa1524279828b052600ac129815b054a31540f681131b6e052c02c802e8227011c00181cf011214942b58dce80ab13d427b829308ee104c2069125049e13dc2a5910104e607dc317402b841a094c015829d022603bc0908055041e04b4118405582fe4d1c09680548227081c102817e8057094c0c285d508ee104c077840d040e044c1e5802a830b0a44060820f1ec600ac2ec818485232ef48078b1d026e0b5c5c1420d84a60a7414880bd016238247058dfd07f60832148c003039e02f40588e090ad60a4214ec41302a209ca149c54900110a2e145824f09f213dc27984f50a921ad43578669095e073c0018f610a4a3e5a145c28b095e152435784f7051613e4127800309ea15240e7866902ae02f41488fbd076219247b142919c1614946fe428b8a921ad2140c0bd070909ae1358f6284ff3cbc0f28f3a805f00bc89991ac84f709ec0ff80771eb909ee6e581e51b7d016e034925880b3016c02c8e8a84e709cc6db81ff1ea509ce03b81e51b8109ae03b8dd084a71a9c8e3424f849e152c128c215008d093e2a581a0823b17bc08e424d885219440b34247895e069a056ca5b015a295a116c6ab191d079e1cc860702cd07866ed8f8903ce3db2053c0a708e907067c781fd1ee900f600185cd007a36da0aac14108b61164215401b8012070430b809b010a03bc0aa824f20ea006c39b81e10e4243348588bdd018609320e0c1c10109088608182d8843b3cbc79d81e71b65086e0b384af02c305840ff8dcb03b63e12109c1ff03ca36b20f1c253042e0942091c1230842107475241b9852a399a035c06b02cd06b66eb82171b7d05866eb81fd1b9505360a68e0503ca37fa0a6c1fd042e37ea092cdfd042e381a074c3ff0c9240aa050c0a1213901f60b083b880bb372c20e8dde80631bbc3b5402d8de608ba00ac023002a365a013d02d04b9005600a8ecc804700b40118ecd07263b4428780270c960172011c07d1d9a00b401883970046145428e8ed51d7a07bc3248ed707823b6a011cecd01d21d4c8168ecb004e00b401183fd048501f6013802d1d9a01f402ec0e900ba1d4a074c027043a00b203ec02d00620e5c766851d1d7a07bc0a7826b2242049202ed02d045d009e0138ecc806300b41ca83911da23b34765807d1c7600c401683951da2192c1c88ecb1d9a143c03e8e3b029a39d41178067045900c620f814d1ce900b676681fd1da207941e68eca804f107c0a78e748047054471d401583fe06e400a81cf04e601e40138023005a059a011c015039e06e401191c51dad008e02e8649044100560188ed7002a008c73a841f0c9208bc3b19089042500c60188ecb002a008c73a841f004e06e402e8079048e32cc28085b7035a102c1c785210c9e119c2fc817300061d1410d8401061a3af491990611c5e03a470c4015804639d420f8027002a00b62578eda8047))) (q (q (ReplayFast.packedGroup 6 0x25400f8053039e106406089a1013e07dc0f88003014a086433b870b05ae009a052c0bd12d602d4092409f810e0254060801f001a027c05e896b023202d42028124813f025402989a1001a027c11b80a52519027e0cb809e814b00340ed809f859e2642043c095003e073c0068215010e07dc0fa80031e5203040528219046e19dc946809f03b61c2c11a902d061e106412e86390c92161413040a5812a085404381f70501021e04a801f042a021c05280bf03d63ca205fc095042a073c20c8f0f0a2205440a78e5b1c3e3a7a052c095042d021e04a801f042a021a02cc1eb00b1021e04a80779ebe07947b9405b83fa085c7a9403f810e4754043803f006e003403b805b0a42418406a92410336029202dc077025e00dc006815b085e10a465f814f036a0fcc357819b0216499c181805b0782003c0f34077810e00dc0ad8175017e10bc214814f07e617cc15280e70aae3eb403b40e782b610a41f98cbf05e102fe0ba852101aa1544052c095014a0e6203bc1f300ed029623392c0810f00dc088815102961c9c0f0403f806e00fc043815102221c9a043c28d0282475496e8550806f1c3c0c383ed001a05cc0df8501006e0d44043817b0a6e14840a08135020a4182043c3ed01cd00de1f6803701cd003604380bf0326003402380a5200a068408590cf034e167c4e0410b806e00ac235851a814b02fc0c98087025e056c0a1816903961b0c215842909e6042c2bf814f0a4203a4187839905a603fc1b090bb0466071c052400d825a00320b4c14301cd042e27981330af6157c93340e7a656053c0b3403782b60354214400d817e064c04380e708d6050c802800d029e069c0859266801b02fc0c98143200a11ac043815b03c2069c0a88037001a02340b4414387e611ac05f8193010e056c93381cb0286053c035809503d203620a1c39d08361862073c0e7025e056c0a190e12656072c0a78141073213f40e285eb1291050e10586c3017e064c043815b200a00dc0a781a709e606a201bd005025e08c4073808702a607840a1803702ea083c52c40378b0200dc8b082630549082e0a5932a83271c3c0b940bf810e056c27d819302760fb40c386c30ce216046f7857b22f60c2c08a80bf05fe4cd20c9c6e50f7a03a407f40e78636159c80f812f207a021c4a280e705ba24e2073c12f207a251c0438683008e135c031857902b603a407f8671128a064c8b0904501ce0b5c49d40e7807e039c02686ad01b1021e097815b00ea026c1058087041a40f452d420d86321a4c1054087810e082e0ad8075025e159c105403380661c4a105c09b0406251c4f1930525ae1cdc95889aa840719bc3dc86cf25324c144a441b3929e279454081b3150507b61f681be8287050c0eb825a83d313cc31241e181aa10ba0edc0bd013e3f320e9c1f9022e3c9a0abc15703ae07f47bb41579f0207e47c8400982ae00220e8c22d0011072613280088387080c0044083810600220dfd1bd001106de8d780088143028400441b5836a00220c4c189001106c684e800882cb0594004405f80be00220d6d1d10011032e06580088193032400440138026002206fc0df0011006600c800880eb01d400441a58ee600220d1c339001106662fa8008831b0e8c0044131826200220c5c4230011061e2528008830b1824004417f85c600220bdc27d001105d6200800882e74d040044041808200220b6c35d0011056e246800882ab123c004413b88ee002209cc6a7001104be0b9800882431aac004410f8d52002207fc4b1001103c6257800881db12ac00440eb894e0022074c47900110386501876f14b5036e817922a81b3063400440d387ce002205cc39b021d02a61bb8008813b086c004402b8aae00ac2a74085896a13d432a407780ee084c7934077842601dc6d7407d83fe3e22004c009010901c60a793490201006e37b875900f900260048175003606948e7812e801303b403886a5001101c60ba801b050a1a4a035c4fd0de1014e0a0818b0242095c01f8cd300d60384038809d00a602a413b813b01e2054416c858501d2044a054c0eb1e8e085c797405399a602f42c0827500a502762558cd309260ecc04e830f2346405431b85b70dcd027613a81e280e305040c5803f00d603842558cd3024201c41d9809d017a036405482790d36043a054c03f031612ac0908cd300e20ecc0a0806b01c2078a04ec071031600fc03580070956334c0a08257092602cc18784b7202a10b4311863680e3050401f806b01c2334c0908071017a160406c809d04f237e47a68fbd1e8e074c0c1409d8d3604ec0784071800e02cc01f818b0242334c035814101c21614089821b02a203a2035c03f19a6050412b81210a5a1874955813b0caa13d42a981ef03da087201fd2d7007d010e0d08250807f01ac0a08257024201c40488045008600fc0aa809d01521abc05c830f1af609a4372853a817309e402c40a9828218a42778ef50d2901c6035814100e202760a080e080e309040d3406b828201c47ee861d0496448402a806a80e3062c09c81b5024205040388283013a14b430e924b030e034c07f8151048e194c212409da51e062c0da814101c21abc0b3830d02a2034a038c18b027206d409080b90d5601c404b8357034501c60a0818b027206d405c86ab01c2116c090846d08d6124c05483f50042) (ReplayFast.packedGroup 6 0x3994777806701de022406a80350211019e02d81e1085e15c401ac64f039e00d47c54065a32e09ea02dc05b1d62034c0328eb503fa3aaa032c05b1d6201941ca83cd1d460794755406580b63ac40698d9303fe3aaa02dc0671d4601940338ea300d20f440678167030a06dc03590bd00b501a603481d71d6901a603380651d45019e1d58eb9075a37ac05e822b1d3501961e8815501fe03a427b816d24aa012c099805b9bd60ebc75c4059a106140423a90550a0500ee05c815100b200ec0f180ef00b6079420f8ea1029e02e202dc0b91eaa016c12f829500ca1c2c3749173029e01a2032c295044606540e7821904f1016e7aa80b917e207c47bf8279044a0ec40a6405980b6085c078805880af374c20e8dc0807b058c032402f82aa0592011c12d143900861cc8020801f003c3974015802a0e440a78001024e03ba00ac03d002a3cf40fe8f30802b019c02b8151008a020c1ab83ef080611ac1ac903b02aa000401e802f079e053c0a882a5097e0054077803d09c603c436986330c5a0aa42ce80230c920a6c11e8b02805f054481d804506ae020c20182a507e211bc235845b04ce04a40aa85af24a6473404580af01c6028c0fd8237244e44ec18880f1005d019e000808c80af078c01ec08700ce00f404781d2807b019c0a8814f09c600f4093852101aa00ac327812b039e005402b8e9503ca0f347494067829e0e4c1ca80930122049c03383ad04b10246793841f1d25023e1e88393018a13dc00580370ab20236077814f0079021e00080ee810303a41d9407d93de04b44ae402b872a1484015855280ab035402a90b880af107c07a80571e6d01de18c874e80e30b7c70e40699d4e085c74e4067a17a0282030c6e10cb5007e16f82d51351002e022801f0252465c81d835901ee04ec0e885e5031601840778151029e104499283f10086000c002800b00ce434c05781b080cf07040ab85a11ee6107c756406584f209b413b4039807207fc0324039807201941048f7480cb00e46e281f91b9d00e601c80f100f900e60788dda806300c46e581f91ba900c610481ff1ef900ae25f84b5005500be33090550cf1009e0aa80fe801b03c400680f101d6009c0188055005e008473790050056125c3389330806303c401384f301d604840e5857a805f009c279820101e2010c016c0ef029e048a013c0f100b604a404e402181ba09ca002c297037100060138009029e14dc0328709011e0d84000803126560fcc237846d018a10bc0a88419000a255c91882bf05524b5c1088e0f054a00847738e3f1dd6192c06b4021804239847c1829500e10086325853d03be398c14b8a7e800b3c547268ec10c96420481c822e800300240a881c9083205440a780090a6e031401880010042001499583f3085e0e4400681c3005a3c64746802f096612e428a8f1d2182182c31c8f1f045e0a641ff82ba805f01a43a88753205a0b5c117402d8c96143c11787630ed242243c6822700ce3a2c74785a709be0912010ce331c9e019c13781fc800b00040a7800926560fcc22d853702a2014c296810109de0e4400681c306c23a0c6f386810d5d00060a7802700124cac1f9846f08da10bc2ff8537018a1c240228151025e1064002806f12ae48c415f80971fb60084154862925ae084400680991c1e0a94016864b0a1e08bc3b19089044e000403380390a7a000c7408e7f0b4e138401740399c62020471b402d883200b47358e430c920a5c50d846116e500b601c8e7d1dfa019c07a8649005900e614a80391d6601c632483ff16b500e603380f5007101a60338070807345b40bc803908a900c6018851d00d2053c0048537018a054420c8065044e1d4c153902d045e19243258077055e45b428c8e6a80ef14dc06285191d6501960048151039100c60048151039200240a78537018a054420c8391001a00c47538ea90c9614440ec84df01b608ba018c537018a106403282af0062398407a802d0c9214647c140318c960d8c018822e805f0ffc322802f048501c607a9107044d002603b80d9029e1c2403b932b08b610bc013815b0a420e5400680ff0ca218948e2808709e21abc0c68009028e01c2043c077072a053c217932b08b6056c07f865108d60fcc860926680ef053c21780270ae200fc078805b80ee075c02d407780ee07e408b8f54807f01640f282171f0900ee01d81e5042e398201dce5d03fa3962013c095011a024401d8021010e05440c48027007e078a01dc14f0e11009e04a80530862009c0788087012205440c4808d039e053c04f81f10e12008404c805903ca085c7538e611e2a3b9c07a80650075027e0438095012205440c481e2810f009c0788095012205440c481f704fd01667ae81fd1ed101263498944804f054404a8091031207b40438026807f09c422440278092054404a80910312010c0a881ed012a014c0a780271cb63a7c04f89c11352041c15789991e1e00fc02c409f841e0b5c4d040498092011c0a88095012206240f680868093054404a8091031207b4021809f004e0122030c15b02760fb40c381510f4200dc64f8060813f025400681a10ad6007c0138f608093026c0ad8075010e025400f8053011a024400689ab059e266c84c8043008e3d84167899b13c606842858197061601247df823b046a26248e681eb1c5602ec7874027810e)) (q (ReplayFast.packedGroup 6 0xc1528005004d005e00f80070012043c00586510ca60034000800f0296153402780ef00ae006400b8bd7017a0524150801d000600140ee80268033001c004800b0ca2007c0008057004a380c1478e0c801f19440088123085e03ba000c001029e03bc0088122801b00240058651000e007c0d0800d000200b2006c009001a007c0058653000e00e401081a1009e40ec81f85ad000603dc002856b001d002e0038019013a0004005803a804f20c40d94019808a007c03c803e8013007c0038019004e0024008846301de00040d240278012009c0178547048205b2017c02f04824cb432d4019800e007c0a7814b0082010c0178361009e0064079865b228a0334280932d0bf6051402585f704e90066013802f06c200c4027854d0032151c008816d1e8637547348003009609e40bc81dd052a17dc0d94043804e013c27e8ec324a90106003814f034a00c2011c15500a1003e011800e807f02dc007403d81c2003a01bc155049900d60bb800e8057403c0074029981e003a012c0b1001d00461ee800e800f03c40698009029e052c0158007007e09ea003c0f101a609ec0aa800f01e2034c01b80ef0012001c076903b006a02148e4919700520044166804100b21784201864f07760e841de917b00f60174012825500fe148c2a1803d0305010615480090caa047c16081cf008207fc6d58d8d1b42377414d871080833bbc1e18f8a806f304c0ff8d468057003c07880d30012053c01b92d70bd5007e015801e806f03c40698009013605fc0088065006900ae015803386320052015c00f0d260c6c18a802a803f294418c818e8037389400740158d26003e0078033035e005400d8991003e27140bf82cf1341007e01980150036003c0d78991025e08c4023848b033e133416782db12fe021c4d0401b8066003c097804700be032c0d682ed039a007c00d8487059e133426b893512ce258c10f82db1295006e0aa8033001e07440d680cb039a017c17585670bc204bc090807507a2061402d865b010a01bc06f80550e32252400d870118fa413200fc033001e06b40d7804709ae2592007c12f006e003c4f08047128a122c26b84cd00c6261c00f899900e20b3c4ae920f1351007e007803713c2011c4a2848b099a261c26b806300661984059800f008e135c0318015138200cc00f807312b900de0078033002a270408e899900d206642b3898703aa018c02082cf1351005601980e9001e005401b89e1027202a40078037006600544f08013040a073201bc03301d2048405483f9010202a4026401587f200cc0748015024202a40048081006d005600a831b258e018a00ac03307f2011c187805300c2003c18d8661025e03c4024848b099a261c0218015039a49144d480b3241e01c403e4043808e014c245803307f20c3c030831b008601ac00680c109b63d8434682050b4203bc0858f5e80c303a4054806b0099014e1fc803301d2048403080a906aa01360048037829e09ea019c12f008e00cc4a3856b0406003c0198037062a011c114894680670c640078047260a1cdc39c86ff0dee1ec40ae815f1c8200cc4ef89e300da026c0ce4037927605fc4a2400f825e00dc007808b0c72011c16f808d12661a5c26b8062806f00dc007823f0116011c31c82d7018e135c16f82dd00c6022434b808f009a257a01bc00f00ce015431c804709ae018c01b82d705ba26b4026899c806f011c11489e2801f019c02a83350e6e1bec39c86f702ba0244019800f040e03bc02982d71359003e0338055008e0cd439b86ff0df61ce437b815d012200cc081873b0d9618e400781cd1dd2024c08d85870a624b744b0400f81a6020c01b8001001d024e0698a2501860f22019c7bb0dfe011c32f817d006502460338055008e0cd439b87bb126e25242c48cdb23d21a2449d80ef0bfe4b52033c091027218e402384d700c6019c2b3817503460c4c19a873b0d96034c0de40918122251c049809501de4a3c16b89aa812b0c6431c804709ae018c33182d713560a0c19680b3066a1cdc39c86ff0dee3ba40ae811b02060b0c163815305b248c2049c09105ba266a048c639008e135c0318663011639043dc86cf05be0b5c83a809101260b744c68137129d024e0238e410f721b3c83a82dd12f1024604780b3099e2532047c9510d2e25ea045c0ab011e022c37d408f863202ac37d408d85ba04bc49c408b817a02ac02383130116068c332812f128d022e0978054806b00d404e408992722634907894e810f483c4aa406d82fe01b44f14033a3ee00ca041c0d3063901be22d81aa80d703a40c0406982720642033c0e9098901860908e1a80b703a4086405586320c6c4a4405182b2029a027c15500e9004e09c801301360154000813101710116069839c803b00740688020807f40fc030403581e2053c004402b944e05fc52a4015864e0322004c009002a00fa004c045002a00d400480ef00a200ac0f78015008a00d400480ef00a2035432780f9005607d40e7804e80a30054124841d0111011600a8035001203bc0218462802b00d400a8151036a020a00ac035002a073c7ed806f20760f340b54015806a000407783d1008a465c81d83590a02044c0278bf50029013e02d8205040e107c78b82ab1ddd00d60b0803504f6016c20f80ef0a6e0904392403580b6019413d804f00a2) (q (ReplayFast.packedGroup 3 0x13c4005800700130c5400a40078066006c5144005800e0cd40008033000a0b7c189831b069a177c4f9890f05ba002450f8a47050614340b7813d001e08c407e800d0dea1bf43dd87b91f0e02b40748661061a008c2be400f8066295408a80e505b200f2006c033245205741108a0280130c6c00485de80170b5c5134009800200cc16b82dd05be28ac50f817113e5001e39c86f70051001631c8001825e0002001c0e9027202a400940018066000400f801509ae006c189807713fe068c52b4001803e004400f80070012002c006800f0296043c3288653000215042a6804f0042005c96b813f006e0fb48a783610bfa) (ReplayFast.packedGroup 2 0x25e001400180ef000e000400d80088003000407481390152081a004c0010066135c01a80151402030c07d81bb06860b7c4f84007800200cc00280290dfa1ee40048a2700560b7c50589ed0b3a06647ff873c800700cc00080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32369 : (runProg 6 (evenMask 217) (s32369,get4 s32369 0) p32369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h32 h38 h44 h64 h72 h76 h80 h92 h96 h99 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u30 := (R u32 (R u29 (R u14 Z1503 14) 29) 32)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4047 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1040 u92 92),Z5220,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2156,Z6000,Z2156,Z2156⟩,⟨Z3005,(R Z7000 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R Z162 u12 12),Z4430,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1261 29),Z5350,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2383 45),Z6218,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,Z7317,Z3209,Z3209⟩⟩,⟨⟨Z455,Z4686,Z455,Z455⟩,⟨(R u93 Z1495 93),(R Z5517 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2556 113),(R Z6474 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z7559,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4820 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1832 44),Z5671,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6708 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3767,(R Z7783 u99 99),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4240 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5248,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u44 Z2199 44),Z6048,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3038,Z7089,Z3038,Z3038⟩⟩,⟨⟨(R u65 Z227 65),Z4474,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1355 u92 92),(R Z5408 u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6272,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3261,Z7356,Z3261,Z3261⟩⟩,⟨⟨Z529,(R Z4714 u120 120),Z529,Z529⟩,⟨(R u29 Z1566 29),Z5571,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),Z6550,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,(R Z7622 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z926,(R Z4842 u72 72),Z926,Z926⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5775 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2841,(R Z6805 u64 64),Z2841,Z2841⟩,⟨Z3854,Z7835,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4289,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1160,Z5297,Z1160,Z1160⟩,⟨(R u44 Z2253 44),Z6092,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u28 Z3061 28),Z7207,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4510,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1406,Z5430,Z1406,Z1406⟩,⟨(R u113 Z2507 113),Z6371,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3323,(R Z7492 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z548 76),(R Z4778 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5592,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2662,(R Z6588 u99 99),Z2662,Z2662⟩,⟨Z3620,(R Z7664 u24 24),Z3620,Z3620⟩⟩,⟨⟨Z979,(R Z4886 u72 72),Z979,Z979⟩,⟨(R u103 Z2019 103),(R Z5849 u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2942,(R Z6848 u99 99),Z2942,Z2942⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4352,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z5322,Z1187,Z1187⟩,⟨(R u109 Z2317 109),Z6170,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7259 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u103 Z346 103),Z4654,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u28 (R Z1437 u12 12) 28),(R Z5490 u120 120),(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u49 Z2524 49),Z6426,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,Z7525,Z3393,Z3393⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R Z4798 u72 72),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R Z1787 u39 39),(R Z5639 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2719 113),Z6660,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3718,Z7743,Z3718,Z3718⟩⟩,⟨⟨Z1005,(R Z4902 u72 72),Z1005,Z1005⟩,⟨Z2048,Z5935,Z2048,Z2048⟩,⟨Z2984,(R Z6889 u24 24),Z2984,Z2984⟩,(R Z4025 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4202,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1065,Z5230,Z1065,Z1065⟩,⟨Z2180,Z6012,Z2180,Z2180⟩,⟨Z3023,Z7011,Z3023,Z3023⟩⟩,⟨⟨(R Z166 u12 12),Z4446,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1292 93),(R Z5359 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2395 45),(R Z6232 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3233 u64 64),(R Z7323 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4692,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1499 93),Z5525,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2575,(R Z6482 u24 24),Z2575,Z2575⟩,⟨Z3489,(R Z7576 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z883,(R Z4824 u72 72),Z883,Z883⟩,⟨(R u44 Z1836 44),(R Z5694 u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2796,(R Z6736 u24 24),Z2796,Z2796⟩,⟨Z3794,(R (R Z7790 u64 64) u99 99),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z35,Z4250,Z35,Z35⟩,⟨Z1135,Z5256,Z1135,Z1135⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6056 u24 24),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3044,(R (R Z7117 u24 24) u64 64),Z3044,Z3044⟩⟩,⟨⟨Z244,Z4488,Z244,Z244⟩,⟨Z1360,(R Z5412 u120 120),Z1360,Z1360⟩,⟨Z2475,Z6284,Z2475,Z2475⟩,⟨Z3296,(R Z7365 u99 99),Z3296,Z3296⟩⟩,⟨⟨(R Z535 u12 12),Z4724,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1590 93),(R Z5577 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),Z6560,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3582,(R Z7644 u24 24),Z3582,Z3582⟩⟩,⟨⟨Z932,(R Z4846 u72 72),Z932,Z932⟩,⟨(R u38 Z1934 38),Z5782,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6812,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3861,(R Z7841 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4298 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1169 u24 24),(R Z5303 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2263 44),Z6104,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u44 (R u28 Z3068 28) 44),Z7213,(R u44 (R u28 Z3068 28) 44),(R u44 (R u28 Z3068 28) 44)⟩⟩,⟨⟨Z308,Z4564,Z308,Z308⟩,⟨(R Z1410 u92 92),(R Z5439 u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2511 113),Z6382,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,(R Z7500 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z564,(R Z4783 u72 72),Z564,Z564⟩,⟨(R u38 Z1729 38),Z5596,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2669,(R (R Z6599 u64 64) u99 99),Z2669,Z2669⟩,⟨Z3639,(R Z7679 u24 24),Z3639,Z3639⟩⟩,⟨⟨Z985,(R (R Z4890 u72 72) u120 120),Z985,Z985⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5854,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2962,(R Z6854 u99 99),Z2962,Z2962⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4370,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1197,Z5326,Z1197,Z1197⟩,⟨(R u109 Z2321 109),Z6182,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R Z7271 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z360,Z4662,Z360,Z360⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),(R Z5495 u120 120),(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,⟨(R u49 Z2528 49),Z6436,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3417,(R Z7534 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4803 u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u38 Z2742 38),Z6674,(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3730,(R Z7758 u64 64),Z3730,Z3730⟩⟩,⟨⟨Z1019,Z5198,Z1019,Z1019⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z5966,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z2988,(R Z6920 u24 24),Z2988,Z2988⟩,(R Z4031 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4216,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z5235,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2185 u108 108),Z6024,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3029,(R Z7030 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u76 Z181 76),Z4452,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z1309 28),Z5379,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2411 109),Z6244,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3242,(R Z7331 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z499 76),Z4698,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5529,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2579 49),(R (R Z6490 u24 24) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,(R Z7596 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z906,(R Z4831 u72 72),Z906,Z906⟩,⟨Z1857,Z5699,Z1857,Z1857⟩,⟨(R u103 Z2827 103),(R Z6770 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3821,Z7804,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4261,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,(R Z5273 u120 120),Z1141,Z1141⟩,⟨(R (R Z2240 u99 99) u108 108),Z6070,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3048,Z7174,Z3048,Z3048⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z4494,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨(R u28 Z1369 28),Z5416,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R Z2482 u108 108),Z6352,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3313 u96 96),(R Z7376 u64 64),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R u76 Z539 76),Z4732,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1594 93),(R Z5581 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2646,(R Z6568 u64 64),Z2646,Z2646⟩,⟨Z3594,(R (R Z7652 u24 24) u99 99),Z3594,Z3594⟩⟩,⟨⟨Z959,(R Z4862 u72 72),Z959,Z959⟩,⟨(R u38 Z1943 38),Z5788,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6821 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3874,Z7846,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4314,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1173 u24 24),(R Z5307 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6132,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3083,(R (R Z7229 u24 24) u99 99),Z3083,Z3083⟩⟩,⟨⟨(R Z323 u39 39),Z4582,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u28 Z1415 28),Z5448,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2515 113),(R Z6400 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,(R Z7506 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4787 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1753,Z5614,Z1753,Z1753⟩,⟨(R Z2676 u120 120),Z6612,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3645,(R (R Z7687 u24 24) u64 64),Z3645,Z3645⟩⟩,⟨⟨(R u28 Z991 28),(R (R Z4894 u72 72) u120 120),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2030,Z5861,Z2030,Z2030⟩,⟨Z2972,Z6860,Z2972,Z2972⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4394,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1228,Z5339,Z1228,Z1228⟩,⟨(R u109 Z2325 109),Z6196,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R Z7291 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4668,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1487 93),Z5500,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2532 49),(R Z6454 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3428,Z7540,Z3428,Z3428⟩⟩,⟨⟨Z776,(R (R Z4809 u72 72) u120 120),Z776,Z776⟩,⟨Z1822,(R Z5649 u120 120),Z1822,Z1822⟩,⟨(R u38 Z2751 38),Z6682,(R u38 Z2751 38),(R u38 Z2751 38)⟩,⟨Z3741,(R Z7768 u64 64),Z3741,Z3741⟩⟩,⟨⟨Z1027,Z5206,Z1027,Z1027⟩,⟨(R u109 Z2116 109),Z5978,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,Z6951,Z2992,Z2992⟩,(R (R Z4035 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4232,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5243 u120 120),Z1095,Z1095⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨Z3033,(R Z7083 u24 24),Z3033,Z3033⟩⟩,⟨⟨Z194,Z4458,Z194,Z194⟩,⟨(R u28 Z1323 28),(R Z5399 u120 120),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6256,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3255,(R Z7341 u24 24),Z3255,Z3255⟩⟩,⟨⟨(R Z510 u78 78),Z4706,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u32 (R u29 Z1556 29) 32),Z5546,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u49 Z2589 49),Z6538,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3524,Z7606,Z3524,Z3524⟩⟩,⟨⟨Z921,(R Z4835 u72 72),Z921,Z921⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5704 u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2831,Z6796,Z2831,Z2831⟩,⟨Z3830,Z7810,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4276,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1145,Z5293,Z1145,Z1145⟩,⟨(R u44 Z2245 44),Z6082,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3052,Z7202,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4502,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1386,Z5426,Z1386,Z1386⟩,⟨(R u49 Z2496 49),Z6364,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,(R Z7391 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z544 76),(R Z4771 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5585,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2651,(R Z6580 u99 99),Z2651,Z2651⟩,⟨Z3615,(R (R Z7658 u24 24) u99 99),Z3615,Z3615⟩⟩,⟨⟨Z968,(R Z4866 u72 72),Z968,Z968⟩,⟨(R (R u38 Z1950 38) u46 46),Z5844,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u113 Z2927 113),Z6842,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4342,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1180,Z5311,Z1180,Z1180⟩,⟨(R u109 Z2313 109),Z6150,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7248 u99 99),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u103 Z342 103),Z4588,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u28 Z1422 28),Z5471,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u113 Z2519 113),Z6412,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,(R Z7510 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4794 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1761 u102 102),(R Z5634 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2680 u120 120),(R Z6628 u64 64),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3672,(R Z7738 u99 99),Z3672,Z3672⟩⟩,⟨⟨(R u28 Z998 28),(R (R Z4898 u72 72) u120 120),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u38 Z2044 38),Z5866,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2978,Z6876,Z2978,Z2978⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨Z141,Z4414,Z141,Z141⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),Z5346,(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2358 109),Z6210,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3205,(R Z7311 u99 99),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z441 65),(R Z4679 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1491 93),Z5508,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2552 113),(R Z6462 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,Z7544,Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4813 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1826 44),Z5667,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2778,Z6692,Z2778,Z2778⟩,⟨Z3761,(R Z7773 u99 99),Z3761,Z3761⟩⟩,⟨⟨(R Z1036 u92 92),Z5216,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2136,Z5990,Z2136,Z2136⟩,⟨Z2996,(R (R Z6981 u24 24) u64 64),Z2996,Z2996⟩,(R Z4042 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4190,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1041 u92 92),Z5221,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2170,Z6006,Z2170,Z2170⟩,⟨Z3006,(R Z7001 u99 99),Z3006,Z3006⟩⟩,⟨⟨(R Z163 u12 12),Z4442,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1281 93),Z5351,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2385 45),Z6220,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,Z7318,Z3211,Z3211⟩⟩,⟨⟨Z459,Z4687,Z459,Z459⟩,⟨(R u93 Z1496 93),Z5518,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2557 113),(R Z6476 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,Z7564,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4821 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1833 44),(R Z5689 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2785 u102 102),(R Z6712 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3769,(R Z7784 u99 99),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4242,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,Z5252,Z1124,Z1124⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨Z3041,Z7092,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z232 65),Z4476,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1356 u92 92),Z5409,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2469,Z6274,Z2469,Z2469⟩,⟨Z3263,(R Z7361 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z531,(R Z4718 u120 120),Z531,Z531⟩,⟨(R u29 Z1567 29),(R Z5573 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),Z6552,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3540,Z7625,Z3540,Z3540⟩⟩,⟨⟨Z927,(R Z4843 u72 72),Z927,Z927⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5776,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2843,Z6808,Z2843,Z2843⟩,⟨Z3855,(R Z7836 u64 64),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4292,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1164,(R Z5299 u120 120),Z1164,Z1164⟩,⟨(R u44 Z2254 44),Z6096,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 (R u28 Z3062 28) 44),Z7209,(R u44 (R u28 Z3062 28) 44),(R u44 (R u28 Z3062 28) 44)⟩⟩,⟨⟨Z300,Z4512,Z300,Z300⟩,⟨(R Z1407 u92 92),Z5433,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2508 113),Z6372,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3324,Z7493,Z3324,Z3324⟩⟩,⟨⟨Z550,(R (R Z4780 u72 72) u120 120),Z550,Z550⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5593,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2663,(R Z6592 u99 99),Z2663,Z2663⟩,⟨Z3632,(R (R Z7666 u24 24) u64 64),Z3632,Z3632⟩⟩,⟨⟨Z980,(R Z4887 u72 72),Z980,Z980⟩,⟨(R u103 Z2023 103),Z5850,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2946,(R Z6850 u99 99),Z2946,Z2946⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4358,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,(R Z5323 u120 120),Z1193,Z1193⟩,⟨(R u109 Z2318 109),Z6172,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7262 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z347 u72 72),Z4656,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1473 29),Z5491,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2525 49),Z6428,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3395,(R Z7530 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z724,(R Z4799 u72 72),Z724,Z724⟩,⟨(R Z1788 u39 39),Z5641,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),Z6664,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3725,Z7745,Z3725,Z3725⟩⟩,⟨⟨(R u28 Z1009 28),(R Z4903 u72 72),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2049,Z5956,Z2049,Z2049⟩,⟨Z2985,(R Z6905 u24 24),Z2985,Z2985⟩,(R Z4027 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R Z5231 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2182,Z6016,Z2182,Z2182⟩,⟨Z3024,Z7013,Z3024,Z3024⟩⟩,⟨⟨(R Z167 u12 12),Z4447,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1293 93),Z5375,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2398 45),Z6238,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3234 u64 64),Z7324,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4694 u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1531 93),Z5526,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2576 49),(R Z6484 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3493,(R (R Z7577 u24 24) u64 64),Z3493,Z3493⟩⟩,⟨⟨Z900,(R Z4825 u72 72),Z900,Z900⟩,⟨Z1837,Z5696,Z1837,Z1837⟩,⟨Z2802,(R Z6747 u64 64),Z2802,Z2802⟩,⟨Z3797,(R (R Z7795 u64 64) u99 99),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4252,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,Z5257,Z1137,Z1137⟩,⟨(R (R Z2237 u99 99) u108 108),Z6062,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3045,Z7129,Z3045,Z3045⟩⟩,⟨⟨Z247,Z4490,Z247,Z247⟩,⟨(R u28 Z1362 28),(R Z5413 u120 120),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u80 Z2476 80),Z6288,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3302,(R (R Z7369 u64 64) u99 99),Z3302,Z3302⟩⟩,⟨⟨(R Z536 u12 12),Z4726,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1591 93),Z5578,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2626 u99 99),Z6564,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3585,(R Z7646 u24 24),Z3585,Z3585⟩⟩,⟨⟨Z933,(R Z4847 u72 72),Z933,Z933⟩,⟨(R u38 Z1936 38),(R Z5784 u120 120),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2863 u24 24),(R Z6817 u64 64),(R Z2863 u24 24),(R Z2863 u24 24)⟩,⟨Z3866,(R Z7842 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4306,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1170 u24 24),Z5304,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6108,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u44 (R u28 Z3072 28) 44),(R Z7214 u64 64),(R u44 (R u28 Z3072 28) 44),(R u44 (R u28 Z3072 28) 44)⟩⟩,⟨⟨Z314,Z4568,Z314,Z314⟩,⟨(R Z1411 u92 92),Z5441,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,(R Z7502 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4784 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u38 Z1730 38),Z5610,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2670,(R (R Z6600 u64 64) u99 99),Z2670,Z2670⟩,⟨Z3641,(R Z7680 u24 24),Z3641,Z3641⟩⟩,⟨⟨Z986,(R Z4891 u72 72),Z986,Z986⟩,⟨(R u103 Z2027 103),Z5855,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2965,(R (R Z6855 u64 64) u99 99),Z2965,Z2965⟩,(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4371,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1198,Z5328,Z1198,Z1198⟩,⟨(R u109 Z2322 109),Z6184,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7280,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z366,Z4664,Z366,Z366⟩,⟨(R u93 Z1484 93),Z5496,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2529 49),Z6440,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3418,(R Z7536 u99 99),Z3418,Z3418⟩⟩,⟨⟨(R Z750 u13 13),(R Z4806 u72 72),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1819,Z5646,Z1819,Z1819⟩,⟨(R u38 Z2748 38),Z6676,(R u38 Z2748 38),(R u38 Z2748 38)⟩,⟨Z3732,Z7761,Z3732,Z3732⟩⟩,⟨⟨Z1021,Z5203,Z1021,Z1021⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨Z2989,(R Z6931 u64 64),Z2989,Z2989⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4226,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z5237,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2186 u108 108),(R Z6026 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3030,Z7039,Z3030,Z3030⟩⟩,⟨⟨(R u76 Z182 76),(R Z4453 u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u28 Z1310 28),Z5380,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6246 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3243,(R Z7333 u24 24),Z3243,Z3243⟩⟩,⟨⟨(R u76 Z500 76),Z4700,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨(R u49 Z2586 49),(R (R Z6492 u24 24) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3503,(R Z7597 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z907,(R Z4832 u72 72),Z907,Z907⟩,⟨Z1860,Z5700,Z1860,Z1860⟩,⟨Z2828,(R Z6778 u64 64),Z2828,Z2828⟩,⟨Z3823,Z7805,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4262,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,Z5274,Z1142,Z1142⟩,⟨(R Z2241 u99 99),Z6072,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3049,Z7175,Z3049,Z3049⟩⟩,⟨⟨(R u38 Z263 38),Z4496,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u28 Z1370 28),Z5418,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u49 Z2490 49),(R Z6354 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7385,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4768 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1595 93),(R Z5582 u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2648,(R Z6570 u99 99),Z2648,Z2648⟩,⟨Z3596,(R (R Z7654 u24 24) u99 99),Z3596,Z3596⟩⟩,⟨⟨Z960,(R Z4863 u72 72),Z960,Z960⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5839 u120 120),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2893,(R (R Z6828 u24 24) u64 64),Z2893,Z2893⟩,⟨Z3875,(R Z7847 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z87,Z4318,Z87,Z87⟩,⟨Z1175,(R Z5308 u120 120),Z1175,Z1175⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6136 u99 99),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3089,(R Z7233 u24 24),Z3089,Z3089⟩⟩,⟨⟨(R Z326 u39 39),Z4583,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u28 Z1417 28),Z5449,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u113 Z2516 113),(R Z6402 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R Z7507 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4789 u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1758,Z5615,Z1758,Z1758⟩,⟨(R Z2677 u120 120),Z6616,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3647,(R Z7733 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z992,(R Z4895 u72 72),Z992,Z992⟩,⟨(R u38 Z2041 38),Z5862,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2973,Z6861,Z2973,Z2973⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4395,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5340,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2326 109),(R Z6198 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3196,Z7307,Z3196,Z3196⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4670,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1488 93),Z5501,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2549 113),(R Z6456 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3430,Z7541,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4810 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u44 Z1823 44),Z5651,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u38 Z2753 38),Z6683,(R u38 Z2753 38),(R u38 Z2753 38)⟩,⟨Z3756,(R Z7770 u99 99),Z3756,Z3756⟩⟩,⟨⟨Z1028,Z5207,Z1028,Z1028⟩,⟨(R u109 Z2121 109),Z5980,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2993,(R Z6959 u24 24),Z2993,Z2993⟩,(R (R Z4036 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4236,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z5244,Z1105,Z1105⟩,⟨(R u44 Z2193 44),Z6034,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3034,Z7085,Z3034,Z3034⟩⟩,⟨⟨(R u1 Z195 1),Z4462,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z5401,Z1327,Z1327⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6260 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3258,(R (R Z7342 u24 24) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z512,Z4708,Z512,Z512⟩,⟨(R u32 (R u29 Z1557 29) 32),Z5550,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u49 Z2590 49),Z6540,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3528,(R Z7611 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z922,(R Z4836 u72 72),Z922,Z922⟩,⟨(R (R Z1868 u99 99) u108 108),Z5706,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u103 Z2832 103),(R Z6797 u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3843,(R Z7811 u64 64),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4286,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,(R Z5294 u120 120),Z1146,Z1146⟩,⟨(R u44 Z2247 44),Z6084,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3055 44),(R Z7203 u24 24),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4504,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1401,(R Z5427 u120 120),Z1401,Z1401⟩,⟨(R u49 Z2498 49),(R Z6366 u99 99),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3319,(R Z7396 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z545 76),(R Z4772 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5586,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,(R Z6582 u99 99),Z2652,Z2652⟩,⟨Z3617,(R (R (R Z7659 u24 24) u64 64) u99 99),Z3617,Z3617⟩⟩,⟨⟨Z969,(R Z4867 u72 72),Z969,Z969⟩,⟨(R u103 Z2006 103),Z5845,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2933 113),Z6845,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4346,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,Z5312,Z1181,Z1181⟩,⟨(R u109 Z2314 109),Z6152,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7249,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z343,Z4650,Z343,Z343⟩,⟨(R u32 (R u28 Z1424 28) 32),Z5472,(R u32 (R u28 Z1424 28) 32),(R u32 (R u28 Z1424 28) 32)⟩,⟨(R u113 Z2521 113),(R Z6414 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3382,(R (R Z7511 u24 24) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z4795 u72 72) u120 120),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1762,Z5635,Z1762,Z1762⟩,⟨(R u49 Z2682 49),Z6654,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3675,(R Z7739 u99 99),Z3675,Z3675⟩⟩,⟨⟨Z999,(R (R Z4899 u72 72) u120 120),Z999,Z999⟩,⟨(R u38 Z2045 38),Z5867,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2979,(R Z6877 u64 64),Z2979,Z2979⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨Z147,Z4415,Z147,Z147⟩,⟨Z1254,Z5347,Z1254,Z1254⟩,⟨(R u109 Z2361 109),Z6212,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3206,Z7312,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z446 65),(R Z4680 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),Z5509,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2553 113),(R Z6464 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,(R Z7545 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4814 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1827 44),(R Z5668 u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6694,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3762,(R Z7774 u99 99),Z3762,Z3762⟩⟩,⟨⟨(R Z1037 u92 92),Z5217,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u44 Z2150 44),Z5992,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2997,(R Z6992 u99 99),Z2997,Z2997⟩,(R Z4043 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4194,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1042,Z5225,Z1042,Z1042⟩,⟨Z2171,Z6008,Z2171,Z2171⟩,⟨Z3018,(R Z7003 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z164,Z4443,Z164,Z164⟩,⟨(R u93 Z1286 93),Z5353,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2386 45),Z6224,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3228,(R Z7319 u64 64),Z3228,Z3228⟩⟩,⟨⟨(R u14 Z465 14),Z4688,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1497 93),Z5519,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2558 113),(R Z6478 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R Z7565 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4822 u72 72) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,Z5690,Z1834,Z1834⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6719 u24 24),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3773,(R (R Z7786 u64 64) u99 99),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,Z5253,Z1133,Z1133⟩,⟨Z2215,Z6052,Z2215,Z2215⟩,⟨Z3042,Z7093,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z233 65),Z4486,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1357 u92 92),Z5410,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u80 Z2470 80),Z6276,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3291,(R Z7362 u99 99),Z3291,Z3291⟩⟩,⟨⟨(R Z533 u12 12),(R Z4719 u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1568 29),Z5575,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3575,(R Z7631 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z930,(R Z4844 u72 72),Z930,Z930⟩,⟨(R u109 Z1917 109),Z5777,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2846,(R Z6809 u99 99),Z2846,Z2846⟩,⟨Z3856,(R Z7839 u64 64),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4294,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1165,Z5301,Z1165,Z1165⟩,⟨(R u44 Z2256 44),(R Z6098 u64 64),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3066 44),Z7210,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z302,Z4562,Z302,Z302⟩,⟨(R Z1408 u92 92),Z5436,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2509 113),Z6378,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩,⟨⟨Z555,(R Z4781 u72 72),Z555,Z555⟩,⟨Z1712,(R Z5594 u120 120),Z1712,Z1712⟩,⟨Z2664,(R Z6596 u99 99),Z2664,Z2664⟩,⟨Z3633,(R Z7675 u24 24),Z3633,Z3633⟩⟩,⟨⟨Z983,(R Z4888 u72 72),Z983,Z983⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5851,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2958,(R Z6851 u99 99),Z2958,Z2958⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4362,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1195,Z5324,Z1195,Z1195⟩,⟨(R u109 Z2319 109),Z6178,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7264 u64 64) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z354,(R Z4659 u120 120),Z354,Z354⟩,⟨(R u29 Z1474 29),Z5492,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2526 49),Z6430,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3399,(R Z7531 u99 99),Z3399,Z3399⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4800 u72 72),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1789,(R Z5643 u120 120),Z1789,Z1789⟩,⟨Z2731,Z6668,Z2731,Z2731⟩,⟨Z3726,(R Z7747 u64 64),Z3726,Z3726⟩⟩,⟨⟨Z1016,Z5195,Z1016,Z1016⟩,⟨Z2050,Z5962,Z2050,Z2050⟩,⟨Z2986,Z6912,Z2986,Z2986⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4214,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z5233,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2183 u108 108),Z6020,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3026,Z7014,Z3026,Z3026⟩⟩,⟨⟨(R u76 Z175 76),Z4448,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1304,Z5376,Z1304,Z1304⟩,⟨(R u109 Z2409 109),Z6240,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),Z7326,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4695 u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1533 93),Z5527,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2577 49),(R Z6486 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3495,(R Z7588 u99 99),Z3495,Z3495⟩⟩,⟨⟨Z904,(R Z4826 u72 72),Z904,Z904⟩,⟨(R u44 Z1838 44),Z5697,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2805,(R Z6763 u64 64),Z2805,Z2805⟩,⟨Z3799,(R (R Z7796 u64 64) u99 99),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4254,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1138,Z5271,Z1138,Z1138⟩,⟨(R Z2238 u108 108),Z6064,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3046,Z7165,Z3046,Z3046⟩⟩,⟨⟨(R u14 Z249 14),Z4491,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u28 Z1365 28),(R Z5414 u120 120),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u80 Z2477 80),(R Z6292 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3311 u120 120),Z7371,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z537 u12 12),Z4728,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1592 93),Z5579,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2628,(R Z6566 u64 64),Z2628,Z2628⟩,⟨Z3589,(R Z7647 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z934,(R Z4848 u72 72),Z934,Z934⟩,⟨(R u38 Z1937 38),(R Z5785 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6819 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3868,Z7844,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1171 u24 24),Z5305,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6120,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3079,(R Z7218 u99 99),Z3079,Z3079⟩⟩,⟨⟨Z317,(R Z4575 u120 120),Z317,Z317⟩,⟨Z1412,Z5442,Z1412,Z1412⟩,⟨(R u113 Z2513 113),Z6392,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,(R (R Z7503 u24 24) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z593 76),(R Z4785 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1736,Z5611,Z1736,Z1736⟩,⟨Z2674,Z6608,Z2674,Z2674⟩,⟨Z3642,(R (R Z7681 u24 24) u64 64),Z3642,Z3642⟩⟩,⟨⟨Z988,(R Z4892 u72 72),Z988,Z988⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5856,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2969,Z6857,Z2969,Z2969⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4374,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1199,Z5330,Z1199,Z1199⟩,⟨(R u109 Z2323 109),(R Z6186 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7282 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4666,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1485 93),Z5497,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2530 49),Z6444,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3422,(R Z7537 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z755 80),(R Z4807 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u44 Z1820 44),(R Z5647 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2749,Z6678,Z2749,Z2749⟩,⟨Z3733,(R Z7762 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z1022,(R Z5204 u120 120),Z1022,Z1022⟩,⟨(R u109 Z2110 109),Z5974,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,(R Z6947 u24 24),Z2990,Z2990⟩,(R (R Z4033 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4228,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),Z5240,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2187,(R Z6027 u64 64),Z2187,Z2187⟩,⟨Z3031,Z7054,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z187 76),(R Z4454 u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u28 Z1321 28),Z5381,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2420 109),(R Z6248 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3244,(R (R Z7334 u24 24) u99 99),Z3244,Z3244⟩⟩,⟨⟨(R u76 Z501 76),Z4702,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5531,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u49 Z2587 49),(R Z6534 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3505,(R Z7599 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z908,(R Z4833 u72 72),Z908,Z908⟩,⟨Z1863,Z5701,Z1863,Z1863⟩,⟨(R u103 Z2829 103),Z6793,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3827,(R Z7807 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4266,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1143,Z5275,Z1143,Z1143⟩,⟨(R u44 Z2243 44),Z6078,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3050,(R Z7176 u24 24),Z3050,Z3050⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R Z4498 u120 120),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1376,Z5419,Z1376,Z1376⟩,⟨(R u49 Z2492 49),(R Z6356 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7387 u64 64),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4769 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),(R Z5583 u120 120),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64)⟩,⟨Z2649,(R Z6572 u99 99),Z2649,Z2649⟩,⟨Z3613,(R (R Z7655 u24 24) u99 99),Z3613,Z3613⟩⟩,⟨⟨Z962,(R (R Z4864 u72 72) u120 120),Z962,Z962⟩,⟨(R (R u38 Z1946 38) u46 46),Z5840,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u49 Z2895 49),(R Z6839 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3877⟩⟩,⟨⟨⟨Z88,Z4322,Z88,Z88⟩,⟨Z1178,(R Z5309 u120 120),Z1178,Z1178⟩,⟨(R u45 Z2303 45),Z6146,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7235 u24 24),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z340,Z4584,Z340,Z340⟩,⟨(R u32 (R u28 Z1418 28) 32),Z5466,(R u32 (R u28 Z1418 28) 32),(R u32 (R u28 Z1418 28) 32)⟩,⟨(R u113 Z2517 113),(R Z6404 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3355,(R Z7508 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4792 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1759 u102 102),Z5616,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2678,Z6620,Z2678,Z2678⟩,⟨Z3649,(R Z7735 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z993,(R Z4896 u72 72),Z993,Z993⟩,⟨(R u38 Z2042 38),(R Z5863 u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2975,(R Z6862 u64 64),Z2975,Z2975⟩,(R Z4009 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4399,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z5342,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2328 109),(R Z6200 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3201,(R Z7308 u24 24),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z408 1),Z4672,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),Z5502,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2550 113),(R (R Z6458 u24 24) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,Z7542,Z3451,Z3451⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z4811 u72 72),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1824,Z5665,Z1824,Z1824⟩,⟨(R u38 Z2754 38),Z6684,(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3758,(R Z7771 u99 99),Z3758,Z3758⟩⟩,⟨⟨Z1031,Z5212,Z1031,Z1031⟩,⟨(R u109 Z2122 109),(R Z5982 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2994,(R (R Z6973 u24 24) u99 99),Z2994,Z2994⟩,(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4238 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R u44 Z2197 44),Z6036,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3035,(R Z7086 u99 99),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z221 65),Z4464,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R Z5404 u120 120),Z1353,Z1353⟩,⟨(R u109 Z2424 109),Z6264,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3259,(R Z7353 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z524,(R Z4710 u120 120),Z524,Z524⟩,⟨(R u29 Z1564 29),(R Z5568 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),Z6546,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3531,Z7619,Z3531,Z3531⟩⟩,⟨⟨Z923,(R Z4837 u72 72),Z923,Z923⟩,⟨(R (R Z1869 u99 99) u108 108),Z5768,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u103 Z2833 103),Z6798,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3847,(R Z7814 u64 64),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4287,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1147,Z5295,Z1147,Z1147⟩,⟨(R u44 Z2248 44),Z6086,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u28 Z3056 28),Z7205,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4506,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1402,Z5428,Z1402,Z1402⟩,⟨(R u49 Z2505 49),(R Z6368 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,(R Z7489 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z546 76),(R Z4774 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5588,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2653,(R Z6584 u99 99),Z2653,Z2653⟩,⟨Z3618,(R Z7661 u24 24),Z3618,Z3618⟩⟩,⟨⟨Z970,(R Z4883 u72 72),Z970,Z970⟩,⟨(R u103 Z2007 103),(R Z5847 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2934 113),Z6846,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4347,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,Z5315,Z1184,Z1184⟩,⟨(R u109 Z2315 109),Z6154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7251,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u103 Z344 103),Z4651,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u32 (R u28 Z1426 28) 32),Z5488,(R u32 (R u28 Z1426 28) 32),(R u32 (R u28 Z1426 28) 32)⟩,⟨Z2522,(R Z6416 u99 99),Z2522,Z2522⟩,⟨Z3384,(R Z7522 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R Z4796 u72 72),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1763 u102 102),Z5636,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2708 113),Z6656,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3677,(R (R Z7740 u64 64) u99 99),Z3677,Z3677⟩⟩,⟨⟨(R u28 Z1003 28),(R (R Z4900 u72 72) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u38 Z2046 38),Z5868,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2982,(R Z6882 u64 64),Z2982,Z2982⟩,(R Z4023 u72 72)⟩⟩,⟨⟨⟨Z154,Z4418,Z154,Z154⟩,⟨(R u29 Z1255 29),(R Z5348 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6214,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3207,Z7314,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z447 65),Z4682,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),Z5511,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2554 113),(R Z6470 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,Z7554,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4816 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1828,Z5669,Z1828,Z1828⟩,⟨(R Z2782 u120 120),Z6696,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3763,(R (R Z7775 u64 64) u99 99),Z3763,Z3763⟩⟩,⟨⟨Z1038,(R Z5218 u120 120),Z1038,Z1038⟩,⟨(R u44 Z2151 44),(R Z5994 u99 99),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2998,Z6993,Z2998,Z2998⟩,(R Z4044 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4198,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1044 29),Z5229,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2179,Z6010,Z2179,Z2179⟩,⟨Z3022,Z7010,Z3022,Z3022⟩⟩,⟨⟨(R Z165 u12 12),Z4444,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1287 93),Z5358,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2394 45),Z6228,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3229,(R Z7320 u24 24),Z3229,Z3229⟩⟩,⟨⟨(R u14 Z478 14),Z4690,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1498 93),Z5520,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2574,(R Z6480 u24 24),Z2574,Z2574⟩,⟨Z3488,(R Z7572 u24 24),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4823 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1835 44),Z5692,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2787,(R Z6730 u64 64),Z2787,Z2787⟩,⟨Z3793,(R Z7789 u99 99),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,(R Z5254 u120 120),Z1134,Z1134⟩,⟨Z2231,(R Z6054 u24 24),Z2231,Z2231⟩,⟨Z3043,(R Z7110 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R u65 Z239 65),Z4487,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1359 u92 92),Z5411,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u80 Z2471 80),Z6280,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3293,(R Z7364 u99 99),Z3293,Z3293⟩⟩,⟨⟨(R Z534 u12 12),Z4722,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1569 29),Z5576,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3581,(R (R Z7643 u24 24) u99 99),Z3581,Z3581⟩⟩,⟨⟨Z931,(R (R Z4845 u72 72) u120 120),Z931,Z931⟩,⟨(R u38 Z1927 38),Z5780,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2852,Z6810,Z2852,Z2852⟩,⟨Z3857,Z7840,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4296,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z5302,Z1167,Z1167⟩,⟨(R u44 Z2259 44),(R Z6100 u64 64),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u28 Z3067 28),Z7212,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z305,Z4563,Z305,Z305⟩,⟨(R Z1409 u92 92),Z5438,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2510 113),Z6380,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,Z7496,Z3326,Z3326⟩⟩,⟨⟨Z557,(R Z4782 u72 72),Z557,Z557⟩,⟨(R u38 Z1723 38),Z5595,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2668,(R (R Z6598 u64 64) u99 99),Z2668,Z2668⟩,⟨Z3637,(R (R Z7677 u24 24) u64 64),Z3637,Z3637⟩⟩,⟨⟨Z984,(R Z4889 u72 72),Z984,Z984⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z5853 u120 120),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2959,(R Z6853 u99 99),Z2959,Z2959⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4366,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1196,Z5325,Z1196,Z1196⟩,⟨(R u109 Z2320 109),Z6180,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7269,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z357,(R Z4660 u120 120),Z357,Z357⟩,⟨(R u29 Z1477 29),Z5493,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2527 49),Z6432,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3413,(R Z7533 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4801 u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1791 u39 39),Z5644,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2734,(R Z6672 u64 64),Z2734,Z2734⟩,⟨Z3729,Z7756,Z3729,Z3729⟩⟩,⟨⟨Z1018,Z5196,Z1018,Z1018⟩,⟨(R u103 Z2061 103),Z5964,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2987,Z6918,Z2987,Z2987⟩,(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4215,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z5234,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2184 u108 108),Z6022,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3028,Z7029,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z176 76),Z4450,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1307,(R Z5378 u120 120),Z1307,Z1307⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6242,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3237,Z7327,Z3237,Z3237⟩⟩,⟨⟨Z495,(R Z4696 u120 120),Z495,Z495⟩,⟨(R u93 Z1535 93),(R Z5528 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2578 49),(R Z6488 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3496,Z7589,Z3496,Z3496⟩⟩,⟨⟨Z905,(R Z4828 u72 72),Z905,Z905⟩,⟨Z1856,(R Z5698 u120 120),Z1856,Z1856⟩,⟨(R Z2810 u39 39),Z6766,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3800,Z7803,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4258,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,Z5272,Z1140,Z1140⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6068 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3047,(R Z7166 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u14 Z261 14),Z4492,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u28 Z1368 28),Z5415,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u80 Z2481 80),Z6350,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7375,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z538,Z4730,Z538,Z538⟩,⟨(R u93 Z1593 93),Z5580,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2645,(R Z6567 u64 64),Z2645,Z2645⟩,⟨Z3591,(R (R Z7651 u24 24) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z936,(R Z4861 u72 72),Z936,Z936⟩,⟨(R u38 Z1940 38),Z5787,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6820 u24 24) u99 99),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3873,(R Z7845 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4310,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1172 u24 24),Z5306,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6122 u24 24),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3080,Z7221,Z3080,Z3080⟩⟩,⟨⟨(R Z322 u39 39),Z4578,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u32 (R u28 Z1414 28) 32),Z5447,(R u32 (R u28 Z1414 28) 32),(R u32 (R u28 Z1414 28) 32)⟩,⟨(R u113 Z2514 113),Z6396,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,(R Z7504 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4786 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1752,(R Z5613 u120 120),Z1752,Z1752⟩,⟨(R Z2675 u120 120),Z6610,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3644,(R (R Z7686 u24 24) u64 64),Z3644,Z3644⟩⟩,⟨⟨Z989,(R Z4893 u72 72),Z989,Z989⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5858 u120 120),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2970,Z6858,Z2970,Z2970⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4375,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,Z5335,Z1200,Z1200⟩,⟨(R u109 Z2324 109),(R Z6188 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7285,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4667,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),(R Z5499 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2531 49),(R Z6448 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3427,(R (R Z7538 u64 64) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z757 80),(R Z4808 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1821,(R Z5648 u120 120),Z1821,Z1821⟩,⟨(R u38 Z2750 38),Z6680,(R u38 Z2750 38),(R u38 Z2750 38)⟩,⟨Z3735,(R Z7767 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z1025,Z5205,Z1025,Z1025⟩,⟨(R u109 Z2115 109),Z5976,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,(R Z6950 u99 99),Z2991,Z2991⟩,(R (R Z4034 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4230,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,Z5242,Z1091,Z1091⟩,⟨(R Z2188 u108 108),(R Z6028 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3032,Z7082,Z3032,Z3032⟩⟩,⟨⟨(R Z190 u72 72),(R Z4456 u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u28 Z1322 28),Z5397,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2421 109),Z6254,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3246,(R Z7335 u24 24),Z3246,Z3246⟩⟩,⟨⟨Z505,Z4704,Z505,Z505⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5545,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u49 Z2588 49),(R Z6536 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3506,(R (R Z7604 u64 64) u99 99),Z3506,Z3506⟩⟩,⟨⟨Z920,(R (R Z4834 u72 72) u120 120),Z920,Z920⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5703 u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u103 Z2830 103),(R Z6794 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3829,Z7809,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4274,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1144,Z5276,Z1144,Z1144⟩,⟨(R u44 Z2244 44),Z6080,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3051,Z7185,Z3051,Z3051⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4500 u120 120),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1380,Z5424,Z1380,Z1380⟩,⟨(R u49 Z2494 49),Z6362,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7390,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4770 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5584,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2650,(R Z6578 u99 99),Z2650,Z2650⟩,⟨Z3614,(R (R Z7657 u24 24) u99 99),Z3614,Z3614⟩⟩,⟨⟨Z967,(R Z4865 u72 72),Z967,Z967⟩,⟨(R (R u38 Z1948 38) u46 46),Z5842,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u113 Z2921 113),Z6840,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4330,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1179,Z5310,Z1179,Z1179⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6148,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7237 u24 24) u64 64),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u103 Z341 103),Z4587,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u32 (R u28 Z1420 28) 32),(R Z5469 u120 120),(R u32 (R u28 Z1420 28) 32),(R u32 (R u28 Z1420 28) 32)⟩,⟨(R u113 Z2518 113),Z6410,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,(R Z7509 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4793 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1760 u102 102),Z5633,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2679 u120 120),Z6624,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3651,(R Z7736 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u28 Z997 28),(R Z4897 u72 72),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u38 Z2043 38),(R Z5865 u120 120),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2976,(R Z6873 u64 64),Z2976,Z2976⟩,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4404,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),Z5345,(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2356 109),Z6204,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3202,Z7310,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z434 65),Z4676,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),(R Z5505 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2551 113),(R (R Z6460 u24 24) u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3452,Z7543,Z3452,Z3452⟩⟩,⟨⟨Z830,(R Z4812 u72 72),Z830,Z830⟩,⟨Z1825,Z5666,Z1825,Z1825⟩,⟨Z2769,(R Z6688 u64 64),Z2769,Z2769⟩,⟨Z3759,(R Z7772 u99 99),Z3759,Z3759⟩⟩,⟨⟨Z1034,Z5215,Z1034,Z1034⟩,⟨Z2133,(R Z5984 u24 24),Z2133,Z2133⟩,⟨Z2995,(R Z6974 u24 24),Z2995,Z2995⟩,(R Z4039 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4239 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5246,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u44 Z2198 44),Z6046,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3037,Z7087,Z3037,Z3037⟩⟩,⟨⟨(R u65 Z226 65),Z4466,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1354 u92 92),Z5405,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2435,Z6270,Z2435,Z2435⟩,⟨Z3260,Z7354,Z3260,Z3260⟩⟩,⟨⟨Z525,(R Z4711 u120 120),Z525,Z525⟩,⟨(R u29 Z1565 29),Z5569,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),Z6548,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3534,Z7620,Z3534,Z3534⟩⟩,⟨⟨Z924,(R Z4839 u72 72),Z924,Z924⟩,⟨(R Z1870 u108 108),Z5771,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2835 u120 120),Z6800,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3849,(R Z7816 u64 64),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4288,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z5296,Z1148,Z1148⟩,⟨(R u44 Z2250 44),Z6088,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3060 44),(R Z7206 u99 99),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4508,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1404,Z5429,Z1404,Z1404⟩,⟨(R u113 Z2506 113),Z6370,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,Z7491,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z547 76),(R Z4777 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5591,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2654,(R Z6586 u99 99),Z2654,Z2654⟩,⟨Z3619,(R Z7662 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z971,(R (R Z4885 u72 72) u120 120),Z971,Z971⟩,⟨(R u103 Z2013 103),(R Z5848 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2939 113),(R Z6847 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4350,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,Z5317,Z1186,Z1186⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7256 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u103 Z345 103),Z4652,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u32 (R u28 Z1431 28) 32),Z5489,(R u32 (R u28 Z1431 28) 32),(R u32 (R u28 Z1431 28) 32)⟩,⟨(R u49 Z2523 49),Z6420,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,Z7523,Z3385,Z3385⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R Z4797 u72 72),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1786 u39 39),Z5638,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2713 113),Z6658,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3679,Z7742,Z3679,Z3679⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4901 u72 72),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2047,(R Z5869 u120 120),Z2047,Z2047⟩,⟨Z2983,(R Z6883 u64 64),Z2983,Z2983⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨Z160,Z4422,Z160,Z160⟩,⟨(R u29 Z1260 29),Z5349,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2382,Z6216,Z2382,Z2382⟩,⟨Z3208,Z7315,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z452 65),Z4684,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1494 93),Z5516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2555 113),(R Z6472 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,(R Z7556 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4819 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1829 44),Z5670,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6704,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3764,(R Z7782 u99 99),Z3764,Z3764⟩⟩,⟨⟨(R Z1039 u92 92),Z5219,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u44 Z2152 44),(R Z5996 u99 99),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2999,Z6995,Z2999,Z2999⟩,(R Z4046 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32369 ok32369)
