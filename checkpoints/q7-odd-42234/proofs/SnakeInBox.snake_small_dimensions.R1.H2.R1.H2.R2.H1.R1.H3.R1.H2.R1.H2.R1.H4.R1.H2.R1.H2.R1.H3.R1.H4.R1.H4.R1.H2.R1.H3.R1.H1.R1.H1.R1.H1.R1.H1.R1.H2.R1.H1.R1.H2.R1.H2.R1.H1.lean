import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2301168 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391763) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 1785863) (lf 97318121824421) (lf 97318121824421)) (lf 120410282221763) (lf 129757942939812)) (node (node (lf 385031) (lf 3277113) (lf 385031) (lf 385031)) (node (lf 16040452267) (lf 117659019165736) (lf 16040452267) (lf 16040452267)) (lf 101553901283135817486237712) (lf 68727060930605)) (node (node (lf 18143619751945) (lf 3293533) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504349) (lf 16913219708) (lf 33539064504349) (lf 33539064504349)) (lf 123709622493385) (lf 1657386792662171728)) (node (node (lf 10671579287) (lf 3539325) (lf 10671579287) (lf 10671579287)) (lf 13758931139) (lf 12913288357382309134366) (lf 210015244501054))) (node (node (node (lf 303109) (lf 3195163) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 10200743953) (lf 1400875) (lf 1400875)) (lf 7315529805) (lf 1071984270166769830)) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 15704342580) (lf 11879686313) (lf 11879686313)) (lf 5839151171) (lf 139104396091597)) (node (node (lf 7969714099905612644488) (lf 3309923) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564831) (lf 139653681234026) (lf 1564831) (lf 1564831)) (lf 122060556427466) (lf 132507057660081)) (node (node (lf 123705863954585) (lf 10200743941) (lf 123705863954585) (lf 123705863954585)) (lf 98530627489893313900199942) (lf 140202699579551) (lf 141304358969585))) (node (node (node (lf 40134926082057) (lf 3457315) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094042157) (lf 15033171985) (lf 4094042157) (lf 4094042157)) (lf 5436465227) (lf 16712016041)) (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (node (lf 12819308711) (lf 116561655005256) (lf 12819308711) (lf 12819308711)) (lf 120960776315028) (lf 61030076833871)) (node (node (lf 6241394717) (lf 3285391) (lf 6241394717) (lf 6241394717)) (lf 12685025441) (lf 12839492374438441746460) (lf 25233924152)) (node (node (lf 10773096719422698307588) (lf 15033171973) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 8486466157489772093574) (lf 123710025212121) (lf 9482770506747171700960))) (node (node (node (lf 630829) (lf 3195179) (lf 630829) (lf 630829)) (node (lf 1433647) (lf 10201022488) (lf 1433647) (lf 1433647)) (lf 14966972619) (lf 13355938164705535279146)) (node (node (lf 47830836387863) (lf 3342675) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 136353669906516) (lf 12416524441) (lf 12416524441)) (lf 122609976533143) (lf 140203773485287)) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (lf 6644359235) (lf 139103053717709) (lf 1711436585126035516)) (node (node (lf 1384489) (lf 1105937) (lf 1384489) (lf 1384489)) (lf 128107668906183) (lf 9445746397716005126304) (lf 3178761)))) (node (node (node (node (lf 286727) (lf 3277077) (lf 286727) (lf 286727)) (node (lf 128105521160359) (lf 15435874311) (lf 128105521160359) (lf 128105521160359)) (lf 129206509461699) (lf 61029808136231)) (node (node (lf 647215) (lf 3440955) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 132506252353743) (lf 16175177963)) (node (node (lf 10330428896601853558792) (lf 3277151) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570810925) (lf 131956428636256) (lf 68723570810925) (lf 68723570810925)) (lf 119311307448473) (lf 1657386792661942320)) (node (node (lf 14966579351) (lf 3441023) (lf 14966579351) (lf 14966579351)) (lf 14295834821) (lf 123710025195679) (lf 141304358887615))) (node (node (node (lf 1351813) (lf 3440925) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 426001) (lf 58827831894059) (lf 58827831894059)) (lf 100344827939109294114947140) (lf 15638257865)) (node (node (lf 663569) (lf 3293509) (lf 663569) (lf 663569)) (node (lf 33538930286613) (lf 17046683700) (lf 33538930286613) (lf 33538930286613)) (lf 51132995625029) (lf 9298240007368015970476)) (node (node (lf 7969822190145161560200) (lf 3457383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325167) (lf 138555109113976) (lf 17114325167) (lf 17114325167)) (lf 122060489179290) (lf 9445818464107210014896)) (node (node (lf 15100813465) (lf 425989) (lf 15100813465) (lf 15100813465)) (lf 118210990497987) (lf 9371954918371161129118) (lf 17249067249))) (node (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315365933) (lf 15704342545) (lf 7315365933) (lf 7315365933)) (lf 5302214727) (lf 132506789159081)) (node (node (lf 46732801122323) (lf 3440973) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819161239) (lf 126457259802696) (lf 12819161239) (lf 12819161239)) (lf 1761367) (lf 69826438291535)) (node (node (lf 85837127663781805736280084) (lf 3408241) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295642878112) (lf 139103322218715) (lf 136904835801273)) (node (node (lf 1368103) (lf 15704342533) (lf 1368103) (lf 1368103)) (lf 40136939708425) (lf 141302345490649) (lf 3219847))) (node (node (node (lf 1679505) (lf 3178801) (lf 1679505) (lf 1679505)) (node (lf 7449485359) (lf 14630977560) (lf 7449485359) (lf 7449485359)) (lf 16040845519) (lf 130857723322570)) (node (node (lf 10671562903) (lf 3473749) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 123159664394326) (lf 16711622825) (lf 16711622825)) (lf 999917878962077846) (lf 140203773485231)) (node (node (lf 6375612447) (lf 3449251) (lf 6375612447) (lf 6375612447)) (lf 13624729795) (lf 9298154428528259072156) (lf 141304224522429)) (node (node (lf 31339370061863) (lf 11274616839) (lf 31339370061863) (lf 31339370061863)) (lf 128107668906181) (lf 6913024067) (lf 3178765)))) (node (node (node (node (lf 548899) (lf 3277079) (lf 548899) (lf 548899)) (node (lf 128105521160357) (lf 16107044871) (lf 128105521160357) (lf 128105521160357)) (lf 1053955576194228418) (lf 1612345298024710182)) (node (node (lf 1695889) (lf 3162431) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 139649252048936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 132506252353737) (lf 16980484331)) (node (node (lf 84122774184073) (lf 3408225) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091037) (lf 128658296356966) (lf 16980091037) (lf 16980091037)) (lf 136904298930329) (lf 132507192107217)) (node (node (lf 53328528793629) (lf 57349) (lf 53328528793629) (lf 53328528793629)) (lf 43435608825923) (lf 140202833862863) (lf 140754603065534))) (node (node (node (lf 188423) (lf 3211553) (lf 188423) (lf 188423)) (node (lf 11678351531) (lf 13422362641) (lf 11678351531) (lf 11678351531)) (lf 15906480331) (lf 132506789404841)) (node (node (lf 1712273) (lf 3227975) (lf 1712273) (lf 1712273)) (node (lf 1387141674337476644) (lf 1785914) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1531274456545771588) (lf 62129856929871)) (node (node (lf 120407194837147) (lf 3391851) (lf 120407194837147) (lf 120407194837147)) (lf 12819341473) (lf 53332555767837) (lf 9445818463007429755056)) (node (node (lf 6644080675) (lf 13422362629) (lf 6644080675) (lf 6644080675)) (lf 127008023060679) (lf 53332690051153) (lf 17249050873))) (node (node (node (lf 237585) (lf 3309863) (lf 237585) (lf 237585)) (node (lf 15906218155) (lf 16643981329) (lf 15906218155) (lf 15906218155)) (lf 7449731143) (lf 61030211084387)) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119913) (lf 138551887888456) (lf 66524279119913) (lf 66524279119913)) (lf 1540282755446358086) (lf 140203907735787)) (node (node (lf 14832345243) (lf 3506545) (lf 14832345243) (lf 14832345243)) (lf 1153025970560958624) (lf 121510733455517) (lf 136904768684216)) (node (node (lf 56628003266595) (lf 16643981317) (lf 56628003266595) (lf 56628003266595)) (lf 12101424440460528091144) (lf 141302345490593) (lf 3326211))) (node (node (node (lf 1417373) (lf 3391797) (lf 1417373) (lf 1417373)) (node (lf 4228243495) (lf 131951596797976) (lf 4228243495) (lf 4228243495)) (lf 53331750412361) (lf 130857655943338)) (node (node (lf 963857191877664902) (lf 3408215) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638710399003) (lf 136353804124246) (lf 34638710399003) (lf 34638710399003)) (lf 136903762043093) (lf 9372026984762366017710)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 46734143692867) (lf 69825498701911) (lf 140754468700348)) (node (node (lf 26940786647049) (lf 475143) (lf 26940786647049) (lf 26940786647049)) (lf 8560262138234951729288) (lf 13060772241828601151522) (lf 3293453)))) (node (node (node (node (lf 13020217476) (lf 3473689) (lf 13020217476) (lf 13020217476)) (node (lf 8560081976655523119240) (lf 16912449543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6241755211) (lf 131407277777063)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 14362001460) (lf 132503030849709) (lf 132503030849709)) (lf 8855446076609772716176) (lf 139104127639725)) (node (node (lf 119307280507017) (lf 3514795) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823216705567) (lf 139653412798566) (lf 69823216705567) (lf 69823216705567)) (lf 9150562459341049888920) (lf 132507192074417)) (node (node (lf 10625756950164884652048) (lf 139269) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 56630151028807) (lf 122610245099679) (lf 141304359002361))) (node (node (node (lf 1237127) (lf 3326241) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 14362001425) (lf 3020251173) (lf 3020251173)) (lf 14832738501) (lf 16712081641)) (node (node (lf 1812127763) (lf 3424585) (lf 1812127763) (lf 1812127763)) (node (lf 11363464596172608667668) (lf 16107044922) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1531274456545656852) (lf 62129856897071)) (node (node (lf 1946378261) (lf 3195245) (lf 1946378261) (lf 1946378261)) (lf 17248542881) (lf 68725718556701) (lf 3080313)) (node (node (lf 10699552938607316860963) (lf 14362001413) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 127008023109831) (lf 1585320401457348640) (lf 141303956250849))) (node (node (node (lf 368645) (lf 3424553) (lf 368645) (lf 368645)) (node (lf 12684992677) (lf 17046683665) (lf 12684992677) (lf 12684992677)) (lf 14027448519) (lf 61030076801099)) (node (node (lf 85772108734596) (lf 3162451) (lf 85772108734596) (lf 85772108734596)) (node (lf 1405189058262794264) (lf 123159530176596) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1540282755446259734) (lf 132507192058063)) (node (node (lf 12684861589) (lf 3424627) (lf 12684861589) (lf 12684861589)) (lf 5033730115) (lf 139103322218709) (lf 68726792364093)) (node (node (lf 127005338443943) (lf 17046683653) (lf 127005338443943) (lf 127005338443943)) (lf 1477224663142137864) (lf 123709890896033) (lf 3482023))) (node (node (node (lf 253969) (lf 3522869) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 11274715176) (lf 12819243183) (lf 12819243183)) (lf 62127843418185) (lf 62129722712109)) (node (node (lf 31337759301653) (lf 3539287) (lf 31337759301653) (lf 31337759301653)) (node (lf 1414163272302936090) (lf 15436824678) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 123709622509721) (lf 9372022478413690945710)) (node (node (lf 10805829787) (lf 3416479) (lf 10805829787) (lf 10805829787)) (lf 11953868501719538221060) (lf 69825364418639) (lf 2089087)) (node (node (lf 10920724719606218145828) (lf 14227767303) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 58829040083011) (lf 15839592644) (lf 3244303))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 286725) (lf 286725)) (node (lf 101716168335525) (lf 1785991) (lf 101716168335525) (lf 101716168335525)) (lf 129206375243971) (lf 1892455)) (node (node (lf 647175) (lf 3309881) (lf 647175) (lf 647175)) (node (lf 12819226791) (lf 14631108648) (lf 12819226791) (lf 12819226791)) (lf 101553901350691461298487312) (lf 13429788193594314407980)) (node (node (lf 31338296188949) (lf 3342685) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570860085) (lf 17047437438) (lf 68723570860085) (lf 68723570860085)) (lf 136904298930389) (lf 1657386792662171696)) (node (node (lf 12819095707) (lf 3359103) (lf 12819095707) (lf 12819095707)) (lf 14295802051) (lf 123710025195735) (lf 1720444884026638398))) (node (node (node (lf 565253) (lf 3244315) (lf 565253) (lf 565253)) (node (lf 32438613270563) (lf 10201735192) (lf 32438613270563) (lf 32438613270563)) (lf 6241755205) (lf 130857387475110)) (node (node (lf 139273) (lf 3195205) (lf 139273) (lf 139273)) (node (lf 16174686381) (lf 16107044916) (lf 16174686381) (lf 16174686381)) (lf 5839151123) (lf 139104396091565)) (node (node (lf 7969822190145161576596) (lf 3359079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2089151) (lf 136355548954736) (lf 2089151) (lf 2089151)) (lf 122060556427418) (lf 141303419314353)) (node (node (lf 15100813471) (lf 10201636888) (lf 15100813471) (lf 15100813471)) (lf 98531217785703672605851654) (lf 9371954918371161194702) (lf 141304358969569))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315267629) (lf 15033573472) (lf 7315267629) (lf 7315267629)) (lf 5436465223) (lf 15638012073)) (node (node (lf 29138736029715) (lf 3195211) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564839) (lf 117661166649416) (lf 1564839) (lf 1564839)) (lf 118761551593620) (lf 61030076833839)) (node (node (lf 4093878293) (lf 3309935) (lf 4093878293) (lf 4093878293)) (lf 17248526513) (lf 12839492372788570325020) (lf 141303956185305)) (node (node (lf 10773132750418740527108) (lf 15033475168) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8486466157489704943750) (lf 123710025212113) (lf 3162371))) (node (node (node (lf 9887797121271134814212) (lf 3244331) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288719403) (lf 109961363914776) (lf 3288719403) (lf 3288719403)) (lf 16040714443) (lf 13355929156955920744490)) (node (node (lf 47830836371475) (lf 3375445) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711622825) (lf 138552693194836) (lf 16711622825) (lf 16711622825)) (lf 122060287959238) (lf 131407411994831)) (node (node (lf 2214846491) (lf 3375481) (lf 2214846491) (lf 2214846491)) (lf 97322144410151951708749891) (lf 139103053717661) (lf 1711436585126035516)) (node (node (lf 26940786663461) (lf 1187975) (lf 26940786663461) (lf 26940786663461)) (lf 119310502125705) (lf 9445746397715736690848) (lf 3211529)))) (node (node (node (node (lf 548871) (lf 3162391) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 15436144742) (lf 101716705222821) (lf 101716705222821)) (lf 129207314800843) (lf 1612349146651181126)) (node (node (lf 9961593105864873607174) (lf 3506491) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1450033) (lf 131952670539816) (lf 1450033) (lf 1450033)) (lf 123709085556937) (lf 139104396091627)) (node (node (lf 10330428900450345598984) (lf 3318163) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570810909) (lf 136354475212896) (lf 68723570810909) (lf 68723570810909)) (lf 136903762026649) (lf 1657386792527724592)) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (lf 14295867589) (lf 123710025162959) (lf 141304358756543))) (node (node (node (lf 1613957) (lf 3522845) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 1187892) (lf 58827831861283) (lf 58827831861283)) (lf 14027432139) (lf 15638257833)) (node (node (lf 1187977) (lf 3342661) (lf 1187977) (lf 1187977)) (node (lf 31339638464533) (lf 13422362682) (lf 31339638464533) (lf 31339638464533)) (lf 51132995624981) (lf 1957999)) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 139654620758136) (lf 17114325151) (lf 17114325151)) (lf 1810525) (lf 8892402629997261095088)) (node (node (lf 8264866511433774596240) (lf 1089588) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 127007083520195) (lf 9371954918370892693662) (lf 17249067233))) (node (node (node (lf 6198790635083801870468) (lf 3162407) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686315) (lf 15704662122) (lf 11879686315) (lf 11879686315)) (lf 6375989323) (lf 136904835670185)) (node (node (lf 29139004497941) (lf 3457357) (lf 29139004497941) (lf 29139004497941)) (node (lf 104465954029718) (lf 128656283091016) (lf 104465954029718) (lf 104465954029718)) (lf 52232641470535) (lf 69826438291503)) (node (node (lf 10805813403) (lf 3441009) (lf 10805813403) (lf 10805813403)) (lf 1153025970829459632) (lf 123709890977949) (lf 140754200363224)) (node (node (lf 25841275035683) (lf 15704563818) (lf 25841275035683) (lf 25841275035683)) (lf 44535120453641) (lf 123710025179297) (lf 3227907))) (node (node (node (lf 1286277) (lf 3211569) (lf 1286277) (lf 1286277)) (node (lf 3154468903) (lf 123155503644696) (lf 3154468903) (lf 3154468903)) (lf 8781650092566125297862) (lf 130857723322538)) (node (node (lf 118208171548823) (lf 3490133) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622809) (lf 126458199326806) (lf 16711622809) (lf 16711622809)) (lf 122060220711062) (lf 140203773452495)) (node (node (lf 2080595991) (lf 3473785) (lf 2080595991) (lf 2080595991)) (lf 111063963566275) (lf 9298167940976408625308) (lf 139104127525053)) (node (node (lf 26940786663433) (lf 11275395112) (lf 26940786663433) (lf 26940786663433)) (lf 8560262142083443769540) (lf 6913024035) (lf 3195149)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521225897) (lf 16107233392) (lf 128105521225897) (lf 128105521225897)) (lf 1679437) (lf 1612349146650951718)) (node (node (lf 1302663) (lf 3277119) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 475188) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8265082710607389065360) (lf 15906726093)) (node (node (lf 101715094462613) (lf 3440993) (lf 101715094462613) (lf 101715094462613)) (node (lf 138551150084252) (lf 131956831289446) (lf 138551150084252) (lf 138551150084252)) (lf 136903761928345) (lf 132507192107185)) (node (node (lf 53328528793625) (lf 1105925) (lf 53328528793625) (lf 53328528793625)) (lf 47833655337027) (lf 140202833862815) (lf 140754602934462))) (node (node (node (lf 319495) (lf 3244321) (lf 319495) (lf 319495)) (node (lf 15704883371) (lf 13422960712) (lf 15704883371) (lf 15704883371)) (lf 14027432133) (lf 136904835915977)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 1387141674337476628) (lf 15033172026) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1531274456545771540) (lf 62129856929839)) (node (node (lf 10604478619) (lf 3441003) (lf 10604478619) (lf 10604478619)) (lf 17248542909) (lf 68725987057741) (lf 811091)) (node (node (lf 2886000675) (lf 13422862408) (lf 2886000675) (lf 2886000675)) (lf 118211393151171) (lf 53332690051105) (lf 141304224686305))) (node (node (node (lf 368657) (lf 3326247) (lf 368657) (lf 368657)) (node (lf 11879686309) (lf 16644186232) (lf 11879686309) (lf 11879686309)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 83418980732527781374738436) (lf 3211601) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279119897) (lf 139651399532616) (lf 66524279119897) (lf 66524279119897)) (lf 12617996332616565440534) (lf 132507192090831)) (node (node (lf 10805813397) (lf 3539313) (lf 10805813397) (lf 10805813397)) (lf 1153024871049330848) (lf 139103053766861) (lf 1153058409375531192)) (node (node (lf 10846892702916925472774) (lf 16644087928) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12101424440460528091144) (lf 123709890961617) (lf 3350935))) (node (node (node (lf 1679517) (lf 3424565) (lf 1679517) (lf 1679517)) (node (lf 7449468967) (lf 136349643374616) (lf 7449468967) (lf 7449468967)) (lf 62127843434569) (lf 1941613)) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 138552827412566) (lf 34638576050203) (lf 34638576050203)) (lf 119311441764505) (lf 8855513644349823500462)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 46734412128323) (lf 53332690001951) (lf 1153060608667254972)) (node (node (lf 31338833158153) (lf 1105978) (lf 31338833158153) (lf 31338833158153)) (lf 8560262142083443769480) (lf 15906709701) (lf 3326221)))) (node (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 16912539772) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7315497035) (lf 130857454854342)) (node (node (lf 1695903) (lf 3359043) (lf 1695903) (lf 1695903)) (node (lf 11879702697) (lf 1785908) (lf 11879702697) (lf 11879702697)) (lf 5839167571) (lf 16980517101)) (node (node (lf 119307817394325) (lf 3162467) (lf 119307817394325) (lf 119307817394325)) (node (lf 1432179320012783646) (lf 131957099724906) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 9150593986187843141784) (lf 132507191877809)) (node (node (lf 10625756950164884619280) (lf 1187845) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 56630687899719) (lf 140202699612367) (lf 141304359002353))) (node (node (node (lf 1368199) (lf 3359011) (lf 1368199) (lf 1368199)) (node (lf 4094009387) (lf 14362484822) (lf 4094009387) (lf 4094009387)) (lf 15906480325) (lf 16175145161)) (node (node (lf 5570224147) (lf 3457353) (lf 5570224147) (lf 5570224147)) (node (lf 1564857) (lf 16643981370) (lf 1564857) (lf 1564857)) (lf 121510599237829) (lf 69826572574799)) (node (node (lf 6241361947) (lf 3244397) (lf 6241361947) (lf 6241361947)) (lf 12685090993) (lf 12839492374438441812044) (lf 25233924152)) (node (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (lf 7896134315035445444742) (lf 12986944728738600452128) (lf 17249018097))) (node (node (node (lf 630789) (lf 3457321) (lf 630789) (lf 630789)) (node (lf 15906218149) (lf 17046839422) (lf 15906218149) (lf 15906218149)) (lf 14966989007) (lf 61030076801067)) (node (node (lf 116558702747780) (lf 3195219) (lf 116558702747780) (lf 116558702747780)) (node (lf 1515689) (lf 126458065109076) (lf 1515689) (lf 1515689)) (lf 12617996332616565440534) (lf 132507192058031)) (node (node (lf 14832345237) (lf 3473779) (lf 14832345237) (lf 14832345237)) (lf 5570601027) (lf 123709890928797) (lf 208915598770268)) (node (node (lf 15503532199) (lf 17046741118) (lf 15503532199) (lf 15503532199)) (lf 119310502125765) (lf 9445746397716005191888) (lf 3514795))) (node (node (node (lf 385041) (lf 3178809) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 11274764328) (lf 16040468655) (lf 16040468655)) (lf 62128917192781) (lf 68726792478797)) (node (node (lf 18143619768329) (lf 3178845) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814563866) (lf 15705260138) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 136903762043081) (lf 1974385)) (node (node (lf 10805829783) (lf 3441021) (lf 10805829783) (lf 10805829783)) (lf 11953868503918561476612) (lf 69825364418591) (lf 69826438225983)) (node (node (lf 10920724715757726105608) (lf 14228185172) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1486230763086635074) (lf 15839592612) (lf 3260687))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 15033171975) (lf 128104447402149) (lf 128104447402149)) (lf 129207314784459) (lf 61029808365639)) (node (node (lf 385055) (lf 3359035) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (lf 101553901350691461298454544) (lf 13429734148749316948012)) (node (node (lf 10330320810210796666888) (lf 3162463) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860077) (lf 126458870415456) (lf 68723570860077) (lf 68723570860077)) (lf 123709622493337) (lf 13577312605488510795824)) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (lf 117111747322053) (lf 123710025195727) (lf 1720444884026638398))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 11274616849) (lf 58827831877675) (lf 58827831877675)) (lf 7315497029) (lf 16175145191)) (node (node (lf 270353) (lf 3227973) (lf 270353) (lf 270353)) (node (lf 16174686377) (lf 16643981364) (lf 16174686377) (lf 16174686377)) (lf 12470386349580669698066) (lf 16980484301)) (node (node (lf 7969822186296669536392) (lf 3408231) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325167) (lf 138554572243056) (lf 17114325167) (lf 17114325167)) (lf 999920078253801626) (lf 132506789224625)) (node (node (lf 10805813401) (lf 11274616837) (lf 10805813401) (lf 10805813401)) (lf 98531217821735768159698950) (lf 8265145767599913156766) (lf 17249067257))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009381) (lf 15435874321) (lf 4094009381) (lf 4094009381)) (lf 6376005711) (lf 136905372803273)) (node (node (lf 46730922074131) (lf 3260747) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564823) (lf 14631370824) (lf 1564823) (lf 1564823)) (lf 120960574849172) (lf 69826438324303)) (node (node (lf 6241361941) (lf 3342703) (lf 6241361941) (lf 6241361941)) (lf 17248526497) (lf 123709890978005) (lf 141303956185273)) (node (node (lf 11611218085) (lf 15435874309) (lf 11611218085) (lf 11611218085)) (lf 1646665) (lf 141302345490653) (lf 3187075))) (node (node (node (lf 1286289) (lf 3260715) (lf 1286289) (lf 1286289)) (node (lf 3288719399) (lf 116558433779736) (lf 3288719399) (lf 3288719399)) (lf 14966972615) (lf 13355938164155175485482)) (node (node (lf 10256524826167014998022) (lf 3391829) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16711622809) (lf 139652204838996) (lf 16711622809) (lf 16711622809)) (lf 122060287959190) (lf 131407411994799)) (node (node (lf 2214846487) (lf 3408249) (lf 2214846487) (lf 2214846487)) (lf 13356277955) (lf 8265136760400524181660) (lf 141304224653533)) (node (node (lf 31338833174565) (lf 10200743943) (lf 31338833174565) (lf 31338833174565)) (lf 119311039013061) (lf 9445746396616225063072) (lf 3227913)))) (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 15704342535) (lf 97318121808009) (lf 97318121808009)) (lf 129207314768067) (lf 1612349146651181094)) (node (node (lf 1302673) (lf 3522875) (lf 1302673) (lf 1302673)) (node (lf 62125695688745) (lf 136350717116456) (lf 62125695688745) (lf 62125695688745)) (lf 132505178579145) (lf 132507057873101)) (node (node (lf 10330428900450345582600) (lf 3342687) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11658617006051033448476) (lf 138553498501216) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 136904298930377) (lf 132507192107241)) (node (node (lf 8191210140627843104918) (lf 3506559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7822338331541218279556) (lf 140202833862871) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3522847) (lf 1105927) (lf 1105927)) (node (lf 10994736874783114616866) (lf 475153) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13758980293) (lf 136905372803303)) (node (node (lf 1319057) (lf 3162439) (lf 1319057) (lf 1319057)) (node (lf 33538661720085) (lf 14227767354) (lf 33538661720085) (lf 33538661720085)) (lf 46734814781461) (lf 62129856929895)) (node (node (lf 32437673631771) (lf 3539303) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819341497) (lf 139654889193596) (lf 12819341497) (lf 12819341497)) (lf 53332555767885) (lf 9445818464107209818288)) (node (node (lf 2617548835) (lf 475141) (lf 2617548835) (lf 2617548835)) (lf 118211393167559) (lf 9371950412022486253726) (lf 141304224751857))) (node (node (node (lf 7379382255801213173892) (lf 3211559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 16107044881) (lf 11611234469) (lf 11611234469)) (lf 7449731147) (lf 9150666052579047833768)) (node (node (lf 46731190542357) (lf 3359055) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 131954818023496) (lf 1515577) (lf 1515577)) (lf 47834326425623) (lf 110620845065368920025317422)) (node (node (lf 10537361557) (lf 3457393) (lf 10537361557) (lf 10537361557)) (lf 1153025970829459616) (lf 121510733455565) (lf 140754200363192)) (node (node (lf 56627600613411) (lf 16107044869) (lf 56627600613411) (lf 56627600613411)) (lf 44535120437257) (lf 141302345490641) (lf 3260675))) (node (node (node (lf 1417349) (lf 3309873) (lf 1417349) (lf 1417349)) (node (lf 4228243499) (lf 126454038577176) (lf 4228243499) (lf 4228243499)) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 14429659287) (lf 3539285) (lf 14429659287) (lf 14429659287)) (node (lf 136901614182553) (lf 128657222615126) (lf 136901614182553) (lf 136901614182553)) (lf 123709622509781) (lf 140203773452463)) (node (node (lf 4228112411) (lf 3506553) (lf 4228112411) (lf 4228112411)) (lf 1613893) (lf 1826911) (lf 140754468831452)) (node (node (lf 31338833174537) (lf 425991) (lf 31338833174537) (lf 31338833174537)) (lf 7969930299079227113608) (lf 7181459523) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1597573) (lf 1597573)) (node (lf 6789194545579406164104) (lf 16643981319) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5436448843) (lf 13208364209366475784230)) (node (node (lf 1433735) (lf 3309887) (lf 1433735) (lf 1433735)) (node (lf 11216124826914660876304) (lf 13422362676) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 8855378520966094717072) (lf 15906726061)) (node (node (lf 119307280507029) (lf 3473761) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (lf 9150593986187843240136) (lf 141303419363561)) (node (node (lf 53328528777241) (lf 1089543) (lf 53328528777241) (lf 53328528777241)) (lf 56629748359235) (lf 122610245099727) (lf 1153061708313116862))) (node (node (node (lf 581639) (lf 3277089) (lf 581639) (lf 581639)) (node (lf 15704899755) (lf 14227767313) (lf 15704899755) (lf 15704899755)) (lf 14832771277) (lf 136904835915945)) (node (node (lf 1812111379) (lf 3375433) (lf 1812111379) (lf 1812111379)) (node (lf 1387139475112755220) (lf 15435874362) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1531270608053633044) (lf 69826572574823)) (node (node (lf 1286173) (lf 3457387) (lf 1286173) (lf 1286173)) (lf 12819243169) (lf 68725987057693) (lf 24831082578)) (node (node (lf 6644097059) (lf 14227767301) (lf 6644097059) (lf 6644097059)) (lf 127007486173379) (lf 53332555735073) (lf 17249050865))) (node (node (node (lf 630801) (lf 3375401) (lf 630801) (lf 630801)) (node (lf 12685025453) (lf 16912449553) (lf 12685025453) (lf 12685025453)) (lf 100949364644900102929465414) (lf 59930565173291)) (node (node (lf 83418980840616371454885892) (lf 3293521) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279021593) (lf 117661971955796) (lf 66524279021593) (lf 66524279021593)) (lf 1540282755446358038) (lf 132507192090799)) (node (node (lf 12684894365) (lf 3359091) (lf 12684894365) (lf 12684894365)) (lf 1597507) (lf 139103053766813) (lf 1153058409375531192)) (node (node (lf 10847144907794593103878) (lf 16912449541) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1477220814650114056) (lf 141302345474265) (lf 3416479))) (node (node (node (lf 1679533) (lf 3473717) (lf 1679533) (lf 1679533)) (node (lf 7449600047) (lf 138548666662936) (lf 7449600047) (lf 7449600047)) (lf 62128917192783) (lf 68727060930667)) (node (node (lf 18143619768341) (lf 3473751) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371881812010) (lf 139652339056726) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123709622509769) (lf 9372026984762365821102)) (node (node (lf 6375858207) (lf 3375485) (lf 6375858207) (lf 6375858207)) (lf 46734412161093) (lf 69825498701903) (lf 139104060407996)) (node (node (lf 31339370061833) (lf 13422362631) (lf 31339370061833) (lf 31339370061833)) (lf 8560262142083443753096) (lf 15637979301) (lf 3162383)))) (node (node (node (node (lf 73733) (lf 3522841) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 17046683655) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5436448837) (lf 130857454854310)) (node (node (lf 1695919) (lf 3424579) (lf 1695919) (lf 1695919)) (node (lf 132503030849705) (lf 15033172020) (lf 132503030849705) (lf 132503030849705)) (lf 5704933443) (lf 16175177933)) (node (node (lf 119309428007061) (lf 3195235) (lf 119309428007061) (lf 119309428007061)) (node (lf 1432213954964602910) (lf 136355146301546) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 9150593986187708924056) (lf 141303419347177)) (node (node (lf 10805829789) (lf 1089553) (lf 10805829789) (lf 10805829789)) (lf 56630687883331) (lf 140202699612319) (lf 141304359002337))) (node (node (node (lf 1630343) (lf 3391779) (lf 1630343) (lf 1630343)) (node (lf 7315234859) (lf 1785873) (lf 7315234859) (lf 7315234859)) (lf 15906611405) (lf 16175145129)) (node (node (lf 5570256915) (lf 3490121) (lf 5570256915) (lf 5570256915)) (node (lf 1515687) (lf 16912449594) (lf 1515687) (lf 1515687)) (lf 121510330671253) (lf 69826572574767)) (node (node (lf 2214830101) (lf 3309933) (lf 2214830101) (lf 2214830101)) (lf 12685090977) (lf 12839366271999003951132) (lf 25233924152)) (node (node (lf 29139809902627) (lf 1785861) (lf 29139809902627) (lf 29139809902627)) (lf 8486430125394151096454) (lf 1585320401457250336) (lf 17249018081))) (node (node (node (lf 368669) (lf 3522857) (lf 368669) (lf 368669)) (node (lf 15906349229) (lf 92369177608216) (lf 15906349229) (lf 15906349229)) (lf 16040730831) (lf 13355938164705535475786)) (node (node (lf 1237015) (lf 3227987) (lf 1237015) (lf 1237015)) (node (lf 1515673) (lf 128657088397396) (lf 1515673) (lf 1515673)) (lf 122610110881991) (lf 140203907735759)) (node (node (lf 14832607389) (lf 3506547) (lf 14832607389) (lf 14832607389)) (lf 6644342851) (lf 139103322218701) (lf 208915598770236)) (node (node (lf 15503581351) (lf 139271) (lf 15503581351) (lf 15503581351)) (lf 128106595147973) (lf 8302034753247350751392) (lf 3547567))) (node (node (node (lf 647185) (lf 3211577) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 109962437656616) (lf 11745452199) (lf 11745452199)) (lf 62128917192777) (lf 68726792478765)) (node (node (lf 31338296188951) (lf 3195229) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548349) (lf 16107913328) (lf 1548349) (lf 1548349)) (lf 119311441666201) (lf 62129856946257)) (node (node (lf 12819112095) (lf 3473789) (lf 12819112095) (lf 12819112095)) (lf 117111478853827) (lf 12913153249393488019486) (lf 210015244632158)) (node (node (lf 10920724719606218145800) (lf 14362001415) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1486246156249423938) (lf 15570862244) (lf 3293455))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 128104984289447) (lf 15033491552) (lf 128104984289447) (lf 128104984289447)) (lf 120410416439491) (lf 61029808365607)) (node (node (lf 647199) (lf 3391803) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 126455112319016) (lf 16040583343) (lf 16040583343)) (lf 123709085573321) (lf 13429788191944845393964)) (node (node (lf 10330428900450345598996) (lf 3211615) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 128657893703776) (lf 68723570860061) (lf 68723570860061)) (lf 136903762026697) (lf 13577312605488510795824)) (node (node (lf 12819095703) (lf 3408255) (lf 12819095703) (lf 12819095703)) (lf 13758963909) (lf 140202833862875) (lf 141304358887647))) (node (node (node (lf 1220741) (lf 3391773) (lf 1220741) (lf 1220741)) (node (lf 32438747488291) (lf 11275477032) (lf 32438747488291) (lf 32438747488291)) (lf 7315628109) (lf 16712016103)) (node (node (lf 401425) (lf 3260741) (lf 401425) (lf 401425)) (node (lf 8855234388183685070992) (lf 16912449588) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1744981) (lf 16980484269)) (node (node (lf 7969822190145161576584) (lf 3424615) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325151) (lf 139654083887216) (lf 17114325151) (lf 17114325151)) (lf 120960977551514) (lf 9445818464107210014928)) (node (node (lf 15100813469) (lf 11275378728) (lf 15100813469) (lf 15100813469)) (lf 113812943986883) (lf 9371954918371161194654) (lf 141304358904033))) (node (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234853) (lf 15436226662) (lf 7315234853) (lf 7315234853)) (lf 7449747535) (lf 136905372803241)) (node (node (lf 29139004465171) (lf 3342667) (lf 29139004465171) (lf 29139004465171)) (node (lf 1368215) (lf 123158724870216) (lf 1368215) (lf 1368215)) (lf 990910679573102740) (lf 69826438324271)) (node (node (lf 6241624093) (lf 3375473) (lf 6241624093) (lf 6241624093)) (lf 17248428193) (lf 123709890977997) (lf 141303956054201)) (node (node (lf 94569275629700) (lf 15436128358) (lf 94569275629700) (lf 94569275629700)) (lf 44535120453701) (lf 123710025212065) (lf 3195139))) (node (node (node (lf 1417361) (lf 3309867) (lf 1417361) (lf 1417361)) (node (lf 4228259887) (lf 117657945423896) (lf 4228259887) (lf 4228259887)) (lf 16040714439) (lf 131407546245323)) (node (node (lf 10256777031044682629126) (lf 3424597) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416524441) (lf 14631485526) (lf 12416524441) (lf 12416524441)) (lf 118761685827734) (lf 140203773485263)) (node (node (lf 4228128799) (lf 3424633) (lf 4228128799) (lf 4228128799)) (lf 13624713411) (lf 9298167940976811278492) (lf 141304224653501)) (node (node (lf 22542605918217) (lf 10201653272) (lf 22542605918217) (lf 22542605918217)) (lf 128107132035269) (lf 7181492323) (lf 3293449)))) (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 128104984289445) (lf 15704580202) (lf 128104984289445) (lf 128104984289445)) (lf 981897982156300482) (lf 13208364209366475784230)) (node (node (lf 1433745) (lf 3277117) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 138549740404776) (lf 62125695672361) (lf 62125695672361)) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 88520954929301) (lf 3375457) (lf 88520954929301) (lf 88520954929301)) (node (lf 16980091053) (lf 139653010145376) (lf 16980091053) (lf 16980091053)) (lf 123709622395033) (lf 141303419363565)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 123710025162911) (lf 140754603065566))) (node (node (node (lf 73735) (lf 3178785) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 1187898) (lf 129204361732267) (lf 129204361732267)) (lf 14832738507) (lf 132506789404873)) (node (node (lf 1450129) (lf 3211591) (lf 1450129) (lf 1450129)) (node (lf 11363464596172608667668) (lf 14362001466) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 51132995510293) (lf 69826572574827)) (node (node (lf 1270031589472165906) (lf 3359083) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12819341489) (lf 68725987057749) (lf 9445818464106941382832)) (node (node (lf 2885984291) (lf 1089594) (lf 2885984291) (lf 2885984291)) (lf 127007486189767) (lf 1843297) (lf 141304224751841))) (node (node (node (lf 7379454313395251101828) (lf 3227943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992683) (lf 16107315312) (lf 12684992683) (lf 12684992683)) (lf 6375989319) (lf 1925227)) (node (node (lf 46732801155093) (lf 3457359) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638497305) (lf 136352864600136) (lf 31339638497305) (lf 31339638497305)) (lf 52232641372183) (lf 132507192090855)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (lf 1153025970829394080) (lf 139103053766869) (lf 140754200232120)) (node (node (lf 56628003282983) (lf 16107217008) (lf 56628003282983) (lf 56628003282983)) (lf 1477224663142154308) (lf 123710025113761) (lf 3285391))) (node (node (node (lf 1679493) (lf 3375413) (lf 1679493) (lf 1679493)) (node (lf 7449468971) (lf 128653061865496) (lf 7449468971) (lf 7449468971)) (lf 62127843434573) (lf 129758144315562)) (node (node (lf 14429708439) (lf 3359063) (lf 14429708439) (lf 14429708439)) (node (lf 34638710399019) (lf 131955757547606) (lf 34638710399019) (lf 34638710399019)) (lf 119311441764553) (lf 9372026984762366017742)) (node (node (lf 6375596059) (lf 3539321) (lf 6375596059) (lf 6375596059)) (lf 42336097181763) (lf 53332690001999) (lf 140754468831420)) (node (node (lf 31339370061861) (lf 1105972) (lf 31339370061861) (lf 31339370061861)) (lf 8560226109437932765320) (lf 7181459491) (lf 3260685)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 16644104312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5167996997) (lf 131407277777095)) (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 97318524526761) (lf 14227767348) (lf 97318524526761) (lf 97318524526761)) (lf 8855446076609906966672) (lf 139104127639757)) (node (node (lf 119307817394327) (lf 3490145) (lf 119307817394327) (lf 119307817394327)) (node (lf 69823216705583) (lf 138553901154406) (lf 69823216705583) (lf 69823216705583)) (lf 8265118743802991411352) (lf 132507192074449)) (node (node (lf 10625473221738958618640) (lf 1106053) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 47834058006599) (lf 140202699612375) (lf 140203706269886))) (node (node (node (lf 1122439) (lf 3293473) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 14228267092) (lf 1417261) (lf 1417261)) (lf 15906513101) (lf 128108608430249)) (node (node (lf 5570207763) (lf 3408201) (lf 5570207763) (lf 5570207763)) (node (lf 1387141674136010772) (lf 15704342586) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 12544200348022960848916) (lf 62129856897103)) (node (node (lf 2214830107) (lf 3178861) (lf 2214830107) (lf 2214830107)) (lf 17248542897) (lf 68725718556749) (lf 2039929)) (node (node (lf 6644129827) (lf 14228168788) (lf 6644129827) (lf 6644129827)) (lf 127008023044291) (lf 1585320401457348688) (lf 17249050849))) (node (node (node (lf 237573) (lf 3408169) (lf 237573) (lf 237573)) (node (lf 15906250925) (lf 16912621692) (lf 15906250925) (lf 15906250925)) (lf 14027448523) (lf 59930564976683)) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405189058262892568) (lf 14631469140) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 1540278906820018198) (lf 140203907735783)) (node (node (lf 14832378013) (lf 3391859) (lf 14832378013) (lf 14832378013)) (lf 4765294659) (lf 123709890928845) (lf 2072701)) (node (node (lf 11745435815) (lf 16912523388) (lf 11745435815) (lf 11745435815)) (lf 1477224663142154248) (lf 123709890961569) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 3506485) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702695) (lf 139648178307096) (lf 11879702695) (lf 11879702695)) (lf 53331750395977) (lf 62129722712141)) (node (node (lf 13745439023113) (lf 3490135) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371881811994) (lf 15034171488) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 136904298930391) (lf 9372026984762097385646)) (node (node (lf 86441664369572614550798358) (lf 3391869) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11953832472922519257092) (lf 69825498701855) (lf 1153060608667254972)) (node (node (lf 89462576903014139050622984) (lf 13422878792) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1663051) (lf 15906414757) (lf 3211535)))) (node (node (node (node (lf 172037) (lf 3162395) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 17046757502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6241787981) (lf 127558852591782)) (node (node (lf 927837191354318982) (lf 3490115) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16174686383) (lf 15435874356) (lf 16174686383) (lf 16174686383)) (lf 5704933395) (lf 16175177901)) (node (node (lf 6789122479188201341064) (lf 3228003) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564847) (lf 138554169589866) (lf 1564847) (lf 1564847)) (lf 122610379350219) (lf 132507057856689)) (node (node (lf 10805829785) (lf 1187973) (lf 10805829785) (lf 10805829785)) (lf 56630687948871) (lf 140202699579599) (lf 17249067261))) (node (node (node (lf 1122313) (lf 3424547) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 1786001) (lf 3288703013) (lf 3288703013)) (lf 1695823) (lf 16712016073)) (node (node (lf 10109185061857406386195) (lf 3539273) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 1515671) (lf 17046683706) (lf 1515671) (lf 1515671)) (lf 120960776315076) (lf 69826438324327)) (node (node (lf 4093911069) (lf 3342701) (lf 4093911069) (lf 4093911069)) (lf 17248526521) (lf 12839492374438441811996) (lf 25233924152)) (node (node (lf 29140078370853) (lf 1785989) (lf 29140078370853) (lf 29140078370853)) (lf 8486466154191170060422) (lf 1585320401323032608) (lf 17248952545))) (node (node (node (lf 630813) (lf 3162411) (lf 630813) (lf 630813)) (node (lf 8707709976289488486564) (lf 10200973336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13893198023) (lf 13355938164705535475754)) (node (node (lf 47830433718291) (lf 3277139) (lf 47830433718291) (lf 47830433718291)) (node (lf 2039993) (lf 131955623329876) (lf 2039993) (lf 2039993)) (lf 122610110881943) (lf 140203907735727)) (node (node (lf 8117414157133615939732) (lf 3539315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 5570617411) (lf 139103322218653) (lf 208915598639164)) (node (node (lf 1035923583082487942) (lf 1187847) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 119311039013063) (lf 9445746397716005191840) (lf 3383707))) (node (node (node (lf 253959) (lf 3227961) (lf 253959) (lf 253959)) (node (lf 12819226795) (lf 116559507521576) (lf 12819226795) (lf 12819226795)) (lf 101553310987325458780586000) (lf 68727060930637)) (node (node (lf 31337759301641) (lf 3277149) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064504365) (lf 16644784248) (lf 33539064504365) (lf 33539064504365)) (lf 136903762043033) (lf 62129856946225)) (node (node (lf 14966595743) (lf 3506557) (lf 14966595743) (lf 14966595743)) (lf 13490495683) (lf 12913288357932668928030) (lf 210015244632126)) (node (node (lf 10920724719606218129416) (lf 14362402902) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1486246156383641666) (lf 15839297700) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2301168 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b243be485992d22162000c001176230e44e84c7f871217e261ccc3905a626a2623c69d0e6131163508c469873007c00e8c44976300040958bb113520b7c4d68bcd18720bc43a68c6118df0b3c63f4c398042007c3d889d506060adc61c8b3b967621ca5d8c00118de0b345d889d90f4a31f263fc641134931662978c59185531de59d88e6976300045d88c6f059a31dc63ec9a9059e269463dc6410e992e965d2874c98f3189c4e24ba58046007460f864b174a271263bcc6f059a1ef43d887bb138227544e685710f02260c3ef890f0b7a16e423e852f136226d463ac50718e718fc3a84c71985626d2637c01d003e04344d488150faa21c401082b498db076c30e4c6b8ae21e02634c6eb0f1d319e1d8861a98cb1df4631cbdb121d3186010801f003a043415c8c5f989e2052141c283013d317647385bf18b71f5c4894c5991d61d7c3ed897e96c32d844c14c57871e182a62ac57518a716f4628c4470ef93086010801d0c963082627c97910e131361fe877c989711f44e64c498b061392623c6a300ed311639e810d188725b440dc919103531062c68792987f1afc30a4c3d8fae259a40fc971103d30ee2b684e498071f5c4b3873a90431e04229877e840f0bf43b8400392e62082000c16b01ba03f40018bb1031e00044e08207062a0c8c4ec8571180530b60118021003a30ac3a789b50a0e07ec4d889a507aa0e6c60f89c49807008400f89a9056a2ede618886e840f04ac010801f003a300c4e882df059626a45e689ad176e275418182b510e221cc3ea87d710ae25ec61c83510e9a0a2c1038c2c98731eec3ae875f139a14ac33a89bd139210342934bb79336264c3d8834d06a21d341878277040e0a9c31681de80af1f5443882b51351000602b8999000216bc0cc8bb7105d30de39e8bdd0f0130d626884510ef930ce35d877c98631f7c4c18780985f0a941a84c2d83ee2692615c023003e30a624d84b490b71f6442d4c278e6a21bc4c28954984b1654205852898471a9c03b4c2183f6269260fc635183b0ba43a64c1b8a5e12e260cc56d0ef9305e36b8790982b15843b64c1392ca30464bc8976981f13dc606c7bd0e95302e2788750981313c43a747c98f9207ea5e7cbcf10b5301e2cc84ea80b71aac30e400381fa05ac06e805b00062ec25d6cb9f0561000e26489a50392063c0798c0313a20b8c16589a9062a26b4001899b00360bf418189d50f621d3c3a6876f0ee20d4c325843d054201dc2af85630a2d000e02b8021003e000c0008991057221bc3ef888505ea09ac5d681d2980b151429148798fba21e2601cbf713512ff65fe88e498031f7c4c1877e97ff1a6c3984bfd8faa2fee4b2873c97f30c3c03b4bf78042007c5fac73f12ca25e45f9c87105692fc63ed88ea97df0ad45f6c8eb17d7246443b4be992f223925f3cbdb11692f963d9869b0edd2f8e35a8be18e822f7e3bf8bdd92c62f6e4c2898297b3182c5c9896297af259c4b4894a97ab165c2754bd38732182a5e8c8bb179f253c4b543fd87fa260a5e6c99300360062427c961109d2ee63d888cd85be1d3202dc0fd02d60374010801d00b6274446681ff10ae1f544388baf979226a2466c1c900ae2664000899104ca23345d54b9985ea2cc63ef8884919b10fc462c99b13260b7c1658321063e027a02dc0fd0042007402d81ff0f932ee442d405b84ca2ec407e816b00ae26640008991175605ac5d7805b07fb1f7c4b1873e80b709940b5805b00b2015c4cc800500022334491812f103e208441287c50f921f3c4178869101a2134462819905262e6435b83fd16612ebe1328bae97971e7c3b64bb182d6015c000899117612f26010801f05692f1e16f874e978b0a2c0c782fd0606275416f87b106a52f0e1d88ba0978318ec5dfc38907e92eae0458bab0fed2ef6313874a977725b41ea88bd8fb622f25dcc7d912d61d025dbc7c5103e04ba5dac6910edd2ece1cf84d108a6182a5d8c0e7175620325d7c057000600044c881d5175b21345d5c7c9104204ba5d4c8f312d226225d3c7f9116325844584ba593622e8e1cd83d4974313bc27342af855e2e7e39f8b7196e221c25cec62d17371ee43a54b99800600044c880e703aa0e7c2f386c10c1521964a08864972f0c0c1584b9590de2e4e4c2892297231e8c288874e96f710bc5bd4b8f89e213921acc359082e0fec1bb88c112e222825c6c5fd0bf610ec34f8076971717f42fd843b07192e0e2338b8297131bb4233809e970f1b3c3384b8592ea24be4c2892e97070a1c04f4b818f421e3a5bfc6ad16092df6352876c96f710c43b64b798f3e1e4a5bbc36d09612dd62588b73871e0db41b54b7192f225925b7c73b16152db653580cf15392dae4a7892896832d040094b69837617fa5b3c4d509662d965b088ee96c71f2406487c700252d863ef88e296bf17fc2fc8641038d2d762a9807696b71fdc5acc06316af1f243f54b558d5a18323e1c7c300252d4e206866e96a303445a7c01300c61f0c4b887e8969b1e643c74b4b8f321e425a4c8ef168f1f7c34cc9630e711a5e34c869700ed2d16205859b0a412d0e1d884e2874f0e9c203836a9683022c3e389730fed2cfe3fb808a967b1d6c59dc7d712f52ce64aa898512c52cde1b38668966b03b42734b3383b6187a598c39f0ade11d422a4b2f804e0534099808d00ed) (ReplayFast.packedGroup 6 0x1f3c47f85429a3f15b42904d1d83ce042268dc7b30ed9346633987749a2f127424f8b4e8f8f25cc3e34b5b96b6022a02bc057079d3456332865f08360fea689c0af015a339a688c54f147d343e06582b29853033c6144b47968e248a686c549147d342e2cb8a3e9a1315b42914d078fd2018a682c2cd0e7d340e674875e9a032cf44b34cff89f6144c51d8a2319fb126c67dc0cf096533e6169873c8f8b296c2c38a3e8f871f143e14cf7862a0bf41a74cf58b0628fa679c39b09a133c659e88e699df0bf41a94ced8e72033c675c96d17e212ca674cc0312f5339e191835099cb033c1594ce38cea33863ad8ca9995225da460c971118130563da8ce117f21a8460a4ce18ee21dbc2b18c44988f123c6234cdf85b633760ed821c97f30c445fc4cdb886e10cc2fc4cd799ae2df62ae8b7c99af308c66b4cd9834e157c2ef4cd78eda1dbc2af8bf899ab2dec2074c9d87723272669c439071933461db861b09d61b6c36c80ef013d333e6678ac709ee2b0a667c4fb0a1a2ba2666c6db0e5d332605680b11476290c27b85e2998b331435286a71991332e66286a30d4233265ae8077198f0c443b84cc58eda1dbc1878b5c99870b3c660c041021932fe57a84f115c932f629485210aaa04ca65dc4e507be13aa0bdc17b030e0d3a5aec55516b932e61d9836a996f0c8c3c94cb585ce06a40934cb38a1e178a658c3af0c35215e42b8870995f13cc2734cab936a32ac6154cad896a32ae4728ca98faa329e4b28738994b1e04651c989194330f439c48bb929e22ea64fcbdf0e711f6645d87d912d61ce264ec6d90c35326e33985f899331aac6264c978392188a2e8c5d1024d32561c484c69747008c00e8ba299272fa44b24c7184b201da61cc6b5183530c6172874e97e727445f98c391861312e5f484b8986300044d08c711862008c00e850b0a26144427f89b5136227044dc8c4b185531f63ef88ef09a131c6166874c98732fcc4e889a90046008400f801d18e21ef43d887bb138227544e689ad06060adc43887d5116e30e2638c2cd000226843de87b10f4a1eec4e089d513b2273463889b90ae231f43a84c71859a31c2648c75b191f2f6c4ba4c718002268462ec4ff0ea12fce4e88bf30002268462e89b905ca008c00e874d0e9e144c2888c7113622704625c8e50faa22dc62583d898e3142c6384c5d8002268427f8c8f0e9d2fce4e88bf318ba323c4d4800113421ec43d287bb13aa27644e6857118fa008c010801d0ea218fc4d8847d07b222dc4d687d510e22e5a42bc97910ad2fce4e889a90002268406e89b909fe323c5f94c398c7e30e25f9c023003a139c3a8838f0c7e26c41ea88b70faa2fca625c6391895323e00082e5134132365d484d0991725a44794b6596ca1342644c98511dd321e5b0877c98fb142c28989b5136230ac297847d11ce316c2db4c6f831e049a62cc6910ee93146045831b0ff625044494c3b8392184a616c5e718370e6c3054001800227444d482d317ed2fce010801f17e52f1634485fa920b1114628488592e2241242ac29b06911ffe011801f18351f4e04587d30ffd03f63fd87cf121215f2000c85500020b3407e888518f92ebe18182f6910b008400f888513521ef43d887a50f7627044ea89d9139a26b42b8830318b20adc4da88710a0e1f544d88911174b11f42de4885859a30ec3a840579246261445a4001803a007c06e885500022ebc02b810d13520b7c4d68021003e007415a886f10e221dc3ef87d50fb6221442b88b711d630b45d281c9134a0b2c0ff8315178a0bda02bc021003e015c40a4baf975e31763de89c0975f1ec43d287bb13aa27644e68571135a26a40108303172e21bc43987df0fae22144c1897b05f21df43ae82210d561abc339866b139121564dc80dd10aa03f45d782cd18f930ee63789a898630b343a74baf975e13dc27884fb138226d44d88023003e1ec43dd89d5139a14bc23e8c5d09712ebe011801f0f7a1ec43dd89c113aa27345d789b50a5e12e447287d5122230ec2dc4baf859a008c00e8b8f09ce15b43a8838f175e26c423e83d50b7a316c45c4baf8c96269416789a890ab26e442a8c3109ee13c44e089b5190e23ac3ed8877175d321e4cd8023003e006c25c852b0a5e27543b8876d06220c3c3528076990b21cc17b87d7111130c642a8bc6932716d41ec48c586ca0ef242ac9b901ba008c00f801d10aa13dc27884fb138226d44d887b10f76275464289cc90ab30c418a89b901ba008c010801f003a1ef43d889c113aa21544da852f0972239447387d50fae205442b897b021a1d7c0c782fd05be1d441a48641051607fc4d248558f7627343d289d90f7a27044cd8993004600745c784e70ada0e3c2328855136211f41e888b90fae244c2db852b097e26f41b28599077a027c0ee88c490ab2e3c27384650ada0ec442a89c4986326e406e8023003e00743de87b10f4a1eec4e089d513b2273461884f109f626d44d88c858a5e11f425c88e50faa22dc48883d10b6e0e3c2b684ea9863008c00f801d190626c423e8c31136a14bc25c88e50faa22dc48883d10b6e0e3c2b684e8986311f4011801d171e139c2b6838f07a230c445a4c838c7e320616f8750987326c423e83d890bb1a7403b47dd8fba2172610c6890e55215635a877d13061f7c42a82df118a1d440e48c209763)) (q (ReplayFast.packedGroup 6 0x13ac0768a231c16292c37985e70d5a0b145178cbd0f2e28ac1fb8a5b05a6033c3328be305de0aca705c08d133e278c70548e58ad2239407684eb1c1f0edc706c99f13c60062704c08d00ca04ca472ca3f1b3e152447287370ad202bc056851d076213ac7048769058a0afc1a44e098ad228fc47287371b3e152428e83b109d61bec046899f13c63824705ccbd081a0062704c08f01220b1c16286230f261bd26cfcd9f14ad381e370878e9b3f14ac6cccd9f0e71239629588e51456295c6b28d989c0b1aac3354e038082289a700c2e7069137b64bc8dec91cb15a42728e0114b614ac2b48a3f0a9e28dc39c896b129e24a44b2897911ca267c4f180ed09c6288c1c78e03148e0edc00c4e038d6a182c3998d579aae12ca700c5691b8137fe30586ad149537f63cd86d70f1d37ee268860b16d623d26fcc0b10156278c04883f307ea0df41e14df7816202bc35586bf0e5a1a2c5254d6d816202bc04780911afa35b439847d5815e02b418a87d499eb02c405786ab0e5a33d43458a470d7e292a6facd710ef937ce0908a229be3189c30e4def8c7e2efa6f6c9770eb52efe05880ab177d371605880af1b8937ae4c58de98e12379e4a7894c9bcb0db41c48a331bc70e6c23e83ce9bc31e643b7874f065a1e4a6efc08f01221d943488bbd0de537760948a2299271ce464984b09b6336c42684ddb8d3602c405787ad1bb318e43984beb91d62fac1594d679b96359c5154dd78d6a0e6c6eacc8d0ef9374e31d87309ba318ac2fc47f98ff2022a69bc6ab0dae342c69b4dcf8736135a5eccbd90e71373631285f89b970b4c5154dc981ba047a6e3c63d144d371634d872c9b87244c2df4d3585aa34d45134dc18f3e32da6dfc919122d36f633a875a9b770fb45194db98da21e5a5c2cb850cbd1d8e60987629b5b0e3c06e84d88ad336b42b48db79b3a294a6dac6730bf536763d280af015a0c8c3eac2df06a115a629585690e7225943ea89771b3a295a6d9c3030ebd36c6644890e9a171b5c3688a470bce292a2b4cd0b0ad20244046854f0ab216926d7c545147d36b66858569012202342d585450b5936ae35a877c9b4302c40578da09b532e4c4ba4da78e0236964c18d93930a251a685cd9314a6342c39c4da3991e1d7a6d0c7310e5e19cc355875b1b0f323c3be4d0b9a16361c52b852b1b3f25943ea89771b3b1d7c6ca8a2a9b37340439d47df8fbe0b345158d99945e33be1818d028fbf02bc0568cef12ea1f7c4c18781062a0d42677c0af015a33bc3af4d978d6a36126c9cd0b14b6361c2b6852b05be295c5158d9313061f7c4ba875f1b2b0c0c5174d93815e02b403380650f020c546c8c3130691363e2dc875f1b1b30444884d8b815a02ac0768d8985ca049a6c3c569012202342a785590b512ffe35685e70c1523be0768cae8faf0db4261456980d2019447785690b1a165c2b245698ad215b452d87d7149e2ffc6c3868b016202bc3da872d0d561df44c187df12c61ce431c8a529b0f1a2c05880af1afa1aac39887ad14a63616651877c97ff292c52d8bff0efa1aac35f8a470c4a35f605880af0e5e1d943954cf5816202bc3d6862d0e5d2ffe05880af13061f7c4b1873914a61eb431c8bfe8faf01a40328cf50aca147c4778a4314b615a42b6852b1b0e28cc3eb8a531b0a292c62bcca31a811f5e52d856d09f635f452387d71b0a292a3ebc6b50bce1df44c487d7124e18fc05880ab18ae0fca6c3cd73121e1f7c4c18d851a82292a6c2c08f00ce1a446c1c2310cdd2e9e5d3808a9b0335cc6bfcc5b0e7135f605880ab1af70ec431984fb07e535e627d87509aef06ec6bac0cf056935ce23e85b699eb33d44774d71931235be4b489269adb1a2c37c4d6b81da35a616e81269acf033c675cceb0e7d359605680ab059a0b4c5118b6781da049a2b4c8ef00d201942b585830ad123be048808d11de2d9c2d548ef80d20194477856b0b0e15a26b1c13d0b7123be046809116ce169428f8a37147615b46b18a530ada14ac4f1899f003223bc39e8b75859a344a477c49b12c625943ef87d511de23945ba84d09ac728dc52182df0f321d3451d849b147614ac313863f0c72291c5198a4f1ac30e6c23e84d111de1f7c48785b69abf019c4cf81c69a271e7c6894d5d86461e426aac8f112f2255a5b3c5c116cd35460938a2296cf28dc51d8d5114a62d9c2958d5514461ce46adc9650faa23946accd3b1aaf033c5154ce7815e02b41668ce69aab02b4055812702420b34060873d192634ea62dcc5b12cd3546048808d00d201945e385c50b561e642b54d0585fa1d7a3edc7db11d634ea5b2cb651a752d9e06e8a371476126c2b6852b015a02ac5158b6714a613546a888ef0182033c3ef8a2312c634125b3ca370a5615b451580dd1476126c6aa8a23019e2d9a6aac0ad015601944cf82e501b604a2682cd050251354e16a873e9aa3126c5b34d4f9912258a6a6c3f31465352e3ef88ef09a9352629585e09a8f161c2f04d45893612c26a1c0af01560b8c66e4d418d5e1df269fc2b91a7b0bf43ba4d3b893612ca69cc7a514b534de60d8a468fd3018c1fd88c10fd134d605780ab059a3372699c49b16731cd459c873e9a6315243b84d2f882214a2696c6bf0c1534ae2b8877c9a5311f43804d2788fa1c2a692c6bf0c19348e25087c29a43107c3e7c0630fde) (ReplayFast.packedGroup 6 0x152452188eb148e132405880ab13c60244295891714660e6c4c18a5b1b4215c46d8498391ce249c3a38569169a377c6f048e79b3a23ac5238927149e296c35a8a3f0e8e1524521879b0ae214ac2a78a370efa28ac4c4898312d22614473890f19fe36845194b3d81ea34ea493cddb0e8f1d1c5278a3f1aae1514521879b0ad214ac6488507146618e452b892714b61eec65e492794ae02c405787a117021cc43398b3d124e34da648c747149e18e46488a5b0f421d2a648c747149e14ac51f879b11d6355c2a28a430c72291c52b80b1015e32443dd8730992319cc3448a4b0d7e3244695474791d6291c2b487470d6a34e470b47478f3623ac6ab8a3f0a8a290c5238dfd146611f43a38923130a251c45a87011bca38923a3c8eb148e1e6c6fe8a33073614ac52b8d57147e151452187471bde25e44bb875b199238a433986411c43357c2ff4def91e237ba6fece0b1aad37be05680ab0c161ccc6f78a3308fa37f426b8a2301ba36226ddc0b101560e3c1cd8dba999337bc6f28a33117225a44898d730ae238823a3ca57147e355c2a28a430f3623ac5238569015e02b429584bb0a16141c5118a3308fa0e6c71387330e8e385c305892512f225dc3af8e2905fa1d241a94747815e02ac3a387431c5225ec4b488b9124e0f5c308804103923322713c8eb148e355c2838a330f360e6c51f8545148611f42858a230976295c2958dfd12f225dc7134e2999361d6a713c75b1c4b19cc2ff85f91c4719046af4dfd916e23c448883d709ae03ec2df4d5794ae1e6c4758a470ad202c4056806500d214ac51b856b0f7a178c2868a331bfa293c6ab8e219b3a296a3edc0cf0fb625fa6abce170936355a70bc6ab0d6a1e3c52d4dfd948e126c1cd80b1015e18e4398872f0d121aac52585e71843255c4bc89250c15255e4ab8734922f18fc1fa83f306fe0f0a475c8eb0c4e37f45218a3f0f36023c033852b122e295c2a78691146e17e424d836d0962238c4c2898310e21aac3708d2b14b5245e47586271842293c6fe8a43147e1e6c2b4808f00ce0194034852b0eae15ac7058a33122e296c3708e110c35308605880af0d9e308248bc5711ae6244448b8979123225dc4c6875b0efa19cc35588709c17141c6f74dfd8ad202c40568dfd146614343de85e29bfb1e6c2b488eb147e37f452d854914ae151451b849b0c4e1324047806713c6024429583c51c161aac3de8d57816202bc05685e30a22288c6ab88e311ce26144b4898312f6385a70fc75b18ee12c2707c96911cd382e30d83bb081a381e11886709bfb1e8c7034da1949e296c2b88d7291d7189c4754d4d899e0f5a475c8eb0e961eec52588eb1a9a1e6c51f852b1b4228dc2a287a51486295c527867514b615c46488d409b43292c4758d4d00d2019425387bd0ad535363cd8a3f016202ac29585490a9e290c51b874b09361e643d68a5b149e1abc2b8877d1312260c4b4898511e6243c2688d73071e3532664c21d144d23ae31388eb0f7623ac3d28da091d723ac03380690e9a3324354806700ca267c0348dfd0ad614342fc85fb071a0d940e382030c3d3686034806711d61aa4047806501221bd430d8da10ad637f625d85f89b431e6c26489e3012214341dd83650bf1332652b879b147e02c4057852b12521cbc36b8a5b1992290c2a28511146e288c24d875b12f625a44738d5699931e6c52b852b197b15c46d048eb9bb61e6c51f854f146e189c24d85491486292c0478091149e23ac3cc8a5b0dea15c4357861b0efa0e3c64648eb8a5615a43cd8a3f0a92153c51b86270e9a0b34264808f012228ac1758a230a2e033c67f88eb123221dc65e85fd07b6187c30d86f505821e4a65ec1bb05691e6e4cf808d0ad228fc51d8cc90f36294c6fe84eb1c1a32f41b382bf015e02b40338b5f0ed61d941a94dfd947e15a4708481792d2205a6fbcdfd1315372e3d2874e99931e6c52985691b9616bc3de8cc89b9728ec3cd8a530ad20194034856b09e2138c27882df0ea2362c3138def00ca267c4f18091118a03642614d9f92f635f64b488b88f371e6c6cf4d6d89de2d0a6b3c96512ce25e44b4897713121d6c3af867305fa1cb4355877f062a0d3a494c0b1015e19cc312873091cb04fc2dc4871846219aa3cdca3b0ad224a427584e51c1e1e6c51f8871149e15a44f180911ace35b41f088e50779359e43887b5149d24a651d879b10e2293c0768a231afa0e3c70787b5148e28fc2a78a3714b614ac6fb8dcb0e7a25ac4a789290c161ccc6b34dfd96d6182a6beca3b01da28fc2a7854910e2293c39b856909c614746be862f058e187a6beca3f14761e6c2a7854901da1cdc2b484e30a3a21c4527808f012237f437c863b1af937f651f85691c151e6e4388a4f0ad2387c3cd8dfd0f261e3c52386ab1a16388270fce1f10e2293c2b487a70f261e3c35586d71a16291c710c73912d6253c494860b071e0b142754e1f94ae21c4527856900ca01a4295856b0e7225944b58979129e25dc4948e1f0d561b5c6858a470c160e3c3ad84e30ce612ec2ff85f90c7a357a70fc56910e2293c70ec7a90f1d386e3708e1986461e5a438ca3f10e2153c6cf4e178ebe385667b877e9c271ab43054871947e15a44388e119c1a23961b48e090a5121c62b48a3f146e367c4728a470e7225944bc893110e21bec047808d0122))) (q (q (ReplayFast.packedGroup 6 0x27e4cf809e912f267444b4037804a00da016c9950059013e012804e80970094025404d804a0132022c0a30089010e0518042808f028c0234045805e0112021c02f0085011e0178046813f265c04f4017802e027a00cca130031255e4ff801892ab27ec00c494f943600624a0ca07003124e650b80189243287c00c491f941e006248ec9f70031246e4f780189233279c00c490b94160062480c9eb003123f64f9801891ef280c00c489793c2006204ac0950031024e0498018807b00f400c403b8076006201bc037003100b60168018812f025c00c403980720062031c89700c5004e44b80129073225c41c4853912e214a045c90b01152386485890091ab242c46a4837921620da3f3c90b0fcd1fbe4a087ee8fa325043e847cd92821f32453c941114d22764b0889c9077258441d47cb92c21f2a43fc96110fd211e4b08846901f2584407480792c2201a3f2c9610fc917c64b985f0908325cc42048df92e624e246ec97311f9230e4b988c290c325cc430484592e62112402c9731009227e4b8889e907f25c441f489192e2224242fc97110bd212e4b8884a901725c440548cf92d2233a1b1c96906c520064b48800919725e44ab482792f2209a0a4c979029102fe4bc80be910f25e44434899930a232a414c98510511ff64c287fc82ef22640bb47fb91321fea446c8991119207644c881c9057246441548db923223da22ac94f08a910a64a784288373253c0dc473592be1cd246cc95d0e69233e4ac87349197255439a48c992b61cd22f8c91d0be1227e48d85f0913b247c2f8489b924217c2252c8df0949210646d84a4907f2364252483d91c2129241dc8dd0949115646784548853232c214482d919210a21b1c89d06c520ae44f83629053226c1b141b9908206e2413c83d0371200641f81b88ffb20ec0dc4177905a05da0a4c82702911fee41581488fe720a40a440bf900202fa045c7fd01151fbe3fd808a80c71fcc03147ed8fda018a3e8c7ef00c5004e3e880128f9b1f3400947cb8f96004a668c01719a1332e3da8cca9d5f1ab46164c3f8bce30fa756c641183939661768e5899b31edc66c4b89807a2e22149c0a705250a560538294833702940cd4197814a065a0ccc0a50331034e00f80d281ab007c06a4291814e0a420e1c0210385070601081c081cf00c407340e5806203920e9c03303a5075601981d4874300d41d043a5806a0e921d1c03507450dde011837686b3008c1ac437b80460dea1bcc02306f111fe054847e808b00740224043803a010a241c0a9090512060548480890b02a42424047803a011a6bcc63f1af136860588da09b1713fc6c548c5807a2312669c02b19a5350e31a8d42878700f41e143bb807a0eea1dfc03d077d0f0601e83c0877b00f41de404f806e013a24cc0b10931124e0588492892f02c424b44958162125206cc02701b1036e01380da854f02bc153404b806e012a026c037009906ae05681aa970700f45c140f1807203c21c6c02b0719077e01d81de838f00a40e34e5f804e397a4c1c42d13053aae32087509d5301240934ea78772188a752c5e10bb606a428c4ea3881619a2750c46908b61cba74fc72908ba1cc274ecca318d53a6e20586e30cd111ae205846a926b253c49a497792ee1cf274cc56d0bb93a5e02481289d2b071410f4e9387fa34aa748c9631d1f2f6c6a0487392d221ca73ec1c50bf524c64bc89308fef052c1a647eb9cfe1b1404587f712e61fac73e867d0cf6018a746c37f06d53a2e3498669085a17e24bbc97712c93a2624785e08d1f030c083468d8d1a1a3c03b47f58fea022a743c39b1c893a161e584d89d0710e42ff4e8187ae0f641ab837a9cff14d4185875e9cfb1d743ad830b061214cc0314e7b8aee1e0273cc0cb06160aca73bc145056503f607e808a8fe3018c48587f09ceb32844a54e738ce617fa738c6750eb9369e23e8da71a5525364a6894f122939be0bf83509cdb304447848b992d222e41eb4e6b871e138a71fce3f0e0139a66a08c8f1b791f1e3e380129153242c4544e678a561482732c29116af018c5ab886a914b25844524e63830214a2451c973114523ce4b488f309a939861c784d89cbf053406d4e5d8d56396e1c7861a9b4b34ac6d287029cb30124289812692ef25e44bb875c9caf1b843cb4e558d561e5a729c4310d51394635f877c9c9f072410e4e4d8b2e1e5a722ce450c15392e323874c9c930bf43ae4d938e02248e6c989229c8f10241b54e458e66135a721c7bf09221cba4b3c96712d226243be4e418e0638fe3ae8e3d9822252271dc3870bf138e60e48e3781ba0b2a71ac6730e15217634f885c9c670a4404587f510d122b64b888ac9c63153c3b88e2f8a46148412e814f16f601da716c39b1c4f389c39c4e2b8e7a389e6a784d891cb25ec489853511ca1d7a712c57b0f01385e233872a9bfb158c2b080769bdf15742af80769bcb15bc2de844309a1378623e86ad1bbf19d43804b8b971636c601585fc9b4310dc2494d57878e16da141c03b05053556013802b098534e6501809e9a6f18e43004cff98be0aca664c4f1098132f650b809e99231684610c32b0f25278e1cd8c208feb25c43fa498386ce1042493caff0a0e2b1248bc7351aaa1342475c02700561312473c08b01ca1fec4a088108e8f239c493879b147e1d1c2a78a370936) (ReplayFast.packedGroup 6 0x2f0c6338469031216a2788cdb10e72294c5678f111e4e2c8c357847d0e0216dc339852b1ebe17e2793cdb10d3632742fc8f5d07161cc45fc82a31bfa1dda78ecc570efa3c743558f2918ce186c1c783b91eba3d8c7a88f271e5611f439c896b11760f3c7b3c36d1ecb17f42fc825b038d3d8e34d87269ebb336c2494f29938e291c60a8e5c9acb2c547898a8698af3d7462b8f250c4a18a47938d65131230f439c8f109acb355478e873912ca313c7b184bf1e520e2c2f98d6517f21dda7b1c52b147e360477c8aca9e533ca42604f61897e3d7e3bb838b17f13d7666a8c5795f2189457f8c5715f93d6e17f81bf05613d660ff81fd035a075266acafb0d2233543b68a3f1bfa12ec01485fe9eaf06e47a9c4f1178d3cee58d847d15953356353876f04b2093c2ff866b0cde0e0c2318cd49e5b189c31c8f3b08fa2c4a794c4bf018217cc15982fd0eed39763be8f291a821afc58941b9837239745804ef5893626244c68e0f19163bd44674e5d96062b9c54d8edf1e5a3d4c7a38ad715062bfc57d849b05a23ccc39e8af912c632245ed84d11cba1df263ecc7d12c53d566df85b69ea72b5c57f849b0e7225944b188cb19122f6c268877d0d5618147a28af915f618947a8cd4115f93d3e56e8d4115bd3d1634886690eda1dbc5bd8f449e5b2c0c7968ae69e9b18e4313863f15de2bac5618f4b8d6a31946b94f2d9dbe3cb454d8f471dbe2b5c57d849b0e9a0b341728a69019e3c344c48e0f10e612d415a8f4986da06ec2fe4f478d221db43b785f908723d160ae85649e5b18fc313863915ae2b1457e8af90936375a0dcc1b91e5a2c027a1c8cd0c72189c31f8b25162e3d066eb8ad09e5b3cb45814f3f8bce0e6c6fd4f3d8c7217ea79dc6270c7e2b2279cc2eb0ea93cb676f8f2d15cd3cde09780d3100e208a796ca3f137e3be457d8f0d131235bc79c87331e6e1afc79d860b147e1cdc1c7839b158a249c7964f3b8c7e182c1cd8ac49e733ccc79bcaf91e6b189c4664f338bce1afc798c8cb130e1df2797c46707753cb61c4875507e20bac0254f2b959626cc5198ef89e533c9435a8f279636293c4e78ef89e4b271c5238ef916213c6e313861a83732c0454d81b91605396e1468b5a83733b7c0dc8af115020b441fe8a3b13761df43558ef915da350435f8aef1e362baa0dccedf0372396c5468ca3134e289c3be86ab1df22a242f38d41150e3c6c5454e5b9dbe06e472d8989187a3c4c57f4f239e262c2a790c85f0f8617b41164f1f87060daa72dc7330efa1aac78e82d1137e28fc77c873d15f6258c2f38d4119122be457e84d10c4a396a0dcca831e3e232c25084a3137a280451e89bf147e2bfc168873d12d6258c5ed87810efa0c6418b86ab1df22bec6a086bf0d8a2bf457c87f90c4a1f2c30e81bd045607240dc4f1f92ca261c7898f1d8efa1aac7888d410d7e2c8c58a8f1b8d3618942fc87270c360e241c5845909253c6623e8f17851a1c2278ac319062e2d6a789c2d10e753c464e98a531df22c72787caef05be3c2c5754b5796ae0a4a786c77d1a821afc57e82df15f23c2e316874c9e130b341594f078f8e20340724f058a1630c2781c8070fd93c06145818f06a13bfe23e83d69dfb18cc3a54ba7806a0c5c3be8451174e0e8a77dc0a9014a16f277cceed0ac6158477bc69717f21dba69cca3f1a713bd66df84d1115a16da779c3770027004c45548ad86c2110c25984b101920f1c20e88ac9de3144c6184eef85ca1d32776c76d0ee20c4434b48ad86ee228445687c30bd60e8a775c31711cd3ba646589869dcf065c772c7d110693b8e41781969dc316e462a852d16b53b7e5818af70ae22b9a76ec59f0b42005a76dc45b08ca0fca76cc9d1161628545288b2314e616e42db819503263b5e23d847516b53b5616a804103fd3b4e0bf81aa9da3217403b838b0bfd1a3634686689d9f0e0c00a8ecd098615a42a8851b10ba18ec2fc4ecd898213141be851a9d9702742308ec98ce209441184ec78c5e186a762c093012e1692761c03d0072139a760ca7114da37845314ebf88ca0f0a692c5e71a493af65908b2716323aee356865c9d7306140994eb7812202342d54db1805236c275ac015130a282a759ca77161e2a44569847d00820f5a758c5a308d216a404c81890dee185c2734cd788d21bdc2d3c0990b55168e2d3809b0b452dfe04b80930b551c7638a871d0cd1287e0c480f094372dfc5834a178156013a509c4bf11d60e0c7068076941f274c529807694170e0c20684c50cd209442938693165d27fe4ff8ab092b719a4230895a940f00ac1c189f69407130c0ad84be930b15a42a6898493ff1d741818a9a93f70a9c12b824b0cd527de01c803b059527ce01e803b0c4527be26084bf01820e0c159891a92b7256c4f5c66b13cf25742ff49e18cd6267e4ae85fa932f130c2608439130b147c2a8825100ed25e66b78c8b0736134426c873301ba18440e482ca92e705943fa49718a0e25a6319875092c30e0c4afc40d06d5094633482510ce1257612681c692b72cdc1c5840f0cd125362dd894d0e1525663db8cd68033273c00c49579376255a4aac9b712a9253e4eb894e9283270c4a0493993a624e2490c9db1241247e4e5891e923b26cc48e491b9356246a48cc9a31231242e4e3890a9203269c48048fd935e23f247bc9bf11ed)) (q (ReplayFast.packedGroup 6 0x1df452a8a19026a051409c813d1f520be42dd822d120a218459f4fbb8f020c5c18c82fd06023eea7dfc6ab151e295c4eb81bb056a03047df8b1f12ba19c433584050d2a17dc03b855109893efe3558a551432350435f86c5164a2c5c3fa862510d2187414981c903f13eee3c083150efa3eec5d886bb0d8a2c5c5928b1f1f7b1a247d14fbb95c6275452a8a19167e1fd45ac882f1f722c7c7d985ff0ce61a246908b25031e11ec1a7828b0e153ece7d98ae29f731aac4eb8d410d7e2c9458b86250c3a17f41c1803a9f6f1a542ff4fb5898a3ece1b683891a422b440cb8fb188ee3ebe02083d89f5b2c7c1288fab881a253a7d4ca5713ae350435f8b25162e3e9642e8fa38c4a17ea718ce311f23276c52d8cc49c6338c47c84f9f832e16ea718c54f11d63e7c71882d11f4138c62a787710eda09744758fa31f5215b471885230a4201a40488b2f1f4a13127d4c54f0eda23ac6628fa78d221a6c5258d41149d3e9634889829f47153c475898918063e865298cc49f3f153c3b888eb144e30e6717831117f22dec75c8526887706e421d8ae3165a30e42b88f5315e530e661c8f9d8efa233431c8f9b8c4e3e6659286b5162d30e657189891ade3d4c5798f430e66233431c863f0c4e2c945688c39162d34864ea8a550b7234842de443b8876296c7ca8ae4887710ec7c84f9784de2eaa717c7711c5e1db27c8c9b7146e331277bceed0aa6155477b443b8a9e1dc43b6825d1f2a01a47c88cc908762cbc6844f958a9e1dc43b6825d11d638c434886a500ee053c0ac8527098a3e4e23089829f23153c3b882fd14763adc29187d5025631ac5dbcf8305ed10ee12e82fd11d613c466484bf0e9e03040ac843b059a01dc15987d5176d06e60dc8a9a9f1f18fc7c6c639152a35cc55141b983722bda7c5c6290bf93e262f787c7167e0c5c7c3c6c70efd3e0e446898e9efb033c7b78a6a9ec723343be8f0d8c4e18e45e1cb050d6a2c2249bc36d096906e60dc8b02925b0d9427541b9978606e4541892d05a224dc2bb857515ae26f45008a3d16021cf44b2896b12c625b45f48c4f1262216c5ed8dbf1efa2cfc3fc87f5105e21a47868f451e8e33ec25884b301a22d6420e8f289e8f14c42968b589e8b0b447ad4f0d8fca2b5c51e8a01137a0b44399849d093e1f2c0de82b50562034406784ab05fe065c5ac85bf08da11dc20a847b158a011457e82930c7607dc7a38f6303662bec3558664926f2a0c168873d12c62f6c3be8b010d563d1457d8d410d7e2bf457c862518ce32747ae8f62925b2c0449b8f0d0aee15d456b89bd140228f457f8f7d167e1fe43fa88a3101e3dbc53482cf019e24b47c18bef19f606fc47488ed117621e415983011a0e2f1c27d8ac500820dd47c2c47707b13e0e06782cf0b6614c42968d0705fe06fc15c886f10ee22645f8881b096a330c7c0c35d06ed24b62ba85770ada1ccc24e849f140226f43e381bd09920b3c06782b5125a21dc27d881b158a010407381089efb0c5c3bf86ab0d8e3df2496ca3d140226f43a584e509c618fc31380dd071e2b1457c80411cba1844084881d1259345e0de81bf1a2d3dfe45d88189e1b1df43558aff1e1a3df67a28afa9ef70ad47bccbed09713dc627384e5076e0ecc2d4809903bd2fbe16780cf17de33ea49bcaff1316379c4c48f710aee15d456b8a01147a26fc51f8f7b0c4e18e431f8f7915f22bf45628afb0d6a11f438087090d22090c146876f0fea2fe449b84130d0d3dee51e8a01137a21cc40b8e0f0e961d3427f84fb059a29a456280cf056a0acc66181bd037e0c042d98cfb09723dd41ba8d069ef328f450089bd131235bc4c386270c7e2be456285e71a5a34944658395093e39727b8c98d1b7e2b5c7b88afb1e8e1a4431c863f0eda2bf4562852b1ae53dc651e8a01137a26346df898910e6383c7b884ff09f629a456282cf019e0ad415981bb037a06fc1808f731a0e3dd479984b515f20db47bbc6270bf93dd624e849f0f853dce2968d649ee326346df89891afa1d2c3a786270c7218fc1728af915fa2b145348f3308fa35cc02084a907b13dbe27f8c309edb18e45384f6b81da048a7b4c35707493d7e23e86af0e013d5e278874a9ea329145048b5a9e570a4c0ff4bc397862bda793c4f31e3b03b42724bc3978615b47ab81b9160615dc2ba89bf150628fc54d8b0115fe0b4477c8afb1e3a35b42778af90d7e179c39d896b16d639ac3054f1d937e28fc77c8afb05a228f450089bd094e2b1439e896512d625b46278de711762dac40d8f2b15f23c7457e86251e4d3c7623e86af1e393cae6278a3d140226f435f85e71a4a182c46581cf039a0e3c1ca87f90f9602ec05b84e3056a13cc0f3810914d13356569847d1522129c26483a507ae0f3c66a804106f614ac02f8f29832e16fa78ec2d10e121c04147828d0cee1fd44508d071d020c04788c1f1056139760e781cd16812f0e5e18b0299ab2c3c569847d079e3acc1b684f3097d2f0e7ab81b917862c344e18a43150a2c2c54e8ef905a22c1c66a8b051b8b1afc6264cd599aa0ff4521877d1a821aac5848c671e4d3356312873b1d222c225e1cf5703722c0454d8bc319aa262461e873915fd359623b85b699ab180c3be8e5d0d561afc6e28cd51aaa305262bc18f069d2f0e62b8f1d1312262c4c68c3d1bce36fc6b28f111ada) (ReplayFast.packedGroup 6 0x33c7f6890517621b142db852d1a2e1fc47fbc8cb096a0d7444d4fed8e7a25945f48fec9feb26544ef8cc49fe31cf44b18bdb0f0215d42bb877f12ca313c7dd888717d206f40108ff1110e2fa40df81bd004214b47a38d170fe22cfc46586c70d9609bc44d835d05ea0ab425a4ff3933a02846624ff19fd63fc424e84b106ba232a7f8c7cd0f9620943fc812f1fe13e864e98fa09fe309bc17d4fef8e7a25946278fbb12c62f6c5f4877d0efe15dc2ba83171fdb1fd43fc8b3f1a0e3d1c1b987cb1fd7127c0648cea86e712741b984b09fcb0db42ff4fdd88ee0f3a7ecc82f10621fd47a38cf5920a16da3eacfcf04590aae3ea8e3105563f643a38cf50ed93f6671882ab19ea1dbc3b6830f1fb93c864888d7285570b3c15585711fb2362e5118d8b14750aae1678feb0ce60b343be8989131626344398c8b1bce36fc790877105fa0aac15b80c11fca02ac0568a23023e362c06e8fcd14753f964668bc71fca126c2688cc51fda189c1cd89c685570b3c01081bd037e07bc15587031fde376c5274fef9916383c5e38fe51df634ec24d84d10a6214b47a388cf09aa12d401a83611a0e018c41887c31156038c1bb8197078e16f2790c77d1312322c70782cf0a561d1c5e38fe5093630ac7904fed93463bc44d94feb8ede1db4187852b0e8e2d7400d8015132a268c7b789570ae23fa677a877c8fab1f5467a876f0eda0c3c3a38fdd96ba233431386391fb93f7e09585229fbb273c35a89c699eb3f5c6628cf50d22293c3578a4a9faf1a4434d89cb0d5e273a790c4d1006a3bd23eace311e4215b42bb85711fae3f743bf83150faa0b7c466874f1fca033c15a88751bce3f8c3398fdf1c5e005431f86391fd13f8e3b7876d1fc60c3c0148b5c9fd3273c694891c9fcf13ec31f874a9fbb26244c588731bce2f247dd8f5b05620bf43b8876f0e8e3f746624fd79e4215c42bb856d1c6206ec01081bf1fae1dfc18a87d505be23343a78fe31fbe1dc417e8fe5019e0acc43a88771bce206c71780151fba18fc0ca8cc312393f9666289bb09fe268a7efcfdf0ed60d341a582570e3e0a9c5ae8099137613fc0d54fe38ede1db41878b5d1fc300ac2ff4fd79c6206fc0108f210ae215dc2b68989130e262c43988871bce3eec7eb8fdd198a1d1c3b882fd0a4604ac3ea82f69fbf15546634fdd8ce626544ce869b1fa6273a7ebc76f0eda0bf4187874705662d740678fd49e4338c43be898910e62f247ad8fd700fe3c8415882b505fa033c3b8852b0e8e3bd47ecccc51fab26ec7b789a29e430c643be808500fe01e44c488731eb63eec5e4898d1b7e261c44381bb037a3f647ea877105fa0acc17b82f50192058c2dc852d0956341c79088ce9fab1df44c48873179226346df898b1bce14ac3a38ef50ce6331434d802500563f527ecc76d0e8e3f727ebce310efa26244398fbb17923f643ea8fd705620bf43b88fdf0edd3f5e3be898910e62f244c68dbf037606f47ee8efb1fbe1dc417e82b31fae3314064852d0956265468388cf0d221f0c2f689ca9fbf14ac7eb4fdd931221cc5e4876f0eda0bf4187852b05662d74067802b132a268c5e386011dea13fc7a64fd99c621df44c48987110e21cc7dd8bc91fba0bf415882b305ee06f4064812f104620947ec89df0e8e1f2c3b68fcf0d22292a7ecccc5037626244398fbb179200ac4ce87d10a5a3f642ff4fdd8efa26244398bc90ee21dbc29587471fad3f6e2898efc9fb326244398bc91faf19cc4c68dbf1316379c66280250056265477a869b1fab26ec4e78d730e0226cc236863f09f60fd27e9c7030e020a3476b4fd18d4e2d727e7c49d0bda233a7e6c49b09a93f2e43f82d89f93126c4674fbb860203441594e31934e289c662443b837210ec7188fbb16593f1600b803a9f773eec05fca8f165215c42ba85770ada0b4439d8965189e3d144b5885b1f8a02fa7e3c2b302720bda7e2caf3151e2ca41688ae31f8e325e62782b50d562bcc5718f2714ea030c7e28b1f192e253c58b840d0d6a19a43448b249f8b2bcc52a8a1915c61b1c7e28b3f002217bc420c84111953f1e5478b2905a206ec7e0c1bd151e3f047e2cf2714ea295450c86bf0d5e1b1c58b87f5011635b4434885115a20a4c0ea8f89808207f205fcaf3151e2ca457182d10e7625946278f4512da36fc4b18bdb12d62dac42d8931110e275452a8a190efe0c5c59f87f501163c9c434885114ea02fc15882b3037a030c0658fc30f8e2d641fc85ed119619741af84270cee108430582930b7e0754178c10103f902fe5798ae31e4e29d452a8a190efe0c5c59f8a8f1652313c7a2893105a2275418082f105de2d6405f82b501863e2458f894f06aa103478f87c710820edc46585eb162d3e2620d85ed1f1102fe0dd82ad017e3f0658f894f0706103478f85fd0bfe0edc1d486890c9902fe49889d513ae295450c841b0e6617b42f38f89162e02fc06e84eb076e00f220dc65f0836199264bcd6d15a23c9c53a894f00820edc64b81fa9f772ca45718a8f05a21cec4b18bdb0f020c5c18c877d12ca313c7a2896d1b7e25ac45d885b1bce221c52a8a191f7e3eec15882b3037a03047e08fa9163e3f0c59f8bb10d762c5c7de8b249f87000c430822d05f23ed605a812e9f532b8c4ea8a5514321b147d48b3f0fea15445ac882f1f693f063c083170632)))) (q (q (q (ReplayFast.packedGroup 6 0x12ca7a6c52f1b6625ec70787ff12fe36fc4ba8bdb187a21cc181873d05623eec7ad82b3142a29440de80c91fdd3c060dc8319062e40d47808a8520820b3c7a6504396d623227a6cf4d14d5410616f8a85094e0c0c8208a6b019e0acc43b887917e226046d9875d0a6e14e433990430992126c25a836d0bf21d3c31f8516a0870c0c15988771036410c57450458c8a1d4a821c2df148227046bc88cd158e18e46618b0903321a0477250419e9a2a1261ac57918693d3652089c1140a0c0c7788f6f119a2b1c5748f0d0c72189c24d8b09160a0e6c7a685370a7232343fa8d070d020a3c7204c8d8af232345d84f4d893636cc4bd8e0f191635bc4678d3b09621344309835d019215e472e4f01862e0c64181852f1b6625ec4be897512fe383c40b88731916379c5988bdb1b7e3c047a6903f85be27a44d28a250e6e33d43fa8b3f0ff221ec001880f05b2033c67d82b7097234ec24f90251502039c0d782f9025e35e40ca8a7d0b7e0f340824f4d85be269415980cf1e9a2972780d03f059e0b342978db312fe36fc4be8de712f6383c18a87ff2082233431f86390c4e298c5388a6d08fa1ad4780504192ea25fc6df897d1bce25ec6458e0f1e9b3d342b8849b09aa16dc2688899006222b27a6c315178e233427f85131e9a2b0c31c877b15de11f4780c7091e0216fa81fc52f1b6625fc6df897517b625ec64588731c1e0c5c18c830317920ac47dd8f5b056606f406480cf207e15c424d84d51df600c47f7503fa0763dbc81ec9fd14723fba81dca2113ca3fba81ad035150a2a3481cc52f195236ca81ac317063240d450289c114822c2c168873b206f0b44181896512c6304462788871b661d747a282b11f760acc21381bd019212ac68387ed0f96226440f885f0bda04bc11682f8a06b0c5c18c83150eae14bc6d9897b12ea25fc6b78bdb1b7e40a416682d1059e28545288a73206240ce2dc877d0b6e063c223834d06a21fd412a882f062604d40cb503193a60c542b685710ef62bc407682cb09d627dc0e4838f076e184c58a50298a5e36cc4bf8dbf12ea2f6c4bd8c3d10e6383c18b831906060ac47dd8f5b17920acc0de80c90e7a28545288fef83ee33d62ba8cf483ef1fd48148b3e837306e40fb8fee9873153c61c8770a05f3b5c2db502d95461ad454f502b95421abc5514fd18ee23f443b74fef9fde2a9a062c7f5167e3d1c062902519d5031606680c52053341c1b987c69fdf28ac4d58cc49f3b08f417c443b8ae23f320fbc1b903ee10ec5864ee19a76206621184b48877290c4e18cc485572c243578b0683ef10ec1558a8f165a07dc53a8ee11652033c16789d514aa286440c82b310de21dc5988bdb17e23fbc0de81bf1f3a15dc2ba9027167e0c5c17a826f0efd409e7a38cfb204b127424f87c69fdf033c1678ee1165220641598877103621bc5ed8b3110ea216c52a8a191fde0bdc17a8c6b0f021dfc0b7826f15e615b42ba8b3f0006408c661810715a2037427d84e4a04705bc0ca85b3025e127c5f750218172039a7f7c31505be0b3c466874f1fde2b440208cc31e0207fa80fc28b06a13fbe27d86330c8a2bcc58b8b251bd315c46d549939326330a40cc0cf05fa20646f44eeb9e360edc5c54de985be233431f86390c4e2b445928b1708fa1ad43bf89891316205c6f38cc31dd61c2240cc31505be23341a5834d0c7e18e4313828b031e2b445928b17198611f435a8de910313bae0c7828b06a53b8606782cf13aa295450c8cf912ca258c4b68c4f17b636fc7dd8f5b05660ad417e81bd1fe23fbc18a8319062e1aac3bd8fed1dc21b1435d818f163e2c941a782a3053e1a2443847fd86323baa0fbca8f03ee0b443fe501d8ada406e27f8f1c83ef2a3c0fb87fd8ffa2ca27a1c49b1e851ff67b78af3093615c47a141f78e7a259462780f313aa295450c90190562275452a873d12ca313c7ad8a1901e6406480483170632258c5ed896d1b7e3eec7ec8575167e3d1c3fa8d070fc23fb416e831512d6216c5f482fd0ffa232c1a581b5051607dc25883750089406639e8965189e3d6c7dd896d1b7e258c5ed81bd1fe23fbc18c83170ef63f623fec49b15e61ccc39e8965189e3d6c7dd896d1b7e258c5ed80f313aa295450c9009062a0c6418b82ef1fb215d416e80ed1fda0b2c0e487fc855710ec15581b8a02f03440648d070fda1f0c3f281cd008a07ea7c8c52b06da324a155c2ab1f21405624d8af4a0272fac69d5011919622dc49283d703ce1842718c0ed09fa139c1d4892085570aac7184f2b81da4032155cf2b05560b447d0500fa01613ac2ca8fc4a01b13f41d884e6a0170ee47e24ff98b620f3a795c2ab1c623fe47d0873d12ca25ac4b1896d189e216c5ed8dbf17923eec7ad82b5019e3fcc7fa900906320c5c7ec85750fea2cfc3f0882f10d2341c7a381970b7e11dc23d80451e553f667ec81971dc1402639e8965189e0ad406780c91eb63eec5e4896d1b7e258c5ed896b10b6221c3bf87810aee15d47fe8fed0fea2cfc3f0882f10d2341c0018f47032e04bc2df82fb08ee11ec0d98045052607da803c7e50089401605180a703fd400e11182f8a00307540fc4fff89fa3c727fec26904e607e27fdc26f16b53fe601081bd037e3e8439e896512c625b45f48c4f17b636fc7dd8ff31fea3fbc7f8877b06320c5c7708fd9032e) (ReplayFast.packedGroup 6 0x1d7473f898911120c5c18c903b1fbe3c043be90710c0e3c144d046079b6614cc181875d1cfe0c5c18c8b590fd606fc11e824305f204bc05e800d001e226430385f0a0e326d45329071211f3dbc56a4fdf862e0c64181856d0aea15c459f8fdf13423dbc4dc508d94ca406c56a505d92f636cc299852b06061d7473f898911120c5c18c8bc905623d6c159907720c206f468380c113f20be442f8cc9045a27f43298d2a872341744bd8c3d07221cec5284391a0ba25ec439897f1b7e25d45ed8b3112fa24d461e8d6f191635f442c8390a1170e2430050898d8a08b21c8c30305661cf41c885351cf204f453985b921070b7481843918e7a2b8418182b1037a0acc7ad8bc9210614ac2998390a107285418b8319060633d43f7808b0ff22cfc41a885110da2d647e1867b210616e43be8d41032e0404843c6bf052642160ea81fca10728542b685710ef62bc47938a7301861f2c2f683f90cb941766d98e7f0a5614cc83e905d10e635f46458c3d072142062608ae0872341f45e48f5b0fa2202418182b301822d6418b83190e7a2b8450a8b3f0aea1304262836d07122b3c238907f01860104839839107a141fe57080d314e602dc05984f309aa2bc283ec30314a228d483dc0a301521cf44b2896b189e22ec15980c1098a0db41c4906587b228c282ed05d20ca007c00e8001179241e643b881b0211419682e8989111236cc29983030eba39fc18b831920ca00c4004802f142a1cf44b2896d189e206c7ad906102161fc417c85b310ce1df4329822ca0cb41dc43c896f13122224181875d0ce636cc299852b1cfe0c5c18c873d15c2274c83c877d0d561fac58e9065046e282c3358095046141964c4877d062e0c648325079862e0c64181856d0aea2cfc7efcb59047a3f7c17c5077931222246d985331cfe0c5c18c830305623d6c83081bd16b21fc417c8b3f10ce15d411687eb0ef941766d985331cfe41dc82e8a7313ca2684834c317063241a283bc5711c5641dc5fb89d09c5700d40188e2b142941de6d9853306061d7473f9070a0eb0e2425f507385623d6c5a7c1bd169d41c62b88889062e0c6481d8f0116b23d6c11e886f05f23224097906f894602e426a505d9b6614cc73f83170632417457889b913fa41a639e8965189e3d6c5ac8b3f0aea3c0282ecdb30a560c54834905d13f20b74836c4f320d7281c25f5069936a13cc5e69067870612fa303c60703f141965ac87f1167e24f4831c6bb0d0941867ad82b30fa202d4412812ea0bb0c6418b8e7f131236cc299905d0efa3c0435587eb16b23d6c43c896f0e7a2b844e98b1d09e63c9c75a8ec2894b003400884a49e03262448988311e022cfa82ec317063215b42ba8f27167e2b845ac905b973e3d1281dc9891226209440f87ef105e15d4780c905032e16f244ac1b906063c0458789d9143a2964548852f1b6625ec4ba897f1c1e322c5988dbf20760b441678b2b14ee3dbc57a849b1a8a34ec81a88cf06ba034418e82f705ea06dc3e58823025e15cc0b185b8863b0c740ba883782ce16e218ecd3b01a240d424d831d04da0be40978823103e203c41780e5032e135c45685be863b0c7444a8837011641560cb8de4a07714bc6d9897b187a21cc7078a59143a2764181873d05623eec7ad82b3165606ec0de80c9019e29dc7b78af509363514467836d06ba17f43e1863f1a0e3df61ba8ad29e0306e41818f01207627045208a85207a41540428f7d059e29ac7b78ae9093615ec82e87809efb0c0c7be87811312261c4398c8b1822221c1598db305ee033c255816b14d613547b78ae89efb0c0c0b7857b05ee2ba444488731efa0aca82ad03d150a0c0c82d9055059a0b3c5358f6f15d2126c830877f1312261c4678c11110e1d7417a86730caa08845838b531281418635e86cb16123c2c582505594822704181905f20aa1dfa82fc3030d7a1b2c1378b09160a0bd43168889111a21cc4c082b10eba06ec6da505ba07a2a1452089c1140a0c0c82b82cf14d63dbc574849b20b641764c48987119e30444438db30eba0bd429b85390caa06dc11e87f110ce08b282dc77f1e1a233282cc97b12ea21cc4678b3105ee0bd40db865b045a01740df812f01920ada82bc3032096208482ac989130e21cc60888871f763d6c6d982f70a6e413c40f8d06a0970c0c3f787f5104a412c6d9875d0a6e14e46838b999eb608f45cc886ea09725ec4ba88731662413c17b503d950a0c0c58582d116de25944b18c11110e2f6c3ae82f50efe19cc32982210d5619ac583503b860614bc6d9897516622f6c17b82f50efe1e0413790510a5e36cc4ba8bdb0f0215d42bb877f06062cc417a826f05ee25fc6df897b10e6383c3ff9035207628944f487ef167e209409780d1056e12cc0d79024a077383c81a87810aea15dc2b6877f04de31ac439903b059e40f451089e52095414e06882b6a07b40d481e901b1472412e3f78b3f104a412a81ecf6f13f940ee70790350f0215dc2b6877f04de31ac43982b11f763d6c15981bd019e40ec80d903ca0a315d42bb852f1b6625ec4398e0f06063d3451289e90fea2cfc4218003206a04bc02e80d1056e06bc0e0504f9f760acc826c0c9025d3d362978db312f621cc70783030ffe3d341688a1514a22cfc0019035209704bc824c0d1208f0adc2599041837a409281ac49f0192)) (q (ReplayFast.packedGroup 6 0x3fc04589430fde209459f8571134a0c0c860897b12fa25d44bf88731916379c5988bdb1b7e1df46b28b59217e03e415b823f1a4e42f207cc0f90206030c26c85bd025e0e6c23e82f9044a1b326b2c5331ac903fe2b8839708e242ec3be89891afa322c1eb80ff09b103de2b889e9144a0c0c07b87ef01162cfc4128849218639e443988e4a1870c0c860897b12ea21cc59882b10566030c09782f9035e08e40e050c1934a28941818db30eba14cc85f8b5881ef15c41cb847121761df44c488731afa322c15983d701ee136285fc681217b18e454550bb8d761b2485cca8b0c5a2a1a843c5b5059a0b4c18b8319062a31966548a7f14ba183c4f489a7134a28941818db31cfe1d742958533210e1df44c4898d10e6322c6df90b7150237944028b59048e31926f2c80d10622cfc0cb8de4a16f13cc65750878ce639fc52e860f13d2269c4d28a27144a1aac3f58a89210e2a0485a8b59046e1a0454586690cd610144ae80770bf6069406b86250c762a1c50b8a7d1b93372471650b5901a3c0459f8c8b21471144401c4d909a202ec072460f8ada15c47938a808b6b27a44d28a25062e0c64181860f0e7a25944b1896d1822313c4438bdb103636cc73f875d056214cc123868f16b21fc43be8b3f127a16d2307c9e9134a2894181873d12ca258c4b68c11189e2f6c6df8db31cfe1d741588533048e42c21efc8950372183c85183df059e0b344014f6d81820ada401d03b062e0c6418a83030eae2f1c3a6850b0a0e426451089a114c615c4401897b12ea25fc4398c8b17b636fc81985330a6a42c484f81bf100a319615b90b301a5200e2b889a114420c5c18c83031b6639fc3ae853310062d647b68c65213d3db63f8893d16b216d459f48038d023db21efc60f059e0b345328f6f15aa15c451a89b520760c5c18c831506061d5c1ef897b12ea25fc4398c8b17b636fc3be90330a6614d485881bf056e42cc069880310161fd4072845109b142ce05984a309a942c65ac9097167d0f7e2b88a35136a40ec18b8319060636cc73f875d0a6619cc8578b59101a20c47808b3f032e322c1ef898d1b7e37962de8de50886128c07284d887bf28d44da877d0fd60f7a857c68115be42b631c88cca1570a8c39850a98d7e2c52853c61d0cd609dc1518230a14706e444a860f05a22b841678a731e1e294450a89d1059a0c5c18c831506061d5c83188731afa322c844897512fe2f6c6df90330a5614cc29a90a2a14b0304260508985a20b3c5709063191635f44398a731e1e0c5c18c83031b6639fc2958533214a243c5ed90890ef9429616782d114e6294450a89d115c2428e84e8509159e427c4028b5920fe42860df82b6a13f20c459f819708e216f284ec2d115c2294450a89d1210241d406084bf159e0adc1b681bf03e62d641ec8471167d32be0768caf059612fc1b2803aa11336cc2958a51142a274418b83190d561fac58e8fdf9fbe2b82843cf2701da16642ca82cb0cd609f47e2506394e63c3c5288a1513a20c5c18c897b131236cc3be852b0d561fac58e8fdf941624e2787c56d0ae23c9c578460f8c1e0e42629c9f510b30b7c63a460f862a183c05280a3014e28d416f874f1e0a13c45108a390ae23bec489881710b2042c71c81fc8c1f0c547ef881710b2314c22a8031005e00cc08582df031e0d4414581fc88ab0c0c43982b3018639e415881bd1eb62f2442c8317063211544be897512fe24d45988bdb1b7e0fe43be860f20c2341c17c885f21121fd2307c77d062e0c64181853319ea16e42db808b167e040476b885110da421c7e143f9862e0c6418185750ef61fe459f87cb16b23f0c1fc867b0bda197222ac30310e60acc0618e7901823d6c1588bc9062e0c646d9875d0a66418468387f120e61fd449e857508aa0be4446898f0efa16d63f5906288ab21cc5e48e790a66341c3fa857510be1f44408852b037a35bc40b9091045a233c3f586750cae12841af877d01ce262c22a85b508e2042c0f3860f213a3324787509d95aa2b04842c2df1af1314e43983030566314c4bf8dbf2076421429a813d0b7215b42b8908d21372f1c84cc4f10a16299a842cc5312fe36fc4ba8bdb166221cc7ad8bc9062e0c6484290978aea33d448285331dce16f2842c30310e60ac40de82b31eb62f2442c87ef01161fe459f8809106a214443687e516b23f0c06981970a6602dc2df88cf1dae11dc2f38293008a4212629c30310e60ac40de82b31eb62f2418b83191b6639fc3ae853320c2341c5ac87d110be20c4404819701a6001c05b87f5119e15d484882f9111622346df898f18a5424632a822c9fbf2224489897b131236cc295905d10ea21bc43b885b1912206c7ef9091006a00c401789f90212042c06085b3199213644fe5091a12a36cc29983030eba39fc3479090a12b007c00e8001021142463be8c8906061d743398db30a6639fc18b83190fd6181c4828bb108a21aec2de909107bd424e2028492a12341c40df82431ea63c3c26c80fb03fd41c63f88753927a1a121efcadd05be0f7a303c31706321fbc59f88250c0d0f7e355843f17621aec56d8adf0c5a186c39386690ea610ac1ef84928d1f0c5c18c85750ae216cc3f78b3f18c220944088b59047a0be409790210d1d3f7e7ef903b93f23c144f24fdfa0ba21d442d886f12f636cc299852b0606) (ReplayFast.packedGroup 6 0x13143f688890712201c17b873d15a6418405a896d02d6058c069881b0082042a759c89501ee2b945488b0f03720c0c7b18b2b21b225ec4ba88731afa2cc415882b31e0a29dc7d8908f10e60acc53b80c315220ac40de8f5b1afa296450e89d910561fc483982f910ce09b411685ed119e12841af8af51eae18fc31c8eb3164d3ec606081bb15ca3ec465f850715a6010423b8f7721b70db41ec4f7787ae0e6c7bb8b189f63130c1b683891f622b4a86ccae515223d8c59583031b6639fc3ae85330ce6195c43a887710b622ec40d90d9046e1a045938639038e17ea86ccae514b228744ec8b591e0a29dc4c98cbf0a0e2b4c02090d121aa09c486bc26703f9435659f90d388e20e5c1eb50d182e2059c08550cf88e20e5c1e850c982ea15bc59f49938a56130425f907501820db456980411325195e2958a59143a27641588f5b056606f43f880c110ce332426084c515ea142c283836d14ee2b4c061804120e612841c9865710560be482fc8891afa322c1e885b109a120ae0b690608caf09b411690910cae20ac46c4f6399d20c0c6d98e7f0eba14ac2998b9f06062b94601888914b228744ec82b11eb60acc0de87ed0fe203044038867098a0db41c4873d15a625944b588bb1ec6034c839804107aa0d841af88ca9ec702d405b82f9119609b484840f7912a06e407b8a8515b23d8c8648bab94822704502830321722c2c866897b12ea21cc5988bdb05660bdc3bf8781104204e405a905f02de2eaa866c3031b661d742138b9910ae04ec0a282f7056621cc44450cb82760bda7b1cad91ec6432616882cf16163c145354f63862e0c6456c8a411382281485c8b0b05be23343a78f0509e2141c5358ae9158e0104863897b12ea21cc6be8bdb1eb639e47b186270c7215e45828b09167e0e6c5ac847907ad431e1818db30eba109c0ff88570282051473c8c5f0219215e29e87d111fd07fe0df8f5b0486215c0ff50b999d20c0c52089c11b661d741ef8f0f828a30265cf82b287bf109c29e890320b6018a07bc89503720c0c07b83df14fe28944d28f0f059a30243c08989130e26346458c3d1822221c6df8db31cfe1d7417b82f50a6608f43e888250e722a34466874f09e2141c5408a7d20de04bc0b5816309b216f41cd847d217130261668571150243146048a8ca18b0b4c861c60f14b93c3e4d28a2506063f1c78787811312261c4398c11110e0ac46d982f5047206bc29990c18fda40ee42381c09ff702141164f0f9f8e27a451283030aee15d4787897b12ea21cc5988bdb05660bdc17a877f016a3e5a787c571150215d42bb856d1f8e27a44d28a25060636cc3ae852b0a6616c467f873d151a13c46648f57097e138c060836d071e0f741598a7d10ea22ec1e74cff92ca258c627888717b60ac417a877f048e3fea1efc30307be33fc16682d1059e3c3c3c08989130e26344398c8b110e36fc17b82f518220c0c6d98e7f0eba14ac299823d217640ec5e390bd8a16426477d89a1217942ee4e88a1514a229cc3f687d1100e209485790bb15e142fe15b80b501a542be52989d31e4e42dc84dc5990b2a0c7c65e4f0f8ae2426c781cf0f14e533fe1ef83031f8e41f4469897b12ea21cc5988bdb17920ac47ad82b305ee0bd4635877f0f0206f405a826f0aee04bc4118825100e2194069822d0d7e196c467883b0016421c51c8a450c4e3d5a469cfc7060636cc3ae85331732001c3c08989130e263440b8873110e36fc5e482b105660bdc17a81bd016a3bec5ac87ed0fe2234a003cdb30b6615c42b6852b060642fc00380a314723c9c6648b8f1442030406e8cff0215001e6d985b30ae215dc2b683030eba2e642998fc71e061f440038031005e27f44128f27025e279417b810b102e22227e3c3031f8d234e83088d3100e219c860507d860641f44bd8975102e21cc5988bdb17920ac47ad82b305ee0bd4635877f0f0206f405a826f0aee04bc4118825100e203c43280d301ce08b432d88cf1076002c84380a50146042a83ec3031b661d742958533173241f485787811312261c4c6881710e6221c6df8bc905620acc17b82f516b2341c3e881bd016a4184469885f10124306042808702d6058c069822d0cea16f40858041090142be6d983030ada15c42d990af217f31844dc8f27134142be07c8f030e7a28521efc303136a28d44fc810307be0b3c5328f6f15aa15c46358989130e21cc6458c11110e36cc73f875d05ee14cc85790bd9a0e1f443f6881f101242ee83780d3025e0adc0b581bd09b213541af87ca9f8f39fc4bd897510e62cc47e343df93f228d44da830307be423c84387811312261c40b88731822221c6d982f705be14cc830874d02d6058c085863f00822b02847ce7f167639e2843c5750aee0c0c781897b12ea21cc5988bdb05660bdc17a877f01863e5a781c5750aee0c0c6d9875d0a662e645ac87f1167e24f4781877f1312261c439888720c20bda781c6c70d7a1a121efca35136a0c0c1ef857118d626244c38873191630447ad82b31b6639fc85985331e06034a1efd08f14c9040e51a89b515c20b4439d80f9860625944b18c11189e221c5ed8db31cfe0bdc3c085330aee418207bc89503720c6418b83df14fe421c54682df119a1d3c78284f10a0e29745408a7d0ae203dc07c85351cfe065407fc97f1b7e16e207cc9e9144a))) (q (q (ReplayFast.packedGroup 6 0x25742fd863b1f5e2a526e4c2690d9609cc54f81fd1ada010454a49938ce615d42bb8a2913da26a418a8317167e2d64210867f0cf616fc5518aa1031e0d3c14f82a304622d4c48d4373954a32a41b949438a1241d21b9ca5f154a033454b8a2913da28ac4d489ab153a0dcc29585330a6a0bcc3c0877d062a0c6418b86ab05ba42dc54c90b516b208dc182875d0ce619f43408aa1154619ac4ae85ff0bf63b441c48625034a035c50b8a951003372454f4373954a033454b8a2913da26a454e875f0eb60c1418383730f020c6418b87fb9afe264a1b9ca5f05e715b42b88f27153103360668a9a85af0c143af40cd953a29e478c8aa5019a261c4c68c111b7e429c4a190ec819b3c645528a7906e60b5c54e903312f625f44bf89811b7e43c42978cf51bce3e3c4f6831914520c5c3fc880f167e205c707852f135215c43bd8a9921ce439418380cd032a12cc3fd8733204a0bcc810810503e607b4400503394f22a7478c8aa5214e250c3c042d79e320dcc54e8a5f154a14bc51489a9206640744c38c110ebe1d6c182830705ae438c5ac887ca03b31ac3c0901d153140ce2978757062a0c6418b90a712ea25fc5ed8dbf20653c661b98a9d14f20b5478c8ca314be2a742978a2913da26a4635877f0f022a64355856d0aee03b427284eb09fa1ce44b2896d182236fc3af875b060a0c1c33989930d961b1c35e8a9f15422a8c1dc86250e4e19a4874c42b09253c666548317063214bc51489ed13521d7c3ad8305060e3284489898913250dce54e8a7906e62a948748f1912ea2f6c878c77f21df233431c862720593c6654e8a7906e62a948748f190f0226346df90ed8a5e3e3a875ca2b002e246a78cca9d14f20dcc55290e912872a742b88a990aea15dc297875b0ce61d7c1838305145227b44d482df21c62d6459f89430efe262c6f38d79119a2a5431c8f191545250e35586cb0d8e1af454f8aa1154618b44a150e98a5e29e43ab831506320c5c853897b12fa25d44bf8981102e379c5ed8dbf206633d48748f8f9f1e2332874c9ed062e0c6451487f9101e14bc2b8877b1532439c8728307019a06543fd9021020d439e16f8d79119a2a5431c8aa308fa0a3c38450e593da28a459f89a916b2438c46686391fa62a8a819c2df145227b452f8f6f153215c481950a785be0c5c18c83150a5e28a44f689a90ebe1d6c17e8305060e19cc1a6834b031e438c5ac8b3f0aea16e44878bdb0efa2ec435586c50d762a7c5508aa30c5a429a871c67f215a2a8a849c4510ff90dce54e852f145227b44d4873d12ca25ac4b1896d17d230445b58bdb1b7e1d7c3ad8cf505fa0c14183867306e631ac3bf878115321aac2bb90e305e21b2c36386bd153e2a845518625128719a43938c9d18ce424a178c73d12da36fc4b5885b12ca2fa42978b3f0fea022c0628b5910d2250c00680110cfe19ec210842505261b342df84b91cba0bc2871c73d12c62f6c4b28be912d62dac4b68dbf0a5e30443ad8cf50ebe0bf4182830706e61e042bb877f0d5628a44f689a91326098436586c70d7a2a7c5508aa30ce618943358729049608c24c9ccf50fea42c441784211e510dce339852f145227b44d4831506320c5c59f8b5906e619fc33d8421084a2a8c55085b70b7e12c43bd818f0e66127c1a782a3053e08c433586cf153e397430640f781ee264c58150e181ea16e286ac4670ded264e07b8a8308aa03dc0dc82d1059e43544c98af6991f30446d9499395fe29a48718993124e323a86ac0f715ee115416782d1059a03dc0dc90d521c2438e7828a68a1c3115416880f715fd437e07682cb1ee227da86ac31706320c543ab8aff124e36cc4ba897f17b636fc5008a3d14d240cc4c9cf6f1dbd249e2978ad688ab03dc54180f715ee03dc0dc8455137a28f407c873b15fe28f450089bd1f8e264c253892714d2421c3c089871822234a493c92712ea2f6c6358f6f15cd249e25388d288ab264c18c831721ba1cdc22a887510f222ec4c089ff1b6639fc21389bd140228f478282df14d21d3c278892715ce01040ff8b5921a911564c9845521b93b8e77d8cf50b721fd409e8ee288ab129c5008a3d20ba3c1422a8a68a1bb2bfc6748a3d140226f45cf8c0320ed264e1818993137a280451e8ad70a5e36cc4ba8b3117b60bd43bf8781104209bc2bb904a991f36cc64787809f6330f439e8afe9327264c56b4eb395b61ad456f4993860614bc6d9897b10e62f241588fbb1eb60acc0de80c90a5e36cc4bf8dbf12ea2f6c4bd8e0f062e0c645008a3d1fdd22568148ad681ef225407b8a9115ca264c16882cf21ba2caa4c9c89501ee2b945488a5913b22c3c0dc83031d663f1c86c8b2b1f6221d4437887710f222ec598881b13020bdc17a8db30eba08f429987d1104a02e47828a771326141c5698041021604240c98fb4817305ac05c812e9f632b9486c8b2b1f8e296450e89d906060ac47ad82b3037a417c4bd89751afa2cc417b82f5016a437c7d887f120c241cc4338085045a17b446782df094232fc3a750df95ca43767828a76a0bf0c0c15980c11f8e296450e89d91b661d742958533199213042628af50a16141c1b68a7715a6030c020907309420e4c82f8f5b0fe2219c15881bd05ee0bd4830808502de424448b50d9973e33bc18182b301823d6c5728fc714b2276429585331806) (ReplayFast.packedGroup 6 0x206c0834f7b8ada15dc2ba83171b8627444e98a53142a439c2b88af11112400c4a589130ef6033c1678fef102a3dea801c23705fe06fc5ae8bef0a46409409590029ef728544e880cf059e03cc5ac8ed72032037408487091fa607c42128f7aa03328544e884e509d614741ed83e119363f4a7f7cbe9189e40d47ad82b5037a3fba6e1c0cf059e33e41b9896512da2fa4627881b17920ad40de80c5006200bc0844059819a01645478a25144e269c4f48a8d14fe29746e187810efa0c5418c83170d560b743da8a8b1a821aec35a8a890fea2a1c417900f20322a047078c8b093640d482dc7fd09a9370e52e89e9144a15b42bb85750ae22a0407684e509d613f41c78a7d1b861dfc82d87b51515416e23e86bd0e721fd44b587e1117640ce02183d69b8715c4540856d01da13ac1c789a7144e0c543bd82dd201e0b2c39c8a87039225ac5b5861280b3033402c87810efa0c6418b86ab1b862b8c51b89b7146a27e457082d10f6a2b7c7a786bb0e761fd461e882f2031370e8198a511b863bea819c77d0d561e0418b8319062a3ca459489d314a6285453982dd0f6a2c8c6a086bb0d6a2c743fa8b15105e40647078c8b206a1ff48078fcd15e1403e07682cb03ba27dc80783b7180d406644489130b72065c09a8301026e1a5c804c2f91f1b08843354f298f020c5c18c82d106e6044c789896512da313c6df8bc91fb216e42db8a19032e1ed44188a1108f62d6202cc0cd0ada15c402c8ae3146e26dc5708a6515aa0b44076873b09ca13ac4b2896b12da13f41c78c4f117636fc50b8ac105ba1ed456f847d0b7e0f3c0c7836d023e030472f82b50a4614a40dd8b5d0aa60da422f8fb70821016606680590efe041608280a9014a2944708c5bf1b87316c789405980b2263c05480a51b8506e678e8a72820b15c42b68e1110e635f461e8f13165229cc57880ed09ca13ac27e838f159e041418080d11f760adc0f981b907ad04167088c3d1e2615c45788a730ada03b427284fd159e13ac1c78a1513a22ca470790351afa15d42bb810512221ed44438b230d7a11f459f83cf00060dd40978b5905fe0bda708c6ab0ae215b44448e110602044c17a82f7165229cc5788221025603b4291852909d61d942a9836908be19ac2084e119c2229cc4d089e501a9384648981058ae2041457889b913fa0352082c5750aee15b407684e509d613f41c78b951652285456787b516461af423e87f502092e561688f1312ca25ac62788bb179203540178a1913ea1ed477f8a1081ab0b4480c900880b3263c06a8058931f35bc61e8f13210629ca06ac571022629cc06a8af082270b4439e8b711f7503560688301062a15b407684e509fa285c16e80ed09ca13f427581351226036c08f818f0b7e1fcc095852906d224744fb894f08fa1ed44e74059922615c406a805900c2044c57889fd05a241a2089c56d06e6285453980ed09ca0b7427e811286e70b4482d411392260c5c2ba85770fea20bc0cb85bf02260b445948acf037311f43da8b228227018402c90691eb62e5481840d5862e15c42ba857701aa2bcc4dc89fd0f6a1fd40898aee82ef3b5c79440d581aa008c00f89d109720b445f68bc881ab0c5c2ba857701aa0b744f280f70fea044e76b8105905e3ca206ac77b062a15b406a8035132a00cc50a89e505a203b439e84eb12d627dc5b583b70c26282206ac3170aea15dc2b690e70fea2d6441781970b7e3b5c23b80d501ef29d43da8a7081ab03b427284eb09fa384456889b319962b32066c0f7153603dc0dc8aa9019a2a5c54e8a7906e6429c4c48987131626344c788171afa322c6088de71b7e3e34299853502262a5c51489ed13523c1452f82df0e9a1d3c278850715322a5402090d320662d643f6880721ce43bc59f80e1032605dc082906f01a943be31c8aa308fa43b635e8f16a1cf0c6418b8b3ea0670c143ae868121cd3e3681988cd05be1d3c2838f8ca1cf18e455150e58b7216dc0cb84211dc9429e07b81b91552429c1b950e3920a11441eb41138a5615b42b885b30b622a642788b8f1eae3324271874f097e0374060838f059a044c1b683dd14be2a540838f7f079d429e0668a97214e43bc3be50a7953a40ce2b88f5315310dce07b8373170f262461e89978e722a924c9c31f21d50dce07b8aa503722aa40668a97145227b44d48a9d14f20dcc16a873d12ca25ac4b68c3d1822216c6df89930f021df44728319062e1aac6e4852b0a66265c59f8b59060a1d74339867d0d02090c1238aa115463b543358a9512ba18ec2fd499795521df43558781062a2a743ab843f18aa2ec436286bb031e2a7c5508aa3170e0bf43ae86730cd6093c1898159029e148c4cb85ab013208c24cbca2b1356166487581dd0c4613744cb4b8793560d3c14f82a321d608c45c3840d012537263c0831706321d7c3ad85b719ea0c142108b5a932729e416a873d12d6216c4b28887189e304451489ed135215b42bb85750ae22a644c9852b0a6614d478c877f1b922cfc5ac8f8f860a1d7411e82f49b930b546e44f1985aa28a44f689a9062e2cfc5ac83050eba090c1238ed5152a13bc4f749938ae22a642ba85770ada29e416a873d12da36fc4b588bb10b625946088a2913da26a43af875b05fa0c14183867313261dfc3558dc9167e2d64210867f0cf610945518aa10cd6)) (q (ReplayFast.packedGroup 6 0x270450283150ef60b740418579089e2ba4076900f059630ec5824083862e0c645f490e70ffa07dc3fc87ef16b2004445889090afa126c26b88cb096217ac1ba83a280b3033402c808115061a3c56b8bef15fe14c429680828d1f1a3c56b4f298f020c5c18c877d0d761fbc41a90031dc60c04159468f8f021a3c298852d137a280451e8aff05a23c4c61e90688d1f2bfc7898f2901ab25b46df8efa810315dc2ba89bd140228f45418b0115ae2bfc04083731e26044c06a896d062e439c6df87ef1e8e20d43da819715fa3b5c2df4059819a016434787810efa0c6418b8f4f151e28944d289e9151a29fc29887b515161aec59f80031e8e3fdc1698cf916e23f627fbc77d0d6a2a1c5128781062e0c644f486bb0fde20d44d38a27062a29740cb82dd201e2a0424d87390efa1ad43c0831912ca258c4b688cb191240627ecc2ff0e7a0ac482789650472221c17c4f4f8f020c5c18c877d0a563f641678ff715c628dc4db89b5146a27e45708cf906e61ed44b28adf1e9e313c35d8d0f167e2d64209900197f231627fbc2cf0f020c5c18c877d0a6214b40418b2913a2285452887b51646350435d86b5163a2cfc3fc80031e8e213c17f81bf051e3d6c43a886f10b62cc47fb82f9025e00348004ff78d564082041c0cf059e1e0418b83190efa33e41b9896512da2fa46278dbf17920ad477d81bd1b861fc40418bb10d8a345c7fb4fd98f020c5c18c877d1fb22b8c4da8a3513f22b8416887b515be1aec39d87ef12ca25b441a8c4f1b7e3d148018e77860239da801c1971dae16f27ecc77d0d561e0418b83190a623f6459489d1142a294453987b51646350435d86b5163a2cfc3f78b1500063d1c41a900305fe06fc0cb8af1093643cc15b80c9025e1ff426a88f1110e408417c50f38efa1ad43c0831910de21dc6448899203336fc26885bd06c211f45d34fd98f020c5c18c83150efa0b441b98f1312ca25b46278dbf17923bec7ec899513be286471589e513fa1ed416e8a11201e1ad4504468f8a5615b42bb85750d1e28944d289e9151a29fc29085230256397c8798a5d05a633e40678965189e221c15982ff1e8e439c80c877ea1e715c454089a7144e15b4841501985f60bdc11d826f1e8e2cfa347c5b10aea15b429590f3059e1a3c57189b5146a27e457083731e2625944b58523189e221c6f3812b1a1e1ed456f8c850efe0bec35586af0442406456e4c858ef6439c380842716b11a3e16785b3019e1a3c0518a51021a310c789468f859e15d42bb856d0a56020459489d1142a148c095868f0efe1ed459186bd167e3d1c17f8c851eb51a3e0408a1513a214b429882cf0b6215d43bd90e71e8e1ed417f8f5b164621d44378877051e379c598881b0d1e1c1a879c5710ada14ac5ca8a37136e29948538ad4a10703b4272908309d543be1c783d6972b16c42b8856d0a5643bc7898b9512d6028c5108a39117603b427284eb09fa0e3c878c3d7146143be4e98a5314e62bc4853c0ed0a42148c27284eb1cbe420e27e836908be285c1de902781da0b7408f8339201d400e52989d3062a0b748074b958ae215d42b6852b05a20dcc7898965189e2f247a3900301aa00d44f289fd01da139427e8b94a007439c4ca89e513fa03b429084eb06d200f2080c22d05f502062ba85771b860c5c04040d585a23c4c4b28c4f1792035202cc0cd00b204043c08319062e400c5478a25134a27a45468a7f05a633e406787b512ca25b45458c4f1b7e3eec15985b705fe3b5a801c781062e0c641678bef15c626d451a89f915c233e41b987b512ca25b456f8c4f1b7e343c8174bef859e1e0418b83190efa033c7bd90031652274450a87b516461aec8738003204e0bfc0df8f5b17de21bc24f90251662088c17c805d025d409e50a89d1059e033c7bd80f31db2244c7078873204e408e0de82b4a0070b3c0678f7b19f2370c4b68dbf19e904060808a8f144a26944f48a8d14fe0b4c67c80cf12ca25ac5f48c4f1bce12e47dd82b3056a0db417f81bb0f6a2a2c3f9877f0d5e2a247c6c6910bfd1fce2ba8577062e1dec87387f51dae2d64434842505221c1a080c5750aee03cc16787f315c626d451a89f915c233e41b9896512d625b462788871bce216c6df87b515be343c7c6877f0d561abc35e8add167e3b5c00188610b7e040415a81bb0d2217fc334836712a9040616780c3020204bc17b82fb055a08b40d981fa9f1b15c456a89f9146a15d42bb856d062a0c5c3bd87f51f19343e1808d0e9f1b27e451a89b5136e28dc76b8d070b7e1c24209818f05162fe41a482bf12aa139427583a90a391fce16785750aee033c7bd87f30efe020459489d1142a1ed459186bd1f1a383c43990351eb63eec15a81bd03ed3e362b682cf019e3dec04089d113a6294c50a88890aee15d459f90030d561ad43578b1d204604d418086971f1a0bd2811cb1d142a0b3c0678f7b167e000c489888913a23b5c2df8ff120460bec810c22120331a443354ff190c2000c0de822d204a409c17d88e3025e226400785f08103033c16785750aee33e46e189650102313c7f882b49ef702a405280a30b7e043440b89128fe70c5c06782cf0aea15dc6e18b2913a2285487387b516461fcc707887319f6410415a47f38aea15dc18b8dc3142a1fe440780cf059e15c47bd8301032a3eec3f988772042) (ReplayFast.packedGroup 6 0x131421680f71a8243dc88484ef1c5543de1b68efb062e0c6476b8faf07123ca65199001159503de708878101e6430c2628cf912da36fc77d82d112ca313c6878bc912d622ec1b9877d01ee0e2428d4f018f6a2bba07bc4ef2206010488090e31e29035616880f701aa1cf207bc2d11e5238ac07b873b12ca25b46278dbf17923d144204e2b9c5627f2420c77d0d761e0418b8319108103de1688781062e0c643be90f701ee38ac39e837312ca25ac4b68c3d189e22ec6df8bc920421424881910720d23c0487f8477105e16dc3fa842308a20f3a883c781062e0c641808e771dc60aca87fcb59032e11dc2de4f2985a21e0418b83190efa132487b86bb0e7625944b68c4f1b7e2f247a2902109e63bec4f288419e521fbc73b8835200502fe02c80cd0ada02fc5468b2915fe274c529854f0a4221043bf87b516461abc58e8405200140660a684c4908315b457f854f0a4604ac2b88af114a228542ba8577062e1dec8738f03059e1ed4591884105fe0a3c7ad887510de379c5988f9d0e052106167854f14a2285452989d313a2210443a88771bce206c80c80cb032a041c66180dd159e13bc272501996b23f4c20990189fb32fe43ba4841859e03cc2a7852314a2285452989d313a2343c8108b591dae13bc2098acf17f201043ba86731fa6252c6be90fe817f01642538841017e2c02420cfd905a61cf44b28c4f1a1e2f244b58de7110e15c42ba85770ada01640668841144a27a45418a810a9e408429184ef025629f4883877f05f60bdc11d826f05fa2cfc045877516b221b433987b508ee0a443858a8aa20f27a451285750aee0c5c3bd808b10da1ed4545910588fa3216380870904860a42420cfd905a61cf44b28c4f1a1e2f244b6881b12d622ec42d85710aea15dc2b68059019a0dcc642877f10823b7c5008a3d0f6a2bf435a86bd1dae2be43fc8d6d11622b1468cc04107ae3da41ec484185a6313c6878bc9110e15b42a790210a4604ac17d82f705fa1dd442080a5014604341569004908315b42a785210a4615c4420869b15de1abc576840d12ad210613785710aea15dc25384ef1a321abc8848b3f10c208b40068011036e210268cd1031a3238463da8a109a3315d42bb8b3f22022d62642c37305a61cf44b28c4f1a1e2f244b68dbf12d622ec42d8de70ae215d42bb856d094e033418a877b1c22346476f8a01137e28fc87387b516b22bf4209847b17f232147e987090b7e1094145818f06920afc27284eb09de0e3c1e78ac49a330b4c6878bc90ada34648104e1185a61cf44b6881b014a01540518e11021a042c2a180c311f6202c0734d198a9e23ac3bd85710aea44144fe8a3b21ce1ed45ac8aef082611ec5fc8d190e0144162779105220e442601a802f1dfe27d2883c56d0a9e148c475877b0aea15dc8738fd316b219cc20991010eea28cc5fc51058ada153c29183170aea440c020910116b221ac8738293006607f2881c7b515994406079804108ee43fe1ec836d21eb1314861c14d01b1429e5cf90218a9e23ac25f84c10a461484060814d02660d9c21682b30136023417e84110d2e1dd27ecc5710ada016485390210ada033487a85710ada430c7ec90fd944243e67938a389fb315c42b6904f05a23c4c4b28c4f1cee2f244b58de7110e0dcc2b6852b0a4604ac2d885710aea15dc25390f90efe0bdc17d82fd04de1dd459f880510c21a6c7ec86af045a003487dc1bd01a60ad287cc56d190a43de3da8fd8a04315b4066902121eb3b7c879cf2714d140862b8856d2042429e53a8f2715e54086708856d0a9e148c290812b2041384605480a51c222892810c5710ada40845408f2714b940862b8856d2042413e4f28f2713f940861688f1312ca313c5e4896d1b7e24c444383730ae215d42bb856d20421dfc17b82fb05fa0c0413787750fde20d40bb869b1fb140862b885750aee15b418b877b21ce1fbc41a886107ee23ac3da8fd902ee0c0415882b305f206f406080c7045a13143e3864f085a260c2f680910cba40665fc8d189fb303dc347cf2715dd01660668059140a2c344e08a411386290c5428b0b15b20b4434787810efa0c5418c83170f6a2c246a0873b0d761ad4583896512c6439c6278c891e8a3eec5ac841317f2406406782b51fb214ac62c5019960a290c4e18a6b05ba40648078af6a033290450287f9101e2ba424d84d109aa232c1b080e51fef00342f8468f950a0b4456c80cd0d1e033c08983731e2625944b58c4f1bce0acc15a82fd0f6a2c247ec852b148227045028c590eea2c1c33986af0efe1c042228bee9fb33c4c4b58de712ca2fa41688a41138228146758d3b0972345c5748425083a0dd43808ac70d561ad47a78b048d1f03343478af69e9f18a4633468f94d62a141688ad91482281408983731e261a3c4b2896b0a56313c4438de71e9e1dfc4108f9705fa1ed458486af18b22c1a7cbc2b305ee0bd4064816f1f2d3d3e295856d1486270c52089c1140a1ed45848bef0af2429c5744befa1ce321420f8b588d1f29ac2b68a8505a22b6452189c314822704502811306e63c4c7f5896512d6258c4438b6b19121ed4584868f0efe208435586af0d7a2c1c5f7816f0af60bec57482210ce219ac84187651cbe148a5f7c88717d207dc59f87ef00062424097857d05f6126c0db88ca8d1f29ac52189c31482))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4182414cb2301e629444e8808503263b64346c5bd08f61f3a29dcb230a9e23ac35586af0d1a2c7223bcb2314a2285452989d1094e0c6418b8ed90f9e104c2138bf91fa61dd43578691163905262a784f3097e23ac07684e706ca00f205fc989187a3c4a02cc0cd00b202fc5868b0b08ee15b47158a6b0292066e7938ede829329ac2b68a8505a22c340a484f3214d05265428ae914d615b458682d11e26259462790210a122b1c4b18c8912d62dac0a48b050736066c5f187b51611066e18a877b1c8a184c16e8e38829315b4586854f0a4604ac53582d113860dcc789896512d6258c62788871bce40842848ac702921dfc17b86ab05fa27ec3ba8b070d361abc5844149989e15e42bd856d161a153c291812b0a420fdc1688a43138629044e08a05094e0c5c3bd90e70fde237441a87b503362c247b48b071f5214ec5ac830102920ac406080c7037a13143e3836d094217b41c988289f5311e433b87009ed3153c29089fb080a199c7ec4e2b8ada38ac57b4ecf8082330c08580c301cd38ae079854f0a42148c86184c506ce250223bc0cd0f021df418a86ab0f6a2c246a086b508ee2c1a690c319062e1fe440790e7100613545bfc3611fee1ff223bcb05138611dc4fd8af681ab0f5c7b48fae817f016405f80d516fe2ca264bc4bf06fa24e24adc54f201e27ec4ad89f296ff1df406687810f6a2c8c35a8b151a822c744e986ab062a11dc57f89fb8a9e148420689f288ef1ed434685a308ee27ca346ceb513e5035605f8059094e033406a8a8f0f822dfc53a82dd0d1a3c9c64b8af28d1b29d454789d70f020c544fd8a7514ae275c3be86ab0f020c542538c9715e642dc80785510a3e2c5c34686bf163d325e1688a5514321e0418b83190efa1cf41b9896512c625b46278c891b7e441c6908197105e202c85187f496ff035406687c1017e01645bf8b01151e0b4467c8965189e343c4b68dbf12d622ec42d83730f020c5c18c8e2b15e6313c54782d10efa129c7678b171762325c7df8fc09d9f2a3c16889d70d56129c7678b1f1d9a3efc7d44e2b951e0b4467c8965189e343c253896d1b7e0dcc6908963191225ac45d885b13aa295450c8781062e0c643be8e2b05a2313c52b89d513ae295450c86ab1f722c7c36290e70c4a186c1c784d901ea408c8864fb993e6103429085510d192dfe06a8b7f16013ece02083d496ff035454782d119f225946278d0f12da36fc4b588bb10b60dcc05f80cd0f82275452a8a190efa1e0418b831900b2129c5bf85990b2a38ac52b89d70d56189430e81dd1f893b3e4f9840d076e1c7430d4b7f81aa2a3c67c8965189e03cc05f80cd0f821df45bf80589c572c5c5d886bf21ce1fbc58f8b59106a1a247d98fbf0bfd2dfe16889d70d5638ac58f8ecd1d9e2dfa766c0c1056a06ec7dc4e2b93ae26144a7840d1d9a03de861852681ab02fc02c80d501ed27ee83485a292b73b2c20685ab1083061429340f7819a1e043da8a8b1a822a243be86b5150e1aac18a80f71506153c290840d120103de3da80f70b46240423bcecb076e16a4311809902fe0af44fd83490ece256a07bc54f1416240206ac059017e1e0418a80cd05a2035407b84770e7625944b68c4f1b7e2f247a28e2b0b46437c4204f9f9dae3e7a86fc99513ca0b74834c4f321bd38ae168873b12ca313c7a28bc912da36fc3c083150a9e23ac42089e51c560b7485b4477819a016405f80d501ee11dc8854e11832e1fbc41a44778f023844168831706323c4c4b2896312da30f46278c891b7e2f248838efb20d211dc3f78835032e3c062de841f0b7111de3be843f08a231540cb882f1016200c7808599221d03de07b8e1108ee442a331c04121c511de3c08cf912da36fc77d82d112ca313c6878bc912d622ec1b9877d0cc616642ca910f21ce2d64888910308ee444e7d784230b6d44462a79000a21f1aac5d887b5149e2c4c00c83b7002e3ca60ee86228cc7153c67c896d1b7e258c6448965189e0b443c0877d1e02198c22886c518aa136407a82b305fa1ed462c8b1a8cc73c042a78cf912da36fc77d82d112ca313c6878bc912d622ec1b980f321ce2d6433191030a3611dc25f8eb786da3eba331d0e70a9e0b4467c8965189e2f244b18c89126203cc1c484c50182430c15982b50a4e0bf417781bd07ee1dd462c910d0ce61a6c26a8b1b0e66198a07bc2d119f225946278d0f179225b46df881b12c632244b588bb1bce0dcc3be86ab0f02350435d86b51d6e168c07b91091e9e282275bc54f1d6e44248008e2a9d6f153c4758efb189e343c18b831921ce3b5c5ac85b70826108c2138faf0e163adc794900189de41d275bcefb189e343c8738b590826153c4758eb717f2443c88880c12001444662782b5037a07c48868108a21f3164576510d81be1f1c25088cb21ef0d8426850019df6439c5ac84130a9e23ac87b84c481ab02fc02c80cd01aa400488582d1221a1cec4b2896d189e36fc5e48f4510833bec420510d93ca3c9c7155001819a4004885c7b515f944063028ba6a0030b4467c8965189e343c5e4896d1b7e25ac45d83730efa1e046a086bb0d6a03dc8848e2b1ada282207bcefb062e0c6476b90e70b6e2d642958413137e28fc8008afa81ab0b443c0854f11d6148429180d501e633e41b9896512d625b462788bb1b7e2f2468790212186) (ReplayFast.packedGroup 6 0x319652a8a19062e0c6476b86bb0d6a439c58b8b5912e2444c5684b6f8a0e41d205fcb6f017e15b42b887b114ea2e5680d8af296df02fc2b68571131f03cc3d88af309e2138c44a855101b2130c1b2894e912b3324420d0c30a4503e622f8410817f1df435580bf0a9a1d1c2a8854f13ae01dc3dd8b251a823eb205fc77d0d561eec3d88b251a822c7c505894e81032104290405980b202fc5468081059a0b3c07c8ae1161614bc6d9897f1b7e25d45ed8b3112f635bc4398e0f060622543c0877f05ee0bd4410857704de3d3244aca7314a228544e88b0b06320c5c8188ee319ea0adc259904121cd03e605f80f915fd16d634485f881f302fc546805901022c2c1678f03094e0b3418180f91312261c4398c8b1822221c6d98e7f0a5614cc2da8f8f21760bda2dac0bf00b22a3404080f9130e304458584a7211103e605f8a8d00b203343ab808116160b3c78187c1060603e46d9897b12ea25fc4398b311b7e1e0418b83190efa294450a8a5313a63b8c67a85b9056e439c3fa81bb037a06fc430882f032e04d409b82f9045a1afc7d28b1481f302fc02c8a8d01020b3c53982cd0a5642bc5788b0b0a6a14cc7818781062e0c643be84a714a228544e8830320c642d44398d7d191620145ac81bf056e41fc84e408196162a34181808101f22b842978db312ea2cc45ed82f705ea1dfc2da878081032c2c546808115fd040e3e390e6817f016405f8a051382290454282d102062b645b7903d06320c5c81b4103894e0b4485c40bf80b202fc1688103207229fa2dac26f20a1040e05f82d100b22a0c65182d1218a0b4c1668781062e0c6418a84a718c902fe1fe8059017e27a44d28a250b6a1e0441085770e763f1c1818965182236cc3ae853319fd02fe02c8391017e03e408143918a5e33ba082cc131b6503e644a9029072102fe02c808121ba1cec4de8a3d01f1020625383911f8e129c1c8907c80b301644c48c3d01023c8c542408180b226246b780cd017e328c5468b2915c2263c16682cf14e61ed464b8571010240c45ca8af1020a3b947e04c9796462b8464b8a7315fe2c8c58a86b5142a294c4e989d1131235bc6458fc115e2126c2688f3307362c745678ef50d2214ac62c8bf9070e10142ff8fbf92ba19ba64bcaff0c0629cc7728af115c226247078c971f7314c40688d3a9dcb294c4e98fb92136403a64bca7315c2294450a89d1151a26346df8987110e2624645887315e2126c2688fcd11960d8406e8c6f192e000c05c8ed905fe06fc17c82b704462d8a76ccf4713f531be1e2847d142e145463785bc931f01646518aff019a016405f8ca3151a2ca4570898910e63d6c7dd87b516463b942bb8ed914e615c4578856d1ade2e544c781051f823ee607684eb076e24e276cca51142a27444c58de7131221cc70780cf1db20ad458a81bb10521ad41b68e731fa53b965468ae10f6a2c8c4c488731f7635bc7728b150d6a3ee45398fc11f7e2bc27e0c2dd162a03b47e085e7163a1a4449c8b5312ba17ec2ff837f0c993f06529860b0c1a0e3c0e484eb21360b2a7dfc98910e63eec7dc8f5b14a228544e8898d1b7e261c4438c8b093613447e68f33073e27ec58e852b0a5a3d1c62c8d0721ce0bf440f80b905ed3ee65288a1513a226346df898910e6383c06782b3056a0bf44148f6919f63ccc2958c5916393da668b84a908f616da772ca8d15c21ed4591898910e63eec76c8a7315c22a344c488731f763d6c5288a5313a627444c68dbf19163b9450b8acf1ae611f42958f470b7a20c40cb816102ca0b747e68af1201e409c18f8e5f0a46165465e4ee594e6180c4c488731f763d6c5288a1513a20f147958af11312322c4c3849b09a23bd44658f4706c2325e41888af192e0e8a76cca51142a27444c58de7131221cc70780cf056a06ec414836d0bfa17fc31486730d222b3c7af8b1c905312e425a84778a5a345a05fc059131235f443980cd08ee15b42b880bf151a2ca457f8af10a9e3c0c29187b501e60b3c8618b2320421314277836d159e1f3e23e8fae817f01644c48c3d105201644c48c3d19f211dc2b8856d10e602fc8628a5d15062a04279902088ef11dc3e78afe9c8b189434d85fa9c7319cc7f24e2b89e60b7407690690672049a64bc98d1b7e2624645808720a927ee2dc85b702ca065c23d8ee490533c4c54747cf88ee2a0c05fc0bf00b111de02c8989187a11dc547853b9e262ca223bc0cd00b2328c54687b5164611dc539854f131a36fc4c58de7131235bc0a48af10a762c5435a87cf12862b3c23e839b0e1207a430947cf94e6294450a89d1094e250c567847d073626244398f5b131a36fc4c58de7191620a44fd85bd02ca136229dca5113a22a342538b230a76325c567847d1ae61c24380828f084e358c3e74c978a9e325a6b1c47d1ae605042de4c978a12325a4fdcfd321ca256e21387ce8a770b740a48a530a9e23ac35586af0a762c741908f691d9616aa414c98d1b7e262443983011cee358c159453b94a6153c47586ab0d5e256c58e4477819a0164651898d1b7e262c6f3898910e6261c3da8b23151a153c47588870a762c5435a84768a772a342a788eb110e14ec23bcb23059e3d6c68780f314a2285452989d1094e20a423b453b9646294c2a788eb0d5e14ec7b48b1c88ef11dc7e986730eea0bf45fc82f70826)) (q (ReplayFast.packedGroup 6 0x1e046a0877d0d761ad45ca8c8b0d560c5c18c8fab0a161d0c5108a6d0fde204430d9029871e200a7d5c7511f56189c5224fab862e0c6418a87ef1022200c1c787511aaa189c588896113ed2e563be86bb0f020c5c18c8303122625ec73f875d0dfa284e77d8e110b7925e63be86ab0f020c5452789cf14e225e45778f27216e403c58986bf130a2c6a4bcca710a161d443c0831706320c544bc8acd172a29c452689cd122625ec472909f1aca36cc5ac852b046e130425f80d70716284a4bcc50b18e5181e02c80cd0f76129c05f8303059e423c3038989130e26344398c11110e36fc5cb8bc905663d6c6d988d30eba06f406080c30a5614cc18c831719923bec8308d0705f2217c848822d119619d45088aef094241ca303c059019a1eec05f877d12f2181c50889fd0d6a0b7c27885431411181e02c80bf019a1eec4bc877d0c0e1ad435d8d41059e1e0425382df1e46205c43990951116291451c8f8589e2150a303c77d0f020b3c18189cd149a0b7c63a8acd0082181c4398d7d172e0acc87181bd0186439c3e3898f06de3e124bcc2df18ea25e401a803114223d5626c88f5117644224bcc2cf0f021df463a86ab094e25e46a086bb0d6a3c8c40b88731afa425444580a9014629145188f4da1de3c6a445c2cf172e06f47ad830305660c5c18c908f21ce3b5c4c78fc30a663d544454f23862e0c64167908f0606244c4bd8efb1b661d743fa905d0a661a0443b8d07103642524bcc2cf0f021df463a86ab062a0c0c4e68a4d159a01047918f4d10e635f46458979172e0acc58981bb037a030c78d85fd071e0db426890cf0942040a7a6ca4d139a181a791ca4d139a1e0418a877d0c0e2e564bc8b7f8c4e2c4a303c88912f641dc43a886f10b622ec8718606817f016406680bf0f622a3a05fc059019a02fc3d88ae316021eec59289d514aa28645bf89891c1e205c4398d7d1e4615c4579908515a211f45ca82cf019e343c7d78cc3056a0dd42d98d1719f53c8e4c68dbf1316379c4c388871312322c4ea8a5514323c8c53a82eb1e9a3f0450b8ad108fa35cc7b987090b7a14c4146828f031e2d6484f81651f9a3fbc5794f4d94aa286435586bb0d7a1abc35a8b1f162e3d348148ad108fa35cc2de85311c22058c17d82211f5619c2814c63319fe186c5799027871e3fde24d84d09e9b1ad458b86bd0d761aac52a8a1906321fd44178ff71f4a2b42791c98b1bce26244398e0f13aa295450c82cf019e343c15a81bb10520db42ff85fd0ce618fc3138ad1162e325e23e86b50e012dfe5bf8c97172b2e5453a4c978ae22bcc2ba85770f762c944ea8a551432325c3bf86ab0d7a1abc35a8b3f0fa62c5c4598cff15a211f47a688b7189e221c7914f4d80823d3267fc63318cd325e2b88af30aea15dc3dd8b2513aa295450c83170ef6439c16f8d7915a211f467f4b7f8f762c9452b89d513ae295450c87810efa350418a8319062e0b7c35586bb0d6a2cfc3f78b17106a3fdc5688c9714ea403c579849b1f4a244c64588cf1f9a2dfc2684ff78c663fc630d83ab129d3fbe07684ff024d25a628989689b1303b427f8d889fb3144c3198fc785ca1d427e0c2e51f5b144c6394fa588fa16f46b181969f3f406c5774f9b88fa1c227a6cfaf07ae0dc41d24f23819e0b3c7dd8f5b1fe20ad2772c7650a4133fe772847d019e0b3c489894b0e120a3c7a385bf032a3fbc5ac88b719fd325e23e8041059e1df435d90e7192e3b964398d7d131e33fe1ba8fae992f11f4489894b1ae63d1c14781ff0e152dce27d8b42817f02fc64b8b00931f0b3c6878f5b16b1256e0c98b5a817f016406680bf192e33fc4c48987131626344398d7d1bce36fc3dd898f14ea0bac592888713aa29542538b9516e63c8c63a8ad108fa35cc380895b0602432a5b9c50b1f361d424c7c2cf1a1e3d6c5b98b2513aa295425382df1dca13c42838af3131e2b42772c7511dca14ac63a8ad1008211f46b983d70ada15c41c784e315e53b9625f836d0c7e1f3c5684b73964a1aac35786b5163e2c5c59289d705be25c44f98ad1081a010423e8faf16e60f5a67fcc6b15e613c43c0856d09c61dfc67f87bb164933fe35a8b17076e253a64bc0590f6203324c7c57108fa35cc4ad87008a87189c3a840bf80b2033418a8319062e02fc4c4898b131a21cc6f38dbf131e0b3416787b114ea1eec5928543192e2e562b685711729325e64b82cd19fe0c0415b81451f3d325e16681ef192d33fe1668f23059e29d428589d514aa286467f8ee49e470a3c64bcc970e113b961678a750a16275452a8a19059a3b5c38485bb051607bc0c7834905fa0adc63a80c1142e04a267fc4a70a563b9426080c118c9150e4ea8a551432129c3bd86bb0d6a33fc8738b1700ba018446e89710a8635cc5684c6585fe42824c7c0cd00b202fc4c68dbf1316379c4c38887131235f443987b10f760b7c5928c650ada15c4579898f1e4e29d2632ca5514323d6c5e4831706320c542538c6519fe3c8c7a6830105663e7e09e85bb192f11f464b4f4d9eb62f2476b8f9f1fa61c242dd88310516063c5ac83490cee0bf415982b1037a3f0a791cf5b179239dc772c95b1fa533fe52a8a19062e0c6435d86b521ce1fd458b882f12e22b446b190fe98cb295450c8f5b17920c5c18c84a71a1e3b5c6328fd312b616da64bcc7515a1) (ReplayFast.packedGroup 6 0x222a503c2cf211e1dec2ba85330a5e16c44da8b7f15bd25a650382df18f230944ba8bdb0efa25fc6df8969184a25fc6df8df712ea2f6c3be897b191621cc18b831918e601746328ee3062a14bc4938a37136e2b7c53286bb0d6a439c56d8805201e034c8598ad498e730944bf8dbf1bee25d45ed877d060625ec43989ff1afa383c6398e2b1dfe017c06882b703e606f47918f8119ea439a7c0ce0f114640944678f81096d3c8e87184b3204a439a77fc30310e627fc18b8319212e38442dc4e2b95be29946b98fad158131ce29a8c7298f330944bf8dbf1bee25d45ed877d12f621cc7ad8c7912d327e44f28a110a5e1ad46b98a0912d227d26fbca350a5e3c8a63cc30310e60acc4ff91070efa0c5c18c8ee318e714cc2978f150d762b7a612c31706320c0c6d98e7f0eba14cc29789b5146a27e456f86811e2a1f4435d88350efa26346df9002940f0c5c18c8303059e423c503897b12ea21cc5988bdb172e0acc7ad877d037a033c51a89f915be350435d8fc321cd281e167908f062e0c0c6d9875d0a6614bc4da8a3513f22b7c33a86811e2a1fc435d88670efa26244c38873110e20ae5cb882b20a125e617288d38c721d421fcc6c9073237dc5d841378712130a005c4a109a1001e02c80bf019a1eec005856d000e3b7c57e90f3147a28044de85750aee0b3c84790870ef625e4873897b12fa21cc6f3898f1eb619fc7e940078f76001c1fc81370ae215d42bb856d06060b7c87e904f11a636cc4bd897510e62cc45ed82f705ea1dfc35e86af01161fbc4338825140e04bc02e8139045a06f415b4a07801a02d4632822c91a715c484c856d209e43f42ba8577060614ac29985350b62130406088d30efe26244c588731bce0acc15b89e783de1c22469c3030d7a1ad459f875111a61d744bd897512fe21cc5ed8dbf13fe319485848d38d0231e45ac41378ae215b409b43f98ae242642ba85770ada0c0c18a877b05be04dc87e904f07f236cc4bd897d10e6379c4ff8c5311a604d463986730cea279c84c8751171e138c07680ef1c5629bc09980d9078a189c61288c50985279e5768957140e279c5a94c738ae242642b6870108fa38ac7938c73158538ae5338d7914c5314e14786810e0527fe00f8021056d234e18b8b951e2a1a3e33f870087f30c542b88d550a5640c42d885350a6615b487e877b0aea439c78a89ff207904de3478a70800f15dc3dd8303059e423c09b83f9000e25ec4ba887316620acc5cb8f5b05ee0bd406181bd025e20944328bdb0efe1af4357822c87f30b3c847830311a636cc4bd897d12ea21cc6be8de7126a2cc45e482b3172e3d6c06181bd07f200d40178eff18a50fe63bd83170aee2e541fc8c61814e1c22469c77b059e423c07985710aea15b4181852b0a6616cc2d88c6111a62dfc44a89fc96ff439c78a898f13ff0a3c34088751bce1c1a469c8951471222e06181bd07f104de167908f01e615c42ba856d142227345268a4f139e2bbc84384f109c6439c1c782df0ea22254295854d0aa236cc06c807712f6130c11b8d7d06da0f745ac8fdd1599002e05f830300b2033400581371116234c5bf8989130e26346458c11110e36fc6d98e7f13fe14cc34089bd147a29a4683881f1f560bdc05c850b137e31d43a88a17158a189c7158af915ce0e6c26c4fab8a6628f44de8b591062280418c831720052dfe0058a0111161df435d878100b202fc00580cd026e234c5bf4f23815202942dd4ed78f020c645d387fd09b52dfe4bc897f1b7e0c5c18c8a3d18ea1fbc56288351f4925e66d98e7f13fe14cc34089bd147a3c52469c2eb14d1222e066805900161eec57e41378f760c0c167908f15fa04dc4c4898710e6322c60882b3179236cc06080c30a5614cc6648a01147a2b9c83984a121ee233a09bc4a70f021df46a086bb14020b3c791881710e6425409b46079b6636342db4137947a222a005c059019a1eec25380bf0606181c09b8989130e262c4c688731afa322c6b78c11110e379c6df8db31cfe1d74295853312f21a0416f88d3006a26444ee800b005e27943f6850b20ea22944fa837b08fa0f4a469c3030eba1a0433a86731b6614cc2958e7f094e2dfc46982f705ea42f426080c1056e00840f281ef037a3b5c35a86130c1a1c242f480a908ea11f43f688b10f9641bc1d04ed78a56130406082b7037a00843a88de51e5a1c226f2c2210d561af411688670fe219ac5244b7f86061d7434086751b6614ac47585331cfe0c5418c831716fe426481884c1172a030415982b703de1c2435d86b520712dfe18b831906062dfc26080c105660adc01081ef172a1c2435d86b51f552e560548ed696ff142c77d8de513422d624bcc9cd149a29c428582eb0982030463282b3056e1fc40f2893d0d0a34945bf8750826f1eec3c0877d062a0b7c09b8035132a277c018802f13ca284435a8a0912d2403c4fa89fd08fa0f5c26c8c89116904de16f8781062e0c6418a877d0f7625e46a086bb0d6a2e5484c8d8b1aaa40e44bd897512fe21cc5988dbf026e2884522900f147104de18b8319062a0c0c8738861208214d42dc805d027a04dc15b905185f206f411650419c2216e481ecd550a5614cc2609031018231945ac5039a1321d446aa83031b6639fc3ae852b0a661a0481886271ea140c64dc90b713412e5616f87bb12f2))) (q (q (ReplayFast.packedGroup 6 0x1662a79074800f033402c87bb000e033402c87b1161a0c0c5428a41140a2c2405f8bab15b238ac3c088210efe267c4ba8b3105ee3bfe0b78df6933f1abc58386ab06061d74339866b1e1a267a771c16f209538ae56c8303148227044c4898710e630444438db30eba0bdc17a8f8f0a6e14e4339867504422bdc3e887f1160e33fe412886716a619bc2028c2503760adc06484ab025e233c0428c73836e42425d5cc730ada2eac16682cf14d6142c79387511dbe33fc4ba8bdb1e1a1dfa67fcdb30a5641ac260832101ae31e609985229757129c5d54c73894e0c0c52089c114171e044c387d79822221c6d9875d1f1e0bdc33f813b10ad02fe0668059000e1ec45848b0d150a0b7c05f8ad90fae15b43bd8a0b14d631e44bd897d1bce31cc80d887315d228144e08a4115b2332470783031f5a314c56c849b1482281487389c1158e411c2588ce581a20dd478a4cc98a6e14e46298f1498e715b46394c798ada0c0c52089c1140a36cc3ae85370a721a0478a8c73a03615e45744a0b86320c0c52089c1140a0b3c445887710f2206c4c08db30eba14dc29c86810fda1f4478a880f106a15e40cc8ae91af23b3c56347d7800e2b6402c831706320c5406687b1161a0c0c5428a43138629044e08a05018e222c53587d712f625d45ed877d0d561aec35a87f9160a203c5058ae901da403c27f82cb1ee22502505cc8b15b2222c503d0291e3520ae181888b0a6e14e478a8c6501921ff47e647d786062a1456c8a0513822904063888b14d60c5c18c8db30eba14dc29c86810cea1fb478a880f0d761df44c489871316322c4438de708de3eb450b8ac708e61f5c3848ae903de03b427f82b7018204923ebc397100511be3f88867060620aa063c30310de21e45ed89810efa36cc3ae86bb0a6e14e43408f14817f033402c80070f620b7c18b8b09161a0c0c5428a41140a02fc2b6877b08de36cc4bd897d12ea21cc6be8d6f1bce2cc43eb8a6b0a163c743a88ae918a615e487380c710c227045028c750c4e2b1c582839b0c16184c2f485eb0bce07943e3822d056e02d417c40c798a60c641818a41138228141598b97037a31d43138ac7160a22541cd860b0c26031c2f48e5c8faf1dec1818a41138228141678e7905663d6c0608c75158e01043eb8f1508f21a3a3ebc579089e111457483d309e21f5a44ac3170632439c78a8fa91f8511be18a852b140e31d45638041059e1dec2538a4113822814863897b12fa21cc6f38e791eb6215c5f7846f084e1c0205fc059094e033400387b105be0c545848b0d06062a1452089c1017e26244c38873182236cc3ae852b0cfe1a0444a8a0794d6142c8354895859e088e73c8856817f1df435a8b050d563c3478d8f6506ca2502003c059019a02fc3ab8303000e28944f4822314fe14bc6d9897b12ea25fc707881710e6322c5988bdb1b7e225417b82f50f0220843bf816f04de15b459f8003150604ac53f85230a5210bc2b58135206a04ba44ac319062e1eec54588950ada15c4540901b14ba033c81f82b2912b1df46b986ab0d6a29f45438cff0c662a04307d0270c35088e00380bf00b20334111860f0f762a2a307c60f0f0231ac3bf856d15021ad427884e3150e0edc480460f9506269451283031312261c4398c11110e36cc73f875d05ee0bd47c7852b0a6619cc33a812b04421fb43e887f11512211c41288670cd6148c29384630c1e04bc00680b503820ada307c161010a16ac1168cc9035e3db2111c059000e02fc18180cd05be1eec545889514ba142c3078751044636cc4ba8bdb0efa1ad43138a86912b001c02c80cd0f762a2c16f8317063227a44d38a27144a02fc0798a070ada15d42b8877b15061fd4540886909e2138c3a888950a5615342a88db300ee03644be82370986379c14883dd0e1211f453e4a0795160b7c18182231b6625d44bf8bdb1b7e1df46b986b514fa25c4543422395160c5c18c831513d22694512852b0a6614d45418177130e262c6088de70eba1a0478a8b950fe21aec43682910e1105de54589a70efa35043558a89141627da003c0bf00b2033400381770f760c0c5038c790ada15dc2ba857119ca14bc6d9897517b61dfc63982231bef25d459882f504de0bdc4bd887313fe022c3f78b3f10ce209482c849f204a04bc0de905299cb281c63c85710ada423263cc3030f0226244c3898d10e630444438dbf13fe36cc73f875d05ee0bd47c78df70a6614bc493867304421fb456f88070cea2b745a9866f080a30940dd90be984b17ec2ff863f0719281e1818c250f02281c297888b16772cec6d94a07859e281c84789b513f2421a612c2cf140e423c1818989130e21cc608888713fe222c5cb8f5b1b661d7417b82f515be06f4299867512d31fc483088671ff5222e1678ce482ef1eec4b4856d0ae2222c612908d044605dc639c9e5203627f2111ca21203628e20bbc56d0ae231e41818db312f621cc4ff89751662383c2ba83170632439c3fc800318e60324068812f05f205dc11190250f96233c1ae84b082ef36cc181831901a215d418b87ef106a25ec43989ff12fe36fc0bb4c799f3e29c2639c9ff208d3096297908c91170c0c1678a07111627e429780cf1b662dfe59d82b2940f28d429780cf1ef5222e167908f0606281c6d9897b12fa25d44398935166227fc5cb82b31eb6) (ReplayFast.packedGroup 6 0x3eb450b8ad3063a2b9428581f310f226041d28db2863b2c3c23e8a7708262cac1818a59143a27642978db30c0e25ec4be897512fe383c6458de7166236fc2df818f02d23fbc57a849b0ade34ec46780d1063a38446fb8f1683e71eec59382cd059e29dc28587510c4e2c647d68ad3161e11f418183a51b66181c4bd856d1afa3c9c2568af501820e6c15b81f307ad0e962958656826f2a442098b2b060604dc43a8879117626046d9875d15222c3c2978ae50ce614ac3dd8b27074a29dc28586579c5612fa1d2c3a50e861f3c2fc43a58f9e12fa09bca9108262cac587813715ca14bc6d9897b06062a444458a77172e06ec32b856d074a383c15980c91f76296450e89d90962233c1b6835d0bfa41cc31f8f7c8caf2a442978db312f6383c7dd8f5b060625fc6df8c8b111629644ec87bb164e370c4fd8fcd15e904de3b38a9108262cac18182b3018204dc50b865698df36342df465788262cac5cb81bb06060acc060813715a6129c58787bb164e11f4256850b197e29dc2b9856f0082195c6d9897b1afa1f3c7bb46579cf20c0c15980c1026e2b4c52c8a1d13b214ac29984c5131e1f3c59f88b7117a0a3460889511a4e195c82f44ad961e12b42618db312f625fc6be8dbf0f9e16fc53b818f05d604a23b3c7671521221607f8db28ecf104c59587bb164e104c59583030566030409b8ad3161e11f42538a59143a2764303852b0a6614d4256850b197e131453b87cf018622d48398c89001512b629584c0826f141c09b4413961e0b441c88f6321b1038e00380cd165a1ec407143a58936406c57a40e3800e2cb406687b501c5066e741876681c7001c596819b01c62c3c5488b2b1e2625b46df896312d62dac45d885b1bce25944988c4f17d22b940898373019a104c2958765206a2a4459382d114b228744ec88850c9e0e942568d3c874b0b4452c8a1d13b20ad41d28ceb0972109468b4885952229644ec8b21095212b444c84b106ba0db42ff895d0cd61aac41487ed0fe2229449e83770d0e34a2414c47b084a1c02256c0cf14ee15b452c8a1d13b21ccc24d849d095a2bd4414888508fa11ec569901709fa2d0c58c488595ea29dc2b685bf02d2065c41788850b02113c229860b079e2c6456984fd168520a60de8d171eea11ec417882889530ad425c841783763f92209cb2d1522044c1b982d114b228744ec8c6f08262c8466a80c1019e032453b8417095234f644c84b10bde17b42f3836d0f962c642fc87ed0c523df266acd3d0565104e1688a5b14b228744ec89db18b20bf45fc82b10566104c0dd80c91a2e41cc2ff889906c20db41c384b11ff22b4a637cb271522296450e89d90ce61a4459083a50182033c0648a77082e12a444c85ef0bda1f1c3e588310fda11ec414c5bf02d2065a254c56d14b6276c24d8af51606420c290441789563b642f78898874b2c845938a59143a276415a81bb10520db41d284b30e66345c1ba841715a63e2c75e43a58a5a16c47a384a90fda1c0438588af1132229422986b30d5a07c42f68377167e0f5c2b983a481c7001c06687b501c51d9e2ff85fb0e2a18ec59b838c81c72c3c5488b2b15ca3c4c4b1896517d2313c4b58de712da206c6df8cd5110e044c1b982d114b6276c59380e31b8614ac6378b0305fa1d9c5fc82b1056606f40648a59143a27647868b21080a19bc293822102560be26e1ca7714b228744ec8d730b7216dc569818f08f613f416e80ed0246030415a8d17096531be62c8b21110e313c5f4811306e6296450e89d90eea19cc63780c91e1a17bc46584ab1b8635cc5694f0d9db216dc23d8d071eea1f0c2f688989db314b425587ed113238c62f687ca9b8738c453b4c6f82260dcc1688a59143a276415a81bb10520db47b4889919d6179c7a385fd163220c43148ad308fa16f438081970cb6059c0b182fa81c72c9c5878a9116562b94789896312ca2fa4627896b1bce25b440d8dbf19aa29dc644811306e60b4452d8a59143a27644ed8af51f9a03744fd8ed90a5614b441887ed01c62c843488c5905fa2fe419f82b118de06ec56983870bfd038e4528c891f9a126c44c85ed0bde1f2c06480e3096a3e941bb4cd582260dcc1688a59143a2764067888b056a0bf441487b5164e3da4676852b0a5a31643f68b21114a1dd444c86730bda0ddc23e8cc30e02064c35886b31b85066e0038b2d019a1ed40cd468d96e23c4a005c3930015066e0038b2d0d1a15b40038b2b15223c3453b8cd503353c360038b2b164e3c342a78b029e1b001c5878a9105a21cec4b588bb0f9e03cc2b684c52186148c581468d800e2cac596868d000e29dc5488b0319ab0b4439d8965189e296c4ed8f0d0a9e0bf45fc82b307163352786c54f14b6276c3ba86a50d4e01dc06b84c51c570e0c490468d800e2c3c5958a9105a22c9c39d896b117625946278b2d019a1f3c34682fd0ed20acc66ac0c109891a360038a91164e2cac168873b12d622ec4b28c4f1a1e3d144b68dbf1bce1a325d5c4ef097d1a365878a9116561f3c0798b2d094e0b4452c89d91606153c25f84c518b21dd406090c3164219cc35282b50a46149c0dd846108220d542fe8bab03261a342dc4bab9522296450e89d9161e3f4c35886b30d5a1f4c3f78b19115622cc41a862919aa146a3e7c36d07121f3c569499f931e2cfa05fc54f0981)) (q (ReplayFast.packedGroup 6 0x28a44f689a9132625f44bf8de71b7e358c6b28f150d02265e147870a93270c5c18c89ed14521aec3fc880f0fea1ad454f86ab135218243b38d7d1916281c3fdc6b5153e1aac23e80411e991d9e48988e51aca341a304c305095b1a043ae42f1952a0bc43c08989131a36fc16f8c751f5a2a5c52f852f0b720c746bc8a98863b322c7078b3d1f990bc651489ed13520c6418b82df05e21df44c3898b131a30446f38dbf18a60c742978c75152d0c763af8307205d0bc64d586ab0d6a2a7c319861d0c360eac01d42d7931226347078c8b1b7e34ec8708fcc84e736343ad40c580b21d5c0718aa9153a29e40668aa50f821bec062831d0ada15dc2ba857115320bc454a873912c62f6c3bf873912c62f6c4b588bb10b62594608857115322a6c2ba85770ada28a44f689a904e61afc3658b3f0fea237c43482d7095a297c7938a970a5e1d7c3ad8305060e1fea256c2d5008207f430483d507ae10742d8875f0eb60c143424273945227b454f8273095a297a139c2d500820e94134827303f90e963fa87f910d2213c16b8f5885e32a9454e899712ca258c6088bdb0efe28a44f689a914f21d9c54f86cb074a2a5c297875f0eb60c1418387fb05aa0bc21d2c4ef09c60ea448d431d818a2e1c3c040c58df62a9451489ed153a29e418c8317063a15b42ba85710ef62a6c87387f50ff22a644228869109e265c4b2896b17d2304442d8b6b074a297c16a80c5152a010416b8ed51eb216cc0e183051003091c3ae42d78526090c182875c818b29e416a8a2913da26a43b38a9f0b66200454b852f05ae0312400c4ef09c60e3c30585e7154218ec3448c7e8ecf28ac3178cd112350c7618b8319062a1bec5528a2913da28ac4d489ab153a29e418e83c5142e1ce44b2896312da30f46088bdb1b7e23946e4877d1aca14ac29786ab152e1d9c52f90b105ba08dc18290b70eba2a64339867d154219ac4ae85fb1da2189406b81a510011d9e4d48a290e7225b46df89ed187a23944b18bdb12ca30446e4852f152e14ac6b2877d191225ac45d885b189e0c6402086631e32439c3b38a9911460e6c26883d509420dea18eca79132e258c5ed877d152a2a9451489ed13522a7418e82d514be1ce44b2896d187a30446df88e51b9214ac2978943152d1d9e39c896512da30f46088dbf11ca37242998766863b2a5418b8319062a1bec5528a2913da2a7439d896b12c6216c644831d14be0b744c986c90fea1fe43f08869101e01145ab8bab83fa07ec11f829296af297c0e48609059603b44018a9893272a5454f86ab13563b1c1d589f2863b1cec4b68dbf12ca304461e8a2913da26a44728dc90a6614bc54b831d0d923c54182875d0ce61f3e31d8c7e863b26a4514873b12da36fc4f68c3d11ca25946088dc90a66258c644896b10b61aac18b86fb153e18bc3b38c5508a20c74633861d1532072426c80fb03f608fc5ab4767862e0c643e98f15128a0c1436686578cfa1d7218ec6ab18aa1144633861d1532072426c80fb03f9016607180cd154e1ec402c42f39bd61dfa06acd7d01a907ce07284d480b3038c5538aa9019a01640f98aa5153a2a5c53c873912c62f6c4b58b6b117628a44f689a90f6a2a8c179856d0ae22a6c54c831d14be0e943bf86b5153e12b607684ad077213aa256ca2b13560b74807832113250e962b68a2b13560c543bd82dd01da403c27582cb153e0e3c61d431d953a11f41e280f30082147473583d685e711f439c896d1b7e258c5ed896b10b6379c7b98d730f021df429883a50d763c541478ed5048e1c2a0f9c0e3154a2a745538059152e29e455480cd152a07cc16682d50f6a297c551873912c632245ed831d14be28a44f68a2b13561e043be831506320c5c35a86bb153e1fe454d900f101e2a647e6880301ca003c5d341f381c62a545528a9d154e2aa4066873d12c62f6c0f98a5f0f6a2a8c179831d8ada15c418e42f385e62a5218ecfff153107ce0718aa5153a2a9c02c8a97152a2aa40668aa70f6a2a8c18e8a9b0ae22a642ba85770ada29e439e896317b625ac5b58de712ca2fa451489ed145626a44d581f30efe0c5c1fe8a9f0b66031411b8b5d095a14822d9c5eb039a1832256ca2b13560a3c38186730cf21dd4550840517f10ff61d886290c3e0b1c27541f38d561abc0f9431d8e7a258c5ed82f38efa350435581f38d6a2a8454f81498d2218a44f0405981c62a9454e8a79155203340a482d50f6a297c5518059152a11f40f982f31b0107ce071873912da36fc4b18bdb14be27b454e8aa907fa0e9202cc50900b22a6a0a4c0e3154a2aa454e8a79019a0c740f98a95095a297c3da8aa31b0215c454d8149153112b654e873d12d622ec07987b5154611f46c08faf0ada0db454d854f082743d429141f383e6153c54d431d81c62a9455489ed153a29e4066852b063a297c0f98a950e7a258c4b68bdb1b7e0ff43da8aa308fa0e921fec0e3153a0bcc55443a58f021df42de8319062e1aec0a08a1283e72a9454e83fd03e50c7629584a7155228a44f68a9d0e7a25ac4b1896d11762f6c40d81f3152a01043da8aa308fa0f5c7d7835706da108c1bd88a3098a030408685b30f021df433190e683e70e245d58a990ae21df43da8aa31a821ad45508a9f0d2204de3148c7e81c7033400380e31522104c59581370f762c9c1678a77059a) (ReplayFast.packedGroup 6 0xc5c35586b50d761fe459f8b170fca213c06a8a75008a06a416e901f1eb134f62a485830bbd0e8e06683a31d053356180905287470f14168873b12ca25ac4b1885b19122f6c3be8d410d561ad435d8e2b19aa0e8c69e8f4f138e291c5888ecf976a3af6188895890a70bf41a643a38f020c5c18c849b119613441b083a3174e22cc05180a710a63d62741cfa115fd38ae7928c37871218a47b2414996462c941688c37139e293c18a814914e206a428782dd069a0c3c5fc8def091617920a4ccaf189e0522657c2d117f5052616883c517d238ac5778c4d05a2343c7ad8a4d139a28440a490e71e2a32bc56f80cf056a06f4812881919d5052635586c90d8a2c4c0a48b1a9c570c645268f1312c632245ed877d140e134446583612201281e4e78a4f09362b7c61c8afc933f0334503899e9bd70bf462c4dc389f23c7259ec62303ba1a44335895d046217fc03a824f166e31642ac838c933f285c3db8b29164a133629d8ad112ca25ac4b1896d189e379c45d8c8917b6206c266899f14ea06a459e8af31a9b13e46b54b3d94ea06a42b682d1189e3d6c4438be9164a2b444ea8a55143215ec2bc8b01167a1dfc5f186af0d7a2c7c3f78b3f104a2d0c571849b1f76232c5ac847906ea0f3c25a8393019217c409781b705f52d0e28285450a421774205840509292cf65808a75035215b462789d514aa28642d783150ef6020c57182dd0a0a151409485dd018211b45a182b2933f0b447ad89d514aa28642d780411a1e2d9c5798d21167a1dfc35e899f15c6033c66181690fde20d40cc499f808215b427684e309ca0e3c06e83d7021611e40b4899e9a43241422783d696cf343c0208f5b0af615e459e877f0d7a1fbc59f8835131e066423c8d4d02152cf63bd8f1508f21c042128fae899b14ec4b6881b12c62f6c644896b1176216c4b28ad1164a2ca44ea8a551432285c2d787810efa350418c83170d561ad435d87ef167e204441a81b514ea06a416e84cd15e613e45b344cd94ea2c5c52a831714320c643f78811163e285c401838f0c4607742668ae30936348446544cd94ae275c282812701d2253c7e283831c8d06d662782d10082343c4c7819908f2042c76783d7221a13340de88cb036a07ea503c0cd167a281a080c7f9200e040269ecaed02922baa66acadd02922b6a657c4f518ab156483a4c3b8a02408259ec56d0f6e2ca4592853b12ca25ac4b18be9189e221c42d8c8917b6209e59e88210efe1aac35786b50d7a2c5c4138a750a1e30ec57983b101da13a261dca750a1e275452a8a19078a15ec3fc8b010fca011461d8101967e21840018f4505a2126c7dd8f9711322d6477082ad019207ec09781b50201209e41382d11a1e275452a8a190b5e15ec3e98b3f1206263c62a8423185214fa59ecde70ada2cf453a850f195e3c745794caf94ea143c6278f4505a2275452a8a190b5e2c040418c3a96871c2417e828b0691020e2bc8c4f17d23eec5f7903501052cf63bd83170632313c7a28b6b1bce2fa41688a5713aa295450c85af01e6343c0258b3d162e2d0c5f787d3121a15f462acb0119fa2b8c5abc501170d2d0e4828579089e2c043848af30c2613d40f18b87056a033c5714b3d85a2343c3bd8f4513aa295450c856d16862fbc78a8629167a2c045ab850119fa2b8a5abcb570e0210946a28c3b95c62e1e2a2907496af11b420e83f5071235145714b438ada15e459ecaf309ea2d0a503ca07131230f43db853a940f1df435587b7164a1ad458b86291fe103564ea8a190c52187430d81c9071e0354413cf4f15e5035662782d109a21364399910d037a209c17782b0819b033406287bb01a927be1cd895b8c161ccc26847fb8c5a1d4206ac0c500b2038c5548a2913da26a454e8a79019a2a8c06a85770aea15c454c9085152a11f43fd82f30fea1f4c17888b312f625d46be8bdb0efe1ad468c901d14bd0bce35e828d05e51fee23e8571153215d42bb856d145227b44d483170ef61fd480d8a5f00820bc44bd897d1afa379c7d783d70e020db41c7867309c61d0c2fc42f18c12049468381f58a6619fc3ad41258a6a0c1c3af40d580b2038c55180c515522a7453c82f1078a11f450b80d50f0226244c3898b131a21cc6be8c111bce36fc30481250e121c044d48a290cfe281c52f847d1ac635cc3f6852b0a5e1d644528a971d02142c0fa89ee824b2a8c3c08987182218244c68dbf1312322c54e82f108fa28a44f689a90d561af435a86bb153e04942dd8a5f05d6297c2de818f1fdd16ee23e8d731aca16f429a895a824b11f451489ed13522a646b18d731aca16f4683852f031e1fd454b819302ca297c26c82eb0a160e3c09382c70c4503560718aa914f22a7402c80c515460bc41e28a1708fa28a44f689a913560c5416f80d50efa26244c3898b131a35f46088de71b7e1824380867f0ff62a645038a5f09fe03b47f78125031e06942dd80db0a5632ba503c47d00823ebc6b983d706ae14d4297899386f622943f647fb862e0c646b18f1516b2434c020909e81ab038c554831706320c5453c8a9d00b2031455182f1078a285c23e8a2913da28ac4d586b50d762a7c3e988b313262a645038a5f00821fec06a897a940f0b7c27f80ed201e3fbc0929069034a036a3fdc609062e27b451483190d761fd44d487fb1afa1d9a4c9c6bb08fa)))) (q (q (q (ReplayFast.packedGroup 6 0x3d6c18182b31792439c7c088f112ca1cec5708fbb10563f0c6d9888d13013e0618182b31822221c6d98e771f853dfe181886f10f22cc45ed898112de1e043be8d411b661d74304873b0d561aec58e86730cfe274450a8a511e2a04ec804410586060acc0608f4d020a3dfc3c04105820a3dfe7d88988820b1df46a086bb02091a3605180a714a21cec5e781fc820b2e5c0de8f5b06060acc57f868d0e7639dc082468d862e0c6457f8a01147a1cec8738965110e3f0a1d1cb2305a20e8c577868d15be2e7c16883030566222c0608a711efb06a47b5c2dd1ed51a3616883030d1a0acc06084c119df14ac67743a385a22934508830307462b7c24d8f1312ca258c6278c8917b60acc4458fcd216613443c090930ef90e8e16883030d1a0acc0608f4d15f90356066804501aa2a3c51389a70f5e0e8a76ccbf111b1081e0d485de81ab0114066820701aa2c9476c8ba685e72cfc87382f29e9b15142604ed993aa295450c85af0a22140c27b850d14ea2b8c5798ad11e2e033c2bd857913123db459f87ef106a3b6443b8bf1103633f4661814103313b6606782cf1f76263c0cc847906ea330c7bf8fae81ab03545d385110f7a3d341678ed89e9b288c4d18cc514d13b665d384f70f7a3b645d3850d0a0614443de856d0af23d3479286af119a189c7c0892516d6313c4c58f7d0efd3e067c08cc5138e30b44d94f81958a30b457c4f7d9c563c947be8549198a1dc44d189b705fa222a7becbc91eb629a45628ad714022be4687849b019e179c1cd8f15056a11e48084d319efa34c457d4f7d9d9e1dc47a1c549137d03563de80d49e2f010424d80cf059e383c40b8873119e12d408482b51a1e3d6c1ba835d01be2d3a4cfc36908be0eea2afc55f0ee1081e02280cd133e081c3de8bc70a0613dc5718f4315e53a0e7e78c8b09363f3446780df0bde1f2a5d3c7bd178d081e3de8ba71d0626244398f170e8e34f42888503144628dc103888a9e2f1ef478b8bc709ee3b6278bc9891ef635bc26e87bd0b5e2f1c28885031e4a1abc78b8f330bce34b424d839b15813c5e4c58de718c226246458873102e2b244e28a6d15b63ea41678f169ef71ef479a4f17819e343c4c78fcd198620c407081989d073cd45034ba78f7a3c5c34887470ed9281e3be8d410d6a2c424cfc7bd164a267c57789cf89ee2f1a4cfc7bd140e273c5278ecf16363ccc79a8b1289bb1ef4266c50d178d01160228a8f019a1edc4d38a270747331454141b586322e9a022c045142e267c06683a3036a133459441b5819a06d426e8e829eef0bbc3bf4f619bce1c0226eca171ec213726a6c0cf198513762b68f7105a21cec4b18bdb1eda2594627896b11763c94357877f063213747bb8ed91a9a15246628771136e020c17e888b13453dde2b68f71136633145624c61815231826a6c5af1db238ac500808314d203f40208d2089bb129c26e89bb09da353226ec56d1ee2331426e8ae69ee7030428284c09ee302b4058879b0bc13db618b8cd98d7a1dfa26ec4ed09ba3364611c6a518453da65328f6383520b741a64f618ada3d34168873b12ca313c5e4896d1036258c5ed896b1176379c2d78e2b1e4a1abc7b085491fea33143b689b30ce61c045b3846d134606a42f04f6185a21cec4b18bdb0ada3d3479286af0efe38ac2bc8965189e3d145e4896d103625ac45d8de70b5e2b145008fa91e2a2d9c0898a6915ae06a428285590bbd3d3605680b1147e15242f04f259e2e2bec4e58cc4836b03340da8e829e470b3c0418a72967b22f443b482782ca066226ec5591ec106d650b82d10e76258c5ed877d0d561ad441381b51e463c5c05680b10f3628ec52385e109ba2cf2791cd3d1e2d3c661ba83ce9e2f3b3c3488f0d80523f820dac2d10e76258c5ed877d0d761e0418b83191a8225946278bc912da206c644896b1176216c2d78acb15da28345248083167e1fd43fc8a6f105e203c0da482785a21cec4b18bdb0efa1aec35a86ab0f020c5c18c8d4112da206c644896b1176216c4b2882705a2313c5e485af0142277c5198a4b148e2cfc3fa87f9167a20bc407838f036a200a413c2d10e76258c5ed877d104e00a40158fd70bfd34f669e8f0c9a9b009c01589b70ab2131a69ec0ad016215a42f2482785a21cec4b18bdb1a823b3c6628afa810706a46a64045933e0334022856d0746020c4e98a5316523b8457f40838ada0334168873b12ca25ac4b18be9189e221c42d8c8917b6209c06680831a793b862a48e2e9a7b03342b68ed909ea34f47708f0d815a02c42f14d3d99b226fc2a48d3d0a46068c0994ee199b2256276cc9bb14763314573453b8ab21dc2041c56d078a16bc041853a914f00d401884d681070b4439d89650936232c6278fbb17d2229c715808302033fd4500408385a21cec4b28c4f1e8a2f244b18bdb191225ac6f3808302023b46357877e9c573fcc51e41018af215ec168873b12ca313c7a28bc912c62f6c644896b10b6379c4438be901061dfc35e8100914f126c0678cfd096a0d7421183770a82229c47f453b85a21cec4b28c4f0a7530ee20e8f148a7714ec51b89b7198a2b5a29dc501187633644df8a3f12b10e8e06a8b248293179c46540d5939e293c6628afc808b0f144cf80cd02920e8c50c8a55165214ec168896512d6258c42d8c8917b61e043be83150632) (ReplayFast.packedGroup 6 0x143c27c8505159e2bc457085791f1625ec4be8e0f1bce314c6648d4519ca34ea3a9c0d11e290bce3bd8a51142a274418182f312f625f44ba88731bce2cc45cb82b31eb606f43a98ae111163eec539850f09f22b3c578857911291d4e27687530af22bc2179c31914a228544e883030b5e36cc3ae86090cfe0bcc7c585390af21f44578883509ea13e40cc8acf14e62d8e067888b18be330a179ca5113a216bc57085010a0a2b3c5398041218d06e60dc8b630746227c1678a7314a228542b6830315fe3c74578857b0af20bcc4ba8b3117b60bdc3bf812b1bee301457042f395fe0b3c53981a914a228544e883031b661d74304852b0cfe19d42ee8b1d08da31f429c8b5905e52d8e0dc83a3113e294450a89d106062bfc5b1897b12ea21cc4f382b315c203047a64b638746227c5288a1513a20c0c2d78db30eba433433f853913ce21bc159888b018229cc0d48a0f0af63dac5784a0f8606415c8308bb71ed9279e1818b3117b60bdc7b688211dc506e61d1889f03720b3c5398d9f12f621cc1d1889f059e29cc6cf8975166225f46f3897b03521dec5288a1513a215b41818aff1e3a2bc42bc8de51bbe126c44c8a0f0e0219fc3408f1513ce3352507c49b142a29448738aff1c1e0c5c18c89d108da17742a58547141e08dc76b841d036e12dc7e785ef16c53b5e87390491e2906de001805f083a12dc0648fc3025e06dc17c4ddf95c215146ef4de594a228544e8852b1992377e2ee846d18fa377c58e4d9f860636cc3ae86090cea2c7457f852b14a228544e8856d18fa3e042bc8f1d15e106e61d1889f060606e443c89811b661d74304867515fe2c742958a51142a274c4e8856d18fa3e042bc8af11892138c2908369007131f657090810a462e1c86181a9168506e644f83030b5e2e5c0de81b912ea2cc415980c11eb60c5c18c8a51142a274457f8f4d15c2222c7dd80c914e606a47b58af10af2126c87388991f8617b43e341b99eb6294450a89d10ada0c0c6d9875d1cee19fc3e88f1511fe15e429e8af1111606e244fc30305a21cec4b2896b12c6304462788871bce2f6c6d9875d0c1227fc1588f6d1cee19cc33f8675037a227c17a8de50efd227e73b830313fe1dec630846e87470c0c2d78b231422273452682d11e260dcc4b289631822313c4438bdb1b661d7473b84270fe224f434281d506c30bd4329877e83ab25946088db306061d7462782d11cee0c6418b903707bd041606a8303019a04141b081d513a229441d187811312261c4398c8b187a30444438db30eba182417a82f70cfe19d409d8d07103e227c1678a7309f214145788ae118cb02e47e643a383aa294450a89d107460b3c539850f09f214145678af115c2213624d87fd1312261c6458c11105713441cb8f8a8ffb031c24d877d1a821ad435d8c651f1603244bd87fd11e50e8e0ea83031efe2e5c15981bd074614042768505159e2bc453980410ea61aec23983970efa2f9c1eb4753862e0c645288a1521ce0dbe1b787f887470c0c570882b11162bc427c8a7286df294450a89d1060614042828acf14e6030c4c787cb0cfe11e41b7875d1b3e3eba0eac2d10e763dfc4b18bdb0f021df46a08f6d063207521b0c303164628444e68a4d05a23c4c1b9896512c630446278bdb1b661d743c0877d1cee109c78a87f10d8a1d4a0eac6b503aa0d82082c0d5060603341d18105109a1e044c4898710e630f460888871b661d7430482f505ee19fc33a889f05a20b3c5788a7301da312457f489f82760c0c4ff8b970e7606f45288968909b0c5442682cd05a20b3c4e98a5315e229cc79180ed009e0b2c27383a90075213618b83031efe2f247ad889f1312261c61e8c11110e1cec6d9875d14a239dc33f884c913f3dfc18b83190efa350435a81d50d6a1aac18182b301820d845788b151e9e285c0418a73019e2b8426dcf4d15fd0d8635d86b51eb62f2418b83030e7625944b58c1110b636cc3ae8e770cfe1bfc3f68f1503df213c0178f58820b033406a83a3060616bc08282d1059e27445288a73035207bc3c08989130e322c60888871b661d7430482f505ee19cc33f8675044204ec6838b1d103e217c42b80b90cd6126c26d866f08c6233c1b081b7113e08b430182610ded07be08282d114a228544e881ef10de21e40638bdb13021df46a08db30d562c742958fdf15fd07be18b8319020a0b441678a7314a2285452989d1059a0c0c63e8ae109363b5c4c489871316322c60888871bce36cc3ae86091f1614e429b86750d761f443f888251022219c0f981ef056d07ce24d80c903e507be0de81ef045a1c2417c84430172136a76bc49b0efa350435a86bb18ca030406481290ffa013c1e28f8b12f6322c46784db06c23b5a7c5cdb30c123e02632d0e70606319415b81bd1f0236cc4bd8e0f119e12dc2f8c35d0be13e0629c85371e2931f618a810505a22bfc166854520d504161818f7f17920acc7ad810510561e044c48987191630f460888870e7636cc17b8a5115c214e429b84ab1a0e135440f80b890570c5c7ad8bc9060620ac4c48987187a3044443873b1b661d745288ae10a7214dc426c67508dd20ae18b8319109a1df46a0882b0d6a0752426c035142a27e4346c73b093631f20eacb97037a3d6c528868d0e7607544b28f81109920ae3be86bb1a820c5c18c8b97037a)) (q (ReplayFast.packedGroup 6 0x14e45ac8ca1047f22244c482f71eda20840b78b3e83df033c67c8b710565041606389a5144a0c0c3c08989130e322c61e8c11110e36cc30482f70a6e14e454187d1104a02e439d82d314ba3f340f740c793d2269451283030b5e031c5468105074a261c7b6877f10421aac35786b515122a1c0f9897b12ea21cc59882f505ee05bc045886704722e5c16687bd0e9d08e60d78239045907ce181875d0ce6189c4f04105934a28941818a0a818f269451285af074a329a00eca8b13d226945128303003a2e9c288850309ee143452e8a7f150229f406780c70ef615e47c5897b1c1e21cc67e82b71f021a0411f8e40818f126c067831706320c0c06382b700c21fe40458f8b12f6383c6458e83119e12d426881b106ba0e6c44d40618d760e5c6ea401d951627a44d28a25151a018400e810514fe07cc1698a5d09f21ce454089650af230447c541f3820a29fc4f489a5144a0c0c39e89651822313c7c582b30af2033c54084f914b904164f489a5144a13b42828a8114ba15e41698cf912ca25ac6088c4f1bce36cc3048e7917dd00763bd856d151627a44d28a25060600741698a5d1e3a2a042bc8a83020a29fc6548f8a83730adc82682f8820b06a454585450bba11b40828e3e82ef3d844be4105951619d45448b87168500762d7801d19d215b418c89e9134a28946d986091f1614dc29c857916b22a044188f1d09ca066452e80dd019e33e46218106803b33a44d28a25060616bc6d9875d0c1219fc00e885680c32a3454589e9134a28940bb810514fe01841698a5d0a1e13e453e8739150225944b1849b18223224415406186061cf44b2896318222f6c6d9875d0c1201843be41058a0a04141698a5c82ef2a34545810505a605dc65489e9144a26940638a5d06320c0c6d986091f1614dc29c86bb15062d643f8877d101a21244c481b903df2a042c18f1c8373322c24d81f3119e0adc0dbc1b1038105de5468a8b020a0b3418a8a7f036e25d45ed8a830a8a05da0dbca8d1516041416683151b6629fc295906a820b33a44f489a5144a0c0c6d9875d0c123134030c67f0d763c5400ec73b16e239da004c0d5019a16bc0828737037209bc0308ba70a22140c27b850d00122684167801c80130c0c0f78009059e27945328a6714c60bcc2bd889480130c0c0f781b705e600244bd897510e62cc45ed888b05ee1dfc4f28efe80130c0c6d980090a6e14e4437888b13ca299c2bd8a0e874b0c0c3eb40099b6614e430485370fe2219c181875d0cea2cc45ed89e705ea3db4004822c80c309bc0dc83030b5e1dec5d385110a0613dc28681ef074a0b3c53289e513420bcc7c590e712f625f44ba8e0f10e6379c5988bdb1992314c03090470cfe1d4a1d2c30303de1cdc00e81b705e60e9443b8879103626047c58031005e279425bc0cf02110e9618b83190606222c7dd8b9705663d6c4f281bd01923e047c58c7703ed0bce2bc844f088a333c533804111162cf41eb41b7860607bc53289f915aa2b0402090c712f625f44ba881710e635f46f38bdb16cd01863bd8701120a0c6418b87d3121a1fe4181887313fe1dec66490e71c1e15f424d88cf036e107403084b71f9e17bc06487ca836f0c0c4ff8cc918a63b5a030c061036d09be0dc8a11139a29341798ba70a22140c5388adf059e0c0c1d2897b12ea21cc5988bdb172e0acc7ad82f505ee1dfc41081bd019205bc13787f901161f2c43387d4874b0c0c6d9875d0a6e14e45cc87f1127a1a141b088731f9e0acc064907286c322244c4836087471ef478242f3949a273450881b9060616bc18c8317174e144428184f70a1a29c456f8aef159a222c06785791e2e21dc3fa897b103620bc6d98cc30a7206620dcc303174e144428184f70a1a0e8c0f781b90f0226244c388731916304444389ff1b661d7430482f505ee19fc33a813b0fa2209417982cf14ca319453341b9860607bc0dc82cf13ca26845328a67109a298a0dcc30303de1cdc2d7801d037225ec4ba887317b61df435a83a5111627943fe8a66874b3dec56d41ef814a288451a8b63146106e6181875d0cea19fc3048db3037207bc1d2401d803e00745f98bc920f226820f7cdb306061d7433a8609037219fc18c87d103de20d4018802f13ca27f40cc8fcd0216207447c43a594ca27e44da8ac10fda3c5402088a50d7611cc3be8be71d010e8e1818a11139a29345388adf15de2b34167888b09363c5c020887510de22644bd898910b632243c0877d09a20c6418b860508a20e921b7c5af10ad0bce1818b97037a04ec4ff896883df0c0c6d9875d0c1219d40dc867f062e3e0406386bb08de3e0c3be41b9862e0c6473b813b10ea21bc42d8b3117b60be43be86b50d761bfc0dc822d10ce218c0f7808a837306f40d981f8820b035418180cd020a0e8c44f89d1142a29440dc82f306de0b3c539850f09f214145678af115c215ec2bc8895844e25d46fb8c00844f126c1818db30eba182429c85370cea1f443f68b59104a2cfc7b68989130e322c467888705ea0bdc113812f0172003c26b839b11390dbe44f82f314a228544e88303112a25ec4ba887316622f6c4f38b9705660bdc7b6882115c206f40b7836f167d225644f82f314a228544e883030b5e36cc86685390a6e279c437888b141e29cc2bd84f915e10bce5288a1513a21dec17982cf14e6) (ReplayFast.packedGroup 6 0x3c4c4b28963189e322415882b3037a03041378ae303de032453a850f09f206a416e8a1715a22bcc08f849b01ba3f3426b85790726040a137cf1312c62f6c4b588bb10b62594627837305a2141453a8d0f052508fe1c58dcc844f1a6c3d9830f0eda04162a48a3f020907ce1ea89f483cf02a4051906481ab0c6418a86fb0b5e07cc50c8a5513aa2ca411382d11e260dcc4b2896b12c625b45f48c4f1262216c45d8b6b17b6206c687829315c6033c0f782b505de06f406a826f047e06ec4ea8a5514323e8c58b8bb10d9215e42278af30c2613d40f383c915a108fe3398689047e2c7a149c9d514aa286418b83190a0213b45688af300820f241cd83970ff2022c427886d05263d621e4c3d707aa241461d423f8d8a1df4225866083e70c540f985d70a9228fc3d9834f054604164df8dee801f0074066800f020a2ca452989d319962bfa082c31505a2041417e81ef047e295c53a87bf009f06a416e835104aa0c4c0ae81590bca04a4248804e874b123c2f2423f8f6634f416882fd03de08fc2ae8bf9004a009c4d1837983520b74094423f8d36346a082c2d1062a08fc0f782270f6634f416881ef062a1a6c0828776847f0b4418c83150b5e0c0417f8be51432275411380cf1e2625944b1896d17d2313c5ed881b056a06f406a852b047d09be78a90e70846409425a40d5819e3fac67e8ceb204a035211fc315044e033c15a81bd03761efc52b89d701763e8c58b823f0efa15b42ed85df0922063c6618ad0847f275452a8a190d923c548739025103212a205dc7bf10ba069c05d41058a921ecc4df8a691bde06a4063c2a3069d003e00e800f13a6294c5948c1515c1003e00e80cd001e08fc137831706320c5418082ff05fa041416886fb0b5e031c52a8a57044e03cc025810715a2010439d896b12c625b442d88bb17b6206c69087ef011620d44368199052604341568ed4801f0074066800f133a028452a8a350f6630e451e400f85a20c5400e80cd001e0de45718a37136e1a6c75e87b30eee37bc151834f0bb232643964379803a0334137c26f05a21cec4b28c4f056603047a68b0084df1ecc2ac826e85e70304604426f8d361db2113ca750f7e3d8a0dac2a30e59041e2488bc0801f0b4417e8105020e300c007410785a22fda082ca1913f2031e3d9853a81770d3c39085e4801f0b4439d8965189e0c5417e80bb020e26243be830105a216bc137810521ce237429f800f018e089c0f98ecc818f0bf4063410795c629943d98f62801f1bec17f83170632022c436829306023c544b28c4f13120bf41688107044e030415a81bd13121df435f831706321fe442787ef1022258c644896b10b62594401800f036a1f2c2518f5911960f2c1e486510cb220b2007c00f0942416a083c7ef10221f4c4a2896319121df437d86cd05e6041c1cd880284df1df417e83190d8a114413780c7818e0f141798a1715e6020c53a426f86020b444b18c8912ca313c40184d1101a204425184a1100a43ec3e640bb85a202ec39d40c7874a04141bc40bb93121df417f830105fa0c5c18c85af018e0e9413790e71e2a1f4c3f788a31186237446f88d7102220d429f8199088e1df417f82d106321bec2d780ba86f307cc083cb01170e2b4205dc96512da206c4b58cc3020e1214073800f01760de446583ff0ca2196421443ff8d060ffc214426f874a0bf413784478182089a1d2cae3146e26dc56b8ad50f66160c770426f8d8a1bec13783a485e71ecc69e8d3084df113422386c50d9225ac45d896505a20c642d7866305e609bc46543a595c628dc3d98f2485e716bc08283a484df259462782b5037a25ac17f830104de003c44d889d115223843f8893b06f20bca137c965189e0ad40de896d10360c0406a85f104dd0e964b28c4f12da206c4b582ff060212fc1b6826f0176041c0cc883111ba237c4c782f38a7e0bca137c965189e25b440d896b05fe0c04137853f01aa237c4c782f38d0610a206ac80d10620352137c8fb1206202c41c80d581ce066408340c785fe0c0417e82d1062e0c642d780c721ce1fbc41a819901aa0304113823f95c628dc4db8ccb15ad089e0828f4d160207ce3d9877081ab25b440d89631912259462782b5020e06f488640c792c632244b588bb0efa1bec3628447089a114433184d909a2037c25080c715c62b5c56e87b30a921a2c3b940c792ca313c4b582d10b5e031c06a82b501821304082c5590a8a2c0206ac1bd0f961f0c49d87ed11421a0c1bc8428818f2594627852b0a7e23ec3e181bd214a0ad200ec0cd01aa0c0c0048a25134a27a4545801d018e04140f98739151a09bc28884f70a1a1e047b6877f104229745408a7d0af61abc067808b044e219c4bd897510e62cc415b823905e907ce181896512c630f46088bdb1b6618243c085370a722d6411f4105934a28942d78a7f0a0a140c52e8a8d19f20e944b240c793d2289418180c7020a2a3413787811eda1dfc41086ab0d5e1ad45448a8703e625ec4ba887316620bd417b816f05e509be25389a5144a0c0c4c4898710e630444438db30eba182417a82f70a6e14e4339867504422a0c3e887f119fe2a22082c0c713d22894181810504de25ec4ba887316622f6c17a82f71eda1dfc410816f0d5e0bce59f800310c208e415b8cd5209909be4f489a5144a0c0c6d986090a6e))) (q (q (ReplayFast.packedGroup 6 0x14f644c8974822f23ac00a891b135e045c4ed87b1119a2f1c29e85170c96001a29ec2df022e005403584a9026614f429188f68a7f00547eb86270d22242c79f89ca8a7b168c2d5853b88c2149a254c027004a067c074811e822f23ac3cc876d1b820b7c19188cd178e1e443868469095212bc0748117013e09ec1a844af804e0094165811f050a067c04f44a985be01b40358a1f1da6145c16583510c960a14153448589e23552237c4ed0981114634a869300ed11361ce839f1681112e3b7876d0bf6057463843ff8936033c5f584b487870d941e143df9e9a2c0a1e8c70107932f5c39d439389e2138a1b9c2b317da12ca1b1c7ab18810a4e227822782ea2cfa0ffc1db05c6086a0eac0c30565041e3dd90ac8207190c02483f08177179c5aa404f844e007406680bb009e1d5c3df8315020e274c529810314e6143c27c850503520b7450b835104aa0a7c189815d02b2047c0748aff022612242c28ea48227005c01c410394a2274418183190b5e0b3c08180cf111621bc43b887916622fc440d89811b661d7429b85390ce607fc5678041198604240cc882f1062207c5ac80b91f39040e1678a51142a27441818317063216bc570850109da2b3c5788041022625ec4ba88731afa2cc45ed8b971eb60acc68781bd0182030c57f8545098a0db408183d1120a439c78a8fc30f8e105425085ed06c5040e1c983970205044e02082cf14a2274418183191b661d74213811310de21dc598881b03aa330c08580cb084e14f442b88fb047a207c05c82f883ab05040cc883111ba14f2089c3030eba36cc1678d0f0a75041e18b83191e26041c0898f1312ca313c1688c111b6639dc18189ff0eba16bc0ea8505146a0f7a0eacf1312ca30446d983030eba313c1688e7713fe16bc51083de820f0c0c7898965189e27fc16885af03de0ffc2808a3513f20752027c01d019a089c3ab80bb0f7e34f418a83c9020e013c5394107844e0dcc16883c9003a0334113875701761efc18a8107142e0a4c53282dd03520d44094825506f10a4e1688b9f05250de60ac831285270c0c16882b301823d341bc8a68820f007406687570f7e34f41818491052625ec4398b97056606ec060810714ca0b740d483510bca09540ae8312820f18ec0838389004a131c300855b10b90f2600e80cd044e1efc1818317063216bc16783c903de033c4458a1514a221bc43b88791912206c4c08db3052614ac29c8acf15fe330c0c781990bbe20bc2b685830fea2bc41cb8ff6879300740668227059e0c0c2268ae1079225ec439844b05650f263df8d3d01e6012c5708107159e29444e885af0791113600e80cd044e16bc22683ff895226d41ff444d859e1132089c4510a1e044a228c9650606313c4ff89e5144240da0ffcbdb0f7e294450a83c5092213d431d8af10e4e126c35584b511321df41ae83770af2228c87340bb81760c5400e80cd03fe11bc3df845088df089c1b9c48502270b44181831706321cec4b2896b06e6044c6088c4f110e22ec6d9875d13fe0acc29b84ab095e232c0f3906108de195417c448585a2089c226cce90527033400e83030eba19cc14941ff8176089c1818319003a03342d782cf03de033c4458879130236cc3ae8673052607fc567415f871a180205dc227003a033405d8303062a16bc3df815f1ed2113422885051e262684510848482bf0c0c2d782cf02be2b8451a89b51e2625946088c4f1b661d7468783de82bf16bc28084ed09522b3c578815f10f2260452889d10793010416790c682bf01045288a1513a20b3c1818d0f172e3d6c15981bb037a0304061853f1b6625ec4ba8d7d17b60f2452989d310ba156c0af453f86060acc0608b97037a06ec7ad8a51142a27442d7852b0a761d744bd89751afa2f6c0af83c99f462c541cd83c882bf2f6c5988a51142a294c4e989d10f7e0c54344885d163a069c1a7815f0e4204ac2f082f90ada1df4362865b21ce226425087c68a773d6c52889d109b7109c42b44a9859e0c0c18b83190df63c4c1b9896512d6258c6088c4f11762f6c6d9875d13fe343c5cb8673084e06ec7d184a90082136c3be8d2106063c4c4b28c4f056603046088db30eba109c29589ff12d622ec1b984c520f60db478a803507a9136e02086631ea21afc342893d115223542418e80895328c442b448592ca30446278db30eba39dc1ef442992f636ca05dc01d019a1efc113831501763da422684510e7625946088c4f1b6614ac21444519ec629ca226c2cd05a20d340d48a7288530c0c85282b28177089c16780bb004e00ac4e989b719de131a05dc2cf017621e44b784290e822b82214c0cd003a089c05d887913020c0c3ae8673052625bc1678429060621e44c0875d1b6621e44b78f13063216bc0ff844b8182136a0ffc87912de3c4c52882cf10ee206c84a8041084e330c0a08199106207fc5ac444789ce119446244298e762b3a149c7bf092218ec39885fb0546071a05dc0cd003a1efc69e80f300960b3c11383030b5e2e5c4ff82b30376030405d83ff1e9a2b1402082cf15fe28f414943ff859e2b8451a8ac100820a4e39e89651822431a05dc7bf1a7a0c5431d81070bf6217405d854b15ad089e00e80cd044e003a137c503178d089e3dc90ac81ab1ee431c874a801f007437d80cd001e035417e8227143229544ea8b2905a2) (ReplayFast.packedGroup 6 0x3b408b471f808a276c23b856d1b81011622a89a30d06258c5ed801500de246c4d784770eae07340358779008a0b842548133105a1c7c3be482d802a26bc0e6801900de246c3bc84770eae011435586b5138e20b4636445591d626dc01289c30d06258c5ed8965189e00540378939123626bc23b82d3019e343c15a82b305fa09143ba87710f3e276c22a87d5863239ea22ac015135e073400c802513861a0c4b18bdb1eda19cc037893908ee265400d8b951fae0f42012c01500de24e448d847708aa26dc41c884d0ee20bf40128919004f0b4c0f74025802a11dc41c884d0eda19cc3418963191225ac6f38455136e073400c8027004a0b7404181a91376047c06e82c51f9a0d442b687d4909b1edc23b48399e8611da416c477002a073400c802b005217fc315869112161ab44e5482b883a107c6a2481d827a34ea40cc147028634ea405c4fd09c91ff635d85750ef91f5e3cf876e88ef00544a7847711f901862bc80608fab1784145846d0e151b362c3879288ef11dc341896518221b343ae4753860625da38fcd0911ed14ee29d85228e27075c18f82ca88ab0054015802708aa131223bc02b005239ca0e6c01508ee253c3da81cc88ef073423b87bf138511de00a806f12721ce423b896518221d7c4d786cd860626aa23bc0150a5614bc475895486e3208407e41cd86e200540e689db08ee1b7c36e809f064e1d4c3c9447785761e420e6c371005600a423b88eb136e17fc00a806f12720b3439e896317b625ac5b58965133a2654015801b005217f4344863d0c4a272c480890b1a4a179c35f860b039e0734465877f0efa409414944778a560dc4166847712ca30440158015005217fc339869b0eb6253a23bc01500de1cf449c44558a8a23da1b8c01500de24e4015802712360dc44aa84c50a5611544a7873912ca30446d988fc88ab00541b889550056009c23b437186e2276c78683230f221e4c36f86dd0e2639bc04f4371802a01bc49c891b08aa0b444d3863d06e111566d8863d002a1a0c4b28c11005600a422a82fd0bfe19cc34d875d129d115600a891b0d0636c448086cd12da206c1a9818f08aa24640678cc30c76247222ac015123636c436683530ef21152366c02b00521c7c2ff44558352115447e4371804a00a41b84683802a01bc39c89388be31e044108f968a7f000c05c44858056009c00a84778cc613121b8c2a5043d045e7e689ba80df26ac00a853f129e1ec46d881170992005432089010be218e400c8627121614fc4a7802900de1214612869113961ab42f386730c7e26cc4db899d132a006c7ea80cf008211dc1b88375178e26bc27b89c308fa1b3434188e311d223b449788bb103a21e432f83d71986263c114839903262cfa366c47d0a561dc417e82b31ec221d2341c041019e26744ca801b096640d4341887510ee22ec5b5881b07ae1834661839903263972341c99d132a006c15a8fbb1a2d11de31f89b3022e12144db84c91faa033c00a8641120217c431c8019133a265400d8bc7135e13dc4e1847d1f5e22dc5f48c4f096a12e415a8fbb08ed17c61678fd48a7f00546d8853f0c7e247229fc5f10a7e2e9c4e145658d6a390229fc0151b6218e400c8627121600a40378117090a3094339847d0aca1c0429f86b50f4a276a2b2c015022e12144db852f005201bc61286730ac917c66d88117090a26dc00a806f005213ec3a184f71366270c2978c250c4e18e4339890b003211f429f85659bda252229fc015005201bc08b8485184a19cc38086ab0d6a276c3c787910b42167c3664117802a246c08b8565136e17c448c89bb0a7e253c01580290bfa18fc31386411366242c48087b90d06222a3dcc39b0082033c24d887510de21dc45d8c8917e2206c1eb8cf30966330c236856d0a56063c3d9c5e10e861772341c30311f917c617281170a22005448d874f17221d443dc89db135e190400e45658a06355229fc117137600543d7853f11d61db43b889b705fa0b7c3a6874f0a22143448c89b3123615941678c7b134d15960678015056621d45b586270c721a4448580191d5e272a29fcf43022f26ec2b289db138600542f8894f0d06045c29f47738f621d3229fc53f1b611c3624d8d608d17318c6b9453f936e126c00a806f0052309431f853f1365045e08b80150be2253c331c54f11ed159608b80150be2253c331879900d601bc345879108d21c34376809f0b3a06242b28d550a0e0eec3b9874d0c320b2a3b9c2bd0e92187a386c0150be2253c331870d0ea7167447b470d9376005448581170be2253c3318ebf0f321a2c3c8846913861a0c015802500de027c2d286df0dd20a142a78497139626dc2f3849b1196245c478839b1f9a247406e83ef07da1d24165468b802a17c44a7866303161a2c366c329013d1a2e00a859b11ed198e00a86628d0700542b6857113b6198e47b8b4d0f321e4c143806b0656027c09984630a5117c64dd89c3022e14ac035806f0eae15ac6aa8507002a142c48c85f11365196e30880e11cb9196636f865186521e422f8c02b002a00a42fe85ff0c4e190431c87430ce6242c48080190736010423e83d7117635f448a894b1ae61c042b685710d561e3c4ed4117938600ac00a802911d626dc08b894f0a5e246c4d781070bfa18fc3208019136611f406686070f4a175e191856d0f25)) (q (ReplayFast.packedGroup 6 0x18945278ce5137628dc67584be937731dc5238625149e18ac5138cc91466277c050808f011a266c048849b0e7225944b5896317d230446f38c8909aa135c4dd843b0af6332c69c8a430a5615246498a5706ea0f1c3af875b049220645ac90ed167d33961b68ce519de28dc64987390a56258c6658d4a99df339463b8a470c4a293c6648a3319d6332c5a484d499d714ac51f8545148615c46c04ce5893628dc66cc3831c19333e16682d51aa1332e05880ad0ada15c42ee8a42999331dc52380b1015a02ac3148bbf07e60fd451b838f06da126c66288f111b62fa44b684b50e7a03041668d351bb9331624d8c77148e02c405680ab09a2135c2b6857101ba290c2ee852b09622fa44b2873d18fb0b340938d35144531de05880ab18ee1ce44b5896316d62f6c6448c99146631f451b849b09a20e3c1f9863b1b56293a64ccc8917b6277c05880af0142266c1cd8cf309b2256c39984a309421aac35a86bf0d921e043088a4f149605c43448e5d1b8e1caa63ec603099237e431d8389149e36ec35a895a98ef1ce44b18b9317b615c4521808d011e024469c80ad0ada02c42ee8545146e126c2a48a570a5615e42bd89df0142266c39c8c9312ca0db45f48c111b7612cc3ad875f028610941248b59167e1b2c638c61304e21dfa632c5211a71317e1f983c307e9311642881d298770a943944c1d8c8e307261cc26719b10c1e3ad875f0cfe0c1c683465b972632244ad84d109b21b2439984a10946196a4adcb931912256a611c4f1097d305621e815d00ed300e24885010bb530060ec861c91230c0c184831b1122341a238cd650b6e16e4238813f16b52fe63cf8bf78dda19425f9c7a5183d2fc62a2846e97df12443df85e49233288c00b891897db11ec29689be97d71ab45504be787d2334a352c79d0d49044e370861a802b00540894be5802a308a228c01508a12f0600a8ef8889700542254bb7802a38ba5d0c0151fa12e7e00a8ef6973300548054b91802a3f125c6c0151dd9025600a8094930b00544c24093802a024a01cc015007127de00a89f6812f005404b403b802a00ea5c3c0151d8500f600a803c93e700544f94b71802a37f242ec01510b92dbe00a8c4496cf005460a4b63802a33124acc01512b12d7e00a8bf896bb00546654b55802a2d725a7c01517192d1e00a8b5e80ef005403b4697802a1a5a5a1c5971a7127fe69c86a5816202b46a34663968e3aba2d6cf6112d5009600a866313fe025c34886a508222d0c2d68024968700543318b4312722dbc48e8a0b12ae27fc348891f0d3600647068c23007600f4281894108fa2d3c262836d0be6187c48580578bce0e6c02b8e12969f05643d887709687005404b89ff0d221a942088e0d1846198c01c803d168616b45a78ba1071214042628ec5029a149a2d6c015012e27fc34886a508223834611866301263b0c260814d02b2149c3b88ec50f3a16b25a7c015123a198c4ff869b00321a4448f8673007600f439c896b1bce2dac5a784c50be6187c4858eaf0d5a255c380846f08fa25025a7c0150cc627fc3528b43012e1a442088e0d1846024c0a681590a4e1dc42e4879f0b512d0e00a866313fe1a9404b86910822009259ec50901b1282e00a8a0a93ff198c4ff4b3b885a103a507c24f046127fe3b689ff0ee9282e2788ec293ff0054199833f13ed279e0a7813293c31aac31149db846a097a4ebc5591a35274e1268230938700544e149cb82a60d3a4e3c1570355089e222822693871aac35a89f3121526ce00a89b2937f15c42db49bb89ae113c26a49b7839e3ff430649b38f6e3b3a4d7c32313570b6c16549a78c8e1d52137c7bd04dd269659d8b9693471b843c8499d830203c2388c7110bc126563188c6c931f14343a549818b3213924b7c3bd09d523ee02088fa92d3073c62849458af22ec249dcc8b087524be0d183508e470d341a487230f81240e35f877e91ff122439348fb872a0f5247cc7a50e9923b62978d4483ff18d40ff48eb8936135a474c52111c311a433448df8dce166c3cb48a982ce05a43c0489f8f2e1c543c9489b81da13e4624489585c6223e3d28c7a90c31ea46ae484d8886120a41bc52f1b6520b627984c28fe7113c30541bf837e2d3a3b5c7a70f1d1c7e2bc839709a11b163e888ff0a811a0e2b6878e895f18d43a8437186e21e02256c545098912a60678beb19f912163dd904488ef2dfc3ae44558d8a1fd2186c90508fd07be18484ac839b1cf408bcd4f09ad027e2a784c480db14dc3ad406b9f2e215a022c573106d00ae3e8888f061900a644c8698804b148447b401b859a085200ac0450a5600944e1868312da36fc23b81cd00da00ac01480150f3e3704191884d0ada16e40c7806b00de006c1a7406f84f60a9a035c02513861a0c4b68dbf008a14ac23b80151b8215b42dc818f06461e7c015802905b60d3400dc76b0bfd005600a8477022e0114295802513861a0c4b18bdb12d6379c4b28c4f17d201bc49c891b135e1d5c0e68019133a265400d89db00b21dfc0f0877d11ee15b42428571136e255c035891905a6033c68781ef09720bfc3f9406b85b601ac25480ed02661c4c275852908be027a08bc6ab109a20b44ed404588aa268c47589b70d06258c6448477008a276c38f8117109a0b746e0832308d212ba426c47710731e7c6ae411781ba) (q (ReplayFast.packedGroup 6 0x338c39c8a4b12c632244dd8a470bae33ca4ffc5f90bfe084432649bb811e023404886e113fd1f163e289bb0c4a291a4ddc30d1a7a143c519858d137633fa4b3c3ff14ae02c4056852b12ce178267fc0af01621cb424d868914960524478868319e526ee1868d3d0a1e28cc2c6839b0a22294c24d80b1015a02ac3558d0b1bf6182c2b6892512562dac2f08be911b625ac29584d70e7e12cc06e82cd0182047a3e2c58d061a34f42888a530a1e28cc05880af0e5e1aac36b8d0b148e0e6c3058b6b12d634fa186ccff14b60c343e289bb14a634fe673873c937733fc52d830d011e023404889ba8f8b25945f4830d1a7e288c05880ad0f8a17842958d588f8b1f1467fc30d1a7a34fc26484a7016202bc0568d43149e36c42f0856d19fe1df4355872f0c7218ec28c4cff9a86293c4c48c3d020e33fa6d8c4a7061a34f469f84c90e8e14646a18a4f07fe295c67f852b016202bc4b28c110eb619cc6e94d439456288c69f849b07fe295c6a18a530e72258c6448d9f186a2f6c4b28c1117d20c344ef80b1015a02844cd8cfd03de14ac29c853716b2178459f856d0d7a1df26a1c6fb1a7e0c3469e849b016202b43a3850d0bc228cc2b68dd71a86291a6b4c6270e99350e048808f011a43ac3bc8d43003a28ba6adc63f14650c366b0873912c632245ed896b1bce2594608873707fe295c6ad85370a7234fc24d8a230992129c2d789df0142266c3df87ab149e296c3078c350a320f146b486bd1b3e2cfc3fa8b5911a21a04186875d04821c2a6cfc0e10af613526b4c96317b625ac6f3896518220ffc52b85af0efa15ec6b486810eba09043814d6992c62f6c4b58de713be02844cd806316b2235c59f830d18721c2261acc8917b630d26adcd5b0e7235863de8a529ab734fc6ad8a229a7f02c4056808f011a024451d879b1a7e294c27b8cce9aab26244c38e0f182233bc2584d5186da326a684cd091a7134fe511808d011e0244875802707fe365452b4d0d9c12148a229c44508a61c021ffc7b707fd1a96206852087ff343405880ad0bc215b469f83ff14a61a9452d873912c62f6c7d34d4f8d7a2cfa6a5c62b16650ffe69f80b1015a34342f0856d1a7a13dc281850d0a2228ec51b8a331446126c3b88d4b07fe291c67988f516d60e6c6ed86911bfe293a1ffc2fd146e0244047808d21d628ec313874d059a353c2fe836d07fd353e31385f71a8d352e17e8a23146e28ec047808d01221a4452585e7148e189c3a682cd21d60ffc1b68d479a863d92352cd0d011e023404886a49a7f34343b64d35811e02340488d389a63182c30985eb03a5342605880ad0bba160c3078a3a999f333c2ee4d01832616e25a1ca5b0f3e2d0c3c74cff8e72294a675c7390a5e3402667c5831a71259e047808d012214bc4b38a42999714bc662c6751c3d31962b68c6498fb2dac4c58d2a85730bf415c4c778a5e36f251fcde10a5e25246088dbc93ff259c3c746a58d4a34e24ddc74713fd163651d858d1ee1259e2c38d38913b02bc05581db05c20872307cc77148e3324519896701ba02fc3158625144e293c63e874112ca25b45f488db113a002c66589bb0c1d227605f896701ba31dc523862b144e31f43a0896312d622ec42d8625149e332451989df015a02ac050808f011a266c048889d018202cc0908a2301c201044dd84cf147e213c3e590eb0396032c06787f51eb228dc1478ceb098e341c1b684791f5d28fe63b8a47017e259c06e862b144e31f43a08963113a28fc4ddc96701ba02ac05680c10242288c05f8c77148e18ac5138c7d0e8225945f48625149e33245198ccb0a5633ac6ac8a36913b02fc4b380dd18ee291c3158a2718fa1d044b1896517d218945278cc9146626ec05f896701ba31dc523862b144e31f43a08965189e189452789df011e02344cd809117b6350451f90eb20461f2c44e84a31131072e14681cb03f928fe4b380dd18ee291c05f862b144e28fc63ec0ad0156333a51fccc9146631dc52380bf0c4a293c2678bdb0c56289c4b389df01421d044b5885b147e038402087f90d7a0a343c1827103f928fe06e80ad015635a451149bb9996183e2958ceb1a7628da267cbdb186502fe6648c77148e259c06e89bb0e7a258c5ed8c89017e332c3be86ab099e183c51b44cfa0ce132404883bb0c3502fe05f8a57199228cc63b8a4712ce03744dd873d12c62f6c4b28c1117d2277c05880af0142266c295875b0ebe19cc12484cf0f021df40b886ab04ea1cac52786bb19d619fc59f8a3710322d62267c0bf14ae31dc523896701ba26ec39e896312ca3044295875b0ce628fc6448571099e290c2a28a37198a0db42fc40bf98ee291c4b380dd13761cf44b18bdb011e023404880bf0d221a6c5258a4f1a8215c46658d390a92290a05fcc77148e259c06e89bb0e7a25946278be9011e023404885f90bf60db40dd90eb18fa28dc05f80c1097a34fa63ec0ad0156126c25a80c1019e37ca05fc0bf147d26ee05680ab18f9259e4b38a3713761ce424d808f011a02444b2896317d2304464484d50876332c69c8a430a5615242588a5719df0db471449679376332451980b1015e33bc2958a3f0a8a153c6758a4314ae293c2b8873912ca259c60886ab0eb619cc3954cef937631dc5238ccb169213641c7873919cb259c355861a937733245198c77148e) (ReplayFast.packedGroup 6 0x296c4388737015e02b403380650dc227fc69a87891b2136ee264879b011e02340488d4f1a1b15b46868d389a9f0c3452189890ffa244c4ef80a1133623942de877d16b222a46a745d7861a1bec264879b011e02443ab8bcb18f2175c37b8a2f0c56016263cc4c90f362f2c52d808f011a01940488a4b1a8215b463c8d389687252c1868a4308fa023c04680910d061c0452b86ab0bae292c3578b428baf023c033869110e10d76048808f011a43ac4b28be90e6e1a0c52b8cfd1a8a288c2eb8a4f1b760d7452d4dbb86da13242538989061a290c03385711a82292c34885ff1b76071a1aec68314ae0244047808d06ba43aa2ebc96517d20c346a2836d0936132425387370d3617e4312863b148e14542eb4dbb861a17e42ff8643042214544b3435d92ca2fa469d80d11a8a33f4511849b206a313c05780ad0f3e28bc465835d05fa0b741a9435d86ba0db44ef80a113360ac40dd85fd0bfe1a4452585e7148e18ac3148a2714660dd48394d958a5e366a6adcd551a55345e5ac822699b302bc055862b19bd1a0e3418dbb14a522e618184768d073364513830d148622e451b852f011e023404890eb1abe376c51180cf1a2e1a0c2fe836d1ef233645138ddb144622e451b8091011e02348758d9511151a0e31c863f0c4e293c5198683148d345e16780cf061a290c29789df0142266c707887319f612e46ea8e791a2e0db41ba8d5b0bf9376e45c875700ca036c05780ad0156019c175811f058a364266cc8b9146e0c34521852f00ca02bc05680ab011e0234048864121d6036c174821f043a06ec3ad897b10e633646eac0cf1b2a0ada66cca23058e047a45ccdbb14a61d1c45c8cd9098922e66dd8a53117237546c5c6411b15375603280d89b8f15d45d84dbb811e023404890eb0e7225946088daf145d36c62958ce0913b0c34315889d097d36be181875c913b227428d4d8b8a1625e617687509173289c45c897914a53586122824103f125e6047808d012228bc87588d385a21d4a45cca2711a622e45238979071e189c30d86ab1b3a296c6b08d8a92f325e46c5c107149d016e0e4805a92f3289c46988b9148e189c278830d1486382c519897914460104048847d07ae35f44a587010d563c6c1dd83831ec922e62788a3b061a290c7058a3312f2288c020839b020e293c23e88b90d05234e51382df0a86291c6c588d3149d362e1868a431c1628cc4bc8a2300821d1c23e86831afa3ebc1eb836d1b76308c51d4683861a290c23e89131296349c380828d051e1aac1868a4313be02844cd86b50d6e296c2dd87a50d0535861868a431c1628cc23e897914461d1c3808da7129628ec6be8eb7184525e62858d6112f2293a6b0c50b01e6382c519830d148635641758a5b0ea2189c52386b51b4e362a6acc7a51e09350e1b48ec89a7b14242604d35815e02b4033806506260d4a684c2fd03a920e641c8a5a99ef32a43af4ccf85be25c2664cda30efd26ee297875a8ff7142c3fd47df8ae2126c29784d11cda1d6a2e4c08f011a02442e48d388c1f109c21085be8b931034706458d86d20ef21ffc6bd0e110c361ff87bd14a61eac52d858d061a28dc047808d0122172451d84ed1a111726046808f01220ffc3d58a5b1a721ef4529860f0b92163468643ff8b1a0c3451b83ff14ae02c405780ad1a7a1784281856d14a634d42c38a5b0fbe293c39c896512c630445ed877d0f021aac18a872d069e19cc72447df87fe295c05880ad0b1a178469a858714b60c3451b8d3d0a06294c2b6850514461ce44b18bdb0f020c544b6881b12ca30442808a330b5e02bc050899b19ee0d441a782cd05fa1d7433f868110ae05140a0810d00820b6c513458d861a36bc51b430d8b1a0c3405880ad011e0234048849b199d163618689bb0a22294c39c896517d2163452d830d1376144452984f914760ffc52b873912c630d45ed8965182233243ef852b0a72350c5278d591ac228ba6b3c78102e213526b0c99b01422d644ef8f151eda1e042bd8b3e9ab307bc5154d4387fe295c18689bb0a22294c2878a330b1a296c39c896319122f6c27c8a3b094e02c405780ad0f7e3a942b6878119e60c54523834f06a224a417e82cd12ed1f7e2c68a5b061a26ec2888a5309f228ec1ff8a570fbe15e42bd8d43149e1efc39c80b1015e02b46b34d438b1a296c186851114a613e451d8cc907fe295c4ef80a113361ce44b2896318222f6c3ad875f0492206468387f51eda28ba3efc3ff14ae0c344dd850f146613e451d858d14b614445298cc913be02844cd87df149e1ce4030896512c630445ed8c890eb61d7c3be878109aa092440c86bd02e22d6a3efc58d14b60c342888a5307fe295c3df87de99ef02bc056896512c630445ed875f19ee1e024ddc58d14b6023c04680911a7a1ef44dd8a5299930ffc52b85371a861d6c4bd8e0f061a02c4056808f011a02446648ccf94761e6c27c8cce9993163452d830d07fe295c24d8cff1466143c6648d611a79350e1ff8a570a6e0c3433f8425149e1efc69e851109f2294c3e28a3a9a7f14e43af4cff8a6e0dd425849bb8c1e1e6c6844967815a02ac03280db025116363d5858c83bf077c16547c58936324a2ebc963191225945f480ad015636ec69d84d701820374090458d861a0ffc52b8d3d0b1a1444287849b14a628cc4b387c5149e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14bc6cc40ad83760db430040658ad2019452b86830ce607846af85fa8143016463f8a3280cb15a4048808f011a43ac16881e100b228cc51780c50f3e01941c48d110bfa1dc40dd874105fa259462782b080cb0244047808d21d60b440f080c500ca21c452586730f3e28dc3a08965189e0d743b882fd05620acc44581bb0182288c2fe836d015a028451d40ad80b228cc05880ad015613f44b383f302420cb4270879281430244047808d21d6313c15980c91f762fa41868a4313be02844cd8d45093614b446585ed20e50d7661e852b06ba1e6a032c5f900ca2f2a062c737061a03123b3c0b1015e2d0c3da87308ad3078439b830d0ece0244047808d21d60b4439d8965189e30442b48a57113a28ba2b4c32300b228cc314863b011e02446e0879f0ad21db43c888710de52276048808f011a43ac02c8a33061a290c1818db307220acc2958a37018220e61c484c48ecf0314517474792c62f6c6c8406580b228cc1c4836d061a0194034889d0ad51726264879b00b2400451945ad8ae20e6c1e7895b116902fe4c58de71ebd01667068059017e023c03383670b5a17243dd87b1149e295c34186751b06292a2d6c0bf06ca16b402c8747061a290c04780910ce62d0c4388a4f14961bd423e8f1b1072291a2e4c5ad00b202fc0478067012217243b38b370dee189c2fd8c1f038d1d9e1868a4300b21724527847d017e0d942d6836d011e024437a8f1b148e1d9c1e783d9073628ec7b78ead1c06288a3b3c5ad14b6292c1868a43149e22d46be8bdb129624a46f08a568b9302c40578dd88b5b367402cc0591455044e1868a430a5626fc3cd405994a6044c52b876714b616b402c8a4f0b921ce202cca57061a02c405787b50e6218f402c8a2e8b93258c5ed8a570ece296c2d68a5714b624a437d830d145e016466c85c892530c345218a4b18f2364451d45ad861a290c3398b4310e2293c525847d0e721abc2d64767861a290c05f836d16ea22745e58b430be61d9c52786ab08fa1d044b588bb079e0e3c4388a4b0d5a186c523489d8a561e6c688873d146e25945f48d448ecf0c3452186731686293c23e83d08227294c1868a4313be02c405780ad0142023c4cd86830ce622740898a4f0f52339c396873112521d043558d0b0da218f4523896512d6292c5138c11189e2dac33e867b0b66182c73f83950736341c3e18a3b064634d41a78d091445044e3418673017e19d452581130d562cdc7064113861a290c23e80bf06da1a0c33a8a4b0e7225ac45d83cf07b22dac6f38965189e30f4340867f0142266c6328d810eb214d43b387f116b21c24424886d0fc6044c14882d11e213196341867514961a0433f830d148611f439c896512d630446278de711762dac3848e7f061a290c23e80bf06da0f3c227838f07b2277c050808f011a266c04887f11a0e2d64424886d0fc6044c3fa82910ae63ebc69c8a3b144603b45ea4113871e0a341328a2700860b4c6328a470c56044a632c9df13360e5430685eb03821f0c06182b4913b0c345218a530d06277c050899b14b61ce44b2896b12c630f46088de717b639fc44e8a4f08fa19fc34087fd1a9e341c2bb87f507ff30e41ff489d94a6227452d830d000e28ba44ec30d1486296c39c896317b61a0c33980b1015e023c04680910c7a1cac3558d2b0efa1e6c68645d7930614822e4c08f01221bdc2e48668817f227452385d70bf22d0c52780bf14a60c34521847d0ce61ce44b58de70e021aac6368f64913b175c2fc8b43149e02fc529830d148611f44388a4b0ce61ab428ace750e0102fe1868a430bae17e45a18a4f08fa019c03488710d52292c33985fd017e14545238d5f0f3620e43cc8eac9073179c52786ad011e02340488a5b0e0225244a3893117b619746a083f718c914562eb8d46817f175c41c8a471a8e0c3452185d70bf22d0c527847d1072291c26483c5017e019c03485f9168621c43548d11113a3d9205fc30d1686293c529806700d221c435486730992023c0468091146e145424d8739017e25ac4b18a5b1bce322438086ab0c360e3c1dd84d106d215b43c78ee51a7120e62eb830d148617e43398b4310e2293c525878388fa1ab46c98eae8baf20e452985d7147618e45278641144e189c523878314b6023c033809100d2388c2ff88710d521bcc3cc8d5c8f070e6c1868a4308fa277c050899b0ae21ad44ad890f128e22d46b185bd0e121c041eb83cf051a0a3c212804103d62d64309909f16d6059c4c58782907332643158d5f107136462b88d40907332643158a270c4a293c03380690bfe19cc4388a4b0d5228ac1868a4308fa0b441e886ab0d5e20e264cc5d71476291c6dd8a4f19321a645c98eaf149617fc438c6730d2221c264cc30d148636ec39b83c50c9a291c2eb8a3b04221ce44b5896316d637546c88a5b0ae232626c8c0af015a019c0328b75064636426eac5d71476291c6dd8091011e023439b83c50c9a43ac39c8965189e08440dd8dd514b628bc5cb8d1314ad37561868a430ae21d044b5896316d632622ebc5d7149e36ee5a1863d1c4134d607682dd03bd2d0e339869b10e1175e2eb8a530c82038e048808f011a43ac1868d9d01c628ba2ebcca10bad21c63418a568baf2d0c4c486730bae295c33a8a4b0d0219fc1868a4308fa0f144c485d714ae1bec04780671b76) (ReplayFast.packedGroup 6 0x2abc24d8aac9e5f0f742714de5965a2c7c6f28b169e4b1dd4199876c9e4742a458e4f1996562cb45728ef7161d3c5e39c8b149e232cb4579857116193c36582857115d53c165938aef0ae22c2277fccd91d5d3be65938b131bca2c6a760cec114dd3bae589839b1599332e77f8af49437332c591474794362c945968b2915e62c7c58687470e71286e7758ef919961ce44b2896317d22f6c77f877f18d6286a77fcb0f11da2b92665cb1d15c2332c5854ef995be2c8c5848ef78a5e324a776caf10ae22c2a775cae915aa2bbc6658aec9dc714bc6714ee18ce61d6a76ec07300ea0c4a76bc6750d5a179c305865f126224924acc303157d157e3db855f12b13b3e0b9810a8d87073c361860c874b1efc1d2499b8bce266a766c29b1d970c7c1a8453b8a76260c29342f385e61312659c4911965395672a87009aa3379c45d87011aa20f3a486c7d3121a1602762c13d065937f6315861c9b6f18a46734d5d9bfa23de2d0859f11ee1e1c03481dd1c1a188a47bcd5d1bfa165c3768db711ed37f665b8dfd0f2e380c70684ea9bfb0ca419587891c1a01a404b8dfd0592188a5e5cbcb0ee20c445f24ec381da0b741654ebf860639c275ec3290656005a75bc4c314060362741c0ed1e4e0b846db8e7b83ae0b2a08ac4c5022a12fa599c63707562cca736c2e11cb937f600b83b31bf939761958e3f81d20b2a701c0ef1c0538be1db86229c5309e43964e2387ee0daa710c0171241387e37286e30029384e42387ec9c2310346884e0d876e00f2705c01712ad2e660ee8b9909d521361ea884d07b1382602583f282a701cc0a984950bb9310e16a80410e82310c08447c985aa01043e44e038dd61bb400a4dff942e049a6fecdb709d531e62c48c789bf3126c48b44558d8e11526fbc82b1e3137d635f8f3e822f126c08b87389be70b8c0254def8c96141c6f5c2e30ea137a61948c649bcb1afc6fa8d249bbf1ec45e04ddd8c3a3cbc30f4ddb8b4a1e5a59cc5e716713056376879080b3016460a49b380b226ca5f2c05917c9376602c8f2488a301642284bc180b22f02225c05908952ede02c8bb6974301645d04b9f80b22e7a6eac0591fc52e6602c8b989b7701647ca4b8d80b22e3200bc059002d36de02c8edc96e301645b8485d80b22172668c05919a12dbe02c8b6e96cf01645b34b6380b22d8a4acc05912b12d7e02c8b5e96bb01645ae4b5580b22d525c4c05917112d3e02c8b4e80970164025404d80b201325c1c059170501de02c80768d2f016434b402b849200aa6cec0590aa2153403b4cbd80b232f26ccc0590b36167465e4d938bbe178c21a84949b07016431983ef07d6144c0254d5f80b201dc5aa84010a411c4638787109ab7016400b89009a9f118c6a3c52917aa1484696c151183d344e02c85570ab601da688c66f0cd20a041184d0d80b2005c47e4d0b84fe08c2684c0590f622e7a673c059071241d42fc85fd140610f412d807699b32dac4c58de8996315c46eb49a785d21eec4d34c9988be0da42074c7980b2101403b854b0262148a639c09901e131963768796983f06040994b7583162dd25f5c6290c392efe1d684e297231afc55047678c921d9a5bac1830a4528de0c58a36968701241f74a5b8dba1e3a52bc6490e61294e193832521d5293e151835294970bb474b445788ae43a2523c0cd1525290e18e85b89477077430e4a378b0a43aa519c42f082128be24d853d0eb528ae2948521144f05440994a2380e215aa00ac059002927ee5518beb153d249e4938af693bf10ac294852102a210d42b5442b88ae10ac24b499ba0862ffa4b3c329113924a62cf88ad8dce1e3a44ec6e90f21224614386f290e3016400b894e8f37012410f476780920872389c2850ddd1bc607784e48ddf01645c846838e6622b2004c1e1001100763bc801c861b189c18645c98dde0274378458d9df627ea007c779001d15a61858890809f078402740098ef20022226c0350899066e344819a800f1de4003435d80663972196c0a51c210c367a78eea857327147a8423f8d3a08fa149c4691d950a0e2f38d2c844f02a411340e3806a0a4a062c6e10c4502c616d8712815f08f463940ab84fa08c2050c45f0b1902461f8845907e9023e02c801712150236658806980b2005c4f94067951a076c58a40658506016602c806501c6294a02cc059146601945298e0b146e18fc1868a4305d235e451d849b00ce296c08388cd19b2293c3d88a4714ae1ad42978d5a80cf36dc032c091011e0234875805914660c34521806700d201945138643015628dc1c48bbf0b92142405085fd1476288c5a1887103760b4c5278a4b0d521ce4688896512c6313c5ed8d9114b613143cf80c105721dc2055c0591466019451386430122023c04690eb061a290c05780ab094e02c452b8767149e031416682d316ea08745118a5b03b6259c523873909fa1ad44b18a3b02272f6c69540c580ca289c0588a57011a023c04880c50a560164519864321d602bc0558cd905b6291c689821f043a1d0452d81bb039225944b58c4f16d634945258deb0561031602c8a330c8602c452b8767149e0244047808d21d6277c05780ab1336336416d8a471a26087c10e874114b606ec0e4896512d625b435a8be9189e2dac6df8d250c1a184c5258733056222b443882fd02261dd2058c30d1486)) (q (ReplayFast.packedGroup 6 0x18ec82e906b0a923dfc824506b8ada0c547cf90698e7240ba832cae309362bca82ec52b06da410c2cb8587200f417450d4ef7812a3bda7d0c16b200e3e82831d017208a418c8088d4511c6383c5ed8b9312f63d8c82d900b156d418e5908af5164e418624d8cc4a0bf35c482ecca9208e415482dcdb3154636f45505059a05e234c8239011003a1f1454b505795c22c745788b15093635142f38ed8a0ab2b8c3e28af2a0a7033455b8ab5157629ec55f8a9320a31afc1688be0a09f2c745948b0b159e2c545918ebf209b38f46f04f639ec62a8a825cb1f15a22bcc58b8eaf16493e867d0816aa09340bc0669047955a3cfc6495045955a2b9400e8a96a0871e7c5b14bfd97fa35127d0c0971f4138a61438e28a083076c311500786ce1d1a7d0c9830e8d3dfe16284e68e8f1d1c2944b7595c62bcc3e28b288f13166c75e474782a2060c09943398d6a327a0b5c33907163d0c19c838307122dd43a38f8b06da0e2c3c482931a1a0c544a7816b124243ac7bf864104de001a0b5c33916ea1d1c7c5836d07060e241c587890526343448e803d005a225c5e680650ada0c543c5878d0b2e161c062866b12ae3eac4a0808f044208c41cd823704961cb400c847d079e22dc45a88bb110e32244ad891505f6136435b86b91aca358c0b58b5a8f133e2c18a85230a4204ac099840b11fa04d4038814f0296342c3ba866b129e1aac3c4892121d62ebc44389870efd1e26355891d007200ec01e802d112e2f34290840b062a2f543c480c50da2255c047849500320e6c2f0894108fa0f3c45b88b51afa221c5c9895b12960bec17b86130ade15cc380826b04761fd433f8d0686731d1c7c5836d0672062c14980171fca0e1c31f8fa11e8621c27d0c18b002e15b418a8fa11def32f400b89550b2e161c4ab8ef712810ce63a3836d0d4a3f941f483dd07ce0e1c31f803909d23d0c4aa894f1272255c24d8c930a5e25042ee83390bb53f9681b838d00ea34427bfc9210ada3dfa7d0c939194a24827bfc781194624e2792c92112aa255c48f891d146e242a77bc49b1ded1d1e7928f7f06461d1c1c48fa10c4e0c7c1378eff09e23f847ee4fa18e8e0c8c8038fa09d7f2aec58e8b2916463afc5524fa187120e0c7bf8315063e3f942b69041207a35c481c8fa10f0216144c4808f1c1635bc00c891f1d5e2472820c31f062a18ac81f8585203940e65908ad3164e2c643318af4a03b40bc46980cd0e722adc55e8ab90d5e4082469cabf165a2a445548ff911a5401e19186250c7a1d1c1c48f7f062a0c7c7f2856d200e1e044c48c3d207a0c5439c8d70a00f2afc710858501992eee5958ad315222aa458c8af514ee0e6c67c80411775194e6b8873912ca25ac4b18c3d1822221c45d8b6b17b6194c3bf8b91200e240c8058b16a00f2b2c5448b1115da401c537500b92062ad418183611b5d194e55f8b21165a2b4c5548b1915ea0c0c3ae85e70736182c32982f4a0131d7c2978add1ce22b7a7f9cb21165a2b945698b27163228fc5874f9f92ca258c6088bdb0f023a3e55f901d165937d65708b1d20122ca24acc959165928de24d8df493f719d47af495996422b945958b271dc62c3a3a3c31f06463dfc3a386390c4e190431f8fe512b228dc77f4959863e160c2ca8ff310e11d1e18f83231efe0c541b68fe50ada40f47cf90390e8e190c6b8873912b2258c58f8b2d1d1e2c924acc7392016258c8108bdb13f61e044ac4747862a1d1c51bc585146e388400e8d0ca07318ac817903f0b0a033439c9039157940fe37a8068a07325944b1902117d22f6c35590390b0a01a27cfc3231fca3dfc81e863b0c7a189481b856d063e3dfc18a8527025604cc039838d002e16140668d711f3e2af2805d00b0e7140f62b6831f062a160c2ca8e21002e34344388cbd12360c0c39c900b0c7a001a815d02b155140e666580cd202231ac5595037885a0d9c1c65031965a2c5c5948b25154e29d41698be2a05f2aec5959029803a2a92810c96512c630445ed877f203f2afc80ecb21164e3afc554501b85ee2aea80bcabd165a00745535011955e007454c500f96422b4c5938af516320e6c24d85e70d5a37ea805c96512c630445ed875d0f023fe2804cacf16162c5451f8b22a00f0e6c7d94d7196562c745678af1162a240c1cd8d710505400e84a89a09ff72adc33a8ab89ff32c8433a8b269eff026c4c18f7e9dd32b8458e8af1162a126c2f38ee912053fd67b58ff39fde3fc400e8aad156e2aac55a8ab9147e2aca7f8caa3153e2a5454e8aa1147e2a5a7f7c0cd157d3f962908fe393060d9c04b4b9197222a7a7f0c5951fbf005c5c34fdd89ca138c7ebc0151fab0ecc01e4fd187ba3f0a7e2cf790a753f0e1b283ba9f632c7c35f8b169f570f9c21984929f4f36545594fa593ce1dd250dcae116522bc424d8a1a9f43328c7ca4f9f8e7225944b1888717b61e0455f8baf15513e5e5688b1f162e2bcc3318b249f2b1e043bf8f050d6a3c327c5c28704fe19aa7c1c7bf0e593dfe0c581830a493de60a681329dff18e432080cd15562afc5578ab5156e2acc77f8ab89ee32a7c54c8a9d15522a8c66c8f629ed7033455e4f6997b6240a02bc47d00ad248e75789231bc13d8e54f8a9915423abc54a4f618bce18327accadf09362bba7a8cadd0bce2b6a7a1cb5f0ee91d1e3a380cd1e7f) (ReplayFast.packedGroup 6 0x2cac5968a9115520c0c1688c091ee62eea792c0c5068a189431d823106da40dc7928f191a3e28de86e8f170e722c745678ae1146e2bc286ec96512c62fa45ed877d21b21afc58b8aeb15b623b458250d9963e2bb458388ed15b93c961a2863b071a10cc062862504621efc752856d1e49433e55d8a8d1ae243360278aa4a1972cac5908b1915221c8c55482d11671431e37780150595431623283bca17f1ce45e8cbd11f5d3f167e28bf0a14b160c29043e98cea1c0a1f3cc1f0a450d162e78231018a05ac1a283e907ce42921f4c3e9170d0d160b590a3068942d680190b6a07f2adc6928ab4868b08c406285cf068a40fa84bcab9003a2a8a82fcab7003a2a824a8c8bd12a140fe32683e7812a025c81f4345818a173c11885f506da0e243148643070e411480b902f20d23cbc4b289630f8a30445ed852f203e40743be856d068a0d1e0668ab2868b0d1484b8524868b0f9c1f48983013a118482f85dd034e0d141a389db00ed40e655e8ab30a5e2ab278cc7231e31173e11885cea02b25ac53b88bb1f5d3bb67768b2a9def06042754be1a0722caa391d01515c9173e04d8983010108c647480c5216a18f40b580930462033404a8d0c846323a43df8be10cd61c8c2918231036a093c15185cf069d2f8635586d51a1a38846ad90eb12720b440278be08e473bdc09942138e46084c1a750bd81ae1302474c40b11d1238620588e0a1772acc2b88aaea173095418950b79cee215a85ac0c5216a18ac85750b582d642940628643215f24847f1c8fd003a246a507c40b0b0a148229dc713059503160628775141e14ec7f150a18a46149c2cd89829fc73f8c4f38526941f03143ba876d21421e1c3358095141d42b617c90a985ea429e0b6812ea14303143ba8523029e024c099509995562acc6f18ab4a0f72c1460d8ac69fa32a5454e8de3153d090e38482430e0108b617c82f704da08b2480caaf211e36ca062c0930189175e54c8a9711da2a7229dc59d0136175a062c16b12020e2406285870a4214ec850858720f514ee2c387a7211a1b443ca40c5a132240429d8b45071205ac85085971fa20314852c64d21470b6c4fb50a1968a1e5c72b87130dd2193400a89aaa13f1ce41cd909d92b6258a84cc53b0da205ac3d487908a7724041c4816b0a763de484c84c08fef053c3fb5099a0f6165c84c851aa1371e1c1a7509985ba27da84bc13300e6052c1c683e907ce1772480c9010b0e1484291903707d20f9c2ee9093829604ca7f2cb0701762c124e5c15913953bde038823092033bdc7f286431201424677d8a409203246c4a78955128223f449c890105a20e42847cae90a5e2b5277bc16b06da41ec2cd8ef7129d42364c190770b361e52649ccad028a324a844c52f1609421e33482810cdd420e0eb8288a1032bcc5718aa7185229d283fc6b50ae2361283ec0990ded3a6e55c8db31545031672b8e9b134616743c380c50cd609f4034507b8f2e41dc29050799b5e2a7283bc463130541be18182f8a0d70b341654231812a08c2831c5210a4e06160c28f78a0c30e74268505f87d20f9c2ed505d950e2ad40278a9ea07b0a7c396501da03a1ad43578b10a03b2c4c35f8b1a9fbb2b8458e8b2315e241845944fa18d5e19d46d34da9963a2b3c58a8b2315e22ca46de8da91d5d11ae2cd86e708d51e262cb84e28577061c00a42798b2e0aea0b5c16b04f23e2c1918fa10f12190431c8f8b0126248404b88fd003a43aa7d0c7470526062c00b478982d62f9c19182791f163e842a28789031626142348fe10b553e860b58be7064609e47c5852b06da334c1ee86290c8618ec71484e31f3f41148178f7f8f8a3cbe8088af49c53147c33484690ded2f9e25d8be68f130c8c13c85f502d61e2425d8d9d1f1638a416d82a1058600dc10a4e29862a03345598abb14f62afc54982d10e76258c5ed8c6b155e0c847ee4c25819a34323c4c36d19a62f9c1ee86430c7614ac27190488e9f2aec6d98aa48e8f10343a342bb99a62f9c797427982d614ac18a836d1f420aec1bf83830e9e09e431c86270c821e24612854920c530963138efe8f1b1ec45b147898316165418f80168d172a44554888b14ed09fe0668ab31ae62aaa13cc74f05760e0c1bf8fa1031605ac2fa843906da1e2413c827f16aa15242d5809d046a2d8c5af833704bd09fe295831520be062c18a863d20a616142e285c31c52005a13cc74f05760dfc7d0818b02d615b42fa852b062a16542c180171f5609fc13c878d16aa097c3b48e29184a2cac5678b2316161a2c3c04c258e72258c5ed878115a62c3c6c08b268f1b3e842c1874f0f120aec1bf856d062a414c31e878c8f131d3c15d838306ca05ac7d0852b06da1894315878920b21524824478b8a9601da3c4c18b0b2a019400b82870c451d3e15d87891f410aee7d0816b184a15141c484bb05761d3c3138eff0b2a0ef47bf474f857605ac612854f071215147d0856d062a1d3c3c58d7120a61ce431e8f9e8f170aec0b58c250a9e1e2c7d0478da09e3e7c39c478b831640f23a7c2bb02d630942a78545062a1894315901c857705ac6128d9d09760e242a28fa10a561e2c2cd8fab0f1a0aec3a7478d8f1a1e2c0da905c9ff7416c7fd875aa0bb062c2b68329123a250465e8d81003130967d0816b0bea10e4295836d19a62f9c61283dd0c86))) (q (q (ReplayFast.packedGroup 6 0xe0c0224209808a0d9c4498521008a0d9c823820902d63ae468b4a1f8f4a0d3c03787908a77287c29d87909d7342843d282df1dd1345e68b804506ce411c104816b07063ae41bf86270c823fd275cd08306ce0dfc1c0809d092a149c3de8eb91dd2052c3a485e4a1073e947e2905d8b2a166400b4fc58c4e0dfc77f4fa58b0a162400b4dc59b8a2c1a774c7f71d71345e31c8209808a0d9c104852093cf30e41208d16841301141b382091127149c0408fa48e2b160c2d7856d21961c5455d8ee9219a2a3238ad0cb0e7225ac4b188bb16d62f6c64481e70f02224c82e4209808a0d9c0b590470e2a3f141b380810b36005c2938eb900e208cc0a589e704120d941bf908d0c990826104829b21353f1638a85870b363eac022836701023c667e280169d230a748414715808a0d9c823816b0e29234e15282db06911c561b385271d7201c4119814b0102279c2b6836d06fe0e0c38a8f190c563a444698b2a9d2341a484b8e9120bd3c662e4864d1e32005c104c29b06920824144471587060dfc1b385271d7201c4119814b0102279c1b686251e32005c15ec29f069e0d2438a82bd051142363768f28a113213c0e9505da0ba2b2a835c27704bd417656e8b1115da415624d8cf2a0a726242f38d6f1835411e04088e9210e005a81eccd91835403e24d8f329fa340743be4fc58dbe1ea481e4f198ada16542c28a37946e3c627bfc77b0c253dce01c803b20d53cb680e8d869e4b2b2c58d8cb1160d2e1633a8b851ce13a6e4b2896b182224c46f38e9a9e271efc7524ed3985229da74dce711b7a19d40a387030cbe198412085ed0fd139ae1188ade9cc724c432f4e558032198c48f4dc58a5e2b72622c669210e1bda2d3c09d0b4d2f9e83184c0970f403c57249858d6a184a2d6c09b1ef1011602285ad0c72190485746cd8f720c0c445465385be372a2d6c04502d61e945e387a517ce1d242d681210fee149a2ebcb05153e3cb430345ad8e861d243c98791211a16742cd86e9218d11c60bd8ada84f3423c5794231964a14bc584417ba1122c5a090c527010204ca062c7a30d9901160628be7008a153c66986430c7604842a4854f0a560db45c390488243410c022c0c5008a18a43158cd30a8a048413c8121008a1894062862919a615143158be70a560db40668fef155629ec5598ab915263c4c23e8d8112d615b42b888bb155e39ac1e74121808a1894062862919a61514295816b02f6048455d8b2916462b3c5858b1d1d7e11f4552867512fa181c6f3856d1ca904860b580c517ce01143148cd302f618942a284bd0c5614ac39c896512d625b460888bb1b7e048482d8e9b19c62ada090ca1706da2a3c5928b0d15a235cc23e856d1f5e16fc3cb8c6514ea063c375907710e2398c090417b9cae1b844c24045846203145f3836d02f618ec31e8cd30a8a011413cc0cd157501162958d9d0a8a2e1c0224213871e0a0a022c2370e7225944b5896312da304445d8bdb1b7e079c0668fef135a27c45558abd15662ad4557875f1a5631ac2b886cb008a11c20bdc231018a2f9c0b5836d04262c545958b230d6a09e46698acf0aa236742a28b0b08fa16b43e0864d054205ec827824f0cde147c05084e28b5b2c2c56785ad15e109e6321902e842708c40628be70a5605ac1b6827919a619342a88d9d0a8a078411b87c10bae0a840bd82fd19ee2af450c8a55165a2c5c5928b0d15a21ad46c0847d0aea15dc39c896b12c6379c5ed87091eda38ca0bdc21306960b9c0d58ed3013605ec1de84e88baf1f0439c896512d60a8460888bb0bae34141eec2db069509e65f3852b06da0f741c4864304f2138c2b68583019a3fbc53d8ab515722a4c35a845b85a2313213ccf7f208908c60b580c517ce08c413c8389177614ac1b6845b15e2194c44f80951b31194e58a8acf07362c2c5948b2308fa0f3c45b8c110e9d116e0b580c517ce08c413c8389177636742a8852b0ca61ce44b2896b18222dac22d86ab0da231146828b1715e62b446168b1e988b0a8c3d4834f188a0d2a22dc7a9036a1e5422d8faa988b0b747698cb68ca705ac0628be7046209e41c48bbb06da194a5ddc7891c9a119c1de46538a561ce44b2896b182222ec2eb8e9b0ebe194c5578db31531194e7e883032131175e58b8af3164a2c346f18ad084f314ac1b682790bae2ca45708af11a8a383c4bd874e8baf14ac823873920aa25945f48c111b66175a118c16b0b0e1eac3c940c5818a1dd42e78231206e149c04089e68b9f0e2c5af4345811617ac6224231870e2d7a062c0c5068a189431e863b0b9e08c43298bbb1f8a033482989f1145a2aec55b8a7b15662ad455f8a9305a21afc2f38f13189a25ac0ba857516d61b0c6284bbb977615b42c180cd1fde2aec55b8a7b156a2a4c1688dc497770e34039903702661492329c0c5068a189431e863b04623c9432980cd15762adc5558ab3156a2afc5578739073615c435f909c8ca70db431d86250c7a2eec867836d0c76189431e8bbb0f7e16bc253873912d6258c45d8b6b17b6079c7b988930ca61e0428281a90ada177a449d05d06371afc2f382831a4a1df401a8271089e05d43f78909112615f418d8c1b14fa013c54a4f738e7225ac45d81e712ca313c60889c9156e2c7c5768b1115122b2c5508f4505a20e6c3a98db3079e108485b4bbb957e) (ReplayFast.packedGroup 6 0x36bc7ad8cf7884e42d2674c4c919ee03342d785831136345c67486ab0cd210340508d71807213aa68bca7914ba0c0c1698c09004e03045f88a7e99d3341439d896317b61dfc0278ce91529341616882d514bd33a618b8319009e28a44f68a5f05aa01043a08c4d12d6258c07e88bb17b633a267bc9eb152629ec168873b12c62f6c4b588bb10b62aac51689f1189a1dfc2b6831519ee2acc6828a6101da13ac05090871a6934162ba817505a21cec4b5885b0082338c6284cf782ea28b44f884c90b5e226c530804119c603f4674c90507320f5a671c1cf21ad27ae35589ea997305a40854c0787aa0f5c20e8482970f15ec3c2419b8be6066a104c63d0c76082452c89d916322cac55f8fef165a2c845488aa9060616bc1688c090e7625946088c4f029236cc6d78f45095639dc26d4209970e295458b8b29163e2a3c5538f6b05a216bc104873a970f2e1c6038b15163a2a345528abb009e03341818d711206160c4c38523110e04ac80d4c07980e28a45498aa1153e03342d78739041325ac4b18b6b17b60822603c73912ca25ac4b18c3d1822313c4438b6b17b632e40668db31b5e16bc2138c0719c628941048a8899c70c0c0278f4505a2240c3bf878110422f2473b8a49141a01aa65cc96317b625ac5b58965182230f44d68a2d15562ad453d8ab7207e0b4435f900b05063134616838f089e0e542b68175155e0d74275814901ba03b405b8c4314c1301e5438c071621318e1678108970f14ac5c38b2b157e2cb45488aa91b660b446744b87970e2c5c5948abd163e2a3c553800f20a12e1e2958b87162a2c743a78a8d154a2aec4ba804f1ed12e1e295873912ca37b44b2896b12c630f46088b6b17b61d7c5c38a8716222a7c55a8c07809e402a5c3cb8714522a4c55080cd0b5e08225c3c303135a28b453d8ab705a21afc10485e70cf61b0c4818c4d0aee15a25bac73b17ba2cf680e877e966f261c51bc3f712621972511cd9d0a45287e5688ac10a5e2b1a4edc59b14b525be568839b15e5256636e872c912710341b586690f17119c622474987520daa38ecb1f17fe2c9238ccb17163e2c945688871129e198c2038cb915e5198633a8dbd0cc214ac1fb85208e2b131459e84be874f0e9c04b46578936373a2fac5470f15171e27580eb0a39171605084ea8b87005c00a896e8b83102c369866886370c2432b4297a0a634aa125c24b09d5097e03a8a22849703b428e42098636240a0b5c1b500ed015e58a8283163901160cd86270496015c0b587930f3e05ac0cd80570496395c3cb90770c2e1e4c44f82090a560db40228d4707061eac803424f95a62c3c7cd8b268497224c0cd86250c5618a402b8209087214ac1b69037071a0d942948151183e04cc6038f9e8337092c15e819a8497082421c8057112601141b3837f033618e40b5852902a204cc03b856b013605e43de8d930e920d3412a8350846b0544294419b8336410c0228209033615541b380570a5204cc04c809b16aa0dfc2fa843916ba2d7c3268c450542276a063c0c700ed066e02283671126015c104843902d614a40a8813300ee15ac04d809902f208d40cd825f16a6093c12587ab069d097e3798796846b01141b380570a5208240a881330132026c21c807711260dfc1b285f50a560db40cd864d188a08d414b8da916ea0a8412f82fd19ed066e022836700ae14a41048151026605e4449843900ee0d942fa816b0b82066c59b8b530e32093c1a745c18a5205440998179013210e42b580770a560db411a82970f7e0a8c1a8825f059a415c16e873f12ca2fa46088d0521010a5e0a88c1f09d509fe56c847d158103163d58cb680af015c31f80c50b2a165c2c18057052e082428f856d0a56189c3208c451fde3f444c68dbf04fe425a062c057057a031214ccaab15662ab43868ab4818b082421c816b00ae0a6406288930ad605740ab8071052e190450f42bd8f62375214cc29700ae082428f84390c4e18fc14c8cd70cd2224c7e2838c8533015c10485c10b8a2f1a14bc63900af1c7402b859704120a5c02282990a9215b4295837f057a18ac8178fef019a425c5558d8115650af615e8b0b16462b3c5958d7318c63f4215ec2bd0e72258c5ed8fd1161e360456942bd857a2c9a02bc29904120a5c2a48b5511261c7402283650ada14ac0b5836d0bea0dfc2e1859b0b3a005c02b86ed182a188c3b4827d20d5015e02b8b0b15c22bc458a8b230e1a2b3a02bc0570f8a2bbc5748d811585015e56f8add15822b6456a805715b5170e38e829904120a5c2a485a706da10e444982350bea2d542958b5f04be0a84824429996ba0a5e449871d008a08242b6852b06da0a5c14c90070b2e0dfc4ac85c30c56425c817901719c6417a2e1c9591bea0af66518fd085330a5c14c871d008a41741048439112615ac0ae815700e205ac11982bc8533224c14b871d008a15b414c859b0b3a3eac78c429986da0dfc3128a36852f0db4104852b0b06161c44982990872152c03b85c70b8a01147d2871d0ada05ac1bf8fdd052e18ac82c4297970e193480e8c4d052e0b341a84299808a3e9410485c50b8610e42a5807705321cb436d871d0b0e224c1b6837f0c7a1c5238ec0450412147c21c852b16a623848438fa520ba005c2ce88931a2201c4127856b0e3a31141b6862b20911c7638e876e9127)) (q (ReplayFast.packedGroup 6 0x357c0398f42840b07dc2b4902e83ef15a400781f719462d8c3db8643203a2cf47e883150ada081433987650a420fdc39c83e792ca25ac4988de707ce19742f38ac9162634a458243e796362c1c79d8700840b066c53e877506220f9c10285fe87cf0f9c4d54a7d96aa07142ff41f78ad2003c0fb867317ca15545b187b719463f442b6901d20be033455a8a9314f6179c168873b14fa25920fbcca316c61edc7e8856d03ee1dd4188830f1abe033447e41f79fa22cf40ba901d0a562d542a78237212e411482f80cd135a27c45168ab5152629ec55985e705a21cec3fe896512d63fac5f48b6b207e182c2d986c306ba07dc24e8357192529f6498852107ee19722b4cb5d001d082634d85491a35003e0078209165615a45548b2d19522afc0cd8daf0ce6224c49048e992d2259238ccca1126515a66548e8e895b14e429b8d06841312b416d8209154a15a455d8b29001e066c38c8987182236bc3a786730a56224c4748093197a3e2c4fb4719895a15a41048b15001e2c8c35a819b0efe1df418a856d2146103444986a50cc314a40a884508ad3082400784ad0c862b3c58e8b1516461ad455d8a51142a3afc827897b12ea16bc6b78bdb00ae3abc7e8877f1eda0e6418c80fc895b003c104902915750d162f4860a846b114c227894b1ade0a0a104c00f041208d43219017068a03345ab84ad208a00744f689a91452405c84b9069202225944b185690936304418b8319186a18243fa8f81060d0d16321909703362ad453d8a930d6a0b44626856d06890f8627583e109c90d1653d8a9305a21cec4b28c1114f908d639c800f0412193454081e1033608d42b4866112c62f6c50c8a55162e2b445928af30d6a25141a246618336003c104864d150208d44b18bdb12ca304418a86610efa40b416d8daf0ce6224c4fb4661862a259460881e10ada1dec38c86611ee625a2330ca2913da2a7c54a8661153108d62b4831521461034449836b08a22da411a852096d31384058905c92d3313c60889689503066c55e873915722ad435a896512c630445ed877d0ada29f647e87198d4a224c2958ee08cc315e41a2456992c62f6c3bf902d1f3225946088c3d060636bc339853e8413003c2e482090c8615a438c82cd0cc21ce4321901d12ca25ac4b18bdf1822221c5b58bdb062a3d8c8258fd1060636cc6d7856d0a5619cc0cd85210a4604ac17c82210bfe081410789ab051206044ffd0c7080e27da330c00f0b92082432185690e32078480e8661143229545688aa7164a0b4c53a889b161a11f439c896b12c6379c5ed82430e123db43ea87fd1c65198600785c90412190c2b48719059a1ce4321901d0b92066c4b2896320423044443893117b60c5482d8fd10a5615b429085230cc2028409586730eb227dc27582f90bfe101c16380ef0442083c14485c28e331cec4b58b6b12ca313c608864303361c647b1904b12d336bc5cb867316d11c6680e873b12c62f6c3bf831512ca24c46278c11189a15b432187190ce619844b48ad08e33066c2ff8719038a3c9c4f5ca231b3a43d24b4c4c90e76258c5ed877f06320c5c4b58de712ca24c46088c4d0ada198450c8a55164a0f44229847d01f919866d7875d15462a8417786608e33190c0cd85ff13fe06ec0e28205041e27dc11982cb051203bc38c85c320b62e5c203852b214a3fc22b4d01d135a27c45168abd15562ad455c8ab71526198c557856905a6298444d8ab30e722f5c6f045698cea1cec62683d1204211f423c847302ea3a6c13680fc841340743269097202e417c33a8209003a033454f8a7916ae15a427a85831136138c682838f0e763b5c81082ef12ed15a68228f2f20d2126c0a48964895b13d42c184e3075242ba104d05f212e19d480e89ad145a2ad453d8a930bce0b4439d83d1189a25944b5902118222dac0ba8e711b7a1b0c20f8568801f08240078b2d157e18f4344819b15520c0c2ff8b2b15222aa416881bb1759003e10486890c7618f437d819b001e2ca45678abb095a0332444c7d311ae301a410c7cd121112b65528abb06062a3458a864f009e14fc4398d6f095a2bc41cd882113d62a9455d830314a227443bf8613130e07946088887056e1d3c7c7875d028a109c838482190e62da45cb44ad913629cc167888b05662b8406084ac8a7f22244c482f50efe0884702400f84121a2431d863d0336003a035c1731971003e0078969019a16bc39c896512c63044627888717b614fc5228a09138a2c5c5438a9f060636cc6d7804f05a23d6c2138bdf0f02208473b806a8a7f1ce44b18bdb12ca221c6088d1713d228945478a7d14f22a041818db3128a0d14355866b0442364c17c877b21ce04ec29f8e2c868b0e6c4b58b6b17be306c309831706320d1268bc73913d6345a6d4c0dd022d364e18182f49a2f25ac4b18bdf16d62f6c64483150632013c51489a9152a2a641cd8c1b128a3a1c30985e901ba07241ae82cb01be33a616e8a5e92d327c45168aab156a29ec5498aaf13d60b4439d896317b62514644896b16d60e6c743877f189a184c0b98968801f13246748a1914aa2c5c55e8a8f15a22a9c7b5800f05a216bc39d889b12c625b453a8bdb103601043bf878110421b2c07e88a91d9d33a66748a45150e2a7c55a830305a2033439d85af113625944b68a6d1822313c40d80271b66) (ReplayFast.packedGroup 6 0x423e6e0800ea0d71a940495057864a415a517c52f145d3f267e48af0a0972c4c7ac83e716353a8e23184109a9f153c7b44d4786521e5a697c09b080e04cc2944d1d98b2148c12c8b9f829e01da00dc01b2086003a3c4c79f173d132e04d80990de5113655a8ab915562abc3318ab684971eac610401b801e031400d41918dce3a8a096c4671a9d006e09682bb0322006c39c896304962c5c5718b1f15e6126c1f3c5e71131092e39c824b12c90f862f483768037064415d9099025a006c32686ab07c2037439c896512d625b4627824b16d6206c58b8ae3151e2c7c7b080ed154e341453a8d75019e3472125cc1112623fec2958e6b08e23c642908675211d064684c82bb025a0f9c37982610132006c32686ab0336003c7b4852b1b3a153411b8d2f04960fdc20883550f122c9458b8b0d151e2c7c57985e714aa28644ea873912ca25ac4b1896d12622dac6df8ebb17fe16cc44c86770946132c3e5844d0b7206443f64789995241aa1f3d09908c6026c515424b83363da429485510265006e09682bb001e190c00d873912ca25ac6088b6b215e1ce44b58b6b07ce2c9458b8b1f17fe0e3c125878887cf259460883e71ff5006e84c82bb025a351c379827b050a0264448864303363da42958d9d038a35fc7398b25162e2c345688af3209611f41cd892b16d622f44b583d70e8200fc00d4e738e7225946088ffa9aff066c7b48d9d0aa2190c79382db009a06ac6bf83489a8f190c09690990576003c23384631a8e39cc39c896512d630445b590afa096287c7fd4e73a132119c00784631a8e026c321812d03360aec7b4873912d62dac739904a9f571a9448dc25f0cc11d263a4803907c104b684c800f0dd21b9c0cd90a11f56003c0cd90991236190c37386e9025a024c850c6610d2a3edc84ec24d16a504b66868d5b025a43aa2e3c901153117162e385c304be148429181810b89246e007819b0576193451190990dd21b9c84d85c70782257c48d8fab812621c248dc19b001e1b9c37482bb0c9a288c84d85c70782257c39c89651822246a5ddc67308a2199c3ad81310a5614922e3c00f0b863eac33083bd0b8e2eea330c40d0d4a19847084a239446426e0e28fb6a133386400750938d5a066c0078e4d1f5641242a88d9d038a17fc3398701129204cc4988529211f0fdc75d50838bd217ac3e3844d2192134250fce6b143e09e42388eaf1e310f9e2958e6b08e23c6429086750d5a0fdc1f3491b96c6246a75dc5e71d7541ae2958ffaa0d315446ce84511f6e09343354e7383360aec2958e731b39416620582509ce719340e2873912ca3044739875a9ccf399c3ad4d2f8a9a154427783e10f12307c1d48d2e9f8b0c947e2504f85420d2244fcae315e633f455342bb8576003c44f8d990dbe1ea48148790913f0aec007904f113d414636f83250f29227e828889f20af0cac65e50518652227a827c00f209e276a15dc00f057618ec2cb859d0b3615b439c8963191225ac5b588610d561b7c705808f002e27bc48e42bb801e0aec44f41798bc205e484942bb801e413c0cd82bb0c761ce44b58b6b20a20cac19489db0f1e382c04780170d56247c616891ca0a743ac1818d0ca0a31b443449046a09f1ea400750498a4613140c18f78a08f3e2c33589d30bfd40fe36f8790a0530cac19489db197940863d48cb6a0171b7c43050078d5621827eeca45180e28c215dc59705763f7278ccdc5163d0aee78c83e113b6227c36f82ba9ffb04cc00b8d2e9fbb165c78c89db113e1b7c7d585c29f8b0cac4384fab8b2e061c0c185290b8b0f842e24f9f834e17827ccc2e706a13e066548dae9ed3148c7bc84c49ec710348234f198b2e1e3a774c6d110c13b862c68fcc9daf1f1444d8af49d9f418c2624eb9880a418a74dc49b1e61381654982d314c1375628484be9aff096412a82149abf1a5c3ba43ed892e0fb269fc0b701a5346e06e80b09a2f3dd444c4cb986321e12659c0171281312e67c80cf18962592650cac30ae22b1a649c0a9014a16fa102c5450409301e05480a314722f7e1cd83d6965f1d6c6d79038944736745118521080a2cbc2624bad956636cc54e4b6985ce06a41a9491b91fa36cc48d4b6392aa14bc4a04a818d920e7c3054749881a1d22240cd7f2121099e468848083f33ff43bf826704e207e253ec0350066184251bc30b1a7d206629c88190ebd23a622784cb06be0e82460c7bf112706a4659484b892213d42ed424f8a8a300a102c4ed097d042e06e810a825b0b44474873a80af2ad435f8ab6801f015c007819b16c61edc09686910bfe212c7f7412d80ae003c5ae8b2716322c843568b630f6e2c3c5958a1d13b229645548abf1fde07843218ad308fa1ce44b2896b12da221c6f38b6b1b7e3ea4127824317fe02ec1cc8265052221a443587f516b20c04096819105ee05d42de40578336003c02b86910bfe0814425c1c51a222d542b4c4051e8508160cd800f00ae1a442ff856903ef224c4ae866b0cde102c04a86f680af15a4007819b203a07dc58a8b2315762c742f38b630f6e2c2c10281e10c862b3c23e8a371312261c4c58d6f1262379c02b8d251f521c241218395073209941488869109623040e983fb0456199251bcb63163a2c542f38b23203a3f443bf856d062a428c53e86730eca1c042908a37129129f62ff81c516aa)))) (q (q (q (ReplayFast.packedGroup 6 0xc0c33a85e71ce22e140048e4112f608ac11482250522233c812886a8d9b348c5ef8ab4866f0b5c00d874d0f7623e43a884ff1af201347d5803b13ee0cdc10e86cc9a4714bc7f88ffb060625ec4be8e0f10e6379c76080cf056e3d2425c4cb180360b5c3a687bb1af22ab456d8ad9152e2b041818cb11f562552658cadf15ba41348044c87845634525efcab9156e28fc555487b8946348a410c6090a5e15c43ff81251dc111c621c85f885af006c08388cd0f4a1ef416b8b1713aa28645718b0d15e62a9c5968f11215e126c799877d163e3bd429586a5129d0b5e00d88cd0f4a0b7c3a887bd020e1cdc16b8aeb15aa09e45578aef147227f45748a9912022bd418186b512f625d44bf80091c1e21cc6b78bdb1b7e3e543ea877d1eda33d487387f50ff221ec458847101e63f0416c8ac31f7611f419685be88e327f44dc8ad50a2e299c1e280cf19f60adc39988e9204a06b430a42d7803623343d287bd020e0b5c7e08471153e2a5c54e8aa915462a5424d8cb088e3006c46687bd0f4a041c16b8fc101e62f7c6438471156640e48648ab888e320842388b0516263c34564847d0c0d20865ef801b104237d435a8e090a561a945b14e09893636cc6aa897b1f2a34ac4a28e0f119e27045028a4121ce40d42f485eb0f8d37d618189cd142239ac5668db3214225ea410c49b203a3c947df86750bce37d44104c878fc22afa5efcbdf15590b5e00d88cd0f4a1ef40838c87152e2a745548a5f205a14bc2b882d6990f006c46687a50f7a041c7048ab5155a2acc81c8f3f157e2ae4530857119f61ad46434e09803623343d287bd05be041c0668bdf0fc238247d589f7058600dc865c337043938267f4901d1c123efa7f4c4710fb629b2704c49b060638243ed8dc50bce14f473847db8fb636ca7dfcb09139a28447358f051fd138265358fbf14dd1f8658c87e121992f7e1818adb15b22b9456f85710d6a1df44c38c11201236cc7d58b6287872d4c3448f070b8217e428684910786432c7044a4b93b63f123f0c0cd03c22c3c39189d9143a2b945548b270a5e36cc4bd8e0f1afa233c6658cfd1a7640d42f485eb06da29dc06087c30bf21f842288043034a292c569847d17bd292e2898a4aa19b2c3c7fc8b210bce28ba865c7bb134e0a941f287309f7f15c47994f079e0e1a242fc85fb206e3efa850ce0f02e63d246a24f078d1217e42fd9037038a34420b9c39b093621cc64588cf056e415426b85e90bd603240b98f0692a71f744a94fe3a06e3ce68438e9b93a619ba696c2ed1f59263e3de898e98931ef44664b538f7a144479c499b965a2bcc7888e9a85af0b5c695497984b201da490c4ff12f107de21e84350e61006e0fb878d003520865618ca11d351ee60668ab48f673b6425841f783ee35fc00d41f783ee2a7c69681f716322ad400d8641003907de00d8d7f003618fc0fb882103ee006c320863f1a5a2d4c366ca470d9a001c7fa8fab11f91b367f98fab124107de00d86410c7e066c69681f7211e3bfc7f790a11fc507de00d86411a5a405c696801b0c7e1904865801b0f6618fc32087bd18821b3416f819b208a3cbc24d90cd14f62aac530839b019e1ee41678c4913360ad417e8ab7037607dc7db8451034e433e1a68353063e0a9a866c303003a1a2c5698a910f7229da366cab915de2b7c5458acd0d9a29c23d9c01b0f7a3104320863f03362aa4551902d14f22a5c54a8a9914be0e6c24d80411336417c0fb86730d2a11442fa81a70f6611b4380895107ad07de0fb85fea1973fbc06690b51e5e2acc81c90c98ae20a6285ad097164d42be59286b5165941f604d907ca133227c53a43ed807a025c1f65093a03a1ab4590508f8a8a140c25f4f7795ba2b0456c892315a937d62f38eaf124a2dac6088931131639c47bb865e82ef05dc3ad4d7f8f4a32da696c639003531263dc888a988314446184a2394461392410cb8f10420e4a5dbc36305952d4e27b8c491447138c410c0a106c517165c88aa8840b094c12c834e83c7153c5db41918736266a00dc00f0576006c0c88b23162a066c58e908f03c6190c56785c510420814585847d2126132c09686f311221c4c13d8d7e904337d43d5878f188204b444845c5965219d458a86ad0bce2bc4616839b124a35bc498894b0cba37841fb8b0b0b8a151429045c595c2126c4cd41e38576006c0c8908f03c50d8e2908d2d0a51078e5468b1516462c7459486750d5a2aec2f38ebf154a25ec18188731ade390430681e303d20ac20c8c19b0036003c1b18691032217fc2e2895d16a619ac3748749812632f22e2c6910bfe426c5aa8d11080a34721b1c01b06c615fe352893886c7006c0cd82bb001e42641b1864d0b8a031455d8b290dce1ba465e8327151a15fc57086ab0a562c8c5858af1162a294450a89d1154a1d3c4bd897d1c1e35bc7e48de71a8a40d469d85b30bd2314c4148b508b8b066c3a4457f8a5636747db81bb04b2094c55289a5059a0b3c1a4819f14e50d8e007801b21321b9c3748cbd064e0584355852b1652066c15d8b23162a28544e887790c86288c5678ae106c62bc424d839b154a1d3c2e2897b12ea11cc23e8e0f119e256c2bf90350bd617a441045c58936294450a89d1154a1d3c4bd897d1c1e233c6f38d3b19fe40d42f585e904862d421b1c00f0336288c32183630b89) (ReplayFast.packedGroup 6 0x266e2f3856d0b3616743d2810716ee30743c6899a983b2adc4b38d0c96ef2bb44b38e0a93371e944cd85e716ee0c943c886e9163e2c6c78c8b070e1a1f6c5658ef114dd2dde00b8cb310e22d8c00c870d0fb614fc778891893373d444b3888c9127383c645868309a121e63978da10e5103fe07f8aeb15b62ad4582889305331e3458b40ff80c215b408380ff05322bd457786b50efa261c60885c70f1a2bca14cc1070ada21e44cd8b7705d61e3455c90391f5a0a625bbca610f1a126c81c8b76933721e407f81070ada1e3424d899b11262c247be8b0e933742bc4cd487981fe041c2b68aad15be2b6457286b50efa261c608878d0e6b21e439a85aa90f32b8c1818daf201219cc470473595ca15b456f86b50efa261c608878d15b22ab457183030ebe36bc804852b0ce63d8c04940ff8f4a16742cd81070ada307439a8aaf15723434192879104f61ba443c82eb06a2063c3c68ab715662af481c867501fe1d6a43cc7a5064a1e443748a610f1a2adc55e90390cea33c467e4735820e166c2ce8c1d0f4a15b439a82eb10f2382c192879104f60d440c7878d15d22bcc13c888490f31e3424d87a510f22c245868cb306060c9444c879112ea1ba47388b0690f3126c17587a511263f146e587910a261aac6fd839b15a11cd62ce859b0ada1e343d2873515d22bcc13c8e0b14ce0c0c19280cf1b6622143c8897b031e09ec4398f0906a11cd63d2849b0e6a3f143c88713119623c47e682df1c6d1cd624d830311961cd447888791f9a03744498a6b1966222c0588a84983b1e9444683250f221ba43c68adf0f4a2b8c7bb863f11992dde76c8cfa890b0bac2898484941f33f453b4893893614f221bc7bb086d1e8619287a0911b005c4aa47a18f4240fa3a4c5130092192c76d85ab031205fc72c453f802e247221bcc1d019906e621b849682e712841ce891680c30afc00d8b151e4a22340dc8b231576179c6ec8b2906062c742f585e915e22b8450a8a5113a20314595902f0d6a00243a480f300c219cc6d7897b12ea21cc5ed89451eda1dfc18c90e70ff21f1c43f80c905b20aca030c303112603cc24d8a5113a20b6c35a8a15141e2b3c030817312f614fc3ae8a3703de19fc78a4173873635f46b781730c2606ec0e4860104360db401f83d4941f1a942878049007232d2449c49b0a56152c2fa875f08a207144bd86011c1e2dda3a4d02f15762bc453987db0a561a945078523133a02c43a441b98bce2c747e98b2b0d121efc55d8dd916520c0c5708a1514a2274457881b910de21cc5ed897b0a7e25143a78a37062a013c8738537151a2d6416d82a5046e0d2c623835102aa01da0dcc5e7163a3f4c59586890f7e2aec6ec8b2906062bc457081b9015a29cc4498f0696a314ac2fa84b3206a08dc5a841b991c6383c598897b03712236792855f057e3c9455d8af115c2126c58a8b290606226439a88cf12ea21bc4468ff11d7e0314595875d0ce606e27f9c2a1038a1e6a7f8c2bf15c22bc424d8735111a22644378975119e3c9458a801b1fe21a247e981b9165502b60678c29015a0ada0dcc98915760c0c50a8a5113a21d743a78a37128a14fc29b8f1521ce0c64123823d000606e27f8c2bf15c22aec578849b119e262444c8975162a285452889d1163a3fc459583030eba28dc48189450cfa19ec78a4ff19e4a1efc15f8faa919324d44644fd38d121e9c36887950e4e19a48238491206d3eae81487929e4b0afc5708abb162a2bc400d8fab0bce2c747e98fe30eae410c34886b91e4a03342fc8387038a2d547a14fe39646179c58e85eb0bd22c2c50a89d116520c0c297875f1f7e25ec4bf84511c1e36fc09a88ed206a22863e1882f11422f7c20e847d06ed3f4e5ae85e7163a1a245858a1513a22ca47dfc52f060617ac2f4849b0ebe1f6c4bd897f1c1e36fc4768f95206a0db43e18601105e22840dd8bdf083a05cc1bb4fab857e3d265708f4915753e56068853109653d265858af109362c5429e8b291e92410c5958eed1efb1ad47984f4996162bc424d853d16522d745914f2589262ca277fc73321051fae36387ea9d9b189c76643078c120c1a77dc7791f293b062d7800696fb1bec760455f8f6e157c5be8b5e9b933bec6e44ee198c23f4a766c63f1dfd1a0e01a868287db00dc1f644cf8af2133a027c779009d32361cf8c8c82a7056c0a941d18bd60742361c5e70d85092e2c9824a9d83180c84947478e8e1a92729c2db1d99390627c8f7c9c670b448114dd98f6e3762691c7a920a12cee1b38b3a80b3097402c4cb196b2341c59f81d10f8514f6297853d1b651e6e173879a97bf126c67d85b70b7e15cc0cb4b859a0e3fb43e1857320c11ae634885fa83a31ae40e8860c93ff15c472845c18d1217024fbc0b50459124e34885f91fc617ea15fc2bf0f62006c46642d78e623a7c24942c5984e0aca15fc2d700360b1427b8751057e1392162c2df05891b362fc8e5306d50cde23e8176858b0b5c00d874d1af223e43dd83371fe640743668abd162e286452a8b0d154e2c945688f6b163e11f400482c5203a2dac6b7898b12963f443ea8f6d0e12090c2ba8e32858b1d4427f8d79009a2ffc7b0838f039213ac10e82c506c603bc14d89fe8d9b0b5c00d874d0f7623e46bc83371fe640743a884ff19623fc436689c1140a2acc5828b09160e)) (q (ReplayFast.packedGroup 6 0xe3266bc9cb06d2290a63dc6e50ce10546294852102a234ba62fc6eb076a186a613c62d16c91d263a4874c983b368c3be4b7f88ca11a430d428195de3d64268427784f609dc30e427d84fa0a0430e4a5394a62b7a507cae5141e2bd2565cacd0d5e2b2a5bbca4300ca2e0c30e4b658f7623325b1c03b007a187a5a8cac3158e2b346c88aca950f33ec54c4901802e2402540c61f0c360a1437a4a538d5e2b72155c2ab161d290e30f87130c3528ce1d5837f12bd272e231845f0c35270e30e84670c3d0afe3558cc88027004c3498583057d175e2f3865e874f0e9c1bf809680271a4c39b80130bad266e12d85f9086201da12dc5fd04b617e23f0c2ed1d551a4e3f0819b0b2e0afa0cdc7e1210a041c3c6819b0fc20afc2cc85951fea0b7c7558ead0c8213fc26f804d0162431c37790ca83371f84842819a8c8b033c15b41ab853e0c7c0d5419b85be1f8415f85990b2a266c322819b184a025418f840d12be13844e1464593361f84684810705be0afc2ca87511eca137c81b8c450d26191418f89c3859609f44d3c2850ce1266e3f08d09020e0b7c15f85951d56190426f80b10dee3a2c322493b939228345248b5a922f10f43544901807a35c2479c2e90f76392a322c5990b2a417471088710a7e32cc00c8b63071a11f44e1864491c30a740eb821c91b3033c086449790ba17e2219c3f307e210cc24b489d8a5228cc291410b821613aa449c5991fc120862aa8b5517ca39f23f0c737099906ae1a8834b02aa06aa3d0cb7f0ebd1d563a5874985d6145a386ce0f19f91a2e24d8b6480e701cc03886a88c9717fc02285fa8c8f0b8c75545e599fa30a406f85e4868b0e741a246458bf219cc0bb43d586da0f522f2c52d1de514c629881950b71175e15f85870ada2a7c54c8a971552041c816877d1312322c82a84dd1529133603084cd1549172e2978be9182233bc47645698f5215a44ed8d9920ae40fa2b4c7a91f55133603085690f1a1ccc15f856d153e2a4c54c8a97153a133455385e7154614bc550870d152a18fc6aa85cb155240b469545cb8b3616743d28a53113a43aa2b4ca9f057e15b45498a99153a1334551856915521ad43be8989130e26346088dbf0f1a322c7078a97154e20842978a428ad30afc5498a99099a2a8c54b8a9d0936166c2ce87a514a643ac3c886e915421e3454b8aa7113214bc4ba8dbc899b30742cd859d0f4243aa1e3c93b13110f0e6c68d7280c301842b6801315c22bc458a8abb09360f0c2c485850b0e32f4595800f078e179c58e848516461ad400e877d0162262406e88f2890b1efc14f86890daa1ca21e3c587001e2bc458a8fc9126625ec2af8587165616242c28cbd093615b459483c71efa2c8a1e3c3030936232c4789055159e261c4928a1514a227443df829f0922390c39886ab0daa19cc3c28b1d0ec2197c29b8539044a2a0478a43c380262aec58a8af115c201841e185e7163a0f1c2d3800f090a1a445ae88e1188a38a42b444858bce2c745858a1513a22ca47f186891f7d0f1e585849b157627442b69043165214bc3a78607112625ea1e1c0131e910a661708e7a802701842b680130b0e0a641e38aaf156a2ab455f85e7156e0f0c55c86b50efa2624645905509ba2aaa1e1c63907850f1e2c385850b1215b43c683c715b62bac0478b19162e0c0c242810716260074266875d1ce219cc5888c45206e19042fc44cd92f6322c68d8fcc890b121458c43c7878e041c3de8ead003912163de850d090a0074174864b0ea90f1e3c680ff0bd617a42f387bd0e662bd450e89d914b22cb47108b2106060f1c2668ad320aa23c45f48c4f19fe2d442e5869308a212540d385e50a22394c34545cb8f7a133484390370bf21904620868a878f121459086391e0d0a6603080130b0e16142c4856d0b960a643de8adb15d6126c55a889910de0c0c2eb83c714da033c44582b3150e0b3463d45d7956a0c0c58c889912ea232c4c38a45138a28245898daf1e621d7c51b81ef0f02109c35d8f148b970184009856d0b962ab455784dd15560e6c6fc45cb8f1a018400985870ada03fc2e58af30936236446d905509ba2b42242c3c70c8a12122e5c5890b0a161c2b680ff020e172c31f86470c823cba2e5c7bd0ada2d4c2eb82e90eaa172c286804d0c8e382c14d835100ca0872323c49b122e0e6c7758f7d15a5175e181801d0e46309c34544858a1a12444d3804b18bd0f1e3de8b5303520bac28884850c8e285c0948127002a036c14f831f139503fe3de81071d5a4112009c06101fe1e340098aeb15b62c1455a87330ada05ec58b85d70f723fa43038db30e9225ec5648e0f191623b41e384d08baf2c5c56d817b15d615b43d28fe90bae3bba009c56d13361e3400989f1155e26b45568ab3157e40e477a877d0d6a1cd60838ab88027266c60e856d00262bd45778af30d6a361c48040138e66266c2f38c1d019a1cd466b85a70bd617a42b6801301e61d243208dcb0fc236845bb8b089b971ccc5968f41164936863f0852f1c121ad46fa401380262c1c764840d1281004e06686411b42275450c8b2d164a42bc53a8dd70efa262477a8e0f191614b4840843b06ee037c0094da18fc214bc3ed8e090d6a29c239ac56d15b22b9456f86b50efa261c6088734983b18e406687bb05d20a9475085ab031639ba5bbcdd7158d) (ReplayFast.packedGroup 6 0x1e1c1df83c112c2024a1dfc6ab0036023c29f8cb3002e382c00c839b0e7211f46a8896a82a3002c08a82c3168a102c0a8854d077e126423547878016386207dc2c30016006c08a854f20d603ea1cbc7f505e1078e005811502e71ba470c40fb8a9e353c1c58d1d0d71002e2c3859b058614ec0058d9901f62c8c15d878681f714ec0058acf0b0e2c2c23e82c3162a04546cc8abb0b2e2bc41cd826102c62ca45288a1513a215b4253817301f62a920b9c8b7116a22ec6088c8912b6245417884d90d6e25cc2de40fb82e611f430385350a660e6c1e783d703c625ec4ba897f1916256c6df84d90d6e03ea0f1c609132505ce2f4817280170454774800a82c71e7c5e0400b8b2e161c0f1873912da36fc4b18c8912d62dac4b28c110b3a166c2b68e0302c635fc6598d0d0a7e382c87588711aca049444b8bcd005a00647168cf300160e5c4f74163822a09842cb858703c6380c2b6873912ca30441bd8163152a2aac6d98daf0a5619cc7b1891c889b088485641eba14e0be20b1c56d0b2e161c0f18e0304c20b0c43c873912d622ec7ee837b089a25b46df8965110e30441b6838303d626e44fe8ae915de2a646b2812508fa18242de83cf16b20e6459f816702c62eba0f5c73912d622ec7ee844d12da36fc4b18c8916d6379c4b28c1117460e6c4ad8cf3079e1ccc30881eb0dfa006243cc1150586165c2cd83c112be02520f5cdf91b5e1d746b2812515460c1423e8d2707ae07ac732444d8e7225b46df8963191225ac5b5896518222acc4d689f1155e2ae45498d65073638b44ad8cf30016358c1cbc47d0d6e1ccc25185bd03de0594658437b8e7225b46df8963191225ac5b588bb14322c345688af3164a27bc1cd8e2d1ac611f435b83d701f716f40b280fb0659078e2cb8587058616742cd856d022a129c5648aeb160a2c4c0478d8108fa098437487391c062ad44b2896b12c625b461e8b171822221c45d8c891b7e23942998609001616f44e28a450fda229458b8a9f128236bc339837b079e19ac1cb82210572059c17a4115822a03140f142078a0a081a0f1c115058614ec2268acf163a2c2c58a81e3165215a4591847d0d5a19d46f0894912623aec1fb85210a5605da0f1c11503c5042e1c783cb0215113622688791b3a08dc2a7852b022a0b0c51184f3121639cc69187a90f26276c19385c293370a8474a490b962e275452a8a19161a2b4458f8aa7157a29d467c82d312ca25ac4b68c4f1bce2dac6df8d0f12162c943d48a4b0f25242e23e86ad1b023ea47cd8bff017616fc5ac8265073205a459f444d822a408443c854f058614ac2268f971952416a43cc879022a408243cc1150a4221e416181151ed2132c5c54879a0ee38620f1c79f03c5045608a85870b3a166c161853b057621e408a82c30a760aec2cb85870b3a166c2b68787011e382c29f839b0e72258c803895a90f332f43c3c6df0f520a7c43c47478d56427a08ac53b0b2e161c161856d022a14ac2a787470f0e39cc3a341158b2e161c08a83830586410c485495792b61a624a0ca9f06062c5a491c34d21720d4208ac4c50b2e14ec2c384bf0a36035c08a906320860b0c3a38da31336193419482989217247c00c894112ae24744858923129d1d1e58e8b23165219d43a34da38b3a166c2cb8d7f011e368c7054e038f3e36ea6d1ce550a7d1d1e5678af1163a2c2c591878316290b0e16187470b2e0cdc72b8b450a4641240c18e0116ed1d1e16185970e8e1b5c3128e4d193a368c5bb47478586165c3a38e291b3a153c7018dfb04b60d8c25d84e49c070b0c3a385970c2e380c2754e298a42148c83b8f691c1a3bda3a3c2c30ddb165c70c42c385861bb419b82c30dda395c3a386e1168a41241dd8e010c351bb616186e11d6a27ca19bc6e11cae367482c8de900d30c9c03442c38dda0cdc71486d70f2e0b0c30e4e29a0860cdc3768dfb0a4214a42a88d9d0266096c704c383012537ee4e589830bf201cc4cd4da38136368a19bc6ed0a7618943158e011c1214ac2a88d9d0a9a153c2a282371bd2386435586eb1ffa058419b86730bfe06ec6fd8b1d164619d45944dfb8e7225944b5896d1822313c6f38dbf1ff6275452a8a19164a2c345798ad1163e2a3c5538d7308fa3ea416882b5056215bc38481431cb50cde6fd8739159e2c2c59183371651382670086ed0a76148c8248f69098a12fc3cb81310c32382428280d89c13146c08e8e5c9c0317cc0224dfb92ca25ac6088de70eb62c945868d2915a11e763ce81e2971741243cb46ed8dda18945c54dd98f522fda5c5cdd907062e2a6fcd07915651bb629d856d0b0e1bb4295854f1bf22b3c58e8b0b16462ca46b9867504e537e67398787964a2c346c08ad08ddb161c2cd859d0dda35fc659853f0032247c23e8df90a7636642cd859d0d561e1c6dd88710cea1452376c6ed13e60e0c2628f2906d2418a6fcc59b0b3a01a26fac19f1c0137662ce859b04b617f45c58a43038e35fc5c481d91bf92e2e2cd859d1715368e3cb8183113a14a46d0c3690c352e0636b8b809b1b36741c18ece9b0f142c2a14d7f8b36167400b4cef802e00da29dccef0f4a14ec2cd878f08c628aa29dcd5919de1e946bf832305be165c29d4d1b86460b7c0ef4d098f4a2332677c7a50b3a3082600c6e518012e2e1dd8a42871b2e2c7b281c700ea))) (q (q (ReplayFast.packedGroup 6 0x2d3c0e28076873f2b7456d8a35136a2b7c39c86750d5a25944b58c111262379c5b58dbd20123aec3818701068a14cc29a824108821fa21cec7390016412c4b1437b81ea37a20eec369145503d62ce859b01ea35fc01e81dd00160cde009829d8c4e290a0eec59d0b3603d46bf8cb3001622346cc904310e2343419190eb1ee60e4207ac29d01ea002c00986e903ba37c2178c03111cd09e631a8c0081eb0a742cb800b0f1203d4266827905772bcc39c89651822171a13cc29d04f2165c00580f5099a09842b682f105760a0439c42bb8ada0a7400585970f1203d4266827905e2126c374886104c22c9452a8b1713aa286455e873912ca258c1bd8c4f19120f147fb8fcd071e037405882bb154e2a3c1688f4511961ce44b28be909363e544b18c891fee0e741cf8fcd12da36fc2f585e5170a14b42c642f18dd221843c48b05138228145208b0d15662c2439c896512c630446278c891fee3f341c7839d01ba02c415d8df9175a2a74542867f0eb214e41689072850314bc24d896512c625b461e8be9191236fc4728d3b1fee3f3445385b70b72110c1f64279853a165c00580f5099a1e2439c896518222a5c0058aad15c636bc6d986730a563d8c4aa40f580160a743c485970dd209842b68dd904f228545288b0b15e22b845918b290a5e3ca41c7874f12f625fc7078c8b1b7e34ec19b85b70b7202cc0b280f508ea239a13ccdd900160a743c485970dd215b41788ae915de09e46c0828115850bc6178829d0dd215b4794838f08bf2d247fb42f1853a37640058789064a165c374856d136a28d44fc8ad915aa2b7c5718aad0e7225944b18c11189e322417881dd1e520e3c26884d910f6037405882cb152e29fc16681bd172d0aee24d873912c632248598095195a0db44af429d80160a7400987a517ed0a762cb800b08be133422f8597064a15b429d8ae9053a2d7436f87a9053e0aec57987290e5e19cc0aa846d059a170c39e429d8016165c29d8aed15de1ce44b28c1120860a7229dd00b0a7505561a5835104ba055418945c392ca25b46088dbf0eba16f417e8c568a77117c00582610ada14ec82185c314222c2458d8e6b164a2c4c2f3849b0e7225944b5896312da30f45f48b6b191236fc4728d3b17663f341f685b88b8715fc5068b0716223c6439c896512c625b45f48c891b7e34ec7e68ff70b7203d41cf81651d8915fe39c896512c630442bf85e7160a31dc58b457f8936226229dc00b136a28d456c8add1ea22b7c56d86ad12ae0e7c1ce904315c61ce433a896512d630f460889311bce23946de8e710cba0fa429982410fd1134e7cb873912ca25ac6088b6b143e36f222fc00b0b2e37645fc845f15e212365768aef19520a7222fcbf91bb216742cd856d091a117c58e8b2316162ca433a852f0eb625ec4bf8c8b1b7e35cc26990271485134e3148ace88bf12342b6845f0e7112365fc800b1bb22b8456e8adf155a2b8c33a873912ca30446d78a9688bf258c6448ff7071e42321f6c16501ea0cb219bc49b09a50a7613c8dbd15e50a060ee8bea84ff2b346ab8280849f09fc56f407395b234ec574400b801601cc14e85870f4e093a14ec29d1dd201ca14ec00b071214ec005807307da0a7412d8d9c85870b0c294429d866e0a721f6c62f05750cde00583890b3a166c2b68073001614ec19b8d991afe32cc875803d19de18ec1f883ef0a1211b42468919082233e44b68dbf0b6e14ac29390190e290cde039800b0c7617f412d81c700e608cc36f83291d21078e170804911c101ce005838900e6078c1f6833708be36721f6c29d03c701cc0f1851f1b3a154483484511f6e1ba474d41e387da16742cd800b0a7612fc284857f1b3221c4875891920a6078a2bfc073098a418c206809489332c5c54f875315690fb60b1807380162d5c005838900e6002c07d8d9d07da117e00d825a8827071410b43ed8c52096a161c45f06d2227214ec0fb001507961738ea881f7375420940738a760a7458e8abb1b3209845858b23142a27442b6800b154a01cc2958d9d0a9e08dc5948ebf060625ec4398d6f03ca29cc30380fb110907961c485091b6e130c58a80c10d5a1e8415b825b0c863d840f28a8c853b01cc6ce851f0a9e14ac14e859d0b36002c1618d7f10e243ac48c8019123e414c33a82d312ed0b0e1c4825b0c520b0a14ec0730a9e147c2a6852b00160e242848db7053a0b0e39c896512d630445b58ffb162e1c741c78f1f01290a766bf83ec80e7002c821807283c70b4c1794151964a2a8c1818ab8822b250455a407387121c54038807318fe17fc32181c681f706540c98b94801714ec07d82c30016006c08a857f1b3a096c1c1893881f7002c08a80fb02a21b443b54151822a002c07d85450d4a024c07d800b0a8a30147bc8f4d0a0a2fc4161879d022a2d1435285af094e054439c896512d625b46088c4f1176206c7ee80951a1a43ac48c80190c1236cc6d782d319ed054604a887081f703ec161853b0576045436886890b823d742fd866b0e56274c14e895c81f7078c00581150586006c07d81510f0e1aac37385c30e7225944b58c111bce126443c41818d4a148c1de818117a9126608a82c30016006c5dd849890f32c345688b2508fa1c0433984999c1217e2235c8c50bf10efe2fd88570376051415b41518586045400581e302a2) (ReplayFast.packedGroup 6 0xa7464f8cbc807b33d419685b8801f003c43c4037854a1924721400f802e00f46a58d39011e0a7465e8779002e00dc377800f0e72258c5ed853f018a0a9426a453f8d6a1dfc18a90a289ab0b6c10e429d853a00545d38cb2853b005c01e829d002a32cc281880a802b2184446853f002e21c400c8e2109aa023c35a8017111a14fc26a8015011d13563198b62802b00547058e210ae2223429f85af0efa26242f28d6f09a9179600a8e0b10e2005c01e803709362554283863f0865135600a8e0b068a15c4446877d1312261c7078c8b09aa232c29f85af002a382c4388017007a00dc5e6802d0bd618fc21985130a0e24644aa85e521d5223600a8e0b002e21c400c888d011e21841868e20911b005c01e829c90f70b7c19bc3230595005600a86ef1fbe13dc00b8a0b007a0b7c165890106460cdc2d4487990c23882438c7bb119a23cc316880b002a1bbc16f82cb064609bc6124861801634e2405c0131a711fa62808c548f8b2f744ff44a1894217b4465479d95ca14bc59644e189c2062452147978cf2265a3c4cd4b076e18ac5b143f388ce0fca3b1c7630e711e1e51e800b14b10c3635a830d0ae21ccc6eb476b9c02423a186cc7d1835080e78d83b71e9e189c186820307191d662818f4c8e4701c42b3471d9afa3eba38ac00b15ed1bce574849b15b11bb62b88c6b17523fda370c72300160a6e14d8ad684ef09dc66646d7965a42bc3be46cd89e2191a223c4f1088e2e3a1ddc3bb16051a160098b028b8f0e541cc8b408b871a142f788ca8b5718d43a645a5939610422cec0ab134d166e0c485688b0f31b46a58321170515fe03b8be51c7515be1908df48ad3169400585aa89a7069474b44cd8016003a14dc49b15cd07660ec829b043912b64938b00891b027404c829b043a01941a444438c5217e2220c45d08d2178a1ddc2e3095e004a1cfc01315610b0e0058ab085772aec45c8aa484bf002c3388ec91a16027404c8dda8463153c55841f1a13a38420b9c00b001e38046118012825b1edc6dd40c5802e0062005c00b0b0e031207ac67b0cfa1fb2036c017123d01a633f806c8077067c7cc400b801603d40b9812d002607c401d806883e303d4096800b00262e0422186271bf6148429481f1144d00ee00580130c4e317c01d89c283e3002c09680130886189c6fd80f50a4214a412f8917026211c403b418186d20eea096c1f101ea060409686ec830f189430d418183e205cc07a8901030e0b0c11880ef17aa060415d84408303002c075839f17aa060448d83bc8883002c28e8a22858703d40f8817312020cac07a817303e2061c118801b1202002c72687930586124c2fc837f01250e7e075880a8587199c772423181ea05cc034818781ea05cc0f88901030e39343c9823100361bcc38780ef17aa11ac15dc3a9012508c66ae81f0830f061c0c182c317a907c607a800b03e208c470d84cc846307c4118832311bd08c6005844303e205cc07a8069064636e43cb86ab057612b400d839f04621104659873912ca30442468bac8463126c5868871164a1ce44b2896b17d22dac26985eb0c160e3c118809289a712345538b6b068a379c50c89d50f8a40d44148ef308fa0e6c6a844ad95c62ab4446873912ca304454b8db3091b14ac83543a7825e06bc17c43078c1212b4183439f960a110458b40699cae1b8403442318d4a3e444af41f1801605cc07a844303e22c2c5708af1165214bc2668abb0ad2286c1b68e190dd632f455287db14e60b7472e861903b63d920f8c00b088605cc07a81f1064632dc3cb87a90de612341188739001603d465b87a9073e126c4b28c11074e0524268cf191ff50e9e00580f5196e1ea4268839e84632c4458983a709a507c622180f50ad215bc0f8857f15de08c45848ab915460e443ed82d114e211d4545457f81ea07c42b7857f0a5e15a4739457f960e19d45598a9d06061d4c01382d114d611d454241f18ade03d42b4844302e62bcc5868e190d561bac4388161157a2a9c5928b1f1432275452a81f105a60b4453a8475151d07c624d873d1a6625944b585ed0bde2fa462788871bce22ec2bf8fb90a5a165c06484b505660ad417f80630fe222ac4248377038211f4384828d03e2434c7f645978f861f2c6838823044a0bfc2c6c12f05f115fe39e896517d23ee44b68dbf1fd622846a2456f81ea002c2218ae315ba2a5c005856915be19d4556875305a60b44532847514fd15a636b8e1c873f2b641cf8ae288eb352c0ed839d1cda2e221cec1db1bf90dee01a803111d627f213dc0350062045c4fe41dd86ea2d6a0b9c00b02e60dec0094173813203d4005817316162b840ee8b29064a15a4632879716462c543748b1d18ee19d44be89351d760fdc51541dd81ea0c945bc417381ea05cc07a8d2301ea0274005839d088611d404c8de91a8e006c448871304f63b0c5158983012a002c4ef81dd09c614741f7804b05b6104c366453b955a2acc55e8ab71dc62ae223acd230919110e07a8dc0873b002c264837b099a03d469180f502e60e72220c5cb194d0e7600580f520860dec00d84c9088611d41308d470d5613441ce849b09921ce44b2896b17d230446f38149160e436455b8125050220a4304844089a32c7c2bf8b2488eb2c1458b85cb12ca3c5a221cad915c6348c0b9839e888315cc2b7893a87db)) (q (ReplayFast.packedGroup 6 0x126c61a48938a1e13f4584889315dd17760d4850f0bb9023606286e3011922364468f04912722342d788930a122c942648adf04fe2c8c5938f050e720a064b1828117b609d2449c893170d2e261248ee6970f425c5c2489384fe16bc2648b23088e22345938f0503b6128c4d5878b81ba2c8c39c8d8512c61aac6448e612081128e18a8e9c888f2b34775827f16462c4c2d784c901e62934508873912c6322457e800b164e3c142d784c919e6136439984a307f21ce44b18bdb1df609d40b888e684ff09fc22388928ea3035c2a884c08acf190400344478a160b943a8888d164e190484b443d81da111a217c567085e10f4334878b08c12e164468b2684ff09fc5bbc50b05d6150a13fca81111a2e147828b0904fe2fa448888e31c1e2ddc5938aef01e6284456f8f59170e1ec45924b87991210ec5ed88e50a5e31ac13a8c350b7205c41964b858f7a2dda13fc2eb1b0e2ddc3d88b2515021ef45848aef15be23b45bb87b10f7a39ac56f8a81111a3c145848b2515de3f0431385cb11e2244413f4b7785ca35a2540c4ff1c1a2cd24c0cb7713862dfc1648b98923f13fc3f0489380262bf23d7c0130ea20264005876b18ea18e470084bf0a561ebc5908b2d16322b4c5878b270cea11f45be81768f5f004c3a88e01097e14ac04c800b0ed618e400d8ecd0ada224c75b831f1d8607243d78ffb1bc91ebe31c8f2c872739441c982828b4f13c46f543938ada0e3c1c942ed8a160bb425745a589fe03ac4c044e189c2319a15ec5170241026615e80990a9215545aa81f7170a004c00586270d4e17e4410804b0b4e2dfc2d28a8108660d9466945a7801602541b28d2f150116962d38b7f018a2a041b2809282fb0d4c1a5817d138d0af604c82bd0aaa2d540fb8b850026002c31386a70bf2334c1b28a8116fe34ba15ecb851fb2004a090c2e3095d026604c8121170a004c04c8627012a149c0408521029e247c5bf8ba1076e1ebc2b44099857a07dc5c28013001610c431380991b42169237ac3b70c35026623186f51d46026466b4b858f6236ea146cac5147e2bea0eec28d03ba3eba5c1c6bd0485273e3de89ce94b7167c52d44e7803a2aca230c4e309ce062475885a908c219a25c0cb6715ad2de62ae8b5e96e70314074832103bd1eb60668ab08897026c04c86f883ef1eb431c869b03ee1d3419d876e87cb112c3b641f78d3618e43d687310e961db43b785d303ee057416b807707ca096469b44e189f618cc1d88b7308d213825b1c793064e0312527c1a90f7e0d4a0d5c0990355237e32c8b5a820b2a0c082800b019a29ea350c3830bfd0de639c8c5b17490afe5138790820b29e416682d3020a1efc3d58378820b29740d48a79020a1a841a8834d0d42095403782bf0f222a42350c32306f32a4415fc01d14f5041652e81a906f20afc5278104857f29740d48379057e0d4c15186a0857f2a3c52e81a916ba2d8c062848906f214ac17e805911be0c54191832f15220afc7c148df94ba06a446f4b6394ba0de40d48321069a237e1a882550d4317d4541437983522d7435088df018a0c84074834d06a209545b1850f142e0de408f4b6383522fbc6ff48df8352237a350c1a916ba1a8406288df8912237c2f04a4f861e293a46fc58515051a860d4832111be1574350876c96bb0a7c7654b5b8b2232da5a2c7b70eed29fe54c8a9b0ae2002c55443c7878e364222ec7bd0a2d10ce27d863f1af60ec47a7845d0865292e0098b008b27133457f45918b22164a521c38f1a9528ae2888542817f02fc6c844cb8f261e442658a2788d215a2511c6891e79287e31a89208b27164c0624a1b85c238fa4f9c503173527be55f86470e96277e3de80cc8c3f270c30f8fc31ec9276e36986d5018926d663c808093671e3458147498c4e1d245de49a78cd6118c33749978dc63a9a4c9c50b1f8d16862d080c492e72a5482a8a9892c3154400949578a0625568338094872f15dc1cb46d78dae2c5a4a7c6cb062e1dfa4a0c7bf1f3d24e61db84e30b16138627384e109c524a653b86af14dd247e5bf8a42923b02743718e0692371d6c59649198dc61b94062420f841e0d4a485c61d13861bd204bc6af164502560498097012a0312480c1a90a1e0792214c4a70eae2c3c3ce8ccb1c1e10a236dc6db0db2031247ec5e10bbe124428c48eba1ce2e1c59f48df8f6e2d7c1a648ad875e3b1a450caf5113b002c5734897965230745954891869a0d443fb90b8911b002c57e487980162bfa438c7ab17ed218628090748ce302ac33842758efa09d43c0462d8c5a18d400e480b85ce30ba377c64318fd17c6062859111591796348876d0bf2112e21c844a8a7f1e9409cc9671252324443040c5802e21e2047c537005b19ec3ad4017853a003c6ad801711fa00b402790ea805b005c14e8cbd0e72258c5ed802d011e1dfc35589f280db0104444402d802e23f414e8cbd001e356c00b802d129e43ac168873f12c62f6c4308e211d8232cc4d9806d009e21844818e20805b2184710829d197a005c39c813912aa0a7465e8965182243ac51b800f1ab60b444b18bdb110e313c00b8897005a23f4829804f0be2031226dcbb10d92113c3094139802e129c14e8cbd001e356c4308e210e7225944438c4f1822225c5e690eb05a223f48298ec1009e2ebc7ad8db30ea6302409c84da818b) (ReplayFast.packedGroup 6 0x2bf45818af9158a0c34573432b86562a6a0a5c00f1536052c007868906570074558427995fa2be413c8af68297003c0a58b02853b003c581427d9f820b7c6bc8cf1141d09e664b8ac484c725fc6df85b915ed097e3d289670f1e1e4c37383270539052e0a5863f03ff3d940a8c37f0129052e29f865302a2052c34a86910d12145c17287a512ce0c8c1538154833b38f4693419b81de077a0a8c45102a213c4501838314150546329885902961a5404a83831eca1d0c0a886e70cce0f0478f415184be1e442048ebc82971e8c0468967065617c2046c7a30f261e44374859080c3365c58b40198f3a2c3a00acb2d215e327a007c69512be006434880610ce6003c046801516522aec5858aa515c229cc181852f019e1f6c23b8af1059e1e24546401580161a443448015202e19cc3488061011a00643138015029640e45568a9314c21d6c067897b1c1e3d9c25c414b8016018400a80cc822b14bc67d4093957e2b9453b8a9115520b3c06788b8802b19cc34880610032023408a86950c4e052c13c80150242054428b85990cc2024a0a8c69100c2006434a8627029619cc046811504f200545198092822b2acc54e8b0d14d62b646d78303019e25ec45c8873059a0b3c3228543150a06ec3c48d4b03fe0f8c28b408d801e0064005868900c202340a88115068d05467ec800b205d0456046800f00161a24817808d00321a4434480610d2a189c08a814b002a09f463d840d0719052e20586e30ce2270a08ac27f001616947f790171e5e15c4066904520722aac2e58f20811b003c00c800b0d221a2403086950ce604540468b2d161a2ca4571827902a2052c00a415188162472046c6910c560784079800b0d12018422881350ce62cbc4bd897f1c1e21cc6df808d164e2cac55f8b0f0f3a2b9448f8d2d15ea332c569836d08fa17f45ef81bb10663f2c5cb408d8ce61a440308b2f0d2a02345858ad9123e2ba4448897b1916290c7fb408d8ce61a440308689165e25fc6df897517b603cc2288135011a2b845568adf13f2247c6968ad5049e1f547b68571099e284a046c6730d2201843448b2f12fe36fc4ba8b3112fa379c31580f308a204d40a88b23142a2aec0cd8acf14663004049808c833714bc23e8d730b7e15dc2ba832d0d7a0c5c38382631b25054629786730d2201843448b2f12fe36fc4bd8e0f01e6247c13f8d2d0ffe054456187df137e1a0c517415192fe36fc4ba8bdb08a204d423e8d73137e16fc2bb857513fa2abc7b6832c822b2a8c5538aa5153a2a5c48f8d2d137614bc53f83c31529003e34880610ce6003c5538a9d19d62a5a007c00b00c21a4434487370f8200642288115165a2c3457190170c56352c6368c0108ce003c0a58a750b0e067416d8853004d052e6a5838f03b61e2457986ed062a286a08ac69100c219cc6548b2e8033002c348868900c21a5422886730032052c08a8b2502a239ac3b14115826a19cc08a819b07a22aa45538a9d072f0e5c54943d18e7225b440d896317b625ac6f3896518222cbc5968a19161a2af457190af1eda1f543808a7505a6425401382ff1729066e5368a9f05a6126208ac67303362b6c58b817b022a1d8a0cdc67303360f4455f8b0f0f3a2aa4181876287a3066c39b87c10ce60ce418a83d1059a0b9c0668fa720890f4633981a502aa0d3414582fd0ac9066e39b87c10ce62cb485790170e7225ac4b18de717b61c0c3bf828b05ce0c540aa414b8e6e002c3e08d9d03360f445968b170296035c3a88d3d09e6227a0a5c7370016405c58b8b2d1b2e052c81843d18016167455f8ab515262acc35a860914c2381467c83d1189a25942d88dec8c13002c06b87511a7a13cc28a459d80163e045548a9d153e0e5e4f689a9145209ee39c8d9712ca258c2ba8c1117b63db41cb419b84f62c9200cc00b0d12018434a86091646066c2ce8018912315b433080948c13182400586910d12018434a801315c22ca45958abb162a2c2c8178aa50d6a14bc1818c1d199215b418a86612145052e2b683150a460b6c0a58890913f1ad45868f11113d239e5968b0d1e222c5c857889f95e62b446e5903c8c131a544af4515957e2aac559830d155d018634a895f00c1117e2fa89b480c3255c34886890ce601845928b2304f72ae47c08aa280c32e644ab845f00c22e644ab800b08be1a44228813504f62ad456d8b1716322bac78b89c5148a28244b2896318222f6c5c58b9a84f719cc304851504f627e2304c00b157e2cb45c787388a2b16bc09a86730d6a32a428a8a55157a2b8c57990650e7232346cb896512d6258c5d0857b17d2379c5ed8c8911ba1c047b6882b0fa6150446b8d3b113e2a9c23f80c911ce373a28ac6b5026a19cc3ae8515135a28b4556873900d225ac4b18d971bce2f6c380870313ce1dfa28ac6730eb61ad43048ba3083e14525d1c6b5026a19cc5d38cab174639d46304ba78d6a04d433989b914722e8e5ac8739174325ac4b18de717b61c047b6877d044e1dfa5cdcf6d00d2182415c8f151c492e6634a85f5214a103404a4b8f92ca30446d78aa880c30184552445f8d2a117c4afc0950b3b10346c6445f8d12002c4ab86950bea0254352840d1f4a15b42c1859d0dca257c1c7839d205e411422f8f2e92bf257c700862092af1a542fa80950d4a10347d289570026189c13e8c7a9717))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c6078f4f075e0c741018f5718161e941748ad3055629dc548847d00820f5c45b8c111d1d080e35586f70866134430e8c0f1e9e13241d7831d040623e45908a1d14b22b4c1558b2d00321acc358847d1b7a25fc6df8d730b7e05a448644d18c3a1ec43b98f57040510ce1d7831d0f46002c57c83af063a1e8c0058744875f2e1418ec31d203a1aac1ce9096871b0b7c605431d8dee0c741c6899314a50e36357905f063a247c18e86af15da1f84253831d0d5e200458f87790dee144c2888acb05563c6423e8748863b1abc18e8b070f7a3ab482f431d8ef21abc4008b1f0b5e40ac18e8913122235f4608838d075e36bc04043afa03a1aac33986fd0ca23c6c09b836d071e0f3c565438d89a22c7a18ec6af10022c7c3bc89290b5e40741d78a531e320c745768789203a1bdc35586af10022c7c3bc8929075e294c2d78f19063a2bb437a843307190ebe3bc8929113a012c3bc902b0d5e2a241678801163e16bc52489c9141a1aec35e901d0d563c6c1d7838f1be22b2c79d81c900820f5c45b88bf18221f7473f81ef03fa16ec37f85770eb614cc49d489d8ef216bc357901d0dee0ba4366897115da013479d89bf0a56128c57d431d8ae226fc2dc86fd063a25ec4dd480181322bf43578afa8f17026458146f78c4e1bda0cec19d1b791bde80e86f70f46002c3c547a396fa2c623c5caf90e8b1ab457d46f7a03a2e12367d0af162d194631385f88ba313c427b8081019a249c3c486928b4b1b3c33544a385c6076c0ec856912150c261848801056109fe13f84a315de23bc79384651c1a231405085a50c9a3d922d2c8ef1e4e11943f98ec30392025470680ed01623a0c37b8ec91df1128e13f8b2305ba2bf40058b27170e1694584844703b6128c3c582ca8b4b2e1c57e800b164e2b3413f8b23149a284416e85af0a0a0a9c06e8cb5007e1ce44b5896311762f6c3be82750f02438c18a8171059622240ed8eea854f2b345918e2d1626352c1c78e2684ab2d24679406f86460b740d48683069a0954153806f0ca10fc6069800d13ed06e61c4863f0a0e0fd41f88459037112565a984f70fc2285c620874501da1744272408d8f4602345e3419199b61252046c323113a02343bc84f70a061b84286800b145e16945628af903222bea2d2c7a30b4928be0058afd05be18e43d1874c8b4b30542d2489d89ee2272509c0ed0106403450b4a0f8ef20332378c63518d90fce1f986f88b1f163c37845a185ca3ada0f1c4fd0092078c6b5819f1e3a3b6c062459f8b3e1682505c7bf054a124452b49e785b60d424abc48912ad16462c8878e936b162c2c780c480cb1b6c032862092b314ac68149578f52256248ec5990b2a031247fc7291d3e1be245cc0cd0101227e3df86db11fe1b6c062829f0e5122462878bee90a715ec6b347f3863e0c8406247958b221e521dcc4ed0772138a3c9cbb10d921fca36bc8a90331167631584cc85871ce46098a3682e71b245e9411383521efc405408195621e342ce8abd05863f0453081730c66044c5568081145a27c44488ab30dae13ec5578f3f0b9615c46aa88f1122231ac13a8d9f19ea314236bc63319010b0e44f89cf02e6189c55586d715722acc23e82c3157e02043c988531579227e1618abf15561b5c55c8113155a02040b98aaf11222acc2b88d731226243c6458bdb1fee0e3c78d86ab1a5522463de8f3502e5214e5588833156e19d435781769067003c04a81f10bf51e4e0b9862702261e4a219cd791be610ca3c9c4930f251d262e58911137d1cd63dd87488a2b140c5ce4113810205cc313810715721ba4559851505d22fcc4b88c0b157e2aac557847d137e0e7448786ab022514560838ab902e6189c3748ab30a2a29840408a7b00960ebc555804108fa0b7c6848c0b157e2abc4df89131eca35f486d43af8c4e141c1c483f107ea0ebc0dc46e98a06303228acb7702e5020628a8aad04de020439a46d7984e05ca040c2c301022afa352c5071df9020637480810a2a2ab4667817281032aac28a8aad02e60b7c7c28ab3156214ac5578fa1156e0254352840d052602022b4c0950d4a10345bf8081810215a228ac4a70a2a16bc36b90388a2b05cc31385148ec714443de8c308a2b3124559439f8af230ca0b9c39f156a09bc16f8107156631d455c85150ec613c40b94515820e2ae416f8c7504de2acc55a8c0b11f214523c9c099156106e60dc8c7e8ec70b0c28a474386da3ada28fc56d1ca105ce55887af003605cc13c851f1e72192a28ac5af0a291ba655e86d78f1a2ac234acf6301291a0e0d482dd06a119c62a78f428ccf15d42ce466188063442304c73d12ca304429b8bfd084a1d6a2f8c577115216e22d8c5771a0116962c887928b3b0b0c55f416f82de05d480d456589de339a2adc50512a91266586847d164911de44f8b2c88a31cdc0274409966602521e8c691001e2c02131c0d70ab632520a5c00f0d221a24339814b078609e413183c18f7a3ab2131c2e9111e098c1e08fad14d1098e76f84ad053603cc1e8875b12ea2f6c1318adf15ca36ac56d43d1a1322d8436b42639dbe25ec1318e0f063a2a1a13cc3c30296003c34886890ce60f442568b010c8e13ec3ad897d1bce14fc13c8b0287a3052c27b86468787052c366814b0786140c32343c3829637bc320800f0d1234241e0caf7061b) (ReplayFast.packedGroup 6 0x6ec15882cd1ad21eec8048f39208a102481b46b18f7a1a9479a80128d4b313c608830315ae1a943de876314d2222c7568a828d4b1d5c2568db2810b021409745f5823628f206ac0d5146a313c6088303147a36bc3af86730a561446288856b8dfa1312288c0c1056e06ec32540d5982236cc627852f148228f43c3856b14a217d40678a210a2203543f0801c8beb129c009830305660b342fa8a2b144117d616783c1144915ae51e852f14820c0c0138a210ad6126c44d8a388ad715ac5128303182236bc3398737147a14ac6278be90bea032415b81bb0b3a24dc30045f5919630446d78a3d00f601e402888870bea208c431812f015e41ba2fac8cb0ce627744cc85f50f9617bc34a8a488beb0d5404a456b98221e1c6d7873700f601e40288887189e0c0c168804f0566364c5d780c9095604bc465882510ca02ba25dc3890a02130a1a4c00b14010c7621284230ec109a63db8bc0841f0df406c84c282af14ac0058269165a083c0ab84331d5a191c2ea8107027a003c2fc84bb0639055e0058b2b04d22cb455f8aa90606002c1348b2d02ae2562107c00b04d22cb40ab852b0692189c1078b2a84d3002c2a48269069218ac7f74349801613341a48432841f1cf41078964885323cc21943d9809a266a1a4c6410999055e0058aa9032e0b340ab800f06922cac09e885d12c235a438786f08693055c0058aa9032e1cdc2ce8673104236c4596415780162aa40cb852b0c9607145aa85f51b3a2cb418e8b2b0b3a055c2fc431d80162b9432581c503762aa40098b4706da020418183af12f6383c4398ccb0c8a287c53b419788662a441688b2a82af0b3400582d305a229dc54881971c020db439b852b00163b5c253843906da002c59680f70ad60a940ae815706921fcc55f842901da078c2ca892d19a509a6005854910423fba108c6250999046e31884cc81ef03dc08d86a5165600646538b2d041f30441d741978dfa2b9208dc0f70ce62c0c3258b2d01ee3fe45878b2716562b4c39c896518221f0408d896b117611f41b683d9189e1a0433f8a5913b2083c0cb87e3155239fc5ac420f83762aa41698b97157d065e02181e11fdd046e59686810cfe19cc08d852b027f1a54581411b961e2cac569873912da36fc4b588bb10b62594608847d165a29644ec8d810b7e063c0b4875f05fa04fc3f687d1114a20d40cb820f15ca29644ec8a1d0bf217fc0dd811b1522010476a83d7089e0772107c9d9094e3a042fc85ff00822a4408dc211041d03de5968b2b19c20064359852b160612fc08d8ad30a121ac463f800f0d5210c407b84c4823b1ce45eb870a82370064359852b160612fc2628b2d161e14cc29a852f0f822cac5938a5913b211f439c896512d630446f388bb1a4e0c7413486ff00ea1d7417e82411cca1fb40f088a51d02010453b811d0236433a37fcb2716562cb429584bf0e7225ac6f38d2708fa131429985350a5e1bfc00786948dff0a2c595873912d622ec4b28c11165a29644ec86a90b3a1d7454882fd04821fb44528e81008229dc08e811b06a51aa62fc825b0d511ace35980190dfb0e0c04a46b3965a338459546b18c521332352c673026e31fc2668b028287076c10b410d827e050c08643af875e2afa310c64b03e307c404a461d8c7e23342e5c7bd1171122e245838707e915ce4c48e0f18563bd226ec6b90d223ce42fc8b3b070e0dfc04e89d30315134634287350d0a2b9457a8ad3161e2c9c09e89b3165a006431385cb122235cc4198ede8867080c45c440f81020f6e18187a0875f36cc55443298c7227ca101c7bd04050b0631389ee8407080c28182c08407080c466418b8cd619bc231840e827b1e2c0c5897b1ade383c5908b2704fa04f457a832915ca0ebc7578b190782189c57a8aa91eca2d4c1b68ed2875f09f426e8ad2865309bc13e413d84fa2c840c5897b09ba024c6b78ad309ee1ef45de813d163109f65908b27165a19d40c5897d1bce024c13e831d15a509f65548b21037200645968b270cea09f20dccfc103710c765938d29161d0b063a5876b160506e663a82e9009606e2070c0e101be2d02101c6270d09062e80f8328827b30b44e78af48127024c37b8c488127080c18e88a10c3a10cc204818b0c3a04f404984d0827b10cc18e86f70d5619cc7fc8f1b08861e941ed874a81271bdc18e83af0866080c30e818b0126342459040938eae1acc3588ccf0dc20b0450e8a590032246c572897b12fe33147078dbf06da34ec35285730fde20d4310846d0b7e04f40cb80f301251a962db846d0c43360c1d580948583002c58187a501021a947ed8a9b124e2b5c3ed8a68831710cc18e86f70d560b04310818b1601188618e832996060b0600580991659067633a819c83172d345a587990652062c3a680c505821194310461d840610cc1d7831d0dee1aac30e86fd0dfe2c8450e82ab15ca2a4457a86b30d622b4c23e89b31e361e7459685cb071e36f445b891112f60f5c6b985bf1c1e01042b9881d06591bfe3d2875511f1187630e86fd88661bd6355839c8c3b0b7c37b84330d56264c78d838f075e0c743b988f91bf62cb45908a1d13b2296456982ab14ee2a447fc86b30d6211f402083d7116e22ec6be8c11122a252c3cb85bb160615b473344d18e2a0aaa101c6f704060bac62e42038d561bdc21984d11e36)) (q (ReplayFast.packedGroup 6 0x221c6088daf0ebe109c0a280b7015e1f4483888251196195428840b5982236bc0ab88871196013c32a8d92815f313c18182b718221d7c0a28daf056200ec0ab8887047a3e3c17c816d016a034c322812f104621fc057827d165502be627830318221d7c4438daf1f1e034c322852f0cfa08dc33980af056200ec16881050c7a0a9c53b8a6b14de29a42e0848508be005a153c315022614bc253852b0eae12b434a8b0681a7313c18182b7110e30446d7823d05f202d47c7816d0ebe051415880d305a63cda12ac7bf0d05034e6278303056e221c6088daf047a0be405a8f8f0ebe0514158803b02ae2cac570825501a6201443e827d809e0b6212ac0af182236bc3398157189e0c0c15882cf151a18f41e040b7989e0c0c15b8c110ebe05146d782b102ae035444384ab016e095411b867d047a3e3c17c816d025e208c40380d305a62c74570895f15fd095605b84ab028a14ac21380c1003e1f4440480d305a615ac570423993b619aa09fc2f9063204ba057c0850606313c158815716460b4c53882b7182200ec3ab875f0a5642d406082cd015e39ac56f81a91c8212ac577813f11263a5a09fcc1102ae00ec0428afd216a36bc339859d0bf22c8c5669037027e0a9c12a80dd162602c40ed8833121504fe60883030ebe14ac68f40af8982142427985051e0a09fa042c085094e3044181803b0ebe36bc21381ef01aa313c057813f004208e40f082d1019a39dc1b74239815e04fc60883030ebe07bc7388887047102be3ab8c1102ae1bec6d7867306061d7c2958aff0d2a3afa042cc1101aa055c18489d100761bec570830710be207c51b8b2b06061d7c6d78887189e002413e82b70956032404288cb015e0bda184cc1100761bec0f783031ce21d7c443813f06122b94004823984fa04ec8378239035e40ec431427d804230446d783030ebe109c0f78e7101aa221c3e887f1036e209442488671196070411c80bd04f90c2609f8021182236bc181875f084e07bc73880d5110e313c51b83070fe2207c42f88490472021415982d10382003413ec1af215102166088a3706061d7c6d7888709560324465812f02da021209fcc11060600ec3ab86fb0ebe14ac6d784270ce607bc73880d5110e313c15882b705a6007c0a287d10fe22094404886707e212ac06488cb010a02bc09f8e8e815f0c5c18c80af0b1902166c98baf010a02ba11cc30305ee41bc1368238807700ec3d58b5b04fa002c57d803b0f56259a13ec00b04fa0c0c6088e7115f909f601d800b01aa313c60883030df636bc3af8673084e09f433e8309064e2f241598e7701ea018c49f844d08ea280456b84ab0192164671888ca88eb19f421385c309562b5a226c03b182236bc339827d06121134193c7a7059a0b4408282a50c7a255c39486df018a0c9c497444d982236bc253867d06061d7c21385af01aa313c5e490b6864b12ac42b430982ae21e2179ca1513a22d0213ec00b15f600ec3d386d102931e441928590827318f461d40438c7a0a9416d821e8077002c0ab80d5189e304418187571b5e1d7c33984270a5612b457f8043137a2bdc73f81390cea03d433e8afd100e211c683803b172e0acc0dd8fa315f2052406084a705e602dc1b683890982034c56280f319f2146c4b584c9117620fc00888fb038100ee00582d105a60414534863d054a0c8c61d8e9f00761b7c69c41399822002c57b8e7f0086055c181875f15fe1d5c2568daf0ce62bec13e830905a20b4c0828a690dde11d41918139196e2b1457c879115ce15b43a34309937a3044181875f1b5e109c33980d5110e313c5cb82b312d2091c05b838b0706341c0c5881f089909f60058c1106061d7c57b8e7f137a010c0ab8aff0eae12b42538daf084e19cc06a8887189e232c13e8b97056625a418481b706da0e243f887ed20e22b1443388070e7611f45e883f084fb002c57d8757095a0b44169810514d21bbc23a8139196e2b1457c8ae70ada0952021c75700163044181875f095a129c0ab8aff1b5e109c33980d5137a2bdc73f827d05a20b4c08287a915fa1a045ac87ed0e721f8c452896b0dde010c45d8ac508fa3a0213ecc1100162bdc73f89bd0eae0c0c3af84ad094e36bc213867301aa221c6278b970566091c3f887ed1a0e219c403881f0f522bf47388afb07e207544b4838b070611340c541b7848e384c0db4157877e1d5c2d386b1001610cc0ab80130a061b9c479827c8dcf002c00986b3886619040a583c18dfa17e20abc6b100160efc2d38c8f0ba210cc32087570782140c283850b009a002c219815711e6128a1e0c43307820062358c3bf1606169c18186b118220b7c3d2888f1ad20c8c3d2808d0eae1d7c73884ad15f613c412f89670b371e4468d86e70b351ac60838afc8b4f304418183bf0c8e10cc3af852b011a1d5c00589550959144617a82f902da3ed21dfc5110d620efc2818647003914463588329077f041c60883030ebe36bc21386730d62129c06a8c4f0a22270458481ef000e19041df45118d660c0c608875f0a5636bc33986b1189e1de40dc8303000e19042d3851106191ace3588c111b5e19cc37e86508d63313c60883030d4a004c35886b3106e041c5848e711b5e2c1c33986510c9606ec79c82b7206e3f045b646b38d621a943bc8ad918220c0c6d786730026313c32886270bf6) (ReplayFast.packedGroup 6 0x24ec10887b10f7629545268675037908461008a51059a35a2100c2d1145107ae10281c6837f254c63041bd815e0b341678a21150228e40de8763148106f60de8a35132635644b887fb0dee29645188da7149906f62978273192506de5208a592122324c2b885d1147106be7d181bb027d065e05380a9027e1cec0dd896b0bf6379c71a411b8ef21e1a057c0af023617ec0078a3c82db1a242d240af945207844ae80af02363d92057c5f702da29542d281e1147a002c057801d145905b608d86b90bca06ec3d88a5114520b4409fc73b179e401209ec78d1479046e08d8625149a189c52880a7014628a4168873f12d6379c42d81fd03922784630411b8c5228c4312862714520e3c52882d1149a294405380a301521cec4b58de710b622ec385900507a619cc20b40f598720a42057c0af157d02f60108cae815f00ec0578b2a816b068c2ec89db1f0502be554803f8042329a01dc20300760b0401f81070d6604f201fc03b077610ca01dc0af007e00ec214813d086618d428384f1053a19442fd838304023772057c03f007610cc17486350a0e142c0268cdc807f10cc4798aa9007604f46ef8b2d1632141c5698b27161e11f42538cbf073610cc32083c30bf20db41e788b700422afa01dc9b308662cb4554803b09a21e24342403b8eae141c27d851315ca006457a8a770fb62afa010c303189e00ec00b803f032e033415980c10042343c7dd8a7715ca14141ef4021989e0c0c01d8017007e065c15980c102ae2cac54880cd010a2c9c05781bb18222c0c010831d016a1d8429b841f15ca12ec7a68ad30a0a405439f40b58cf608f459040218076005c0ab8085164e2c0c1088303015e06ec60880211b6a1d82010c0af0042313c01d8157002e2cac01f8a911e8a03543e888250fe2219c6838085164e2c0c10880cd0b5e0c0c0cb82b3037a287444388571eea032446581bf02da17a4590822d1632003c0978161113d00fe05a81e1015e008406a888718220c0c6d7875f048e109c3e88825007e088c00681af03d502d601d8085002e2c9c0ab8b2b110e313c60883030ebe049409d8e77161e0bdc1698315022629da01fc0af110e364c0d78222802f055c042803f142a005c057802101aa221c60883031b5e1d7c1238427016a02f46c981af044607848388655015e00846088daf06061d7c213824701aa341c01d88cb019a3dd41b740bd815e00846088daf06061d7c213824701aa005c01f80b50fa22204404815701e6313c02781b705b20acc46584ab1a7d02d60ab80851646221c62783030eae04d429a813b1cee2c2c17b82cd0f7e06a418a8922807f005c05781bb010a055c4438c4f18220c0c6d7875f0ce6091c21380f5017a14d409d8e77016a0bdc83782cd020a0c540d782a504aa2bdc08d821f0f3600fc5638739038225ac300884911760db446a884c817b30446d783030ebe109c05782470042035444387d1104a02f400381e1044600340d7813f05e9088e0578c111b5e091c181875f084e035401090c0817b02bc0108c111b5e0c0c3af8427048e03543e888251a0e03d400b88870b5e1efc0d480b5036e09f4465810510160c546c98baf035e02f442b812f00fe3dd207ac08502ae00ec85a8c111b5e02bc57e8673037616742fd4017815e0084042815701aa221c6278c110606005c5918a71001236bc3af82d3004e39e40ea8247084e1f443f68857104a211c67c81c112c606bc5ed82f90faa04ba00bc017044603d460883030ebe001c0f08daf084e02bc123802101aa221c6278a6915ee0b4c73c81d519f21f4419287ec81eb005c0ab8223000e3044181875f1b5e19cc05781bb02360c24153800703c230446d783030ebe109c0578247004203544438c4f15b229941588e7f05a6075467c80f50fa20c964b18847104a2f6c0e087d5074d0c26297802714d50ac65328c111b5e0c0c3af8427015e091c010808501aa313c1698e7920e1088e6088157002e36bc0578673037600ec57f8b0b042220dc5708223151a0a9e15282db043e422c026414385b6050a111c1e10199005e05781570606088c153801714e630440dd8c4f11162b8416782b3018236d43b0852b0ad508f6344864a802f055c1538223047a1d5c54687bf05b6005a153c223047a16bc6278c1106061d5c3af80b5054e39dc13e42a78f7e0b3400b810484fb0354057802118220c0c3af8daf084e06dc46582470b5e313c19282b2816b02bc6088daf048e0c0c3af84270042021406a8c4f05a20acc73b9071064a02d2111c5af015e008404280d5189e3044181827d1b5e1d7c2138247044611441688e770e7641c461e83608447055c1118a5d023629a2111c303004e088a13ec157054d08f62d78157047a09f4153c21115fd09f60ab821104f9088e0578c111b5e091c181875f084e008406a8c4f05a6088a11ec4890f7e02bc0dd815718220c0c6d7875f0ce614ac74f8727054611a42338941047a180403b8381070e35c4752427d815e30446d7824706061d7c213802101aa313c53482d3004e088a11ec4890f7e08f474f860105460e2c689894100ed08f634f885d1a2625020b6c01f0a6e12ac2c887ec823f047c091850f142d034e0d480b7149d005e15287f306a205540d18a0b002e013447040b789123a7c3978ea100b21c42057cc4f06060adc00f808501aa))) (q (q (ReplayFast.packedGroup 6 0x23b43ef8115137e1d7c2dc841d1711046e0698a09022e333c4fa4031806200d426c85710235045e04c89fd069228740ad83c5006200d408b8a050ae23d5208bc17f13ca0e8c08b417f8692287408b809913fa03cc0bf856d0ae22804502854510821d620bfc11702fe09bc502417f806a02644fe803109b223d445d815b078a44220adc11b013227f408b80d31412284428a8a05006200d42b884d911e207dc50c89ed02ae020208bc11713ca034c504862705d608445a98a11140a11f40698a090c4e27e404c89fd0ee623e450c8a1d0a5e1d2208bc3c50132034c50480f3022e0b342a1845d1ad1045e4fc809913fa27b424d802f0062033c08488131912229a04cc2df13da034c5048627181628042a184f7140a31744f289f9019e1e2441989e901320b3c50c852f081d034e06989fd02b6045c3018033006a06742f38a0d04f205fc30986ab036e287435a8a110c72288c394874d041606ba0dbc7910f1e3e2c2cf41af9fce3d5c2fc85fb206e2574336419d94fa05fe4f6892b103605fc4fc815b022e034c4fe802f00623dbc75689e513d2033c631417f82b6045c0698f5313f9056e50a815b023504f61e2813c82b705fc4f4815b032f0b444f6417f82fe27d408b8033005e00d40cb8a050e7225ac45d8b6b07ae442461f861308da284450686ab0d1218f4393417f82fe034c4fe84fd166a0ea404a419782fe034c4fe889b140105fe4f2817f13d20b540adc117006600bc01a873f12d6216c45d8b6b03fa056c61f86130516284450686ab0d121ca4396863b13ea11b41eb417f93ca27b41698033005e00c401a8cf912d625b445d8b6b1036056c61f810914222834067863d0d1227e43e789f507aa16d209ec7d92211045e4f6811b027a045a0adc033006a261208bc117027f1ce450a413d93e200cc01a896512d6005c5b58a190f6a261450841218dfa16d208bc11702370d2450e4117822e1de42e5411781a627f430186cd00262802069c0d31401035684581c516e1034e0188035001628740698a1501aa28142b88e2681ab034c50a8031006a03544fa8b57022e27e206ac033006200d439c896b12c62dac64486110e66373a069c00b143a034c3018033005e00d400980d50a06423c2a2836d0236284435a8613125622f483a81f2823727cc00940d5801628740698a050ae2035464589891b562d9450840d5801628745028571006200d426c40d381a6285401980350c7218fc50880d5140a442445a8b931912184439988a681ab034c50a8639142200cc01a808d04061ad4309892b11b603544fc876b14010356264837a81a7180c39b84cd1401028e53f8a9c80a736cc181897b10e61912028ca3d00a6294406980130146140c02886471449028e0298a5101a628f400980d5147201445128a41014642444898d7d1bde3f7206ac05314a2014451286cd01a6014c0cb8a5081a728a40288a2500a6294417185ab0f7a014c5288051144a04843c380d314aa1de40db8911077e28b2069c051144a014c52886350ee60144512805305c62942057c96512c630445ed8e150eb902a62ab83a4814f0a94173876680f306a416d850f0c8624040248e971fe603a4245807702b2056c24680c5090e3b6c2ee40539452014c52a80a71459014e02980790e79029e02980d517f501e603c878680fb00845fd407992d601e403e8a4c814b11943f940a38ae21e1a029c053149a1ce43c3896b00f3379c45d807918c1014e0298a5500fb1ed4715405394520b4c51080531482046c52c80a5014628d42978a2d060601f2052c0530901028e2b6857121f101f605280a918de1d7a029c05314420b4c514407b8c7a311a029c051144a06a40298a4d0e7225ac6f388bb18c21aac03c8a590f560c8c729879480f31aac0288a25014602a435a8a4503b6188c636838f0c6e43c202acd430129014e166873700a2289415287bf02261fcc2fa80d280a3029c5288201014e2944028813d14aa06bc51440518f0e01e403d805300fa014402a80af0572029c5288a4d0d6a0f24630413d94521e1c0f0813d14823b04516413d841228f2053c0a7027a2952053ca29020e293403c807b00a601f40288055015e0ae405380a9027e252c38486b50f0d04fe0f0813f142e28c403c807b00a601f40288055015e0ae46be81bd037e06740098c071e3a12546c48b3508ca05fc32985a8833b01e403d805300fa014402a80af057204fc6be8a31180e02bc0838a4d037e0b9409f81bd03c228c405380a5015223bc21e8f1d092a028425f856d08ca2904295894d16e606743399087149106fe09f81bd1afa205c51880a51442353451a874303cd06f66be8817015e028c0528fdd09fe13c45108a35059e236209fc757015e320c27d85070a26143409f8a39146a004c51084ad0e1a244a0cbc013147904fe5208757014a02a40db85070b7e002c25640af827e293451480af14a2065c34d8a55035f02f45164197827e29340578a51037a06ba09fc0af14a206f405380a9032e1cec09f862912d606ec6f388bb0e1638e40f340af837a014c03e805500f6014403c80af1276029c0548c27149a024c3138223147213840df9005037617f42fd836d0ce6079c4a887048447029c79a87a50f621ef452c8a55148219d46d242118f763c2a0deca2904022944029807d00aa01ec0288079015e) (ReplayFast.packedGroup 6 0x8be01d81638016052a04fcb67045e2bf45b38ddf04d2027c0b1822f15ee2b1457c8aff153629a4558847d0d6a33e41698009189a25ac4b18be30aee15d46f38bdb062e05fc121870910d203d2118ca6915620b4c687416382c62c0c117cddf0461027e0b182691bbe2d9c04c8235045e2cac5878ad316322bd439c896b1176378c1b68b03013e153c06b86971d7219c211acaef088e2c22117c099045e08d46ef8d970b26093211ac16304d2377c76f8231899a0932117c2691bbe2c1458a8ac91e1a3604295869118b22d7c1c58f8d1e72062e2018094821f32641de84670cd102665e0816304d213cc11a810f01320334118410f978208d43ba8333067e41b204cc0990eea173c25f409985ce0bac0b1826917822dc42b087690542026425e8095031615bc06285a91f16421c8278c99021e13a20c5c3b31c8d0266173882d0132062c1b28b34831700e40c5822f018a0a4c27242e181ae0b82175c54f0ea22f9c6af840516bd093634886b90bf20e2c1c18b5f0ce2062c62c824d16e10b8617384d2851b07247f2421b901e065a048c04905c2024406281d7043601dc1c283f5086a12fa129c0e903c90246024809106fa025210dc21b04a608720fbc6bb033906e61b483b8829702040fb87b10f7a06e42568ad715ee2c043d2803b153636cc352897b12ea23c44c38e0f02962b9c76f829b19fa10ec13a8c3510a640d4175414b83722b5c0fb87bd15ee1eec57e87b116020eec323878909f62be4146830d03ee1ec458080810f7a06e42568a9b1b6625ec43987a500760c0c56b87bb029617ec00e81bb12421914534430d83ee1e9401d87bb0c820caa0dcc1f70f7a2bdc3dd87a503720e9c278830d1dbe2a6c1dd808103ee1e9401d87b11602055c4c386f50ef90eee0fb87bb0f4a0eea1d3c1f70f761e9401d8647065507de75683bf074e0f240fb853f12ce0234191859a83ef0e9c57c83c1158a0efc0468af715f6041c5e381f707850f261d38af907822b141df808d15ee097c57d81071b822f1c1e1cafd160228fc33a8ad70f0613c457343c1877e18fc68443a78e6e0e9a1dfcead020e0eee195803a87730ecc62243a79e6a2bfa0fbc08d03ee0c8c6e08bc71696132c2cf84df050a21ea1d2d089032d0e8e5af8c5887272d7c5a2436186da1c7219cc8b1032d08ee4a589471ade2f6c1c94137826e24f434340d58c86158c5f280d480eb01d439142358eca42f434b415382a603620f4cf390bfd051e64e86db1476031204bc63b2115001600285e70d6a08d43be8989130e35bc498860b08923aea002cca31a821c6404b833902ea065c427815b118e067435a8ebb0bae00144bd897d1ade30f46f38d250e761c0c0d981e903a500163ae875b028e08ec20c812d000a0fea04bc5e70d6a025c4c58ed1187209b41b083e8812f1ad46f38b6b0e06099469240938126025a1c0c6ab073a40721bdc09d05b61fcc42a4097812e2c721b8c67d0cf6048a1b7c8791dd90d867318948807b244c01e435d8ac22dc45af86a70edd06be0d7812285e705fc091405180a20bca1a4c05120e10cb60288ee6802f005c2b940e1802e01440704327802e01441b8427b802e014413d41dd80a2005c0ee4325802e0144628431d80a2005c4754309802e01442e3406d802e0144036430780a2005c2cb42f180a20c1a175c05105e10b9600b8ef285af014473242c1802e345a15cc0510d890ac602880171dfd03f6028801701f90a9e028801711110a7600b805108a900ae028802a84fb014400b865a844f005c11340e380a2038a139c01700a216ea123c017204908f600b8f74845b01447a3422380a2005c839420b802e3b82104c01700a23fb2101c01700a2439a100c051002e3c520fdc01700a242c20f9c0170659079e00b8dc8837f005c3e641bd802e1f1a0dbc0170f9506be00b87c2833b005c0288b3e832f005c02887f882ff014400b87f482b7005c02887d2827f005c02887ee8117005c028808a827b01443e8413780a21fc2031c05100c504b60288b5882470144683411b802e3bd208bc05106b9045602880170fd504061cd868a81a719241f54099833e03ac09140338f52296c019403d802e09d4472803c806b06a4448401793da026400b8a11020227a40698a09006a2854169802f13c9005e4f68035142a005c50c873913e202144b24099806a285400b80991431040601a8a15002e286405e89f081331cec4b2802113e101fe2c583b88067348c06240318c4a0f0200bc01701a628240198031026e01fc50887b5047e18945af82d70eee0a8c5b8407f806628140698a09002e00c409b807f13e900c60198a050ce61a6c3488a11141a04043cf8a1d0d5e045404c80311752364208ac9f51a5225448844099802e27f40698a090c521592019c017025a280200bc033002e27a44fc80d31412258c644878906f500ce01a813e805f18c40ed89950b0e286c36d4017806a28540cb8035142a1cec0f08033005e25944b5885b03f606ec4f689f1069228740698a09002e00747228a1880ff00d409e8a14806b01fc50280351912026401889fc80ff034c504811713ea18cc3748099006a32241bd89f8806b034c504811713ea18cc4c7834913da28140698a09022e27d4319811b177201444fc88e3013227f424d8f95143a15c4487897500fe264401a8a190a5e)) (q (ReplayFast.packedGroup 6 0x21c57c83bb099206242d1414b857a021c57c814b15fe2a6c14d8b0305822b9c17082d11506328c0438af902962bfc3be86ab132a0cac34c42e182962bfc0438af90e7a258c1608ae705362c0c15e82e106572f6c644808715f20eec57b832b0efa31ac0ed86ab062a188c6d689aa85c32e040a58aff010e2be439e896317b60b04573829b16060af4346838f0efa1aac0c342c1810e2be414d83bb0f5a021c3c48af8857b021c57c856d07760a6c76f87890f590a6e3cf8bf918d22d8a105c1db132e1fcc4d5809501de387c71741e98c1a184c2f483a0810f0d741708b0106721e7c111852b010e2b141058afb0d222ed45af8b7b087207a2105c14b15fe0eec57b8ad70e7225b46df896b16d6379c3bc85e700520a6c24d803315fa11f43568bff017635cc7cd85bf073209940b48581027e2422043c33906ba2ac41708b010416021c57d420b8f3e1a445da8b5f16f60e1c0f4408782962bfc1dd8af715ae1ce44b58b6b1bce2594627896305c22c04111879f153626f432785e700520a6c0198afd0d5a02ec0e482bd15060b447a285b31f760b0404381230cee082a15ec14b15fe1ce44b58b6b17fe0e3c35685e71bce259449882e1160226f40f083950ede0af433981351d761c0432f8703082a08a411282d6872b190c54d814b15fe0bf45af8027070e10d45a18a6886730b845808ab102962bfc1dd8af7160603341ca8ac50c86137457d86bf0bce1ce40148bd912c62f6c728894f0faa371c19c88e8872b052c57f83bb156203340f08b0306ba0b845808af7078a0e5439c8afb12d6258c2498de717b618f44a787d51b8e2bf404586b508fa21b4642435d95620b84580860306ba0f94562809f072a2bea1aec79f06ba088a1cac14b15fe0eec57b873912c62f6c4b58b6b12ca24c42f38b03019a05cc35f8d250506240c4a787d503c2080c1d281b3072a230c68a43e595620b84580814b15fe0eec1f2900104462c0c76f8d9716ce2bf21f2cb7101aa0c3c35387d701990d7e1388324866f19a422b872a857f11ec34742318a6619ec6cd41938cfa0c144bb40338f5200cc32c859e80671ea46108032810f021c57d83bb15ee052c57f84c9137a25944b5896312da313c4988b6b17b636fc3ea8b0303120c8c6e08af91d8615b45ff85e70d5a29a411888cb03260d7c7808ba5074222bc461812d044a3452111c79f179506261ef814b15fe0eec20f88f715ee26f421383230f3e0afc3c889a3182e05843558afb15fa2a6c558873d12ca25ac6278de70312076c30c8a831e8a3d941f2867317ca04d4105418982962bfc1dd8af70f3e0c8c15f8a9b0e7a25ac6f38ae7156225942508c4f0f221aac0c48161137a0cdc4d782dd150629a41188f45041619cc33b876f05fa07541114427883e23dc1dd82cd084e2a0c0ed833786461e7c19b8189057d109e0a58aff05a22a6a20fcdc107bd106623986b70e0110164b18bdb12d62dac202440f93a63e8a202c6b5073e0e6c60d84038c2617ac1d241a18c8606821fdc7290b9a1caa1fac7bf1d120e4a03dc2a500f50fc613880fc87d7124431d872687d31b0c2f38793120639440ba832487bf0b8458043bb85c20eea042c08517f5092e03686cb19c61dfa0a4c7ab029221c412586eb01890f564da8bbe87a7113c07e43c98392136a1e0c7a711bd0bc67b6817f05e10b861e08a9a84a7190c048c50905c202440cf8252878709c430943c182962bfc01f8ab0877f190c67341bf837e20d21ddc55f16010bce39e8963186a182417943b9881230da07dc56d1dbe367407d41e7863e0d3a01ecc3d054200f2015c91312f6262447285b70eb61d7c0f3842100550afe15f8cb6874f21740da4385904e310a1b0c4f506c10df63408d610eb90d8e16a8f8886c318bc19fc93901290c3650581130a310bae045886c85d318ec1c4850109220b8c1fa81c500950b8e2808d1320e90af65f2876e854325b46df896317b617c213cc2a516d106860e2908a805b14cc016418193960602093c1a101d2049a0b1c14b094e058c7bd801282c7058c2538075094e22e417184af03b618d413c82cb0812270c13480e90232076406242798c6a161a134c7890579099e3c6814a847724140bf8266821f11fc05fc06311ad01160a5804515e609a45688163165a043c0f88b0d0476264c0268a7504f22c5c083849905262a3c4198b25163e364405f898906c2326a149c2df03e2266c6ce84a284f3043c0f8804504d2058c0838477164908ee022826902c618e431388e7164907c63b586e8821f004c3138c49154e09a402280130e6a058c0408627165a007432385170b0e31b40ed8833143626ac6fd8a2706c50116083804514961e240b1901680eb004c0a5404584de0e34313816309e22c94134807504f207c41c1838b008a043c23041f18c4e2c940b1807504f213c46118a030bfe07c42174075962e2c341348ad109e2058c5968b1f04763d7c16f80950ce61ebc03a426982c608d416f8c75149501d61c1906700ea2d1a12fc3670bf1093634e8470845f028c12f81631dbe1a4c313824d045e1d5c6fd856d05be09a40ed8587176d09a60b1803b01020074117c22f0ef210dc040425f8296097c174864118ea362c026899b0ada1bf44f5425f801622e2126c56d04be003c76f4235881218720d7c0c901a206ba007c00f0c41) (ReplayFast.packedGroup 6 0x31e3df83a1034604c406343a1818a12244a0813280f71efc03d43718c4a227a1b4c48908c2178200fc5ed003d0a762488dd2826b074400887bf045e08d433986ab0016189444f87290e4e0584151848f053a01dc09a837081f30da407c401f8bde007a17ac7b70945091e47790c51e4d004619c807500220af2018ccd108e2051a008c0070ce600c4008422d83b6242a018c62b081200c40ed89c2806318ac2fc8d4b0f123f0a008c2bd006212b4117801b0bce002c040826700220604297807505da14f4181897d093e127460e8cc9126a15dc2ba812b862e0d5a008c081003619cc20084c903c2179c133823509461ed410886790cee004424f849d045a39444c48987131a21cc6b78887126236fc03a8247045619940958319062e0fdc1ab412b82560bd4206847108520bf43f9837b0532271c3ba435782b601444638c86845b179c2b685770aea08b44818987110e24c4255812a845b15d42bb85e7046a0c5c101820102fe056c02888c310d222cc11582911a2a24cc49888731ade25247cd83a1187e06b466a80748023179c46788cb1e6624cc4a58989124a15dc2ba89031eda080c0bf815b0116230c11688691166214414880111f3630fc1d083570f651006083836f201d00c63bc822f0ce610040c081d10cfa19ec15e8031095e18f406644af8ef2060413385f90716033400d8235035e01d409a8021025a261c4818dc704050a5e14b801a895b283c15e4401872a19cc3ba8b5f071613140c28401012911ce3158e7c889311d4239807687ef1124141412b85f6199409583f7084d12ae114822b00a1128e3b7876d08e62d7a24ac2cf0089091e11a8247047a21f4091853105b23eea245c4f32185061621a8185010d0ba67c989830b5a11ea171c7a70f2907461178675042106f61d088af116606f40e8815a84c7179c3608bd2812f025c131885d0f9d025e17482e30d3e025a243c6dd1c3912061698439004229d2222c73912ca2fa4222882b01f9108638184210e110ede22f8dc2852b26d46e141dd851e077207ac0f5052906e61db81b8850315c414040058cea0012043c527010d11ee2918086880f101c04344778a9a021a23ac555010d04c609880868803100404344738aa6021a238c599010d11962c4808688c31614043445f8b06021a22ec54b010d11662a4808688ab151c04344518a8a021a205c40b010d10362ca808687db10340434015802a060216ac53b057906be31e83ec81c30b54660401f803e06ba000c00101c101be3d5806e85cb1ad484f41e38c92078a011c02305c9098e2848262889b1b6445644478c863fca21ec62b0b0d10ee65582348873381415e4105820a09a2081c37f020510de36d839c83f71ce46c0837912ca258c4b685350a6630445ed8dbf03de09d445481fa886b148404344338a4a021a217c4eb0853247404344278a52021a10dc7390736258c644895b10061b24365821a883f1f3c1c485091406217220ac4eb08b232ec1de43f98422099c7cd8162853303b414c4061964a01840c0400b80163c8a186c00b06190dbe005836e81ef002c07b4051801601420b7c00b02dd0f9600588fc87bf002c44b42bb80160aea1c6c00b1f910ca60058f1285db002c3a742df801640ba149c00b17c1019e0058066809f002c027426f80163c0a134c00b1519099e0058b0a846b002c4e8422f80162c72108c00b164507c600587c08303002c594416380162b3a0abc00b0a35041e0058af081ff002c28c408d80161472040c00b15c101d60058aa4808b002c539403b8016193200dc00b1629004e05880cc801f060430d400b8016003c0b1808d01fd002e13382e10076041c007800b00ea0f14040804502c62a5c56f824f15b200844c38013045e2b5c3168d410c0e2b7429585688027003c03a83c50016004c50f82688027041c007816305c24112007c00b01023dec00987a5001e1b34066400f80261e940058075078a3dec040800f15d208444ef400f8016189c03a80130f6201143d2803b0f7602040078a9915de00844a48ae7106627ec576400f801601d41e280130f6201143d2803b0f760204108801d212e3e84550800f010d004e79a800b8102021c0058013003623cc19480cc8037021c0078087001600ec0098157046a006a0abc1f10025006e043800b00361e34022803b01022a741178157130e3f4200dc0870f1a0114005803b00ea0f1404085af003609bc7e88f7102ae261a137c087002613c413787af1c021682137c087071a004a00dc0870f1a01142d780130ada08bc00d838c846b13c40408779178e191c4ef407584de01d40b18ac080eb0b84137823500e909be42c82e1007609bc1498ac3152a0b7c605856701010a4e149885904de2b1a149c85904ce0f7c170803b07ca084616f821109920bb431a804d0526021a1f2c3df05be08441f2808087bf0b8408383df010200ec1f2c01d15290f7e5648045010223cc566889500762a5435a83bb8042261c69543958a9e021a1aec57507f10ce6170829a8657154404342e18016021a160cb07160a2ba42f3907a857b020455d429b80762caa0e9cb7120e906ce692801183a606cc0088d1483130eb4062414b88f6048a08ac96512c630445ed81150ef9021e1ef808715f2062457387890296021c57c818915ce0a6c1dd87ac85372fe42cf41898296)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc5b581bc81ff2fb42b8873908fa358c1bc896b12c610ec6f38c89099e3f340b2832d170607ca06ac2d1020901661dc83890c86031c02c87e901aa20e406085fd037603fc09a807506de088c14d8fd1131221cc15a413581fe016406a88390712190c2fe81bb01820ee406387e917ea051a07fc3b9018e094c02c80d50fd204d411180ff153e2aa455180a31b2d03fe07f82d314ee29b4538907f14d504d61dc80c704a6016406a883921861bbc33987e9045e006c108810704ce179c3568223026a0a6a0a3c2e1153e2a845548a99153a1f143a0413593fe2cdc043405984a6016441c90c30c860e2437786a90862021a02cc64300b2339a07dcc1109021d6c55340598a560b841dc80c704a60e2428080f7028e01640d0873901ee258c5ed80fb1fa1016629580f7028e07c4339891700b2095c09a873d059a05f20a3c22f042206041b78e68826b03dc4b2896318222f6c3ad8f111fa1021658d8085156d03fe08382d314cd031e3218564815b1e8c593409b9a9618ac7e185f8802300cc00881d1030219cc17a404b8ada10d2019c0330102004422880110f7e19cc25180110096068c3df80330102097c601867306e2026c27684e30bb6419c24483bc813708bc33980110096068c1b8801b0bce00cc04082bd020e0b8414d83a100e9012e019808104be00443df8c03045e19cc2f085df07ea122427681810fe60b8414d8135009602b42f3801b1b9a3e8c7e18d4b03d5012e3df85e109121fcc2478207008a0d3c14f80c68067097c00887bf094e00cc04d804b0bc2123c24487f3069e0d34151829f05ba01dc06283e501de04c40c6404b806619cc00887bf01361ddc253825f034606a402282bd06e2012c191831f0fe60cd447f84890c7a18ec2ed80ff02ba01d2025c075045e006c2f381a9008a069c0c787bf0eee06042538021060620540a385db02de09a46a681630096041c24d818682df05bc1864147835201140d3818f0f7e1244247816300ee353415183dd04d1026e0088459006600443df867301360fec312889f0fe6068c0ef834e8137060401980110f7e19cc04d8163028e0f040da81df0e6223fc2ec81e683bf0a8c04e41b58c7a285c041804500ea0af40aec269059e033c0b1804103020084181881503bd051e117801b0bce041c0a3815d0d560b8a0aec7bf036a027622a809c828f1efc24784890bb21fcc1a782a3013b117403b409b80221efc33984910c760fac398829f01360b8437c409b8ce61174208404b8c761efc2488731053e282c460804b07d60f0427a83f28067097c00887bf0ce6026c04e81470066124431d84f50e620d042f1403382ba05bc13483c10536002c5bc818105fa058c50b8083008a010415e8075004200cc1678815130e0c64035878482df370c16d863d141601ec0afc04d133601da0a3c67304b1027604d84a704be00443df8673065202741b081470642068c3c485e119a2123c0f5815e813b0ca404d825f00221efc33983c102de02746e182db054a066e505804d11c223fa0b7c31f065e23fa04ec329013600443df8673013a1c9c3948489053e0cec0cd80c4813b19cc008809b00ea09a41e0829b00160ca417e87bf0896027414f82550e62311c022849107260af406782cf03020acc010886f0066261c598816f1971027612f80110ce60274062432981360bf400886250c7a18ec1348a1702c6020c0228041057a01d406782cf111621dc40d81df9a9a04240b2803384d2222c43a893516d608bc00d85e702c6061c24f849d0066098c361829b00160d5a04ec7bf013a12244a085e106620cf41a081df1f06307c2318432830f033c16782c48137129c12f80110ce6061c24483290ce6004412f818701360fdc243829b020e05741fd801b00161004208c7bf1d3e0a8c22a80768803126c31d89e302c50fee00884890f7e19cc36c86250e4d0fde11785e706e2006a0c3c4a704be004411786730fe602b42f3801b030e09660ae86251f4609344bc41878c4a1efc194889f0346177c1f2830d0d061c6c04a8f6506ca061a056c10704b2126c056425981020af43398011020e0b8414d807507ee156468983a104b23e8a1fbc07501020af4339801104be041c170829b0f7e300c1fb8393074237347d18fc304b2352c0e343f793ae3b721d0c00b003600440c080970042058c4928c1a815b02b403a43298f7e178419483411ba502b608382fd0fe6097c00887bf0ce62264471886f074202b402281a905ba1a0c5ae82a3018a0c4c07487f7031902b6056888b0c7a09a21d0c4a705fa1efc5af848f0aba17842ed81a9061a0114445826886131fcc1a7425f80221efc33984a305c200440c0825f0c76189400d845f053604d40b1822f0bce041c171cc1b124a0af4010807484bf00443df822f0ce6097c00d83090fe60e8435586bf07f60a6c14f82e2874319cc00887bf061208bc0c0825f0036179c23280c5053e1cc4248816300ea0af401089251836117c0834309891211a4393425f88ca227a0e7c1db1355031e3df877703020af41178235018e0c5419187f3053612244a085e100ee063c19a8075036a3a7c01086d90c7a18ec40a8925130e006c7b0828304d2058c3c285b3039e0b3c0208cc300d6030c18440c78f7e031c21983a1018a10440d1834f0bc21c9412f43a18f7e1224231894102d5) (ReplayFast.packedGroup 6 0x85479d40ff87021df42b8878902ba2aba039c691041606f4199405d8e7225ac6f3824f15b63acc6cb81650efd00a6651805d0abe008c0a680ff160e3b4418a802908122c142f3873912ca25ac4658b6b032a1bca02ec55f03b900a62af8ac701fe2c1c155814d15b21ce44b58de71f522dac45d8965110e313c5f48d411da205d418a8a9d1382008c07981e100ba40d455981950de62ba4039802909420344071c5ef060d01767d48ed11a822a744e0875715663db40d8805d0602335409d82f90456070442488450fce038c113903283630ae42a0824311ba089a07fc55f00461a440d88ab303c2082c0c18f6d160a2f0c56387391b2e1dfc4b5831506322dac2028ae901fa0f24761405f99ea16dc2dc823b00be07ca075c0f305ea2aac24980ff00762abc372861701d624620a6c0230abe0e544a182dd014a05340ffc88d04fd0536011839505ba02942af833b029a033482f8a7b152642ec357845a83bb139c54e414d86760e54011855f03c2016412b84f30702077439c896b12c6379c5b58bdb058205343be832916a1077621e81d90232073a0d8c55f068d06563c4828d1d85060e32181510bf1008e01190970046060c56f855f161229c45518cf912c62f6c4b28931189e0b4c4e680ab16360e041718d750efe1df4122888d0aea1e2458985e71572343c177841b0401060e0118a71154633e44b18bdb042e42d419e83811831008e2af8183004606c40668195078a2acc187862903fd06562af818303620c7c39e896d1036400c4b18bdb12d622ec6f380cd0046417c8228a931566298453d8aab0d5e35043fe8d4d08fa15dc0ca81dd0e1106c6011855f030607841c08223078a1024116813513522a5c5508147153d04d6187831106860b4c67c802716ea25944b182ff06020bbc18c8317189e24c45ed8d7517921ff41048201036204d420d8b1086872684537814714d90d0616984b6862329941988add15b633e45ba83111b2e25ac18c83170ae215d45b5813f1ec212941d2430f956e26b45568147156908b65838a6b153a2b645828ab305a6179c6cb8be31a660c6418b83d317b1088e011838103c2157c0c1804d03b21ce4116896b12c6379c5ed8b3d140e059423e8f3b049e08564d88ac9028f179c09a40238abe060c34880ab063e0334822873d15262acc5308a7b019e25944b5896d17d2313c6f3881b1c66051c1e2821505d21ad40f5822318b214ac25c903519da0d6c011422385fa2d7c1c38222842b18a46bb86b8828f29ec54980cf135a193c3ab82f515561aac6a6847d1a5207ac0ca8243026d02ae34882db041602ac32186b9038a11240a340ab8d22128c02680ab18b206f62248475213640dc3348c4520fa11a4099842681572d7c1878343037a062c0558f3904290cce3488b8d18b22d7c18783330cc2428a105c39d04161024371809a867b0e5423d90c30ad5060e0c1831f072a0cec012873d0706258c2628bdb218611ec2b68d4120bd060e651855f067601640c1804d03b20e54503856d214611ec1c190f4845b2c1c5358a9d158e2c14169873f17c6198c626896b02ea2dac7f2826307e1076616d862b03b208b219dc691013e0cec4ae81bd072a0e8a19dc69104ab1a8404a4217813e425a0a3c14718b1027e34886ef04aa027a038c20b00e2027a109c73912d610a45b5821309d5057607987890e72258c5ed815d0f0231ac10b415d8e72258c5ed896b1bce07842048b5108fa05941bc8d81028205720cfc56d1ffe42ea0c4c0ed0676067c0588188867713f459a433585a629ba198ca6505a62a5a0e9c20b0812076c3be87810d560c5431181cf133e31cc764407189de074c038820f012906160c284c4865f15dc192432988fa0592191c3ed03720daa18fcd05020907de1388362837f1edc0fb4199952e126c54c410980820384084819901be06fa03fc07f09da35b40a9431195b62ce456e430d9192197a075c42901d613aa17ac6910cd619a44ae90371f190bae61589b88473119411c41f788b2117c0fb42e9956a007454f42e395be2a8c0138a7085a313d41d8825e821f20ac08742af863203f2130c17506bd097e22f84e284b3108412c425d88ca031212cc10f0e11053e1308324810f05640a780870989095e12b84c0810f021c7c9847a84af061417484be815306a428280a884ab3744239838b16e23d0a111c5ff03760aba052cf2720da0294477414d872a05345af878118d615b421a847b085a062c25f84c50916085a0a6c781072a1dd42b6843508f62f940a684c506ce009210bc88d1da22bb20fbc76d0ee2097421a847b16f62e7a0c1c395062a1e042b6843508f6060c7bc84c5098210b40ab8b5f18b21dd459e85f3130107c610a82170c9201320dec18b0cdd06961f6866880931924223841f00ee0694024419f833e06f20f5c52d105212e20f2cde717b60592081c6bd03ed00e60d4850f0071036e14087388073079401c83ab0205012627e8049037a04a406280db02b212320f3c13108f506f607584fd03c906d60cf8df501d609745cf818c823b11f42d78aa703e21ce408e8965051630447248352830f1ce45eb8d2882fb102c230843482df0bf41a18d490ebd05962bb85750ef61c241218c3905d603d20aec7fd0faa3db40f94147862215fa09ac6b50e722f640148d9712d6127424d849f089e)) (q (ReplayFast.packedGroup 6 0x4943af8dc7129e0bf4182813f06922094212860f0962063c24f88d3025e0c543f982fb0442269a006c689054a18f4024807d035a06cc39e896512c625b46278bdb1036371c3ea894f011604fc0cb884910221f9400683370da61b544ed842901de11ac275400d83c20f1402384c903c2078c0de8027068235d417f80e7001a0702024c6890c7a2ab4105873d0b6a17ec4b2836d038a2fa425c8d11019e40dc205818b14c20b9c0244123846201d409181d5819a0af2091c29b054a18f400d826703020af4010898703aa041c4ff8d2b045e1aac344872b0dde048a0eac2bd030200844c387d50036371c18184a70992048411780330bce39444818daf062a0c5c4bd826f02b621cc46790a303aa0d5441e41218c7a0482118c2311fde08c40668a7b156a1cec4b58b6b12c62f6c1f48ab70d120954149cf39051b0fb404a42478d121f3c19b4231848e2a7c5548a9d037e26a431e8a930e7225944b18c1117b604946e387d5129e0674118828982422a82118c193046204b213fc38909de0a32123c2a50c7a09fc0ca81ad048e085c39e896b12c622ec5ed8e510efa076435586890b6a1cac3e7836d08da061c12b83ce848f09fc0ca819f054a18f416d814d05120e0c1c490a3048e01343f98043043a10342fb82c909d6105470b4289835a18f40f085b5051207640de85e719f20a464b2896b12c624c45b58bdb0faa253c0a5428989e60a220d0c85d034211dc03b428d8c7a0a26501849684ff18f439d896512d6258c0108b6b17b62ad45598abf1b8e09840908ab684c3240c72882611a4904764ba87608047008c08e40fb804603ea132c02309010186011806084af008c4b740f7804603da127c0230d5108f601186ce8033008c00c40158046005211dc023093108b601183de8453008c832422780461e720aac02302a9088e01182d4842f008c7884215804639aa109c0231ed508360118fb08417008c81c417b804605ea104c023202d07ae0118edc83cf008c4ea41d980462c7a0c0c023030106fe0118aa6837b008c53a41b380462b8a0d8c023164906b60118b16833f008c586419580462cb20c3c02315a1060e0118af282bb008c189415180462a3a0a6c023157904ee181853501961e8206cc4510f7e13b409d845f0bbe176c1038c03034e122446280d9098d052e0118b170f26065c427815b118e2c7c7d881b2828f14ac01a413b89da097a087c7bf13b61c9c3948489021d01b6036811114bd048e22b8668823311940f341118f7e0b740d4850516ba0da409380c4821f0a7c06240ff9f3607a2075c0891872096205dc73d12d6379c4b28be912c6126c5c5810f21da0172017c40901a90096012802f009902b63df81a916ba0a5201bc2a5006e1efc16d807303e2075c1ea871281570c2c29c80d10f410296185853901a20dca04fc0ed01620a5204dc57b194a05c4716409386163c3c68140718a6e0dd462540678a560da202ec73d12c632245ed885305e501663df82a505b601cc21b4025854a18c466f402380e20b84011802505bd00a62b8868d0e7a0e3c672402580e2008c19c802300b208bc01280810052041c108805d003610f40e7855f01ba0f1c133405d8046016411785e7004601640498029020e0094040849b0abe0dbc79840598ef20094348805c804b1de40148023020e027c117805902c6026c011801b00b2027c0f082db00ce076421e8d4b05960094026811906ca0444261409b804608447578cd90abe099a04cc335154101ce0d1832106a100a601480718f6a128c3518b6f0892331a014c1bf05c2008c014807500e20204011822f0f12006c2f385c903c20a6c049801104ce084411a82bd00e6058c04c8989130e262c43988cf1262379c2eb822b0452089411e884310d207041488cd502961c1a04cc6431ca21dfc2b6831521460ea41bf84eb0bfa0dac12d80ef058e10ac203823307de0314106828880e7179c1ae8d29129625244a38fcf119e24c45ed849f1eda1f541ab4071804600a43c4801b05b60a6c049822f0022099c108805902c634a41ca8947014a2f6c28f833c805300a401182de805300a4055818900e500a604c807080470b84011855f1fde008c554855f161e2c9c04d8b1901d61ce44b2896b12c62fa46278de716d600a4056844703121124370833307ce2c82056c0230abe2aa45938b0f01362c640758ae50e7225945f48c4f12d6379c5b58abf13b229dc05582d3019e35d40138b21015a3eec59c81eb048a02ec09181ad047900a65728b1903c22c3c59389d915a601cc23e8b21015a090c38480bb1f522afc132802905ae06b466a40eb85b60cec1ca80590526029412b8abf067a137c009842880b3027c02c409b873a352c3c484090d56119c56981870ce6026a014c47d1f363ea4882824310d20b5c11e8f948047008c2af814d005203ac84b8b1b0702328c3bf877d062a223414c80ed0f12084c58940eb8d22425c02ec18300e500a665180230abe017401480cd033e35046d5905f05d21a440a884428053157c02e83c50052053401184470812112419983810efa15b42b88fff15aa3c3457689b9028d0176014814d0046157c02e80cd155a2aac53d873908fa25ac4b68de71b7e43b40758ab71a823b443fe832e80bb05342af80290046078403983810efa1dfc07f805d0e7225ac6f3816508fa) (ReplayFast.packedGroup 6 0x11e023800d00ae060411a80750036020415e802111e224944c3806d02c601c4083849b07361c7c0528083045e00cc00585e7187e0c3444c826b044a238c18e8cff025900b63df863d054a00b2041c68900ea020403687bf030200844c380830efe1aac09c866b0cd2257481b85fe81071efc02782690c7a0a9416d802d80e600b2038c08108be01d415e81810606370c02280cf05761e84041803280db0604181801b016a02fc083822f0066126c2f3838d058a25ec0678761028e011202bc047001a01c402b80c1037e06b40d98187030608a40a682570e7e25944b5896317d2313c45d8b6b17b632246fb8fbb00da415438f857b029a079c4a7810f033a05447a2812c81831cf44b2896317d230444438bdb191203044d48a97153e2a4c54c8199152a20644a78c8d10a6373c09f805d104a0c1405c8f9d12ed030639e8963191225946278be90b5e1bec08c802101ce1a2479f8ab515562abc7838dcf0c7a037409282dd0352047c06082b5082e12d202bc071008e003402b81ad045202fc59c81d880af1efc31d849117f62fa4608805713522a5c54f8a931532066439e881912c62f6c6448853129e0bcc11b8193013a2a8401681a308ca178202bc0210f7e1cf44b18bdb017e015c08a877f054a282c16d831502a902fe3df863b09221a2401685fb034611941908205013a1782041c52b01b101c6264800d0b5e01c405a8083153e2a4c54a8b911542179c5ec87390732258c5ed812a8107003405a8071008e02fc0f381ad0366061c0a6820d03b2179c39f896512d6258c4b68c4f11962dac5ed881b093a127c30681730392050c50b8151022e020c18c81bd0f0a05a46a64143816a1efc22f863d054a050c0d484f905ce177c209809c828701340de8d77043104ae626877f129e0aba05fc00d016a01c405f873b022b25944b5896300422dac5ed8ab514f60fa455b40bf801a1efc15280bf0ce621740d381150e7902fe152863d001a1efc61d88ff050e0a14089804d09a902d63df845f109602fc22e885c80e300340238689017e01c40df873b12ca304405a8f0681b3117c1468434816b1a2405f87bf01b214ac04e80950ebe0a8c0d282fd016a1b4c18441238c7a3c1a038c00d0d1202fc26480470b5e01c40d681b3030e053439c896312da2f6c40d894f021e285c0a8804f064e020c4548d4d0379043e34487bf0c7a0a9461d802d0d56068c3bf831513cd01c60068689017e193c3df86fb1e0e18f439d8a1712ca304462780e7004228dc5e48aab01b214ac04e875b046e0d24038808314c1036631e868908be10d423d90370bfe2574335871702f102fe3df845f1096077c14e406d835a061c0c1820d185a0762023c00d08a2025c06c806d057a060403a829b0036058c0838021073622dc4928047050608bc2ad868904d2025c0b18451008a3ecc1b684c50bfe430c4ae823908f501b600680d908a2025c2d786fb00da079c0ca81bf035a061c0c1814d04ae1cfc4b2896b12c6313c45d8b6b050607640878151142e3d1408881bd008209f46878fb307ae15e420e80bf090501b600680d908a2025c2d786fb0246285c39d896b12c622ec5ed812b15522a7c5498a99152a29e44a789450736026c036412b8e7625940108abf08a2025c2d786fb0ab6049639e896512d6258c010885b11762f6c55a8aab155e29ec53089450736026c020824a8247011c006411992ca25ac0108b6b156a2aac5578057185a2ada08ac75300ae02ba087c63d00f611440168119035d011e152863d00f6114404b82db006206a40d3815e80631efc1b487f306a100b6344810e801b00b4018800d03aa060413380810a5e0a9403a81810c4a0af44d281bb028500c6016800d02460752016c047005a00340188213032a18940d987890052060a018c02d001a048c109402d805a0494066800d0c4a3fbc39e8031009100b600681250256033439e896d1b7e258c6448bdb12d6216c4b28c110772189437d8fef14f6291c4d68aab1cfe2adc016831b025a21ac09790bb155e187c08a8ca504ea0724454817117563a142de412f8c4a00c60188094825705b44ae8fbc824b0034092873d12ca30440958227075d04ae39e812b152e0a043c48a9882572594010878900910496006812387720092006c00d019a0af40068fef001a0334559800d0426048c00680cd155a1bec39e8965182214bc3af8d950492258c5ed896d1b7e33d41508be90ffe25ac5b5885b019a29ec3dc8a9307d239fc1a484250c1e12c425c8733019e0ab44db81f2801b048c006829b0102099c0c0852f003601d431e82bd05da0c0c01089a512f625f43d08987037624d406487d51b8e2f14117800b0bce240c7e7812a801b048c0068ae5032a2c3c5548391157d039e0d98021155900360918047001a1cf402480e7152e06fc1408a9881cf1cf44b18c8917b601f40d68183042e06cc7fb877d0c0a34ca024caad029a0a045574047953a067c013c07d15650036091800d004e26a454b81bf153e2a4c550873d0a5e36544b28963187a00ac0c9867b18222f6c2ba81250402240a013c1e1004e01f40d681d90bce0a4439e4027841605344d68ab5156e1cf4150896b12c604545b58bdb0aea0982006c1230df6193c344800d13522a5c0df8a9f15261cf42978d9512ca258c4b682a117d230444438bdb1b7e))) (q (q (ReplayFast.packedGroup 6 0x2c14b404d873603cc13381810242020424d852f02021bb464682a901a20af418c831703e6363a023c0130032006c03a81d5078a03cc1b782670536060437d8253010214bc15e830300ae1b2c116401980260034166801913522aa454e8a9f14fe2a64023831f14be0a9431e805f009a2a5410e839b0e72026c71681c9194a25ac4b180df16d62f6c644861104ea0ac202fc00d0026006454f804715520c7c31e8a99153a017c1c485b50b8a003418f863d071216d404c89ff130e24c44c48d6f00da0cac0d0406d8bce003416682a50c7a41d4036838f07c6393c30a406d87121f3c339865d1c46025202fca99153a06fc06d8330808f2a6454e8a7f155203cc02380371529011e5548a9d083e2a640df80db152d0066009800d05a600645338a6b14ee29b42b88047006e298a023c00d008e02644ff8265130d011e1e28571001a0b4c4d081bd0df61a243e783310a5e046c13a80570871006600680d505a6004c02f806d00e60064169804680e701b4006801305a6035402f812280db003400982d301aa017c039806d0033065458c8ae500321b8459085e7119e22644bd88e30ebe0aa4259406d801a004c03980d505a6017c0368217035a07641148f3280db003406a80a7002601cc0e483c505a6017c00682d300261bec03689c5160a2bac56d8f0d156a05ec08d827500ad01b600682d30df601dc492898700f627045748ab3160e1bcc56c8c8d0606179c481889912ea28dc18d806d040101ee6e3807b129e1f540cb88b1011a15c44ff8dc500ad02365768ad50bce30fc72888e90a7901ee55789ff156d01de01090bb156e3cfc79940738d12035431e82a505261e6a024c96500420124559405f883e0484023819500a700fc55f4047808e046439c4047842e060c0d68037030d010e55790bb155600de04d821a8027004c0218075001a0b343df80ad008a0b3c01b82688087003416680130f7e02b418f8037854a01cc31e807b006e0134470899b136a031403b848908ba250201bc49109ea282c03880370bee034a009c05f0536006c009800d059a01d402282cf04d20a9431e8267030210e402180810a5e014c0dd81f1043e075c026842900e213ac0778095018a101c00f4043830200844c387d51b8e0c0c02284c9094e0484063822f002201342f389030eba010c18a831712f606ec851819710e6233c15b8355018620ea009c05f00ea0a6c00982bd008e001a044c4ef012a41d4195820e802703b400982bc80bf0034166805f063e18f40448aa9153e023c050804d011a238421484e309ca03bc7eb40a1801a0c7c16682a50c7a01c401980ef014202541bf801f080e1fcc06281ab03ae104c2fc82330e1e3a42050c0ef0d12276c0d28094806700cc217408f801a0c7c152863d059a09fc026821d0e7207244b58b6b1a4a0a22044c05f00ca0032043c6bf0bce3f3c68a822b036d01c61d483ad0fe6428a032c265194d017e00680ed0066017c0238a4680bf00340768033008e035202bc021130e244444288a900bd011e076842909d6011c7ea87f2808f078c076842909d60284152863d21460ecc21a80c508d609340da40338162004c018c0d515250036170800c803f0ea4746400f80b21efc0d482dd16ba003c19080e900e60d3408f82a302b20572007c6db00ad003600f80750302011c312800d057a0c0c0438161014a058c007852b08a21174040885d0062041c809849b019203440c082bd060608d40388033045e1d844bd89751c1e3f3c4678b3119fe038a018c09d0b1e17542e990aa801f00340438465008e003c097808f008e003404384650c4a01c40328088801f007c006804700ea021c05286250062003a052c181057a0c0c16883b9020e0204057852b0952029402240af87720b4423280a5011f1efc0d183e4810f011c36d86251476015e06286250c360ed404a401f803e015c0ca406d8a6e19ec3b0401f808e003400f812f152618940388aa10e8225944b18be9182201640448c8917b606fc0c98a9913522a5c0cc86091716206442982f304023e1a00fc00d003e011a018c4f9067d007e2d78071025e01b40f38183029a076404781b3045202bc0c3801f037a021c0678d5312ca258c4b68ced189e1284644881b1cee38cc6cf8108803f01b4097818300e2053404781b3015e061c11481d90c4a00940a8873d12ca2fa462788cb1e8a007c295800f83521efc1b482dd16ba0974007401f9a7635141ba801e801f0b740d487bf0062178438d800f086902be3df86250922113413b80c5034611942f0845d013a217485540a589221efc460803508ca117404e86db074d021e012815080cb11443df823f035e069c1b482a50c4a021c23d8435069e04c407c8064811f189402c80898dfa3d92041c4510ab501b65fd8083025e01c42d78be9182224c401080e705d628dc55b8f3f155e023c18d873d00c604f402e896312da22ac41a80890d8e2f6c40d86d70efe1df418a826d0ada016453d80a514c230a46a6806c814b01643df81a905ba1a0c1a682a3038e05bc3908fa281072fec09780210e7a25ac42d83b9155611443df862500b229ec30f8a17039204447b28a6106da0d8c3e490bf051606ec2368fa3169e1cbc33981a70d5602ba038c62502da1a24242840e80db0d641bb85ed0cc9011e02381950536015e554807d157d) (ReplayFast.packedGroup 6 0x341708003002a2aa40028aa1205a00642d783b7063e1ce46cb896b12c6379c5ed877f129e0c5418c90a301fa0fb421f84530ce6311201ac4f500e2097a019c24301ea1c22006c2e100a6006400a80070d6a00cc01a8d970af615e439c80d512ca25ac4b1802104ca2dac5ed80790efe2aac0068324806b00fc5574033800e117c6e18064805b07bc0348a370259006600a8007000600644d482e1153e2aa4549873b205a2f8c4b2896b12c6313418a8319062e30445b58bdb191200b454c8579068a0bc454b845110c22a541cd8c1b1d0e184c2f580dd0002072467482ca805b006400a8a9f000e0b8455480051542000c8168c4d0e7625ac6f38a9317c60c5c18c85af099203f421f84530ce60a3462240198032005400382e10b5e00dc39d896512d6258c6088c4f0042379c5b58bdb03de2f245578abf073e1ad45f18c4d0af60c9461c82710c260e6c04982588033001c016873b0006117c170896500422afc08a8019012900b601b800708be0b8400a80030e7625940108abf000a2f8c0428315214600661f68435084e027422e813320fa094200ac00315461ce44b280211571004e28083be802315ec18c878080170b840ca400785c2001c00180110411001e17081e1002206fc0038003036206b40cf80f7047a00540058d97062a061c10b90a30112007c1f6813480230b8400180f7002226a454e8a9f00322a8a008c00301ee001c008831f019a009c016873d12ca25ac4b1896d1822379c42d8bdb103607bc77d900300262f0c5428a6b15d231342bc857b064a024c0194013800e000c174831f0d6a3a4c009402d8022000c07b802d03b900ce61c827106c603aa016c4c90022009c00380cd000603dc1748013863e1cec35a8be312ca25ac4b1896d189a30446f38b6b17b6206c2bb857503de39fc15f900300260c92013c003212e03da008c00301ee001c00882d314e229b453589a104f610e2008c1e1000603dc0038033004e01f439e896512d6258c4b68c111bce2f6c40d81ef1df6400c01a8bc315d2313400885790af60f140168324806b001c001873d12da206c801896317b63bec4b28c1103de01f473f8ab50e7a258c5ed87fd12d62dac6f386b51b2e0afc7498577065204b419288af04e207a2013c00301ee009c0198035006f01f455a403583c2000c39d80050d6a2f8c4b2896b12c6313418a80211bce2f6c19490a3010a2aac1f6801e8067000c03e8ab88027018c61c8271116603fa003c2e1000e03340188007019a004c559402d812603aa012c96317b6000c10a888d0079004e00180f7000e033484b87b90d6a2f8c7498c4d062a3cbc3338577029e34d2003c2e1000603dc0098007153a2a7c00183971545006613d8a92800f001c009c00301ee078400581870312085c030400b835a000c0d8819f01ee1ce411d801500c225ac0f28962800f000c07b80f3000e004c129800a80271ce44b2802100862ad2005c0490e71001e00380ed0162002c001873912ca10a40108f270445002e07680030066435402a4007800603dc00581e10006001c0d681d9029a06c439d85e717c625944b58963062e0c644988b6b17b6052a005c00301ee001c005401192c62f6c77d896b16d6379c3be8f0d02ea2234650832915d21014006c39b0785002e00180f7047a06b41e881b117c6313418a856d042e428c07681b909d5001e0f08003000e1cec4b2896b12c600846f38bdb15722acc55a8aab17c60ca46cb40078c8602440c480490e79000e0038003001a0164082800b001f341424a80748017000c007800785c2004415e80110006002c03a800705350046170800d0006002c06a8a4680171024012400385c200341668019000601d40058045059e09a415287bf005a18f40cd87bf10ba05540d387f3016e0d4a005c0130006041c00682cd0032011c0088a17006a020424d801b02c60a6c01b822f0016179c4f140378102126c1cd800d059a011c3df81a916ba041403a8689006e23c44c38ff709ae15b406e811f057a397c027877f0d5619a420580c50fe6063201bc057030100d63df81a916ba141405481270252031406b8489088221740b540118032004c0018107003601d40c08097006a0204295849b057a0c0c05f822f0022179c44c811c80070064009800d059a01345548a9f1532000c18f82a50f7e00b431e80990b8a00dc481831506a20d2c0aa81a702ba282c1ec4037801a0b3418f82a50f7e00b404c8989130e35bc6168a95141619cc42e815501f6069c03387f28007013455481bf00262a6454f89a9003216bc00686fb008e041401b8199152e1ce4646896512d6258c5f48c11110e22ec5b58bdb191220644298a93129e0674001805f0ada230454a839b19fe195c153812d017207b41828f7f05ed017e0268aa9153e0064009877d12e602fc5c840378f7e03cc04b8a95006e15b42288206809b0064009800d05a603540238a6d14ee003416980d5008e299c3df82a5059a00b404c86bf04ca24944c38c2d1206298c18a81551415011e3df82a5022609e40d487f30c7a02da00cc013001a00640c0807504ce041c0238045059e09a402680810a5e1f6c15e404d8c7a0a9400d8181009a015e01082bc809b041c133829b130e27fc695822f0d56091a023c01300320dbc083829b00ea0034023816303aa006c133804d045e)) (q (ReplayFast.packedGroup 6 0xaf409d80211292261c1fc8243057e3db416b4007800a0a6c001821100361ad41338075030203cc15e8021130e09bc3be400585c2000c0058209000a002c0ca80070c561e240ed839d1a9610244e186ab133e3f0c12d8d85013a012a005c019002a002c00e8a9900460c7c018873880472a640028023152e10f46a581cf071e36a2011c00503b6001c3158d4b0812270c4cf8fc304b6344c0c2401d802a002c0038005005e0354032800d8352003200ac0150033014c554401580560054002800b0006001c2d7801d13522a8c54c8a5f14f21d044b2896b17d230446f3885b00322a541dc8629152e206405d8c5300b60df200cc74112da206c4b5885b12ca30440118041003204343af8141028a038200ec005000e16bc00580150056007200cc96317b60e7c0208019004a04b401b401d80064044014873d12da206c801896317b625946088003003a425c8088a7b14c22aac0f7839f0082009400c8037025a0c2c065875f0282038201bc96317b625ac42d8103033a1dfc61c81f6804b1cf44b6881b0af60092015c00b00562aa454c873b006325944b18c1117b6000c551839f1352001c549801105e2020c54b402b802a00ac54880bd157d00ae0018015003a03cc002800b000e16bc84b901114f626b439d896512d6258c5f48c111bce216c5ed8c8903de00a45558083208a3cfc01682c310a62034081805d0efe30e41ff827103fa0f341e584b5039a02cc07240298006425c00e8a7b0e76259460881ef135a0f141dc9045058602ea00ac01500160014003802783b6102421e8d4b1356267c4ce80f108ca109a00ac0050016001c0d48039001b18ac00181db073a10f46a58a1b1bba270c1b28919018a093c0f5837a8017001c002800b002a003418f40238d020a3c3ae82451da9006633f84791b36108c85f400b800a001c3c4800b001a00645548a790e7625b440d896317b625ac45d885b1bce259460889a914be13242d782d100462a5454b8041004e01ac690857d01fa241c35e81f90396211462981c2804f09d46268ca50d7643441788324804b43446524019800a001c006800b0f1216bc168873b12ca25b46088021103600648018aab004a0b0c016883114f6033c1c28d4c804b000c0028789000e0034822802388be000c228807f08dd0066530800d8f12284a005c0050f12000c85a400785c2000c003819f037e002c0de8cf912c62f6c00281b101ee00340c182171b2207640e98208801b000c00381b1033e06fc00581bd19f2258c5ed80f70ffa25b440d896b1176379c00282d30c0613243c48151004e061c11d804107fe3464459815b0aee43443c0400b85c2001c0cf80030362002c0c3873912da36fc4b18bdb12d6379c11d80f3000a03dc3fe83ff001a060c10b8d6318d62e940b381f2801b000c3c482088017001c0df8005005e0014003819f1e560ee43148183036600a4005400785c2000c07b8019000e003454e8aa301462a64011831f004a2a540ab87391b020a042958955152d009620480048047006400680a300062a8c54e89a9000e0b3407b80f3004a2a546c08379194a14cc29a818f02ce0cb43408022804b1ce400c800d1532028c54e89a9000603dc61e828100562a5c2958942801b001c032800d007e2aca006c739000a001c1698003005e006401280f6800f006400180f7000a1cf44b2896b12c625b461e8c111bce2f6c6df800d13522a7455180a31532239413a8281152e0ee454a8ba51152001c340875d0482349a006c73d12ca00845598037000a000c07b80190e7a2594010803112da206c8018dbf12c62f6c4b588bb1bce304401d800d14e22b34545888d15de01043c0827521a6434419240378e7a25940108ab30006001407b80190e7a00ec079802592ca008401289ad006d0096079800303fe009201dc3b9009100de85d81fb155500c61ce8aaf15661aac7494019802a03340188015019a006454940278e76258c5ed803680331cf400c8015068d006600c896317b600ec013896d1036400c00180151b7e25ac6f389651822033407b800d8ffa07bc5308a7b155611f4876800d0aee09ca013c015004d00ee002800301ee00de7a786ab0efa15b41fe4019802a033400180f70e76258c5ed896b1bce259460880f300060014559909714f626b47958aab08fa07ec8768577001900563c48004801b07bc73f80078ffa06740fa812c800b0014003800305c20822003c2e1000a06fc00681bd05a6000c0d881ad0e762594627814d1a1e07844b6881b12c62f6c4b58b6b1176379c00385af047a0654626877f129e05d400a8183073e00f40bf818710d2234400980330366111423f40158efe05d42b681e10b5e00540c3801902fe022c417886910a21b5c019810b1a6100660f3890508a6113c13183cf0486109409b401589ea01c4271400d80060014006800700de0822006c005001600140a6800d0306000c0d881ad000e078403c803d030d003604f8006800b001454f873912ca008455a4005800e00341708015155200145508019152600dc54c8047063e06a4021850505c2000c5548451009a05f454a803b03223a641724043953226a40218a96809b11444a14047953226a40f0803d152a01e400983310087066439c8c8d1b2e25944b1857b18222f6c178403d8e72258c04d8bdb129e101201bc4c9000e) (q (ReplayFast.packedGroup 5 0x58c15e8c8d0d6a00844f188f1124a261c2f485eb1d0e3db4000400f800a002c02280750012001c00e80810006084414d83c5057a006c083849b191a1ad411a818100421f6c47889870a6e214c3bf82f1040625ec4518e0f071a0f846144007800a006c001821105361ad4003800b001e09a40088163001216bc03a8181057a008445b8949130e1dfc7b683150632428c108829b0d6a1df4264818101fa24141cc8419079e19cc0e8836d0645004601a80088017000c00282df000a006c00581630022041c1cd8003042203cc14d86b50012001c03a82350302078400e82d9010221f4441849b005a32346eb897b12ea15ec6b78bdb18e2022a008c0030012001404f82de80170024002800300f20b7a004c2e100120014133800300ea0a6c0058107002e0b7a005c0050012000c3c482de80130b84002801b04ce000c108829b0d6a00440408009020e0dbc0058d2a80130014133818100220204297800304220a6c35a807500260af40b180210606002423e8f4b1292261c0b28cc880270014133818100220204297800304220a6c35a8075046a0af416f82ed00420c0c0c4897b12fa24444c38cc9008a383c49a85b11eda371c18a8203206a065c85188c3003e021c1f6822e8023000c002821105361ad41338011000a060403a801505350046001800504220a6c35a826700ea060415e82df004200240638949130e058c3be83290efd001e170800700220036001800505be1e24204800d004d004600280750006084414d80130102006415e8107003608d40c080210606261c0088f6d073e0bc44bd8873071a0acc2f485eb0192014200cc0050026020414d80030422006c35a800700ea060416f82bd0042261c3be877f013e15b418a80452146033c1ed82bb0a5607441f68434802700140038019002500760028013820e0a6c001821100361ad403a818105be0af40f080130042058c49289870736306c0088f6d073e100a00cc00709da0014001829b0422006c35a807503020b7c15e80130042261c3be877f013e15b418a84e321460ecc1c181530985002e0838181001601d2003c003000a0b7c0028267000e0a6c03a8789020e005e0c0839d057a1aac1dd4007800a000c16f80050536000c108801b0d6a099c03a8181000e00560838d2b00ae261a005c52f002d001e002826700ea060400380810a5e002c02280cf07b60af2005c00504ce060400380810a5e078414d80030422006c35a8075046a03cc055818902c611f47a581770aee19fc340832d025a16fc4358915121e379c5ed8032800f001400d80030422031c0b1826708fa078414d86b500ea08d40c08007008a) (ReplayFast.packedGroup 1 0x24000814900020034004400185c2001400d80090006084403a81810536002c0228007020e0074040849b001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2301168 : (runProg 6 (evenMask 217) (s2301168,get4 s2301168 0) p2301168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h105 h113 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have u90 := (R u121 (R u91 (R u89 Z1246 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1255 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1257 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1258 89) 91) 121)
  have good : Claims4 f s2301168 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3403,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z978,(R Z3961 u45 45),Z978,Z978⟩,Z1883,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u7 Z293 7),Z3585,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u71 Z1152 71),Z4038,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2034,Z2768⟩,⟨⟨Z538,Z3747,Z538,Z538⟩,⟨Z1487,(R Z4138 u45 45),Z1487,Z1487⟩,Z2260,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3879,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u114 Z1725 114),(R Z2408 u45 45),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3443,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,Z3979,Z1004,Z1004⟩,(R u6 Z1921 6),(R Z2645 u123 123)⟩,⟨⟨Z315,Z3632,Z315,Z315⟩,⟨(R u96 Z1200 96),(R Z4058 u90 90),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u57 Z2078 57),Z2793⟩,⟨⟨Z575,Z3773,Z575,Z575⟩,⟨(R u96 (R u91 Z1566 91) 96),Z4161,(R u96 (R u91 Z1566 91) 96),(R u96 (R u91 Z1566 91) 96)⟩,(R (R Z2323 u105 105) u125 125),Z2901⟩,⟨⟨Z772,Z3903,Z772,Z772⟩,Z1768,Z2427,Z3295⟩⟩,⟨⟨⟨Z161,Z3483,Z161,Z161⟩,⟨(R u6 Z1071 6),Z3999,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u7 Z1962 7),(R u114 Z2688 114)⟩,⟨⟨Z421,Z3661,Z421,Z421⟩,⟨(R u91 Z1353 91),Z4102,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R (R Z2166 u105 105) u122 122),Z2818⟩,⟨⟨(R u6 Z648 6),Z3823,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1627 96),(R Z2353 u45 45),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z868 u50 50),Z3923,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1797,Z2462,Z3311⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3519,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1110,(R Z4018 u93 93),Z1110,Z1110⟩,(R u71 Z1999 71),(R Z2724 u61 61)⟩,⟨⟨Z481,Z3706,Z481,Z481⟩,⟨(R u91 Z1409 91),Z4120,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2214,Z2843⟩,⟨⟨Z686,Z3854,Z686,Z686⟩,(R u1 Z1656 1),Z2372,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z951,Z3941,Z951,Z951⟩,Z1833,Z2485,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z986,Z3967,Z986,Z986⟩,Z1890,Z2613⟩,⟨⟨(R u7 Z297 7),Z3593,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,Z2045,(R u114 Z2780 114)⟩,⟨⟨(R Z551 u44 44),Z3754,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1499,Z4143,Z1499,Z1499⟩,Z2264,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3883,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u114 Z1733 114),Z2412,Z3246⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3454,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,(R Z3983 u90 90),Z1019,Z1019⟩,Z1926,(R u114 Z2676 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3639,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1281,(R Z4062 u90 90),Z1281,Z1281⟩,Z2122,Z2803⟩,⟨⟨Z579,Z3789,Z579,Z579⟩,⟨(R u91 Z1578 91),Z4165,(R u91 Z1578 91),(R u91 Z1578 91)⟩,(R (R Z2328 u105 105) u125 125),Z2907⟩,⟨⟨(R u96 Z784 96),(R Z3907 u90 90),(R u96 Z784 96),(R u96 Z784 96)⟩,Z1774,Z2432,(R u96 Z3299 96)⟩⟩,⟨⟨⟨Z187,Z3495,Z187,Z187⟩,⟨(R u6 Z1077 6),Z4005,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u7 Z1971 7),Z2692⟩,⟨⟨Z431,Z3674,Z431,Z431⟩,⟨(R u91 Z1365 91),Z4107,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2170,Z2823⟩,⟨⟨Z656,Z3827,Z656,Z656⟩,(R u96 Z1634 96),Z2358,Z3098⟩,⟨⟨Z898,Z3929,Z898,Z898⟩,Z1803,Z2467,Z3320⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3545,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1120 7),(R Z4023 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z2004 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u91 Z506 91),Z3712,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u96 Z1419 96),Z4124,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R Z2221 u123 123),Z2847⟩,⟨⟨(R u7 Z695 7),Z3861,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1679 65),Z2380,Z3200⟩,⟨⟨Z956,Z3945,Z956,Z956⟩,Z1839,(R u57 Z2502 57),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z992,Z3971,Z992,Z992⟩,(R Z1901 u69 69),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z303 71),Z3606,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1184 u32 32),Z4047,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z2054,(R u114 Z2784 114)⟩,⟨⟨Z555,Z3759,Z555,Z555⟩,⟨(R u96 Z1523 96),Z4153,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2268,Z2888⟩,⟨⟨Z743,Z3895,Z743,Z743⟩,Z1747,Z2416,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3470,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z3991,(R (R (R Z1051 u69 69) u81 81) u93 93),(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,(R u70 Z1941 70),Z2680⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3645,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1291 u25 25) u58 58),(R (R Z4081 u45 45) u93 93),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R (R Z2138 u44 44) u58 58),Z2809⟩,⟨⟨Z610,Z3803,Z610,Z610⟩,(R u96 Z1616 96),Z2342,Z2911⟩,⟨⟨(R u1 Z802 1),Z3915,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1780,Z2437,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3505,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1093 70),Z4009,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1977 7),Z2701⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,⟨Z1390,Z4111,Z1390,Z1390⟩,(R (R Z2191 u44 44) u59 59),Z2834⟩,⟨⟨(R u70 Z668 70),Z3831,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1638 96),Z2362,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z911,Z3933,Z911,Z911⟩,(R Z1821 u44 44),Z2471,Z3327⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3564,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1127 7),Z4028,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2016,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z522 u73 73),Z3718,(R Z522 u73 73),(R Z522 u73 73)⟩,⟨Z1431,Z4129,Z1431,Z1431⟩,Z2252,Z2854⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1695,Z2388,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z963,(R Z3951 u93 93),Z963,Z963⟩,Z1849,(R Z2511 u50 50),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3436,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1000,Z3975,Z1000,Z1000⟩,(R u6 Z1914 6),Z2627⟩,⟨⟨(R u71 Z311 71),Z3620,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1193,(R Z4053 u90 90),Z1193,Z1193⟩,Z2063,Z2788⟩,⟨⟨Z562,Z3763,Z562,Z562⟩,⟨Z1550,Z4157,Z1550,Z1550⟩,Z2273,Z2892⟩,⟨⟨(R Z763 u32 32),Z3899,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1752,Z2421,Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3475,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1063 6),Z3995,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1949 70),(R u114 Z2684 114)⟩,⟨⟨(R u1 Z379 1),Z3654,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1295 u58 58),(R Z4086 u93 93),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R (R Z2143 u44 44) u58 58),Z2813⟩,⟨⟨(R u6 Z638 6),Z3811,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1623 96),Z2348,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z814 u25 25),Z3919,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1789,(R (R Z2458 u44 44) u64 64),Z3307⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3510,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1100 70),Z4013,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u71 Z1991 71),Z2712⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3697,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4115,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R (R Z2195 u44 44) u59 59),Z2838⟩,⟨⟨(R u70 Z676 70),Z3837,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1647 1),Z2367,Z3178⟩,⟨⟨Z931,Z3937,Z931,Z931⟩,(R (R Z1825 u44 44) u52 52),Z2476,Z3335⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3570,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1144 71),(R Z4032 u90 90),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2023,Z2757⟩,⟨⟨Z530,Z3724,Z530,Z530⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4134 u45 45),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2256,Z2858⟩,⟨⟨(R u71 Z714 71),Z3875,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1717 u50 50),Z2399,Z3211⟩,⟨⟨(R Z973 u52 52),Z3957,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1858,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z979,(R Z3962 u45 45),Z979,Z979⟩,Z1884,Z2594⟩,⟨⟨(R u7 Z294 7),Z3586,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u71 Z1153 71),(R Z4039 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2035,(R Z2775 u50 50)⟩,⟨⟨Z539,Z3749,Z539,Z539⟩,⟨Z1488,(R Z4139 u45 45),Z1488,Z1488⟩,Z2261,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3880,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u114 Z1727 114),Z2409,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3445,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1009,Z3980,Z1009,Z1009⟩,(R u6 Z1923 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3633,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u96 Z1204 96),(R Z4059 u90 90),(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u57 Z2080 57),Z2794⟩,⟨⟨Z576,Z3784,Z576,Z576⟩,⟨(R u96 (R u91 Z1567 91) 96),Z4162,(R u96 (R u91 Z1567 91) 96),(R u96 (R u91 Z1567 91) 96)⟩,(R (R Z2325 u105 105) u125 125),Z2903⟩,⟨⟨(R u96 Z775 96),Z3904,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1769,Z2429,Z3296⟩⟩,⟨⟨⟨Z162,Z3488,Z162,Z162⟩,⟨(R u6 Z1073 6),Z4000,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u7 Z1965 7),(R u114 Z2689 114)⟩,⟨⟨Z424,Z3663,Z424,Z424⟩,⟨(R u91 (R u89 Z1359 89) 91),Z4103,(R u91 (R u89 Z1359 89) 91),(R u91 (R u89 Z1359 89) 91)⟩,(R (R Z2167 u105 105) u122 122),Z2819⟩,⟨⟨(R u6 Z650 6),Z3824,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1628 96),(R Z2354 u45 45),Z3095⟩,⟨⟨(R Z870 u50 50),Z3924,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1798,Z2463,Z3317⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3521,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1113 7),Z4020,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u71 Z2000 71),(R Z2725 u61 61)⟩,⟨⟨Z487,Z3707,Z487,Z487⟩,⟨(R u91 Z1410 91),Z4121,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R (R Z2217 u105 105) u123 123),Z2844⟩,⟨⟨(R u7 Z688 7),Z3858,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1661,Z2374,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z952,Z3942,Z952,Z952⟩,Z1834,Z2486,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z988,Z3968,Z988,Z988⟩,Z1892,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3595,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1163,Z4044,Z1163,Z1163⟩,Z2048,Z2781⟩,⟨⟨(R Z552 u44 44),Z3756,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1500,Z4144,Z1500,Z1500⟩,Z2265,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3884,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u114 Z1736 114),Z2413,Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3458,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,(R Z3984 u90 90),Z1022,Z1022⟩,(R u70 Z1935 70),(R u114 Z2677 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3641,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1283,(R Z4078 u93 93),Z1283,Z1283⟩,Z2124,Z2806⟩,⟨⟨Z580,Z3791,Z580,Z580⟩,⟨(R u91 Z1579 91),Z4166,(R u91 Z1579 91),(R u91 Z1579 91)⟩,Z2329,Z2908⟩,⟨⟨Z787,(R Z3908 u90 90),Z787,Z787⟩,Z1775,Z2433,(R u96 Z3300 96)⟩⟩,⟨⟨⟨Z188,Z3498,Z188,Z188⟩,⟨(R u70 Z1086 70),Z4006,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u7 Z1973 7),Z2693⟩,⟨⟨Z433,Z3675,Z433,Z433⟩,⟨(R (R u91 Z1373 91) u123 123),Z4108,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z2181,Z2824⟩,⟨⟨(R u70 Z661 70),Z3828,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1635 96),Z2359,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z899,Z3930,Z899,Z899⟩,Z1806,Z2468,Z3321⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3546,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1122 7),Z4024,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2005,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z507,Z3713,Z507,Z507⟩,⟨(R u96 Z1420 96),Z4126,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R (R Z2222 u105 105) u123 123),Z2849⟩,⟨⟨(R u7 Z697 7),Z3862,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1687 u105 105) u113 113),Z2381,Z3204⟩,⟨⟨Z957,Z3946,Z957,Z957⟩,Z1846,(R u57 Z2503 57),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3432,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z995,Z3972,Z995,Z995⟩,Z1905,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z308 71),Z3610,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1187 u32 32),(R (R Z4049 u90 90) u93 93),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z2059,(R u114 Z2785 114)⟩,⟨⟨Z556,Z3760,Z556,Z556⟩,⟨(R (R Z1532 u90 90) u93 93),Z4154,(R (R Z1532 u90 90) u93 93),(R (R Z1532 u90 90) u93 93)⟩,Z2269,Z2889⟩,⟨⟨Z746,Z3896,Z746,Z746⟩,Z1748,Z2418,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3471,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1055 u69 69) u81 81) u93 93),Z3992,(R (R (R Z1055 u69 69) u81 81) u93 93),(R (R (R Z1055 u69 69) u81 81) u93 93)⟩,(R u70 Z1944 70),Z2681⟩,⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4082 u93 93),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R (R Z2140 u44 44) u58 58),Z2810⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z3805,(R (R (R Z627 u69 69) u73 73) u93 93),(R (R (R Z627 u69 69) u73 73) u93 93)⟩,(R u96 Z1617 96),Z2343,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z804 1),Z3916,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1783,Z2439,Z3304⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3506,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1095 70),Z4010,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨Z443,Z3690,Z443,Z443⟩,⟨Z1391,Z4112,Z1391,Z1391⟩,(R Z2192 u44 44),Z2835⟩,⟨⟨(R u70 Z670 70),Z3832,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1639 96),Z2363,(R Z3103 u123 123)⟩,⟨⟨(R Z919 u27 27),Z3934,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1822 u52 52),Z2472,Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3566,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1129 7),Z4029,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2017,Z2753⟩,⟨⟨Z527,Z3719,Z527,Z527⟩,⟨Z1442,Z4130,Z1442,Z1442⟩,Z2253,Z2855⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1698,Z2389,(R Z3208 u125 125)⟩,⟨⟨Z965,(R Z3952 u93 93),Z965,Z965⟩,Z1850,(R u114 Z2579 114),Z3380⟩⟩⟩,⟨⟨⟨⟨Z35,Z3437,Z35,Z35⟩,⟨Z1001,Z3976,Z1001,Z1001⟩,(R u6 Z1915 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z312 71),Z3621,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u96 Z1194 96),(R (R Z4054 u45 45) u90 90),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u57 Z2067 57),(R u114 Z2790 114)⟩,⟨⟨Z566,Z3765,Z566,Z566⟩,⟨(R (R Z1555 u27 27) u32 32),Z4158,(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩,Z2274,Z2895⟩,⟨⟨(R Z764 u32 32),Z3900,(R Z764 u32 32),(R Z764 u32 32)⟩,Z1754,Z2422,Z3292⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3477,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1065 6),Z3996,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1950 70),(R u114 Z2685 114)⟩,⟨⟨(R u1 Z383 1),Z3656,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u91 (R u89 Z1349 89) 91),(R Z4087 u93 93),(R u91 (R u89 Z1349 89) 91),(R u91 (R u89 Z1349 89) 91)⟩,Z2154,Z2814⟩,⟨⟨(R u6 Z642 6),Z3813,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1624 96),(R Z2350 u45 45),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z845,Z3920,Z845,Z845⟩,Z1794,(R Z2459 u64 64),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3512,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u70 Z1102 70),Z4014,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u71 Z1993 71),Z2713⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3699,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4117,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R Z2196 u59 59),Z2839⟩,⟨⟨(R u70 Z677 70),Z3839,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1649 1),Z2368,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z933 91),Z3938,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1827,Z2482,Z3337⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3581,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1146 71),(R Z4034 u93 93),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2025,Z2761⟩,⟨⟨Z532,Z3742,Z532,Z532⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4135 u45 45),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2257,Z2859⟩,⟨⟨(R u71 Z717 71),Z3876,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1718 u50 50),Z2401,Z3231⟩,⟨⟨(R Z975 u52 52),Z3958,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R Z1874 u5 5) u45 45),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z981,Z3963,Z981,Z981⟩,Z1886,Z2606⟩,⟨⟨(R u7 Z295 7),Z3589,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1155 71),Z4040,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2036,(R Z2776 u50 50)⟩,⟨⟨(R Z549 u44 44),Z3750,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1490,Z4141,Z1490,Z1490⟩,Z2262,(R Z2882 u52 52)⟩,⟨⟨(R u71 Z727 71),Z3881,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1730,Z2410,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z3981,Z1013,Z1013⟩,(R u6 Z1924 6),(R u114 Z2674 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3635,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u96 Z1207 96),(R Z4060 u90 90),(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R Z2086 u45 45),(R u114 Z2796 114)⟩,⟨⟨Z577,Z3786,Z577,Z577⟩,⟨(R u96 Z1569 96),Z4163,(R u96 Z1569 96),(R u96 Z1569 96)⟩,(R Z2326 u125 125),Z2904⟩,⟨⟨(R u96 Z777 96),Z3905,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1772,Z2430,(R u96 Z3297 96)⟩⟩,⟨⟨⟨Z163,Z3489,Z163,Z163⟩,⟨(R u6 Z1074 6),Z4003,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u7 Z1967 7),Z2690⟩,⟨⟨Z425,Z3666,Z425,Z425⟩,⟨(R u91 (R u89 Z1360 89) 91),(R Z4104 u45 45),(R u91 (R u89 Z1360 89) 91),(R u91 (R u89 Z1360 89) 91)⟩,(R (R Z2168 u105 105) u122 122),Z2820⟩,⟨⟨(R u6 Z651 6),Z3825,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1629 96),Z2356,Z3096⟩,⟨⟨(R u114 Z884 114),Z3927,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1799,Z2464,Z3318⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3522,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1116 7),Z4021,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u71 Z2002 71),(R Z2726 u61 61)⟩,⟨⟨(R Z495 u27 27),Z3708,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u91 Z1411 91),Z4122,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R (R Z2219 u105 105) u123 123),Z2845⟩,⟨⟨(R u7 Z691 7),Z3859,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u65 Z1670 65),Z2377,Z3198⟩,⟨⟨Z953,Z3943,Z953,Z953⟩,Z1836,Z2487,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,Z3969,Z989,Z989⟩,Z1895,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z301 71),Z3596,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1170,Z4045,Z1170,Z1170⟩,Z2049,Z2782⟩,⟨⟨(R Z553 u44 44),Z3757,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1502 u32 32),Z4145,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2266,Z2886⟩,⟨⟨Z735,Z3885,Z735,Z735⟩,Z1741,Z2414,Z3257⟩⟩,⟨⟨⟨Z88,Z3467,Z88,Z88⟩,⟨(R Z1027 u5 5),(R Z3987 u93 93),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u70 Z1938 70),Z2678⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3642,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1286,(R Z4079 u93 93),Z1286,Z1286⟩,Z2126,Z2807⟩,⟨⟨Z583,Z3792,Z583,Z583⟩,⟨(R u96 Z1614 96),Z4167,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2340,Z2909⟩,⟨⟨(R u1 Z795 1),(R Z3911 u93 93),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1777,Z2434,Z3301⟩⟩,⟨⟨⟨Z189,Z3500,Z189,Z189⟩,⟨(R u70 Z1089 70),Z4007,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1974 7),Z2698⟩,⟨⟨Z434,Z3680,Z434,Z434⟩,⟨Z1375,Z4109,Z1375,Z1375⟩,Z2185,Z2829⟩,⟨⟨(R u70 Z664 70),Z3829,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1636 96),Z2360,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z902,Z3931,Z902,Z902⟩,Z1812,Z2469,Z3323⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3550,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1124 7),Z4026,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z2011,(R Z2750 u125 125)⟩,⟨⟨(R u91 Z510 91),Z3715,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1421,Z4127,Z1421,Z1421⟩,Z2250,Z2850⟩,⟨⟨(R u7 Z700 7),Z3863,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1693,Z2382,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z959,(R Z3947 u90 90),Z959,Z959⟩,Z1847,(R u57 Z2505 57),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,Z3973,Z998,Z998⟩,(R u6 Z1909 6),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z309 71),Z3611,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1189 u32 32),(R Z4051 u90 90),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z2060,(R u114 Z2786 114)⟩,⟨⟨Z557,Z3761,Z557,Z557⟩,⟨Z1534,Z4155,Z1534,Z1534⟩,Z2270,Z2890⟩,⟨⟨Z752,Z3897,Z752,Z752⟩,Z1749,Z2419,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3472,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),Z3993,(R (R (R Z1056 u69 69) u81 81) u93 93),(R (R (R Z1056 u69 69) u81 81) u93 93)⟩,(R u70 Z1946 70),Z2682⟩,⟨⟨(R u1 Z373 1),Z3652,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4084 u93 93),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R (R Z2141 u44 44) u58 58),Z2811⟩,⟨⟨Z633,Z3806,Z633,Z633⟩,(R u96 Z1621 96),Z2345,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z808 1),Z3917,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1784,Z2450,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3508,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1097 70),Z4011,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1979,Z2707⟩,⟨⟨Z446,Z3694,Z446,Z446⟩,⟨Z1395,Z4113,Z1395,Z1395⟩,(R (R Z2193 u44 44) u59 59),Z2836⟩,⟨⟨(R u70 Z673 70),Z3833,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1640,Z2365,(R Z3104 u122 122)⟩,⟨⟨(R Z924 u27 27),Z3935,(R Z924 u27 27),(R Z924 u27 27)⟩,(R (R Z1823 u44 44) u52 52),Z2473,Z3331⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3568,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1130 7),Z4030,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2019,Z2755⟩,⟨⟨Z528,Z3721,Z528,Z528⟩,⟨(R (R Z1450 u25 25) u61 61),Z4131,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2254,Z2856⟩,⟨⟨(R u7 Z706 7),Z3873,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1704,Z2390,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z968,Z3955,Z968,Z968⟩,Z1851,(R u114 Z2583 114),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3439,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,Z3977,Z1002,Z1002⟩,(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3625,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1196,(R Z4055 u90 90),Z1196,Z1196⟩,(R u57 Z2072 57),(R u114 Z2791 114)⟩,⟨⟨Z569,Z3767,Z569,Z569⟩,⟨(R (R Z1559 u27 27) u32 32),Z4159,(R (R Z1559 u27 27) u32 32),(R (R Z1559 u27 27) u32 32)⟩,Z2275,Z2896⟩,⟨⟨(R u96 Z768 96),Z3901,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1760,Z2424,Z3293⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3479,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1067 6),(R Z3997 u45 45),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1951 70),(R u114 Z2686 114)⟩,⟨⟨(R u1 Z386 1),Z3658,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u91 (R u89 Z1350 89) 91),(R Z4088 u93 93),(R u91 (R u89 Z1350 89) 91),(R u91 (R u89 Z1350 89) 91)⟩,Z2161,Z2815⟩,⟨⟨(R u6 Z644 6),Z3816,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1625 96),(R Z2351 u45 45),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z847,(R Z3921 u45 45),Z847,Z847⟩,Z1795,(R (R Z2460 u44 44) u64 64),(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3515,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1103 70),Z4015,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z1994 71),(R Z2721 u61 61)⟩,⟨⟨Z474,Z3701,Z474,Z474⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4118,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,Z2201,Z2840⟩,⟨⟨(R u70 Z679 70),Z3840,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1650 1),Z2369,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z942 91),Z3939,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1828,Z2483,Z3339⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3582,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1148 71),Z4036,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2028,Z2762⟩,⟨⟨Z533,Z3743,Z533,Z533⟩,⟨Z1481,(R Z4136 u45 45),Z1481,Z1481⟩,Z2258,Z2862⟩,⟨⟨(R u71 Z720 71),Z3877,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1721,(R Z2404 u45 45),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z976 u52 52),Z3959,(R Z976 u52 52),(R Z976 u52 52)⟩,(R (R Z1877 u5 5) u45 45),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z984,Z3964,Z984,Z984⟩,Z1889,Z2607⟩,⟨⟨(R u7 Z296 7),Z3591,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1156 71),Z4042,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2042,(R Z2778 u50 50)⟩,⟨⟨(R Z550 u44 44),Z3752,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1491,Z4142,Z1491,Z1491⟩,Z2263,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z729 71),Z3882,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u114 Z1731 114),Z2411,Z3245⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3452,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1015,Z3982,Z1015,Z1015⟩,(R u6 Z1925 6),(R u114 Z2675 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3637,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1212,(R Z4061 u90 90),Z1212,Z1212⟩,Z2117,(R u114 Z2797 114)⟩,⟨⟨Z578,Z3787,Z578,Z578⟩,⟨(R u96 Z1570 96),Z4164,(R u96 Z1570 96),(R u96 Z1570 96)⟩,(R (R Z2327 u105 105) u125 125),Z2906⟩,⟨⟨(R u96 Z781 96),Z3906,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1773,Z2431,Z3298⟩⟩,⟨⟨⟨Z164,Z3491,Z164,Z164⟩,⟨(R u6 Z1076 6),Z4004,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u7 Z1968 7),Z2691⟩,⟨⟨Z427,Z3670,Z427,Z427⟩,⟨(R u91 (R u89 Z1362 89) 91),Z4105,(R u91 (R u89 Z1362 89) 91),(R u91 (R u89 Z1362 89) 91)⟩,(R Z2169 u122 122),Z2821⟩,⟨⟨(R u6 Z653 6),Z3826,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1633 96),Z2357,Z3097⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z3928,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1800,Z2465,Z3319⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3524,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1118 7),Z4022,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z2003 71),Z2729⟩,⟨⟨(R Z500 u27 27),Z3710,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u96 Z1418 96),(R Z4123 u45 45),(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R (R Z2220 u105 105) u123 123),Z2846⟩,⟨⟨(R u7 Z694 7),Z3860,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u65 Z1673 65),Z2379,Z3199⟩,⟨⟨Z954,Z3944,Z954,Z954⟩,Z1837,(R u57 Z2499 57),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z990,Z3970,Z990,Z990⟩,(R Z1900 u69 69),(R Z2617 u52 52)⟩,⟨⟨(R u71 Z302 71),Z3602,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1176,Z4046,Z1176,Z1176⟩,Z2051,Z2783⟩,⟨⟨Z554,Z3758,Z554,Z554⟩,⟨(R u96 Z1522 96),Z4146,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2267,Z2887⟩,⟨⟨Z739,Z3886,Z739,Z739⟩,Z1746,Z2415,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3469,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,(R Z3988 u93 93),Z1034,Z1034⟩,(R u70 Z1940 70),Z2679⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3644,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1290 u25 25),(R Z4080 u93 93),(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2135,Z2808⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3801,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u96 Z1615 96),Z2341,Z2910⟩,⟨⟨(R u1 Z798 1),(R Z3912 u93 93),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1778,Z2435,Z3302⟩⟩,⟨⟨⟨Z190,Z3501,Z190,Z190⟩,⟨(R u70 Z1091 70),Z4008,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u7 Z1976 7),Z2700⟩,⟨⟨Z437,Z3684,Z437,Z437⟩,⟨Z1389,Z4110,Z1389,Z1389⟩,Z2188,Z2833⟩,⟨⟨(R u70 Z667 70),Z3830,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1637 96),Z2361,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z905,Z3932,Z905,Z905⟩,(R (R Z1820 u44 44) u52 52),Z2470,Z3324⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3563,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1126 7),Z4027,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z2014,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u91 Z519 91),Z3716,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1430,Z4128,Z1430,Z1430⟩,Z2251,Z2853⟩,⟨⟨(R u7 Z701 7),Z3864,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1694,Z2387,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z962,(R Z3948 u90 90),Z962,Z962⟩,Z1848,(R u57 Z2506 57),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,Z3974,Z999,Z999⟩,(R u6 Z1912 6),Z2626⟩,⟨⟨(R u71 Z310 71),Z3613,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1190,(R Z4052 u90 90),Z1190,Z1190⟩,Z2061,Z2787⟩,⟨⟨Z560,Z3762,Z560,Z560⟩,⟨Z1549,Z4156,Z1549,Z1549⟩,Z2271,Z2891⟩,⟨⟨(R Z760 u32 32),Z3898,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1751,Z2420,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3473,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z3994,Z1057,Z1057⟩,(R u70 Z1947 70),Z2683⟩,⟨⟨(R u1 Z377 1),Z3653,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4085 u93 93),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R Z2142 u58 58),Z2812⟩,⟨⟨(R u6 Z635 6),Z3810,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1622 96),Z2346,Z3052⟩,⟨⟨(R u1 Z811 1),Z3918,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1786,(R (R Z2456 u44 44) u64 64),(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3509,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1099 70),Z4012,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u71 Z1988 71),Z2710⟩,⟨⟨Z460,Z3696,Z460,Z460⟩,⟨(R (R Z1398 u27 27) u32 32),(R Z4114 u45 45),(R (R Z1398 u27 27) u32 32),(R (R Z1398 u27 27) u32 32)⟩,(R (R Z2194 u44 44) u59 59),Z2837⟩,⟨⟨(R u70 Z674 70),Z3835,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1644 1),Z2366,Z3158⟩,⟨⟨(R u91 Z929 91),Z3936,(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R Z1824 u44 44) u52 52),Z2474,Z3333⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3569,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1142 71),Z4031,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2022,Z2756⟩,⟨⟨Z529,Z3722,Z529,Z529⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4132 u45 45),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2255,Z2857⟩,⟨⟨Z709,Z3874,Z709,Z709⟩,(R Z1716 u50 50),Z2392,(R Z3210 u122 122)⟩,⟨⟨Z972,Z3956,Z972,Z972⟩,Z1852,(R u114 Z2586 114),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3441,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,Z3978,Z1003,Z1003⟩,(R u6 Z1920 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3629,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u96 Z1198 96),(R Z4057 u90 90),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u57 Z2074 57),(R u114 Z2792 114)⟩,⟨⟨Z574,Z3769,Z574,Z574⟩,⟨(R u96 (R u91 Z1565 91) 96),Z4160,(R u96 (R u91 Z1565 91) 96),(R u96 (R u91 Z1565 91) 96)⟩,Z2304,Z2898⟩,⟨⟨(R u96 Z771 96),Z3902,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1763,Z2425,(R u96 Z3294 96)⟩⟩,⟨⟨⟨Z141,Z3481,Z141,Z141⟩,⟨(R u6 Z1069 6),(R Z3998 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1958,(R u114 Z2687 114)⟩,⟨⟨(R Z391 u25 25),Z3660,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R u91 (R u89 Z1351 89) 91),(R Z4089 u93 93),(R u91 (R u89 Z1351 89) 91),(R u91 (R u89 Z1351 89) 91)⟩,(R (R Z2164 u105 105) u122 122),Z2817⟩,⟨⟨(R u6 Z647 6),Z3817,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1626 96),(R Z2352 u45 45),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z856,(R Z3922 u45 45),Z856,Z856⟩,Z1796,(R (R Z2461 u44 44) u64 64),(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3517,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1105,(R Z4016 u90 90),Z1105,Z1105⟩,(R u71 Z1997 71),(R Z2722 u61 61)⟩,⟨⟨Z478,Z3703,Z478,Z478⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4119,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2203,Z2841⟩,⟨⟨Z682,Z3841,Z682,Z682⟩,(R u1 Z1655 1),Z2371,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z947 u81 81),Z3940,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1830,Z2484,Z3341⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3583,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u71 Z1150 71),Z4037,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2033,Z2767⟩,⟨⟨Z535,Z3746,Z535,Z535⟩,⟨Z1486,(R Z4137 u45 45),Z1486,Z1486⟩,Z2259,Z2863⟩,⟨⟨(R u71 Z721 71),Z3878,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u114 Z1722 114),(R Z2406 u45 45),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z977 u52 52),Z3960,(R Z977 u52 52),(R Z977 u52 52)⟩,(R (R Z1878 u5 5) u45 45),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2301168 ok2301168)
