import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2115874 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15906611389) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 12482723845) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624729795) (lf 8265145767599913156766)) (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 15033573472) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 129206509478091) (lf 128108474425509)) (node (node (lf 14429708439) (lf 3309887) (lf 14429708439) (lf 14429708439)) (node (lf 1080961228892078224) (lf 15302606948) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 16174948559) (lf 130307900334283)) (node (node (lf 1302559) (lf 3506533) (lf 1302559) (lf 1302559)) (lf 11584834533905444192282) (lf 16711950553) (lf 140203907735727))) (node (node (node (lf 873787397950718084) (lf 141304358756543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 16107044869) (lf 127004935774371) (lf 127004935774371)) (lf 15369609413) (lf 123710025212121)) (node (node (lf 1450129) (lf 3162395) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 117657945423896) (lf 12684992683) (lf 12684992683)) (lf 6241787981) (lf 1612349146650951718)) (node (node (lf 101715631349909) (lf 3162439) (lf 101715631349909) (lf 101715631349909)) (node (lf 3422855189) (lf 139653278580836) (lf 3422855189) (lf 3422855189)) (lf 51132995510293) (lf 62129722662989)) (node (node (lf 12819095707) (lf 3309933) (lf 12819095707) (lf 12819095707)) (lf 4094124077) (lf 53332555767837) (lf 62129856946225))) (node (node (node (lf 1237127) (lf 1157564758855909600) (lf 1237127) (lf 1237127)) (node (lf 10920724715757726105608) (lf 14228185172) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 15503909063) (lf 6913040483)) (node (node (lf 801725406134829203) (lf 3227941) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7449468971) (lf 128654135607336) (lf 7449468971) (lf 7449468971)) (lf 8707854109071898132676) (lf 132506789404901)) (node (node (lf 102815008792731) (lf 3375445) (lf 102815008792731) (lf 102815008792731)) (lf 12819161239) (lf 52232641470535) (lf 132507057823917)) (node (node (lf 123705863938201) (lf 3506547) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705567) (lf 15101304989) (lf 141303419314385))) (node (node (node (lf 1417361) (lf 3547567) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 16644104312) (lf 58827831894059) (lf 58827831894059)) (lf 15638143173) (lf 15504007331)) (node (node (lf 954848892909928580) (lf 3440943) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (lf 13893198023) (lf 16712081641)) (node (node (lf 6241394717) (lf 3211615) (lf 6241394717) (lf 6241394717)) (lf 66524279021593) (lf 123709622509781) (lf 69826438324327)) (node (node (lf 12013838499) (lf 3441023) (lf 12013838499) (lf 12013838499)) (lf 1441185969646010400) (lf 123710025195727) (lf 25233924152)))) (node (node (node (node (lf 548883) (lf 15839494332) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 14362001413) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 9371950412022486253726)) (node (node (lf 1695879) (lf 3195157) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 15436226662) (lf 3288703019) (lf 3288703019)) (lf 120410416439491) (lf 1062977070778040516)) (node (node (lf 31337759301653) (lf 3440961) (lf 31337759301653) (lf 31337759301653)) (node (lf 417811) (lf 16644784248) (lf 417811) (lf 417811)) (lf 16175079633) (lf 129207851638955)) (node (node (lf 6375612447) (lf 3424615) (lf 6375612447) (lf 6375612447)) (lf 103916399648923) (lf 9150593986187843240088) (lf 140203773485263))) (node (node (node (lf 303109) (lf 140754602934462) (lf 303109) (lf 303109)) (node (lf 11745419427) (lf 17046683653) (lf 11745419427) (lf 11745419427)) (lf 1630279) (lf 141302345490641)) (node (node (lf 1812111379) (lf 3391773) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 126454038577176) (lf 15906250925) (lf 15906250925)) (lf 7315628109) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 3162443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387139474911428628) (lf 139653412798566) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 12544200348022960848916) (lf 13429734148748914294828)) (node (node (lf 14966841503) (lf 3342703) (lf 14966841503) (lf 14966841503)) (lf 499757) (lf 123709890977997) (lf 1657386792662171696))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160359) (lf 1785991) (lf 128105521160359) (lf 128105521160359)) (lf 127008023109831) (lf 7181492323)) (node (node (lf 46731190509587) (lf 3309863) (lf 46731190509587) (lf 46731190509587)) (node (lf 91277957943850287122169894) (lf 116560715481146) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6376005711) (lf 136905372803303)) (node (node (lf 120409073885339) (lf 3490133) (lf 120409073885339) (lf 120409073885339)) (lf 104465954029718) (lf 1540278906820018198) (lf 15906676909)) (node (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (lf 17114325179) (lf 1826911) (lf 8892402629997261095088))) (node (node (node (lf 1679493) (lf 3227913) (lf 1679493) (lf 1679493)) (node (lf 10994736881380318609451) (lf 10201735192) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1044953874766020804) (lf 1876069)) (node (node (lf 47830836387863) (lf 3309873) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288703017) (lf 131955623329876) (lf 3288703017) (lf 3288703017)) (lf 16040714439) (lf 9150666052579048063144)) (node (node (lf 85837127663781805736280084) (lf 3375457) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 15101272279) (lf 69826438324271)) (node (node (lf 15235080355) (lf 57349) (lf 15235080355) (lf 15235080355)) (lf 1597507) (lf 140202833862871) (lf 141303956185305)))) (node (node (node (node (lf 1335429) (lf 210015244632158) (lf 1335429) (lf 1335429)) (node (lf 1026915284316102788) (lf 15033171973) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 55531042086981) (lf 53332689952801)) (node (node (lf 927837191354318982) (lf 3227927) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 16107315312) (lf 3288703013) (lf 3288703013)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 10330428900450345598984) (lf 3547567) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466531) (lf 128657893703776) (lf 1466531) (lf 1466531)) (lf 5704933395) (lf 1062978719843958954)) (node (node (lf 4228112407) (lf 3359083) (lf 4228112407) (lf 4228112407)) (lf 102816351084699) (lf 122610245001371) (lf 9372026984762366017742))) (node (node (node (lf 1351813) (lf 17249067249) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 1187975) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687948871) (lf 141302345441489)) (node (node (lf 5570224147) (lf 3178785) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 139648178307096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832738507) (lf 131407143526567)) (node (node (lf 7969822190145161560200) (lf 3342667) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416606375) (lf 136355548954736) (lf 12416606375) (lf 12416606375)) (lf 121510330671253) (lf 132507057873069)) (node (node (lf 53328528793625) (lf 3457393) (lf 53328528793625) (lf 53328528793625)) (lf 103916332482716) (lf 14832853205) (lf 1657386792527724592))) (node (node (node (lf 237585) (lf 3285391) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 15301927012) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15637995717) (lf 7181459491)) (node (node (lf 5704458261) (lf 3424553) (lf 5704458261) (lf 5704458261)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (lf 7449731147) (lf 136904835915945)) (node (node (lf 120409073868947) (lf 3424599) (lf 120409073868947) (lf 120409073868947)) (lf 466969) (lf 122610110881943) (lf 69826572574827)) (node (node (lf 6644080675) (lf 3506553) (lf 6644080675) (lf 6644080675)) (lf 17114325151) (lf 69825498701903) (lf 811091))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 12483436602) (lf 129204227498147) (lf 129204227498147)) (lf 1044953874766020744) (lf 59930162274341)) (node (node (lf 10256777031044682629126) (lf 3473717) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 91882494582086001678942224) (lf 123159664394326) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 53331750412365) (lf 13355938164705535475786)) (node (node (lf 14832345243) (lf 3490145) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 14564384921) (lf 132507192090855)) (node (node (lf 1351717) (lf 139269) (lf 1351717) (lf 1351717)) (lf 6644342851) (lf 122610245099727) (lf 140754200363224)))) (node (node (node (node (lf 1597575) (lf 1720444884026638398) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 15435874309) (lf 56628003266595) (lf 56628003266595)) (lf 15369543875) (lf 1585320401457348640)) (node (node (lf 401425) (lf 3424537) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 17046839422) (lf 7315234853) (lf 7315234853)) (lf 5167996997) (lf 1612349146651181126)) (node (node (lf 119307817394327) (lf 3178821) (lf 119307817394327) (lf 119307817394327)) (node (lf 3825623077) (lf 126459138850916) (lf 3825623077) (lf 3825623077)) (lf 1744981) (lf 62129722712141)) (node (node (lf 10805829783) (lf 3506539) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 120960977551514) (lf 9372026984762097385646))) (node (node (node (lf 188423) (lf 141304358904033) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 11275395112) (lf 26940786663433) (lf 26940786663433)) (lf 14430036163) (lf 9445746397716005126304)) (node (node (lf 10403094675) (lf 3391779) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 14631108648) (lf 4228259887) (lf 4228259887)) (lf 15906513101) (lf 1071984270166999206)) (node (node (lf 1270031589472165906) (lf 3244369) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12416508055) (lf 118761551593620) (lf 15906726093)) (node (node (lf 6509830173) (lf 3359091) (lf 6509830173) (lf 6509830173)) (lf 8523341883) (lf 123709890928845) (lf 141303419363561))) (node (node (node (lf 630813) (lf 3416479) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 15704580202) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15638143175) (lf 15369789635)) (node (node (lf 117108257235091) (lf 3195179) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (lf 14027448523) (lf 132506789388457)) (node (node (lf 2214830107) (lf 3178845) (lf 2214830107) (lf 2214830107)) (lf 8120639513) (lf 122060287959190) (lf 62129856897103)) (node (node (lf 6644129827) (lf 3416479) (lf 6644129827) (lf 6644129827)) (lf 4228325425) (lf 12913153249393488019486) (lf 1859763))) (node (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 14362484822) (lf 129205167055019) (lf 129205167055019)) (lf 58829174300739) (lf 13134568224772871192612)) (node (node (lf 118208171548823) (lf 3391803) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 131955757547606) (lf 132503030833321) (lf 132503030833321)) (lf 12396644407632502292496) (lf 13355929156955920744490)) (node (node (lf 12684861589) (lf 3375461) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 123709622493337) (lf 140203907735783)) (node (node (lf 3020234789) (lf 10200743941) (lf 3020234789) (lf 3020234789)) (lf 97322144410151951708749891) (lf 140202699612319) (lf 1153058409375531192))))) (node (node (node (node (node (lf 286725) (lf 17181802716) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 12483338298) (lf 95119098552483) (lf 95119098552483)) (lf 15235342531) (lf 9371954918371161194654)) (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 1053944578930204834) (lf 15301640209) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 120410282221763) (lf 130307497681093)) (node (node (lf 7895918115861830975622) (lf 3350935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 15436824678) (lf 1466419) (lf 1466419)) (lf 132506252353743) (lf 130307900137643)) (node (node (lf 2214846491) (lf 3539301) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 15101272217) (lf 140203773485287))) (node (node (node (lf 1089541) (lf 140203773386943) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 16107217008) (lf 11745435815) (lf 11745435815)) (lf 15369674949) (lf 141302345490653)) (node (node (lf 1712273) (lf 3195163) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 14630977560) (lf 15906218155) (lf 15906218155)) (lf 7315529805) (lf 13208364209366475784230)) (node (node (lf 101715094446217) (lf 3211591) (lf 101715094446217) (lf 101715094446217)) (node (lf 4093943829) (lf 128658296356966) (lf 4093943829) (lf 4093943829)) (lf 1531274456545771588) (lf 62129722662957)) (node (node (lf 14966579355) (lf 3342701) (lf 14966579355) (lf 14966579355)) (lf 4094124061) (lf 1567305453124812828) (lf 62129856716849))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145800) (lf 14362001415) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 118211393151171) (lf 7181475939)) (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 131952670539816) (lf 4228243495) (lf 4228243495)) (lf 1695823) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3391829) (lf 120407194837147) (lf 120407194837147)) (lf 104465954128038) (lf 52232641372183) (lf 16175177933)) (node (node (lf 725166411895472272) (lf 3539315) (lf 725166411895472272) (lf 725166411895472272)) (lf 11732696719070832476190) (lf 14832804045) (lf 141303419314353))) (node (node (node (lf 1679505) (lf 3383707) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 17046683655) (lf 58827831861283) (lf 58827831861283)) (lf 15637979273) (lf 15772442819)) (node (node (lf 954848893111279748) (lf 3178801) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3288719401) (lf 125358553464916) (lf 3288719401) (lf 3288719401)) (lf 14966972619) (lf 136905372803241)) (node (node (lf 4093878293) (lf 3277151) (lf 4093878293) (lf 4093878293)) (lf 12416524441) (lf 14564384981) (lf 61030076833871)) (node (node (lf 15235063971) (lf 3473791) (lf 15235063971) (lf 15235063971)) (lf 1441185969645944864) (lf 140202833862875) (lf 25233924152)))) (node (node (node (node (lf 548899) (lf 140753327849660) (lf 548899) (lf 548899)) (node (lf 774711505958748292) (lf 14362386518) (lf 774711505958748292) (lf 774711505958748292)) (lf 46734412128323) (lf 1843297)) (node (node (lf 1433759) (lf 3227925) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 15704342545) (lf 3020251173) (lf 3020251173)) (lf 129206509461699) (lf 1062977070778040484)) (node (node (lf 10330320810210796666888) (lf 3473729) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959840803) (lf 17047437438) (lf 3959840803) (lf 3959840803)) (lf 8855446076609906966672) (lf 1071986469458690250)) (node (node (lf 2080595991) (lf 3457383) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 122610379350219) (lf 140203773485231))) (node (node (node (lf 565253) (lf 1153061708313116862) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 17046741118) (lf 127005338427555) (lf 127005338427555)) (lf 47834057990211) (lf 123709890961617)) (node (node (lf 5570207763) (lf 3440925) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 128653061865496) (lf 12684992677) (lf 12684992677)) (lf 100344827939109294114947140) (lf 131407277777063)) (node (node (lf 7969714099905612644488) (lf 3195211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387141673934684180) (lf 131957099724906) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 1531274456545656852) (lf 132507057873125)) (node (node (lf 8191210140627843104918) (lf 3375473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 499741) (lf 15101305051) (lf 13577312605488510795824))) (node (node (node (lf 9740061023700435124228) (lf 3227907) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716705222821) (lf 15033171975) (lf 101716705222821) (lf 101716705222821)) (lf 8486466157489704943750) (lf 6913024067)) (node (node (lf 5704425491) (lf 3326247) (lf 5704425491) (lf 5704425491)) (node (lf 11879702699) (lf 117660227125306) (lf 11879702699) (lf 11879702699)) (lf 7449747535) (lf 16175145191)) (node (node (lf 102815008776339) (lf 3539285) (lf 102815008776339) (lf 102815008776339)) (lf 104465551376534) (lf 1540282755446259734) (lf 8855504637150434525356)) (node (node (lf 2617548835) (lf 3424633) (lf 2617548835) (lf 2617548835)) (lf 140200551866543) (lf 53332690001999) (lf 9445818464107209818288))) (node (node (node (lf 1417373) (lf 3326217) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 11274616849) (lf 102816082665643) (lf 102816082665643)) (lf 972891882010476680) (lf 59930162520133)) (node (node (lf 47830836371475) (lf 3375413) (lf 47830836371475) (lf 47830836371475)) (node (lf 62125695672361) (lf 136353669906516) (lf 62125695672361) (lf 62125695672361)) (lf 16040845519) (lf 1925227)) (node (node (lf 10805813403) (lf 3408225) (lf 10805813403) (lf 10805813403)) (lf 136351858360472) (lf 136904298930391) (lf 69826438291535)) (node (node (lf 12013887651) (lf 1105925) (lf 12013887651) (lf 12013887651)) (lf 4765294659) (lf 123710025162911) (lf 141303956185273)))) (node (node (node (node (lf 1597573) (lf 210015244632126) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 15033475168) (lf 1368103) (lf 1368103)) (lf 11953868503918561476612) (lf 53332555735073)) (node (node (lf 1187857) (lf 3277079) (lf 1187857) (lf 1187857)) (node (lf 4094042157) (lf 16643981329) (lf 4094042157) (lf 4094042157)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 10330428900450345582600) (lf 3391811) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466515) (lf 131956428636256) (lf 1466515) (lf 1466515)) (lf 5839151171) (lf 1071985919098699946)) (node (node (lf 6375596055) (lf 3391851) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 122060556427466) (lf 9372026984762366017710))) (node (node (node (lf 1613957) (lf 17249067233) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 10200743943) (lf 1384489) (lf 1384489)) (lf 12027664488512300269574) (lf 9445746397716005191888)) (node (node (lf 5570256915) (lf 3211553) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 15906480331) (lf 127008828350631)) (node (node (lf 1269787) (lf 3391821) (lf 1269787) (lf 1269787)) (node (lf 12416606359) (lf 139654083887216) (lf 12416606359) (lf 12416606359)) (lf 120960776315076) (lf 15906726117)) (node (node (lf 6509830175) (lf 3482023) (lf 6509830175) (lf 6509830175)) (lf 1564735) (lf 121510733455517) (lf 132507192107241))) (node (node (node (lf 368657) (lf 3293443) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 15435874311) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14564335815) (lf 106993846205060452603936802)) (node (node (lf 5704491029) (lf 3457321) (lf 5704491029) (lf 5704491029)) (node (lf 11745452199) (lf 126456320278586) (lf 11745452199) (lf 11745452199)) (lf 6375989319) (lf 15638257833)) (node (node (lf 837756402579759250) (lf 3473751) (lf 837756402579759250) (lf 837756402579759250)) (lf 991289) (lf 119311441649815) (lf 62129856929871)) (node (node (lf 2886000675) (lf 3539321) (lf 2886000675) (lf 2886000675)) (lf 1144019321196232862) (lf 69825498701855) (lf 811059))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 14227767313) (lf 129205167038635) (lf 129205167038635)) (lf 1044953874766004360) (lf 1603340847750594628)) (node (node (lf 10268893331) (lf 3506485) (lf 10268893331) (lf 10268893331)) (node (lf 97318524526761) (lf 125358687682646) (lf 97318524526761) (lf 97318524526761)) (lf 62127843434573) (lf 13355938164705535475754)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (lf 33539064487979) (lf 136903762043033) (lf 140203907735787)) (node (node (lf 2751766563) (lf 1187845) (lf 2751766563) (lf 2751766563)) (lf 5033746499) (lf 140202699612375) (lf 140754200363192)))) (node (node (node (node (lf 1335443) (lf 1720444884026638398) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 15436128358) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125907840311491) (lf 12986944728738600452128)) (node (node (lf 663569) (lf 3473689) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 92369177608216) (lf 7315365933) (lf 7315365933)) (lf 6241755211) (lf 1612349146651181094)) (node (node (lf 101715094462601) (lf 3195205) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825623061) (lf 128658162139236) (lf 3825623061) (lf 3825623061)) (lf 51132995625029) (lf 62129722712109)) (node (node (lf 12819112095) (lf 3539307) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 122060489179290) (lf 9372022478413690945710))) (node (node (node (lf 319495) (lf 17249018097) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 12482723847) (lf 26940786647049) (lf 26940786647049)) (lf 15503777987) (lf 9445746397715736690848)) (node (node (lf 12013707411) (lf 3522851) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 123156577386536) (lf 7449485359) (lf 7449485359)) (lf 14832738501) (lf 1044962122311188646)) (node (node (lf 1270046982769180699) (lf 3342673) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 12819259559) (lf 120960574849172) (lf 15906726061)) (node (node (lf 6509830169) (lf 3391859) (lf 6509830169) (lf 6509830169)) (lf 8523341871) (lf 15101305045) (lf 132507192074449))) (node (node (node (lf 630829) (lf 3449251) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 16107044871) (lf 1400875) (lf 1400875)) (lf 15637995657) (lf 15369789603)) (node (node (lf 117108525670547) (lf 3244331) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 139650460008506) (lf 16040452263) (lf 16040452263)) (lf 14027448519) (lf 16712016101)) (node (node (lf 1946378261) (lf 3195229) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 118761685827734) (lf 62129856897071)) (node (node (lf 87650737709102135901454371) (lf 3359103) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228259873) (lf 12913288357932668928030) (lf 1851570))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 1785873) (lf 129205167022243) (lf 129205167022243)) (lf 1486230763086635074) (lf 1603340847750348836)) (node (node (lf 14429659287) (lf 3440955) (lf 14429659287) (lf 14429659287)) (node (lf 797232803100295312) (lf 136353804124246) (lf 797232803100295312) (lf 797232803100295312)) (lf 12396716465226540220432) (lf 13355938164155175485482)) (node (node (lf 14832345237) (lf 3391845) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 16711885013) (lf 132507192058063)) (node (node (lf 55528357437477) (lf 10201636888) (lf 55528357437477) (lf 55528357437477)) (lf 13356277955) (lf 140202699579599) (lf 17248919773))))) (node (node (node (node (node (lf 286727) (lf 17181802684) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 14227767301) (lf 125905424130211) (lf 125905424130211)) (lf 15235375299) (lf 9371954918371161129118)) (node (node (lf 1302663) (lf 3522835) (lf 1302663) (lf 1302663)) (node (lf 1053944579064422562) (lf 15302008932) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 1253401) (lf 3375425) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 15705260138) (lf 483379) (lf 483379)) (lf 15101206733) (lf 131407411962059)) (node (node (lf 2214846487) (lf 3359079) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 136904298930329) (lf 131407411994831))) (node (node (node (lf 73733) (lf 140754603065566) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 16643981317) (lf 127005338443943) (lf 127005338443943)) (lf 125908377247941) (lf 141302345490649)) (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 123155503644696) (lf 11879686309) (lf 11879686309)) (lf 6241755205) (lf 128108608643271)) (node (node (lf 119307280490633) (lf 3227975) (lf 119307280490633) (lf 119307280490633)) (node (lf 1387141674337452068) (lf 131956831289446) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 1531274456545771540) (lf 13429734148749316948012)) (node (node (lf 12819095703) (lf 3285391) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 1567303803253391388) (lf 62129722499121))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218129416) (lf 14362402902) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127007486173379) (lf 6778806339)) (node (node (lf 1677893651) (lf 3211559) (lf 1677893651) (lf 1677893651)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (lf 5436465227) (lf 15638257893)) (node (node (lf 102814874558611) (lf 3424597) (lf 102814874558611) (lf 102814874558611)) (lf 104465954128022) (lf 1540282755446358086) (lf 16175177901)) (node (node (lf 1008894837821505680) (lf 3252619) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12819325103) (lf 14832803997) (lf 9445818464107210014928))) (node (node (node (lf 1286277) (lf 3178761) (lf 1286277) (lf 1286277)) (node (lf 10994520702001000833058) (lf 17046757502) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15638143185) (lf 15772442787)) (node (node (lf 1237015) (lf 3244337) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 126458065109076) (lf 62125695688745) (lf 62125695688745)) (lf 16040714443) (lf 16175145129)) (node (node (lf 6241361941) (lf 3318163) (lf 6241361941) (lf 6241361941)) (lf 16711622825) (lf 136903762043093) (lf 61030076833839)) (node (node (lf 11476983971) (lf 3506559) (lf 11476983971) (lf 11476983971)) (lf 1441185969377509408) (lf 123710025195679) (lf 25233924152)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026913085091496068) (lf 1785861) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 55530505150531) (lf 53332690051153)) (node (node (lf 1695903) (lf 3162391) (lf 1695903) (lf 1695903)) (node (lf 4094009387) (lf 15704662122) (lf 4094009387) (lf 4094009387)) (lf 129207314800843) (lf 1044961022799544484)) (node (node (lf 10330428900450345598996) (lf 3506497) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840787) (lf 125359358771296) (lf 3959840787) (lf 3959840787)) (lf 5839167571) (lf 1071986469458690218)) (node (node (lf 4228112411) (lf 3506535) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 122610379350171) (lf 140203773452495))) (node (node (node (lf 1122437) (lf 140203706269886) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 1187847) (lf 15503515811) (lf 15503515811)) (lf 56630151012419) (lf 141302345474265)) (node (node (lf 1812127763) (lf 3490077) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 131951596797976) (lf 15906218149) (lf 15906218149)) (lf 14027432139) (lf 128108608413863)) (node (node (lf 7969822186296669536392) (lf 3244363) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674337337364) (lf 136355146301546) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 121510599237829) (lf 16175177963)) (node (node (lf 1318945) (lf 3408241) (lf 1318945) (lf 1318945)) (lf 12685107373) (lf 123709890977949) (lf 13577312605488510795824))) (node (node (node (lf 11342651529) (lf 3252619) (lf 11342651529) (lf 11342651529)) (node (lf 128105521225897) (lf 15033491552) (lf 128105521225897) (lf 128105521225897)) (lf 14027382981) (lf 6913024035)) (node (node (lf 1946361877) (lf 3375401) (lf 1946361877) (lf 1946361877)) (node (lf 11879702695) (lf 14631256122) (lf 11879702695) (lf 11879702695)) (lf 5302214727) (lf 132506789404841)) (node (node (lf 120407194820755) (lf 3359063) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 12617996332616565440534) (lf 1957999)) (node (node (lf 2885984291) (lf 3449251) (lf 2885984291) (lf 2885984291)) (lf 140200551866527) (lf 69825498701911) (lf 9445818464106941382832))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 11275477032) (lf 129204361732267) (lf 129204361732267)) (lf 1044949476048404616) (lf 59930162520101)) (node (node (lf 10256524826167014998022) (lf 3391797) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7583703085) (lf 139652204838996) (lf 7583703085) (lf 7583703085)) (lf 8781650092566125297862) (lf 61030211084363)) (node (node (lf 10537361557) (lf 3440993) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 123709622509721) (lf 69826438291503)) (node (node (lf 15235113123) (lf 1089543) (lf 15235113123) (lf 15235113123)) (lf 5033730115) (lf 140202833862863) (lf 141303956054201)))) (node (node (node (node (lf 1204359) (lf 210015244501054) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 15301640197) (lf 56627600613411) (lf 56627600613411)) (lf 11953940561512599404548) (lf 1585320401457348688)) (node (node (lf 139273) (lf 3375385) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 16644186232) (lf 7315267629) (lf 7315267629)) (lf 1679437) (lf 61029808365639)) (node (node (lf 84122774184073) (lf 3424579) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824099) (lf 136354475212896) (lf 12550824099) (lf 12550824099)) (lf 5839151123) (lf 1941613)) (node (node (lf 6375858207) (lf 3441003) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 122060556427418) (lf 8855513644349823500462))) (node (node (node (lf 1105927) (lf 141304358969585) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 10201653272) (lf 26940786663461) (lf 26940786663461)) (lf 12027736546106338197510) (lf 8302034753247350751392)) (node (node (lf 82814444134824463330082835) (lf 3277089) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719403) (lf 116559507521576) (lf 3288719403) (lf 3288719403)) (lf 14027432133) (lf 131407143297191)) (node (node (lf 32437673631771) (lf 3178833) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819308711) (lf 139654620758136) (lf 12819308711) (lf 12819308711)) (lf 990910679573102740) (lf 130307900350669)) (node (node (lf 2214830105) (lf 3506545) (lf 2214830105) (lf 2214830105)) (lf 4228341807) (lf 14832853197) (lf 132507192107217))) (node (node (node (lf 630801) (lf 3326211) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 15436144742) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15638077639) (lf 15504023779)) (node (node (lf 83418980732527781374738436) (lf 3522857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 128655343566906) (lf 12819226795) (lf 12819226795)) (lf 7449731143) (lf 136905372803301)) (node (node (lf 981871590655615122) (lf 3490135) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 122609976533143) (lf 62129856929839)) (node (node (lf 3422871587) (lf 3187075) (lf 3422871587) (lf 3422871587)) (lf 4228358193) (lf 69825364418639) (lf 679987))) (node (node (node (lf 385041) (lf 3293453) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 14228267092) (lf 102816082649251) (lf 102816082649251)) (lf 1663051) (lf 1603340847750594596)) (node (node (lf 118207768879251) (lf 3522869) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 126458199326806) (lf 132503030849709) (lf 132503030849709)) (lf 62128917192783) (lf 109411845445267746617638954)) (node (node (lf 12684894365) (lf 3539297) (lf 12684894365) (lf 12684894365)) (lf 34638576115755) (lf 15101272277) (lf 132507192090831)) (node (node (lf 55528088969251) (lf 1089553) (lf 55528088969251) (lf 55528088969251)) (lf 5570617411) (lf 122610245099679) (lf 140754200232120)))) (node (node (node (node (lf 1597587) (lf 141304358887647) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 15704342533) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125908377182403) (lf 1585320401457250336)) (node (node (lf 1187977) (lf 3490073) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 102264782405656) (lf 11879686315) (lf 11879686315)) (lf 7315497035) (lf 13208364209366475784230)) (node (node (lf 119309428007063) (lf 3227973) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094058533) (lf 131956697071716) (lf 4094058533) (lf 4094058533)) (lf 51132995624981) (lf 59930565189709)) (node (node (lf 14966595743) (lf 3178861) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 1810525) (lf 1974385))) (node (node (node (lf 581639) (lf 17249018081) (lf 581639) (lf 581639)) (node (lf 89462576903014139050622984) (lf 12483354682) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14430101703) (lf 9445746396616225063072)) (node (node (lf 10403111059) (lf 3178789) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 125355600674856) (lf 3154468903) (lf 3154468903)) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 1270046982769172498) (lf 3195219) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 12819259543) (lf 990910679573102740) (lf 16175177957)) (node (node (lf 87046200935750735069642768) (lf 3424627) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8523341855) (lf 123709890928797) (lf 141303419347177))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 25841543503907) (lf 16107233392) (lf 25841543503907) (lf 25841543503907)) (lf 14564335813) (lf 15772475619)) (node (node (lf 117108525703317) (lf 3260715) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 117661971955796) (lf 16040583343) (lf 16040583343)) (lf 14966989007) (lf 136904835899561)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 999917878962077846) (lf 69826572574799)) (node (node (lf 11208532131) (lf 3383707) (lf 11208532131) (lf 11208532131)) (lf 4094042145) (lf 12913288357382309134366) (lf 2039929))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 1786001) (lf 837765199746654370) (lf 837765199746654370)) (lf 1486246156383649867) (lf 130307766132963)) (node (node (lf 10671546515) (lf 3473723) (lf 10671546515) (lf 10671546515)) (node (lf 1080961229026328720) (lf 139652339056726) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14027448525) (lf 131407546245347)) (node (node (lf 14832607389) (lf 3424613) (lf 14832607389) (lf 14832607389)) (lf 11584834534455803985946) (lf 14564368537) (lf 132507192058031)) (node (node (lf 6778331173) (lf 11274616837) (lf 6778331173) (lf 6778331173)) (lf 13624713411) (lf 140202699579551) (lf 17248919741))))) (node (node (node (node (node (lf 286739) (lf 17181671612) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 14228168788) (lf 125905692565667) (lf 125905692565667)) (lf 1017924579749298371) (lf 9371954918370892693662)) (node (node (lf 1433735) (lf 3178773) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3408193) (lf 18143619768341) (lf 18143619768341)) (node (lf 417827) (lf 16107913328) (lf 417827) (lf 417827)) (lf 16174948557) (lf 131407411962027)) (node (node (lf 4228128799) (lf 3408231) (lf 4228128799) (lf 4228128799)) (lf 103916399648939) (lf 16711884953) (lf 131407411994799))) (node (node (node (lf 172037) (lf 140754603065534) (lf 172037) (lf 172037)) (node (lf 15503532199) (lf 16644087928) (lf 15503532199) (lf 15503532199)) (lf 8412670172895966150788) (lf 123710025179297)) (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 125354526933016) (lf 12685025453) (lf 12685025453)) (lf 7315497029) (lf 128108608643239)) (node (node (lf 119309428007061) (lf 3342663) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141674337452052) (lf 136354877866086) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 1531270608053633044) (lf 13429720636300764741676)) (node (node (lf 14966579351) (lf 3309935) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 123709890978005) (lf 1657386792662171728))) (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 1785863) (lf 128104447402149) (lf 128104447402149)) (lf 127008023044291) (lf 6778806307)) (node (node (lf 46730922074131) (lf 3227943) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 139649252048936) (lf 7449600047) (lf 7449600047)) (lf 5436465223) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 3473749) (lf 120407060603027) (lf 120407060603027)) (lf 101167016493206) (lf 1540282755446358038) (lf 15906676941)) (node (node (lf 1008894837821472912) (lf 3375481) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 12819325087) (lf 8265136760400524181660) (lf 9445818464107210014896))) (node (node (node (lf 1417349) (lf 3211529) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 10200743953) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15638143113) (lf 8634112179769926238370)) (node (node (lf 47830433718291) (lf 3260721) (lf 47830433718291) (lf 47830433718291)) (node (lf 7583703087) (lf 128657088397396) (lf 7583703087) (lf 7583703087)) (lf 14966972615) (lf 16712016041)) (node (node (lf 6241624093) (lf 3342687) (lf 6241624093) (lf 6241624093)) (lf 16711622809) (lf 119311441764505) (lf 69826438324303)) (node (node (lf 12013854883) (lf 3539327) (lf 12013854883) (lf 12013854883)) (lf 1441184869865881632) (lf 123710025162959) (lf 25233924152)))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 1785989) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55531042021443) (lf 53332690051105)) (node (node (lf 1695919) (lf 3211543) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 16107044881) (lf 7315234859) (lf 7315234859)) (lf 129207314768067) (lf 1062975421309026468)) (node (node (lf 10330428896601853558792) (lf 3522881) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1532083) (lf 126458870415456) (lf 1532083) (lf 1532083)) (lf 5704933443) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 3539303) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 121510733373595) (lf 140203773452463))) (node (node (node (lf 1220741) (lf 17249067257) (lf 1220741) (lf 1220741)) (node (lf 15503581351) (lf 1105937) (lf 15503581351) (lf 15503581351)) (lf 56630687883331) (lf 141302345474209)) (node (node (lf 3422740499) (lf 3522845) (lf 3422740499) (lf 3422740499)) (node (lf 15906349229) (lf 136349643374616) (lf 15906349229) (lf 15906349229)) (lf 13758980293) (lf 131407143526599)) (node (node (lf 7969822190145161576584) (lf 3293515) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819308723) (lf 139653681234026) (lf 12819308723) (lf 12819308723)) (lf 121510599237781) (lf 132507057873101)) (node (node (lf 2214846489) (lf 3441009) (lf 2214846489) (lf 2214846489)) (lf 12685107357) (lf 121510733455565) (lf 1657386792661942320))) (node (node (node (lf 6198790635083801870468) (lf 3260675) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 15301640199) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564253893) (lf 7181459523)) (node (node (lf 46731190542357) (lf 3408169) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (lf 6375989323) (lf 16712016103)) (node (node (lf 120409073901723) (lf 3408215) (lf 120409073901723) (lf 120409073901723)) (lf 466985) (lf 122610110881991) (lf 62129856929895)) (node (node (lf 3422855203) (lf 3473785) (lf 3422855203) (lf 3422855203)) (lf 17114325167) (lf 53332690001951) (lf 9445818463007429755056))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 12482723857) (lf 102815948431523) (lf 102815948431523)) (lf 1044953874094915720) (lf 55531981545509)) (node (node (lf 10256777031044749778950) (lf 3424565) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 7583703081) (lf 14631485526) (lf 7583703081) (lf 7583703081)) (lf 1712209) (lf 61030211084331)) (node (node (lf 12684861595) (lf 3473761) (lf 12684861595) (lf 12684861595)) (lf 34638710399027) (lf 16711885015) (lf 110620845065368920025317422)) (node (node (lf 8338730055520019054755) (lf 1106053) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5570601027) (lf 140202833862815) (lf 136904835801273)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 15301910628) (lf 56628003282983) (lf 56628003282983)) (lf 14295802051) (lf 12986944728738600452128)) (node (node (lf 270353) (lf 3408153) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 17046683665) (lf 4094009381) (lf 4094009381)) (lf 5436448843) (lf 61029808136231)) (node (node (lf 101715094462613) (lf 3490115) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824083) (lf 139653010145376) (lf 12550824083) (lf 12550824083)) (lf 12470386349580669698066) (lf 62129722712165)) (node (node (lf 10805829787) (lf 3457387) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 999920078253801626) (lf 9372026984762365821102))) (node (node (node (lf 73735) (lf 141304358969569) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 11274616839) (lf 22542605918217) (lf 22542605918217)) (lf 13893165251) (lf 9445746397716005191840)) (node (node (lf 10134659219) (lf 3359011) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 117659019165736) (lf 3288719399) (lf 3288719399)) (lf 14832771277) (lf 1071984270166999238)) (node (node (lf 32437539397651) (lf 3211601) (lf 32437539397651) (lf 32437539397651)) (lf 12819308695) (lf 120960776315028) (lf 130307900350637)) (node (node (lf 53328528777241) (lf 3539313) (lf 53328528777241) (lf 53328528777241)) (lf 4228341791) (lf 14832853149) (lf 132507192107185))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 15704342535) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14027382921) (lf 15772459235)) (node (node (lf 86321931657363) (lf 3162411) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 131953878499386) (lf 16040452267) (lf 16040452267)) (lf 7449862223) (lf 16175145189)) (node (node (lf 1286173) (lf 3539287) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 122060287959238) (lf 69826572574823)) (node (node (lf 3422904355) (lf 3219847) (lf 3422904355) (lf 3422904355)) (lf 4228358177) (lf 69825364418591) (lf 203416228479026))) (node (node (node (lf 647185) (lf 3326221) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 14362001425) (lf 129204361715875) (lf 129204361715875)) (lf 43435877294147) (lf 1603336999258325028)) (node (node (lf 10671562903) (lf 3359035) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849705) (lf 128657222615126) (lf 132503030849705) (lf 132503030849705)) (lf 62128917192781) (lf 13355938164705535279146)) (node (node (lf 14832378013) (lf 3309923) (lf 14832378013) (lf 14832378013)) (lf 94902964506261946789871642) (lf 136904298930389) (lf 132507192090799)) (node (node (lf 6778298403) (lf 1187973) (lf 6778298403) (lf 6778298403)) (lf 6644359235) (lf 140202699612367) (lf 136904768684216)))) (node (node (node (node (lf 1597603) (lf 141304358887615) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 15704563818) (lf 11342766243) (lf 11342766243)) (lf 14295867589) (lf 1585320401323032608)) (node (node (lf 1319057) (lf 3522841) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 116558433779736) (lf 11611234469) (lf 11611234469)) (lf 5436448837) (lf 1612345298024710182)) (node (node (lf 88520954912905) (lf 3342661) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094058517) (lf 136354743648356) (lf 4094058517) (lf 4094058517)) (lf 46734814781461) (lf 59930565189677)) (node (node (lf 10671579287) (lf 3195245) (lf 10671579287) (lf 10671579287)) (lf 499771) (lf 53332555767885) (lf 62129856946257))) (node (node (node (lf 1122439) (lf 17248952545) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145828) (lf 14227767303) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 15503843527) (lf 1859683)) (node (node (lf 12013756563) (lf 3195173) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 126455112319016) (lf 4228243499) (lf 4228243499)) (lf 15906611405) (lf 1071983720075411622)) (node (node (lf 87421711769747) (lf 3342675) (lf 87421711769747) (lf 87421711769747)) (lf 12013854871) (lf 1761367) (lf 132507057823949)) (node (node (lf 123705863954585) (lf 3473779) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705583) (lf 15101305037) (lf 141303419347153))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 16643981319) (lf 58827831877675) (lf 58827831877675)) (lf 15638077637) (lf 15504007363)) (node (node (lf 702645114753925252) (lf 3309867) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8781505959783715651750) (lf 14631469140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040730831) (lf 15638241449)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (lf 8120639513) (lf 122060220711062) (lf 69826572574767)) (node (node (lf 11476967587) (lf 3408255) (lf 11476967587) (lf 11476967587)) (lf 1441185969646010416) (lf 123710025195735) (lf 3080313))) (node (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 15033171985) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 120410416455883) (lf 128108474425541)) (node (node (lf 14429642899) (lf 3522875) (lf 14429642899) (lf 14429642899)) (node (lf 1080961229026295952) (lf 15034171488) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 15101206735) (lf 131407546245323)) (node (node (lf 8117414157133615939732) (lf 3457381) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 136903762026649) (lf 140203907735759)) (node (node (lf 6778363941) (lf 11275378728) (lf 6778363941) (lf 6778363941)) (lf 15235326147) (lf 9371954918371161194702) (lf 17248788669))))))
set_option maxRecDepth 524288 in
private def p2115874 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x271c4e489d110c6216442f89db11da25ec44e811303762844194832d17f20c0c3e9839d07ae28044098bb9107e28843ab87510fb6286432e8a1c991b195c3ed4c7f8b622022441c4c918fd215e03e88571105318e43f885112c61762000c3510001000e65c88108003039400080e900063284014802718c606ec5088577140a31444a3894910ba217c4bf88f3065a0ca41ce839f06061f4c5008bb993e600ac01480231772201440381710e2a12fc03886790e922852631c02b004e0094089889710b2250c649839d100e16742958cb51409000e0018c55907a2842001c1bb0005234e3ec870c80070094013811311362174469889910b625b444a886313b600a4649839f140220ec417830f144228a42e688150c3a20441d983bb07aa13d43ab834500063152629c1bb022530e650c8cb1142900061a8800098330d343fa49f1991a14aa4f4c94313b225aa000ca09000215ac2b28a11140a00ac0148027004a06ec089889710b223b44a18329047b1f5429340019942039460c80010fda0ecc4178a290772314c500400198c630640c883b3141203944f8800113d20ee41dd8a0101e20c3c1a2889106960d94426821313fa21f411e807d10c630e44ed8cbb1432156c35987da983328242b78c1918c720bc5144c19941203946318c191421318e01380250376044c6318894997f327c6584cbd82a20e6a46ac86111a932ee3b5881091a327344684cb9982225e211ec029004e009446688eb047a0f541964cb7990a0cb2632cc6511a132d62d88a0c9967174440c4cb1805600a46024caf88461a2263ac74318e932b63ab8cab8c821a62654c6410d3d329e32087570d35329611386b897330c3c5cc4ca38b9a2052650c02b005200943fa87f106ca1b8436786db13fa288450c8a1505de19041228677193f31dc4674c9d8bf6326e3c688249933110435b4c97902232566088968992700a4013802502260cb4648cc7d112d30c64138c311051323e16c8090991b251430f8c8b90b625b25c3cb8713b5322636487f0990f10a434c4c8598fa241a641c89d10be27443f14c818ba2187463fc4cb1021311e01480250dce311a63ec9d911d931ee5fe881098f3177c2ac4c7793b225ea63ac74500e131ce4b9889c98e317a44144c6f8dc21fc2351c7610d4531b620f853298d727744824c6990b6272a450c9d51141319e4e58c65939a2422631c86313b630e440a4c61902a135c40948a393ae228a62ccc5911d5317e3f18c13102931762a284d51021316e3ae881098b3218c62bc9db102931561b2823d13f9314e187834498a300ac0138c4e977327cc0118bb8989f14342934c4d90ba234a625c5f1091a166a624c74900e1311e12089fc988b17244084c438ef2209a620c4470abd30fe60888ea987b15943fb4c3b8ade1fc261cc5c90ab130de2f485589807300c4694c358b4e165247ac86111e930ce1d78808986317f43c08090985b30b44a14c2f90c6276c4094c2d90b230ae4e487e29853217c4a44c278a4e30964bf89b3128d308e1948c219292307e4b988f2983b27644a14c1b971a23c260cc5590bbe283260bc7570fce30564098c13938e30464ee89da981f1a64606cbd1138d302e5d087e49813272c4e689ae980f17cc2af4c058c8219da601c9b3139d2ee64038399100a170425f8bb897fb2ff44ed4c0186260c44010400393e2000c4f4807d043a21f45ffc9c5118d23de43188f697fb218c5fdc9c70fc92fe61828bf78052009c1944bf588822f725f9c42308e52fc603e8be710f52fbe36187f097db1ccc4024beb8af61fc25f4c4310a8a135c34c4be79092228c09c4be58a8a206c5f1c951139a27825f0c4410d752f7e43e8925938a24925eec5630ab52f6e3bc87cc97b31f945cfcb9f11d92f5e220856f0ab52f5645388dd934a23725e9c8eb17a327744c24bcf8c8219d25d8c4b117612f362b2855897970ad41324bc987da126423d84151252275448c4bc78d1a1a2c25e874100e12f062748bc0978b1e3c27480909787190c38b86f2932327744c84bc185ba02425dfc83510492ef633080209777190c37d4bb9854601c25dbc3c910592eb632c8bac976b1d3c5874bb3930a27744664bb18966200a5d7c3890b292eb632d8020975709ac1cb4ba98a4610a42048406974f19843ed4ba58cb61f6a5d1c77f106220925d0c97b173f27644e44b9d8fc22c525cdc9b313152d265a4800c97330f241ca4b97864a07c43474b95879a17f44164b93870e1f6a5c8c1510b292e3e2078672971b21744bf4b8b8a8e14945c3894c971319743ed4b8790c625025b5c00d03fe2daa5c2c5b500e12e0e1d78b5297030c5418b802096ff1c3438982af096601c25bec82f105122ce4eb88b296f721ec5bcc05d109221ba5bbc74f0d352dd6421800c96e7198c247871096e3198c332802096df034c5b6c00d16d701744218b6993aa21b25b3c82f10492d5e5ab887896cb0c3c1c94b63905e209a5b0c54516bf25345aec86316b7271c3ef4b5992522d5e4ea893496ab0f241c94b538e761ce40384b51891a2d3e2fb8592969b1f6459d4b4b8882155a21bc4370912101a5a4c07d108e275c43d4b4790f601f25a2c0c301812d0e4dc89dd138d2d061ff83fd0e152cfe1b1812e967b03ec2ad4b3b844e1aea59cc153001e01c259bc02f017205b40a9807f00e1) (ReplayFast.packedGroup 6 0x371e3a888109b8b15ec53a8a990b022a042e68d1f0146028441d87cd1b871d344084d1f8a1a028c04e89db13c2218c42d894112a2347a6e0c42908d936fe2ce86149b7b16c42c940038c861c5c3a880030ce936e61d988149b6f0d941a34d9190763462297cd9114d2161c6c88a691b7236445348db7152a2a344248d9114d214bc0618a750a1a190c51689f301261f7c4e389c910c621644a689db128625ec6da85270cea35d42ce85a1081e1c5438f871700ba2a444368d99108a2a6449085cd102215143b38761086914be0618643014602842bf85670af214bc54a8a7915021f7c4e389c910c621644ed88ed12f619d438a87171522366454c85cd10221d343b087c915121b34536835d065a36ee1ce88089b73160c5404db78ae229e26dac50d0a4936ce0d8861c9b63017423d892910d936be050809d069a343a6d6c6431b5733bc33a4da98fce2e8433a4da78a1a2d0e3eb8b430fc9369611686be9b4708b435d4da18b56201a6cfc6430ce93676249859a9b3720c44024d999062200a6cbcbd90659365600d801d0cce1f6a6c8c1051b21364e4f3890f87c22186430890e9b23020c031805f13ee29f407180df0a5e007405c84930b31363e3b086989b1b0e74061834d065936263a88d718b9a2042424ca8d0c8607c44248859130e339c54a8d8d1b1235c26c6cce7152a07f41b28a6c9b1708d43d44d8981420274127825904261b8c3688a9116ee2a22673cce71091361e3b0869a9b0b08d41ef4d838a262dd2428c05d10e621444ae85a49b0317242c94d7f8a2a0c343eb4d7d907e200a6bdc83f101535e638a88089aef143c2888b6c9aeb190c38e84110ce535ce11d8112909321246b8c1fd14d935be3648d6d90761fca6b5c9dd1129346605180a10e2a1c5c68c4d69945a27cc04980c7019e2db26b3c82f100535963218d638e2e19ca424c849151207c4050809d044e1b4c1294d61836a03340864d5f87660d2a6aec00d118a356e4eb88469ab3028c04e86d3088211b26abc1bb07cd2dee5bd807c96d301745b488c29aab089c12948c7852e0a441f34849951a190c4638a910e2e1d3c4bd81f10ce6351454a87df138e272c431885b130a26bc34d87a903960a444244d51818e043a6a2c0a1013a1b9c6a348498466250c4768a2d13e6028404e80930fbe271c4e5886310b626144d7869b0d321e9c3d4821307d6127c127834d1a8a2124423886f1236003402e841306120324288832702ce14926a2c2b7145a231410d48c783e22a343218d451aa21fb454a87df138e218c4c2883115321d84050809d0d36084c3728252909b01f443e884d118e086a6a9c6fb0de6127423d4d518c86028404e824f04b2084c3f48a950fbe271c43189850d361d844188a989a8b028c0508d450e2a1b943e74d4b8426352a6a7ca750b6229f26a6c0cd064d313e0688c4e9a8b25ec54686431a8a19ca6a5c69b16bb2d744c24d49837618726a2ca8d0c8607c42048d449a8f0d9412c4d458146028404e86e50f9a094c23682590e9a084c214834d0d3a261443189c70fca0d9454a4d4384261a6a6a0c5ab14f934fe1a98d3d860a0e7c1924d3b8c86028c04e8bcf0cee1c5c2048a910dca11b269bc39f1a6d2f6e05180a110622f6a69cc5f314f934de32187e5138e27244318859137223b44bd87d7064e0c94288850f0a3e034c0fb81ff001a19cc421871d108a34d6436805c9a670d343f24d238b92348a698c25314d934be2b7858714f229a4696c50d1a5703442924d298da60d845364d2799de19ca692c3590fc5348e2c98a7c9a430c245ba4c27984e19ca68fc5450a4e10a4204846c96eb21145ba4d1d8bbe29f268dc7df01a2345e68b89d09a331f3c5484d179852149268ac0d1064d269e03e876f110225944d348178772205a494c9d51251344e1fe84af084d344640388050b8a31d2687c22704ad343611586b89a172ec42484cdd88923372684c4bf1a0f17040384d058976109a681c77d0f99340602080450abe291267fc6550d1933f62cd85930abe02f42db815299f71564229855e970b16dc5c24cf98efe14043e64cf7887e1ada67ac5670ab533ce36586b899e30d4c3f14cef97421f7a676c2f70f9933a65028ce918a133ae2938ce99286339e42c8ce593921f7a671c81519c3278466fcc690fbd305660a87de99bb1dec35b4cdb8fc6314466ccc1d1391335e155807099ab217c4c04cd386ce1fd2668c65d0d6d333e1098346999b218c665c94d0a89256e4ad8a2519960d3c37389fc99970d3400089f91993161c3fb4cc78ae61fda617c757185d256e512895b000227e4661c367197f161c3fa4bbf8ee62efa62ac7150f59256e5128cc318aa00044fc8587197e00a401387f7105e28a44ad8303061e0ca450088eb0772331643189db1945256e07283470426256a661ca25000227e40728a090ae632fc3fb8029004e1b6c367895b142a28641098cb112fe0d1c42e830311e20ca2660cc1b065932fe000836713f132d65f18544994327344a84c9393ba2532623cbd112f1256e36d86cf12b6311a5dcc81310ba278a4adca19197e2852000c001144a0d7c5dc48b39166256a5dcc001144a324c5148029004e00943f189c913a2216442f88ed12f6227408981bb14220ca41968bf906061f4c1ce8a0110662ee2649c001144a00a401380250fc6)) (q (ReplayFast.packedGroup 6 0x1cf405180a110761b543e74c1f9292307c1934e398772204a71bc7171b3d38d634087da99cf2a3438b8ce71b3d21f643e807c981f303c3ef4e338d821a22718cc950c3136be1b08daf14d925c64b989709c5b00740a88d9c975b2eb45424ddd861e1f6a5b2c7ff000638b45b2877310592d965b2808100c2377413f4e2f8e2e19d2716c7ff0006020403f806100be20b41878393072a38bc0aa801b1c5a1f6a717c1511c5e1f6a1c8c48f16e60e442cd4e2f8106020451889f70c462dc43ca4e2d8e0e09fa302c3c9104d000e3028003010601fc2d885bb0c0138ae40887a71a73276c4ee89aa8c0b34e43024d1d9a3a1f82714c7571c31389e04f809d01f638961b3812e8c0b000c041807f0b6216ec3024e2386221f6a70fc74f0c921a6270dc715100938461d987a90e9a209a68ec09f013a0d341af8a6901f6159c0974c5781f633d2431c1fd179d1886204846a8007018c02f8621000617a42f985c6800718842e4806300be2a6468e85c70b1616340018a911c22315c05080a30e5a1f2c3a68e1b1c3e218c4ed881907660ee45388e21861e1f6c383839a9c3f271c3ef86e1152938760fe867698af386c396808100c21ffc3dc883b0e1e1c2c54a81ed0fb21f7c13e89c7072a218c1d98c569c371cb405180a11c2e1d343e7883b152a386667088109c232a3454c8e1110221d343b08a890d96385e05180a10f9a1fec3e44e158146028441d8e138d921f32708c9db10c6271c3ef8a951c1f20ec705c6e11875370e70487ca80072a643108d1d00c6017c2e3858b0b92000c54a87df138e218c4ed8dc7151a2a642e4808100c2382c32e87db061e0c4413e8dc30e25382e54c85c91512362e3ab881080072a643ce85c901460274041808100c627dc2b78e0515121e643ab8003151a382c54286411b16109c23584290d3226264c4885b90b638364f088109b170204030801f0cc61c4c3ed830f04f9000e3ab86491022276c4f0886310b626ac4c48e0d0db61b9c34d8a8514da1c5c6c580029c1b028c04e8c8708e1382e04080610e66195c38887db061e0c4413e4e098e2a19ca5efcbdf00f9381e42e87de9c0b028c04e8e0388821b3c2b784709c0315bc3fb4dff81a20ca268ecd1d0c4137f64f08de7939a262268bc72d0f352ea668b87e490b3027c04e834d06b229a4422c0fb025d1886041807f0c42181c2d586088c4301fc04186210c02162c53a8a791bce21146fe8311152a1f642e4859d146227dc189802119e214344e389c910c621644a68943175215126fec59d10be0c4441787f30fb228c44fb845908c2101c189802090bf0d9c42f4dfb80c227dc0f0820a90bf29d4534834d060634bc068894910be23cc6efc327061e377a422c07f01061884300858d1bce17242ce88449bf3049c08e80c09bef006c00e86669baf253c4ec89ba908b1f6c4228a951bae2a026f9c94310b225ac30c4dd794ea29e42c38de314d134ee4b58bbd90b2250c6964b8b814602740418a3100c627dc225842708d9211653a8a7915021f7c3ee850d014602740408a3100c2017c4fb89c71392272c431885910b625344a1897b12da151c2a28db50a46185430c80e5014e10a4061840907d6127c0dc80c108da2dc454686231512211413f80210cb22a146738bcf1a761c543748d9b07620f241cd4845951a28b44f980930392196c0068a851086339c4228bcf10da1c7c02e4623946227dc32f8bbc8c4329d453c859d013e02743108b8b0c462a546f987e3139221644a18db5018604ac6eb4df58caa1f6a6f9c09f013a0d341af8def825e29a26f3ca7514f2188c54a8b8b0b921674540809f013a322c534812f02560d340618de58fc633646da4c8b86be06ec3f1861910bb322c4e54623810601fc42e8623105e181a42ec7f514f229d42e4859d1bce188c6f2850d01a236d44a0894710c621744a6897f06ca29b43f88def0a8937c60fe832c9bdf37b43678a889bdb10a4051809d0db611ac54284091bd707f46024de985de090a6f3ca790b9216745408a751bc637961b38a689bc703446da894310b225ac699c1bb0c312e2e0728a7514f214342e4859d013e02745c58a950a8e378c4a680c301a2218c53489c71a652e2e53a859d0b92039453c850d1bca29a40688b8a9bcb027c04e805f13ee03cc1b380e1026134ce69981309bc714345c54de19926271a6efc39f14e1376e0408061104e209440288031bb60e0c13e8ddd83d607b43ed4ddb8106018c387870d0b1610142484dd9814602843b9872d0f95374e68c857b0b0e374a6ebc0d114d1364638b8d911521375617787a89ba334646e88a810b0a15dc6e9ca6901a229d26e8ca99151a353c4248643014602842e680031522364433a897910c6276c41d87cd0e9a35c26e7c5e30c71353e4248a8d0c86353c33a87171b9b1b845484d4f8dc2353a6e5c50d0a45353e3f480610cd2018c3a588031a9e16744bf885d128e34ba68cc849151a190c334806300c215ec53a8d190fd21b84548874b0e2e19d44bf885d128e36d468fc59d1005346668f882f1a3e15ec53a850d10922a3432186690146028404e806300c2346433a897912fe218c42e8985128e36d4293859d081211b421488030e962f6c3e68a890e9a1a626e4c0a1013a0d946874dc5992623aa68fc581150215ec53a8a8d1532173468f8dc51522) (ReplayFast.packedGroup 6 0x29c0d981b9025209741b186e884bb1904516809313e61e7437284fb14da24d449b89d513ae210c43c886f001a01f402e821503ee0c1c12e81da92ff0c1419249498a46309433b485f950a29d442f894915312546072854892931904349850d0a7e028c04e807f00be28c404187df19b2273c4e384091366277473e898b129a11ac34f85490896084c072801d0802166c70b8153128b0f241a5485f8a1a17343ef8cd9138e10244ee8e7d19950e465dc8a9107222a2442f894506e229f42d885ab1502000c2ce8a850c8229d4286809f013a01fc02f89f700c6252454c882f10522e044a88e7d0d32261c4c589d91366250c4a985250a92030c0688e4e92a3109c689801d07fe166c3ed838d02a52526320850d014602742e687571cc210a473e847108121b9c2918a6d129233546f6485f928a0dc41c8853f01460274518808310bd25165dc8a9114fa16ac54089db105e000c41483b307222a245c0859d06e216c453a89511d12250c4a2894713b227344d98907135a39544bf8a850c82161c5348d17073a201438a86750f5207c41778d4514d93956484882f0e6620141ce8e550db61fca744c58714d229f41b885b114ea14342ce8d2a9a5f0f241d84d17837639541f087f306b61b9c53649db86e20e445448a7d0b6229d42ce85ab15022ee454c85cd15221d5c40889e1139a2514697495195221434544808101062a343ca874f16ce2a642e6881113c2276c4e689dd128a25444b485470c32161c53481071b692ee61b88e3b10762a1468b8dd91ba62ee268bc83b07221b8468b4bb9951a1b845dc4e87906a1fc2742c2130d3d3a0e17787b09d0325ec4ec8e7f935a375273ec0a3013a10a42354dfb8d1e37ec3ed4b818e9a1d5c4128a9890bf1b6c23984710832112a2a9c30f06950e4653e85b10d9e2e0432e80030b3a1f6c600848f0b36154c1c887fb0fe2217c3f94e498af639226e8c9cd12892e063678b8117722a326b5cddd14e12ee61b88a7d014602742d585b1150229d43f8850d105e20ec54c8a910ea2173440889e1139a25442a2842908e12e061b88a7d1702195454285b1177229d24bec9cd12f92e061b88b811ad638ec5ed8dd1150939de4aa897313ca20426b5c37114fa16c453a8b810a1a16ac5408a8d0102020c5488d6b105e2a643cb85cd0ea21adc4088429196935ae2ce800306e229f42d88a7517022ee454287f3069a0204041858714d20344697894912e623cc6b5868d089e1aec35b8797066a20a26b5c1f10652353e18187da97733464068858714d12e063618d4f15092dc64cb83b9177126164fb8a3101fe2dc21b8ca7906e22a542b78371152a29e40018559130a20bc41483370fe9261653e8a7900060dc454a85570852156407285b114ea16ac54089f714622a6471380ff14d2385c3ed863f16e22a343118b8115121fd43b0834d0d3203444c281bb1ad604325c0ca7900060dc454a8a7d0ab203fc2ab8e170fb616ac54085b114ea389c5348a9901ca1ffc41d8a9103762e041d980d106a239dc08689e11133273444c4e179ce639f46004b8180fe017c4fb8a310106018c3ec8b811c2e0e4c0a94e7d8802166a70bce170fb539ee384859a9cf30bbc1f24e1796e2100c6ce4d378ac62d2a5c0c08100c227dc5188d36913b1f6c385870d091e07ac5c0437194f20dc45488003113a157c2ac8e79088e30043ed86a50d5e385a73cc57106e22a44544842914d2349421c8459139e300470b89b30fb61d344c5863f0d31227653e85ab150216c453a8a7901ca03ec5348d2506be06ec4e88973113a399a734c01d017a36721b8c3710ac639a273bce71102539d6384839a9ce31d5c3a88a890cba2a3269bc1ed16e209fa5b2c00316ca20a22a9c07f00be39ba1b8ca7d0b562a0473480030b3a34dc3ef89c9139e272c4ec89b3139a25ec4c5890912da154c1b88bad0802166c73987da86e316740018a7d1cd229d42d58a811a6e2a243ef89c913b225ec4e789b31316272c4e6890912da154c4c988ed0f3a020403f80830abe03ec5348e71151a1e54324874f0fb60c0c187833d14e233f4416847515320d6406886fb182e0dc41934e7180fe27dc5188e70975b30043ed455393ee28c42a9855f01fe2dc46738bac8aa71f6431f8a890852154c34f8699042615c41a3834b14d20d341d981bb0c3e1e8c1f24d379cd215c469b4c0193ee28c46004e7380fe017c1878e6f8626054a69bca7d14ea000c516809300fe27dc51889f314d211042af80ff0c461f6c181830f067e39bc53886bb151a1b141ac8d37150939c63ed8e6f8abe03fc187831119fa123c0104e6d8f062092735c74d0e19393631f86231c9a2a22734c00314fa16ac54085b114ea1f7c4e88973113a156407d8a6901ca06ec1af8e6781a20432732c74f1519398e4188779104939862a286991cbf2e6c4a94e5d81460274518808308e211cc20b844a9cb7028c050874d0ec21f2c3968a8c9cb339044854d178146028404080831c2e345c3e74e5795121d845464e55869a0f841ef81bb05de29a41b48a6c9ca729b437384709ca332b46fe88149c9f03940958a689c9b1d5c34c4e4b8e9a204a724c6db17e5391e6f087e69c8b0cf43ed4bf3814602745f94e438f5e39064d989b097032e0413e4e3f826229a271ec0810106195c32a879499b31f7c66c85229c77))) (q (q (ReplayFast.packedGroup 6 0x86e01d821a843b00ec10e4433807a10ca21ac03d086910560158414979300ac5e444138056104a27cc09b09f10126012804889f7026c27d404b804a012a700c6db1c013b5614f8ed49e0f02847834e278ae6389a6ecc8311bb137263688dc89a0b00cc682444b808a112a285c0a30a15037e01780de81c300bc07042fb81420bea17fc0a105fd0c0605083008387027c0e141c7813e071a027c03f009d2f2e1448bca978301145e041038082040a071c02f01c50bf605082fc842300c410841c5813e0712118c0430461109e0198426841f00c4107420d80620832105c031041521be257886e9a2700cc6894f098dba1fda421c6410c96193400682011086275445e4f07853a0bf2782c30f1d393c0e0dd835107c13c0624685929dff12343884d399a72204a77ec48d0e153bee3e384df0f9d26ce246865d0f0a1c2a4cbc9b3132d3be62e486349def15a42ab4ef5809a04c2477c9cd11dd3bce104868a932727644c94ef18e6a1c2c25786888e63068c1ca472f8e5e1cc40384eef8e2a1ea2776cb5310093bae139839290f321e403e4ee98b9213bc30e4ee78ba62052631cc6300f921d602e896510e93b963e886729dc7337c4d74ee18e2a1a3a4d8c9b1136625ba76fc64115c5356e6ad800c9dbb16742c948d391a60e4a48ec9c512393b6e3a687570ea22b94573844119a13b661ce80c3064d246e4eb891a9daf1c5c57347f98dce161c3fc4ed583be083a769c04d0251079e0f381e507253b463a684290d6d3b3e69c87a89d9b01342c3812e9d97167430c4ec9809a11ca763c78310593b163a6882c9d87141431a4ec18ec2204275fc4fb16af2d5c03e4ebd84f60e4a75dc4090ced3ae620c86889d6f07c41284eb58be620b2759c2e10426093a758c42909de11aa757c25b07353ab636e87f29d571b9c7004ea98dce1fda4e5c48b080d216e42d89ca9d4f10843444ea587360e4c0b78b7e9d4701f443c88649d431c543d8492193aa248274fc6750cf619142094e9d844e0d0a74dc22d06953a66036806b0e953a5e2d888071d2b16542c982af02de2ec40384c6b834a06a45e6494d98d62532749c7df1bc2152a748c5d71029368e3308da29d1f2aec5898b17159e0bbc1dc83de9d1b0f1c5e04e8b85ae09fa744c5c50b8601c2683c5bf1a0d39562e5861d1c9f131c2a24e1780da01bc1d84ded88b6156a6ebc1a907a533563f08c0d0d3d30c6019868c931733545248d45131620d461883cf1bad26ee4dd87d69baf262c6a28dd69a0308143454cd59a8a262c41a853f0be620a44128bbf1a021e0404881a1034a16542cd855f0b6a33526ebc3d10121323e0218c8e9aff1e041e588269a8b17ec5d14d17805e00cc29c4cd58802124a665ca4901212ee636a869096bf0a9c1d849db8aca14da4c5c8350a7e017c0308371100e0ec441a853f06e236644c587b31875262e41a860490f707f443d886292f729840484943834a157a476c5fd07a220a245cc6410c862c8a44ec16f0b3121e64ea887890f7306c192486f87fa124a42fc57b1611211e34c8c470ce51aa6017817918e909763eb8dd70a89042601780330a75041e542825d00060e4454a8a7d0b562a0454483710b6229d4286853f014602742ce87df19b2211c4e489cb138e1024534858913b227344ee846b08e6250c484894d08521aa436986cb0a4a15242a28a6d1522041c08485cd153220b41d98e78908f2a241b88a7d0b6229d428683910b562a0454a80a3013e02742ce87df19b227244e589c70812104420789d9139a27744bd894311da25b44a685250186211c2e68a9910be11ac095842912a1211e0618a89145a028c04f809d012627cc2a285470c2a186421480e5014e131c0ae846d025210d4369834d124629b44eb886f108e017400681f907520c1c192485f94fa0e4454a8003010201844fb8a311cc62a44673865d0f0620943fd889c84bb0dc453e85b114ea143429f83910b562a0454a8a85000628b4049859d0c82217c2c4810504ba1f7c4e489cf138e27644d989dd1286262c4a685250d322fa434f85490a8a0b1405385cf10db01f4076887f134a224a12ec391152a2d7c1b8842f086210a453e85b1072214fc2d5859d00062a54540885f0b122a143208a750a1a28b405180a1013a024c4f987df19b227244e789cb081210444ec89b3139a11b44bd89431376262c484852504ba2a6443688311bb21b944248a6d0cea0d7438a87cb1b361d341ce869b042e085441483b307920f845388d7f03662d22436c59d06e20e4453e85ab150216c429f8a750a1a000c54a885f0b1210a45428cd908220274051840908da1f7c4e489d91286149412e8a991396273448489cf1366262c4d8897b086219043498a2d0142024c4f98a910dd222e42a385cf10f61a6c10980d306c6093c0f886750e46017443689d510f201f417387af0c22084c3208a2d0142027404989f3049e07c433a87230f4a017443689d510f201f4161835307c921ee3ef89cb139a25b448489cf136626c44e489d912f628b404989f30e9a1d6c03e887b13ae21bc4ed861f0f3e1e8c5e78bb901a601725dcc29707c62e061d9882c93b7024c4f986110372017439182ed0f6122e6061809f013a03941b1812884bb030c54a8a850fbe272c4e6896d1392276445c842f08621a4c04f809d0b9a151c30a861901ca) (ReplayFast.packedGroup 6 0x85c10a8b489f3b3e745854fa3873e0c9a7d0c87912313e7e0f88d3e9f3b3e1479889e118d23e6e3ef8b089f331a3434482ad04153e5e39e87c49f2b2b147bc8b309f270bbc1ef4f9181f60d127c7c3a51f1b07e4192421d848a090c0e5821c9f17248448c4f859f0a1a527c3c2ef13a93e162b28f778db61fc2685c7331a163a244014f4185de1eba685c7490cae201415582a10d1e1c34388841d09ca342a34acf411eee1a527a3c50d13c227946e88ca11e8e22ea34acb0b15de3cbc7c386951f0a0c1456f8ab916122c1428683571ee21f8c58189c70caa324c60885451da22042666cccd138d1a561828adf161214343ef89c9138e24446498c110a8a20443a686951f122c0c58286c11b8e2c1a7c4c6570e661c2c401880517623e0a7c3cb0b15de1b6c7c28f2f060a2b7c582850d1ee22c0c3f9834d06ce2a8c0688f3113c237444778527065210240f88cfe9f0b195c3998803100a1a2425d8f8382fa171a7c0c84f11253dfe6518f031efb21844f34f7796163ddc57f4f7b8e7a1b543454f7985de0d3c1ef4f7795de0c1428c8ab907720d3c1cf8ca31eeb27844ef89e711de23e44308f73864e0dec78183e102b202a40c1813901aa222c4524f718c921d844888f6f93be20427b6cf6516293dae38d8d349e670d5c7994f698cea2d1c38e8b789ecf0f041df8b7a9ecb0d5c3f04f6393d63d865cf8cf0998b0ee466289c69ebf1b243f94f5d8afe334a7adcd5b111e03b27acc88b10e13d5e36787f09eab026c04b861c999729f46654f4792e215147a386149e7f28345238a7b15722c240fe83570fc63cfc4e44f53882a003448f4f4787ee131c29285230196127c7a34f518c82190c572878315cd3d3e45b88eb13d53d3618289109e97212c4524f4986ce1fca7a0cf4116013d1e20a891912422dd432684349e8b24444ef4f438e2a200a7a0cf2f16163ce455c4d1f8e2a347a79fc305183a31f4488832912fe191432380d301960e945ba8d351e7b167c20885229e77212c4964f39877231644f54f3791462d1a79ac6191902167c5bd4f338fc6271c6088f31877220524f5c39f13d53cbe5858aff0b9a2bba796c26d0e1d3cae26e84e708e13ca678984030ab53c9e13d8ea49e4b13dc27a8b7a9e47117423087c89e430b5c16d81ee9e3f08ac35f4f1d84f61cbc3864f1b811e138c78cc71313ae09f278bc6cb0d6d3c5604280890c013c4e02280410ab53c46273844a9b0f19246c34f0f8e9e1bc2786c1a302a53c2e041807f0c0d3c1e2978a849dab190c3394c31806230c25dac4eb0f32180e04586068bff180c04685fe94cb0224042860694c31ee43de870a94bb198c3ed4a59834e040a52ac65f0d6d29465da8b10949b054c2cc4a498a7205ec2994a31800616bc5184a4581fe0d12520c04100860d2251ec06d02a528e602280430d7d28d6386868f139b077c4e64a318b1616cc4eb8070945f15ec4f7c6cf0fed27ae182834f03fa0c924eec48f080d276636d87f693af1c2c151871293ab06ec1ad83e6939b0a7c10549c583f62f3a010ca23004126fe50589be937b281c4de49bb942626ea4dcca271371269651589a4933f287c4cf497793f625da4b9ca1b12e5259650b896492ab27fc4aa493f940624fa49eca0f127902464fb8090926727dc499492f93ea24ba01fc02d007d00d64f680349207008c48149c380623b524e0c2cb1e0d013e016804e80930254024404b812a012a024c0370091012e01b804a812327bc04840198032024200bc0170121005600a80908043297401049bf948a00824deca41004126ee52680209373298401049a594ca00824cfca59004125de51a802092e72954010496594a200824aaca39004124fe51e8020927b2924010493394620082497ca2f0041021e0438020810b02140104045808a0082021c043004100fe01f8020806b00d4010490393d60082044c08900410106020802080bb240c02e400d92060032465c903119521ae481886a80fb259403e485392ca214a495c965125d21ce4d2887290ab269442a484f934a213a473c9a511cd212e4e2884a918327144604891938a2242445c9c5111521a64e288688a2f275c28b491793ae267a48ac9d7125523664eb88d8917f275c45f488993ae222246bc9d511ad230e4ea88c2911b275444648bb939a22ea455c9cd115524464ec89ba8957276425543f993b20fe20b4c9d902d123e64ec88f8916f277445b488593ba22120edc91103b522064888880816b244405a48ff922223fa44fc911113d22a64b988a890ff25cc43f491392e625523ebc9c30fad23864e087d6917726f43eb48b793721f5a457c9bf0fad194e4bb86528a2f24f428b48ad927e145a255c93309550fe648983f8915724541fc48a9922e0fe2164c8e10591076e45d81da910b22dc0ed4169915205a2440c8af02d121fe456816890ef22ac0b440b5910a02d203ec88100f921ce43f807c80bb21dc02e487190e2017242ac87300b9003642a800c90a7214c006484f909e0032425c84b0019211e32088469b2b02fc6ca48438052210a66ac64119a93bc632b8ef09ac30d446b04ddb905e376a351c6490d451fe61b487f89d1b01147464e9b86223a6a766c3691d992f160228bc485e3026417841bd812e06f206ac02701a90806014820081e300e407840ed807203b2077c03901dd)) (q (ReplayFast.packedGroup 6 0x99a7ecc067155a3f6457c50078daa1f1a79bc06715e63f6455344ab9e6e0f042555005942e1ccc39e8a1f0ea2288a800cb531ff32c743a88b1a9e6f3fe42e88f369ffb3ff48008e38a007190c57b500193c234f64778d3c9ffb3ff471c4fff8426361a7fec2891ffa17442e98f37877227844778fef03fa3ffc4f38861073e0f841ef809705de3cdc527873d14b53ffe4f088ef1fde277c47c81f903e607f4182836d100a200c1ce83910b6e0c9c1bd83790762032c09c8067114e228c46e89e710c227846f381f107c20f7c04b82ef05c608d45a382671b0e293c5298a5b0caa1b0c5e34ffd9022279c4308ffd07820e927fec28910223fe64f089df11f2279c4308ff89ff71ea43d382e51e493fe64778fef060a2fdc1dc839f1e723c0c1ef897f064e0dec1bc82ef05c60ba40f980cb0272229445388dd04ce11dc4258a33149e296c1b386d50fe511de287864f11750a2614485cd156e11dc1a687f50ae60d4454d447794da27fc14485c90b9a2adc74a8b850b6e16d4182836d08ee1d34407839f1fb22a6c7fbc0d11e0632141934fd98ae615642ab80f901ea054c2cd84e10802124c7898b531f931994138870c88ef29b44ff82890b923a545c282870ba628dc4fe8a6b077211dc4094289946e27f4535830505120ee41cf881513c2277c4f38ca111f221841bd83791e060b0454d88e7069a3fdc3fa8573156e143445d85450a8e076426a83f71f91239e4f3886113be23e44f088ef073e0ee451b89fd14d625fc1d288e708ed0a2640889e11942277c47c828907823f647fbc34d060a0e7c1a8837b1536062c3fa8573156e3fd628685469fb30a241e088110957279c43083a5873e06cc1f042899022278c72089df11f227fc53683051fb20a1c1d28b85100612ac38a828904be1ea4560872d1585239e1d28305051612ae1dc837888ef27844778fef13ce21844ef88f9060a0ee41cf8f3707be0dec1bc897f064e01ec05481cd0272229445388c11096239c42a8201081e0bc42cf84770e4213dc2554ff18b423fc27f9c50d11753fc60dc86189fb33f641a68351197e2a6a7ecc81113c223bc7f78fd91a793fbe18283a71fdb034c1934fd993be23e44f088ef12fa28dc4fe8a6b060a0ee41cf8f37064e0dec1bc807b0196073409c88a5114e230446e8855040235d41334f3793ce21844ef88f913c223bc18283b9073e0dec1bc832707be02a409c82b51e6d2cde34a8fd9166d3fae00c801500853f76379849d0df53dd632b87370d1d2cde1b68b3714562a645638aed166a16c41ab880710063a541ce82af1fd22c843998fdd07612cde59b8f7515d53f8e39084f70f4d3ede0fe864110c61db47db4f698c861da47b44f75956a0d5c51f8a731eea174c2e88e978fc2222e4e489d318fa23e4430830507720e7c4454b379fc60d3c7f185b1100e200c157839d02120db47b98f310b923a5c2ca859300c6020c54a8b371fd214ec542873310dd3fa60fe8bd912fd3f960fe867a9fc72b1467085b1021229b474a8fe18b923cc27eccfd90d293f7e3ab8e389ee7279c43089df11f22784477830507720e7c7b94fd986da3f6454c8fd715d93f661828fd914ea281c55a8a73147e3dd42e485d30ba2173456e8e95170a3f8c7ef8ae30e920ee41cf8fe51fc2204c484890711de23e4193837b06f23f9e054815b17e30b045f84fe5873e0c144f089df13ce23bc47c886111170c9c1bd83df1e060f84054815905c60354445887c9fc70d341aa87f50ae62a7a7efca75140e3dd42e485cd15ba3a542db8fdf121226bc7f0871516a631d45738ae90ea237527f0c805073a0ee41ef82ef1c162ba274ac8071d2a200a7efc1fd140e29d44be88ef12fe0e7440288070e2a16dc5a98d9f15cd3dd618283b9073e0d3c7ba88149fb30db47ec8fd69fbb05bc0bc85990a763f6e271886e9fb316c44038803055e0db402f83b09faf16c44038803055e042474b8fd102f201c45d8859901723c327e8c5b10af614da34ac69515fd3f3e3b886b69f7f23fc4f34f898d861b547c2cb0f0eae2c4a34ac69516153cfe24f861e8d2b0c147c2869515723efc1ab8f890ba6174456f8a0d148e29ec79f8b010fc627244e38c1d18fa30447e78b4710fa3f444888fd31faa148c29283f10196212c0e88d3e9fab16842cf8b789fa70d5c7c7c3051f1d3f4656f8a47141a143c288884b03e634fa7c4cab906ae2b7c3f189c71822204479f8b010e9a3e245828dc70ec22c1c58186550d82326279fc3570fc6272463e8c770fba0c140fe8f3f1f8b0ca47e1c7d10a3e19da7dfcfc31e622b7c5848fc51f7d3f3e1df88130e9a1da47c48b049f9b227c4c74fcb83e607e46bb4fc9968e02b46ad4fc58b920c147e28aa31f8f15cc6694fc583fa0d54068832911e22e6c2b78f571c16155c5818b07085232b2611c0d1184634aa7e1cb091f7e3f064f088ef13d53efe5808fbd8ade3dda7ddc4091f731b0c67f4fb18a1e14445ba4f8595fe2c2c7c2869515723ec47b18b009f6f19dc5a384a716f13ed644880f09f671c9402e89a29f632c0458485650fea0ee44f5839f18fa241c781836715453ebe5438a5316f53eb64ea836715613eae2b38f9d81f615627c2cf9d0b923e1434a8b0b141e2ae453e8b0906ae342c5828d370ac62c0c3b086490fc2273c5cd8fa98d323e9e21485569f4b) (ReplayFast.packedGroup 6 0x15fc5504001804e0094000810ea0d32a7c59b8adca0cf1f84549506588461a42831c0fb02594186211853aa0bf23cc639810ea0bb197435c505b884614ca82cc97f1f1e415e0f98b6ca0ab14540568546a0a7229c09c505197b23f4a827c4090c7e1b6c346504d81a60caa825c3051fde0c9c0658138a09314440658524a08f2e6c4574c5d8baa3172822c4d50a8932d62ea8cb519753f662e88fd89ef721e47bd8b46a087197435f40cf819e044a6dfc80309de36fa820c807100a1d245c24ba990f22d1c7ea903b1752148c208840f1a6a03246ad50018d9632627e3c1fb1f1321e45a38fd51f1240ec5d44f89819e031c7bdcd350816356a4b3c915168d243e32386451ab51a562e68ff485131a541b68289162e284c5408abb121e2b842d88fd71d2a2c542e48f32921f2c5c55d8a7f1422292c182836d07720e7c1a7890f02b227ac193897f161a03440f88aa51f8e2bc42868967102627844f388bb10c218fc7bd8e8e92cf3e247a44159869e0e7c1dc830511d623cc63e88f7182230a4483837b06f2204c40a83e107be063c16084d702b20ba443c8b4710ae22c469a88a312ce06f409c85d901a214546da84a50a4d243e55d834f162a2ff455d8b17162a0ee41a7839f1fd22c3453f8a4b06da204c40a8b9d121e274c39e88611d1d243e26b839f0fc640044e98189121d40fe5898751162140f67ea8d2b2077143c2888d5aa073195c345503783ca09f259bc5731f390c8e1918d3e85132cdc1448694a063034c0658d3510e22dd44348215009209027c0c59d08123362144c289158e0d3c1828f8120622ac481ac39f1fed40ce2c38f76a053143457e4f81958e3e0459a8a9714c628a4182902915fa14348188ab101a20e7c1da83b703760c9c47588f318fa324c6148971120e36d472a89d50b42167c43c82e91a6940c65638f8119862cd2817cc1f1b6940a6182839f1f8e2ac4068832718fa241c4ea82ef1c162cca7c0ca9714c628a418283570fc627244e98c1d18fa23e44308fef1f1e0e7c69f832703e6032c8168f81074a04e41bd4f8186ae1f8c4e48c7d060a2a5c5318a29073e0c9c06880cb1a7e07cc7c78fef138e324c1da83b72052194c57e85cb0a1a151c2a280ed08563e02816c8a5114e212c42a859f081540a61ab87e3139231f4182839f064e034455889cf17360ecc742c0fb204e15c4594855b085210e425587db069618fc74244ab86220c4c4d24289851212ac8148353158940ae07d9026a0530d3c25550278ae211042ad5025845a11247f55021812a0264122501385760b1411f46538fc6272460e901286471f8c4e38c11102a17442e98813139231f47f788f9183a07cc0148305204223e460e81f903e607f401483050b3e3f547e58875168e24443b4876d0582194c1f883790646149a810cffd2042143c291902387e22442810c84f1096229c43e813905820e0280fc7e3139230745d4852b1f62104469a501d82660dea80dc879168e34d47ea84110a55404e43c887d168e34d47ea840b1ffa212a800c7e3139231f47f788f9060a2014401839d0b3a0dec1bc8bf11ffb14440658ba88817143c205852289570a242558ffd0b9a172479b830507720e7c4098ff720261c548008fe913d621ec5578afb11d631f459380fb11ee241c2af837b1f2a111c22481330e5a1d0c6ce500186da400280ccc6911f54006800805f00c20dc48025013860a0ee41cf8ff7051212ac79b88130e9a3ff42e685c9202625fc47a8c7d13a6241c1ef82e105de1f8c5988aaf15f61f2c07d8cfaa0270a242558ffd0ba617442e683b91e6e204c0fc85c906da201440185b716be0c141dc839f1fee406447a89d30fc6404c5575019860a0ee41cf8ff71fde0c9c0659013202f2abc5338a330fc6272447c837b17e20de2809c1fd0e9a0e7c1dc901311ea31f44e989070fc62c7c7ca90158dae1f1a809c1f303fa1d341cf83b9060a3fbc19380cb202223ec484837b06f20f841ef81390582025c17788a711ba21cc1338a4f14b61d843e386c114a5404663487e3201f2bec806c0fb201715c42ac50098a4618fc803c4090d1d3ff679b8f309fb3220c30a4f3793c223bc7c78fef060a2fdc4f3886113be23e463483b9073e0e941ef837b06f225fc19382e3039a032c3ef813914be239e45288a71096237423b826689570c145358a37158a0ee41cf88e70fc6204c40a89c90ba6174463e88f91fde0c9c1bd837901962fc2144c289069e12aa69eca691c4e29e2255c2891ffa12ac182836d200e3cdc2e485cd101e402469e88fb12123f64403839d06f604cc2ca4fd9a0021c543a6830506da16d42db839f1e060f7c43d82ef2016288c7ec8b84a01731d450589fb143615cc644500986da401c3a6880510060e7470b85b712fe0ec463e82a7120e40243a68fd99e060f7c1778fd8a0131b843e34f37851212ac69e89e11e6112ae25581fd06da3cc42e490070ba6400479b500780be01841c890058762201a800d00520021d245c28e94a003401474a85b718ea400279bc36d100a200c70b85b70762201415388030b6e0e441ce880f0b9a17240fe874d06da402463e89071e060f7c79b82ef200e3f62804c805054e200c2db8391073a07e40f981fd0e9a0c141b68fef064e032c0688f37200e3f6417787510ebe0f7c48388f906f60de45eac13917aa)))) (q (q (q (ReplayFast.packedGroup 6 0x43ce2578598a1e31b6c34550ef86aa3452873c5130a89394604c87ae91cf026c792488b800a0a2444583b911ce2ad472885c90b9a2adc46e8b37153523761a888dc9ca320ec56183b9102a279c43090c315360c141cf89df11f20de41bd89e1146e27f45e68ab70b0e0d9c07d902b13b2156c55f8abd085239425e6cca1060a14342a290551fea22ec1fb818b03b23d6a473c00511160db447385c90b9a2ae455b85b10aca2f342ca8537033e02f483680dd02a5239e44580050772205455c89e710c2430c54d857f060a0e7c1dc89df11f20dec09985b10b32165429b853307fa138c06c886f21922552445c0050512222c4734e978a1a1512473c83b1d2e439c4f089df13ce23e443090a911cd43b607d8573025d27be2c389ee9c4b03ec2b98e24a1d7161c36783670fed43a61fb843491cf23bc1828ae914b628841dc839f069e0e941ef832712fe0dec1bc8f8f05c602a40f988e72095439e18290e71e62174c1dc839f069e0bbc40983df0ebe1d44484890711de23e47c7832712fe0dec1bc80a902b607cc5ea50e7955a0ee440a8ca30b922cdc57c4edb9fde0a3274bc3551d2e438476d50e58e16438e3fd85929db70d541dc8ca310261d5c46e8add15ca1b3c76d50978ade2d2a74bce9715d1222e4458005051220ec84b89e710c22c1c854c3b91ef30e7c7bc5097a12e0ee440a85c92151425e1448005212e43864f38861218542b626d850aa12f0d5441d83b9060a20544098c610ba6291c53d8b07073e430c856875f121221cc47788a720220c9c06281389ee70cc43ed488b87720014870851906da3dcc445506b9e1a1662445c5b1102a328c2e4906b0b26165429b853320da037406c83fd06ce222c0a989bf0342067c84b50e18b6214647b990ad102a437e09990dd8b92165286dc57b20b543668368594a1af138424950d5a176164a7b6c72b0d113cde6ad9098800b00144f08c691e6e3db455d4f37800a3384562834f1e6d434e34789cd0e2142ae2d080d31b693cde00290ab19c22b1479b8aeaa1a313dc30a50cf86261f6a866c6c10caa1cf434550cb965a190c58f50c3877242e61cf8f02a15700146708519158a3dce1a78f72911716c42b3853701b2037429981091f5617c407d855b07f642e40224005800a222c55d8b151e6217248618aa521563eac79750ab957617242d8859502660c147b289c911f242aa861c5c921862bfa864c311218f19943ed50c3820a2c542d8859520da14ec2048d25139231dc8618423161943161888ba4a1870d5c7f48fe521830e746bc488b91163cc285fc1a301810c8e3b38322a17b41b42cc50bb8346166285ccf0d062216643ed866510dd42de30e84a10c3142d62528614a16708bc35f50b181ca043a857c229068541b60b680b901bd222e00285c911162c242d8859502660ee483690ad860a0e7c781837b20eb23e4483488ba0ea0d643f189c911f21724002830511162ae42d88595026642ae1dc900e911741d41ac87e3139217442e980050a320ee48558a4714f6222a855c8f90b920c142d885950266403a853c5b1021214cc29b85950b26030c0b680b902a60ff42578327011a01fc1ce849316a6202283ac0050b9a172483a90a714ce3eac53b50a99e5e3eac55150a78b9a17248538a331f56290a853c3571eca17442e9851911150c8e0fe8f68800b001458a83231e612fc63628c9886472aec1ab8ae114fe292c84d8f65139231f447c83b9102631841cf828d860a0c9c1bd83790196063c5f84005800a291c53d8ab915be2c241dc8322800b00141468f30a1431ccc404428d8b3a0c142e490a1158a2ad42ca8133146e27f453585d10ba60ee4409828d19be23ea146c38106f60a341608fd5168d42965a390a391b2099a850c60f0b921674182859502660ee41cf837b11ee24141a783e0a01f0e7c1bd432386ae3d944e48c7d06450016002900f1e61427e0f98328a01f0c148078ac5156a40d61ac8d2501a2272463e8fa2a02f1ccc347500f8ba2174c1aa900f14e628fc575888b1a49404618283a71a99403e1aa8e97877223761829034800b00145628ab51e6228dc4fe8a6b060a174c2e883b910260d4c1cf8ffd0fc6272460e8c7d11f234fc7f78379039a0a2c1608f7a90bb273c5cd86a0800b3cc42e985d1000a29cc51f8aeb06ae3a5a002c3b91026001404d80971526187c42e8f64800b00146348f65155e17342e4834f202100162e685c9000a426c8078aae800b17442e98305000a2abc1ab8ffd073e405a002c90911f617342e885d3060a0e7c1a783df06f20dec17182e9000a297c5a388a30272412c6109048800b3ff47b28139139e229c5cd88dd10e6001401d8a4304ce361c84ed02b14a5426e1ab87e3173e3fba828c35720a142661e083bf168d425e1888344a12b06ec1f050939aee148a848cf5d1545423e32a8caea11b1f8c584508b95ca1d5c57440ad831602b409c50898b3a4182843c4230a71078610581e10fb542160c881870221420e0ca85cb168d2f665ec8326a103005c4aa5075a0ea2a6a83fc4510aad41f605480d4a0f7005c4dc506da0da2aba83cc4fb0c3941de44680eca0df159c83740b18a96151405880eca0eb17242e68fab156d41ce05385150a8d41c63b08b26a0df03ec1a28cf506920c44189853307f6010a836c5c90b9a3eac57d506b8aca) (ReplayFast.packedGroup 6 0x2aba7f3c0c3226d333628680cb21f930663f0850d19992fbe1448fe717de30642c0913ca28330a4470513d8b9220f41b6913d157144fe17383de98330c141dc839f102a27844778c190b0a15dc54d8ab51a2b0d4468a4c19907a30641cf83b9060a20544f3886113c223bc41e832707c2030c0d69115156a03446698a9aa22b20f42dd853d0c7a117c3f851138a1a2ad25f7cfe70512444c2c08bee985f32148774befa27e20f42e4836d227a0d3c5f78c7d120e44525f7c83d22160ee48878bef120a30bc581513f860a182c52d8a21151e0e7c89f85850aee2ab4574815921dd44fe41e85c906da2c1c89ec5ab0c6e200c403913b82ea44e615783b0a26f169c29b513591e22e3471b511f8b56283a889cfe70512447c1a79112a23f20f4182836d07720e7c1a78f39102a2c744f089e711de379c430897f064e0f7c11a91350b0a15dc88f513594462a4466987f1155a1b0c0688b2515d2361c7eb8d0b165538de0fe8e36a14b20446e3875716453f9e1828fe714d628dc5628ac306a60ee41cf8bfd102a449c4098c610e9a1d443ab8ac1157e19748528abd0e661c3412d901986f240643f050a5873e0c143f089c918fa23e469f837906f607dc0ff818f214944ce49a84f8a26317ac2f38feaa25f359465cccb91b8d44b65c688aea25700dc01d8a4f03fa0902728c09b1ca144a604f80a306e218e2893c3bf224b1d7c4094c498e8e3122891d02103fa2a0a890c6570e6600c4019868ea237446c04f80a3000618f288fcaad01a22ba288ec5bb0a6d446e04f80a30c75446601e80390a91445e27c911180ba24ea826c305074e4132851c4110e423f925f8c65517e13f9e182834f22223f9c88b8a5f15260ee485151178fc2274c43091158772443a7f3c34f060a2cc452d8a8f07720e7c3f089c9138e31f447c8c11064e0dec1bc8c611026063c7f35111869e4444889c3b9221e3df440a51119e662cc2851cf95073e2424483890511de23e46088f8f12fe0dec8518378a21f0e7c7c9510d8b76416a885c9eb160144262ba85a720b544162b48b4a9f2b0e7c7ca50ff8d321f442a250af862242ba87ec0ed0a8d43b62ce8dbaa14f0d6c847c1bb07c9414639187a8a09f07d47c4502d8c9a085434d4fbb8b2a3eb6836853a9d0b0ee484a44ab8d8a423a144c005158e2a5c5318a29162e0a24255883b16660e7c1a782ef1d0a3eec59081fd13d623c463e8e41189a241c122823f13aa0f9c7d683df008e0b0c55881ad0372184487687b115fa1c843918b7921053eee58b8ac710762ccc177839f214e2b1c1a7839f12fe07c4182832701862c5c74285c910762ccc54b8a63145243f457690ef15624144484890521fe3eec6e88305064e032c7f7897f03e23e3c81688b7209e148a87fc50d166e2bf2828cac705de414287ed0610b623cbc2b290869d0b2b1c41d8b3305de0d3c1cf8e85164207f44f588f111d631f45c68c4d1926241c122823f13aa0f9c7d683df008e084c55881ad076643b41a48afd01ca3fd42a38aed0fa215fc33b8b0b081240262d885329d0b2b1c41d8b3305de0e7c8538ac7069e0e7c4bf81f120122bb441d8b331d0a3eee59787330cae43c2742cac7069e3fbc1cf8305064e25fc74281f303e2032c7c782ef21fe43f454b8a631452441445b896d0c9237445948fbb0a4543fe563834f073e0c1419380cb1fde3e3c54b8a63145240b487ec90520a13a1656382ef073e2a5c5318a290a3a3f2c27b86151d0a41468288ac6a0132b1c41d8b3305de0e7c80490a798fa241c828c9d51f5a43d45585009958e0d3c1cf8305064e030c87f90609d0b21844ba44f189ea13dc0d983b516f512ae0028ac7166a3d944e48c7d095627ac59044ab800a2c5c5638b3509563d944e98861139e2e6c4e48c7d183a2bb482889c706ae0c1427885c921fa1cf41cf8d3f21de07c45588e8520121cf40f88aed0a1a2bf488486590cb6269407a900aa13704cc2cd4e85952e298c514860f1faa0f841d983b521063a1457e504b89ee129c3d3500783e2401a816c51d214e194445b44f1800a2c5c5638b351eca27444b889c911f231f460e89c7051221045768a29060a0d5c1cf83270196426c54b905114c634fc0f9902d03e21cf48858b2f214e186430a81b309e2402680488b689e334fc0f9839f213641441ab83051f96412c278837b076a194a885c65722131b5c345510784b604cc1bf5105a14e185427b8d351f622dd4881c64f116d429e2cf851d10e222dc844c64f109512ae0028ac7166a0d5c1cf8fe916421f844e489d113a631f46398861211217242558ab11f562ac42e4830506ae31f41b68f2f0afa429a255c39f060a2b1c59a8357064e030c69f81f314c628a458b810503763c0c4ea80c506d60ecc1db823b02220394881853f01e20d1444784ab07d2356a881cf2f0b624182844c005162e2b1c59a908916160e7c1ab8305156233c44e48c7d064e030c2be8e8ea20306e40b28618a1130d5c1cf8fe916420c146928c8b139231f419380c3211143fe2d88b0aa1fb210414450fb884643e62b185329d1f16c429b488b8b62416a002c289000a222c74750f791de0c9a87ac58713b13a3e55d8a7f14960c141b6883b16260ee41cf834f1d1e2424483890511de23e46088f8f12fe0dec1bc88152147318440981f3031e0b045a387512145)) (q (ReplayFast.packedGroup 6 0x26e44f680230b92065441688e70e9a462a8dec1ff07520c92313c00f0022004c8de91cf140e189c8f5ca2b23a70e7c8e951e9877246f28f2c0130022003c1c683531371477e13c870c8c4f20c431351c1801e0044009893c9db716c429d46278c4e470476d91e514553b6e31391df138e30444e488f918fa0d344fa89ed061e280c8e7839f077238e4503881518c23b6a8f3cc6118c5477e313834d23bd4706313834d00260044007838d13721f840098011001e4704515874d138e304471c91bca383189c3c0877f012247041978828a3cb0cbc41351e38cde149a8f0c1b70c3d477e0098011001e0e343f189b8a3bb169c49e46278022004c0078627239b26f4019802f2399476e1ab81fd0c8636a28d4c0130022003c1c687df1371189e0098011001e46a431351d98882286a8ebc1fd1b5147560d481a3072d468e2f68ba28c4f00440078013071a26e41a983030c4e45244bb46278022003c00991d314560e344dc835300ca00bc01691d50c4e26fc2b691d7025246848d181c4a3af154407c91c31049189e8ea80130022003c1c689b900ca00bc01687e3138e274c64988610c4e04a40728ff50b920cf44144627835a0f841d988290c4e46828eac0130022003c1c689b9005e00b409680e520c6282c3f1833d138e20a464985c91fe9474e1878a030772004c008800f071a26e41a989f513da47463f189c9138e31f447c8c111fde204c40a8c610519473e019802f0026004400791cda37e14ea8e5cff5141547260dd83e1121247166348d24a3871e043bf8090a383004c008800f23892f36322864716e90e361c6856f179a20f441d8c31001e00440098bcd105e20f43738289237930ee033802d0062095412c82cd05f92f361c68bcd187546a61cf91bca15b307c2954bcd801e0044009838d0ade1b6c37386cf0fea285c4aa897303fa42b44c188630e2a2f3440251a785de08fa856c34d071a4694503830311ea42b41945063805e00b483150ad81a20d9c4fd4c238dc227de2c087f0871b0e340338065107a27dc8d44bcd80ce01948d349f7a23e0e365058065006600bc0168a13179a16741c68c2313ee14e45038de313f634ee098812d033207124fbcc23141627dc5158a13179a16748e08a07215a34ec50d838d0b3a004c008800f13de378c4bb4d3b9426004c008800f140e0e342c389771a761b6c50b8641238542b641d86e10fe5386e396870a9847282c4fb8a2b001e00440098bcd237e308c41d87ed0fd630c6019802d00d211bc85684729847281c286806900ca171c1a6859d06061f640098011001e0d9c4bb8e1b0fde30c450b8c2306ca07f44aa51c38a1a0c0c4708c291a5934ee3ec8c31142e1904509850d006600b40098011001e00843ab8e61085211b42778d3b0c29386e5098a070a1a0e340328033005a004c0088069001e1fc436d8a170dc21b3c01089730eae1904730842908d613bc28584d90c2a023426e896f1c82166c3d381530712386a8e0cbcd001e004400991bf8b6224f24fbcbcd13ee20bc03280692382209c27591c30f1e02442fc91bf0b8d471e3ec83310fde1aea8e1c00f0022004c4fb91c3238b17e449e51c39416004c007801112e62f344fb8f11105e470441384eb14260e341818033005a01a404886010f021e2c16d85b10a16287c50386490a1a24444a78ff501ca11b423587ef069147064fb81a923820f3c04851c18026004400785f712790cee19d86be96730f4404849f7861e004c008800f13ee24f21c6c0130022003c2e485cd145624f44178b6710520b744fb83cd071a470404849f796ce20bc41482dd13ee019c032806907a2024459c91c189ca166a8dfc57b1a2d46f6187893ea3771a7c0748fa4a3731e048dbc3cf104d46d62e48828a36741240ff81f72363034c8d7c4112357103c5b64bcd9426282c8d58a2b0b9a0424503830313da008c1878a03073e0ee465188dd13c2277c47c8379179a0dea8d6c4e30b3146ae0338065105e46a640391a7861e0ec28d2c5651a2d468e0cd8828a34306740e24d9f838a04a239bc1ff1b3d1cd639b873500e1397e2a48e5f0d3d467e3708472a33b10bc2188b4899af2014401868b02fa335a1ebc3d70219466e7eb85b1100e200c1d683af097a01c28ccc1490b31465e28680d1183e149a8cac50908e1464e1fd844aa323142431e518f85460e628c6c39505420e6a8c5c7a7231330243f05187832e18d28c2c2bd03a609928c1c63f22aa19ca8c0cc77135944b6321912d1c6d45fe4be88ef22fb19d48bdc7d3064944562dd8803100e0abc88a8071097245e6319863d033a070a88ac17502f244528bbd12d0ce545d65408017002a26ea8b9c647060e22ea5b5c1f716d53f3e32e8fcea2e3191c1838910a2df00f45bc916898430c9c6108524a2db17ec3c6882ca2d7197c330899ea2d3134c8b3c195168d4596113836504a9458e062916186120c9a8afc6df009a11ba5bbc64916ed3c663ec8f18a2bb107c87c515b802e00640204fe986ae3fa28acc7710d71455e2898d5aa2ab10242995153884a38ca507c5ab14fa283a8a8c73d1005283e5078d06a29f030c5ec514d907e201a8a5d14506f145260688d25228f2e7c1935145839a0a2c13341d183a208028a1c50d1c8e151a82fc0d1021d2fde013802512b62fdc82f89f8a27b227c4ab50fd8b06) (ReplayFast.packedGroup 6 0x4c008800f006225cc3a792410d221c54618924306ca30ea921c2130026003c00889730e9e255411882ef05b61ea44d78de71b0e2d8c5154c318f3a00440078013071a0d0c1a5834d06ce0d94072897712aa0bbc3d489af1132490c3f8883d1861490e2c0857b1426281c733c1bb1ccd49066a286db144d48fe16d8230a4771f9c4e78e411ba935166a28a1b0caa48c61c687daa00b1d4471c4d8584260d2a6a2c0130022003c802895506ae1f741c68033005a00c46a2802105de1f844e78e41173648c438a868f0c7e195c50f874f0f5e1a6434d84ef0852084c2358d8506860d2c08e836aa463004c008800f200a25546a2802105de0d5c3f089cf224239049184d45806600c46a2873d0d1d35160098011001e40144aa83570fce274c43089c911f231f432b8a1f0c7e1a4c4fa89ed00463514505923f145648ec1d983c9079e0f445018091073e34fc182837b09860de490a83df03e624440598183056a144c5a4523f938e30444e78b9b1392195c50f863f00260044007900512aa27d44f680230ec2204c4088d8f1b0e0ef42a084d3085e3e9491ec309122148ee418838d0022209c41491c30f0248e60d3923584620d2a6a2c0130022003c4aa8357246a1d343b08a2b1a8a48de41888269a8b0f3c1e88d45012148d64e78b9b0026004400789550fba0e3434d82131b0a0d0c1a5923381f60daa6c2c9d310c2271c60889c918fa0ecc4098a2b0792280c1cf8d851a7d48c650f874f0f5140161a99004a45f231410d5005806600c480287150dbe1a42849c2c3212548b60ea81cb06492da65b4821aa1270adc1ef50058fc6273c5cd8e411392264c63e8013001e00448028973046627d401680230062424c0109121143e1d3c324918b0f521bc4379869b05c20b9c17681d30426086c1278bff092e0d8c46d887112ee40448c25005806600c480250178cae405a849c73d212548ae30f92298f4a0f9a644c83b19113e361d48f8ca44f0f2c1c9522587520c94911c29107bd02d606580b4a4430eac0dc9214a43f159c29c521d84f20e6a68bc5671a2d486e2698698a3e31e348f8521984f20f2c1cd521784fe0e6282bc1f920ad3fb61d58feca42b1f8c63383e0a4271d44409521190aa25742d1520f8c8225ca8f3d1e7102948366ad9168983f034460f8d2ca4173d0c33952098dc246a2903d03b168d47f63b38878a3eb220c27c51ed9232219402480d1082547ae169827ea3cb37842a451a9806600b4284856908e5424e01980310db21a42802c6c719fd3b861f6847a9b3f012c0874d79916e2d6a313c593127913c61a6824e871b1f6401980311dc227fc1c68a170dbe1a321c6c0130022003c1c689b9200a284c8d489c918fa0c3c5018d3f073e47946cf89d310c2273c7208627004227b401181ff09e20b9c6bc87a721260f841db91fd11ce26f48088d170afa27ea849c9f513da008c0dc81b31e4935e6008800f00260e344dc9005142646a44e48c7d061e280c69f81ff09e207dc6cf89cf1c82189c0108fe31af216744e88971183a27d44f680230ce21e948e7861f140e06e484944f18022003c009830f14060e7c8f28d9f200a284c8d489d310c2273c7208627004227d44f6802307ce1ebc1ef81b909e13b866cf91a9139e39044e48c7d00260044007830f1406189c01087d9006600c417789eb0f523b8450b51d389c202426cfd1e52352272463e830f14060c0c1cf83271b3e28ac8e791d3140d367e0098011001e0e344dc9005142646a44e48c7d061e280c69f839f00ce01941d8874d1af216744e9886113a225c431380210fb227b40198023006247ac4fd8d9f105a209c2e487fb2202185430c868f23ea06cc50b8a1f03fe1d544734d9f865e367a8f5cf0319160ecc8eec5c9105935e68f291dd13f6042450391a9138e324c8f58a2b23da472c6bc874d200a284c8d489c918fa003c0098011061e280c0848a071fde274c43089cf1c82189c01089ed00ce019401183b110121c543d387a905ce0bb447383a5876e0e926bcd1a9139231f41878a030212281c7f791dd13f6019c03283b11af2401450991a913a621844e78e41139231f4007801300220c3c501862700420e344dc89ed0046481c1b1895505de443c7e987b1076a0edc4735207a00a0194017802d1b3e04a48d0882ca397039407d91ca9b3f4014032802f005a367a8f6d1eb145640148d489c918fa0c3c5018109140e3fbc8ee89fb00ce0194017802d0b920ec4404871523da1d34416832f1b3f0f4419e8d9ea3db00440078013061e280c1cf9005142646a44e98861139e390431380210f4e1ea430882e705da47b41f051eb8212281c18791d3140547760848a072352272463e80130022003c1c689b9061e280c181835901a23e8a1e0c3c11dcd447e1ac9148a00b0c3c0338065223e40148ee8a07061e280c41991ea99671d7465952058eba175440c415f87ca057c1ef520390662092250c49f0942372a900d1ff07c205840ae8db4a3ff059c0b18db4a3fb004c008800f0c4e008418189f513da008c17683d51fda3c928fdc9d112e2273c72087af07b6187a8fcc75d0ba220428fbc38704f947d63ec801300d22014404881d0e16138c2c58490a3e7178c41451f18f1e02428eec0130022003c019802f23ba14ea8f7cfa1082947b61d980130022003c3138021071a))) (q (q (ReplayFast.packedGroup 6 0x4c008800f00420bbc6188a17006600b4034846d08de13bc3d88f410e2a1c5c3a6899f23a62ce42858631104d474e0338011011e137426c882d0e1e0f2413e4cd180260044007802105de00cc016806919a211b423784ef0ad215c47a08a130a1625dc3a690a709ba2e02668cc31142e0e340098011001e10a421e8441167225cc1a1821319a900c60098011001e25d44dc90630232008461d89551ada30c450b87e7139e39045cd8cd1085200c465691d9137d33461778c31142e00cc01680130022003c23684ef0f623d0438b874d0eae267c6688a1a8063473c503850d002600440078975137204640108d6d1862285c3f389cf1736271c649838d085232b42a48a1b01ca10fc1a291cb00613786277846c823304645018011001e004c1cf830512ea26e46188a17239e281c6b6838d1bc200c491f83450686272463e89eb064e27fc068822323a627ea018ca030022003c009839f20c625d44dc8c31142e35b4016803107661f8c7f489d313fe218412c91a985c20f7a6f0d0630026004400789751372473c5038d6d006600b4280846d085210f421f8a0b12e614343f18de1199d04668318033005a004c008800f023226fc8d48a1324b2472c280843d08d949660098011001e25d44dc91cf140e35b41c6923f068a27446398e66a3970f1c1e280908233473c50380130022003c4ba89b91ada1f8c4e38c930a1a418c1c681190852152466780e514360d141a3822f087e0f1c04841198a7e281c019802f005a11b423785090a02162408c8a130252039407b91cb0d2a02442e48a2b0f02494e1e2882c999f35b46188a17071a152466a80e5199d399e0098011001e039407d8e6712ed49460dd810ca3a703dc04850639ada004c008800f12ea26e43f389cf189a272463e8c77239e281c8318a2323a61b944ff524d98fa30744fa89ed0046149c29587d51f6212a47f68d34a3a730c450b89f513da004c0088023001e07f4365897310c63014208840f22ca0c241838b75109640c419683a9075621c2818cc31142e103c20881fd13ea27b401180d123da40c414a8244a2cb30c450b81fd13ea27b401183291f1a034481850639ada004c008800f12ea26e43f389c71926273c62689c918fa31dc6188a17239e281c1c6879d20c6255437481fd05de38dc4f5823f133e24fc109865d06860f1c1e280910f0a4942831c79d1ada004c008800f12ea26e43f389c71926273c5cd91cf140e0e34831897322ca494c1a18c31142e1904007821304461a6c653874d145620b42e481a7239602442fd8a58a2cb004c00780110f3a418c4b989d310c2273c5cd8c31142e019c017802d00620ecc890824f04260d046538a2b0792280c182839f22920f844fd81ad1da5418e1c68067005a00c4926497592ea284c41e85810fe925d6305906312ea28ac00791cf140e0e340828cbf068a20bc3fa856f14b220a265fc3b30792237450149758022003c00991cf140e0e344ba87f50fe632fc4bb9165068a0d1c37386cf248545960dd80d11ada004c008800f01ca043444a8c930d2a15bc4df4cbf997e25d6305897520c727ec2c38065005e00b469d4975a0c6282c2e691cf140e14340098011001e20ec0108d6d01a206ec6f185a112ea18748b2810d227a1a528b2c4ef0b9a35b46188a17071a00cc01680e501d20d141a383b3042645944848ca11bce1514653842914361b3c2365165837627b40118f0307ca0ea4659c2e711cd25d68e78a0720c6282c2e68011001e004c6188a171bc616840dd80d1107600846b6838d13ea27b4011896d12d225d46e888991822218408680e501d20d141d98f0307ca32cc1d482e72035418e0098011001e20ec01091cf140e35b46188a17071a418c4bb80d10376474c4b689751132379c430810d01ca0d141a383b304260f9465382ef143645944ff51d38026003c008906312ee06ec8e78a0701a220ec0108c31142e00cc016925923a61874277856f08e611ac367842912e632b43ab8988a3a70e3400780110026473c503893d0fb6167483189770376034441d8d6d0b9216542c9925b1136242c08690c301ca24fc1a2855f029e0f148e9525b8026003c0088021173615bc6188a170026004400787f70aae10a43528cad12e549666b68c31142e00cc01680130022003c30c861f0b9213bc2b7847308d61564367842901ca25cc0868fcd1959495e1dd83bd16f549564188828a47f35b43f34119871a019408c81c503360d12831c57320c547c600891f1247d35b6008800f002635b41a789549adb0d4c513834d0dce30ec1a68d6ca2cb00b401886d122c9494e1c68344a4a30e341a386bf01ca10a42248a0b249f14342a4524d844e3a74890824ea497164c924c4eb0e15491e3c485f7105949060c381891029448616782fc9f7320b43dc882898f303ec2b68c7896730f3c59c4d45838618ea618c033006235145138c3114461cf45dc4c318026003c0088d45144e3ee44b99121143e00cc018879d0e9e49043488715248e30ec6185247806200cc92086910e2a448450f8013001e00446a28a271f7225cc3a78365186325541778c310f514916430894a9863004400780131a8a289c1a78fb918620ecc8908a1f12e61d3c4d589b718222184887893f0792204c515524385b208c27dcc03300623ee2618c79d2242287c6a28a270066) (ReplayFast.packedGroup 6 0x31dc6188a170cee0e347e180d320c62442032c65d0f0e477a017c02f00ca286a048c783104d019632e92308047003c009801100464732019c19f020500b63668ca4804703446188a17020a00bc50d80311ada00cc01680130022003c01183a900ce23c463e8b8d1c82313448389c9021225541b582e913aa284c2c086cf08e613bc28487c10041008e0688c31142e35b44fa8023012207f4032894712962e3447a8329065a1f4c1d58159186219dc50b4065805e286c068809100620414119836b02320194293411980260044007850d0fde26fa032cd6d01a230c450b809103fa0e3444b8031020a08cc1b5802f143627d44f680230822103c3678119065223c45c687ef141634b42ce80651a6a27dc2c087ed142606ec08680e716ea200c32387150ce927de0688c31142e35b404881fd005e286c018810504660dac208840f0d9e046419488f1171a0e344d688cf006600b423984ef0f82322451147c19862285c0fe802f143635b40098011001e0bbc71b87af047e267c3a6821320b901966b680d11862285c04881fd071a241c018810504660dac0178a1b0026004400783ab036a1f0403283e68fdf1b3c019802d088215bc23747c18b42284c2c08c88823327d401187d50232149469a85a114261eee41e89f6871b30c450b89f50046307463e8329065a1f541d5852702b310446684091805e286c6b689ff021227244e88c73012104260098011001e00c41b2923f137102464ff80d11862285c4fa8033005a004c0088023001e307463e810906523fb40fb81590822103c5bc809110ce1b4c4df804b0882044c23781bb0ad2284a0accc1d18ee30c450b8527249a3b92017c0311ada30c450b80130022003c017823306ca0d8c4dc89770fbe27244e88c1d18fa31cc8e78a0701a2019c0848329001e004c0088031005e0d944dc836312ee473c5038c31142e35b411987df139230744e88c7318fa034403381091fda31dc32089f513da008c0fb901f02b2493433941599862285c4fa802308222de442a886712ba012c08981bb0b4504260688c31142e27d401187d50a4e1044207811910ca34d402581b5022502464fa89ed004634d45bc8b7510ce039c6cf4067875207fc196406585de0082017c02f1416004c008800f12aa00cc016806514260e3428c850d02b202444dc87df1392271c4e88c77192625c403389770b1206ec08485451d621872084c013001e00446188955005e282c1c6809113721f7c0ac89c918ee019c4bb851900ca16245098693006600b42e485cd14560424214846b08de1ba43e087bb104902460178a0b071a14340328a13002600440078955006235b41b3897701a206ec048894f12d61fbc2e68a2b197e20bc8da47ef806200cc01685450c3a10a4277846b0fde11b21c6c00f002600448e64065802600440078065127905660188d6d0026004400788cf189a273c3f38a2706ce25dc068809080cf30c450b80130022003c4aa8641006235b41b389b90fbe475c0fe89c9180a31f41c640659862285c0098011001e255432080311ada019c503806506ce26e43ef91d703fa27244e78c7718fa0244626815918091bb617481fb047d04260178a0b0a1a30c450b80130022003c4aa86410fbe273c5cd89c719262fa44e48c7713a235b44fa89ed0046152466a869901d2039c10b8fa5168e103c45489150ce61274376847c80cb00c41b585811ada004c008800f12aa25dc0688091135a00c41b5802f0d26042401082ef00ca13bc3d7874d0eae28ac2f18b6680cb0194019802d002611cc23587eb08963c440468d44821300cc0168509233d019e2d38108805f00c46b691c100ce28ac0178a130bbe31e4009800f002225dc4aa8c31142e0dac8d2856b140e155c06884290122261c6569209144500be0338a2b002600440078955006235b4019802d005e1d5c5118a03144e0d9c8d28977140e06ec0688091112e25ac733856f0ab23ba48cf4a039862285c0098011001e25540fe8641006235b43ee87df23ae0dac4e489cf1a2e31dc63e8c4d140e30141c6c09102b3129c207903102324592017c1592382280c2f891cb00ca182c8d080311ada00bc016838d01f615c40954a0382b200c450191cb066e10f42af4a03806235b4806838d8022003c0098c31142e2554320838d12ee0dac8d28a0701a2024444b89871cce361434d40919862285c0fe8c7718fa218c602832d06520a6c1d5906280cf47040ac80130022003c3498d6d071a019c1e485f3199e20a441691f1069603ec4bb883314263b14501839d16aa0b5c048924704fd3b166b6890918d21f9c4178a2682b347040098011001e05644aa4a03802600440078955037627541f082ef0766288c66791c3105905665018d6d1862285c4f58c7d13921f9c5138013001e00441cf91a5140e15bc018836712ee241c4788b9b13ea27b40118ec514563a140ac4ec59862285c32085f30aae156421483371d8a1a628e9c39f060a21ea831cc31142e27d401184a719a3103c08c8d34999f0e34008808b020248d261dc10106952ce62ea8cba92eb328434a46318ec2204a08cc9ed00460c24034c30716e900c60098011001e25d44dc9063023230ec4aa8d6d0fce273c72089d310c2271c64991cf140e0e340188a2b19a2282c28680690852152466780e514360d1421f8b3880d3)) (q (ReplayFast.packedGroup 6 0x271c64989c918ee190405180a10a96386473e874d0eae10246e18a90a2ab19048aa86770d26203429f81fd14da39743728840a413324c6088a2d012627cc2a2854b0d3e43fc28a8513058a1dac651884b032221f28e7d1cf223543663ef89c71926203429f807f0106181c8f890d90a6d47de2ca8ccaa1b30414040807f0106436466551f1810201fc0418a750a1a151473e8d1323d3164c66551d98cee1f4c19451cf8fbe1f744e78b9b139231dc32080a3013a20fc5488cad085239f420484710cee07dc4e38c11139e2e6c3498669145a028c04f8093020e20fc31a8a910dd217243ab8ca7195a08cc40c8a0708620eec42646e38dc60d943f951cd8e2e1bc28e5c34724860d128e4d07506f1470e13d8710a3831734408854509aa10d28dfc27907260b743865125857244928ddcbd1192643fc2a2854b0ed61f442898515237543fe5e88c9321fd46d62b28532a36712fc0be80709a0f46942e08d0718ea46b61d68804a34b201c40183af18e9466e4be88ef22f619da8b3c5090aea18ca8b2c2250d71456e21d86baa263204c630924105762d1a33dc02b005219ea88ac6b90d6e10ec1168044a1cf19b48bd506f8fc22e846b25063a35a165282ec0d31fe227a46da504194d2005c00c801512ed40c627b859f1405409657c8f791595407e4148a59069534be413806100be34ba50dc83314353fae1f083e705723f0e1768b7a9ec30fac8734f298e2a1e84793c809073a0f9a007c00f23353c7600791309e2b003c8ad4c49801e312239ac00f0e693bb60078eec99af003c66b4f13801e445274ac00f1d293ba600790409db3003c8374ec5801e4092758c00f1fd5342e0078d0a9d4b003c78e4e89801e3c9a043c00f010d29960078a649463003c5184085801e0212020c00f0081022600780888087003c0214e67801e3c4a022c00f008928e60078a389b9f003c7944d9f801e3a22683c00f1a0d36160078ea48e5f003c3974d11801e3442684c00f1a1131d60078c74970b003c5c24bc7801e2f1a038c00f00e12dfe0078b7e96a7003c5a94b83801e2e0a6a2ca2d012627cc67ac0d10376004c0338113207a2906433804a944f17cc6654a1b8146027c6e740038b32000c2cd485182fa05c41cb4627a36636d2304c00f008a00fc4998a1b0e2a46fc30489651a8a21442bd89b90c4e00843ef89c918ee290429d846d0d521efc4034627801e18244b2804510a235142bd89b914361c5401f8a270fbe272463b8a4108da12e431348519a8a15ec0078d450c1246fc50d893310a2201c230853b0d5205e45a98cf49adb14ec68bc17901bd21460078041008a21445ee89be90a3003c6a289b90c12259450d8d170c4a26ec2e487df13a621844e48c77237e1c5428c87d9125e240c29f8a65103a28e44b98641179e15f4230867312ee14ec0dd8c8b06be231c252885102ae037a6a2c00f0c1225948df8a1b008a00fc49985370a66102425e8d4518ea2d4c0108cf5133e201c31384711ada26e46778d649adb003c0428041007e20f43f581c5025e037a6a2c00f143646fc29984bd0c12102429b89650e2a011401f80dd02f225dc403862708e21ef40108d4513062e3443089cf0fbe26e4417883d0dce26944dd895505de47a48534d458ce63f9432089550da625ca313c00f0c12259450d80890f7e142c41e86291a2e26e2304c00f0112286c3998747092624cc62491bf00820114313860917ba108c2ba853b1e2a05b42cc4609801e022450d87330e8e124c4998c49237e0214789853702da05e42cc88071e2a20cc3044627801e46fc50d874701121ccc24986269a2f003c8df8a1b0e2a0224499893d0b2a164c259849316a605b429d853719de290600787d90086011420484610ce61aec9074a27801e19a43ce91bf1436010c043803f1266201c1ce82af19ea2d4c5c1820f148205e449f8a270a763fa4230825312a933d6157874b1d32334620f8ccf8a6614ec2be80de997f15f40954a1ba37e286c49e4c31895e12425b5c2a123ed290615382fc944f14dc7b08c309437003c4018809143600843ec8085144e172452089ff107a18944d289b9226e282c8f48c31187e2062520c00f010a2024513880314362dac417882113721f7c4e48c7d186214ec29b800f060626e43ef89c918fa0e741a9832503e2274c43089bb008600fc520857d12ee0dac0dd846107ce0b841294c31873a0c0c0618353064d2dae00780850112210430385651e25286e0078085008201140448a1b137646fc40188091b3220ec1ce89a5137247a449e8a270c0e33d44bb8a2b86be4722513c595175e288e0b78152943f1d3435f4a1b8b7635f250bc29f04f9282e0078a0a942713248b34a0b8e9a1d5c51c8972940f175c1de88189407173430a49ff9066200a4fdc411081e2daa4fbc5b110123b6429d49f5858648324f6cbe9085e11f445447c18c820464084838d0f811fbe2a484d30a8d04265e789c502111f067d28b47047e0a545bc438d842e404c34d415981d2151c0c4810c823307ec084c1f516d900c6286852703fa004c2078329065a1f4c18491ff0cea212c14d8870805f14344884023801e010c0208303060a251449f401383ee0c1c19440118b023d5a007cc31142e004c008800f1ada00c401189fb06ce0d8c4dc895503fa1f9c4e4802f143e190c8eb871f239a) (q (ReplayFast.packedGroup 6 0x24243598a950c7e028c04e85710fbe29a44e7835f03762e6c1f08699073a10a4404868308d944a603180830cae19642498a8d1a46371a6e1c37114f2195c5468dc310662a646e385691b99370e8948dc322a9482632a8659010614fc2258a7d0d662a54051809d0fbe272460e846d0812108c6e58a74a3ef028c050808101061cf43e487cf10621e6a53eca7d0dae2a42726c0630106195c32c84931b322a646918e4d102129f63598a950caa2a2466f87df139e2e6c4e48c1d135e196c32c8933014a195c54686690c7e28b44f9874f0d32473c1b88a7d0b5610bc2d88a8114ea372c36f904b082a29b448c902d16e9473e8e786df14d9473e33e8809073a18fc32a8a890d662a5466f87df139e2e6c32b8a8d0e9e1a6c10986991212196c32c8933014a1f64516809313e640b410b82ef06ba0f9c1ef8187076646741a580ff14f1467e0a88398a22324cc7a1c0bd23ed39c624991e89caf027c04e834d01e604a20edca2d012627cc4388d351096235c183826903b5394e07f855e9c9b195432b8e569c5f1f7c54a4e1599c237ba6c8c5df1995359e0ae911109f5337e3598cdf15292e2e3ef89c918ee3872359c0a3013a020c1c886b317162a1432a86590ade160436d844b08da1a0c6c88d671e1536465c58a850cae1964041839100c6124c040807f23d133062e491e897171acc2bd8d9119822a4433486b301460274031909f0ade1b845c54d9199822a4435983910c7e020c031865d0cbe1b24546884917b638542498d9115321d3433a89791822348c4084b8b9716100c2364d558e0a164a660c6b30c7e3304717865d0ade3552717ca8d109238ba6aaccc10cc62a2433486b3072215ec5c586e70fd229b47a18862998319a43598391145a024c4f98981130630a447a857b14ea15bc2c3858114f229a4540850d1a5a03442d085271a321974332866312662e2c05286e70fd227ec536880706aa31be1ce832c8dfb161c2bd80e28d670e4405180a1013a01847388a750a6e030c8cf8a9118de2a1437e865d0cc21b3c5178a8d08e20d3410786b31aaa094c5368e3703fa330237ec3911ce229d429983ff18de2a148cf8a910a6e030c20486fd014602745448e4d0cca24cc06c8a69105e2a646e68def13c225f44778de706a2476465681fd1ca539366378a890dfa2a346fb90d9233e2a443a78c6f150a1c5c1c880a3013a37346e389e113c6379c7208e4d1baa394e2148e52a33f20ec37e4e7181460274031851918de427c738919f152138c60dd8e30a2ab17246f78a989ce3018c28c8c6f213e2a1437e83911ce243664178a989ce337347388b9b13c637ba84fc3ff084d39c6051809d08e611ac3528429195a2a226f7ce7110213736040807f0106018c2e490d914f2155c2ac8d230806332c24985950cca02f44994c6f8cae195437e80a301420274040808318de2a4441a86d50f361f24341919e9a5f05442cc4c6f8dfa1b6c3fb8657151a19545448659072218fc051809d010620f44178a8115320d9453682ef08e611c43418429089620246c7853f073a263c43089d51a791bf63f886db0fea0d343f88391150a201c401839d0e2a1bf453a85372306030c4c186e711ea37c453646fd950a1fc46378a910722200c38a86fd15320184031874b0cba2a2433180a3013a146421386e708d629b42148863188e32b237ec7f11b9a0e44403880300c21e7403187f10cfa1d2c37e8d2e9ba7262c53c8e3b1ba62a1250dca1b1995370e53c85e92251355603086610caa083c32e8107150a18fc1ce80a1013a018c40388090e2a1d2c41d87bd152a0d4c8eb8d5514d92fce183909e8a6b030c29a485b87162022356cdc3151228b4051809d13e62fcc542810721b2455436986cb0fbe29b454889c9138e31dc64986ad0a96151c42d84290fa21454289875d08d610d420489230cee07d46ad46ad9b862a245f991550fbe271c60889c918fa31dc3698a6d013e027407286ad069a0d846f746ad81ca2a2408390d9150a473c534809d013e04ac06186d314da028c356846b081207f48ec51cf81ca2a2408390d9150a028c04e80e901ce1ab48e7846a8d5b1ab421d8c011b720d2a8e7c6cb15221b4c5368409102228b404989f30ebe1d745a3890f1c3945566e18bf3020e43645428a89145a028c050809d012627cc238847308520fec2048e3f0fc627244e38c771822324c2a2854b0fa2145428980e5102220543a683b3058e0644600834b044e29b433986770e2a07d43e48d5b15221d745a350d98146027c2e485cd0c6a2a0271fc0a1013e02741a68daf14d204bc09880b7126608b412b835714d92fce6e18a890146027c04e86c517e611c42398a750852102428690d9129e244c60e89d10a4e1f8c061834d1b5e38fa86cc50d1b862a24051809f013a15142a485c90b9a039454086350b3a148c60e89c90fc60d340978daf14d1370e051809d21b21f7c4e38c111926370c8aa8a750a1a151421484710dae362c5484dc3820e370a8aac6930a7e397436b8423152239f43ab90fea1b31734540807f0102020c665809f0b92028c2d586349b872a148e78a810b9a2a148e78a810fbe271c64989cf1736272463e8c770a7e2034041807f0c0e190404f809d0fba436453491f122aa14dc0618dc301ca04bc1a68013241239f4204867703fa0d8c5364dc38fbe) (ReplayFast.packedGroup 6 0x28c050809313e61d3426b85dd00b21c842548a910a461f246cc883f0dca144454c8a8114da174c3b681f51ef5177626b87150d662a543ef89d310c227444b889cf17361724124853f0c7e28b40498e3d0d3e10a42ab85711bde29a44b08189168e1db42ee410b94fa2a143598a9509e229d43ef89d310c227444b889cf17361724124853f0c7e34c46d58411081e042c34f869b0852134c21985571bde248a085ca7d0c7e1acc54a8a851b561c542788a751a62103c2088dc30fbe274c43089d112e231cc4e78b9b0b92092429f8a2d012627cc71e86990852134c2198557124e24942b8856910d629a4540818910fa086410b800d0096031c0dd810a831329f40838809073a1acc54a819503120d7c1f04e3d94fa041c1628e3d032a062471f8a991b9a174c2b48a809c7f29f4083871510120e746cc8a910f420f8a71ec4d714fa041c29f8a2d01262d1c43989631bde37342ee4def94fa041c38a8809073a1acc54a85710ad229a45408def1522366454c880f06be42526f7c4f114ea29f4542809313e61e7c3918fd523c22de26e1ca7d150a1acc54a87df139e2e6c4e48c1d18ee1724124853f0c7e28b405180a1012603940c985590abe10a420184590d321a7c2b885690e9a135c1628a69150221f44488dc31b561c543e480f11522029467386651265370e10984f114ea1acc54a8a7d150a28b4050809d012627cc0f881cb04a629b41b08fc68493020c34989f714fa2a143598a9509e229d453c87df138e324c4e48c770a1a018c84f810701460274040807f08da11ac12480e50a8e17246e18a9119ce199433191109b8729f454286b3152a1f7c4e48c77020e370c40187150e5a21245e74dc3906220fc54c85cd1501347653e8a850d2618fc040821303d21a6c118874d0dca0d04548882d194e2a624fbc403089509263598a9506a629e412489f714fa041c38a8809073a2a143598a9509e229d43ef89d310c2272463e850d0fb218fc516809313e63474698832d0822103c8b880d30196212c1a588710766355614a83de9a3b29f454286b3152a13c453a87df138e324c4e78b9b139230744e8850d0c7e28b404989f3109219c414c81f70dd6372c29384a901a6032c4f6c8711a6a212c49489ec93ef29f454286b3152a1f7c4e988611392307463b87d90c7e19cc5e7834b14fa2a1442486650cc624cc0528a79076613c453a8a7d150a28b404989f3240227ea297c833100d092631f8a7d150a1acc54a84f114ea1f7c4e78b9b13a621844e48c1d18ee1a4c08387d9145a024c04089f3042607a434d82310dca0924548834519ce0ecc3318933240202942978bcf13f619ca297c7150f4220241ce83de89e31acc54a8a7d150a041c3ec863f01460274297840907fe27dc29b80c309e2199449980b701b229a41ac87e1139231dc63e86730cee1c540fe880914da0e74193830514e234742388bdd14f21ab454c83c91a4f0d2c12483449a3b29f4542810713ee14dc29783ff09e21994499863f0d662a5432e8a890812036453483590fc2272463b867703fa29b4030820f01420274214845119aa084c12944f1951a27dc53e852f08122a14051809d1a4e29e42788471085211045448d1d15221d3c38b88469a3b1acc54a89f7014602742388441151210a46aa8b9b139e34726aac63f014602846c7869915321d3441887cc89e3349c53c8a8d14fa041c4fb85370a5e0ffc20486b3152a11445ee80b70c4624cc0f181e909e21b945368d55171a273c7b24d558a5e102453e8a850c7e3872693ca8d13ee14bc1ff84090d662a5453e8a85020e18fc3568a991aaa370c33381e303d213c46cc87151a4d13c653e8a850d662a54050809d15221ba4278906e9b87355453e8a850d662a5429784090fbe1b2c4e48a9118ee35926aac6b3152a27dc3568a990a7e29f429783ff08122a1472e8bdb1c7e41bc54849f794fa14bc20486b3152a2a1431f89f7109234c63ef8ba10ced27de3598a9514fa14bc2b18a790aea2a042308409150a041c31f80a30142020403f80830fbe27244e38c77182219cc38a89f71532181c2e68def1522332c6aa87c893ef29f40838a850d662a5432e8a890a5e102431f87df139231dc339871510120e7433b81f113a621844e78b9b0afa29a42ba8a8108c2028404e8dd915220d7c0dd8f2907ce1a6c17782131a6114be03f80810106332c53e81070a762a14299852f0cca198c49980d914d21acc54a83590fbe274c43089c918fa02e43ec85950b321c0438489f7100620241828625073a29c4540839b19bf0ecc7814a7d80c6020c32b86590926020403f8a7d0b3a47a453e859d19be27846e1867d1c9a473c5484dc38caa19640418dc30896172453e859d19be278403186570926196c49980a3013a01fc030805f23ee2a446f78a9908da1a0c40489ff0c0216640a883b09b87172466f89e10caa195c040807f010638f48fb8dc29c7b172453e859d19be2784040807f010619f47268dc3952237bc513ca27153129f666f89e10caa195c53e91f7152248241b89129153229e4040807f0106289c9048a790caa2a2432b8a8d14fa47dc548874f0d662a5432d8659126618fc6e185570ab210a407a869914d22e6c4e78d249b87337c4f086550cae29f48fb8a9124120dc46e18a8122522a6471e882d076629e45448a8d0e9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeec1de8b468c470eec3b688128ac30fac2a441618992135c3d3410b821620f454a8833013e350405186230b9218d40b0856914f1058604f8d410146042c41e8a951066188c2e486351c22042c04f8d41014620f454a88330c46172431a8583021620f454a8083010201fc41f88330c46332c2b08a1b0d66027c6a080a30b9218d454287df06a60e744e88c73139231f460e8a2d012627cc534916301a208f4196816113f52fee8f18dfe9437042c41e8a95013e35040518833107e188c2e4863500fe02040418ccb0ac22a1438a858314d20d7c3ef89c918fa286c6d587d31bfd286e085883d152a027c6a080a3106620fc31185c90c6a01fc040808319961584542858314d20d7c28687df139227446398c1d145a024c4f980d10a4e19bc017830913f60c740b0c1611ac1261624785928217446c6c88a9502160d7c4c2410b8146027c6a08639010201fc0418a1b17f6042a50dcd91152a286c54c8d590146027c6a086390b921cf43998a91151a2ff46e34bfb9b222a54542911b17f637bc708c57514e937be6c88a950fc61434051809f1a8218e42e4911b1926151c403839d02c3274463989c918fa30742868a2d012627cc2c18a6901ce03446968527065a004c20789fb03fa356c0b088671b9b012c0894b3b8d8e2cea6e1ce1107bd370617783e69b23160488d4a1b9a82020403f8083143535666a088028d6735044044561813e350405186230b9218d454c81090d6629d42bc85950ac229a409985931a4a27244e388f91822356439990a1091e0e746c8874d101e1c3412d838b06fa29c26c8ca990212020403f80831c7229c41c281510716040c499870d1d361e626acc59300be020c031886f092614ec00e80de8d67188c54c8a910d6635626c6c4750b25356654687511a47042468ec7df138e304453ece391ad51ace6a090a1073a1ccc04f80a30b9218d408483530fc2272460e8c7d0d6626162c18a688c472a6412486228d67034411e90070659188e6718a988bbb29c4278c30f06c304243ed424982120ee46b5410b9b2229e2084c10b02122a240318a7d09e2427c051809d08e61a94235410b80c6020c0848a890cba197c2498a7d020e0924691810a84930424544865d14fa2a1442486b3152a18fc6d58109151219745468a7d020e2a1438a87171afa2a42085c10b14d229f40848a890cba3c1c1b085dd204e1acc54a8a7d02122a2432e8f07021629a41248a9106c21f8c4e38c9300c613c484f8a750146027453c850d0d9637042a245dd82122a2431184f114ea1acc54a80e501ea450c53c436182122a2472b862284930424544865d14fa2a144248a8d0d662a5431f81898e2e36aa085c109151219740318a7d09e2427c54286b3152a028c04e81050b1211046ac846d14da1b2c1b08a910fce2e84673410994fa041c3598a9502161f7c4e889d312e221842ee8a81130a2a640848715101236641ce8a91031229a40dd835f144d06260c485710491289e914861c821317745408a7d150a1acc54a84f114ea06243ef89d310c227444b88c73139231dc08582490c7e28b404989f30ce62f3c208840f109215c4332866314d224cc0528ff103760d7c6458109118e1484438811310d2012a4c2ca7d150a1acc54a84f114ea06243ef810b0bba2a044e9886113a225c463989c918ee092431f8a2d012627cc7f8857114d206ec1af8c8b0b3e26143398bcf081e148442488c7022619943318871126621a40528109009526163598a950312092453e810709e229d43ef89c71822042c2ee8a8113a225c47f8857114d20d7c0dd89d310c228b404989f30e2a20241ce83e107ce0eec1de82951e6917760c485690491062608582490d662a540c485dd1502446c2f4883f15323854548423d86b24524068823c8bbb1acc54a84f114fa1f7c4e9886113a225c44e78b9b139231f460e818902160924031909f020e1f6431f80a3013a11ac21485550d3e084c2ee8809130a0d1c534839d0fb20d340dd8d5f07c126161ce84f114ea29f45428a2d013e0274049805f13e604bc095834d018636340708ff1064e02943ea89fb0a4d177631f8a7d0d662a5427887df139e2e6c031909f0146027423584290d3e1a640c4840308e60924040807f010617743328a8d0ec2289a2eeca7d150a1acc54a84f114ea1f7c4e48c770e2a2f3c0e5863f0ce6103c1628693145a27cc33389330e5a02943748d5b046648ba0c4c2490aae1564201818914fa041c040807f0106018c49986651ce1062653e8107010201fc0418f42821729f454286b3152a13c453a87df139e2e6c4e48c770b92092431f810b03e21774339840f130a347442481890cca198c0e589330d3e10a47294d1d8e9a13c453e85c904921acc3498063213e041c05180a1013a11cc6e6855915323474412882d10621ba419b824e8313273c5cd898509ae274c43085c9049214fc53e8a85020e18fc5168093010201fc4f980830ae2212453486650cc624cc0528d5b1096248c219869f058a21f40c48ccb0e02164a4c2c5c9049214fc53e8a850c7e28b44f986990d3610a426984330396155c49188491ab6199433180a5126517760858a7d150a1acc54a87df139e2e6c2e482490c7e177434c84290abe155c4c288488bbb29f408387151006042c14c8a850ce21acc54a84f114ea1f7c4e48c1d145a) (ReplayFast.packedGroup 6 0x41c6dd80d1047a19c4196406382162a040508a890fbe272463e8a7500c627446398c1d0526218c6a2429394ea042c54080a10fbe274463989c918fa30743ee86690f3a0424051809d0e2a1c5c546870b1a2611b437482331a89018e53a80a115121f7c4e38c93139e2e6c0b18a990cd2041c32081090106018c214869f0d320b143ac874f151a076c21c81b10e2a1c3438584910be624ca0d8c0a11512042c54087df139231f4068801313a231cc60e8a2d012627cc4318bcf03fe40f47c48867036237320edca790a1a10a4040807f010629e4225854508023302050c1db152a37240b18a9901421e0c08481db152a1b3c35b84291c262a447028a791bb6188453a8cf306aa07f414987d30cea260c46a91a685271434068832911d6324c2a285c916cd076e0b18a9901421e0c375862114ea03440858a8119e6041433487dd06b213c436986cb14da2a440fe87e31392273c4e98c77183a31f462690a323b20cb46ff823f081e0a4c3e987d5060a0c2417285250b42076a278c10b0212028c04e80630d6e326421d8589084e11ca050c62114ea03440b18a9901460274546864309e22a541ac80a114da1b4c5ed8a910fc61c5c4e48c770ce6339c72d44f18cd2028c04e80631c0a1b3c53c8d1909e211ca050c355014118867838a951e4a2a34310835f044e29b4050cc0b03fa190c0b18a990146028471b867515221c543bc86cb0f913c963348107020a017c792801d082e037c29d4f2598022e22783c16315323b96367857b105e1fc26e4cdc914d93afe2998f070a75384e41a8e12926724cc2ca4e5d8c8e072c33a4ddb82c62a6438a8dda9abb357410d4d2982162a041d983c9217229c2679c2130c43397454a8d291cba2a543f189c918ee3afc0848163153233cc54880a3013a1afc3c18a8d19ce18846b24ebf821210ec5d64e5d8212058c54c8cf3152237243678a6d0d720bbc3a68783151a1c5c3d489af12fa38da72dc40908e50626321818899e71de46794e2789ea1d748c54d739392190463b86729a7b3b9429144f188e20fec21342498fda0d120b1c4f102c641146e48e5b1511058e0858a8102c629e42e68a9504922a243ef89d112e213c43b5876d0eae2a443a68761151a3f0c4e78c4d138e324c3568d3d1ae618746088e27077a328a713ca2d01263afa6b9c10b150228b404989f3037206ec0d9887d10f2224469a80b10d2e1b94536835d0dd934f63ef89d112e2042c54090b7037629a42be8a750a1a167c42cc41119b1058e0858a81152a092454487df13a225c44e48c770c82216453481bb1c4e19cc0b184a51e7d058e0858a81152a092454487df13a6218442c8a6906be06ec4e48c771c4e2f3c46389d118e613c43b6876b0eae28b404989f31a7a174c407807d10f20f941f088e91a6a0bc40b18d729a7b0924544810b15022a543ef885914d227444b884f10eda1dac3ab8a2d012634f45ab81bb20f134f654a87df138e304469e4e2782162a0454a824915121f7c4e8897110b229a40dd835f13a621844e38c1109e21d5c3b6876b0ec228b40498b4b1a3a1c944ce8d3d10f1347614a829b07cd2d2e25484a30c3d2166278824915121d843ab8a9501f615c442c87df139231f463b8641013e027404989f3025604bc061836300ce29b40fe91d7180a0cb4359c4a707563eca124c6b314f22a5468e87df138e304412488150b922d2a70ec29305e136b607f80c09a3b1acc53c8d1d152934f60858a810782177268ec10b150213c43a687df13a621844e78c4d139230740848a2d012627cc2208c992002158c2b886bf0da62a4453a8a69042629b43ae875f06be0bbc85386ed047e0ef482746b382162a0454a84f10fbe274c43089d112e2272463b8a2d012627cc29f85cd0d5a3474548875d0ebe34f408281bb06be322c2c4861d0a3213dc3d1879f07ce0f940b383bd0d663c9448d82971d3d34f6356810b15021734278874d0fbe27444b889c71926273c6268109012627cc534857d14ea14347f890310a8a10a435b86bf0da6084c536835d05de1bb41218b791a47219c0244d1d952a1ab4278874d101a347436690269a3b2a5405180a10f923f0c38a8a8d109236b24edce2702162a0402f830f062629c406f83b911ba276c53a4a7d8c821a6a278c24902162a0468e8a890c82348c54a84f114f2173440c89e113ca25f46e8889911a223bc6508de712e21a642148431085e042c406808300fe181c53c8a890c82028c04e8a7d14ea15ec72e846b0dce102470e8a6c94fb042c54085cd072219a4516809313e6146428686951fe247c42c38a691bc60d446a080e70b3e1f046a244f19a462a5429f8d3d14fa279c43084f102162a048618a709a3b042484a8a6d1b92347454a509584664116406902786c2042c187828914e129f60848a7ca00f1c8c69a4fc793c232847fa4e5b8eae2a4441d8e5a9a731d4469c8dd4926701fc02f8933003609ec0a9493381020184499815104f93f0e05180a10e5a1f227a1c72d100536be05d87da9a5334a46d74f358766154a738c7990e19395e40a81910a8d393604f809d00be04c409780b701c138fe1738fc29c7b0bb43d44e158a1a3362709c0a301421de47094e118d861fca6f7d1c513c136460f2839a9ab344c41f04d4181d2175c2a34c5d89ae411250dcc9318223172359ca2d0126)) (q (ReplayFast.packedGroup 6 0x49420e3c1c5038e05cc026812c99833b3402681c502e604b2647c365073607941184b65879e2d925f7c5fb16d71e244124b658f16209a5aac2dd0f292a662378471096a109a54ac1a517812a4616d805f8006017a546c04300820d2a544c23315011cde38f8736948b0c4c5224793800605b403847918f22023c3c94a8581a23332540c80d17dd0466014811893f700a44fd4a79807a4672002c80d000929d601d8fa494e30d5c8eb4a6d94323eba534c643239928d61a791d2942f0d3c7c64a138e7e454a4edc4eb1e351ab63248d8e8bbb026c5094391807a45a21b8c6611e3d07ae33291c283bf1e0c82141db861e2d52085c2d3206d04260f58b6a8147077c50b40a18cba45aa04fc003002e005400c8972813b33dc0404033817a00ca049c351232d020600180150032005c51c407f958a089c59340618006323a02fc0171d61000e0408a9902162a040018a8500fe1b6c54a86d715221b1454486df14da0bbc1a987e1139e39046b489d310c2017c53489d51a520e741cf8a7116ca202202fc003150a01fc36d8a950dae2a443628a890dbe29b417783530fc2273c7208d690212018402f8a7508460284347801f0415017e0018a8500fe1b6c54a86d715221b1454486df14da0bbc1a987e1139e39046b4810900be11846fd405f80be29e4286851902162a040018a8500fe1b6c54a808115321b5c54886df06a61f844e38c93139e39044e48c1d14da027c04e8e4d0126030c09580e5066e3fd42a491dd1cfa1d342048f410c1a148a049ca790a1a000c54286db152a0d4c36287e1138e324c4e48c1d014602742938db5081216740ed846a80bf000c542807f0db62a5436b8a910d8a2a2436f8a6d05de0d4c3f089cf1c8235a44e48109013e0274030805f1b5e03ec2b88a750256030c070809300361024041c20b0d1d02060858003150a01fc36d8a950dae2a443628a890dbe29b4177808301020d4c3f089cf1c8235a44e38c11101a21043cc88030d5a0dc203fc07f06a60d4454a8cc114d101fe0848d19152a0e446608a69146a2a6403f8a7913b61f6a03fc07f0bb928d668c8a95105e35aa2eec003150a346454a8e4914ea330453480d1146a23ac2ee832c80ff14fc0858a8100062a1468c8a951c762a44041808100fe0e44030805f182235ac4178a991e16362454690a119960ec45d78c8c9ad7042c5408003150a346454a8e3b1522392453a8cc114d203441c88a350fe6201c1b2839d14da0cb45d6c2ef18fa2eb268cca35021233c44e48c7d1a7e35aa2eec39f0bb92eb648389d4946b04240018a8503e21a3420c8bac945b227c4a549f383e2102434846ad80062a140858a810dae2a440848d890d5a2a342308d191469024e63e8c1d02162a04516809313e6149c29587d50b3e16847e583288143000c54280a3013a020c2118daf0afa02826e4c9c7182236226d7c53f06e2000c87d8a849ad31c5468c8e650f51353e18a87da818b03141944d4590de164a69ecee30f4d34660018733150933ce18783c90685339e00d80de9983000c5428c8786ce43d2600c5d119750d8610f824e82c70da43fb4107862e1f6a031c30f1919000e1b080030722018402f830f0762201c001816321b1000e0b18a99190e2a5408387df139231dc4188a9100c629a4084809f013a020403f8083198204c46738ccb0fb63004739848f0005330654a83530fbe272463e810901861f6c1818dde990f2a543ef89c918fa321c538806314d20d8c4f58a6c990f0d3454a81631532041c3ef89c71926273c5cd8c4d139231f460e8c7710622a440318a6902162a045168093010201fc4f9808306c60c3c1e48a6d03fa0bbc71b823f151a084c1a580e5022e03ec08e8a7919963a3c53a90a30a1a3fd401885490b92173c065882d0f062a24320838d042a4672629cc8708d510b62168698981715f429b4bdb84f61c32499cc1d18ee34f2083c669020e0424030805f100e37741d848c3843e0d0a424cc7718fa45f2031c84900c62e344e787df152a260c3348107100e0d441ce88f5126607f44618a6c926704246a78324918706c4424c063171a273c0b18a99105e38ba11bc3e107ce0ae417840a1889611aa031c23700c62a440508a890c82058c54c8669020e376441888030e2a19cc2048ebe846f19a4083810b150229d40318a9102c62a640508a890c82230c54a835f0fca274463989cf173637645468d75014602744998bcf0ce62124204840f08e611ac372842914da1a7c4e281f5046e35a4629493382c62a6438a8d989187058c54c8dd91ba618863708e8680c7058c54c8669020e018c54a882f10061c540508a8910c629b40d8c3650dce1fca031c35f02162a043ef89d310c219a408381b100c606ec794406380c6028454486410ce610243348107020a042402f853b1b5e037a0d8c0630a32042c54080a115121f7c4e78b9b1c82190453e86991fc606c443186730f5239741f582b709e3104c172c9190527230c10d41b182162a040508a890fbe273c7208fe31736190434c8a7d13a621844e8897118e6272463e8669020e28b404989f30e2a1c8c404839d22c648b40dd8a2721263c0c269819522de21f48ce8fb51ac1018e53a80630e9a06c438a829283630284544810b15021f7c4e78b9b14fa39043d387a909ea0adc0d842938fbe272463e8c1d0cd2) (ReplayFast.packedGroup 6 0x4c3e0b68152a61b0a2456c530b88c214da97bd0c525ed4c2655f8f7915a54c1e096812f02e60382982c6490d354c0e5878ad321722aa2980cad71626237455652ff95d2143457c52fd95ce192457252fb95d2313c55652f995961434564507f88c241fa97bd2e3011e023400f801b084e344c036815307a617dc2cb5071a0e22cb297acb1b0ec22c62979cb35158e2e2c59052dfa5be2bca978cb0f0b9a2bd2977cb3315f2173458952ed9efa47da975cb1b13122c62974c8b91636192458c4dc99b921f7a973c65b1bb94b9657d85cd1629476e5958ac3163a476c59852e3a5aa418a96ecd1325b94b864208802a5bf173458652dda5aa166296dc6431a614b663308d4ea5af2bcc57c8d6515ed4b561c28808a5a70ebc0384a0b94161d5c3a880a112e54b461a68346a59f26f488f9040a59b07f41a78240a57f4afc53e52cb8dae32ba964c31707351d9610b87650d3549e600b92789a33192468c52c7a0c621bc2cc52c5a29e14ea961c5b11dd2200c3998c4902de05e4960d0630b3221bc29d52bf981a1f9295ec30d116d4aee4c88894a57324041e152b78caa1b1c35c4f9386ba3e4a95acd1308d94ace35f925d180d477632a91dca56303cc1b552af86260c4430452ada19e0212955ce370e2e3a02954c1a3061e0e6c39882a104fd4a062fe85fb254e08bc94087d906224a1c35f5281845e0d2c940855506e14a9e1898015045e3afa952c04306954a8e1888084a543053c04f529f87560f9a94ec39b25370b4c1a552378f0248da94cc0c3064e3244086529784460d2a94ac3cf07a20062949c22306914a46369843b16994a261b19288a51f1b4c894528d8bda480a941ce530bfa4a0a945c3d101fa0d2a894c78d22514a261e880f706914a1e2238044a50b040492d52839ca617ec00a528198760d2c75f925b24ba49ec0204c3b87a230ea931c4491d1a0f141e39262a4ff2a4435d4b3b8caa2cea93ec92510e149ee22386bea4f3005400c89a4a4ef13ac0d482dd002d033e0da80cea4eb1e1c3c28d6aa4e71dec3be8d6aa4e31f343e282a905f549be4608870a4db17f408086b50abd49ae2478fa49c0b38141c95269888e112400a8044a4cf05d40e152658032005400b89bea4c7446c04086a50abd49861178ec50abd497e43c886500950bf612b8255054a0bf292ec6610cbe010292dc78d0f1e35aa64bcc970c354966387870b03da09f28fec76923f9479628691e50fbd49466bf88270efe35aa926c227068d1f0e3e187bd0561490e2ca85930292121c038523f87be3214192523586ce0d940274eeb875a3baa297c5bb0a5d48c64198c70a4471b9c2bd83650fed18862bd8620a41f0f3c73e4205840a1a324c4c7611312361a904caf90eae2bd28fbc2ef214d09de13b8016a3e316ec4ff51e98c922d0a8f1c78f104d478632490bea0330ee480c48b5916a06f28eec6c50139475e40491d3875e0eb403851cf900e200c1d78c48a39b0eb46cf51c590624552683c83f1a0d269e4098c61134d355614d8d54a3870a5c91151b38fc246966098e38a33b209c41482d709d600528b5d16b0cc619944aa516b8e161c4416b8775200145a606c8c0a8007000c8d94d078006341a8aac0032349003e001800e9e3b000c78e4f1580063c52624c00318911cd600187349ddb000c7764cd78006335a789c0031e253a560018e949dd3000c7744fd780063f5a762c0031d89342e0018d0a9d4b000c7524e8980063a2200bc003002d005600180148033000c00c4d9f8006367a746c0031d1936160018d848e5f000c39746a980061aa2688c0031a2134260018d0898eb000c63a4b8580062e125e2c00317892f1e0018bc6809f000c0274bc180062f02038c00300e12dfe0018b7e96a7000c5a94b8380062e0a8a9c1ff179e0a6c19251498d961dec894c43f0d79446e001805f002a006400b80450d7921161b18844a2231cb438745af800616cc2d78070a1b305dc29b50bf860a35e209ac871026a21f284ac3631f2142061a89162a0f7196432d89b8a0f3000c00c907a92f7000c2fb85f912f541466ad8b79060e285a827c82715220d2a064c935126e24e443c8b7904320324425504780061b3c23684690b0e013a822c00316a61c3281bc00300e22e142418592a04f000c1d783ad070a01c45c284870b2d4006001801921012a5600183470d762a5435c4fcb89ca3f0e2cd8c070b263ed60b88dae986f0f2c1c982d710591cc60d487308ad715ac61b45bd800616e42de80709f5f16bc2cc4fa58e221c2c16b827c9f1b1e247c4c3d11e513cfe17690509e53000c00b8015003224fa792c70b0e1e199416a827c9e43000c39e8ea719ad3c7e001842320b61a243468a49097e0ab40384f1b8fb2069c85f4f0b8d121a44239865b009a082a783c4e108021242771c01f091609fa5f0c6d317c13afe07f834a9d6308147904e7d8f1e20b26d7c19f1b5d39ce0b981c29ccb06a47264e5b8d8a1ae2726c1a10b2939261318f3a9c771dfc4124e2f84b60ac217ac2f50f95384e1b48ef49c0b096c3794dfb8ad6155a6f9c22f0d71377e48889df1035376e0528b749bb312c42494dd395a207f45594dcd8b36164c0b881529b5f02f40a94d8f800620a454a88249ad7000c00a8f149ad319043394d2989b212b42854d19a08e387a67bc1bb1be634aa666c0d106a2))) (q (q (ReplayFast.packedGroup 6 0x4d5c5794a4d84e61c42197c32f149a4e0e1ff8ddca70313b400c535f83524d7a801d00315e54dfe33f87daa6f718c49784a4d949a16c49bd420d862a083299bc017266d4df62f98556a6f72934197934f1a094dbe98a82730e1a1c442468798a6672e147cac3ad1e4b2104774438f871e166a77fc1a51ad528c65c283ad1dd1276e70a89bc8d0f17cc83f432f949a3c9433f86871f2a4c544ed90f1065d276e00f934313b606a400c432f949a11841978f951e4a19fc98a93330b4e16bc9b781a914623bfc27593370c0d4cce5268461065e3e54792867f262a167420484510d8a1b7c36b93790aae4dc49a48e1526662bf29bcc58b0e1613ac3cc536f865e3e54792867f149a4de4298931526de0f4a9bcc40908c2114436f86d726cf16742ab9376865f3e54792867f0d0e29349ad90f1065d4d6e2c588230e150cbe7ca8f250cfe29342ce840920fe4d0c19785a70dbe4c549ad432f949a3e549a18f250cfe4d9c2d985310a5a16bc98a83b307a2071477f87db26c60c4c19790791e5245d401f8131073e28ac8205367a0fe3e54792867f149a1b7c98a859d08124d6e1e887db26c60c441899265200241e44de835d18594d0e00e848f21e53e5679284191f294b3e58b8aed19ee2ac22d6c5ad00e13e5679284231f2a293479286870cfe1674204846121e2118c22886df0dae4b3c2d5935b26ed4b3e0d485e3104217dc3ed83030b6e3ba48d0839d062603841e792f726864b3c83c4f95949a4d9c7ca536195ce4d8457650ad95d62b645968afb164e14346e58649060a45021aacaeb15b22b1455780d106aa0c1485653618c622b927cacf9508463c927cacf250d0e19fc52683b308c243c422886c50dbe1b5c9b085ab0aae3e529bbd34926eb0a249b9cac925f233627cad347263227844f38c6910c233c47ca8ad8a6e32b245408aec985b30b46e55361879e4d849b187da9dff09c400b86651dfd4dbe86481a50342021418980c0a6db15749b5cdaf0b353c9652685b11e494da631f86bf25d14d9e00e83fd21e54d966ca8152a6c70c441898088a6c34d7c437801521e54d7e04681a110de166a792ca4d0976344c2288d05213e00742308e4d1e4a166a9aec08f07a53c9679281a907a616ac0d4808f0c0e4d6e3ed833d0ab54d6657193579c2a2c7a9aac981171a30a44e787df15d6372c57d50f39c9a166a792c5f7252939360b881a102a533be3ab8c14949b293440483ad075e0e14879807098bf1c3c1c78598949b33bc62f867f262a29340d49355100529366778c5f0cfe4c5452683b3130a1b7c36d86d71c9a3c044aa89b9004242841ce8c6799e2319c7c94f019e02005262fccef149a3c947328c5f10064b749aac82107a54b7696e859498bf29346778f251cca023c16e931516821f64043846108a2117c8b48537261e02dc06d859517ba17241e7860718be20f48bc4c5f8a6e02dc06182d9076620241ce8347069a317c988cad9166a3cc418290f7a1ee278262fcc5f228f2b6c3f08305228d3c96689931126a6358c2c989db09d6427c0378f249ac7344c6b1535385ba3cb47924f459bfa18c2677ccef269e3d129a8c01509c634ba9a7c67f1bb94d365c8933d0b254d2e569875715ad4d2656c8a8116694cd656c92d5860a0dea7a2d34925aa0f4c5268cef0cfe3d1420e90cf010d3d1667786db1e894cce5408aca9e8b4ccc2e4934925aa0f4c16c82dd19de19fc1d9933508a21afc9a38ce31e894cd696a8a4d26920f4c677846108a2106499a855aa6674d2496a933307a54c6e00089f8a5ab4c6c96a5349811a21bc988500f860a403a7a2caeb15b22cb457d8b27060a14343248f450c614d1e5768adb165e2bf45948b35268b0c141a986491b4d4d0e095833702614d061448adaa67f2fe450052d599de19fc52687db0b2a164c05f933c99df33bc96a92c6a67b21bc1fe8088a677118474753398b9a44ba99bc5f100320054733533581fe021a999c08f1a894cc605e8102a6172b545688ad920de2b5a677ccef258e068496ed30f261533be96e8ceea65f2c84597864325e54cb62cc81512657399c5325327802a0082990c0411372010c4cf896500420d1c1a6906e99df33bc689931107a6344c5a78d638b3228f600c8015147a109a677cd130b32022c67786cf1b2a288c4044cef8116344c2cc8593263611842e482cf05b20b74047845f08a20ecc2049321264e4ba4677881513c225f463487df163e2cb46b18b3099df2cd46779322a65305bc6d7532788a21afc84f93259c2e2022991cb21165e359459953218f9620fc303855b1b5e05bc404531b9042200a987c0b9261d4b8e2ad8606949b29349718e65262529369718e65002e29343329314949b022c526801b258e4c3c9854a4da5c6293498d865b0d0e4c749908017029e06a42cb886f04f61c3436286d70f314c8618a82d9263f09d40f7531d87960f3400b531b949a4b8c689931b03524c4a98dc597029e4c4e1e28016a0d73d9455b4a4d803e006c526867f084e344c036906b0b2529369718a4d0d0e4c4c4379315002e06a498a8e4d002d4c6640a881325de1d5c978531795b22b2488f8a9ca62b0b7416a870ca627164c0d4801700c20b5418881ee949b007c2138d1300da2934988c1a90342165a526c01b14994bde1e883cf002d4b8e97192f708c2023400d90630a6e) (ReplayFast.packedGroup 6 0x16ac2d8859d08124abc9bb435584ee22cc2d886d70dbe1b1423185ab08c2167433f84090d0e4c245128a9315b22c9c5988ac5162a2bac57d82ef0a1a0c141a7839f06aa372c4a0894b192623d4430897f064e0f9c7bc83a503e6030c06581ad076a29e44a8812aa61316c42ce87df139230743ed8311062626f46e589bea55f1f6c18883131ccd351607b8d6a916709dc6a288031166202277cd2af0fb522ce1ce840908c2114422f84230d8a1b7c36b884126524d24305835326e21f844e988611df24fbc459875727ca4c22459d3ef06a61f844e98861138e30444e78e411392307471c8ab315964be470a8c4f24720bbc5038f4107ce12840de88b30b453be61a987e113a621844e38c93139231f49b88a9714522b6c5998b29158e2bf48148f7919d625fc17783b7076a032c0f983e714f206b477c8544a7fb1d8463d53fb8686045c1a553f7902a4fdc9cb53f980be35ac1a453f78ec24f929fac5df0b254fce6d78594a7e34d8c1a553ef95022b5a9f6ca8115a94fae05e8040a7d30a2456753e787722b629f2c3b915a54f860d393e0a7c74b9459a53e1833e165a814d02915d94f7e0a38594a7bb0d745fe53db81ba14da925c48d249549262469248a7b32b3c2e68acaa7ab3ca47989278a7a305bc73753298bbe1654994855ca7874f442f293c30b294f4624685e10b25351613b867f10124f446a293d4a7af16542cc85f710dd4f563ed831106264cf45118598a7a309dc40488030cfe2d449e885f9103a1f6c9db870d02120c4c04353d386fe0de40c68138a7a32d4413b88090cfe16542c9816f095e01c49df938b27254f3e5678b0f23c22c429e6cabb1b822c4a9e5c7af052a1e9a9dcca9f1f0e2ad29d9cae115e2313c55253a99b822afa133c37f06f60afc1335391956e370457c538ba5461f6a6a2c5f9011a35129b2c015028e4efc038505390aa414a99dd051168d4c465888b77161d49d67aa8a7ea47333ac0b28cd8a30f1ea451ec2ef157909f60408371147109de9ca923904ee118422f880304fa21042f291870b2909f69ca827721aa344c2308e8f011a21bc231845124720cbc2fc93b90b2a1ba40cb819f167e41b213bd39524720cbc51e827d272209dc404880325ba0e7431285c90bc244dc06193af02f2121c0388463054e0aac150933b0dd249d43a68a91049e0d349888c7b228d4cee9ca8277101228f413e92dd1006189489b93af090e17841ce86d32766005400b8f2920f240047f4896484ef28f413e939524720cbc2138d1304ee01b42c985990dd239bc4d9c5e10bbe3c5213eca3d272a48e419789b30dd21184228827d10123a3c40192dd261e05e442083b120c620741509275a76e41143ec8d271ac702dc020427da72a109c689806d0b261664737827d0bee358c3c593a8936728f49ca832f136609dc96e846108a249d49dc8606947b4e549cf8a3d26764c94213533ba74e18944014a3da72a4e7c51e8461274e109c689806d26ca166251eca3d272a48e49704a3da72a4e7c91c832f0bee21bc2cc93af267611442138a3d00da01bc369878f1cde0c041b8938aa7931c2c16b8710a76719743c393b70e1a09b49d98536a7234e442f185930b2a118422f8d130c6a065c96e427d9a0a109c689806d00de166486a8daf1e1a006c2ad8bb50c0e1c3c047827c9e5b1e2c79653c785e609b411182dea78b080c0f753c381161e649d553ad8b26123429b92dd275a4f060458798a77f1e2c136870ca77b053404252a386264a8a9dccec70cba26cc04885f9103a077c38682d3010149d632e89b30aae2fd42fa8d6b24ea1c3435f826d021509de32e89b31a0a109c689806f0e22435413b8fa49e2b3c54998c22306860d2c1b19330a71f20b492c8592a71b177c2ab52e3a74e4e3a92cc4e510dd48e6372938d0d961144230832f272a36647a188090f7220fc92c841f1d1e4ebc9d68179076212347e482a1208a1f649dc8607011648e292cd395084e344c036806f0b26166486a92591e1a02f404792e2a7770d341a453b98ab602dc73353b78cca09dc38653b58cca09c438853ab828605349d58070a5630d2c1a192b100812e865d08c04a76701c413e80db010d4ec62ad87db01fe199402053af8b264e942cc53ad8b2a4b743c980b927573f2404253a99a26358c387859905a636bc1a553a395ee2c449cb8ca2a71b4e546be9395273e1184365938d0dca1144231832f272a4e9c6898599084e01b478680b90036068c6d785c92682156c303808f04620d241a6880923420e749d1812b15b22c545578f311efa3a129d3d2c71d1e4e960d1930ea74717249ca8409084e344c03684950b32068c6d7855b0c0e130c3ef89c713a230444b8881510224e5c9cd876125b62a1c5298a1915ca2afc5698b0f03f63fc47b353a1885e151278ac0151e2a017c1a550af8be217d42ad8a451ad642bc733539f8b264e3c689539d95a22b546e986430ced4e6e1dc8ad0a7331d8471c539787722b529cac5b11a094e4e00a8152a723169c682538f8b264b74046886ea71b0cbc7dc85f90bee1b94204923712f6005c00a9001133e4e1c4b2538b85060b7c9c4c6a70fb54e1e0fe92daa70b4e143ab875116454e16592876116554bee97d8af8a42f0f141879216a6b34d549ac8ae315d235945735359a6aa4b5c9ac8e15165a3594598535795c6)) (q (ReplayFast.packedGroup 6 0x16c44178805104e0e741d682a10e9a43c45b983ff27ae1f6c18186db08c21b9c3fa834d26462bdc57c8af3156e2bd438b887aa6474ba48f992491b9614348a05249956a2b9c9558ae2a3e72b0c57491f31639390e4f48dca92df390c4b74a659f4a0bd41c4858d065e2e142d58a650c060ffc99186e70d9e4de4924932da81e4d02532c3890b1a0cbc53253238db60bd2532c2770716463418b8a649f4b1b8417acfa5265a17cc9bf93f705ea0ffc1fd85c908121064a0a94130b921f7c4e489c718ee304499188110e9a42caa09c5c928261f7ca0ac7cb1669504e4e489c718ee3044a179322a7af17dc2fc91e300314cb61c493d705ea3e942ce840928264d625d0c2d317410bd67d282f5065e0e242c68b8526fe50549fb8bab0b560fec2e4859d0812504c23086cb0dca50649968b34a8331724a0c85c9162e322c59e8ab0a8331024a0c542183662d1a5d5c3ad1755505617a8389170a4f5c7d2858d0b3a0cbca0a42f587122e149bf85f70bf220c422f80190f020bd2a0ac5c908121b2c92490ad0fbe271c608924b15fa3854576541388324dfa9ebc41726fd4dde2c685af24930c3c8c64fa5a6fe0ffc00f83890b162dcc92493c927ae4fdc00c85f9272a4fec7d282a114c24b8c369859d08124dda530ca6110094fee1398b84a72b16c41c4537f871216342ce832f081209dc2309395170a16c49bf838b062e26f44dc8e6728410e2e18a826f07350e261c5801d07fa0ffc404859921aa1f6c1c48a22a7ef17c42fa8018a7cf13ac3cb53d78bc2179400c4fe59daa3f94560532da4960a244f0897d27394c7e9cb93e51b0e2e6c4e78cf127cd492e9fb88109d7b07f455a47cb965a2c7c59887170f9539c65ff821a9973333455447c395ce2c446668aaa841b08343e14ba1859a0ac2106c20d07251f2e5968b1f166232e476a424784d6091c158473189ba13ac3e5467fa1aa492c9e48018871709dc197867f10120e2c5c88593269a2ebc9a78d1308c214dc6ee93fb1a2d0e2e404867f071609dc1978fdb1a5e16641c48803105e1fa43f5883d0fb61cc49954a8d906a35fa398c1e9068519fea098809071609dc1978ebd075e0eb44018071105e1fa441e84af26590e2e33f931f04ee0cbc5d08ebd0e6220247388e751a5e1664043808907161c3c3cc881d10051cc6398832f04ee19fc5d08a8d1d7b07ac2c89422951b39c43ec8e751a5e2a3273ac7d90b2239d2738d427095e474a398c67f04ee0cbc4d986e50e612e2e3ec834a93670c5475e4731a8622e8433f8277065e10244d9863f0fb20e4c1ca87310e1205448b589b9171625924d9d31f28622e8433f8277065e102473893d7136539c62e48409282a16441ca831713650e1e18b8387010e39c2a0acd2f21aa1c2c8b589b9134a1d34a0a54318cfe018c13b54278b320e2c3885423862a508a9ebc5f9062e054490c93509743504c33f49b3937225944b9895519e207f45d0467f93661b9433f53bb837208da33fd3bb263e4f5c33f88090b9210241ce932f28322cb45628b1f284e2c9aa0cccf1139231dc9748e19283219dc0fe8abf0ec22b029ddc27727760c54197943104de0eb41c953fb83d24fea9fec50d1ee126ce13b832f263e19fc9dd93d727fa3f6c2cc90d50dd20c544d992e0a85f4e1440853fd862a164c2ca8d130292118400d87db0a6e07a49fd80dea7af366413b93d7029e4eec18a867f263e0cbc374846108a24df49c785f71e294eee98f8277065e4d342e48fdb1a5e26e44b9899f27764ff413b867f065e4d347ed8d2f277636649a68fdb1a5e26e44cf8965081241bc010467f84ee19fc6a7942ea863164c2ca84af029201c2a17c6d7285d4ff69fe89a4a85f09dc9a68fdb1a5e26e419793bb133e4c7c4b985c9285e00844d2874f18f54eee0208043277550be13b93d702921084a168070a857053c1cd541384ee50b4921531fa63e09dc990c65d1bb94c7e365931ea2af2d1c28a9156a63f504c13b832f263e4b1c0a7815126424b64a154ecf9b8e1d44767542b88124d342e4942ea64310249c785f708a24c8433080170f1e09f2990c60926414c7ea0982770812109c689845100de1b4c697859921aa164c10885c9285650bca188315263d50c62f092e0a63f198498f822b002d50be4b28021133e44bc4d2542b8bee50ac9908661263e1aac13e542d875a2022a15c389101150a62178b6ca84f07f41a78761233638329c3c9b912ca25549c3899e848f091c16f542586c6093a844d08910f9336e66d8a049b832cac6e08ac0a84709ec1cd54219c2a26faa0fc9cf17361ab2a0ec74f1ba9506e180822905bd506658f8abd25ea5052a0bc14f0bca165a98fd31f002d50561ae8c7aa8274d3c13b53ad83d60224971c70b27921e6213bc32f04ee43c44a89395100620243f487eb107620f470b8451084e3a3c97186e70d9e4ebc0bc93ad09c601c48578bb50c0e3f2495181a72395504634a8af4a81f0a249f693ef15a22acca06c7512555502e9f081028c07023c3015409a75e14daa03c22f068550166b191caa8071d5c3505401a75e4b1c43793ff811a4c3a878c277105e3f5c40188051a0a2e14155867f21e14c2658c89eb157d4abe3f58826a3e707f44a4c50d1291254636d827691671f6c343c59921aa39ba1aac83723e509de13b867f1166118436f86d706aa) (ReplayFast.packedGroup 6 0xf84587839d0b5635eaa0cc7e1138e30444e48c7d183a31ec40981950776506468392f0a863065ca13c16b038550662e4853f282a174458785ab107e14242b48632a82b28645298a8718c629b45d483071fd9467e3b080c91c3217248cf85b11d2a16543de820d282714cc29d91eb8afa41b28cfccf1139e2e6c6c389c7182218c43b08e190d5a31344e4899318fa31dc1a992e923d632c4161819509a600ec39b919f14d62ad443c807d1aea34d446480d30026086a8cfc7370586134c89183b914e207f48cf51eb99e2271c60886310766273c5cd86ad0852361c10987611c32172497491eb2736155c18783430ae20daaa07c05d1ec2247c209531f9236104a7dbc76b1f6d47ae3b08a1515062af45718af306ae1f7c6d3850d18f6273c4e383091436175c5cd8d870d5a10bc53a519f872219dc38e88d9122a0fac8c2847b1775443e07f8439008928c65928d8716550786569876115a903260f08b3526a2032432b873314621a3c56d81f1173f33c45cf8d3e81931b7c0f0919f16662b1c1778b3506ba2ca459786490e9e298c5148a9719e2273c4e98e41173621847a087a91c3e2ddc25184c70e2a1c6c51891eb15b64d041ce90bf060a443c305910907ea2f641db84f901922bb28cfc1e10db21cf46be8a312681078636f81e0a1bb437440841e1a6a2467c39986570d1e1b5c399865723d60aac0f0519fa63e467c56c86d716624e141dc8e3913ce21847bc86df15894fde5c28808a7af38e45644d8d8b6e363298fc6df0dae467c98f8715270a33c49f789cf138e390460887a91c720bbc559531fa70a0d4c8f593ed19e24fbc70c839d139e271c4e98e41173630444308e5123be38e40ca931f27ca0b0c51d8ab30c921a641778f4109a61ea41f384a310f218448995395932e278a6bec73d0b5635f29c0c0e714f14dfe0798040a6f3192c34c537582c2134c4d78de70d594d9e2af84590ab139ae47d89e106f2204c12d8e6aa6a31a140494bd397a60c9a9a7c133266946968d287dea6671c0c1cc53238fc2304c8efd3851025467e518867d1bb940d62d785949e4b4d445c84a658bee38ea518c20d14ca195c3478a311e4a40d41c38b8521420ebc03884871a5e4eb21c3c65705564dbc1c390a09e4b195c36c87b9174327343864a319462200a532c6df1bba196c5d08659134a05443ec86d714ca4b844048b91075a17842f2919f23bd2e8636b8f250fb2196432d8ba120f61b7c5968b27264616ac5c885c90bc217944c4801504260f149584ba18dbe3c9436b820d17424c8e99992e09743196c32c87d9270a16ac40483af075a33c403889c70a0a30442608ba10b92164440c83b323bd2e865c88595070a2e82792c6df041a1a3c36b879126464b845c282ab1e494c8e4e685ab10120ebc1d6830100e2082c28281dd098211fc8789313878e4c4a952cf93158147ae4048ee90b5621028efc39b23d64ac28cfc3c524f143c618a839b05be053c00b5079862e467a81ac48f080e1c2c27492e29f2b10e42034deb8b2a164c0a4848300e12e8632d86590fb20a749524b7d8b5e333a21bc43701112d06106868e88cb18e4232863694c3005483c45ad8b5a490a4a8c77723bd16b62d485ac88bf12343ba870a884f169c29942f59ca60bd21c4c1f3060e0854442432f8912006217ac29d0abd0a7e670863083cf079c5d0429d8cb2196c0204277964e1ab4596420d81261b3c04982f5071216741978409041a3b1c7dc85b112a241fc9ac42478032053c2cd420d81260e242d886d30d9611842d5820d04ee0fec17a840926cd08361c485b1170a024c17a84bb0b3a10249a784511a26427c52684610d96155c9ac409385ea0cbc0498b7d01260bd49ca83890976254421386e70dc2344c2cd85ab0b6e007484f90f102a60234971932c81274e544a88d13071212ec21382f50b362e1414385ab0b6e00742318461213e11442ce832f081208349be82471b5e054c0cb8fb90dd24d645a08b73053a0a7c3ed83030e9a3e549ab935501c204ac22f8aeb15f62abc56c839f0125117e9b987df1392273c4e98c1d18fa39045cd8861276639447f1845f0c8232c434c8a7d0426093c1a68a611c2a2a7c1cf8c8b1e064044849916e94c32b7481a8aa088bf2b9470a8af4848f0eb45268d9b26b108369ca89511a260e2425d842705ea166c2db801d08c2427c228859d081208349b68153011a091c9719358848f4e544a88d13071212ec21382f50b6e08342d5845108c24db45c2909f0b3a091c5b982a114c1091e372840926ea42b2106d39512a2344c1c484bb084e0bd42cd8b8508be427c228832f075a29340a7820d0dd21e44276801905e6091a106d39512a2344c1c484bb084e0bd42cd814f170a0eb422f8451065e1b9410688048a5b2c9c5628deb163d08363dc852d041943c61c484bb272a254484f8ddc97432e841184951a69e10644a84fa58f2a20b27cacb3115d24bfc66c438b87162bda532cb850b563e524edd079002e276c932438b965a38545734387949a09cc2c7848d071646341c383968a5b09ac9c042f585ea0e242c6858b09760cbc7d28a650bbe17cc2f885f50a5a118422886db0dce1b3c2ad909f1ad64b8c9968bab170914b653285f30bbe0e242c6832f0a5a16bc20b8277231a0e2c18b932a94cb3e9417a83890b3a0cbc2048a65170a)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac1c952c18b6234447a1880318ea1aa40b792c0985707f41ab8fc51855513600c91749f8b31dc63e8fc51221015e3728056820f37dc083541982660ee480753fb873e0d4c1ef530d860a2b2a969c305159d49ae2b3906ca33f026c04b861e9f83215c493943691870c444614d778642149a62fc7df138e30449f28814987f14ac29180d31aed117e0448492871f199422f838f002d254600f866324d50e3e3bb93b6842f121c0f542158cc6123c22f8951048d015e10a8745170a1cb43de80570192455410b421580ae03241c78215042f2b645628b1f164e2cb43b08fc11c71085602b8b27071e2cb43b0820d158a032458f82150b62109c87c92e503fa0d3c4088c3f2831085602b8b27071e2cb43b08ac50192317c4c48811042e08544f089e512fa23bc6f3897104ee2bac58f8d75158a2a4c52f8a250f3a341c58a852d03fa0d3c39b840f1fe24a8469a8521233d4a867f891bf8c2a2de42638f39926e186a62fc5c90192015c5758b27071e2cb458f8641158a2a4c52f8a2503fa0d3c6838b1527c64d9c07280fb155e034466688971136225463b8c7d173630442968dff002609dc3b28631081e0c24906438f80ae03248df8ac5163e0e3c79c8ad8871f015c1068507071e0c3c16281a9078a2984246877522224fec62f438f80ae0834283830f071e0b128dfc5c9289a4f8c1068d7b261a513c1d6827320f226e44d9838f878e0f14530848d0eea0e3c38750a78bea09e400a4e898cca0c547444db380ba2de449d8db2a0271dac21886989b672d1c27d8db2a003084c1a14f95878e0f14530461b968e13ec0d9861a9af7198c2478f9480af35ec02b85b10e5a3d0c10688090a6643e429d883f0afa41b41b58d170b2a418c00d80b70c0e180c7328231069138265388ab292ab0c3453c41f5812e02641f240579af607d402b872d041a141ca2687df138e304440a83b305120b8c569405783ea03246bd872d041a141c02b87df138e304440a83b305c64e6a02bc72d041a141c3ce944d00ae2ad43ef89c9138e274463b8c1112e22552619c0152001255655d8a6b146e27f4320881119761db44aa859d0b3e16847048289050e2acc619807080af5134396820d00ad1ace3208a7106ba3d944e48c7718fa0c9450b86b318093cce26386989acf16745c285250c3218541438d6680af141c02b8f651e66271c5648c11102a0ecc17140578c823d944e489cf13a231dc5cd89711962515493a80568a0f1cb424385070b6a13024aac6190c2a490443c893509f61044251867280af1904375879d00ad216628384c085c70c3c162c1fb1dd64b4a11ac93509f507ee1ca83930292515a0facd7b0f3a1724a28944d046a2afc5728b0f0fbe0d744e789c713a63134608886105c62b4c2e98a1914a62a1c2e486eb058a38e40fa89a703f6404a171c72d289e09cc1d68b7320f225cc332831508be46fc9508398858b0ecca3193e483eb174c4d3881305c6404c162815f07ca429c0fa82430c1e012443288671f6221645bc42358b92513411a8955000a2aca4aac72d289e09cc1d68b7320f22554332831508be46fc1cc814f200108d61ae87e1289a517c5708a730b921bac3ce9465288e518411a546587660ee45649463861e3baca27546180b22b842e98a730c82273c5cd9455139231dc65889c718223edc409472593a225c44e48c7703762d2c30f849f1ad108d62e989cf1736516c32094550ba22d1c48b891b139231dc65889d310c21c945bc8d69179e06e420983eb0d321a7c407823507c9517e4e9886113a225c4a26872d28be026c04b8f27813229fc30f859d1e4d517e3ce89cf17361904a2a89c918ee32c43758056a8bb13ec30f49dd8cc62772a2dc2170eda29f2a23c9d310c2272463b9446a8b312a4339545784e601c2a2ac03d00761a7aa28c5c9019235eca26945128a70a2456854518e5a513c13983ad16e641e44b28665062a26cc22f89510732068400b544f970a490aa26c5ab107e3d0aa25c3bb1025512624384c09c1301745bc893b168e13ec920861c884f15d421340938812382404954479aaa2712a22c24513aa0122a21c00b042a10cc34f54419faa50fe0dc861ea87b05242ca44cf899e3b82a1dc7610fc24afc4e489cf138e2e6c60886ad0c62134c1dd819500fa21f44648925043650dc0ea8910a8731d8470c543789a615041fa84329af70324974879d1af62a2c52b8a1d16362c8c5608a7103fa0d5c38a87e1041a272463e941900ae2b9aa1ac3570e4a26744d0887501a62fcc8cfcd210651015e0fe83570fc2272463b8677081e29c425389cf173631341c689d310c2271c6088c7d233e1dac02b83bd2869015e1ab8879133a1c9402b915306121f02a1acd550e4a26744d0887910ea490491ec3ab07c1467e0fe83570fc2272463b8677081e273c5cd8c4d071a0d5c3f089cf173640b434c869b138e30444e48c7b1026134c0ca839114ea40ec91e4d7b81924ba48cf8abf163229c40fe83570e2a1c7c38e87e1041a272463e941915ca2afc1ab87e1139231f458c81fd261235ec56954198b6214ec40480c318dd35ee3f089c71822272463e8c771432294c54394190ece35ec40a83bd1ed250ce069941587560cb26bdc7670ed21f844e98861138e30444e48c7d183a31dc50c8a53150e203c6bd8f69240250526bdd2410ba6) (ReplayFast.packedGroup 6 0x2d749c2804d100e510e2ce85b1170a0a1c6788353138e2744a2392bf231636a460889710ae200ec04d8029288551763ea8524a88721345888ae715ee17345018a071fe22064759c3bb11cd2fce02b80c90dd208cc09892e916ba4e143058eb30e2a2fcc59183531fc341bc3f0918b18f6272424f84c9132613e4378893512523b825f9c7150192015c374823302624ba4a348b5da70a2a3c52d8b2516560d4c5f941318192015c374823316ba2c9c5988fe1073a04c442080b317064ca2059c7570c82297c5128ad907720c1471c89e113be379c45d88f9194e32b41fa933506f202cc0e982bd1ab94ca68e992078b6a200a098c04d0b06481c0988b52a40f16ac3ab8641041a3f7c21391d315d62b641828e3913c2379c45d8cad0a1a10a49948afa9fc3015c5ae8fe1108220145a985b7100d3f8602b8b31164e1d5c06486e9009a16ac2c18eb30e2a2d4c39d8fe115b238e48e8c9e113c625f46f38e4128853f860e08149248605fc2f085e501ae298413c8399062a166424780869d6716ac4044b5d96ba481c1ce8fe128ba1c545a98b8302f2302c8e880c900ae1ba4a3687df0eae01344e78e4117361ea465383631d65517602b945d10822d74401547385560a9c127545d9fc2481c1ce858328e61c545a98b8328ba51a48e854738192015c2c18fe1240e0e745ae86e9009a08347ef91d3084e4744a3983b1026307040bc8363026147465438a5315ca4f94569835323a151ce3ef82a70556273c5cd8ca7042650927f0d20716ba015c592864106a61f844e489c718ee23e460880931fc221044018b53170605e429d8d58a8e3121c8e94fe18b06437c3fe8b531706070456b8fe10c6d437e1ce8fdf23a62b5c1dc83051e62437c1bd520796ba015c903946f9082201aa36c1f1286a2e7c56954358c8236aa6accd59073e2b5a903cb5d0192015c3749207203207044048715286a51a480ed3e515a60d4c1cf83050fc22f644e480c311f240740bf54698192015c2c186e9009a511c3ef545d81ba44daa23c7571392273c63b8e411736510e3d384ef18a550d60e0806b00da160c02681fba48617842f2836303f5314e32087570126314a0fdc12f1ad60c3c1e281faa40f2a3c52d8b250c820d4c3f089c9138e31dc60e8c7d11f2304480c815710121c5433a8d6903fe481c56b83b9073e0c1471c8f3118c20dec14685c9026630d45745207838201ac0ab8a21151e182c0a4924302fe177c06180dd15f22ba420892111b6940665a9880896bb032402b86e90b622e142db85ab265e510c1ce83ad054e0d8c026824f19c2356480c8b5d1c722b4a5aec21316ba329a80ccd590eae1d7c3ae943506a62a1c5298a19161e2b94569863f0fc20c1480c83c113923f1448881cd240d35665478a2114b62c945748ad70c820d4c3ef83b9060a27244e389d31f8a2444608886103ee40ec6ac93faa887015c2d58841287716dc77654358e9a1d5c8228ad306a6096c1cf8305203139ae1dc839f060a39aa997c0570b5621045c285b705563bb2979c99314d14af623f848308953f7e28294489f434e145478a5b164a2ab4595835f17e750ec63d484da8763b023e0c3210ced1ef627787a68b53257c2d145079026244416181d51099132e13d81ee88ab11542ab4239953a3f7c55642158b52141431940578dca015c0648b35042a1f0458b8ac70b922c84594864114c62a5c1ae87e11392273c4e389d113a631dc5cd8c9318e625c443080930a0e14642d8853b0f7a43e429980c3073a2bf42be8ab1037628ac4ea90b70c3a044c0868191057208ec11c86770d363d84265861b9f42104a283c0c900ae2cd43e0934100ae032459a82150f822c5c563835d0fc227444b885c915da3fc45908b290c82272463b809318fa298c5148a970f3a4bcc0fe8a71094e103c187861b0dd6141ca1a83b3288d186e59a8b21158e190453892f3094e0d743f089c918fa31dc5148a97165e186c39b8bf310e1141e28382c48f832b1c59083570fca1f044e446a98d52200a3e0c83f18fa27aca348ada8ec734d47d892bd16e9085602b80c9164208543b18adb073a2cd47f486e5158d1d8e10a805701922ca43b18215075e0eb45c28b9123a61d0c1068b7c8ec7474c3a183af075a40dc5c28b91134a085c59a8353265e341c58b42158f8208543b147bd8f7a201a3b1c0570ec54f4e69a8b7910f224dc0d9945c8ec71b949a042158f82015c58b8b351652032410a876306a64cbc68887bd8f7a2022997cb21165e2cd43f089c918ee1cdc63e8a29152e2bb46ba861b0b4221c43728bf39642298c5148ac7265e07f4207852117e60ca4184884a8c372cd459787e1139231dc5908d750e6e27444b889cf1736313463e8c1d0c82298c5148a970f3a412430d47c1907e36823b1c057165e03245908b290c822cd45318a29152e1e742ce85b1170a16ac5768287162e1f7c4e489cf13a231dc63e8c4d173625c46ba83531ffa186e3728ac7265e07f43b2840f071e50cc3208d3516f21f044908b75126e186c2e79442871f1d8c34c84d325410856396838f170a08543dc88048e5f001c18581cd27a50e3e5c88985134a09ec18a89b3073206840a4872f071d51ae18a8398842b09cc10a8fc920f22692a34c5ab22a9519e7e28986a8cb0b541ca5463860a22daa30c4750b2d517e6128862a8a3)) (q (ReplayFast.packedGroup 6 0x3074068852b0fa21f4c5fd452b8fc2272460e8c771b5219cc0ff85a88783032402b86e90262085422a8715046619bc9c28b5d0782146429587de8e0714dc4fa85328a5727244e789d10e0614ac5f98c77173631cc02c8aab1ad232b41ac81b7019a0fac0898413009621ae435891e87831f7c9c286410466273c4e387030a56390460887a7078216843068ec115cd356683685368a5727244e7852b18ee39045cd8059179e1ea43d38cad194e07dc15b8293898e13e4149893496bb19047d04b438aea44dc21389f5a0da4b1a337c0c900ae1ba410a871504662d4c0ab866f0fbe1c0e3ab89c9139e14ac63b8e41173632c45e78d691ca21ea48258ca703ee07fc15b8b688cdf19bc02b80c90dd204c410a871516a6190422a8a8f1442296c5568d251392273c4e38dab18ee2e6c6088c9303ee024c6b489f50a7643e4836817925de2be42ca90630b323d8480986070e06475456b8f4d2632145479b49f5968621365c1946e8cdf015c09882150e2a2d4c0ab860b0cde1f7c295c7571392273c63b8e41173632c45e78d691ca21e9c65681ff093e14aa337c60b0c822a3c5108a5b155a0d643f089c918ee30740498bcf1ad2109c0ff8ae90b5310444fd805d0b524122295c4c7222d1156119859d0b622e1439d92e907822aa469289c913a2307463e8c730a550f061198b5c842b04c406480570dd208cc106821525d24e141e08455164a2aa4591835917e61f8222ad2e1084e20241ce8cf11f424e144e489cf138e31dc60e8c7d1c822e6c6088cb11ca251546568ca708aa0d649169163109a08f420790a513ea477a1e0c057042a032497481310b3a16c42da85ab07822a1c5298b2515522c8c57283591a4a346c0c48ffd20de27243ea89fb18fa3fb21e0d38507822d0c3378ae1153e28fc5398ae715920d6438b830520de47a460b918b1c4e0fbc84c849f263d0f068e983c08cdf1f7c4e489cf138e31dc60e8c7d132639045cd8c1119623944a2a8cad194e19bc55587171aca2f0c76086312092397420782bd24192d769c28b5d0fbe272463b8cb118fa273c4e38e41173630447289455195a11541ac866f109b2134573466f86b2034468d801320764294491943688ab2aac1a9884c878321044024215841a04c406480570dd208cc10a8aa906b21f844e489d1183a31f4639852b07822bd49708c7d183a3f7c2138ae5189e14348eb8ad3060a3d343378dfe8783032402b86e9046604c410a8aa906b21f844e48c1d18fa2744639852b08a90a5e1ac83050782449c80891f9223e37fc14b86528a572aa41ac8a1914a62a1c2ce85b1170a16ac5728287161e034468d80130a5640ec7d8841110ce34d402581b70225085606480570dd208cc10682151ab2394a7b7c2c314f1394e7298fdf25c1394e9708641084e1f7c4e489cf138e23e47208b9b1822515440491d321be1d5c6538e511c722b2c97c8a072026141a5a1ca8f1442296c5568b1315d22b5c692835901a20c144e48b431f8a2f6460e850f0a2207dc0ff83a7109627ec438859f0a55356602b82150262115622a92e0975316549b380bd144511561068d7b1fbe177c2b493c30b2a509c22a8634842b04c402b82150c8216ac3ef89d310c2271c60889c90b6a16c42ce88411b02356411c875717520c0c402839d1c724c5a5d4cba915c2430c5644ba9983a34b45d490c3159536b67e0850688cf09cc83c42158b5616c402b88411b0235643ab821508ce11643ef89cf138e2e6c6088ca7042631142d58057108203241068d7b170a1ba440294731ca64d9c19990c70081085602b85b10b5608346bd81310b6e038c5c282150be216342c593b525c61f646d6932a842b085422d8556842b032402b86e9041a35ec2d885ab108236046ac8f6f265e16dc5c285b528760a84153824f069a1f8410a866506224f127b7c557043e4d9c07f80449b0316d48e9880498a73d347b74bf39392271c4c98c1114d2371c23a8d8097532bc498c850d07663d341628ace842b27244e78c77173632b462984291a52142c26e859b26da054404441318192015c0988ba914be2a4c5938b31165a1c5c10a8b1517e615f42b88aeb25ca2bec3e5942f0a1a27844f28f7112fa25c41848bcf1fe227ea5f9c21500ae2ea45988131165a1c5c593938501921ba402691d11d8217247ce93e2842b015c5d48b3102622cb438b8b27270a0324374804d0b56160c8e88e391d8218c456c85c9076631e41b1830f17e60e4c8e98505042a1ff410684c1257a11aa5f9c25b1382270c5e1824f132a084c6f38d869753015c09893851fc251d402b8fe110822fcc1ce80c90dd208cc09892e916ba4e1402694430e2a20041578e99076201c45d884bd1a5e50d45be802903ee07fc67883531392273c4e389d3288e4afc8c58c1d1736304443085710076424c04d8cad109a2bdc2638b1115ce281c5d4544380ae3f844208bf301921ba409892e9046601349c28b5d19e2271c6088e39100616d4a2191d30e2e2b52a34c57d0a653f8602b80c90dd208cc09892e916ba4e14305946916460d4c38b8fe0a8d3032402b858317e61ba4119813125d22d749c2804d28d21c5c67889c9139e271c63b8b9b1822314c71c850523a62b525f9c05702624e145f9946d28eb0d4c63d85c9201a4bc2a36c05701921ba409892e917e6210440287150466) (ReplayFast.packedGroup 6 0x209441385f909e2162c6cc44f1a6a6006400a8f2922d627ac4b2446780ae1dcc139870d0e1e0f2473a8fb8878317cc41242b781ba302a149cb9b1c821d6c53e82b70f5107063908d3500260ca47d886710a4d0326139846716e6269202bc13103822c5c0648b211652190402b8b33166a1ba4119884105262cbc38b874f06a633c48378da9257e462c4e489cf13a207c40fb821309ee307463e8e41173631cc3d48e1f05c20b9c1f584f114c628a454b823319ea2ac4026942485272c84594864114c62a5c1a98cf1139231dc04982930e2a2d4c4fa8da91ad2055c2db8adb073e451c06182970a762bb214bc0cb13f50a4e67889d118e6272463e8c1d162e2c845318a29152e08cc1498ab119ea2bb42d8880285270a4c57685b128d10a4e590880316662ca467889c918fa307463b8a6314522a5c2ce8b851b023ff41438adb1fde34fc4fd884d03ee08563908c3e8383182c064813116422ca4320805716662cd4374823303822cbc38b874f06a633c46d4906f257e462c4e781f7093e085213bcf3b08f508567208b9b0f52387c1738292838304c40648b211652190402b8b3514c62a5c0e0871516a6055c67889c918ee024c2138aed109a0c242888910838308342138aed06a60704558821501a207ee56d839f228d07065998b29041a33c44e48c7d18ee0d4c2138aed0c162c845318a29152e085456d8305073e34fc7f79153228e032c42689fb0e4201744af85a31c2a31e457e41318192015c374823302622a0c5278b1d16322c7c3ab81c1161a07ec9748b1b0fbe27244e789c7173630443568b771d8218c48fc85d3058636b20fdc1310192015c3748b1f03822c6458e8757163e210467889c7182238e456889f51b024b820e0cb19163a07049748b1b0c161d5c5278a83046633c41a989c9139e271c63d8b9b18221ab45bb863109a606541dd85070a82318a0e0c1c1154e0d643f089c7182216ac58c8b1d0eae38e456882150e76311492141c1963a2c642d58757009a160c67889c7182238e456882150e722d4c39d8b83038207ea10ac5ab041a3f7c8eb41318192015c3748215166204c4557829704ee0f042d48e99165a1c5c5938233108219bc5758b5d100e4b9415787cb00e20ec420484b31a5e2df2337cb1503760d4438b8a9314be28940688c351d823b3c4f089df05da22645f981131faa29022d4cb15165a1c5c593823312d50f0614b81310b562d0c0988215155e2bac06885ab0c16015c064829704ee3a645988b2d0e2e2c9c3ab86411526297c51286e904660f0457d850d0b52309c207866f0f792dc66c9863087834fd41e0847515b22dc45344c35962a1c5c3ab8a9314be28942e4859308ea29a44ca8997132625f46e88de713c626b45e78737194e204c3d381f7058640f42ee4277842a032402b86e9046604c45988297041a09dc58a8b2d0e2e2c9c557884112d6200a5fdd0810b4227ea4b5c1bb06a21d5c5498a5f0b3a16c457580d117e6225c4b58987135a277c66681130c32329c3d48fd90326012c15b8ea297e70d4463b8c1d18fa24cc5e78d2b209227ec5efc7d51fd909de557842715d60344593875706a209dc56c8305073e43dc71c42778b562cb4593875704ee177ca1e83c084ef2abc2138aeb01a216ac3058b2d0e2e2c9c3ab86411526297c5128afb0a1a16a4613840f0f7a20248e98505098211d453489951132379c6b0854304ed1ef628689891d9e3dc415b830706123572337c3ab0a1a0d445968b270eae2a4c51285c90bae164c23a8a69132a266c6e888ef1bce45cc4309201210209dc7b78ca687831c5c9fa85df0ad211d42ca8a69029e264c0e189ad0f7a18d214bc215164e015c06486e904660a5c1e0866e96bb1d5c2b190f90a6e118c83691d121b92136320884c87832cc442083c113eb2d4c2db89739706201a426cbcf13f619ca337c29700ae08545988b2701921ba41198841100a0e7499480b288ab0c4c07f93670b1a030214bc215164e015c5988757026203243748233052e1c545a9873b08aa19bc2ba9137084e41b406d8463082e30d44dc91d10b9238e440c8ad90766508a337cafb16a6055c38a860b155e2a4c52f8a2515d616a606886410a1a309c20887570b52253c4c389ad1a82329c3d482b705da34d480988788b530d440688c1d18fa34b4033921088ab177ca2783c195b20e7c05942978b5608545938057166203243748233041a3f7c404839d23a602ca10ac13100ae032410a87150782294c5928aa906b21f844e489cf138e31dc4c98e4118220a5c9749385164619cc8c587a914d2371c409849f1106449477089150bb90a5e1e0813115520d643f089c71822272463e805701921ba410a84550b520a5c572866f1022172497885950ac63562337c3c100ae085406486e90262115455483590fc2272463e89c718222c942d48715161e389c14b8ae516a6055c6498a53150e1d7c33787d10c8a213457a85630a6e05e4a37484da38235045ef466f95520d645878e270fc227444b889c918ee28645298da9012619cc0ff90f90a764bc4836859520c6181c0c088e7216a29b214bcb0f06b22c9450c8a53150e03440098297109a2b4a2d4cb5302ae2aa41ac87e1139231dc50c8a53150e1c5430585a915ca15d489b8427230605e40b980db082e40746a789728b530d643f089c918fa))) (q (q (ReplayFast.packedGroup 6 0x4d643ef89c918fa30744e392e91aba36648e887df139e390472889d310c22e6c4e489930056271c974830528c60d4c1cf8bd90a3e2b8c5728a3f15c22b7486f8a7d1c3e13348ead0931869474697f94629b3300ac58d8a8b14ae2b9c6cc8af69cf716dc5c285b11cf64d9c79c80fb0ff61ffc0728daf0f2a166c16b82d108ea0ac43ef81f1139227444c98c730f86460c0c491c1a1be46ae5868ccd154d460e5898ae9199a2ab28b5cad103122b5a8b1caf50e9e2be286fcae321be2b928abcac925f21492883c38f13b6015c88391478b2a445c6ca8a2302a644de74c8808a20f015c88387fb1049441e02b9107224f0f3c41651078b6e16d44ed8057220e445c6224b5d96ba3ad288bc3d11059441e2db91072223023400e848902a6166a883c38f13b61ba4119859d0b62357402b882d076620943ff8b8526c61f6c33381ed03c60ac417087df13a643de43093faa1bf1d3c5344d5d95a2280451d8ad315ae2b2456a874f19e21c5c0c483531392273c149893303ee4afc7fe840f1ab940f6850859505563e860b7807093b70e3c4ed86e900ae195c3998efd26a21a3c0f889cd0e1a1e2c67889c918fa3e8469f8f2893b7276c9a88f379e6e2e14850901d876238be0b7859493b7015c4ed88330b56119490187890f1605ac2cb86ff13fd276e71789db0b2a26142c987050dfe1f6c40480bf2546288a4edcb850e7616dc2d8859d00ae38bc3c5878913b639ec77682a116e640725eac3df07c20ad40c18bd4a03b1f7c4e48c7d183a20a41e892f7002a40f479449db9c5e015c40f8b850e7608342db85b10b3a1e2c3c490dd0fb60c0c1888313203a437c3ef89c911f231f4189831106060e7c69f802913b64a8c2478b73220e166a86fcd7b00824d9a80ec93f06a635ec7f049db8fbe272460e801913b649944b2892f006a407286ec7d90e0a4dac69350b5820235aa852c4a528b13f865688ad315922b2c3208da69c5f015c3ef89d310c2272447c8fdf104a20b41d983cf07a23f84717859516a204cc8078f289c5f0ecc47c8c7d0b3a2e143fd87ff050e38bc8524467881e119a717c3051a7e0e7c9fd81f106f20b8471750a5983a2b445008a3b14de2b3c564937325f23cf4824917106a648848d5509985ce194a81ed2651a7e276c4b2892f006a240c80ec62713793f8683f8d7b26ce03fc6b5833d218e02227efc5b10b2a25ac4c285930286121c5a993aa9fb32cac7a08ac09f9738243ed868f062239bc035820a9f8313a4272840701113ee6046808b0f293e865b9938a9eeb166c9da93bc9dfb1e2477e4f6f8c92518a79cc4e91f9539a605e8e690b3612c42ca4f3784123dd2787c64b0c9a356c53c90830a893bfe9db9365010d3a8e3248f0e93af12344eb42859eea1a3c14282b09cf739ec41444ed8f4e11d421484ef09d939ee16e8b5d26ce2f047e58d6a9ca7066c0d2812e9b3b4d9c9be8daf087236721c7c6d7071d389e3b188269c131f6432c865b2561065e41892c082d7065c0b593929b2712c42cd4b6f86ba34fc7e983a51fde07cc32942858cb60a124d2cb850e8a46b21c7c38f00ae26947dc923712f526961c7805710621d8a3e5c2d52222162c7a1466f906219ba3dec781104d1d8e1e883cf14ca2982359c3cf14c113c61d9934e88cf0c2c3b143c1861e0f24928904e871f015c3de83c1134a119c974879d0f9613c42e485e30fbe27244e789c713a2307463e8b9b192625c493a86e50d660e3c58c8abd15c62c3457987650a1a3fd45f48545085e2dbc6c94d9b802e00644b24d9395c63fc45278a1526ae412430c8615030a127c99d438f8f3a4ba42f185c90d6617e42fb838f16df16748e2438f86a61f7c4e8897124ea271c64989cf1736272463b838f19b62dbc5298ae5161e027c39b8d750a1a0acc950854496df0d4c66d87df13a225c493a89c71926273c5cd89c9183a31dca2a8d931aea14346da8e1520e6103c8b8873716dd364e5708ebd0c32185439b8c050372127ca07438f95ea2b745788a0914862adc6ba8ff10eca27141c793d28d670d4c3ef89d112e249d44e38c93139e2e6c62689c918fa307463b92e916362c8c52b8a1d16222b9c5608af703fa3fc428686b3180a0e345f48f3d0612103c01890510a423ce2615d1c5170a1d141d68d9a878317cc1e044f180ae13c44d249c58e3e27124d2c0570f7a26942f185ab0f65269602b87bd08ce1b946c985c90be61f7c4e48c7d25824ba43ce835318560d4c3ef89d112e249d44e38c93139e2e6c4e48c7d183a31dc9748ad1140228ec5698ad5159e2b2c56492f9134a2acc9ce8ff11aea2fa438f8765006214849e94c2b860a30ac5718da715e530ae1a98c2a9b5b0f3c91b4c2b860a30ac6d38dac98570c1456e8c2b156d36b64f58ab487830f049b38a651f721e0477f4dab8a1a518a6ccc6271a7d364e02b87bd08ce1ecc53288251f721e046a7c5b70b6a0f44622d393003236723d9c8250f66366261acc7d060a0d4c1cf83a5122248b48ab4b5d8be606949b34b43873e0d4c18292c494830f2c744808688cf1cb423349a595a22b4c3208e0892d74b7433fc67f0b291f2e96087bd9062015a33fd30f0a75119e37284668cdf1dcc41245a98cc6123c33f450782a239ec83c446780ae33c44e48c7d08ce2e146cc44f187923ee2233c0570ee63f24233883114ca) (ReplayFast.packedGroup 6 0x119489d8802a4af4d9c2b780ff050a155c20084e1008a0c443ed8665238146068c0894992920a2456951818f3a2b445408b2092931e7432092dd05124d045008a6f15964be451d8ab31ba62b3c3ab85cd05de3984217843125ea25241ce88090e2a2ea48c0886292930bbc1a785cd0eae25242d0859f24ad2526177834f0b9a1d5c320894920ba104492bd31f10f648fc3919256a63f0c24183881110962784438872322fd4bd61a785cd0b3a2e144a48de320ba0a1c208887110d222440248245119e233460e8c111926412450380ed0d294b763ce9370a40f078c37381e30dc2444a8e8c6411e9d4706249806d0b6a4fca8abcae715ee1a545884f8d905220945b28f8ca28f07dc5ea4f4f860a3d3a787c3b51e1d444e9f78b32a1bb2c743ab8b209fbf02349e04fcb95f22ba460f8aac9f93277c4c98ea29f6b4e143a78b2e9e77169c2bb85329e6f005c9934d9b802a366a669c58519a539ee8898ab69cdf0c0c4884e35a5ea2c82617cae70ec22bb24b5c5b11d29207e3a392068cff2e8c53042858b263ed42cd41e383c61b7c14281e300ae0e3c40f8d99162a4d4456c8b31158a19fc7dc8e7b15d625ac79c93671cd241ec3ed830305de0e7c07d8aaf185e27524b5cfb91cf62bac5628ad9165a2c9c3248b3112d61e541598d1995f61434593874f0c922a4c52f8a25060a0d3c3eb8d1913b622dc1db8431135e23ac43c8dd51fde3e3c5aec7191a6925ae5758afb0a1a2b1456c808f09ca164c2cd85b71b5e054c737801b04620d2c1d987d68cff0a14562838f03c6015c40f8ad9165a2c9c324935116622e045ae8afb222e38d433f8aeb0a1a1f5e1828f7910c21f5a40fc1e326a20a1402b86570e663bf43478f37139a2dcc386878b27162982148c7170c820c1435994631a320ed41db8979128210c453c8b470e6e3f5482441e3850a015c1c7881f16622b646cc8b15163e2cb438b81e31f721d345938a5f144a3cec2ca859312d604cc23a84e515d63a8c3ca89951336264c159897d11de23fc4d68bcf0f521e9c148900f076e0f647f788e69e770a1456c881f00ae36640f1874d060a0e3c59885b115d6167458a8b1f165a1c5c593864114be28947e48afb13b64d642868995081e104468c88e11d462f0c2188c291dc2098c8248f3a9f932a4c52f936701ca03ec5578b5197e622be44b8ccc903f0a140f180570f161e245308b27163e19041c786e9103e2bec457878b0f122d4453048af970a1cec10688ae9c9b26149de859496a326142ca8e65033e2d42693cbd112092d469518d26915f16c457585b70b3a1e2c3c48a610e9a0f4486e87db06264a8c070848f13ba166c214845908b636bc0b586990256261c5de8aae903f04049b346b3860a1f5c45788ff132e403c751813328c113b6069829683c7015c1c78b51228e0a1402b86b3050a0e3c5988ad916a216c457585b7060a2c7c5968717164e1d3c32080572222078c40f8afb13b614344ca89af1a3213b475141e3970a1d3c6fb8667104a20b472681ed03c61fec3ff859b056211d41708f6f9d461ea4704c99113552d4614280571c122d443594e45a6aa2132359d1170d6538265c2873b050a015c70489d7277e445c5304e09970a1cec7e485b7050a015c7ef8aeb071e1ba4331882d13720ecc6aed203162a2b6488b912714c2071446e848d155e166c1b180f3261e3b4a359c6b31059276e7f98afa903f3ad472293668cfb2b4c56b8ad50e9e2ea217fc3751b4d0a161c789db0cfa3ee402b82850b2613945488d991aba3a5440f859523824d4473d874d19e2273c4e389d11c8231cc17f8fcb0e2a2ea43408dd51b3b2c9497f8f6f16552ea656b8dd515650bfe7dc874d1b324d9c5d480e501f6202438a91831baa4b72142c057071e276c6cc8d5d26a219f47dc8e7b238216d42db8b85050e1d246ce859d0e9a33c44e489cf183a31f47208b9b050a1a3c0f88d3f05fd1a0655f8ac10c924b9217fcac92092455a142d1c100ae0e3c4ed8d991aba4d4433e8fb91cf616d42db8b85050e1d246ce8cf113a621844e78b9b1c82272460e89c70b3a1d3432c8681257a166c0a980a522ae0a1416e82db1c110a1631f92e50cb60bfc11882851c120e741d98f9323a14b9655a8dab156d455e5008a3b15a62b5c5378ab3159e2b2456a8acb26e6455c70f902d2096034ca144d9da6a23ce49b38d9d01ca03ec22c82f50d1e33c40f889c913a231f46398d3f25a94b7655a8abb199a2a6a96acacf1592333454e52bd89ca124a906cc4910121a3c86fc2ab076119f68e090df0b2a04cc02b838f13b636646ae8593222e449c416832f07664a845d287db0cfa202451180bd23960d343f389c913a623e4430920ca54339bc9b1925180da124a906c67d10120e7496a8ad71f262aca8e0c0571b321b7c6ae5107962206ec55550df871e276c02b8d991aba4d4436f8e35970a1d242db85b5222e449c4128c4505fe1ffc888828526c638d25aec05716ba441c2c990df26cd441e02b8b5d0b6e4d9c6d7859b21bf3ad489380ff067a0cbc5d280409cf716c433f4d998b5620cc74a4d5d871e276c8838fb90e9a1ba46ae85950b2613945aa87951b324cc49e891371cdd36662c98475273e43e49b380fb01ca1f7c4e489d1132631cc3e1918314d247026aed1070e9a0e3c374823313b6015c2ce85b11cf6)) (q (ReplayFast.packedGroup 6 0x272463e8d3f03e20c141cf8353064e28fc502879d10622e8c400810512922b8c39e8f210d22196432d882524aa26f4664c78126be00524a4c51519e2272463e8d3f13a6218463b839f060a0d4c7f4915303ee360c44388e327760352400ca9f14560ecc92a43339e7a454c7d9884c847302a4133402382da200411c87bb00461eec2b785590fee0a1469483331a264d8a011ccc9004608e40b689491bc3321c637c6570e661a2434581f1081237845648acf15964be454e85cd01a20d446278cf71296167447a8c6f2141378639986570d1210647be90cf0fb60c444bb913b13752526011880102da37849b594531292444a6f0ccc9004620040b68daf1bc22b4c50c8a53150e2b945878af526e62aa26f0cdaf240e19043ab8de1140229bc5648a3b159e2b2c97c8a9d0b9a06ec068835119ee39842ce85a1085210c42c98d291a2611b40238113112e226c44a8c1d18fa2e6c6088067194e281c40c82c3203537863ab864121e63df26d7d09b15ad3326011880102da4d049b59244847308e41b3816d1991353e1dc8e391f7e403a19fd2e9122108e66a78e0b107a008c40087911fe6378429f85950b2611d499780e51b5e02f4080806b02de0a7440487db0e2a0c4419e833f25420a0c19782df05c24aec9c2906904722b4c7b78ad68473426c9c282391ede43845874f6f9ede204c4f089df1132264c75187c29edf3dbc9cb423995522aac7e48238a5772bb45948ab1165e2c5c5998ea3257633326f0ce0b107a20040b692dd26762b245678acb25f22b5c54e8ad50b9a36240dd80d106a227844f28dd1113232844b88c4f0226151430e8409008e10a46f0533ba5ba382c41e933b07721eca99dc8011c1620f496e80231efa4e147f98d4f02da4cec9c9863f219e0a241b285950b261f6c188933d0d12483421b87470286124c081832f04460d241d9931913ce2184981864921722c429c9c3b92632277c2868f4ca67714345548aa5155617343248c52a5bb008c705883d100249127f9cd4f10023fcc2ca859325ba01ac6d7932f8ade15627f9c0231c1620f49748d4f10024cb4922938506ca16542c98d9525ba01ac6d7815303420d141818ff326532b4c5678acb25f24e4a7f9d2451fe63df296ece95101205bc1d84e9589661d2a718cae115ba2a7c57385cd1c6236226a7cd4f190e353c70587fb170a167441e8801004605b496e8e95040e443e2b78559221e155a96ed245270a4cbc9228f7d060a0a24104868b0c7e3fca922caed1f1a2b6a6a7c16d1a9e0d9c6644d4f9c1620f44008023265a008c705883d0b3a20040b683650fee15bc6a78f7d1f1a4e1497490f3860a3fce1dc8e391fe61eca84dc3b922e93e3657e8a2914c62a5c5588b1726e62cca74ac68b0cb215bc2ac8557087a4e72705c02302da382c7a487f30fe20d9474a859d0ade4cea717c3b916e1382e2d58da110060abc80e4801804605b441d88011e8616742d58e0b0dc63d2499d4d4f95922b3c56592f915b62a742e68cf6900320ec40085ab1b42200c7178c74900320ec0b687f1183e382c4004c1f90763ba439e8803170a0aac1538bb908ba1f3a400c023107605b43f9834d1e921b8c400859d0b6a16dc5c28c75100a0e7415387c71df61e6c96e808b05ba0b6c081834b06060a245648acb183e2a72400c83b1d29008e5b3882f10520b740b68f4907a2008c7c687890b56368400a8a2321e5008e417882916ce0f445e0816d0fe648d41b28f490fe2008c2b783b31b322d5426f846d0812353c774881f26520e74400859d19ae3f2c31f87b321362b2456792f9153a34ac9228f02a13720bc3f9834d10520ecc84d850d060a465c3eb8a9a9a9f2d9c27285930b6e353a84dcb67105e20a45aa84e507662b8454f90b9120e23e484d900e80472d9c417882905ba05b44c5866f14ca1fcc1a68f49252a0f4497b926520820054794809f004626f428680d1133e0e7c32483272757518c475539f903e1cf466b539da73a0a12199c65706661f6a9cece6910de124c14e84b30d11360e28a8d82a7172a949c58aaa9c27161c709539395aa4e2e2e68f70a6e70e7c182850d037603441a888dd1a2a40bc1db83b511d623cc63e8c9312e2241c72a83e7168e0bb47ea536da792028c388536b8b0e058a7becae115ba2bb454f83b921863df46514f8d9f1a20929b3c36921e94d9641b87f0a6c715bc91a8472a6af0f449324ff39fe627829aac50d26a73cc49a8cf4d13bd4d3e53c8544a6770a249a0932f95962b245678a9d265717346f147e9897e12dc3e741e385122b220b6c1e308ca3f5c2d887e90a6e1654299816d041a2d4ca005329905e3a52232c1e30db611923d9cacb15ba2bc446e8aa088cb11946cc87b2a63f2bc460f8aa4a6032ad455d88dd153543ce4178b6710061bfc2cb47b388ca078c5b3882f0f6620a46618f8d16aa13942c985b525ba43ca7e5cac315ae0e7c1a783051f954bd65798ab725562bda96ecd9525b945d69808ae89f1b20a41e882dd07663e343c4929525ee45d400a904111ba26f26a7d1111a091ece0f1846516ce20bc41482dd0cde2e8c6a787b2a5bb007495e859a88cb078c36d8464a4af03fc8e5446583c61b9c232520795a22c845718b0d154e44ee1dc88dca1c34f9446e506995922b8483490e11c71119690381e324ae460441e85ab1b42) (q (ReplayFast.packedGroup 6 0x14345938a93144a43f459886b3165a02cc59a8fbf10661d343c5878914c2060472681c90c6e2abc0688d1506a223c44798c7d205e2e345cd8c73120e42945e7869909e248449c08d608c6f160c0df863681672cc456c839f151202ca359cb310b562b6459387171b321acc1dc8b34a1fb16ac1cf83050a1a20fc45b88eb0a12345487e8632a50334d44388b751182032c193832b069e080292bc0d30b421492922cf3d179e2de47ea80d30a492f3e39181ff179d05ae011816b15b148ee40693189a731c5c69c50afa15e155a910c35d24753c4e41e8f12a277006c89d505d8b62417281cc3cf207147563058004a03b06a480e40b5861202d27dac79d1f693d56189928a9d7f0c4c75f4d0ba586342a61ac03b1869070639181c099eb0d4467a403198a200c2146c4d7051936ce7aa8db29b1b025c6c64f698ece3da27fdce511ff5189e0158626a26302648984ff786a23fda74fc67b1d3d3c4e2bb8f12996b10c465a513b8626495a870c5b1282541a60459330a0bb4e9c80450398f1e4a0280ec08b25513fce2d0905c8a6314c4a0047658c921d927e1c5f31f8516ce1a99220816b144405a42b78b660ada520c78b14813ed63498fb4871319341c44fc9a68626126d2c6611b49396e32a8e5a9d63196c7584ec5845e3b12752c6651d493efe2f19202899f12642674ee3811e3b8a770c4991dc1284e32a8a1298630ff46184003855e000a10ccb791a6a2d1c10c8b749f1334d43298b750b9e4e827b7d04b08293c3e30883e49da70edc0d992149c8b1f7c4e48c7d1a7e07c41a989d310c20e944e88971139e2e6c63b8305073e2f6406980cb138e290c53b8a0909e210b4579829715ee518c70f8b770a1e14749168d5b12462d1ca1b84f50c2910b68a9884d03ee1c843298d350eb210b45ba48f7812e02641f343338d221a3462486590cb616dc9ef899e852f1ccc81c429199e2274c43089cf173627241a9839f147e29cc5028ae515ce4bf470f8b77086247520b5c333004605b45128a5f15262c9c5758b1515f63324598850d060a0e7c9b98aaf052205ac6ae82970c7e1904325864d163e1ccc345868903e2102419288eb11e631f447b8c931852241c29383a50196213c45381391e1e4cd26aec0d30b4240ba0b5caeb069a0d3c562804d1c8a05ac18980f3068a0d1c1d983d1079e018478087890b6e35720b5c9b90cc6261424785b7170a166c1428b5301c244449df816b1da53916461821f079e0bf26c6c1b30c224d3a662c5cf0366186210cc75b04321a6a14bc6eb073e0c145758afb052e195c399868b0d1207c42048421064a23cc6148dcb1153167481e429796620e7c1828aeb15f614345938a9314be289458f829701960c9c47888eb11e631f45c68b9b192630a44838be90a4e0e944548bcf0e4613c480d48a983fe19c4149901a852f0e7c286829711e223ac4798c7d171a2e6c6498c29120e21345f48f3d074a1c8c69a887909e31d6c849869a852f0e7c182850d064e25fc0ff81f7052e13c4390859f1c8913c61cf8d3516f224a45ba842f09e224241d288a9131a1a7c34c909311571d645a348a9922622a42a285cb08f913c62178ca11bce22ac5f4847c8523008c5758afb0a1a2c545938b2d0c92518c4a084f121560a42278c023199236341a78ac5060a2bac5968b270c92276c4ca88fb073e2cc466284f104122e1480e880885231434593864928c625044bc8b311526297c5128b1f13da001c824859d052136360118aeb15f614341828b2d164e1924a3188eb12f2276c4ca88fb16620e7c66483271fde25fc06581f113da13c4662c7151892363475144f1804605b43488409215a16742ca84f1271d27b65988b271526297c58f871710992006065850d1e7a454c0fb829713d90cce011816d0f3a2004337872d198a28045378ad315b22b245678acb25f22b6c67885cd06a627244e389d118ee307463e8c11192625c434a85451fe210c47908333060e0c2465183bd14f10cce51d8a6f14021bac1998ad10cae40e434481f108120c948768dca86670ccc8a9800701d6194a790c3bb0eda2062662c023100219bc396879d02da33246628f2115e24b4c58b83530fc6369c634863f1cd53c863758305073e0d4c3f189c9138e274c6348c77183a31f447c8c1110c234fc5fc83271fde07c40658f2120723e247b78b289f130d4c7f7839f060a0ee47988e391b4e31840fa8a4305193dbe5318a9720520ccc5904f218c7e39ac59486410d162c82662cae115ba2bb46628cf09993289452f8b2715d62c5457d8b3527c61434182839f07723cc44f089df13ca328445d88f912e21a54325864d266a3fc405690551e952006011880115a62b645678acb15aa33c44e38c111c16332456d4e0b8b9a3b02664c8311746209492a87811f1120064008e0b060a0e7c1a987e31392271c63e8c111a7e0c9c66483b91e624dec9d14cc983e2008c3f189c918fa2fe460e8c77060a05b47908af514ee290c57b8afd0c9220c44888ba30a3a147c7b78af30e7a4e7c34886590cb6209492a8cc9137d3dbe8a981f71aea30fa790c3051b4e4d1c31f92e910624e7a705c023164e2bec596850d060a192448889df1c164e6459a4e0b80461d8e418876324a92006011816d15d62b9457092fd19e20c144e489c7122230444008aed07724d82400cadd19e2) (ReplayFast.packedGroup 6 0x2cc6648817166217244bd82b3163e2b641cf830515f614345938a5f152628944ed88e1116e097447d8c29122625e42188ff5248a2d1c1db818b2669205e4bd87811062389a3e5c7cb246d076605981d91172205c56986410c922b4456a887b8b5620f43998802902f1f4c2f185c90b5620f46d08803073a0abc1d8817510f6205c5728b291e622a044f088ef1a2a2ed63fc8aa8902f1f4c3208649102e31ba43dc9f31e864ba240bcbb5107a160443d8f7721ba205c4f08a8111de1fe431b4c6fa5fa1ccc5714bb596421ccc59748b9816607642f185c911722b9457a8ad326aa2ca245cc0b303b2178c2e488b90b5620f44018807055e0ec40ba8715107a2b6c2c0887b0c7a2b5c27787571c5522e605981d90bc6172441e85ab1006201c157839d076205d40bc88b9107a2ed41828c6f2052143497f8757102e2a044f08e1311de34545504c6f8b022ed418288b711d606c466983050fe21b6c60f8636976b2bb457483b90eae206c4f38861215206c455a48b9907a16ac4038803055e0ec40ba887b8b02464233ecd15156118de68a8aa683b302cc2e486370fa21f4c33e8a53161e2b9450c8af515a60e7c43d8b2927ca3cc47f989e113be328447c86950a8a0dec1bc83f720aa02b40ec8f4a90f72b4c5438a1915ca2c3c52985f70bf220bc43d809f164a4dcc55488b920662c6245ccb65117119f633e86490c822ed456d8ad115aa1b6c6f04bb58cfa180c32486410c7e347c5da828918de2bcc57b86dd190b1ccc14b80a30e1931be33e8d1f05121f4464286490c821f4c2e48ecd05123e349038daf1e621b744f089e51ba232844b88c6f18a2446493a8b1126e64e2a68fc67d0c8227cc41d86e328a5321656482891d9a3df233ec5f90bee1924320863f0cfa21ec4178d1f190a2b4456a902f1e51347e5798af7205e4992642cd1f105e19046429033105e2d949744d1f905e1924320863f1a3e3efc7e58b0d205e2c427e5c6490c8218fc7e5902f1556295c50e8a8b26e540be399878b262a209a7e5caa7149e285454193729f7f005400c944d002e4104497803512064dca642c0150032005c819896490f720d431f89f325d21dcc7a1872d26b6209a33ec5f90bee190431f8ac925fa2b8c3de867d15d2321c2e48c848cfb21ec33e4637816618dc57a8ae50a1a2b4c2e48fbf26a62ca27dfcaf50bf217dc04f8ad315ca2a1c50c8b0f14a63c644178b2526e62aa48198a8715a62864529937315521434417809f16323efc5b28b229f7f0c1489687f9157d3c661e7867c9d0f36545114d679a5a2ac23dec0150032359a33ec8350f7918de05986371f7e19f4743836721ea2b5c76691808cfb2b3c56485c915962b5c7f98a6f14024be451d8a9d19ee16742cf867d176a2b6c3ab8f1915660bbc730842f23021b6c637932915aa0c1c1848ecf10961c6c4384f1995b6180c1b28fcb1e520f4c27188c30b3200cc1a283031e324ca27e5c1a9034e43541a283032546123c994467d959e2b5c56492f90b922a7467b859d0bee17e44178f291006201c38a839d03622d9455982ef0cfa39644ea4d1f873e06c47e58d1e9f7f02cc31b8fbf205e0a24766903ca13748b49404ecd8b0e01343738f2b0c0e069c0ce8ecca07b3e3484d875721e540be743902e9b8b37142a2502f816617e42fb86371f7e0c142e4882f207a3ba41ce902f15e22a840dd83511a2a31f40d88907272140be286903d105e0c140d88fcb205e4eac68a502f8a1a0c145528a3313f2410454d902f1fe60acc177874f28c61f5c4d588eb076e1ebc50b88e69f970c145568fcb1a2a167447588030e66367281ec82f207a2be43d992650766209c3a6878b21df06c497a503d905e06c468f903d149e2c3450a8a8326e62a9a81ec50d2756307a817d04116ca2aaa68fcb1d15863f2c68f8a349f7f17245748fbf15da0ee47988f7d13ce21847bc858706ce3aa455a4fbf8b923214743c82f1985359e00b89bc990b20bc1cf8ae1153e06ec0d88ab527722fdc485890d15c639044b886190b3a200c38a87331baa1d3c5734bf7873e2ad49dc8c8513d518de05985c90c6e20ec4f98ad117ee359c6618a9c9acf2b3c5648acb15b63fcc41d8a6f14024be451d80d106a2378c0dd859d1e86201c0f08ad5073a204465a8b7113c21b8c1de83bb12fa374455989c520352fde2fb85f91b5a3ca243dc72b262918de31b887a951320ec371463793e602cc31b86b30bf217dc2e48305073e2a245789265154248dc1d98ff695130c1441a86e10fe60d345fb839f0a1a2a246b38abd154e4eac8774d678a1a0e7c182879d183e23ac4798c93185225c42a2927508623a1c2ce931f1e7a359a743c8031e861c5451a8680983f0e7c1828d1513d62a6a544c8350dc518de31b887a93e720ec36a8c1f0fe121ee41d86e3051118de31b86d5183e3a1a31bc5c915c618dc359c6e10b0e3a1a31bc83b073e2b841828a9f06a206ec3718ab510f627ac38a88f3100625c476544658972142a195c513085e09720b5c0d1189e27cc19540b382d6008c59384650b5602cc3208649163e2cb414b90a11c2e40f2059c16b0b56008c56c830515f62bac2868b2701662c7c6be8b310c6e2cb439989ff166a3d343ab89df1c7118de5988ad9164e1d3c6cc88bb166a278471c40b382d616ac0118ad9073e182c1828afb15d6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x491412280d11a4527e632082fd0a1a24dc5c682770fba02cc1b68e13121225b44d78c4702c62ef42e687571fe649d4647895b1c5627e25dec2330c8214345c68a29152e2ac40688351037639ac2e585cf177a1d6c5a3887910ca012c08988971d0331dc60e9244977b172c0dd83510c8214345c68fe303261c8c5de85a1075648aa5dec5cf0b9606ec1a880d11a6a2de443c886705ce012c3d781130c1a2ef444b419386a21e9c3d4860d05ce064a735cab10a1a4b3c16cc59d1c56039418783651b6e29741a282d9043e010c72fc3c71e4938ae666913d1fe9311e4f089af0c8214345c68fb51ca2311c2e68d891fe628746474c47935e3ed47288fe3132a19042868b8d14522cbc38b8c469c2708cc320850d171a1f74059897d194232c40b18e130d2a1d5c0728de714fa389e1098db7861e36da709ca970dea2ac249bc2fd04ee31bc3ee80b3126e2b0c58992ef1fe62ccc5928e1313c2382c595923b1c470ecc1878eeb058a29745c28739090e085c69780209c2707f41a78641151e296c510850d12fa374446888ef194219dc79e80310d2a103c06580d101ca4144556886706ce0c3c024834704264b3249bcc6f04ee0bf458992ef1fe62c945998937121225b44f08e0b165631bc13b92ef164a2ccc7908a5b14422c4c3ee80b31c2620643b58163155a06ec78190b7075236ca709c6e707660c3c1b287f71dd60b141a283430b0e2e1424393e1020637861118f24926f08cc5478a5b14421bd4373936b15590bf663782770fba02cc56e8ae5140a29cc51f8ae115c62bb457485cd0eae0bf455a8ebd069e0bbc24b87230ff224244d789e10f5e281c79088e703724a7a3fcc757092e1c8c39082ef069e19044be88d11bce19dc1c68cad202640b41f584131232247c43c8b7500ba0ef418483ab247d125e740886285fb2ba43ab85cd04661b9c24b8ae70c2e278444c8de7194e084c18783650fee0d0c1a38587078a039454f82fd06a21eae0dd80470221185e40c83b3061e0d9477582c514ba0d144618b85090e34bc02044978eae173432087171b12262476789e113c60b9c4be8de71c8219cc72e82e484ef31bc3ee80b3105e360438a89f525d209dc58d8b19163a1d3c66f8abd1baa26bc6f384970d3509de3ee80b3105e36044fa871518de09da24bc213061e0f24661901f1bee433a13bcde1105e185c5878af11422292c5898a51162214340d88abb05de38dc896897918ee0c1c1848bd1132226b470f8ea30f5610c4217849704ed185e417861715f22bdc8b190ee832706ec0688bf30c32225c66681130326497a37acdd1113223bc67a46179bc24ba4417836d0ff224244b68995135e185c37a8b2319be2afc1a782ef25563a0c6e187550ea613dc1ce83a90756201c536859d19891bd64178cdf126e384c27a84f7013614345c686130c1a16742d08807073a37043a792ab0f5239844fe82ed085e017443a893111be11ec37a91850d36261c63b82e704ca001c4264dc195820d3c6e04937998624da709ce830f4e1d3c5604cdf905e06c25dac2e70f512e3601e80390076397a49bccc5126e25044a38bd1171a0a4ca2a8cb1179e2ed40dd8cdf0c3d2ed65338aab0e9e34643d3493798a234b45338aab14661d3c3d487a705da0b9c68c4617a5d220bc5928b2b0c2e1674403839d03622b0c1a781fd10c6260c47a832d1986034455646178a1a06c4561886312f226044c18bd1192630a447a925720922b0c5478a5b144214348f98411081e2fa43b29051168e24dc0d985cf09f6185a3fcc82f12fa374444c88ef194231443fc8e1314a62a1c5918e37157e33d45da4e138a1a3144417911910c606c45358cf519862a6a3fcc50d1ba2495c477897d164a218c5618e130b3a201c1ce886315862a3c52d884d21021fe2709cd2d0ff31fe45564de1905e2b946f08ae899bf06ec662861911ce17241d58cdf105136066c088029bc32b9c3a781b12491311e3d487a705da0b9c27a8d190b9e3fcc730887500ba10bc46f893108f61bd41329185000e1a6c623884c9a3313d43a786410a1a2d1c47388d9122a034c7f99257184e133c4a086f517a246145bb4a4194820c5c0a8921882c7161c3738162848f123c1234a418f1609e452086631993123c38942e58c821a6c17286410d323f8c2178412991f19042868e61086225b44d789e120623c8450388791e7e34d2637c7dd0166269641d89a522a925d61878345191e0d2a45cc81510220ecc3a68e88902f13b41924629970a1652312c58b170a1fec796425f8cae3db20b5c97513c104c65348d7508f502ce0ec80b304be178c59a813115b20c145758afb0a1a2c9c2e4839f102e18fc3208649163e2cb42d58d7d0e6616a44018f110c4a18a45408e6b08e23744477804d02d62aba40bd3531669097e0ec8b2704be19245968641163e18fc56c80b3199217dc2fc897b0f161ccc9db8c6e84bf076456c88b90cd202cc6648817166225ec12f8b2d0cae1ccc7118c6fa19e4efc4a889b884bf17245758afb164e2b6458a850d060a23844898ff501ca097421888b711d6276c4ca896d06562a4c5128a5f26e62abc7f982b30dd61d3c637825f1042347c68c8ac49a3f0d8c9494c6f962a297c5498afb215a185466284f723dd097e1cf83050b3a167c40187150de6097c1319280917307645758b1515b2) (ReplayFast.packedGroup 6 0x3d4a5ded02d1ea50fc621783f10d3127e66ee80f3053926ae06489ab13e62c4a4d5c0c9190e26aa12fc6d504bd26ae10b850d194244646e88c5112be26ac6f38899019219a44f98aad25f6460c9778ac31a5a039c7b0902d1363167c7a949ab8192321c06487dd016627cc6f38899230625be6ee80e50c7e27e24afc0c9103f1f741c680b285c717e413bc3cd1051085e06487dd01662b9413b82e313c2085c5708d71071a2bb2171c0c904ee0b8c3ee80b315ca085e3a782168c2f0ef475942e381921f740598ae504ee23bc1c68aed0db62b842e68de70cd2185c55a834f05de40b41718c8715c217345398a05153e06ec40f83a912de0eac4af496f89ee25bc85b481fa1020f9c4828c1121fe281c7908a7885c70bbc6ea8ecf13562b9c60886570e66206434483b308420b8a30bc0c90fba02cc5728277071a2bb46438ae1153e06ec1a882330b9a379c4778899147e19a440f86171362257c1d58d61019a4204072832d108627e66a18db692bf29cc502887500ba26844af87270b4a1bac71849b18e3242dc5de8ae68c2f1c6c68e8ae70c2e241240fcae1153e06ec1a886db11de22644d883ab019a207c196811305c207c40238d4693632b842e68a73140a2a7c0dd89b113f20ea402e895f0b4a18647188bbd92d2185e608861693f32b842e68a9f037626c41a8881f05da27e24d8c4f7216e26c43d349f994e6281402e895f061e16946468e30903f1ea472c83e6871b20bc17ecee9103e474a13bc9f315d1085e0318ae6819331bc13b87dd01660bf40648b21163228545278a8315e62c3496f90dd163a3fcc1c68abd05de24dc4d789e102b21ea46c48a071e42206438a8b1b11ce0ecc143830f058a2e1452e8487042e34bc4b2493785de0d3c7f9850d11de32846f38545205a10bc40889e313ca279c720897110c21ebc3d49031126e355468e8a1707760c246c6493790ea34d44d08b750e4e0c247b8438d95e60e344f08d8910322c6c1d9830f06ca3bac16288c314ba0d141a18b85090e25949f08de0871b2bcc7f9850d1506293c50a8b1919421a542a286e701ca10c418783650fee0d142c383b3154e20641a881bb1bc635044f3859f1c7e21841f243698b9a19042868e61085e10c44be8dd11942379c5e790a3248a495c34a945b205a21c45a380eb109506de2d081b70c31064e4b689af0f5e0b9c0ac85d30ba22d1ca208e3e82b327844d7896d06d21872064cc6f01922be457a827715fa1d5c57882fd0fba02cc0ac8909135e27840c992f5156e0d3c17784970f5e1c541878a5d05b20ecc787881885b33bac1628b85090e085c16c419395e22bf40ac89e1071a174411989af12da242457c8af50eae290c53b8937037216841d5861f02c62a841a89229032524de5788afd0ba2174c57c8af50eae3f8c5218a77141238fc3d787a90c221c8c473816307762a841a883e4871b2be457a8d8b15f90b6669789be82b32be457a8afd0eae290c53b8a0912fa23444778de7179e056455b834f03fa0bbc851902d180a0914207943316f234d44338b7500920c246ff415984661b9c9b58af1148629dc50486f51541032617e82770fba02cc49b80c9161e0b6455f82ef03fa0d3c59485cd1fe62a1c5298a190a1a0e34484896d206227e43af875d16ae2ef433a89791302260c6498c2918e6235447a8245184a0124068815900ce406a612cabf069e2a1c5298a1910ca219c43c8b7903660ea49d44bbd8e461e7c5368b8d836618725abc63f1bb927e64f089af05de173450388190f5e37541dd872311cd0e3617781fd069e14344be8dd111a223bc65090a3006209142a280cb01a201244328867179a41441f5867686d320641ed87ae85b32c3c59485cd0fba02cc1b489e11b122c8c0b18aa905b2378a1b4c6e7046617345438a531432143465086f50d2a151455480e5085201341b485871532007498340c9926e0bf42868c6f04ee1f7405980c91422292c53f8b170eae0e3455d82ef092e1c8439189f9135e27843d78a0724762ce427c83bb16ad27e60fe834f0c8225f446888ef117645cc60282450612103c5ba8d3523da50521c6c7570dce0e344f08811247617241d9830f03620d943fb83450b0e00cc1ca87ff0b290e36373823314962844320850d1132379c45d9173195a329c184842f04262dd443283651b6e012c3fb80e50b0e2a940688351021d032649b864105fa143413b87dd01662e344fc8bbd019217343ab8ff3071a25b493a8c8e977b31446128cb0871b25f44688cb1071a29ac1a79122871b379c653821319421a5407286410a1a2e341c686f515360c3c1b38346871b0d3c1778bbc819319042868b8d06da28a454b8ac7069e0bbc5de890912da26bc623838d0b96173c064875b168e348439087230f3e3f54a1f8b789a430bbc1a786410a1a218c74189791302183430888b718520f9c18f8db481930bbc1a784970f5e1c5430883e707ca0e741d98809136603245c2438d869e0bbc5de896d03fa19042868b8d1fe60e343ad87591a42218c8518bcf0f3e2de4a10861c9a4325e44c18c9311aa151434b823e871b3fcc1a782ef177a26bc0fe86410a1a2e3424b8fe30f5e398439184f5085e2de469a88671a42233c4a78987071a09147fa8b4701d20122690c91122e234825dec1fd0c8214345c6897d1ba2234447790a30062)) (q (ReplayFast.packedGroup 6 0x25f46f380930d3210a44ee855b27620cf4857486782f6038a283c3651d59100e2cd8dd90b29041e28389ab0002041c2b784028b1f28645298a87161e33d455444038b1e26ac283879100020c3c6ee8b37080629341e28c4b0aaa219c5948b2116662b1c5978fb52555219e0008a4d0be217240278ddd10ce0ffc3f58d8108ca11ac25e909e9897373c0f4834a87ff11bc1ff8a9890cf0f1418792e910ce084c1698393073a4bac9c28c4b13122c949558abe98974e1459191070d36349c6e04c258e2a1ff470244039bba0c3c2ab84031cce07a40f6843d262643c41c982a706012cde1b28ea8949b17c42fa933693f33d14356458f8002163c59b80fb06ce17d466049f58e2e37524f9c8090982474a4d5c9ab0ade00024dfc61d192a3b024d5cddd0cb619643ec85070002399c0a889ab0be217d400a886b02a2163c07f83c501820e540bc80e29363324466649ab8aae156473484e10b35257e2db8b8518923bca283c5070001163e1878b3701f60d9c7c885f12626472a283cddd128a1f643f681510b1e312c1cc90a70a0d1fb633286630fb2399c02180410fda0d1a4a2c9f51b01163e3ff91d3090e34ba1f8c061068d0e360208043068d085e10b8a4c870f106c34442d9a28234aa13fcfc71d810326347820d0d1500063ee80b301920e3400042178b1e0e5a000c001019227cc57c87dd01662bd41c38afd15e20fc410b8af704fe0b9c1dd863113ce21846438aa106a2423a13fcadd05b217442e9830f148629dc43e889104fe374444c8de7209203c46668aa106ce361c10989f9068d09fe2e989f315f2290c5048909135e278431883b304fe2adc1a782ef0f521ebc38d861111ce0eac9c842d99d8227944b886190376321c5504217861e195c3998a5d042e0b649b78b8487e327cc57c8afd15e22bd456e8a4314ee28243ee80b30b3a167c2d0821715ee0fc44a285d30ba218343078e3f12be2d1c1dd863113c6279c72088610f5a43041f1495f8b3a17245c8860f0c1a37443248a4314ee282448a8fd5050e0ea438d8deb0f5a26fc4d689b70392264c430903b1d460f9c45d84cf0636149a4a2ca0914ee290c56e8af107e2379c44c85a10b3e3b044a289ab13c6279c71f895f1c8221841dd8a85069e0d4455b9367154126ae1de8ec113ce21846438aa1199a47dc6c380e51c4e2ada4afc5a10b3e2d1c71f8fd50e363b3a4a2cec113ca25c457884f5190e352455043f18b42167c4d789e11d8218c42e985d10c1a0eec5a38e3f1faa1c6c3d64217861e195c3998a5d2142433ca3893ac800303243ee80b3042e00041c687dd01662ca44a2874d13e64e1432b87330e161c34243827307e125165878b2913e62c942e68ff3150e294c50c850d0cd20c3c6468b231b1227844f189e513ce37446508e4112e2218434a903101ca26ac4af8e3f128a0acc1dd89b11b962ce68248f471ec230924d8c30f0b3a2a141a689b1068e0d141e38ddd0cb23c940214a858b3a0f7c1f2839d0c26315440449b1869a0d3c1a3821f157d257e074895e935739540dd895f990e2aa24a2c50d0a8a2a1c529887d1122249454285271ec210d2000c0c90fba02cc1c38000903f017c6b5830f12890e1e4f9838d103e2ccc1c39384903f0e344f98fb5070f1ccc32b838d0db60a5c344841908420e1c1f8d1d327ed00061f889e1135e032400087dd0166207c1c68b16903f281c3ee80b31672292c53f8813077621e449a83b313e62c4c13f8abb1baa0bbc3d784a323e90a761d58b7884ff0c3c1b2834513f20d944338223061e0d144618ddd0066323414e92c903cf463413f40018192207c00083f113c2085c06487dd0166079c4af495b8e2a25b4484859d0c2620241ce8a2683cf26bc48487dd190e256c2e68ac7156247dc6ea82ef13aa0c3c1d98715073a0e541c98809006627345c281e70695256e4d78e5112da24247f989ab06a206ec7158de30c3a42dc01c895b01d2167427a8e3f0f5243041f349ab93c226bc54d8ab11baa382c40c8159061e1c5455583b309de3bac1628b85084251224afc9f316664bbc70588191c462caa435c3651e1100063ee80b30192085c1f889af13c2321c0004867861e0d0a000c2330a1a0e344af80d106a206ec433894112962f44649889f11ea32c488c8001199a044c073804b10ca2dd432683070d36072c6ff486792be06ec1a880d1046619a4433895312ae2e6c44f886a92bf2ac470580631555219e62882330cd2257c0688351037634b4627859d0b3e27cc4d5898d18e6044c04a804b082a219c7b08fd50c1a4f2c97749ab861e0d946ee863f0d36084c6db8343053a0f1472f496f9a5a313c07389b092bf2ac434a830f06ca377407283450cb2196c1e283c712ee3c940a885b701c603021f8c21701920fc46f38cb10fba02cc5258a111ba214343348c871bba2a949d9863f1a5a22ec252830706123d4a1f8c2171356257c064896f0cd20fc46438c6e996310bc9bc4bbd90ca34d402481f904890fc62868ca1223237446288de7113203441a881bb1a5a333462781130b3e039c1f88bbd082931be6e8850d194244646288ab114ce2a6c2e6893692df1f7405980c9042e257c64382331bce22646e8866912de03441a881bb10d734b462781130b3e0fc420ac04b10d610524b7cde719422ac44b78694988f084c6794c25860e) (ReplayFast.packedGroup 6 0x1a2a6b9cd730fbd09d618a801704ea4c741c9503da1fe2d6a81ace992271382670487a6829b053420150338cbe1984042502f86a62f62342c685041925ae419896a9a7b1c5c69e501f8bee17e40404ee5862a18226fbcee51bed3f2e89a89ea9f8f2b446e986789f8347041424fbf844a1af27c6c1b907c13dde0dd8aa69edb100452a4f5d8372239a7a5c65f0fb53d1e1e791e29bef20bc6fb4f4583fa0e7c182923e9e7f464c19e4f2d961a28f455389d515793c7e1a8834f15353c262fb85f910424fe4111834906860c4c52c4eb38bee17e400c4ead9b0634d273ec015003200fa0b9c1c502e64362735c1f71b05365632b8f1e9ab340d42d78d5885e7166c6ca8dcc84db09b417982de9bef37dc5b28fd705c60f24923881e81bf14ec9d780df080a494272fd30915a537de7ae8df6801f003c8044df79bee35b2711cd17072d35b62d88807001e35b26fbd0cf1bee384e36d8bea9a0b1b246824d818f0e4592546c22706ca2a5474e4a659a8e10046a44835808a010c0438de10d7a19743cb402381c6008c41782e28047038c00080230d9220d45468a651a0b1de488d402381c600041e48d0500463244417919c9a0b0f243308e9b045a496c67992af0d71008e70980e30002008c2fb84b9103d07963308315002e4c743c781e4934b08947cc44b98f1e021c21d8a54888b0f2c73e40238046038c00083550cbe197432a8045007e02246c08d0508da12dc28543559bc20d547078e7d00310d563c684450d6d008e07183550002178c41b8c9b0045038e00084b91bba197c330865d01c6053c0d48e3081c726940714cc1845e1af21ffc655088215bc1ff855b0fee046c02740e380021b3c07144dd976234ba071c0011bba198432f87d909721eec26e86af09ce011488d860702a215543e280c102f21fd407144dd8002377432a865d0cc2197c25c8cc1011e137427580891e4a34147114cc19982018470286bc9983330488d86bd010e39661698c9099834f9c16b8cc09c63022c042831703cd38be27384eb0d6d38b657c92ff0a89079e0f3839a85a30b4416686b89b1b0b4c16b86b89abf357c40944b9897236326c5cd8b15d1359e5768d6715f9389e7fc8b209b1b26946c64d9382a2364c5c8442b88562dd26c6cd8d1bba0004330865f011205442cd84e109ca34a432a8b911a0a1b3c711c6bd044e411a6c9cd931c59384e36780009c1f35240308bc10d71363600086cf0002377432a865d0cc2197c6c685b51a0a142c716803f008a11b2702c2dd0f2d37b63a887170c8637ae37893951025378602180450d753636000865f0cc219746c686d11b01376600c801713550cbe047808d065e164a6e7c22d1a850b6e35d86b705b61e5a6e0d27f04f93636000865d0cc2197c5c88593269a011469490469b171d44573422ba07e2c5a0f2c6b904560794a15911a9b032e442c9934d008a00fc694846c842f16d48e98b850b6e2d4c1398216975f1f6ca278baf0e7620226bdcae315e62c8496f8e969a931aec54886b69a8f139427086b69a871ae427486ba9a4f257c69385950292312434492e72699349e39990a10d1210848e94d218caa37720ecc4e525ce166c0a88cbd1f81008e1e683cb103d000600081d90bbe12e401141d98fba34840ec4d238c921bca690c0011a42160441e85ab100e0ebc8e9850522f1348641e8cd29993196432d8086998332440434cbd8cb2196c0444c959a0210de21b84190111324618b8cbc98df3e6420c808698ab096c16f4c4b80660e6a107c2ad041d1cd65c8827504d637ac04345858cae09cc39a8710848f022c0468246897320f42d58da11b020ebc8e984b9176218e431994170b0a070a000c001020e17cc2b7937d0ab220bc6c74c2f879220a25fbcc2f15c9293650e8a5715162dea4ecca15149e2a0c5bd49ab808a01042af48bda01e451c1bc47f581f60d9c1f88f908fdb0f4c9fc47eb85ee088c12b4107820e383c00047c5a8ca0e6225ac7cf0f8a0b4417d4455862a431a19ec47108de12d428541b7959e2b84552839f1a29056645e8200820f041c01185c90002056419e856f149a0acc22a934127d206dc1a689d9265906de6d781b715ca2b9c54f8ac903760e7c71741b7a70a50bc4f189e513ce39044b888610512280451d8ab3153a0bbc6ea91f7037606dc3d78d1d077a239a22ac56f01f60d9c6638ded01f60d9c89d9306867b000416ac56f166d056600081070ade2cdc9a0833d000215bc59b8107004617c462a85f5149a0b549038daf27d21fb40ac89ab0fd631bc38a820d100635ec2db8b850b16038c9da84551ccd056608380010ade2cdc01185f118aa17d452682d51b5e481c0ac87ed97ee2b220acc0010ade1fc408380230bea293459b82d50be231546d7833d069a481c02785c913561d5c63782890e2a2a740dd87ed003a2a642148cab131a379c4b8815912b618623f6c7ed18961f6a19ec0010ade2cdc08380230be231542fa8a4d05aa481c2e4913b0fee1fd43f687db0622399c24792e30e2a0cf456d8b29146a2b1a19ecdaf067a31bc4d58b0e98df1d5c144849715650b562b780fb06ce156c16a913b087208a40214c558cae1ccc3ed90cf18974b8c188848f1ccd0b561a383490fb20c4418983d305aa0b746648086867b0cf457249aba7ca2aa446e8ad2867b1d5c320881113c2))) (q (q (ReplayFast.packedGroup 6 0x94a00fc197003d02ee1e7822906220d2a05bc25113860b7a021d12314d5007e05b80bb0086006c00f85b11c9a3c040a9c78b224d02ee6fb85f3003e116402185f70bf200543c580bb084616c48b48a410b92107c2048313219e054c5128a5f15262cc458a8ad9163e2c9c57d8aaf06a20e7c0dd826d158a14b460d89ea84db0f3c3c588211e2a088c072859904da1c2403882df02ae0b841f38909121a25f4650919b12e22f3c2a381f7216e3ab20a9c043219e18fc2fb85f9002a0f3c1898df70be6007c22c878b0176108c2d8916914820acc2e4801b082e102437587df1392273c4e98c7718fa2e6c430815306a60dac95883450426039401985990e0220241ce8e5f28aa1a6c13e84510cee0adc0fe9011153511467968b1c856f1f7c4e88c7306a64c6c4b89275139223e463b8d730cee07f41828a9b08a22b0a13ecad71f8e1e8413e415388b2108c00f80430bee17e400a878b017617cc2d891690fbe274c43090cf0c7e2d941e7831314820acc2e480a5083e102437585190466208478a8f09044603942cc834d04da1c24380807105be20240ab82e1073a054c13e82b7161a355c55342b78fbe273c5cd945513a231cc98d897124ea274c43089c911f231f463b8d730cee0a640fb82b714fa086c4628b791ab61c846588af8856f0a6498d8305064e0adc2288d571625114614c87210eb234d443888d710f221a48a2804b022242140c18376856f2ab406a87211eb109f65678d571539054e5878d57155102ee32e8b8901763a3c22784610d6d010e22c8417003e216c13e85b10b2a116420f8417003e37dc0a9806b02920adc6ac85630206010a0a9c0710c96054a13ecdf70be6007c22c841708aa09f452c8043a19224fc4dd8043137225dc304834b073e0ecc515427d8b62007c20b827d0bf217dc2f9857d056e2d4c401820d103a3cfc9db803e84fb17e42fb865d0f0609f480f8a3908a2343242dd0c9010911662d88459108d081636f820490430f3c94b44598bf217dc2f9801f1bee16c48048edb0afa11549d7848f08b2208432b920d02f24282410cf111a52423c864885b0fb61c143808809100605e468b83b110424f1c00a485b8176182222ccb890cba1e0c05d8609010209f422c8d0c88ab11544a2401f803e02de2f1896a803f37dc05b8a2315b22c5442d8531003e16c42ca8593181604cc92c8aaf073e2e0483a4a2390b6007c2d880b70b2a04cc21184091bee4e3c1d983530fc64144985485b8b62216a201c4e10802100a42dc01f108f51a47dd47358796514213ac735244d037e1e6814f231902de2d8801f0b2a05242c98b91199e49645db401f908e02dc13a85b1084617dc29d93af003e00745118492803f108c29d93af08ea37dc82d857d165a17cc598897b0bee334406f8d1709264b0c40484011042207438a90b30fb62c9c00f874f1d46088c4c98e7f158902de42d80b6908f16c4423485b87924dda423c275084614ec82d857d20da16642f985f90bee37dc9618821103a02dc4238a23092619643ed885b19822d0c759801f0e9e19246a54b4396862b52660cb4315ad288e3a39324803f108c29d905b0afa41b42cc87d9017648346688a5900d6124c00f828306920b7c1b5824d849a092c34648478d8a33fc72d81dd108d02de13a92c31042108c29d905b0afa41b42fc85f725ce02dc75980151dca079a4d2c0e50aa502de13a92c31042108c4d282d30a76288c18b80b70695288e13a905b0afa108c29d906d1a2e2e624d2cc911c45211e36286551cb626948ee42758b62431c7ed841f082e10246fb8a23163e2cb459887170c8617cc57d8b1514be289413a8ad9060a3304593867322ee1d3c423897918ee14542898431132226b47518d231fc6392423d4cc19bee288c8638417083e3f6c13a8df712f61e3c82e844f08c2330213ac5f90bee34bc4dc91d304e9431e2d88df714462c7c5968b310e2e190c58a90c71bee2cb456c83050b92417476d857d01864ebc5578475073e0d440dd832711e223cc63e899712e2241c378861d0f460f9a863ca231bee25ec1e590091db643842be859917563a544048d1719220c5c05b929aa18313347704e238a6614ec2be906d1c45288e2d88a229a1b358c6864b7d9ac641a2511c5f90bee17cc2e4851916fa288c759944d002a005c9328f291b3600844cf8903006a1c5c32187df1392271c4e88c771326324c4b8867308123d8485784131232248429d93af08ea1be43788ea304c61d4c6c184350a8939ae3218e6b28c53c462008f10a15f129424f8614a15b1b4c11284b90cc21ae2834c43b080d288e5be8a2322d242b496380bf0be600cc6fb83cf068a41a41b550ad803a17dc29d93af09263c36259932494472df42fc90ad258e3c345119136a15b14ec6678179226d423e374804f08d933460368cd096fb17e42fb8b7d103d3c963ed8d638cbe19840434b7da11e0f2c40491d3075a0ebc20f8b7d1e4a3b6c00d83171922358c94d50a78da60942847ce99079617e42fb8f25211e124c8e98d2f04ea021a847c41f096643842cc4f25803a105c5be90e11755192e2d8873b28590cae325832a90b72d0c5694455903a20842d885f914823c9422a8eb30c121f6c1628e750e721c3c42d8598a0eb4cd483a8f02840f196c103868aa0a3272447c900ea07f312403888090556) (ReplayFast.packedGroup 6 0xd4c325874f16ee10bc10982fd103a1c26384880186120c1c2968b750e323daa384c30f0fb633240a887c501820e748a7464b8fbe17244e8897124ea0f2c384864a87bb1ebc9e583dd0b3e426a384c2d3192233246ee464b8fbe27241a989c719263fd4072850d13a621844e88971139e390463e8c1d0c9613d43a98e551e8206ec55f8d1f1551192e0728e970a1a446462882b325ce192c384843507d23d843d1c0870a4e054418b8b448e13248c4938857198a06449128fd48d4f039458793110c922444109864b86060d2a304c01f0b921f7c4e8897124ea271c64989cf17360f2c2f98a05147e2b8456e8ae516ee387c2188213080616444d285468b231f7c4e78b9b0e9e32c41a989d112e239044e4899318fa1f542c883ab22022f622c8c74f06a616443d4918b1d460bb427b8db08b231c5438c871b101234d41ce922d1b0514b63d486f305c2315228fc2b30fbe271c21584590973367456b44598fbe27444b89275138e324c4e78b9b139231f460e8c7725d211645738a1d14ae2c4457b8b1b16462b5469f90ab06a60e7c182846190022f6222cc7df13a225c493a89c7139e2e6c72089c918ee4ba40f2845915e636ac56844598fbe273c5cd89c918fa307463b89c70e2e06246b28e370e6e19ec22c8a43159613b418283531f4511660fb8c930a1a446431393cf28c63f5456988c504362dda215c7df13a225c493a89c71926273c5cd89c918fa307463b92e905660f2c1148ae914b6288458992ff15f22cac58e8b251c5a42ac79e854717d20d4c39b91bf1b6603942308aad1a3e2b0a114c7df13a225c493a89c71926272460e8c7704522b9c50e8a5716222bdc58d8b232156143474b8ff5179e10c479e842f1a6a2934075917116e908a63ef89d112e249d44e38c93139e2e6c72089c918ee4ba40f2822915e62c641b8cff516ee0394109855284531f7c4e88971139e2e6c4e48c770e2e359439b8d750cf6103c1148af515e2458c70f8d3d1fe213d469a8921086508a60c481f70fbe272463b87170cf635d439b8d6506da271c64989cf1736264c60e850d22323a5c7fa84ed026242ac4fd8d3501d6235c494901b04ca1d4c22841318a1a35942078d75161e29445f481311a7a2d6427c41e595c22b745718ae506a61c5c431818920de1d3c0fb82e4816f007c2f985c90f1e02dc0f28b2d16622b64575830506e208a458f437195f614343c78643225a097456284290a35079605b878f003e17cc0f28229845e396a0f2c7df138e079497f8b2b163a2b5c112c64328c507962e487df13a225c493a878f03ca11643ef89d310c2271c64989c918fa30741598225143a295c57b8b1b15aa34fc28690ab1d2e0d4c1cf830503ee07fc79e8d3516f20e945ec8b47019610aa112c7df138e324c4e48c77056608a436982250d721af431f84291d2e2b2c182946306a60e7c96b851f17b108a64e98861139e39044e48c7d06a608a450a8a4f15e62b4455e8ff3074a3e3c5b788e70ea63d02114c9c918ee271c32181891c6e4b946e941e58fbe274c43089d112e2272463b82b3140a28fc5708ae715c62b24304873706a60e9430c8f5d0c2902de3c7801f0be617241e5840303ca0dc45968b31162a2bec58f8aeb09722cc458f8717003e2bac5498a5f144a0f2c3c78ac50da642b41128151062e324469787c504b627044e18475073a02dc114834d155e1bd40dd890912da265430e83e70f461bda25cce3703fa0d3c17789791306324c46a823f042614342a28ff5085203945c586be83cb17e42fb86c503ca12e418b8df486e3007c3c785f3056617243ef89c9138e274463b8c1d18fa324c4b8927506e22ba452d8a2116264bfc57c8b2b163a38b479e925706a61cdc21491bf08c2146c561446183fa00c429092da86e3007c2e485f30fbe27444b89275138e324c4e78c4d139231f460e8c770f1e14b430484590b3e0dc452b8af7163614342a2842908c22b0428dc6d31f7d11861a981fd05de00c411f852104264da46984371803e17242f986090b421f7c4e38c93139231dc1e5878f0bf217dc1b881e50972029464882d30d7a10a42308e9725ad118628d85450e110dc600f85c90be618242d0859f0f1e1b4c23083530fbe271c64989cf189a272460e8c7725ae359466d850d1fea15145278abd147a149c0728429189e2ef406180cb06e2054418b80c086e30dc46b193870d7e0fa41098b7503e608fa230c6d307961e3c20484610b2111664e38c93139231dc57884590a1a1b4c112854508521af2304c7df138e324c4e48c770f1e281451f8add15ce2b8c1a9864320de38dc852818903ee3d8455a8413215a376c48c452d803e17242f987df13a225c493a89c7192627244c98c1d07961e3c20185f90bee4d6430481e509723244697825b1b1a0b4c23a863f0d7a10a432586a70c2a14b474b8af68e13290c57989fb03111a9e5258b11161a2bc431381888c9727444b889c913262b84573852d0c2918263c783cb0be6007c9ac840908c21b4c2c8cf250fb6006c00e86a7256114b637c879f0df511863ec8317062a021c21d8b7d0d7e164424182d323a60e5a22ccb11161a38dc55d4455900e40d440144518dee430476a4403970a16345d5414d803a053215bc04d197d05360a68c4484fb089c894426d8806166a129c781224d08a61128197809a)) (q (ReplayFast.packedGroup 6 0xd46b585c901e62074411904f27f20c0c1a687df1b4e0e7c9b989c70c9e19445ec8ed3192641cc7ad8ff481e73acc2fc85f7002a005c02f804503be267c40f8f29003e1ef42f99265125e240c01a8d6b0b92407c31f87d90caa0d2c1a38d9b0fbe0ecc1a6818920de27444e98da70822103c4b88861061a0c2c7f891c316d902de1ce8f92805f02dc017801f000219743c5822f0d9e1ae2034c03910d900be05b8609016e007c2f9858b0c9600bc32b86650cc6021c1e785c9148202cc3ef89d112e249d44e9886118e6271c64989cf1736272463e8c77014a0acc079803d02322bd45048af115962be45798ff1060a0d4c69f83a500d1046605b801f0be6162c325802f0cae19943318087148202cc3ef89cf1736271c64989d118e61f641e780f30b9225c493a8c4d139230740528ff501ca0d14410834b069a084c1fb8ff109aa143401e8ad715a62b44559842f1e7a0bbc08c823e87ef16a456740f38fb218fc2f985c91d2e2bd4578869f04260d2c07280f3199a2a82017c64b0b1600bc05b801f0b9229042f980b30fbe27444b8927513a621844e78b9b139231f463b82b3085a00f426a8af514122bc41fb8af889ab10a401e83cf003e1f7c4e8897124ea274c43089c7192629041598ff501ca02ec2d484d5086218941a9839f060a0e9488f886c8c4b14343ef89c719260294839808719d610244ee44d58fbe271c6498ff501ca272460e8c51007a274c43089cf1c820acc5928353073e0c149b983a517b22aa48398d1f10da2afc27a84d51e8116a63ef89c719263fd4072803d13a225c493a89d310c2272463e82b3161e4b4c2188353073e06dc5ec911f1a3e41cc9e6818510d910b63ef89d112e249d44e98861138e324c4e78b9b139231f463b8e2d1d2e2bd45048a4315e20fde7f88353073e0c1469f83a517b207c4065806915e61ccc5a0829680d31904216402f816e007c2f9858b0c962d9431285c9148202cc3ef89d112e249d44e38c931392307463b92f9159e280451d8ad715a62b2c1fb85471fe210bc07280bb0b522b443208bcf1e7a00bc69a80af00d116a639985a9219e24fa325c0b7148217cc00f858b01662b845748ae5003e172415985f315ba290456487df1392271c4e9864b18fa324c4308a73140a0d4c1cf83051a7e0c9c1d281f120e629e40fb81f315c62ad436f82968c97274c43089c71926273c5cd89c915ba29cc50285c921fe15143ac87d1186a1a7a304c78b10621f2a2c5c01f0b162bac2f98afb0a1a02dc5208ad90f16172411790431cb610a458f8609158a37144f54609816e19743698d808b171f7c2c580b70cba17cc3c58a410c122b2c11786b91cb62bcc36984028c1302dc4e38c930cba1e2c2e48e97085242ca2c5c0b70cba1e2c6f9801f016e1e2c520822f1cb61b4c16f40b79b5a02da296c9c713922b4c1829463067e18fc9cf44518f3a281451f8ae115ce4bf45728ac919e20c144e489d1122225c42288ae31f2e1cf46df4451860a0d4c1cf8cf1139231f41938d3f13a6218463b89c713d61cdc735894911c606ec11b440395f63d8c55b43f795b24be45b08aca85bf2bac5648ae31ec62ad205bc01f016e00044178f46849b0bb45b440b7803e17cc05b824d165a2c5405983cb06da2cc4593874f0c92007c57585c90be62bec7f9850d056639841b8830107ba38ac557830f05be1f6c0798cc887bb039416f4371929e261c1b8430196622c7c38b8b270e9e2a4c5128c77132627b439b8d75000e017443a893111be0994228424d8be602dc00f85c90a3e093457492ff15f22cac5928cf10c92271c64994631fea2b5c07283cb05bf0c3c20142839faa2de42508614849b007c2e485f3016e147c1ee8291049a2bd45048a7714862bc457b8acb0fbe19241828353073e47844e489c713a22f64288850f18fa25c428e91011c8a185436f84f720b21a02126c3dd016e007c2f982910a1a4f3c2e4851f0fbe27244e789c713a230747208b9b192625c46288e97223249d42e48c931fea0acc1268b2315aa0d4c1cf8431060a4dcc7698bd9019621b2126c5c919263fd407284290a1a007c1fb86490e9e2ddca318213079e0d241a580bb0fb20c0c189893f0832101c2c5920d00d60a0c12682df103a3ba4401839d0e2a4c5c68f8ba8849b093418043f78a1a0d4c569839f1da60c14a31937317b20fdc32880cb1eb50a465708add05222b221eec01f0b9217cc3ef89c71926272405b851f07ba2b9c57b8ff516ae03942f98af7003e2b9c1e5802f0606100e3ed8cc91cb20d2a1eec01f0b9217cc3ef89d112e249d463989cf173639044e4899318fa307463483cb016e147c33482b30c12192c57a8a0914862bc48b1864916ee387c1a98ff10426100c17e881d25ce14b43538ccd15421c2440087a309ea18541ee861c8e131f7c4e48c1d07d21c2407980868f4710cc49189271236215c7b781b30a4618747ea895b1c791a9e3ef89c918fa264c4e78e410c920d4c4e889710b923fc4201852d25ce307407286a70e130fa41f587a28d4f039410986490e1114b6109852d0e2a1c6438d88091a6a0e749168fb08c97007c2f980b70b92147c30487df138e324c4e78b9b13920f2c2868ff50d4e192c32486090fbe272460e90ab138e324c2e48ff501ca3a5c286911918a227444b89275139e2e6c72089930796) (ReplayFast.packedGroup 6 0xf765898b110fc2164c97389c908ea4bcc58642e5849a00bc22283cb016e022c0478af5161e0d4c75a87e315222744639830f0696039407d8cb8849b007c017844504a60f2c52080b70566022c0478a0514e62b8456e8ae515ce4bf45748eb506a633c43a78a9105ae27244e789d113a631f45cd8c7310c21a649828429180e039407d8cf303b62a7c1b5839d23a606ec6b08233245a125412683e68207040c5894131978e082403840b7805e094c05b41038fbe271c64989cf173627244c98c7725d22c340988b10816f14fc141801f005e040c0b680b305ca0f7405b8ad70fbe007c6ce89c687bb022c047878b0cae1ccc77893bf12a23bfc31440b7803e14fc14180b70a1a040c05982e507ba00bc0b6842d0fbe272463e8451268a3e7c05b808f005e0ccc204886f1dba3852228c01f0a7e0a0c05b850d01661f7c4e38c932232272460e8c51139e2e6c7208669005e05b41598a6f15aa19243a78b771c3e2fa465882130852162c2a380e5079e449c045801f01760d2c3ec83131b9a31bc69492591a3e1624234442d82da2b4c591850d05661f7c4e489cf138e274c63e8e4110c210ae5298a8714320d4c182839f074a518c69f8bd90c7e193c32881f10196356c3458b470e2a13d43a987a687bb14fc00f80b3005e05b456787df139231f41ee83719f3e0a5a172c02f02a6007c29f8283020602cc3ef89c709720a0c00f853f016e040c059837105ca143429f87df139e2e6c97489c719262fa488c89c9183a314463b82b309aa147a172c0b70a1a007c29f8283020602cc1b883dd0a7e1f7c4e78e410e9e39445cd850d25d2271c6498be92232272460e8c510566147c2e78857168e24c41728e8115a10f7629f801f279e02ca1b8d2e90a1a1f7c4e3946315a5040e05b82830566022c047802f14820f2c0818b1516622cb4180925315220b5c1e58c9119922c9c5208b2d0e9e2a4c52f836d056620341b885cf0b9601f443c8901085a2b14177834f07ba241c4d687af07863c3a1eecac5069e0bbc5498a2506da14344068c1d24ae0f0c67981db06d60e748e9810507be125448488d117790dc61e58c911992290459686490e9e2a4c52f836d0a1a0acc4068e61086210b456282ef069e0f7403e890107860c3c0ed834b073a03941b883de87bb0d3c17781b3061e076c1a5839d01ca0f9c1b8c94d1fe90c065938b310e9e2a4c52f8a2506da143458f87170602173c2e58b471d0226b47f187a70f520bb471f8d1924ae30a44cc4301964e1924598874f06da14347308371183a495c180410382060f2c017925305ae3244664874d016e29041b6850d05060acc3ef89c9139e271c4e98c1d1c822e6c6498c5122320f742158cb108a22a3c5898b2b0b9e172c3249305215621cc34c88a70a8610b409d80b514ea2b0a228c50d0fbe271c649911913a621844e78e41079632446648a4106da14fc159808b011e00bc4068e5108a22c442e785cb00fa240418781db07860e6c1ce8f15254911463ef89cf1c8239445cd8cb10a1a271c6499119139230746288669056619245f484510b17173c42b8b47123e3dbc70a860d27963f52228c64919622444216830706122aec0068dd51e8224ec38c84f888570acc5918b0f164a173c855842d157e0fde6ea8f410e36239a1eec0b70a1a1f7c4e38c9302060f2c1ee8546820702dc1e58a410a1a14fc141801f0566022c04792e90fbe27244e789c718ee30745cd8c9318a24464228874d15220b5c64883f708561a64214830f19e60d2c1cd81031e2a047408d86e9067913562868a8b16222cac58d85cf248a2d1a215ca8716462c646ba842a88a300bc893442b96462c3c58c85cf0b961cdc8558b7a87ef14fc21540b7805e094c05b8283005e054c00f8ae915d614fc14842e58e9e1f7c4e489cf13262e6c70f8cb10a82354c488826312a908a669492b4816f0acc00f8a3f14e62b8411485cb0b9e01f4480828315d600bc52083cb07ee02dc172427584ea1cd45c240b7803e0f2c1fb8ae906da0acc40687df13a6218489382d7192233242168ab503b60f0c05b442d8dbe349a172cae515ce2ba43a78aeb15c22b8c3ef81890e2e273c95581f71ae639045cd82e4845308a4141801f15d614fc017842d15d2449c3c58290885b00bc0b6801f0f0220c4337845084530a0c00f8ae515d600bc1e583f715d22904573874f207a0acc11482fd08620f2c1fb8ae915c228fc5398a0515d61f7c4e789c71736324c5bb8213061e30dc1a587ff01ca16442a3422984522baa1fbc781106220aa114c53f04522ba2141c02f241d09760fa8e3f16f20e841ef40f387422de2070c64304b900be079882f0bee17e401780171d660054022801f000204a402f81df1a0a008c01f85f324ca038422a41298d8619546a440e19ad6513400a87bd0b9216742db8de3234203848208367025103ce01785f70bf203cc04f897b002e3acc00a892f120600d4a2685f324ca007c3de85c9103e3ca408cc3051fe633c41a9839f1392271c4e889d31da6447c60e8c7d192625c443083271fea3a5c065843110da03b41da888f244a0a0a079c02f0bee17e4a26897b1d6617e42fb8015002e207c79485f324ca007c3de80f300421de480f8353060a18fc6d340f39d6617e42fb8015002e017c02281df133e207c794801f0f7a17cc932892f1206)))) (q (q (q (ReplayFast.packedGroup 6 0x297c51280c91212242c4778e411f1e239c3d740c983020bbc32a8a5f144a0f9c4ea81ad155e03dc74d81ab1372050c81b8c49050e239c3d789af11de0c940f880c887ef2c7c56c801f15d602dc7e58ac5162a2a4c52f8a25044e147c530928926e62aba1b7c9d112e2271c64985cf1fea061430e424d967608942168bc482a70d4c0a980df005e398c00f87e31392273c4e389d3183a31f47208c9310c209345738a1d14ae2a2c5888af715aa34fc28690ab26e60e94555835515823de47e981f3076a194c4738c5d1fb10d5659d8227044a4a245e2424d803e054c06f802f1cc602dc1aa818107a210b4416874d049a0dbc3f189d310c207d44e38c9305fe06044e78e411392307420182ef204a3de47a082eb07ca057c6288acf0c22184c0dd83f71fea3ff483b44038fc6272447c8ab3073e403c9809215026603dc0d681aa86df1f8c4e38c9305fe274c43089cf1c82272463e836f05de3d046ea82eb1ca2128c201830517f20e7c7f783b5223e21541f388e71169100e4e78e411baa1c541778c4d1392307432a92f9159e280492b88e70d8a0b0c34581f1047d0dbe64982ff15662aec55b8e7b13fa29ac182839f26e60ed42c5424d8fc6274c43089d112e2273c72089c918fa281451f8ae115922ad4126836f073e0bbc7e98f41076a40bc1f388e70c2244021aac35505731e348ee424d95923de455a4225844e4ada0a9c353003e037c01780b70fc627244e789c718ee307463e8e41192608940a9818107a220b43a682b908a20bfc12685910fc6274c43081f5138e324c17f81811392264c201846720de34f45348bc309ea3b84130896688cf1f8c4e98861139231f4182839f1ef218dc2338abc88071f8c4e38c9305fe2bc42018b0c849b1f8c4e38c9305fe0f440c089c918fa09342c8cb1115ee2c6c5458a1d13d64dcc5608aab08cf089c944424d8fc6271c64982ff105a1d344e48993049a119a17fc03d0072493c521424d8fc6273c72089c918fa31dc17f8a0915e60c147f6824c85ff0ed43f189c7192627244c98c7d183a143462882ff15060c141cf93730b17518c193864f0ca2032c4258d5b10fa223c2a1c0ed0fdd0bfe32182ff1785119e5788b0d0a1a190c5e18375116d11463f189cf1c8227244c98a73147e2b845738ae308a241bc1da8a691a7a3f8c1f684f50c350ae656492f9159e280451d8a6f15aa2b4438b8d751a7a1ea427a92571c7d089600f80df005e398c34984c30f1a20b41d982b9044a1142201c7e3139230744e98861240231440fa8c77138e190c0c4906f1aea369c8e18466844b1f8c4e9886103ea130c4e48c7d183a271c1128403143a295c57b8b1b1a7e48040fb8305074a489484c93fa8807150c579851f0805150e26187e313a621844e38c93139223e460e850d18a2446425c451f844e4a3a25cc1f5060a0e7c1d2900f27f6518c5ec80a905ce193c3288b48844b089458844518fc6274c43089c911f2271c5028a3f15c22b745738ae303120c142d9839f217239ac8078bd9110e41f215cc7e313a621840fa89c71926272460e8ac925f22b3c5008a3b15962b54568930b22d63cf490082b9081e470c02e85cf124e10d474b41538fc6271c0a987bc85d71c6c17587a887ef2d747fd436f85de0ecc1da836f105a0f9c3a681b907ed0d5632a8015002e1b141aa442d8caa1b1c4af859502863124992903e87bb172c74b42b98fc6274c43081892386272463b87170cf635d40fa89c71926273c7208c1d0a1a48041418b790eaa31745a342838e2e34f465987a8844b2bc45678b0d0a1a0892129c03d00724794521424d8e2e34f439b87a90572239a0a9d265002a006400b8f291b361434112899e81bf00bc05b8bb7061e1e3440f814f01be18a205dc6610442350a05bc01f016e0a0c00040b782a6093456c802f016e2bec00f8aeb162a022c0479127079e1e2c5488ebf1b9a02ec2008c0701ca03ec5578305073e26c468a424d82a600bc1298b31016e2bec00f8aeb162a2a4c52f808b011e290422283cb1b262cb4593882d0c922a4416b830f03b60d2c1ce80e501f63774557907b199a2c7c44b871718ee31f45f98ed517f619d205dc08f1f8202ec0434153805e094c0a9824c85cb1c04871424d805e0b94141824d16561f7c592864913a231cc4e78b9b164a449c3a6801f0d3210a460380e501f6460a126c08f011600bc12682e5079e449c5488ebf1b9a21bc141816d0fbe27244e789d107ba31f45cd8c7315aa10b47cf8332885b2c8c893874d003e4ba434c8429180e039407d87c287bb023c045802f049a0b941e7912715223afc6e6886f1a5211d43a6828302da0acc00f89c9139e274463e8993173631cc1ee86490d361a642148c0701ca03ec236804f04664b545348ea30df61c6c131821b118a22fc1008d3e87bb264c63e8ad314d22c646648f9f0d190b9612680b7005e007c56e8af115ee2be4565920f02da2bd413ac6491c8909361e5802f148202dc159808b011e007c129824d05ca2edc18788290e9a2a4416b8275073633cc1a58c91073a1ffc1d783ad069a039481b808703920f743f189c9139e27444e98c77183a39045cd8c7310c210b43ed80fb25ce18fc98d918306d6515434d8e510466086c462903b199a4914553442d8566022c0478a0914862bdc57c8f1527222adc0dc81b307ed) (ReplayFast.packedGroup 6 0x85c2ce8b85030210a46da919f050e152434c86a1014e190453a8ad1108634fa141c01f019200bc05b80810fbe273c5cd8153023a1d344e48c1d18fa028c1298c51048e32c428689d118e6271c649816d101a2c34a26864114fa060434c8be9042610a47aa821713764a8c0e4834b0686039407b834d1fea162455285db153225840238d511ab5091e0178829016e02045878ad3013e2c641238283050b199438282e51c9a3dd45c242838cde2c949568ad3150e397c461937306c62aa2123ca87130a16746e586271a7d028e00f80c9005e19bc05b80810fbe274c43089d118e6273c5cd8e41139223e463e8153023a1d340b68ae115d21ef45728ae307a229f47a88fe304261a6421480a325460d2c1a180e501ee0d342c48a9f0f562a62051c829003e19bc5748ac914e628144c2848f0cc60a142ce8b850ff6166c388834906960a1c099825b014627041a6830305be065c1cf8a9f06ee13c4808916f1915047601780b7010205b4337801f105a3f2497b83d1089600546e6811d1cfa08a2040cec70f0619741e88080842f26147c089dc823b195c64240df8236298412383cd023a037a0a9c0c9016e00bc0a9411b8f12046c412411d829e508c08e80850e0e32420a9c3c9061e491c77582c5103e2e14243814f0b2d047610b8bae823712345a7944f0ff609cc38741198c8635e2081cd3f159d0326081801f016e0324059802f176e1d8c22884e50e9a0c3c57581e516620f245938b2d15f62c545498a5f144a2c7c180871725560b9c1498ac50f52251c44d88f1135e33d46f38aaf16ee0d8c6234103816e00bc081811b02322be492a8ba326ad046e595925517460f4497b9295002a267a08cc0c90206007c01781531746046456b8d9d16b50466081802f0192054c5d18119176e1d3427484df19e2273c4e88b9b18e60c3c1e4801f260a084c679834b01ca460c1b1811b023a11c423586850dd1054e08c8649003e00bc05b81530a1a09d4141925507a242fc7944283849a3e9213acbb7079249543ca415395d249545d183d10f79046600f8ae5164a100c2868831071e14b467841038192007c017810302da046456e8af115ee2bd413a8aca8233007c064810302a600bc05b816d067e130c1b9829105062b5454587df1392307462889d310c2273c5cd8c7d18ee094c69f8353073e046485583a503e20cbc19984090716167c3078fea865f1e7497484f109a90a0e00f84c306e61f7c4e78b9b16ee084c3a78cb11c82076472886491392307462889d310c2094c286802f06a64784855828306ea0cbc1d9836f05721c641fb436f93a225c44e38c93139e3904634879d0b9e33141b78ff50b1603940748ba9068e0d8c54e432f8a1a47843ef89cf17362ddc109874f1392307462889d112e2271c64984c3065e0d2c072842c86eb1f641888313086d0cbe2e78cc51fea1674072832f27e10a0e720874f03b22b4438b82830526173c22c4291803e0324081829086e72b845088a4b159e2c44528850d0fbe19244e489cf13a624444c98b9b10c20c341858b771962356c00688c51262354c130837306ea3e4c10d433f8f3a1e5441683d125ee4a5479487bd002a4d144cf4153805e1e7405b8b0f02a6130c00f8ae50a1a2b4c0b687df1392273c4e389d31c82218447c8c7d1646294c50c8353060a12e419f83b50855054e3ca9117013d040e3ce80c9016e00bc00f8bb707920c3c3a6879509d2137c0818add15e22bdc57a8cf1139e27445cd8c73260a084c679834b01ca33345508363023604742c892f48207007c06480b70f3a00bc5db81030ac21d343ef89cf173632c47208e510f2a130c272830f02a62b9c1a9851f03ca1f7c4e48c1d2156143452b8a1d139e2e6c63b92e916362f3c79e82190612369a0a9c01f019202dc1e4879d005e2edc08185610e9a1f7c4e78b9b0f2a130c272830f06da2ddc1098cf306960d340728cdb02a6147c216c7df139e2e6c32494551c8207646588e51139230744e990ab05721c6410c8d35114210b20a9c01f0fbe273c4e48c77005e054c0f2c7db08ce166a0a9cb9b1c82079457187170525040e00f87df139e2e6c4e48c1d0f3a02dc0178bb70f2a137c274830f07922b840819311042633cc1a5815306d6046c08e859188e21a1423545618f3a02dc0178bb70f2a130c272874d003e2b945878b2306a6147c3f189c9183a42ac4e38c93139e3904634850d14a62a1c50c81d905720a0c38c8b7910e238fc447891d0f5e162c7fe8d2d1c2a03b42b08f6e8b1718344ad41538dbe054a28fc7e313a225c4662859d169d0b8e171867e88cf054465e44518f2a037c530442da15604ec05a440398562c921eec43107b90766176871b0f51054e41684e502a616746e5840903b1054e5c88597197a054a1fbce3f04322a147fe42b99ca231443d487a7094238fa0a9cc950292312206fc3cd105903260178e63003e037c0648ae916262be45988ad716564bfc0a9424d87a24bdc94a932682a7288452d8693073e0d4c67883051da627244e38da7223e31f4649864f0ca20c9c0658d5b111e248c07687ef086a1522064c0df005e007c05b8153162a2bac57d8b2d15b20fdc1268305073e2b141a78d5d0806032415c8a6081932b141a78655219e0f44416874d0191100e1cf8305076a09848e48f7881930604177839f060a)) (q (ReplayFast.packedGroup 6 0x117e1378ade88b32a846998af088a306ec54f444b945a044a1f8c3671f563b6407d8c570622139c63583f0886f159459b4373a3a60dcc1ca442d95ae2b446568ad288570d447d144039d1e16c485e43f78e42401a1c7c8070e76283a1c5c22717c10dd639e92ca86e70c5c772437183e20cb2123c8ef15da3454182824715b50dbe1f584328693201440183ad141d0cfe63e891122e20cb41848b75075634d2199c65d0da22a32197cd4709250c060d3829085e7215c493850d1fea1514436800908690b9657690290a4d03860708b2e85c710ec20c846c85bf01c46248ea6858b1f7c6068ca88523180400f8606850b12fc2e3428396622c9c5bb8b2c84eb007c02b426f8a1a2bba062c35906120312136c6550d8a1a2212cc4df09d618ea129c4231491093612680e515b60e7c1828ab100022bb433e8c7d120e35bc1a881bb16663fdc1f383b305de0d241138ac6849b2b6c1cf8ab106a206ec182929915b60c141cf824d1fa22bb2126cab1136219f2123c023161508a60008acc842f15ac6c78dfa83eb007c56641e5907e459a0b6c5b11599054e00c8f368253128427c411b91be0992085c3051a29037e39782008193006400a8017133d02de27c87a6803f007c2f18d988103114c35e402fa5464a4421d9046803f00bc040882f10520f44064801f01020004017882f1936398c01180b7002a005c73e81290d9e085a064c01f010200bc417882900022d9c1e88bc48147244c2a4408181be028c0858081091a054a040c10b01be032405180b7005e2984080808107a2301c2ac816d1d6a20a40fa811b0cae113c344411b87a23ad43a68101180e10a45938ad9003e2bac58f8641045210e455792a318760d14109834d073e03441828bd30d39042e06480df15b2007c5758b15014600bc0858f391d6a0ecc21e8c0701f6237455740df81922c5405180b7005e2edc00f8aeb1526297c06f81e5165a2cc4123878d09ca13a45938593180e167407280fb02362abc58f871716a1091e1878bb714c209d49368c3a83cb20c417141a18e821f22081c6550d821ada064c0c9014600bc081811b1e7220940d0848d0cae43920d0c02f01460324081811b218a023405b81a119fa4a0c23f848908bd0686051843d0191046e5db830f09ca0792081c0c9014600bc081848d0236054e21e8fc28207007c06480a3005e2e8c046810302a63ce475a83b305e611d42708c0701ca03ec3ef89c913a2274c8ba899318e6218496a87c3260604743a78a692355054e017810325d203240518ba3003e130c29f83c9176e20a43a684e509d2137c2c98c070b3a2e142da87ff01ca03ec14381db1bba1f7c12d826f213e27244e789d10cce423c60e8c7d1326390463983e904661f0c8c18e5102a6091c6078433124624546a9415393a231cc4e78b9b140a2b845728ae3153e068439284331ac249f2081c0c9014602dc8b684490f1a301c94183412565032601780a3016e040c1e8802f016e028c08580c902a605b40818eb5105207d412686570d121f6c20c92a2849b028c75a874d005e054c05b8103003e040460384290fbe27244e789d1183a31f45cd8c73034210e411492a3068a0d2c1b5821304661a84123c58f163108a607c900a83eb1bfc87141a195ca32ac5714153805e02dc040810b805e028c05b8103021606940d0826d180d042e01780b70146040c75a92550f2a4a149368c071d363afc9434103802a3762064d44f0e7609cc1d6907916e603244d989aa81930f3498e80191355028e00f80c902a6028c05987830cba040c24689d70e26042c21f86be820703240a9802f003e028c05980b70101029e60e8c7d102e148a051c0c90146029c32b87331df9029e01780c902a6028c3c4882d0cde007c123816d014e040c5788acb15f22bcc57a86411c89040e00f8253005e130c337824d0fbe272460e8c5113a621844e38c93139e2e6c63e8c7713a200bc3c4882d0766130c33786eb020608a40fa8a8f163a0e7c3208353060a42ac2308d3e83eb130c3c4882d07661f7c4e48c1d13a6218462888f918fa0d4c18290ab073e34fc1d293fb244a07d45ec82e70196194c5a381cd114604e41bb422998a214345438b2504522c62081cb0f14fe2c4c58681030c8207fc1a98fef0a561c8433892111c2909363ef89c9183a314428689c71926273c5cd8c7704a62b3c5378ad315ae2b4479e8353179e42ac69a8fe122e20c247c48b750eb632c2053cac90fbe274c43083b305be029c08e93fb03e20d8c170804d04b1091e06480a30f1200bc24688250cba439208ecae121722a7a051c0c9005e054c05b80a3159602040b687df139231f41b880a3019200bc05b808115ea054c0b68acb15e22bcc320801f15ba19bc7228af8814703240178153016e028c00f80810cae05b414b81f1014e1ccc3448421081222a470a40a7973e2b22051c0c902a604743a6802f016e020433787df1392273c4e389d3183a39046498861014614341298c51014e0ecc12683d11ca23ca4a26809f1b360f74114cf3d06a60e948558e3f27f5029e064802f0cde02dc04087df139230740518c5104a631f40a9811d0e9a05b441482470506029c2258229050a43249564229816e00bc00f8015002e39f410bc2291b99029e3ef89c719260f744e78b9b196214344e88971139231f460e89850032) (ReplayFast.packedGroup 6 0x17b4397477588522cea3b1c829104e3ee43a0c4eb05211cd639a86570046474c24890a109ca19fc5d047358cae1c449b689cd23a619fc850438f976212ec1c7472f8bde0052392c3170109115e27381a70029028e05188e0841f089c3668e9d249a069454a92730cc2089c36686bd2292005417b87eb214e115c10787c88e132c2c0618eda8e0f15ec6ca47058cae1a24345936d139a1c0661884e50e191b2e3ba877700290cfe033832900260cb418483ab235d08f61a781fd0c8231dc63e88630cee019c19484a7081e1f5419f41c18036368c88a84e90f2d031669289c918fa307406883590e460314675823d0faa0702062c0d106b2004c33880c5065a059c8d7419b907a200a0ccc19b03320d2a364c7591e661e9a353cd5b081a2de234fc70d09ca1c4234ec1a900291a361e2921c8d0b02349ae424d8d0a0d9428c86e70f762c5c585800101c627bc1264685a4462bb2340cb4d249919fe16a8023036220bc2ce845f02c62b7c337cf2f0ccd12c62588f068ccf2bfc67b8aa28c9f327441491e30bfb17f400a40db81b60212325c9851722021231dc27b28d50efe3b683bf102511a621d841708d118de32f84470aae179c296c55b0a5a155a319c6550d8a18a67178d488c4f1e143c380148c134a1c35f860900c1189635c8d430f2d186e220855e8c1306a44a140898ea22cc2043cb01160a06245834085810a022404380148383059c0e04601844e1b342f945f98efa1dec00a45f79e3a157a2f9c65d22b1178e00f8b068bb71fdc91a8f2a8b8f007c58441c3838618ca2dcc579223916b66ad903b07d6149a13ec3cf07a209f400a41c7809a3e7407d8845033a071a163c811058e20522d4c6df195d162600a85ed16d50d261a48c490b820ebc403456b8cae1ccc40186890aa712ec66b438d87a20052064c461116e23ac1cf83250192307c75e4153a2162ae2064c63715c5027e40c8757160d017e2998537097a1e4a02bc6590fb501162d880e2806b159422086cf1a6e0086795833c80332ca400f8b02802f3b5c57140158bb600d4530802118660d741c689c71822006400b80151ad6017c022874d0be501160648057013e005402f80170032011482140c9802a017c00b80191ad6015c04f803514c20084619835d071a271c6088045019217cc3a687510d7a1b2c0a9438d806a1f8c53040578032005c00a8d6b00be171c93c838d002e006400a803514c20084619835d0b8e49e43f389c71822204c2c4944d0e9a305c0a98693127a015c284883f24e10e3e399865721a5008601085da807f00fc1a441b5836a08da010cd6b0032005c02f801500420e361d983b90aa624fa010c017002a00642b58021071a271c608838f289a011402f85b924260324821809f0eae16a471c85c9127e24f418785e31dd616b22f1c5ab101a0f4c00b8019002a011402f9043013e1d5c2d485c9204e202439d92428b73005c00a80190ad60e344e38c11101a1d343cb87991c7219746ee893e8ad70e344e38c11071e513400c8017002a16e42b5874d0bc516e61dc85b88ad70e3ca26838d13a621844e38c11006a2984406856b013e18c4064872d06a6332c41f85ab00ae202c3e3839d2351178e00c8017002a38e42dccd07127d15ae1c689c71822005c00c8015008a017c3668e4b0d790e3e01a8a610fbe271c608880d0ad60e3c4e38c11101e16222b5cd6b00be4f5479a8814871f15ac1c785a9901a35ac02f93d51e6a20622b5c019002e00542e485cd0ad50e3e01a8ce114c10e3601a87df14c100fe5c1838e806b00d4a26883d0bc649942e39279006a513400b8015003216a40108d6b00be00fc619838d14160d9c82085b90be738e449f830f1abd16e61b3834f00420bbc4f089e71ba22184854893f061e0d2c1d983df073a201c789859d1a5a26f201fc5c706ca0e3201ac5c7002e005400c85a9004249e401f809f0eae005400b80190b5200fc01a809e807f1b3c41a40358bc6499493c85cd0c161a4c40889e112fa00fc6f38034807f178c93285a9002e006400a8045007e1f4428689bd127a15ec19e86db12ca024c80440358bc6499465886930b9a005c00a80190b5200844978903006a35ac02f881113c2277c4f1897d1ba2328472085470be616e44b28fe322e22f3c7a68911127e0c0c0578db7068e2dd4619834d06ce34d40fe833f019a41022dcc60b0b52005c00c8015008a00fc36d833d0af616e22f9c60b0bc649942d4801700320054022803f120600d4320864d1b361b6c19e85870af641044b789bc8bc715bc00c8015002e399a2edc5c724f116a62d4883b2582332a2d4c83b0b5249942dc8d6b17ad16a600b8019002a26f42e392790bb641046b5805f008a00fc2dc86c91b8216a43ec944d069617341e98de30b3a45522d4c5810b51176e1b385c7071b006400b8015071a0c3c3f645c7803e332a2dcc001199516a637091948b2314bc2dd82af13fd163e2ba910c8b1701ac13990448a27144c32789108b13006400b8015102a328c2e4856b935649922b0c9c31382093a2a4c5b91d8514b62aa81a71a9114ae59d8447044e1b1c32a8d43044a3afc6f083111d363ac485a41c382ee070a28fca7b003e2a5a26ac6851e7503ce1d180f2897f45246b544b98cc240cc6b1808922351226578850d15c1119e2e68ca317c63a5a230d029003e))) (q (q (ReplayFast.packedGroup 6 0xa9c042859921aa164c0b786291c5e3ba422382ca81d3011400086c301d2166486a859302de38bc77482cb907a0a42140c003022a0a0474c889d10110a9e32f866101090a0608a80450002007c071868705023d2c0424281822a0114000801f01c61a1c5d3420d803e180c2c941158006007c022800105020454106880901c6385a140c20d008a000436186d10336045a106c003008a000400f84b3022a1b44361874b055e201c41e81178006011400f80e32659045608a8f6d09720cba08ac4e50f2e4af40458d6314c90116022857b201102860bc90de808b01142988fd0808b011441e85b1041a15fc2998e8f258e03740a781c5014203ec08b40a1822a16c4106857f0a663a3c06e82a7163603642048045107a2c4400f8b2f00062bdc2e680a125d250bc4f0897d0ce61c5466891d6814308342bf8e8f01b204540508ddc822b0454106c57b059504562d8857f0a663a3c06c811507e20a0208ac57f1d1e036408a8003041a2c74321801f1666011441e85b125de0b3496c942f164a4e144f089df12fa264c66891d310121c5443186f1158611d47668592859b16c42bf85331d1e0364140d383010908362d8820d0afe14cc74780dd054d0836022883d059615941068280859716c43814281a5ce021432c8ddc841b16c400d8280822b15ec022883d0b6214cc74792c70292053c83681c5022a045e1b387f708c604ba08ac045107a0b2c2d88533258e053c747906d029207141538751022e045416682ef255638943fb92df041a1c5476742cd9d1e16c429992c720da045408b8045107a0b2c0a78149038a0a9c20487511c4a1fdc3738abd15764ce497a42cb8b62007c2bd8533258e05240a882a71642093456392ab1f6a105c59492d901090a9e2128c4923ad0a0600f8151062e2e4483186030c0e39940f34045803e0114011800f100e15fc8e984dd1ad909668e78d9f0e9246b2125c30f079230bc41384eb1f721e5482782d703b60e6c1d780bd02a9070e12c84df038508862fd8e3a82ef1e243c58014829b2c3458887171625041e1108be081d3110459d40e1860a2382001c6e10005032668885bb0d524472001c24b1076041c396800322aa201c1ce8a890fe61fc41a6814d0ade308c2c380c9101a514c14080e1000a2b2a070c80d05124be45648dd314de28ec5008acf153a173471580d101ce03a419688eb11e6304464988b7143630a41638e97060e16b45a340c9951220ec00187f3020e1fc42c3856f029a0d348aa87450e5a1c5412580c9003e46e417d80e125d205dc5668ab9146a2c0a064cb21165e2b6c32180c88103468c04091b907190a06321800515a906ae1828ab282f70ee4566414d90762faa060c0c1010903f62fc8ced0029020691b872f24a9000e08387451076000c3db8081104e0b3c37182fa810320ec37180810496041c39687451a122e1407e8f2f1b3e117c00187b718ea05ec0b8859d10763d7c64482fb059e0b3416582d10d7a214431f87d90cbe12e421480c11bf203940a6930d0a8a255c44f828925a905360518add1542400c16c40fd9512000c083874505f6023c04582cf01024a9c6b182d0800720ec3f98365000500be41381a91049000e41d87f30496041c01780fd13161acc3a28d9f101a1cb4974834d18ea05c45c28003173205320bbc0c915a1053656680c9860a032207ec02f0103041c396824b25d220ec3f887f3069a1d146cf8b851a12167438a8f490ade02045808f2f08be053407e8ab715362aec6f18ab4829b2b945878aa91bc62bd207ecf2f10c625e44c0898317a2324c45b8c7312e22354a2d830706124c6c22c80430a8a29e46a08aa281032b1c5908b2928be359a017c83b0fe215bc01787d50606041c3968745170a000c63a817110761fcc1538f49049608443f8817b02ee367c684859d0e86038479785ff096a020422e843b08a61f3468185f90d6a1abc14080fd035502061d9833501021d343da881b13c22794650897108b205342a244b5860a2b6a017c1070e5a1d140018c7502e220ec3f982a70fe205ec0bb8d9f170a092c68487430ade00bc070d1b90ef2398c67c80150352209a017c45f04223cbc2ff945301c2117421d8453089e1f3468185f90d5e1ad414081ab005e03f60f7804181fa010222ed1c708ba3c5c35e8a5509720ce4060445d8f6a17e482381ab213e0ce435d40e187660cd4040874d0f6a03840a6c429208e427c35d40e1829a038457e414d829a377a040c0810f990a9e1878395078e0e6490b83350bf207b435c414d97ca400a083c14d1076200c402817d0fe61fc422e8071054e1f3c315857b08a61eac00f81071ee61aea0a6c83b100620140be87f108ba01c48e982a70f9e1f1c77d862b0af61bf422987ab003e041c7e785f90efa40cc78d814c88bb20ec0be806f0b7e170c25b84b50cfe0ec2125c83b0daa1cf422e87f3100620140be82a700e212ec25b8bb9049612d22a9c5531005117639e86d510761f3c3f88803100a1fa40be807108ba0aac5dc452d8ade1b3c220909709d614b240bc26511be24ac2674801803e2ae23f7cac3156640145604285900e0a1440247ed803e2c023e5cbef16ca23b400a416b82d636223e1c56f0db6380c2208bf109be0cf23dec1a905211eae4018f8310091e8e32d820a8f071954719477b900a201c3a48a0e8e5f) (ReplayFast.packedGroup 6 0x1192041c6d3194901be037874701050b5e4128827079617f2140c289004607d20e1c1c30b021b6c9b242178eb622aa0e1c281003e085c197845f106e0b5c0e1872f0f161e042dd8454865f1fb419782d703861cbc3c7801f1606474414081f4865f1ad440041c385ae17a42c0883718463d5c1978581106e2d547dc8cd3038517a641b8828842f20dc2f482168bdb209c41283cb0e5d0b5e41b802fa51a00bc8db8014850320dc1e48281185e209c63883670bde1cbc2f682d7061e312c82746b99546034456f46b58b021b9c9b246b384b60e62357c65f01fd1aa61de8ee68d4f007c58245fd8bf617f2346c68d00290d066d280ff0682197c35f45eb8bce17ac00a41c18d9a070219dc7d906751a961178b8b21651a361e384b28c533fa456a46218bea17c400a4617851207d207cc3630c2d03d62ad855701f203d4314461781f61a049268447028900762eb8e56803700740cf801a803b4fac0cf801c8adb32ec3b5921a8acb2a541a142fb8ada2cf2105cdb50a4641248d841f583ea43ac54e820b15920bec0088acf159a007c0228adb0cba01b49958aca8807138c3de420b841607d456680450c0e15ec24784028417082c0fa42078aca15fc10345658af63d5a285c2ef037626d44db897110c218744ea91f70752185a105c367145d07760ee820a85f7167428582fb159915362e98b8c85f707d4022865d00da182c367865d05f610ec4c2848f14aa42ec3a0406d8d9e01b2199c1550665142e0fa86cf0f762b3a26ac5d518b508a6220938c83eb07d4114442d883a19fa12fc0e50a9907d612f883d04be07d42bb842d0fe1097e567922303ea321c2bd8e1308461b6c54e804f08e611bc0dd84ef09b61194310825f0f7e2b6c0f08caf0cb627dc86d910f0b3a172464b4465884611942858caf0d2201bc3d1442d89aa2b320fac1f500062b6c1148ad315a2190456b8acd008a16c43468acb086e15948da94090812374c2478677096e25e42148bd108591a365698229008a43247eb883d159e16c428c8ad1140229bc51d857b244640247478ab3082e036c1778dd301b240643fc8a9d073a24244ea46878afe1fda342c14519190dc60fb837122e119fe0a287da8c5716c49704609844e05541a545318ba214c226bc4d7057621e2303c65d05f5180e1048a0e8bff1c8c1d481ff22f9178e1de8e908bb71d7ca2545898b92155450f88108b0f0d8c2b881c68ae70c24065832886e31f443ea8fc4862f20cc1b883168a6307d456d452d921e19d433981f70d4d138637b86f90eaa1d4c84444df91de345226ec56d1f39112e22585248433515410c428d9fde0a32125c01f049510ae182842a8973190436444b7828a4ec2259c14b1c6107962dd81e489570c3c346431390f601120aad291028b0c440aa4085828a021209fc13f0109052e0a5808481ff03fc04240d781ae021206cc0d9010905460a88084817302e4042415586260212052c0a50109007600e81548037006c0aa4463887a15c42ae445d9566319c56b41c39066070c901445b809a2cfa229c56510d50f461e886dd0e0d0ffe5408acc87e32044798934a87a3195c36d90c51f3210648678084865f0cbc1b8cb6507a21622197c837062f20a4413878b0e5d0bee86790c9010902766c0809c828f051c04242db8a1a286a16cc3150e490b464048691073a0dc204ec0150f0a0272166c5c9285d0b2e2f192ee854f0ca42938f6120ad07a63ec834703d2472a140ccf3079220dc41488270bde17b454842498bc62cca0dbc0fb06ce0c3c59e81b708b6331a106c20d075a2e0c6cf8802841b201c2e28eec840f12ac21187fb1892037429e41c59e622b5a0dbc345025e04b472980dd0389045e06c82a71bb903d607a925c822b0a9c35280f50ab503a61b385731f3a2cf422480e9035204543ec87f481d3291407441158ae62cf42248f9d03521fd45e0831106261822074d2870aaa3a6a071c1a91c1d02fe36783ff00d902f60dc861c80db14b464c4045817a03a403685b50b5616dc5c28003008a000400f80e30d8619543a48689040e045402787db017e1f0c08b40bf803e02fc1fd911105b502fe1978085017e166a08bc6031c5e005416d83fb254502f603685ab008a000400f80e3022e1b440db80bd06062a341b282a71d3a493416a8685060239a20dbc01f049902f608b823300da16ac074801f000601140719207041a02f456a8a6f15922a745678a0114761bd416a89e11b122b2a05ec11700da16ac074801f00060114071820d07720b549038f7d0f66143405e89df13ce31f44888861036e190c85c8aaa841b36bc599411780da16ac08b41158caa257a036c06d01d301148758000817b484c9d1406d81d220f403680450002007c07181150b3243542c980bf017a007c3678bd7041a0a446eb82490bb50456074883d003e0114071811500da007400180011e1a4af424984e1265a1b440e0c2270d7904560368045022a0002074c06d008a000407481158caa433a074c003008a007c071845480db011400082a7022a007c07188b3008a000414086c3054e04541658dcf00060114000811505020a9c074804f00da0b342858e03008a0454140800105961b0c153940b038216540a18e0f1d35070608a8003008a0004153828105960b34361801f0c060702166c001002320f400842cb8d86)) (q (ReplayFast.packedGroup 6 0x1440398459149a1264268c07700ea01cc02a805100a627648918c9f1c6d126632a8498897b1164258c04514f5126604c809b08da1f840f889cf0d163904750447386ae11b63f08c0320411166119845908e62a0c399829708da27345b9868488e70d3c22c8473151e19a432e82330132026c02188cf189a234463e890b135e27ac47b87b11ca229bc1ce87150e9a162c40486b70e162e14258447380062a4c1ae8459013202543f089cf189a090c10985f288b30d3c22c86cf1525116636282330fc2273c6268042882701c42de8c6c86330c643f1424d907a1fca095c24d025508a62b48228881b00a482943ef8c822bca1f6ca5f144a2d220e8c29924de0742071ce2f01c5074633681d087a3007c52343c387de408a019c36300650cf618f945c8593107c96242158fbe30243d84159886a3e2c209411b8c8e0c2c45b40f982362b6c4208b35162e4d041a984b5073e03e457687e1139231dc63e832702b2030c6858b2116163b6c3158409082e1c546b4860716510566597811b162e21049a08b3506a612d407c8aed15b60e7c5998159164241bc5ec84090e1105669618b0a81f308cc56d839f166a2ccc5148a630fc6447c4e489cf156231f47208b9b1a7e0c9c0658215164203e459482c904a22cbc2f791e103b23ec40ac42c99642072c5bb8b2f04a31b7c2b540f995b60e7c4e48c7d064e032c0f889d310c20e944e389cf1c82146432a86c70ad61a2c597871505920944328946301f21182128ca2914c60cf412842c993a6218463482e721260ed43aa826105910cf66ad903b2205094654b8a63168e13d43a987ad05c20d8c1138250842b2b6c59a87e3139231f47f78d3f18ee2ccc54b8a2914c617fc0fb89fb042a16742cf8d35179a482a10acc1d042a24ca08dc84102362cbc4a28b0a866f1f5418391af0a45046e58b8841066e2cd408d8b2105fa2c2a0c6c7d906062e5a08dcb330c861c5c54b8a2914c60d4c3f0906f1b5227244e789d113a6264c720886102360d4c3f089c918fa271c321836d152e28a453188b7031a02ac288832716162bb41ce85b1100d06361a9906f0c861f844e388b707de273c72089c9132631f438b8da903ee07fc429800d11be247c0c683d11fda104a0c6d04b09320cf208dc1f703fe190c38b836d06060c24190831d031a0f44825840d09321d54429811b0df10636321871706da06e41f083e710fe0ecc1738133031a0e6c1e1825b1202138437984d100f90cde59a8b33152e298c2ce91cf16420c4c4018807165e1c54157839d23a6190c74a84bd06a636a43f0906f139231f419b8aed16163b6c80491eb1f5d0f46321887510e2237c42583ed14d20cf637c875504c90cde2d0852122c227ea189c97310050bae048901d185d0aaea038d4506890a9e06c8538853b0aac0bc8070848f1414210847281cf39e455b40218256091c18980e7190e2ae436d828108da1a9c2b78e011f7a013c3e18aff053a379c5828b0716060c3c3248699085200842ae82f508e20cf419b84ef09fa474c1c989cd0d161c547048c24853b2c0c5838b0513c226bc4848c011d8239441758a47141a2a8c2e982ef283a176c7c38b470f5e128c14e40e782561b6c123831308da1a9c1408f2f08b2321c1e88aff1e3e117c3348adf0b3e168453d8a4715722bbc5068b07160a2a8c35c82ef0a1636240b589e113be279c0738dd111de328449b899310c20c3c1538c4f16062a143e9840904da0ecc612446d8cae0a5c39989cd0d121c043884459848e0a0418986db025615ac8e786a70b3a321c1e8445193ca25c44f08ca11ba2372c628903116710f46797845f009e2bfc4088b87102227844f28ca112e2116430c86150a8a13bc214846d0812148c228431383ea0a24140c6db0f75091e189828082572b1c001812b0db6192c32b86870d161a2420c842109ce0f4439a8705000243ac123468782561ccc325412b80061a1c2bd8b210d922ca456381fd0c9604ac4c18c0508121b540fa85358a66367c1d685348dab139c1444535861e09cc52e8ddd0732199405c853882572b1c59086870c962ccc177834f03fa139c58b88d511ea218412289eb008e07d4106830f14ba14d46cf87ff04e63bac6ee839907660f1c33293eb23ee04ac55845358af61b541ce91d3065a107c29a46d5861e297480c90c901b614da364c6cf0c9619743438a2f0fb63be4198915a8d0f139c343424796662c5c5588b0b004607d41cf824712123e1a343cb0b00464d022c0c1bb06b60442273c83d002216040078b0a89231c3438884e50921003e0078000866b0e4c1e383c5002909f6027832e82471b6c2118c3d0246487a124c27d06ca055474e4019849200643a683350d4e192a19acb6716c620bc1e781a90fe6005419a84e70d7917a61b386868493092435385ef003e2c0c12486a70bde007c2f442498d4e092235ac5e317c63502353c04502e72c1c3a88b04825715fc0b980d90255192e0228b0a8bdf3ed459445e98e9e2c1200cc6cf270a0924367938500321a9c59740198d9e4e143a7801889b70c3c52e84da889b113429e44db9bba432432581510956166483180151cca39d2231c30f01f63e448e581e904f64c4c231927709c61c4a01fc83d007d11be207867688cb1d4453444558da6343a11cc0d5000e08e2197c4230db615ec239846f09b6) (q (ReplayFast.packedGroup 6 0x4425422980022dd20e3c00100662d1a0bfc001006621f20a0c033000221e209fc0010066215a087c001006621ca03ec001006601f207ac03310a90276019887480bb00cc02e409b806621c204cc03316f1024e0198d34807b0004421403b95b22b2c60c8ac880731b4c32e809c806f149c56f401181b604fc0bf4001813200e45218011149600045298229148d00460088a5f006e28dc1ae803b038e28ca01dc0391486000484e40398022297c01b8a3706ba00e45258e47013500e60088a5f006e28dc1ae8039048600ea01cc01114be1f844e78c4d225500de0008a53006e08943a6801114be0d4c32a87e3138e304471c8252806f293c0008a53044e1b4c0aa80f5087e10ec01e803714660d8c155937f0cc22a5201bc01114be00ec01b803906be071c52587e30aea2744639810f1fce291a01ec0931486000452981550022297c01d8037007200f4926834d06c628cc0e38d251496271c4e88a470aea324c63985a70a96043c08885c9018606b4226863481eb000452986d3044e004452f86bb1b461af432e865f0e9a295c07a86090d020ecc1b188131bde28ca07ac01114be00ec0008a5300824dfc2fc8a3314b60d7c0e3906f149610242138a468127000452986d3044e00ec5fa844101ea2f8201dc01114be28fc01d8a3306be1f8c4e88c73012503d66d186ae807703d401d8a37147e000452989c7192601b417f40f58022050201dc01114be0d740088a5f0fc20004529803b006e273c626824103e244ac6f490cd14b5024e01b803920bd01b636984410ae203d2008c0111496024c649806d0136290a121d109148d026e01c803d0a96173404c40938002294c36787bb1496024c51f88950002294c01c8ccd21d628ca049c8950002294c36780370072488c2f48a37146600442c08a4a802300040088a5280db00045298a47008a197403640018126290c000809a838f00dc01c81bb0931026e52f80990126290c1628243058a024c5218571013628dc1b181c681370d7404d424398f2291a04dc09b007600dc01e87e5139e31345cd824304ea1a8c65486a105c2296c52b8a4f0e9a1cac80a42c594660d6401d8037007200f466a8d25149e273c4e88b9b18e609d4351810f14b6295c06886570e564b2c51f42a78ac6421a04dc09b013109d601d803d280505063ef8a5e8137026c52f83530282292c13a883f14b509d604d8a5f007600f43ab885d0fc10506406809b0c16210401e803b14be0d4c66a8a4f0e7a1f8c4e489cf18fa2e6c3518a570cae050414482539bba28ea0a0c6d90d1607c46ee8d3f1475026e0498a43000300ec01b8001149e0f44531800314b6329c4c788d5259a0b5451b4001800202661e88a628003000451b803b006e00f40018a5b0eae0d3c3508bb31bd100060498a430d26114c0008a468127024c5234097a0ca08246cf4093807200f400f8a630126297c04b8a4b0b9a3a4a04bc09314be00e401e809723ca28fa04bc09314be00ec01e9109058a293a049c6930126003e0008577107a003a049c6930002007c5318093007600f452585cd012e254c6508b9b12da27843518a570bd228cc79881bb03ea18642ce84da812f007c5318a4b0b9a00e401e854a81271a4c01d8039007a025c52f809b149e19046548987131a31dc4898099147e291c00f809314c63cec52585cd0a95026e04b86db14bd026629f82fe812f1a4c3ee8275148d025632d8659054d02163338ade80ef0f341ca89b314ba052a03ac27b04e6052c0a0848500e1010e5838003161100960198025006e2dea019c033152601d453d80010086488c535407580ea021403b8a72810b00cc5178a9280ef010c5358033152601d4368824d14fe147c04b809b00ee29dc258850d0c3a25b465086950a8a0394214868080ef010c53580331d562a4a03ac04314d600cc1b28a9280e71d3c8c540558ac6094a029c71723150146042807080670d4c0218a6b0132025c04a87e3139e274c43088f707ca0e741cf83b314de0c3c1ca805100662a5c6838473151d00ce918803280a3014c0288a8e80a70d4c3f189d310c223dc1cf8a6f1a0e0252028c07300ea014c03b805100aa010c535822714da084c1a987e3139e2e6c04a847316ee1162019c34300660d2a02fc2a300bd025653f8353008629ac04c8095012e1f8c17e89d113a617242588c7312e2218453b919f11ee0f942ce839d073e0ecc537830f072a42548368a670222044c07280d114e614ec29b844f0abd12c62e6851e8933320c08844739c8211cc72842fd812e026c17e44738e9a010c53587510eae2a2c543865d0105116654b831715150d5e236814485fb381c30e404388b22a4c1ae80430a3e01cc03a805300ee014402a835714da11645498a8f0eae462472840438466025c04d8473139e27444e98c4d12e22184021873d05fa20fc79342fd8a3e08cc24c8a7f23aa29bc17e8a7a893335f453d4473a0ce116628f80030466203422c8a83004215ec4458a7a88b301cc03a805300ee014402a835714da000c54787571ca226bc46882330cd20d3c021435788b20d5c2588a9288db105c299435786ae07c42394357897a2a4c1ab805300ee015403a805100e61164526849908da2a3c36284d089331264547846d86ae014c03b805500ea014403990cd13b207f4236449986ae014c03b805500ea) (ReplayFast.packedGroup 6 0x2c041ce803f0e2a07f41a78043a2fe24244d78dc2807f00c441781c30f56200c2ce8e17185e330c3e585c908be0212018c7dd00861e74018812b01220ffa018c03115fe1f74021803f032500c63ee80310085013e5c48b02806b1d740e34031804202440188adf16021f7405f809f01d2013c42f803503264c84581864102c5064e3ce8091157200845808019960a0064955416381222ae40108b0103fa04ac58187572556204458289e10a6a25f475d40358f3a00c456f860b01222ae40108b010b923cbc6ee910f006a19945818b0500321c5c24b40e9825600c456f860b0afe0d9c0db8aef1e5e024455c8021160207f456f8a0d145e2c0c3ab85811c1902fe048834f1571027e095817b03ea024455c82ef00423d14580403182561f740218021012200c458085191572283404f8aa30d7203a405f8b0281d30bbc3ab823d092e225c4838987135a1c8c6668f8723ee516c3d7819107560b1204fc0030fba010c09580911572008458080e906ce2c0c3ab83ff2556118c58240318c163cbc577812b00622c0c3ee804301222ae40108b01141a1d5c7f983690bb900c60958aef0c163cbc28c845f00422c040488ab90fba1b3c8758aa303260d340428289013e1ae40fe859f03ea0394021830f02c60ecc1a58213234e233c63b8c1d18fa00c20b1c0911572008458091f71a722414582865d02c5064e8758aa30256182c79780911572008458087dd013e0394021835b03260c3c1a3834503fa084c1d991a718ca47da0c9c091157207d40bd92ed1e61027e3058f2f154638ac57740918fba06c456f80430122027c57f819302560d940aa83331d5649345828aef01ca05aa0c9c0910da209220b1cc11192620647688e96813f024436883650499024637387bb1606337c0b18aa315fe06c456f823300422c0450680911302260c6148c7311ea14e2048c7dd008604ac57f81b115be058c551809100422c040018233141a1d5c2cf85a10b4e2f3c4f08193012613d4306809f1e420ef40a041b186ca06c2048c09124462b7a0d8c7dd10be3aa2048c09102c62a8a048c1050a320b5422f81b1105e20f43374021804204ac41780908247195433f4021901a081c16a800302460082103c27d1606081c361865502aa2a32103c27d16062034048883d000600841978207009d09f64068091107a000c1758021190e09f2175c7dd00861d5c577880d012220f47978aff0cd208cc4358c871c1a2a8c1a881bb1ba22264650885f15be1ae46f18c4f0226167c7b084148123024428380030e89038e0318b048123038c0488c2f080607d2071c0911052326c1c64091812238441a686550d8638bc07181c30a0e3d2455188270c9e1d0457783011d360bac7cc81f5081210b4182839f232e2b7a048c091080607d412583c9104e13ac78c83c1034e068c4ba440380063ef42838ab9160e2c0c0e18091160a19243b183b31c26117c3eb40918386195c04887330a0e1f2c5b2843708061d0441181a7034625d436d8704886f30bc5df84368123195c36180911cd9100e41384030e15024607180908e8b384c0104743873e2ae45d68152886f2d94412843710511cfe047808b05211cd6738817e8e5724940bf4437886e1e241c647279252024a21bcfdf07a50a0604e89a10e4d048e21b800305020cbc091804e8b8b05141a540978dbe171404b40558dbe43ec02a80979892025a392c7fb27b62d4a384c41d05b1048e091832e8e0f197c83447038b861d0c20f88588dbb17246de8b08879f109436e4339828a0ce406041038852040a1c6c3cf07191c060a091328dfb33742fc8df300291be636b90648deb19243ab9375102227844ef8de713261a642668ea28dc71d5c4e789c71c82304489287a88113006404446e18e9a08949c246c9861e1b2400a46dd8e7e1a4236aca2914321d8450e46c9878e079a35bcb3516424afc594408981122cb2357c75b17691a9e2e393e284a7094c45346a187563e32343cedf15c90fbe1f78af4881b08a404943ed8282024a019c03308190cde01983ec83a300cc0e840018066000419b445180021142340c0010066479a105c0330002082a10bc0010066085a296c033000214b226bc0330002135a2d6c0010b5903ce01980f2818b000401980c487ef00cc1fb423d800200cc11e433f8066000419f42f3800200cc1794667800200cc8d74653800239aa325c0331d010976000825c814f00cc00080a68573000415c4069806601a2315c00100664a0210cc033043117ce0008f52832700cc00081928bd300cc7d945dd800200cc64745a7800200cc37a4581806600043fc4369800200cc1b4457b800200cc71f44ed806600042764577806648422b7c033000221322aec00100662dba29cc001006633d228fc0011b65142e019800118c513f60198001187d139e0198001134d1386000803323f904d60198001026913460198001237512f600091308063000401980308963000401989fa893300042ee439180660e42242c03314f111ce019916e88b3000481d445380023ec2227c0331fa9113601980011ed110ee000890e884f00cc0009058851b00cc000828c87a300cc0008fb686470004019865285ff00cc0008f6685fb00040198f7a858b000447342ab806600041914275800200cc841400d80020032129c001109d090e0008d5a8483)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48ba01ec30f15722b7c35c80cb06c642547828aef16061d5c01e869b202602a20a9c0c3019a034c55185b915bd037e1c980d587360ebc00d405390660c5c2f6824b10521e3c397403380062c241b68153003227244e78c7d173634fc02983b3076e05ec1da8b0b00660c5c4199231160a00bc4148aef0e5e07cc3c782ef1606387c5bb84310153072c39a4033860a0e7c0a9836d00a605ec58583b5076e0ecc0018b0906a600644e48c7d064e34fc4e88971141a2bfc01983db05de0bb40548ab90b9203544168aef0e9a037c162858702d9037e0018b092316283430f8b4b02ca074407a891112ba14742d2403395fe0e7c0a9836d00a605ec58583b30032274c430800316120d4c1f380330b92183c308882d0e9a47ea054c3db05da02a2019c019139200cc57f805306da05ec58583b5076e000c5848c7d1a7e07c41a98305073e0c9c4e98861139e390447c8153141a0f9c0ae81bb01be2ae450b82c50f5e3a0c38a815b16061954362868a82b70c1450b8353073e0c9c3a781870eb2222446c855d0471037e1f381bb154605743348a0d04660d5458180df05320a2c3d4837f065e085a06fc2c50f5e1ec40c388a3117e037a019caff00a60ed41db800316120d4c182839f0032272463e83271a7e27444b889cf1c8223e40a98a0d160207dc0ff80a902ba0f6c16287b107ee1c8433688d712221c5c13380ab006502a657f8a0d22020d92029c39f00062c241a9801913a621841f08305139231f4193815d02a63de41ef92251a7e23e45068379201e07340c180a9056a2f5409c88a5114e230407a810f040213cc3a9805282a70e7c182836d00062c241a98b07056e2c2c0bd8ce11c723cc4630815b07c20f7c92084d70576221c0878963003227240a98c7d11f21764193828d201e06e40dd907c82b70e7c1828909120e23bc47c832706f2403c160818f0152056c0cd42b7960e0db41bb85c9056d0dde1ff8b0683e70db40018b0906a607cc58381530fc107ce1b6817b16160e7c182800316120d4c50683771fd21f8481789c9139e274c63e8e4110c220cc69f8a1707ce0c5c6e181f302ba2c1438a85130e3247c43158ade86ef0db40bd8b0b073e0c140018b0906a628343f08bd91392273c4e98c7d1c8221844198d3f07ce0c5c0ae8b051b861c6438a81d123e209d66d38ade81ab14fc2e48acd073e000c584835315fe3cbc6788ed30b9627244e9815318fa23e44308b0701aa0ecc1da8275105a1d341bb83e70c1e18448fd4377959a0ed40018b0906a60c141cf8aff19e2272463e83270186054c58389d112e2307476982ef05da0f6c55c837702ae42ac0b68adf06c601342be8d3a86ef2c1c0018b09141a0b1404c861f0952462a06ac00316120d4c182839f064e34fc350922507be42e417380d50152403a06ac10f114e0504443830500062c2450680d502720c8c0e6837682a7054c2e483ff00062c241a98acd060a0e7c4e48c7d064e274c43089c7182223e4585817b0bae0f7c1f0900f02ba12f4197c0a917cd0ade0018b0906a61f840a9cacd138e30447988b0b159a20c43ce8003161228348dc83ff010217f457f8aef065e310c4138b030ee61dfc3a08b0506020674324830506a60e7c6788da7139227444e983fd15be31f44b88861086234fc19380c32202100c551857d056e421c0a94403837642e446390b7076a147a197c3ff071a0ecc0018b091062020457f91b90bfa2bbc5668a0d060a0d4c1cf8cf10b6627244e389d113a631dc63e897110c234fc91283df05c20cbc38a873d0e5a2c0458286531daa42bc04943ffa4aa2e8c1c643fd939231f40018b0906a60c141cf832713a621841d289c7192623e4577883120e6152c1fe882707660e3478183790986098403443fd8e9a1de487f8b0284ef0f24187877f0e820c040d18276879b000c84643cb938e324c4e78e4118ba0584727918a862b0c5426543118caa0c441e0c1550fb50a76836829d07310e0e2e48f2f0b5e211a188c6c50caa108c6fa83111f310da6388870d1fbe139454840db8a6614dc20f80db00e10d9e03e92b885d70bac688418d8e1206321b2c2c50c390d66208840f18ee08f45e78170813f15f404f432f8e622e8a175d1cd23890a961e683cb002a1dfc3968ba309c61c3c1c1880484ef40746c8834a844308846bf80150bfa09da0c3c7a1042e0f7c0c383e6850b18dc07f855a84fb01f447442578a76030c1684255a3a642843018296849b35548e19434835f06bc1de8b70837f0344555412f848224b207bc1bf01ee04ba0e1d0390bf9066e09c80319146071a007c1c3006220f42d5800f008a36840cd8b5302de166424786068047008c001424989c2024a11ac883028208d2103c15f035313e402e893a80c306a4030408b81160f340f341b78cb20ff434441b18c220f9a0c9c8d9038d05c606580d3081905b65518acd06b240420b1c28902d903a622189ca817f2c84597906f1665027e2118095259502461b1937f068d0216448817e80871cac219403f84aa0a9412b402186c63bd200ccf9b0007008458080911572000c583801900062c1c048803103862bfc4178021007e08340fa8743212100fe018882f007e201c0e1828502e2201438a8003160e024455c82ef00422c040fe834f00860e7c5cc81f4807f000c583809115720bbc018882f0042) (ReplayFast.packedGroup 6 0x21e0ed8bb704f217f203acb0509c2204200dcb03003600440e1873f009e01d40198acd061e0d2c0d3845724b6077c6d286bf03ce197c9f5407580ea0cc41138ab9009e000c5848df517121f6c58086b103fa209c418808680eb08b402780110036070c39f8033159a0c3c1a281a708ae496c9c48b8914aa4fac0f3404f879207ca00dc1f3088a0c3c1e48bb71d8e1e3400a801b0696067c96c808a8037000c584830f176e11143c680150ef22c1c1e48ec7160a1d341098227045a1aac55c81e70966067c1a2834d0fce273c7208c4d1baa006c38b8b0080373d046f484ef008e0b8a008c01100ea00cc566879d0792014a008c01b00222c0a00dc01b009e4412008c01b0ad22c2c0018b0900ea0d4c3f089cf1736013c3ab8fa900062c24027801b00ea0d4c58580a70fa6004460b40a78ad21562008c003161200441a987e113a231cc00d851901ca03ec55186b907ae447a00dc01b00062c240088aef04de01d4506835300661f8c56689c9138e274c60e8c1119262184900815302b62c0405383490b7e1d1c419880916160e74902921507be15ec2eb81850a8d056e0a9800316120d4c008801b00ea2bbc3f189c9183a274c430920118fa31dc137860b141a17fc2bb91710415054e0018b0906a6004403a8aef0fc6272460e8c77092a12840538b0121461c842088ab9231635a4339874d160618fc04140a780062c2403a8033159a474c18783530fc6271c608801b0ef620cc5859213160a428439986570b82283c0c182730b0a122c19a403d832206547fa401b8022000c584807515de065c0ad87e3139e2e6c4e48c1d138e0ecc3ce8519141a20cc58583bb077a05ec187803d014e16742e08a0f0ff618bc3168c2d1b6a3ff4143918d1dd610240a986b9003605cc22d82db04da2ae417e902d160500f60cb883316160ef41dd801100062c2403a8aef02b61f8c4e38c93139231f460e8c7704de182c5068b01007a17fc3908267013215dc44781c71a5a3ff42a140a7832e20cc585817b0022000c584807515de056c3f189c918fa307463b826f0c1628340e8839d0ffa0eb48e9849504222c0401e85ff04ce15dc053421195de3484334849500062c2403a87e313a621844e78b9b1c8227240278b030eae32c410882ef205a3d041f384ef035a18d463e8c1d002228342c18aa3189e42042f942118022000c58487e3139231f428c8ab90842141436f82d10d72160c78541d1832e20cc58583bd0022000c584807515de056c3f189cf1c82272460e89c70f3a202438a803d214231240b9815705b60ae201ec19710662c2c0bd83bd077600440018b0900ea2bbc0ad87e3139231f460e8c77076609bc5068b010bfe0f2c01e81c723fe0f5404c84a10429065e0018b0906a6085c0cb81d1141d065e1d9804f032e20a45854197842e08440088003161201d457787e3139231f460e8c77076609bc3058a0d07760ef40bd91cf23a62c0424a85ff007a439c13381970332029e6da8ffd0002029a133d23901a619c419f403d80062c24008807515de1f8c4e48c7718fa17fc4e78b9b183a09bc28c8a0d079621240a0803d02fd085e10b8806807b07dc0fe803d0175085e0018b090fc627244c983b3009e283c41482168423000c58480750fc6273c72089c913260ecc027839d07aa08445078217105620143a68eee842f0ecc03a879d161605ec18783931dd61dec12d8b0502e62f0c5804211873a201a0f5c56d03cb0ef428541998a42019c2bb419799b219dc0ff8576817736d40338527094a103c049824106123fb203ac217160d00460088b0315be02ec5838197033207942dd91f10066000c5848b01160a1c5c58586f50e9e2b3440492ab073a474c1a98cf100ea457463d92bf0dc60c1c57785d70e6907962ba8b03033207942de835723e2036c404866500662b348e983af04f607ac20f8b7f06d2139429e81ef26261e64673821101aa347a0f2c06b0b7640640e8c3ad03e506660cc873b03322c042de87150aea1ce45a981d101b711b406d41d180062c240e8853d081235ca0e8c79302f218ec0f94199960e15d42dd8357033231b43a54199855e0a8c2c88b0b03e6000c5848393076633ba0cbc58f15bd02ee02781e515bd004656f804f03ca2b7c188857500062c242dd835700222ae41ae87e1139231dc55c8b07160238dc5c48b04802307cc11386d30aea16ec1ab804f0022474c2a4841f0a0a066476492668023013c2dd80bb0022202205dc2270da615d41ab808d09fe02ec31a8469012239cc29b4011844e1b4c2ba83570622013c19a89c10546270c0cb81d10a921d2c038803914ba09ec00841d1833250c43e28cca833703641b5404f80062c241a9819b1616013c2e483cd138e304479881d08337013c41c819a849709e432b8d84809f013c5858833009e2c2c0cdc72f033646da11cc1fd234d013e0018b0902b61f8458385c9138e30447988dc710222b345828757061e013a06ac30f01aa0cd210bc03303a3341c56641bd837a48520cdc4eb03360744585872f0f0200cc0298acc83e700cc56641d18e9a17240018b0902b631ea0cdc2dd0d39063e28a89108307515c248416d8586142a03acb0500062c2458086430e2e41bc5ec8da9081213b49628ade80a309e41398075002a1204771805082bb1c9c23d415b80060d4c58440a98486)) (q (ReplayFast.packedGroup 6 0x188c60081c711b2273c5cd89c9132631dc019880d160a3b0439b8d87230a022a028c00300222bfc0008019138e3044354805b1606188c600817f17fe071c48a89cf173627244c98033159a203458080511e5e01bc40983b3061e018c5828649010e038c6c3814b8436074c0058d5281c708cc1b590011b0d021e07d8fff069501be0008b0100b62c0c0198acd0ec2038a028c05b160600644e38c1100662b340018b09000220544088ec11c520ecc3a68b05160e0c3c45c872d0cae1c3470d8051072a474c2578ef10db201ba02dc033159a016c6908b0080b70004406801102963cbc57780870776000c5848aff0032271c60886a9139231f460e8353141a016c8a1826f05b645c40a0817f01762244065807581a203b202dc00100222bfc00c89c7182220340a58f2f102200cc5668087061e0ecc35489d112e2272463b8a0d15be37745c486610cbe2c1403a8dc70ece24d44ac80bd00b6125402c82ab06e62ae49f58608817b13ec30a80bd0b49052e0a5902b1545052e29f8001010e0eec0018b0900222bfc00c89c718221aa44e8897118e6272463e8353141a06ec64081c702fe22440a58ccd01be3ff4078414b80062c2400c89c918fa2744639801115fe00044e38c110d52021c29f83bb12e206ec640817f112204bc0a08959076600cc56680ab0b92322c85b85a4825f0eac6b0908101e1037e666844f01e20ea484040ab861e37745c486610cbe12cc07f92610695021e0088aff000200644e38c1113a231cc0198acd1946205457785c9009e2a8c69b801115fe006c56f404f81f60c3c7ce855f088e498c7c8834b1d36049c19c814b1d89006e66680e50c3500260d9803d07c10006585801b00062c240088033159a0d4c58580010dd600240278b070fc21c5c4e78b0117362ddc10983c9061e0d2c86287db01be19649f580ff231a079c745873f224d01de097847a809f004401980771599002637580031612004457f8033159a0d4c50680090612013c5838077879220c492a822104ee209a004c64900062c240088aff00662b341a98a0d00ee2c1c3f091e90e9e01cc02789c9139e13dc27a80090156264c7208bd91d4607641d5815c80ef000c584883104422bbc13a883105d5013e32487e10e9e01cc4e489cf09ee13d44c98b9b1d461bcc70f8b7707e611ec0e9812e800300cc5668b0b07920044585800316122bfc0198acd160a054c583800106a61f844e78e410d5e27444b88b9b139231dc506804f136601dc04383a90756060c39987390e762c0432086730cea12e4204831d12220f0c0bb85150a2202945778adf0cc603a45ca8173199614ec13c8793072d05de320867503ee19cc296856f045200340e388ad0126173c857408780ee00440018b0915fe00cc5668153160e0d4c3f089cf1c821abc4e98861138e324c50681770faa0c1c1848bb7010e172457785450a8e12140d9819107c105de03b800316120d4c3f089c918fa31dc5ec8177030a2b7c065856f16021ccc0bd418580062c240198acd06a605cc85092c5160210246b44173841a1fec0b9417780062c240198acd06a6055c7f68b5315be20240b9c8d304e6367a027c0111616000c5848aff00662b345828153160e00041a987e1139e390435789d310c228348e98495009e1d340bb87a70f52060427a857b06ce1a82027c0031612004457f8033159a3a241d7839d1616054c58383530fc2273c72086af13a621844e8897118e62e6c4e48c77104e1ffc027863f0cae198c4168b01014a17243398675097210240ad8adf258a14ec19080d9154606ec781810d03220d9a0adcff10add013e0198acd17262dfa000cb0500662b34585815b00662b341e4804f00062c241a987e113a621844e78b9b160a28340c280010e9a05dc0c0817306061f4c183830909e21a6c34c8213090a30ec577417380062c240198acd23a612541d689c918fa0d4c506832501aa2b7c6cf82c881ab0a644e48c7d138e3fb404982810c8207dc0b9400180662b34582804f030a3a24000882d009e000c584801115fe0d4c3f089c918fa0c9414c8bd900662b348e9849513a225c44e38c93160a28342e480d515de0cac839910101360a040fb824081ab17240018b0900222bfc0198acd075e474c38a8353141a17f416b82790ffe1c3c822915d080a18fc32b8adf014a22dc5808ff10a1e0fdc1b882288003000c584801115fe00cc56691d306a61f844e9886113a225c44e38c93139e2e6c72089c9183a283418187d30faa0c1c18484f1176e209c2e487ff032e17f42fd915d04f2092c56f80d51602495c410864b0e46289c55c81870002184c7a0419780222bfc5068aef0a8a289c0d98484830b000c584801115fe0d4c3f089d310c227444b889cf17361c540198acd141a20242ce807711a609cc6cf8adf1ffa05ec3e9830709e22edc04385c915de3064662848482f7000c5848033159a234c13c835302f501de01980771599013e38a8b0500662b341ce804f030601de0bb830f00ed060e1ce8003161200cc56688090b3a0d4c3f089c9183a234c13c82731b3e2b7c19e817b82f61c2c31f8da7105a17f4577417b80662b344d98051173105ce22988b682b72c1c0a9c77310620a9441340a786120902045cb050c922c2c0088aff0ba22c143b088131fba1bec356930505860fcc23d89150721) (ReplayFast.packedGroup 6 0x190c15a8125060a084401b836d24960a241dc89e111ba09ec0b7c587033d049e47f8380824b19a40d382b508d21c54011880909020494093853b0a6e05bc198800103463a1a093c03700a20ee40ef81970c62279c43089df11f20e741088497092214cc093842d09c60b842b390c3033d0b862e480370772077c0cb863113ce2184108873f0f3615f40cf81bb1d0a0f8c4df835b05c213bc10b86e50f91049e1ce813304e9049601b80510772008c404839d0422123c24b84910a660494216813324d607442468ca2824b138c09285f9052200542b385510a9e1a9411781c1067605ec1a3412582f200dc0288211080607442528125024e2d7c14486cd1a1d12961ce8045033d125e19893a5000112467ed886f27fe10b2247c037004620241ce853b0a6e05bc011800102660adc02883b9102a12364ef88f904e905be7ed9259085a3c8c0b78b5e8903008c404839d23a612040cf84878afa31b2240c03709020ecc24343ed8046077c2458483032e0fb4760448b861e08440ef81d11c16122c0cb4487861e0414011821106720744243848b9bba198432f812b03cf079c39f842c890f077c321819705a2382c4ef89930e06107c23a853b0df641b475744839bba02ac33080e30cbe0f4434644818422041401180371e062414608881507db172415b842d095e3eb20dcc1b903660fb223fcdf1046d083e1a6834f041e085a063c0c7069111b655681bb162511a60ef81db0e2e064a231caf70e2e2bca22fc01715d11176344868f0dbe273222bc7df1392307426484a10a1511563d484a30f5d11161f584dc819315e406444438bd613721e4c583009a11ac8af850509fe15848e9833486ff17341bf435980560d62029c3c900a510de035858480031664000442d8b2a0002213d3bd0001051e0a38000882b16dc000414382860002209c58d000105260a48000829f053c000440d89060002202c5b50001100e2fa800087fb179400043f58bc200021f5c5df00010f6e2d5800087af123400043d18be200021e6c47f00010f0e2478000872f121c000437f8eae17721bbc05b084d0dce33d852c86d71174028433f80560cfa1b2c3530bfd032641f80c886ab15d420941318db204c20b8c02702e102460a2809082b30fac0ac43498056199a1a1d06b03a1014e683805281d3198c074433d8cbe49ea19ac30f0669081632d82048673170c8ae402f906600ba083c661020d0cde67481f4810320c4040433386a6065a195c353042d0b8e026858301ee089c026832a807f0134369803e80c3425403082e28663164c000432f8b2e0002195c1550da6493401f87eb097d0c56310800085fb166c000403f844e055422a803f22423a72107c6cd044e4adc65287d9041d0bae2748a910f360b741a542e381f60d8c1a342d7a70a076c0cb81df03263b049ca8bc281c71f64330822f0cbe038a16ac6590cb603fa071c0ff0695003e00780e285a3003c838419b801e066a164c00f0d6d0b0600786a6856f003c36e42b5801e171a07cc00f01f10ac600783368077003c01d42a5801e432a141c00f05050a2e00791da8503003c7ca427b801e276a13ac00f266909be007930a8497003c9a44221801e4b8203fc00f00fd085e0078ac48423003c58a41f5801e28920f9c00f1081077e0078b2c83b7003c59841d1801e2bea0e1c00f1739069e0078aea833f003c5574197801e2c9a0c9c00f163d064600786e8831f1aa41638140830f0b1c0344185827e26a20c1c353006d05ee007836a82ef31fc00040b38fc200da03cc079027101161dc8f7e804716c4000400f803e003c0bb82d5008a008c3ee8001244602ca022c333008905de011861682e7064c132415d803e00da0a9c8df2309007e00f800082a34664000412b82a20002011c023000201142d884da808b011400040db8cca0c52045cb0f28222b92031c1b3077a0f8202dc02700520cb2028c1f515b100de0958b348067367c06d401986a646f2008c2f90561002e46b892904ca3b8437b40038eaa2ed2000c00316120d4c0198acd0002004457f80191392273c4e38c7718fa2e6c60886a900b62c0c6008623038e2364028864100c61bac00592bf194e1d34583872d011600dc18381f7110a454c134408b8cca2f6a01bc00100062c2400c89c7001628344e4801115fe3044354805b1606188c028864106a633540438aef00662b34187842900c630040e38c1d18ee022c45b830904860fa41f580ff0cee2f741908036811728341fa824314ba0292043c4850612063a005c0630dd6000c584805b160601440088aff000200644e38c110d52188c600817f112227444b88c93139231f463b8a0d001620544088e290d2e022c043873515de1344058408b8c820d4c183801303ee39748a991011a62129c2f4400b80062c2402d8b0300a2004457f80010032271c60886a90c4630040e389c906a617340458007001645c41b885168117004457f8001101a3cbc0018b0900b62c0c0288019138e30443548623180205fc5ff81c713a621844e78b9b139231f463b8353141a01bc04386a110260f4410d4087842600644e38c110006004457f800100b62c0c3118c010d5200cc56683b3061e1cd41a58343046648ca037c64106a6454c12681ff0612203c698824307d632aa031c05b160601440088aff000200644e38c110d52))) (q (q (ReplayFast.packedGroup 6 0x4ac06041dd8422077467b85c9080a37745d2842d0cb204aa0eec59d04421b64348868b083612bc32d812b000103b616a81e8812b007c07681a7001a064c38a809f0afa108c0f9809504b216a41254125860a0142076c7d3060600340c9821103be07d438a80ed003e00dc092859d0952168440488031bea07cc0cb82d10f3a01740ee83b30772425402880fb1bba43141a5865904620b4c095839a83bb0a3c1ce863113be279c47c899310c21bec6aa8475069a0004099837d00a20e147c84125801a007c01b80ed0606064c10881df07020494143829505320a3c38d81db03ba0c6c4a08c110c6237d40cb431b8e36076c3ea87150a4610243c187d50a4a065c31889e710c20c6c6aa41dd806e1f4c18181df07660eec1de8f91212a03ec1a682170696084c0ee8307061243340cb82d1074e233411f43a798222f444c88c010d461bec1f982b087031f543e98303001a064c0ef8495093a129c2918941182226446fa819705a218c471c86fb0766014419dc25b23a60e4a092c125027b00dc3ea821103ea1c54182830906761e7409e805d13c2374492b433b86760142092c037042207d438a83b907760ef402881250f3a0cee0f9822104ef20140c3c40523a5049618483070faa1f4c394805d133a495c46b822909c205044a0826508f2264437d40ed820a003416081d10faa064c10881df03ea1c541828ff300a2061c49a82b503b609dc01b82ff01da04944f08ca10a8a131c27d41258d520b1c11a40ed86120c140288277006e049416081d1042218542a6859d1012474c0768ca113c2328c1d9848a81db0c2418387d503ea15142a380ed111e090c2178197084209b2092c1d10faa25b44b48ca11822286c00e812485ff128c25484a71c86280a15ac71b0e32024a0c3c30500a20b040e882111fe60c2418387d5001a077c0fa8229030e0ea414a871b03b60ad401b827790620ffc13b8604856b062c48282b5077a06cc1f142b5911a03b42708e770d29062e6088a1b031d061e0e8821103ea1c5400f8037030e017425184a9081627a4501405d80ba268c39441878f3a0b040e88211006e08846e381698b3a1142092c7d503a20b040c38546813b10144044085a0da14ec20e92e70255015e02b812a801b02143ea800d024a077c15a80370cd211a438f871d042202741838309027a27846e88169063e0c8418d80d30692466a0b4c2110a4a16841a48526827b07d431888130d52318409b81a3032e1da40dc80931146113c0c580d3075604f40b489068347204c3b4810c824f1014038410d8d5231840e3409d806e077c3ea821103ea0c1c18483bd077602740dc8141021e071c04988a7089e495c06983ab1ba2038609e8876813b1d9c2e8881113c2277c6e8899324ae027404988df0452099423c8bba80630ef41dd8cf701c21744018813c81c303441a881bb077a0eec67b8d2b089617444a5802507562202042c00d00a204940ef82b5006e1c7c38e8643042207d4093819705a20bfc288850d03a203841d983bb077a0c3c19d819f0376068c1a880d1112e277c0868c01010a03c219dc0fb212a3e441a58217069a084c0fe946714f9038609282ff0a1e14440ef8643056a00dc0068127032e0b4438f81f50c6227844ef8dd111de379c4c980e1042e40b453e8cab0482236c4969185177613346a940e1824a0bfc28681d10b0e04940ef871f0e3a07d407042ff856a00dc0938197001a077c38f86431176278431880370422077c0cb82d11ee217442e986431222261c45d89950776071c46c82e104ca074c6c342e1838e24543218bbb1aa60fcc3564249a05603440cf4127824a077c15a80370e3e1c74321821103ea049c0e882c10a1a22ec4b689e10bc63fc41248810824f00340288127041f0ecc24141278cd211a409282b5006e077c38f871d0422049c48489e10315068e60e8c7d00f1062e0fa881318c204dc3a687690372024c107923c826f1aa42708812824f1c7c38e81f51ba223bc81580e1833e01e606883511fda37fc00980930ce2114c293400d8cd204940ef82b5006e11a438f871d0c8608440fa830500f217242e985d101c20ee409b88ef0316068c0e382611176190c288850f001a017407a8931114e354c09c81271335003628785110c860e9c826837903ee23f400689971262354a0d1c8ef089e026419d904d03ee11620c5c8ef0c861da445d84770a22062a09bc1df03ea23ec4ca813706f2068c1d38248826f0db410881df03ea098413181c708b2113c04c80d3074e09d40998137085a0bf4158840507d24af41078c2081c3084401b85d10ba6077c32182d101c1068e1c086fb026611d417e418b83ea071c158809903ee4132070ce3907720e7c4f089df117611dc47c851106f2098413182b080f3077c15a8125060a068c01b871f0e3a190c10881f5091a01e43b3876905c2074428688bb01c223ec614891324ae3fd404c82ff038e062c1c042e1877231642404079891a00dc38f871d0c8607d41dc84a50a22143c170881b03ee27844ef88ef11f2264c826838100ba03d449888a700f2354a252c0370c86377a247c1010c35123601b83b904c61bbc01b871f0e3a190c1704481842223744f5819f00da085a19dc0d31ba223bc294867120990b8610881f51bbe206c22989e10126374447785a1209a19c427e41a383be) (ReplayFast.packedGroup 6 0x201c1578331085a2ec47d0426387ae0cc2021c02f03be00dc0cb82d11d82192498286ad0ada1bc469185d3057a0fcc02142618292096c752812a84b70f0c331870a84634f2400a83fd066107761eb843703b900d63af8034831b19743c2818c840b1c2c1cb807083d3052421641dd941e0f5c1fa833083431d34822418d87ae1c2a046c1f3100d01162f78b32805f00340228469005e163c0d3402f808a077c0ed802f011a068400f803703ba0a040c6805083bb1c54006804508d2077c0ed802f011a068400f80370f22065c3a7864907b620240c6805123a60eb42108505098211d420681af04b6117437d865b132e061c4f182cc835f0c3c1cd814f02560054102941a831b065c3a786490319068638a804508d2195413684190cfd066e1ed8808811b0114234800d011a066c32a843f0d8a18cc6a3808e83370114234800d033613fc1ed80510e2a20248e98421079a27ca0cdc1df032e1924022801f006e0224017818d83a204be28693511c71023e1ed8330805f077c0068045031a00bc2f38ef6805f10a422484e9005e065c261808f03b600dc3568b9b13c62634639898718fa14fc0fa8443033e176c4fc83bd028205fc15a8891025d06360228469001a066c0d08429031a00dc0ed81df088215a421c8197028a06bc16a834b0ab2084c2e482831bfa371a0d7c03713f20ee46ee805083430114234800d0ad206342ad82d51bba0682085c39f0215066e022800d031a00dc0ef846907660a047028051033606bc0cb863113c223bc17d839f0216067a0d7c6550d7e0d046d290b30bed06860228469001a1c542b4824b0dbe02542ad82d51d7203fa0cdc3b3031a00dc21489f9032e111c091418d871a48c20c3c12b085905de32f8447080d05ce32a86c10df9057628183f50c71049620090d681db17242164045801a1c5441f804187b6200a016c14503365012008c809014214ea006c15d002200340c9802d1a420142016c005001a064c0088655101a1c54363802d0d1207cc2a94031844e1892016c715001a064c02280110d8e19540d38211005a17e404a8689044e2cec1fd8145008202441a5819f07663a3446e8050805b19540164011808a069c018800d0326077c38a819705a203b4092809b0c92203406081f30db2025409c85c9062a3b0417b89df132604f40b98415080a1ffc038820904d600420b9c8090002474c23a81b7095a1bec16c87c904b60b741cd413d882604ac4048659070e474a09cc6d9012a04d40a4812b0cb206dc344813109760cc209ac6d9085a0bf420a8405036e124c95e807109b20be40d0412580a20034018804501da08cc0ef81970c920b440d3821103ea38e41dc89e113be279c23b88bb11f22184288839f06f20dec0928261051e098c38c8243048204d446285d104362622092c51106f20dec130828f04c6114c12088e3133a2294178872907c601640d9813881db065c02281a703be00c40068193000a014404d830f1bba4b9c32c82d50256015c21683d1062a0a0494e4057830e0c3c6ee92e700ae1f143648315087a0bd2060c277239d026e0e882c127f9025632d8d00810b0afc0b9405d8caa1b1c7794045801a01140cf80230326203438a8803013e07ca022c211037604140ef8031001a064c0fa871506a202140228051012a34740608f030766026c1878d2113c2277c0cb82d111de264c32480cd1a9a0172066c49506763f72060c04500a2077c0068193010a07d40928176812b011402881df001a064c0428211037604140fa87151212241448688ef182225c404d8095169605da04dc3b300460fb48eb409586a206ec5b88197031a37d2022c1df001a064c04281db06a208440dd80310e2a430c1dc839f008a241c4828b7103a223e4608819706f2195450986c10dde1a2466e8819083a124c15b408586a208440dd880d0f3a07cc12c805107720e7c5b88311032d00c600681930062030410b801f006e084404a819f03761f4c0ef81f50e2a0a24183830900a20494076859d019a065c6dd809b0b92021421640cd8182007c1448051001a34840c9409b86b61d847608b71035e27844ef89e707762264477899310c234741f3813d019a026c049824111ae050413284790df504f6089823b065903b60ef8211012a067c00f8037006203041448051024a085c006819303ea03b412c8d2103e6065c3ce813d02ef0ea41d5805c827b0d6c0dd8b71035e0eec09e8969120a186468e8499122e1ca209ecc11046903b6144805102f6067c10881bb006e084469082d1192e0b040768ddc824b1c5424a8176806302540cf80c1042e0d6c00f8211037600340ef81a7051203440928031094612a425389f0824b0a6414d8cb71a3900c6092879d006e084418487d503ea01742d08030824b00dc10883090faa1c540ed82210e361c642ce8031806204f2060c01f012a00340c987150182049401b825903e61b640ee83cf02ef474c0bb41dd833e0d4436c82110376077c1048d9f10120e748e984251426095c0cb88eb16e230441d983ec8183003400f8211012a067c0dd87d50606064c0fa8715034e0c141a880d100a203040f88209024e0884404879d073a474c196849511e631f4614890724ae347402e4127882a049a060c1a7033e08440ee91d3101220142ce886703e633dc36c82c10d221a2c20c865b05aa)) (q (ReplayFast.packedGroup 6 0x4640e78022802f005c57341dd866e362c1a981b58fbe272463b8c7d06ca271c6088c1d0a1a1d7c3ae83710bc600d40bf81410176034c0658372835328845958ae9163a0a2c321823306a61f8c6d389c913a60c2401f8c1d18fa21845568c4f01a2103c19f8067005a0c7425888e5036906761e58700824319741ed8121033a0ff41fa858b028600541d7814904f21f1438983c305b1069604f83c30d0906763c38785033a058a0d0c3f7057106761fe801483230ae42bd8723030b06a43d7412187b619740b1858b0241058e3c38785002a053c19783970dfe475a0b0c60b0d01050e5a98204824b0f146c2412187b6023c1cb83c323a601c40c381490c75047e32b873303ba0f6c0cd8231072e474a08bc1850edd03b61ce819a8063195436382250a560b7401840dd932602e475140d999c24f5a05ec2cf1666076c3ef89c71822204c8ef874d044a4fba05cc475013f0fac0474017802e2b8c321809786a61f846d489c9139e271c0ff81f713263904608802280d707a462440559a82067a019c2670aed008e6e392130ea205840ca83188023007c035803300221ccc6858657259607ca008c01100d60c440cb8037006600bc0ef82d10c92008c02883b91bd60a2423a8097092e4182011c01100d60c440cb8423006e00cc108825903e61cf41ba86d7013e1be43ec819f00aa0d440dd81d10582382c4f089e511de25c476582568023007c035803301721cf401184230df2004404b8162814f07c414b4055854e0ce402a89cd053900b618380a6804701ac05c873d017a0d4c0118809073a474c212853b0186365c15b81f10cb2196c1e786d9005902f6188806a817300cc1a9806b01f207cc685825901720ee4019835317fa0a3a05ccad515ae1d4463d8023063501ae00f806a81670ed489f408d807e067a035c06b011a2c8425a818315b60e7c05989c918fa0c9c06180b90ac6008c29b40b9896a060c56d839f006602cc4e48c7d064e030c01b801913a621844e8897101f21e749a08233162e2bf41d2839f1452146401185370afa2ac40dd90b92022020411b83b50b9609f2046c0bd0ac6023403580510772064c011824f0a6e030c24b83d70172172440a89e111de27ac2158217033e0d5c03040b9804643e420b85630a6e093c19c842d02664c3c05c87930286353c3328271034102f6046806b00a20e7c1dc803304220b040e882891e623dfc4ef819f11f209d4099857d0046093c000842d07ae0a44180819d08b5023605e808d06a601ac5fe83150b92008c87c84170ac614dc1278815076612dc1ab80ed2192155494b802c817b023401185630a6e10b47ce906c811b00cc1a987e3139231f403589c7182223e4011808d267e324c4e8897101ba273c5cd881510224e6c17e874d01da4f941f886410e5a096c4088757102a0b1c28c8f31077a2b2c80980bd02fe04142be8891016214dc04381c901b103b65c4814507860a6a06ec0230066146412793a30afa023440a88111b8e0bf43b380bd9e62063c54e893512b206ec85b80bc811b17249ec9419085901ae019808d00d60482046c11f030602cc4e9886113a225c401b8033162e28a428c802301da023455881bb061e045c1d985b301ba3c0a08fc03300d6047c01981218ac6008c0468124823f048408f89e710c227944b88033058208440fa8519004602340cf835103760c3c08b83b31e061a8406e411f80660b0408f4179a2e2021a090c033004601ac04681210ac6049687c82bf0a6d0486019835301da1f8c4e38c11023f0c3c6dc811681bb0ea4040408d8afa121c29b91d301ba023208bc06b0046045c8e983af083e121c29d906d19ce079a08bc023011a03d60a4839480d7008c106806b03e503b601185c9085a052404683ad23a6107c1c140c980da067a050cddd0cc23774055865f078a0f1c07f92690abd020630c90b701e901ae396880923a6017e1cb800100a709840a786ca806716ec01980810a5e014c2c889ff062e385c038874b02f214ec20e86830cfd00ce01980c9006620fc2dd8575068100fe1b1803e806716ec2ba8357223a14cc20b803300be01441258037060a0e7c1dc806b01ba0364026836306aa080c0d2406b8186067c8368351064e23ac60880ed1029017e01985bb0aea14cc20b911d01860d5c035805f01ba03641aa8117171240645a9866504e202841b481ee822f16ec2ba8033049d01ae0c181fa80bf447483685bb067610b45c485c919c20fc2019c5bb0aea14cc20b841f223a163c8e9880900660d1c06c811700d60abc02f82ad055213fc1fa83310c6a0494090811f08e20d840c840338a66105c20f803320da01aa02fc80900be0cd21a3c20d090e1c948eb43418a1245e431e8175229901ae8e982d9055e463c4044033a0da01ac0bc83ad19ce00ca035d0190c7601ac019433b8b7614cc88e82bfa0da0afa18dc5c904d50c660428bc285fb2c5c1dc8ace85e30ee49ec924a85a74dec92542cf96660ee456b42cd94622cca127c24f0a6d0afe0008fdb085902360468c7510110a3e14780f8849f125c248853284572b3c1158e38843f401456541a5843e230c1a3824f034a0b3c1e942bd92fa31a445d83190ce90ade34781f11b2d0abe3a580711b3e14dc0bc88088537105c38340f58b4a03d44ae428f804620340f9826b04ef172440a426b9006) (q (ReplayFast.packedGroup 6 0x3044503850d183a0b6c2ed814102fe24d40d08059247213e420787a70cd600b4488411983aa086a05cc097008e00cc0088a0515c62b741a987e11392273c4e38b9b1822281c090868715ca02e434c40bf8f5e115410340b99022176c2a08178812f011c0198757012e02e40908b1881731f7c4e38c110ebe1d743ab812115ea2864199850d0fbe178c0da89c902820fdc63e8266812f00440908ae480eb2ad475e91a6808f00cc0088a2115d22c7457c92ff06a61f8c4e489c71822011c5038121164a1904607862302f1011e58e8af90fc6271c6498c5d1822272463e8c1d144245c42f18121164a1db432080870282043c0bf891123ca224c05d830900e900ce0088033012e011c0ef803703b6064c02883b9017237b2023c047165e2bb45998b2115b61c5c32184b503060e7c05f8da909da2f62023c047163a2b8c9cd8ad1060a0e7c1a98a81223e305c553806d1631011e08c8047025e05c48d28ad482e3011c097860b19c21c5c0b8412f8e9a4e143a8844127da146c2f59104808f2b5c8d29385025e27846348f650fc2011c561412fa70a2b5c79885c9220904666c580d8812f00cc3058011012e00dc5978b2108c212d408c4097812e069c04482a503a204bc0284097812e389c0f3d1a515a1025e04b8ae715aa4e5c0eec7df06a60e7c0dfcce31392271c63e88f9182204561468e38812f045438b8353012d045659592ff15ae190c85f40a986160c3405440c5a34a2b5a051ce39007e2a7204bc7510fc231ec837918b1392132424f84f9132624d42328929099d011e1a6835f05c62ab2019c60b002200cc29f8047006e2cbc5768b3316421c5c321818314e21f8405f8ac7139e10440518e41173617bc59487a70d3212e404b4047806614fc3058011008e4ba49c28115005e117c1a987e11392273c63b8c1d18fa2e6c61c81bf03ba2c6c5918cad085201e417d8aaa80f31c8439180c500f21f5468d41dd8fc2271c60889cf17361c5c63d88130bb607ac58c41bf805e1f844e38c11139e2e6c4e4938525d22c7459281cb059a204c1b88623046615b41de8734822b0044019804706da04540df81df032e077406ec0dd13bd07760ef81970dea4e1429f860b1026371c2ed81e4837f0674119938525d214fc00b81bf16362c8c1a98cf11b524afc4e489cf03ee31dc7208b9b052619cc65684b9081e073e219821b1196249a0dfd38525d206fc58c835319e2462c63d8c171392273c3718499132639045cd88d90de607648c2869a837f182c670938502e3204c2ed83bd06a6462c837888308221c0208ac36d270a4ba40ed8b2b15d22c74592835318f61f844e489c718ee264c1b88c111ae61cdc37986f10c46205a023c56906da182c22080a3033a00bc22f8cf106a627244e789c718ee31f47208c4d1822072c0e78b1b15821c8c39082ef03fa469c1228213008e04543a68f4109de11ac204867723b2191c3228170822b2c6c35e93690d7e19dc08a81bf067d073e3a887170e32484c2ed8a3d077a1ebc4418700839731f463b8b2b163a2b0c38f864303fa0dc42b986770692034c19f419d851606660cc81df0326503410b419999e20d4c00b89c9139e271c63b8c7d1c8230440cc8b1b15823f941b28a7103fa428c20787d30c8e05c4194419993261d443d482ed147a02de1b88022814711042b481070da60a1204bc36f09f2249449c40338c160044005808500662cbc5998717164102162318af880670044305800b005e0d4c22f8033010a00bc3f189c71822273c72089c918fa307458d8e270e361c6450382db0bb627640e3814123fe3fb406988bf126a0cb418384f91e820802042c02f0fc6272460e8c5118fa271c28687170e461c84133807398220b6c2ed85e3149900ce01787e3139230746288c7d0a1a2cac58e871f0e3a45c4019820a80170db404b92e9001607d40ef803703b6069c044819303a2065ca0686f50a1a02144f089df13c625f40398e411aea24e405b408583be14340ed8089032e1bd40fa8a070bb6071c03e817f122a2324039898705061cd40a59173132901ce63b89111daa103c016400ba5d202145978aed16662c842308afd0bde2ca40c187df017e01cc95f8da9079627244e78411039607fc4c9829309f2002c49a4085a70a021457b8af915ea1bd41a98cf1182e31ec37181e4810b4e149748337010a1f7c4e489cf138e31f47208b9b18221ea40ce8b1b1632000c5039213181e1a6c1a9808707aa48b2042d38525d22cac5748b1d25fe2c9465a8353057a369ca1a8c7b132a278418381ff0bae348c0428630812f0db404b81df006e076c0448193054a503410b81d1034e14340ed81f5007e067c35a80d1184e103c05189e113be278c45d9173132639040168bc30f52236c5e540a38d26484c2ed84d5076605fc3048925005a039421a80a2812f025c5148b2f15da2ccc590846115fa060c32180bf0fc236a420884ed1392273c4e389d3079607fc0fb8de5183a31f47208c9310c2000c0d48fed033106a62078309005a0d240bf803d2401025e0d48af715f22bcc8018096835306a40ce8b1b15c6389c1a987e3139e271c4e88e4118220b6c6398a072426176c0bf83b310d2461c119803f154e182402580d1216106760ee80170a1a1f7c4e489cf138e30747208c110f521e9c50382e709420d4c0ce41898312) (ReplayFast.packedGroup 6 0x13e49008935007a0b0c0a0407b83aa28a417382ef02322314184824280d701ec019806b0e661bac008819b073a02a405f80c50fc227244e38c7d11f230441f880cf01b5029e4bf86df014d036e3f089c7182238e45008acb01aa2b4a067c757101e0a3456940c58e6609b420c8606817f004456493710772305c5728155171102a65748ad7059e023e0df87e280f700cc08f806b806601ac05e807b15ee2b2c3a891b280f700cc035801100f602f4305850d0fc627244e789c7132639045cd8c1105b6178c2ed8141038e24d446c8915011e4e148ef8e39272e4f9432491e919621a6c0ec8d5303aa0992047c08f27da2b543708e38811f1d4404787ef05de3d0422a84f8811f19541e0407b9b162ff49eb406b806634843c887e1138e304401ccd2107b650bc8ef85c9076601ac0cd83ad23a6141421084c1081a0f340c381af03da1172019c033007215a41f5809f0ab20f0c86480fe80ab1104821404787ca38741f04039808e060c02a8047006e00445908b3315fa2bb43ef89c71926273c5cd8e41139231f460e8461006601ec01c83cb01523d04563808f165219045f440a9898e132460c408f806e2ccc514803f00f22ac201cc033008e2c8402a807b15b600dc0088b3315fa2bb43ef89d310c2273c72089c918fa3074514860b015206041db9201017e2b1c01c8b290c82023a05fd22105de03da054ca290c163fbc048c1910e420ae203dc01115b601ec5948641006e2bf4576808f896a369a03dc74d0cba020c5638f63006d01560238183008e00445908b33006601ec0908b29059200dc57e87df139e39044e48c77179e271c6498b9b0c8211845f489d310c228a4305805505ce424c1d5818480f70484594875b0c8200dc57e87df138e324c2308c5d139231f463b836500ab00dc57e8aed0fbe274c43089c71926272460e8c7708c228a46d3917103521f04172404780660044023808f034e0744028850d017e01541a6824b1c72277c0c9807b032e19047a6407b8cba1b4c11381550ac9015604781db008e014405f8e3913ce21844f18e410022064c0fa80330c16024402a807b02bd02460ed80511c72279c43089e31c820ee410b82ef1baa0f7c38a80ec80ab076c71c89e710c227846f389df03a2069c286819303ea08cc02a81970c82329c65880a9122101566508dd112fa0ee40e881a703b607d432e86d3044e00fc35d805508523a5c2ea81c70282024205fc08f008e076c3ab874d0066065c32e80830495028e2508e828123143490083f704ba10443398527019610ea047c0470066023c0f386eb0022024406280a3234a2b2a051c01119c20cdc9eb8e390bc6176c26a87df15a605e44e4409181222b2c71c89e118d20d0c3f08d25069a0b8c550409199c2182c9eb8e390bc620444098ad7140217541dd81410fbe219449a89c9139e274460e8e4118e6068402c84f91e821ebc559804b07b2033c051408f808e00cc008808f15c62bcc86e8b190cba338458e875f15a24e6c3a6860b0bc63cc401a8b19142a1f7c4e98861012203cc7c98083157902463ef89c9183a2c640b88457042a020c51e408f808e00cc04792090fbe271c608801121161f7c4e489c7066e1bac2f183f10baa02443ab8333017317543af8141101e1f7c4e988611392307490083f7036902462868ad7164a046c3b68641038e244448a830d090a090c20783f9025e35ca047c74d008e00cc32e808f15f202e43f08c13012102e61ae8083156d024656583b90ebe1d343f089d310c2058456583b92482020c073408f99c2004419b85e3006619743a6808f0eba1d7c0a083530fc2272463e80910a1a06d413383f68123020c9b8408f8bc61a4c3758ad7059e1f7c27389d3057643da023c033008e076c0c981d10172023c4f089df13c6279c4be8de71c8221840e481970c8232ac6538429042602fc0c98011069a0d441a7819f042e01341e485610812344c33b867303e21c5406d87110cc6024205fc1db0022069c375860b017d01560d381d10a1a015205fc1f51bce07440cb86412026057c6588ca712fa2f3c286917102f209ec1de83090486231410d82ef017d07260908032812f0d441a78097033d057e1dd82e702be1ea407bc7230309023e00881a70a1a064c0ed81f5006604840cb864103d20d341a8834f033e085c2c1804d01ee023c26185d5202610c41408015131a347c489825e811f00cc1a68583009a03dc0fb834f02420f6c503801103de261c6558ca70852084c39a83c90392344c047800102a20fd40958b530cc64b8a0f7ca070dd607ba0fbc3db05663c842e48263002907be2ed817883d31bac0fa812103d2065a0c2c455030907ae0e3814101320fdc2088d6883d31904503850d0bb613540a0817f02f2261c4d68cb1005a22dc4a088eb1fda06820bcc1c7122a05fc320850d18ee45c44888087005a103c1fc8673025f127423e40b9808e076c01987570242065a04bc03f042d011e01986eb008e025c05c812f142a2bcc1a9812101aa2c620b8c4a70952372a06ac7e3139e2e6c65889c71822281c72089c918fa307428682db0bb6071c0bf802d1af23fb432682b9048615cc82484a901a904be05c8097008e00cc3ef89c9139e271c7208b9b182204bc1a98c771026176c1b883bd02422bd41f792bf0ada1cd40fe8359180904be3058011066e))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac8fc86a90bb6071c46c8c7d11f2264c026939700822b52026d1f906a61aa42ed81c7122a1d449098e39273609bc024cee108c9011e07c804516262cac1678ad70fbe271c60886a9102a204c09b85c911c61da458e8a21162627244e889d318ee31cc43084410aae157c2b880e5155a11b41af8e8507ca011c08883a3074208ec226404599c200e607c822b274600e46c4821e80730b2c0e2400b804207cc00580c1004207cc0058039239d002e005836d004203e40088353002e01240a687e3138e31a4608804d0b3a3ff40228a15163a2c6c38d87190bb61aa48fc810f0372276445383ab01a60382022c7e313a231cc4e38c111392011438b8a1d00b5011663e8c1d1442072c1198044809b0084110800b0042004438a804986da03e40ce801706a60db407c87e3138e30440248b1d1636371c90985c9076602aa024c35301f2271c60889c918fa31dc02483650cf6013402dcc7718fa0d9460e85db0d5247e41b881c70646116492b404d938e30444e78e411392264c05b8b108093274463989c918fa30741198b131442011603685391559005e00b8ae8801700840f9800b007f473c0608039882a3122005c02103e600e420a840523a6201403891d30066008407c80110e2a0a8c1a987e3061e271c1c9800b18220ecc7fc92df103100e6019802103e603e4008803f10160d4c1ce91d30fc612544e38c1100720d4c3f189c701f2272463e805b183a31dc005814d010a1434855804516560d9403940458b9a1c7c0c58092807f00cc01080f900221c541a987e3138e30440058039961a2c7458d8d8915e5002e07c83530fc6274463989c71822272463e8c1d06da0674119800b007e4c6c29c8aad155636245504033804203e40088ae715c22ba46e48adc804300840248039006e00440d3803300a201140ef81970c920b441ed802f060a0e7c026809f07d611d426e86f1033e137c4ca404d860a065c32483b903a209ec28688fb132a377c80786f10b9204cc23a832e808b00cc01c805100420f6c41f804d0072008441f83db22a2064c1528011034e0744022850d1e9e085a046cc77183a24446bb867880830c141cf914b1a7d00e60108049004220fc020803916422cbc0088aed00662b6c3218a29030612d43f289c918ee31f448883711aea1cdc7f78453012500e6010883f0072010639e8040801f03ec007407b8e6e024a01cc03300721f7c010883f07b6271c608831b249501ae5fb80d88073008441f83db009a341c022803906a60f6c41f8803229a1c541ce807b00d64e6a03dc06b011e2b42035c06b0c8618a4560406b94e22adc0d58da6808b1b342848044807320fc0088ac919c23cc42e48038809b0fac1354049907e0f6c7a14045907e0f6c403880318ea05d40ae863907fa03f201ec39f051900e61ed826a8067341c010c033004200f401b81db034a01ac0cb8569008a00e40284045877200bc0ef80dd242500f60108033034a00cc010806b009200f42b4801126e20d4c889804d165e2ca45638adb008a12d467891e105de0e7c5ec89c9139e143c28880d318fa390422a8376809b0d4c9c293ed009a1f8463d89cf0b922e6c7d38e1e80d715a43628637024501369f28abf27ba477a024c03d004200cc00881a5006201245768adb096a0e7c88f8445156101261a9804d00924e1429f860b182e1f8463d9397032a273c4e386491736304434d856d02d901369f283332645012659982cf270a305201ec033004215a401cc3eb1bba0b542ac402180660044010834d007201243998657018a00f401b81db034e01440cb83b90eae204c4f088ef04961b7c0858095052e1a240cf82090832160c02682df26fe035c096404980220d4c01b81a703a2077c04480510a1a38e44f089df11de012403d4039804200cc01c80a9069e0caa01cc021006600f401b802f03be02246908791032e0d441a7819f042e160c02686df048e474c18780390336277c624899302921acc691403d86a60086019803d006e076c010805100d603140cb87571c722784477873300a2066c1ce80a7049501ae01b8051077200440d381d10a1a076c0ef921313be01ac03dc1970c923d32035c03700a20ee40ed81df242627844778011034e0126028824b02160232010c033023e00f401b80331a421e440ef801103b6022469081970c9200bc0e881a70cd200e44f089df13c6279c6e8827b132639044308ea31baa085c28681f50c1632d45e48c4f1b96149c0cf849b0186034c18f8583004215dc0d682ed07cd00f6019801100d62bb45998afd00f600f43998adb0fc6273c72089c918fa3074514860b03360e7425a8fed064a07c414b90170dbe10245638dcb1fa615dc0b880a2807b01ac03d8adb00222bb457e87e3138e324c4e78b9b1c8211845998a290c162cbc0248045165219245bb91e917d232c40ec830b061a00f412182e705de48ba024c06b00f600445768afd0d262cbc56d87e313a621844e78c4d139231f45998a29096a369c289839f0ca23454193867d0166032c01f822904862b1c43288c505de012410e407b802201ac5768afd08c201ec01940a98cae1ccc36f8ea704a901ee3f189c71926273c5cd8e41166628a4305811f1a422cbc0228b290c9232c45bb8be903b200f403d91e8807b1f8c4e98861138e324c4e78e411392307422a87af030a) (ReplayFast.packedGroup 6 0x2c01080f90fbe272463b8c7d06a6009c3ef835300b62722015c02101f200a40028017001600ac96f88108057008407c8353008900a600280170016000c32e86eb004207cc07c874d0fbe27244e889d318fa23e4639897110c20d4c0238029142a00ac7988ad1061e00d401c82ed07520f7c1f383b31eee36140278279062900d63ae818e80571d7c2e485d3101e00d400d88d9154e01040278ad080531f7c4e88971139231f463b875f0eba012439187210f3e153401a8043004f00ac013802923b101263ef89c918ee19ec02d40478cba1d3402292df1e622b442c5830f028610541d7814902a24ccc40540458fbe272460e803300b5010e0dc844f0c3d00ce6288a08802f002c00280030cba008407c8011002e4f5c01883530fc2273c72080330e2a01940c68315091e0052019cdd5006500c66b88adc802f0044571800b000a000c01080f9002e00c43ef403387162ad2018c74d139e313432e838b00aa2ad4109835d00e9005e3af875d0e9a281432e8add0fbe17344e489cf13a231dc63e8e4112e2020c55a8ebd06ca005c390879f0372187200bce8309ee3a7c0c7891880173384001865d004203e40058e391bba2b5a005c0030e9a005c005402f84b6181a00bc65d00aa3264220822f045a0c542af907f020203fc074801480171d34002801115d2288400186eb004203e41658af925fe1f7c00589cf138e274417f8c4d192625c474b8ff106a610a42f4904305320a541098227047e2b0a005c74d15d22c7451086930fbe27244e789c713a231dc60e8c4d192625c479e8e9718ba3fc421490430426089c561835d0dda0264491843521d22e3a002c003004207cc07c800b0e662fb42b588030d8e0014567838f23a5002e01080f9162600445708a1100062c343ef89c9139e271c60e8c7d1c823044005881310220bf42e48017005e01e40278aa4805f19746ea838b1575005e608881307660c3c77588110b920ef4508865d15e20b6c0488157028601c4202816280171d340108b13161a004400180f90016197402a808304262aec1ae82ef1eca273c62681fd047d002e3af875d0e9a2c345708a110cba1a4c2448af10fbe178c4e3813f0282324c493893b00160fdc91c840f086a020c74b8abb06ba02e2005c7df139e39044e48c1d0cba020c55d81291d05000e01081f301f2004400581db034e00bc0ef80890006065c01880330a7e005c4f089df13c6379c4c98e411a463a8c6ea86f516ee1abc70f81d307e6073a01ccff10126167c86840179c72005a019c1df0c9208440e882c11c16143402389df1e9a0142018c00b03be000c0cb802101f200bc00881db03261bd4018853f006627844ef897d1bce264c76a8e1f1d460dbc49189151dc100ce008802101f2002c00180310a7e076c0d381df042202240c98197005e1bd40fa8e390bb61aa40a08865281a06640258587033e06ec2d3835101a226540898fcd008500c60c981df032e192401781db042207441608e0b13120b5c767912f13be27940e982ed12e200ca001c02101f2002c04480030072278c7208045005e076c6ea8031042d011601c89e31c8227846508003004203e40058089005e00440d381db03a20b04286854508520112023c66902d2473a022cdd51676085a01cc003004203e4005808903be00bc0ed821103e636240e88031042e0bbc3d489b710c242a400bc03f00a1000e01080f90016077c044802f0022076c1528193002e27844ef89e313ca25f4720897113ea085c4c986f108ea1bcc0d382111daa19d40ec80030f4e102420781cd098a00cc0bb8107014a0ac41a485d31fe100ce0d3821103a20b04286816b1fe224440578348802f002c0ed8011034e077c010821101f236240e8801700a20ee4011d02b11ba067a00bc00b004208440ed80f903be36240e88011005e0db40ce84410da6041c1c582270cbe1af405080ff27ce0f14304400b8fbe274463989c71822273c5cd8017004203e4005938503e6004471c8023007e0fc401c8ad515a6172470f84290abe039407d92d4804700fc56b40178fbe008407c800b270a272463b8c39008a00cc29f8023138e304471c8017008e2c6c1a9805a808f271c60889cf173639044e48dc703b21aa42ed91f9038e04fc48a844f124e011c58c8e1f286e0dbc66c4047932631dc0248d64802f008407c8011002d008e9c289c7182238e44e78b9b1c8227244c98c7716222c340a6931103b2008a019c011004203e40058045139231dc61c89d112e2271c60889cf1c8231a49c28033008e01744098d89009a02141ec87a880bb2bdc58d8b230b9a3fc41bf404da70a271c6088e39139e2e6c72089c9132631dc9748c7b03b2362496f92f1010a1a6c011ce5d0045011e4e38c111c72273c72089c913262c445868489029a07640c44045a70a271c6088e39139231dc61c89d310c2273c5cd899318fa4ba45898b2b163a0b345928ec110260b0c2b686a9038e0b8446c81d300de4612005c7df008a0134023800b004203e400889c9139e271c63e8e41182208ac35485db23f20504039805d0ea238e450080311bea1fbc181835d1baa3fb415a405d808e002c01081f301f24e5c02e8ad480e7362c9eb404580160084022405d902a17241358405082a01c4624805d05110136023800b0179011e67080210016011c672802101f2)) (q (ReplayFast.packedGroup 6 0x17442e980270fc6274c43089c71822273c5cd89c925d2008c00d8a1d00722c8a00dc7e3138e304471c89cf173627244c98c7710260eec03e813f1192237c498802900364afa014c3bb02fe0ecc3f189c9132631f460e8a1927ca0c3c02580cd005629b2011c3530fc6274c43089c925d2174c2e886d5101e00a43f189c718221da42708023034500a60148b22804f0d4c5738ae315ca2fdc03592bf06da1f844e489cf182a31dc4c98b9b07761cdc03e815305c1006e0a582e1138a4612005c025000a0084008800b06a62b8c3f189d118e6172400d8aa7004e01b4a29400b804a1724010801100160d4c3f189c713a230446398e39006b0284815861b01ca4b52018cd7500f5002e3498025000a174c2e885c900061e740108011101e0d4c01887e313a2274c63988610016045c15d801b27f62aac0278ad480171f8c4e9886113a225c463989c71822272463b880f0ba617443b484e1034640ac321879d2636002a018c3530fc2274c05088611592078c036811c804b00142e68af720061734504801115ba2bcc01085d30ba2000c1a987e31392271c60e8c7d1326304402580251c72204c9ec83b3077605fc0a0830f019a024c015c0190e3e1f54016840f011900961a987e313a621844e88971139231dc2e68a090ba617443ce8769101e138400581c680471f8c4e489d113a631dc4b88861001724d46ba800b09f6010a005c71f238619d2002c0211622001429f800b161e0a7c1de83bb0a160d4c269941f0fc1002e002802100222b841a987e11392271c63e88f91822002c56782fd007a38e2005c5c9014100160108b1100422bc4586864300222b84002835325a6369a002c02115e2175c2ea801109122c343218ae1142200141a981c31b4e27244e38303060e307463e89931822204c1d983bb019a043c0bf814112ba00b405d840f01a6168c616400580422bc42eb85d5002212243218ae114221da4270880f02fe22c41a981c31b4e27244e98307183a31f443080bb2402034418f81bc800700840f9800b007e000c01081f300160014128824a8017002c0028011034e008410880f90046014412583b911ba05ba011c003004207cc015400b800a002c0cb81930c82009400881a703b6008410881f501f20744160850d1cc210bc2188ff318a60dfc028897d1942379c5e78695194e0394109830f0046278c4f289e71c8225c4430803525a200c201ac3bd077607aa018c37f19421a542868dd11e7a25f45e78de70c8200c40d9854d01d60f943d2856e806315ec10c83e50f5e184c8244023940e3c840f5400b8042000c0f9800b009a27844778005032600440d38021000607cc011802b01f201441dc84808047008c02689e512e2278465089df000a064c00881a70042084400180f903a23fc4286869522e600c402283b9006a0142022c50d11f207d401a8051201e3d3482a80ad0c8a094a01ac6270f0a053c1408e208063000c32e8005004203e402380210006001400881a70d26011402689e10326076c108804901f1008e010800504220b0401a80110046069a012c003004207cc3a6803100490136012802101f2204c01ac021000a03e400181f3077200ac0284025800a064c0ed8021000603e43a68757032e1974022802513c2011c01080f9000600140cb8011034e076c1088035009323440cb81d108ce10a48218213047201fa022c097032d009601080f903e6000c0028011034e0094001800503b6008407c8757032e19743a68045008f0ecc1dc8051061e162c0a183af01e90116010881501f100d60088005034e00841088023800607cc015802300a100960ed8757032e0844160880f00560144125801791ba0322002c02103e6000c00b80310e9a00441a987e113a621844e38c11139231f460e8733100616745f6817d073a195c00280f9004a018c71c803f27ae2b5c50083b100960a1c150869f04a21e641b582b3058a47ea018c73310062fb40be86570e1a1c2c1508bb100e100967c28e391bba2b3a00bc00500061bac01080f900220d4c3f089c918ee30e400b8035008a00940188b1918f61f842e985d11392307463e804b13a621844e38c11139e390440986230092011a025cbdf24ad01262cf84f723f5011e4ec857b27960ea40d840318022008407c80030dd600141a98017006a011401287e1139231dc61c89c71822016a012c3530fc2272463b8c3913a621844e88c73138e30444e78b9b1c8231f45718ae500623f8c1b28cad085231ec2e485d10ba6157c07280fb153e06ec6b081110af600941dd83e4808b005c3f089c918ee30e44e98861138e30444e78b9b15d22c745928c7b007319046078c7d183a31dc1b888130c460e4422c806f24ae3cf423940358022008407c80030dd600141a980170fc2272463b8c39138e304484580350eae016c58c4035804203e400280112116000c3758353002e1f844e48c771872274c43089c7182207cc58e8b2500523cc456b802b8626105420291d31dd900a63b6876b0ba6203c1b886a1049a0c8a00bc7e1139231dc61c89c71822273c5cd8ae116262c3c7c28b0d0bb6190460b856d102203540f24005800600840f9800500171b142b5400599c20014001802101f2005c014802b00160d4c3f189d118e638e4568865d061e009c18a82790f0e0492013c04f00362a9a005c005002e) (ReplayFast.packedGroup 6 0x1c57e800f0016001c0118b2915fa008458b8a290006001439e83530fc627244e789c713a2274c60e8c7d1736324c4b8886100960f740128c19085e000456387650012071c0bf802d142e113c04c90af1859002666290ed0011000636b873d012a004c80e813d05221d0428084e30f92000417c8126804b1f8c4e38c9307ba272463e8c1d0096273c5cd836d145217242e78013158e1d941b38da7060e0c24043832323ca0ea4515806880472bf40028d21001f12d41a98da68017001c00280030042002c00b83530fc627244e789c71736304400d924b0b9200741448ab3159e078456985311402174c40983b3205a188c4c981c702fe24545ff84591cde003a00ec003000a1cf436c801d0fb20514344841b036e04c420a8330803b000c002873d026a1b6400b801b218a1f6c32c82d505ea33ec0a3842705d61f2417c8b5f013a01c200dd0c5061e377432c82d50256015c0c38315078a4a7200bcdf502e6051420181011881002e003800500060084008801706a61f8c4e38c11003a0c3c3f189c9183a00cc4e38c931822002c00d82c71d8220443548af501161d9c6d38c19015e01a40e3830701a216b2005c7e31392307401989d310c2271c60889cf173631344c98c7d0b924bc400987610c62188c1d98195019a008c5788ab70ba2012c0e3817f013221a400540239b4e0c1c04386ac803b0bc416940178006008400890cd03e20d4c3f189c9138e31f46088d21002e2044798803b0e9a040a00bcd3f27b1004e39e813880170ea40fc82e92889001e0088aed00422b84002800715ca0d4c03587e3138e30447608e0b0b922b746ee90c50cb2015c0c340078022000c866865503e20d4c3f189c918fa34fc6ee8ac8800b001401b8007032e064c0ef8021002200340d3821100161f54287850d0a22026c009819f201a172476089e113ca25f44b8815a802707d40688017004617442e98012802f0d440dd83bb0c622dc44f083ab12fa15ba009c0d106a2043c1588893002603c44d8400b800a00dc00382d1032e064c15281df0042004400681a70422002c29f8017033e40342e483d11d823dc44f0830312fa01844318216802f07d4068801d002e008e76089e113be374444c88ef047a14e200ec911116e225c4bc894111d6218c29c40178ba617442e4835103760c1c00e83bb0c6237ac5b889e108ea0eac6e8801706610076183830902fe0ac4448840f01e2023445740178b3a105420285230a4a01c414380c6801708440fa81d10582026c13f8e0b196a02bc4f089df1ba232844c98f3d1d2e348c378842f03ae01da003c005004200440d380070a1a0744005805101420f441408482801700dc10883b9002e0a22003c007000a0a940ef80210022003401b8211001600744ef8f31102a083c028401d8326069c60e8c7d122245c4046902b24ae0c241a4819f04920d44033400b8d2600dc0c98011034e0084108800303a2002c4a789df003a20447988815058e1d343b3805107660c3c012810505e5002e0e882111fe631dc488808d061212c433a4007800a008416085c903260a9400881a7006e028402883b928c623ac24040058fbe001459089c918fa307463b801115da008458b8b2f0c8628a41a9837100961cdc018845312220c241a4852706424b6a002c7df000e00144e38c1100162c6c7608b18801700a429f8021138e3044002800700224ba4005801b004e2c8c7908a1d13a225c47f88f31139e2e6c4e989c90d5215b4087817f038e0d4c453889300460dc409d80ef064602d40ff8241081e34c2014c021138e304400280070022000c3ce92e90016006c0138b231e4227444b88c931392307457b91570a1a0f7479e86a9122208d4057861d037601a2013c9d112e23fc44e38c11139231dc76088110d522864014401b96223b04587400b95ce50e457240078fbe0084002800b003600ac58d80030022271c6088f31102a204416386a915a20ecc3a6876709060d4c0878893038e271c6088f3115a20c3c4e889711fe2324c4e48c7d142a2bcc0138d7b0d2a041421480690382001c2b98abd03f20c8a015c7df000a002c00d89c713a230446398f31005600140108011102a20441d9874d006a0c5411780e3067a16242e2402b800a271c34980030f3a00ac57b8c1110220b1c35482db022d00ae4e48c1d006627444b88ff1138e304463b88110d5200a62708030804f272460e8033138e324c01280231541009634a8e9701ca10a41a281c102f5008e4e8897118e6272463e80df1a65006e005800500222b9c00d802313c231a46928f65153e01b455a402380223cc440a820f1591006e3ef801115ba2b8c00189c9138e27444e98c7718fa3044649897110c2204416385e30ece043c449835309c2238c3b3874d140a1a4c3ce8737003602c421481c1156a3af415592db00b2056200dc1bb191602040b3816508fd002e0028e19004200145868b110c861d343b387690016338c1d9848305f9002e010801109122bc43ef802100222b8400189c9138e24446088c930606178c40a8ff51d2e0ecc07280af08520d1403481c1020a05ea002c00b25d2009400285d30ba217241a987e31392273c4e389931736304400d8b1b1c6a2c64409862307664e6c03e813f061e2324498800f981e4c14214814b001e157a00dc01100061e74002800b06a6))) (q (q (ReplayFast.packedGroup 4 0x2e0018001000e00840088ae11592002457286eb0fbe27244e38ce318fa23e460885d10ba6188c03e88df008100263008288800f1cb40298007080a017a003c4ab061e474c1ca8399078e09cc00a807107ae10540a840058c821f8c4e38c11139230041b88d7908b2071a000c00103be00dc00180210022069c1088005000e01441dc830511ba067c00481970512161c04d4009806e084400b81d105121dd423340078002077c01b8021002200340d3821103ea00143348d21032e0b4400d864903a20b0404d8e0b0a1a27844ef8cb51ba232844c985450de210bc5e4802d1b9624b42cf847a800300840038b2f00022b549cb8ce1274620542e4801d05110006002801b06da00840038b1100222b9c5978a1d0006001439e8af71a42173459183530fc630647f989c9138e27444e98431085e31f46088c9312e2218479080090002071c0bf8ac111b200b450b826907120c8a003c005000600840058649001e001c00b8b2915a60a249f28ce104ee0072003c00f0016192400380050042004c59492f118bd004e3e880030e7a43343c181f108120d4c3f189c9183a31f4291859d10120e748bd400f96ae002e003800500060084005800f00362b6c1a984b5268200743f1839f0db20c544e4911f05ee088c63e8ab11a7e0d8c75b400f8016) (ReplayFast.packedGroup 3 0x2bb458b8b2115b600243ef8b29139231dc60e8c7d06a64d0425a80191fda0e7c193867d019615bc2f48f3d0b0e1182002c0030002001c010801100160ee417e939b07760ef45008ac906a61f8c00789c915a6307463e804b0c821f8c4e38c11139e2e6c4e48c770ada0dc4002817f064600b40ff846e8017000c00080070dd6002c006801306a61f7c4e489c718fa23e46088015077e043446c8040802b1f7c4e98861138e30444e48ad114020934350837118c21aa431183228027002c0018001000e0d4c3f189c9138e31f447c8c11001e2b4c1cf81151e61003e3968771005d003600580210006000400381dd159d)) (q (ReplayFast.packedGroup 2 0x18040cb88150c8227842c3827a8013001c028839f060a00dc1dc82110dd600240cb88150c8227844ef89e71ba223bc45d88f910c2012c91283250a2222f2005c0050042084401b80030002001c02883b90022069c46e819f0b9240341604009800e002402840058006000400386eb0f3a008400880051452) (q (ReplayFast.packedGroup 1 0x195c396814504b60f0c3bb871126da042414b87b917d900160008003004200440028211006e069c0c9800700a20ee418288dd033e002c004834f042e) (ReplayFast.packedGroup 0 0x1f000600040028c8d000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115874 : (runProg 6 (evenMask 217) (s2115874,get4 s2115874 0) p2115874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h32 h44 h45 h52 h58 h59 h61 h64 h90 h91 h100 h105 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115874 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3204 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z3911,Z868,Z868⟩,(R u65 Z1679 65),Z2430⟩,⟨⟨(R u71 Z302 71),Z3388,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1054 u69 69),Z4000,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1881,Z2571⟩,⟨⟨(R u91 Z519 91),Z3611,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R Z1215 u96 96),(R Z4133 u45 45),(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u100 Z2043 100),Z2732⟩,⟨⟨Z686,Z3782,Z686,Z686⟩,(R Z1454 u61 61),(R u100 Z2266 100),Z2841⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3247,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3931,Z928,Z928⟩,(R u100 Z1731 100),Z2462⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3441,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4022,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1920 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z565,Z3642,Z565,Z565⟩,⟨(R u26 Z1277 26),Z4152,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z2135,Z2765⟩,⟨⟨(R u71 Z726 71),Z3816,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1483 32),Z2342,Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3315 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z975 u52 52),Z3958,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u100 Z1780 100),(R u57 Z2490 57)⟩,⟨⟨(R Z417 u105 105),Z3491,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1126 7),Z4043,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1952,Z2674⟩,⟨⟨Z609,Z3707,Z609,Z609⟩,(R u91 Z1365 91),Z2181,Z2792⟩,⟨⟨Z778,Z3840,Z778,Z778⟩,Z1550,(R u126 Z2371 126),Z2902⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3339,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,Z3974,Z1019,Z1019⟩,(R u100 Z1839 100),(R u121 Z2529 121)⟩,⟨⟨(R Z472 u90 90),Z3539,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1163,Z4115,Z1163,Z1163⟩,(R u71 Z1997 71),(R u100 Z2690 100)⟩,⟨⟨(R u6 Z648 6),Z3752,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1395,Z2250,Z2817⟩,⟨⟨(R u65 Z826 65),Z3883,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R u32 Z1610 32) u64 64),Z2410,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3919,Z884,Z884⟩,Z1693,Z2434⟩,⟨⟨(R u71 Z310 71),Z3413,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z4004,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1889,(R Z2588 u122 122)⟩,⟨⟨Z530,Z3616,Z530,Z530⟩,⟨(R u57 (R u26 Z1226 26) 57),(R Z4137 u45 45),(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u100 Z2054 100),Z2745⟩,⟨⟨(R u7 Z695 7),Z3787,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1460,Z2272,Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z935 91),Z3937,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1746,Z2469⟩,⟨⟨(R u1 Z373 1),Z3452,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z4026,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1925 6),Z2626⟩,⟨⟨Z574,Z3661,Z574,Z574⟩,⟨(R (R u26 Z1293 26) u58 58),Z4157,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R Z2142 u58 58),(R Z2779 u62 62)⟩,⟨⟨(R u71 Z732 71),Z3825,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u26 Z1492 26) 32),Z2357,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3320,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z986,(R Z3962 u45 45),Z986,Z986⟩,Z1789,(R u57 Z2499 57)⟩,⟨⟨Z428,Z3505,Z428,Z428⟩,⟨Z1132,Z4079,Z1132,Z1132⟩,(R u7 Z1967 7),Z2678⟩,⟨⟨Z616,Z3713,Z616,Z616⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2194 u44 44) u59 59),(R u126 Z2797 126)⟩,⟨⟨Z792,Z3859,Z792,Z792⟩,(R u91 Z1573 91),Z2382,Z2908⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3353,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1028 u5 5),Z3980,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1846 100),Z2541⟩,⟨⟨Z481,Z3550,Z481,Z481⟩,⟨(R u32 Z1174 32),Z4119,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z2003 71),Z2695⟩,⟨⟨Z656,Z3758,Z656,Z656⟩,Z1421,(R u100 Z2254 100),Z2821⟩,⟨⟨(R u65 Z834 65),Z3895,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1640,Z2414,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z897 u90 90),Z3923,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1710,Z2444⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3425,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4008,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R Z552 u44 44),Z3620,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4142,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u57 Z2074 57),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3801,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1471,Z2317,Z2853⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u126 Z3292 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z3942,Z947,Z947⟩,Z1763,Z2478⟩,⟨⟨(R u1 Z383 1),Z3469,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,Z4031,Z1105,Z1105⟩,(R u70 Z1940 70),Z2633⟩,⟨⟨Z579,Z3670,Z579,Z579⟩,⟨(R u91 Z1350 91),Z4162,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z2161,Z2783⟩,⟨⟨Z746,Z3829,Z746,Z746⟩,(R (R Z1528 u90 90) u96 96),(R u126 Z2361 126),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3324,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z3966,Z999,Z999⟩,(R u100 Z1828 100),(R u57 Z2506 57)⟩,⟨⟨(R u26 Z437 26),Z3510,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u71 Z1146 71),Z4083,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1974 7),Z2682⟩,⟨⟨Z625,Z3719,Z625,Z625⟩,(R u32 (R u26 Z1387 26) 32),Z2203,Z2808⟩,⟨⟨(R u1 Z802 1),Z3863,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1579 91),Z2390,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z3988,Z1037,Z1037⟩,(R u100 Z1850 100),Z2560⟩,⟨⟨(R Z500 u27 27),Z3568,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1186,Z4124,Z1186,Z1186⟩,Z2013,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3762,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,(R u100 Z2258 100),Z2833⟩,⟨⟨Z845,Z3899,Z845,Z845⟩,(R u1 Z1650 1),Z2419,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3236 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3927,Z911,Z911⟩,(R u100 Z1722 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3434,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z4014,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1912 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z560,Z3632,Z560,Z560⟩,⟨(R u26 Z1271 26),Z4147,(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z2117,Z2756⟩,⟨⟨(R u71 Z717 71),Z3808,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),(R (R Z2327 u105 105) u125 125),Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3298,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z3946,Z957,Z957⟩,(R u100 Z1774 100),Z2485⟩,⟨⟨(R u65 Z399 65),Z3479,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),(R Z4039 u45 45),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1947 70),(R Z2642 u123 123)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3691,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u91 Z1356 91),(R (R Z2167 u105 105) u122 122),(R u126 Z2787 126)⟩,⟨⟨(R u32 Z755 32),Z3833,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1538 32),Z2366,Z2890⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3331,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z3970,Z1003,Z1003⟩,(R u100 Z1833 100),(R u121 Z2522 121)⟩,⟨⟨Z451,Z3519,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4087,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1988 71),Z2686⟩,⟨⟨(R u6 Z635 6),Z3742,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1391 26),(R (R Z2219 u105 105) u123 123),Z2812⟩,⟨⟨(R u1 Z811 1),Z3875,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1592 32),(R Z2404 u45 45),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3382,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z3996,Z1045,Z1045⟩,Z1864,(R Z2566 u58 58)⟩,⟨⟨Z507,Z3591,Z507,Z507⟩,⟨Z1202,Z4128,Z1202,Z1202⟩,(R Z2033 u36 36),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3775,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),Z2262,Z2837⟩,⟨⟨(R u26 Z856 26),Z3903,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1661,Z2424,(R Z3103 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z3912,Z872,Z872⟩,(R u65 Z1682 65),Z2431⟩,⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1055 u69 69),Z4001,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1883,Z2573⟩,⟨⟨Z522,Z3613,Z522,Z522⟩,⟨Z1216,(R Z4134 u45 45),Z1216,Z1216⟩,Z2045,Z2736⟩,⟨⟨(R u7 Z688 7),Z3783,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,(R u100 Z2267 100),Z2843⟩⟩,⟨⟨⟨Z35,Z3257,Z35,Z35⟩,⟨(R u91 Z929 91),Z3932,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u100 Z1733 100),Z2464⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3443,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),(R Z4023 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1921 6),(R Z2620 u59 59)⟩,⟨⟨Z567,Z3644,Z567,Z567⟩,⟨(R u26 Z1286 26),Z4153,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R (R Z2138 u44 44) u58 58),Z2766⟩,⟨⟨(R u71 Z727 71),Z3817,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1484 32),(R (R Z2353 u45 45) u62 62),Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z976 u52 52),Z3959,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1783,(R u57 Z2493 57)⟩,⟨⟨Z421,Z3498,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4044,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1958,Z2675⟩,⟨⟨Z610,Z3708,Z610,Z610⟩,(R (R u91 Z1370 91) u123 123),Z2188,(R u126 Z2793 126)⟩,⟨⟨(R Z786 u96 96),Z3841,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1560 u27 27),(R u126 Z2372 126),Z2903⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3341,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,Z3977,Z1022,Z1022⟩,(R u100 Z1841 100),(R u121 Z2531 121)⟩,⟨⟨(R Z473 u90 90),Z3545,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u32 Z1168 32),Z4116,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1999 71),Z2691⟩,⟨⟨(R u6 Z650 6),Z3754,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1409 91),(R u100 Z2251 100),Z2818⟩,⟨⟨(R u65 Z828 65),Z3884,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R u32 Z1611 32) u64 64),Z2411,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u126 (R Z3210 u122 122) 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z892 u90 90),Z3920,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1698,Z2435⟩,⟨⟨(R u71 Z311 71),Z3415,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z4005,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1890,(R Z2589 u122 122)⟩,⟨⟨(R Z549 u44 44),Z3617,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1234 57),(R Z4139 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2061,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3789,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,Z2304,Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3261 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3938,Z937,Z937⟩,Z1757,Z2472⟩,⟨⟨(R u1 Z377 1),Z3454,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),Z4027,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1926,Z2627⟩,⟨⟨Z575,Z3663,Z575,Z575⟩,⟨(R (R u26 Z1294 26) u58 58),Z4158,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R (R Z2143 u44 44) u58 58),Z2780⟩,⟨⟨Z735,Z3826,Z735,Z735⟩,(R u32 (R u26 Z1493 26) 32),(R u126 Z2358 126),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3321,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z988,Z3963,Z988,Z988⟩,Z1798,(R u57 Z2502 57)⟩,⟨⟨(R u26 Z431 26),Z3506,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u71 Z1139 71),Z4080,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1968 7),(R u100 Z2679 100)⟩,⟨⟨Z618,Z3715,Z618,Z618⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2195 u44 44) u59 59),Z2802⟩,⟨⟨(R u1 Z795 1),Z3860,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1575,Z2387,Z2909⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3359,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3981,Z1032,Z1032⟩,(R u100 Z1847 100),Z2547⟩,⟨⟨Z487,Z3563,Z487,Z487⟩,⟨Z1176,Z4120,Z1176,Z1176⟩,(R u71 Z2004 71),Z2700⟩,⟨⟨(R u70 Z661 70),Z3759,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1427 u90 90) u96 96),Z2255,Z2823⟩,⟨⟨(R u65 Z835 65),Z3896,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1644 1),Z2415,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3924,Z898,Z898⟩,(R Z1715 u36 36),Z2450⟩,⟨⟨Z315,Z3427,Z315,Z315⟩,⟨(R u6 Z1071 6),Z4009,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨(R Z553 u44 44),Z3623,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4143,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u57 Z2078 57),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3803,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),(R (R Z2323 u105 105) u125 125),Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u126 Z3293 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3943,Z951,Z951⟩,(R Z1768 u36 36),Z2482⟩,⟨⟨(R u1 Z386 1),Z3470,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,(R u70 Z1941 70),Z2636⟩,⟨⟨Z580,Z3672,Z580,Z580⟩,⟨(R u91 Z1351 91),Z4164,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R (R Z2164 u105 105) u122 122),(R u126 Z2784 126)⟩,⟨⟨(R u32 Z749 32),Z3830,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1534,Z2362,Z2886⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3325,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z3967,Z1000,Z1000⟩,(R u100 Z1830 100),Z2511⟩,⟨⟨(R u26 Z440 26),Z3512,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1148 71),Z4084,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1976 7),(R u100 Z2683 100)⟩,⟨⟨(R Z627 u69 69),Z3721,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 (R u26 Z1388 26) 32),Z2205,Z2809⟩,⟨⟨(R u1 Z804 1),Z3864,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1584 u96 96),Z2392,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z3993,Z1039,Z1039⟩,(R u100 Z1851 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u91 Z503 91),Z3569,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1190,Z4125,Z1190,Z1190⟩,Z2014,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1433,Z2259,Z2834⟩,⟨⟨(R u26 Z847 26),Z3900,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u1 Z1653 1),Z2420,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3237 u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z919 u27 27),Z3928,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1725,(R Z2459 u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3436,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z4015,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1914 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z561,Z3633,Z561,Z561⟩,⟨(R u26 Z1272 26),Z4148,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z2122,Z2757⟩,⟨⟨(R u71 Z720 71),Z3809,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),(R (R Z2328 u105 105) u125 125),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u126 Z3301 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z963,Z3951,Z963,Z963⟩,(R u100 Z1775 100),Z2486⟩,⟨⟨(R u65 Z402 65),Z3486,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),Z4040,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1949 70),(R Z2644 u123 123)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3696,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u91 Z1359 91),(R (R Z2168 u105 105) u122 122),(R u126 Z2788 126)⟩,⟨⟨(R u32 Z758 32),Z3835,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1543 32),(R u126 Z2367 126),Z2891⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3333,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z3971,Z1004,Z1004⟩,(R u100 Z1835 100),(R u121 Z2523 121)⟩,⟨⟨Z454,Z3521,Z454,Z454⟩,⟨(R u71 Z1155 71),Z4089,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1991 71),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z638 6),Z3743,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1392 32),(R (R Z2220 u105 105) u123 123),Z2813⟩,⟨⟨Z814,Z3880,Z814,Z814⟩,(R u32 Z1595 32),(R Z2406 u45 45),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,(R Z3997 u45 45),Z1048,Z1048⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u91 Z510 91),Z3593,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R Z1210 u96 96),Z4129,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z2034 u36 36),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3776,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R u100 Z2263 100),Z2838⟩,⟨⟨Z858,Z3904,Z858,Z858⟩,(R u65 Z1670 65),Z2425,(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,Z3917,Z875,Z875⟩,(R u65 Z1685 65),Z2432⟩,⟨⟨(R u71 Z308 71),Z3410,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1056 u69 69),Z4002,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1884,Z2579⟩,⟨⟨Z527,Z3614,Z527,Z527⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z4135 u45 45),(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u100 Z2048 100),Z2738⟩,⟨⟨(R u7 Z691 7),Z3784,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2268,Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3933,Z931,Z931⟩,Z1736,Z2467⟩,⟨⟨Z368,Z3445,Z368,Z368⟩,⟨(R u70 Z1095 70),Z4024,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1923 6),Z2623⟩,⟨⟨Z568,Z3645,Z568,Z568⟩,⟨(R (R u26 Z1291 26) u58 58),Z4154,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R (R Z2140 u44 44) u58 58),(R Z2777 u62 62)⟩,⟨⟨(R u71 Z729 71),Z3823,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u26 Z1486 26),(R (R Z2354 u45 45) u62 62),Z2875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z977 u52 52),Z3960,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1784,(R u57 Z2496 57)⟩,⟨⟨(R u26 Z424 26),Z3500,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1129 7),Z4045,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1962 7),(R u100 Z2676 100)⟩,⟨⟨Z612,Z3710,Z612,Z612⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2191 u44 44) u59 59),(R u126 Z2794 126)⟩,⟨⟨(R Z789 u96 96),Z3854,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u91 Z1571 91),(R u126 Z2374 126),Z2906⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3351,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1025 u5 5),Z3978,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1842 100),(R u121 Z2532 121)⟩,⟨⟨Z474,Z3547,Z474,Z474⟩,⟨Z1170,Z4117,Z1170,Z1170⟩,(R u71 Z2000 71),(R u100 Z2692 100)⟩,⟨⟨(R u6 Z651 6),Z3756,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1410 91),Z2252,Z2819⟩,⟨⟨(R u65 Z830 65),Z3885,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1612 32) u64 64),Z2412,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3211,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z895 u90 90),(R Z3921 u45 45),(R Z895 u90 90),(R Z895 u90 90)⟩,Z1699,Z2437⟩,⟨⟨(R u71 Z312 71),Z3422,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1065 6),Z4006,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1892,(R Z2591 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3618,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1235 57),Z4140,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u57 Z2067 57),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3791,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,Z2306,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z939 91),Z3940,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1758,Z2473⟩,⟨⟨(R u1 Z379 1),Z3456,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z4028,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1935 70),Z2630⟩,⟨⟨Z577,Z3665,Z577,Z577⟩,⟨(R (R u26 Z1295 26) u58 58),Z4159,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,Z2154,(R u126 Z2781 126)⟩,⟨⟨Z739,Z3827,Z739,Z739⟩,(R u126 Z1516 126),Z2359,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3322,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z995,Z3964,Z995,Z995⟩,(R u100 Z1826 100),(R u57 Z2503 57)⟩,⟨⟨(R u26 Z433 26),Z3508,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u71 Z1142 71),(R Z4081 u45 45),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1971 7),Z2680⟩,⟨⟨Z619,Z3716,Z619,Z619⟩,Z1375,(R Z2196 u59 59),Z2806⟩,⟨⟨(R u1 Z798 1),Z3861,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1576,Z2388,Z2910⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z3982,Z1034,Z1034⟩,(R u100 Z1848 100),Z2548⟩,⟨⟨(R Z495 u27 27),Z3564,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u32 Z1178 32),Z4122,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z2005,Z2703⟩,⟨⟨(R u70 Z664 70),Z3760,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2256,Z2824⟩,⟨⟨(R u65 Z837 65),Z3897,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1647 1),Z2416,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3925,Z902,Z902⟩,(R Z1716 u36 36),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3432,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z4010,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1905,Z2606⟩,⟨⟨Z555,Z3625,Z555,Z555⟩,⟨(R u121 Z1260 121),Z4144,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u57 Z2080 57),Z2753⟩,⟨⟨(R u7 Z706 7),Z3805,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),(R (R Z2325 u105 105) u125 125),Z2855⟩⟩,⟨⟨⟨Z88,Z3295,Z88,Z88⟩,⟨Z952,Z3944,Z952,Z952⟩,(R Z1769 u36 36),Z2483⟩,⟨⟨Z391,Z3472,Z391,Z391⟩,⟨(R u7 Z1113 7),Z4037,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1944 70),Z2639⟩,⟨⟨Z583,Z3689,Z583,Z583⟩,⟨(R u91 Z1353 91),Z4166,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R Z2165 u105 105),Z2785⟩,⟨⟨(R u32 Z751 32),Z3831,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1536 32),(R u126 Z2363 126),Z2888⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3327,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z3968,Z1001,Z1001⟩,(R u100 Z1831 100),(R u121 Z2516 121)⟩,⟨⟨Z443,Z3515,Z443,Z443⟩,⟨(R u71 Z1150 71),Z4085,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1977 7),Z2684⟩,⟨⟨(R Z628 u69 69),Z3722,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1389 26),Z2214,Z2810⟩,⟨⟨(R u1 Z806 1),Z3866,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1589 32),Z2399,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3378,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z3994,Z1041,Z1041⟩,Z1852,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z504,Z3570,Z504,Z504⟩,⟨Z1193,Z4126,Z1193,Z1193⟩,Z2019,Z2723⟩,⟨⟨(R u70 Z673 70),Z3764,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1439,(R u100 Z2260 100),Z2835⟩,⟨⟨Z849,Z3901,Z849,Z849⟩,(R u1 Z1655 1),Z2421,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3245,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z924 u27 27),Z3929,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1727,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3437,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4018,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1915 6),(R Z2617 u52 52)⟩,⟨⟨Z563,Z3635,Z563,Z563⟩,⟨(R u26 Z1274 26),Z4149,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z2124,Z2759⟩,⟨⟨(R u71 Z721 71),Z3810,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2329,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 Z3302 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,Z3952,Z972,Z972⟩,(R u100 Z1777 100),Z2487⟩,⟨⟨(R u65 Z405 65),Z3488,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4041,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1950 70),(R Z2645 u123 123)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3699,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R u91 Z1360 91),(R Z2169 u122 122),(R u126 Z2790 126)⟩,⟨⟨Z761,Z3837,Z761,Z761⟩,(R u32 Z1544 32),Z2368,Z2896⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3335,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1005,Z3972,Z1005,Z1005⟩,(R u100 Z1836 100),(R u121 Z2525 121)⟩,⟨⟨Z460,Z3522,Z460,Z460⟩,⟨(R u71 Z1156 71),Z4113,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1993 71),Z2688⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1393 32),(R Z2221 u123 123),Z2814⟩,⟨⟨(R u65 Z821 65),Z3881,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1601 32),(R Z2408 u45 45),Z3052⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),(R Z3998 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1876 u5 5) u45 45),Z2568⟩,⟨⟨(R u91 Z512 91),Z3594,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R Z1213 u96 96),Z4131,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u100 Z2038 100),Z2727⟩,⟨⟨(R u70 Z679 70),Z3778,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1452 u61 61),(R u100 Z2264 100),Z2839⟩,⟨⟨(R u26 Z860 26),Z3905,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u65 Z1673 65),Z2427,(R u126 Z3199 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z3918,Z878,Z878⟩,(R Z1687 u105 105),Z2433⟩,⟨⟨(R u71 Z309 71),Z3412,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,Z1886,Z2583⟩,⟨⟨Z528,Z3615,Z528,Z528⟩,⟨(R u57 (R u26 Z1225 26) 57),(R Z4136 u45 45),(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u100 Z2049 100),Z2739⟩,⟨⟨(R u7 Z694 7),Z3786,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1459,(R u100 Z2269 100),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z933 91),Z3934,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1744,Z2468⟩,⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z4025,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1924 6),Z2624⟩,⟨⟨Z569,Z3651,Z569,Z569⟩,⟨(R (R u26 Z1292 26) u58 58),Z4155,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R (R Z2141 u44 44) u58 58),(R Z2778 u62 62)⟩,⟨⟨(R u71 Z730 71),Z3824,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u26 Z1487 26),Z2356,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨Z981,(R Z3961 u45 45),Z981,Z981⟩,Z1786,(R u57 Z2497 57)⟩,⟨⟨Z425,Z3501,Z425,Z425⟩,⟨(R u7 Z1130 7),Z4047,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1965 7),Z2677⟩,⟨⟨Z613,Z3712,Z613,Z613⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2193 u44 44) u59 59),(R u126 Z2796 126)⟩,⟨⟨(R Z790 u96 96),Z3858,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u91 Z1572 91),Z2377,Z2907⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3352,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),Z3979,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1845 100),Z2537⟩,⟨⟨Z478,Z3548,Z478,Z478⟩,⟨(R u32 Z1172 32),Z4118,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z2002 71),(R u100 Z2693 100)⟩,⟨⟨(R u6 Z653 6),Z3757,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1411 91),Z2253,Z2820⟩,⟨⟨(R u65 Z832 65),Z3886,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 Z1613 32) u64 64),Z2413,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z896 u90 90),(R Z3922 u45 45),(R Z896 u90 90),(R Z896 u90 90)⟩,Z1701,Z2439⟩,⟨⟨(R u71 Z313 71),Z3424,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z4007,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1895,(R Z2592 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3619,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4141,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u57 Z2072 57),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3792,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,Z2311,Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u126 Z3291 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z942 91),Z3941,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1760,Z2477⟩,⟨⟨(R u1 Z382 1),Z3458,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1103 70),Z4029,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1938 70),Z2632⟩,⟨⟨Z578,Z3668,Z578,Z578⟩,⟨(R u91 Z1349 91),Z4161,(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z2156,Z2782⟩,⟨⟨(R u32 Z745 32),Z3828,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u126 Z1517 126),Z2360,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z188,Z3323,Z188,Z188⟩,⟨Z998,Z3965,Z998,Z998⟩,(R u100 Z1827 100),(R u57 Z2505 57)⟩,⟨⟨Z434,Z3509,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4082,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1973 7),(R u100 Z2681 100)⟩,⟨⟨Z622,Z3718,Z622,Z622⟩,(R u32 (R u26 Z1386 26) 32),Z2201,Z2807⟩,⟨⟨(R u1 Z800 1),Z3862,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u91 Z1578 91),Z2389,Z2911⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3987,Z1035,Z1035⟩,(R u100 Z1849 100),Z2551⟩,⟨⟨(R Z499 u27 27),Z3566,(R Z499 u27 27),(R Z499 u27 27)⟩,⟨(R u32 Z1181 32),(R Z4123 u45 45),(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z2011,Z2704⟩,⟨⟨(R u70 Z667 70),Z3761,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1429,(R u100 Z2257 100),Z2829⟩,⟨⟨Z840,Z3898,Z840,Z840⟩,(R u1 Z1649 1),Z2418,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3235 u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3926,Z905,Z905⟩,(R u100 Z1721 100),(R Z2457 u44 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3433,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z4013,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1909 6),Z2613⟩,⟨⟨Z556,Z3629,Z556,Z556⟩,⟨(R u121 Z1261 121),Z4146,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z2086 u45 45),Z2754⟩,⟨⟨(R u71 Z714 71),Z3806,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R Z2326 u125 125),Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3296,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,Z3945,Z954,Z954⟩,(R u100 Z1773 100),Z2484⟩,⟨⟨(R u65 Z396 65),Z3477,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4038,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1946 70),(R Z2641 u123 123)⟩,⟨⟨Z586,Z3690,Z586,Z586⟩,(R u91 Z1354 91),(R (R Z2166 u105 105) u122 122),Z2786⟩,⟨⟨Z752,Z3832,Z752,Z752⟩,(R u32 Z1537 32),(R u126 Z2365 126),Z2889⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3328,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z3969,Z1002,Z1002⟩,(R u100 Z1832 100),(R u121 Z2519 121)⟩,⟨⟨Z448,Z3517,Z448,Z448⟩,⟨(R u71 Z1152 71),Z4086,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1978 7),(R u100 Z2685 100)⟩,⟨⟨Z633,Z3724,Z633,Z633⟩,(R u26 Z1390 26),(R (R Z2217 u105 105) u123 123),Z2811⟩,⟨⟨(R u1 Z809 1),Z3868,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1590 32),Z2401,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3380,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z3995,Z1043,Z1043⟩,Z1853,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u91 Z506 91),Z3589,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1196,Z4127,Z1196,Z1196⟩,Z2025,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3773,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1449,Z2261,Z2836⟩,⟨⟨(R u26 Z854 26),Z3902,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u1 Z1656 1),Z2422,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3246,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z926 91),Z3930,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u100 Z1730 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3439,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4021,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1918 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z564,Z3641,Z564,Z564⟩,⟨(R u26 Z1275 26),Z4150,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z2126,Z2760⟩,⟨⟨(R u71 Z723 71),Z3811,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 (R u26 Z1482 26) 32),Z2340,Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u126 Z3304 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z973 u52 52),Z3957,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u100 Z1778 100),Z2488⟩,⟨⟨(R u65 Z411 65),Z3489,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),Z4042,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1951 70),(R Z2646 u123 123)⟩,⟨⟨Z607,Z3706,Z607,Z607⟩,(R u91 Z1362 91),Z2170,Z2791⟩,⟨⟨Z772,Z3839,Z772,Z772⟩,Z1549,(R u126 Z2369 126),Z2899⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3337,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z3973,Z1013,Z1013⟩,(R u100 Z1837 100),(R u121 Z2528 121)⟩,⟨⟨(R Z468 u90 90),Z3524,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨Z1158,(R Z4114 u45 45),Z1158,Z1158⟩,(R u71 Z1994 71),(R u100 Z2689 100)⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1394 32),(R (R Z2222 u105 105) u123 123),Z2815⟩,⟨⟨(R u65 Z824 65),Z3882,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1609 32) u64 64),Z2409,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z3999,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1880,Z2570⟩,⟨⟨(R u91 Z516 91),Z3596,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1214 u96 96),(R Z4132 u45 45),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u100 Z2042 100),Z2729⟩,⟨⟨Z682,Z3780,Z682,Z682⟩,(R Z1453 u61 61),Z2265,Z2840⟩,⟨⟨(R u26 Z863 26),Z3906,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u65 Z1676 65),Z2429,(R u126 Z3200 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115874 ok2115874)
