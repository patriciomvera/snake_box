import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2301161 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 2105593) (lf 286727) (lf 286727)) (node (lf 88859811120685952352403462) (lf 138554572243056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5570650179) (lf 122610245099727)) (node (node (lf 1695889) (lf 3162431) (lf 1695889) (lf 1695889)) (lf 7315365933) (lf 114912455614601) (lf 128108608413863)) (node (node (lf 118208171532435) (lf 10200743943) (lf 118208171532435) (lf 118208171532435)) (lf 3422855189) (lf 6375989319) (lf 68726792478765)) (node (node (lf 4228112407) (lf 100066832859176) (lf 4228112407) (lf 4228112407)) (lf 104466222637210) (lf 118761685827734) (lf 508967238280806448))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (lf 26940786663461) (lf 11953940561512800755778) (lf 17248755921)) (node (node (lf 1712273) (lf 3195211) (lf 1712273) (lf 1712273)) (lf 3154468903) (lf 58829979639883) (lf 136904835915945)) (node (node (lf 7969822190145161560200) (lf 15435874311) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307581975) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 10805829785) (lf 126456051843126) (lf 10805829785) (lf 10805829785)) (lf 139100906021037) (lf 52233044189211) (lf 141303419347153))) (node (node (node (lf 9740205152083120300038) (lf 3195163) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 6789194545579406164104) (lf 56630687883331) (lf 7181459491)) (node (node (lf 1220629) (lf 3195235) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 1053955576194228418) (lf 9150666052578913616040)) (node (node (lf 120409073901723) (lf 12482723857) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 679955) (lf 9298240007367613317292)) (node (node (lf 11208532131) (lf 125357748158536) (lf 11208532131) (lf 11208532131)) (lf 12819292319) (lf 120960977551514) (lf 2072805))) (node (node (node (lf 1417349) (lf 3195179) (lf 1417349) (lf 1417349)) (lf 129205167038635) (lf 8486466157489772093574) (lf 128108474179749)) (node (node (lf 47830836387863) (lf 11275378728) (lf 47830836387863) (lf 47830836387863)) (lf 16174686381) (lf 14832738507) (lf 131407546245291)) (node (node (lf 12684861595) (lf 16643981329) (lf 12684861595) (lf 12684861595)) (lf 16711622809) (lf 52232641470535) (lf 132507192090855)) (node (node (lf 125905692598437) (lf 131956025983066) (lf 125905692598437) (lf 125905692598437)) (lf 17248526513) (lf 16980353229) (lf 16980484285)))) (node (node (node (node (lf 1161964990027153414) (lf 3195139) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 100617059377319) (lf 13624729795) (lf 14967087313)) (node (node (lf 1433759) (lf 3309887) (lf 1433759) (lf 1433759)) (lf 15906218155) (lf 128107132035269) (lf 1071984270166769830)) (node (node (lf 7895918115861830975622) (lf 12214255623) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4093943829) (lf 14027448519) (lf 68727060930637)) (node (node (lf 10805829783) (lf 119858042454056) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 16711885015) (lf 132507192107241))) (node (node (node (lf 73735) (lf 3326221) (lf 73735) (lf 73735)) (lf 252227970163589156) (lf 125907840344261) (lf 1153043565163249824)) (node (node (lf 3422724115) (lf 3178833) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 12175328519692063703115) (lf 132506789388457)) (node (node (lf 50031738707987) (lf 16107044871) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913847318) (lf 14027448525) (lf 139104396091621)) (node (node (lf 1319069) (lf 138550679928886) (lf 1319069) (lf 1319069)) (lf 1135011022429847708) (lf 423388948615282714) (lf 9445818464107210014928))) (node (node (node (lf 7379454313395251101828) (lf 3211553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123400) (lf 113812943986883) (lf 59930162520101)) (node (node (lf 1946361877) (lf 3342701) (lf 1946361877) (lf 1946361877)) (lf 62125695688745) (lf 1679437) (lf 59930565173323)) (node (node (lf 1286173) (lf 14362001425) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 6107586627) (lf 7584211047)) (node (node (lf 1351717) (lf 136352864600136) (lf 1351717) (lf 1351717)) (lf 12819341497) (lf 8389369947) (lf 16712016089))) (node (node (node (lf 1679533) (lf 3178801) (lf 1679533) (lf 1679533)) (lf 129205167022243) (lf 40136939708425) (lf 15369543845)) (node (node (lf 47832446984211) (lf 14362386518) (lf 47832446984211) (lf 47832446984211)) (lf 483379) (lf 15906513101) (lf 130857723322538)) (node (node (lf 14832378013) (lf 92369177608216) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 51682885648454) (lf 132507192058031)) (node (node (lf 1026915284316102788) (lf 128658162139236) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1153025970829459616) (lf 6376087639) (lf 7449862207)))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (lf 127005338427555) (lf 55530236715075) (lf 17248805081)) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (lf 12684992677) (lf 8560262142083443769540) (lf 132506789404901)) (node (node (lf 252215324504653832) (lf 13422362631) (lf 252215324504653832) (lf 252215324504653832)) (lf 32988704571412) (lf 14966972619) (lf 110016382146554406048989228)) (node (node (lf 12819095707) (lf 131952670539816) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 136903762043033) (lf 141303419363561))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (lf 252227970163572744) (lf 1026932878448541828) (lf 6913040483)) (node (node (lf 5570224147) (lf 3277149) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 120410282221763) (lf 136905372803241)) (node (node (lf 87421711769747) (lf 16912449543) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168982) (lf 14027432137) (lf 139104396091565)) (node (node (lf 2885984291) (lf 125356808634426) (lf 2885984291) (lf 2885984291)) (lf 4228341791) (lf 122610379350219) (lf 9445818464106941382832))) (node (node (node (lf 368669) (lf 3178789) (lf 368669) (lf 368669)) (lf 58827831894059) (lf 127007486189767) (lf 59380406698020)) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (lf 11216124826914660876304) (lf 5436448837) (lf 61030076801067)) (node (node (lf 2214830101) (lf 15301640209) (lf 2214830101) (lf 2214830101)) (lf 12416639145) (lf 5570600981) (lf 7584210991)) (node (node (lf 6778298403) (lf 126458199326806) (lf 6778298403) (lf 6778298403)) (lf 12819308721) (lf 8389369933) (lf 2072701))) (node (node (node (lf 647185) (lf 3326257) (lf 647185) (lf 647185)) (lf 3020251173) (lf 40136872591368) (lf 56631493189671)) (node (node (lf 84023517546408279781031942) (lf 15704563818) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405347) (lf 8707854109071898132676) (lf 62129722712165)) (node (node (lf 8117414157133615939732) (lf 117657945423896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279256166205636650) (lf 423386199232135190) (lf 1080995317913796782)) (node (node (lf 30239724216359) (lf 128658296356966) (lf 30239724216359) (lf 30239724216359)) (lf 1597507) (lf 6376054863) (lf 7382745150)))) (node (node (node (node (lf 1597587) (lf 3211529) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 5167980613) (lf 14832836817)) (node (node (lf 663569) (lf 3211591) (lf 663569) (lf 663569)) (lf 1433647) (lf 8560262142083443769480) (lf 136905372803303)) (node (node (lf 7969714099905612644488) (lf 14630469639) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638441930775) (lf 16040845519) (lf 139104396091627)) (node (node (lf 14966841503) (lf 109963377180726) (lf 14966841503) (lf 14966841503)) (lf 11658900734477227884572) (lf 136903761928345) (lf 132507191877809))) (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (lf 128104984289447) (lf 56629748359235) (lf 7181492323)) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 129206509461699) (lf 9150666052579048063144)) (node (node (lf 120407060603027) (lf 11274616849) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 8855378520966094717072) (lf 9298240007368016167084)) (node (node (lf 3422871587) (lf 136351925076026) (lf 3422871587) (lf 3422871587)) (lf 12819325111) (lf 122060556427466) (lf 679987))) (node (node (node (lf 1286289) (lf 3227943) (lf 1286289) (lf 1286289)) (lf 102816082665643) (lf 127008023044291) (lf 15906709733)) (node (node (lf 17044108140563) (lf 1106053) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849705) (lf 7315497029) (lf 495455339819909162)) (node (node (lf 6241361941) (lf 15704342545) (lf 6241361941) (lf 6241361941)) (lf 136901614297257) (lf 5503483924) (lf 7449960495)) (node (node (lf 6778363941) (lf 138552827412566) (lf 6778363941) (lf 6778363941)) (lf 12685090993) (lf 16980353243) (lf 8389361724))) (node (node (node (lf 647215) (lf 3178813) (lf 647215) (lf 647215)) (lf 4094042157) (lf 128106595147973) (lf 56631426072614)) (node (node (lf 100615985504407) (lf 139271) (lf 100615985504407) (lf 100615985504407)) (lf 4094107699) (lf 7449747535) (lf 68726792478821)) (node (node (lf 6375612447) (lf 128653061865496) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 122609976533143) (lf 1974385)) (node (node (lf 56628540137507) (lf 131957099724906) (lf 56628540137507) (lf 56628540137507)) (lf 6644342851) (lf 14967070927) (lf 17249050865))))) (node (node (node (node (node (lf 286739) (lf 2105585) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 138555109113976) (lf 96218610196643) (lf 96218610196643)) (lf 3615931174303144902723) (lf 122610245099679)) (node (node (lf 1302663) (lf 3211583) (lf 1302663) (lf 1302663)) (lf 11879686315) (lf 128107668906183) (lf 131407143297191)) (node (node (lf 118209782145171) (lf 10201653272) (lf 118209782145171) (lf 118209782145171)) (lf 4094107685) (lf 7449731143) (lf 68727060930661)) (node (node (lf 6375596055) (lf 102265856147496) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 999917878962077846) (lf 508967238280806448))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (lf 22542605918217) (lf 112713432342723) (lf 14564335777)) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 58829979607107) (lf 128108608430249)) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (lf 279253966913945638) (lf 12396576851988690042896) (lf 130307900350637)) (node (node (lf 10805829785) (lf 128655075131446) (lf 10805829785) (lf 10805829785)) (lf 139100906021021) (lf 51133398278171) (lf 132507057660081))) (node (node (node (lf 110512261243017) (lf 3244315) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123428) (lf 56630687948871) (lf 106993846205060452603936802)) (node (node (lf 1677893651) (lf 3228003) (lf 1677893651) (lf 1677893651)) (lf 8781505959783715651750) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 120409073868947) (lf 12483436602) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 6107619411) (lf 1957999)) (node (node (lf 11476967587) (lf 126457259802696) (lf 11476967587) (lf 11476967587)) (lf 105015911309487) (lf 122060489179290) (lf 16913465572))) (node (node (node (lf 1679493) (lf 3244331) (lf 1679493) (lf 1679493)) (lf 102816082649251) (lf 8486466157489704943750) (lf 15906676933)) (node (node (lf 47832447000599) (lf 12214902838) (lf 47832447000599) (lf 47832447000599)) (lf 16174686377) (lf 15906480331) (lf 130307900137643)) (node (node (lf 14832345243) (lf 16644186232) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 52232641470487) (lf 132507192090831)) (node (node (lf 774711505958748292) (lf 136354072559706) (lf 774711505958748292) (lf 774711505958748292)) (lf 17248526497) (lf 16980353181) (lf 16980353213)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 111063963566275) (lf 17248805085)) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (lf 11879686309) (lf 128107668906181) (lf 127558852591782)) (node (node (lf 7896026205551422750854) (lf 12214919222) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 32989107339300) (lf 14966989007) (lf 68727060930605)) (node (node (lf 12819112095) (lf 125355600674856) (lf 12819112095) (lf 12819112095)) (lf 4094124077) (lf 14564384921) (lf 141303419363565))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (lf 216195324652584968) (lf 918844288368394372) (lf 1153043565163184288)) (node (node (lf 5570207763) (lf 3211601) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 113813212455107) (lf 136904835899561)) (node (node (lf 10404224882845128286226) (lf 16107233392) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107859607) (lf 14027448521) (lf 132507057823949)) (node (node (lf 1319065) (lf 109963645616186) (lf 1319065) (lf 1319065)) (lf 1564735) (lf 423388948615217178) (lf 9445818464107210014896))) (node (node (node (lf 237585) (lf 3244321) (lf 237585) (lf 237585)) (lf 8560118009301034107016) (lf 118210990497987) (lf 55531981545509)) (node (node (lf 1946361877) (lf 3285391) (lf 1946361877) (lf 1946361877)) (lf 62125695672361) (lf 5167996997) (lf 59930565173291)) (node (node (lf 1946378261) (lf 14362484822) (lf 1946378261) (lf 1946378261)) (lf 8120639513) (lf 6107586579) (lf 62129856897103)) (node (node (lf 24741763391523) (lf 138551887888456) (lf 24741763391523) (lf 24741763391523)) (lf 12819341489) (lf 6241869853) (lf 16712016057))) (node (node (node (lf 918828892453732484) (lf 3211569) (lf 918828892453732484) (lf 918828892453732484)) (lf 837765199746654370) (lf 44535120453641) (lf 1062977070777794724)) (node (node (lf 47832447049751) (lf 14630821978) (lf 47832447049751) (lf 47832447049751)) (lf 417827) (lf 14832738501) (lf 129758144315562)) (node (node (lf 12684861589) (lf 100065759117336) (lf 12684861589) (lf 12684861589)) (lf 34638576115755) (lf 51682885648406) (lf 131407411994831)) (node (node (lf 1368103) (lf 131956697071716) (lf 1368103) (lf 1368103)) (lf 1153025970829394080) (lf 52232909938719) (lf 901214)))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 5167947843) (lf 14967054497)) (node (node (lf 139273) (lf 3260741) (lf 139273) (lf 139273)) (lf 15906218149) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 252219172996694024) (lf 13422878792) (lf 252219172996694024) (lf 252219172996694024)) (lf 32989107224596) (lf 16040714443) (lf 110016824881924623630434348)) (node (node (lf 14966579355) (lf 136350717116456) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 16711885001) (lf 132507192074449))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (lf 97318121824421) (lf 1026932878649892996) (lf 7181475939)) (node (node (lf 3422773267) (lf 3342685) (lf 3422773267) (lf 3422773267)) (lf 12819243183) (lf 129206375243971) (lf 132506789159081)) (node (node (lf 102815008792731) (lf 16912539772) (lf 102815008792731) (lf 102815008792731)) (lf 101167352037526) (lf 132505178579145) (lf 139104127590605)) (node (node (lf 3422855203) (lf 126456320278586) (lf 3422855203) (lf 3422855203)) (lf 4228309039) (lf 122610379350171) (lf 9445818463007429755056))) (node (node (node (lf 630813) (lf 3227941) (lf 630813) (lf 630813)) (lf 10994520702001000833058) (lf 127008023060679) (lf 55531914428452)) (node (node (lf 85771907383428) (lf 3187075) (lf 85771907383428) (lf 85771907383428)) (lf 11879702701) (lf 6241787981) (lf 58830516477995)) (node (node (lf 4093911069) (lf 15302008932) (lf 4093911069) (lf 4093911069)) (lf 12416639129) (lf 6241689621) (lf 7449960551)) (node (node (lf 3020234789) (lf 128657222615126) (lf 3020234789) (lf 3020234789)) (lf 17248542905) (lf 8389369885) (lf 68726792364093))) (node (node (node (lf 253959) (lf 3211577) (lf 253959) (lf 253959)) (lf 4094009387) (lf 43985364631560) (lf 61029808136231)) (node (node (lf 87421443301523) (lf 16107217008) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 1695823) (lf 68727060930667)) (node (node (lf 1302559) (lf 119856968712216) (lf 1302559) (lf 1302559)) (lf 279256166205636634) (lf 122610110881991) (lf 1080995317913600174)) (node (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 6376054815) (lf 7382745150)))) (node (node (node (node (lf 1597603) (lf 3227913) (lf 1597603) (lf 1597603)) (lf 8486322024707362447494) (lf 55530505183301) (lf 17248788697)) (node (node (lf 1187977) (lf 3227975) (lf 1187977) (lf 1187977)) (lf 3288719399) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 7969822190145161576596) (lf 14630838362) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680295) (lf 8781650092566125297862) (lf 132507057873101)) (node (node (lf 8191210140627843104918) (lf 117659958689846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107373) (lf 1117012018962432152) (lf 141303419347177))) (node (node (node (lf 40134926082057) (lf 3227927) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160359) (lf 47834058006599) (lf 6913024067)) (node (node (lf 10403094675) (lf 3293535) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 129207314800843) (lf 8855486620552901755048)) (node (node (lf 120409073885339) (lf 11275477032) (lf 120409073885339) (lf 120409073885339)) (lf 3825655849) (lf 712787) (lf 8855504637150434525356)) (node (node (lf 6644097059) (lf 138550948364346) (lf 6644097059) (lf 6644097059)) (lf 12819325103) (lf 999920078253801626) (lf 6577340466))) (node (node (node (lf 1417361) (lf 3309863) (lf 1417361) (lf 1417361)) (lf 129204361732267) (lf 127008023109831) (lf 130307766132933)) (node (node (lf 30238247673875) (lf 1089553) (lf 30238247673875) (lf 30238247673875)) (lf 16174686383) (lf 7315628109) (lf 486447590205374506)) (node (node (lf 6241624093) (lf 15704662122) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 50583038361620) (lf 7449927759)) (node (node (lf 10773348923201055662114) (lf 125358956118106) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12685090977) (lf 14832853149) (lf 68726725247036))) (node (node (node (lf 9961593105864873607174) (lf 3195197) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315267629) (lf 110514274869385) (lf 60480052314150)) (node (node (lf 118208171548823) (lf 1187847) (lf 118208171548823) (lf 118208171548823)) (lf 3825623061) (lf 5302214727) (lf 59930565189709)) (node (node (lf 2080595991) (lf 131951596797976) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 122060287959238) (lf 62129856946225)) (node (node (lf 56628540203047) (lf 136355146301546) (lf 56628540203047) (lf 56628540203047)) (lf 5033746499) (lf 14967070879) (lf 2105597))))) (node (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (lf 100616656707747) (lf 13356277955) (lf 1004422578034032798)) (node (node (lf 1433735) (lf 3244351) (lf 1433735) (lf 1433735)) (lf 11611234469) (lf 119310502125705) (lf 130857454854342)) (node (node (lf 118209782210711) (lf 11274616839) (lf 118209782210711) (lf 118209782210711)) (lf 4094107669) (lf 7449862223) (lf 62129722662989)) (node (node (lf 6375858207) (lf 109962437656616) (lf 6375858207) (lf 6375858207)) (lf 103366643761306) (lf 122060220711062) (lf 62129789599792))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (lf 26940786663433) (lf 125907571876035) (lf 1153043565163249872)) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 12175256455500821782594) (lf 136905372803301)) (node (node (lf 50031738724379) (lf 15704342535) (lf 50031738724379) (lf 50031738724379)) (lf 279253966913945622) (lf 12396716465226540220432) (lf 139104127639757)) (node (node (lf 1319071) (lf 131953610063926) (lf 1319071) (lf 1319071)) (lf 16980091053) (lf 52232909905947) (lf 141303419314385))) (node (node (node (lf 6198790635083801870468) (lf 3277083) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560081976655523119240) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 1677893651) (lf 3178861) (lf 1677893651) (lf 1677893651)) (lf 1450033) (lf 1053962173263995074) (lf 61030211084363)) (node (node (lf 837756402579759250) (lf 13422362641) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136281) (lf 5839151171) (lf 62129856929895)) (node (node (lf 11476983971) (lf 128656283091016) (lf 11476983971) (lf 11476983971)) (lf 105015911309471) (lf 1810525) (lf 2039929))) (node (node (node (lf 1417373) (lf 3260715) (lf 1417373) (lf 1417373)) (lf 129204361715875) (lf 1646665) (lf 15906676901)) (node (node (lf 30238650327059) (lf 12483338298) (lf 30238650327059) (lf 30238650327059)) (lf 8855234388183685070992) (lf 14027432133) (lf 131407411765419)) (node (node (lf 10805813397) (lf 16912449553) (lf 10805813397) (lf 10805813397)) (lf 1116994424628641944) (lf 47834326425623) (lf 132507192090799)) (node (node (lf 1026913085091496068) (lf 138553095848026) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 855787295642878112) (lf 1135028616763637916) (lf 139104127525053)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 1613893) (lf 14967087265)) (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (lf 12685025453) (lf 128107668971721) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 12482723847) (lf 1253401) (lf 1253401)) (lf 32989107339284) (lf 16040730831) (lf 68726792429645)) (node (node (lf 14966595743) (lf 126455112319016) (lf 14966595743) (lf 14966595743)) (lf 4094124061) (lf 136903762043081) (lf 132507192107217))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (lf 252224121671548936) (lf 8412634141899923931268) (lf 1153043564894748832)) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (lf 4058562945784431853606) (lf 120410416455883) (lf 128108474212521)) (node (node (lf 10404368998033204142098) (lf 16643981319) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 132505178595529) (lf 132507057823917)) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (lf 4228341815) (lf 414381199000682522) (lf 8892402629997261095088))) (node (node (node (lf 368657) (lf 3277089) (lf 368657) (lf 368657)) (lf 1400875) (lf 127007083520195) (lf 59930162274341)) (node (node (lf 204821) (lf 3309935) (lf 204821) (lf 204821)) (lf 11215841098488869093392) (lf 6241755211) (lf 59930564976683)) (node (node (lf 4093878299) (lf 14630469649) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 6241804357) (lf 62129856897071)) (node (node (lf 2751766563) (lf 119861129461846) (lf 2751766563) (lf 2751766563)) (lf 12819341473) (lf 68725718605901) (lf 16711884985))) (node (node (node (lf 253969) (lf 3244337) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 44535120437257) (lf 1892455)) (node (node (lf 84022336846697872777953286) (lf 15301910628) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 417811) (lf 15906480325) (lf 130857655943338)) (node (node (lf 14832345237) (lf 102264782405656) (lf 14832345237) (lf 14832345237)) (lf 34638576115739) (lf 47834259308566) (lf 131407411994799)) (node (node (lf 30239321546787) (lf 136354743648356) (lf 30239321546787) (lf 30239321546787)) (lf 1153025970560958624) (lf 6376087631) (lf 901182)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 55530505150531) (lf 14966988961)) (node (node (lf 270353) (lf 3342661) (lf 270353) (lf 270353)) (lf 15906349229) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 252219172996677640) (lf 14362001415) (lf 252219172996677640) (lf 252219172996677640)) (lf 1499191) (lf 14966972615) (lf 110016824868412175078228012)) (node (node (lf 12819095703) (lf 138549740404776) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 14564270233) (lf 132507192074417))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (lf 101716168335525) (lf 1630279) (lf 6778806339)) (node (node (lf 5570256915) (lf 3162463) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 120407194837147) (lf 10200743953) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 16174948557) (lf 139104127590573)) (node (node (lf 6644080675) (lf 128655343566906) (lf 6644080675) (lf 6644080675)) (lf 4228309023) (lf 121510733373595) (lf 811091))) (node (node (node (lf 630829) (lf 3309861) (lf 630829) (lf 630829)) (lf 10994736874783114616866) (lf 118211393151171) (lf 486444291670442020)) (node (node (lf 85772108734596) (lf 3219847) (lf 85772108734596) (lf 85772108734596)) (lf 132503030849709) (lf 7315529805) (lf 495455339820105802)) (node (node (lf 6241394717) (lf 15435874321) (lf 6241394717) (lf 6241394717)) (lf 16711622839) (lf 6174687300) (lf 61030076833839)) (node (node (lf 55528357437477) (lf 131955757547606) (lf 55528357437477) (lf 55528357437477)) (lf 12819243169) (lf 12839492372788972978204) (lf 8389492828))) (node (node (node (lf 385031) (lf 3227961) (lf 385031) (lf 385031)) (lf 7315234859) (lf 43985364615176) (lf 60480052543558)) (node (node (lf 100615582834835) (lf 16644087928) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 5436465223) (lf 62129722712141)) (node (node (lf 2214846487) (lf 125354526933016) (lf 2214846487) (lf 2214846487)) (lf 270248416591036442) (lf 122610110881943) (lf 1080995317645164718)) (node (node (lf 56628540153895) (lf 136354877866086) (lf 56628540153895) (lf 56628540153895)) (lf 5033730115) (lf 12913148743045081579550) (lf 17249050873)))) (node (node (node (node (lf 873787397950718084) (lf 3326217) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 6778593349) (lf 14832836769)) (node (node (lf 1319057) (lf 3342663) (lf 1319057) (lf 1319057)) (lf 4228259887) (lf 1663051) (lf 132506789404841)) (node (node (lf 7969822186296669536392) (lf 15301640199) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307680279) (lf 1712209) (lf 132507057873069)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 12685107357) (lf 1794139) (lf 132507057856721))) (node (node (node (lf 9740061028098951421958) (lf 3277079) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 128104984289445) (lf 56630151028807) (lf 6913024035)) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 129207314768067) (lf 9150634525732254580904)) (node (node (lf 102815008776339) (lf 12214255633) (lf 102815008776339) (lf 102815008776339)) (lf 3825655833) (lf 745555) (lf 9298240007368015970476)) (node (node (lf 6644129827) (lf 117661166649416) (lf 6644129827) (lf 6644129827)) (lf 12819325087) (lf 122060556427418) (lf 2072825))) (node (node (node (lf 1679505) (lf 3326247) (lf 1679505) (lf 1679505)) (lf 102815948431523) (lf 7896134315035445444742) (lf 15638241477)) (node (node (lf 47830433718291) (lf 1187973) (lf 47830433718291) (lf 47830433718291)) (lf 11879686313) (lf 14027432139) (lf 495454789460115498)) (node (node (lf 10805813403) (lf 16107044881) (lf 10805813403) (lf 10805813403)) (lf 12416524441) (lf 6174572564) (lf 7449927727)) (node (node (lf 125905424130211) (lf 126458467762266) (lf 125905424130211) (lf 125905424130211)) (lf 17248526521) (lf 139103053766861) (lf 17249050813))) (node (node (node (lf 1302673) (lf 3277117) (lf 1302673) (lf 1302673)) (lf 4094009381) (lf 119311039013063) (lf 495452590436827174)) (node (node (lf 118209782161559) (lf 1105937) (lf 118209782161559) (lf 118209782161559)) (lf 4094058533) (lf 6375989323) (lf 59930565189677)) (node (node (lf 4228112411) (lf 136349643374616) (lf 4228112411) (lf 4228112411)) (lf 105015911211163) (lf 999917878962077846) (lf 62129789829200)) (node (node (lf 88858040197222780681601030) (lf 138554169589866) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5570617411) (lf 14967038159) (lf 17249018097))))) (node (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (lf 127004935774371) (lf 13624713411) (lf 14967087321)) (node (node (lf 1695879) (lf 3277119) (lf 1695879) (lf 1695879)) (lf 12684992683) (lf 128106595147913) (lf 130857454854310)) (node (node (lf 6715326495144419672198) (lf 11275395112) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825508373) (lf 14027448523) (lf 62129722662957)) (node (node (lf 10805829787) (lf 117659019165736) (lf 10805829787) (lf 10805829787)) (lf 104466155389082) (lf 14564384969) (lf 62129655382064))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 125907840311491) (lf 999920078052524192)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 12175328513094859710530) (lf 132506789388489)) (node (node (lf 50031738740763) (lf 15704580202) (lf 50031738740763) (lf 50031738740763)) (lf 252231819058266134) (lf 114912858317001) (lf 139104127639725)) (node (node (lf 10805813401) (lf 136351656640566) (lf 10805813401) (lf 10805813401)) (lf 16980091037) (lf 423388948615282762) (lf 132506789224625))) (node (node (node (lf 7379382255801213173892) (lf 3178785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118005452542083208) (lf 98531217785703672605851654) (lf 59930162520133)) (node (node (lf 172051) (lf 3309933) (lf 172051) (lf 172051)) (lf 62125695688749) (lf 1053962173398212802) (lf 61030211084331)) (node (node (lf 981871590655615122) (lf 13422960712) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 5839151123) (lf 7584211051)) (node (node (lf 93469629776035) (lf 131954818023496) (lf 93469629776035) (lf 93469629776035)) (lf 860289795624386718) (lf 6241869901) (lf 17249018089))) (node (node (node (lf 1679517) (lf 3309867) (lf 1679517) (lf 1679517)) (lf 129205167055019) (lf 44535120453701) (lf 130307497435301)) (node (node (lf 47830836371475) (lf 13422862408) (lf 47830836371475) (lf 47830836371475)) (lf 450611) (lf 14832771277) (lf 130857723322570)) (node (node (lf 12684894365) (lf 16912621692) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 52232641372183) (lf 132507192058063)) (node (node (lf 1026915284114751620) (lf 126459138850916) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1153025970829459632) (lf 1826911) (lf 1153060608667254972)))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1597573) (lf 1597573)) (lf 100617059360931) (lf 4899512387) (lf 14967054545)) (node (node (lf 927837191354318982) (lf 3195205) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906250925) (lf 128107132035209) (lf 130857387475110)) (node (node (lf 252219172996694036) (lf 12483354682) (lf 252219172996694036) (lf 252219172996694036)) (lf 30789681315860) (lf 13893198023) (lf 68726792429613)) (node (node (lf 10671579287) (lf 128654135607336) (lf 10671579287) (lf 10671579287)) (lf 8389107771) (lf 119311441666201) (lf 132507192107185))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (lf 252227970163589128) (lf 1026930679425286276) (lf 1153042465383121056)) (node (node (lf 3422740499) (lf 3195229) (lf 3422740499) (lf 3422740499)) (lf 11879702699) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 10404369013426501156891) (lf 16644104312) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104465954168998) (lf 16174948559) (lf 139104396091597)) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (lf 4228341807) (lf 423388398255423514) (lf 9445818464107209818288))) (node (node (node (lf 630801) (lf 3326241) (lf 630801) (lf 630801)) (lf 58827831877675) (lf 118211393167559) (lf 59380406698052)) (node (node (lf 237589) (lf 3342703) (lf 237589) (lf 237589)) (lf 11216124826914795126800) (lf 7315497035) (lf 61030076801099)) (node (node (lf 6241361947) (lf 14630920282) (lf 6241361947) (lf 6241361947)) (lf 11511308765289750265880) (lf 6241804309) (lf 7584211023)) (node (node (lf 55528088969251) (lf 125358687682646) (lf 55528088969251) (lf 55528088969251)) (lf 17248542909) (lf 68725718605853) (lf 1153058409375531192))) (node (node (node (lf 385041) (lf 3309873) (lf 385041) (lf 385041)) (lf 1417261) (lf 43985364631620) (lf 61029808365639)) (node (node (lf 84023517438318590189256710) (lf 15436128358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959873587) (lf 15906611405) (lf 1941613)) (node (node (lf 14832607389) (lf 109961363914776) (lf 14832607389) (lf 14832607389)) (lf 34638576050203) (lf 51682885550102) (lf 1080995317913796814)) (node (node (lf 56627600613411) (lf 138553766936676) (lf 56627600613411) (lf 56627600613411)) (lf 1153024871049330848) (lf 6376087583) (lf 770110)))) (node (node (node (node (lf 1335443) (lf 3178761) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 6778560579) (lf 17248805025)) (node (node (lf 401425) (lf 3162439) (lf 401425) (lf 401425)) (lf 8707709976289488486564) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 6789122479188201341064) (lf 14362402902) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638441930791) (lf 16040714439) (lf 132507057873125)) (node (node (lf 14966579351) (lf 102266795671606) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 16711884953) (lf 141303419363537))) (node (node (node (lf 1630343) (lf 3162391) (lf 1630343) (lf 1630343)) (lf 97318121824393) (lf 47833655337027) (lf 6778806307)) (node (node (lf 3025491222364862709779) (lf 3211615) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11745452199) (lf 120410416439491) (lf 9150666052579048063176)) (node (node (lf 102814874558611) (lf 10201735192) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 16174948553) (lf 9298240007368016167116)) (node (node (lf 2886000675) (lf 131953878499386) (lf 2886000675) (lf 2886000675)) (lf 11732412989545260630046) (lf 122610245001371) (lf 811059))) (node (node (node (lf 1207006484530167824) (lf 3211559) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 10994736881380318609451) (lf 127007486173379) (lf 59380406452260)) (node (node (lf 1237015) (lf 1089543) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 6241755205) (lf 495455339820105770)) (node (node (lf 4093878293) (lf 15436226662) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 6174687252) (lf 7449960527)) (node (node (lf 6778331173) (lf 136353804124246) (lf 6778331173) (lf 6778331173)) (lf 17248542897) (lf 14832853197) (lf 8389492796))) (node (node (node (lf 385055) (lf 3277113) (lf 385055) (lf 385055)) (lf 3288703013) (lf 114912455614661) (lf 60480052543526)) (node (node (lf 118207768879251) (lf 16912523388) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 6376005711) (lf 62129722712109)) (node (node (lf 4228128799) (lf 126454038577176) (lf 4228128799) (lf 4228128799)) (lf 279255615845777434) (lf 119311441649815) (lf 1076488969238724782)) (node (node (lf 56628003266595) (lf 138553901154406) (lf 56628003266595) (lf 56628003266595)) (lf 5570601027) (lf 14967070935) (lf 17249050865)))) (node (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (lf 1384489) (lf 6778626117) (lf 14832771233)) (node (node (lf 1450129) (lf 3162443) (lf 1450129) (lf 1450129)) (lf 7449485359) (lf 58829979623499) (lf 136904835915977)) (node (node (lf 7969822190145161576584) (lf 15301927012) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 62127843434569) (lf 139104127639781)) (node (node (lf 1297054836638056464) (lf 125356540198966) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 16980091067) (lf 52233044189259) (lf 132507057856689))) (node (node (node (lf 9740205143287027277830) (lf 3162395) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 128104984289417) (lf 56630687899719) (lf 7181459523)) (node (node (lf 84672462880915) (lf 3342687) (lf 84672462880915) (lf 84672462880915)) (lf 16040452263) (lf 981897982156300482) (lf 9150666052579047833768)) (node (node (lf 120407194820755) (lf 12215001142) (lf 120407194820755) (lf 120407194820755)) (lf 8120639543) (lf 680003) (lf 9298226494919463764140)) (node (node (lf 3615787041520735256611) (lf 119860189937736) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12819292335) (lf 999920078253801626) (lf 2040037))) (node (node (node (lf 1286277) (lf 3162411) (lf 1286277) (lf 1286277)) (lf 129204227498147) (lf 8486430125394151096454) (lf 15638241445)) (node (node (lf 30238650343447) (lf 10201636888) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 13758980293) (lf 131407546245323)) (node (node (lf 10537361557) (lf 16107315312) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 1761367) (lf 110620845065368920025317422)) (node (node (lf 125905692565667) (lf 128657491050586) (lf 125905692565667) (lf 125905692565667)) (lf 12685025441) (lf 139103053766813) (lf 16980484317))) (node (node (node (lf 1433745) (lf 3309885) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 128107132035271) (lf 131407277777063)) (node (node (lf 100615985488019) (lf 1187975) (lf 100615985488019) (lf 100615985488019)) (lf 4094058517) (lf 7449731147) (lf 68726792478797)) (node (node (lf 6375596059) (lf 138548666662936) (lf 6375596059) (lf 6375596059)) (lf 104466222637226) (lf 122060287959190) (lf 62129789829168)) (node (node (lf 88859811084653856798556166) (lf 136355548954736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644359235) (lf 14967038111) (lf 17249018097))))))
set_option maxRecDepth 524288 in
private def p2301161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f525a8c01902862d425d1c493128d2e8606b8324973f150c5b14b9d86aa0fb25cdc38f0fb12e6638187d4972f1dd43734b95813a026c07e835b023d2e4e3a286390ce92e46173830a971f075c5284b8d95be1eba5c5c1d70ca52e2656f86e6970f1d243f54b85888a297652e807a9707028404d84530d3e163424c4b8183922dfe066830e96fb18c45bbc1f50ced2dc63de896296cf0b9c3dd47e583ae0c2a303cb670bee253c29e860716fa24fc1738b670bee253c3058b710bce171404f809d16ee1f9454683ea96fb17145be8b1b126d2df604e809b16f703f45bcc353023d2dde29e85e716ed2dd604e809b06720d2c5ba4b778b4e1eec3f5849d0d9e1d0c373895a96eb24dc5b9c0fd023d2dc65b3805d00b217dc2f24b678c0e2d9a5b7c53b16412db608f893696cf252c5b38b6b8b8a2c7c04e809b023203045ab4b6987121f625b3c5e701ae252c5b2c53b0ad52d8e071856a96c310742aa4b5f8b8a18aa5aec53b0aa92d6e4af8b598e8e1faa5abc53b0aad207e02b84a5113e207a5aac2130d1d2d4e109868a96a313042e14b4f8e8e2cba20dc41b0c9d2d362f385b896971be43ed4b498a7e150450d4b478c661bec20f864e968b089c08a4b438df21f5a5a0c2ef0f752cfe3a18684967b0b9c1934b3b8c6628c6378864e90132354404480b9016105c5184a27944e01ea59cc0e30ad92cde36e86d7099e129259ac0c906192a1e0668a8696671d4c33b480781ae16123f1c6f1161d1f761bf89428e7f1a8c34243d38e7e1f044a9895b11f6027c04e809107a60e243f187dd073e250c174880706720fb41d582e912b61f044a9863306e6293c091894f0fde179c2de48078c661eec186830b0a8214fc2a880cf03a20764004864f100a1bec4038b31903e015a1e9c95b07a61cfa596c5e70c552c460eb8a5287a72cb43e08953013e027459783d307de1fe43a3895e87a71d0c31980a1013e0f4c3a9874712ae257c3d787b10dde1a6c5884b2f87561fb2596c09f013a1fec1f54b278df21f5258ac6a70cd51cfe39f8611162a256c4b38b270de62cae401895e96530bb450f4b2792b6020403f805d00b61f543eb85c907120e3c4a789430b72200c260895f00361d1c13687ed164b0eac1bf4a1f900e287a591c3ab07120faa39fcb150142027431585e712b6027c02e805b0fd61d0c3a3895f0f5e1ec432c873e964310fc2b44b1592ce171430d8b15128e161c2ca894b163f24dc58ec53b163703342ab4b158faa256c050809f0dde1bcc4af87b312b6028404f808100fe2c544a986910cb21ddc3d74b1985d22c5e066830c962b18cc589c6f9161d2c464a38b0f883a193a466c07b0ebe20cc45e88cc913f234c44f4b0d880e137c2184abb8a6a2aea585c351161308341244a71874e29c2583c76904221a1a582c351065d2c0e0d485e30c512b5e22d8ad6960313bc03585e30e7d2bfe275842a95fb116457d86850b0a1da43b38105011d2bee00d84590d0a1a2c3b4821695f313ac2184af78ed21ec257ac09d0142252c2c4862c95e70d1c578c03b02292bbe2bf847d0b092bb60c4819507d528be2ef8a2e95d711542054ae986ba2b9e0d5811e95cb16543164ae388a21a12570c5e715bf1d0c3f54add85c60f9a56dc7b3056a1ea256cc5fd089e160a56bc7670d092b56546833695a7114c2c04ad183d61a3a567c1eb0d0d2b3603d83b71062232c4434acb83d619ea43dc8d510f52b2631c8ac7887e19d2551c4f7154522d646988b4906b22fc40ac07b102a20d2562c38f06e52b0e2f384350b092b060a183868e571cac0354abf8eb61faa55ec72f0f652aee39587b2953b1cbc54e4ab98c621eea55bc749156b18c433a4ab38c6219e2558c6310e9219da557c3b906612ab6106868695571d743f64aa988a61a12553c2bd011d2a962f687570fe52a8e27c87ea9543161c2bf4a9f8bee15fa54ec73100d52a6e229858295330e241c04a978ea619f241fc8d3107d2a563f785050fd92a4e03d812d105a2a4646a8840951f0e7c1c04a8d87561fba545c74f0fd52a2617183ec8b7f17e425d85be950f14ec2ac4a858c0212ec2e14a838e6a01aa540c5e70fd529fe106833294fb0b9c1874a7b8c06161253cc5e70fdd29de3a187ec94eb12f42e14a7386be0b8c1244a71874a01aa537c6390ea619d2536c7490fd929ae3da855894d310f433a4a678c62194a42cc8d110b1299615487ec94c715a428187ea94c31ee42ac4a5f88a61a2a52ec82f1137234444d4a5b8c721eea52cc53d0ab12196465886494af0ba41c7830a94ab0b9c19d830e94a710743294a518c621942527c53d0f7529361fa84cb094a108444f88d31119291628b8a44949718cc37886d69493081c350868a948f18cc37c86d4948b0b040474a43897a09a400e4a418c661b7251fc4e30b8128f60fc81fb141b28340044a3b82660e0251cc1430b7928de1de8380946b038c1924a3383ea0c8a518c8090011286600481d9143128be2ee806a945b0e8c50b4a2b8dd21bb414a84e300d528a615e81c6944f20b4512c0571043202c4104a238e8a19da510c807018e287e4028008943b033c50dc0091433015c40288d3103d285e393872500d528561d687ec9427114c2bd4a118892283e25b840a941b01ec40488d51059282e416807a9413101c3734a0781fa1602502c20d0d15) (q (ReplayFast.packedGroup 6 0x224e465889290532344414480d91a2203243ac8d110e9214e46888529077234441d481b91a2206a321c8d50c85220646a88ae90c32354450485f91aa218241bc8d3110120ce469885e9063234c41b46439182190a414c8c30c8501ee419807a904b20c403d40579052015a411c82300ad204e41280568013204c004481190220022407c80f00112036406800898ef18cc5274afd802a2bf257dc01515f528f60168a3c978b00545e24c758e8a2b2254bc639152d2fb61a98bec96071fec58140ef805603ba167c097059d0b4604b82d0833f02540cf42cd812e0b32078c02b01e103b601580ec83ff00b40ff41fd805a07f2100c02d040111160178444888f00bc22345238132148a292c0990a4930861428c20972b16445ca4aff804a2bfa57cc02515f1118e01b846288bb00dc22e4461806e118222fc03708bd10be012842e809300c40244539814214e2069c02101a50b9604f82e4808b00c402240478062011a522c0371489041e0198106821300cc084421b806a086a10bc035042d042e019810a8857009421540d5804203520f4c02303d1087601a821c843300d410c4431804a10c2216c025085910ce012843283cf008c0f341e5804607920f1c02303c530960108c2497cb137c5f24b0d804a2c32402c6310c7618f400481db100a234c4284c738086047a638c45b0d1d31be31586250356166a636c1a907dd31ae0d383ee98d3146428587b098cf1eac28687b298cb12ec3b586e698c70cf451a4c6188a6161c2484c5f85760dfa62ec3b30fd9316e021812098b307841254c578dc6170262ac1410701314e0ae83e898a3061c1c04c4f83260e02626c5350c55312e38d871d00d53126130837e988f05643ec482b905601ea622c28904d9310e13f830a98830e5c3ec4c3f85560aa41914c3d81920e5c1864c3b82b20c32413c057117a209a61cc5e90a8615a261bc7b50c9d30d60b6862698671bcc3eb46238c461eca618c7ab09d21ec2617c1a907d520264048008985b19ec06b84350b0520861668057104221aa448c8d1112130ae14e829b064530a6133837e984f072460a488f91aa223a611c7430fd2308a612c0bb02be034a611c56f086a1a22610c1c303cd307e0218116983b07141bf4c1b886a1a1260cc0430935305e0fc863d0ced3056377866a98271d4c3f54c1184d20dfa607c1a50282066a606c24d1495300e601867498170e243eb4c098e061f5a603c6b50f9d301638b87190f85300e3da856c8e73200c29b87b08e5b0e1c1bf816114551cae396872a8e6f1cdc0348738912f234c44b4c01841a0cba5ffc20d16092ff617783ad06e52fee109833697f310fc2b74bf7876a2fd62f987ee97e717842f1806a97e313d42b44bef8de61df25f6c3c101f20cc2553c035154d2fae17482e7132d2fa60ca858497cf18c431989f09057234c4154be5880e13025dac9571782259c4a9836d0b8a14ec2aa841d128e1f54381895f0d362ed25f1c07b01da20c4465883c97c30ba41854bdf8dde1f525d1c0a1013610d421f8ba297bb14ec5b047e38c661f8a57ac7bf12a50db61b689630c0e200457a4bd58c622e2a1b6c94b17822f544b3836d12be028404f809d0b8a2f6e3ea87d90dde0e243d78743179b2f343f64bd98142027c37787af0f661d84348895b0df2254a5ebc6390ea62dda5eac36d16552f4e3a18ad097a30b9c19f8324900f10d44034bcf96461fb25e6c3ab07d52f2e1d68324978703342ae4a4386a20fba1b6c36d0bb2290a5dfc41d08dd290e52186070b8a259c30d85870b162f0c4ab8bbf126e1f1404f809d00fa237447f805d127e0d143ea87d917321bbc1c48953178a10ac17380cd061e07241f7866b0d2e0d925e2c01908b2041c2c24bc38b8a2efc49f866d0ef201fc04087750e922f0a5dfc09f013a2e6c4a187d907120ee41f54b758c621c0c5874a4386da181c2e28bc1177e2f144ab857f01fa24dc2bd84350206035c4b388dd11fe2dd45d28b9b12b6250c5e58269148600742e1844b06fa251c0668b1b02221ed401d8679127607ac5824bcb92ce2c6c3da87d50cea1bbc5e3c7430dd12f165df86070afe03f449b810301ae15ec5e089670f8a237447f85c508a611644a3801d04262dd45d2895b1736250c13481c70f8603340ee8111007624ea5dfcbc112ce181c2e28bc5178e255c2bd8459127e0cfc5df4bc9883a15725dfcba512b6035c49f88dd11fe1f641c48b9b05ce250c19283ab06fe2efc13480f700392f1e5e28bc112ce181c2e2857b086a24fc04f809d0e921f6433d87ed142a0e240fa83ab128624ec5df835d07c92f16303857e97870db42e28ba50faa1f643f68a1512b61bbc1c483ab12861b9c2da8380978317641b64bbf80fa23fc08380bd07012ef63db867486db181c050809d00b201741b685e517771fec3164bb983ae0c3a5dbc119126d2ed6050809f0dde1be43d6876112b52ece103868697631d2433a436d929e016402e85c506da252c2c385e5128e14f45b087c112a52ebe378884086db253c2f4836c975b1a9c3d948418c661942417c3210cf520b6417807a8d9f10fc2b6436d929e150c47d80910b8a169c2d487eb0fde15a42b582ab0a0606041fd80ad00f620b446a884111422d5c2aa814b099604ac253836d0d9e1eea5d5c0d7022d2ea6354893a974f0eb43f74ba58de6) (ReplayFast.packedGroup 6 0x22e42fa853b0ada1eec2aa863d0832111a6dac38d061936ce1c68c3a9b631fa46cd877d09b628926d7c43508e536b61d689091b3536ae23989449b5309541bb4da7839a0c3a59ac2e9071a2cd26d2c0050c85368e01e84729b430d2468d4d9f8afe03f44be4d9d87221f5c13a837099831d446604d9b87620ebc5054d999546140c23949078e1e241a5e5c2ef1795365e06b857e9b2b0dcc2d087ee9b2717245cd4d9192ea267c4e789c11a82279a6c7c7bf123936363df89da82f705ec056812c9b1706040bb81129b1305f46ba4d87802623026c2c01311d5360e2b78569016203b26c0c0a50a8e15aa6bfc2e10f6535f63a989f49af71b2c12a4d7981fa04726bbc1cd143535d61748cc7061a204c0538845025935ce4158b9b0ba2174c6638b308da31b4412a4d71819e0c426b7c5f10ad535b62cc8d6b8d3e1f3a6b4c6af0f9d298e2f88a629acf140c2b44d458be22afa68ec7bf12e92e5668e8b951ace1efc4e78d45133d359e3df87cf0b22273a6b2c34905d20e3c5cd87d719ee2f8468d830d09b60734063854f1662208c40687bb107e20cc31f812d1ac709541ba44139056104c5054d61886a11ba6afc41d08e1357634d8aa89ab718c452944139662104c4044d5990c2282a6abc4530d1d202e6aa87bb0ca60bd44054d558c6e18d44044d538a8203c26a8cb571a9f135c2ac4d4d9636352e29f85411011352616283ec9a8f07141354cb5876232d26a2cbed01fa15fc2c083310666180434083bf002608626a1c40d0aa9350607e8ad38b1e2b4a69fc21308b6345269ec815105a227441d80ed018e111c69dc41d0ab134e6014802d045934de0498097046134d620e85550f6a294a699c29f055208a2698c7c1123934be3e089509a5b1554695c3f90f7534a63e089ec9a4b1f9c2de83891a49349e2a080c70aad104e29f84130aa93496091837299670c9461f8cb301dd2e5649f8937172a252a691c41d0cad34864f5874713d1347e31989d29a3b0d841aa896a84bf097c3744d1b85d20e3468cc0cf0619345e0c683ea9a2b005400880349a2700ec1174ad195a208b2688ca9110be09541ba80a70259343e01d847496b71c7c3948b5b12b534365ac89ea9a17075c5f04d0983ae195a549ca010e9227da152c2a51525341e2888be49a0b18ec31e8a0c997b14f42aa85a90b4e1fbc3f58127099613fc65e4d038b8e32ba680c7610d0933fe3a38a1499fb10342ac4cfb858a1e1267cc7c113b533de1a48cc785d2331a67ac7c113c933ce18785518f6a15443294cf18e922852677c1cd03a62d22676c7bd13c533ae29e8b1a99d314fc2a08a1e99cf1f044c54ce581fa046a671c0cd12d133862a5880c99bf13fc5134cdd8e26015c4644cdb974e260266cc3b10fdd335e4aa8921144d335607e857e99a718fc668c5490f75333e0f981ef141933360e4866a99970d4c664c0fd0661331e1c581d306153316118822f035e0802661c51708b933061648784997f0ec465ec3af144d32ee06b8330997304a450d4cb7907203b252ec02f075e1fac2818a5d088d13ee2d484fb0b4d253e4a780150022004c45d40098842002444a488d87fe13d42ab8555018e119c268888c99570ba43dd4897995604aa27dc5690ad613ec0bd87bb02560bac406884289f718c431b84fa911b10844468897143e18f42234cb5875e2f8a659c83b105932c63de899489f700bc27d844700122272657c41f0aa932b61c48be099572a445054ca986920cfc4c04ca785de0c8a652c50b0a2a1262651c2690e5932864d186f9133d327e1a6803b0461327615d82bf038d326e108868e9933269c5d389b8992f09a462586e8992b312c3734c938d361a12648c5150a22102a647c03700661602646c51508c52cce31c8b3299172e9c644c9a516b2268a643c7450da932160c9814499072f9c37c864e990323544618c7f8c66193a547ca8f13f21be44f54c7d93662684177879b875a0dc23c8c7910f361b9a63dc197021131e60cb810a9843026c0244a8f8de61c0c4f4493392e6038c4ce492f82060cc2495c2e5051e249e14186e89247019c0a2491f806e00d4347491b8dce243c3a0490b8386242a48bc1d714ad244e25e840a921f1b9c14486ec92170a140f1490783aa294200ec8f30039240e474890691ff238c48148fd91ee23fa475c8f511f9235647888d491a7239c46948d191be2342465c8ef1195230e47688c29183238446048bd91ca22f245dc8eb117523761dc8a8e811f237404748af91ba22ba445c8db111500c600f8030804f235c01348d980463082024c01f0091011600f8044808f007c023403f812600fa01ec093007901060498040807f00a401f403d805200f2020c0290081023e46c808e802b005404740138026023a008c011011d0076495801c920f245c00e49039216007247fc933003923f6497801c91ab249c00e48d392260072468c9030039232e491801c9187247c00e48c1920e007245ec90f003922ee48d801c915f23fc00e488b91fa0072042c0850039020e041801c806f00dc00e4035806a0072018c0310039009e013801c810f021c00e40338066007202bc88b00ad0026445800890e3222c438484f9116213a42ec88b10b92076445881c80f722f403d4811917a2042452c8bd1149228645e88ba904b232c41248139196204a407c8cb101d))) (q (ReplayFast.packedGroup 6 0x254448e857b0afe10d422980d713ce04a46f54e239606176471285bd034a051405e8a9e9bd71d246f5867a825314f417480c7025202da698c09d014218b2449c34905d2119429d87bb1126075c6c886350c6e34dc70e802f005615b2449c34905d214ec3dd8d1b0bd2224c6978d311aa30d2467b8db11aa238463a387ec9aa317a42f885f3069233dc6d887ed0ea23542458c817007d224e29d80cd163a15641fc84d70842175444988b09b8327fc5008349125211941748cf70f8227ac0eb830f019a1544063880b103221ac01f8da5846208b414d82ce9a930d244ae892905d217a429d89e10bb21f044f581d71a160e243f387bb0dde18d431b8d09083e387269cc4650552370469c893112ca280c1a487ef174e1fac1d583b1075e26a43a187490e9e20b450589f710362164708897f007e06ac1a98d49198934e61b38da51a7225f40d58e229c4b17642fb86289c47258c47a87ef0fd62d6464c83ab0e8627ec1a983e907da0e9c51582af1255388629180571159387e2d785a7025204942e38a1a9ae30ba41c68d709c3b0ba46638d1b061e28845984d91883e1c146844d3988ca0ba41a487ef174e1fac3a4874f10ba1f046c881d71a6e0c3c2a880c71a72202c6cd485d8fde0ebc1d88ba70a761eec2b483ff088e297444e8093012e21746624e1b8f8203345dc89ec9b4b0d1c1748b350fde2e9c3f58b5907620ebc3a4874f1c32386c3e0891d12a2366c416882b019a20ec423830f033e07340878d4b01e236943dd4e1b868e2cd466387c11a9d38661a38e1385d2385a6a7c91d12a2033458e853b1a9e32fa6e0c9ff14021fbc479895f07560eb44d28dc112f606ac2ca835307d20e945388bf30a6218ba6e0c4651b8227543f58349166a331c4ae892905d2384c6cd8cbf019a0c3c0e68d4b1a9e155a709c743075a26941d5834911e6257c279875b0eae27cc4fc87c108a627ac3478d0b042a084c1c4892b1a2a06941f54dc18762257417487eb0a7615a43dd83ff1b810aa670982a89c2b209450588b90bea14f45128db78832171c2aa4da98b163352321c6850f821b02154cc2105d21fec4988965140628044e58349198e000c2b2897f035606f44ec858b16f626a41d68325194e28540f68a9503060aa43a3807b1966219c0568da8837b0d246638a011396259449882e90be617c42f48db70fda29b43a38751104a282c422853b1a361eec512852108321554237855909b610dc0638d090c8604b40de83769b8712ec25a85388acb0d246638965126200ec59a8b730aca1fb43a880cd15e605e4412884d033d2dce551850108e515963f48cbf0a421df426c8d0e8007272c5008a0312ca24c461082e90fde2e9c3f58b5907620ebc4d487430e921d3c4128a0b107a21342b2897f03560d4c00189d90b162dca001c9f712ca24c429d80030f7515961a482e900762cd46e6819f0a42044c65a84731b8615940e687bb037608b2709ce130bce1fec5018a011a9b0d246a68a950fda1d0c3a387490ea227dc70a897f0b2a38644ec84530d1e160c0f580fd194e26a270cc965126211942f985e91aa320b440d803f1416217c5488cf706920ba429d8d1b054a1eec5128d5105d20c24063822d025a06ec6d44e1586920ba470a89d91b7627bc70bc0cd177138564b289310be6282c6e68b1d09ae2a1a6a6c5e7075a26a46a6897f0b2a385466a89d89c2b33dc1a48db792ca24c46d8c5e90be20ba468d8db11a4e36da6a6c7e919ee0d244b2893105d22cd470a89f71bfe385c6cd8db11a99385e55185010f0a19ec1108b7e9c2b0d2459a87e919ee259449885e71c2e36c465f8e151c321df426c8b5c9c3313445ae4e178bce17c470ac9d91427161c5094e138fde1fac3a183af075a0ec41d5846505d21fec4988965140628044d483490e921d3c4fb8d9b105a206c42c8e1112fe00fc0d5859506a6331416283e50712342c18689ef01821a5408d86870d0a03d4109844d11f938461a4896512620ba46e68e1113de1a54343868503d610d47098dbb13b1384e1a482e90ad215bc3da8dc3039a06fc1b4830a9c23075c382830f0ca2030c6aa4e0f8cea1ed42b44e0d8ea21fb2705c3930fb1382616587869c0f0e44702c70b0fad380e13f87d69c031c043eb4dff8c7a07bc33b4dfd880e137c2164dfb887e11ba6fcc81b104537de21b8de69beb20c450f84371b0537ce05280ee9be30a741174def871e37b61748de09af706f46bd4d89904e219c1c782e91b1137ae31d8cce9bd337643424de1868e2c5a6c4ca571b1237826f3c5450ad13796165870b0efd378e12687430ea2095443388270dd225626f0c375039a09526efc5430f7537760f58ab09bb7035c5b24dd9886a375e29d85689bab352c3dd4dd387fe111a6e8cd1b0549373e2c68a129b9b0d1c59a8cc71449371e6e385b89b9720246cd4dc993f618cc4f646f58a421bd43be4cb580762bcc08980c301e1000e1d883af105a226c41d8d9b1b0615ac21a83ff196a1a14223800308ca190c32286c09b8f064c2e04d99807636626e2c2150d1d370e06e88090a8a1eec1ff85689b8319bc52e4dbf8d0a279a6dec1f5194d36ce1748db29b771a545544db98c6e18d426d8a1a854b0ba4186837306e2031c0bf82a49b63366c6d884d3144936de1d783ad0762366c65a8413105a209451280071136) (q (ReplayFast.packedGroup 6 0x358e1c782e906e62a0c54a817f1ae5339665e85a11ac60d1c4be8b9b1c0e0eb44d38961125a179c67285f119aa275a6b1ccbd0b42331c1d689a712c224b42f3838f05d22e6c3eb8db30e1232fc2f889d71bc2367a2d0c38f05d20d245cd87d71c0e0c2c5418db30dde1c2437981cd0b420dc46f187ec8b4336cc174838f0fd238a45988d89106616846b14cbd871e0ba44ff892912ba0d246858cf717361f5c6d984db104e231c3888cbd1bd70dc436387ec997b2e6c1c787d709b60d246d983b1075e32fc2f68d64996337844eb858b12f91dee0018cbd0fde1dec1a4892d12c2344252ec1ab14b91dee1d783ad07621fac5ac87490ef6364c6584cbd93fe1fbc4ae8929075e0ec467b8da11aca172465e4cc58b8a2e6a3bdc74f0e92331c1d783ad071e2e6c3eb8db30e121dec4118cbf10b200a46624d118fd61d3c673cb9b1c0e33962e985d1197d32c652b81cd198e32c4100885705d20e3c1868b9b1b663442658c093012e08ba52ec35319c9000e0018cb10006339c52e4d618a0e14e269cc63b0f75339e2f382e90f7a280467387bf13de075c69c89d90af635846f5897e9b8700ec6af4d61900206ac1b086290c5a1f3c273847f0a1214e223cc479080a10b269cc80119ce1efc4f781d712ce23dc4b289310bce17cc2f885e913ca34e41a3897f035618a42ed85d700d609bc70a8d711ac134e63df8d3913dd354e2e28b569a7325944988dc29a5334c45054ce792ca24c42cb85890b2625fc4ec89cb0be617c45418825109a03341a38d1b033e2bca66dc0cd1a7520d641a85f4996b1024287845c993318a4317850b0a71297600187bd037a259c47b880106ce1fbc5d387eb16b20eac4d487430e9227f41aa89f7065e085449583ed07ce06a41d48287145521760eb8bae8c8721240cf45658fd62d643a489f0837b1ef450040038006264448288e1127624e44ca82e90ff606f44c285650bce2a0c3e0898b083a2cec4c78d39131217b42f7853d14161eec2ac80c71aa915964c98991130a3084482893919b60c542b2898716f625a41a58b350fde1fac54183b10e9e20ac41687c1108e20ec4c5819f083a03340878d530ab115964c887eb0e861d244c68dd90c8506f60018995132206f42f38565130e161c3e0898b10ba15ea449c8a90a45217621a8453156e26322b2c9051272265417485f30be217a43e0898b0a761eec5418a0b110235540638d270ab2107c3258d710ba906f64c881bd130e336c3f5858711c224ec3a18749131a114c3478215042615ec154c5ff0bfa34520dec46512720ba429d8ce70f7618c431a85690fde0ec452e40039126308415482e9196a217450189cb00060d242f3856512fe06f40d589d90b162dec314862d1352139c1d683250a72035c284858290bb308442e8c99139234a44eb8e190f8227b40eb8e2f13f618cc5294e2f92c623d42f38d3913c617bc2f68961125a370e6e18e159416366c7064dc3998e346c6b0cd91144934e62ec8d390b7218ac25a81a914e2285c3f34d298bce157c2f489e30bb234a4637851d1a7227ec3a38d4f8de21df269ccdc30b7132666108c9906921f046d68d51150634e46a787ed142a0ec467b83491a363854551850116e611bc01d841d12ea273c5bd899e9a9f0d246d68d51150633dc2828d610bde353a716c6ef1a1136b6014802d123a075c1164d618692354467b8d1b1ac236b44ed4d6186920d9c2ec8e2d1a1610746b04e2d8bce273c48e8e231c2a162c0bc89751c5703345794d3985d224444e081d71b220c3c2a88d390f7538a604c80970f0936c601d8b729a9f346c70a4a83875e3832399c733150532663e086c106921f046a88d4f193135861c48d611a11354669b81d712a1353e2f885f3069233dc6a887ed1b5a346c2f8891d1a9e36c2713c1ab06a60fa26a8c34919ee1d0c3a487511a3635446d6c1d71a16107469a83891a1217146b0c6ef0fcd35464f3891d1416289429084191ac21a1264cc34905d224444a289c103ae0c3c0668d5090bb21746d689d70f8227b40eb8c989c330d1c19d897d16f6269a64ccc2105d20d9c64c8b7b1c4d37060ba819e9b5b217429d87eb0e861d244fa8643086a15a242ec7ef0fd61d0c3a4874f10ba30843e086c119ee0d2468d8dc103ae38646c88d37144a32fc6d6890116f624526e0c9c1123a25446df8cbf086a14846a4c41908dd21763e086c106921fac3a787490e861fbc1d783b1174e0ba429d885d16ca15a40158435086e36fc0eb8e191a6e34f2698cd550f75181e698809d0142181c3174cb585d227fc50089c7069232d42f38d4913aa1f044f581d7061e37042c580cd12f537061a481d712ba24a41b38e2313c234d452985c71a7318d431b8e1c996b27fc1a489c712ba24a461087ef174e1fac1d883af134a34e44ea8b7b12f62cd46cc882b105a211c41d819f19692dee0d5858b16f534e63f58743138e14ec2b48435087e190c4f9489385520ba469c85e71b82224c5018e2913ae161c3e089ed0af610d42298ab713e938a62f385e913c6176469481d71c5216547134e2983ae18a40d58e2792fa37ae1a38b7e9a9b18cc3dd48938bce35341a48cf705d211944498d1b0f8237ac0eb8d911a6e0c3c51280cd0aa220643dd803f0c6a18dc116802d1c3937ae17485e706ce273c2c38e2313b617b42f7853d0f76) (ReplayFast.packedGroup 6 0xeb41d586070cc636846e58049134d3686331800306ce202c3e88d5b1006181c1c783ad0756267c024ce19009237d2331c00306ce202c3e88d5b1006181c1d683ab1c32198c4d3804912f9198e70c86629b1306ac0904d758bda2afa6adc80b071e000c1748d891bc20eb41d58d5b075e0ec46b2cd650b2a35d26b2cb9b0b92240449a8d649b13202c1c783ad0756000c6c48def1b42372c6ad4da19006215a6c4c3ad0756000c70c86631ab7200c6ad46639016198c6bac349071e0ebc1d882e919ee36845cd87d7061a17242e8854f0aa61eec6d88d751b121b2c1ba46639016000c40186070a6e2e6c2e2862f0356237c02286629c3337bc4054e15885619aa6fac97d12ea372e1a48d0a9ac71d8434346639006181c29b86a70936198c21487a90f661d0c170806b03522a043164d5b934e389c4be480b875a000c17482010f7a26a440583891ab6165c6f0897e9ab71ff41aa87cf0f7e1a6435789ef13ee272c0eb8d5a90171ef43fe83ad13520d541d58d6307d20674066880b0b263852405c0cd06aa1f3c3578e1484030eb400182e9101608041c48df5126225944d48a0306920c2c18681cd01822c5c063897f0b2a162c0d583531842272c4ec81170a76035c5b2856d0be210dc6e54df587120eb41d582e90fee37d447a8963134e29c42f085351bc225f42ca858b06a6275c63783310bce376a6fac7f707120eb41d882e9069233dc685830b061a07346d080cd018e1f0448e88ed12a2254c4ba83a514e216542c581ab17e6132429a89c1139e18ac59885e71be936c604c809308ea25121b4c5ed0fd508061d783ad07620eac3bc82e91c3224c44b28a031ac6200c1a48cf7166a033458b8201061e0da44f781c9039a388c71a8e3b1c6217c44ec85871b62272a71dc6ef0e2e38ec4fe4e19875a0eac17487f71c321fdc1d783ad07620eac3bc82e9069233dc6d082010f8224744a88857019a2c5c1878369039a388c2e28e350fce1bbc38c89e91c771d5c3f584fd0db1386e2f489ce90170eb41d5800305d2202c47a896314061fdc70d8a710bc214d439786250c5e179c1ef8b8c9c371fdc70cc9a71c4e25f41a38e1a90170eb41d582e906ce0d244058389162e38644b389a912fe200c024c1ab06a60fb414683a902de05ac31781210a6e012270cc2e906920e2458b8d0b075a1f043fb860711da25d41d28e1903562fcc71bc5350c5d3866538801f0042238c46f88f783560d4c090480b86920eb41d582e91016342c58b8d630fee1f0442bc99f1c4e25d2405c349075e0eb41d883ab0ef20ba41c6838b0402215c498896511ee259c4f78d631006033418781c9039a388c2e2880b1c6a3864718c7eb157e1d0c71889f69c6b32fc6cd84d71a961562718c6910d0a1ea433585370a6a10142154e23819a349c58e85571a9603c270cc5e70c4a18a429b819d1c2b2bcc4e5480b9006202c39548578ef20eb41d7838b04020eac3fb86070f8223b44cf88570b8a17645f989db05c214f41f3835319cf2c6c4ba48578fee181c3f38a9d101706a4673420186920ba432281d7061e36b4063855110161eec42b886b0c6e18c41004de385c20faa6cfc53d0b51358e4d4897f1006389a688c2e10f5d339e1f587a30c5d1dee2fb8e2284030804167822881e320e442480f1033e043a001c003000226443bd8ce699cb0e3c1748b9b1c0e33943f74ce78fde241449c838f05d22e6c7038ce58ba2174c512837315062a540bf8a0a996306c413882548ef70e3c3bd89910f7e30244c5477b9322241449c89930ef632c4673834b12d2162c6724ce7920a24e41c782e919ce0c342f880cd130e162c4b44cb18bce0eb44c08991120a24e4658834b12d23354672cde3130d32c62f383ad13020ec448289391736381c67385d10ba617c45128987109233542bf819f12d2035c5cac0cd021d1dee4c88905127234422d0c1b503b5000600185a119621dec7188b950b2e1624174838f19ca00041a3890112e238d42f98d9e80030ba41c78ce500012e565ca8099012e35cc65e4b95871e30246b1833b1b1e0d1c5cd8e071c3217442e98a25172a17cc2f88e149ac7245c65e80019736174c70385d1104e219c1c787d70de60ba46b183711506000412a4e318ef632c471885970b120ba41c78ce51c6a38da71cc0cd022138de1c782e91bc224046734e358be237844b84e31996238c43bd4b959a3a20045ca8d8c9c67031c4064e31871e1f5c38183ad197a363c1d585e706ce2e6c67385c50b9217c44008629034a06a43df899f13b6273c1aa85bd125e05123bdccb112ba1dec718859712f60d1c7174e3192ba179c717834712f620040d58cc50c5138be1c78b9b0fae17442e98cc7104e231c71789170e2138be1748dea99cb378449a4cb18fde33946584d738e061e1a672c38f0fae1c0c65e8d8f1a2132f63df895099631fbc3bdc3ab075a26941aa88010f7e0cbc4f58917068e25ec0d583ed07d20ac414682e48b43000c3bd8cbd0b4224b44b08ce519620d1c4be858b13ae17cc2f88d9e996316846588d729bc717c46734cb192c224b41c782e919ce17c46584ce599ca32f42d0833b134e0d1c4be85e719aa275c2f985f112c224b46cfc38f17361f5c70387090ba6378a672cce51b3d38662f785ed1736381c2e685cf1bc7289470a4d9f997a16846b9c961125a)))) (q (q (ReplayFast.packedGroup 6 0x60c3f74c2b89ae1f5260ac1d7182a30aa63cc0a7025530ae19f82e70faa0c3c2a88646982b0cfc0eb82e706161f4c74b42ad91c630ac69c8ba11baa3a6c19f8c150b8a087c17387c511b6003c006800b0ba217242e988bb18f223442cd80df162e03342fb8389072a1f4c18785b90b7a2cc4411849d0282214c0ed81af036a06c419187bb0db60eac15688d506fe13cc7624c799742008400f800b06ba06ac2c58117021631e40a085bc9d370cfc60a88e7043e0b9c46d88d70042007c72385d10ba6107474d8a251d72206446f803d0356162c23a811711d22a8c06b8bf71d5b38645054dd5982a239c19f82e7001e00340058ee311a230f475688f305c637544768e471d73236c46b85d1019a0c3c20e8b3103a233a42ac4dd5867e0b9c030801f001a008c3548dd50e2e091437781eb0fae0c8c1c483ab06fe0adc1364ead85ce0cfc06f8c3d11b6235c70285d1162e28943e98e791d4b1d3c7524e05872a381206fc3b501be0c9273cc8db11ae1fac3f6877d030a0ecc28f8521144d3056007800d00163b8400e8ead182a1a8c3568e78982b009400f800f001a002c011849b092e147421a8eb91206114c4658e410e9223b460a877c9d7314ec75c856c9dc70d746c44eb981ae038c75c88de9d5b0cfc173800f001a002c2ca858711a223a458b85d10ba60e547564ee1867e0b9c00f800f001a002c01182e30d663a34122835d03d6234419380e312063a4e012801f0a6e161c24d4d399856238c74982e711b6235c012800f001a002c011801d173223b43ec87d5072e0e5437787090cd62cc4411869711961d2460b8d2719d234e44064e93867e0b9c3ec87d50dde37544768e931d3a0c242a84dd5804a008c354866a9857087c4718ba1001e003400588fd1baa30ac4684edf8016003c00688bb1dbb14f476dc5c5163530ae005800d001e23f41cf833f05ce0d9c76d42ad91b6235c674882b035e06c41d98c2b187e0ab276dc00b001a003c47e88db11ae1fec3e088ed019a2c5c1878ebd04fa07443f386ef1db21ed429f85411a962c3c327880d1032107c411804102a6045276cc0cd11b62c6c2ac815b09ae3b5e1cc881310f93b2e32587ba9c3b1f044764dd586ba375256ec7f915b937565d0839f0042007c00587fb035636241f481170b160ef40854ba191c6008400f800f001a002c47282ef075a3b2c76b88eb1baa0cfc46f81ab1c3a23841ae8ba1022d3876005800d001e23f43e088ed1baa237c475833f075a0bbc46d88d703ae0c3c19283230aa2035c0f687bb1d7218d44738e1d083a34d426d86569bab003c006800b11d623f43e088ed019a0d141d682ef11b6235c1878ba70fda2a541928323035e060c61f80db141635546ea4ed7801600340078ecb1dab1ef447e4ed386c23622768c41d150d3b2e4728ecb11c53b3e2e887d49d973b2c1c783ad05de236c46b8b9b0fda2e9c54a8d951d9b36cc1524d898042007c6c44ecb8042007c19c833d067e237c47a8ec98b2e3622763c3f509493b16133808e8793008400f83cd0792045a372c1410b861b941c34ec3819a38ea745c0d701fa3a2a760c34b162d3afe2f48b649d7b003c006800b0b8a176445d8ebb8a7a155a75cc021003e06ac2ca81189d6f13442698b5c9d6b056c0ab8b569d6707446a54eb18be22a2a757c1111b820452756c8db0a76038c5b183251c32390c2b64eab85ae0b0a6b0c1ab0c5218ac2ca8d609d530e3c3eb4ea784120efc19a4ea5987e282a751c3b3187e1fb2750c2670dd13a7e2b3858512053a7632387d49d370ce446d88d7001e0034005835d11a2391c0668b31061e074467487bb1d33192c2ac4e979a12075c74ac553061d191e3dd86470aa93a4e187864d0ab93a460d583ec9d1b007c0118e8c9d1f075c3284e8d85c6092a745cb6511d13a262de88ba9d0f075c46d88d71b2239ec5294e858c6a18dc50f4e83801e003400586990d623a064658bd5118139fe3a4877e9af3008400f8d789cef39dc00e4e7d8e1e39ee31a8637143539e64768e779c82232a73ac69f08b939ce720801c9ce30aac5134e6f8322170a736c703003939ae69381d903a239a60678e67883e105c50d4e658a762d8a731c021003e068407c8116908307644204e618e461c840354e5f83ea18ec19380e91019397621f8b389cb71abc24d4e598882110c5064e57819a156272ac5370931394e20284629ca314dc3174e4f87020a1c1c34e4d854206dc1294e4b8f6e0c2a724c5bd0b8605bc270806a9433074450c4e47872a1c3c3eb4e458c6e0bac3dd4e418c621d2472086749c8700bc7224e418e921fac2808e43005e1fb472081850c621c0c714877d105622a4327850109a2148a722ca251c61390e3a486310e061df4233864e9c830a9c5584e3f8f760c94191863b01b638f606f8a3c9c770e3c1864e35831e041a718c5011c4706145054e19864a0a9c1934df58a8a10dc2b64d5b841a0d641234a2381860bb4186480b8d5a010c24b46638c72288a024c80b0006356c33180489acb0d1c48b466386ce1f4440183ad0756198c4d38def12fa16542c581ab06a630841f6828d075205bc0b5811701ae35926d0c013002a00ca6b2c9d70a762724401856b0ada179c21a843f18de27d43d387990d09198e1d783b11aca0e3c1748349162d0126001836710161f446ad8803071e) (q (ReplayFast.packedGroup 6 0x23bc6c48c011c5d362619c82ad001e003400583ab077e0f0404787ed0e8636241068e2f869223026c4c2ad06661a3c06b843508b623a4672c53b0ad92eae3e28339001e003400588f106962342478c2ad003e2dec6c485951755235e2ca8d8880c73394007800d00161f0447e805f1d12022c03188bb028e17245cd8ee10fb1018e007800d00161f0447e8e89011a23c425d80630faa171433fc5f90b71018e006800b001e1f0447e8063003a3a2404688f11e2a0e5c25d8e051c5e07ac46d88d7004a008c37787090fa619ac37388231a4e1d0c33f88cb0cee18ec31e880c9e2b12ec3ec87d70b8a1bbc788c5b91e1f146437348f199ca003c006800b0f8223f4031801d00c223c413686f31e213a26007800d00161f0447e8063003a381471781eb055a236c46b8e890ba617445128f0f011e0a6410a88cb0e9229b433d8e310fd53c3e005800f001a1f0447e85c9117617146728063055a17ec2de8141031e2394198835100053a26006800f001638bc67287c111fa0ab45cd87d9117a0e247878381056e023c5f681411e3d38be672800b055a0cdc19780d71d1223a45b285e71c5e0d4c0844e898016003400787c111fa3394156832f06720cdc06b8063003a236c07e88d1019a38140878e890ba617445128f1390923c2e0cf8f0182ee05e43f74e89801e003400587c111fa018c00e8ce5055a0cbc19c80cd11b6235c2ab87d90faa1ee41cb8709160a0c3c67788c09c5f003c006800b0f8223f415680f9031e23440668b1d1de217147444ce58756003c006800b0f8223f4031801d055a236c46b83b919ca2392031c063001e00340058f0111823c843bc87c111fa0ab446d83ab077238bc47240639006003c005800d1e2a232c78088c100c623a4790853b055a3c4c473843f0ada035c198833706a607ac10c82b111a219e478587b71bc13c4e007800d0016018c78a87c111fa0184012801f004614dc35384950cd6118c3778717011a3c4a031c0631e43003c006800b0f7e23ac1a48f0111c1018e007800d00161f0447e82ad003e2dec0318f1f91a222ec78ec0cd1de13c6e1a98f1981fa2aba031c00f001a002c78088c10f8223f41568025003e018c011880316f617dc46880cd1e3219ac74986ef0e2e239c3ea8af30b8a06742dc862b0a5e130278cc00d0016003c00f82ad16f6234406688031e02230478a86590d4e239c01d811101ae161422f8517011a14bc10c87af066e0f441994f1781fa162c54f4f15801a002c00787c111fa008c01286910cd61bbc1568f1507723aa44724f15801a002c00787c111fa008c01286910cd61c5c37780611e2a1da47894f158016003400787c111fa008c012866b0dde0ab40308687042a3c4e1368f118fae3c3e005800d001e1f0447e8389071e0dfc45e4f0d86a606ac1f24f0b87120ab4007800d0016389c1f588d1033a00ec08a81130612035c11681eb066d3c263a3877e9e0f0bb43dd4f058e9219ea5d5c8e70042007c474859b0a7610fc0d58bab0ad93c0e0d286269e030ab41a886a91d193bfe1628e7e9dfb0a9c3f64efb85e615043dd4ef990b221b277bc40f143529ae20e8a6b161d2cb60ce8b2c9deb17243ec4ef3953e22ea778c53d0b92155a777c6730ad13bb606380b69dc30e247704eeb84ce0e1a774c85303b53b9e28086749dcb0adc3744ee38b1615fa770c38111793b4e2f487ee9aef074c6bb4ec58be210ec2b44db991b6235c5ae86571b72194a75cc7ef152a20d2752c8091c613a7e06681149ad30aec1c348e3821e067431442ad801e003400582ad11ea238c76a4c818b1215fa471c8e311da0ab43df88f491c70ab447a88e3182b237c2cb8ed291e71ffc6b448e391c60034005800f055a23d447988ef182a22ac4604c15867a0b9c00f802306be1a8412381eb10021f3c2c488e901c60c9a479ce4111e622ac470835f17431ac474648ab819a075c52a487f842e1a3a43cc8ed001e003400588f10df23202156c8e31742003c006800b055a230443c88ed10fe23f419f82e711b6235c69c8c151156232c0fa832706462ccc1d988d51d3e1d0c3ad86e914160934752863d0c7620240638d27061e17442e981d314493a9646b87bb1a9607340df4e9f81ae003c006800b0fd619ec2f384351d3d22ae01188e31742003c006800b055a230443c88ed004a21fc47e8c150cd60b9c19f8d3911b6235c3488695003a239c7028ea50fda1fac1d583b31d7217442e98e43115628943e98a0b061a2a8c2a9846e9d73381446d88d7001e003400587d5174a1f6438488d507120e5c1c0837f144a099c50584f30bda023c0a088ba9d4b2e84007800d00c6002c3a1874711aa1b9c3748267042e1a3c28784bf011e11741de860302820e042de8e9b871239e62e287d8982b0b9c19f8d3911b6235c007800d00161bbc3ea87d70b8a17442e485d3072a2cc445d88ab11e61c5c4788c15187e38763ab882a982b236c46b800f00c61fb43f583b30bce20ac2dc84f3098122ae46d8a25115634e460a877d1cf237565518522982b236c46b8ea490ff003c006800b1182387443cc367182a21fc43c81d7067e0b9c187830b02ae0e6413c82810462342420e8817019a00fa43fc1d7067e0b9c46b830f061621fc6ea8e8e90ff055c46d88d705020e6443f882709b2194c6eac6370c6a288269cc3b5064a) (ReplayFast.packedGroup 6 0x13fc0be80a702960aac412882d141621144068d5502563bce17a87ba912f16bc2d3817d029e225a772c69d1dc3082c343441b8e1a106a76fc38f072a0edc41b8b309db324fc0098011002a23fa765c7f905c61eca75ec537100618ba750cefb05e2203274bc05711921c42749c6491c952f4e1d68a1517a60c8a468c9370026005400888d09c930b9c55c4de787e6379a005c00b1c910aa600582a89b43002c6d0473380161cca730c00b1cc134fe0058d3e9a2b002c68a4c978016325a651c00b194502160058084992b002c64a40838016020a019c00b0065021e0058086806b002c01a4c8f8016323a01bc00b006d247e005891e8e57002c3954bf380162fca396c00b0e59312e0058c4a9603002c5804a9d80162a72538c00b14e128be0058a2e80d7002c0354a2b801628aa50bc00b142d28b60058a2c9d1b05bc0b183829cd739ac5ab4e8b8d461a2a744c16102893a1e3a1868e9d070a141354e178016385a73bc5e90fd5398e0b283ea97230cfc5c84e2389ee388a70bc7430e92247c4654a19883e105c50c4dc38a6e1a6c24a4db981c217cc2b54d7983e634cc33b4b758eba19da596c0e10ad605e40874a578ad62cb408748f18a7615640eb88ed082e0c3c18987b705da3ad4328880d0502208a477c35107723002476c1d105d60c3a474c3510669239e071810e91cb033479048df8b2623ca156c1050661007e35887ce80170ab400f800b06a6237a471c76d1d4123863b086e68b7f063c08440638bd22d62007c78d0c55003634e8aac8017018c476801f0b7e0ab4007800d001603341a888c103ae0c3c18987b70f720ba4328855705021f4c76c48db88be161246bc54310f317a459043c981ae0cda078c0e10bd62d92047c43f1b8501863a48784804b0e2477a40238bde1fba010c0cd0625007e03188ed00460084007800d0016009400f86b30d4639da012c00f001a002c460806311da009400e80230e0616fc5cc8e8f0f6e3a5a012c00f001a002c4608023004216fc03188ed055a009434d88cb0c62245c74788bd0dde0ee41978219057e0ac440185370f5d017e46d8218804b008446b80210b7e018c47682ad001e00340058025117a0ee4557832f03d6075c11482c51d26200c08481a507d90096011806311da16fc48b40238b7e018c476800f001a002c47e806100be234401288e505d2007c70b88c0803f018c47682ad003e003c006800b00463a32012c05f055a2abc46e818f004901863fd85bf00be018c476800d0016003c15680250782069419783e907da0e241cf823911ca342c4604025801e002c00688d100c623b401085bf055a00942c388e9021214ec0668aaf0ab223941748ecb061d00963fd800f0016003446880210b7e0ab401280610662035c0668ebd11c501863fd82ad077e023c29586250bb23b7a012c5e7151a0ab4012801f00160cc419781090af217f4249808f0c2a0ac41f6405f91ae008603188ed11ce1074007800d00162dd42df8e8901e223a45ae85c5055a008400f887911e206ac477811701ae3a2c2f3806111fa3afc45d805f07120e7c47282e91a160f24470405f855a398c02f800b1af205142de406180c623b447385bf0a7601846bc88e505d2295c75486490f7535e603182ad0772300471388030d8101863e8806311da107429d8559001a002c00780c716ba0564156806100be0e241d487d70772300438788c103ae36e243cc06311da239c20e800f001a002c77080f191ce003c006800b055a21e46bc88d10abe018c476841d001e003400580cd01e2156406b853d1de538be0668bc890f3239c007800d00160ab443c833101ae03f4468855f01e1236e15f8ee481e3018c476841d0b7e0ab418a88db019a29ac2ae8559021e136c3da85411e02055452980f103b2289243cc06311da239c20e800f001a002c156805f07560ee41df83c1028a023c3f785e710f223f471788bb0bb216f2717c53d0ab203342c588de90f3018c007800d001621e454288bb0a7a2e862e4855496eb3a2447385bf001a002c0078b751182018c476841d001e00340058e831e42342400e80cf018e1c1c7434b7580c623b4006800b001e38bc5d088cb16ea0072790c1d717721edc5294ee191a22a1c4744e8980c623b4156801f001e003400580231d122384746c247041a3a340f58ee111953a264738e890b7e018c476841d1e413c8e3a987ec9e43018c47681d7001e00340058d090ca6299c377863311de23543b08d010d0e10d40f5846f04523c7e28e82c50f593a26007800d00163a2400e4411882218d43294ed585d6287a744c06311da1074684806311da107438381d714a61ed42ac80c7019e3a1a60ac52f0f512eae40b803c91eb14ec36745bf982a0034005800f175623d403188ed055a017c1dc83bf078223940a2808f0f7a23f41c78b9b168617142e488d50b7e22ea60ac00d0016003c5d588f51d1223041a38c149d130ab45d588f50672018c476800f001a002c6008e8911963c7c00e8e411da93c7e19c8e8c9e2b12ec3b186e69dc32ac400e4e8980c623b4007800b001a38bc46586b10d6a00744738b7596ea3b52717c2ad003e008c6adc6a11ab50f2671782ad003e008c1e583c9065a0902717c06311da0ab4007800d0016300419888cb01fa18c44748d898a761eea5d5c339055a003c006800b1756))) (q (ReplayFast.packedGroup 6 0x251c50dc94f0b9214f42ab80cb0aaa3bd43ea8d9f0b4e1fac3f784190fbb0a040be84ff1ce1017647d80911436298202dc05b07121bbc1e987d712cd016e377836d12960f4c4b380a1013a01fc03e808100b60174315405b80b62caa02ec5f716da253a02dc9370dde016c02e83d30ef21cf4163836d1296259c03f807d01020334778894f0bee16e437187ef1d520eac3ee4f49869624da163cf4b07a6259c3ea85d30b9217447a482c69e9713dc282877c9e93060c0bc80cd0696043a163c8fb012217d445b88bf144a205416387510efd0f4e3fd83d296e33a645bf4b5b897a16e21e9cb710dde181c5ad895307a6252c2c58587126e251c5e0c0cd14d52d6e5b880a1013a2f0431585e716b534f613586ec9a63010408a43d38f7a258c5b886ef014202745e0862b0bce181c3e083d312a61c644af8f4b1a62194417e8d889a6314ec2b4856b11f6024431883ff0fd61fbc3a8874f0302282c6aa8d3101ba34f2502c69714092dc65b887c117821f9c1c480a1013a18ac2f3809f12a63d242fb894b171a3d2e30380a1013a2f0431585e712a614ec2b4843511f6026c048895f1e96103420e841f128e165424a893706960334478893b0fd61a8c3a489569e9714ec2b4843516ca035c3e2809d0136156453080c1126e045c2ca89471642255c56f823b8d1e1a1411d86c09e93181c5e087e70712028404e862b00fa0204302858b0b0e24dc4a3841d14c13d1e29e8cda9e8b1fec3f34f3f893a16e26f4c6750cf618f40fe4d538142027431385f71aa522be0d688ae962f09a44574a6186962c5c0668a609b4f056c1864d53839e252a623c33704760cc25dbc14307092ed637c86508b9b17343ea4ba3872e311c1894b6d8b921f523fac7f51c82259a56ac1430b812a2e2c48606839f073c4a38a8b1bee3cfc5b68d5295172b5406b809d01362ed45454b6d95aa035c04d809d0182046449b8f3f16d7171458e4a8b9e8a2dac56a80d71746255c5db869712762db4348895f0c8a23ec5ac8a8b16f220344148547015e1eea5bcc2eb1b4d2a2e56a80d71746255c5b58bb70d2e24ec5458b6d813a026c5b64a8b839e251c5d1895716d62edc348895f151637a434b893b15aa23ec0488b7901c200ec416875105921fc4153822e96f324fc06b809d01362de449b4de99746255c5b58bb70d22257c34b893b15aa035c0e7894711f6027404d809101c603ac0748937023203046f48f471bee2a2c7a08a0c9e8f2b5406b809b013a038c49b811901823d166a98f3e9bd30d0c6f44f4187661d443f84de985e2369a698c8fb01d20c746984bb792a6073c4a38ad501ae10745db4b6b9746255c5b58f3f0fd61d0c79f8de896d72b5406b8b6a976f027404d853b0ab22ed606080cd176d2b567a0853b15aa073c4a38ba312ae23ec04f809b012201fc03e80810fd617c42f48f3f0ada253c2e28bb50bb215544b3840d08321f543ec87ed0dde0e241408eb50756390c1d9866b197e24fc4a1837f1616242a7a0cad517463d027a1c121023e02e40854f418e8614ec4ab8c1b0ad92ea659f87ea95ab2e8c4ab8ad50d22257c34b893b039e251c47d809100fe01f4040853b0ad63afc2b68d6f0be63cfc4a785c50bb215544b3841908ce1f643ea82811d6a28946608a0a95ab2e8c5da8f3f16c9073e5d1895711f6028404d84651752254c5da8f3f1e861a8c34d893b12be2b542b7856b0fd610d43da85470a8a1d3c2498447081a226432981cf10112b565d1895717523d0c351893b013a026c06b8ad516db0ce41a68b6c95ab035c4ab869b12be1a8c49d8bb51e7e254c050809d01363d1c49b811915aa24fc07580e91e8210346ec84929e8303047a2855895ab026c04e811901821a8c49d80a115aa124c20681d71e813d1e06b8957176a3cfc4a980a10136038c07080dd127e2b547a3849295ab1a0456a4f478d36257c351893b081a1fac47d80910ea21d3c5058d5517153d1647d80910f6a15143f586530ea21d3c0e78a0c9e872ea4050809b00ba126424d840508613cfe050809d0bce189a5d4cba312ae028404d86950932126c21a840d0a76028404e85690bce189c2e285549747028404d8ba31e7e2ea44a3853b0ad210d424c86a7170e257a5d4c8fb0142027c048843f164215bc70787b50a8e15143a187490ea61d6c3f7867912be256c0c08717199e2ea43d64ba380fa01fc04085e9129e02742f380a10c4e14ec2ec89670b8a17c42f988fb012215542068ba30aae1f543ec815709b20a045128a0b0eba3bf677e867a9e7f254c79f86069e83194c3db830e9ca71264729849a9e7f1fec40189671c82257a79ec07b10b607f279dc721084e3ce6373851708153cde17187aa9e6b0e9c50b4f338de21b52798c99717ae26d2797c2690dd528a636f829314521cb2706c29d1c193cae3ea87d90e120e4c5984a1b881e154c189830d04fe06cc1768a1a9e530b041e3808b0ee53c9e277816f00d533862a48ce098c305740a3468d8a6e1a6c49f84530b0e31847948f2b1e4e10c458684ed0d1a3cb476c85ff0c4e06242c14f2d8ece17f428d468d8ed21a3415887ac9e573ca449f869b08a6161c29b8c611e4e2be2794c93f0d36114c2c385371e4e12646dd8ad70d161da476c85ff0b0603ec0808045040e00c2793c01b0d0a15ec345876905513c962d38d9f0fde) (q (ReplayFast.packedGroup 6 0x3eb61d58a790b713eae34886869f5304ec1c24fa78bfa3d22772c6b31dc93e964018f369f4706ac3164fa190662cc263cc5ad0b4e05fc63c4f9f8d661eca7cec60d07d53e6e1d587f29f330b841f74b418a762d027cbc1990c553e563198b0e9f2701643ef8d1117e53e4602c87ab0f520b8429a8bf314e21f9a080c10101053e3e0ca80be9f1b1bbc28e87a89f170ef41ec8a3a9f130ebc5554f878a3a1df27c2c0f301053e0e3e487c70c493e0629c86249eff065c0cc83309efb016430a81a918961eba7bdc209160902ce059812a9ef3093436b4f77840e091a7bac5890af53dce1d583ec9ee308543434f6f875a1fca7b6c49d148d3dae28a8aa69d57070475581e88ae317cc3f781810ae13da62f38b5895cf0d845734f67887e29ba7b2c0590d5e14dc2c988f30c4a0d841af80451cb612642028af89ec710fc55a4f6189c213027afc9b71362260c64189b29ebb26c40eb89829eb7170c2dc816302893d6605e81449eaf01640088da09eab18c4327447b88f612042784f5381f615fa7a8c209065d3d3e02c82670e593d361b083e89e93113c2bd4f4180b2004c00a801111f93cee0ca8a449e67010c1254ee58086092276fc2bf17b53a9e082857e97b701645ed4bd385de2f4a446c7b51119320e3818b8e8003087c00048418d86320a3b8c6fd10811dbe3b7808d0ee113ee2a184fa9c3f14f470f4ea18f6e3a82741c3971dbd012610f80489cb300bc72c4e3585d238ea667c02d199d12ae2558f3a9c630ba47614e238c663cca6eac7691dc935ee04c8e229acf00bc7184d5386a23a9a6a3c2751af5345615b8d468123143c04841c383863a0a66fc0bd1c69318e02c8013002200544654ae395c630da2dfc0bd0b7d30de02c8011002a004c48f4aa780b22a9a5edc0131a292cae0e48b1f881a19aa58bcb2f065d259e1d68ca692c70e245c8407f9c1a01fa4afc4070855255e066833d0619254e2f38a8c929709f413c8228928f09a43744943840a0cba49fc01701a5020631b80809277006c22e48fb8eba1fb4153836c8fbb09f4513460785ce318a1e9cc370aa90db63188676839f1c1c59840a18fce027e3778e8e813b092c12481c103cd0246204845e810306bc328407f8ea21e1203ec43f1805016e00b814480b3016402d80a1013a01fc03e80810a7614f44a5836d129e162c2fb862680b31f7402d81cf0b2e258c2c5894b07a6259c2ca894714c6254c47d80910c0e17142e9809f12be2c7c58b893f1c0a2cc44188b2b12860ee441587511c1a1fb43c282a700b215b421f846b12ae300449d809b869208ba02cc10d013a026c02c80d701da045c05180d28fbb016c0e7859712c6162c4a587dd17b31fbc5c1c1810ad52cae0488a2511f632fc54187ef0be6282a58bca6311f6024458b4b1f91f602441a9893f162f2fdc545ca1b1c0a289a04fc3d312ce016c0e785970b2a251c2c5894b0142027c04e880318de179c3f78b210756255c1f58bd91815181e02d81cf0b16252c1e989670c0e17c42f98a8b12be200c050809f013a2f6a545c05b0b16252c4a983d312ce23ec04f80910faa1f6414083891d6a2cc44158a1b150624fc4a183b91e19181e1e9896700b6073c2c5894b12a623ec048860712be3ac43ea87d90fd61fbc2b582811d6a1d440c08a268c0f0f4c4b38803013e02743ec8b230fdd073e4a9805b07a6259c050809d013601fc03e80810c0e2004401896312be073c4a5836d16f6189c6a9893f0bce253c2e485570182048447d809106720b9c69c87d91c0a169c3f58f41072e337a4a9c3d312ce17443ea83d312ce174402d870909b2257c40186070b162d744a549378ba61f623fac5d1083215523eec05b00fe01f404085f30bde252c1b6894f0b16354a047c5a70faa12743fa405b8fba181c02d855f0142027c04e8a8b12be2c5c31585e70fd61d0c3d787b10dde023c2cd869b0d661a9c4ab893b171e254a047c05b126e164c35286b10d32251c4a9893b011e255a58bc05b0b8a2c7a57ac3ab14ed2a2e49b805b0a760f4c4b38db914c61f7447d80a1013a024458e8e050b8a174c2e88a250c56282c2f387510fd51f763ee880112c5286e3a88c5c804309fc01047dd8f8a0f4c4b387dd0ba2174c02d853b126e157c47d80911006257c0e78a630b36119450d87511b72282c4158a2511521c2c6ea87d704f21e1a50dc3d312ce1fac2f98a1b0e161f5c13c877e943723ec048895b80ae28944568a0b1baa38343c248af8a0a359a3eecb1f00b70f4c4b380a1013a01fc03e808112960db402d89630b12189c2fb894f0b9214f43ee8af48feb1bbc37347dd95161ff44af87f512ae2e0c5b08946858f2b843d7405d8e062db202dc93706da252c1e9896711f6028404e809100fe01f4040805b0b0e189c2f385f7129e172429e85570196155477a87d51b3e169c3f587ef09961f7202dc9371e922cac02d880312be251c4a58a1b1e9a0f4c4b382c70fae1f6438485d300b90b1e1e989671c0a033403e807f0102253c1b688fb01220e5c1c789430b7a16e40a18b17058e1f4c37987090aae256c5988ce9097a22ba58bc7eb16b21d0c4ad86e9097a2c5a7a6c3d31e3a259a738c5c91635286e1e9896711f6024403f807d0102179c2fb8a1a96570db44a583d312ce23ec050809d012201fc03e80810c0e18ac2c385e70bee) (ReplayFast.packedGroup 6 0xcda87cc9bb075a26a287bc48b0912189287ac9bb13ee27f44d48753142943ce57c9096885b37f421684eb0b7143c616d87aea1df00440a250c1a1821d243a389f0a18327cc3a989f8a17317e428d4fad8d4a1abc21641918cba06421bec2b905660a5a0c8d0b91f5a064420386eb210628241be85c3033243020c8d0b91f5a06448468405080e254c1d583bb002a29dc28d50ed96ba273a830cb5d20c143ae19f899ea1d3098437550e78d521acc21641918332064268fcd1f139d43964f8898f20be268a871c9d91352181c4bf4fad9f5a438632e8af8a1bf420c13090dd8dd21bac25d8774a1b706547ab50d986ca0fba86bc9a30de6269285cc65d217143561a18a32a1a7176c03550d18a762762867c6190a3543365ae90a6a1970ba476050bd811642f2864c9ad01c625b2863c9fd139627644fb8c75140143160e38084a187275c4d3860712f9430628c8014a17f26ec4d489f71b7a2652810c2c1204142f604683c69463421c5184191811606445f285c2a1730eac53c8fad161a2be400c90b90b8542ee5ae89d894631f5451850b982c606440a250b78d5e1a7c3ba509193da424450150b5961a248c2e050a5947242942dc50b38022144456a503b937227ec501903b13fd42c679189b305d20e3c6f58ea8a15f27f44d489f717ae2652798c9b31e62260a856c773186d257e26f895ea1573ebc2dd50a9800626ea853c003135942965f28407010d428e4fe89f70ea61fca71dce3b136d428605e8108a13f27f43a989f6a13b26d44d88b3b136d21fe350887ea137004400e509991aa2d6400e5097961a16e2491c0150022248c218509585d236220afc7f90f5d02ee05d815ea12702f466f815f024128c64f789fd14622802848c9f51c8227fa847c42f08660064491508d89121394219508b8ae61172843ca8f210e27ba844c263038d421e4fe86f1140142164dc8ec112d9420e16082b90dd142064c98001137141fe40187ae958b26c44d98e41136d057e0af814482cb0ba4562411d823a047c0b280d2a0fb18e433b507b8a7627523a2ca0113fa26544d489f70e8a41e631c8b76a0ef14ec4e950758a7626b2839cbe720dd41c64f489cf13ce3d9c4e0506f8ca621040eb898ea0db27ec79189f49afb35f44fd506b93d21d4c4f350698d5e1a942174b8b931a2e2c4f34bd593de27dc5ea8994a0cf27cc21f89c6a0cb27a460989e697cf2f9c4f4863913cd3eb632e8b0d1f59418e3198652a0c3273c4ea8b3b13a5417e1738a32a0bb1974218505b874601aa71fc4e50855341671f87bb07663412739ce731185416603584b51929042e0c780bd0215415e4fb85c913b94156033806907513e8e4018fa2a0a7060c089475583e61d5433b4e37900638da828c4e509d618ba827c2d7209b0efc1f6504b85c61a74124504996ba155429e89cc95cb14dc5725047808616540905045840e40b2821c6850d1e1a5c10b50418d2e1a1a65cc125197140fe07e903d86a60cd281dc38f186540e60238240a06f082419a503585ae0902819c0f9066940c622c8036a05f3b7c345502d8d2e1a2a80ec45b07820efc80e502b86a229fa814c3b90701409e10683510d3a408a812ca710fcd408e79d8bfea0430acc3d7501f8206161280ec013202d406e3b6876b1ead40664298822a02f116422d8011006d240e00a80110026240a80ac2151a7e1612809c3f1094d404640b8040a01f019c0b2900d8a72189a805c34d201300ec088422d869a00ec116500785160b92802cc21023d3ede2fd8fb6a0070d740d5811aa0030ac41724e1d86be0f9c1f482dd02d201aa3acc7591c39352675b8d489fff0d4c5574ffd8d3a3b2a7fdc5bd0b7204ec25a806a9ff30e846244cc38d0e330c3454d95871e0ba46ca8b9a9fef1d3c1b44ff58b9e289a7f9c26500253fc634786870d2a11727f7c213040a1afa3d2c7a50c513fb61ce839b00d53fae34a8ae29fd30e8c1d0806a9fcf0ee41974fe5887e17a44df4f358fda2a54466405980b23cd2514c05914513c9e02c8f268017016400542a980b20aa26d0c0591b411cce02c87329cc301647304d3f80b234fa64bc059192d328e02c8ca2992b016464a401380b2004a008c0590021005602c80148e5701643954bf380b22fca396c0590e59312e02c8c4a95fb016457e4b0180b22c0254ec059153929c602c8a70945f0164517404580b20112023c059008d291602c8a4480d701640354a2b80b228aa50bc059142d28b602c8a2c9fc73f844f787bd13d93f863e087bf14053f7e29f854114793f7602c837f0702098409d806a9fb70764528828106153f6634d876708a21a227ebc05917b6004400a8013006e1a225dac63317693f5614881e69fa70d5c6644d8580b200546c24fd19f7e1edc1934fcf8c5218b427385389f9b016434f849509221664022478b80b2285c374400f8f16003a6c3c059002a361a79dc05906661a2c79d86869f97058c7d74c4f8332313a7e4c2bf042d3f1e00c8017086201a40f34fc58dd61b9c15d826a9f8701640098011002a22f27e0c2b904d53efe0fa8678803f0d7c3ff801e8987023413384c29f7b143c20484be9f77176c2de4fb9803612e41364fb780b212d403585db026a16f27dac6a10d0d297e3518a5e9f67040c19b4fb183ba32727d7c18f1eb11e8631487a10c4d3cb622d852f1e59))))) (q (q (q (ReplayFast.packedGroup 6 0x6443de85b90cc210b40c8918f080e006432e908d211e122c2e08c8502ba1f1c317508f8112423a8c7c5f90bf60052837c69f184134364ea89a51cca25ea330c42d080e371c2fc801515aa06442e0813b20de179c33086a12219198633090870bce10346868c7f98fe34244c7518b86fe0abc1f35189938a263c47289789a1b34344f446618cc2109c899cfed226601aa8a6c2db07d541be0c887bd03221a64352842d080e2b54358840d0bce41ba847d08f0b8106462168407032216e211cc35104722c125c5c2e306a20f923d2c7a50c4d0646216840703222b5432e840d1b8e17048478b8b22fa1a8c8a64b8b8bce1a6c5c550698a76275a211c9b920da01244c94191885a101c834865d15aa101400d8191231601a421191890d6e0e7c8c7519195be1a3a8c7c37f04da463615b82bb0d1d462e21684070b8204ec8348dc7032201ac1d0837f04b217e400a5189a0d20e7c83487f90fcd2e2e3598b8aa30f038c59e518585620a5a8c1c39b22670964899518193ce45c64e08b6f139d45464e289f116de274a85ac1d7132542ce141837ea0d319743e14d078a1614643d74ad59b8e3c448918014885b10b48a885b8885b341c21691710bce2b548864fad9346274c73289789d03304c4c7442d885a12248a8837a95ab41a4683442d9a0e12240c887bd085a31247fd442d885a06442448c111a0e197485a8ad522e2455a216cd070d4a1abc21685e723023eb2683d0b3032212246838e8106f6137c1bd85b7070e09841ce806aa303019c0348adf20b142ce7408d07091206442f38b8909be3f7282ec37b0b6e45942f3838704c2099c035816b230241748595181919645fe5c3801ca1cf456c85ac5b707010dee2e0837b0dd541760cb80be9d03341c82e8489032216e42de8ffb09be12ec1308e8121ce0dfc130814114720a448624e818cba341c2448ffb04c216f40a085b9097641740c8840d06fe28e41488e81194632740094e819d02230a683d17f0cba42d4683905d0cba179c2068b8aa2f745ec4c64b8b97ce1fac83286531716075c8bdc753131d341e2448d07032245ea837cbe720ca41bc8b78652a2ff12240c8905d1a0e45ec8bec5e7221945ee85285b90b7a137c09d806aa14b09741cd837e9a0f417424490a50bce341c56a88cb1826235284cc033006a0ce419f833511fd4176244819121323194471865d11c24174134801322f305041c348e18d361a74470505d8cba122482e85e722f141762dc84df20b945e68bc8b0d15a945e600e8e170fd5426632e90990d3610ba8bbc9fb13d2263c4d181d71721426632e8489086210bc58680690d462b546e385b903d2179c84c85f922eb42241088012a2e709740e351718d261a7c217516f83ae26528b6c085010e020c856516b8e8e28028b4c80318dd207e6198ba50de6056c3bf86d70db209e431f881ea2cf0974035516584d20e1a8b1c013041e42228b0c8fb144d457e61989f2a1134224009515d9e5e021c8adc6e722461dd28a8c65d1619122624487bd22a1456689a8108a2af021404380831ce5455672089b0a2a70854197515189121974217869f0d6a1abc2188067161a2be40c891531ebf45440018f5ea2a70d541988faf0b8145464dd89f7140233c44d44b97a2463c445cb50aba15615fa244c65d0911453e07c8f56a29b44ec89c8747169a1faa8a5c5f70b7145260718bcaa28f26d44c79105134522e63d383ec910f1d4c31c8a6f16661fac01782a70a02061441288b9110e17d41db8ac7009226128a2cbdb1eae0cd28a1cc3313494506379877ea27f06a47d785bca27b26d459989b2a277000c4db5139800626d289bc0bd006544d60cb818f0b753c4625d8f10a2670b4c14b510585de0d0c88251319fe64312897c6bf0cfe44a46a988e91fde44b67f981c691d300cc01a88e89e1f12ec787512b841e017a81cc28d0751354e1a880110412354c16b80f5207144a633f85fb222616f233fc4bb0cfd43163748edf218a1dd2893c37102fa04b2892c9d116c625da880c78504f61df212ac37506e60a8c12a509d887e19ea629c23f022d05860b08c52847308e41f2509793322c844d04e6382d6398a64dc55902b21552645c2ef134d2f9661b8c9b123d122657c84890116371c5f284b520b9248e0748e588913248c24440b9817200ca491caf9161a44042dc448995f212240c890970bce17e42fb8be50b82248c35c90fb19131fbc64483ad136a2d644db49238bce1034218892300ce3ebc87e8c8b2139448e37382bb0dd5448619f834b12d5447e4d88a15133d44763f5911d0e9226945d389b6a23b26cc5d389a09ce700447a08c63002639ca880caf908622c3403380692201446e4d29119867e0c3288bc9d9222b2a1c4bf511381121dd45c65111827e020a887c7031d5143ee88590faa21b43043f5510b84120cbc19b8357214144262fb857aa1e7267c72089a4a16b1acc217448995f243cc2444dfd834a3af2244c4891bfa1d943b190b49bfb37f42445107871e0dd2882c3ad1465440e7f986e8a203170464280171f8943ce5868dc6971b04d409f8b8d00d537f658686e6817716e405d85c091c337f447086bc971b097c04140bb832602ea244d0f3085e122457c85fb0bf22f9421885c100ce179c877880305b62e3287fc76905b641fa87ec215066d43ee0088da117b6) (q (ReplayFast.packedGroup 6 0x1f041f1825f03be254c787915b097a16c425a905d21cd077e0a2825f07c628f457586e522ba361425a84bb04d2077c3748ffb00d61dd48418e8c8dcb050c4758a390b86437c84184b5097601ac37280109b0b05145758087010a1dd48724aeb897a102c373851722b528f65c98aeb14792e4e7978269038e12ec37482bf0ee92bae0a188eb0b86420c25d83bd002128f651e84bb1e72021a51ed15b097a020c87090c487c7097c860917d165e0f8a465c5bd0b7204ec258806a87c7197c51e83e30d5a097c860876f028a41b409d814100d6232c575837f038e0e240f58203002612b42dc85c509ce146c21a87d90cf627da575c13b00d605041318d850025232e09d806b028223ac79f837f0712232c4fb89fd140223f4258840b086a2e4a465c8cb15d60212465caeb11a6021c00e88cb11aa236c63a890295d712c45754f3f827601ac13690d3010936864fe8b93140128f61f186ad04be0514852839b14792bae73c85b8947b393c0a0814306fe093412c828315d628f46238da1006612dc20581911e1a428251ec1410286430451e87ea95d727dc4fe8a0113963d0447e8c75096e2bac4ec4a3da1821fb40c28a3d1c523cfc49289f111aa268c1f880151436305c27984b7105a16e440685c51a4d3cfe3798ba50db2171479f4a3d92ba271c4f989f9003a269431c8b3314de0fc477d843d1479422619c832e91d7050c51c8e4f20790f8e12f917d04be23ac1f19079828241b6727919491d7430459743e38cbe0f8a3a2d03d09190f8e12f86bf028a0f8c4fa89ff13f61d144758a11232a04ec0358d85211207ac3314d85895a42ea508c39b183a45ca475ca11232a050c09d914d11d5284603480651c9e44cc0a182d511811d161d5906c87c71afc8608145165e36148ca813b00d628440d69193002642248b187eb053207ac60e874519520e243ec87ed0b8a061429883e30b0e41e42f8919722be27c28cbc67b166619dc0178959131e268c3db8e5f10590f8e31283e30c4d464e29384ad207a13c2508d0c1165e46548c98a10a32b002c1c05193828604ec042914d80d6434e25890bba07a16e2508ca1104da2b026c2c6bf028a01a403291331b091236315848d0c5136168608b2f1c9e050c8528a1184320b5463180151eae361c46a83370c722ddc76c42d59422021a12fc25f05aa36141308a810e8629e43739059075616dc1ce83809b0b2b8437446e5832a1b92460c0111b091b960b680be84bf0b547008f150d4e1aa437288c102e605042de85c30b8a12d425e90d312ca27dc4ca89cb13b242ec21f8b570a763394693840f01823b1406b8ccf017e19ec47e8fb70e86097a869c5c50fb20e241de8fdc9183318c5ed8013002a3d5c00889031182234c21f90d30e86439637490e184c2436681e8ffaa1a71fb433d83ab03ea433619b88fea11b420c614503d8bae434a372c6a70dc93eee2c58fa29c03420c53d46e59e2a1b941d590830fda236c3a181950dce02442c246e594f6236c0a086e51f76393c82c4a7b8eca3d3a46dc0151eae236a443c3b92079186e1dd914c85ab186c16a85e70d4e11e43f587ef22a227dc4e189d105561d5c29d8b650fea060444385d319ae23861ca8e00910f2d5c3ec80cf072a335a23cc4790fd5186e2fb82d4859f20ac43482ce8c171d7433a41bf839a0bac0f781be891312dc00a44798ea6454216ac4790d4e1aa424491690a6a16f409d82d500d5122623c86a70d52186c8a58091093a16f42af83670b3a161406b8cdf0912264c4e4897d068e00ec71c448b910e3c8a244c3150912122c7918753110e18e43f5806d12ca182c36a48a1867619761738b7e8c37162c0d587a48c1718e45998a6f0dba1c042808e4d0bea22844334489938a263c2448978891726344e189770913033480544798bae176c03586a908f20b5640182d507560eec1de83b920da32a43f687431a2243942978f2318c50b5617088031fda43841f58f0d034a393c1bf90a104ba0a1416a833688f3175c2ed806b0d4e1aa423c857b0122064432f866088f3175c2ed806b05c2200c7f6861b0c3a162c1dc90d8880f035c67241918b86050c12e8259006e11541634145832213ac3c8860b02890b1e00a81410b8505160c885d90f220b1c0c884eb0b8a197423c848b0912006420385c302c63ebc0a28a7b211a238420684330d464332876c9a7142a26e2846c4eb08f2101c2e181631f5e00640a28a7b0b8a1034219869b20c1122e32e819109d611e43c882c70b8a1034586843309161a6c2bd90bb0bb601ac8748bc5a10e1f52518c57b0b162f123c8c1910bb20644275865d08620b1c2ed8b0d0b860064219848b211a11e42e2840d146205142bd808b030e18b4876879122b543b6401906094630644275865d0bb601ac58685c5081a43a45f38a3123260644275865d161a176c03590e90866171420686b3217641cc8765193832213ac32e82c70866122c23c857a85ab0b5410c461b8bb6187430d8de300d541e64c389d113a641e44cd51858c3e0faa870c80305c23fb4847c3eb07ce06ac1b24c85806e00cc2c1466185c23fb414b460b8d261a7c219442d9fda0e0a16ac2b723090b1e33085e70322171420685f7058e2d744e98b5913a90b1e0c884eb0bb601ac216918f05aa182c30482c68cc310b45708a08885b43840c8c42d080e) (ReplayFast.packedGroup 6 0x96412e82d518c52c5e29b85870c49207e02f8be7178e167440f8939120a1d4c59981eb162e311e62387ea962f0ce458b8ca8988f29bc2808b330ee22d1c7918185054e390c03d8a0b1a36033c44488ed076e352c5b3481f8ea60d243f5836d14de207c7914bc78ea6254448e898b0fd629bc3aa8bd7178d207e3b882a70a0235440248e8f03ae207a5e3cf230a0206140248acc972f0ee41bf4b8583ae2ed240fcd670ca61bec42f886107e639342528a408d7f017c3e1465f8aa60c4a2bec0d70225122e4f98b3313f1077e4d987531369017e3e0805e81ff174c2e88b30815717dc2c3857c80bf017c35f86ad13ea122c0558a0303be26e44ff8749103e2e5c1a887ed0fd60eac2f38ea90dde2bac32f832f188e3fbc5c288e9097603fc6a94b9780be02ac0ef903a903f017c4fa80ab13fe1d240ef90ec8d7f017c05581df2101080607a803280fb18ec33a405f83be02ac100807d0d5a42a400184650d5a1afc89d848b128226cc3a487eb0bce38143f683ab0cb2197c6d1881f214e017c197833701ae300c5c284b509762e5c2e285d322523d5c14c85d11c852e5e58e835312d92e168ad8b970b86022c2ed8f5880bf017c6e8820f21b9207e76684838b0a120c2bf46bfa2762fac6548003121a25044d98983132e1d245bb81f5143634e43f5863b064e19ec2b38501170901f610080ab03be122c35f881f00fa196432f8aeb062a1afc10f8bc70756311c7668e5f1e1e1d0c3738b9b096a17148974f0f843e0c5472f8bc707561fac2f38b9b0b8a16e478885bd096a444c87d4ecd82060414019913109763c3c7ad4e5f926225944fb89cb140227643a48d451cbd2f1e1748bc680fb122c4d589b3136e1d2432c865f15d61fb43f583ab0bce311c06b807d135a040c08288bd1eb612ec8984da396b62bac2e28bde903f02ac35f821f0402077c40f8beb178e43e41d683af121224f44d289a11332381c3a4838f1d522e6c76085d30fd6136c65f88231c862a8c40d8da2978f1fb4549838f1d521bbc561481f83be2fac05586bf043e24344a089bb135626cc4db89970e920cfc3f58e05182e1fb450d8d39103e174c2e88827144a21bc6bd882f859a1e1240fce050e92349c3ec87d5072e1c2420988231c862a8c406867507f211ba11cc43f105e01f2100c1df015608043568bc7103e1ab486087eb0bce1fb41d58c471d9a431c5cd85c50b7a3ebc05e818f04713b361d883af0bce16742af8ecd126225944fb89fd139620d4798c43d14dd3b361d58c47020a040c5cd85c50b7a3ebc11cce8902ba08e240fd0c10b3a24344a089bb135626cc4db89b518ea1bcc3f5877d0fda148428f8185103e0a8c41a4bc78b3a2f1c86090f5071e28548a189a2998f0cfc4cc4bc7a18224344a089bb135626cc4db89b5132e31d4379877d0fd61fb428f83b5076620d2100d0a91e620c54001913922761bcc86089411366260c31c877d0fd61fb40c28c33174a1d542698e828157077c05587170d5208045e38a028a4b20544568524978f26e4174838f13260124561c3710fda09345e3420183be02ac38b8f150d4e1aa43bc82008cb713dc23942018b3a080432d8ac3198e255449089f7131a0e3c5cd804906921fb43f78a951d99331e18a859d198e241449c8995130a261c1c78b9b05d2351472f87430dd2093463e83750fd2366c0a78bf9152205ea72fc43f0fda2b1c33d83af076218f479e4cc79e7e1d0c3ad875d0dd2093402487ef05d20d246638c7d06e20ddc4988965139627641c6817f087e35245134dd1838a017a63ec38f05d20dc2561c59d15861d0c374824d1ba227dc1c78c7c9ba32b0c654875b1cbe241449c899513020e3c1d68dd1174d397e6548beb00920dc41c790be8cb724344a089ab1366260c4d6843f1a8a397c18a90530e861d7437384bd20ea33942b88815104a22b441e865b062a03b44b680a317da440c45e50539a8a10fc03e87ed0fd619ec0c181f31599397e6a2843f069225044868beb132e28cc69c8fbf076620b43c8c63d1cbd08062ce855f0f2224c44b289f7137626544e58201069242fc78b897f00761fb43f78a950eba20d479ccf0120a51e463c88f3913660e3c1748f17203f3b044bb4f398f223ce42fb8f1721423cfc3a186e7097a024480f8585020a440c01950a192d241761c790ca9e7f01243f64f399e721d0c37486e7097a02442fb901f0b0a22f40828ff29e73260c1a489ab0fd61fb40c28941121a157c2ce8f1712da00ec6f88835154610f42394df183e637c23c8cf390f2226ca79cc5f715861d0c37380910af616142c58cdf198a16f2561cf3f0fd91e465f58ca91306265c0fa832701ae1e443a186e7012217dc2c2479181ae1fac561867a8cb700ec292c47108e61344292448b8cb61e42055c1df0d521a9c2ce80ab12ca27dc4fe90f5062a122a055c4231e620c542ce80ab17363ce482e89390916263a82ec38f00920d2479187ed0fde2a546d98959124a0a92055c941135626cc4c189b5227a1d4c8588a6f0fd62b2421a85010872179c0c289ad199e0bb42c28a5b01ae03f4055900b12d93cc6798905d1e73263479c89f0a0bb451c3a990b11e7f285402489809e73012485841df8cb2077a746cfed205136163718384947b43043f646e5866e0cbc1a9915887c70e6c144837e84bf272c21f89d883bf))) (q (ReplayFast.packedGroup 6 0xff62fb90648543430444c4081800e149c860805f17ce123435f86b708ca1ae42e2808113e630344f84081a18222647148907156e2ac41fe89790de22cec5258c131e46349c040841705423a9244cc95d125225ec4fc834b188d0ff61a580cd163623b46a5856511320ff2293c14500be001c35b91130a4e1afc889913194e23d1272fc5610fd5149e25a85271cbd3cf61738f3ca25f05143fd90ed0b0e1f9c7f4877aa227176435f50fb869625b25dbc261176d123635f805f000e1adc24686b8a1eb27ec4fa87491826179c2dc849d1c4543c615b81c504393ea65c389fe981b30345a6ce2316b212745a64c0d8bba28bc53882dd175e072460682969c4b0cfc4d245278a4e456a246c35d008617643fd81ab0b2a2ba42468e250bf217ec7a1904f1ead0a9615287ee98af04ec62b8fa8854b2a5415250ed8a62397a417c86f105d439e3dd83010ca5439628e8784a1a70efc8855035840640d2858c057116722cc2ea4f3d8fda1eec15381b91e792d265a487baa14309a40e350658b0e15ea7bec5d70a621892759c9d51c82276219ac35107720cd268bc1991a2d3a267d4813b1acf0ae41c04d2587363fb481e8c4c99e70b6c3b28f7c86f71c6478a90e50fce17046e3837b22460e9c8774b378e620e943f344799fda0eec1f540af99e61eea003d0a108f227ec4fa80070bce304a003c0070d7e428423c85d913f627d405789b90ea63c8c50a83ab21a6269c03383510b7a3ebc198447980be428435f800708f2179c83286b31a4a179c5f38b370fde1fac0ef82ab07620ba46b38955124227c43ab841d1d66282a6b3c2e90fde304c4838abf12b2439c6cd4d258d662f9c2ec85e7166e349458787eb0dde1d0c3fb85f90bf61f9c6318fe905b214d43d74d258bce304c2fb9150966f42c44e14479a142001c359805f08f227a44e0906b13ce24744a88be70b3a2ccc5378ac718263c8c1538501030a20d223cc05f000e1acc35f90a10bb202bc23c89f113862f9c20e8b0f0dde26cc3fb87e707120ba45308deb12ee0eac1ae81ab151111e6850805f000e1acc5f3821f21da11e42ce8753120e2cdc6094479a1da4284057805f000e1acc35f85d9136a2f9c20e8b0f0dde34945d384790fde268c1d587f905c60d441f6892f0b7a1f9c0c38e889a4b1bbc4da892512b21fdc1748d251d661fa41d78d670ce943b685080af000e1acc4e2875313562ccc7918a1503d60eac5828998815f1afc2ec80ae966f2cdc6d8c41d1b6102be3fb80af153a207a766c8191d99439e20e8eb2a1cb12d438c9024a1a70eac1d690d3134d3ace3dd8eb30ca5428685086bea1c30d4486ec943125e23a2850c7190bb21fdc8509024a1a729c41a88adca18f151c3dd50b1982627126a9c2e9061912a604c8093129210fc2394403883a18c45298d531c8e24dc0e88b311046227c67484a90f760bb440684390805428629a90a0908310744204fef8aba15540678b48966f2ccc5378f23054e14046b38439030a20b442f886110b22cdc0db81fd075a393437e82710ca13e3e1c789b49eb33c54009876522053b3601e8474990b0d740d583ee9647321407b857e8f2b23ac7c78010884704ec2e140af827616f2003c00700be02bc37789ed13262e3c4fa40af800e02bc21186bf0ff20e7c3ca40af80be1af405786be8f2b17643f347899e5e304425a8fec85ab3fb47ee400785aa017c35e8fef000e26344f387890e3217643fb8ecd0fce17ec2fc83891b96318c70089b28f1327dc40187951eb21bbc3cf87890fde1f5c7be8b229eb3200c29b87950bf617e43f58c630e8643c232fce9303ae197c329400780be0b5435e8f59000d361e0088d86a0b73f747fc905a9eb31c64057c5d90fee14dc3f390a114e1001e7f7805f05aa1af40038537214224744a887eb157e1fbc3a1875d216217dc4e7853b015e19bc2b440079fde017c16a86bd000e18c429b90a1127224143f587430eb61d7485887ef0bee02bc4c34eef9fda30a2003c34900be1af47f784651eb217dc77790c50c62241c55f87ef015e001c4ec4eef8126025c4a4822f0a763bbc3f54e9b9ff228ba699cd330fda0a7415382288f2b14dc850880321621d0c3ca87630eca1fb463183ab034a0fac74d862aa1431c6c0a290a0a18b07cc3ae836ca17f136c32750b18a6e200c3a2871d1a211d1603581a90e8942961bf826100d5428638d84b51e0f175c2784c2b8e1a30ac7aa4907805e00b433c40078c62354c48381d7126e194c5128b311046105c44c800719d23c1c4065053869235427f7c5e71eb3017c16a8ecd0f853c3e5178ffa9d9b1c642ec87f70fce16e425a8a709cbf12d42784dd18ba22d7426c87d4926f0e5c49b40af96ca362429d8181015e15a418e807b1cb2222417a83b69b47174c75a87d8800f001c0f784450cf1354e20f870d0c9d2f1e27e8ec687fb14042b083fd08892ca6401871383562b9216ac05f17ce1de435f87d105aa256449289e9131e3a3c0eb86ef0ca6136420b87f90e2609bc67b8a2f136a207e1cf87e68e270d2438988c5118e209c0678b7916520c3a16ac05f0d7e2f9c35e881f131a279c74786ef028a1fe45e38d530fde0eac02489b3073e1f9c16a83809aa71d0c3fc85e70bb214dc83f87e707be18aa5e3c7eb0fda179c1d5804913660e7c83687e705ab0dfc0a08143145e) (q (ReplayFast.packedGroup 6 0x1f944f789f7068227644008ac5139637ec8aa4ac5900227bc31885930f9e0d545a047e586821f94562858910023d7a562c7e50682200456289e713d626c47c690d3232a33145b8917ca1a7434c4f54f8d9002164c3e7835f00052b163f28ac5068244bc3f28f8d13a243d48cb8976a25f20042cb83610f9d43d640083410b263d7e3e783551ebd3e363f290f49ebf0d7c7af4ec39c8241ea3f2c7fd1f1a0ce41aa8f6506be0d8489e8beb0fca26c476189748fcb2fac8d187e5130625b447289aa8fcb44bc3f28986a34726344bb88e5138546865f587ba9f1b0d047c689b10ffa1f3c2c989ab083a16244d68597150e25b2472c34711c93e361a087fd0f9e16242cb8593008e188c7c689e712ee27448cbced113853e361c782e91f1a25d46f0898a9f1b0e3c17486311f1a4254889d113130d188e1718249049607047ea81e707de0a4c3114f8d92de25c46fdc631083a3d8c6fd864f0e863e328b9cb1d12d9139e27784e70f651f961c787e48683001c3de834122e626cc00391a1232e279a8d0d17313ee26cc1a0910f13e539ee0638e7aa33f32fc3f6519d86760d1c4b5519b9eae004408e5173800e1efc8b951999002165c0d583611f9e022c7a151978d56000a8b9c00722e61ad41a0913d232a3db48cb9155198b33146b251979f0619fc29c50f59c8243d44ea5195a2aa43048c989e913d6270463a89cea3273acc7209067156945f672080011315434e720915d223d2dc67b685bd0cfe14e45b8808921a545ce1a090a9000635928b1c2bd0439457e3a48a00a2bb1d244f5515990020f9a8aaca0113de272c4ec91518e923d8a623cc4712fd45362778740a28f27bc8b78a50a137004c84d514389ba14e27b6c4b50bae16e244cc011113135968aa89b686830d0400386af227a001c35289e70d5e270c20e89d1150e21044bb43418682001c35289ef0c621abc4dd913d212a27621a0c0070d5e44f435286b1068226c44c582e9071e37844ba88419eda22e21a0c3411081100e3188caa8683001c357913d0d8616741a08941135a24344d58d4508050d0600386af227a1ac46b28beb117244bc4c3899b068225c2897c6311b1122e63fe86af0d6230841b081ab0b2e047c3168f43032a22e26b2c6b11eda43d44c38d6512e1444e1a387e4a1eb18c484a4f6d86aa1abc3588c210356165c08f81210f4a03d42ed80d29b7b070401a4b138a76261a1a0c3ad068236f257ac019020d210600386b10d4a1abc89e8af5162626f44ec89d31082273a589cbe721ea2c4c5f38f6d212a26aa7b6c355087e14ec65dccbb0ad92c4e5f3912f158e44ca57ac0070d5e1a94358913d16262bd47b64b1397ce444c4de89d913a62c4c4e7513d8b122a7c2bd80911f95444e1d58be7228644f48895143877e0f047a080130022005446988c31626235289ecbe7225e1fb2899c985138a2f5c4cc512fa2521d4c21f898f1f7e268a7b6c0070d4a14bc897913d13b2273c4e889d322662ad421a8f6d0a3544f62c48a9f0af6143c7e551338ea6274a897c0070d4a2f9c35790f5000e1abc89789fd1396427c564512f87561fb400386a50d621abc835912920e7107483951298ea62712889cbe721eb27c487a89f6a2170a2c14883eaa1eb279c58989c2a1df14d42eb8c6e9f9716e47e585c2a1db038c1a08326a17f078414b405f819e017a82dc0e90649409628984c0a023135c85f4f458a2e144c20580869e7b398436f85db026a16ea643c639190d3c4625d890e9d4b12ec48d4e6d8316065408f4e218022004c73688c298af0b741f24b41937627645a089a8988f2c744ec4b718b7a18ac5a6c18702ba43ba575c4e10b852b561c78fc29487312c78a48b38692245a254c9550952251244cc013002a230a18fc679063e1eea438c9b3135a26ac83a8b20903b06a4315474586ba0fb235fc4bd15a91ade07b80328a4f287c80840818e0a2cc4476830f19d219342ac405f818e2862028c7051fdd001e35f805f000e1adc35c8051010113d61c58ec08103279c4f58749123a254410f859d01022f9c4f487eb14de198c7918501030a0a9c41a85611e7a296a040c9e713d61d243fd80810dde285c24680590efe06a488f82c5148502063fd85d9028a43b4812405180a21afc2ec8007010243d44ff42a18c620a82246ca170bbe2d32150ca511432193a040c05113ea001c4ff86bf00be1adc04087270e4a1d243fd8a810e89020635f85d900a227d400389ff0e92017c35c86b7028a43b48978aeb1e2244a4460908320b626e43f585e7142a16f488589a680a3001c02f859d01021bbc028892113e60a845f390c113e2193c3be877f1c462d643f684d11546383476388611af50a86028848d0d7e020450b814912ee24844aa86ef0fa216741a580cd05421ed43db8b708543194444c864e80a3017c00386b90d6e119424680810dde22cc02882a080a7207444a4051a182087c293805100a61dfc3be8ab715620a6c27a8523115a21c416642a18c620a825a6ca2d18ad22ce003805f0d6e1afc04086ef142e052423288b30a4f1d245288f551c521df455b81d909a2149a459c7d10b3a25744948a511eaa22660ec841f1432015c4598d268a4f13d47104081891a1afc02f80070a4e2f9c8608081113227cc5a689f0981b0e243f34899a1820a847a28389073e2d344bc90cb1369) (ReplayFast.packedGroup 6 0x118448983bd0f1121063df87bd0c4621041d583bd147a244e230891290831ef43df862322aa0d7c11f906d028204ec8e088411fda01ac16e915890833a248c9423f90020ee41aa8aaf065e210411f85f90bf6451211fc35507722004869823f035616547be8fed07d1210615b82b1070e0fb40d585be847f0d541dc88010f7e41b48698c25225e06ac2cb8841047e048286fd1291385434e869906c96831ff43588b409d1301a42eb8ffa956b27dc55a89ee9ca7451c37790df210d28464008593180e44bc72948d98a6218547f682d31d1201aa224c8d900d628448c19157089239ca8e8cb931cca28a44bf51478faa451a8e7c6390dad47365008e1113f9451e8a389f6889314ac2248489217144ce2fd91baa013234448188d31db2361c07180cd067a4022839cbe7226641cc8e5c9cf0a762d9c4cf5189a31227a28e4cc2f0e5544ce89989c2917322e42fd8ec28c471ff435886231682011a8e3c8d11b0e226447288d2a38b29dc3d548cba07a232a8e1c7171c010b4e1698478a383200489783610356165c7a1823f8d7608fc1f64ec386c206ac76151bf84c23984375519396e246f2846c8010356165c3144b7197ce421c5b889e7161e270a5b8cb93145243048c98b7113813d161b081ab0b2e046a759c53b133511862eb8fed08c20ef41dd8e73075629dc7524461a07a2edc608846097273acc4e8478994722d6c8ab91550f1230443778c0a92af0b9c4ab4a2992ee25ec7208974922728e42dc867f1ff611840098a29211a0a445c94461a2ae12f45ad85d70866246c4898f4508c146f67af89a0a2ab45544fb51bba12a0504475916501054256044808b212946e60eb80aea36f033418851b5924a256451351b3923a254451351b189de1cf28d7c037006616128d6c9a905ce26a44bf91ab867a2dfa8b8c0fd06b645c216cc2d9041209228b8d1711991359e6b38384a35325fc4f7899511ca272a5eac9ef139610745ea51a7820a3d5a8d2ca531395465e2bd857f0122465a7b0c5c31ec216f22bec57d0b093d461e18f50a347267c4d186f11349465e66f85c2a32b0a440f4518b8af602442dc517d852a28fa8b8caa70665444e0198035066528fe3a0914d147d2c7e3778b1ea20f393c136407d888201f2879c817166200fc0e9823080a701040298420a1df03a459e5095897a0b1a81bc53b1c91108e25d842314853ea61738d889d673acc4e74f5fa1e626a2491c0eb12453b0e2cb8f4286830d042f3861313ea26e42fd85f91182001c7af86310c7227b44fd8fa91ca3200c16d87170eca1eaa65dc357206d184e1a08613197626cc318913c997717e42fd85e70f7a39444fb838f1d8627cc3eb870319753b0e63189d11002179c8c082db12ee39944d083550f7e0efc5f3861707d939463188e510f7e45c2728c8010b261a940018c0786be301a309c613220d32ee3df89e68c270d042fc85fb0c261ef47e19075135a39444d5843f1b122fac1aa83bf197539464dd86a521dd184e3de86128d57164c728461385d20d043098d8913b11a968c086af2315184e2fd85f90bce1a943098ec300061aac84a89ce8c272004897800306be1f3c3098593008e425448182d707da2a9c1244ec385d23b0c3dd46a5a302444c8ca8b6f22fa1a9435789c0a2fb462c8be51958f7e273a8c5c5930a6e007c729c0451ca54606400912f03560d842cb88f30d6230847a18121023e03d47ab80d305b60efc7315113871e0ba48c086b1212a444c4b851818c8a0e3c1749095120625c48c080470c46444a8c0c59315b6007c3778b8f130d188e1af8623003d2b6e3fe86af0a6e2b6a8bec7bf230144f63df89b0a20f274484a89b2a1df1efc6b248f386c2166447950d38b7e0cc2561c54f0619234e00880150026234a50ec7bd137510ae38b908286831f941a089f521a610ac4ff89b90c6227b431c87c1140627ec4eb8a1d0dde3aa250ec38f12c20ba44968eb115861f5c49b8e050e1232fa215c63113da18e44fd8717100626e43e08a03071e18f431d82e913ae14ec4968961220e25f438989c921de1fd46a28a1d16b610ac33581c90622031c4048d9b158528762e2903d0aae349c1378a1ca24b0b740f08f32a20f03345438b2b062143d62ca81a30c51434e3f28f5f13712af62998abca127033c2ab4a518e0e07645284f258a7a3c92795ce071e553aae75581e69ddb0bb477640818e0e0202311c8030c451e560a18794911b00bc4464eab91b23aaa45cc8b9225d34964018d24859f025c1674a3188b228c2845c3bb2315403e0c790929ce700547394fd182da403a7c9c8031f253d963ff8f649c4307d47e84a2984d228a20fbc63d03ed33ce00a8e208c2f185c6794f3d8bf63cf2330c0690cc11d5631c87549f23200c7c84eed8a823bb23bdc7fb0ef50dee3fc837a837f18f40df504f85d2441a69fc351209d29762c58a5c96f30d245bc4bc7842a34fa59bc7f9166d132e2658bc69f7314548454f8d811a3ee2763c4cb1d8d31860c38c609e4f0a547934f5fa12a275a799c35d1e6507de3a681f70ced1d2e3a58a0a9e2b1c5c78a47e58f7a1f9272ecbe70f7537ee89289a0998b138c39d47e58f7e1f925b8c53b1cb92d062cb8ac586c61f3a0e1d12303861baa3f2c3410fca27bc5628589100244bc3e7897f06aa0d7c0668a55935226548b78a54958b)))) (q (q (ReplayFast.packedGroup 6 0x143c2048f6098e70d746394d0d94020e3c4db4b07960e26ca646c409191931ee4fe863313dd316602284948afb10d4235857c98630b7462c4bd585be092c14987ac960f0e3c4fb429787d240e41f6423585ba0f9411a8296941f283c00a4aeb93f627b437c8a029583082c8204a7b9f9613047b080671f5d28fe105868891d7102434248b98b7e0cda43fc76d1dc11f1e22e84608dcb08341ac90228d4b1124204846088f71db4376425d84ba17ec23d45b7811228aa242cb07002511ee0c8847b0d321ffc12e8bb7090a004c43f44858ed20b6c57b8c310c2a11e223dc7bf04ba11ec0cc8141090a1ef42f382d51c9e12d451f8b88886713ac219448584ba11ec0cc81410c0602240c88a2b0112022c3b9801b090a39d435245b3850609b223dc47b04ba06443de85f70bf216cc35086930d3e2bac6108bdb1eae471c4438ec28b6717e47e68461117217e4475887e88f71ef40c8847b0d261a8412e85b30f8e1f2c2fc90ad22ea465484545b3832211ec350869303ca1cdc34f825d0bee17e485683bb230616cc8b6845d231a2b022d9d03d032209742fc90ad08f61a4c39b8145003216cc3408409032209742fc90ad077617dc23d86930d3e1a8461085e70dca3b0c5b88b591f5916ce1dd918d081616dc258842c88f7064412e8bb71f9a42b41be8ac10f2a118453d801b22ea08441c3837f0f7e16cc2db8fed0e6e46541af824908f617dc11f4a7b832209745db8fcd215a0df45608461006e40c4202844d08120dfc0c8837d158209748978c7b1002179c7f6839b0f7e43f40f387371a1a29ec783860f0f9e0ce45ac9188976f145428c868495d7238c3b682670dda16dc8be8d669457441c1c348eb8eda099c3768ac1097a00da43fc5fb231e004401a4795856a0ac4343437d856e0aec343425d83220df412e86990ffa1d9c29784490f621ea414790ba84bb0df44758a2b032223ac350869f18420df448f87950f7a21fc3df9087011617142eb903d1fda09741bf83b91d862baa5b8c9eb12f6264447289c691d706441be87bd0f2a21fc3df90870036108c224912f040e16e42e28af911d62bae3ea91a8945716e42838f82923f116c7ba48eb8a562dc243fc19106fa1e5404687bd123e1a4c39b8145141e45b40a188eb0b860ee4289887e923f064422485b90b86175c0a1808708ae102c342850d0fca1efc21947e5a25e20042c98499180e01123cac4bb0ed63c4485d437d83220df434c87950fca006c5838013119705047b047e583220df434c879515d600d446587e514560b1c204891e94571a6404482591f9a0dfa48fc7e503220df434c868508c21d0c0a08b2f07011f960c8837d0d321e545758bd5006a232c3fe828d1e4e1eac3a18769002a0504597906c8f2b1d8486c861384c21c7437444858036005c04483bd0ee6184a1bec37d00361ef43ca81910f7e421c7b08141002645d413184850d421a7c0f48069052214e41bf8f83075617143ea91cc890b006c7b081410026084413191750f7e236c7e686a5056a0dfc1488801225e07a41af82490f9e1214023437d8f7a1e540c8891f0d261cdc3508aeb03ca45b4465806923060e6c85681411d1a2bac8b686a10d2607943de87370b8616f4204903d0fca09641be8382923f1e543de819111b62bac01b8bd50812175c81e82c701123f343df87371002460c7f68e1d03c9244e4e3874713891e560c8879512261a7c48f90d90f8e1f247e7818b002645d414988e2923f46ec45c49138f2a09a40c890d900ca244c1d58fcd028228ac1c24913a376244c14991748f2b06447eb869f0d261a843de8e8921b214e40328795176e034c48f876d20363d148e34bb794722edc0088f2711c5247e48f84bd12351e5686c80650112425489980830f2a062c06a87c70b2e18b27ebc7bd03223a2486c8fd71f9a23ac48980350e4612f400a876d12353f5e86c806504c24254899808307562edc515ca7714552bae0a18aeb14712d4634187ac90ff143c43f4aeb95d62d427e6c461154e29143434e5382da359c3ca4035806a00dc3454bd58b7216f40a08461081200da5b8c4511f99283e22b8a0e94f70d7c10582d70485292600a8013235d1226046808b091216e2514c2e7133d244e47591bb11c6005400980371081236e3458685057e1dca46cc6a104161a2a45ccca30eda004a420d02f17c91f963b9887e8d4b1a1c10881c522f23f5a309c68f17ca07148bc44618d163b7c342423f8d421174524823e8893144c287868488471a1c28b868a847f117401a868a83231f140c886130bee1f920c8c7bf0f7a08fc2fb85891eea15fc211880103223d247b28f7d1eae0eec22441918bee15fc211918b0122175c81e8fed03220dfc1dc83bb232e236c0d585090c59108e0a0819520d908fe3df87bd100208fc21185e70bf217ec23085930d4a46f473988d914221f2c8458fed0bae18bc0d591d088c31efc23083bb1132240c63190371db111863df87bd08c2188c8c08bd5238e29ec8394461a2aa46f48e08b931cca28a2211c8010f7e1ef42118593180e3d947be8449077a0eec739852b0c4a1714729903c88933fb483688eb0f120dfc0a0813b0ede1cdc2244423847e1efc3de884118422f5423088b920e6108c86c871d0f1238041de90088f133a2416a44618f7e08fc3de884117aa30848de919916e2) (q (ReplayFast.packedGroup 6 0xd9c5398b750fd6061467981f307660a7433b88ff04521ed444381d311a2208c6cac5d1163533ce442882d076e323e0fa8a4896eb004c00a8011054a29cc44580271eae2f6c3ad875d105a0ed456ac8b111fd0a9608e88c1126e00c46c38349002a004c008888b004e22f456a80491b2a0a943f64a73802a004c008888b004e1fb43f78a950eba179c41685f30cb9292655f875b0a0219ea474c7b705d60bb44068ccf16ea20b2458c3b9066d1f763dc87b516ee1fa486a478983ea0d0c33b87b7064e0c8c0c0863b0cf637fc11c80e301d2396450f88b11be1008626d8021166119a62a185e9112e15a41fd84a68cbb29244814031802a00c42468669120500c63c4909b05c600c444c86a90cb900c624689030bee253c01888d30fba162c7a388d08fbb123453989028f13123448180150026004470b8a81149119a60098011235d00c60098015002200dc0188f5717b6161c2c185e714be318c8bf85618a6e1acc24c448d823a230400a8013002200c45ed866911a612346318561087e0b8c3c4824906a20d7476c88d101c62f4460187e90add1e2633488d3023a1234631800711ae253a246c66911a6157c08e8013002a004401b8f5717b61a2c61b902b0d3a1a5c3a187731db200744618eb1142a22f43c488fd073e14ec20e85550b8a1fec3f386ef0efa147424687df0c0a31ba3c4cbf70fb919a60098015002200dc0188bdb0cd23a2c2b0466985c6200c29b86b3048a12543d98669191d158663180150026004400e856111aa1d2400a801300222e1c3f685e70bd20eac45d88e91db228543c44561802a004c008863916b22ccc5378f230ac20eac3dd88e906363b6239cc2e30d661ce2647c4ed08611e263c488bc8fbb0054009801119e61f5c3ee88ff11de2b523eeccf30fae00540098011118600745cc815b0a761fd400a80130022230c4458027003a33cc50d87d70fba348a32ec015002600440188bdb0492091419c835106ba072476c865d11a11f2e5978336823b004c0088015023a1f2c3de80350f7e455a3e5cc8f0f96047400a8013002200c43de87bf1ce6466c34f86a1238d323e3e480150026004401a8c8f1206004c00a8011023a0074631819123aa253a647c58914e7005464746b18a7a10745d0411d97b600540098011006204743588a72823b478408e91df0026005400891130062191476191c6a3c71a64680411da3c2234c00980150022361c0188f570f7e230c47288d106c2164408e51e180260054008803700623952889c015002600441aa91129cab164c3578e54991f00440098c8ea3bf1efc44c51dd80ca09843c545458a8a18fc3dd4a9b8b0e2a6a272c16f0bc903de27284eb0c5500ce07d80f7090a00ca8edc579032e11828ecc58d23af114c34f8fc98af62edc23081970b013ece06585569e4b3c943f54fb19f921a2a74ec7b906960c3271eca0508b2083434b842320da3ecc01a8bfb1f62469a2a5c5170931152617387bb17a20c8c2a585491c792d464008593180d02a629e8ef50faa1554140815709b22cc402b88951192476405482ff23ae2d443dd40a9800a02a474e8420a3b314f42aa840f23af155426c8d27113a287a8eac5e9170d328665089a8a3a7329c8648328a3a3276c4f286f913bd473649989cca3833bc42ac8c81939610744f74af78f2a2bda55bc5ff19011c164db89b1156e26ca0e7c705039d3f1e1068a5e9b7b10e421e8a0c97c7335419983310bfe17f45534bd585ce293a5a8ce850c7e1c4244ece4505d61c443cbc6410f751d1635086e488fb348488f444788921302142c815113a14ec5b2856917c6001422342358492091c16e81e683c32ab450283c1148903ce021835d232e0b8c8258f3317b60684079806505260a1414881e1046a0fbc7368195022e034c7e387450d0611f45ea4745892a1e5c64940f380860b8c1ae904b1e66081c5a881a11616465c03581e701e636f42268425092a47043a283ef032a05ac08b51c18f2e410a079c35d01a203ca5a8c06700d214cc0f384290e562d4424a513386ba010c8998248a33314f429d89cca32f082c16b8248983f023404482d704922a9c1f240f381e6068460f51939802083479d51878a961eea061c34b05da030c18751838a1a14643164ef98afe03ec524429b835e0a6c13b81ff1df20b328c0ca190ab1249e75489ae864b3aa44cb417782ee05d4192471d8e3a249c3d5517d851e0a541f54c198a56306284dc015213545e675b877d22db136426d8b5ca2b31bfc380882291ab0054008801311a94556164882a97e33d2c5f8877c9d9f1c247674acf959e0c8a3a2c1a10e89451e204845ca28b1a443424f2b881a1572524c011149103fe70380ff1e5541ce3a69072a2673ccc0e0821ca25310247e55107867e266a6b7c823166220346b780e91c31093e50f880d1662210c127838b21a704b41ba509581da15b2839c1fb06d941b610690408def1bdc165877e9adf20ac50f80e91add40de017802b19ca24527ebcfd71369408e1038422a013272420e89ec9faf26ac3f189b09f5b07840354f838d4221fa491c53b0f7618f46eb892316c9059e1f383ed1fda0a540b383a89ec318cc6554a3f8d4628fa7a2c9c7161e27aa788c9bd0fc6273a770c1131269387670e85c294cf299c4f74e8993b225fc4d4834b230d39d60f082429c3b) (ReplayFast.packedGroup 6 0x133c3fd8995100626440018983200a25a40d590b307120e6c7f6839d17da3ffc19780f50a36051c6488c33131d324681e867f065e004476f8f4e8a370e1c0e282b7043228ac84c80112036115c25785291ce6146c2768c90a1670f948599001065d133e4b481ab099e40141f683e9051a400419790058772000c4c144cf92d206ac26790051f333e645f9500592d206ac8269157002214bc267900507d20fbc1d582e1207a262476987ef130e179c7dd500592d206ac8269157002214bc2678f27200a0eac1e58a7720fd40161c4899512d206ac80283eca2af25a426781ab0782455c1f483ed132a0e24802c28d207a3bd44c444cf835641348cd84cf00220f0407c83e907da0a3480285951842045c0b58fff075140160d58ebd2009133e4ca81ab127214bc317862b0b16179c2fc8987162626242e485a90b4e1f643ea8ed3063e133c0be8e82a33706ac8269157002214bc317862b0b16179c28885191626254c1f488bd073e1cbc4c18f910dce0ba44c78c130f762634319869113153e661d28f98a2ff1f9c1e58d06a2af06ac1e088bd0bc214d47bf862aa09b0b6c8265113860e1562866c1ab0b2a18ba7d8c63d0f7606e433c4e3f9f621a1223bc4771c7d43161f483ef05660b92856c515032e0042819c3572065330e00d8cc29b8f1d8c3b2801091db3edc6e34081819a0d2c38388ed0ab229843dc808091db03341a588ed0c9a030c189815b1ccd426e318863703fd105640484151449417e37485130dd531c63b58c70a07306640084ffb86a22aba775c3c31dd53fd61c083e302c601aa7cbc39f06fd3d5e17391aa94732d6c51c80829def14f477885550fea032c0628ef69e8f30ac3eb87d911f61c3c7fa4f4184d20e1240ec8031039334631d8cd09e7f00441088ff30eda0b0a781c5ff1e053ca622c8fc89e1f16048ed857a9db306243134ed78e8e25e2739d01b0dce238c25780109c2f1a546c3cbb708c134f6046876b1a792a162718fbd150933ce0cb8f4298c71dac3b68010986f2d844e44be99f820ae45f2c3bd00212f6e4f285e913b108f611e83ee846701ac16e8c8483172f6c0c583e705ae08cc34384230ee5062e0c590bd1f992f6e1f783e904663ca43434b7583322fa256ac7fb034a3e5c1f440878e8e27fa042c69d05c6090a041c083010e02140084a898bd22e9a542c6df0d0929ce3b0871b0f5a291626e86e6929f1c6c29a87a892073fb41de83ea91ff06ac47f408182b6020247fc59518e523f6106869d1ac523561b085910f9d234e2e489e291a31da43b38010918718ac31485370b350aa61548584917f0d4c5978330917b1fec53883e891772a1425d86010b72058c3b58c65121e290c50b914c91331144649488b87d20fb40b0903890830a0c172465d803601a42768fc48ac32e9c2b18bca890716540218560888b41b471e820d140a29140ca8332865300ac0168b3d12110c7e3f582ab0fdd0b5634c86a1000508b61ae8a88823b39dc4cd40ab90021f3a01bc631149d00d620e896e803b268c3f1899e802b270437889c4802300d47a080311b0e007446a8b85113202ac6318013002a004401b88410d2242b2013c5d10dfe1f5200ec31f0fd6179c32e80351e82004c00880150156318c61b8761003a38145ed831f0fda3d5c08e8ad507661fac0c283ab1116009c73b85f11176282c16a888b099224dc512411d823a00c46c380150026004445e8049002a004400980ab18c600dc11687ec806b00c46c3811d002a004c008831f006a3cfc45e40358022005400980310f8204740558c630652235418f8f570fda1fac1d585e7088a00d436084831ff2240c7878e77129d11160558c630026005400880370ec22f9221cc30f0616055c1408ed686530c7c3f683ab06521f0444c43298062361c08e88c10022005400983491eae2f6c31981d7065202ba18fc013002a00440558c63006e08b63a18be48157004c00a8011063e22f408e88c10062361c1a48f5717b602ac82f8ad48157047446080311b0e004400a8013015623f41a48f5717b60eac116832985ce433218fc11d118200c46c38011002a004c05588fd06920ba4116c7c1118618c48dc40ab854a29cc00980150022047446080311b0e222c01380ab0fda1fbc54a875d11fe0d0c0fa90d506521f743db82f305e23a8418f818307e6396440a8555117e072e2e485f48157004c00a80111eae2f6c56a88d10fd61d7400980150022222c0558b65063a248a055c11d118200c46c388d1157e1fac3ae8015002600444458027076a282c0fa8343182623545c3909b0e860d9c539889b1076240c5ba86791df602ac3dc8d4b0a7e0c9c22280ef007608b411781cb059d02ae0188d87002600540088efb03ea19e43f5875d157e00dc44580271eae1eec750843907f6234c44b80ab11752dd601387b50f6e18f431d8613064e20340528ef10aae22ec2e285f71ff523465398013002a004408e88c10062361c44580270fd206146ff88d111fe0d0c0fa8b770f1229243db863b102a0c9c40688bf014a3bc42fa48ff802a004c0088f5717b62b52468c11d118200c46c38dff14e6224400980150022009c7ab8bdb218a07cc1d9867711fe1ed431d8887101a23441a480c71a4e37c42ac85d100761082539c013002a004408e88c10062361c44580271eae2f6c1a48937054a))) (q (ReplayFast.packedGroup 6 0x243464c8d91061e3d5c0ab80c71a1a19446848d230c6e3a14733827921e534364dd821f0f823d743de89b906920b9c4d88d91128210e264cc7c11eba2e42607c85b03fd10566aa86510c9e074420a4bf58b0e3f22233c4670aa9152619f85488957157c2554b078f8a01222dbc2e720b5050e09e85b6826f17ec6074083826e020a098c131010504f609e80828207040c04140d181a2020a069c1430105028e05180828033006406941478032051a00bc017028d042600b810894eb25cc77a897e91db14f46db44d18a7a171c26885548e3f400c61045eb8bd603ac5b246e396da273236fc003135d196601b897a8b33172458e456b83523262161c2670585118e00d8462895737ec84b856b1642038c4b7439187de16641f44265a2be1fb211cc87f18c1084681e88ec827304e4108871f0e2e12ac73081490dde09940168391047227644a489d1135a1d243f58f4b1d9e381c8cf42398dde1c5c38f8e61029212ac108813904ca00b41c8853b005a298c11c89b313ee25545418ecf1c0e335c65f8bf4847314ec531802d0e9229b45c38e2922f21df43bf8185054e20ac41688a91662216429182cb047210fc7d881fc8723257450089f3136e27546a287d707221f547c485d10cb22cc2132c71f0e2e12ac3778265140234343eb4659997e2fd441541398e4640f4730914b0bee004c2de84bd0272020a132c26504221c7c4fb84ab0dde2c1c3eb42658e3e12ac73081490dde09944a089bb0e921fac3eb8ecf0efe19ec3f682791c1a390a132c7490fda1bbc38b871f0b3a09947308149075e1d243f5877d01323b3c7038e430cf50996498896522be1df43f58f4b0cf61fb454183b1106a20ac75b843f1125004e1088723207a12ac73087170dde452c2fb867f1f6e1b8c2de801302ba09942fb85bd003611ec66f858b231615ec313851d0902403c1ae913b000626cc3a4877c88f715fc2c2858708bd09961078665038d084653a826509761b7c23d801304221964343447b84ca1c8c7db426594ea005c391903d0956452c132847b0dda345474d808b0bf23d6a74dc01b1fe111ee53a876b1e7a004a132c26508f528e651c801294eb1c8c81e8a7501062d6c8c784bd08f619641be4a758e4640f42558e61027216f433f85c10bce17dc2fd86df002219642308f71086a29d2729cdd713b129d66eb899b174e26b251ccff308f512ae2558e6102761c8c81e85c10bce1b8c54683868957398409d84ab1e8205bc2de44ab9cc204ec53a8723147212ac0418f271ca512ae51c84bb0b86058c0a1806b0956020a73dc53b14c538860d585950c4d3186008876b15c52b662c38ad896930ba44db82e7134a1fec05ec3b91f2e23741cf908b07ce0fa40b08841050601ac5578943017a020c1368c610e4a3a6c35f47f1a08a410a3c8c3b3187e1fc22ccc2b3200d0d0e1a187891c423efc07587b50f6e1e444578c3f105900de3de892f0322278450085c90a7a00dc4e387bf16c227aa01bc92f169224bc4f98599134a0b9c3df803713d5166649785990f7e2d4473789d506c21ef450089eb13e620040d58e7b1aca0ee4859832f07da0e6c8004e7b8a86100a513c127144d39be1b08be381fa2f8a6e7cef513c12d260c889e09553035c75f492f900224bc554835b0f7e35b483d89eb138e10743de8a010e8a15542e489e104ba44ea554c9a506c21efc4f58d6d138e44bc350899118420cec52fcec901823c82497d1d90f8e2694223899106761efc4f587bd14021f1c4d282e7138e24bc1cb8d0d1c8e2574494825d083a27842e4853d16da156c3dd870d1cf524be723895d12520c2c3eb87d9061a074426d8e9302b22d22475cce90f75236e34f8a7715511f1e1ad859119aa281c46d892f0f8d236e2c88a0708b633540cc917091b340741e0868b1b0e0cb480a47c7a06215e45fd477383323f32258ccc30469041e0838191088f1a8489742bd9b9e2aa2083c107047f2d44311418b8b12007a09fc25d0f9a29ec2bf4107820e005c0c8825d027e0d7c350880116a2011c3a2818b049504fe400810703220d7c35087cf00322d442c4813f176e3ee446d413f85ba40f45a880190d42111c2de8449027e1f1a0c5cfd50315041e0838191047e3ed4105918f0d421a142028a0f057a0d7c40081a5088e39bc1f6444785ba42ea11fc191020e1a8422388d904161e54226823e888f064435082bd04ba463c3b9808b1eb5041e0c886a10106408c10386870ee60ad40448106847f011c1af8248820f064404182070d4208fc2c48a5f153e011c0838359049108fe0c886a10106408c5a8823e857b12c415e88eb088d409622c8684857b144c3b9902501121a9210dc2bd0435479e4b689ab130623944d851e58aaa00d44ba428785c20a1c68b51e1811606942ff8fce914325cc4ce88a11311477e66d8968a3b718747cc51c78bc229c28dcc53d13b946be29e89daa35714f44c4519b930225ac4728998a2af267484cc9db131222ac4b95005811602243bb4ff585d2260a7b3c98f130a3d9c4c340bf817e020a7c0c1630701386e70d89da9ce70afc15887aa9b9f163434f84531b9e146478748a59282243403d44cb89fa094c43388a500f617bc26541699f9e019c0b48f80992306ac40183ee8a371eb41f087a889df263c37c898a899f13bc7938ff481eb0ce4654834b067e) (q (ReplayFast.packedGroup 6 0x1fb440e826f136a1d0c82c46558eba1fb41d9880300150a864d68941121a26dc3a48d45170e17cc70289371d9e256a009c0130caa0c5430882a10f822fac4dd8d39172a200c3bd4b95926e0c544d98941121a26dc88e87491436381476787ed144a2a2c6bd8a490f0a07d4410477b8026195430889b30542161c29b877b0afe1c4c31680d712da06745ca477b8bce17f42ff8c131f8639444da43fd8356200c11642a180260c542c38611136626c43188beb07fa26ec3bd8a4f135d004e2c381691372004c19c8ba121f5004e4cb85870c2226cc4a0890d17ea25b400989b10c622ef44dd877b0ff626bc066853d16361eec2e285cb05da0a848c086ef181a0c4a5dec99700260ff60b4820f8fa21f0a009c58717ea25b430889b30f8226ec0668ef1135e0ff42fb8a9f086a113c2258105020629ec7e1820f1fe6004c89686e903921d0c5de8b7e97eb0d4c5f146118c22222e2298bf48cab05a419f89b88c2318444d68941121a2fdc44587c1137639ec49b8dd1151626dc32a8620911726c43088315135a05a44dc8941121a30144db8caf0fa232645f5907513060cfc7d48b4d1a9a18d44da887f18c206946158d6b1ada156454380c1111625b26b6c64b1d2935ae5ab85551a4e39a2615c941121a09bc38381d90422195c18789af0aa617a47924c058c220c544d68621180a19564dd853710061de40b48941121a195438990cd0bf6171405489ae980b05a45f58d890c6626d460287611f2118464cb861113761f044d8891f1ad630ac7ae8bed136a18845d789b6985718444dd87c1132e35ac5f6835318c20efc8a946118fa226b43088c2b0a6e200c310800b034a1fbc2f3862c9857265c4d6891f130639ec2328941121a26dc76789371c0a015c59888ad0a46330441585f316ca1dd60c087ee8c4314dc4018af711a22b8a308c9ad0b2a41d44cb891f130630ac4dd896d1ad603342ab85c9135e2a1c20685c5008a35b41d5800b0c2218842de84950b7e2fec87e87749adb1fb43f787430bce3dc434386851fd616f4109844d222135ae4d69075132e247c4c18c2b195f05a43e14c2b92da05a44dc8941121a1f0487d89b1143b03342ab8a8709ae23c248fc20d17fe0d4479d416982d244f2055c355015505a628589b702d21ef45cc89ba8a17142c50e86990ffe007c3e787bf1eba0d841aa896d1eae265a285c5930b2e25b44d580cd02d22f2489e418d832a04220b4c5c5143a063434c86930d421a7c610816923ce02ee2cb8801211a06ac1b0811f0c5e02ec0cb850b0c0905a650e818d0d3e1a642e2858910021ef44dd85c9135e17dc48f862502d214e426e90aa831b17140c689ad0b121ef44dd85c9135e2a7c3e6c5f70b12200489f8628831b06346578597185625b4023855f143a265c5f5833d01c61efc3e691e7096207ac1934caf831a44bc40087cf0f7e0d7c8f3418d943a164c3de89bb0b9226bc5c689ad225e2d444b687bf031a3d747ab4c2b862a06325c6c453221128763df8191135e28744b6853d171a2c6a50ec191143a26ca5d0cbe3132d28764d7853d136228744d5841d0f7a2e844dd4a1d91e6359450e4b8d8b922872338c7b70ce20c9a5a6c1d11b6e3912580c1ab06a60fb2532cf1712d9239e8088cae83ab1c1c0ea8d2280630b8c29b86b30e721ecc38c87290e622a74580881d0352146468b83eb058200c2445c35d208d19564dd89b912da0d142af90c9128224345b285f30be2031450583b314ca474a062c55f219226e44b68941121a031444589b0818b14ec4648dd1144a2d942f885f30e1e1f543eb827d11ce03142a98d550ca9239e1a2853b0ab2239c20b819f108e212c4158ea11c3123262e98fb2911726e44b683450abe432418a8941121a1f044dd8beb1ba242145b28395072e17cc2f88a251d591dd64458fc3034a066c88884090ee9222e28787759db616e2005ce7b054a26ec4a0890d159a24dc00542a5830217cc5b2400b875606344dc831f053a0a8c15585e70bd226bc152833921f606ac1f483ed11160a3400542a5831a0c7c2f489af0bce0a643e189bb132e23244db877f0dde1bcc4da82a50b8a1f6458e83891c4e25b2152cf6d0b7a19fc35f82a522222e340c78bfb0ee923264cb8645031a26ec6e8853b0abe2504486877917ba208c02b88c9185617142dc85bd093a35ac36c89b51e2a0a945a68bed118535ae3e9889d0e221b743db863f1c660c32615cdd10a761f642ab87d51a4e0bfc44e87110a8a20325eec26f11c226d478a821105491aae4a088a51cb2216c0fe8ab288a330ac8b0418d8f7a26ec3df899717ba17142e489af03221d140c68355100202ec8f385931ad502ee40081910b2e42346b681ab0bf23084090862f228602ea0c6c9970f7a26ec2e489af03221d142e287fd0d3206341ad85970f9d063634c87fd0f7e01148f38e550b2614dc35584510c4a2bdc0c68fc297bb45cc3de89bb0abe41d43df899706b626c44008e9b1aca2f744d98d6d13553a6e4d888f316c226aa749c5e70af24642703c69703c307845ff40a981523bc213dc417083a37ec6db8941121a09ec7228e6684f70a0413d830b1daa43ca66ec3491a12194c8318cdd05023a4a6fdc2ed018e0c3a6dbc7b50f7202ba686c34903ae2dfc58d87b701023a3a64cc9bb05ce1ef44dc8349043e1f047ae89b11282) (ReplayFast.packedGroup 6 0x6040778e7b151510ae4dd81690f86039c08089970faa1bbc107896d0fb20e54693853d0a7e41d44d7842b0e12009c4db89b50bee162c54f857b01f63f2c2048f590d6d10ae4b6865512822434411880d035a17dc2c58a9f0af644a435b420f8caa05a400589ab128224340668f570aba3bc42ab81c9081a10644d7866b19de1c12080c0e702d21f0c4dd86551372002c4d58941121a349c3ea86ef020225b487d80cd0aae157477887b90a7e103420c89af16fe07246bb877a820304044d681398b162fd2080c00b135626ec073835317da1f5437787d9072a349c32a8941121a14ec5ab8b5d0fea0bfc207882316623624406883f113e18f432089b3136a39ec2538c79135e319410791531f85039e0b487c31376195400589ab128224342e285c90ba226bc07380c1019a031c2a7896d027226b4337831508561f5c1ca82ff104604040d583531b1220ec6108437022e203406b81ad0c822d9410089b50bce2d6a215c66f062a05a43e185c5137617244d780e7019a25b409c89ad0a9e031c2e88655001626ac4a0890d0dde10ac41188271076231c21b880d035a227437989b50cfe1afc10086aa886f10dc6fa857101d91aae37786ab17da3f0a355d08319760cdc87e912a88571bbc137870b11c226dc4da8bdd0cfe1afc3b2821108561ba488182b704020cda337c1690f8617144dd85c9135e039c066896d027226b42e8865513722504486899717d60cfc73d8d391d46282c51281e1872a310c3eb41398016452c2fb8f170b1616f454f918b0af6063c518850f1f8629ec89b81390eda440a073c9bb0b9226bc2e885c502d21f0c32a89b900162504486866f01ce265c5f586ab067e0e544118813144a214c4268f0b061e34e47518a0b09e639ec4d6914b0bee16f40f08cdf1f5e06ac2c580670c52189c401853883c3002c4af849d039219140b489ab153e162c4b68af31306076c35c81b5036219ac36d81391369039e33789bb0b9226bc2e885c502d21f0c32286551372002c4d58941121a1f5c1ca88231662204c41f884d1e1604044c18b7915e633a44b685591e2e1b3c20789ad0cda203417687bb1052078406b80e70eb222fa0f0cb651dda17cc0974101801626ac0b483510d7207844d98871065e0cc44a181eb0412035c59989b511ea04e433f86bf135a04047e148718756083c791867f13691b3e4d989bb0b9226bc00589ab1282243478b89ad10e239ec36785f301ae20ac3ae88be8cdf26ec2e489af02d21f0c4dc86ef0fa619bc2a082ed0ab20c44186840d03920d243bdc66b0e0b260c35cc697000d19be4dd87d30d561bbc0b487c30caa002c4d58941121a19bc4da86f322b226dc35c830d0f720bac2ac840f10191ae60b489b9069243ec4c186a910060b8c0d58bed18ce34fc7e1466f8dde26ec2e489af0b8a1afc3e985d10caa002c4d58941121a19bc207854d0d561ae43828823101a0bac3dd81b506211c16377826f0e1609fc10889b70626371c7ac83390dd208047e083308d7319540b489b9128224344b690fb210a3b5401046ab82d226e44cb8beb223119be0b489b914c215644b687b920ea3c5c186833f132d195632a89b10f8224dc4dd465582d226e400589ab083a1954067833f05ce369c2ae465582d2002c4d5841d019e26e44cb85590aba14f483a815b135e3a745324611867e0b9c69c45278eb629a2246c2e7067e121e1cb8c3b0fb10bee1a98c90859f1d84150cd630e3a345213dc69d1f49083e1df83c11f8503164c188fd132d002e107800b018a26cc34d89b70d46260c34a89b102d226e44a0890d1eba0d243e18db70fa2343464c896d1a82265a107c00b018a26cc34d89b70d46260c34a89b102d226e44a0890d135a41d47ae834910ba364468688f10f8626d44b680c10fa232644cb835317da16540d588f7023600e4243901b15a10316062898300161acc4db86ad02d219b400389af23aa1c143a489ad086a1fac2f39064818b002c0b489b90692031435389b1171e18c410f8f5d0ca613643368007135e35d46bc8941121a083c21c87b905d60bb420b880d11d2228c2f78c130fde129c44b420f82d2002c06286a7041d0316062800b02d2087c3368007135e119435c87c11376172429e8b1b12da16545fa82a0818b002c0b489b9069219b44cb8beb03ea28cc59e8181018a26dc5ca8c98818b05a44dc8349132e2fac51981f5167a060410f890d0ef21a9c4d88f5d0c623f6c1b68ab31af208a428182ce806314dc76580138fc200c2005c013135a18444d98941121a002c4dd87c1136241d431880c505f628745c781d70ca6107c47880cf04f50bee30889b3001626ec3e089b1002626b406288fb20ea18c43dd82ed05d62d9c4cb8d4508ca260c24686ab05f636e42ca896c891b24340ce81ab12da033472b8115082e149a17dc3510ff634fc17d8fc31efe0f04316853111790bee29591830c5a1ce42f38b87136d031600589bb02d226e400989ad0c2226cc3e089b10c6241d45b387fb132e1eec87d834905f616545f681ab1306156469f840d18321232005c93708ca18444d98013054226b440190750fa203143f787eb0ad2002c3378fa8818b18444d98013135a1f4423282a10caa200c83a81691a8a14dc4a0890d0bce17a42f989af114a20ac50588890e2625b40628b1b1ba20edc2e28b311e46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3433784ef0d560a6403a831f0bce17a48e88857086e2fb4008895b028b1c1c297850f028a1dea42bc53b11911a06240846514c101d603c807500de1aac18a832b151e1f44401831f0bce17a48e88d3304fe075c59889e90eb21fb41d58cbf053a0a9c4d8822f007610dc42b81ab1a490cae38686ff13d105461958a2102a2041419b820d09de1a0421a81890902041419b81eb06620ce454786ef11e22fb421b48f1807608bc78f847282a32994510832b08b610d42408a8f0fa22f1c0088337065e0a6406b88f101fa0ce434c869d086e2bac277803b201611cc0898d8b09aa2a8c0a84a6594420cac22d843509022a3c3e88a65178e004419b832f0532035c47880fd06721a6434e843715d613bc01d900b08e62a543f7811309aa3ce40a8c15110f129960828a6894434074195489d8bfa17fc00847cb96aa40940818a20865706242408a8f0fa21f2c06b80fd086e003434784ef0cde07ac195832d007608bc08982c5033a200c1f647cb951e1bbc2c285810bfe17f430790ff0021062654788d103121aac08285ff0b0a2a3c46881890d5604143e54189951e22742af88d10e8612043a284651842062407c859706b6068c08f4a61951e1a643e882f50c4644bc37c866f231122763e88a8f0abe23443a1848108ca2bac44e86f90fda39dc3f583ab23a2179c83c89b514c21a74106903306a2011c2584a61809213ba0c4c4ef08ca10dc472818923ce097470d87ea94431a2410a82a889032a3c35f848111331d9c44c44818d7e29942408a61008a10dc51086ab151e370c2068a8694c30d4c530867f0661299635f8a8f0a6e1a6c3778a6510061ea2532ca610f971d0c34187ca94c328843558a61080f10d42034a6194421204547869b14c203e402286850e861f443558a8f1b862c342068b5d1cee171489a91d094c32a3c4688c9294432a3c47bc69b08a62d4c510810511ed288622985870b01120654786ef06a208347ec869b180229fc0ca801111a20acc16c8a3f09021eb244ec465151e1fb43f583ab0bce386c83c889d100606944c5822d06a20834023904a913b1f1402489b083731f448e8858b086e172429e8555083a06e22bbc7ab18ce1dda285c9e70df227c217aca8f0dde0bd434c850b12b50bd63e8819123a217248d78577163610da0dcc9e717ce46bc3e891d113d21bfc3808951123a1eec77b8ef103720bd4065867710261b144228c788aef2a3c2cb889d003e15da44ec597032241ac3f585e719aa386a2bbc9e70fa232845f384ef20d62dda09fc13f0fa21bbc547895b0a162bac29a88031e6e1eac170806b13d21c0437f89510292209c46386ab151e14dc35f87d10cde2cc429a8173100624743bc853b0aee227451089b1077a3fb442b8ec505ce3a8c43c4a21871e0ba42a28a210619256e40188d1182a256a2bbc6ab0a7627a437f870112a2247406688c90aae015c59887d30b9239ec4538ec114c21b3c43c8ec70f6e1d6436e82a30fd9142e09f8a8f10061bbc89784370aee1afc5a88f6511be14dc0c487b30a160f646274577951e1aac3e884650c460624285825d0b3247420c4cdef09dd04fe54788030fa21bbc45f8a6508b611644ad81a514d203ec0ca8577086e18b4314853503122bac3e78339027e03342f284e51c6a3e042854189951e1bbc4018a6508b6256c22986bf14d223c407d818894d31f4455b87c294cb1f443778a8f117e3dd45758585142615ec35f858b031204145a988f791a2409408148bf900617f42ff895a831310dc54786ef117e062440181970bfa256a0c4ca8f0dde200c0c48767182906263e88ca1151e1bbc4ad818916ea23dc57d82e307d628a450ec3891d81256e468801105b61eaa45fc579117d23de06b83450f2e232c5e589b091e3116422d8105090a040a45fc4370fa2328466f8e1d0f2f27a43808951123a1f448e891af0b923bdc178c2f10f2d22261ab8888914b16042bd80fb1b0d00ce22c845b0065228e46887ac911303f453f487990e227a438791b490e31c0437c91b28e0f200c29790b90bf2344425687068ef7200c7838d110e0f01ac81e881c8e0b165475e44518df21c3c4ac845113e11b3e2f98bd88d57274c37c89ce8cdf1aac277866f210e1bbc19d834919422bac3ff86cf0d322fb446887a91ee21a1428480108d9f1aac337908709de0d24575833b194223cc35f8c2116f606448e891990b922d844e7887913cd1afe4e286f913811aae337908718f627bc4ca916f06922bac47991a48cff0efc1e080108cdf19bc21b834709dd19be4ca8571868e25fa21bc9790df225d20a3c2e100d5005e0a3818f002d051e89b818f028d10ae22d857a85bf0b7c7cf44159662073c0ec865685032afc3ad8ee681cf35d47a340c59e760cba005c415121a250400589ab02d226e432a80e70f8226c420e81010aaa395c2ac80c7041e1f440ec877114a6195c4da86310e0e0a044d989b719ba2e440624415921a250400589ab0caa039c3e089b1083a04042aa8e570ab2031c1078b311d0a439a107c05509b6134c20a8d091d99040620e87b50ca62c3c0eb81d903a233a440b8b3109b613542ae8475019a00f2073c9bb0caa05a44dc800b1356250448687c301ce04044cb8beb067e349c3ec87d5072a1bbc107842b0fea15543dd8823104e103c41d880d118e22740dd8323064e) (q (ReplayFast.packedGroup 6 0x1f1437781850bde1fb421dd1d10e86001c3d4432b8e02304c7918e4314dd0bde03a8be70a06241c195887908a21d544f440cb8fa2052403580cb119214ec77886ab23a2161c7be40e780ea1f443378be70a060a0448384ef072610dc54788030f8a0cac377846500761af407382c505c20b6c64f822f035e07d40f9843b0f521d0c3f587ed158e19d40c28879009636f441a8acd05ee461a21dc27f0a3a14d42978d0f00d60044326814902e646ca073c393086e01d45f3850305022a3c401832b0dde1eac2bb874305321fac3f681850a1e21e2011c4c1034a039c01141b98a6e3e7a073c3ab151e0b8c3e888030f8a140c03a8be70dde241c3f687ef1e461d0c83589591e6e41fc003852f23a200442f783bb1f1e039a011c4c10352069454782e30fa20e4c401850300ea2f9c19581b90a6a14dc297806b0d7e011c008826f0532241c140854912b227a40118389072e0f9c22883510c223282011c07517ce1f442818281120e1f14547855b000e47447a3843b0045156e17186ef1ce6091412481c906a22e44650443b8fa2140c7a383b50762328421d83511ea1152637c8c130ea63c8c5378951158e061472188350a17173c620450380ea142a0dcca8f05c61f4440187c500ea0cac377907f0f661d0c00386b30fd6474435f85ed1cee17bc3f686ab037218942e287d907120f9c1a88ca107660e5c43c44c1951e0b8c40187d1098213161f583ed06a232841c9843707120b9c76044c187562a3c17187d1072610dc40187c500ea2f9c37787ed152a1d0c8358f3720fe1be4003852f12b227c48e8867f0a9232821c9c3930bce1f4426091d1080314f42e4832b0fd61fbc18f8d9f0b4e05f427f840110f113062f38a8f10061f1403a86ef000e17ec2fc801105b62b7c3d5439383562a3c40187c500ea1bbc3e887130726001c260806905c215dc3d584790e860b0421d8b01142a3282260c39300ea2a3c81e862b0c5214d42c5806b0d5640dc83881490a7639ec367845087271f4403a8be723a23bd429e8ef105fe1eea09bc41d11e60d8429e8b4118423b24060855a80eb1f4409b8aeb00ea05a412e91d107263c7421b43938fa204dc5758a8f028b1a648974075951e1f4409b8aeb0d3201d4897843680eb1f4403a8ca1027f0cf471841378fa204fc0a2813700ea32840d28a8f10061d0c0b9832b0dde1f4450a87eb0fda10ec2f383b3031218ac3d985c505c21f6481e91d11de217b40ab88788313069440187990a6a240a09fc14502e604dc3e88075194219b454787790dde200c79b87a90f5619bc09f853505c21be4035892512b2120479a83ab075a10ec7f68a3a82a30ef462a4145826e2a3c377895a826f1f4403a8ca106562a3c34e866f02a2120426284c1026e256426285e70fa201d46508a8f0d3a19bc1c98481028a19b43bc817303120eb483c843a826f13142f387d100ea3284547869d0cde0e4c24081450f8a0cac37c850302e6123443c85f10eae1aac88f8803034a04dc69283e901f60d92281c4c50fa201d46508a8f0d3a19bc0a8848106561306468801109e615bc26044c58fa201d46508a8f0d3a19bc240832b0fd61fbc1da84c50e021be43ab848d236513163e8807519422a3c34e866f02a21fbc1da87eb090219b43bc892512b2131400884f3119913161c987d100ea3284547869d174e10ec0a287c502822a648bb4393898a05441c9801102e61f448e88a8f0d361afc195831f0fd6100443c8aa30a061d5c5df89e88803012c2e787d9029a16ac2d4840109fe1b1425389251ab113160a88393002205cc3e891d1151e1a74337807519420cac2f6848109810e4e54784f30fa2474434d86bf00ea3284195880307260c7c3f783b510f2173c3ec814d0b5616a424e85431e5a1aaa1c9ca8f0a5e022c3e891d100ea32842f385e90d5628c479684c509c218942c584370d621e5a0a2ca8f02a201d437783ab07260ef446880110fde179c32a86f9028a386c401852f14623cb43d784c507aa13843154145951e05441c983bd002223441d587ef0bce1bbc0a24655951e1a743e8866f02a20e4c1de88d100220eac3f7856f00ea3284336877912b212040c4456f8fa201d46508a8f0dde2fdc2f786ab23a2116c383448185ce3a8a1c9c3ab151e1a7427787d10cde054403a8ca10cda1de421d8393124a25642408ca703e23cd2240c173078d0e4e3e88ca108760cac17783ab078e05cc6f58a951d460e4c4384151951e1f4434e87c500ea1bbc0a886ab0ade179c32a848123a1130624688788903022404690ff0a6a12045188a7b098215fc30c85b88cab15bc14c8a8f0d3a1f1403a832b0dde17b42f788790b9e12043ec83930ca915be3e88a8f0d3a1f1403a8ca10dde2e9c005848185b6200c87f853508f23fb40d58365211510ee4da86f9136106264928f3482a31f44547869d05321a6c35f84ef00ea328419586ef17ee43fc29a848d10f217c4547880305b62e9c3f58d990eae10dc4da81ab08f101d654786ef0fa206240a886ab0d022bac03a81730be61fbc36781810a8615bc8e884350e0e3714008407580ea2a3c240818902a2003427786ab062a0cac3bd843b126e21e221dc7c5087617c454a8d8300920edc41d88848ef70cac01d850f10f210ec55184728a1f0e5c06487d902aa2bca03ac7d10dde2a3c240818902a2) (ReplayFast.packedGroup 6 0xdd44f380a70c7a18ec4078811108a219c77a83ae85ab0e3c3ec81591d52136c22382e91c8e39144098827108a219c12a85c905a91966174838f0622215c22389291d521f6426d81590d7227ac32c8b310a9e031c37246b990ae0e3c5f0803513fe0d2c4bd833f134a0ba418887d912520d9c89d80c10672373c0d58a5d0d72153c06389d50f76411c4e3891f13e6419c31e863b1642339440485f3196d215e6c987791d521c0c702838f18661f6442b8001110a053c827886503623ba443148859d521c0c1c787d909b63814619844705d2204c41385a1108a215443387bb03b6219405a81b1224d0b5649b838f0fb23aa4174854f018e1eec096817d05a9215e1c787d91d52136c702844705d20c440ac8813104e2114433854f018e1eec16a83af875e0ec46a390d285ab31f40b282d51a8d1be61c787d90b9e3aa426d844705d21be442b4879996231f2432c38f05d20dcc82782a31961215e2d087ba90770f9c82a81668f3318c44e74797925a28323cac7a90f561a1c342852f0a6e1e5449d82168ef71aa479b4773806a24b42238c7d02ca09440928a268e1f1aa4171835104951be62d18ce10362413a372ce850f751966723870b13d5168613f90190b4119265db87728aa346744c0833d12d10b5603b812c85431d8415086e8806b20042a88191088e0e3c17486490f7e0b548878659225e1f3c2c985890dca240401a897b12de25c4311853b16ba25a43fa85590f76174c68480c71cf91b96324880105d20e3c32c87cf0b12164c3df80cd027e378437c86e50c46269237ccb131a76261232cc6990d4219646f0899085ab15440c8864905aa20043df838f05d244bc3e789750b2604fc8db8de1008e267c0e48d5b131519261c782e906720d7c1b0830d0c92033468e4649871e0ba4186891719c515462a88d930c9244bc3df869913b6443c4f04649871e0ba44b9813f1bc226743a289888aa315446c98d8c8aa30e3c3e885511242277482b91b90fb61be4386870f088e0e3c1748cab1c8a18d43248cb904aa35c47d04551871e0ba472086310f76466429e89e10aa2062c8d5455183ae1544188474b8d3a3cda223cb9b0b9225343a589610322111c06080cd126a32f42cb877b1272245c19c833b127a3b2483780aa8ef72d04887892e888f0644038806f00da013c025804d071e0ba418683110ef624d43df91b303ae111c49c477b83220d1c09f89390eaf1d1449e474b8b9225341c782e91d8224d43a5853b0a9e25241868f170e9b0cfc49e474b8e9624e4174838f0b923aa437787c5129a1eec3a680c70622072432489510d7233f4335474d85d21eec754806f00da012c3a6884310c604b46a3904e8e9b0ba43dd893911f201341c788530b422f8419f893d0eae203431e8e450e991d5e31a863b0e9b254470389548b4319242d0474b8b923aa43e2806f00da012c1c782e9069201241868c7d02ca031c2a7812d0f7621144328d4687ef0fdc695470785b6200c0d58c9107da3c9c81046bf91c6004206ac0d50032080419846b18d22001a340cf15238600441de8c4f2375191e1a48d2703ae391c3ea8db70d02191a355c69d000d1a2631b8ef287a721540ed405180a20f4a340c7b905d6399c2aa466fa2a6453c19846558b1601d20a9c15302ae0452195c6ff06550a46148816b00d5096e3b286e904b641622ccc65913c216644ea46218a6210a424d45ab81f62ada2b7c1a51205123e34f85930a6e23cc3df87e5008a1884226849b15f237f2146d12f06c206ac1f683e920aa0a34035816f02d618bc764848f18410f161bf83c507860042218c5930936126420287bf0861038607080dd141915264de8b61139d143e28a8688837b15bc0de856f0cb2033428789a50a920974778854a8a93196419e82e7019a38ea287c56f2182143c3a2913a8a1f0d5486088ef155e0ee41979153042615bc860850f0e861efc2a48a2b031e2b8a2b7c56f0a1e44ba2b7c7471dae1ef44fe80cd0ade17244ef825d02d21efc0838e35068e263a2b7c7470f7a27f43df8bc48ab716fc814454b93c21d1c4ef450f8f7a143a2a4c03716e1143e860850f0d42097417a450fa1821a4c28789fd13be27e402e89e88a1f45ac86086930d4234843a38b851321140e3b086e889df1d1c711429f872a380c72542778efa1e1c13b829f10411316569858f08a636ec34a80fb0af6146481744c18bd22e7a228c5cf104510ee3a6874a886f0b0486d4401883a26121c9c5c91ded0c6e066897285ef03f45bd8ad318410bd600181688373152c3bb40a98b9202a209bc5c50c4d01d62ff8ea680471f440118aeb151e01d411f81b880eb1f440118aeb05ea01d40c891d10b922a3c47981370d7d06e627787d100462bac17a8075151e1ffc3778437008a239435f86af0a6e2b6c2c98f650f5232943bb40e786361eea011c6ef151e01d440180e70a6e1f4401185e70f8a1002073ca8f0d7e039c17180230bce1afc3e887ef07561fac3a180e7151e200c377907f0c2a1312065c80305c606e2011ca8f10061f14281807517ce1bbc3e8802309de241c14080e70d7e14dc06582e11a221ecc3a180070fd61fb433b8b7723a211440f982f70096173c7058acc81972a3c01180e70d7e14dc03a87d117ce140c14084ef072610dc40187c50dde032c17b845108031fac200843a88a3))) (q (ReplayFast.packedGroup 6 0x1b4037804d00e2012c027809b1906335a115c06d00de0134038804b009e026c3df91b30322253429e85c916c225144798b1b1269078e88581e281370134038804f00de012c036809b236a08ac4b083490a3625945c28951088e25040268071009e01bc025806d013646d4340895d0d22025c049822f03d61a2c7d58423086a1d0c46887eb0bce106c4a2844d08a6232c4a485e912991a0604b80990de61e1a28dc22b12c20d2423bc04d00e2013c037804b00da1f043ed91b2845708ac228c7bd12c908ae0268071009e01bc025806d013646d41158477012e0264228895d037a1e0a23bc347126a44bc37c8cbc88a31a640498095225e0df674f8934845701c4037806d009e012c3df887083d3024c04a834d0229079601187d483830dfc1338c111fba034c0a08a0f002213b4632409b9076259404b807100de01b4027804b013201340e0895d013635cc8d9409b8382257422887bf12c2026c0f586b10d0d026e04b8093013507060e084510ec208ac0f481e512a21c5c3358fab1a020df43738a09038a137c23b8fbd0f5a1a04170826a8a07058400b41e983821144038806f00da013c025804d03d21d8438b866b1a02282423b851a84570134027806d00de01c4025887703d346cc0f2c1e503d6075c04b8093045507962288d628383087c038806f00da013c025804d121621d48d981e503d2070414987810a0625723c0c83b12ca114404b80990e061a1c3a1878090ef1c5c2814875839221d43df8960907720ec6974875869234da41dc83b10871ef44b0483b86921f6e3228d508e3b1d8438c86e90dce1eac3d4871d055e141c26e801114e201ac3f38163146e0b3a228c07100de01b4027804b009a11448d986f920a625823b9cdb112891be634c869f0f7a25744a289650e061b2e20e8d088d631d0c7144693820a406a228c4510d2225743498961012e024c1a4822f03d63a1c71445a38d1e406c19944518d2a2514213c4350837024c04c8472865b243c69e42d58fda1fac0c282cd05aa282c4a68e7712910b5648c8e7712290b362f885ed13990a5e70682cc84eb279461c89d884ab1dfc5f89154845b069430f8dc720fd05962fd85f9002104b60888175022902d616e806a80ef161c5c640738b1641a202dc03510ae01cc496805b04ea111c1c78ea90fb209fc26d80b5025a31f40d8807703ae3a5c36582751d520e3c3ec84db04fe111c59882e911d501de754838f0fb2136c13a827f088e208c01a892d05d2168437c80770f7504b613a8ea9071e1f6426d827f088e016c03980b5102621dc01a810d05d20eb402485a1069e109a05ac03510ae27fc1c787d105d20d9c0a4814f1b660dcc19c880303560eac14b407380b60e3c17487d905aa01cc0a78db308360dcc07a83ab05c61b94442407784ea3aa413f838f0fb2136c223882710ce208c4298813108a0ba40ed8b4304aa02d4096807702fa21e2039c2751d520e3c3ec84db04fe111c409884516620b5402d82e9100606ac20d85a108a21eec07a822d075631f40b281b1016a168c096807319d10b56754838f0fb2136c02d827510ae111c174892900020cb44f0893708a2168418387bb22363c5c83d405b90ae00d41c782e900b627fc09fcec112f5016e01a86b112fa37bc01a86b112fa04fc02d87d106ce264c16a89a7067a1dca16ac80306a20b523b9c6b10d7300d4718897c8d6304fc02d838f0fa20d9c3ec841b0d6236cc22846b190060ce489082d501e91146174844704ea0e3c3ec8ea909b61684213cac30f75106e13a8ea904fe0e3c3ec84db10ae111c1748426827f09d442b8447071e0ba409f8ea90fb2136c13f841b084f22cc58383491b6637ac74b441b806a41744808969065a1aac4b9432d84ea3aa413f838f0fb2136c22386f908a104fe13a8035088e0e3c174892d12fa04fc4f18def13261aa4359869d13da27244fa81d903a2334431887bb0836338465c8863104609542e78b4a827f1ac435590b513d9016e401852f00b60cb401a892d09e6022c13a8857088e0e3c75487d90dde136c13f813f13c6173c65f877313f63a5c6e381d70f5e0b8c4c9432d806a3aa4196813f8dde1ac40038c650045016e297808b100609d40e48035071e0d9c09f8ea90fb21bbc2e28c670f520b843b185190a26145c011881d0cd601ac213842918de0cb42dd805b226e1612196c38f0fa20ba47608a74827f14bc4018275039200d41c787d105d20d9c4be80cd1bc204fc1868993134e0ce4171824b04861ecc023820d0dde20ec3ed832d11a62b641a04659822e046c2ca8c20875f06ac0078c9085ab0b8c33f83ed107606940658011008e0b62007c52f18ce1ec46348f27001d09d6174838f0622215c2238ea90fb2136c0ac82d50c8a0ebc13a88131d2e21143dd86cb06e20dd40be80a71dea04b213ac2e9071e0c443ec81591d522f8401a82751b3a0dd40be80a70b9246dc096884310ea19641d686b88cb30ba41c78ea91b3a46dc1d5870104de0b5432c8be10fa20d2407a86a9110a23344bc8a751e2a39441088010919b0eac4324885869203d41fe912090cb0b8c372c80316011ae6024834e875f0ba41c783110a9e1f6216ac2e9071e0c443ec854f05d21eec75480230d860e3c18887d902b2136c32c8be110ae00d422382d513da247474b834921d609d46ce80f511fa) (q (ReplayFast.packedGroup 6 0xc9a030c5e706be012c35087bf225e011c258820710021ef47c1806d00c21dac224832c80c3011c25882070022069403787430d0a018422e8409121d01be038905500dd01c629c862b09ca01be59783e880db12c41038f6d00da1dac00881a504220b741f78fd5049501b63428ea5228e246a025c6a1057a1efc7c1804b08b6004431181a50bfe16244008fce80c308d413586830dda2a14374404f87c20136124824b040e3f52025c6a10d0a1dac2c48f0e808300c46fc8040806300c44b08093009606444a6404b80c225942e4804b012e2c744a4404b80c22594036806f009a01c4025804f0126335c0188961013624e449a8b41012a257204bc03112c201b4037804d00e2012c027809319ae026c49c806112ca16243df801f236639044ae40959c8232f2049c09b127200c44b087570126252404d8939006225843508097129a09744a083ad0c0e025204bc093129201844b2809b127200c44b086a10b922c7404ad12f1269024e01889610b1201844b280930b8a17244a68a9f04ba1f32049c03112c2026c49c86a1012a222c49a809312890256018912f12c1024e018896100e201bc036804f009601343df8e2f23650186421803180c207ac0f48113127a0df404d8939012a257403081eb009a013c036806f00e2012c04991b3012e46d459989550d3a02644b287f9088e00c44a2409980c2026c49c81eb009a013c036806f00e2012c04991b3012e46d45998955040e082c04a895d01322c9c05287430ece23443f58a470286179c24e859f058e2532052c04d009e01b403780710096024c8d98b430712026c49c869d00c2082c171880307d61ec40d28450813301840f58113127a07a404c409783d201840f58113127a02640f4806103d6044c49e837d009a013c036806f00e2012c04991b300c207ac04b8cd706da1d0c0898ca31e9e087204bc09512ba01840f58113127a07a404b809992ce250204bc09b12721a741718a730ec20184105861300d6200c0d487b11206114204ac04d009e01b403780710096024c8d98097013238a43c386ef0de21c0c4ac8965012a25540f48113127a01840f5896712820e7c3a186e7093a106c05287e90702048c0e0894d0a7a16ba052c1e9022624f403081eb0149106e03081eb022624f40f4837d875602961738322812b0134027806d00de01c4025809323663774030409388ee2574036806f009a01c4025804f014a11dc4ae8093128a026c49c8e290e861a5c60d841a812707a4049809506fa044c49e809b12720b9c03081eb03d20c9c06b88fe89532f3c3eb4477813624e4354806103d6044c49e81e90126025417188031576259c4a08fed190a0df2211c52f18d21892030c42300c2251404d89390126026422389511b5e40b2228c52f0021108e036806f009a01c4025804f19ae1144211895d013624e4038806f00da013c025804d100612a41d58f2312b21fb43a18f370e2e11dc8d944a983d2024c04d8939012a0ff41be445180da01bc02680710096013c66b842312ba01844a2809b12721aa422844778ee6018623b895d0d62026c49c806112aa1a8c3434061812e02640308477813624e421384771269109e17184268027004c06544898e5e29c2213c35d1dc90186030895c83df020c035411383d2024c04a837d03de2524089809b127203e44a2848912aa109c5024489887e106a07cc1ab06a2165435688ff0086316c89280f90c4201ac0b5816d183e00442958ca51c4107be036806f009a01c4025804f0226026c49c8351088a335c0f7809b127207a4049809506623f4c06b8ee083df044c04d8939075619fc536895d1e461aa4171880318ce1c5c4ac4113809a013c036806f00e2012c8d981e9013624e4049809503de0ee433f894100b625943fd84a912aa40ac06b8113126a03f40d589491d7e25342ec85f9091218ac100850d0a122d52254c3b91282016c4b287fb0756026c49c835114da257417184a90e5e2a745388c6c8953026c49c80cb0ee507be0f481ef013624e4049809510ca0df223bc1e90126025474f4451a366111e04980990793107423a41e983d21d32184ca790c5507a60f4834b126908ae3548aba83d307a40f7c95d1c521d0c04d8939012602643a48955041a1a3c55684350d4636aa0f4c3390f8a026c49c807100de01b4027804b009a0b8c40183fd19220eac1dc867f071225041d782e90d521a7435591b319ae25343188cab06e616943f740a58846335a04dc22b12c20d241158961013624d406681e8813701b4037804d00e2012c027809b19ae025c049847712ca08bc0fa893d06a602944a48f1900b62502052c447013602943f785e70abe07ba052c06d00de0134038804b009e026c66b8097012608bc052867303ea24f40f583ab0fd240fc6eb8948814b026c22387eb0bce0f242af80a5126a07be401871309510296036806f009a01c4025804f0136335c1158961088e11dc4b283c900fa1fac04b8093045e07bc69b877911f202540f48113014a159c50f867514de2314318871106121f5a1e4c06d00de0134038804b009e026c66b87ed0756025c049822f03ea24f40f58949207e24d4036806f009a01c4025804f0136335c04b8093045e07d449e81eb012a0f24089444780da01bc02680710096013c04d8cd712ba108e3a48e2884571144115895d197a) (ReplayFast.packedGroup 6 0x226c19448678116022422f801b0439210e02b8894908306647b5483b913e0a3a38ac2bd118e1c5241ac207198520b621a914490570c9c449482795ae23447b8801084e709cc3a48f4b0fd509ce5ac882714da06141968749190e473c3eb87d502b609cc26682ae904f1d247069140904b1d24411ce0d0efd06f62bd845b1f9d021e0de80869043074c1ca8b90902b27ec19f89a2902709842164087810e27ea408cf9b0661203e890830a901b1c0437f828e901332a44c9833b134d20164ee8b21137d1f6e1be88448f331e644e847cd87da044c1c347c780ba279a3cbc341051d1e2667f89d28f030c9c14742559fda0f9a014c0291d4101be014806e806300a401882548ee700c43cb45a1806216823acc0311d2d191e01480310c8d0146018802900a1040601480310201083e0148031041d02a6014803101510386014803101c109de0188276865700c41954415806210523abc02900623ae23a6c031005235aa21dc029006210ea38ec02900622b321a1c02900620d0a265c0290062132a040c029006202020e7c031039d1c4e01880291aed1c4601480311b790e4e014803107251c1e01480310f111c16018802911d119a601880290cd10a16014803105091be601480311ccd1bb60188029230100860188020887300c421c424f806200a412746e38062248a368c029006235ba07fc03101fd002601480088d6300c441046ab806243ca02fc0310052017a350c03121611a0e01880291069149601880290a491a0601880291fdd19ce01480311971177e0148e848bbb00a401887588b6300a40188d048b4b00c47ef459f805200c444b4589805233822a4c0311d05146e01480311431141601880291cd513ee0148d7a89cb00a40188e1e896700c472c44b18062390a23bc0291a9511ce0148ce888bb00c46e6445180523552223c0290062366a222c029006233ba20dc031005232fa209c0290062104a201c02910210df6014880e86f700a4404435f805220321a0c029143d0cb6014803114150ca6014803110590c9e018802910550c76014803110290c660148031104901ee014803100f50b1e0188812857b00c441340578062015a15bc03110450abe0188a24851f00c45984287805213ea13dc031199d096e01488048347068c3fe8597023e1f3c3c981970c5908e65da89ef046b31ec6408652842f165462c418d866606341974211991626e20f4c6b309210706351823882cb179c2ff85fd221a1fbc0088267164901c60d5858f00e23af20a8c1a101f6046a056c03100520bbc50a8ba7075a2f2c7518d390a0a32cc03d80b1015a219c3dd8bfd06ee09cc3684113855e2102052c5c913c1026e00d8fc481332d5c4ec4095877630a2049c3ef051e4312038c5371f461c1c44e402f9d7e0c64769402b83561c12014c02b125a00a404d402d86a21112014c071124200b44829037012e2444014891d06ba11140494029805200bc6af409392120ca4015833f125900b681b802b125a0d2401689091b5a02644808f1b121a016c049402d805a025204bc6a308a6163c452402ba06e01c4490880100561a841af85890f9d00ae48287bf005624041a38dac805701c44908801005a00ac3e3859112120b9c04b890506760c9a04bc6a1158901c603889070c62363a038c92d00e2242419f802d00e2242404ac02b167901c604a8071122a026c2fe8da8812b025c04a8904812f01c448a809b0cfe3f4a04ac09b00e2245404a83390cfe332204ac097005a00a4017822f012a2a5c559867b058a24a4492891d0e861c5c3d587af0d4e244428e8472813724041a58099805200ac71c4097812a200c4944095805a00bc78240938f8224c2038c55f206d01be0188b6501d239ec3f7831f063a34a2036c26904c204f409984b300d5001e38c87f9012601b4038806f0fce17843fc87190f7a024c036807100de001c3738dc70dd61f9c5f982e1050e08b41f783eb01962b941e08364800f01b438c87f9012601c403787e7000e3ef45f987f90e321ef4049806d00e201bc3f382e1045a14dc83f83eb1b8e0eac0cc8b7507822b9486140078ff21c64049806d00e201bc3f38a2f0bbe290c12d80070b620b840088aed02a22bbc1a0406d8ff21c6404a87e70bb21c643b086e70ff202543f384e10f7a01b413d89930dd227240498fbd0d1e23940e282b712fa085c5f688c10972141c1008d111ffe345204ac06d0ec21c64373827b18421ef44c986e91392024c3fc839f14e20e941d38d15096612bc26e87af0d1e0b6c1ec83df11ca1174135801112fa24fc07d811681271f447f140718ff21c6403887e70bb21ef438c87f900e21f9c676853d0125001e3fc87bd000e35fc51740938b8a30da038c7bd073e26e4538807119da14f420189f480df1ef43e089ed00de1ef4538807119da14f41cf8cab137101c62ee837a80db1fe4036406f8ff21ef4318863313ea27ec036c69b0e39012e5a8804a80c306847c28c7280971efc31186a106be200489780470e8a012c3de87bf1f060184038806f02ca01b2037c06f21f2438a038c06100961a843df912f0e8a1ef412e806f13b2320488a406fa33201bc4e685c90a9101be03785c9163a4792037d1cd16c901861af804b0d421efc8978047096207ac3a287bd00c2097470d8bdb0b321c0c37185e9239a26744b982e7067a)))) (q (q (ReplayFast.packedGroup 6 0x1f446108597100206ac8f08ec9037a047c61285fd0af200448c680d5086e2a9c34740d59002165c1c3828c80bb017403b8035006e30842cb82f51d8620040d583611cda061c3e6405d809601dc01a803718420d6c17a8fe7077223147648213073a0352025c077006e1efc01a86bb225d00de03b87bf020e2d0404a803700ba1efc083809516da01dc5a080370f7e041c04a83630b2e00d437780230096279c8ae91d50fd6273c2f38be30af615fc88f809108123cbc35b40778f7e01dc08380950a7a172467387bf00ee041c04a8b6d0f7e1c0c08380950b9214f401a8555083a188c4e340778f7e00d40f28191012a14f42e489371c8e2db4381870d16e21ff40b2855123360b9c11c8969051e075c18780c70bbe01da11ccb7f0c9a15520c8c1e504ba05a40c887bf221e3aa489d86ef00461ff434c82a083cb1efc4ba80cd006a1f440f28095235e47020f2c7bf131625d41a380cd04ba38d40b44165812a17245cd8ef5047205a203bc1e50d8624dc03b8b67233501de3ac84d90aa900d63df80770069041e083819080ef09740b2807706aa02542e485990faa1c0c4e78b1d12e90d563e8816500ee097404a912f006e1a7c5c991d50f8d01de357853700ee3d943f28515142105962c9816511e614dc3fe86af1f4e301c7b280450bfe396c218801109da2b6a0b2cb510b26475c2c98fa704ba02542e4880106b20d545b4848f06c2059466f8f4107020e141308be882cb05942bf448f9002164c3e7908b091e2adc008448fa11642dc008892b15d90d561aa83b90a060cc4197839d002e4594775821886b3097404a85c903c90cee421842084eb03344b740a7814e052c095423595220cb201ac03502d1007e3de801e8177477c4c240ab86be218a03bcb51091d007e05d80770d5e1efc4f788f30b2625fc066801f0156295203bc0bb16a208d405d8077012a14f43df89ef04ea26a4173833b157227da19dd1d9017509d611a80bb23b202ec3df89ef22de28044ca823500ee025429e858d13ee18c47228a6714a2364420b823f100239bc2b880950a7a32ac18989bb04730e242814235846a09748548851032108d64ec8a01017602545ed82350d6a47544fb8275086a2ea211acbdb012a27643df89ef132a08d4549879513520d545548810846b02ec4ec90d117b615a421a869f167e2f6c3f541d5827a0e0205dc33b046a0d6c3df89ef06b230848b781d50176164407e8cc9140e33541998e6d1ed502ee11c80bb139627645ed8b6f1bae27dc21a91e283ab1efc4f789cb132a02ec04a853d190228046c886530822075431b823f0ab10d6619d823506b602ec04a89cb0e8a27dc46b859717c6276211cc7bf13de0d644fe916f04710d6619d874506760d6405d8095139627dc84f88d713b208d42c880fd19aa179c40842358f7e1f1405dc33b0f7e27bc43c916f046a224c19d835503221efc3e480bb0bee01d445d857b0cfe2f1c19740bb8322224c34c880106760d543df8879184209748d481ab01762fb4146811f0bae406c752867e91271efc19d8879225e46a243cc745032121463df8106867726a43df88930676265402582e710f10cee4d4885106760d843df89ef043e308452f89ca912726a40c880950a7a1efc4f78e4913ed21463df8c8112fe224c0668850912726a44bf87bf13de22ac4ca8893020f012c08348938f7e1f164bf80cd19021f1243cc10718f6293c04a485183221f1652c80948f2b27dc5498b7c8e37148c02b88ac80ef01dc0c8438f90be0cb2145c34110a108fe06380cf0f2d068e2018c0e82bb0d245dc40bf8232057405f418f843a43c43b286e8830f061c0c7811e8317091c1458248812b068c4f08095112e277204ac09502d21f140d18ced13ca0e3c0c589890f7e276c0eb89e10c621e544ce835511be294c4df41a38ef202540c586de812b02541c487bf13b6224c4f281a3181227820d1c095073a3fb440083891166062c4c487bf13b608fc38d83d90346253c64b86990f2a0b6c10c8fe713391e560eb82e706760c2a0d1c18b11be30844df89890f7e276c6e381a310f11c6e38d85351002062c4c487bf13b6075c83f8dc7034a2e741f68361114108fe7f6871b077a0eec1e58dc70add02560c589890f7e276c46088c7133a02543778b8f13ba1a648979098812b22cc3ca8095047d1e5646087fd1166371c3b083bd034a27741f582c5119508fe0c588c1118e1ff42b782c51196277434c823f0f29232e0c58989118e267419d87bf13b6075c0fa82288adf41fc29785350ade0042463c8c10ffa140a460c8011182140e1aa8aaf0772140c81448c191820eac462818b0f7e455a462c80103563d32460c89313ca062c4c487bf13b6075c4f087031c82277446088db1a4626fa460c89313ca062c3df89db13c226744008e4113ba27343038973225e06ac1b0869f07d230841de8ec29167224c3df89df13ca062c4c48b8513b5225e0c589890f7e276c2478699137e44bc43cc8e512e51ffe3a7832c847f1ffc0c587bf0d3223548ab418b8f8a33b43df89db13ca062c4ee823f13c21c0c5a889bf00963e544ef423f8f7e08fa0c5c9e50f7e276c72089e110f2062c4e6487990f22d444df487993ca1efc4ed8e4113c22d0476889728813102443c48938f8a33b243cc45522b507f6194885903f921d6826801090e3) (q (ReplayFast.packedGroup 6 0xb141d589e514da27742c9906d133a0b9c702848d0f0e286c54a8d390e121e021eac2b307a90f5e1e8851d07960acc1eb828307ab14bc3d387a300223e441de83f313c90a0e4ed82c513c21e1c3c286ef0e06152c4f287e70dd20a0c5f943d187aa0acc1eb82c5075602544f183d113c2165c4ed85a113ca1c0c493877f0f0e0ee427c899d1732381430882e7091a3a8c26987808b43278470889df12560b745f983088b2f33d41e889e105660eac2c98597077a166642b89ae8b2f29b44ee906d133a0044279825785ce02544f18a1b1c0a24dc5e88d3904ad164e3f6892b0a950f464a982e313120f541e883d7012a278c316862b23b617144f2805b0faa24dc4d786ef0c8e0ee43d489db133a1a440df45918c66276c0118b0e8b1b06a462545719e961a0a0bbc177033d0a364d7809513c60a341778ea28ad314c486640ff95060c9c07f45518b8a13c2281c65106061f5a247c5e70fd61fbc1d583fd13c21d245ff89dc86b302544f1834b12e60cfc4ce833906b23c641f94413913a36a21acc339012a278c1a48989067e26741a58973139a104c4f0805b1b4638147678359135e0abc1dc8c0113ba123c3eb870313b62e1c3a482d501f23f9477e44ff854e19ea247c3890fa63bfc786441390ca0ee41f9c05b135d0df61718c9086b31f641828b5683c30df4426412d8ba607240f0831b12e601042ac8a2313c21034376812d13b61f5c4df86ef1629078608685d30ba21f5c1f9827f0ab20d6418080c710720d546c4871307fe07821f9c5d30ba2154c18682eb05da1f5c13f8359051e20e41a083f31bce15b40c180ec84ef24dc4e69199209237445ab82b705fe1eec1fb82238c7a0d7a0f0c6cf212906fe4ee82e703c202544f182e71d46184449b848f03f206fc19683591a4e104a0dfc48f012a278c0df898905ce3a8c30889370eb60a045518a950f6a09dc1d5822312e60ff44f08ecf09db1ac43c2448f812a278c1738ea30c2224dc59e8a4904af0c9c1968319051e0d6441e8dd10faa349c26c8bc301dd06fe1738ea30c2224dc02d882103ea2f5c524832d10be0d6412b8d27037e104a234ca13137d00a620b864b00521eea21dc8af17e110ce163875910fa1f541cc443194c60c866e8878084ef0c843f78a95064e0a3c6e8868284470b9c0668f570aae0444111827688130efc1f543858d2a114c0828103084a1a94205436383ba1a5c7bb4361832e3b6201ac2670021007e01a801e86b714f452d433b800a0cea1acc5d1055d0d562e985d10f7616843eb42778ba617442ac830f061a35b40da839503673ba415b4041812a278c06685590696155c2e985d11c0a0abc42481b316fe0d143db840f082e0fcc4df89db04ee010475742778fa22ec482b8695111627345968e7b1a660cb20d9c09513c603342ab8559081a1f440e481b3081e105c1f983f707f226fc4ed82fd0fae1bbc33586951762415a0d9c0cd0aae174c2e8834b1c0a0adc4488853055e21241478277061a288c0d9834084ef03341a585570ba617442ac82fd0f7635b40da827708410d161a580cd16fe030c18982eb06820e54147412d819a02544f1834b014a155c2ac840f0ba61fd41aa812d0f6e06d41868395055e0adc424885304ef076c0d7caf31b82402a096c5d3012a278c1a587bb03660bf41768341004300843eb40a5812a278c066835513b60d2c3da87b90a7e150474e8c3d061e0e5409689e1014a10640d787130d5226220d7c1c9081a106433582b700ae1bbc38b835f114e277c0d886d70db613fc763412d819a02544f1834b0f720c3c0e48e9d072a30f42a0853f0f6a0d544ed8ecf014a1c4c15782b7081a15344c4835f0faa06bc377866b0d2e277433c867708d204b421d40a5812a278c1a580cd0ab215743dc853f0a823a742e285d10ba60c3c1c487d3072a1c4c15b898906be06bc1a280a50ba2174c157886b13120a3c3e8805b135e02544f182770a3e0a5c3bf87490ea2415c19388ef0c2226721a2c0cd012a278c1a5830f03920d544ed8465021a011c401870f05c61aa44ce8abb048a0c8c1a283ab0a5e0fac06a81a51dbd0d5620e85591792174c080434585c6033402d89af012a278c401834506aa276c20e8a6b0ab21f4c74e435585c6200c35487b30e5606a440e890308f231a40084345812a278c1a580cd17921574693855713b6106420787b50f723a743548c3d061e0e543d987b1056e1bbc38b874306be277c0d886d685eb0c6c29b89bf0a6a0ae489885c5137e2f2467c42b98dde1c6439489df1f2a276a150c34d1a250a364b989af068a45241d682ef01be1d5a12ec0cb07fa166a11cc2e71c31086e03d886e83cb127c2e385a683230d7463541878a6e3e4c75e414585c6321206ac8030d520b8c8e48f3680ef3a044c6405d863e1c72025c0cd12f100de2249146806b00d43df8077006e3084025805d0ffa165c89781ab06c2047c06a81451cda065c1f687a71f4505161b081ab0ffa21d476140d58b2e06ac1b0811f1d921ff4045852f1d863e8c31785110a2a10cc0b6840b127e080202ec04b0ffa00d401b8c2100ee1efc2d5805d01aa0d84764814502cb004429785fd1f7505160d580fd05b632441f6919502d6086c15c81c7020f006435b40d580ee00d401b8c210b2e2b9a02ec077028a012e03b836100ee01740258035006e) (ReplayFast.packedGroup 6 0x277c12b82f507d60b1411483d70dde194468487d507e71edc6b643d798221ea41bf869b13ba07d44ce902907a301b437342f580be278429b88030352069462580111a2201ac2578c9484af200c16d861b0b1a41fa11ac17b13ca017c4f082350a6a3fb41f94235871208d4377817b0fae279211ac38900be27840bd89e506b2200c3d487af05c60f7c16d89890fb2171431587d70bce22744e682350cbe276a11ac7ef0d4e1a444df89dd100a2fe46fb8abf087e1ed42a3818104f619e20bdccf90296017c4f081ef100608d412b817b0c2a1e8c1f54257846a017c4f0880302963e4c3f386ef0e322a744ef81a90c660fac1718e8f131108d602f89e1100602544f18389073e29c44d785350e5e1ebc1718dcb131107be40181ef14e2178429a872f0c560f7c3d741ef900605840bd8a9d0f4630ba0bdc53510063e4489887a7230905864018f930fce207454e405f8ef205ec0f789e502c2277c02f8367073e1f044ed86330de2152c11a865116761fac0e881d907a2388c52582a30995017e02f823583de27943fd817b012a278c19f8349069626744c489730466095a02fc9af0ef2000c14689af05d205844ef81ef13ca1fec3bc814b016a13242a582f513b6017c6a787eb07120e2c1c684f7083608d217ac1ef19e9017e4ef89db0c661bc459d830d00be19420b0c1ef13ca1fec3bc814b02c226bc36f82e9051a02d403380690bc21c943c587e7049a34541c48b050f362672146c33906a20d74146899c82c307bc4f287fb02f61de40a5839f1e9e47741c08bf30fce0ae450b85e7113a06a40b089cd07d62d94495835106ba47320f7c9371c0a0bd40bd814b10ae26bc65183d70dde1b9c3748267091203b43ec8389025b0e04036c26704c201b400884af1f1a07ba076c709051e22d441b8831055e0d642e287d3091e01e450d831f0bce17d429d8041025a25cc1858dfb1c420bac1a080ed1bea26fa247c32d09e61d3c54a801105aa0edc78189570b1625ca244c26704c202544f181730c2200444ce84af1f1a07bc74643d78fae1f5415987490e9e1d444ee85d1071202544f18779051e0c9c308899d11de0dfc4c481131e1a25cc18d804116f211ca159c7eb0fda174441182b285eb1de44ef86f30a9638146198ba51c222d641cb828305461744159c2af09f61df2141c6d70db218fc26684fd107612920bdc7790a3a05ec4f2828313be152c5f7428382f6279442b89af0566052c14187d707120bd485283d589d2291217ac51d02f627940a58857135e0acc1418787058a1f5c1c48ca30ef2019c17a808d0a56141c28489bf1236410c7868973014b029402042f5947630a400842b386b214744ee87490efa1bbc37989df0dce1ba428384dd04c2130c7f6806b002204cc0df902913390a0e37788e30dce1ba428384dd04c200447f68a3b00d505ee0bd899d05ce02544f1814b07ae25cc1418a1d0ff614743bc82f507d606a430f806b0fce1c9c39a89df0a96353c4ed42838ef214743fd82b30f820a0a159c7790a3a05ec1ea82d714e20f6415943d78ef214740bd83d5133a1fec0a581ab06ba02d41f484e909ba0e7c4d786e719fe277a1eac0950ff6052c36f839f0f820a0c847417b8ff614743bc814b02f6262436f839f0f820bd44ed828310ba0fac4ef81a91ff201aa0bdc17b02960d4405a8531008e0acc1a880b500d20b5c10487c11d56090205ac7fb14e222f41f381a901690ace3fd851d0ef2052c29484e909ba00440d286e707da152c67d417b8ff61de40a5835303562c041f488bd073e14a429884e909ba26bc4df800305ae0044373903313be08344ee865518ea27320a5c09513c6052c19c8359067e0d241a589e5133a26244b987fb0cfe06ac0bd89e10466095c28e852914e244c41f786ef058a1e1a119c7fb0bc62fcc2f083a50465095e0d5848f0c5505ee3fd82e30a5e41fc24481448297052c4f2817b04ae278429783bb07e5095e0bd851d012a278c0a589e507561de45368857135e1fb470887ef152a0ee41dd854b0ea2267429585070a520b9c69c8bd1137e246c19183290eae159c32285630f7611bc0dd83f7105105ee159814b02f6095c4f042b3812a278c0a589e50756200c4f08857135e38143f687ef07721d444ce82e71a722f443ab8563091a10c212bc9e50756215c4d78a950772095c4ce417b812a278c0a589e505660eac83f86ef0faa171449387ed0fde0ee42f3899d0c560b9c69c8bd1187e06ac499875682970acc1d5814b02f6278483f8f93153a29e440e417b82960eac0bd83d194da27743fd82350ef238443f789df0bce0ae45f991dd121e26bc36f8fbd0d1e2f4c106899c85731fec3f3862b0352285a11ac0670bc21f9c50b8e1113bd05ee3fd83ab14e20f342f0830882970acc1d5809513c60f4433f899d05ce0eec4d782b9071229c429a89e1061a2ff469c8a83152a2f440a5823502f50ae63fd82f507aa0ae44f042f58bc213a43f342b985ce1fec29b89bf05723e443f385c507ae27745198989028a0bd21ebc6910d3a276c4c481d71a690f563bc8a6d0a720f544ee43bb87762f921eac2e7064607ac343847f0d1d0f463fd80950a5e14ac28385090a5227844df8a711c22277c3e089db121e1b9c20e806b0dde3d540d489dd04760fba159c3d70f8202544f183d107aa27841eb851d0566))) (q (ReplayFast.packedGroup 6 0x310415787ed00be1d0c06a825713ca27840bd870313b61bcc4ef828d056601043858709012a005c7f680ed13ba1dac15a899d07661db40088173065a1fac166858b014903b606a89e100be1d0c53687eb0fb206141cb82af051e21ac076899d076613ec1938785149207d414b40ed81aa06140d5805f0e860c541a98f19216615244e680f9054e3f9433d4017812a08d412b89e502f601040d5805f01aa27841ac86f313be1d0c14682b30e121c2c03389370fb21fb4157838904ee03b42709123014a06fc4ce8353205242cc6128017200502963a1876b00220ad44ce83b3014909de06a89e10fb2017c15987430b16349c13b82d513ba286c3b5899d056b0d4c33740ed80be03544f0825713ca05ec37989df0e8608d402081ab0e161c2449b82af0c4e147428684dd224600443c28e0d014b3d4c16a4095846a095c4f2817b008206ac02f80d513c21bcc4ef8743051a0acc1b3870b0ba61fb43f58185014a02547f683e5058a0ad487280ec812b019c04a40a581aa278402f874304ae1fac4f287ed02f61c2c38485d3055e1f4c020835906a6267417383b3037e0c3427d82d50962154c2378468812b03544f087090e16174c14787d300be0d6437989df0e860a3415987ed0fd6061404a830d0a9e0d6418680c701820c2c0d5805f0f760d540e68341043e0fc431d865913ba005c80d91651f09025602f87430fda03544f0870b0e120abc44186f313be0a341b382e7133a0edc14c80ed0a1a1374337915a808302544f180d513c21c0c384870b12e60c6c02080a5126e14fc74e80570fa62254210855c85670eac1dd8a6d0ed62772146c59913c1095e11a809513c61fec12b81ab12e60a343f38389073e432c4d7428d812a278c12b81ab12e60d2c0ce85c50c3a0c6c2ab91991b2e043a12bc7fb046a03544f0805f04ae262436f839f0f821f9c4ed8bf310ba277c7fc90e90a260eea12bc7fb00be1d0c12b8bf3074a0b745e642578ff608d406a89e100be1d0c3f3862b073e147414687850fda0b147b942358dde05ec4f280d513c2017c3a182350352285c39989df13b621745ac8e110ee21dfc7a58185053a086c14b42358dde05ec4f287fb01aa278402f8743046a3e1c31542358ff603544f085e317e6285c8be8b4f13bd05ee06a89e100be1d0c3ea8e050fae0e5c15940d580be200c06a86ef0f1a08cc4f2817b0b8a08d4315881d034a312c39588d113b62f9c3eb865113ba3d5417e854d0f7508d62f38adf00bd08ce3c6878f10061cbc54e8a710bc606a41f5862b0582066428c801082f72f7c06ac17b0b8a03544df80cb046603544df805f0e862a045944233812a278c4c483490a6e25cc022831b163615743dc9199081a2dfc2c3849b03ae1a9c4ed417b8466277406a89bf0a6e200c866817b13ca032c4c4825712e60c6c11a425781aa26fc29b880300be1d0c2c38a810c4908d604a89e30692017c3a189cd233201f45ab8a570ba2174c06e8713068908ce06a89bf0a6e200c02f874311a20694540862a82f703544df80cb131214dc401817b0fce43341c4839f12e637b44d7417b81aa26fc06589890a6e200c2e28bf3074a0b843d986a70d36276c4ee863103ae02544f1834900be1d0c6db8b1b16ee25cc17d899c81ab03544ed825713ba18c40bd8b11131105ee06a817b13ca0f5c4ed880304661f9c1c4839f135e08d417483fd06360c3211ac0d502f6279440189db04661f9c1cf805f058210cc11a822b03320f1a119c5c5046638bc4b9423580be03540bd89e507ae276c40181a5079a371c3f3823513bd10ce06a817b13ca0f5c4ed880300be19fc3b1851913be08d43f383cd04550f5e401809513c60cfc1a4834b133a26244b98865035608cc33f917f0455095e02f809513c6234412b833f06920d2c4ce898912e60f04432425780be1d844ef80d502f627944ed8803046a1f9c8988389073e14d44d78ffd1a16262211ac5c517e609bc20e8b4d168e1a02115c803189a44c20bdc9db00be1d0c3f5817b13ba1d841eb417b8fda06143188f6311f60a0434140d581aa33d20a5c2e30455035606a89df1006017c3a1835902962774348895b02e606943f585e700b623844d783bd031218ac31687b30b8a0b8c3ea87d913121bfc1c48397055e0fa4424819f1c5625cc1a9858b133a120416a414b8c72017c3a18ac920fa19d421e87eb0fda0614153868281ab1914401877900be1d0c36187c11b8e27940d287eb0bce016c4d783bd031218ac2e287d907120e5c1ca843307d20fac26482e11f1601aa02fc14b00be27840bd89e5046a095c06a89df0e2e016c09689ae85eb14dc35387a881ab0bd424489dd0296017c4f0823504ae03544c4817b13ca016c247c7550c720a045eb8f231826061438e44898296017c4f0823504ae05ec4f288030d22256c3d487ab034a14d417083e900d6016c7c589ae85070a8c14142f582f627940a5805f13c2200c11a82570e5606a41f5879f0f460b6c37786c300b61f544d785c50c56179c60989dd06fe313c6228011183a143a12bc17b13ca276c12b89bf05ea0f5e2c889de85eb05ec4f2814b13b6016c4d7823505ea04b61bf8c11025a1b9a17ac14b00be278412b89bf046a200c3778c4b03520fac17186cb1311095e11a805f13c205ec4f283591006052c29b87391312075c02d8b85135e) (q (ReplayFast.packedGroup 6 0xf6c08481970c55094616d82bb0f5d05fe1cd826d113a071431583db1fcd05362dd85d7028e0942052c5130a0d008e0528023029a1f041c882f3100610cc37782e7036e05fc2dd85d71fda01ac17082510d221aa418e846903ea193419142519006319c3d983bb230905fe21982e7004602940a687c1072210f417986ef02fe0eac12885a712ae0d122d4c1410bc616f22d3c80303560f9c2d380110bc6197431585351fd9169e0d5880305b611e429a8e3721fe01cc52d831c87cf14bc2ed862a84a3008c219817f076a0ecc1d580a5029a1f041c882f3100610f43778389072e203419384f304a206ac30d83938cba0042128c80304a2004435d81a506ca0fa2128c2db07ce0d946ea86a482ff05343e0839102fe1fb20dbc8030866134c19e86a905c60d1463383bb07f9062631f86ae81571ed42a0853f0a0e127436e8e4d036e02aa0a6c023014a1bbc25786050b861952011c02304a20e42095c7fb073e1f9c5f982e11f221ecc63381890c3e02ce30d8010804714f40528367086610f4377802305e61c042e4814d08d21af4406883f0cbe04ac0d2895b016504ae21e8433014a0d9c29e802305e61c042e4814d08d21af4406883f0cbe1bbc362895b02e60bc41c983450b560d642f485a90b4e04ac3648efa8b57256c3e888bf0b550e4e3658393071d04f609e819a8b570ef44018fbb0b1614d431485ab0b811b2e2e4888b0d8f2c741ac46c5887a10cc1b3853d0b9202ce059831c8d8314dc5d646bd829a10cc26982e7090d05fe1798803004610f43778743003e1a444ad87ab0f5205cc17085350bba01ac0a4880c829b05341ac82f300461aa4052817f1baa2b5c00886bb8d52200c17181a51576240a0bfc2f300461aa405286ef10060b8c0658abb0aee3fb430d817f03523eb20a6c2f30bd205342f485c9163a0d143f983ab07f905362e4853d087a1b142d340a5814a0532108c33d068905361c8812780b605a2052c6b5100608440b48433087a1bbc35e831b075a02942e187e707120dc45fe86c702461fcc2f385bc814b0eb437e86fb0d760ddc1b8814d024e029414746bd8fa23f8235dc6c714291ad630282f31fc11abe320823e86e7016c1c842518f8214f421984c316cd04961b98371024e04943638251051e1fcc2f683268c9b0eac1f583e703560d920bfc803028a1aa4171877b008e15dc15f82448037006c3268afc810b0b8c0bf80848d4b1aa42bb87ab0582317a34fc1f521d9094e15182528cbf1a4432f4699893a141a346cb1b068916ce1dc837f1fce422c1f38c1d0b65197e5eb831c8cbb05041c046558ff2207a326c5f70ed23dc22fbc5f7097a0042325c7430fe5191e1a383448c470dd41b88125083518761ba86cd0b5d18564ea89d30de62762302c43d07ae1bc418d42f3887a1bcc1eb40b385e2296c17982b30165023e2e4853d011d180e074837a8c030ce4748912089ef0d2c2a9805b12fd031610980c489a313dc75b84d10d0513563bf84d50f0917ee134801085ab17cc3ba8bf885a31ed416a4297852e0b42059c7b901650d0e21f83428b730ee42dc42cd928e0b32139c6f304e5168656085a08bcb01948df459d8b3a18122e0c59d0bc912fe2ce84be898f167426340178b82005a2dec5bd002d17e6888801681a7034c00b44b7896e005a2dac5b5002d04d609a8016827704ec00b41418282005a2fbc603002d178e2fd80168bb717e400b45d98bee005a2ebc5db002d170e2ec80168b77175c00b44bb8976005a25ec601002d12b62568016896b12f400b4481896a005a00dc01b08b238fa16ac7b705a9083e26b820e849f0ba412743dd867e1202027c3dd009d16e61a990b28b5b446c1eb43af90060eba2b5c0670ad516ae0b78f8089233a241c841e58a7a07921a6c34d15e1085e10b84908b4341b43f8459b8ff63e62079c6a301e516661df8f7a856b19fc15a45978d46247a009c7fb0025164e26f865c8b231ab489242d380d20b4a2c6c8f70d1909a62c38fa680db09a40364567a20e0d622a9d0fb02d1153e663838e8a9743ac18d40f581ea11a2287c42510150036468800c8a1b1d0c37345078b72005a27ec5bb002d13e62e1801686af436400b43339b52227410480fd06ae0cca00fc01f1af9097600f825c89c3007c40a44d3803e2022108c01f0421133600f877280e7007c03944c3803e3722259c01f118512c600f9008895f007c57544a5803e45a2251c01f2121127e00f903a8913007c840423b803e08ea024c01f009111a600f8992887b007c4fd4365803e0d92219c01f134d0f5e00f89fe87a3007c3e14391803e280a1c7c01f13910d6600f89d686ab007c2cd4345803e25f218ec01f13e90c6e00f89ec85fb007c36042fb803e1af20bfc24506ba011a059c5a70b5a05fc0594037806e1a1216ac6350c6e1b42166c3d10dd10a6e18e88ce8443088414d4015802a271a11ec23d0721094e1c7825282d305a44dc42b38946127c3cb42ab9066227c1298ec70db10a3625982ed218d0a0e3da8e9884ef0bb41af4257863e1b3c1964235841a31c433f8bfe83fb0eac1dd8c7103d60c8a0dfcb35020105ee153871c81db036c2d840d587662aaa052c5dd14290256155828280bf1d24758843f158e19ec31e81fc80830c9c5d58524802f017c57080d513c2017c3a1825713ca05ec3858709012a) (ReplayFast.packedGroup 6 0x134c021859515d210cc00c852b067206ac241823d0a6202d40b6801101f6048406083610d46062c24b436189a6010c2ca8ae90866006429583390356120c11e8531016a05b400880fb024203048de880b03173acc67e416d8086022410582031e8646f40b686b680334484241823d09a6010c2ca8ae903560ce40c5801901120b5c10582031e860fb44d086b70ff63d7c0b6c44b0a1d0066021859515d206ac00c8197113a3d0a00cc595008606ac09080191c4205b4030893f043901862ca81ab0086025c103844d00c23d0a0c5c595008606ac0908ae9080a268435180970316126c7a1849306c205b427585c1038910162ca80430356048423f82dd09263d7c35686210932091c24d806b03ba101406844938ff62fcc317447f84920fb435687fb1ebd08f62ca833909a6010c0d5812115d206547a18097134211fc2bc84990926006435685fd113a3d7c55382d70ff6414411e457989a60ce4298852b00220b5c553823d8492090435682911ebe1fec11e40198b2a010c7108499092605b4356801915f111fe26980430b2a0ce40d58ae9032a3d0c04b89a10896113c2bc86b700222a9c16b90350492077423f8bbb1ebd120e89084d3110a2ca42418841084d145e3fc82e31d961cbc54e8a710321144e09d801689670cfc14244af93e61bcc4fb4409869203d21edc3bb07010f2e01186b486e7172c2aa436f8b86141a17dc53d0a0d0aee2e28ebb0b850ab68a982ac84db161419b8215113905fe06985bc82df0dfc0b4412580d201942e040a58d22209a011c1251006008c37780a502de1f9c1c8817f0c5614bc33f83e906720d4c302417f814a1bbc0b781ab02fe05a440187e706e505be2e2816f0b8614f413681ab0d1909b60b78bf305c2170c29e8023014a200c21e83eb077219fc0b4836f063a06e631c8caa82df171405281251006008c37784af02de0dbc348895b0cfe06945c583e906a60d1436381a50d22200c47b810515fa2fec57f81e30cd505be25780a51006008c377816f071e06e413682bb0f6615dc30f840885770b8c1708c21038a2dec2d3426d8d5230845bd834504da0b840e28f1d072109b63548469071e30845bd83450076200c066834706e605a41dc83eb033a04520dcc43d063a18e41ac81b904da1d0c563426d9006344446b81c58b76175c03541b9900614d4297861f0cfe0fac170806b11ae175a0b7c4af024a200c37785370d4e0bd43d982db02de0d643bb86ef019614dc2e28517042e10345ae416f8d4e200c29b87b305b6032c594804505ea161c0dc40a5824a200c01186ef038a02948e384af02de14dc35385870f660f7c316416fa38e0e440b7839b024d05be0b7826d18422dec1a291c7072201ac78e85ba84db36a41a886a90196052c0238c3100d5029601181c5024a200c37780a5057609b447b8827078206940828e3d0c562fec57e853503c63852136c2bb038a049440180230dde0bec1368da906a20b8c1dfc0cb008e0b642bb42fb877e0f2c2bb42ad855a0042136c1c50046332c0bf826c857702940e2838900461aa4353846918422dec1a2817f1bda05a2136c169068a11a41c48dec814b008c0e2812510061bbc257831b14e208ac29a81a503560f341ed83df0c4a0d140f787b30b0e0334468838f05f6011c4a18d3b1faa14f412080a51dbd071609288030dde09b429781c50576129431584af079a0f7c5388abd03de43dc28984f0838b1bbc136808b038a0d640b7836f063a007c30484b3238e12ba304c52f1006319c3d482e305c2145c03585bb09d617a410b85ab96de0e3a259c6a7070f2b1c1c7436f8a5e200c37787671f261ea434884ae838b10f42618639038a0c72136c125004610f4377826d098618e4319863f0c820c741b785c51fc60d6438086ff047e2d5a1b7c6911006256c0d28bed096509b61ac853b04d90aee401862b094a0f7c5d6426d86b204940118cab02d23fb4136834516d605fa136c53510060ad40d58ae5063a18ac1c788d70b750496011843d0dde09b4257831b0df61bf41c383590a7614641c4839f02d20ba415d812500222fb47bf834506722c62092c5e709e6176c311812506de187228cc8030fce2fcc30686091f260b8428c867f07d50e1e401889d077e0b6c15d8f9d0fcd0aee1df82db0dca0d14066880307120e7c53881690a6a0aec8448d5284db1f04011839104da1a9c348831d0d5211a42d583870bb20efc16d86e5068a0d1c76e8605868a05fc7188168870f0e3c2f383868b570e3c2f3889d070f2dbc1ac426d80461bbc40184ad0cfe0e44136838700220b6c37287b30c1205fc09344ad8a5e14643d44387863a200c2f185ff200a0d6417a88d7071d09b64ad86490112064c0cb8bfb1efe28ac5f6833904a31ae40b4418d8a5e20720bfc80300461bbc1dc8655095e16ac0bf865d20520dfc09d818d00d60b8412c856f00221464052418d877205fc1bf865d100614d412880110bb612b4283417f8772200c7f6853502fe0e1c0a0818d0b7e17641368507057612b4008418d8a6a200c198833707b20f6c15d818d0c55052e401814a8b571bbc32a85a7872215d678e834485770b6c15f87ae84db3fb429a83b910063f9c19b83db1c6e15d431541c58d22256a0c6c53515761ebc68386910eed05fe7f6853507360ee4401825104da05fc0e2818d066e))))) (q (q (q (ReplayFast.packedGroup 6 0x10c181830502420044083816b183d00e601c801909a60ce419e83110e521cac1c883450dde0c240d382e30dde0f941ce830686230f5c00c833d068a00e4269833903560c4400882d706ea0f941d5832486eb1f043778c0b07210c963f687430e922b0418e43118f820e443778c0b09a6006401c833d068a0f5c3e08391062206ac19c8c57064a398403584e1236213a467f8b5902d2179c32e862700c6162c1ac43258672006419e83450356134c01c87c107220c4404483250b1622741828fd102a10d8632e8168864b0d6419283ad147605a2192c7ef1da6179c2eb81350b790c46377830987760c1e7548168860b03ec181c58f18e50be62748538852b0b7414a8c84848f010c0468097089e163c8998499058a14743c1403980320cfc01c423d8976141a0f3c0430d5a14ac2ca8c5b194a30d2032c7d71d9e1dfc50d82790d6100e603281e71cc2021c00c833d068a06ac2698339047a01a416e80390fd908f673084e10e66079c00c833d068a06ac1eb806b236214a42718f690c4e162c1eb835900c6141a033ce05051d01960f386ef00ce01943e0823d0e7904b68ea8cf10bae176c25d812c847b1f041c88b6d038d08de34b845b1149082e1d3819083cf0064269833905c61aa40be833d075e0d120bec33f003104b627e813b02d100e61d583ad07ca3fb40b44019886605f44d484d3007200644d282e322420ce444288031922052c1d58fed0fda1d0c3bd86ef064900660968019086600e489084d31c221fb43f784e10e861d242f389a10d2e079c2b385e9006e243c0e2850683cf1a5c2c590252082081c591417d8f8200e2096c0390f8210cc4d483ab2242134c19c81ab025a016c4cb817d18ae0f9416b8b590fd60c7c27087430e9e1c740b98011011e071e0e281bd897606b62ed850682fb26a43bc83891fda1f5c37790d71dea12045c4412d9352381402d818509a6087c0968e0d052e0edc41b8868825b1fa44d4805b132e06142f38433224206ac1d580190a9e1de419c877f0f0a1bbc86b851f0e3a0a64153812d07ca0e247f687d90b8a3bd4026412d8a3a26a402d8997086644840d580190a9e00e4269817d025a268433d8435087e159c2c5857a825b1a5c096417d87120f845af87d8825b30440be80110ed604b20bec1d5016e047432e40b78b163ca201cc0190a9e10cc89083390a9600e40d68e25035606f41d583e907ca1fec16289a90e06071c05b87e90efd02de4d487030f0e148411e831f060a0c0c17c83970a921944147817d03021ed405b85de837b10cc89081ab035a389401c84d3037a1fec64282c505ba2fcc3f386ef0f0e147418441bd8fde179c21981ad1c4a152c4d48703237a00e48908e1109c206f40b985f30ace3aa42c58a31132e15ec2bf86b708b60eec60841bd886606b471280190a9e152c4d48703038e134c10f81bc838f076469141bd8fda1d4454a832710d20cb438182970f0e148415783970fad06b62199121067200e41be84d2812b061404a83b6809b120428340398866152c89084d3071200e402689a50d3a26843188885035601444d48e79100606ac54685e70f4a18ac2c5852f1d660eec8d04051900629c41d3839f153a471c29a90bd204240e4115404d8ef20e242a5804d14e20e941cf91c717d6265c02880190a9e3acc69d8689060e0c42028c7fb086644840d5801909a6162c24991e10c5214a400885e705ae2a34300404d8a960e2411e40398866152c02680391c4a46f41cf8beb238e268431881ad0ace1fec02841ad8f76157c7594051886644840d5858b0c52179c5c340398a9600642a784332242134c19c82e300a2145c1d2851d013a00e41e4405189a60b8c2199121135222140d58803001e0eec0b6404d886644840d5854b0866134c19c804d05ae082c1218fd5020201443004101811202347e6405189a60b5c044808d07121fec1e789a91e7e2d0c270404d871210cc2a5804d0ff6200c4d48c091c49013602680390032153c219854b09a6014444282e3001e0eac0088199020218ac28e83c882033c9c8e24051886638941c4854b047a0064219854b1c4a013489084d314e20e941cf805103ce06f41358567035a180411b8100835b0eac1e38e111da60664270814f89020dba080c4331c4a0064269833904860b1408084e123463c22080c0590dd632d43454051873e265c5f580190a9e10cc712838909a606b4103831103920c1c0ec81c7049a0dd420e8d3b00a2053c080404d89a60ce48cb804f009a0b8c1ef8246862300642a784110622033c0638d230682073a123c54b071210cc712823d073e265c5f58a71003244848e381bd0ace3acc123862b09ba13a41b785e91912143473b42478032153c2f38d3b0f761fbc75880c708a2111a08fc11f19e618a20dec89d0b1606f211ecc091351041e49f8106843b12ec373401988660064890418b884e1acc17182bf22661d9c079416d80b6265a030c6b305c6023429688a32265006621980190a56120c11e84d30086165457481ab067201840b6809701f6268400882d708fd05b603084330906134c19c823d003214c405a8595008606ac0908ae902da3a2c8de86ad0a1e091c0ee80b882db134c02185950ace101c574406189a60ce42198483047a006429880b50a56010c2ca8ae9035605b400880fb03160184231821c8317) (q (ReplayFast.packedGroup 6 0xa4443387930485042e25a86e680c3005c01c821109a60ce403081078d3a0b8c1fe8fa5075e234421b85ff1dc501860be8019003e018413540f380a20ff2030c17d09a600e4108806107220e7c1d4406182fa0c7400b802309c200e403081b70635018631c8502809f134c00b82e302fa00e41088019067203cc359818b084e013c8998f330f5a43c4101916300c214cc0838fd50dd2007c50a816e820f1acc2c8806b034e041a027c1a10609005e0be821109a6005c1ea81950946025c1ac86a302160f2c270839107ae010c19c806303221f542f385c5035616541e48629093e3d0c027865c832b05f40858087079613841eb821109a6005c00c83390d5a1644021819506b2018c0d585950c4202e462d8f4300d60c74736816b19e20d820cac1ab048e041a085c17d07aa0e4410884d3002e010c01c8339032a179c0f385c50216172423181ab0b2a23fc80785bc8217079c2e281950bce05f41ea821109a6005c251809706b217a447f810b0b79079e0be83d507220f5c233801702fa00e4108801909a60ce405c83d706720c743a48a1502d21ab42c8804303561654310846300d647540f3810706b106560be83d7002e0844269831702fa0f541c8821109a6005c0218019067206ac2ca88ff1e8606540cb83070b8a43d431385310612128c351804f18ae01ac2e48ba702e205a2184c017042205f41ea839107ae00e400c84d3067202e418e85c919e2118c0b44307802e0844269833902fa0f541c883d706121c0c18d80b9060d0c260be830907ab08442698017007200ba18bc097060f2e1c18e426b942a05a2017c7fb0752471c866853114e1005e01c821109a600bc18b83a914e20e7c00b826b060e1f042c9842e84d705f4269821100720ea41cf8169002e11fc2c583590bd206ac3fd91c714e200641d68339060e09ac315864b07a909ae2c581ab0ff60ea48e38a71073e0e941d3860f09e214442ce80890332065c1f6848304d6192c3c54483927e314c41a447f842200e40d587fb09a60ea48e38a71073e0e941d383390c52124c26e8529060e448c7e28011127e065c08d430789c21f04183401789a6084401c83a9073e0e9453891c70fa205f43e08fe30962005c1e584c30c9d005e10e84811f8a005c2838193147110b613090e9077616d4216439387760e4a1b1c4bb0775086e77d821a862f05f418e802f00320c5c1cf816919e20f5a18bc4d3042200e41d4802e860f00641738c770a95086e60b86770cea07ec388402f82fa0e441eb801900720844269821b0e86021c3a4831d03ba152c017858b06c60c1c8878168860f162c4718292805f0e441eb870306b200bc20283068623162c14941dd8d2e1b9c4af866b03ba21fc23f803684370c5c0be839107ae086c702821102fa0e4401c801909a60ce450d8a1502d2174418884110ba60aba188c5d1043e13b42e7877d08c60f2a10dc17d07220f5c00c84d3043e152c381877d07221c0c1c7851f0622086a208ca1b0fd613ec3f6421b8efe286c3f68297076a086a188c3910e060764188431782fa0e441c783d708220c5c233cb990a950c5e0be83d709360064108803909a60ce424b8483062e14f4233867a89070c7434b8482892f05f41c8849707ad126e0be8019072228540b482110072134c19c8463092f2e94270441182fa00641c8821107ae00e426983390821081e0ee82070485120e18e8a1502d2118c24b84830fd5125e0ee8207214111fe2c5889d08fd120e2f385e906b2162c23fc0b71645104650a8169043e1df41e587030636118c50d87eb0bde17b420842dd85ba0e6c13090be88c706ac0e383bb089a0e6c62b444d8356071421584811fda05c4035442ba24600442f18506838f12ec2f281c688231df4385807b105d101e03c85f4880b238c4a386e7097612d424083bb00220f967f681d487c31d443ff421d8ed608721e7cb6d0faa17642e2857b0a0e189c22d9142852b0a5437340ff9cf603fa1e4c043012e16547368f42817306ac2ca80b881e703cc045806087531fec64287e705ba2fca18bc3170fd90b363738613052b12040354293913a3be2125c1411b8e0b320c8cb5909c104061ea8492813b1fec2e187e680e739ec5fb832c8073006419f809d09a608440c8820b07220ce401c82e30a96200c0d583fd19220a54793810100e6092c1d483bb0aaa17241f3424b84220ce4269819105c6082c6488391073a049a080c2e319223c9c40183fd03561bbc71b87a10c5e3fb40cc879d078e04047aa831c813b0ce4269821100720644171809d0961082e1718a9d0ff2082a04ec0430d660274149824a84230064890821086c717f42154191807206440be854b0dde0d8c3da83758962193a090c1ab0b160484181436382fa00e40c8838f0a961bbc258836282431c9c0904363a226348a19ecec5064a2d9475f85e71ac2141a192c0eb01d21332188c4b10cad0c263ea83908323134c021817d00720ce42ca8303023e0c24251411f83561fec50b805903221f7c58182d7113a047a181c1ab06061cda184c097008606ac2ca88ff1e8639b40cb83091e4e315c8a643098d4618a4313804f0a62315c3a043038ff60a5439d84e9092505c609d8f4102e2034425a801682432fcc3fd84930ad613a4035403980320cfc01c40b98086316c63983630172113428741078b1e) (ReplayFast.packedGroup 6 0x1bbc1f189d30a7610ec0a7c2e717ee362450d8b4d0c6a0ca444d835f1ba603a4672403f80de005c4f589a520f627541738d4d13f200fc0a74159873e0ef43f383810266285a01fc5e905ce11943fd803f00161eec1cf84eb062e18d42f5820f0fce0b4414386ef03b20fcc32b414f93d60a1401f89b68247178c0a785bd226204d450b403f88ca32ac5e5914901ae03a44bd845111fe20644358991007e075c67b8da480df01bc0ac81e102462fac00581d1133e2a244e741d1802e0844759899b1332047465586cf03a20f82108cba7142a2f4c69c85e707c232d417d838a8247005c7fb86c306ce048c50d852d139e27040398ed3041e23b410841239d66266c08e8ed30d9e1d44091452d94360b9c69c832d0a7a0e2e3dd8451041e26f40638d3a841f03a475f41e1802e0a145f5800b15060784759899b133236243678eb1065a267c0e8c017169a34ec31a81d083c32e9c5e985e7196a141a0acc01713d6269483d89d5138e0b9c20e8ec516ba15645438159018e083c0d085e90bd62f542288791065906863e882850d4226dc0ec838b061501be00b84cd0a5a078429e84eb0a521eec68f8063034217a44f4806f134514b600b84cd0a5a11f464482430bce002c2838cb517a514b63fd839f0fce1bbc1f189e91346274c4e2853b17ee3b1469d8b0f1c8a286c19480c70c6a0d7a1f1cb591c22179c1d5850707c63312266c9eb13f2269483d84cc83c31fbc2f48f1113a5044601d834d0222067c06e81e089bf000c89c89b11eba2eba11cc4df097d029e0538d270fb503be1bd8839065a03bc11c422399a2088c3dd452994520b9c18089a2814f14f4053451f8e8620b228bccab02d10c0627687710c662d3423987bb05da1be42ac830120c5029e2ab80a71b3d039e2d280e689db2d1c27645139b0a144a072c0e5064d14460ec823e8a1f031c107450d9a76031c228450591ee2c3c1c745039c8a0c5c20b44fd83ae14f43198d4d05d60bb43b8865309d61be2278cb5d0b8a32b43f342b38ea614f43dd8b4d0ee213ac27882ed16660acc4198e4d148113ee4e7906b1ced13c6275831709db1dc414744eb8a7a172c84944178b8a2fcc15d855504de105c11f44e98dde2a74328864f0292146a241ccab13590f0e24185c3153a1f8409d8d67078616f2270c74305ea437a26ec7f70b86176412385bd162e024421385850b16337a269c53d099b18cc5b3449f8b1a26644cf89a3083a18cc29e85590ca60c04527449b9332235c4cd44978b8e08fa241c5c30b5111fe75b871a879314c421483c8885f260c199896c87f70fec4bb417b830a05ea213c5d90af50e8e1d1842f084d119e54d8d57085f1db444e442787461a4c54d43fb866626321d1c4531b8a0e8a1b7c53d19550b16162872706dd0f563519192837706ec0ff437589aa0dd20e7c32d064e0abc0e7841f1ea90f2624084f08787176c00843af88a628fc1d1c89d14250e864fc907b1ec226da1c9c77d16762a8c20f882a86fb18d411f42039c8a1dc410143798d4214121b7c5c3048e0b142ec85bd047a12d41d0826102820044069837f0582440a184ce5706890c1e50b8a2d18220e041bf813301061b84133801108ae1a1411d8c0105f90a461078414850b170c14882850bc6176c8ee829500220e8c09d8d66860b04ec03542858eda1dac1b781e78bc60042091c7430e921d3c3f483e1064e2a444308379024626c44d689ab20ea0c1a091c3ab0d860c1409189c1137a0c5c14281e716c9048e29e8ca311da048c373849d196a16bc18480a71a75048e3618a17145a0e040918083202616ba1bcc99f133626647598307883a34ec64d8d81039e0c1a1bac71b0f090a462e1836f23ba0a421b7c76d0ed60d8600881410b790c5e29e8d028613279c6df868f041a0bf2183c451161d0a5650b8294860b477414885e30bb6004413383c30e590b7e19187bb159e426c10f82fc858b1764148429b88a20f82148c5c306de120425a8fe900d605fc09d8f4084ef0a6c3af426b88a21eea129c35b190e1274123c5d906dd0746063837a802b07443dd801514a60c0469d41d18ca207640e88f4504062c3c4e2420396b238443a38f4b030a080a121c999134a1f8c4d1424185d609da002c00507f6167a110c9871fea377a108c8610cd1080e1298a4a83cf037433441b79da627520d6c4b70359069e16282a103d63f9c45883d90ab506860c28b828323012c2ac4039807210ca0c5c6c30796062c18e87c10636064434d81959f2a0e3a0c8c6c30f8206445f987310fee35fa0c8c53700a1062e5f987310fee062c29b82df08d21f0418d86c307962e3a0bec31d02fa062e3e0831b0d860f2c31c837482fb0c7436183cb002611a43e08b8f063505be5b3843282131b3c38e410784420c8a030c3b904260cbc19b8353021101461e5843d071e3e5418d404f8482090c35980468033238c1c9401782fa005c19c84d304220df40d5801907fa01441c8818b100616ec82a83e7077500e67b78168803305f403081690032005c0be80390422134c19c837d07fa06dc1bc83bb20be130a00cc17d0032013c1ac854316cd01860be804f06b22a2400c404f809e134c00b82e302fa00e4108833900c2001c1c8810706fa05bc83f853503173fb4093416f8b160ff41be82e31b8e1d8c21b85ff077a05442c18fbb20aa))) (q (ReplayFast.packedGroup 6 0xdac265403f803a00543fd89f9007e430406780a10f7214f429f8b4d0b8617645a3877108e6122c11f84ed1b6a02aa067c34b081225ec0d58d3f082500fe4fc87d1014214f42ec8da9142625ec4e380cd168e1dc45e48e9d02b61a8200ec01d17ce430401f80cf133e279c4f48f23182619d433181850a02039a067c01d007e005400b80cf0f72159451e83ab030a068429e81490b8603a416889a283430e7c29e8247013a0dfc1448cc4819f00745f391a1003a2f9c01f836704062d9c4d1403f803a43045f3801513d626944fc801705ce02bc01f8efb169a076429e853f168e0d04245823f051e170c2ec80ab071a16b200ec0cf002e00744cf8a291a4227a423e8a150fda2d641d983b5034217b4275832d10f6074429e8cd305e20dea0e8c7d1018e37ec186827d073106861cf85c307c6027200ec0cf002e005400e87b9005232242f3853d1426090c0748fd6805314f40d0401d819e005c00a802917d635344d189b50c2203a47fb801c8053033c00a836703423fdc18b820309d6268c00b85290c22286c3dd832d064e0ca42288415005237ea0d0c39f0ff6170c12385d9013a0b4450986ef09c627145358d610095007664485e702922a0c194801d075a2f2c50a885905de035c3a18a9b05bd00764d191a3003a1d1c1c94149936a265c3a386f10fc6286c1c940cf802a27ac4d289f9002e0b9c01f853d0a7e176450989c7083a2d345a3877108e61a0411f84ed02b616b201fcd4d13d5005601f80150ff6033c0a481a1001607444e789e723aa08420e8c03f002a033c3fd8149001606841358a8303a2000c655834b0b3218c43cc89771cf61b3c5f6832d002211440a780c70bd234ec259426b8a7a08462e18123029e07860018599002107460e88799195507465418eb10d9e0cb41358caa83431fec067814913d641ec4f98631195626da0a7c5c3037905261cf83b911ba02f47cb8c1106a60d4413382191171033e0678149139e279c3a491d5223e170c0a74149819e005c0a487b91d6614f407485c320ea053e1cf809d142e04ec2894149819e005c0a7899b0f322744143907319e2239c3a48a51135a2ddc1cf809d0dde285c73f81490d61053e0678017029e068414391d51341053e3188e7b1342286c0a7850d00e506863e88cab11ce002c1cf809d0dde285c3278651029207641bc40cf93d6269483d806f9c9227ca01fc015007e01bc5f387fb019e273c27d89e90a7632ac2e181e11361033e3fd80cf0a7614f44e985c305a1033e655820313e226d455883b911ba02f40f58353117101be4f5907b014100fe00a8be7099a472c108806f0b86084417d82e71cb9005601f87fb0342033c19c80bd002a074414289cf0bd210245468bfe850b002c29e840919562ffc81583ab01ae1fbc3f681290bde0a6a0e8c33913aa17a4204820d17fe0f046ec85a2802b06840e8803f019e0a143fd81a10a7a00542e290611c8a107c20b4285850a27aa067c1a10a7a00fc06782e5139e298c1d042e58a7a1fec1c58ff71c8a0e8418b84eb07aa000c4d688dd017a0d4c20b85bf05c90f561a888ef07aa40ac00589bd01ae32ac20e812907e7177c20a43a1862a17a43678ed3063e0eac38e8bff00050e2e29e89d50a060c5c2758ebf01ae40ac4c881d71bf60b944db8cab19ee177c14742e5a0561fec1cf83b91ff21f9c87e82e5052330bc50b40cf834207440d0853d007e028414885c517e6155c693906104de033a050c9f9014217146a68b4906a62c6c4bd41a1807e06841c583a109b50e2e2e18123071610221d0c7fb007e06842e1828505f60052142c7fb067202f41d041a18b8600fc0d084db050a048c1f989b089b727ac2e187fb1a4227a43f683ab03c210ee5ff84de8343170c01f81a1050a048c00583f380060e2e1a8820d20562ffc2cc85a30cfe42b411e41a1807e06842e1829105f741dc168cb5909de179c34c4291807e1fec00ac09f1a9a057400a89d282bb35342cb84df131e02f40ae83530095027e3db82e9040626d41cf88ef0fce027c4c742038de2080a00ac0151a9a1eec4e2841d16c234ec5438c9b018e177c14840158f6e0ba400a41a18b8641ec4ea80a113f20a144db82e9169a1eec68d86350342271c2cb899103ae33dc1878dfb0e9a1be411f84db1a11068614289b71a360ba420e8b5d150e156428781a081431fec3198d4d16920ba41a889b713220e7c050403f807e170c29e8bf30b8a0bec4d2899f04222d84168899885f709bc03782fb139e17a47698ba707563fe44d842fb802e0a1c4ea8d2716ae2d74067c0cf169a1be2037c06f03a327ac4f48063139d01be00b828709a627e201fc1d1007e01bc23280170cda0b444cf89cf14522fdc17d8285187239ec7d48a1b10e2374a17dc99f1362447c1d680030e861a8c56742d1802e0b447fb853d050e266c08e86cf1da630e43a187510e3a10d439f8002850f14f47fb8a1b05ce184414387ba85a3005c1428beb00162a0c0748eb3133639ec6c486cf050f0cb4135c451018e0a0c6fd40e9950634e41d68ba7142a2f2c3ab83e101d2158c13541d1807e01bc232866d0ff6074469089e9139e11f473b81e1873e0f8c3f341d1802e08440e8853d05ce0782108c9a31d66468c3198cab0405074600b81d117d6078483a85610f1107863dd8d1f1d62053a0e8c39f0fce) (q (ReplayFast.packedGroup 6 0xea416b90bd05f21f7c56a83c681fb29c42db84c907e5039e00084330072039c07e84c302033ea41ac40fd868a10cc00b803906b207040458035229205a2073c00100870d641a284b1150d00e63e08039008606ac105835d0b16166c71b91308087040401c801301ce0b8c3fc804306a203f40e781d90b86091c2de80910b0a16640f08faf031a00420ecc04301fa039c01c81010ff20b8c1a881cf03a216640ec801103de14bc7c98161079a18aa0ecc7f906a2078411981d905d2154a0f0c39f0b65076629e835117ce07644f389e9166632ac0f58fe71361076629e801301560c5c29e8b4d1956105c15986551365074629e8e5c8087039c01c801302022f9c26e853d03a21eec37782e70085074629e87bb14522fac32a85c50576155420e827482fb05f421e41018072004c07382e302be040426e415f8e320b8c3fc83510b32073c6e380110a5e057a0e7c1a507820fb2080c7190ff2033c0808dc702be1b9c29a852f097e02448988af50c321602080c08b006a2fac52740cf802e1ed43db80cf019a0c3415d8c0c810b1a740428ca681cf00e4171869d0026039c00b80b50ff2375456b889d0022069418881210202267c4ba80cd037e002c1d682bb045608cc34381eb194d06fe1cf81b387760faa042cf5703d6021209ac53d1636172c2e38f5712ae09f40d94121834a170c2de822b026a2a72080c53d02022f5424f41018c6602aa073c3511112011c58440858392021205ac7f90ec21c643a540398f8200e405a81bf01ce1fec0d581210b160ea48f08a71074a318c08041bf800200e405a80e7005212c429e8308816b00e4000831b016a0ccc2cc8345019a01d41c78d3b0a7a170c091814f002101d62c38074816b000418d831d0c6200e42198bd5010100e605a8001087a0c6c1eb80391f8e06fa01cc0b5000210f4043831b07ae00e40dfc7e3071d00e62c3809708a6284c1d785810bce22742fe8cdf086e35a401c40b5800210f418d83d7037e1f8c1c78587016906fe000831d087a0f2c1eb843305ce094a0ddc4190ab906c61a58e388347171479541a1885a12ec2f241918cfe19ba0aec3b91f2d056e1a5897882b3346c18040e98bee03a20a4c8ab12f1047e078871c81d308f41b04043933e25ac5e08998805f0d74021802f023e0c0a03ac0750bf502d607e83510ff603a431285e1016a3d2433f40fd8b322272074c3510a5614c433f80b4819f25dc4ba8e4912d502e601a876b0a56477424940358ff60eec7fc8f9717e600d2041c17508ba190a037c329065a0d7c15785c71a4d00fe1ae80b880031f04000401d9c1a0a9c150401585d217a4655854509d633dc0f2864109ca0abc33984a10da6111c1bb4001802a007401f800113d6279c3a487ed00de04e404189750a7a13ac6ba80cd1636395c15d84d7014226c417484f5083501be4f589e7170e1d243f68185002e28a44cf80811fee334450d8cf1182e13ac196887b03a20dea000c03f002a007403780830a7a020c18b8e45082e028400582e91956000431883fb019a0a0c1a58b7e81431fec1cf83b9017a3e5c3f3835102260a42041c5c3058a048c0a781e1001500d60ac803480df1fec00b80810a7a0c5c0378ff7169a13ac20b80830c62268450d8611065a335c22881d91bf501be03789a481031fec2e182470bb2053c2de8481096a358466f847a807f005400e87fb005200fc29e8081027208d41d1897505fa000c06688d913620aec050408193d600a433680171452267c7fb87bb143618441948859013e26c41cf81fd06fe3fe41338bf3113a284c040409f800206ec4b340818ff60e7c0ac81fd0fce285c39281a9013d00fe00a801d00521fec01f823507460bf446c853d062e020422d82ad06722d340018417001602861cf83070fcd02063e5869304d900fe014866d0abe1fec00b803f0a7a0c5c5a684eb082e020c3db86350142002c541800300020204067899901cf1a8c44540cf883a34ec20a80c70bbd02064b38081034502863fd839f02b21f9c6318a170e4a06a40508a131aae2274158847881431fec1cf87e7142e06a43928159005214f400b856b0b16027c0fe899919b625aa04fcc63073e30447a788bd202e08ea041c7bb17d60bb41cf87e70dde194428d864e81032f2c06d80ac807f00a429e89a505ce005c5a68317082e00fc5e8832301ae07ac23389c7083a156406080cd12f606ac2c5871f023100fe4d287fb07560eb44db839f06fe05641c087e71822099c50b889d1462020a014c5c3048e17640a78481142614e453882b8803b007418a80150abe00a44f58d2113d200fc5f389e70cea2e1c28086631c220a9c0c2871d06de1a0a01fc02913d627a4690801d002a38445ac84db075617b4275843b16b238440c2831506ce23bc78d871d131625d470682a70dee0a841ba4029803a005401f802917ce020429e910d147a170c2ec83ab030a0b446d481a113e225e40058a511f120a041a58b35039d020686080a113e232ac1b689b503d60ee478d8b05009625e44c7855701022e3a014c09f0a7a00a42e185d905a236a450989b512f227141a581be813f1fec05080cf062e039c4e28e4502ba105c04f40e7883a34ec0c880c103560d4c07e88890cb1033e2ec8da9142602ae0258d3b138902863a38baf167613bc7088b59149635340d882a304e2) (ReplayFast.packedGroup 6 0xbf411d8bb70a120ae2028c0070026000a01cc3ad0fe62f2c3a8874f064900be3ef91c70ff6004c0d5835307de0fa4089905f0cfd00560038001063600041eb8013005e11a2003c7fb0026005438c80f3000e02c4028803913163fd429e809d0b8a471c5f9806116360b844b4822d07d6420c1e380cf1a2e261c594840116b90276079853d0162002c38c87fb0fce44c41c484c9169a32ac5f0830d0c6a144201cc7fb002a001c02880b1001603cc38c809d0a7a00e42e291c717e6018458d826f05c2267c4ba822d07d6420c1e380cf1a2e273c5948b5d16ae270420c840f047e07b44b340398ff602c4005800701e61c643f3913100720e24264853d05d232ac2758be119ee0c346f082b7039a031c4ba835f0b160ffc61c89ce813b0054058809d001501865f982e1238e1fec38c822d07d6018428c83c10c32371c0b040b18e32040204ec00701e60ba405a40618ff61464316852f0cfd00e638c87fb0fce44c429a8e370c4a069430b83df1a0e004200ac0150636130c01c812102fa234407e8169087a0f2c655853b06b235740ca4039887a14f40be818b195605a432a816f073e1fec54e81a90c3608cc1e583b911ba057428281ef0326018462240158026005407e800b0072262c4c780f502b100e600a80510242170c3fd803913d202ec04e80b104662a744cf81a917ae0f9c4f3801105b60fac7e68aa70f3a1a3c40e862f086a15cc2f38dd7139d02ee07e800b0fa20e2453884c905d233dc68d830b061a0734350823f088a34b2058c5c30ff602741198a9d03520f9c33f83eb03de0b6c0f340518026102201cc0fd00162d3468d81d719ee2f846fd83890df238b404e40158026005401c898b09a6263a01cc015062a005c3fd805113d228a429e803913620e7c05d81ab0c36033c4e785e91cba02c44e08a4f0c7e190427581e50bd6083c76286d106f61c4c196830b03e2252a05dc39f062a28a43fd801306ca25d48458e5d015e14bc3b381610bce17f473289ce815f0eec00881a507d100e65eb89e7015e02c44e08a4f0c8218fc1d6803909d633dc20c8aa512ce2f2c15b828f03e203941af40b18b2a02c2057c0ab12e9014600a8315002e1f44028810d01760d9c0eb82e7015e0c5c2758dfb0616177c21c828f04f2348c35540cf83561fec2c58311113a14bc8c181608177005418a801717d613f44da80b583ae14f45a68cab062e33dc1be830e816306ac3fd802b0a6e1a6c0c38bf3046635fa028c4fd029100560098051035600544c5898f130218cc1a9859b005630845bd8a4f04420bb42748654802b01440d587fb002602c44f4899f06a614f42cd802b18422dec4e7801503c226c2058c0510ff602c41cf80b509fa268a05ac3530b6502c602881ab0ff6004c27e89a3136a10240eb835305d2166c0158c21138a2dec20e8a4f1a3e13c43778c7e80a3004c028898b131e2604319853d0f763fd41dc88dd002625a402280b101750146009840900a202d44f489b51c2625e205ac0b500a2004c20484fd136202ae17480cd0a7a2c6c2e585c719a6156467b830f08ba1c4c4248129067603640cf8e2a80a3004c022805113d2268c4bc853d0772237405880aa80a3014405ac4fd12e9014602884fd133d014600980450772237427e853d00a202c629b80cd073e1fec58d85c50caa08cc54e855903de06a4099840d0c360fac008879f0a2a1252028c3b9073e1fec4e08b1b0b8a19541198a9d03de06a430d83eb113a069a01cc53d05e2334c2ac855519ee125a017c85d0879004e3e0802f0072039c05a801300a2005c058836706aa03f4067853d17ce057c4e789d305662742067c2e30ff21a746ea812b019e1f7c211415f8bd212aa07ec39f07860272058c0e7005e014400b8039016a2fac07e89cf1336274c4d68d1f12e21eec59a8bcb01be14f40588b47169a14fc12740fd81fa17a42a180b5005e039c028815f031a18cc4cf8b6312e906364d18b6312f1057e5f58dde81fb02d401780e700a2004c17187f90072170c5f5835501fa1a746ea8423002204862f1812080a31fe402840fd97ce3622067c39f037e0eec6288010816b039c01787f90e3202d407e89a101e62f5402880ce81fb039c01780b50e3200e400980f3093603f4080c0350caa14bc3b18f9281fb14f400b8beb00161eec4b3879903f617a437140f38e32170c04e8b3702460e9c6e3829481cf00bc07380f3204e03f40af81011365057e079802f204e00e407e853d17ce039c24180f3005e409c00980fd01ce235c4d5810185d2074207ec7f905c60d440e780130072170c2cc80110a5e176c25240f382be00ba073c351073e0ee456e4051835603cc0a2402f8f8200e400083590a7600bc18e805106a20c6c31887fb017a145a028c03900020c6c0178433063a18c4080404380020c741ac83d722a20e3a017c02f0b2e0004017804300a208341a8803906b22c145f6867f0b46053c21a8c388087000401c8042805f039c07e8595005d03f6000805101ce0d740d587fb00020c6c25880fd0b86053c091801105ae0fbc1f68059210503f6000803906b214ec21982e70f7600e400083590bd20e3c29d835d035610cc00b87fb07ae18dc31a80fd073e0fa41d483ab0e4a1f7c3f98751067903f601c800106b214ec1ae81ab08661fec1eb8169075a0dcc07e8c8507d2)))) (q (q (ReplayFast.packedGroup 6 0x270c7158d3312ee073404c80d71bea3bb41a0407788ca08344bb8a87149a108431f86dc804f04cc05d89f10442044c4e18977126e009c470822a80b300bc02480bb002a016403b821d18420d9c7b3848f138a274c1a1853b087e23d473d81ef1f62035c04c804312f102661dc880303560d4c443904d022e0fa410c816b127d01de024802f0176005402c864508ca083403b8143025206cc090818702ae033431c80990f7605745bc82ed00fa135c0044077805e012405d8015041a011402c86a70a6e11941b388030c8a07f403b8b79091e274c4bc853b1ba22d5c54385c5081a295c24a80dd086a00246eb807d0bce138440e872a80ef01dc8bd89871626263c2f985f10fda042c2ac86390e3a293415186dc841b200c59481ab0056176c2f181c505a6004205dc717038e0eec05d8dc70b5205362dd81a1038901660248367005e17641108059022600540a6815702860484095803b14de201c0d8414d926e07f40a6830d072a08d48bd8985131e083431c8611043508d624789c512f20144115ce2b055e3c4a106c98f0c720a040bd414d8f72155c2e285070122161406b814d091e27148058978829b1ee43db8985004225a200ac14b0d5200547f685d70e560532089c5d9100606ac7dd858b0c5214d429781c51fda0eec6f140598bb21c5c02c81131d1a16ec2de40498092049e093814883a3200c35482e3039e02c20bcc05b029101260248179005e088c099812b025206cc08f81d11a92346c10e8b6f1d8a17cc08f8f8904560cb40908cf7055d05e6024802f044604cc0d9811f02f206e40ab417990061a9c29b871701621b040d285e305c207143154049805e0884024820d026604ac08f818702ae18e41748cab0a7e150433b852703d608cc610812102de09ec5bd83b102861fcc0bc8e2a8467088440185d90d520b8c11981ab0b160d743148e75038908ce023814317020912106c02f04420124106822d80b626cc4c1848f13690836401802f05c608b4377872b03520832116c2e3005e1aa44018f370aee0b0415f83fd008e092412283510392016c5f58b7f12d9088640185d9162e08842eb872a809300bc38b82210abe088c099812b023e3e241158c2102424414024814f0eae2dec7808e2b028508ae38b88030d520b8c79b80b10e8606943f683ab02c20d441f6422380b6002a110c8030bb22c5c36082e103890876099812b0252061c564815684233fb4035825907890056171814b10063fb4352872b03520f9c00a420d9d52077c25440b18e2e02c2105c3dd0c2217741b48326841320342e6828e84071de405441fb85e2180a0c7c6910ec221dc38b84050dce242c224866b141208e2089c059031e0e747f682cd09021d94089418f831e07ec16d85f683fb0334025848f12d1063e02c81fb1e8212f42fb818f07761d94161410b8d9e24dc06a8fa9053e10c205dc05922ca1ba437382cd0216099c25d839d017507ee02c84f909760f6a0f7c9a3091e26020bdcf23182605ec59941ed8bba317419341259ff616648d34001800204920f3c001095d079600085c083c3000472941d9800213da0ebc0010c290746000825e8133000404c41cb80022a4a0e0c00104c906fe00091ac8367000486841a7800236820b3c00102cd06560008ab4831b0004248418b8002311a0c3c001213d05f600084a282df00048574161800243e20afc00121450576000911682b300048544157800227f20a7c001135105260008390828700044bf413980022802099c00113ed04ae00089ca825300044ec4123800227ba090c0011329047e00089ba8203200c08041138bee13e2080d07f0ade14d477740b19006371c3d487ab0a5e02c207ec11f1da503ce0008cc11e3626a41738d39172229f41968157055e10e470440e788221e12072c7090b990386706854881b316a4067c21d0d7d031622c8143202d02f62a185e91cee298c367831f04ed02ee0ea801081731f4c63c40b583520052058c2db002102862fc819a813b14f411140798fda061403c8e0d054e1e1433b867b087e072c446409380f238341ba400d8a7639ec23f8cc1006d001e0038047041a00341e090328103200c0d5904d0825018617482e702d23c6c219404f85c61ce44018351039e013c1048edf113a3d2202cc13b1896092a028c5d108322f0a010c34b126e1fd458d8e570f76103c17582ed04820d0415b83950041010e29d87f511ea10fc49b834b1cae0374207834101c20a3c14f860a8073362c3f740378d9e10c201ac5d90afd00be00083d0805317645094015873a06ca009c1410b52393c0e2400785c61a7458540018f821fec0098007000211a400a80290672005c1a38345035600bc02c8092805f2fb409c802f0ff602f4000831b00261f9c89883a50ad20bf402180c518c600dc7e24029802a001c000831b00a2018421980350a760d640148080806b00040a7803502d20ba42e1812300220a641eb8ab9063a00a41ac8b670c6e18d401c8bcb0be20c92030c14f0b86048c00887fb0cfe01841a98b0105620cba030c14f000200d40b482e9002611a40eb8b7f0689014600a8007000214f40288169006a01845f987df04c2417a030c39f00020c6c00987fb01421f9c2198a170e4e0b9c55c81a9218a0c741b280610b2a02e2030c0350ed61fec1cf87e7142e06a40098727218a) (q (ReplayFast.packedGroup 6 0x4e470850b04160822003c53d025239c44b840018002004c003802f0ef202a40948e770a3e30e200ad027100606ac1a9904d002a022c15a40158d2223440088687228a14bc10984570f52080439580d10cb1004e0178001000e004c00f8015068a3c740a44015800e000401780130bfe069404488030d222b5c00a83bb0d7601c457e818f098e008c1b280af07120e747f6853501ee00cc395855080671f646758142804704145fd813c802b00bc00980150d2219143bc80230152047c0ab80330e56007c0a1806102c2053c04280ab024101862ff81a5204e0f040828afd17f604c40cd4033805e004c3bc8691015214f408f82e9003e050c015c0cd0ab22cac5bf401f81121a4456b83108027200c3488ad711a2004405284611f9a12146dd90250d0e2bdc16d8dd51ce614d4610872b02ce398c1b2858b006602fa000c013063a0004003802f00c20d642f485ab003705242e4835900362c741a2401b8d4e14dc401831d00562ca40d5801b011a0ef40c98091087a0f2c00f90050c721ea4793808281230ef4353871722ca078c3358429084a0f92046cb2900561a9c1ac85e910060c74058859d087a0f2c00f84ad0c721cac79381630fe60eac041cf7907050186009831d02920004003802f00c215d203bcef102910186030835b087a1c5c7008165077a01c2022c1d30625004e0038013008a080c075404580260004003802f0c8a01140b986bb077a01c4101814302560484066853d1636395c2e5840f16f201dc71540718bfe0694401858b01f63eec314819b0a6a058c0f2404580260004003802f0c8a0284099812b0a7a13ac02280470286033472b840f00e20484715803b16f206c40ba8077833e0374120884a80e31aa417180b102ae296c59982e703d6053c1a88248808b3c6c00d816502de02346e3880300220eec16d80b50e560402009c80300020d9c003802f0a6e1a9c0508133002604a42f480450e2e02c406582f502e604843a18e0f1bfe01f421a80a7042e1714206802b02b901160178013025217a429e8133030e055c022812114b630e422184410e0a0a943f940459006052c06582e31fda1cac0d483eb0756057a009c0150d4e200c00980770122011403880831fda0f6427340918026161c353853710061264310844f03ca004416d80b48107200c59481ab0c36227203bc0130b0e200c0a582e30e7207940d49183016900060008126802b069440185370105000600a81a5100605cc0458007005e191405682e900b604cc29e80770256235c52781290c7a18e42ff815709d61c5c06e81430b1603ec31485830002024404d845e81bb033472b8b7f061a106413e82af057a212442a819f1c56076a03bc05b1006069429b8083025204cc06e85c500ee2d5c58e87170182050c06582f50b2a2ca40908743032e1c1c08d8353029d037640181a50a6e020c09486a700563af431580770286066438b8a8704ba103402284950cd632340e140ad8ef202a408f40838bfe161c3164015824e001c00a8083044604cc09588d70252047c17485c50a7a293c58d85570c7a050c06080ad14ba053a041c02f000e020c08f853d05d204cc35380b114b6055a041c0150b8a00bc35380b1045a2f7c0654015800e005404180dd01d704cc09488d70255037602d80b3936626b446b89aa81070054003802f014204cc08f812b05d214f4527863902ae13ac05886a918420484882814f16f6050c0668e5700760d3420c8083036102861018006802b005401786a7000e02c403bc07705d2016c099812902ae18e46c44077935a077c73b4015805e004e2c3853710063af431281a9113a1cac16d86c0800f00bc00a8013024e00bc00a8007002701dc1de801280ef200c34888d100ee06a4050407790061a44468807701431cac3d487ab0a6a051a03bc8030bae0e741f380b28037200c0a58fed0289001e00a802f0046006c1118129023e055c0d98077025602840a180dd0242001c0a781610c0d037606682e9163615146d98b791b720442050c223005e006c0948023023e01dc09581b305d2055c05081210a8a32ac68d8cf70c823b1408985c50d42106406e8559029e031c5e5896706f603ac0f8832c82272d5c5ae8419031103761a981ab10060f9c0c840a1823e00bc01181570252200c322821f000e05140a78161071216dc174854505e22f841b8840304e20f4a03bc8030d2214dc44c8af7002206942f1862b0bae07143958d7e803700bc111811f00360584017801b029e0ba4014812b0bb21de45e5896701ae07ac01a85851f5608cc2c584350e86234409081430fe605cc01d81f10cb61492024c61107ba1d5a00dc69115ae176481380a50cfe006c0d2810517f60282011c8030d220b3c43b4015802a0c74024802f017610f400f863900ee0d641c3807706b202ec21e80230c8a1194106800980120d12069c429084a3fb47468b970276459c069409985ce1a7a004c53b0c72296c5438b1d0daa0bac17684d707ea002203bc0bb004610f42ec8113068a033431c91cf0daa093424e85070b8a175c0e285570e5619843dc8b8080b318e4021c7d50daa171434c40279f62010a00ac04906ce00bc32280bb002a016409989f1131a009c4e8853b1ba239ec49b88e10d9e0abc14780570862212441f85dd03da22540cf812f0fda268415180771842) (ReplayFast.packedGroup 6 0x335a036c2e713a243040428977146a0eac02540658066088c02089d106ce00bc0138001062a0ee402587eb1d621fb42f9871d053a0a643bf91410dde27c4008c1c722b6004424081411d19012e3a190c11e9e1cb403a8261038900ce1118367005e1914013804b0065014619682c906e9012e28580e51c0a09cc3a48a6d1fee1fac0c282af051e0af415b8883065a20fc44f8855143620940fb82a700a2162433b81db0f6e18ec185830f094e02e2019c033004e01041118367005e19143a48a6d00da0194383804a80db0d9c49b8e0500c21d243f581851106013c1db82a7213a024a032ce05130e24dc767807d00c900ce0138223006600ba032c2bd056e21541208d890c7a08fc0ed830e8067087c702874914da010c06a848d1d9e00ca021c7490fd6061410f8e0506ce1914030886b110622dc0278297076e17c403c8da306e90106013804300ca01044d082e701ca3fdc2438e051436184466b4041844601940218367004e01042858e0501ca1d247fb87eb0bde01b406a878080db2604157888300a10106017821f0a16381407283670c8a1d245368ff70fd617bc020871d055e024c45b80788083381402040658086157c11180270002022c4d08065131a208450d848d0c221d5c1d5809b1d9e018466b83e1082213cc3be86ef22b612047f6837f00da0e0204ec39b085a30440bf409b93e215940f3857080cb010c04589a105ce157c013821f00ca407c1cb839500920ed41d980999d9e0184048c3e10065019610f804301162684111802f004e000404290c113e2079c49b80648117088c013855f06ce012e53687490fd606147028ecf126e02241d98683191e0102021c223004e3c6c02589771e3a3c6c4bb80cd008624dc030898d10923c2c715810f1386035c2c380348097088c78d802f062a0d9c32280271c0a012c045850b01ca02363a48a6d1aea1fac2f7871d03ee0a9c33b863b051e20dc028808112d1022e013808b044501362ec85bd027603a402681bd0421022e18a855f06ce1d2453687eb0113013c030ce051d9e24dc157404f830a220c45b8407076d012e7028f1b077200bc8708b05024a0fc40f586631d9e24dc15b8241009e010c0e3804a80a31d2453687eb0bde0edc03f81f3012637c4235867a80831d2450d8032804f00044f98027132201841b3804112f601444ea8099091e35144fc808901fa1d7473b4089800227544f989a51a8a0ee483d8b1d1b72171402980758b5206f4008405386ce0a647a7871d14ed0146000804112f627cc013840900c20d9c4c880cd01522de42ec848f13f201444e38053134a0b9c0fa80df01aa2cf4524832d01b611dc2d840538772014a028c0cd16f224dc71580511e16211c4248473055e0a7c0104053954241941348075086a112c7a7826702061d0c64e83c50cea07241c48e4a808300044f98027081201841b3802f132206ac02089d520f602a4247810b13f226942dc839d073639840e3844c8083043400089f3004e10244c880610abe162c78d89a505ce07d441090d5091a2cf406b8181015217642c180d5149210d418c832d0cf220f415787b51be617442ab4027800227cc0138017067e0d2c4bd802f01f2271c02d89b71e3627546a288d702f602144fc4027843e00044f9802f0c8a016c4db804112f6033405489370112010c4ea907b163a35146e88a870b8a022c029843f004d014e2108053112a04544278f0a81170fc42208de70ada179c06b817f040a0cd2044c001126e25ec0178645134a0b9c06a861100e20224028808b0f0102267ab861101aa0b9c49b80cd01122afc3ad8501011a1ed42a0853f0cfa07e414581da811b24dc0668b1b0ab21eec2e8833b04b5022e3ad8281182e1ed431d8d950101022618c8329109a206c0bb8d3080870d441dc90dd024a12dc0d684550346102a020c00100b626dc01789f3015201044d282e7010a27e452d907b000227cc017805b136e02a404289f90c72430402089a501aa24dc2ec832b008502161ae81ab08c61c8c73081c5073a05c2020c10d0002016c4db802f043e27cc78d80f913aa41ec4e38d4520ce0b542b6804101ae1d745658334810717cc66c4081857a0adc42a81db01860d7a038c3950fae09fc407406180b626da027c5c91a4e0272023c3f7094d00ce15786b101cd005621f84fe801f0c147464001801e000400b902701ea005400dc3490c8d00560008017001e0054017400f8002005c19c804700360d141a3846905c6200c01781d102961aa41df88030e56059c0d4867f001e0fba00dc033008e0d64017801b063a0e3c21f804f14de10f2027c1490ef2016c05480bb02d1006e0008017067200bc019804706b20c7429d801b02d2013c0dc843c809f1a9c5948f7f0161006e01780470066006c106404780021024023880305c6005c19c802f029607641dc8254808f200c1718001002e0ff40a281ab0cfe003c354802e8067013c00080170672200c0408345068e11a417181cf005e1aa40a58033008e0b6461880cd113a004403580770a5e071440e404f80020ce440180170102102417181cf0ef20d2c0a1802f0d52052c019804705b230c444e801100d602a429785d7103900ce29b85870196007c027866703d1007e225844f0cfe4382002c53d000e17a453180bd0d9e3b4c18f8ebf1872001438e81fb0659))) (q (ReplayFast.packedGroup 6 0x11e78e896a802b004401a8029008201242af805b002200bc023861114361234030801510920f841968f0b0fd610447a587850dde1bcc05280a7011625e40a680d8814f25bc13a8b451ead02964b6808b1355028601d8097055e026e38485210faa135c687409787c20cb45b987ea808f01840234093843e018449b80470c22286c00a4047926e212478588b700b625ac066810f00fa02240c18a950be9009e0138996806b00d402480410002004401780930006011a00fca1b0c22007a049c097012502662c582370621025e7fb809580c2286c308832c8127025c1ae858b0a7a17242ab8ba50faa03044d186ef02a2318c0ee4035808200040088029005e162c2138459006a1adc22d8293011a06ac14c80fb01ae0124001809300be184459e89ab130601841f0832d0fd610445b982250f09024e213845b005200044cb9175079e199406790d6811b0d7434b82d7040d01260008041134a02a400082e7002200bc2af80290bb2016c4e389b700be25ec09f8049019a24dc1ca83b3076a3d5c04982c7055e2134196808b1e162a8c4c8810f0d2e035c2c284350119024e2e881ba811b0724322846f081a0fdc20c866b01021bbc0da87d50a9a0082036c6970b422ecc560902503aa405a02fc58b084e00d422c845b01f61adc14983bb04c645d41bf81c912c5010602f806d008101e62f7803880db016c023cff70a7a172407287d90faa0e5c1ca86f300ae0b1c45388451de2155463c82ff008d0106008802f00be00b418a855f000200a402d806d00f2033449b80611092022c4c183b900fa01040278e11131d022e06681ae80fb212478587eb0fde043c0c083e080f338144d589850772033449b8ecf00822de414789c5122611cc3798b590126395c7a582aa80db3814032831512da0ee40208ed712f224dc03087ed0fd61bcc5d288830129019601682f680bf0044017802d000244ec78d897b1e3a3c6c4bd83b9005a26440148041138e033480580d704da2fec87e80c480a704a4336846503c2374c7d440339b762b84019404d802200042a183a080973ac4021c061065900ce229869516a60e142c240278c220f742468014803f3fdc0728780802b381404c40118086005400f8121000204e40998027028600bc0e587eb0fda0614025814f006604a48ea8eb10021012e1a582e703ea1f7452480ed167900ce00a8001027204cc01381430696072c3f687eb030a010c1b3801f024200bc3228315006635d438e8e0d104a0a9c11484d504fe13ac046403383961fb41d581850266010401980108087005400f800102b1007e00a80270286007c0948043000204e4099834b005e072c0e087eb23aa3ac40c28011029e038c1ee8c17180619c4146401186ce04e40998315002205ec0ab401f8086087c0008015027204cc01381430abe072c3f587ed0bce061400f814f07ba305c0a787ed02861fac0c2802f0c8a000409c81bf12ae04d413e868303b62a8c429886d00a5007e3f683ab06ce0c541a8812506622c1427980d703d61c740d8867b003e01fc235812a8087005401381430696000409c8133023e2cd410f802f0c8a072c3f587ed142a3e240c28161009604a47588043064e21a4454805309a2148a025c7ed030a179c10f801f0256012c193807b108e21a442d8f0b00a615f46f4404b95463d2c2808f3108de440426c8714803f161c00f857a804f012c1b38001002a04e40138409005e048409981cb0fd61fb42f3818500be04a42f48eb10e0e05ec026814e80bf162c78d814f03ea30b459e404b800200540ac8027805e009c0008015027204cc0e5804b0252017c0a78a6d0fd60b9c0c283b30be217a4194808500fa305c1af81570a8e296a02fc015009604a40178027000204e409980f9025631d416a91d503823ac4026c01102ad012e00a8001039600bc013810d027204cc2af8333002e053c53687eb05ce06141d98c17009633447fb84eb01de01bc0638dfb04fa0c32025c0850d0600ce28081a6804f005408f8033004e04a400081390266012c0b08a6c8097087c18a80f9008604aa019c015004e04a409981230c620ba400081cb0f76397c0ca40278002005409c8133066633c40a74015802a00cc00b8409069625dc19989d1062a009c000802f01f2270c02d8eb113660ee402585e90a863b4c18f81088097021402589f10aca28f48a086f5186617cc070404385aa3e2402f40158066005c0218015069610240138273009a00bc03291d512e1019618a80f923aa142c70289bd1c821d241b387eb0fda35d42f7871d1c1a135414788b500f10136019801707723c6c09290e102b6115425c840b0a7a17246a14043802a00cc1a58349002e00bc021804c80a7440414b8784809b102402d81d901f202ca021c05b085d00560198017002a10240138315005e1d2402187ec802b00cc013801700021d24026805300ca2e1c2f985f108120c5402d81d901f21fb44d580150e39019602d89ac80a7016c6b2404d802e17646d481d880230eac1b3831500a61c7441286ef0021010602681c50b76133c0d0403380ca010401989d10bd21fac019804100ca27442f487430002023c8604065808200cc4e8802700ca268449b806d131a208450d8eb117ee374466b406d804e00bc0198065134224dc02089d10446000403687eb0be617c450d8dd11c0a) (q (ReplayFast.packedGroup 6 0x1c8c16e40038022000c00380168007001400081390022002c0908003001a04a47588015029e184450d832d10c206cc00f80211da6018c00e401f82523ea4758861114360ca444d866d0256374c59c801e80430b9c010887b004601548b68eb708320e643c38475044e2e42011c02111020abc2ea82cb03a62d7421c823108da1e1a00fc12905ce0084758861114360ca444d832d10f60c9c336846500a6007c02a916d09a20e643be878717221fa408340219d6a346200fc6ab05960aba00ac001000a04e40058121001a04a4758800302b200440178315077206cc02686cf0026050c0ae818b019a135c2e28b79002a04ac579840f02aa044200ac40d0c8a119434a80150ea238343f6877f054e1bbc6668228802b0cb438e888f0fde38443f684210bce055c3a183f1194605fa006c001000a04e40058121001a053c1738611143600547fb853d003e050c0df8e5703a6073427583f700dd007e00080050272002c090800d029e286c30880151fee0cb429e800302b2004401781ab0b1613140958c2111da13ac15782cb03a603cc53e823104521474060846d03d604642aa8e93026d005600280010272002c090800d029e286c308800302b20044014805f0256050c0df803b12ae074c04b815310f60e62006c01100020014005812102b200bc03283b9028600cc095803b1c5606c40ce80d717f60cdc10a82a9113a11640118bc6801700440178005000204e4336821f1c0e053c173800b025236245fb8e7b14360cb403d886110b6027c08f800d02ae005401f808502563b4c00ec20f11da19a200ac1bf031a06d40ff400d85ce1514320837b03fe43ba005c0050022000409c802f1c0e053c17380a50256184450d800b1fee13ac52788ed065a0c9c1578817001a050c0df827d1d810036052812b0abe1a5c10f810d0b16026405b88a5007a023443f843508e2028c0ab840f0c8203ba005c005002200bc052812b000204e4703814f143618442af82e70d2e1d5c1d5816100be050c0df8ec103920e2403687430fd61a0c5518f4b0a022c7c2374005800a005c00880078812381c01740058016001400a800d003a001c29e80a914c60134013401d801a0054002800b0002000c28580211fee0394702801f055e01344b88987137a00ec03c801c804327544bd81b70a8617a407884c114c60172006c011002a00140058035005e19140208e05001a009401080279d623814232809500e5009601789711336261c17386111436123401c8061019a3d5c7678695065a01f4222802b0dde3d2a006c0411c0a00440178645062a0114006802186aa00840138da3004a14ec6e880370d9e0a3c3a8831f1c1a01fc3f680310bce450428e82a70dde25e411780cf08da069409b8b5c804b3ac401d809b004a0abc00e402192d226145898021150e374449b87b707f22dfc0da8080801b381434a80d300921194006804680930e5c5d18c270fad011e7588b13126e00dc23f807e808b0004001897100c2033449b884900fa3c2c027810f0fda060c1f0404180020044017864513aa25ec4c8907b008e2c6c54380cd1ba223244d285c50772010401b82af00ae0c7c42488950bce3c2c08780d717f6022c21083f102fd01061ca8044806b00048538041006900e67028971133626f44c382e701be286c24680a0806b0004001913b214e260c4b689ab1c0a3ac401d802501360074157839701921f640aa834c803b0f84196801d0fd900962f980388017002c00a8035003e00d40008005001606ac00a8e05009200942dc40498002142c00190a70bd20c7c03440358016001400a800113aa44ec2f4804906a6376c557400b800a00540008003001601c40488e05006a184450d848d009601a600090a720ea00da01ac0011c0a000c008802f133626644cb89811d661fd43678061126e00dc1f0828f1c1a1fb4018803507561bbc0e380cf089a05040348812812301c40058005002a119470280730c22286c048804b8096000450d86110eae01841d583e108220cb43f5877d09e6179c37781d7089a43a403484b5013902460008041214d01ce4cd8027130101c60058015000201264d2804785ce00044ea907b090e3ea45fb829f1d4610c2005c001000a000c008801300150106000913b0006260c7028465004f24dc006401386a606ac55782b50b723f9c7f682130b7606b410040058026005400880270cda001c29e805b0bd20014531806104ad009e008802f004e381c0208a1b0126018403940418022087c0178697004e381c0238e050002266c4b58eb300c23b3c49b8b1d006e01042e2829900e9011e702805b17d605b44b689ad21923a8c69c86071d6230f459e807b065a07ac43782af18460a5c26a4027802200bc34b800113aa25ec02d89b711de269417380e30c22181c1ee8c3d00e22cf40f58c230fd617c41904013802200540178e070026009c00fc01f01ca266c2a18e050a16047436782af07c1009e0098011005e381c10f800100b6009c7028061126e0214767804190d60a5c01a86111436024201ad0d71e12268a009c0110cda00044ea805b136e23bc4d28035002602f201ac001002200bc02d89b711de26941ee89d5010a27e4470907b1b4600da00ac015002e1024008802d005d005600a803500920104023801f85ce121c702801e814b284c22985ff1c2d) (ReplayFast.packedGroup 5 0xa001c00b8003005e000400d8e0708d10006017800300120d640008005000e005c70384890032004a004c005000e005c001802f00ca00b40064005803e000c18e800700020f5c0a4800f003611a4005835900120e3c8ea805b02d2001401040098006003c003801b08d2002c1ac831d00020f5c3a4801f002e0c540bc8169001239dc00e400b8006001c007801b08d20d14000801f002e0ce400583b9024a43742fe84550af6033403b84550bfa00440d684b70ede433a007c0010006007c18e8007002e0f5c0a481ab002a0d64011848923aa16e41c48fed001e0bcc3eb4023800600041eb810d000e005c18a8149043e0d3c0308872802b0004003801700060ccc00a401f800600040be40159e361222006c01b08d1001e000800307ae05240068007002a0d6200cc003000205241eb801580c610f42f480190fd5001e001800d005e001c00083d7003e052400a843314361fac2f685ef0085007e0018001001a0f5c0a48087003217bc03083e080331d0c04740158292172429e80650d190036000800307ae003421e801906b23ac400f800300320d6400083d71d62001c017800d010e00541b3843d02920bcc5ac85f31c22208c38e401f96b217cc50d804302910066003802f000600040068087002a10f40a482f307ae157c00c8a1b16b238441da85708033157c1b3814916b2022470840158002000c2448169142a381c219400d805e001c005800f1fda00340e38018801b003c7f687231cc2071400a400b8006049a003c00100060f5c18e800706b24754001800107ae001c005816906b20c740be800d071e007c010cc750879007e1ac838f07ae10fc3a4800508d2003c00f843303ea19ea007c5bb004100161eb8359170e179c042800506aa0714010800f00d610cc0d4812d201900863908481038e10aa006c00300020f5c003800b06b20c740a4800d05e610f40108eb102f5008618e8359029224dc3ea8c130ba217cc2f881ed00cd0026001843d00020524179846506b20f5c18e87490c8a10cc07c8008801b1194001800107ae001c005816906b20c743a4817d02920074234800d003e10cc49b87ed076a37940308eb100a1007e7f6800f04c22e5a006c5bb0019007600281c5001a3fb403580158276359c03a400d8e420f22005c3590292020c07f4007800600041eb831d02fa001c006800b029210cc78d8574801b000400183d70e9205242ec800d0023004400a83630bc90056008839b189100462ec8356801b0bcc02c843c801705245c385ed0bde286c0214007800600041eb831d0e9205242448169142a10cc1998250800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2301161 : (runProg 6 (evenMask 217) (s2301161,get4 s2301161 0) p2301161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h2 h26 h42 h44 h52 h58 h59 h61 h63 h64 h96 h112 h122 h127 h188 h191
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2301161 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R u112 (R u96 Z3309 96) 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,Z4163,Z924,Z924⟩,(R u1 Z1658 1),Z2419⟩,⟨⟨(R u71 Z303 71),Z3606,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1077 6),Z1832,Z2630⟩,⟨⟨Z513,Z3943,Z513,Z513⟩,(R u26 Z1277 26),(R u7 Z1976 7),Z2762⟩,⟨⟨(R u7 Z703 7),Z4033,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),(R (R Z2882 u52 52) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z952,(R Z1716 u2 2),(R u112 Z2478 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3663,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1122 7),Z1866,Z2682⟩,⟨⟨Z579,Z3967,Z579,Z579⟩,Z1339,Z2023,Z2785⟩,⟨⟨(R u96 Z771 96),Z4071,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1516,Z2280,Z2899⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3443,(R Z164 u2 2),(R Z164 u2 2)⟩,Z998,Z1760,(R u57 Z2506 57)⟩,⟨⟨Z421,Z3767,Z421,Z421⟩,(R u71 Z1156 71),(R Z1901 u69 69),Z2699⟩,⟨⟨Z622,Z3987,Z622,Z622⟩,Z1383,(R u57 (R u42 Z2074 42) 57),Z2805⟩,⟨⟨(R u65 Z821 65),Z4106,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1566 96),(R (R Z2327 u105 105) u125 125),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3519,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1039,Z1797,Z2583⟩,⟨⟨Z481,Z3906,Z481,Z481⟩,(R u96 Z1204 96),(R u70 Z1940 70),Z2730⟩,⟨⟨(R u70 Z667 70),Z4009,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1420 96),Z2181,Z2833⟩,⟨⟨Z884,Z4136,Z884,Z884⟩,(R u96 Z1628 96),(R u112 Z2369 112),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3319,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z929,(R u65 Z1679 65),(R u112 Z2463 112)⟩,⟨⟨(R u71 Z311 71),Z3611,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1093 70),Z1837,(R Z2643 u113 113)⟩,⟨⟨Z522,Z3949,Z522,Z522⟩,(R u26 Z1286 26),(R u71 Z1991 71),Z2767⟩,⟨⟨(R u71 Z717 71),Z4039,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R u112 Z2255 112),Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z973 u52 52) u148 148),Z1731,(R u112 Z2484 112)⟩,⟨⟨(R u1 Z376 1),Z3689,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1129 7),(R Z1876 u5 5),Z2686⟩,⟨⟨Z599,Z3971,Z599,Z599⟩,(R (R Z1347 u59 59) u155 155),(R u112 Z2039 112),Z2790⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z4075,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,(R Z1532 u90 90),(R (R Z2299 u61 61) u173 173),Z2906⟩⟩,⟨⟨⟨Z190,Z3470,Z190,Z190⟩,Z1002,Z1773,Z2548⟩,⟨⟨(R u26 Z433 26),Z3817,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1170,Z1905,Z2706⟩,⟨⟨Z633,Z3995,Z633,Z633⟩,(R u26 Z1390 26),(R u57 Z2081 57),(R u63 Z2811 63)⟩,⟨⟨Z845,Z4110,Z845,Z845⟩,(R u96 Z1614 96),(R u42 Z2335 42),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3545,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1048,Z1803,(R u122 Z2587 122)⟩,⟨⟨Z490,Z3920,Z490,Z490⟩,(R u57 (R u26 Z1223 26) 57),(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4015,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2839⟩,⟨⟨(R Z897 u90 90),Z4148,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u96 Z1636 96),(R u63 Z2394 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,Z1696,(R u112 Z2467 112)⟩,⟨⟨Z315,Z3635,Z315,Z315⟩,(R u70 Z1100 70),Z1846,Z2674⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3955,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u71 Z1999 71),Z2776⟩,⟨⟨(R u71 Z726 71),Z4044,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2259,Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z977 u52 52) u148 148),(R Z1744 u106 106),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z383 1),Z3746,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1142 71),Z1883,Z2691⟩,⟨⟨Z607,Z3975,Z607,Z607⟩,(R (R Z1371 u89 89) u123 123),(R u112 Z2048 112),Z2794⟩,⟨⟨(R u1 Z798 1),Z4083,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1550 63),Z2304,Z2910⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3488,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1019,Z1778,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z448,Z3854,Z448,Z448⟩,(R Z1189 u32 32),(R u6 Z1918 6),Z2713⟩,⟨⟨(R u6 Z644 6),Z4001,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1406 96),(R u42 Z2126 42),(R u63 Z2815 63)⟩,⟨⟨(R u26 Z854 26),Z4126,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u96 Z1618 96),(R u42 Z2346 42),Z3158⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3551,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1063 6),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2610⟩,⟨⟨Z500,Z3930,Z500,Z500⟩,(R u57 Z1231 57),Z1952,Z2754⟩,⟨⟨Z682,Z4022,Z682,Z682⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2196 u59 59) u171 171),(R Z2854 u127 127)⟩,⟨⟨Z903,Z4153,Z903,Z903⟩,Z1640,(R u63 Z2399 63),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3352,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,(R u42 Z1704 42),(R u112 Z2472 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3644,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1110,Z1850,Z2678⟩,⟨⟨Z575,Z3961,Z575,Z575⟩,Z1328,(R u71 Z2004 71),Z2781⟩,⟨⟨(R u71 Z732 71),Z4065,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1505 u32 32),Z2269,Z2895⟩⟩,⟨⟨⟨Z141,Z3424,Z141,Z141⟩,Z984,Z1749,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z396 65),Z3754,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1150 71),Z1890,Z2695⟩,⟨⟨Z613,Z3981,Z613,Z613⟩,Z1375,Z2060,Z2801⟩,⟨⟨(R u1 Z806 1),Z4087,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1561 96),(R (R Z2323 u105 105) u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3501,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1032,Z1786,(R u122 Z2578 122)⟩,⟨⟨Z475,Z3898,Z475,Z475⟩,Z1196,(R u6 Z1924 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u6 Z651 6),Z4005,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1410,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u63 Z2821 63)⟩,⟨⟨(R u26 Z863 26),Z4130,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u96 Z1624 96),(R u112 Z2358 112),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3598,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1071 6),Z1828,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z506,Z3939,Z506,Z506⟩,(R u26 Z1270 26),(R u7 Z1968 7),Z2758⟩,⟨⟨(R u7 Z695 7),Z4027,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,Z2214,Z2859⟩,⟨⟨Z913,Z4158,Z913,Z913⟩,(R u1 Z1650 1),(R u112 Z2410 112),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u112 (R u96 Z3310 96) 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z4165,Z925,Z925⟩,(R Z1661 u161 161),Z2421⟩,⟨⟨(R u71 Z308 71),Z3608,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1086 70),Z1833,Z2639⟩,⟨⟨Z516,Z3944,Z516,Z516⟩,(R u26 Z1280 26),(R u7 Z1977 7),Z2764⟩,⟨⟨(R u7 Z704 7),Z4034,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R Z2221 u123 123),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z954,Z1720,(R u112 Z2479 112)⟩,⟨⟨Z368,Z3665,Z368,Z368⟩,(R u7 Z1124 7),Z1869,Z2683⟩,⟨⟨Z580,Z3968,Z580,Z580⟩,(R (R Z1344 u59 59) u155 155),(R Z2033 u48 48),Z2786⟩,⟨⟨(R u112 Z772 112),Z4072,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1517,Z2283,Z2901⟩⟩,⟨⟨⟨Z187,Z3445,Z187,Z187⟩,Z999,Z1763,Z2511⟩,⟨⟨(R u26 Z424 26),Z3769,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1158,(R Z1902 u69 69),Z2700⟩,⟨⟨Z625,Z3988,Z625,Z625⟩,Z1384,(R u57 Z2076 57),Z2806⟩,⟨⟨(R u65 Z824 65),Z4107,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1571,(R (R Z2328 u105 105) u125 125),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3521,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1041,Z1798,(R u122 Z2584 122)⟩,⟨⟨Z484,Z3910,Z484,Z484⟩,(R u96 Z1207 96),(R u70 Z1941 70),Z2736⟩,⟨⟨(R u70 Z668 70),Z4010,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,Z2183,Z2835⟩,⟨⟨(R Z892 u90 90),Z4137,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u96 Z1629 96),(R u112 Z2371 112),(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,Z931,(R (R Z1687 u105 105) u113 113),(R u112 Z2464 112)⟩,⟨⟨(R u71 Z312 71),Z3613,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1095 70),Z1839,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z526,Z3950,Z526,Z526⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u71 Z1993 71),Z2768⟩,⟨⟨(R u71 Z720 71),Z4041,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1486 26),(R u112 Z2256 112),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z974 u52 52) u148 148),(R Z1741 u106 106),(R u112 Z2485 112)⟩,⟨⟨(R u1 Z377 1),Z3690,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1130 7),Z1879,Z2688⟩,⟨⟨(R Z601 u5 5),Z3972,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1356,(R u112 Z2042 112),Z2791⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z4078,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1534,(R (R Z2300 u61 61) u173 173),Z2907⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3471,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1003,Z1774,Z2551⟩,⟨⟨(R u42 Z434 42),Z3823,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1176,(R u6 Z1912 6),Z2707⟩,⟨⟨(R u6 Z638 6),Z3996,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1391 26),(R u57 Z2083 57),Z2812⟩,⟨⟨Z846,Z4111,Z846,Z846⟩,(R u96 Z1615 96),(R u42 Z2336 42),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3546,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1051 u69 69),Z1806,(R Z2590 u113 113)⟩,⟨⟨Z493,Z3922,Z493,Z493⟩,(R u57 (R u26 Z1225 26) 57),(R u70 Z1949 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4017,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1439,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2844⟩,⟨⟨Z898,Z4149,Z898,Z898⟩,(R u96 Z1637 96),Z2395,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R u65 Z26 65),(R u65 Z26 65)⟩,Z939,(R u42 Z1698 42),(R u112 Z2468 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3637,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1102 70),Z1847,Z2675⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3956,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u71 Z2000 71),Z2777⟩,⟨⟨(R u71 Z727 71),Z4045,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R u112 Z2266 112),Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z978,(R Z1745 u106 106),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z385 1),Z3749,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1144 71),Z1884,Z2692⟩,⟨⟨Z609,Z3976,Z609,Z609⟩,(R (R Z1372 u89 89) u123 123),Z2049,Z2796⟩,⟨⟨(R u1 Z800 1),Z4084,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u63 Z1552 63),Z2306,Z2911⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3491,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1025 u5 5),Z1780,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3866,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u96 Z1191 96),(R u6 Z1920 6),Z2719⟩,⟨⟨(R u6 Z647 6),Z4002,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1407 96),(R u42 Z2135 42),(R u63 Z2817 63)⟩,⟨⟨(R u26 Z856 26),Z4127,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u96 Z1620 96),(R u42 Z2348 42),Z3178⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3582,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1065 6),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2613⟩,⟨⟨Z501,Z3932,Z501,Z501⟩,(R u57 Z1232 57),Z1958,Z2755⟩,⟨⟨Z686,Z4023,Z686,Z686⟩,(R (R Z1451 u61 61) u157 157),Z2201,(R Z2856 u127 127)⟩,⟨⟨Z905,Z4154,Z905,Z905⟩,(R u1 Z1644 1),(R u63 Z2401 63),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3353,(R u65 Z33 65),(R u65 Z33 65)⟩,Z949,Z1705,(R u112 Z2473 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3645,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1116 7),Z1851,Z2679⟩,⟨⟨Z576,Z3962,Z576,Z576⟩,Z1333,Z2005,Z2782⟩,⟨⟨Z735,Z4067,Z735,Z735⟩,(R u96 Z1509 96),(R Z2273 u106 106),Z2896⟩⟩,⟨⟨⟨Z161,Z3425,Z161,Z161⟩,Z986,Z1751,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3755,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1152 71),Z1892,Z2696⟩,⟨⟨Z616,Z3982,Z616,Z616⟩,(R u26 Z1377 26),(R u57 (R u42 Z2067 42) 57),Z2802⟩,⟨⟨(R u1 Z808 1),Z4088,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1562 96),(R Z2324 u105 105),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3505,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1034,Z1789,Z2579⟩,⟨⟨Z477,Z3901,Z477,Z477⟩,(R u96 Z1198 96),(R u6 Z1925 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),Z4006,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u63 Z2823 63)⟩,⟨⟨(R Z868 u2 2),Z4133,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u96 Z1625 96),(R u112 Z2359 112),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3599,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1073 6),Z1829,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z507,Z3940,Z507,Z507⟩,(R u26 Z1272 26),(R u7 Z1971 7),Z2759⟩,⟨⟨(R u7 Z697 7),Z4028,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,(R (R Z2217 u105 105) u123 123),Z2863⟩,⟨⟨Z916,Z4159,Z916,Z916⟩,(R u1 Z1653 1),(R u112 Z2412 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,Z926,(R u65 Z1670 65),(R Z2434 u127 127)⟩,⟨⟨(R u71 Z309 71),Z3609,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1089 70),Z1834,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z519,Z3945,Z519,Z519⟩,(R u26 Z1281 26),(R u7 Z1978 7),Z2765⟩,⟨⟨(R u7 Z706 7),Z4036,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2222 u105 105) u123 123),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z957,Z1722,(R u112 Z2482 112)⟩,⟨⟨(R u1 Z370 1),Z3668,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R Z1874 u5 5),Z2684⟩,⟨⟨Z590,Z3969,Z590,Z590⟩,(R (R Z1345 u59 59) u155 155),(R Z2035 u48 48),Z2787⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z4073,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,(R u96 Z1522 96),Z2289,Z2902⟩⟩,⟨⟨⟨Z188,Z3446,Z188,Z188⟩,Z1000,Z1768,Z2541⟩,⟨⟨(R u42 Z425 42),Z3810,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1163,(R Z1903 u69 69),Z2703⟩,⟨⟨(R Z627 u69 69),Z3991,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1385,(R u57 Z2078 57),Z2807⟩,⟨⟨(R u65 Z830 65),Z4108,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1572,Z2329,Z3052⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3522,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1043,Z1799,(R u122 Z2585 122)⟩,⟨⟨Z486,Z3912,Z486,Z486⟩,Z1212,(R u70 Z1944 70),Z2742⟩,⟨⟨(R u70 Z670 70),Z4011,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1425 u90 90),Z2185,Z2836⟩,⟨⟨(R Z895 u90 90),Z4138,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u96 Z1634 96),(R Z2380 u106 106),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,Z933,Z1693,(R u112 Z2465 112)⟩,⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1097 70),Z1842,(R Z2645 u123 123)⟩,⟨⟨Z527,Z3951,Z527,Z527⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u71 Z1994 71),Z2770⟩,⟨⟨(R u71 Z721 71),Z4042,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1487 26),Z2257,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z975 u52 52) u148 148),Z1742,(R u112 Z2486 112)⟩,⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1132 u151 151),Z1880,Z2689⟩,⟨⟨(R Z602 u5 5),Z3973,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,Z2043,Z2792⟩,⟨⟨Z792,Z4080,Z792,Z792⟩,(R u63 Z1547 63),(R (R Z2301 u61 61) u173 173),Z2908⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3472,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1004,Z1775,Z2560⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3824,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R Z1184 u32 32),(R u6 Z1914 6),Z2710⟩,⟨⟨(R u6 Z641 6),Z3997,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,(R u42 Z2122 42),Z2813⟩,⟨⟨(R u26 Z847 26),Z4123,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u96 Z1616 96),Z2337,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3547,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1053 u69 69),Z1812,Z2594⟩,⟨⟨Z495,Z3926,Z495,Z495⟩,(R u57 (R u26 Z1226 26) 57),(R u70 Z1950 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4018,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1440,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2845⟩,⟨⟨Z900,Z4150,Z900,Z900⟩,(R u96 Z1638 96),(R u63 Z2396 63),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,Z942,Z1699,(R u112 Z2470 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3641,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1103 70),Z1848,Z2676⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3959,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1322,(R u71 Z2002 71),Z2778⟩,⟨⟨(R u71 Z729 71),Z4046,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u26 Z1499 26),(R u112 Z2267 112),Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z979,Z1746,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z386 1),Z3750,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1146 71),Z1886,Z2693⟩,⟨⟨Z610,Z3979,Z610,Z610⟩,(R Z1373 u123 123),(R u112 Z2051 112),Z2797⟩,⟨⟨(R u1 Z802 1),Z4085,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 Z1553 63),Z2311,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3495,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1027 u5 5),Z1783,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3868,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1193,(R u6 Z1921 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z648 6),Z4003,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1408 96),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2819⟩,⟨⟨Z858,Z4128,Z858,Z858⟩,(R u96 Z1621 96),(R Z2353 u48 48),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3583,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1067 6),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z503,Z3934,Z503,Z503⟩,(R u57 Z1234 57),(R u7 Z1965 7),Z2756⟩,⟨⟨(R u7 Z691 7),Z4025,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1453 u61 61) u157 157),Z2203,(R Z2857 u127 127)⟩,⟨⟨Z907,Z4155,Z907,Z907⟩,(R u1 Z1647 1),(R Z2404 u48 48),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3359,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,(R u42 Z1707 42),(R u112 Z2474 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3651,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1118 7),Z1852,Z2680⟩,⟨⟨Z577,Z3965,Z577,Z577⟩,Z1334,Z2011,Z2783⟩,⟨⟨Z739,Z4068,Z739,Z739⟩,(R u96 Z1510 96),Z2276,Z2897⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3427,(R Z162 u2 2),(R Z162 u2 2)⟩,Z990,Z1752,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z405 65),Z3756,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),Z1895,Z2697⟩,⟨⟨Z618,Z3985,Z618,Z618⟩,(R u26 Z1378 26),(R u57 (R u42 Z2070 42) 57),Z2803⟩,⟨⟨(R u1 Z811 1),Z4103,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1563 96),(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3506,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1035,Z1794,(R u122 Z2581 122)⟩,⟨⟨Z478,Z3902,Z478,Z478⟩,(R u96 Z1200 96),(R u70 Z1935 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),Z4007,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1418 96),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u63 Z2824 63)⟩,⟨⟨Z875,Z4134,Z875,Z875⟩,(R u96 Z1626 96),Z2363,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3602,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1074 6),Z1830,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z510,Z3941,Z510,Z510⟩,(R u26 Z1274 26),(R u7 Z1973 7),Z2760⟩,⟨⟨(R u7 Z700 7),Z4029,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1468,(R Z2218 u105 105),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z919,Z4160,Z919,Z919⟩,(R u1 Z1655 1),(R u112 Z2413 112),(R u112 Z3307 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3318,(R u1 Z17 1),(R u1 Z17 1)⟩,Z928,(R u65 Z1673 65),(R u112 Z2462 112)⟩,⟨⟨(R u71 Z310 71),Z3610,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1091 70),Z1835,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z521,Z3946,Z521,Z521⟩,(R u26 Z1283 26),(R u71 Z1988 71),Z2766⟩,⟨⟨(R u71 Z714 71),Z4038,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2254 112),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,Z963,Z1725,(R u112 Z2483 112)⟩,⟨⟨(R u1 Z373 1),Z3670,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),(R Z1875 u5 5),Z2685⟩,⟨⟨Z596,Z3970,Z596,Z596⟩,(R (R Z1346 u59 59) u155 155),Z2038,Z2788⟩,⟨⟨(R u96 Z777 96),Z4074,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1523 96),(R (R Z2297 u61 61) u173 173),Z2904⟩⟩,⟨⟨⟨Z189,Z3469,Z189,Z189⟩,Z1001,Z1769,Z2547⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3816,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,Z1167,(R Z1904 u69 69),Z2704⟩,⟨⟨(R Z628 u69 69),Z3992,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1389 26),(R u57 Z2080 57),(R u63 Z2808 63)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4109,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1586 u127 127),(R u42 Z2334 42),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3524,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1045,Z1800,Z2586⟩,⟨⟨Z487,Z3916,Z487,Z487⟩,(R u57 (R u26 Z1220 26) 57),(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4012,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,Z2188,Z2838⟩,⟨⟨(R Z896 u90 90),Z4147,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u96 Z1635 96),Z2382,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R u42 Z1695 42),(R u112 Z2466 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3633,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1099 70),Z1844,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3952,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u71 Z1997 71),Z2771⟩,⟨⟨(R u71 Z723 71),Z4043,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1488 26),Z2258,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z976 u52 52) u148 148),(R Z1743 u106 106),(R u112 Z2487 112)⟩,⟨⟨(R u1 Z382 1),Z3743,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1139 71),Z1881,Z2690⟩,⟨⟨(R Z604 u5 5),Z3974,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2045 112),Z2793⟩,⟨⟨(R u1 Z795 1),Z4081,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1549 63),(R (R Z2302 u61 61) u173 173),Z2909⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3475,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1013,Z1777,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3825,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R Z1187 u32 32),(R u6 Z1915 6),Z2712⟩,⟨⟨(R u6 Z642 6),Z3998,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1400 u32 32),(R u42 Z2124 42),(R u63 Z2814 63)⟩,⟨⟨Z849,Z4125,Z849,Z849⟩,(R u96 Z1617 96),Z2339,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3550,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1057,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2606⟩,⟨⟨Z496,Z3928,Z496,Z496⟩,(R u57 Z1229 57),(R u70 Z1951 70),Z2753⟩,⟨⟨(R u70 Z679 70),Z4020,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1442,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2853 u127 127)⟩,⟨⟨Z902,Z4151,Z902,Z902⟩,(R u96 Z1639 96),(R u63 Z2398 63),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3351,(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,(R u42 Z1701 42),(R u112 Z2471 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3642,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1105,Z1849,Z2677⟩,⟨⟨Z574,Z3960,Z574,Z574⟩,Z1327,(R u71 Z2003 71),Z2780⟩,⟨⟨(R u71 Z730 71),Z4063,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u26 Z1500 26),(R u112 Z2268 112),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3422,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z983,Z1748,(R u57 Z2497 57)⟩,⟨⟨(R Z391 u137 137),Z3752,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1148 71),Z1889,Z2694⟩,⟨⟨Z612,Z3980,Z612,Z612⟩,(R (R Z1374 u89 89) u123 123),(R u112 Z2054 112),Z2800⟩,⟨⟨(R u1 Z804 1),Z4086,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1555 u32 32),Z2317,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3500,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R Z1028 u5 5),Z1784,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z474,Z3897,Z474,Z474⟩,(R u96 Z1194 96),(R u6 Z1923 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u6 Z650 6),Z4004,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u63 Z2820 63)⟩,⟨⟨(R u26 Z860 26),Z4129,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u96 Z1622 96),(R u112 Z2357 112),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3585,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),Z1826,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z504,Z3936,Z504,Z504⟩,(R u57 Z1235 57),(R u7 Z1967 7),Z2757⟩,⟨⟨(R u7 Z694 7),Z4026,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1454 u61 61) u157 157),Z2205,(R Z2858 u127 127)⟩,⟨⟨Z911,Z4156,Z911,Z911⟩,(R u1 Z1649 1),(R u112 Z2409 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z951,(R u42 Z1710 42),(R u112 Z2476 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3661,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1120 7),Z1860,Z2681⟩,⟨⟨Z578,Z3966,Z578,Z578⟩,Z1336,Z2017,Z2784⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4070,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R u96 Z1511 96),Z2278,Z2898⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3441,(R Z163 u2 2),(R Z163 u2 2)⟩,Z996,Z1754,(R u57 Z2505 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3757,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1155 71),(R Z1900 u69 69),Z2698⟩,⟨⟨Z619,Z3986,Z619,Z619⟩,(R u26 Z1379 26),(R u57 (R u42 Z2072 42) 57),Z2804⟩,⟨⟨(R Z814 u145 145),Z4104,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1565 96),(R Z2326 u125 125),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3517,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1037,Z1795,(R u122 Z2582 122)⟩,⟨⟨Z480,Z3904,Z480,Z480⟩,Z1202,(R u70 Z1938 70),Z2729⟩,⟨⟨(R u70 Z664 70),Z4008,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1419 96),Z2170,Z2829⟩,⟨⟨Z878,Z4135,Z878,Z878⟩,(R u96 Z1627 96),Z2365,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3603,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1076 6),Z1831,Z2627⟩,⟨⟨Z512,Z3942,Z512,Z512⟩,(R u26 Z1275 26),(R u7 Z1974 7),Z2761⟩,⟨⟨(R u7 Z701 7),Z4030,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z921,Z4162,Z921,Z921⟩,(R u1 Z1656 1),(R u112 Z2415 112),(R u96 Z3308 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2301161 ok2301161)
