import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2430101 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107044881) (lf 286725) (lf 286725)) (lf 1400875) (lf 126457193447558) (lf 132507057873069)) (node (node (lf 1695903) (lf 16912449622) (lf 1695903) (lf 1695903)) (lf 91880723694654925561987088) (lf 62127843434569) (lf 811059)) (node (lf 102815008776339) (lf 279256166205636634) (lf 16980353243) (lf 3227941)) (node (lf 3615787041520735256611) (lf 4362592287) (lf 128108474179749) (lf 704517))) (node (node (node (lf 73733) (lf 105564391079976) (lf 73733) (lf 73733)) (lf 3288703019) (lf 129207314784459) (lf 9298240007368015970476)) (node (lf 1812127763) (lf 8855301943827497320592) (lf 14698569923) (lf 141304224653533)) (node (lf 6241361941) (lf 855786745484361882) (lf 6376087583) (lf 3277117)) (node (lf 88255274378863047984037892) (lf 35738154827808) (lf 131407277777095) (lf 1187975))) (node (node (node (lf 1630343) (lf 15704948788) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 7315497029) (lf 131407411994831)) (node (lf 10537312403) (lf 1482805) (lf 47834259308566) (lf 141304157569216)) (node (lf 6375612447) (lf 68723570810925) (lf 2105553) (lf 3342685)) (node (lf 56627600613411) (lf 5570601027) (lf 132506789388457) (lf 14630838362))) (node (node (node (lf 1679517) (lf 126456722931776) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 7449731147) (lf 141303419363561)) (node (lf 144128933447761928) (lf 846777897163456660) (lf 999920078253867210) (lf 3211535)) (node (lf 35736342749209) (lf 139101174472877) (lf 15504007363) (lf 1089543)) (node (lf 26940786647049) (lf 11953940561512599404548) (lf 1071986469458493610) (lf 12482723857)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080021528) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361732267) (lf 43985364631620) (lf 139104127639757)) (node (node (lf 139273) (lf 131956025983066) (lf 139273) (lf 139273)) (lf 97318524526761) (lf 16174948559) (lf 2023635)) (node (lf 837756402579759250) (lf 105016045559979) (lf 1810637) (lf 3227943)) (node (lf 12013854883) (lf 516143) (lf 1044961022799544484) (lf 15301640197))) (node (node (node (lf 1122437) (lf 125355600674856) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 129207314768067) (lf 7584211047)) (node (lf 3025491222364862709779) (lf 3557187619) (lf 14832787653) (lf 140754468700348)) (node (lf 12684861595) (lf 35738222026781) (lf 14967070927) (lf 3227973)) (node (lf 125905692565667) (lf 141300197744801) (lf 128108608413863) (lf 11275395112))) (node (node (node (lf 79174032212100) (lf 12482838586) (lf 79174032212100) (lf 79174032212100)) (lf 1433647) (lf 13758980293) (lf 1080995317913600174)) (node (lf 1677910035) (lf 32988906012692) (lf 52233044189211) (lf 3219847)) (node (lf 4228112407) (lf 106115557187765) (lf 1859683) (lf 3195245)) (node (lf 6912532515) (lf 3615931174303144902723) (lf 131957033582760) (lf 15436144742))) (node (node (node (lf 385041) (lf 704584) (lf 385041) (lf 385041)) (lf 16040452267) (lf 14027448523) (lf 141303419347177)) (node (lf 17593863929864) (lf 4228177943) (lf 999919527894007962) (lf 3326223)) (node (lf 106113677910173) (lf 7084401006900703232156) (lf 1876069) (lf 196613)) (node (lf 26391030824968) (lf 15369609413) (lf 68727060930661) (lf 589841)))) (node (node (node (node (lf 1204359) (lf 14630469656) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 1663051) (lf 132507057823917)) (node (node (lf 1319057) (lf 131956697071716) (lf 1319057) (lf 1319057)) (lf 132503030849705) (lf 6107619411) (lf 1728691)) (node (lf 2214830107) (lf 103916399583387) (lf 16980353181) (lf 3244331)) (node (lf 1351717) (lf 105565935485086) (lf 61029808365607) (lf 1916933))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 1679437) (lf 7449927759)) (node (lf 12013756563) (lf 417811) (lf 1613973) (lf 901214)) (node (lf 12684861589) (lf 68723570860085) (lf 2105567) (lf 3244363)) (node (lf 125906229469349) (lf 9445602264933595545776) (lf 9076870068535266394278) (lf 12483354682))) (node (node (node (lf 368669) (lf 126456320278586) (lf 368669) (lf 368669)) (lf 7449485359) (lf 15906513101) (lf 62129856946257)) (node (lf 5838659603) (lf 103915996995733) (lf 423388948615217178) (lf 3178761)) (node (lf 12819112095) (lf 103916399665325) (lf 6913024067) (lf 3285391)) (node (lf 127004935774371) (lf 13624729795) (lf 130307900334283) (lf 16107233392))) (node (node (node (lf 9961593105864873607174) (lf 1917000) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 13893198023) (lf 132506789224625)) (node (lf 10404368998033204142098) (lf 4161060886) (lf 1567303803656044572) (lf 3162395)) (node (lf 1335331) (lf 9298010295745849426076) (lf 59380406698020) (lf 12080021509)) (node (lf 128104984289445) (lf 56629748359235) (lf 68727060930605) (lf 14630469649)))) (node (node (node (node (lf 1597587) (lf 16107044888) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 120410416455883) (lf 139104127590573)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 6107586579) (lf 68726792364093)) (node (lf 2214830101) (lf 855787295844221098) (lf 52232909938767) (lf 3211569)) (node (lf 55528357437477) (lf 35738221944865) (lf 60480052543526) (lf 16912449541))) (node (node (node (lf 581639) (lf 12080300084) (lf 581639) (lf 581639)) (lf 12684992683) (lf 5436448837) (lf 132507192090831)) (node (lf 29139004497941) (lf 12148170899) (lf 52232641470487) (lf 17249050865)) (node (lf 1302559) (lf 35738221977629) (lf 17248805025) (lf 3178845)) (node (lf 8412526037914533249156) (lf 9445602263833815416992) (lf 9076870067985174806694) (lf 1105992))) (node (node (node (lf 1286289) (lf 12885491776) (lf 1286289) (lf 1286289)) (lf 7449468967) (lf 8707854109071898132676) (lf 62129789599792)) (node (lf 86871553228934) (lf 846777897163571364) (lf 121510733373595) (lf 3260685)) (node (lf 12819095703) (lf 139100906021021) (lf 15772459235) (lf 3187075)) (node (lf 1035920284480454790) (lf 55530236715075) (lf 131407411765419) (lf 1187864))) (node (node (node (lf 1302663) (lf 15301640278) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 16040714439) (lf 9445818464107209818288)) (node (lf 120407194837147) (lf 12416614568) (lf 14832853197) (lf 3178785)) (node (lf 6644080675) (lf 4362592315) (lf 130307497681093) (lf 12885426181)) (node (lf 8560081976655523119240) (lf 56630687883331) (lf 13429788193594314162220) (lf 15435874321))))) (node (node (node (node (node (lf 286727) (lf 16107315312) (lf 286727) (lf 286727)) (lf 1342097980676988962) (lf 126457663250566) (lf 139104127639781)) (node (node (lf 1695919) (lf 125358956118106) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 62127843418185) (lf 679987)) (node (lf 120407194820755) (lf 279256166205571098) (lf 14832853149) (lf 3309861)) (node (lf 11208532131) (lf 516155) (lf 130307497435301) (lf 1089622))) (node (node (node (lf 172037) (lf 11274879016) (lf 172037) (lf 172037)) (lf 3020251173) (lf 120410416439491) (lf 9298226494919463764140)) (node (lf 3422740499) (lf 1466419) (lf 14698569875) (lf 139104127525053)) (node (lf 6241624093) (lf 1548349) (lf 6376054863) (lf 3350935)) (node (lf 99517145063587) (lf 106115691389105) (lf 131407277777063) (lf 196615))) (node (node (node (lf 40134926082057) (lf 131953475846196) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 7315628109) (lf 131407411994799)) (node (lf 12147925139) (lf 33538661834789) (lf 51682885550102) (lf 3162371)) (node (lf 2080595991) (lf 68723570810909) (lf 1712289) (lf 3318163)) (node (lf 3154452519) (lf 6644342851) (lf 131957033582820) (lf 15301640199))) (node (node (node (lf 1679533) (lf 15705047104) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 6375989319) (lf 132507192074449)) (node (lf 17593863946260) (lf 4228276263) (lf 999920078253867162) (lf 3244303)) (node (lf 35736342732825) (lf 139101174472861) (lf 15504007331) (lf 1187845)) (node (lf 26391030841380) (lf 13758931139) (lf 1062978719843958954) (lf 12483436602)))) (node (node (node (node (lf 1204357) (lf 12482723864) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 40136872591368) (lf 139104127639725)) (node (node (lf 270353) (lf 138553095848026) (lf 270353) (lf 270353)) (lf 106114751783085) (lf 16174948557) (lf 2023603)) (node (lf 981871590655615122) (lf 105016045559963) (lf 2072797) (lf 3309863)) (node (lf 15235080355) (lf 516127) (lf 1062975421309026468) (lf 15301910628))) (node (node (node (lf 1220741) (lf 126455112319016) (lf 1220741) (lf 1220741)) (lf 4094042157) (lf 981897982156300482) (lf 62129856897071)) (node (lf 10403094675) (lf 3557187603) (lf 14832787605) (lf 139104060407996)) (node (lf 14832345243) (lf 68723839311931) (lf 14967070879) (lf 3342661)) (node (lf 125906229436579) (lf 106115557105825) (lf 131407143297191) (lf 12080021511))) (node (node (node (lf 237585) (lf 12482953274) (lf 237585) (lf 237585)) (lf 3288719403) (lf 14832738507) (lf 1080995317645164718)) (node (lf 2080579607) (lf 29140413874196) (lf 51133398278171) (lf 3227907)) (node (lf 6375596055) (lf 106115557187757) (lf 6913040483) (lf 3309933)) (node (lf 6912598055) (lf 13356277955) (lf 131957033566376) (lf 1916935))) (node (node (node (lf 647185) (lf 14630469704) (lf 647185) (lf 647185)) (lf 12819226791) (lf 14027448519) (lf 132507057856689)) (node (lf 1269787) (lf 4161159206) (lf 1810525) (lf 3195157)) (node (lf 12953329823) (lf 9298023808194401697964) (lf 59930162520101) (lf 1089560)) (node (lf 97318121824421) (lf 1026932878448541828) (lf 62129722662989) (lf 1187912)))) (node (node (node (node (lf 1335431) (lf 15301640216) (lf 1335431) (lf 1335431)) (lf 129204361715875) (lf 1486230763086635074) (lf 139104396091597)) (node (node (lf 1450129) (lf 138553766936676) (lf 1450129) (lf 1450129)) (lf 132504104607919) (lf 5839151171) (lf 135255098540210)) (node (lf 1946378261) (lf 105015911276699) (lf 16980353229) (lf 3260715)) (node (lf 29139809902627) (lf 105015844126878) (lf 56631493189671) (lf 1917061))) (node (node (node (lf 73735) (lf 102266661453876) (lf 73735) (lf 73735)) (lf 7315365933) (lf 5436448843) (lf 7449927727)) (node (lf 7748434236364146507923) (lf 3959840787) (lf 14832672917) (lf 901182)) (node (lf 14832345237) (lf 68723570860077) (lf 1826977) (lf 3178833)) (node (lf 125906229502117) (lf 9445602264933595545760) (lf 8781695141208057757862) (lf 12885426183))) (node (node (node (lf 630813) (lf 15704997946) (lf 630813) (lf 630813)) (lf 4228243499) (lf 14832738501) (lf 62129856946225)) (node (lf 5838725143) (lf 99517816152213) (lf 414381199000682522) (lf 3178765)) (node (lf 10671579287) (lf 103916399665309) (lf 6913024035) (lf 3309935)) (node (lf 127005338443943) (lf 14161600707) (lf 130307900334251) (lf 16912449543))) (node (node (node (lf 1302673) (lf 16107044936) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 14966972619) (lf 9445818464107210014928)) (node (lf 10404369013426501156891) (lf 34088216215574) (lf 1567320846287716380) (lf 3195163)) (node (lf 2617548835) (lf 9298023808193998979228) (lf 55531914428452) (lf 12080685108)) (node (lf 128105521160357) (lf 47834058006599) (lf 68726792429645) (lf 14630920282)))) (node (node (node (node (lf 1597603) (lf 16912449560) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 129206509478091) (lf 9298240007368016167116)) (node (node (lf 1812111379) (lf 16108044400) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 1794259) (lf 8389492828)) (node (lf 4093911069) (lf 855787295844221082) (lf 6376087639) (lf 3309873)) (node (lf 55528894308389) (lf 35738289143856) (lf 56631426072614) (lf 16912523388))) (node (node (node (lf 1122439) (lf 119858847760436) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 6241787981) (lf 132507192090799)) (node (lf 10182728842672787832836) (lf 12550824099) (lf 52232641372183) (lf 141304224686273)) (node (lf 2214846491) (lf 68723839311925) (lf 1810641) (lf 3195229)) (node (lf 8412526040113757855876) (lf 1597507) (lf 132506789404901) (lf 704519))) (node (node (node (lf 1417361) (lf 12885606464) (lf 1417361) (lf 1417361)) (lf 7449600047) (lf 1695823) (lf 62129655382064)) (node (lf 18143619768341) (lf 846777897163571348) (lf 122610245066955) (lf 3293453)) (node (lf 14966579351) (lf 106115557138605) (lf 15369789635) (lf 3219847)) (node (lf 1035923583082487942) (lf 55530505150531) (lf 129207851638955) (lf 11274616849))) (node (node (node (lf 1433735) (lf 15435874390) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 16040845519) (lf 9445818464106941382832)) (node (lf 102814874558611) (lf 12886417576) (lf 16980353243) (lf 3211553)) (node (lf 2886000675) (lf 4362592287) (lf 125909316706469) (lf 12885991488)) (node (lf 8560118005452542083208) (lf 56630687948871) (lf 132507057873125) (lf 15436226662))))) (node (node (node (node (node (lf 286739) (lf 16912449553) (lf 286739) (lf 286739)) (lf 1342104577880981547) (lf 44535120453701) (lf 130307900350669)) (node (node (lf 927837191354318982) (lf 126458467762266) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494649641645491191824) (lf 12396576851988690042896) (lf 6577340466)) (node (lf 120409073901723) (lf 270248416591036442) (lf 139103053766861) (lf 3162407)) (node (lf 11476967587) (lf 4228341807) (lf 1062977070778040516) (lf 14630469637))) (node (node (node (lf 303109) (lf 11274993704) (lf 303109) (lf 303109)) (lf 4094009387) (lf 129206509461699) (lf 9298240007367613317292)) (node (lf 5570224147) (lf 434227) (lf 1728709) (lf 140754468831452)) (node (lf 10805813403) (lf 35738222026805) (lf 6376054815) (lf 3178821)) (node (lf 125905424130211) (lf 141300197744825) (lf 135805324288199) (lf 1105944))) (node (node (node (lf 79790579942186610048679940) (lf 138550545711156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906349229) (lf 3984911095072614334532) (lf 1080995317913796814)) (node (lf 12147990677) (lf 33538661720085) (lf 423386199232135190) (lf 3187075)) (node (lf 4228112411) (lf 95507501207548606221221916) (lf 2105505) (lf 3342687)) (node (lf 56628003282983) (lf 5033746499) (lf 1080992019110461608) (lf 15301927012))) (node (node (node (lf 918828892453732484) (lf 131954281152576) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 7449731143) (lf 132507192074417)) (node (lf 13745371906056) (lf 4228276247) (lf 999920078253801626) (lf 3260687)) (node (lf 10625473221738958618640) (lf 139100905971885) (lf 15772442819) (lf 1089553)) (node (lf 22542538801160) (lf 125907840311491) (lf 1071985919098699946) (lf 12885426193)))) (node (node (node (node (lf 1335429) (lf 12885426200) (lf 1335429) (lf 1335429)) (lf 129204227498147) (lf 43985364631560) (lf 139104396091621)) (node (node (lf 401425) (lf 126459138850916) (lf 401425) (lf 401425)) (lf 132503030849709) (lf 1080978823360118928) (lf 1859795)) (node (lf 981886983952621714) (lf 103916399648939) (lf 1810589) (lf 3162411)) (node (lf 15235113123) (lf 106115691405487) (lf 1062977070777794724) (lf 15435874309))) (node (node (node (lf 1351813) (lf 15704850472) (lf 1351813) (lf 1351813)) (lf 7315267629) (lf 1053955576194228418) (lf 7584211023)) (node (lf 12013707411) (lf 483379) (lf 14161584277) (lf 1153060608667254972)) (node (lf 12684894365) (lf 33539064504365) (lf 122610177917086) (lf 3162443)) (node (lf 99517413531813) (lf 141300197695665) (lf 135805189808295) (lf 12080701492))) (node (node (node (lf 368657) (lf 119859250413626) (lf 368657) (lf 368657)) (lf 3288719399) (lf 15906480331) (lf 1076488969238724782)) (node (lf 47830836387863) (lf 270245118056103956) (lf 423388948615282762) (lf 3285391)) (node (lf 6375858207) (lf 106115557187741) (lf 6778806339) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 13624713411) (lf 131407546245323) (lf 1917063))) (node (node (node (lf 253959) (lf 15301640264) (lf 253959) (lf 253959)) (lf 16040452263) (lf 14966989007) (lf 141303419347121)) (node (lf 50031738740763) (lf 4161159190) (lf 68725718605901) (lf 3227925)) (node (lf 12953329821) (lf 9298023808194401697948) (lf 59930162274341) (lf 11274616837)) (node (lf 101716168335525) (lf 1630279) (lf 62129722662957) (lf 704529)))) (node (node (node (node (lf 1597575) (lf 15435874328) (lf 1597575) (lf 1597575)) (lf 129205167055019) (lf 1486237360290627659) (lf 139104396091565)) (node (node (lf 1712273) (lf 15705358438) (lf 1712273) (lf 1712273)) (lf 106114751766697) (lf 5839151123) (lf 2023654)) (node (lf 4093878299) (lf 105015911211163) (lf 16980353181) (lf 3309867)) (node (lf 55528894275619) (lf 1581121) (lf 61029808136231) (lf 16107044869))) (node (node (node (lf 188423) (lf 105565196386356) (lf 188423) (lf 188423)) (lf 11879686315) (lf 6241755211) (lf 13503521126143398363182)) (node (lf 1220629) (lf 12550840499) (lf 120960373522580) (lf 770110)) (node (lf 14832607389) (lf 68723570860061) (lf 17248805073) (lf 3211601)) (node (lf 6641602578041397330052) (lf 9445602264933595480224) (lf 9076843046387410583718) (lf 12886007872))) (node (node (node (lf 630829) (lf 131953878499386) (lf 630829) (lf 630829)) (lf 7449468971) (lf 15906480325) (lf 62129789829200)) (node (lf 84023517438318590189256710) (lf 101716973625493) (lf 423388398255423514) (lf 3195149)) (node (lf 12819095707) (lf 139100906021045) (lf 13060754226330580041762) (lf 3342703)) (node (lf 127005338427555) (lf 8338874188302428700867) (lf 130307900137643) (lf 16912539772))) (node (node (node (lf 1433745) (lf 16912449608) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 16040714443) (lf 9445818464107210014896)) (node (lf 87421711769747) (lf 106115288703145) (lf 1567320846287601692) (lf 3244315)) (node (lf 2885984291) (lf 1564735) (lf 59380406452260) (lf 12482723845)) (node (lf 6789194545579406164104) (lf 56630151028807) (lf 68726792429613) (lf 15301640209)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430763) (lf 120410282221763) (lf 9298240007368016167084)) (node (node (lf 3422724115) (lf 16913350780) (lf 3422724115) (lf 3422724115)) (lf 7084346957107568115856) (lf 1728707) (lf 8389492796)) (node (lf 6241394717) (lf 855787295844155546) (lf 52232909938719) (lf 3178813)) (node (lf 55528894341157) (lf 35738289143840) (lf 60480052314150) (lf 1187847))) (node (node (node (lf 1237127) (lf 125356405981236) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 7315529805) (lf 132507192058063)) (node (lf 10182836931262867980292) (lf 12550824083) (lf 51682885648454) (lf 17249050817)) (node (lf 2214846487) (lf 68723839311917) (lf 2105565) (lf 3244381)) (node (lf 1368103) (lf 4765294659) (lf 128108608659625) (lf 1106006))) (node (node (node (lf 1679505) (lf 119859653066816) (lf 1679505) (lf 1679505)) (lf 11879702699) (lf 6376005711) (lf 132507192107217)) (node (lf 13745439023113) (lf 828761849185206420) (lf 122610245001371) (lf 3326221)) (node (lf 14966841503) (lf 106115557138589) (lf 15369789603) (lf 57349)) (node (lf 1384489) (lf 55530505183301) (lf 1071986469458690250) (lf 11275477032))) (node (node (node (lf 1695879) (lf 1917014) (lf 1695879) (lf 1695879)) (lf 62126769446957) (lf 8781650092566125297862) (lf 9445818463007429755056)) (node (lf 120407060603027) (lf 1531963) (lf 14832853149) (lf 3277089)) (node (lf 3422871587) (lf 532543) (lf 130307766132933) (lf 589829)) (node (lf 8560118009301034123400) (lf 127007486173379) (lf 139104396091627) (lf 1916945))))) (node (node (node (node (node (lf 548883) (lf 16912621692) (lf 548883) (lf 548883)) (lf 102816082665643) (lf 44535120437257) (lf 130307900350637)) (node (node (lf 1187857) (lf 15705260122) (lf 1187857) (lf 1187857)) (lf 91882494649641645356941328) (lf 12396716465226540220432) (lf 2023651)) (node (lf 120409073868947) (lf 279255615845777434) (lf 139103053766813) (lf 3211559)) (node (lf 11476983971) (lf 4228341791) (lf 1062977070778040484) (lf 14630821978))) (node (node (node (lf 565253) (lf 119858042454056) (lf 565253) (lf 565253)) (lf 7315234859) (lf 129207314800843) (lf 1957999)) (node (lf 5570256915) (lf 3959857203) (lf 1728661) (lf 140754468831420)) (node (lf 10537361557) (lf 35738222026797) (lf 12913148743045081579550) (lf 3195205)) (node (lf 99517413499043) (lf 141300197744817) (lf 135805324288167) (lf 11274616839))) (node (node (node (lf 79791760533807327459983364) (lf 105565599039546) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707709976289488486564) (lf 14027432139) (lf 1080995317913796782)) (node (lf 810733704834072708) (lf 32988906012708) (lf 1794139) (lf 3195139)) (node (lf 6375596059) (lf 95509714830349899919622172) (lf 1153043565163184288) (lf 3309923)) (node (lf 6912548903) (lf 5570650179) (lf 128108541542568) (lf 15435874311))) (node (node (node (lf 253969) (lf 138551351017536) (lf 253969) (lf 253969)) (lf 12819226795) (lf 7449862223) (lf 132507191877809)) (node (lf 17593863946248) (lf 3422871575) (lf 990912328639266970) (lf 3293455)) (node (lf 10625612834976808796176) (lf 139100905971869) (lf 15772442787) (lf 1187973)) (node (lf 26391030841352) (lf 15369543875) (lf 1941613) (lf 12886089792)))) (node (node (node (node (lf 1597573) (lf 704536) (lf 1597573) (lf 1597573)) (lf 129205167038635) (lf 43985364615176) (lf 132507057823949)) (node (node (lf 663569) (lf 15705342052) (lf 663569) (lf 663569)) (lf 106114751783081) (lf 1728595) (lf 1859763)) (node (lf 1286173) (lf 103916399648923) (lf 16980353229) (lf 3195179)) (node (lf 8338730055520019054755) (lf 106115691405471) (lf 1892455) (lf 15436128358))) (node (node (node (lf 1613957) (lf 131952670539816) (lf 1613957) (lf 1613957)) (lf 4094009381) (lf 1053962173398221003) (lf 7584210991)) (node (lf 10403111059) (lf 417827) (lf 1810629) (lf 7449862207)) (node (lf 14832378013) (lf 33539064504349) (lf 1827025) (lf 3195211)) (node (lf 125905692598437) (lf 7121298999747529801888) (lf 9076870068535266394310) (lf 12482723847))) (node (node (node (lf 630801) (lf 125356808634426) (lf 630801) (lf 630801)) (lf 4228259887) (lf 14027432133) (lf 1974385)) (node (lf 5838675991) (lf 32988905898004) (lf 423388948615282714) (lf 3350935)) (node (lf 10805829787) (lf 139101174472891) (lf 6778806307) (lf 3162479)) (node (lf 96218610196643) (lf 15235326147) (lf 131407546245291) (lf 16107044871))) (node (node (node (lf 385055) (lf 15435874376) (lf 385055) (lf 385055)) (lf 16040583343) (lf 16040730831) (lf 132507057660081)) (node (lf 10404224882845128286226) (lf 3355754518) (lf 68725718605853) (lf 3227927)) (node (lf 864779649745649808) (lf 9298023808194401632412) (lf 59380406698052) (lf 11275378728)) (node (lf 128104447402149) (lf 47833655337027) (lf 68727060930637) (lf 1187926)))) (node (node (node (node (lf 1335443) (lf 1916952) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 1486237360290619458) (lf 139104127590605)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 6107586627) (lf 2072701)) (node (lf 6241361947) (lf 102816351084699) (lf 1826911) (lf 3178801)) (node (lf 29140078370853) (lf 35738356260913) (lf 60480052543558) (lf 16107217008))) (node (node (node (lf 319495) (lf 12080185396) (lf 319495) (lf 319495)) (lf 11611234469) (lf 7315497035) (lf 132507192090855)) (node (lf 29138736029715) (lf 12148170915) (lf 52232641470535) (lf 7382745150)) (node (lf 8117414157133615939732) (lf 35738221977645) (lf 14966988961) (lf 3342673)) (node (lf 8412490009117514285188) (lf 9445602264933327044768) (lf 9076870068535266164902) (lf 589831))) (node (node (node (lf 9887797121271134814212) (lf 138550948364346) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243495) (lf 15906611405) (lf 62129789829168)) (node (lf 10604437638) (lf 103915996881045) (lf 122610379350219) (lf 3244301)) (node (lf 14966579355) (lf 139100906021037) (lf 15504023779) (lf 3252619)) (node (lf 783718705347707014) (lf 1613893) (lf 131407411962027) (lf 196625))) (node (node (node (lf 1695889) (lf 14630469718) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 14966972615) (lf 8892402629997261095088)) (node (lf 102815008792731) (lf 12886417588) (lf 1810651) (lf 3277083)) (node (lf 3422855203) (lf 4362592315) (lf 128108474425541) (lf 12483338298)) (node (lf 8560118009301034123428) (lf 56630687899719) (lf 13429734148748914294828) (lf 15302008932)))) (node (node (node (node (lf 1089541) (lf 102265856147496) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 129206375243971) (lf 8855504637150434525356)) (node (node (lf 5570207763) (lf 138554572243056) (lf 5570207763) (lf 5570207763)) (lf 8855234388183685070992) (lf 1728659) (lf 8389361724)) (node (lf 4093878293) (lf 846779546229620890) (lf 6376087631) (lf 3195197)) (node (lf 88253503491431971867082756) (lf 35738289045536) (lf 135805726957799) (lf 1105937))) (node (node (node (lf 1368199) (lf 126455917625396) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 6241755205) (lf 132507192058031)) (node (lf 99516339626131) (lf 837768498751226002) (lf 51682885648406) (lf 17248952513)) (node (lf 4228128799) (lf 68723839311901) (lf 14832771233) (lf 3277149)) (node (lf 2751782947) (lf 5033730115) (lf 132506789404841) (lf 14630469639))) (node (node (node (lf 1417373) (lf 125357211287616) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 7449747535) (lf 132507192107185)) (node (lf 18143619751945) (lf 846776247694688404) (lf 120410684874907) (lf 3162383)) (node (lf 1318945) (lf 139101174472885) (lf 15772475619) (lf 1105925)) (node (lf 26940786663461) (lf 11953832472922519257092) (lf 1071986469458690218) (lf 12080783412))) (node (node (node (lf 1433759) (lf 16107044950) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 1712209) (lf 811091)) (node (lf 120409073885339) (lf 279256166205636650) (lf 14832853197) (lf 3178789)) (node (lf 6644097059) (lf 4362592303) (lf 130307766132901) (lf 1089608)) (node (lf 8560118009301034107016) (lf 113263053914246) (lf 132507057873101) (lf 1917073))))))
set_option maxRecDepth 524288 in
private def p2430101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1212023c021008d01160108044890f023c243448d85ea27d21ffc04107fd1006020840088070104201429f812a1232063c02b018d0a76049829e82df024c14e40d7812205ba024c03b009100f601e80d683b700fc0ed41d7807e075a06cc03d01b10a8604982a0837700b40dd41d9807e07621f5c02f07d506de01681b6837300b40dc41b5805a06d24eac44913a929062fe86a6947f11ec236867a88df19d4237867c947b10ec32a4a3b884e157c32085dc94730e243594a378c0a17742248584946b055c18d4a338bfe18040324a318c161a9a517c20f063128b6090869e8dbf1b7c0384a2b88361772514c23b0435289e1fb89ee944b103420783bd07c1288e1a1869e9443096c12c82ea943f02e41a182c8943b0a9450dc3430d3e286609082c8942f061418c46db80ae1d0c36d4a158a36124425e4a138d220c6a4b3c2a512cd28460b683b48d8f1b1c00448b58502015c45a8718925724ac18c47298eae1ca2507c24f049a0baa506c0b505911c9e3ad87269417189c35784c307da16ca504c545075d281e0c481870631281610d8318940708dc18c4a01854a0bba4ffc31b063a0aec10d49fd8a720eba4fdc1c90aa616624fcc217063127de15a831893eb06c43a249ef93de165a4f9c3230d3927c62f4869c93df19fc260492386420c6409488bc8c3b1844491461b8c36018c30e49ed8ae215d42a683de93d70ab41c1830093d3018402f861e93cf1384122812911a601924f2c3f70985278e1c589e18a4a1ad24efc3ff08d611e433b49dd8a1e144403249db90a60cac43149d9834a161a488c03f1221275e2a588948dbf1d6436f49d5879a10b24e9c02b005e12d23a7c7590e9d274615382c6939f09fc32d46d589ee1b524d2c54b134927360e3859c939712ec20649c98bb60c824e3c55f0ffd27160398059138702c408449c18c4e177a4dfc4fb0da926f61ba86b29377189c2ee49b9892225724dbc2b90d251b5636a87ee936b155c0d885bd0b1126ce1bc86b293630fdc48b49af8c061ffa4d6c4910a36230a4cdc2e90b39237634082ea8dc71b8c03846d58fe6146c36a46e187ee130236ac7f3092214f43ce80870ec613ac26786b10d6a12f425f825b08ca052403886e10eb61b54285880713361a6c34f8803022a23724d5c5bb0b0926a649e87e6934f0f1420949a58bd215ba4d1c49111852686275869e933f0cc434f499d8bce1a6a4cdc09501261ac434d86270bce19e24ccc5e90d35265e31486b091af159c46b4995854a0b1a4c9c19b11bd26461be86b6931f189c358498d8bce15ba4c5c1c70b3126260cd82c6930f145c49e49858abe17724c1c5590ffd26060cd82ce92ff0df4178497d84fe195a4bdc4eb0a8d25e627d86a892ef033c15682ec92eb0f742b7497387b20fbc20549718d721a924b7c3d7096925b62f386aa92d7071c2cd46c78eb61b1a45cc8b900e125a606784c092cf033c1774965854a0bb24b1c0b9059125861538325058d1b4e36980568d8b145c2a346c38d8a1b0a4afc37506460ed24aec3f70979256e19d869e8ea701c431a86e70e861d4a396c19b05950db63ac872c86d70db402f836a92b3126c27148f98d762564478861311f1256635486a70a2a243248dc48b123523c61b188f092af1144227858492a7254c4aac50f0c2e1a924a9c8fb129f1a94353851111e125364a686170c32253a4a8c5570b11253e460806506c61aa24a6c6a50d4e0d84460494b808603a2460c507118125261af82da928f0a4c1c94945852a07fa4a1c1bd0b712506313893f86fa1aca49ec37d0d6924ee0128021038e079249cc27f03d124de0678780926b06c42e085868e3f1d6c38f493387ee165a498c5590d2524be0128023124d24b60d885c10ab217ec2c3490f88ba243a47fc2f511fd23d617a88f48e8b0ad41a482d88dd31d14367c0710d9e1ba2495c68f0bbd24a63c6891d0f11249e15282ca924b0d5435549238c1e0192490c35f0d51247e31886b0923b009c01288e89237183c33e490d8c26243248cc629122f152c2cb49158a96166a489c54b0c521662488c26b0109243e22f86b0921b185403246f18eb21bc2485c15d0721242635a84670d65241e19186a8920b0ad418d46f38eb61bca481c4bd08ca1ac2480c62d0d6123fe14d83b691fb0cac34f48fb8c32019247cc5130d4923de28b86b491eb0a6c1dc48f3893613dc27148f186c20192477c6290d6523b62f487888d9b1b3407848eb87ea165a474c54b0ae5239e362870d04051c263ab870891cb0a9c471c02500460b2a389c6030d4d1b2603886c90dc11466248851907f612f2364c6c90e1e080a366c6f70d9a1c4c10148e1854e0cc416348df8a9615c246ec5ef0be2015a46dc3e909620b7c1ae835b00c9234e22588d291b316242c384550c22019246bc2170bc92356226823b00c9234e22686a491a31a4418784e2919f034c06888a8919b0b1c465c1910b15232608384e2918f033c17648c5838e0baa461c0cf097d23062828064917f0d6430548bd8bbe1794122844d00c922ee135818e91731b8445bc057116b1b2436a46c38d860022459c5650852178a305c60b0c120192458c2b506920c6a457c3830d6522b62f488ab86761a72454c1c90396229e00480710d8e1d6c37048a58dc201c2451c3cf079a1772450c02b0156049c084807300c9) (q (ReplayFast.packedGroup 6 0x93414247978f2e200c17e851b12c5272e24280570e6d1c4e38983630f3d241e53c89070f69258e54a88888fcb2c8412acb2304aa1f941c18afb10191f963f282548d93051c36447e5854e0cb4471896316362bec3f287b310b2272c42d4b1b86f21f943d9885900862bf458d4255854e1f3c400886506f20c94196825512c12c8e17e8a4696430e5435e889f163f21d4522881b0f3220143e989cb11012c7637e816695fb243c231840c9397258c021832d0a4a148c58d86b30c5e1b6445286fd15fa059c24189cb01cd2c6e3578a770906195458cc44115450956180825505fd2c5e2cb867f09792c561998b138be21a72588c3330d392c3e3aa86348383154c0e08598961b0f34585c44907d5066639388b7033227b2555c68715552c2619189ea960f138c581caed09692bd61f78b0292df126c280896f15e92c1612781e695df2bbc0b249378db61c5419882a7126d095648486b30326051c12a86c895930a0432d493791c22b2449b4b03892612f2580c27b0be2195a57fc023004a0b3255ac2010c4e18bc10187150db61ff455a87f88e971d2c2fb4afd92c60cb445b4afb864a2a02578caf109c12be62fd8584827b04f41764af78ace1a4a57ac7b5153a0c8c4b64435899e10d426a4af38086102a578c15709cd2bbe36c86fc95b3010c56c4aed824e02ac0634aeb87062ba60e38a6694330a9c50c4937926e0c12573c6030d5528661978a1895cb110c45b4ae383260b2a4b1c2a7065e258a570c2ff0402177a113c3330d3a089c17f4adf828627aa56ec387070a229256dc38312ed2b664878465081929fe1568a7e85670bfc18182b301e12b5e3ef8011002a004c3ab4ad58602132435a4143828602840784ad38086039a4e6c3f713992b460a4813f01cd2b260a28ac8959f094c101473f89e21b2c39f4acd80261d0a539ca730175088e0ba822304052b2e04c8495097d0dc62ac858a847f08fc0878370926f064c10140218046008449b80e4881f103c3f44ac9854e0cb416486cb01361bdc07849038a46240a563c46509792b16291891e9587080c1824a958a021a94354849b152a279a560c8430c5220fa55fc6a90d4e18644604abd8e0a229255dc54f0a9a1b1a55cc5590b0d2ade0c382188ddf094412c81e281ab0bb451086ef01a92ad62af85de956718a44304ab18b1615643c94aaf8f16180c3c94aad8ace2aae10685de95530054008803e954f010c0f34a9f8aae17ec54f4aa58ab2181c2c54aa38086103a550c557153f16ec2c34a9d833615d254ac36311e2234c22a84e7152a12d254dc89f1522226254cc89f0c5222624f3c6a90d4a279c2714a9788e6275254ac0ab14912a4e2a988a6865b0a9c1964a918c5222ba547c49900112a361bc86b4951717e402b874c95131fe43e388b8950f125c3424a85838a0704453432d865a2a0e0cb82c6950309fc1cd4a7f87060bb253ec47907fd29ee24e83e707a929e63c587f7129e223a53bc387070a22e253ac94f110d29ce37686d694db028426a494f94da1454289860b129d29c6152868494df1fcc00a801100261cba535ca6b01dd29b635286a906c6182a377c6ef0dc529ae37988a494d30c943da4a67855a0baa532c2090bc1298e10b892294c3033c40b4a5f818a0d7416d4a5d819e130a52dc04303d1296630e806514af0fa42c54a5584d209b40c74a5383aa16e2528c2171466177a527ca330bb91ea62f287a90431293623b847307a9292e5228852948f29145234a4982ae0422523c93d108d26264c4889a948b0e0c35a4a438ace0adc3494a37893a159434949898bd2223a4a9c0cf10211f5615c849f0d251f461e683e30f911f36020803f0b711f262ee87a90c491f162ef87c18b161e960c287a48f7b066c47047b985ba0b6c12081b68f6b0a9c4c447b186ee0e6a3d6c42907a91ea62ee823b0bc91e9611b81b48f43228c2ac83e9085617723cfc6bd12a500763cb801c8f371e0c3d447678ef61e923afc79b0f411d6e3c9879e8eb31dfc3af47578ee61d6a3a8c76b0eb11d263c787568e8f1e2c3a847438ede1d2239dc7770e8d1cbe3c387428e471d9c39d403b8eca1cba014c029007500c63b08030810b007c391404980520122023c089008d01160448044808f00cc02340458066011200ac0150109004e009808480230044042401d8fa200723d4c7bd00391e963da801c8f431f5400e479f8f9a00723afc7b900391d6e3d6801c8eb31e9400e47578f9200723a8c7c500391d263d4801c8e8f1ec400e47438f82007239dc7a100391cbe3cf801c80f701ec00e407980f20072020c041003900fe01f801c807700ec00e403180620072391c75f003901f603e801c80af1c8c02b40718e8601c236cc7510db11b2e3a886ca80131d5c00447018eae1c02377c7570ddd1bb63ab86ec8e1f1d6c3a4470d8eb61cea382c75b0e5d1bae3ad870e8dcf1d6c37546e58eb21c3236ec7590e0915563a3855480e31b9c03846d98dca01c202bc6dd00ad1b5e36b80568d971b6402b40098d96002246dc02f11b5233e01a88ce915300dc45449df8082277a4fac559146d035601a80d4850b02341424283811a0a0a143c08d050d059e045816682cb022c0b240bb804602ea05ec02301790a060468280833f00940cf41a1804a06820e6c03703990f7e01383de87c3009c1f04485811e) (ReplayFast.packedGroup 6 0x2c017802b003e1cbc24d84f70969007e016801f169900b6007800d0016146c3cd401f8eee1044015802d003e1dcc1a482de803f1ddc007800d0016027c3a180ef0f160f0400f875e83030c8c4d0401f854a1d943b0802f001e003400f800b005a1e4c3b5878f12a2155c2dd858b0efe00742f382050d361a742758343030218b451088a5116e13b45bf872e8ed70a943b2802f001e003400f800b005a071c17583890eb615642c585e70bf61a6c34e801d06860d0431486550d62167421d89128783003c006800b0e8603bc3c58aaf005e00b455840ef85fa003c006800b07821d7c1a780ef0e661c74005800d001e1d7c0cd82a5072a0b2c163811f068e0154115823303d22a743ad800f001a002c35e8a41003a196c4878407090903be005800d001e1d7c077876a858b118426a40ef854a066c16582c7023e1e4c37880b701de0b142478b5c8783066c15282fd072a1d9400f8b2905960b1c1a18783116e1b4c36b87190de21ca43c9876b016e03bc162867f16be15cc2f483c107be296c50782848f270e2c176814b0d691e0e2f98a9d0dcb10fc34d456d813603ba162c2a50ec2007c3428a750a9a1b0c06480b70151027e04f84eb001e003400587830ea2274c247849b169e230a102c341162507261c580cb05d906063b28761003e1ac43598655029a0e2424084831171027e5c1877705fa003c006800b03020a6c35f809f0eb10606017800f001a002c016801d13321e2c34d875b0bce0dc204fc09f0f161e4c5c3409f854a1d94007800d003e002c34f869b16520d0c2f385f30da622dc3ad8b630cf219d423f85bf0e92152c342809f059606542b684090eca1d8400f83f507e21b0c05282ed163e2daa04fc54b0dca0a943b0801f013e0b142b983d90d8607240c082eb04a608125c3c02f005a17042c64b838eee002c006800f0ebe0d3c5c14b85893612d25c1c00b001a003c3af86bd15f52e061a386cb0e411dde3bb876b07060ab4463878296ff126c4e94b7d8d961c841a24b7b8b3a15444674b7986920c625bbc5e30eb52dd631685230d6d25e635e897896e70e7c08d839a96e3263c2ee4b6f861a08625b6c2771442195a5b5c38b11492da6291890096cf1af43544b4786621a72208c00f001a002c348802f005612d4275850b0ebe1a6c007800d0016104400e868f005e00b45a3441188221a44017802b0a7a12d25b2c38914421aca5b1c765001e003400f800b0c4e18dc35986b10e920e2448989168ef708542ef441188221dec151837d05da003c006800b0ea2033c3cd4b558a2e291a5a1c37d05d5104634889d3001e003400584110ebe2d545a1441189d6003c006800b0d36179c3ad8b6508222d8c35844118d1e189c35785dd082213ac007800d001613dc3c1872f092213325b2c00f001a002c35a8b6389ee2d3c3c14b6193821aca3c9c5fb0f252d7e0cd857096bb00bc015850b09692d6e14d81fe96b3145c5224b578a9a153c3614b4396861a9a5aac5fd0f252d4e202801c96a318a432b47b184fe1ec25a7c51b0e5d2d3649e877a9697166c0668a84969317a400e4b478bce17a42c5878a968b11cc2734b43801a002c1af834f057d2d06303860500c92cfe0e3855105de03440044b3d80c2017c31143fb87f20fec4534b3b86ca0d9c0324b3986ae0d644ee806508aa1a9259bc12b063d2cd618d823906412cce0d88586833312140cc873496630cfc0b183a093971a7434d833f067a10ec4e54b2f8ae22cb634082c6965706c4303860505b20b74098806496530d042fa869c94eb153c1548684880b152c31484050b2d244e01c8b28880b18a43588463080a00e43598913029a152c2f48a750caa1b7c399856f08c610e42424b29916e2c8a202c6290a9617a432a84050add244e12b8912964f032c4544b258ac2158c3ad4b2388c62c860a688a4963f0bb412b82ee87df124c1f784c095ff02dc15582c8958715fc2c084588f531a3c3d44ab58a3e247a4d5c6370b6125be1f489aa881f023c044840e926f0a6433c44c98a1613dc445425584aa064c417838309911f6e11182fe89931db43ed84c90d691f960bc81a089930cc4153899f0d3a2c5426483010bde045c39f4445890611120c9c255148a064c3f244c986620a9c4cf84c90601241e2f4865483270cc4153899f0d3a2c5457f82c711f628642f385ef0326241c17f86b30c522ad2483ca19054e0cc457f86af14ea1b4c49b86e509922b0a3f2c3310f2a20043da832d133e1a7450c84430e971b6c3a547dd89da13bc53b46e987960faa293c6e90a4d1e5e19189d08f0f0f4423883fe8edf144435446c98d6218a444a4255854e095441887db0f4e20bc3b7882106f20c9435a88fb0d6624243138629105a20ac2af86c91052180c57046c9864a0a9c4b082ff060206540ce86c88edf0954418882d0d7a1dbc3ee894e84ab09543f283950f2e2c7c522878712de241a53ac08f011a19624b7c5170a1625bc04880950a8d25be389887c91f70e143f9c62f0d65185e30b88fa8f0f2c843f9851b00561e2c4b787868fe7145c28d87f305fa2a5453a4b218a2e146c4a687f3812202543f984fb0a8d253638988870f262532389c7130ab2180c016802f0b15241e285890696372aec3424797913e29143cb887e95f7142c3544a79807200d426040478da2011a4b1c1e903ca))) (q (ReplayFast.packedGroup 6 0x1fbc28b87d90d6a0dd42638093010e1d8c4af83b506461a742f785f10e7e048408e8b6a96271fbc3ec809501221b542a3851700ea01cc03b89a3934629ba563c6b5097f052425f495f8126024434f895f0d692afe0b2839e84ef09dc55f49f78b0a162c0f985c8938b0dd435a49bf854a11124d7c62f1471260e19e8b129273119c56348c989462322480c79d010e0dfc1c088a4914306ac16f47f786fe18cc35947df808624e239ec5d10d62189c3ff85df0e6310a44c1452d8162271415d872288bb0cac34e4303867a0e6a066c45d08ce195202ec7ef137e03345de85170d7a01d4039805b00ee017428d8a6f06061ffc4ac849b09c210a41f58bbb096a175457688a1072227da279c5710d0211161be88c6882f10a427040cd935e1fbc04a8091137e151c3548517019a1f7c1af83550fce2a343f140cd8fee025404889bf0a8e01dc039852d0d520c8c2638bc50bce145c24d87d90fd62cbc57f8af50bce1a5c3ce80870ec61ffc0ca819d0bfa1b1c00488030e62240420b844505921a0c35880cd0c5e2292222c73d010e1d8c05a80b9096a1b5c27983d7088926be4d78bc5937e1a925ddc9bf00ba126c5dd8b94860726fc5de85170d7a1f9c2e8895901d61ffc3018ae7064624fc31386af0bbe080418883030fc52ef635e89a89307085c3914969845a0e6a3fdc5e70ca61aac191839a8ba301744c18bbd00e601d403b85d114de1ffc2af87fb0fb21fac3f783f7092225a22e9c5fd12e117462e98807137e1a3425a87ff0ace159439180ab09c6139c2e88bc38a621a922e9c6d50ba528b6083831e8ba7260c03b807500e628b456b87ff0ace2f0c2b287230ba61a3425a80ab12b229bc3f78549092229c25e1c05d177928b63ff85650ace1c8c346805d01862ef425a49c7868628b416745d3938e260c3fb8517012a024c3fd840510061ac435a891f0c4e1ffc2e98bc18a6219e22e9c3750d1e15243ce80870ec6179c2e9869b0d3a15bc2b88323024608bc21f831914ee1f8a5dfc10709cd2ef61e783ea972f0f3c5cb4b1b940e075a571c2a915c50b9606882e5163516de34385b69777016c02e86ab12b222841aa8aec977315cc34082ca976f0a6c33a4b6f8b7a2dba5dac3630c1527de1aa89f69617228c5854bb3842e178a5d6c2dd05b204c45d64bb1856a0b645d7c35106a601925d6c24500c922ee2b385cd048622ec4784bab842a0c6413785de8fe7093c3f94ba98d361a7c2f783350da52e9e345831b064204d411c806496972c5c25e84c30c6219fc249849516952e962ae858a9747115c09a8064951f125c5474ba1824a042a5cfcb9f0a2223e446a83570d4d29ae26a84cd028a045c5354b9f8d521a941ac88d4973b182c1b386a8973712d42c182de971f074c2d849758be625d25c4c6b312121ddc12888a4970f0ae42af868b056e1f3415a87a9089a0f341e885af0b72075c4da8b6f8b7e18925a2c027004a15d25a0c56b1659250e1c188af05d6189c4a14b3b89362d144ac4b398fb2004c00a80110ea12cae15282ea957f09f445c400b80162ce2554c00b1675185e0058616952b002c5a04a31801628c2531c00b1655279e00589e694b3002c55f4a5180162aa2527c00b152928ce0058a5893bb002c52849238016298a03dc00b00f524360058a4e80f3002c03c407d801601f201fc00b007d010600580408f9b002c3e6461d8016187247cc00b13b923c6005892291b3002c51948d580162432460c00b11f11e7e005879e917f002c47848bd80162302351c00b11a91a8600588d880cb002c032466d801622f2305c00b0c150eb600588be825704d4095831c8543002c3508b8f0d521a445b78b89172e12d401f80410d161a3c35185b50e921d1c2f3807b0052237c0c88b8700be03143ab89930e8607e40fd866d075a0a825c3c00b16de1c8c5c34b8f80161a443508b6f17122e5c25a872302622e1a351c6a1171e1aa45c48b6f0d222e5c25a81310d452e5e22a83ea972b0fac25a4b8f97121d1c5b78669003a14c45c74b8997122dba5c7c00b0ad21a443508b6f0e461d6c305860907d612d434586910f361a84347812709c61cbc5c58b778a361ac2351c2d1018d1a860058b6f0e461a843518515171d2dbe285800b00f61aac5b78b950d221a3c03e8b97096a2ddc5ccc44908552dbe11c8b6e972b002c35286ab00f214c45ca4b9786460a8c05a82d105921d5a5cac69109c6234409481089727142c4b84b91846e08625c5c00b171504be1af812f0d512e3e518875a971b04ac0854b2188ba2c825c5c6270c521f343a4494f8016253a5c4c6030eb52e1e305875a8d6f14941c086b69707157c31b85b2819b033425f81418282038a4a7c6bd129d2dfe0ca82a905952dae06780e296c7157c321877a96bb0cdc0ce82ce969f0cfc5a6c4ef0d3d2c7e29086b495630d0c05c82ce948312445204aaf87b215342b94a8384e60e6a520c51b097d283e244867293a7243c24349518da201123c7c51b0d691e2e270877f88f617723bbc13f02821ad2126c25704991dce0be8173058d0936126839a8ed727cc16f476586aa0b7a3b0c3371505104619b82c704520e6a1f9c02f0dc50f06191831a81df1c040d0409f88c6165a017c709039900b6137839080570cec1cd401f8a460fcc25e400f8d6a2424293400d86fa23ba005c00f001a) (q (ReplayFast.packedGroup 6 0x20923e8c79b042e0c6419083230252042c54a8081172e2e642c58503832206ac4ca88388587127c24e879b0ad22e34161887f0a060c8c43e87d10c4e1acc1be885b069e27c444047d18d1a235c2ef83ad048a1134312450390fe126c24f849d0f361a44344868d063e0c640aa837502161acc030805f0c4e18a443e887b11ae177c5f2862514a6253c1c842c3893621dc5c6849f0d221a3425388810fa20c8c281831f063205541ba810b17421acc35a80610c4e145c43e849f093a1e6c24d86890d1a235c2ef8be5085612242a386690b5e0b0c43d47d18fda1eec3c0869d0d3e21f42f385f50be613bc2ef86d30c4e18dc35986b110f6053428f87d0971b127c24e82e30f35174617d82d8894f1ae45c642e3842e21f2161c49f093a1e6c10b84a70d22123c34682c30a961a142e882e30d650b0e2a586270c52177c43f85e70bfa22042b881910d0a1a7419182c305be20e2602c6b312121d4a4b4c23312d12ed631c863b00212ec65d885650ace1d0a5d8c5dd0bc609a431c8acc80b301645da48bb80b222ea5d1c05917452e9e02c8ba6973f01645d84b8d80b22e7a4a7c059129d002e02c800a95530164554461780b2185a4a6c05912992a5602c8a9494630164518471380b21c4a531c05914c5279e02c89e694b3016452c4a4f80b2293a519c0591465277602c89dc92470164491490d80b22432009c0590025004602c8010802b016400a461d80b2187247cc05911f123c602c88f091b3016446c48d580b22352460c05911811e7e02c879e917f016445f48bd80b222f246dc05911b51a8e02c86a28d430164350404980b20122032c05900c919b602c866c8c17016430543ad80b20eb2281c31f063205545c644ff80b2140c27f80649807115422b84b4975b01640d88b330b1211545d64c0186fa21925ffc96b0d020bba5d7c059175d04d609a836e97fb091412182e087e722bc31488fb148a119c1c182ad14ce1e4c1f94bfb8dce1bea266c37709992fe620e84e0959b016400a8acc946b057451a4bf78a962fd60cd857297e709b40eb4bf180b21424286806497df13fc2734bed8bc61774134821897d701640098011002a1cea5f4c5dd0bc2159c5f3c26704312e7602c8b9d0d492f9623883d108552f8e00d842504352f8602c842100ca13f407c84e297bf0af415d875697bb03fc18f48e7841e177a37fc6bf176d1b7636e86fe8adb120c1ee8408899b0cac15688fd08ba2c54533830105fe110c08b86d3049a05ec473414789a613340a3856c97b705742a34bd980b219d43398299091623e445f86ac85e70e0c15682f297af10144214bd580b214dc0b688d90cf12f4e1208318898b149435a814909892f4635a86b1099a096c2308752979f0ab44194bcd90aa17a44274bb380b2004c00a80110ebd2946136894380b22942323c2ad1285064e0ee81928b6f016409380648b6716dc2d946458c8a020c3234199811e06621fdc03907f52a1601b8a8481270f3c0494a898f1a2a224b7c60f12dd2c860478b20964700e45914a538ac6294a5cbc567176529ee2ad8a7a956f099455b45798af22e5a5c8c18517212c962af8b24979701640098011002a1d225e4c0590026004400a8766978f0164008801500261f32488c059122129460098a50978b0d3c3544bbd8706299a5ddc33b13292dae4af86aa96270aec3494aff816e0b2a4d1c1911329261e25a82d30d25257e19189949203006408443c186ea0f02403c2f505b1200e1be8b2a8fff08bc11581e28fdf06240eb41838306075a3f5c185036d1f9e10b85de8fc70e741d0824f05051f6619e869c82e7153c0b985708fa31b7c3cec6330d66095c2e847638a9615ba39ec2a5118d1cc600c80c68dab08b411983a08d6f08ac14145d18a96166204ac32303220b62048c5fd0d55021e2fe86a480b301643f540738bce232a02ec11d073901663f7805900ba201c03987e306f20cac0438763073a1a743ec816311fa1e3c1cd8443045a1cfa03bc0cf144d01d615a869280e71fbc048805d00b20e54360864f100e025436a879d010e01d403980770a621f6435886b30d6e1744291851b06ea0dfc48086df14de1c3438b849b09c2232439e87310d3e110c27880511662048408e894b05051cf636a80910a62232424d84e100ba201c35983750d3a1cc619187ff0e620c6204ac7ef00b21e7404387d906fa278c0678909012a0bc412c88a48e47124428d895c8ba30a8c222405980b21fba296c4ef09da22da049c3e70fa1016604887e70d7e200c3ce80870fb20164291852501261acc31788a5012b1e743b180cf07de0bb415782b10d8d024e039807500ee02443f380590a3629bc24d85250a461f6429886bf10061b543ce808706ea0e0c3f184e112b2033c4d783ef114a1ffc083879d00ea01cc3b18077085214b43918171042e1b1c18c832306922bfc56b405b8c96177a02cc0910fb214c403a807300ee268c02e88070ffe1ad436a849b09c61384214852d00b2179c4f9809280b31ffc35886270ba201d4039805b00b2177c04a8219002e042204ac1070e79024e1ba85d506320e0c3f140918daa01744038095012602442a3851712be200c4c387e70d621ad431383750cf20ed44d4c5e713e5261e04a80910daa261c2a3495f812a024436a85470a2e26a402e8807012a024436a85471626) (ReplayFast.packedGroup 6 0x21c4551881698bf083c2f14c5d8b820faa62dc2bb0371316644088450e7a206a61cc2b51871315e610820f0bbe178c213864a94b322f41ab8a5898ab1a4c52182b900f1036627b80d8982f020460b4c539096033c405479f8ffe1e7a61ac18f00f530ae198832b10693076059807895d3215c44c8ae91061299642788fd10bd1fee3ff82da8d7700540098c3486270a6435d430b8d36227206cc37501b230745328c2b0aee16041f388f70936308446487fb12b201f4107830b0626177c12389310cca167c3254c39975e0b7a615cc1317d129965328c2b183a15dc610839294cb2994615839297d3126c585cb0d09c1299660e826f161609bc5328be8983b036460e837511ee232461c8c41919231042704c51802211cc3b94bbf8eb61dce2518bbe849b1dcc1264c37912a18a444d4af390e220b444a887d15e6205a60ecc1d0726020c4ea8c36989f19245e34c4d8ffe0b7a625c85704aa2112624c84b04aa20e2579c3f715e51da60108768983b02044ea8c1c988f0a9c1928300988b210412a885291cb23943ba4c438d26138c27080b1188327541e6807c978314bc5e04c3f87960ffa61ec529002930ee008801c987312843ad4c3781b20dd461888f709c130d6008875a8d771aec33c4c3381563062618c4a1094601ea617c9890d39309e2278678982b0184031836e81b303646158013184e3052616c85f067620f260ac49b01b2275460a4c2b82ba05544ac4c2984fe217a613c56718413096108818e9847262444e4c2184de099c2ef4c1f8d7e19e260ec15d02aa139260cc1270211036604080d9182f020c1c94b3b917e1aaa06cc0830576036459d8315182e15742c085c10b76306260dc19b10591b26364889a93af275c4474c1983b6063a06cc2bb0102305c2ae85811676126c1f48315061603fc349818f00ca169c06c8247052a172260bc01b182e10641f54c17893630562708c138a2e2712608c5a7031d303e29484e0981b0d640324b8b971618a459287489817195c32a869d0d36120c091822b0e7d302621d873e980f22a41754b5396a61d1a5eec065084224320a9cbaf17b903661358390815f054c05780d8882f128420b479f83620bd4170476f8d7a1dbc3cf4be186ca18543534765856a1d925d4c49b167627542734ba1941a12d20b7c6790ce6097411a85c102dd2e4e34982b7057201025b3c1ad05c12c562dc85b30aae172a572c71b0fc52b5619d839c8e031c0436b4a7d802a0044009879a94af010c07241e58086079214ec23d053911ae23583fe924314ac5f047ff86ba0d6c03247fb89361b764ac84e101fe1084032424d867609341cd82c70822077c0e686dd034100ae19d802b073a22ac4ad822d1712047457247dd8942128c3a447d186ae28ba3cbc6a70d4a144c554421d84720872296c1a305b112ae35486a50c262aa2254c5b114fa16d2247c1ab0b150b0e195837911fa11741ce839b09da13bc4b488b7171105c60b882c310961fb43dd848f115e0ab41c1879305d62884342859118090d8e19882a715aa267a0b8c17111020b0c425849b10ee1fb43dd8781061323ec184836307e718b428f86b086c70e1c58a87dd0dbe2ea2184c8fb162a1ad448485210dbe22942968ba8842713bc45c41a78426004a0b8c691034e0c2442d817106be12a20b8c2c310960d8c24f849d0f3620e443f81710fda1eec0c983f286130b0c4258379061221e41b1887f093621dc24f849d0f3605c43f687bb0f02123c54688fb1212148436f88a50df20ab41f982ed0d0a09fc55d839f16e603240b244a9980e0b7c25586ab0c1621f20d3c2c3109606440d388390952258442d44a98a16069c161884b16ce20e40c88796834f127c24e879b034e23e4254885b0a071af449044a9893e12743cd81a3104a069c47c8191061221e41b1887f0586212c24d88770fda1eec3c0827f06f22a34290851f11f61acc1cd8b730dbe1fec19386d30cb610e42ba4363972617f443e43098586212c24f849d0f360c240d58839032206a447c8a570f2e1aaa184c30914ae1a3435584a90b150d861ff85b886131a34161884b05c620e41b0836310b60c8c153849f093a1e6c3488309031e08041bc82fe86c30b8c41c82c31096127c24e879b0d221a343ff823906c2063c42d8309837a0ddc59542e385c60d941b387fe85c71a4416f8c070956185c35542c38d1a0b0c43c87d117420c8c171837506121acc253862711021a742f385df10f90b8e16188790fa22e8424f849d0f361a44281812905c60c82281c2c310f21f445d08323093e12743cd85030c3a1a34252858a9743127c24e879b09361a443468ba118120c640c2820b14653026171831f02aa042a5d0c49f093a1e6c348805f17420dd435a8517094e2fc444082e3063e05540928c09032206ac41c8c0b00260e345dd885a9817020c24485470d7e0e42604c6910d1a063c1358c0900252e8624f849d0f361a445d04c0989121a342a384a50b1619a42c44c078d22031416f4be5869a0d2c0324ba185c60c625c6c35906ae019252bc60310f91f463e8887c8fff1a34032861714ad1f4624d887710fe0b0c43c849f093a1e6c3f687bb0f021a44344868d042e1f441ba86b312121ad431386290c5e148446b85df10f61b7c2f38a950c061814087888117ca1a7434d85b909da06f40e886d30ffe)))) (q (q (ReplayFast.packedGroup 6 0x1ee63ad86910d1a2ed2229c2170641062e03b80d9056a062c22984b309fe2ebc5018c388317126c03b84b118c231c428b83eb089e018c5868af10ee60ad4294818b137616fc4c28c29036e1ee416f834905f530a629485170026320461a49bb8b9630a4358875b164a26ea0c5c0d9093601dc2588c61056a2c343b98c710a52145c57885c30b8e1a543498c250026062c0c6829118eb263c1384c258a2e3092630c581188b0fa461c4c2b90e221f440b8c2b1059310e1be8862986b24f44314c2b819e295a614c2b50ac6068c0e88b52984b1d643a887490f36303e06789e497d7145c5b84bb58026073c5a94b7b80f601f403c89a496b31e7445c4b53984a004a58bcb9700fa2c562ee8bef0c952a6e03d807d00f22d4a257ca9b10ad01de257807695031a7c403cc2b195220ca185c079194d01de1858a81100e01dc35286b90211201e403830b150316f42dd80770d560c8c35286bd07d22aa43d8c23f0f622a0440f47b184aa20d43d8881c9503211c4e1c37d1501201e18580770aee201c2e083e913862b3e3ba87e11092214442a884b0c520fdc58b852312662dec4f749c389361aac61a89138d2a1a4c4e18b5909c5201e35286b90b910a26542859a80ef0c2c03b82890b76198e2e0889510a62bac41642bf823a0e82144c07706160afc14446478ffe201a144c2890b0215dc6228c7d0936236c34582b718850dae05a82de85130a2415fc5bd02110a265aa83d706d611fc630423f90aa095442142098d122bc20c4c85106f22182084cc3718ed01de18585810aee036403b85bb0b82126c3c5823f03120a242ef8c7f0212256435f8208851318ec5da8bcb17d62bac5664189847e0c2c2bb80770b02062211fc30b07d202c403b4209841224dc11c82990a6e0ed2104c21905262f020c4c49b0f1606242ef8c7f021225640b7c5310a5e05ba084cc291466082408441898c4e18ec5e489b317d505be0b785de816314ac4ac8103029e1984331854680ef0c2c2c08577047e01dc1f48189016216f451d868b0512177c5e3826507fe2c52144c6430b42191c5f540b194760a7c058849b0d26167c2ef8c7f0512256428b8a4517d632446438533026e0192144cc2900ca32440844189861615dc03b85bd07d20f5c24d8af1098e14ac4908959043e040c313859f0d2631541518c4b194a103c35886b3115e212440f883310aa202c60589af143e010c2f78913081502c65aa836a80ef08fc18585810aee17241f4849b0f160624655807712b21a54349828909361a5434985170f1602c415f898f18fd02c65218c7480ef126c3c58c330f3e1a5434980b1057e31fc31388af00ed0626655849b181e0a7c1b586950d2632b40c48289815a0044299828883130afc653818918fe098c5674cab893630d23c5c4270f153246104828b8516091a63acb590e751dfe213877e95672acc432428997de137409b806504120a24123436b8d8225642a38125192108fe18580d906d632bc2de832307ae131c1f487ff179e312c6528c7512b214cc298840f05f232ac11f83b698eb0c8c34f869d08862f3c26380eb081e32ac09082c918ea20ca657c36b061615dc1eb83e9195d32c64c785de995f1ffc24d8c350d2a1a4c4e189590a2e2f3c19184c7194a103c35886270bbe08e4032810f1956291442b4cab8d3a1a7c221873f0be208c44ca8842982b286439f49c38252270a1b5c30b0b0215dc60a836b195616f451d849b195e32b634582b7057231546564caf89361a4c2cf85df0472019406282fb05b932ae185857709360dac60a8c0f186a32ac15b82b9195b01ec6534cab8936325634a8692986b303c2958c9509c5303e2138c0e828b177c5288c350c9503c617f814501e12b3e02482f703e90c161828acf060101de4248851109601dc4054ca98676211a653c01317d62ecc5e4801d010a00ec2664ca591c61dc2614c05f01fa01ec10c430b89360c2a5e1c701033d2c2e614882894a72f1c52987cc86170c2c2808bc3161531ce17d87b88617126c1854a4985ea0b72185ca4918e60c2c28b8ca0990f2fbc2108c7f0bbe08246434bef8bba09a42f1430b97de0c2a651c8af109d32863588c9f993a18a45228854993b29144284b5380222ecc5e5801316a5326e0e7818e99330b2441e49a580222ecc5e580130e8e269400e4c97915e215a64ac07f0c96040a5f7ca3b0abe2c341f58c710bba2fbc030864302ae0422185ca4918463254275830a992b31f45f44c7798ee1aca649c1ad05b132463608547029e035a647c40510c93236294801299170df44234a4989362922644c331060931fe2b381a70bbd292627b8c7f191231740308063089231c42738af11492005c5da85e104320a445e04aad95e21084081852b12b1040e07c8103155a0192644c98518fd321e0328219018201ea642c4e11906139a4c2cb0d0b8e18dc4c24aad955a01e25e7c2a5179d31fe24d8c7e9907055c6194c818c7e0a4c60f4c7f98e631f628b8a4a98f731b435a4c798706215a63bc38310a531d6156838313d622bc53f8793044e242419a8a21006a22e2639c4f7161531a6634884e98e32c341f5845309c131be42b837910cd31b6429837910c531ae0cd8844821300440844ae990ae219c1bb8ae898d30ddc42f4c67986e1aca632c52908f9316e15a8c5a98c7167c3494c61905a) (q (ReplayFast.packedGroup 6 0x1ccc39a872707c203940a586df07860f963198596879f156c2ae875a86af24dc032431784820c72188c4a1002a0414274420b8a7e0ed202dcc5f041e1364213820b166a016c18e430f97ca0c72186c33b10c501de27b807684170aec1058320851714a42958014840f223c0f7c841153a20b20ddc293076903663fe873e80ef01dc1e684a101b213820b7c4430d39036603b83cd01b20f3c0b78c7c8317276c34e40d980ee0f3406c83cf02de062c1a7818c83171aac06cc077079a0f3c0b784a109ce2bc40c580ff03de227461189f301fe0f8c03281ef0b9603640c682950a5200540dd81f313fa0ec20f7c58107ca019428b8c35187a0d2c0ddc2070515062e298818a837324f442f418d8a2e30d20c5c077079a0f3c0b784a109ce03fc578851701b206342df818b056a06e41a48c3483730f3c18c81b904ba06ea0dcc01b03de086a0c5c18d00ee12841e68af109ce03fc1e7816f031616fc06c8c61003606e41e783cb061a0194227830f0c7e19e412e825f06321a2c2dc430f8036005410d81d706321a2c614430d879e07bc14681bb048d07be00a81ef046a0c6434587ef185107be236847b0cf1063603b83cd0942139c578818b0a2e14a400a8077079a0f3c0b784a109ce03fc06c85c7052206340dd8319186a28ec2278be48377081c1348c2700c906362e38291061e0c5c0c6824700ca113c4c78678831b07bc63a418b81fe12842c085bb07ca01942948015040e0a34123830f0d2a05120b7c4a115e21e2c5f78014828b15dc3494077831a06ec24d807701b205142eb818b02de0c342e2877309ce01ec03e83110c9617820b7c1bb02de062c06c8077031a05142eb83d706ae1714355877316f50d5e0dd818b031a126c3c58b15031a06ec0b7818b01b201dc0a285d707ae1374355831b057a2dea0c5c077031a051428b849b06ae062c62e844909ce0c444c785e083170d5c06c8077031a05142eb816f0376126c0c584528baf2e5c26e81d488a70c8c22985c50ee61d5c50187428b8b1a3c26e89c888a70f5c22984dd0a2e171419082150bb22d845568c5086af051428b818d00ee03642ed835718ba01840318449089e1dcc468868f0632175c49e87670536307a468c98f17b9176e15d89f886af05bc0a2818d00ee062c06c83d706ae15243478319063628d42ed810717621d5c5fa874686af06ec0b78145031a01dc0c580d90a2e0f5c5b884dd06360af45b0416f828a06340dd849b00ee03642bb85810f1605bc2e08357061b114c224815b88a613740ea878b0a2e016c190820f042a0194098830d02b63142186c749132e007202dc2bd061a01ec02d435791a209c628b8b1509ba0c6c345827082df16042bb8145031a06ec03b80d902de0d5c468c2bb042e281c0c743578a2e2dc426e831b057a30920b7c577028a063424d807701b20d5c22984490a2e05bc2e2c30d196105be22984dd0642083c2ec8065069a05ba229c4e70622178a1abc1bb0b91075615d845282b7056c0594145831a06ec24d807701b20f5c46484e109c61b740ea8449084e041410783570b8a31740a28319057601ec4d24145841e041446488d1048205142b38a9a8b8b0d5c0c5818d00ee126c36e820f09c604142708427037603641eb85c514aa0c644958c5b0cca091a52ac8c911a209045b08567124629540094b618eae1d1c3a48bf70e850d5e03b818d09361b7410785770bbe1604270842703760d5c123866504c6192a1abc18d00ee126c270842709c6041436e820f0aee177c5288581119223441a58c4f0ece15dc1be8b60831b2efc03b84a70319084657a88ce831b126c03b8beb152e2bc41ab82bb01b208445df818d18ba113c031818b00ee126c5f58a9709ce03fc28b8373053628ee4c78c1e831b2ea40c5807709362fac54b8af106ae0aec06c8c610632281c3d2818d14752fae5d4849b18e12efe0dd8ba90b85084618c821119192ea603b849b06ae06ec2bb82bb192928ee2948b52937730dc62186b28f37145c3644357893601dc6208a97177d075624d80770dba0d5c35541bb837607542af849b161a2fac63847518a2e263a0eac1bb0abe126c03b80d903aa0aec491859f1261075624d81bb00ee075457386a506ae14c436e41d5893606ec03b8b630abe16ec51d80d903aa145c5b8844909ba1d44345831b064208e4032834d02621e6c0ad8c1c8f37145c3afc93d17911d464988271857a00745c586b083ab126c0dd80770abe16ec0c584c711921b743ab8031010a00ec00e87590ebe087c10782a50bbe189c35889af0f261e6c2918c0b114a17bc45b8a1f0ea106ee24d8077031626ec13885bf161a0fac5d4877300c606ec3ad82bb0ac607543558693062230420eac49b137601dc1388c71161a2bc40c585bf0ee61d6c1f5806303760aec0ea845b0a2e10c435a88410ffa1f2c3c8889d18360e2c1c48343068222e2630c323183509c64dd849b00ee03645d48105020e1d6c2e5827118e130a623b847b0b7109c60e88563057614a400981d5042207c4631827083ab158c5a981d5002526ee24d80770aee16042dd8ba907d2041408380ff00ca26ec34985a71852313e105818e985326ec03e8c2893771a2c15d89ba98531a4c2d38b530eb5306e420888f183626525dacc6b1061280e3a3819b132926ee03d807d00f2313a4c2c37d10c1) (ReplayFast.packedGroup 6 0x4245c2810318311c9e0088acc8ddf15fc3e88c0c8dcb2aa4355466391b20d5a330cbaf056a15fe18d831901fe15fa325c6b30c66229436f88b70e2e0a0c5b9424f8dde1acc127825703c518862fa87d88c1b15943d645d58c4e262a2e9c4430add17260e381e68aff083c03245078bfe1084257c4f908b1017619f805d0d3d12062f986e50ec511f601c80370b350c0e27d85d284e318cc51c418d84f20c0a0a7c3d7131a01da099c2370fd5035e0a7812501ad04260618b8480b7114c0c681090c0615642c5819108fa04cc02d8271036206940d78bed117a2b9c19188bd0f16128c4908913159d09c6229818d0212180c2ac858b08fa016c4a7860304e20c8c3d882410c0615640d58aa908422fb21acc8af10a9042623e810900b7063402d861706b2141c07f847d0c06319c364851706ea284c271447d831a183427d897088f315442cb418d8afe063423e8453098e17240d881090ab2162c2f38481095e06c455285590b1618142f3869b08ba13ac23c869114c60bd455988ae88f322bc64f8ab30a2e11e43cf44818f5e1f84424885110aa18a432a86b30d6226bc240838b0c8a149a039cb4700e623822bfc47d0baa06343108bcf0ab20e0c3598ac115320cc45a385e70afd18860c68bcf08fa212442888550c521acc310864587ee266c513462190a211f442a862910661acc1be884706ea1e4c4d786b10fc21ebc2ea84c70c42179c06685268c4311f42e4855908a627dc2c5819103e226541918a09076117560c6847d0211136e61b88ae88fb114c26d847d0bf615642c581b3031a06ac2e08bed0852175434a862115d61d0c25189b68c431f744db87488bb3126c06287ee8bab1cec25182b9192910e63678737087115fe17f86b30402270226dc18d08fa17ec2e0845309b513962a98b3e838b071458244db89ca136c42844e58ab2139445744db979e32942ac87af0fc2207c41981c7118a0bbc1c484db09cb189c3e244db8d6216640e0859d16461544363809911960b2a21cc40b081a10e4243447d831a198a23cc5b709c5114e2be807687c3214c1988840879f0c7c2ea8452831b016c0c68a950c0e18141e783e088970df443343e181fe0f845f284ff0896145c22985d518260c3a229c4e70d22271418d444b8dba139434885d5063d0f8627f86c101fe0f842ea8427053e075428b80ff0dba1a4418f812d0a8d0f86272851703ab1ad43588c010c5226120c6c1d5079e016c2bf85c9091a112c310844d08ae1144322818d07c1112e15a83510476176418c4401869608ec18c41d5879e1e6c1e785c90c8a016c2bf81d50c42113422b845107c31dcc27284e1020a1284200847d0f7107561f0834b00b608ec0ea805f0afa126c27b80c709690f864dd83cf80b617ec2e086110c3a0f8407f815a86e30be41d8415b89fe2562072c87507ee220202dc07701ca0dc42ac858b02b60f3c225813300b622f4573835900ca10843b98b1680b715641208c5700b62b9a225c5590b8219843d285de879f2964352437186e2039427d86a5079e14c4464437181ca01dc2c5815b0322114c0d281af117a1a94355832306b201941b8878b057a128c64a437189421d9c20e8535158509c627d86aa83ab0af4516415b924a06cc45e4133894211e2095cbaf06350396225855901ca01dc095858b036606ac09985770a2e1dfc58a842109ba2ebc4e289048267128425187dd162e007421084df0c522ebc4de89048257112c2ac80e50256304c3bf8b150852137426d84d7084207540ad82708257112c2ac80e500ee0dc409584a109462c5c21384df0266085c0ea85df1842192a099c4a109462c5c26f869103221d5c3a4801d0c521acc1ba895f063504ae03b80e508960dc42ac847902662c5c3bd8421084e085c0d485df0dba01943258c21025504ce15e81070e4e23242748c57184210842138065026600423bdc07708f201f403d864b0bbe083c2bb447988520f542ee84791629112e072844b0f821e6c15a877a8f83112c03b858b01ca1f023f7c4ff09691f060d885c888970394225879b0d1e1dee61b83cf137a1c9a225c0e5186e1e6c4de845300ee112c2c581af0d221dec27f84e28ef70af415d869101fe01943bd875a8ecf138c27080ff083a0192225c4530ece0c5c0c881a508960c8418c810701fe0c8c032878b09421f0444e478b932a1d5a225c21b18621a4c393878b09c613a42258ba68f17086c618878a8f8310744d084e08f1703fc032821b00f61dee20e84ff09c11d9e2298077035e162a393c10711922cd427f45d9986e26f2229c0e50b910c5e03b858a82b31e9418b81b481cb114c07285590b8201dc0ac858b0366145c2ac88f706ea234407f8353120905662ac87c10ea2177a099c1590265114e072855900ee114c2c581b30baf126c2bb4133826602ca229c0e50ab2171423685c100ee15642c587a51166177c2f186270d660dd42eb8453020a1a4419044538f4a114c2ebcbcb0026004453e8743139a1d622e2c63b0ef515de27f86dc89b32f4c0da446d884e18e42ee4453820a0c5c490444f871a06ea1f0c517112a1ad448f87fd0f2221c443e882d15ea0fdc4f2895d029219fc24a828887871b7c38b828481cb126c03b84f7096a17042b4864f112a02d43fe87cb0f2221c443e882d15e6205c56283f700862d2c206843913a6))) (q (q (ReplayFast.packedGroup 6 0x18042ef49b7807e01042da49a5854a20f24cfc47508e216ba4cdc57f0dbb018c27c86dc92bf257c40d478b8f161aca4c6c86706fa31624c2ca110c3925de3458687042a23c24b8c84f10a22154202885692df01240ff45898b121614226806485d30ba443d495f902a2064202881291a3234443049598eee0e722c4c589048616124aac83f108a2f5c41e48b980c2017c31247f58f221f2c3fe88b88f871e243e187f5117125362ae8b128423084418f4291852207f2499c2bb15ed248e15880089243156415a81ab0149247602f81b30d41244e2c580770b0d11e659a821a87f30fe423c48f381a2280246ec6b50d620dd4313874885d30ba443c48d1991e217a464c55915f122f62a78b5700121b4c37a832715bd22ee35f82930bf618ec33a47598022005400987588fd70aec3f544ab8d722f8447c84aa8edf1af43b78955117d0bb617680d301a2301a0cccb45033122ce04789ca811b02345c447fb968a27b21e1c08d078514e629c8bd48fdf071c5ff47eb842e22ea3abc0150ead1fa615d8b528c2b1afc5ec414f852a053a189c61506250ea61538c88825f0ea409747e38d7a25323f0c56713b906a62ae81a88fbb020c5f147d98aae25ba389c6bd0e251f1e15a8bde8f8b0f345cc47c1848a2e8a3dcc60315711ec6226861e8f5f071c46e898a8f5b2fbc5c885e28f370ddc4bb478b8c52227a3bfc62911211df622b86248c97004c61d446988d2111c14f46198022192a0d4c6190352162a3bdc1b30b15183643e88c7102d1406280860c8d9b04a4032424b87360e74125813b0d991dce21085dc8ba710fc2e94767835e2a921b7c66d04720dba3adca650d361a7c5e685e9065621923abc01100262d243a3474385ea068c170466b81a62592334c2f50ff5198e42a845d10c9192e00980150e8d0b9e2cd82e70d09191e0b685468c472fa4306c49b09c630cc25a45c38d160b6a2dbc4a10c19141e5e28a4e879f22bc42543518c161aaa18ac47f0ca9029610b818e80b7029402d85c286070df401542e990fe101444042cd85760c7a108c2670635054e5f2838d0769053e17a81ad03e902960a780a502a6145c25388c118f5054e0a78153014a13ec429849b12b2279c075866916121aaa0a9c4a70149053e18180a481630c941cd40a580b602c4052888f112a21c448f887d07ee279448e85d904222452081c11d0fc503762fa8571045e1a72052c05b014a02c4436888d0fea1e2443c83f713ca247c4ae8af50cfe233c2cd40a5814a02c435a83150e86327463c815b0d6a1ac4313854b123a11f42ec891f029e037408182cd10960fdc4f282e91229040e522883281bb13dc5c280c511b2019408182971781029618a80b10e86056c0a9815b06a2226442288050fa61e6432786b10d6a247c313863306ea0f3c440881b10ce0fdc4f28381097a10e405286e315ea03745bf800886a3056c0ee864f098e1ac435a862706ea096c1e783510ff21f1c3c6883f10f620544308b2912b622ac221873f0a0e287c341890286a31ac435a825b0a96247c240891d0bb20d4459485b68bb3023c04487ed07ee10322dbc47d03ba193c2638507101a303c42d43519072303c4044153818e054a18ac0b10e8621d418a8351106e212443787e90f6e1df448f82cc862b1d0c0588315106e21d4437815b09022ca42db457f97ca15fa2dbc83710ea1fa43db877d03ba193c263891f0d621ad4313863306ea141c42c83cf85361afc5f283b50a8605b43314315818e056c0a9c4ff0cc2054c03283150bb20f3c03b42cd854e0cc4240899f02121ad456e8a770dd6048408b82cd032a0c12283c33b12b60e0439f8071023a2b921a8c84902b62a3435a885906ea091e14d82f50d7e1ffc1d8415b8bfe01dc28340c78c02091a058c05b0162223c058889d0162016c063874282830d440d682b505b1031e24d89d70a2e053c06385e70cd61a6c27581410c46113427041418c9e056c2db40c7829e131c0a0864b018e214c0848646818f13fc2ec806510a6042406382730536218c63689db073504262fa8b10818f042424d85170c9e031c0d18bf90eb5192e0a781410c9e131c10f829702b6191e44a88531082267c24087910ffa30520adc21f035a031e438889503ba13dc0248b85016a21f41fb8915037a07d417a80c68283126c28b864f098e2254438814109fe056c46484e10ece03fc082875b00ca111c20c80130522073c323884116521e443e587fd0eae218c60f8627126621f2323c1dd03462e1405a804903ea0bd44318621018d050632781410b6f22544388841102e21f44d8814b8d5e1cf20a0c063043e07740d682b51872191c05a80c78ffa1f2c3c888951886218c40b84811212192c0a58140816302c446c86010a2e016c24d84ff02b613840938b0d170902c605880770a2e126c27f815b09c210842db8b848163031c28b805b0936018c27b88f3082e02c46198b948ec7214447e886088db1afc0b588f4818f145c06386010bad031e02d87430936145c23684f711e6232436e80ff09ee126c12380770a0e031c5ca47578a9622ac4ad85f30e7e0174357814d06fe165c49984630a4d17161ba832088db1594214846d0b8a0c420a9c2b502a60192283c48b0a0d091e1a88297041e06b412343cf856a2ebc1e747498ace0aec491474380b6171a081c959082e) (ReplayFast.packedGroup 6 0x29bc52080cf1671056e10785770cc203fc26e815b0bba2a542e543f1802a004c008873b07060c8600a801100261cec53e82ad118e2ce2119c2cb058e047c1198b80862f1aec50381c11796004c00a801100820e541be86bb0abe0c8430c8603127e189c52985df072229f4345878f0e5e0c5c2be86ef17210c862b486bb03822f2c2af80111286004c00a837d00520e5402082a1127e189c2d983910b9629f42fe878f0bba1cbc2108b0d0ebe1bbc28b85008513010c21c41c180521c9c00a8013002200ec0428031038e0c2c0e0868105620abc4c5863316720a2400486e30716032c1784289838200a439381c70d02166c1f88758838300a439381c1002a004c008803b010a00c434288c507120a2453e430b923e18c4231859c85131e4c2728ac50dc5070633f80290e4e005400980110076021453e8ac5092a124c0e08525096e0a220e0c0110026005453e8493092a00a43938ac50cfe00ec04286b50eb20fdc4f2859b02922a12023c1c70b321a0417782eb029215442ce81c10c8a033c06883fb0d86011c0e240d5802a004c0088ad70f8e0c84085805f06a62812014c02917920df406a413b8922146c53589a70979035635d80d5176600a45e48013002a004401d808500621acc35a851700562b5c09d801d17161a2453e83910f1e0c2c39782c38dba198209dc029072200a45e480d517661acc28e8bcb0c66242435a80150026004401d80850062146439d82ad06560b0c3c9839d0602149c24c813a8a3300a45e480150026004401d8085006203545d9802b15ae1acc35a85170c4e1aec0638a7d0f1e1cbc2bb86610d1a01845ee4499918e033c34182b1055e0fec26040d580522f2400a8013002200ec042803106fa14645e586bb0aaa192c2fe84ab15ae0a9459589650c46189c31885910b2a18ac53783290f1e1e4c173849901a918ae35c84fb00b61ab433a83231505188e5e48015002600444d988ce8aab00345e4451980520e4428e85190b7a155435d8015002600441c88bc906fa01042af8a530d1629f43c7872f09f615f43af86ef0a2e188a2bec6090ee515564a08bc88a332f240098015002201044a185b31392189c32486890d1626cc28c8a7d0e76145c28d87d10aee1cba28ec013002a004402089430af914664c88bc8805300a453e43c18a3212444ae83f70dc21474315402980260054008804112861d6401483c10e5e2a4c5d985550a2e149429186e70b7a155c2d985b50c4e1a2434586b3115e0dd439d899b0d751b9e0098015002201044a186e70afb15f435d46e7872a07743ab869d002a004c0088747003a2664091803b006226bc45286df0e1a1c5c278805509062b222bec5bf170515560088013002a1cbc020803b0062250c35886b50c4e096c1ba86bb164a16cc52985bf0b7a1a2c00e87470eae29144f18b6913321a7439d88a5024615fc386843109e10f0628d849100260054008804100760214018894312061e3c3588a410292189c12d85b3114a16f4172874680531d645e583c10eb22f2c1fb801500260044014894300b61554325829b03fa0bd456b8b3914ba033c39e86af144d155656283f7007602140188629132e289c1fc85250c55114e28d899687831c8c53740878a16021a0bfc013002a0044020894302fe16cc34a417f88a615f43d04179802a00440098a7d0d2a189c02089430b6619ac0bf873b054a28842c782c1007600c430c85bb0b7a007439387590c5a229403886bb0dce239c0da86bb0c3219fc00a801100261cec1e08a6f0f1e146c520837d11862bd40688bc90aaa253c0bc8ae31766271c05d43c18d161a24343857712260c5c28b85e7152a2ecc35a869d01fe0f02473c6870c0f181c473417f854a28843138011002a004c02089430b66163c01d8085006229141c18a7f08ce12e453380d1114a01c4342870b02fe2aec0e686190b76064a549c94f0d75233e253873a8c570344467859d0b3618ac5494add8bf6221a567cbf30b69125e3458689018a2e6a095c68b02550ca6152868512ca0bac24c8497164d050617a8140864f0ca4193402d863e0c640aa802c959b0dd418c8ab98706322a556ca6718a60bc254dc95310ed29de1be885c94cb12444a94a63915e322c35948a7992601921fac3f107ea229a52cc7c10f2d2956347869107a9293e0a780649477074c14781fc94731ffc5b38064946b0aac57f4a2d97e212d2509c2b505b62e7c0628a098486019209fc1bd0b6504f609f813c8a0f1af427d85068cd70e2c3354a07929e2f22325c0150c95280e2de8b32827704ec0888aee916722cc4e749138d0e244a308c3d107fd075e3088676830f061c0eb49d5846e086a2c4c9d50b111ee635081af00c90c9e19388b6862f180c18b87b893fb0a6433a49ed934a27b24dec9bd1079245e44989171131259e440881b12ce21124fcc1ab174926f663489bc93ef212442789b110951fe60d98aa4852f126c58341ff912e1fe442841ad852e06b40ff47f98f1a1fe443084cd113127ce449884516be20c24f6c893185a32624f3cbe5063127760618b24849705d404d824a93b72c342f089d3961a15e42f249cd8c862e3a4e5c6430bc92726020803f00f626dc2d9855f0c9116c623b847b0b5d11e634d869f0bd230b2190c4790641098e131825f0b61270641e89bd90f21cf440949bb841e)) (q (ReplayFast.packedGroup 6 0x5a634e888a825f0e3c18c40938c82190c008408f97ce099c03ec38f002101ee25184a100f101662ab8bac802b0bd400a803f08aa1134228845701260164304835f05b2068c03c8561093a0f5402483fd00f628ec00886bd02d62f6c1d9407b85ea0d7c16c81f112f21af41d8837510fa1e3c4434059802a00fc22a8457012626d422682f50bce01641918349011e07440d182dd025e01f424d807a825f16fc14d81f68127030c24f84b4811f01641a48323002a00fc22a89b508ae113417a8079093a0b0c16b8049011e16fc5ad408f8bce01f6642807b8d3a1e6440287d3113e224c445888118f22dd40bc4059802a00fc22a844d05ea0b6c16c80c3034601e42b0849d07aa01642d2869280f301e403d4059802a127401f8455136a0bd4226856108ae0b6c16c83d5009228ec1fe801108da04e41f68191016a0e542f381dd0d2616b410481fd04e6163c02c807d0f761fb443c888110d2203c43f8877133215d44d7865b09de243c20386df01d21be40b3407d80fa195c5bb888880fb1abc5058a6509790166359890900b218bc32d808f00fa21e43c7888280fb15c433f86810a9e01f43dd80710e160734175407d8f1e254c26040598f2a200444888890f9e05e443f403f85ea297c3ff88a6802b0bd4347868b056e0ae400a89b7025e00fc02c83e708aa2cf451c82d303f5016601f8015025e1a4417a89b50c360a6c02c8457096a0b4c4b74059807e005409789b50c362cf417a8065009206b201fc015025e1a2c15c82b70d1e26dc17a88c1007e26d403e861f0486016203ec4570a0501660b4861e807f0bd41f3845513d2187c12181fa802b0bd42df85bd007e115403e801513d228e42598502802b005402c407d8b7a11541f585bf0c362dbc04985a30092053a01fc5bd0b7e0ae415b868b0d221a3c01f8063089a115c25a82d30092140c30d81f514aa315403dc07d00f600420fac5bd0b7e186c17a85a90b4207d41478b86807f16f42df82b9056a0adc17a87ff007e186c30f82a1052a01240a785a914aa0b94283842e85cb305c35e83b0807f1ffc2df82b9056e0bd402c80c50c1601940248295029e06f40e985a9007e16dc52a842500220ad40b583af06ea0b943dd87ed0f022204425887f061221da172c78f12a60bcc42641eb8a362912097c05905a60adc34580c50c16030c2af82f5136e07ec09781ea83f711540f5c06502d301244a2412f8d16157c4e6869100c611345c383d50b5601240fd40598abe04bc0f582c30d16273402c8c0302d10b0e17a82db0cd21f0414bc455096907ae3448691093e127452481a3136d05a617a8bfd0f3e19a43128637170d016609782f517fa157c301860b00b2182447c894905c2170c3a18a130d220ae41508b91096a0f2c4e985b50c8207ac5288169026e05541d7412f85ea2ff4161812f052e182c02c860911f20b8409b8a1303e20ebc0aa8392852f0b0c2de85bf05ea2ff42af877d0c4a0a5c22a86410b3e12d400887d50d22127452481a300f10b0e2de85bf05ea2ff42af80830c86074c161877d0c4a115425a8689093a0d82161cbfd0abe016430488f91292170c34885b90dd212d2097c16b05ea004432082970c1601640978949024a1d0c48282b9054210943d442978b7a16fc17a8bfd0abe1df43128b8708aa292425a81a30d12127c24e87cc846f18dc2af85ff0cee08d622385dc843717fc245867283832f941c783b482ff18fc31e801082f3278c248851b0f1e290401482e51149056e45286cf116e1d542f984810c6a1a6c21d89ce81ab157c4d540858abe2432020c2ad109500ee06280648063291425c8a7e800b06540028b7f058e047c53940298d62096c35a401d8d5214445184015818a182a009c4a907a616d2008c1c11796004c00a8011008200ec0428031062e2ecc00e839506fa24fc01586b50642189c56b851714fa146c39786bb164a294c1c886890585007635d8a7d003a004c008801503822f2c2af80d5178e250c02085b500521acc5e483f10d62145c1ba82c116ee1cbc0ad857f0d2213dc27085cd00ee0a5a0adc0630bad035601486b10a2e1acc1ba83f11792005400980110d121a2c53e8b7713361cba014c1c11796157c0148727003a0c5c5d98013002a0044020803b010a00c43138a5314fa19ac1528a2101aa056c3c18b290336271c16588b70dae2b2c45286ed08ca297405d415b80520074160862703822f2c2af8013002a00440208a530d160fc406a86b506ea23c43d282a514fa2f2430c81790d0a12440bf872f0b1618142bf40d5854a288453e866b002a004c008803b010a00c4357846712ca229406884b90d0a2aec0bc401d87e207045e580290026005400880411286007435986b50c4e145c2d98a7d0f1e1cbc35d815b0d0e1a242bb89bb11ce172a00ec3171766035431386b10a2e004456b8013002a0dd41c5838917920fc41a487c705fa07045e580290e4e00ec04280310d7618dc4588319003a083c580821b114a1c7c11a8345116e17bc34e42358022043c2eb810a8437148c53e40d5802207045e580d502b72c945e340d583822f2c0098015002201044a185b315ae0dd45e483f106921f1c01486870d1222c418c8a7d02b6035410d8a2900c608d411b8913085a13dc2e58bc109c1056e0e08bcb002600540088041128616cc56b802902b6) (ReplayFast.packedGroup 6 0x7021b1c5df0bc611d4215435b810630fa194c07905b50c461c0816115a90a2e31b85de84bf020c0e787e8835323e41b281a88427157424f41a98a2a23e430b81b303520b7c34782b903cf0f9c2c541a991f206cc28a86170966162c0d4849e82fb20e41c2878e81b313bc36b40a386460552037c87101b201bc02d886303ce275c3c8856310fa0fdc53c8685158a17640be83e5111e115c3708a15114a028c38286c7082a0f641e4414f87ee0b9c37041398702256206cc05b10c601bc34181e713ae158c62184bd0f262d9402e89690fe901de621878e80b7262443880770536016c28b88710d6a0dd4358862700ee262435f85e7183e122c29b8247076a0364420405b80b621c403bc06f03ce20b440b80430b8e01dc13985c880ef01bc4eb81e713121afc2f385d50ce9016e03b816b02da04e41ba898905361afc0f3806f13ae1e442f3804908fa1acc35a8627111e1ff45db8c1f00b6122c244888700ca00444888521071a053c1f084e4827301dc0b589890d7e079c03789d70f2204e42458489048e0124008884108fa027c3fe888f04260d0c26e8506842701bc4eb81e7013e11f43c8898904be016c443821305162c7a12fc29b0bce097c4d181f88517079c3c8838b042509662778a2283cf01bc44a413993120a6c35f806f0bce307c33e862700b6221c5bb887c80ef262414d86bf00ee0ed447f8323108203644d0854681b30c8c15287910ac626242458be510a60e0c1b1869f132a0b24118812101b101de1ba8989102e1afc03789d70f22179c35a86b31212189c4478bb700b61f2c3fe8895110e14842728329064623d4420406f80ee218c621805d00ee310c2b1890900de019c034851880df01dc621886312d2158c03b88630f2222dc37d8c430d6604e4037825904a20bc41cf8165019e21f209cc07710c6310c48485630a32115c43e407780ee079c09c816b13121afc31385e7115e1ac442985170386151c33e829917e1070e0b586bf0cce122c0e0413983ce04e403f80770b1e262432785e70d7e2edc3398675105a122c14c80650f961ff40e18c0506ea0e0c4298be501ee27fa0f3c0771312179c28e40779312179c1ad83c700ee0a2c28b81e702fe12bc00841e78ffa0a2c4c485bf105a0f1c0e181e70b1e158c32781390afa0e0c42983111082306c1a185190a4621f2188c10511610a2e4c485bf105a0d6c35a838b0d62070c2c7864f0f961ff4145801108b61d4a145c3c7131216fc1ad8a4510a61ac431381e7010204144588c1b06460c6c58d868f0d160af42dc83d105160c421e3c56106b613fc0088139110e26242df882d10e2158c01486b1078e15dc28c43c7809613bc34f811509a2133c1e3846108261f2c55e456186b613fc0088139110e26242df882d10e2158c28f81c30a3213bc34f811b023e15820e1c38903861aca27fc45b110e158c27f80290d6a0e2c28c84ef0d3e0454267857f892221f227fc8870a3621f2257c48909fe11c425741e7931216fc416837503ce1acc2c7864f0ffa070c2be41e793c621f20e1c871038609440f38043102d0d6e4c4858f0ac6193c124835b06ea0e344848853055a1e4c28c804b0afb1f2c602435b90fa26242df8293049221c441685630bce278c640848b06b6146429186b10aef2b6440b435b93121afc0878a1d00ca21041ad83b502be205c0678ad28ac717cc44745619296205a2aac17f122216ca2a9c67508de193228ec6bf02fe283c0bf8011052619d228cc88f0bea1fd227fc6bf091231942948937083213fa257c6bf095e24dc27fc06509fe07ea283c5f50ffa118c44a45038a4a2b1a280c6bf0ffe0ecc1d8816d0532019204fc91f0c62027a272cab50425021e35c808682cf1ddc0b344dd854a1e4a25ec63111d512a62df86fe894714841c086b48943290c03c449f8ab601e224ec01d14b22e7224cc6810b260bba233c46704a21b7a236c2b905bd119620f809685c70b8c0d580c288c712045ac419d8bda0cdc0ce8b2e88af0e044f044478c5e0dfc3594295957615c42b7819505290fc654a81f483cb00d445e410b856e0fc2042c6370109030e24e810a80f3030c03c40fb81f601e207ac0f500f104060808078820f041c03c40ad815a01e2085c49f00f102ae0558078812f025c03c40198032042a086c0190219005e00b810a825b20c40f28874824b04b40928208885f2acc35943fd92ba21aa1f8c1ab031d0fae3ea8a3700f10f6e1be885a87ab0ee41ea83b281fb03f403c42bd85760af21eac2610539034e02387ef12d6034c33f868109ca24e451086e287a70054501439380fe05521c8c17f0b650e161be883486c321044318817137e21f21afc06113d21b92120c13104820b5c1b4426b84d6076a190c835158224fa18bc8d110cd0bce2f88b5085cb146c52540b3816601e212fc26d04be19d20bec5530d0a05f42cd42dd959e16ba15cc2b7057201e205fc0bf00f10af615e807885b3006c2b184a8817b039c074809901790b3631c863b00210b0e2a5854f03990a863c7887e852b1b1c1ed88b6851f0ad418f426790e621d4436840510dd055618f831902aa0e42121c5fd110d030606080788427120434e869f0f3a17d41094209842e0b320fec633070a1aca0fdc6bf0c8d07de2a88a8683eb161c2c281b3035b0fa403240598b7a01620bccb450f11))))) (q (q (q (ReplayFast.packedGroup 6 0x117c0174377872a187a0adc5e90d02056c34e402f8f0a0e542f489f1067e0cf42238a770c4600bc340815b86ee15c2017c2eb0f26056c01783308c4705cc15782ea8c3f141c0c881dd0ba118660b981cc86ef08bc3c286811332174c2bb424b86ee0c941ce82a705920464208896105fe092c62345938e2e0a0a1a3c2310a310aee0af85190e421a6c1a340a5857602920a8c29b076223d45db815102fd129615c83ea84cb156425284b107d20f9c1b1820f042e0994032411b8b26046a09ec37b027a0e7230bc4dd0609091e244848b0d7e091c3ff88f502a205b44888a4e8c23071c17842bf867e0afa307c65108be1a74182833d01a501ae0358309107517b6408884d15b60e0c15681c9001d024604885e7111a066c27585ed16d622622f6c44303361e3419d85f5058e2cb416782a9055615cc09080e700120f6443740918bda13ac446809103362cb45af4091911a0c8c19d889916be02444eb45ed854a13ac44b878d0ec217b4446819b115a1cb44ca88990646183c4b689ce8c1f048421d860980ae1d0427a45ed912e13ac44a89c306460cec57388988bb301c438d4313862623e22ebcb5f1059175635f85c1053626145db404b892a012a2e6c4a3156a0c12179c99f0c2109f613e82f28b8b003443d426b957217220edc2150b8907660ec81db04d609b43a445c98f1e21f2172c2e510f9170e080831a8b6f121402b873684cb03ec059418784ca061a1e6c55b079a161215bc2b7114116d60a1871a81ab03544424365983e12242458365002116b631683a88b57253c44345a981a626bc18244d98f4a13622b1c2b516f11506341856287ab15042a183d48b4b030c25a43f18ab20fc22d1c55f0c8217922c9c3e7057908f6344823d01850b661f48592847b074416c41d780be075c11e86a08b430314109877b00c9123e346848f0185167615c88da8b2b1fcc32b45938c1e16322c8c1a300cd15f65d782108aef048c207456b80de1a6a2b1c2e70981158610680648a7f002419843fd87fa2212293c30501a5088e107808997560552019c0330445013e044804e8a3302243a5451581123022007c0330112003a14ac08900660a52233c0890066119a231c0890066118a193c089064d0016044800487eb00cc04483f482b700cc044815a808f00cc04480468783022401983c082770224019813a84670224119428980660224144450781122f0a176c08905d9079604481e48a03022445a44ff81122a2a181c08900660c0a13bc033011209da272c08916f90f0e01983c289a302240198526887302240198438899b02240198c0480570224019802a899700cc5ab4309811200cc18444c38112133225ec03301122f42259c033011229aa24fc033151d0236019808c88db00cc59043fb81120fea20bc0331575103e044873e881b00cc363400980660022205c0330d850ea6019808911490cc601980890dc50c1604480330dbd0c0601980890d9d094e01980890db101c6019808900e1057e04486ca8287022436d40578112015a073c0890dad038604488b681a70224369406d81122a12025c089115100ee1a4812e80732fc401d8b94806f022401983f701a500d617f8307022a050a019c7b7006e1ecc0198035007203843dd840b081a130426183d709061a0c24885170f7e13dc3d1806d0f562e1405a8a570f4e012c3e5406d8112094c3e98037006601b401a875d040a287c18080e681c31f3c01b87b30f6e1afc019803500721eec206840b0982130c23f83d70922145c3df84f7170a151c05a87a302be038207ac0c101ea04da129c03704a61eca01bc037006a25fa180c6cb16390a2e17a85c103620a6c4b74253929e1f2a111c2af1245068610b820f020203dc20f806483271afc1da867b02d6122400840138d1a004a0bac1a9096a0fa41f38aa908d903c618d808b81f60192044c08901161f5c07380cf0fd9016e35f829b0d660dd447f8501076205ac19182cd0d3a016c077c5c1123501362fd804c81b31fcc14040a7857200fa039c16b0a7e0b3460f406785ea1d12027c04f09de13b436d404f8d3e1a6c19f85f30db5012e24d841709c20ae4210803e80070cc434f807314320a9c02588e1004a0cc434f8b470886013c34282310db61c5439f80670996000c182407391c22d1c11883310d3e110c012806b00961ef450c874a80cf23845a3823106621a7c22180250096019c06c406b8662274403583310c9e081434f8b470886012c27780250db61c5403984cb0e060a9c3428193093d01ae3278b470bd20814198869f11c2064c0358117075201cc0ba80ef0e2101ae0128b470bd20cc434f8443040a012c15386cb0db6013c37b87030e2a1a140d08073014e05d4078406786621a7c2778b470886012c153806700d501ce19882a706020ea4129822280d7013c34240698b822eda033c4cb151e05d41d4404f84621c0424f404d8abe0a2a025c331054e283420787f1009e012c034806b009a019c03987c3054e2384259868509221fb2259c56b168d12be2df8bb6881f0cc434f84eb081e2e12039c06b00d2019c027804b009a01cc2ac87f480e701cc207c3d7081d127e2b587e488fb28dc03c446182a6004222dcb6300211056062861682371a3c15188cc81d3046c08f80e887cb0cfc34f43c9903221943cd887e878f0af4349436582d6) (q (ReplayFast.packedGroup 6 0x23f442640a38c02018c10789bb0bc21a3c2b2842b0106028c34f40ef86022c3a066c2150ab223c2056c6750a6a19da054c4ab107501ae19d8b2b054a093200cc06b0ea20062036c4950d09016e2f780cc803303cc2d5888b01de006402d883b00da222444385e91106156405485ef0be21e14408853d015a0c8c5f2869f07d2103c2c581911561006602d806b00da22242d5888b01de221c2f488830ab202a407880f301ee06045f8850d0a12083c62f831d06c611d43e280190ece2a9403f816b053a070207bc5ab111603bc07980f7015b016c035806d1112221c2f48883015203c402d80ad107503c61ba807d11de190444240ad8ab2176c06180ad02b20f9c1b182bd041e03c20acc58b096a064405a8aed05960a8c18d40ad818601841f484b50e622bb4056831a81ef16ac445805b00da222407785e91106221c2ac80a917ca20ec191869f0bde17c4079878507d2103c2c58191138d02a6054883a81e7179c077888b01ee05b407940f78bce03bc44586bd00da2224035862701ee0c542a340f78a2203ca077c06d111201ac313805b10761a6c102869d06860c2a036c06b00da197407b888b01de13ac0ac81fb04c9056628b898f00d503de32e865f0d7e184c46a88bf0a2205b41da854704de057423d801081df2674036c86b00da220c03586270d6203bc4428637110d03be359814d0a9626c43ce809f09a101b6036888681ab0a6c07740af854a2d92036c5690d7e193c035862700b620ec1ca87850e261564166888b02d61ac428b8003109a0e3c0e1854709d61a7c191834306820aec1da85db0862199414c815b0b0d01ae02d883b048e01ac44480af111601b406a85d5110e17ec2ac8003109a176c49585dd0f4a022c18d82bd1146162a06ac88700b620ec057888b048e01ac44488830006213403686bf02b224ac0b48215041e1224245836500220194139829b0ce203dc413831b0336078c0c3868b038e03520b4c92b0bb6220c339867904e60a6c41385c70336078c2af81bd0bba022c18d868b057a0f442dc415980b620ec123806b111202bc445806d16521afc3c285e711b21a7434d816d076a0a6c413811b8f0615da036c0af111601ac444805b107601b42458be5015101b6191806d0bce02bc0b4406d864601ac44480af11161afc02d883b0f0a19cc33c829b0756209c34f800309d621342a38be50a2e10c443b806d1106066c59489c7081d01b635a87850b7621ac44283fd13ca2bd448f83f70cfe12540a4806d0b3502be05787e3110502be123806b1112046c35f81a1015e056429b866f076902be0d0806b11121afc05741a180d6222435f805b10760c8c1a788bf109a122c309867905361ed4413411b8d7e046c45f850f0916184c2a383ab0cf1046e35f811b02b223543378a1082b3122c35f8615167619c4105411b8d7e0c4c35681fb11a901ae443806b129e222a035c24700b620ec3c2888700d621343a4811b040a056208dc10f06861a7c34e81210bce17a416788830186046c0c885591262162c47381ac82b3221c123805b0f0a01ac426874906d6179c2f488830ab217742ef821507121a7c191808b06360af41e68425114600442c5816b02b207cc0f883ae8117085410781a10022106c3ee808a87131e142f7840e86d7016c41d83950d360c2c316862f06d610fc21d84dd00e21c6c564886b154620421b5c05b10761e1430b80d286171e1435886b3147a1654070846d0ca908d62288234848f0dd402d883b04871acc152879312ca28844a9800e81e7182c443407d871a01f2057c31304861ab2054c0031099016e05788890d7e0e5c0548627115e2134358851700b6091c34d816b038625ea02dc0a9072e02bc444805b104e03cc408405b85ea016a079c0af0152189c35983890d62117c079886a848f0b3444340f380862bf41ca84d1061608b41e140a988be02bc44486bf072e0b041ca878508de17b4408837b05fa02a423f886b0092091c4138aa301e6179c1b28543089d03ce34d869d087e048c272822f0c1d02a61cb80af111217b41bd82b505fa204435f83950cf6307c2f3869b0d3a02a456e88828153048c16087850c3e064411784e5068a174c38e867f0d02153c2a686f1081603cc064836b0151187e091878511be15d4442843f0b7e139443588270c1f08ac52d45ed86461ffc34e848b0bce307a237c0af111209cc14d882710d621dc408830b94b6033c1bd819114ae0ad41a4836a84cb236444340af84ca02bc1ba88110616117e4f18876861724244d78785001e0cc446380cf00660fbc435426585fa0dea057c397135e0b041ca884d110e22c42b1820f06161a2443b80af16d2278c182871d0e72117c1cb82b50bce17a4441848d104e2fc4132886b10222a6c25a80b514ad0c2e426830b110a221c2af83490bb60ad41f5445f8d361a74091834500aa13c2185c39711de18a4358814d080a220c3c289af152221342468827008e071c18584d0872f16ac445437b909a17b41568b6480b7189c02d43778a96027c231415b8582256c0da885d05361afc22781c108de0042017c4050bd200bc1bb8907133210ec0ad437782e60abc5a1402f8c5a00ba0adc785098621342f488ab10760ad434e833d06462664091815b16da0384383837711be117c0e682eb072e0dec32b860f0cb5117e2f4897d139e) (ReplayFast.packedGroup 6 0x5e443e8077000a21f461a85230a4a145c03b822706f62c34351844d096a020c55c8c33010210b41dd83c9088e105419843c987922152041c87d186a148c29282b502aa2b340418249085a0cc41dd8415806618320acc41502b1068e00d82b906a2031416f82db03460bea25fca3709420b7a25dc6a911a60d5410e449b829a12fa13bc16304ed11fe002831d15da1126298837a863b001425a85310892089a178c0190d460c72093c2f1000a0d44573812708fb2c3425a447b8d4a1aa4122822706f6234c36644738566089a092c48900360af43f088d7042e04941a68473166e151a23ac01b0fc2235c030838888df0ae4296807886531a3c2b3856506510b863d6821d05c111b613985e288d706b4458445f86920f445b1807d00220414482445181fe10f43f08106887b0a542b285dc863f09cc58a41a78d1e1594083831e82af0f441398bed0032089c0ab81a688570acc03e41cb93f6072c2a88008839727ec2cc859703960fd20d2c9af0d6211b435940a5834a0744052442996c6157c09e85dd05660a54139807d00222f940e344278c5e16b21e8c55f0c820f42212c5dd137609cc03241a78022069c12342818c5e0a02211c22b0d39108607c837a883b114414f4419875e01ec1fec2b307f70c2c11343d38bb203621e8c2b30bb90f3607f8018878701f418d426f820e0dea130c26104de02b207ac31501e90ebe16983ab85e601921abc6bf091211d40fd835681ab1afc06a43a78b7614721ccc4890616151a1cbc10506260c6c348837a860f0be41d9426d8b760e420e0c5c10d7e0a6c0b5891b038107e62e0830680d31afc2e0829b00d201242a9826d03f1060e0c185b284170a6c10542698b8219f42a9867504de09a418e831901fe1a3c4ab81a881f71f642dd831517ca2a8407d838f071a05fc0c1839108d6277c1d3867281f716ec18a82bd1542285c18a82bd0aae136418d80fb03e90c9e2ae89d8862b156c1f38584860f06c449a81110b1902ce08380b283030a3c1088180825f01fc0c0812e85ff1a9c3528315117d08761138c83003103b617f8307064e03b41d4418f843a063a096c12d10350e4e068840c850f195c21e865881b303641434001855200020a8c5bf02a10b8e3408540835b04f40d6415985c6056200bc4c7002d0436263810c8713131c215401989ce00621bdc4e30031041e083801881fb03f400c436b89ae00621b1c423003103e607c801881ff03fc00c4105820a00621a7c4df00310cf620e8018862b141400c43138a560062185c52900310bce27e801885e313ec00c42d389f2006215dc4f700310ace2138018853b106400c429588520062139c421003101ee03d8018800b126c00c4001800200120a8c2f502a109965a28294817f0ae405f41a98b821ee20acc1a902b104be097839284bf0094283424d8aae0f4a01dc2b50075004e3448012849701fc12f42478abe272a045c2170115042e2ae810a8487155c501422789c20062110c4e9003102fe03280bf189a19a40db420b809207e20f8c1a31935079e42b889314d220c20f2c2f30b5d071e15e85c2835b177c04585dc83430324206418585a611f20c0c18513a905d62e7802c814b159c052416f975e284a0b4ca2b00c9056e0118025059d056625a817507d2160c372413d8ace1f9a036c3fb055601b2046c379011a0e6437980e104420aca088c2130af6311207bc55b03cd03ce3428499098103c6155800881c70d2415a82df05b60bd40db40cb82c2032c07140db97222a82054cbaf07d2162c0d582d70b49028e1828951087100be21e8b188033006442e878506fa028c0548883005e222c264888701b620ec078860b06a224943728323109a10c41ce839b13d60ab44848793022209da078c01910ba028c054888310d61e14087887701e2213452382ad14fe00c425d80d10d0a15b42a681e481e3006442e80a30152220c017888b01b620ec06288770992018437285e70eca20440c884f281b7006442e837d048502664b282a5073a0b2409e80db0132059414a86fa8153006442e837d0f0a02a441d824b054a2134015888b0992221c2ac860315ce0c8c5c682c707d2232a054c0a3003221741be87850152130c42688ef01e60ad44428323110e03c454a80c5027d03c62ab82b510d6006442e8a03104e174413f819114b62042054c88b0992221c301892506f5028e00c885d1112028c44584a7109a092c05440a3803221744358889014603c41be805d127a1e14015883b0d66189c15a80f301ee1a6c2f3833d064624240ac8883110e17cc06980e702b60b7c43b819113c62abc18280331441056e5f880c500ca1f842458079083e228c22c415980321e142b4813f018a01942188518827f0b7c16d81b105f503de00c885d067a0c8c43587850d3215dc28a8431087e019406282df10ee06442ba840911060fb41fb84bb110a0bc42dd813e81e7006442e837d0f0a1a7c07b89690d3903c600c885d06fa1e1442680f1055a0cac11380f68147006442e80a3065603cc42640a38146087c00c885d06fa1e1407bc05d02de103a079c0a3043e006442e886b0f0a0c8c19d857710760ad40798883110e1804107802d0bbe15244ba40a380322174078869f06460cec41d82b5110e028c107802c81e70ad402f80630c3a06cc2e88c39042624d2078c01910ba))) (q (ReplayFast.packedGroup 6 0x26041638573013a044c08c8683055201d41ce84cf077e0dfc28f853e8793002c3cc84fe878b002c3cc83610c110e7e1a2858f072a00941b380af037e078e2c78823003e20920dfc5f504b217cc0a1871b050a039c070819b03c6265426e81bf0d320ea424f851f09790d9e005858f10ea007c44043618242048c16743458016163c4228771107a0d140ee83670bd22664275869d058600141b0839506fa24f442088070d66145c2af8627044e0dec1148273052a03fc08381ad0fd601921b0c2c3133217a402a869c858726642f4869d024626bc1f984ed058603841cf84a306c10b0e4cc84ed135e17a4117822b0ae2195c33f86810a9a1e4c1b083310e0a105c384841305860bac17786af14d90eee1898420846f08dc33d806509120eb60b68264873f03842728707055a0e0c5de8b650713188c0e643698bce01bc31b86fe868b002c41e8771108a20741b385e913320d8c34e8123068a188428a89ce868b002c4228999103a17a434e877106c601564d781230bd2096c340854f0f260d8437986eb0e3e1c34278805504060d141c1803514fd0d9e005883d0ee221144218367000a0da441a83850c4224f4359890900ba145c31383890d361a74275880706f603fc12d8549108223640d643898c4e00142c785e700de17cc2af80d30e9e18d41248b65179e1094179822886d30d9c1b4800b108a20f434e83230d3613ac42187710b1e1afc12d85490d0221043c98b650c6e13341ba8383106610a44dd85db072e236420c801102da113a1b4c00b108621142c785e700de18dc2148833179e07461c181d086cf163c41b801f107102f602180bc86c726642f4869d02460fcc18484ed03321394069844709460c120ccc22f04f615d432d81e9080e066212dc1230ae2174c117840e82cf0a4c00840bd81c2039c37d86ed02ce02f200fc4910f1e2ddc281801f04b603ba1b0c3a9084e243c483435f8e5a104c04d852109a90d5604f8b2914e21a0c0a48a1b08c5052629286b502922792075ca750f3a2ca424080030a3609643c780d308c612cc20583c50989015e249849500ae034c395840b07be03aa1a8c0ff11b2021a18ec4dd08c50c36001885285ff0c0c42d42d1861a1a72151c295024d09961a682648543039c5578008852f00ac423427780162272013c80b135a212a005c00b1182009a039c073076909be03e801102d60eca132c07d0769095e4eb85d6848b0f9c07e424187ce2c0a114c47306f604140084201882e15ba0f9c257154d04a626580d2801f23ec3c98383148a22bc53f800f084e034425c8128804f009c00586bd0a162f144a782e4804f002c35e850b178a253c00282ff0ede2bec12287b1117e087414b4025804e008c0128bb90ee107b6497877083bf0a9c19287db12c1071e25181c683a31e4c0e3cb650999068e2a380d706f50686082831306f506760b286d4831f0e7c35b839c82c30a1c0b040a1896e02820bac313002105862db865882b3085c0e34129882e1a12093c07b04dd043e43e89b910e103c615480f0821b11c41c440eb832a15ca060c0b50e59028653a806c813309cc00c808788a20414166405f8b7e07442d9404185421e3c477887a803b0af4108400b8a16002c04386b9094e2ae435a85170b92001423d400b821a002c285801d15ce0c8c30185590082017c5e78ab914c61e3c3138ae11095017e3b480a0803b0104086800b003a0c8c3b480a1157226f41e4878f00be20e442d805500a617ac04c40a186462e341d6843100be30041f983db08620bf42488b770a36140c313825b084e23740ea87050abe04ec23285dc80bf03b43c782a11212017c42d401d80821da4086800b0a161a5c1a8801d0d56043c2f380c101422ae2064c4830ca9028608780a1018230042a2813701d60f6c2488b770a36140c2678427086a1c3427a40c1938203b43c782a10d6a1acc41c885b0a42109c0ce896501920992050c10f016a2bb410480c10776049c1ba838518020c6c15182c9059608bc1ed849116ee146c52086850a06109c0dc854f081a03840508434824f2704076878f05421ad435988390a42109c5bf81a112c9002e020850b000a04340938ae70ab2180c0058a4714c6145c313837b0bbe04a411c8368824f0104002850b024e002c523851706f6089c576847c824f0434002850b0d520d440ac8a470a2e0dec093822682b3001407f844882630014098812900ee12d2005c0050a162e3423f88d300162c0c00c410d80820d8202fc39b00be0e72076c78f101d017e0b082768083017c0ac810d010e2aa4218836706aa2ae41e487690f1e23bc020855f10f5010635989090f1e189c317885b10960104336820101d90436554851306aa0014139821d02190566255805f06aa2ae4633805f1552144c1aa8ab904d60014086821d0976090416889dd0a620cf41bd8079155a30cc0de807f031d04360028513096a0c7422a879680ef006454b837a80bf142c02f40758d06134a02fc07715ce1aac24e85fd06a203142f3805f021e018416081a3018612d45ca85450a6215e458683cb026e089c086807502b21a52086c0eb07ae2ae41e4810d00fe08644ed86271946195c32a85750c462ab4114856f03be097c33f84330876134a0acc2b502de30e463981ed03e605d42d9408386c60fea03bc8630d5612ac0ac835f0bce) (q (ReplayFast.packedGroup 6 0xd140018205109e068406085e70d3622ac34e83430a2a269405b8654832b050c01281dd008a00241a288ad0bd226640bc82050d3a0d0c28a89070cb618bc31680d90c2e1c5a08cc3450012050c0228025111e002c3278c2303ba22b44cc8179040a30bc12d85770d0210ec48380b78cb618bc31680d90f261762012c00b008a050c00280090c9e0d1415d80b70abe009414a8083044e00641898093002217742f288b9042a2402012c00b0abe08143278255004a1e2442781a1057a024c06085e711561a6c34e885f0aee10c40ca40258016157c102864f04aa17a44cc8b4502321a742bb843108761e0c32a881f0c4e009415e81958f921894159807d080102de00582050c9e308c617856b02f215dc21f8206808b00240a18345016e04a408f8b690089047e0058880808b002c0ee82bb112609dc002858f023e002c0ee82bb112609dc3cc80050b1e0a944d78793001e01c41d4830510ae1c2c36880250bce186450080cf01a2011420b8571032a25cc2064129801621d208fc867088e115c038870b0e2a047c0d080c10896179c1c48802823f002c433885718de077a05bc00b02860aec00488930c9e1e64002834510622ed462581a1113a03042f389f3153a2cbc33f868111021cb4481881b10ea047c05b83dd033204a20c9c1a50cb1046e07087190235050e0a18009068a070c4568192838700240a18197068a081412c83f30f12034c4d289af0f260c120cbc5ef09da1a6a0c9c20504b20fcc2f4899900a62d1427680e101a61c640b9811b81b2046c32b417386da2d140cd8b5f049e2abc33f868109960d7c18241438016002443a8893068a220400587990a362bd42488b770f1e29d424d8a410726109a08dc4dd084d014e102825907e622b42f48999168a13b40a180e101ce1c6c39a8729090a1fec483865b03360a02011c2a504650026011800b113e0d1400488650676014c00282bb00061a7461788550bce0684060c3d108b5008e011800900a6030408d412d957207b40018296818316fc0028345057604b40d0817f02e6157c06088d9079a0acc0f28787002215544bb417380de0b42096c345100e2ae45e788f7057600141138b0d1741046e1a280090016219c2c7888108ae112c05784cc8227002c4c6402f8016219c42b8c6f054e0c944d98a8d016204e412884670e2e104414140238016002402983450046224c4488c2d005e1a72035c37d00d500be005889300de179c15d80c10006213a011c00b0012014c1a28023113e1e54417886503360cec455869f0bea17cc01740238012014c1a281130046046634d8b4511562ca434e811b1041008e15d85e700de17d42f980c1100e2f3c34f82c91436008c207411380160aec002834510622ed443381e7022627cc5978681113a0c8c39680c1016a236407f81370a660dea089c00b10ce0d140f382bb0bce09dc060c63707a210f45b1813d02ea049a004c053068a0024060889100160aec44981190d7e269414d85bf0f1221e434e8b4706460d04427869b102627042bb80cf06ea10c41778397076a06f428e816d1412082a060c00900a60d140968113057600141528b6509ba002c594879500062154060869b0d3a15dc21883230b1e096c44d84cd0a9200941ba88b90c4a0e5c2ed82f10476024c0838147852a1792096c11302320a6c2df869b168a2ca434e832304b615dc33f8681087e15d40c8820b037a074c0a380af0259051e43e82eb0c6e0dd40c9412d968a140c48183a911e60802089c00b113e044c2f380af09ba002c43a82a50b7e1e640ee858f110204b40de8173041607340c887070e162abc165840d00e2148c565412d8016259a004c053068a0024005882911261e2400282bb10da000c42780c10d361a741a083430aee145421f8aa3102503062f3802500dd026e34e869b165215da004c053068a00240058053057600141a2889f0f2a08fc417819b16521e0c44d80250bce1a6c017c361081d00962148b6301260c4c114400985760024001809b0d362ca400180250d7e00bc34e825b064615dc2a4843107ba1e0c0f7881f0c6e26ec032816d0732113c17c826e813700142f3806f0abe18dc2ee8429161a207c25a8bcf018100be5948003104621c4424819b0f0618dc4e38429081e2672004c00b004a20c45da8875155e026c40d812d14b628d40178173153a2cbc00483dd0456039a017ca5b045a00bc27f409b932a047c493405381360d9c1a28053028d057e4328c010055051e2c7802501df03bc00f82fe81df0c0c42c405386ce0d14029800301de163c014887e81df16fc14d86bf0b1e00a443e884b0abe18dc4dd82368053124428d8b771206140c01480ee823316fc1b4411380160a6c2df86bf0dfe19f4313817f0386325a029c05301350276028819704f21d8416783a1055605945fd80ba8137163c436801f10f100063c18b2904b2057c37b80e70006066c557804301e2000439682c7093e1a640a34053868a014c1b381e300eb1a6c2778b4509da2ca406980e103362d7c127867f0996137449383a90136147c16286b080a70d141cf80530b1e00941818821015e06fa029c00b073e0d143cc8831176a219c0f382fd00a601d40058867089625a2029c0530882110c21b8573177219fc2a7854d028e134c37a809b001101d600584a30f320f141e483391682) (ReplayFast.packedGroup 6 0x20cc41c880715021a7422b8379073a110c02e808d0735002e100811b029e04a408f8087031e00bc00581fd08ae02c4562896103c210e2100c8e50006211c428802b109502760008201013a046c043827704562bac07842018576015c1168236813b00041038237013a080418642378d7e0aec00281a10466004414983ad00fa187434a894d05f20edc1d88be50a8614cc1f48459067a049a119c2bb000a122418581fb044e187414e83568403193c100800310a22124425881f10162b141fb8149038b010c1448633038a1aca103c2bb000208ac103822d8536035435f8be504d218740b6839904c908ae2e080d5057600142ac822b077606a2115c5fb00e9088602687a5153d081e1868840836b0d44110829505660af41e140f78bf6156435880f70d6906b634a820681ef23741ba8627137606b40da80f714660af41a6831a840f17042fd8207062a0af2103c5c10bf624c419380c282d326ec0b441ff8abe001415d81a107fa024c008807d12ee07fa100c2bb00ad01ce35f8bf105320d2c03941ff842a091c14a83c681cb18b41e9400b801603920f7c00b153107a6005895e83cf002c3c541e38016112a0efc00b062d076e0058266839b002c17441c3801631620dfc00b03fd04d60058134834b002c1b7419b8016308a0ccc00b15d106560058c78831f002c637417380162cf20b8c00b0f91059e005879882cb002c360414f8016219a0a5c00b1089050e005881a8277002c44f411b8016226208cc00b06e5042600588928207002c30d40f1801620c2043c00b10ad00060058001112620f4004888d010e2244001884f040a1e243bf86b1111e145c078885f08f2111c45584eb0bde02dc00280e7081e08a41bd8295057e0d840838b0b0322159c12540f180162234448877f11261ac428b888f11de0dd4001884f10f2114c00280918576039c114829504e6085404840e7800a0aec113402b92b622ac221800300562b1422b87f707520c14382870d0e1e1be42fb80510daa08c42788165146a04ea043c00b0002021c42f864f107a224c3c4895b1156110c4f68bbb02420d1a043c001010e21e4004888d01331c8c43640978d7e039a043c001107a002c15d88930006213c4478057800a0d4402b842b0031015e012835117ca0c3c18d820f057a019414a82f30031012e26e8a88804b0b4c2ff80988003002c0048001004a012c4aa8057010d024615e89e680af002c494854b05d2015c50d868314e1015e2408b2900ad021e0058929000625c459481dd112e225445685e91332234434e8123010e103c12d851508621524483865b0c4e03643e48717052a0acc265807d0e92025a043c897133217a434e8123115a2ca449481dd032e046a025c0250002002402580871252193c0ee8091000a0aec07588350006211c43181a106a20dec00c851706160a5435a8011057a076a075c79d0902152c06e80bb0eee0e0402e85b5031d02ee2a5809f0f3a0ddc038833f0e36040c34f40918a96027c3ce848101ba02dc0758834810f012c0128009107e2184029c78d0605012e043805300020a6c35f8025001224a407880050576012c00180910a9602ec425404b8a96027c3ce84810c9e20dc41c83f7122a05241828733090e10241ec804b029d03c62a580dd013e028c075c2590639039e60f8365091608545f2892a814720dc39188388143028419a8b4c814304242a5809f08c6026e1c18b1e810f014c000829b0d7e0094004883f0006021c4288005057602460d08351059a0dec00c8539061609cc23040878012193c00fc86f003e21ea029c02500de00244eb80530d3624a446f85d30d3a08bc2bb809f1082026c43e405380122252012c00b00122114000800b1132152c3ce87991102009444f8a99123223bc358814d0141009600588811132152c04f879d03ba193c0728875122e0524051802382962972000c00b0012008c0128119125200040298405105e0ba40cd8481165224a44e3805680a72ca444b882b0bd226640cd878306c2103c06983f302e6014a000c0091252000404384810a96027c3ce864f165202440cd89c706ee015c42d8311101d015e2a5835500ae29c2048cb29104a208422b895b08c60c142c982be810f2184415809112b501d635f82cd0ce619d42448166800324a403a854b000220941aa8822800324a403a84810a96027c35f83950c9e000c0cd89930bce039c0b8884b0b8e21a455780010576021a000c19b1652096406980e106da1c64209800112c5039e4c985e70d7e24a4001809b000a0aec2e380e7010f068404382cd06f619d4185816681cf152c05dc3551091026e2a584910d0a0aac0754075872a193c5948003105621440cd8783049e01d400282bb03420b344378aaf138e026c07080e70bce1c6437680f1027a10f4142872d012e296c05d4075837e01d208cc009013b20fc04e8838816f17345a780d2813b20743b88037106d01164fe8064804b008c004884100de095a011c00b001222642a5883113e6008c54c898a8047002c44c8831176a23a4220854b013e1e74422864f0046219c012845711010096180874d0bf20cdc13c86d516ba027406f81e88047002c422883111322ed447484410c9e00943cc8395004500960058799004a0cb427f4025865e1ed2004c1950f1204640a182bb004a077402280050012)))) (q (q (ReplayFast.packedGroup 6 0x2c3ca808c80e7078c03940918012002c190408d8012002c0af406980262cc40b0402f869628ba011c211012d0026004811f004626b40a140238012008c017805b83fe09da004c0090016016c3b888431072202440e88370027028c021801301d21a7c08e81211295016e02d800b0199004e5b48043013a004c070806880b7002401183950ed202440ff80af040a02345b4805b09ba26bc50e83a901c221c404e8816811b08143b4880f10d2209415281c9135e287404640af8016226a048c7690016095411f8c49103e202c424820516d2010c009809d00d203841a180b90d3e04744a54069884e0ea435987f303e5004e2928068801302bc41c8809135a002c421883910122da43b88023001216f42ab89af13c6033c56d8331106620dc1f78033118e0bbc1ba81bd0026282c358851701222102057c00b015e033603680c990fe26b440c40af804600242de81dd072a02bc06481ff00b726bc26e820503da2874438805b0bde120c32a80e50cb5016e070805a8193081400181ed0012155c5e7880b1096314c5b287930e7a2da450f8a0100e20ea40de871b01c2282c06c8286815f008c005800310aa07fc44d405b89ba26bc02d40a38be209ec34e822f14b50236021808d01c202762f784830d3610fc551408d884e0ea457e86b080db081412c892f135e1374025406995a21ad2025c3f3032e149a011c023008f050c08f800b0236052c0b381ef03ce1ac40a680cf015e27ec4f7849900d9001e13883050e661c5c1d48705066227ec24f81970146036427786590d3e121408a81cb09a6001c209402b8be2108c32b4023804620fc04688ef00162b04358814d0ee220e429183f904e227ec1d48331081a00cc24a80d101e5008e015808d00960234000802b054a286c43d80470016008c35885250a4626bc0348205151101a62f780c910dd008e152887b186e205401188c707da0dd403482bd00ff0a5453d40698c4e30dc3a480cd0ab201ec4788097041e0eba015c08d005609640cb82050c5223bc22983f30d6205343c085a8805701a404680470c5223bc35883750a2e0014048802a80d302340ee8205072a18a41528271143a238c03f85ef0d36145432a404b854a065c1f98a1b040a26bc025405b884e01fa023c069011a016c00188e510a2207c4258629008d016e046805b013a2f3c00181f711ca212c1e0884880b707740468395013a2f3c02d8a1b040a23945628793014618a44d783d3050d028e31489af00fd016e5e7800b1436081447289af1942137431484d100b601fa04ec00310a1025e0d083fd0021023600588191086000c43f89ad0016215444b8005057621cc44d83fd00fa024428b8c0e810314941c386b480ff0384280819280e7079c08d4069801620fc4218a91106500de16983e904e608d422c402b912a1e4401b40218f1e047a005c02b0042163c005864f03da05f407781128057008400087d90d7e00ac0b5806903820e3c06d40698002002c010802b00d20be401780730c4e0122039c16b00fe020435f87d90b76011428680730bce1a7419183b9076619bc0ae81fa80e716ec18a8aa107fe060a022c61d008901a601780010042023435f800b0092189c25785e707c21a72024cb77079d00ae35f800100421f642dd8557005601245f280fb0c3a14340b6844f0146004433781fb0a2e11dc2d8826d0d16061c4e28318809300ac17c802100021afc2dd802f0a3a179c30e869d02da0c8c1d98947077100be0ca81c280570004010800b02fe1afc3ec85bb0aae08f414d81a90cf614342448011075a074c5e78391041630fc1f68191096a02d41658a15107100860058001005e012404e864f003e01cc2b4864f0676256c34e809709da13bc0108ab50fee1734392873301a600ac24382310daa01a44344097867609644ad88ab02b6128c3fb85cd09da1be40ce80d280e7218442d872310b101a616780df144900be017800b00d20004056838f038205ac35f85fb01ee01cc08c86c480d3002c017800100d2000404b80ad912a21f428d810e812f15642fd82cd01ee025c4dd85dd0a2e2fc420d835680d31afc06a81ad053601a4286816d02a602b2034c0d50c3a01940d78068815b0a6c2e080d50d7e00440568489147e07ea08cc38f02d61afc24580db97ca0c1a04bc2cd0d7e004403e8293075a187404b40ad8c3a17040d485590aa5028e17c83b8805f002c017809d814620fa017c02f0093046c08f8723025100be001885110961c8c424400b8002002c0178049000a0aec0d04049800a0aec024817f013a16ec2ab80db00220bdc08c8221025a02b407f83cd026207943458210825b0dec11380ff0b1104660e9829081b716ec2ab848906160dec3ec80ff03ae0192056c5bb0aae1874056826104c60a3412e868b02320c6204ec6bf0fb2001415d823317ca068403e817f002217541498370805f002c0178771029620cc04e8835100e0de434e805d150225a4058c443081d0276000808d108100be005858f0c9e027406d814f023e021c0c7802f08ae02c413a84cc81b7002c096809d8002023413b8001061a02362dd804d0bf622ec06d4037905a21c401b887c80170274000800b011a0aec0028695186a253428b837b0482049a046c2bb000a06842ac85fb059a1a5421e83c68017027400085690c9e002c3b8814b106a) (q (ReplayFast.packedGroup 6 0xf9c0628038804f006c006800b1572015435a878f0d6617c44d785210ca6009c020830906561de2020c00b0eea211c5b9804a804f0e6c42d401b801a193c013400d801a006c005818a801b0004004800f001a006c2f3824310e2205c3b4887d1136004c416401b80020014005800f1572006c2f38a95018a0bcc25a83e70b0600e615c876a803700040048005001e002c2ab824300820f4403683e705721acc52383ff0c4e145c2ef81870b6616042e88039047204d41bd400d80020014004800f0b7600c400d87d900ca031417984b507ce00340d582b713522a82005c0530ed201dc0054047800227e42c2858b091e1fe45f884b500f2168416a82d7083e0202005c00f00fe011c54a800a811b1da442a8849103e202c009884a808f000400282bb001e002403f855703ea011c00084b50b020f9c2ce40478012003c03f82bb008e002e4298a7f14c2002a040c3d51585011e000855703ea0014020821d00da019414a8047041a12842d3810a80db000400287f90b420eac25a40538002002400787d90ffe16ec0188065018a0adc061824d0aae014c2f3869b09d612d424b83e717260b72029c0010fb21ffc2dd803100ca031415b83a717e205b407a404980021f643ff85bb0062019406282b700d9006e2dd80310c6e013454f88c9156e2e441ad85b2801f003c00d82e4801f006c429806f02f20124007888e8093006c429802b8056002200dc04900360154029806b91da05e202ac0090b1e020442a40498c9e006c013c0090b1e0204013402b8b1e020200dc00500360124015875b09d60594523851708e60dec20e80608093006c015875b09d600241e88165000a010414f8a470a2e068a015c01b0056179c34d839500921a74004817900aa0ccc2bb8431024614542e5855f0b1e020432a862702e21e1c03585b28093000401580150011003e156800e8057002400d80490122189c6518359133217a4483802b02f21a7421d85768093000400480410ffe00142af82f5014e0aec0244039800210f415c85dd04e6177c01c8065034a083405582de807310f407c8c7f01f9006e00d80090c6e2d5401c401b8012000431b8005011a02442ff88d90c021ffc06282f307fa12d435f8b9502da276c00d8219011e06ea048c0010abe01042ef843d02660ae462680c50ac201e2046c0010c6e00542544081855a074203bc053019101ae0de869d02f21a6c5de80558006215402a884e80a70c240134041800a157c03182d302ad00c600085571239003607e807680130104006811b031e079c000800d008200240cc892d04ed0036006805300621e344288309112d00c6035800d80a6010455c800d10a22184156864f038d00360208ab900a60024040808d001a00042b4892d006224ec3b6408d90a600043ba808100822ae40298009125a207c42488c50c221ebc3408683055e0ac4173863309460fd2040c00100822ae40048847055a2314410892d10c500361bc800d08ba23f455a809b03fa25a422187f480a7014c02081bf00a601ae0208ab9085e00242b488ef10aa1e54018406181ae151a029c0010012193c029892d10fa214c56d881680a701043b480090ad2014c4288861031220ac3b1845d001a063405840538ed2014c0fe806110b620844068859158a02041fb828880c30de40184053908e207c40588491096115c3fb804307ee011656284388083014c022806107060102030c053008a002434a806b09b50126000829505c10116046800100121a540248627008a01841ae80c50a1a0adc06184b507ce0ae4626857b0d25011600086bf01220fa41f380450572160462684ad02890246000861d0d7e123c0488213096a2fc429d89368123000430e848f0b1606cc5f88986811b0024000807f0c3a01b400d89f903561672036c001000a0aec03f806d0c3a011c25a82130119011e00083e907ce1604023408d80020aec002858b096a168403c848b067a2b0a03fc001057600140b6835d018a04dc25a82b7048901b6000861d03ea1a3c10984b50af6236a035c001057600142ac8a4307fa1294201807e80a700244258851158a212c428884907ee0524405805310aa18a432288ee80a70004428864f0516071440f4047857201e462640398002001415d80e7052a09cc01c8b950c0212845558078806323bc47e800d08ba25a42218518801b0de402e40098012046c0438109023e152c15680310d090026004884f10f22b6c40940098012003442881eb10f5003600489290142009a004c00910a221ec56d88148013152c49480dd013e0034005808108c60cd4004869e801b202c629884b109227dc60783f707de1abc17182ec80170e0c1568a4516ca24243c984d08013045c4f5400385820006000800b0012210c41a814b0ee2111c001881d04fe20e422b8b6904a61bf441b83850026017455f4003801600044218009106a00341a2855702961dc41c2817d0d661ad426186271082145c4198607014a039c5f882a28003000400481128003000c0008569001a163c035401d888e012a001c009001621940368009000200340058003108e219410282a514361de400289af09ba0aec0d0885b16d20ea443180e10182025c2f78a950d3a03fc1e68323052a0072006c0470122023400680090016218442d8ab3085e191442c400d801a014a046c0470122) (ReplayFast.packedGroup 6 0x4ec0848143001a053c0b3800903c6047c22280cf055e0ac4359878f13c61a0434184c1084e005420683bd0add0046000800f00e6003600080170002003c004805b0012042408d81ef0a9600344c580f0801b012c00282bb001a06840668107010609dc0118010801f000413b8001001e005e0a189ad023d003e004800f0042001402b804b007606d4179836b010900360298211001a0dea003c16500c1000e01180f50bce1a6c2758097009601ec10b82090bb60d3c2d1807c8003000c003806f000200240298017185e0c8c00d8019010e064444d881710c621f441687df16d222ca00cc007002e01bc00f869a802f001c00081030012005c0b2806f0d3613ac0028c350a2e089c1bd80d708d2151a00bc00500a6012c01580cd007e029416980e709620cf422c852f044d001e00b80038002001c2c7801b0192006400180f88033044c40940178012001c2af8001002a005c34e832303fe002402982fb010e04cc01680890bca09cc04e4017800a001c00480530abe0aec0d08097012600f410a80e5028e01e405940158abe03fc00280530bce030407a8b63020a005416982f30102088c03240158452006448582730141000600a806f0002005c34e83230012014c17d8055016a30aa00bc0150c9e001c2c78017005221f200bc0070b7e00540008009000a0aec0d0817f186a145c113837b0f0e017c2d9810703a6020c00840158012001c2af86371376000400a82fb01320bec00480530bba04f406281b700f2107c03f40158002003c003864f0b1e077408880290ed2216c434862106fa013c02e81c70e061a0415782b112ea01ac150400f8012008401240018012012c1ca800700a60bf4007806f002a1a740bc856b0246007c2768091043e30ac05a805900aa036409986bf0096014c000812f018e05fc00b838d074605cc1b2401f89d600240258053000a30ac05a8059096a04cc58680c7044e0e3400640158012012c00a86bf01a9003e004804b000e157c31b89bb001e179c2ff88d90d36027403884eb01b2015c2ed8475074a0492007c9bb01de04f403e80d900e205a2003c009003e275c037800700a6019c44782fb001d019e00f8395111e24a44eb806f00120bf434d869d01ba174c0918090803f019c00f81e9135a0732033c01f0012001c01d81e9039a24a40ef8067112e20ac44685e916d2004c4594067803e001c0f481cd001200ec0ef8457000a24a415d809704922b1418280690902188403383e501a501a6562882911221dfc13f827d00d1019e0f484810c42101420780bb02c604844a581da80770014029804b0d2a03fc079813301f9007e3278009000e00ec4948025011e007c03a84ed00cd02662ff809c80cf1fdc05b8621013221e2012c053000a00941a8808100ce02aa03ac00705f60024029869b0d3e179c19180e917560554033c133010d00ee00380090046014c34a8a370076004416686bf0b8e01d4092821b0c0202fa01dc04b00760e3c0ac4023871a08540634007800e077401189d70d3624a434e8123111e174c06e8571013605dc342857f04b5008e003806703d2073434d869d09d60c8c4d6800900a6001434a8a371266041c011406780ce07743278021011e007c49480e080cf03ac015800700cd044e4d6887880cf275c004805300cd03ae0048053009600ac06680a501ce1a5451b4067801e223a003c0670bd222343c485f10c9e01bc2f381dd00121dfc477837d0716217c08983f3000d029605280d880cf0454064811503ba24a4033801f011e03860758110811f20344d6885a80cf01bc004808f019a019c06c869501c1045603785e703ba002401088971122044c3ca80eb10c9044e0028053009600ac066803f014a036407482d301ce0c7c5d5822907c62932010c021001102a602980d117e202a2088c8790a3606e2087c5c510b50076251801c82170b4c179808d00820192060c5e70182066a07fc053000a1a4a07ec567034d000e001836281f3000c16140bd800602f2000c181000103de0fc800081eb117c00040f3897e0002077c46b000103a6194800081cf11bc00040bf817e0002072c1f10001038e1f5800081c3061400040df925a000206dc111000102a6054800081b3038c00040d582a20002068c13f000103362c88000818f158c00040c598e6000205cc2b70001019e0338000807700ec00040b184260002057c3f1000101e603c800081570a3c0004015802a0002053c243000100fe01f8000814b050400040a18256000204fc497000102760b780008137000c12f409592420002048c00309c9023e0638000811b30e400040878ba20002040cbaf000101fe5cf800080ef12340004071818a0002036c8b1000101ae001819e80b30b7c000405585b60002029c2b5000101461a9800080970d2400040418366000201ac1b1000100ae17a8000804f000415a855903b224841f5402180020ad4063835100420ebc03d8019012e09cc2be402180020d4410b82090ace2ebc2ff846c803701ac3ca400f80021a7404a8570801b0c2c0ba400b80020bd402c40098012002c09d808711f606541568bbd14fe1e4c484825300e21bdc38a8021055a00d40bd8203044a014456f400b8012193c01580868013002c006826b0016009c00d8009001e00e4331800d0ed20c240464039800216f44da81b107e2))) (q (q (ReplayFast.packedGroup 4 0x21f4008882d002621c2008c003102d003e3b48b4f0039000e000800d000600443b48009001e023c17d8b4f002e006c064801d9306007200dc557001216ec2fd80af00e202a2008c0090aae014c07f800f05f6005c008805100e20342008c557152a02bc032859f006d003e01c85e7014d000e0068003000200241ca8769001e03241f9819700a6002c2b4801106ea03b435986b50f1e18bc290882510d20c0402180a3017a1cac51284ef0ca21a6a008c04b0aae014c2ed802f01c62fc4008809f15290046029804b063201b404585db0016155c02385dd07ce0404049400380060022007c0530016155c02685bb0bf618dc0c388c901ea17742d989f511460432006c0010012003400786c90a2e1a5443e851b05760042007c00d0002002402986951262006c064800f03aa146c087401b80a601ec04a821703b2073c00d80770102055200dc5590c0a11b2003c37b044e11a400340198012014c09c80cb064602d40684011800a03fc4a6855b024d00360048001002a0034008864f10c6205c44a87f7105a21c443e804307ee0524022401780c6010403f4015806a170407b82d90c3a01c4046400d8002002406f800c80230004004800f015a001434a80ff01b602c408584b4801f00040048077001b1a540134001800209dc0008011001e) (ReplayFast.packedGroup 2 0x3c44d4007800200340048053001600140018769000e004406440078012014c005804b0b761f64018806500e202e402c80c301f6160c5164005802600340008003000a005461a85170576001a00ac00900a616ec00a87d900620bec040806500e20152009c00d00120004029800b00061da4024889b0023)) (q (ReplayFast.packedGroup 1 0x4a4002814f002a078c09d89af12120064198811f019e11141f78032800b000c00682770012050c08f89ad03fd000e003800500060004006801510c6) (ReplayFast.packedGroup 0 0x6050c0b38001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2430101 : (runProg 6 (evenMask 217) (s2430101,get4 s2430101 0) p2430101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h91 h106 h108 h112 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u107 := (R u112 (R u108 (R u106 Z2250 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2260 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2261 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2262 106) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2430101 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4007,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1004,(R (R Z1796 u100 100) u107 107),Z2783⟩,⟨⟨(R u71 Z312 71),(R Z4130 u107 107),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1184,Z2017,(R u57 Z2927 57)⟩,⟨Z618,(R (R Z1451 u61 61) u157 157),(R u106 Z2361 106),Z3491⟩,⟨(R Z814 u145 145),(R u63 Z1544 63),Z2583,(R Z3919 u107 107)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4035,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1060 6),Z1886,Z2803⟩,⟨(R u1 Z379 1),Z1213,(R u121 Z2107 121),Z3198⟩,⟨(R u6 Z651 6),(R Z1480 u125 125),(R u63 Z2398 63),Z3602⟩,⟨Z868,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2626,Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4058 u53 53),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),(R u6 Z1924 6),Z2844⟩,⟨(R u106 Z454 106),Z1269,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3312 u124 124) u127 127)⟩,⟨(R u7 Z695 7),Z1499,(R u112 (R u108 Z2478 108) 112),Z3749⟩,⟨Z902,(R u1 Z1649 1),Z2686,Z3962⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4096,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u7 Z1974 7),Z2890⟩,⟨(R (R Z549 u44 44) u140 140),(R Z1321 u122 122),(R Z2323 u125 125),Z3384⟩,⟨Z745,Z1522,(R u121 Z2528 121),Z3897⟩,⟨Z963,(R Z1718 u42 42),(R Z2750 u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4016 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2787⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4136,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1190,(R u112 Z2045 112),(R u121 Z2937 121)⟩,⟨(R Z627 u69 69),Z1456,(R u112 (R u106 Z2366 106) 112),Z3501⟩,⟨(R u65 Z832 65),(R u63 (R u27 Z1552 27) 63),(R Z2591 u122 122),Z3925⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4041,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),Z1895,(R u63 Z2811 63)⟩,⟨(R Z391 u137 137),(R u57 Z1225 57),(R u106 Z2148 106),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u70 Z667 70),Z1484,(R u112 Z2410 112),Z3635⟩,⟨Z878,Z1623,Z2630,Z3946⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4078 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1110,(R u70 Z1938 70),(R Z2856 u127 127)⟩,⟨(R u27 Z477 27),(R (R (R Z1292 u28 28) u58 58) u154 154),Z2280,Z3320⟩,⟨(R u7 Z703 7),Z1508,Z2488,Z3811⟩,⟨(R u27 Z913 27),(R Z1661 u161 161),(R (R Z2698 u100 100) u124 124),Z3968⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z4103 u100 100) u107 107),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),(R u71 Z1988 71),Z2896⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R u27 Z1339 27),(R Z2328 u125 125),Z3390⟩,⟨Z768,Z1528,Z2541,(R Z3903 u76 76)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u106 Z1736 106),Z2764,(R Z3991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4023 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,Z1852,Z2792⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4149,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1196,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u6 Z635 6),Z1462,(R u112 Z2371 112),Z3521⟩,⟨Z845,(R (R Z1585 u91 91) u127 127),Z2607,(R Z3929 u53 53)⟩⟩,⟨⟨⟨Z88,Z4046,Z88,Z88⟩,(R u6 Z1076 6),Z1905,(R u63 Z2823 63)⟩,⟨(R u65 Z411 65),(R u57 (R u27 Z1232 27) 57),(R u108 (R u106 Z2158 106) 108),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u70 Z676 70),Z1488,(R u112 (R u108 Z2467 108) 112),Z3665⟩,⟨Z886,Z1635,Z2642,Z3952⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4084,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2862⟩,⟨(R u27 Z490 27),Z1301,(R (R Z2300 u61 61) u173 173),Z3351⟩,⟨(R u71 Z720 71),Z1512,(R u57 Z2502 57),Z3823⟩,⟨Z928,(R u65 Z1679 65),Z2732,Z3972⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z4108 u53 53) u100 100),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,(R u71 Z1997 71),Z2904⟩,⟨(R Z602 u5 5),(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R (R Z2351 u42 42) u48 48),Z3441⟩,⟨Z792,Z1532,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3907⟩,⟨Z990,Z1749,Z2768,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4028 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),Z1880,Z2797⟩,⟨⟨(R u1 Z370 1),Z4156,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u57 Z2083 57),Z3178⟩,⟨(R u6 Z644 6),(R Z1476 u125 125),Z2393,Z3546⟩,⟨Z858,Z1601,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4053 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),(R u6 Z1918 6),Z2835⟩,⟨Z433,(R u121 Z1252 121),Z2183,(R u112 Z3304 112)⟩,⟨Z686,Z1493,(R u112 Z2471 112),Z3742⟩,⟨Z895,Z1639,Z2646,(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4090 u100 100),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1129 7),Z1952,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R (R Z526 u91 91) u107 107),(R Z1317 u122 122),Z2311,Z3376⟩,⟨(R u71 Z729 71),Z1517,(R u121 Z2519 121),Z3866⟩,⟨(R Z948 u91 91),Z1696,Z2742,(R Z3980 u76 76)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4125 u107 107),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1174,(R u71 Z2003 71),Z2909⟩,⟨Z610,(R (R (R Z1425 u76 76) u91 91) u124 124),(R u112 Z2357 112),Z3469⟩,⟨(R u1 Z802 1),(R u63 Z1538 63),Z2573,Z3913⟩,⟨Z1000,Z1760,(R Z2777 u53 53),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4008,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1027 u5 5) u53 53),(R (R Z1797 u100 100) u107 107),Z2784⟩,⟨⟨(R u71 Z313 71),Z4133,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1186,Z2023,(R u57 Z2928 57)⟩,⟨Z619,(R (R Z1452 u61 61) u157 157),(R u106 Z2362 106),Z3495⟩,⟨(R u65 Z821 65),(R u63 (R u27 Z1547 27) 63),Z2586,(R Z3920 u107 107)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4036 u100 100),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1063 6),Z1889,Z2804⟩,⟨(R u1 Z382 1),Z1216,(R u121 Z2109 121),Z3204⟩,⟨(R u6 Z653 6),Z1481,(R u63 Z2399 63),Z3613⟩,⟨Z873,Z1618,Z2627,(R Z3943 u76 76)⟩⟩,⟨⟨⟨Z161,Z4059,Z161,Z161⟩,(R u70 Z1102 70),(R u6 Z1925 6),Z2845⟩,⟨(R u106 Z457 106),Z1274,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u7 Z697 7),Z1500,(R u112 (R u108 Z2479 108) 112),Z3756⟩,⟨(R u27 Z903 27),(R u1 Z1650 1),(R (R Z2694 u100 100) u124 124),Z3965⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4097 u53 53),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u7 Z1976 7),Z2891⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R u27 Z1333 27),(R Z2325 u125 125),Z3385⟩,⟨Z751,Z1523,(R u121 Z2529 121),Z3900⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R u106 Z1724 106),(R Z2751 u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1035,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2788⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4138,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1191,(R u112 Z2051 112),(R u121 Z2938 121)⟩,⟨(R Z628 u69 69),Z1457,(R u112 (R u106 Z2367 106) 112),Z3505⟩,⟨(R u65 Z834 65),(R u63 (R u27 Z1553 27) 63),(R Z2592 u122 122),Z3926⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4042,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1071 6),(R Z1900 u69 69),Z2813⟩,⟨(R u65 Z399 65),(R u57 Z1226 57),(R u106 Z2150 106),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u70 Z668 70),Z1485,(R u112 Z2412 112),Z3641⟩,⟨Z880,Z1627,Z2639,Z3947⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4080 u107 107),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1113 7),(R u70 Z1940 70),(R Z2857 u127 127)⟩,⟨(R u27 Z480 27),(R (R (R Z1293 u28 28) u58 58) u154 154),Z2283,Z3321⟩,⟨(R u7 Z704 7),Z1509,(R u57 Z2490 57),Z3816⟩,⟨(R u27 Z916 27),(R u65 Z1670 65),(R (R Z2699 u100 100) u124 124),(R Z3969 u53 53)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4104 u100 100),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),(R u71 Z1991 71),Z2898⟩,⟨Z580,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),Z2329,Z3413⟩,⟨(R u112 Z775 112),Z1529,Z2548,(R Z3904 u76 76)⟩,⟨Z978,(R Z1742 u100 100),Z2765,(R Z3992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4025 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,(R (R Z1875 u5 5) u53 53),Z2793⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4151,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1198,(R u57 Z2078 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u6 Z638 6),Z1466,(R u106 Z2372 106),Z3522⟩,⟨Z847,(R (R Z1586 u91 91) u127 127),Z2610,(R Z3930 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4049,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1077 6),(R u6 Z1909 6),(R u63 Z2824 63)⟩,⟨Z417,(R u57 Z1235 57),(R u106 Z2161 106),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u70 Z677 70),Z1490,(R u112 (R u108 Z2468 108) 112),Z3689⟩,⟨Z889,Z1636,Z2643,Z3953⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4085 u53 53),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1124 7),(R u70 Z1949 70),Z2863⟩,⟨(R u27 Z493 27),Z1303,(R (R Z2301 u61 61) u173 173),Z3372⟩,⟨(R u71 Z723 71),Z1513,(R u57 Z2503 57),Z3824⟩,⟨Z931,(R u65 Z1681 65),Z2733,Z3975⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4109 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,(R u71 Z1999 71),Z2906⟩,⟨(R Z604 u5 5),(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R Z2352 u42 42) u48 48),Z3443⟩,⟨(R u1 Z795 1),Z1533,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3908⟩,⟨Z992,Z1751,Z2770,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4030 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),Z1881,Z2800⟩,⟨⟨(R u1 Z373 1),(R Z4158 u53 53),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1207,(R u121 (R u106 Z2096 106) 121),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z647 6),(R Z1477 u125 125),(R u63 Z2394 63),Z3550⟩,⟨Z860,(R (R (R Z1609 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),(R u6 Z1920 6),Z2836⟩,⟨(R Z443 u42 42),(R u121 Z1260 121),Z2188,Z3305⟩,⟨(R u7 Z688 7),Z1494,(R u112 (R u108 Z2472 108) 112),Z3743⟩,⟨Z897,Z1640,Z2674,(R Z3959 u107 107)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4092 u107 107),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1130 7),Z1958,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z528,(R Z1318 u122 122),Z2313,Z3378⟩,⟨(R u71 Z730 71),Z1518,(R u121 Z2522 121),Z3868⟩,⟨(R Z949 u91 91),Z1699,Z2745,Z3981⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4126 u107 107),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1176,(R u71 Z2004 71),Z2910⟩,⟨Z612,(R (R (R Z1426 u76 76) u91 91) u124 124),(R u112 Z2358 112),Z3470⟩,⟨(R u1 Z804 1),(R u27 Z1540 27),Z2577,Z3914⟩,⟨Z1001,Z1763,Z2780,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1028 u5 5) u53 53),Z1800,Z2785⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4134,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1187,(R Z2033 u48 48),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z622,(R (R Z1453 u61 61) u157 157),Z2363,Z3498⟩,⟨(R u65 Z824 65),(R u63 Z1549 63),(R Z2588 u122 122),Z3921⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4038 u107 107),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1065 6),Z1890,Z2805⟩,⟨(R u1 Z383 1),(R u57 (R u27 Z1220 27) 57),(R u108 (R u106 Z2145 106) 108),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u70 Z661 70),Z1482,(R u63 Z2401 63),Z3632⟩,⟨Z875,Z1620,Z2628,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z162,Z4061,Z162,Z162⟩,(R u70 Z1103 70),(R Z1926 u166 166),(R Z2853 u127 127)⟩,⟨(R u106 Z466 106),Z1286,(R (R Z2196 u59 59) u171 171),Z3318⟩,⟨(R u7 Z700 7),Z1502,(R u112 (R u108 Z2480 108) 112),Z3757⟩,⟨Z905,(R u1 Z1653 1),(R Z2695 u124 124),Z3966⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4098,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),(R u7 Z1977 7),Z2892⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R u27 Z1334 27),(R Z2326 u125 125),Z3386⟩,⟨(R Z761 u48 48),Z1525,(R u121 Z2531 121),Z3901⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z1725,(R Z2752 u125 125),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4019 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1037,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2790⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4147,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1193,(R Z2060 u100 100),(R u121 Z2942 121)⟩,⟨(R Z632 u69 69),Z1459,(R u112 (R u106 Z2368 106) 112),Z3517⟩,⟨(R u65 Z837 65),Z1562,(R Z2593 u122 122),Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4043 u53 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1073 6),(R Z1901 u69 69),(R u63 Z2814 63)⟩,⟨(R u65 Z402 65),(R u57 (R u27 Z1229 27) 57),(R u106 Z2152 106),(R Z3210 u122 122)⟩,⟨(R u70 Z673 70),Z1486,(R (R Z2434 u107 107) u127 127),Z3661⟩,⟨Z882,Z1631,Z2640,Z3948⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4081,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1116 7),(R u70 Z1941 70),(R Z2858 u127 127)⟩,⟨Z481,(R (R Z1294 u58 58) u154 154),(R (R Z2297 u61 61) u173 173),Z3324⟩,⟨(R u7 Z706 7),Z1510,(R u57 Z2496 57),Z3817⟩,⟨Z921,(R u65 Z1673 65),Z2729,(R Z3970 u53 53)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4106 u100 100),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1155 71),(R u71 Z1993 71),Z2900⟩,⟨Z596,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),Z2337,Z3415⟩,⟨(R u112 Z781 112),Z1530,Z2560,Z3905⟩,⟨Z979,Z1746,Z2766,(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4026 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1045,(R (R Z1876 u5 5) u53 53),Z2794⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4153 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1200,(R u57 Z2080 57),(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127)⟩,⟨(R u6 Z641 6),Z1468,(R u106 Z2374 106),Z3524⟩,⟨Z854,Z1587,Z2613,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4050,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),(R u6 Z1914 6),(R Z2829 u53 53)⟩,⟨Z421,(R u121 Z1249 121),(R (R u106 Z2168 106) u122 122),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u70 Z679 70),Z1491,(R u112 Z2469 112),Z3690⟩,⟨Z892,Z1637,Z2644,Z3954⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4086,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1126 7),(R u70 Z1950 70),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z496,Z1309,(R (R Z2302 u61 61) u173 173),Z3373⟩,⟨(R u71 Z726 71),Z1514,(R Z2511 u53 53),Z3825⟩,⟨Z937,Z1687,Z2736,Z3976⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4111 u100 100),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1168,(R u71 Z2000 71),Z2907⟩,⟨Z607,Z1412,(R (R Z2355 u42 42) u48 48),Z3445⟩,⟨(R u1 Z798 1),Z1534,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3911⟩,⟨Z998,Z1752,Z2771,Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1054 u69 69),Z1883,Z2801⟩,⟨⟨(R u1 Z376 1),(R Z4160 u53 53),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1210,(R u121 (R u106 Z2098 106) 121),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z648 6),(R Z1478 u125 125),Z2395,Z3598⟩,⟨Z863,(R (R (R Z1610 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),(R u6 Z1921 6),Z2838⟩,⟨(R Z446 u42 42),(R u121 Z1261 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u112 Z3306 112)⟩,⟨(R u7 Z691 7),Z1496,(R u112 (R u108 Z2473 108) 112),Z3745⟩,⟨Z898,(R u1 Z1644 1),Z2677,(R Z3960 u107 107)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4093,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2888⟩,⟨Z529,(R Z1319 u122 122),Z2317,Z3380⟩,⟨(R u71 Z732 71),Z1519,(R u121 Z2523 121),Z3895⟩,⟨Z951,Z1705,(R Z2747 u125 125),Z3982⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z4127 u53 53) u107 107),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1178,Z2005,Z2911⟩,⟨Z613,Z1428,(R u112 Z2359 112),Z3472⟩,⟨(R u1 Z806 1),(R u63 (R u27 Z1541 27) 63),Z2579,(R Z3915 u100 100)⟩,⟨Z1002,Z1784,Z2781,(R Z4005 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4012,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1032,Z1812,Z2786⟩,⟨⟨Z315,(R Z4135 u53 53),Z315,Z315⟩,Z1189,(R Z2035 u48 48),(R u121 Z2936 121)⟩,⟨Z625,(R (R Z1454 u61 61) u157 157),Z2365,Z3500⟩,⟨(R u65 Z830 65),(R u63 Z1550 63),(R Z2589 u122 122),Z3922⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4039,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1067 6),Z1892,Z2806⟩,⟨(R u1 Z386 1),(R u57 Z1223 57),(R u108 (R u106 Z2147 106) 108),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u70 Z664 70),Z1483,(R Z2404 u48 48),Z3633⟩,⟨Z876,Z1622,Z2629,Z3945⟩⟩,⟨⟨⟨Z163,Z4077,Z163,Z163⟩,Z1105,(R u70 Z1935 70),(R Z2854 u127 127)⟩,⟨(R Z468 u76 76),(R (R (R Z1291 u28 28) u58 58) u154 154),Z2276,Z3319⟩,⟨(R u7 Z701 7),Z1505,(R u112 Z2485 112),Z3773⟩,⟨(R u27 Z907 27),(R u1 Z1658 1),(R (R Z2697 u100 100) u124 124),Z3967⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4100,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),(R u7 Z1978 7),Z2895⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u27 Z1336 27),(R Z2327 u125 125),Z3388⟩,⟨(R Z763 u48 48),Z1526,(R u121 Z2532 121),Z3902⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u106 Z1727 106),Z2753,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4022 u76 76) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2791⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4148 u53 53),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1194,Z2064,(R u121 Z2943 121)⟩,⟨Z633,Z1460,(R u112 Z2369 112),Z3519⟩,⟨Z840,Z1563,Z2594,Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4044,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1074 6),(R Z1902 u69 69),(R u63 Z2815 63)⟩,⟨(R u65 Z405 65),(R u57 (R u27 Z1231 27) 57),(R u108 (R u106 Z2154 106) 108),(R u63 Z3231 63)⟩,⟨(R u70 Z674 70),Z1487,(R u112 (R u108 Z2466 108) 112),Z3663⟩,⟨Z884,Z1634,Z2641,Z3951⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4083,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2859⟩,⟨(R u27 Z484 27),(R (R (R Z1295 u28 28) u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z3328⟩,⟨(R u71 Z714 71),Z1511,(R u57 Z2497 57),Z3818⟩,⟨Z925,(R u65 Z1676 65),Z2730,Z3971⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4107 u100 100),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1156 71),(R u71 Z1994 71),Z2901⟩,⟨(R Z601 u5 5),(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),Z2339,Z3425⟩,⟨(R Z786 u76 76),Z1531,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3906⟩,⟨Z981,Z1748,Z2767,(R Z3996 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4027 u53 53) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,(R (R Z1878 u5 5) u53 53),Z2796⟩,⟨⟨Z368,Z4154,Z368,Z368⟩,Z1202,(R u57 Z2081 57),Z3158⟩,⟨(R u6 Z642 6),Z1471,Z2382,Z3545⟩,⟨Z856,Z1589,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4051 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),(R u6 Z1915 6),Z2833⟩,⟨Z424,(R u121 Z1251 121),Z2181,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z682,Z1492,(R u112 Z2470 112),Z3696⟩,⟨Z894,Z1638,Z2645,(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4088,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R (R Z525 u76 76) u91 91) u107 107),Z1312,Z2304,Z3375⟩,⟨(R u71 Z727 71),Z1516,(R u121 Z2516 121),Z3854⟩,⟨(R Z945 u91 91),Z1693,Z2739,(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4123 u107 107),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1172,(R u71 Z2002 71),Z2908⟩,⟨Z609,(R (R (R Z1424 u76 76) u91 91) u124 124),(R u112 (R u106 Z2356 106) 112),Z3446⟩,⟨(R u1 Z800 1),(R u27 Z1535 27),Z2570,Z3912⟩,⟨Z999,Z1754,(R Z2776 u53 53),Z4002⟩⟩⟩,⟨⟨⟨⟨Z35,Z4034,Z35,Z35⟩,Z1057,Z1884,Z2802⟩,⟨⟨(R u1 Z377 1),Z4163,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1212,(R u121 (R u106 Z2100 106) 121),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z650 6),(R Z1479 u125 125),(R u63 Z2396 63),Z3599⟩,⟨Z866,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2625,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4057,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),(R u6 Z1923 6),Z2839⟩,⟨Z453,(R Z1263 u91 91),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u112 Z3310 112)⟩,⟨(R u7 Z694 7),Z1497,(R u112 Z2476 112),Z3746⟩,⟨(R u27 Z900 27),(R u1 Z1647 1),Z2680,Z3961⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4095,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u7 Z1968 7),Z2889⟩,⟨Z538,(R Z1320 u122 122),Z2320,Z3382⟩,⟨Z739,Z1520,(R u121 Z2525 121),Z3896⟩,⟨Z952,(R Z1715 u42 42),(R Z2748 u125 125),Z3984⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4128 u107 107),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1181,Z2011,(R u57 Z2926 57)⟩,⟨Z616,(R (R Z1450 u61 61) u157 157),(R u106 Z2360 106),Z3488⟩,⟨(R u1 Z808 1),(R u63 Z1543 63),Z2580,(R Z3916 u100 100)⟩,⟨Z1003,(R (R Z1794 u100 100) u107 107),Z2782,(R Z4006 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2430101 ok2430101)
