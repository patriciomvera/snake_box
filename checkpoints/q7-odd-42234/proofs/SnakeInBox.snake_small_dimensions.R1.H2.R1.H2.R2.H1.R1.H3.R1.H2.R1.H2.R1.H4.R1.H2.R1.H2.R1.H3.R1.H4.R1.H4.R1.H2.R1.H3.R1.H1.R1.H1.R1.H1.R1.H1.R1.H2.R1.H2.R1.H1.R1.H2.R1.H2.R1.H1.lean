import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244303) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 16643981319) (lf 94569074278532) (lf 94569074278532)) (lf 5570601027) (lf 15772442787)) (node (node (lf 385055) (lf 3309887) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 126456320278586) (lf 3020251173) (lf 3020251173)) (lf 129206509478091) (lf 1071986469458690250)) (node (node (lf 10268893331) (lf 3514795) (lf 10268893331) (lf 10268893331)) (lf 1532083) (lf 131955422773392) (lf 132507192058031)) (node (node (lf 14832378013) (lf 3473791) (lf 14832378013) (lf 14832378013)) (lf 105015911276699) (lf 8389369941) (lf 208915598639164))) (node (node (node (lf 873787397950718084) (lf 3473689) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 14362001425) (lf 127005338427555) (lf 127005338427555)) (lf 55530505150531) (lf 1612349146650951718)) (node (node (lf 270353) (lf 3162439) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 117661971955796) (lf 12684992677) (lf 12684992677)) (lf 7315529805) (lf 62129722662989)) (node (node (lf 10330428900450345582600) (lf 3391851) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1387141674337337364) (lf 12544200348022960848916) (lf 1974385)) (node (node (lf 10805829787) (lf 12483338298) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 1135028616763703452) (lf 210015244501054))) (node (node (node (lf 1237127) (lf 3211559) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 17046683665) (lf 128104447402121) (lf 128104447402121)) (lf 56629748359235) (lf 1071983720075411622)) (node (node (lf 82814444134824463330082835) (lf 3178833) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 139652339056726) (lf 11879702695) (lf 11879702695)) (lf 1695823) (lf 139104396091565)) (node (node (lf 32437539397651) (lf 3441009) (lf 32437539397651) (lf 32437539397651)) (lf 1515577) (lf 1540282755446358086) (lf 141303419314385)) (node (node (lf 2214830105) (lf 16107217008) (lf 2214830105) (lf 2214830105)) (lf 4228341807) (lf 140202699612319) (lf 141304291885304))) (node (node (node (lf 9887797121271134814212) (lf 3260721) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736881380318609451) (lf 11274879016) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1035945575395639430) (lf 13355938164705535475786)) (node (node (lf 5704491029) (lf 3424599) (lf 5704491029) (lf 5704491029)) (node (lf 7583703081) (lf 136354877866086) (lf 7583703081) (lf 7583703081)) (lf 16040714443) (lf 69826438324327)) (node (node (lf 1286173) (lf 3473785) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 136903762026649) (lf 25233924152)) (node (node (lf 12013854883) (lf 589831) (lf 12013854883) (lf 12013854883)) (lf 4228358193) (lf 193520221159456) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3522835) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 17046683655) (lf 56628003282983) (lf 56628003282983)) (lf 6644359235) (lf 59930162274341)) (node (node (lf 1302673) (lf 3440961) (lf 1302673) (lf 1302673)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (lf 120410416439491) (lf 1071985919098699946)) (node (node (lf 14429659287) (lf 3391845) (lf 14429659287) (lf 14429659287)) (lf 12550824083) (lf 5704933395) (lf 131407411994831)) (node (node (lf 8117414157133615939732) (lf 1105925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221082) (lf 68725718556749) (lf 141304224653533))) (node (node (node (lf 303109) (lf 3195163) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 819217) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 128108608643239)) (node (node (lf 1319057) (lf 3375433) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 128657088397396) (lf 1433647) (lf 1433647)) (lf 100344827939109294114947140) (lf 68726792429645)) (node (node (lf 119307280507017) (lf 3178861) (lf 119307280507017) (lf 119307280507017)) (lf 12819308711) (lf 119311307415701) (lf 62129722499121)) (node (node (lf 10671579287) (lf 14228168788) (lf 10671579287) (lf 10671579287)) (lf 1024061) (lf 6376054863) (lf 141304358887615))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 10201137176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151012419) (lf 136905372803241)) (node (node (lf 10403111059) (lf 3195219) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 16107913328) (lf 12819226795) (lf 12819226795)) (lf 5302214727) (lf 1135037413930401964)) (node (node (lf 87421711769747) (lf 3539313) (lf 87421711769747) (lf 87421711769747)) (lf 3825541145) (lf 1540282755446259734) (lf 8892402629997261095088)) (node (node (lf 1335331) (lf 16912523388) (lf 1335331) (lf 1335331)) (lf 8523341855) (lf 1004422578034032798) (lf 3162371))) (node (node (node (lf 1286277) (lf 3424565) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 11275108392) (lf 129204227498147) (lf 129204227498147)) (lf 44535120437257) (lf 13355929156955920744490)) (node (node (lf 117108525670547) (lf 3178845) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849705) (lf 136355146301546) (lf 132503030849705) (lf 132503030849705)) (lf 8781650092566125297862) (lf 69826438324271)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (lf 94902964506261946789871642) (lf 136354006204568) (lf 141303956185305)) (node (node (lf 8338730055520019054755) (lf 14362001415) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228259873) (lf 6778806339) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 11274616849) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15235326147) (lf 13134568224772871192612)) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 1785928) (lf 7315365933) (lf 7315365933)) (lf 981897982156300482) (lf 62129722712141)) (node (node (lf 14429708439) (lf 3539301) (lf 14429708439) (lf 14429708439)) (lf 3422855189) (lf 1744981) (lf 140203773452495)) (node (node (lf 4228128799) (lf 1187845) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 139103053766869) (lf 140754468831420))) (node (node (node (lf 1351813) (lf 3440925) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 15704342545) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926681115943859833552900) (lf 131407143526599)) (node (node (lf 1543675923) (lf 3490121) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 15906480331) (lf 110016824881924623630434348)) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819259543) (lf 120960776315028) (lf 1657386792661942320)) (node (node (lf 14966579351) (lf 1785989) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 8523603999) (lf 140754603065534))) (node (node (node (lf 684626317392527492) (lf 3522857) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560118009301034123400) (lf 10201366552) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98531217785703672605851654) (lf 136355080093864)) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 15435874404) (lf 16040583343) (lf 16040583343)) (lf 7449731143) (lf 69826572574827)) (node (node (lf 120407060603027) (lf 3473779) (lf 120407060603027) (lf 120407060603027)) (lf 8120639529) (lf 122609976533143) (lf 811091)) (node (node (lf 2886000675) (lf 1105937) (lf 2886000675) (lf 2886000675)) (lf 12819325103) (lf 6376104017) (lf 3227907))) (node (node (node (lf 1679517) (lf 3359035) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 136350717116456) (lf 129205167055019) (lf 129205167055019)) (lf 1477224663142154248) (lf 131407546245291)) (node (node (lf 954848893111279748) (lf 3211615) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1080961229026295952) (lf 138554572243056) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7583965263) (lf 110621361578709332567638062)) (node (node (lf 6241361941) (lf 3441021) (lf 6241361941) (lf 6241361941)) (lf 11584825526706189451290) (lf 122610245001371) (lf 140754200363224)) (node (node (lf 6778298403) (lf 819207) (lf 6778298403) (lf 6778298403)) (lf 1441185969646010416) (lf 6913024035) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 589841) (lf 11745435815) (lf 11745435815)) (lf 1017924579749298371) (lf 1612349146651181126)) (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 16107044936) (lf 15906218155) (lf 15906218155)) (lf 6241755211) (lf 59930565189677)) (node (node (lf 18143619768329) (lf 3457383) (lf 18143619768329) (lf 18143619768329)) (lf 1387141674337452068) (lf 51132995510293) (lf 8855513644349823500462)) (node (node (lf 6375596059) (lf 10201636888) (lf 6375596059) (lf 6375596059)) (lf 8389107771) (lf 139103053717709) (lf 2089087))) (node (node (node (lf 188423) (lf 3178789) (lf 188423) (lf 188423)) (node (lf 10920724719606218145800) (lf 16643981329) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 954875284410613892) (lf 1071984270166999238)) (node (node (lf 1812127763) (lf 3244363) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 128657222615126) (lf 4228243495) (lf 4228243495)) (lf 14832738501) (lf 132507057873069)) (node (node (lf 7969822190145161576584) (lf 3309935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954128022) (lf 1761367) (lf 132507192074449)) (node (node (lf 2214846489) (lf 15436128358) (lf 2214846489) (lf 2214846489)) (lf 138551150198956) (lf 122610245099727) (lf 141304359002361))) (node (node (node (lf 630801) (lf 3260715) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 136349643374616) (lf 58827831894059) (lf 58827831894059)) (lf 127008023044291) (lf 61030211084331)) (node (node (lf 5704425491) (lf 3490133) (lf 5704425491) (lf 5704425491)) (node (lf 7583703087) (lf 16912449636) (lf 7583703087) (lf 7583703087)) (lf 14966989007) (lf 62129856897103)) (node (node (lf 120409073901723) (lf 3375481) (lf 120409073901723) (lf 120409073901723)) (lf 16711622825) (lf 122060220711062) (lf 1859763)) (node (node (lf 87650737709102135901454371) (lf 11274616839) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866527) (lf 193520355475536) (lf 3326211))) (node (node (node (lf 385041) (lf 3522875) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 116560715481146) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 58829174300739) (lf 131407411962059)) (node (node (lf 47830836371475) (lf 3408225) (lf 47830836371475) (lf 47830836371475)) (node (lf 417827) (lf 139654889193596) (lf 417827) (lf 417827)) (lf 7583965257) (lf 132507192090831)) (node (node (lf 10537361557) (lf 3359103) (lf 10537361557) (lf 10537361557)) (lf 103916399648939) (lf 120960977551514) (lf 2072701)) (node (node (lf 6778363941) (lf 15704342535) (lf 6778363941) (lf 6778363941)) (lf 1441184869865881632) (lf 15772475619) (lf 3293453))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 155655) (lf 155655)) (node (lf 94569275629700) (lf 16644104312) (lf 94569275629700) (lf 94569275629700)) (lf 6644342851) (lf 1053968771877191842)) (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 128655343566906) (lf 4094009387) (lf 4094009387)) (lf 120410282221763) (lf 1071986469458690218)) (node (node (lf 118207768879251) (lf 3539297) (lf 118207768879251) (lf 118207768879251)) (lf 1466531) (lf 131955422757008) (lf 140203907735759)) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 6241820701) (lf 1711436585126035516))) (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 14362484822) (lf 15503515811) (lf 15503515811)) (lf 55531042021443) (lf 13208364209366475784230)) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 14631469140) (lf 15906218149) (lf 15906218149)) (lf 6241755205) (lf 62129722662957)) (node (node (lf 101715094462613) (lf 3441003) (lf 101715094462613) (lf 101715094462613)) (lf 12819308723) (lf 1531274456545656852) (lf 62129856946257)) (node (node (lf 10805829783) (lf 589829) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 1135028616763637916) (lf 1720444884026638398))) (node (node (node (lf 1368199) (lf 3227943) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 17046839422) (lf 101716705222821) (lf 101716705222821)) (lf 47834058006599) (lf 136905372803303)) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 1785956) (lf 12819243183) (lf 12819243183)) (lf 5436465223) (lf 1135039063399416012)) (node (node (lf 1270031589472165906) (lf 3457393) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 466985) (lf 12617996332616565440534) (lf 141303419314353)) (node (node (lf 270365) (lf 16643981317) (lf 270365) (lf 270365)) (lf 4228341791) (lf 140202699579599) (lf 141304291885296))) (node (node (node (lf 1286289) (lf 3309873) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 116559507521576) (lf 102816082665643) (lf 102816082665643)) (lf 1035945575865442438) (lf 13355938164705535475754)) (node (node (lf 83418980732527781374738436) (lf 3473751) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494582086001678942224) (lf 138553901154406) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14966972615) (lf 61030076833871)) (node (node (lf 2214830107) (lf 3506553) (lf 2214830107) (lf 2214830107)) (lf 34638710399027) (lf 136354006221012) (lf 25233924152)) (node (node (lf 15235080355) (lf 1105992) (lf 15235080355) (lf 15235080355)) (lf 4228358177) (lf 1859683) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3178773) (lf 548899) (lf 548899)) (node (lf 56628003266595) (lf 17046757502) (lf 56628003266595) (lf 56628003266595)) (lf 97322144410151951708749891) (lf 1603340847750594628)) (node (node (lf 1433745) (lf 3473729) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 129206509461699) (lf 1941613)) (node (node (lf 10671546515) (lf 3424613) (lf 10671546515) (lf 10671546515)) (lf 3825623061) (lf 5839151171) (lf 131407411994799)) (node (node (lf 1302559) (lf 1089543) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 68725718556701) (lf 141304224653501))) (node (node (node (lf 565253) (lf 3244315) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 1187940) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 131407277777095)) (node (node (lf 1450129) (lf 3408201) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 131955623329876) (lf 3288719403) (lf 3288719403)) (lf 14027432139) (lf 68726792429613)) (node (node (lf 119309428007063) (lf 3195245) (lf 119309428007063) (lf 119309428007063)) (lf 12819308695) (lf 121510330671253) (lf 1657386792662171728)) (node (node (lf 12819095707) (lf 14362001413) (lf 12819095707) (lf 12819095707)) (lf 8389107757) (lf 8523604055) (lf 141304358756543))) (node (node (node (lf 79790579942186610048679940) (lf 3424553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123428) (lf 116558433779736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687883331) (lf 136355549880550)) (node (node (lf 12013723795) (lf 3227987) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 16644784248) (lf 16040452267) (lf 16040452267)) (lf 6375989323) (lf 1135039063399170220)) (node (node (lf 102815008792731) (lf 3359091) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 122610110881991) (lf 9445818464107209818288)) (node (node (lf 2617548835) (lf 17046683653) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 1144036915530088606) (lf 3187075))) (node (node (node (lf 1417349) (lf 3473717) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 126455112319016) (lf 129205167038635) (lf 129205167038635)) (lf 1477224663142154308) (lf 13355938164155175485482)) (node (node (lf 117108525703317) (lf 3195229) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833321) (lf 138554169589866) (lf 132503030833321) (lf 132503030833321)) (lf 1712209) (lf 69826438291535)) (node (node (lf 4093911069) (lf 3375485) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 122610379350219) (lf 141303956185273)) (node (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (lf 4094107697) (lf 6778806307) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 11275477032) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 1603340847750348836)) (node (node (lf 1695879) (lf 3391811) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 819272) (lf 11879686315) (lf 11879686315)) (lf 1053955576194228418) (lf 62129722712109)) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094107685) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 6375612447) (lf 1089553) (lf 6375612447) (lf 6375612447)) (lf 499771) (lf 121510733455517) (lf 140754468700348))) (node (node (node (lf 1613957) (lf 3490077) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145828) (lf 15704662122) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 117111747289283) (lf 131407143526567)) (node (node (lf 1812111379) (lf 3539273) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 14631485526) (lf 3154468903) (lf 3154468903)) (lf 14027432133) (lf 110016824868412175078228012)) (node (node (lf 7969714099905612644488) (lf 3162479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12013854871) (lf 118761551593620) (lf 1657386792527724592)) (node (node (lf 14966841503) (lf 819205) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 69825364418639) (lf 140754602934462))) (node (node (node (lf 756683911430455428) (lf 3162411) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118009301034107016) (lf 126454038577176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217821735768159698950) (lf 1117024664621465768)) (node (node (lf 1677893651) (lf 3391829) (lf 1677893651) (lf 1677893651)) (node (lf 8781505959783715651750) (lf 15704342628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449862223) (lf 62129856929871)) (node (node (lf 120409073885339) (lf 3506547) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 122060287959238) (lf 811059)) (node (node (lf 3422871587) (lf 1187975) (lf 3422871587) (lf 3422871587)) (lf 12819325087) (lf 6376103969) (lf 3252619))) (node (node (node (lf 1679533) (lf 3391803) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 138549740404776) (lf 129205167022243) (lf 129205167022243)) (lf 1477224663142137864) (lf 130307900334283)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 1080961228892078224) (lf 139654083887216) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 5436448841) (lf 110621361574202983892762670)) (node (node (lf 6241624093) (lf 3473789) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 122060556427466) (lf 140754200363192)) (node (node (lf 3020234789) (lf 1106020) (lf 3020234789) (lf 3020234789)) (lf 1441185969646010400) (lf 7181459523) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3375385) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 1187912) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 1612349146651181094)) (node (node (lf 927837191354318982) (lf 3195205) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 16643981384) (lf 11879686309) (lf 11879686309)) (lf 7315497035) (lf 68726792478797)) (node (node (lf 10330428900450345598996) (lf 3506535) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1387141674337452052) (lf 1531274456545771588) (lf 9372026984762365821102)) (node (node (lf 4228112407) (lf 11274616837) (lf 4228112407) (lf 4228112407)) (lf 4094124077) (lf 139103053717661) (lf 69826438225983))) (node (node (node (lf 319495) (lf 3227941) (lf 319495) (lf 319495)) (node (lf 10920724719606218129416) (lf 16644186232) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 116561924366468) (lf 1071984270166999206)) (node (node (lf 3422740499) (lf 3293515) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 131955757547606) (lf 7449468967) (lf 7449468967)) (lf 15906480325) (lf 139104127639757)) (node (node (lf 7969822190145161560200) (lf 3342703) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167016493206) (lf 52232641470535) (lf 141303419363505)) (node (node (lf 2214846489) (lf 15704342533) (lf 2214846489) (lf 2214846489)) (lf 138551150198940) (lf 140202699612375) (lf 141304359002353))) (node (node (node (lf 368669) (lf 3309867) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 138548666662936) (lf 58827831861283) (lf 58827831861283)) (lf 127008023109831) (lf 59930565173291)) (node (node (lf 1946361877) (lf 3539285) (lf 1946361877) (lf 1946361877)) (node (lf 3288703017) (lf 17046683748) (lf 3288703017) (lf 3288703017)) (lf 16040730831) (lf 62129856897071)) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (lf 16711622809) (lf 136903762043093) (lf 1851570)) (node (node (lf 11476967587) (lf 11275395112) (lf 11476967587) (lf 11476967587)) (lf 17114325167) (lf 193520355475488) (lf 3350935))) (node (node (node (lf 647185) (lf 3162431) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 117660227125306) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1486230763086635074) (lf 131407411962027)) (node (node (lf 10256524826167014998022) (lf 3440993) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 417811) (lf 101553901283135817486237712) (lf 132507192090799)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (lf 103916399648923) (lf 122060489179290) (lf 68726792364093)) (node (node (lf 88255274378863047984037892) (lf 15704580202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 15504007363) (lf 3326221))))) (node (node (node (node (node (lf 548871) (lf 3293455) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 59930162520101)) (node (node (lf 647215) (lf 3375425) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 131953878499386) (lf 7315234859) (lf 7315234859)) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 10671562903) (lf 3309923) (lf 10671562903) (lf 10671562903)) (lf 1466515) (lf 5839167571) (lf 140203907735727)) (node (node (lf 14832345237) (lf 3539327) (lf 14832345237) (lf 14832345237)) (lf 102816351084699) (lf 8389369933) (lf 1711436585126035516))) (node (node (node (lf 73733) (lf 3522841) (lf 73733) (lf 73733)) (node (lf 15503581351) (lf 1785873) (lf 15503581351) (lf 15503581351)) (lf 46734412161093) (lf 131407277777123)) (node (node (lf 663569) (lf 3227975) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 14227898452) (lf 15906349229) (lf 15906349229)) (lf 7315497029) (lf 68727060930637)) (node (node (lf 119307280507029) (lf 3457387) (lf 119307280507029) (lf 119307280507029)) (lf 12416606375) (lf 121510599237829) (lf 62129856946225)) (node (node (lf 12819112095) (lf 1089608) (lf 12819112095) (lf 12819112095)) (lf 499757) (lf 1135028616360984732) (lf 1720444884026638398))) (node (node (node (lf 1630343) (lf 3309863) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 92369177608216) (lf 128105521160357) (lf 128105521160357)) (lf 56630151028807) (lf 132506789404841)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 15436824678) (lf 16040468655) (lf 16040468655)) (lf 6376005711) (lf 1135039063399415980)) (node (node (lf 1270046982769180699) (lf 3482023) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 466969) (lf 1540282755446358038) (lf 9445818464107210014928)) (node (node (lf 270361) (lf 16644087928) (lf 270361) (lf 270361)) (lf 8523341883) (lf 140202699579551) (lf 141304291852528))) (node (node (node (lf 1417361) (lf 3375413) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 117659019165736) (lf 129204361732267) (lf 129204361732267)) (lf 44535120453701) (lf 109411845445267746617638954)) (node (node (lf 86321931657363) (lf 3490135) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524526761) (lf 139653412798566) (lf 97318524526761) (lf 97318524526761)) (lf 16040714439) (lf 61030076833839)) (node (node (lf 1946378261) (lf 3539321) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 119311374647448) (lf 25233924152)) (node (node (lf 12013887651) (lf 14227767303) (lf 12013887651) (lf 12013887651)) (lf 4228325425) (lf 6913040483) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195157) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10846892702916925472774) (lf 10200743953) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 13356277955) (lf 1603340847750594596)) (node (node (lf 1695889) (lf 3506497) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 14227767368) (lf 4094009381) (lf 4094009381)) (lf 129207314800843) (lf 62129722712165)) (node (node (lf 118208171532435) (lf 3457381) (lf 118208171532435) (lf 118208171532435)) (lf 4094058533) (lf 5839151123) (lf 140203773485263)) (node (node (lf 2214846491) (lf 1106053) (lf 2214846491) (lf 2214846491)) (lf 846779546229620890) (lf 12839492372788570325020) (lf 141304224522429))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (node (lf 22542605918217) (lf 15435874321) (lf 22542605918217) (lf 22542605918217)) (lf 97926090784102505085681668) (lf 131407277777063)) (node (node (lf 1712273) (lf 3424585) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 13758980293) (lf 110016824881924623630630956)) (node (node (lf 119307280490633) (lf 3244397) (lf 119307280490633) (lf 119307280490633)) (lf 12416508055) (lf 120960776315076) (lf 1657386792662171696)) (node (node (lf 14966579355) (lf 14362386518) (lf 14966579355) (lf 14966579355)) (lf 8389107741) (lf 6376054815) (lf 140203773386943))) (node (node (node (lf 79791760533807327459983364) (lf 3457321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560081976655523119240) (lf 117657945423896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687948871) (lf 1117024664621465768)) (node (node (lf 12013756563) (lf 3277139) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 16913219708) (lf 12819226791) (lf 12819226791)) (lf 7449731147) (lf 1957999)) (node (node (lf 120407194837147) (lf 3391859) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 122610110881943) (lf 9445818464106941382832)) (node (node (lf 2885984291) (lf 17046741118) (lf 2885984291) (lf 2885984291)) (lf 69823216705567) (lf 1144036915530023070) (lf 3195139))) (node (node (node (lf 1679493) (lf 3506485) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 128654135607336) (lf 102816082649251) (lf 102816082649251)) (lf 12101424440460528091144) (lf 131407546245347)) (node (node (lf 702645114753925252) (lf 3277149) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 797232803100295312) (lf 139653681234026) (lf 797232803100295312) (lf 797232803100295312)) (lf 62127843434573) (lf 69826438291503)) (node (node (lf 6241394717) (lf 3391869) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 122610379350171) (lf 141303956054201)) (node (node (lf 2751766563) (lf 1785863) (lf 2751766563) (lf 2751766563)) (lf 4094042145) (lf 7181492323) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 12482723857) (lf 11342766243) (lf 11342766243)) (lf 15235342531) (lf 1892455)) (node (node (lf 1433759) (lf 3424579) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 15435874376) (lf 11611234469) (lf 11611234469)) (lf 1679437) (lf 68726792478821)) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (lf 3825508373) (lf 51132995624981) (lf 9372026984762366017742)) (node (node (lf 2080595991) (lf 1187973) (lf 2080595991) (lf 2080595991)) (lf 4094124077) (lf 139103053766861) (lf 139104060407996))) (node (node (node (lf 1105927) (lf 3359011) (lf 1105927) (lf 1105927)) (node (lf 10920688686960707141640) (lf 16107044881) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 112163408068740) (lf 127008828350631)) (node (node (lf 3422724115) (lf 3162443) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 14362116182) (lf 4228243499) (lf 4228243499)) (lf 14832771277) (lf 139104396091627)) (node (node (lf 7969822190145161576596) (lf 3211631) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819161239) (lf 120960574849172) (lf 132507192107241)) (node (node (lf 8191210140627843104918) (lf 1089636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 69825364418591) (lf 1153061708313116862))) (node (node (node (lf 237585) (lf 3195179) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 128653061865496) (lf 1400875) (lf 1400875)) (lf 118211393151171) (lf 136355549880488)) (node (node (lf 46730922074131) (lf 3424597) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 16107044964) (lf 1450033) (lf 1450033)) (lf 14027448523) (lf 62129856929839)) (node (node (lf 102815008776339) (lf 3539315) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 122060287959190) (lf 679987)) (node (node (lf 3422904355) (lf 10200743943) (lf 3422904355) (lf 3422904355)) (lf 17114325179) (lf 6376005665) (lf 3260675))) (node (node (node (lf 918828892453732484) (lf 3440955) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 139649252048936) (lf 837765199746654370) (lf 837765199746654370)) (lf 1663051) (lf 130307900334251)) (node (node (lf 47830433718291) (lf 3342687) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466419) (lf 138555109113976) (lf 1466419) (lf 1466419)) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 85837127663781805736280084) (lf 3506557) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559979) (lf 122060556427418) (lf 140754200232120)) (node (node (lf 55528357437477) (lf 15435874311) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969645944864) (lf 7181459491) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3408153) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 14227767313) (lf 15503532199) (lf 15503532199)) (lf 55530236715075) (lf 13208364209366475784230)) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 16912449608) (lf 12685025453) (lf 12685025453)) (lf 5436448837) (lf 68726792478765)) (node (node (lf 10330428896601853558792) (lf 3539303) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1387139474911428628) (lf 1531274456545771540) (lf 9372026984762097385646)) (node (node (lf 6375596055) (lf 11275378728) (lf 6375596055) (lf 6375596055)) (lf 4094124061) (lf 1135028616763703500) (lf 210015244632158))) (node (node (node (lf 581639) (lf 3309861) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 16912449553) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 5570224147) (lf 3342667) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 136353804124246) (lf 7449600047) (lf 7449600047)) (lf 15906611405) (lf 139104127639725)) (node (node (lf 1269787) (lf 3375473) (lf 1269787) (lf 1269787)) (lf 104465954029718) (lf 47834326425623) (lf 141303419347177)) (node (node (lf 270367) (lf 15704563818) (lf 270367) (lf 270367)) (lf 138551150084252) (lf 122610245099679) (lf 141304358969585))) (node (node (node (lf 630813) (lf 3178801) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 139648178307096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 963883583311200390) (lf 59930564976683)) (node (node (lf 46731190542357) (lf 3359063) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672361) (lf 128658296356966) (lf 62125695672361) (lf 62125695672361)) (lf 13893198023) (lf 69826572574799)) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 119311441764505) (lf 2039929)) (node (node (lf 12013838499) (lf 12482723847) (lf 12013838499) (lf 12013838499)) (lf 17114325151) (lf 1585318752055590944) (lf 3416479))) (node (node (node (lf 385031) (lf 3244351) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 14631256122) (lf 1417261) (lf 1417261)) (lf 1486246156383649867) (lf 131407411765419)) (node (node (lf 10256777031044749778950) (lf 3473761) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 3959840803) (lf 114912791199888) (lf 140203907735783)) (node (node (lf 14832345243) (lf 3408255) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 1810525) (lf 208915598770268)) (node (node (lf 95119098552483) (lf 16107044871) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 15504007331) (lf 3162383))))) (node (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 16912539772) (lf 56627600613411) (lf 56627600613411)) (lf 5570617411) (lf 55531981545509)) (node (node (lf 9961593105864873607174) (lf 3408193) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (lf 129207314784459) (lf 1062978719843958954)) (node (node (lf 118208171548823) (lf 3375461) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 5704933443) (lf 140203773485287)) (node (node (lf 14832607389) (lf 57349) (lf 14832607389) (lf 14832607389)) (lf 855787295844221098) (lf 8389369885) (lf 1711436585126035516))) (node (node (node (lf 172037) (lf 3162395) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 1786001) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530505183301) (lf 128108608643271)) (node (node (lf 1187977) (lf 3342663) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315628109) (lf 68727060930605)) (node (node (lf 119307817394327) (lf 3539307) (lf 119307817394327) (lf 119307817394327)) (lf 12416606359) (lf 121510599237781) (lf 62129856716849)) (node (node (lf 14966595743) (lf 14227767301) (lf 14966595743) (lf 14966595743)) (lf 499741) (lf 1826911) (lf 141304358887647))) (node (node (node (lf 1122313) (lf 3375401) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 102264782405656) (lf 128105521225897) (lf 128105521225897)) (lf 56630687899719) (lf 136904835915945)) (node (node (lf 12013707411) (lf 3162451) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 15705260138) (lf 11745452199) (lf 11745452199)) (lf 7449747535) (lf 1080994218401956012)) (node (node (lf 1270046982769172498) (lf 3506545) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 991289) (lf 1540278906820018198) (lf 9445818464107210014896)) (node (node (lf 88521290514576) (lf 16912449541) (lf 88521290514576) (lf 88521290514576)) (lf 8523341871) (lf 1144036915530088654) (lf 141304157634800))) (node (node (node (lf 1679505) (lf 3391797) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 14631108648) (lf 102815948431523) (lf 102815948431523)) (lf 40136939708425) (lf 13355938164705535279146)) (node (node (lf 117108257235091) (lf 3539287) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 131957099724906) (lf 132503030849709) (lf 132503030849709)) (lf 16040845519) (lf 69826438324303)) (node (node (lf 6241361947) (lf 3187075) (lf 6241361947) (lf 6241361947)) (lf 34638576115755) (lf 136354006220952) (lf 25233924152)) (node (node (lf 15235113123) (lf 14228185172) (lf 15235113123) (lf 15235113123)) (lf 4228325409) (lf 7181475939) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253702) (lf 10201735192) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 13624713411) (lf 1603336999258325028)) (node (node (lf 1302663) (lf 3522881) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 14362001480) (lf 7315234853) (lf 7315234853)) (lf 129207314768067) (lf 68727060930667)) (node (node (lf 14429642899) (lf 3506533) (lf 14429642899) (lf 14429642899)) (lf 4094058517) (lf 12470386349580669698066) (lf 140203773485231)) (node (node (lf 2214846487) (lf 139269) (lf 2214846487) (lf 2214846487)) (lf 855786745484361882) (lf 121510733455565) (lf 140754468831452))) (node (node (node (lf 1220741) (lf 3391773) (lf 1220741) (lf 1220741)) (node (lf 26940786647049) (lf 15436226662) (lf 26940786647049) (lf 26940786647049)) (lf 97926681079912863791333380) (lf 128108608413863)) (node (node (lf 1204243) (lf 3457353) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 14832738507) (lf 110016382146554406048989228)) (node (node (lf 119309428007061) (lf 3309933) (lf 119309428007061) (lf 119309428007061)) (lf 12819259559) (lf 990910679573102740) (lf 13577312605488510795824)) (node (node (lf 12819095703) (lf 1785861) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 8523604047) (lf 140754603065566))) (node (node (node (lf 79791760605864921497911300) (lf 3506473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 14630977560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98530627489893313900199942) (lf 131957033582760)) (node (node (lf 801725406134829203) (lf 3342675) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16040452263) (lf 17047437438) (lf 16040452263) (lf 16040452263)) (lf 6375989319) (lf 62129856929895)) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 119311441649815) (lf 9445818463007429755056)) (node (node (lf 6644080675) (lf 1187847) (lf 6644080675) (lf 6644080675)) (lf 11732696719070832476190) (lf 1144036915261587614) (lf 3219847))) (node (node (node (lf 1417373) (lf 3522869) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 131952670539816) (lf 129204361715875) (lf 129204361715875)) (lf 1477220814650114056) (lf 131407546245323)) (node (node (lf 954848892909928580) (lf 3342685) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1080961229026328720) (lf 136355548954736) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5436465225) (lf 110620845065368920025317422)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 121510733373595) (lf 136904835801273)) (node (node (lf 55528088969251) (lf 1785991) (lf 55528088969251) (lf 55528088969251)) (lf 3825606689) (lf 6913024067) (lf 3326217)))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 12483436602) (lf 127004935774371) (lf 127004935774371)) (lf 15235375299) (lf 61029808136231)) (node (node (lf 1695903) (lf 3490115) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 15704342600) (lf 12684992683) (lf 12684992683)) (lf 5167996997) (lf 59930565189709)) (node (node (lf 13745439023113) (lf 3424615) (lf 13745439023113) (lf 13745439023113)) (lf 4093943829) (lf 46734814781461) (lf 9372026984762366017710)) (node (node (lf 4228112411) (lf 10200743941) (lf 4228112411) (lf 4228112411)) (lf 4094124061) (lf 139103053766813) (lf 1153060608667254972))) (node (node (node (lf 73735) (lf 3522851) (lf 73735) (lf 73735)) (node (lf 10920724715757726105608) (lf 16107315312) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 116561454579844) (lf 131407143297191)) (node (node (lf 5570207763) (lf 3195211) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 126458199326806) (lf 7449468971) (lf 7449468971)) (lf 15906513101) (lf 132507057873101)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954128038) (lf 990910679573102740) (lf 141303419363561)) (node (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (lf 103916332482716) (lf 12913288357382309134366) (lf 140203706269886))) (node (node (node (lf 368657) (lf 3244331) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 131951596797976) (lf 58827831877675) (lf 58827831877675)) (lf 127007486173379) (lf 1925227)) (node (node (lf 46731190509587) (lf 3473749) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719401) (lf 16643981412) (lf 3288719401) (lf 3288719401)) (lf 14027448519) (lf 69826572574823)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (lf 12416524441) (lf 118761685827734) (lf 203416228479026)) (node (node (lf 6644129827) (lf 10201653272) (lf 6644129827) (lf 6644129827)) (lf 140200551866543) (lf 6241787937) (lf 3293443))) (node (node (node (lf 253969) (lf 3473723) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 12482838586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 43435877294147) (lf 130307900137643)) (node (node (lf 47830836387863) (lf 3375457) (lf 47830836387863) (lf 47830836387863)) (node (lf 483379) (lf 139654620758136) (lf 483379) (lf 483379)) (lf 7583965261) (lf 140203907735787)) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 999920078253801626) (lf 136904768684216)) (node (node (lf 6778331173) (lf 15436144742) (lf 6778331173) (lf 6778331173)) (lf 1441185969377509408) (lf 106993846205060452603936802) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3424537) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 14228267092) (lf 11745419427) (lf 11745419427)) (lf 46734412128323) (lf 1612345298024710182)) (node (node (lf 139273) (lf 3342661) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 17046683720) (lf 15906250925) (lf 15906250925)) (lf 6241787981) (lf 68727060930661)) (node (node (lf 10330428900450345598984) (lf 3359083) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1387141673934684180) (lf 1531270608053633044) (lf 9372022478413690945710)) (node (node (lf 6375858207) (lf 12482723845) (lf 6375858207) (lf 6375858207)) (lf 8389107771) (lf 995415378645057692) (lf 210015244632126))) (node (node (node (lf 1122439) (lf 3162407) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 16912621692) (lf 128105521160359) (lf 128105521160359)) (lf 47833655337027) (lf 1071984270166769830)) (node (node (lf 5570256915) (lf 3391821) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 138552827412566) (lf 11879702699) (lf 11879702699)) (lf 8707854109071898132676) (lf 139104396091597)) (node (node (lf 32437673631771) (lf 3408241) (lf 32437673631771) (lf 32437673631771)) (lf 104465551376534) (lf 52232641372183) (lf 141303419347121)) (node (node (lf 2214830105) (lf 16107044869) (lf 2214830105) (lf 2214830105)) (lf 1564735) (lf 140202699612367) (lf 141304224751857))) (node (node (node (lf 630829) (lf 3211569) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 102265856147496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1035941177349128326) (lf 61030076801067)) (node (node (lf 5704458261) (lf 3408215) (lf 5704458261) (lf 5704458261)) (node (lf 7583703085) (lf 131956831289446) (lf 7583703085) (lf 7583703085)) (lf 14966972619) (lf 69826572574767)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858360472) (lf 136903762043033) (lf 3080313)) (node (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (lf 1144019321196232862) (lf 193520355377184) (lf 3449251))) (node (node (node (lf 647175) (lf 3277119) (lf 647175) (lf 647175)) (node (lf 3288703019) (lf 12483067962) (lf 3288703019) (lf 3288703019)) (lf 120410416455883) (lf 129207851638955)) (node (node (lf 10256777031044682629126) (lf 3490145) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3959840787) (lf 1080978823360118928) (lf 132507192058063)) (node (node (lf 10805813397) (lf 3441023) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 6241820749) (lf 208915598770236)) (node (node (lf 92370051022980) (lf 16107233392) (lf 92370051022980) (lf 92370051022980)) (lf 5033730115) (lf 15772442819) (lf 3211535))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32ec6244bbf8052009c18e8bbb05ea267c5df8338999f00a401389c70f860ea465d8bdf064133360148027191d332e118835b132d33262d58c71198f2eb42a04cc592be2382661c97b11b9330627c88d518ba17625a5c561134e308c5a58c70997f0b8411d4cbd973e241a65dc643195d32ce32389b3136e321436b890d0f3e1f844c042318462270c1a98cb2997318444d9487f900624dc43f4cb78bda32d62238618996708c44e18027004a1d8c4b187e31046328a627c4c5189d201e015802718311f6e04387db100d08c61a2823099630e7c1b64ca189f2177a645cc930f3922c6489897b115108c60798ca101ee08c40e2802b004e0094090881d0fba234c6328cb10722271c3c9857d0a46322c4d3453f80560094423884f0fce1f8c4bc88b10f4214fc2374cb187523192118c1c50461263e3ac868284630094013812110421f84426881f0fbe23ec40d87e712f200a463283a90726271c4cf87bf0f720c044df89cb0b561e842ef879d077e0f1c1f084f10dae0ce44c78230995f26dc64289b299430d146504cad86821dd262fcc5f0a4532ae469896f11f12f96015802517c932864d58ca10ab6269c0158029004e00940e28121103a1f74654c86711a60c74653c7550a3d32962eb8472994303cc4d58027004a32843f08821194707140904ca18aae10f40158025115e11bc4d14c9f881a117a64ec6350eb5326e1d483f29933268c27c8472992f056c1c748518fca214264ac6eb0f39212e4af884a99272f544834c91859a0f7a647c321191b320c3c04c8b8b2226ba644cbf31739321e2d787a2990b00ac0148bc898871afc6214c83960a21a262dc58118b6308a640cb0511a931fe36b8c7d8bca186263dc44718f3179430f4c779846269a63ac5e50dae186a639c21d0c752d8e1808b6298e316ac3d04c6f8b8631b638887ae98d7176c634c79d18cf2f5447b4c658052009c01281210642318e626881c97ff1ec45ff87b298c30b3404d4c5f91aa178462ec7df11f5316e46c87810fc625d25a5cb4b12f13166321877098af10f430c4c55989a221a629c8230fc6258c3b14c518b5e177c627c4c70f3931364b7886698972ef43ce4c4989f226fa623c8ab188b25bc4844c438d8201d2620c963187f24044114c3d973e23da311c6e10c4530ee3ef895c904f259c4134c3992ba257c4444c378fbe25743b04c358f42134c3cf4c338afa0e443c9482992d220a2618c69f173530be614886497af1d8c5eb87a0985b1504268879c98571b743ce4c298fce309e4bc87a084630d64118899a984b0c0419c4c238056009c610c5050a3d307e3f0884c983b16e460dc48d0af530662c08522982f169c3ce4c158dfa1ec2609c95b182325bc4b64c0f8ab61dda606c55b0ee9302e455847298131f7448a4c078b4e15525dacbb5046d30162de855898071e844e54c01891e15ea437c7e510dd2ffe2e2870501352ff63f389790f3d2fee3ee8bf992b61d8a5fbc76512b625bc433831c97eb1f8c46c4bf38a3e2fc6486894511ad2fbe18e8bed91b22fae480886c97d322ac5f3c96f11a52f9627c86d708e61e7c5ea88a897c70c745f0c60f17bf2d644354bdd8dae2f6e3b38bd98f3e2f5e4ac8bd592f625e25e9c61917a32e7c4ac4bcf92ba257c4a04bcd8b7615625e5c4450c312f262f2860e977b2ef44bc4bc7860a0c0c010498f931e00044c38087042220045e2c95710852f0e1b588718fce21c25e0c23b176b2ed44264bbf932226241e983d101352ef63f389590ec92eee17b8bb98052009c18e4baf810e2ebc3ff4bb78fc622c25dac7e112c21d9a5d9c7cb104e050a5d8c44d0a82134c30c4baf8f9e20a40a14bad91c2257c4bf48a592ae22925d5c44708dd2ea62268540974f1bf43a64ba58eca2d965b28866974720b442cc93710b12e8617b839f06312e7e4bd8912973b10a43074b9b8bca18325bbc4af16ed2e662ad8554972f0ffc24b847b085e2e5645a896711312e162728b8497271c4c272809a972309cc3444b8f8bce1a343314b8d8dea1a225c5c5e70d2a19825c4c5e70d2a2c3c3308b8792d6247e4bd891e970b0b4404d4b838f7a1eba5c0c5fd00412dfe2f3866a96fb12c414c807496f70f543db4b7984da0e3a5bbc4b10f1d2dd61bd857496e7098c1c54b7187b20f5c04d4b6f8a3610f420d841896db17f43ad4b6b8e062da63dd87ae96cf24245b2c96f12b524664a2891896172c2c0064b6387aa0e225b0c3d90b8a1eda5afc3790eb52d761c481b30ae92d6e0ad857496b31f844864b578a8a14745aacb4b11b92d4e25e868096a317e43ad4b4f8f9a00325a6c51b16971f9c4684b2f801a07e45974b498b2a01d25a3c3b5162d2d16183830900412d0e3418689054a12c403a4b418ffe2cfe03087cf0fe52cf6367861a96771f2c06c8b398f92003259bc5ff091e1a1a59ac5ff0c020082599c0e116630034597c0610f922cb64b387f096571ee43d74b1d963a1ff2594c301070d2c9e3dc87b0964b1504591c8dd16431f9c58fc9590ebd2c764b388c09637244c30c4b1987aa0e1a58bc6bd0d7601d258ac48d162716fc2b94afd8eb22bf2588c69f161f0ea43bf4b0d89121062585c0870f9a25a43ff4b098ffe021a583c77d160b1f7c4b84b03929625ec4ac4b018822103c3404aff8212155a57ec21d0c792bee0ae800f00e9) (ReplayFast.packedGroup 6 0x2ac05386451a9b08741264ba7815a02ac03380650dfa2e9c6a5c6c90e9134b6146828707f1210e51985e7108628dc34686cf1a59351e3d7878f1a8b16442e44d2d921207ac3058d4514761d7c4ac895d0fce1f7c48989410c361cb40e582871a59351650d8429143e156c5118b1b888e13e4395893d12f62c6a696c22911a6219c4e789910156029c04e875f12b225743f387df1226250430d86190e561cb410283fd093a119412483411a5a1f3c3e687f311360034030842d05f6035c284831b02e61472696c2ad139e2104106484392da07ac51985e71a5a351c3b68a3b0ebe25643f3891312f207c46a28a430dc208a44e7809d0c36186450d84450f3a1e7c15c819f0fa7021c40087d3108608326a4c66b0cc6126c23d4d4792da179c05580a70492094c102876914761d7c4ac87e71226186c3708a431a8b1eec51f8d378d2a2c3a696c61503d628cc2f380ad0156029c046808b1a6e1a2c34a874b0e9e28fc366871f0c9228ec3c78d2d0492081469e4d438a0a288a6a0cd41143d34b651d85e706821d944ac87e7122618646968d418b22289a69fc2f505ee285c1ea833f0a9a1eca69cc0db063534b650d8447144610f46968559025615a2610c0df184134de48481eb1466179c3058d3714760d1c69c4d3d8c362c8659089129a7707142ef4d399466179c0f58a1b0852287c69b8a3b0eca258c3f1882312ba1f7c47d888912b21f9c489841d1a721b343708a431a76187c2238a230aba283c3d883bf07aa285c0e2839307e534ee3708a430dca1b340e5822910e6219c4e78991041a1ec442083bf07aa1f3c50b87cd05ee0e4c1b6800d01660c6a69cc619087a111c23284671446157450781c50bbe047c2d380f30ab134de05580a70c9234d61ac82529a670d1c698c2f707260c625d3c0ad01561eec5d34d2f8d1a345a696c447144634ae2dd8a269a531fc40304d2786821d92692c1f71739348e68b8a1a9a23169c6884d2187520d1c68fcd070f013476583895c9a37141468cc0df0a39345e214860a9a2b10a4671860a9a270d343b14d118ae6289a687cbf30c152ce63e58b389a1b111c2a04d099a12258a685c74f146d34265fa851c9a0f30dc4b84d0587521e02681c0df063534062148cff8c162c1c4854cfd8efa33ee66e896c99f310a43058cf797e2146a67ac0870dde2014479893899e72f7c30648b592ce22d21ddc40f095a10e21dcc3bb00de0ee2678c7930f22166c6214cef843a0942676c701044218ea5ddc45b177533ae25c843899d30104022855913d5339e0328067015a1b243a74cb98692300e024812097832b042ad8ab0977f15ec2b985590192165c0ae4b498b2e2d225d5c55d0aad21365d5899b07c621341a8802b0052009c3b1895b0fba219c4848321063a0e441d48753138e1e443458cb897572f04118899706ae0f8c4d18bbf135603cc01480270ec62eac4ad89b70fba0874433833b05ea0c725dfc3e3068e08c44cb8c030aba269c5df83e2980703cc2ab843d07c6300c4d14ce5868e1d8a671cb670ebd21361f183471099338610a833a99bf147c4698cdd8fba336e4ad875e99b31e8466bc97f195330ec3af4c038056009460148af928a22ba5eccbd90ebd2eae5fd8baa980711bc5fdc8af0fc225843af4bc1868e0f8a426c3e3109a269c5dfcbfb19512eee37f8638909b21341f180f30052009c5df89ab0ec625644ad87e70fba25e4433831d17760bd44cf8339077e0f5463889ca977f0f8c118899701e615742ab855509c62e940798bbe909b0f8c11889970052009c1ab899b180626ac3b18bc112b626fc3ee886706420ea44e387bb139616ac4264c038462265c079855d0aaa169c426c3e301e600a401380250ec225644ad89610fce1f743f0897910ce213418e8bbb046e0bd44cf8205067e0efc1ea8c0299ab10342964cd393761a544d94bab805600945d54c9d993a1562656c2b107ed31de3b18c2318932f9c4ad4bc1805200941708bc096970d6c3ba43e393860f8c5a58231132e31dc6248cac999b187c659c2050675312601580250ac2157c4d389a3135631246114c7786821dca5a5c3e313862d2c1a1899b0c8e19244d989b7134626fc642890912161f743ef893f12e22c444e387b913961b5c27c873107ca32ca62dcccf0ef92d2e1a08231132e33344d587770ac231dc4d389a311a61f7447c8c5b138e1efc3dc89bf139613e45a585ab07ce177a62dc3a918b5333e5ea896a999b08c44cb8ccb8abe1dda29fccbd0c3d0f8e4e183e30462265c29f89ab06b600ac01287730eea31dc4d18c4991a6235c3ee87e111562434624847298ef158463b4c998dee2e0a29fc231132e157c665877487c7270c64c8231132e00a4013853f0ac2269c4d18c231952333446c87dd138e1f8c47c87bf0f7221b44df89cb064213e45a585ab07c6177a29fcccb0052009c3bb8ccf0f7e1ee44df89cb0a7e0bd4180831d133e21941e28cd18fce25e4638453f81e600a4012833906760efc1028cb31336268c29f8236999f00a401389c7199e0ea43de8321137e21a43ef8971162226ca64cc9c30462265c07989ab0abe332c66889a7193233344e34c9999a2269c65487dd115600ac01287bf193226fa654c02b0052009c6544ccd875216046664cd1805600945cc8557087a138c4d1846f11561f744338bbe9893)) (q (ReplayFast.packedGroup 6 0x173c3dc85a49beb37d43ba47e38fc623646c94dfd83ee0c826fdc04903ee32fa6fcc1f7179137de17082389beb288c2d3857d143e37c46f9c35b141d37c606f8d9311a61f7447c8d27838a176a5abc0f3143e288c28285a70afa02a40538b57147615146f888dd01a2037c3f38a0f12b2349a5abca1f0afa169c0798a230a0a37cc50780df16ad37ce05480a700c62654080835b01de04ea693cd27027537c62828b569bdf330c4ac4ded8726285a6f5c1e503ce1d6a6f4c4170921379e05680ab0dee1ad43a54de59466179c6b387e11b7a183448387e71226322405680ab0f7a2e9c3a68a2f0d9a378e30c8dd7888e286a6e6c0df141d36f63468d0b146d357e170872c9913290c51987e11ace179c05680ab0b56322451b8d0b0c1a241c3f389791a8e1d343668d8c9a8f02b4055806700ca1efc3ce86c90d9a1d223f0cd671466179c3f08a430b56322451b8dd71436183465e8dbc9a8315f43c747e1943628cc2f38d671a8228fc34a860d121a1f8446b8d47143e141421485810a35351e3b48a330bce359c51f86950c1a241c3f3891312161f7c4b889090fba24fc47c8561141e357c6b1877d0b0a3732673cce7143535066b38a330bce3504306868d146e286c5ce8d469a83241c3f38d410c86286c5178dd50a0a351e50f8d47144d3786282851a9a831da403280670d8e1e3c6a0857d121a1f8446b85051bbf146c6eec4291435376e36686189bb302ac053835919dd3696368879c9b3b1b343ce43eb943628cc6b385e7015a02ac033806507d6290c2d58c89146e375c30689070fce244c4bc8dbd0f3a1b343a4874d0f7e1b22645c5910ae532262f3868d0da2322c30643eb9436289c5198d671912287c2f38d47146e1a346d283ea9a8f15845078a1b1ae2359c519808900ce019403189950f7a351c36485910a6a1e4c21a840f082200742bc875b06f605726a3c5e7015a02ac3a7874b0c92190c3668a13145e0124223861912261f9c454890708de183420d86950a6a164451f43eb9466359c6448a1f0bce019c03287210d1a13e4363860d12121f7449f8a330d1a15845078539011a02241f5872b1b3a1b346a34dd7946602b4055808d01161a2c68587690c861c7c3a54dd5888e1ef451985e711ba244c2a086191ba7169c36687ae9b4f0d6419d4d0b8d2a342c3df8a3e9913179c6444d719ace28cc2f380d11b4e283c6b88a1f1ba6157c5118a1b191314142148c889ba728ec5198d671b4e283c6b88a1f0bce286c6e8cce3173935c60688d71147e179c05680ab0ac215742938a3b14461d7c4ac895b0fce1f744bc886712121834345868d146e36b452185ab0f3a1b343708749145e191450983510642373e1c887949ae3179c34a8d71143e15846e18a3a9ae316043be89710fbe23544858d931ae2288a6c9c5050a390fae51985e71ace28fc03380650d9202b4055860d120e242448587e70fba1f7c4898979103a23e449f89711ac61df40b985810b0a287c2ad8a1b144637343b483eb146e1d243de8d9287d7273c4c8809d09f2362439582b105121b4c03087f10f961ff40e283eb010e046c0ce85de9b9b28cc4e78991013a339c51b84f91b121cac15882890d9a1b4c368806114861fc43e587af0ffa169c0438dcb8376177a673c06700ca1b2451985e7015a02ac673874b0c861b346e4ccb5145d371e05580a7068233ba6e2c5e71b87338c3064dc18ece2d9c3064dbf8a0a2c0e3ab8b030ec936f63218da1145d36ee11186409b73088c31e4db797e2148a6dac1c5194136ce2f3860c9b63124c2bd4daf8f761e426d6c7bb0f1d36ae5d283209b53006c00e86030eb5369e08a8da6911f26141f987e58fca223a6d3c08d00ce018c4ca8a2701e203b4293801d018a124c2bc4da592f21f9c483860c9b471c7c3a64da1888e367e37086189b3b1efc3dc8a371486366e3688d8c9b3325c43ef890b0c19364e3668a431b1b16ac3ce47858a0a16043c2851c9acf28cc2f381eb10861f7448a8cdd1476364c6c68d668f0b32043c24d97838a32e26cac34f0241364e66e8a3b03ee36461ac8a129b1f13e450d4d8d8156029c1248253040a19243238a37167a28ba582cb051215362e27c872a9b1313e43994d358156029c69a4cdd99ba210a6c3c4470c3d3616370861a9b07109c3054d81883a10fc2374d7f8a162ce26bec5810ef935ee3458d798afa1e526bbc57d1aeb106c29a4d738d161e526b8c55d1436345c50f4d6f8a3e35b62c18d6b8a0e14245984d698bce1a5c215860a845f08bc09048439086359e0fb8a129acb25ec40d4d0b815a02ac345868d1a15358e34a877e9ac3273c4c8809d01aa03745984d5f8b0e1df26aec7bf0f1d353e3dc878e908707ac05580a7108628bc6a78a3b0c8e35326aac55b143610a450f4d4f908628bc48481eb146602ac0538d4f1aaa35326adc5e71ab31a343054d558bce1914305868d146d353e4218a2f121207ac51985e70156029c20d86091a9e28dc10e824906820d5c50d87671a2e10744ae896303e2287c3ef87e311f625044118d549aaf06fc06d811a9aab283c4e78991013a018c4ca84f9038a1ccc39585e10bbe0b64369857d0a6a0344076811b015e06745854d53801a21043e6c9690f992d3e0e283f88f9f1f3c2118b4e9aa3070c5a0cb41010d2cb60308b2d107d353e0f58843145e) (ReplayFast.packedGroup 6 0x2f1c64e875b0af617e42494bc7932a274c5e34c9d82123ad43ad8c9d0bc62e0419d815b14560d041ab8a1714260bdc1c98e109d6b022403183011d670c140ae4eb19d3e1d742b44eaf8eb63ab62ac810f06020c0c5df848f00413aae045808d0eb60ccc19886410f661c6a754c7070f5d3a9e2f2869f1a2d3a7e2be8e9f147e2dbc46e4ea58d9a1a0a751c6cd0e553a8621485229d0f25bc7434e9f86fe289c2c88a1f0ebe258c48088230aaa042450780f3038a0d4c74ec0df02353a6e27c8e99838a178274bc1f706393a563dd86fd0f5d3a4e2a086191d2324644714e8f815a02ac36686e10e961ad45194e8d92161c7a745c0ad01561b343a58d0b0d6a28bc3708a329d130d041f983f1038a0b84507835d14253a1e4b6877c9d0b0cc43ad4e838da2396c6d24943928a250a740c41b143639fe2238c4989f211aa5a2cb4504e92fae3af8c490a35236646c8beb063539f61e2879e9cf7111c63e4e798dfa1c1c51b8a331ace39de3468db29cbf1b5c2238cc70f393376519868d19ba36ca400c801010d372636686fd1cbe372273acbd30ebd39ce63385da9b8f0d546e38a1291ff240447f415f87aa057a738c68f0ef939a600e815b1b6137ae180875a82bf39a41bf815f1bd639be37b87b69bd737ac59447df8fbe0344434831a9bd7022c0328deb04ed39b60f2875a9a8b1a3430647dd970e198a0afce6906fe022c044806500c61edc1808387071235140af801b0fba1d6a6a2c15b1a8a1d6a735c48f166e0e142bd4e698f1a019403183bc9ccf1a7c3054d45811a022c4e9899517022cd438c47dd8cf609da1bfcd45147e0dfc51b85a70afa34144b687dd11f2363e6c785d89cc710f407985489c7f28fc719c57d1a09339e1d4878686ff3514719837f0f7a28ec3f3c57d1a4228fa1bfcd45147e38cc71f8a2306fe169c2be80ad0156398c51d8e670c8619245178a2b142639a43c0896b12e21f9c3ef89131216339c37b874b0d161c7a734cd45075228fa733c0ad01561dc43a685610d9a1bf472f8a0f143628bc0e284470bb630f430c4e63947e399c36686fd1cbe398c5174e678ebe256c3ee896d0f020e6450b8e6587aa1ec2731c75f12b21f9c4898de29cc328cc37b874a9cbf1bf437b8a2f0bda28ca6a2ce3f06fe02340448d449ca302b40558e509cbb2e7c4b54e5b8e5639664bc8e5792f624f272ac71d0d01394e66787809ca31d3c3a6868b1c9f1b343be8e4d999e1e72725cd1d0ec1392636b87ca9c8f283c722c1c51c87176c720c3eb11f138fe6958e33948638cc51f85a70afa0234044806500c60ef41d4878112d61f9c4bc87a1077e0f1450b83010b9a15b41c44e3d8bb61e0471dcc1111f138e63e187709c6f02a405381091c6b0d6c09c4e3386fe023404485910b9938c6181875a9c5f1b3c2f686189c5b0efc3d84ddb887a376a3f8c0d10fe138ae1df872d1c431b343d84c2782122eaa3f8c41b0a651c7e0fb8b9a86ff019c031837f0e3e16ec2cf471f96ae0dfc50f85a700ce018c521859f0ad615b47108a370e3e309c05580ad0d6a1d2c37a8a2f0d9a1fc471587e712f21e8c1df83c5142e0c043ad867b071d38ae48389590ebe28ec3248a1b142628ac2148df89c5307dc3074c278fe21ad404580650f1a1cdc3df86850d0228ec0f387590ebe09d44ac83890fce0efc61347f18d6a02b40558e270d9a1d3c3df8a3b0f97335c3ce471f9466290c2be89cf1322027438f879d0f421b3415e86e70dc228bc6858a3b0ebe256c4ae87dd0fbe234c48488fb0bb6064404387fd0f961fc45158a1b0bce35a42148b9d1a2e148c147816900c1389e05680ab0e9a1e243a44d0b815a02ac3df88438c861d3238fc97912fa1f9c3ee890712b21d7c51d87bf1456195c05680ab011a022c2f388430c86286c38f84291c3e1d2a421c5e70cae342c3b888431aaa1842710ca4300ce018c2cf856b0afa169c50f8e211435389648b8e238fbe25fc3ce4e219c2e23dc47c87e70fba25e446989091c4236945194e21945610a428d87510f3a182c36686d70d161a042fc8a2e9c3f1a2c3054e1d9c2e386e62e875e9c33037c18e4e1789f21762604cc09129938564bf8e1392be245a708c1f706322f7c5ce4cf7885233dc3094e0f81be3426684876496df02a40538341069a2dba706c5f90d012dbe507810902712d5e03380630b490dfe046808906fe173a46ec76312b60fae3ee896d1a090dfe03380630b4a022404685c90ad6287c5118b570b4e0fac1bf830314761d642d3857d13a62654182802119ca14144ac895b0fce1f7446e88d316de15021bfca1f1c0e0c0c3dc8773144615f451587e106fe1c1c7028a2e86ff1d6404580650f621a241bf82749c17111c27c854111ba1f9c47b85d89c0f0d6c2b24ded86360c046f643eb811202342e4856d16ae169c2be83ea9c07006c00e86029b9b237c4b7894c87d71d6c5118a1f1c0628ec3dc8e0716a22e045158d7107d6033c3f0877302563732704c8d30fba23e42ed4e07945e287c5118a2b1c0b286c5aac505088e10a42a08b550a35380e3ae85629703274c4ca85fb1701380606881331b9937d605480a706820d4c09c8a0e96af287c5118df514762d5c2d3857d0152029c6ff8a0f027204cc1a080d10ec631246c94dff86a607143b185db18bb31744ae4df5811a022403380631bea))) (q (q (ReplayFast.packedGroup 6 0x2d5c3f087e706fe15f443349798f7a1dc2433ca3f145628bc2f28a1b088e219c30c8915122e25bc4af896d12fe36345218b830dee243651988e18d2a1df2456c0ad01561d2c345877c90cf1b345c18a430b5628ac51785e5015a02ac433874914361a2c223877d12e225ac4b6895f12f625bc470891712f223e42a4861f18e2176c0798205077e07146f9833c90cf1b345c18a430dc228cc2d58a2b011601944ca89d30c92284c45688670d161df44b8895f1d1922b64ca89d300ce2cd42ff84350a66039c723415f944e2d5c51f87e70fc228bc1bf808b00ca26544e980670e42243475786cd0d9e1b5c75e8a331486057c3db8a17077e0e6471f897112da257c4b788ad122e221c7448a2b0d9617944338e810eb22cd429980c30676375c766c2050c3d3b2e17087329d5f1f9c3f08a2f1436111c7578a2a921324244b7893f1abd3abe51f869f0fc228bc2f2857d1d5e1862764c5e51ccd243651f8b570fce1f84517837f0afa15845078a1b09f2111c7648751121a3af430c891312f623dc74c490d8156029c3b687691d9625c44af88ad122e11c430f8049040a2432765c77d0d3e28aa764c7e1145e2d5c50d87e7088e13e42b08a0f147e15f41f588ab11be23e42388547023217823f1cd0501be1f8c4ba4ec5877e0cf275ec6cd0dae1ebc521490b92be106c485860a969f0c0419f47e1944e3af42c88b4f0fc217e43f3853906fe1d6c5e3848f0af6327473587890ee2381c3b94ebd8fc217e4513837f0eb62f1c2fc806500ce123c2bd8c9d070a39ac5c686ca91ab23544af8eb792e23412743c69f1d0d3ac6640851a9d5b257c46a4eab870a1d6a743c4291cf3146c58388d4969f28ac3218a37169e28fc34f806500ce1b2c50d87e10bf2289c045899513a615f427c88670d9a35963958d479d0e24fa5a7ca1b1456190c3f087e7144e0dfc2be8591143e1414214851b11a625bc47c8b4f0f723aa25a7ca37148616ac70b47e18fce289c2be8a330fc2191c3218a2b142628dc50d85e70d1a2d3c2c88a1f0a0a33e25a7c68d0bce28fc2be877d12e2257c48581f70c191f863f08a330fce15f46b28a3f0ee22d3c6a38db787d625f26a3c7bd148616ac6a34d8f9bd6285a5a7ca330fc2359451f8a370d1e1f9c2be87770682363c0af8a1707321e0c4b6896f110e37641ad8a13141e0b845a74d8f947e28dc3478a430b56316c6d24d658fce15f43b887b90f7e290c51b86d10b561e744bc897b11ee363a486c25114251f863f387e1121a28fc3f3806300ce15f46b285a50ac2283c6db87bd1ca3290c2d58e449b6f243451f8a330afa28dc3478a2b1ace179c6cccd991a0935964868a3306fe36dc51b8d650f5e28fc2be8a2b1ce22c1473c4e2792be242a6b2cd650fcd36de05680ab0e9a1bf452187e7147e15f42d58e50921b1f9c3f0890d174e35966448a2a921b15f43f38a270b22287c4868a2a99ef0bd43ad490d946e14145198d670d1a33dc50d47e18fc228aa3f3ca2706fe02244ca89d314461f9c51d8ec51aca389c2ac890d0eb60ccc7568db7145e18f43b486431d5536de5138ec50b22287c51187e7147635942af8a0f121a1d6c4e9837f1c4e022406f89951d5a28cc2be85ed1456359c6aa8db70c1d243651187e71476289c6b28ec50b2215f4486837f1446389c2ac8e9d932a274c0878b34921b178c2af8a0f143e28ac6aa8d670c1e24344a288d701be148a713ca230fce28ec6b28a1b1d8a274c046843d1d3a178c20a845f1c4e17e451b8a33145613e46aa868d08d6311c3054e9d944e0dfc75b4d658fce28ec7628a2306fe15546b287b90f660cac3ba4d65944e288c1bf87e71476154c21e855501e63b142c88a1f132a274c5218e37021e283c758875b0bc62cd45198b811d3a28bc3ba86e10682186406f8913038a359408d4e9d94460dfc3f38a3b144e15540878ec50aa63ac43ad8591143e38dc5078a4301e61e343df8a37038a3a741df80df068a3af408d897f103f257c40f4eb19d6a3b245e34e9d8112018c4ca89d3011a019c3ac8e9d1d620e1c0ae4ec39d862602764c4130af53ac6758875a9d8f19fc2bd4ec594461f9c51d837f00c6265403385a50ab62e642a98e37021e03b4299840d08693ac659a84151b613abe72e877c9047257c45647e790461f9a74ec08b00ca26544e98eb097a705ac2ed4b4597a61d7a433c75b0d021a0c24781e51689208e5118867146e0dfc41185591d3a389e22c8bc70eb6189c3188e269d3b289c1bf89d3011a117c20a8eae9047289c2c88a1f144603cc0848a0f1a260d4c0e289631202208c74e4bd38bca2f4a761c9190c313b06199875a9d7f1d7c4ad8e9f92de25b4719486790ce3a7c50d84f90aba283c2be875f12ba257c47d8e989d7b3ae43cf4ebb8cfe0e3a75cc6d70da228bc2fc8a329d63079c59a8276993b02240318eb290cf289c74f837f193a1d7c4ad896f12123ac44338eb79d6e3abe209857b1d6a1d6a433c37f144e3a7c50f87e7193a28bc3af895b12de2424758892110ce1c840458089011a15640848a0f1d5e28cc38c85ed0d9e1d6c17a83010662285c5df87b708ea290c1a680df0cd62f741b2831a9d5f02244ca89d31d5d3ade5e3875a9d6326544e98eb10ab2043c59a8cdd14553ac64e9808d082a117a64eca27143e0dfc04680671d62042450d855908b2) (ReplayFast.packedGroup 6 0x23923abc9550ead22fe4a98756912f253c3ab489592961d5a449c9510ead17de48285f68a1f233428748379192143a41ac8c70a1d20ce467850e9063232c28744a9917e12a2205c893081520be44a840a9013225c20541d9906e0762402c83503b105d64178174900720cc0ba47fb906205d2060c8090181021e40280868fef200c04340618ff601823fac7f500c11f663fb8060801b1f6400647d78fae00323eac7d500191f463e8800c972318045c84d998d3e36626f9c5e51be53ba60228ee89b5303346d447c980521f2267cc5e519f1355e1a28d569e2f1b3c65b46238bda188a773c0451dcd3bd61818ef499db17f46764b93808a2e4a5c6c5f917190b8e05182e281c7009c07141fb805207ea07fc03901fd03ee01c80fa81fb00e407e420d80760832107c03b041d084601d8210889f00f42274453807a114a228c03d08a110be015842e972f00ac5cb442d805610b2026c0250099012e012804a89f7029427d404f804a013a25bc0ad096d38de2af8e36993f011464f4de78f76379a6ecc6471bb133ae0198cea8a0302b4280445d808a1172230c04508c1118e022846288bf011422f4437806610da029c03f00a5140e056850289fb02b427e44ff815a13fa076c02f01d903be01780ee85db02ac17642f181560bc2179c0ab05e5014601f8050970b01145c241138082044a078c02f01e10bbe05582ee840700c410141c78152071a113c043044d10e60198438886b00cc21a443b806610ea100c031040107fe01881fe9c7f00bc78b4839895a38fa1ddc03307751f262f285ef0be200340fd87c912ce20e27a9c3011ded3d460e2834507e53d3e0c385a51e9b01cc1de4f4b891a15ca7a4c48d0d0d396672c879e89b71d1c26d874e9e8f11943954f45891a17e438486809e871234274494598ce177a492c945124925b64b687629e632ef46c6486992be21a2490c30907111ffe4b789208fe73ccc37380870ffe25a43f98f310d3a1a6c030496d92da256a7a0c1ad07113cfe35b86b900e93cf658b87909e7709ac1c34f3982e21e023fec7fd010d3cde14c82769e6b0a3c18c443188e211cc1fe84309e67161c1d887809e631dfc3be83b1075e16140304f2f8b621e82796c0db07620c6a795c17106351fe603088f30ff13ca63a8860a9e4f32a44a04f258d1e1dfa72dc4f91cb63632791cc1111bd3bfe77f872a9e43333c7384c17982e154a43fc87f010d3c7e3f587cd8f9a00324c7c98f070d22764ab889c9e3b0e4478dc0d10635226e4b4889a9e331a345544f17818a05e40774f159cb21cb2789c57d0bb525b64b7896d0efd3c4638387b69e1f1b343db4f0d8dc21e7258ecb1d010d3c2e13983869e13169c2a94f078b761eda782c2d5040a0922781c69f1e01395e39589139cae244a711c48b08312576711895c9e031cb477fc77f1dfb304449f4efb871e0e1c0bd8b428d8b021c3fe87e88d871b0c03986c49143259c4504ef98c1a184c2f4842c9def087419b4ef584460cfa779c07100de1b1a778c5910f263bbe2ba8573054a05ec5bb80749ddb06bc0d98b989dd7111c3af8def0a912f4e4b888fb0b0e2f4c3c04db98bfa36e2774c45d09ae13943a44ee787a62e12772c59b0b3201d2771c5a90bbe130c2a04ee180e201cc1db4ed983660f7a76ac4f90d9e1a3c3954cf98ec22f4430f4ce987322a0a25bc4b709f92ffe2f28cf896e333a44f78ed916e21ef45ff83db1da925364a687569dbf11942ec4ed596e23b6476f4ce99db22dc43de85390b761ecc3d78c9919d21c1404d81ab035e15d42bd85590b2a3b5276fc3dd013531860218c609dbb1c1476dc3d70f613b662e18b6a9daf00bc01985329dab104c2494ed393de026a757c29d076d378e631831a9a7f156c2984b718f7a14e403180650fce1e4c1db87bd0a721f9c3c983911b5a1a2c5158de71466179c69f87350ee61dc41a0855b0abe35546b38a1f141e286c30880df16e22444437831a9a7f1ef47324b7185ee1d4c17a86cd0dfa1c0c3828b710fce357469f8a2f0d1628ac10284291bc6186a5b8ceaf16e20104021886696e3026c5b88ed29d5f277c7574ed38b8a1eca768c1f71c8e1c7a767ca0301353af60d785589d5f026c746c5c51d130f743d94e818bca179c56e4e5182f615e2604c4470eae302430c47fd92ce1ff2723cbdf063138fe20784929be718646f1ccbd0c15377e0178183188537363ab8dcd0a81377601780330a6937563e387ae9b9322b451f815f1d7e28ea499c96712652d5e04380fb100624dc40c48ad8fce289c2c8815f0afa22b451d4b4d877e1eda583c2f70631234e28d8bf10c1d22b65158a1f0a0a37745f5486787aa0cfa3f0c42908d62fa428d415f82be289c2be87e70b22287c28287e1122a25bc4698ddf14551f864338a3702be22b43dc837f0fc228bc75e8b070fcd2cd60f58b9a960f28ac2f28de2922f0f541db486782be1efc4568de710cd22b6513815f0b22287c51587e70fc228bc2be8a430b563812433ca2702be164450f8a2b0fce14143f08a2f0afa286c2148b4d1ba9057e0af8a3716ae28fc3f387e1145e0dfc2be88670ac2283c50d8447160e1da451585e51bca22b464c8a430b56349a456c8fb11f2257c4b7891712da186436688ac960f28fc7288a3f015a02ac3de8b830e9e1a2c58389171b91219e0af8a37144e)) (q (ReplayFast.packedGroup 6 0x1ba43cf50258dea18e27d8c87913092f8e5f18ace9f3f12742f04be3a04a3e7c5338fb117c540fe2c1857f167d40f61a5900185ee40027d8ca6715462b0c1a5876312b63134622875d05ee07dc7d89035863a145e3a885170c1d2f8e81a8f8f15462b2c5f18ac2a07307b40f98d6a9f3b22bc4104be385ee07dc5f18f9d207240f281dcb0901721f327cecbe30ba640f40fb8a2513da26bc1a480df1f3a207465c8a9097c70bdc5f1903b207b293c5a5c55f169540ee0fb834901be0c744368bf50a4610a45484be38ea207dc28a85132076293c2af877506822f8a81dc1f706922f8a81cc34917df037c5f78d18a06b40d4561503789f23fd281ac97f10d22632819c5070a122ce2818c57f201540be70b8a60a04b2b3c7cf8a67204a3efc561502d8c1e2c242528b3ea0572004814c81701fd409e3588061126140965618acb0ab61dd41e2898d072631344438f5106b6293a741c68d09f23a0a811c4f90da21caa810c55b0ee1407e51689f51681407602481c5023d406e4b3835b14b940662ae90178212155280ac209040e2c2a809c393063540463fe8898a01f1574296500d8ebe2b2a805c4f30bb140263688ac8a00f29c47ec8aeea00b0b841f8500382120ce2800c39b1fff07cc18c4ffd914222627fdc2e112cd3fe649e8ff49fef13e44c089431feb0b843984ff389f22a427f8cae709f22a5a7f7c8b51a513fb647f85d89fd71e445bb8fe69fd31b5c634cc691c2d3f9e0c3859e9fcb141472f4fe398e23d447f0c7e513093f7e2778b409fbb17b47edc4471d253f66170834307e13f5e4bf897d130a21a443987e51fab0c6c1b68f5107e6058c059818d1fa7050c071880f10553f462f686e1112a3f3e4be879c9f9b139422e4fcb85c236227c8c34b1f213f2626b84fc9f8f18345848697167d3f161e683cb16813f0e3ac83389f830d2c3b04fbf931a3ef65b28ce49f7715845a54fb98f9a3ede40a80fa9f6b203c3fa4fb389f211c2769c0a50142177a513ca271da53ec64d789ed144a299c56581f706961d8c7ce895a9f4f1024261851d0a360364232849d1f4d3ebe448886513193eb617b88949f571f444154fa986b61dca7cfcf9f15853e9e217889911422ce42f884509f4b35043094fa38d161e3a7d0c5eb0bd2179401e851b1b2610a406c8451001a229a7cfcf8d159e3e5c5334d418d1635027cec2f717ce313444a831d160e17a42f580e101b20e6c59c8d291f3715fc7ccc42b0a353e5e1e28c2f13193e564148b089f27176c628857f16813e463b1895917aa3e3e1e287a0931b0e4c4c64f8d959e16ac5594f8b84ca1a127c4c5c30b8a00627c3c2731df53e1627b84f116813e0e6098d629f0308843204f7f84e63cfc3414f7d9e7e1a027bdc09909be3de6344896904e93dde02280410aad140626c85009b0b17b46c24f6f9ede3dd6576869515b53dce36786609ee306b40ae4f6f95da3d8c56d4f6d9ae228aa7b5ce811ed31a543054f6795da2b6c1cc8d629ecb252c4808f638bce182a505ca0b15ce1a5456a4f6189f2012423845c78b8e139c2e6809503621c7431585569ebf139c38e85cb812a173a2e3c5cb012e171a7aec093011e173a7adc7370e7a1a027acc5ff0eb53d5e0d881129eab17ec31c4053814e014a505c68f0d3e2b4a503c69f1585280e2ff8601004127fe29981850a5927461bf858f13a127ee087833893ef0e7c3bf49f3881e10cc4ed49ef873e1a7c4eb89eb99061dfa4f3c04100860cf24f1c07102b9277e02280430c81276e34089690d95275e0fb8ba093a70d6c52849d18ad6164c4b480749393123c243856b136310d4296498d85ee0d0c4c4c1f7063125ee1818305126d25be247841892d31a0414c868892cf07141a783f892bf07d45cd495782be3572010c9c1004125564d6895492a726a44a94951939225424a7c9c5129d25364e6894c929726f44a54937934a24da495c999125524164dc8904920326d448048f3933a23ca475c9a111d523964d888e48137265404d48cf932a233a466c993119900fe016803e806b262c01a48838046220a029c02d00a501460168050809b027c026404b813e012a027c09f009d013601b804c809700dc025404f806e013a04dc98d0135006600c809a802f005c04d4015802a026a010c9ff004125564f5802092a7279c0104951940e00824a7ca03004125365058020929727ec010493793c60082495c9d7004124164fb8020920327cc01048f393b60082475c9df004123964f78020919f274c01048cd93a20082048c0910041023e0478020808b011401040438086008201fc03f004100d601a802091072624010409381260082020c041004101864418060801b220c00647ef91061fba043c8f3010d1f5e47987d6917723cc45d47f7926e1fda3ecc9370fb11f5649b87d490c324dc430483192ae20c23e8c9570fa120ee4ab883a902f255c40b480f92ae203a3f6c9570fd920de4b48836919725a449548c992d223aa45bc969116d21564b48854901b25a4406483592ce20d243dc96710f5214e4b38852907f259c41f481392ce204a44bc95f112d20be4af882e912b25bc4a644a992de12a2205c96f081505d64b7817490e725bc439489192f62252402c97b1009076644881d8818322440604879912221e2412c8911049202648088089007240440148c79202) (q (ReplayFast.packedGroup 6 0x3abc3668393078a0bdc847886510de31344388965110e0db43b1813d2116401a84ac4d509f9423e0fb8393078a0bdc832831b01b2423c43a888906da0dac1f98143056e028441689f10fed423e0fb8c3b0ec62b5a844d0771f1d421e62785d8a0ef25fc434900120ca0bdc5dc89850fca25f44398c3b078a0e4c25483f106da0dac583831b05ae073406c875f02862804698c82b105a1f4442c847704bd218617b8a1113b229c41e2839310c21d8c3cf87a112b616c42d78c4d10e6419418d836d06d603645d7431386260d0c698506d91f2385a7caca0f1c6e288a698c31320ee3e5417b8361210e42242d385ab0f36423c6988875111241b43c9839121270db4848c13d0ae941b683e868b0d9a0bdc1b085950b2e0e4c7a883f11da20b8484889c120da2d22848cc43135a26644dc855f18b1423e1b090870d9a0bdc3c8878f07223b842cb8b07076e2194626829d10e2221c1b6813d21161b34836508d8bf21a0a836cf5107e20b84836508b8e9613f426a857aa1130c4c7ca8d3112fe3e3a833c4290c253e567ca81f706c23e3c2d3908720fa419a843c06300ca057c842c3b70f25420e3688ab8a0fb26d47778597188641f2833c3610f221e3c7708597076e1e443c7859702be0e443cd85ab0b4e07dc3668361210631344438f5120cd420e3c8878f0b2e057c1c881f70d9a0bdc1b0831b01be419a5d1c1431746097a836c06b14ae41b455d506780d62ad48368a509f2b3e541e69066a0fb2c5c83acad50da22b4a7cad0750b5e3e5283bd07720fa39f2840c5e7157141fe06f8ea0a0fb25fc698c8691a6141de83b8e7ca0f7157c4cc5079840a361283bc31320ee16bc2d88f95878a25fc434906503ee26143f2839307e602844f88f94a0ef1e744c287e520ee0f34254507786261e7483ac97f12fa21cc4c287e520e721a483282f717720f141c98f9707e22c1c18d836d06d60b5c16d81ed01b2050c415882d10b2097c23b89f10fa111de28385f3112d0c4e18985ab14ca11dc1a087750abe41c61a28a4488ef284c4ce83130b4e16ac5328eef1692165c2ca82f706c211dc366879b072641b4522906f81be3d4462a831aa0db157c2aa8553020e040c0ae857b09ba104c2498f77162e40ee30082690d0511de509899d0626169c7778b4904fa16c44ec899b14220f1423b879e862727644cd8a1105ee0c4c1e283930f4225fc4be8985198a21cc3f2836d06d63d4415b8a4510c20d0483687750abe299428288970a8215140eb84d1081240ea430c9850fca25f4439897f10d20e4c1e289d91336284458384a910c211da834c3c508ee1e82189c79d12fe33144be887306260f34834906d86820bdc1c9834506da29140ca87750abe2994835c5050a8941a618983cd0f3a419e4c287e509530e4c0de83f286271e744c0894312fa21cc4ce8a1305ee0c4c13e839b16921e3c254868b04fe095c3968a6d0d6a29ba430c39b05ee0a04254c3c506d511de4bf886920ca26143f2897d10e60bdc1e283931f2a0fc41b6836b160e0c6c04280b3039a050c415882d10761f4443087d903f6108c171857f08ee1a8427b84a886271e744c188ff06263ede2c18fb69f93141444b4fb78386176a189c79d0626260c47f897d10e625fc434899b14220bdc1e2839306da0c7c0598143105a1f648188a6086273f241a0879d12fa21cc4bf8cc51d5a266c50882f7062a0c4c1e2834506da29143ba855f14ca14146c98545207e02e47db4fc98f3a25fc43490651f9234c2832c2f7073a418e070831a9f9325f4439897f10d2389c4ec899b14220bdc1e283931f2a0c6c1b6836b010a03640e68143105620b441d88590fb207ec6b4825e9f2b26143f2897d10e625fc43482f7078a0e4c1b6836b06360fc4059814305563e52778cbe31f923bc482a8af8a0c3006400a8042a0bf0c6c0b2836ca0bb198c24d866aa0ab29cc82a8af4a0b702cc0a15057809211ca82ac34b147a281482a4ef19de229d45588af70b220d2c3c9839120a62b6a778cef120ae2ab282cc6a109ee1caa816c1f70bca1c7c376902c9f8f179c3748fc6a0af298c1a589e5143a41567eb85b10b5e41363b0904592b6259462688730fca0bdc1e2839320993bc68228343208a16443c9878f072237747ea8f8f0b4e3bc451d8a2b20a707dc5d28b06a09f07dc309504594e2335c2c88ddd14263bbc2d38f8e9f932f8c7e48aaf14e62be482285ab157e156c8278ad8a0a31b5c73e504f8eea0f144c68393189a221c7a8904986b6296a822cfd714e53f564c287e512fa21cc4bf886905ee0f141c98fd49f930d847e48a4320862ac27e4d04514c63f5c2d58aa120923f245524baf856e2eba826c31b06da0fc47a883f30166058c16b904b81c6203c400504986820d243ba855f14953f2650f89a91fae169c2d58aa11dde2d242cb8595209222244a0897f1f921a2c58b8c4315522aac3688d5e9f931e441c8829d078a0fc47a8879f05c2292c3668aab0abe1d2c7e485529ddf1e4c777878ea09307dc4d48a1f1c4e21a458383910f221e4c3458597162e36cc5544fd785ee0f141c983431fae1e827e9c0b31fa541161b090452085411e26f8838a08b16443c9878f054a0d8403183b6a08716443c9878f054a37747789043030601d45bb8579018a3dc2821c2a50b22377429a84bb086a01d42078e50a083) (ReplayFast.packedGroup 6 0x16c42d3839f0efe2f0c2c2885905ee43ec3ec8003007200dc4f4882d2032050c4ea836d023e207c43a485985ee0e7c82f4831a192230c407885b2205197e17b839f21aa00164b8896b103e21a44388bd517722c1c800831b06da0dac638879f0f4207b405982b70b62050c415882d101e205c42c80e301fe097c32f88971062001487f80a1013e047a86ac2f7073e34143bf857d0b0a2f0c86a90f30f4225fc4be8983103e21a443988ff17722c1c18d836d06d62cfc69487d903da02cc86488c310a62044881c081010606540c680e304be1a3c2ef811f009213ea879cd05073e169c2d585d321e6319663289ab2032265a879d0f321f61d8c50050f5a1ea43e61a190f8a0bf3ccc4b8896b10d221c482f50f993ca28744d382f721f2440487f90f6a2033ccc6418f2ca1ff16bc2d882f7073e43ec4b8896b10d221c45ea831b06da0dac3cf90fd81a62eba87dc5af0b620bdc1cf8d050efe16145e18b3f0ff22c2449790fb0f3e25fc4be886910e643241b650fb85ee0e7c37482b70dbe0dac357887510d2275a5e1c2f7178543e650e89a705ee0e7c87c85ab18e225fc4be8869198a3044800831b1a0a3ccc87585851f6b3ed407150f9a1b2169c87bcfd50f4143d650e89a7155a0d2c3b090f385ee0e7c4ad8959182231344398bd51a0a3ccc1b687a10b0a16c4864500b8b0a402a871c55d21c543c62a48541017a03ea877c5a70b56406453250ed960a1dfa875c0b10a1a1512874c00701c5439e3708ae0a1cb13bc2ef50e382120ce45d5833d06060c14296840d008543862d385ab20322af286fc55b0ac2293286ec65b04bd08c601380250462047286dc7590c75436652590a31541435e0848136a1ab0bdc1cf8a39143a027c052876312b6258462688af0636034429a841b21a711cc50c50d190da30fc08e50cf960e4004866c1ed1661432e28680b90a89432617b900106361f640599099905a050a201c163213229d41a18402a17b06442ed44038b0234144b88c3b10d23ab45208a0913960bdc1cf8763160e4194800831b15ee07b406c80df14ba2d2c56085051bc2225c2018b391a52109454f509982c60f1484c50b985ee25c44b58869112e21c41b6836b03ae197c12f805b03e6050c06c831e978740041428bc310c9426617b839f0b0234144b5887117aa0db41b5879f0f420adc84c85811a0a25ac5ea87a10b5e16c43cf839f05ee21c41b582b706da25d447f897110d23ab440390c5217228444ec87f7161220b40a180e1063e14740e690aaa1730d0c85c50bb81c20c7a85ccead218a1e842d885a70f3e0adc638886905ee2c1c8329001063607b406f90bb214642f284cc5af0b6216046828971187642e453890990ec5431e17b9065063603640a150b98b0234144b888691d5a0bdc1cf880721720d2c5008a39161220a4862814301c20c7c28e81ed2155431628480d90a3942e62c08d0512e23ab4403897511fe25ac5ea8c3b10d20bdc1cf8763160e4194800831b140228e40f680d92171430e48c8892a18317947084c2d8b6630b285fc4d10a81331e2d98cc7192942f64f48a21217142ee50689d5217342c4843c5af210d42c63fe90b1161142de2fc8640a16b03740904d09887a11aa06bc7fd161240fc8558d090a3610ac2118d2901ae1f32859c42908dd42c6694841f0f9942be45b8b089de317ac2f487cc97c716ac835416385ee3bc40b18a7315f22f8c52d8349078a427a856d03f1a3242ae28385090f9942a64368c3f17ea21ac4578b5901be01242149089214f329465c50a58ffa2c2440087d11a5240fc20f507383be09d25f1ca73068629cc5f18af5078a2d2c55f85ab18e225fc4be898510e61f942549072a147157c80b4c0781e6301a5f1ca3d140a1d8c4ad8c4d078a17de2fb8d3282c73bc40b18be2a143038406c8d290fea2ce43f68207009a08da7d2c57d08362faa0b1c16314ea0d0c7d2509f872641ba84ec50515813e9653a8a9f1f4a07dc56d509b91b2364a7d2c393160e21ac4368b5917ea2b6c2148fa52111425e0a1836c86270c0c182894c82c70c4c0b19097068e29c284cca69069a29142d385ab14ca04242ac843d14c210a43af895b12c231145f388af08d6174428d85230ea20c545ce50978686058a84ad08f044615642dc9060a11f088c22d9060a117027c051823aa11310a428d8751173941f615882bb046540e615b8b4090c31d8c4ad8be710c117de3b1895917aa1e842d785b10f3e256c626906510e62f9c0f6802905ee41f44398be703e607b40fb802905ee15fc81f90390ff22c2444a86e90dda0adc2fb840306d60c5c28f507d8fce41f4283851b210b100c44a507d8faa1f44416880102860adc1b950078ffa2c24694903f0856148a430c7fd10022c24694903f083e1f443f3c50901b2342220fc507083e146a0b1c31310c242242d585a720ee0bdc1e283930f3e41bc0b1868b0fce414c4c68ed114b22af44328c4d15c2042443888870ab20db4803845908b604f435a86bf1b611f9e1b0907d00c601943f3908482c70bdc1e283930626218483b879f0d9a42242d785b10b4e422c583886510de31344388965110e0db41b583f307e204f40b182b701420b5417082db0ec62bbc4e18a010e961ff4694857b092a4252845c31310c242242d885af078a41dc3cf85a706c21e443c78ee10b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x45262f1861aa28f02e41b6514589ee17628a1c3050eb5450621e8c26a27f2ba42f38ad6a27b0f1489dc3931ea144e61418cd70a2229c489bc3431fa944d627c8e1702da177a892c5910aba14c407380eb0a5a377480c85b90212155c2069125008944ce27a86910e5544c6181912f8c021d6a141c2831f1d44b6024846e975f1b9c5d7512ba08a15e2894c1ad0af1449e18188f2a24b3dc418185790eb6180441c51238bbe127c2ed5121844a190288fc21f066d41160bc80c501d90a0e14185a7208a2bd456585910aea04f41e2865f20ab0bdc1c98f5106da41364398886a08b0a0c2889055209a0d343b1895b10e6169c14182f7208a299c2c88575027a0f148585045a09a0d343b1895b0b5e16c41418511078a447c4f68a252089447e43985a705ee16442ba813d21613ece01e80371f662782826c2830b56169c6f1904d141a40645104f2b85ee3caa88bcf8d2032293a826c5ab0b4e41344ea901913d141361a58fc10b5e16c42889044975f07dc7e345f785ee0c6c1b6836b01b206645d74283850627b45128a6715462b2c1e285f6850741341418f8e9e570e7479542838afa0bdc2d3911714e2298c2ba813d13b2266c50885af0b620f143cf8283195221d2141c37306da0a0c15b911da07e2c2288dc4a7167d445e2e985a70afa445a88cc4711431445e17b8575027a0f141c9836d10e222141a183f2a1630e4c1b645f786963f044ad8c4d0bed413682690b11f1d44560f6831ca1630bdc8588a7114c60d3468980df12b6313480950b18b5e16c41a490b1143a279455690451a2534e617b839d1a7142c61a483c5213f0bdc84f508d814a028404f85e10242207c47d504da09a29c45318f8f13b2266c50882f70b6216bc1e2879f068e0e4c3f3876312b62f9c62688731a6641941b581cd05020adc858504d9f1e16c42d7908d143a2794556834b2099423600283c50f3e423405280a11472178462e8fc0a11b423461d8fc110d2263456b508d8d9a16ac2d382f710ea445c1ce911506d60db457a8a59157a095409e81090aea15ec2ac87890b2a104c26e845f211a124a88bc88910ea16bc2d882f707260d0c1f883f306da0b5c2ea911714022c244148143218e2fb486251178fce3f040a18961105a22bc3fb803d006e11c44f0511586961d8c5b29064a2270e843bf828506d544461e683cb1611443e355895ea21b0f14881510b8f420f2c1e687810efa176484383a109422d02884c36b06de0bfc0a1510786060ce2882c4ab09f9440e1cc81c507e543262c08d04a14f422421486a903de416e6b5851a986f3eec527465d8b022a8a236cccf0f41100e3b18aca82c72a9c36b8aaa800b100c0028a751562058c1a58349186e2bda0b1c403000a2ac453a8a4113960bdc0b1839f0cba21645d28af708da2194436886f10e230fc4bb836d06d634143bf82850b0a1f6441680b91f76297454f8049023e04740dd905a8173065405c814288db2ac45d28af7073e11b44bb87e51ea22ac461bcfbb14b911b61cf82f70636034442c8a411412272c682877f0afa161469f85310a6a2b042b0841b14ba2a7c0698049219e142c21f846d20021fe442d8b0703da0bdc1b6836b219202040cc90dd1b992e965d288dd073e0bdc18d900110b229044e58585186e1fd443a880f06da1d8c54f90c90166258c0ca818d01c630fc024811e8cbb100c0028a7502c619744b8886913ae2b6a32ecab114ea43bc57b839f1a0a3ccc3bf85850cba21ac4368c1f115e30fc85386ab15b5429e5588a411412272c59f8fbb14ba429c5e08a9f009243d488182b9055e08e2881cb0921f713bc2218470a1eb066c0c8811ea1e7067c2d48b08a14f15f4298852d01a2106c54f8049214d19762be8a411412272c17b8b0720020c6c0f687f901a2216c69f85310a6a2b042b0841b14ba2a7c0698049219e142c21f865d21e60dc4236c8751046331423685d10a8143ce0cb90c88cbb0ad412f90dd0cba202445f50ef9a0e0e7c6828f330efe15f42c28ba5073e2ac417b8c3710ea290450489cb160e400418d81ed0fea1fe4068880f10b614d420d8763153e256c4b088af21de038c867804908de10242038894a1df02cc05b8371112a0ad486e50e190d221d2838cc63024140e63ec88ec98cb2e9418d40058806058c1e2800514c631941a090390f4225fc61d875f14e241c486ac5610ee9417e00b88f2a0730d042d58a65207230345385039869a378e8778a4498cb266c50882f7073e216463287a112fe25f44348c1110e62c1c18d8d0506da0dac14081cd016616143fa87f90fb220ec42d882d03f6050c6b1808104bd319642c89d914220bdc1cf85b10b5e31944b8896b10d221c45ea831b06da0dac3cf80b3175d31962d58a650b5e16c42d3885913b2266c50882f7073e34143bf857d0b0a1744632876314e2156c69f852d0aa6034420d843d0636298443588af08d5319617b895b12b231344398bd5160e0dac3cf828f207100161a18004978702cc0714831802e253a32fd0e114b1001687a82f7073e216432f80050007216417b839f1a0a1dfc2c28bc300061e844bf897d1306207c434887311fe2ee4583831b06da0dac0f680b31da62cfc3fa87f91061000e68285d30b56169c2be82f7073e3194001809f1442406469f8b99141a03440798de3023d000e68285d30b56) (ReplayFast.packedGroup 6 0x461630c87510a81460e3218776a3030d3c88643a38b0e0e8c3c0511f8606447a8bfc8fb17a6402c694517d874245ee353877ea2f338ec3be5177883a1f328bac69d0efd45c61a79127838a0fda877c6a30e5943762f882070c35431e296901b881e3e5e25684349ecf15d40f2d0450a6900160018a75000a0d0c0f24ba59c7617720f2ca75174a2bdc1cf8a4113960bdc56d89ef03ee275c579886b10ca21b44378c4d16b221c461f88ff12ee221c6828f330efe3d9c7cb868b104e214c0f290c714b907962c08ab10afa27342b0901b0a5a039c20d8bc915ca1bd42fc875b16021a0c0f289dea18f16044e5858514821aac59f8a09038a440c1e083c31612431c5e085a921ca2a7a863c58115621aac2be901b0a5a034420d811b0172183c1b885eb21b9406e2be8530974b0d2c83b90ef174900160018a75148228244e5800515f2449c3df8af307260d0c170917115b607dc4c6886b189a250c60f8887047608cc4b383f920360fc402382b914ba06dc0e185d5218e1ccc56086a10d462cfc879517194ea1efc57982e106860e4c56d81f7131a21ac4328c4d16b2307c6618887047608cc4b383f920360fc4023820514ba06dc1df90c7067a2b040799170a2e71fb43fa5171a0d6151455887510ac2183c567841b22df1644296516d838a038a8b5c7e51205459627884f7037a456e1e08b40a13f427c2355127800629d457b8fc112b631344c68adaa203064c2f050ff827a15ea87cc4f7094a1caa87bc5f30fa142e621f91669fab070c0b885da9d3f034429a4de38bca2b924cdc55d0a610a0e2c885308197075c86e400385ee266c3bc839f000628444ec80cb14c61604682897112d63ab44388bd5078a0db41b587a1186a1e7c0cc82b70b4e2c244148a67027a298c2ba857b095e16940b090c50285032e001899b0ef20a0c0028361078a299c0658a6f07723f543d08c710b4e29946f18115068a440c8a78e9f110d3f565338511133a284c1cf82f712fe25f47ea8869182221cc1a083451a0a1dfc1b6836b148a15f4345813d04aa1584298852d0eee03440758743063e07ac1538fd780ea12b42bc40cb9fae1e84638879f0b4e299436886d70ab6154c5cc8a6d14d611642fc875b0196449a7ebc39f12fa30443bf869f14d1216627c8a608007266c1cf828305ee000c1e2885921f21604682896b10e22f541b687a118e230d43cf81990b4e3f5a846cc71220121661cf82f721fe0d2442c90f69faf42347eb82f712d621c41b582b706da25c44349165010e1fdc584885b105a42e428490ab028607b485d51018b4e436287fc58122b6320e6418d0490b30d2442c82f72202269c4f290fea2b70d24681508d93aa428c4f44fd7941a428c5104fd3a2b6295a42cca1d0b02037c846400393360e7c14182f70a223f5c2d883c522d60d0c42c800312e225ac434887106363f4c1b6516b8a220d24001834922d325dc3f291029faf14447eb4ec38dd611147618c94a2cf142c2a05165804e00a418f51638d4a1caa8b0c0a30e6145466828e3b0bb13e160528f84a13f330c4544f97873e3414799877f0b0a1aac6944d318a92238c4578fb293370a0c69883c51f2e298c4cd85a70b56299483490a3148941a61a2909e9337299c1e287a1130a1f9489e8a4505ee0e4c4be887306d60db44bf89d91336284482a8a6520d2157c1a090a3021216f40298137027205fc0e3506985ee0e4c1e287a112fa21cc1b589850fca25fc4348b0709520a048345055998a0bdc2828541219641ac44b8409032a075c7dc4f97850634c453983611f2e169c2d58a6714ca16442ad8b990aea14c40d480c9208a03ac0ae4f979a620a0c53983c50f42299c4c287e5227a29142b082f707260f144be887306da04f42c885790aea14c4296840f09be039c41c913111e534c6141800520aa34c455783c50686427c52d91511f2e2b628afc35b199545762828540a2ab042c19c4d318f7e45548ae897f12fa261443987e5222e34c2863c1090abe04e271ac1090abe38d2800c35b0eed34c643482f7155627f44df83c507260d0c25483f106362c1c1b6836b20020b5c05981ed1a62431a8aec2f722ba3e3c2d883c507260d0c170879f07e21b7c3688889110e21a4439900106362c1c1b6836b016605940f68ba2a2bb295c1e287a118e2169c8add0a31575456683285f6a2af13e4398515586920f148aa8869213e26345525155911244f28a9c68121fb1e242b95055a1fa2b3414180050f7e41544c287e51592445e1e28fd987263f6282ad055078a1e842d39116a0ab00141419055226f2614883c7e5227941561a487bf078a0bdc3d0879f186a16c44f68a2515920e4c89e90550dbe22243fb8869105a34e418d80d3028543f628883c5220e44dc3d08c710b4e2afc8a987a10b6230d43cf8a3d140a0bdc1a48393227a4154444888710d221cc69c831b21fa0daa883c3c5050645542888361226e441a892cf710af1441e2c887a118e2169c86f85730aea14c4296904501d6039c207835b224a05744aa81ab0352441a8aac5910a2244dc82a87a1027a169c2ba51518b4e16ac8a85153a032296a8a8d0a3157d453e69f914da08a15d2894d1290ae50a0e00282830ef21f0283bc58111b90a0e1418cd714e20d0c83b51398b0603846c95077850644e466b8a7120ee2ab28a5c459129d)) (q (ReplayFast.packedGroup 6 0xd043bb855f24970d144954c19936a265491189a9134a10a4925886d17ea494c60c52558ea2147a929c9a5249621a44b8886b16b226d44ca9223135210a417a89931316004c0088023001e037c06c80e11332157c3bb835d11e60ea4682904f1c22162435592518bd217ac598524b936a265491189a905ea004c008800f2496037c4cc855f0eee0d7447983a91311492e17a83a9063527ae4f5831aa0ab25c43bf4e45a18226d2634c99915f704ec09b81a3038d265692889ad132a27340078011002639144a88afb20aa15f492589a90a0a494c01092551372269470b88fb198a150421e8c6920da26d292ac0130022003c01089a915f624dc705c5051c15494e4d48afb0f7e1dcc4da906d134931a657d87590026004400787730c721efc3668c69004149464d6800f0022004c722895120aa48c44d48505068215f417a80130022003c1ad892b136a2fbc1ac81f711e541b628280130022003c5aa84291372146c3218be720da0082927c42903ee234a925d055001e00440098e45248f2544918c59111c9265682a800f0022004c7228951132a1ee4034806d24621ec427392470e26026c2e081b10b3e3b5c22e924b0ee64936316833ca4971d64192876f0c79491e0078011002639144a88995248e49262e088e4a48f26b4009800f0022241482a8e4512a226543dc92310f62139c57d82f5013617243878591137a26a42f685051b9a49162238936a463003c00880131c8a25444ca81b324620f6c04d52318026004400785bf11c90cbe1978640932b0c040098011001e26544724afb8026004400785a70b56273447287b916561ecc168899507b20e04918809a932b2cac3dc87b305a22654035806900da0f7404d8afb246313842bd4e45a0aa15f44d6806900260044036800f0ef2168c2d28ed70ac2269449589b51c8a169c2d589cd2462008434f84f9248548c63de9230a4870714920c3a90bc238ec3c34e45a0aa15f4034806d0ef2169476b8013001e00442b08e45125548fe18088eaa47b45e470b523b8c3e48e607b9014a46f1c1491ac3db0f6148c6009806d170632643d987050e06124c04d81ab0af541564d680130022003c6ee89a90a0a41549188950a4671a7c01052318022003c00989a90b0234144b88ead0a3626d4917c429126d2fb618c8bed0a3543060098011001e190c324890511e643044d2522da18a07e40f880e1245710ac914c42316614896448896aa0ab26b491289cd0b5637744d482f51316008c18089a107260f14638906912fe25f4439836b20aa0db27eecfdd1379489e26f8578a44b01ac03487b90f260c041db52238ab63b5a910c1a50f65487e0d381c6a43b071c098521b8d560eac3c34db383f236ca90cc547242f3a4430f5215888e012430f9213916211c2908c44b089a2c2a907c3b3076a3b9403a84bb0f1d483682185910f261e3c1d983b5097601d2905c1530af148261c48297071d481e3959205979e1d82901c2b303a20972900c3a9068607dc8fe51cda39a182a8ffcc45127d47f6713886923f718348fcc753063147de24b842ca3eb467c30551f38bd60be444b4b2f83e22cba812c5f92049479e1d786ab0efd3d1e2f582f91129226e34f85e50dae47cc3cf889b0c3224547098c1112821dfc1f0872c91371b5c8f9879d0bca1a7c01e8f47099e479c4a0893f1c4e384c6088b9b0c16321463a877d0efe0ff444d88a3089e14ec8fa489b8946072c44d87cd085a14248fac30d112d47b601e91eca3cf1b5c8f9879d099e3d1c01e879f23ce067c2f2869f22c21cac3ed88a723ea182c5ac89730ba21df28fac4cf07fa16ac22751f38d3e47c64be91eb98222c3a7a3c6d70bca1a7c8f5879d12fe260471389431e8e182a8f5c447087a1b5c2d391eb22c228844a08e2718763a9c50e875f147247be2ad8552a3d71b5c34f91ef0e5a47ac642890716b22f544b9879f07c21dfa8f7c03d0dae179434f8941127e24f47138c1117aa2e6c3058c850efa1dfc3cf828d084e05cc8f391ed967e477a8f5c03d0dae179434f872b0e5a13d4232860b120e2d645ea89730f3e1df43bf91e723be47a60b98289167d479e36b869f05720abc63a89130e59479618d8bed0a39478e2e187110f6d47862fd85fd1295477e267819f1611477610e8359049d476e06991d985f60c6a8ebc3a9068a21a471383210632036c069875305f2183430786a90d5610745984b3d8bda2cf27bcc7591ef1475600b80190081414e1a59052a3a71bd431d51d18a161f328e7c55709c6327a8e6c41b0a59434e052809f21a5472e20d8e9ea393034463251c785020daa8e2c0df1a262d9418d51c3868a038a140c1cd0502097a868c1cf03f50f8e013802507c62ee48688996a3831a7c39951bf8d3e1caa8decd05237721e44bb51b997ea22fa681c3451a0546de15283b6a36b103421a51b390d62d6473b51b18d02104c26e845ca35f384c8d6ccc5230d39de0fb8e76a3570d2470c51a997da147a8d3c79d1b4a1b5c56e51a581b23bc28d1cd5b2343324c6d2519f96b2224a8cec9430e55466e01b803b13e246660fb8236a2c302948b051978dbe1e7a8cac4291ab5422e84581f71451464e212846aa32324fc395518f807a00e42a3518d80c2231285dc2f7073a42ea59dcb3b1a51462e21586a1209d40161c99004a31326345615187888e) (ReplayFast.packedGroup 6 0x2684699839300d601a41db86cd1ae615f44b287e512c623fc9108c070042262c011903d133248743db87b10b4e1e247ea85d90bb64a340de89b5137a07e436a8f84a43b0c8c90e503d9ea237fc1df90058b4e1eda6b9d27d253e26646ee89a924b2256466192a1139a4a0c92f8d730d9a49644ad8c4d001e004c0088301134237744d4906512ca1f944b089432442301c010898b00d601a401183b70f2a1a2c395872d05b20b7c7c284a9878612a26b9d25912b6313418089a11bba26a4832929f133248840358069076e35cc92c89650fca25844a1895b189a003c0098011060226846038021132a253c4c5802325460d5c47982e1200a40f439983c107863e12951c069005e00b490e8131243e1eda92fc0f30212497a90ec069005e00b490e5283a542273492c895b189a0c044d08ddd1352419494f8999244201ac034802f005a169c1db87950d164a0c36687b7064648761ee833124394a0e008800f00260c044d0839324b225943f289611286301c010872b0e5a175416c82df25060fca950cddd13520c0493489a0a53f37744d4925912b631340098011001e26544a7830113420bd41a680df20254a761e68f2ea5370d348e24c878dba321a94cc49d093e378294bd29507e605b40b48d92a52b05cc0b78d92a527258c47f896112861cc41f485e0a5231b742d7879ca51f07c4855528da4421d64009806d0f221e543d3868109be15ac2485221802600440079220a5171c4c04d5289873e25b2943c4f90bc14a1667d877ea5070efc0098011001e301c0108995129e262c01185a7033e1edc7c286cd240d4a0659f819d161148fe0fc83a50631301e0078011002648fc93789a9180e2734934c39324d149fe1e2923ea4fb004c008800f132a49ee1a3894ea4f309c4341527580260044007857d0b0237744a94c07980e003c00880130f7648864a88995129e00cc017834720ee254c29a857d11b945662c88534980f4884603915924f227328acd22124ea25645ea895b10e631341a0899313160c044d0926f07260f1473e89a90f4230d48ac5275a4420d0493a4c07a4420d040098011001e26544a78761002600440078c07139a1b344ac8bd51cfa48fa603d2210e0a1c0c04d8c0706461eca93cc3230f6149de28c831ca4eb004c008800f132a49ce3b1894ea443004c008800f132a253c019802f2442254c29a857d24e634844a852738022004c007922124e3254c930c033005e4982937c0130022003c4ca9247929e00cc01785350afa0d1c3b1895b182234149235263a4c62542936c34b03ee179c6e052598026004400789950ebe253a910c0130022003c92c9220a4d707dc6e05249836606b41c552218022003c0098995129e0d1c17a9221238a24aa910c011001e004c93489cd132a253c1a38069005e00b4935926d12aa4924098921f2442071a924c54d020e49243d7526d802600440078995129e01a4017802d0ec625644b28cc30fca49b409880f320d6169c19887b2a4db06dc1f983bf243e1eca935c0130022003c4ca894f005e00b409b80f321ae26b43b1833112b21ecc66185a720d549a618089a1078a004c008800f132a253c1a3899313161d8c4ad8959189a21cc5ea90650f3e1e8461a85f6a4cf03cc932c1b70261498e019802f002600440079261a46214d292fd06b135949760e283f3111230ec68952498e0a1c0c04d4c0780260044007924897db2edc4464995932a2fb460389990abe435c3b58995180e457c4cc525b83ee264c4c58023231649445ce4c198bd217ac59c4c07936a0bd44ca92231352003c0088013183225445f687bf068a037c4d28c070eda1da492b88f3215307dc854831ca4af01ac0168031049e094c16082ee980f265491189a9001e00440098c1912a22fb406f81c50f7e00841a289a509f21ee44e68c07111a44f491f4c07987e23fc08d8c070bbd2fb64ca8bed0ee2004c00780110abe24ac3b99223135226d41a080df183225444d2842924ae496c1ac899ca4b7269417a91a983ee46a25f6cbed136946a62148b9d063a1d448d4507b8026004400786430c9224146fc88f297db265491189a9001e004400982f520f62fb44e08e4524b30e4c91f507b932a0d041a2907b0ee92fb64d28995244626a4214800f0022004c60c895105ea2fb432389050bca494c49580df24ae182c345878f0f2215f41c888d90a45495e17a890f12222fd4437831b1866148a929c55f1c8f0d743ba4bed934a265491189a9001e00440098c1912a20bd447981f705c22fb44888c4510de24fc18c83910f221a2c6c44bed83ee10a417a904f173a1a2c3a8878f0f2215f41c88bec98d30b841194c1980260044007893724b2494c60c8995244626a417a8069005e00b44da8e470ed6160492b80df18d1430690088f29c8f49643ba83a9132a488c4d489b50852494c60c82f50026004400790c100421a7c92d864711e607dc723904ea4b730641ac864ea4b3494c60c8995244626a417a80130022003c2af89a51256037c2c089b524af004c008800f0852148c46b88db16b221bc18e81f7133a192432380211d4e2412929d25724a6269292bc341132a0d144cc90d7805e00b486b52539832265491189a900260044007855f12560d242c0899d0602192432389a1136a0084482839f1d4e2c143c04c19932a004c008800f1832))) (q (q (ReplayFast.packedGroup 6 0x321c4cc8afb024e1da44d2813124ae10a407988f317c6237c6228be7209e147c35180d924b605c428d4afb80d200bc0168afa990f48744d685ab002600440078dfb12a21efc01081c5190e177c009800f002235ca91cc2d91f09321e6ee89a9243a26b42d58011001e004c4da8df10b06071406f8dfb12a21efc0109245132a264c4c5802311f623dc4818ead103e2f543f2811b01e603dc19c83bf1ea20fdc64383a505b2401a90ec0130022003c6fd89510f7e00846ee89a9248a26d44ca90d71256037c0e2921d11f6240c40f8e130fca046c079833906760efc10283f718ea0b844dc930513394876009800f0022435c49581c51bf625443df8021247248746b985dea43b26540078011002637ec4a88ddd135223943ad857d21ae24ac0e280df0f7e49142d385d10aea15cc92388211116046c89e80f311d60ce42ac815907a24872923c013001e004486b892b004226d44578919248e1da44d292570852415c4795247936a004c008800f0eee154c21e862718fe241291cc0130022003c6b985e09bf7004400780131bba26a492285811a0a25c44ba8ead198a23fc6fd895521ae24ac7eed2b10eaa34626fdc02f005a16ac68d8be30bb6499c4cc4ddd80260044007924724464c244d6892b1fba27346ee81c50b5637ec3df895124ea390a6fdc0130022003c9238fdd139a377493087c29bbb004c0078011261224ac91189ad136a1dcc4d281c50b56377401084f90bbe23e46088b1124c5377691189ad0b56071492289b51326262c00980110046003c324864311e624140fb80491bba176c47d881f1096208c6fd811f046e360487d80bd24713f76009800f0022491c984892b1fba498a6fdc9b500260044007884b198a34344dc93050c8623cc6fd80209fbb0ea493a89a51a0a07144ba897711fe1f947a885db0bc20efc27c8fdca48f004c0078011248d4c2e1e48b40a4f71eec3d94c078022003c009806b00d21de41de8c0711c9492e9228766980f0ea44da899500260044007895b12ca30443f28d631ea2252c92588eb070e09c404d848d0b72301c682524b80d2003c1b083c51a0a05744e6857d0b7615d2093c99500d2049c0e381a5067149160098011001e49144a9927b0682004c008800f24964c26034802f005a158457d5245a48a25c461d875f138a4c249858341002600440078343133a4c14482930f13494c26008800f0026492a922c0130022003c925930911be0d1c4e2930b2489435e2af90d6a6170d04034802f005a0d0c4ce930b26214916008800f00260d044ca833901e604244d68343133a4c149228904a62301ac01680310492093c32492f4a61f26d42f2899506720cdc0798109040a26b4282844724314c362c08de0a6170cd409881a5038d4c26008800f00264c241a188f2a6130d1c4e283412612495c1a0930aa48b14140098011001e49142a3530b8026004400787730f7e43244a85309936a004c0078011260a24142f28be7188a264c4c580230c9200844d28429173a182c14786a103e20c546b78522a60f160c6945305805a00c48eec64723b94996017802d077e0cd493283f4a607265419d864101e610f422d89ad260314142a352ff843a3bdc97a8248a5fb15cc97dc4e70d014be638685bf0f6d4bde0c881930f414bd616182eea5e71edc39b87b2a5e30b3411352ef85c20ea478052ed87e24bae3bf92e99822221a973c9950eb54b963b091eba3d6256a971c50b16154b8632e8d04a5bf04241af52d985724b6296ecd2910a622d4901847b0cd54b6e0e981cb06312cb6596820ca5b30ab41f852d7838a37fc2f084c509f54b5621492551a2d4a2e22384fa8e531ca41fc4fdd9382169c3de87b28ce326a428280130022003c3d887b30d9a139c2d386712516026c482870f1fb919c64ca806b00d2004403680950b8206b42cf838f0f1e19c413b4fff874a3ffa969c3d7070d4b461d28319050f0a1c1f840c181b20302943c05b074e0c6c1fc8171250e0b8a967c3a703864ae2966c6f70f8d4b2e2ae8532a59309c41c75173a2e6012a963c55d1dad4b1641d81faa587133c30c528b8e224a2a960c2710d114afe13883d7071d4af61d483f0a57709dc1c650cd83e64332831c3a720c54ae63b18c3907e54ade2d984430a814ad6368879ea567191c3bb52b18752037c2c092af99060c6a956c5a921c9236606f88d91a353e8e7d1860aa5571a7c3c350a981be42a2954d0ab16114a9e2be8780a54b1b9c3fe52a391321fa402680df08594a86354904f253f128c3be517b875e45ea946c427093e11aa941c76324fb37bc2a3526f862e145a934c12108d213ea92fc033005e456292cc5890ef94886266916587fe11ea85ec5ad217937762be8ddca0b717042b9503d91222c7a603c0130022003c2be857311c926564da80130022003c92c903d12c2250c6038021132a1cac6b9c4f9126d2656008800f002626544a7925912b6313418089a11a6607e48b281f1207a25844a18c07004241646b9857d12c623fc5f389931316008c304872924de17844d481c320b54596008800f00260c044d0839324fa40f492c89650fca25844a18c070042264c4c5802307f21cc41f881c322c9487626e809aa07b49f492c895b189a0c044d082f507260c6c81e89cd24de49a44d4503d802600440078995129e49644ad8c4d0602) (ReplayFast.packedGroup 6 0x2252034c5f90e1649e2017c02f00d226e24cac7070f61264e3dd87b080d317e49734023801e004c008802312a604540349262824f06a40894069805e26e40168069024e19364b88b0e824f00b401789b900d249140098011001e30ec93989b500260044007812680d326d40098011001e1a2c34f86951382252c37a85f900d201ae3228c7280d317e437a806b00260d7c9118643204a18ec11282ed1dd1008e06f89b5248a004c008800f0046262c626895b0c9a23cc4d289ad126d008e06f89b5248a264c011806903ee26a446b88db16b221bc18e83210ea60e9c4ca860f136926a692280df00d226944d4851e935b10a45f98fdc934b26d40fb8755063a21ac5ac91a9134926a64da80130022003c917499d936a264c0118be7189a0c741908755074e147c4cac42b243901a6922899d0c9a256c4b18c3f00d119360098011001e00b41ac924b129d01a606f89b5002600440078be7189a01a418e81f1245e2f9c62289b50a3e2734794402f805a49144da80130022003c017822906b20d5c4a7892b0ebe256c4b18be7189a30fc32689a901be262c034831d001e004c008802d005e0d644a78357125619344d489b5248a08a43af895b17ce258c61f8c4d01be262c0349063188a17940f88995139a182a4cac9b51326008c2158429167e1fac0278ca280d3037c4da899300461d5428f842b0852108c03487e91a52013c0df812093170e940fc83208c9b004c008800f0c9a2392338c5bd0aa91936008800f002600b4017835712560d644a7875f12ca1f9492f895107523d441df86150c9a301c04b81110b7a4982326c02d005e0d5c1ac85671dad00ce10280f3067d00be32689ad0026004400788f3136a00bc4e28033129e1d7c4ad8961188a22bc3389275125500ce01780130022003c479802d248a0d6c4ca892a805f26d40098011001e23cc019802f12a6496c29a81f70afa26949318013001e0044016835b125626d44c9898b00464a8e8eb8eb6a4b7003c009801112a623cc92289b51326008c4a7875f12b631146088c4d11ca497c4a8925b022a07dc38f83a90d521aac19083191e660bec7da525b86be00b243fc87f079d27160169245002600440078849183e25843b389c506b624ac06f925a8ce326d40098011001e23cc2f2802d248a0d6c4a7875f24d607dc4ad8bc9173a313433842db85b607d41195275926e49962238429225919360098011001e23cc01692450c9a27141ad9223125626a44cac1c501be496c40e8cb9126d19364da80130022003c47981f70bca00b4922875d0ebe49ac1af895b12c24b1c6228be7189a307c4d48bc90c9a19c692d84a5084626540348670a4c3117c2ac525b936a07dc6228c4d0e3e2f24190831d05220e9c9234afb80922bea92bc39305ee3b42923c9b51326008c252921d884601a469450d782220cfa860c3b101b60c82850c5b3192941ee44d80209fbb07dc8d4875317393916370879e9bbb13ac16a8748813710742f4860e80d3262c01182fb00630be459c402d934a026c0098011001e01a44a78ddd135249144da802d006210a43b3895b12ca31145f38c4d0fca19344ce824f043a094c48282d50bca345c5ce81f103f2273406f8317133249949874dfb8e0a35ce1e887b6996703cc65949a1840a093a20fc1c50235026e92280130022003c034894f0ece2584457895b189a2f9c62289b51bba26a44c58023013627044d0899d0c8a269448284290bca182c5ce828f03e2273406c80df01c235cc25084a7083e11cc59c87e9009535ce4c9898b00462cfc69487eb16772ce40258afb888211ba4e6cc4d17ce264c4c580230a3e148c3aa9033094e418c69449a180260044007864d126d26564da8423085607dc4c9898b0046037c95190a1051608ea338c9b503ee264c4c58023063a3ffc06f90a08c9b26d40fb89931316008c2148b9d2112413c3a887530bd617a4253851f20c63ffc59d409ba48a004c008800f00d2253c3b389591986258460f895b189a31144da8ddd13522654390867111e619340fb82e11cee2634119894b11d608142fc833707a60f4404d8709260519c639080690c962654035802d00624bfa093d305218101a6008800f002626d46ee89a9248a049c4e68afb1332435c4d689a5085201a44a8806d8b0223546f04069935214144da899500d601a403687b90ee619c44d083b705ee0e4c3c887931c8a1a2c363857d17fe2d444dc46718f720f543384afb824e2734008800f002637744d49245132a045406f81c515f60ce4079811b103a2f9c61989510f721dd43d9854d0ac930ce2c08fdc95f70efc1ea90691341049e008800f002637744d489951bf6254457d8773024e24ac6b9833906760efc1028937001e004c00889b5038a037c2148c33197226749828649120a008427c8c7518be24742be87e50f2641b61c88f509867037c40e881f17ce22247508c331ea135ce0e280df136a49144ca80f3023620746228be7134a1d6c2148ea10bc6321e2be8fa2824f003c00880131bf6254457d87730eea26d46ee89a91326262c017802d0046435c09389ad134a04c42d5842901e641b45f1857d0afe160c46f88e3198a31144a188fb20f61e3c010868b09f2362439585df05be0b6436e81bd16812bee0078011002637ec4a889b51bba26a4017802d0f7e008490e89ad0a0a)) (q (ReplayFast.packedGroup 6 0x19c2fd8a2b1b9210d4296875f143e256c2148be71c0133564ae80f31436453451780ad0156019c6e3876312b625646228bd519aa178c2fc85fb146628ac6e484350b5614b43ce8da5143e1b3451b93271a2d335650d914d145e25740798dc70ec625645ea8cc312c222bc60f895b17ce14e40468a2b1b9216ac9978a1f0f3a1b3431c8cd508b94cc61be8794a65f03cc4e780a9014e02744c885050852150428d851f087a10fc068817121d604cc507811708e6127c31e8205043a284c4cc82369c0302a405385051c02147a6e3c0a9014e371a4aec95d2662287a993c68b0e912576997914d145e16ac59185450a921d4421e875f12ba4ccc10e932714254cce366863ea6631d7c4ac8cc317c54cbe8a68a2f00ce28ac6e485ab0ebe25744ad89590d9a3114661854520d61d4450f93271426191451b86d1146614b420d84351c3e2c02993c75f1b92256c62293270a593a5e1a58e96a64f28ac20d8e289b8f0d0409c8dc7141d4536515914d0afa22b49938a3ea6570ae43cf514d8b5628ac3af89591986258448c895b189a179405480a7229a283c995853101a24cc407981390682008c99753318ebe25646618dd70a914cbe6eb8cc317aa273c04e89910a82152430f91850a1a142c15d86eb18e21f440cd8800a29b1d7c4ac8cc30f3214e4044808d0b9e4cac8a68530a65b15d4513514d822a022c044808d229a289a995ca1f0a0a375c2a053298ae6289a993c5ab139e02744c8875f12b625644b18c3b18222f5447f8bd30efa36348508c710d561aa437690bd16814c96307875306394c8e2098680a64307dc679898ca63f192498ec3590ee54c6e34686609f2f2c047cb52f186764bc419c531984e61a1a98bc7db12754c56138838705a21a0a8cbc2af232d48ee5cf8cc3230a15042a486eb0ea2142c286923aa30b2e7c6619184839f0a3c18880611a5222544988605039e1abc2f98b38a6270bec59853118b7a055c2ba530f8ab614b2984c4bd030e01d2982c3b30f214c0e3c9878f076a310a97fce2710d247e430752e78c8a4b1e10d863a9b071aa46c1416ba01617642ed84ef02d62d0294acd070f0249fe2e992b8a4eb1e7c61a92f705622c22939c02b0052184a938c06112621aba931c60523f1497e3b08b671ab5489e9138574995703847db8cab1b254976507801700320054495525b89ee15fc4e0524b8f663d5c19f522d840a28ac3238a2f1436192451b922d02be1da4324806500ce1b2c3c989178f6201940318916a46319cc917c579144d48b634585e50d9a186c70989411b15483e05580a7049a1dbc124520d915a0d4c0e2876712ca1f948eacdcf07e5467616f8b40a2cf0ff48b350e38d161c943ca839107f1003e007920ca15b003c9075095801e475279ec00f1e793bbe0078eeea11f003c8715061801e423a7ebc00f20c13e1e00790949eff003c7bf4f7d801e3e1a048c00f01213d760078f5c9eef003c7be49d1801e2742047c00f011d0106007804093cf003c4f34093801e024a021c00f00853cfe0078f76808b003c02249df801e277a772c00f1dc93bee0078efa9d47003c79f4cf1801e33c2621c00f18852d260078b4896fb003c5be4075801e01d25a1c00f16852c5e0078b16968f003c5a3404f81be0714011898b024242b43f5804e990716ec513437f8af20dfc2bd4c3da45a364a39fc00f008601143ac8ea30c7a24149178901246224dc7eb87930e7e253c78e85610f7e1ee44aa892b0042253422384f9038a16ac63f8c3d0bbd1cfe00792311fae1e4c6418043008a1d64751863d120a24043458091007e1d7c4ad8c45173607ac8ce806f0e3e23cc126873f05dd46760078043008a1d64751863d120a1d7c4b08943126e320c34588cf18862c5c0108fdd12953f5e00792311906487429a8937008601143ac8ea30c7a24149178041119e3f5c0c18021162e03b44a58bab0ac225544a78b2196423c5a751d22f2462320c75185610ed2487492387929d4748c4751879319061a2c4678fd72339491e29a9245830603b27ebc6bf1bbe3f5a8cec00f126e253c3ac8043008a008432584f90c821d7c366919d12c13a8e007894f19061a2c3ac8043008a1cf43af802112c2250c49b864b09f23a8c320522fa462320c296921d897610d27eec6cf1b153f5e21a85349e3b003c78e4c83a462320c4724ed7853a0bba641c00f011e1e54641878f1dae233c7ee87b9129e1d7c4ad8c4d243a14d4911800f07660dec1da8fd6a4473b8421a521d87220bd48d4c0d1068e0c6a7eec00f011e024c3e285cf1e3b156c7bb4ed7801e023c0208045012648c43c787951b5a1efc1c8894d129e49fc4728c830b9e2eac4958ca386a64972641c57516ea301e0bd815c97e71b343204b2f852a09d24e6c00f0d9a1b5c4ef8904938b16d41e487a2938316ac2ec49bd8856108c59749b98b221e5478e8534936b2ec4225847d101126a62a384cf0a892696104907d0c35267607b85450326046a4ccc1f503de2cc228bc5050a3e07dc0118423063a0c843a982fb252a18343e882910fe900be2828894805b003c021804105ea0bdc43388ea804707c417c831c8027037c4d6401199062e82007c9b5002600440079245005a008c4cc835b06ae253c47981f70ece256c01789bd0bce49ac34a869912a249c462289b50c1e267428b80e1248e) (q (ReplayFast.packedGroup 6 0x1b2206ec0dd14551b262d3932881bb245c0af87590bc6019c6448a37174e28bc06e855b266e288c50d8f6d088e18042ff88cf0186247c364876f0c924bc248fc08d0116022406e806702be245c99b8f6d0c0217fc46780c524611b2605680ab0e921b3437b8619148619b648c89811b19037650f8a1b191228dc48b85e301ba28cc6b38de5173a288c4838bd5123e19b44ab8a3f0d2a3a5a336ca33174e28bc6448a3702be178c03280670d161b245b88a430dc21e7433084751a2103766448a370cda245c3b485e3015a02ac06e8d430e9503766448a370cda192450989170ed210a45d38a2f02be178c4e7809d13221b3437b87350cf2290c3c78a3f1d2e34442c086ab0d521e745aa8d6112fe288c756855f0a46429c06e8a0e99ab14147ed466d974e28bc6448a37122e178c3368a231bca14142238cd50d9a1bdc74985ab1485335605680ab0e921a2c35a8bff0b0228fa336cc89146e245c2f180ad0156157c5078cd50cda1d246a1c68b0d6a3a5c51f466d991228dc0af80ad01561b3437b866d0cf2290c3a78d110f7e28fc2c081c518d533565d38c89146e178c05680ab011602345198dbd1d2e28fc3df8b711b452e9e6448a37122e057c2f1808d00ce17e42fd86431466359c5d38cd5092636f452186cd0c1a241c5ea8d110f39335605680ab00ca019c6858d4a9913245c0af85e30156029c0328c891a8617e43008cd5145e08042ad8d551436287c305860f1d4e1a2c0fb8a3f14261e3c6a2c76d0ed2094a6a1ca331ace351266aca23145e322448b85e3139e0274032899100ce18042ff8201119e02bc50d9115088e33546a18a3f0d3e360c618860b0e3e07e40f8841d14261f4490787f5040a161c1d8861f1cba1e1a6a1c15f00ca018c3c787950f72290c1db8eb918fe16ac70a933499ab245c0af85e301160224046868b0ce6182c2148a1f0ac214d4822922e9913286c033815f122e350c99b8a1f121e2edc5fa872100ca10a466a8a0f0abe288c6f084f90b0211ac51f8447145e17e464486c71a9d3356033815f122e350c99b8a1f08522444437890f176e2fd44838b9f0116022404680df0a3e148c3aa85051446289c27c858108d6415c51f843d14264cec2fc8cd51ace0c7a99dc72102be01940338a2f267a28cc363868d26761e3a99eca2f122e019430085ff119e0804907820518ea043c5e68a42a66f445429a4d43921e2edc5fa8907173e245c2f180651eda17e43008a2f0402286c6a1855b0ac2288c507844709f2187c23882050092483c5094d4380c6286c0688a1f01e210a42af8d430a3d245e0af8067122e4cce50f91150a59393e5ac89731621245e48b815f0bc602345159333146e1efc3de8a3f1486286c2c093371c9e28bc5aa8d0114461a54519932f8c0217fc467845f265d39ce0e28e729c9f28fc51580ad0156019403385f90c8628cc3648dbd1c9e1d22999ca2b122e178c9998a1b0852182c5ac8973267628bc2fc8a33229a3ae452187b9147e1604738533b8bc63a5c8a68a3f0dae1ee452153399d721e7299bc08b0112023403385a70b56288c2a985551a22105451384930aea180406488cea66728ac48b815f01160224046869f0d1a28fc51987b90bf218042ff8a43145e233c75c933318fe24644c08e7d142e4cd42d38b5b144d4cd630085ff119e1d640458089011a1e8c1df8a2702b63aec2bc5333887a375c511932f821e155a993c15b0af138a634792ee982f3b542c0893f182239c248bc15f00ca019c60b8e29147e1e3c36385ff122e26c450f49179456305c51b815f1c5228fc3c7868b122e290c75c85e31436453627c84290e5647fc3054e29922e290c60b8a371d7228ac0af85e300ce1a7c44d8a2f0bf217ec5198435143614b427c8a1f0e5647fc6974c179456245c521877102be178c05680ab00ce31643248a2f1426286c88a852d143e10a460b8a3f1d2e1a2c35586a90e961b346b08e289d1738543cf4d618b02286c3248a13120e243c5ea8b9f17ea363486e86190a463e542208d60982f245c5218c59145e286c0af85e30f1e3a2c3458df30c1610f4223890714462f5460b49178ee2057c2f18067122e28dc62c8a2f1456286c88a852d143e10a48a68a3f0f1e2dc434587351446182c3d78505120e169c95bccc31a1945362f18e611d2f16046804e61815a02ac34586951cc1364647f8e16922f28ac48b8a3f0eea3a5c6c85115882210d274bc69f0bc607dc3068e0196b225cc587491782be1e4c3c780650e42019c363866d122d371e62288de9a9b104490e4cd580ca17f410085f9011609dc6e48a2b1702178c1c880ab014e019c66a8a3f0f261e5434586c70f7e1cf451d834724d635345094cd58eb20e440458089011a0e7c50b838d02b6289a615c2f9222925765ea8c2a8a7b25746e3853d0a1614343aa8751229a28bc66a8a2b0ebe25645ea8dc90b56256c6228a1b17ce25844578cc31c02287c3d0879d057a066c62692b7098e1b742358a37083619142978a1301a23a5a95bc9cf013a264458488010f9a205c0f890f10c1e0d3420d802301a214ba6e3d14d145e28ac3af895917aa16ac4ad8dc71436257466187a10f3a0af4366819b189a273c04e8991256e1504400843d087e190410e8f4714261f441a581f701620bec18e4e0181e610a47004dc792ba03cc50d914d145e) (ReplayFast.packedGroup 6 0xaec58453378e3a1a0a99ac205043a284c0248df6a6671e840cd8544a65f0eb42c58780884b1624212851aa33b0b648ce532d8d4e0b7c396532987aa3092941c50517d54a060798132908702b405586fd108549969328447247622a2918c1df071d48be06f8120a4530eac353896ca17f134c85f4c2d99862f5461651c5939e02741e383c9161146361e386ed0f3d32fe024834f197d429e1fe85469fb71a7c67e4c9d80c223d2467c0cd193a0c1c4674f39898a134c3954eb9891e15ca74ec2750d1138ae71583f09c1f0b841fc4df5811602240468a269b7b00740764d8f88ea15ca68ac0dd19071d7c4ac8bd5121b39f46c746c9942e076618081cf81ba1d6a081c0dd078a363a06ec90d143e28ac50d84290d92037451d8103145e17e451981cf147e22b42f189cf013a26446418a3703b21d9c4ad895912c631145ea88ff1ad2182c34586991b5a290c7db8b818f421e7469483c707924a920ecc1d9020628bc5c080dd147637d41a98101141d320e06e8a3b121a287c5158a1b020628bc2fc8a330bc61a3468a43ef87de3622364c067011a040c51785f90bf6124c0e78a3f115a1b220eccc83141e040c51785f91eda07645158d67121a287c06e8a3b0bc61d8c4ad8c451b7907660818a2f03b22e026b8c68d1b85320e48680dd022a15a2081c1cf147e22b406e8a3b1c1e1d7c4b1896511fe1f9475c8a431e721a2c3ca8dad072228dc0818a0f038a0d4c39441039d3a037451d8a2b0ebe256c62281cf147e22b475c8a431e721a2c6d68a3719ba18042ff88cf1ae218540458089011a320c08147298e52177a79cca2b01ba28ec4868a1f0ebe256c62285e31a453ae606e8a3b121a287c3af895917aa383c99c896311fe3edc50d8a2b01ba28ec4868a1f1d3a1d7c4b188ff12b6311470781cf0bc602744c88b9d1a2e40c46b3828f0cae409a74ecd711456037451d8615121a287c0e78a3f115a178c046875f12b6311450d8e3f1a2e10a42ab868b0f2a04241c880dd1476243450f875f12b62f9c5078e5d869a471406f8ca69c1f169c6b88a2b01ba28ec30a890d143e178c046875f12b6311450d8b9d1c1e38fe20a845e9c1f15642a98e9d1acd35c651580dd1476243450f85e3139e02744c88a230a0a1d7c4ad896112b231145f388af1232330c5d88a1b173a345c21484471a1a0a3c6f0851f0c32187c2a3928d02e20aec9404cff85160fc24dac7f51a521f4445a89b493731a2c392879507220fc2486c067222a243211fc33f047e0ce248fc75f16ce183a486c0890116023451381cf147e22b429a8a2b0a5a35c430085ff119e039c50780dd14760d343af89650fca256c62680c50eb215e4339867f13721e5417b8391142e0e3c1df8f50839f037451d875f12b630440e7467582b60e320e7ce3300ce073c999890d0cea14440458089011a289c71f8574921b037451d891f141e0d4c4864bf98d2a1832486c91f141e073c2988a1f0b02037451d890d14461414707490d81ba28ec5fc8675039e154c20a85550a62287c2c0808b01120234608890d119e0324996491f8cea02a40e78531143e160406e8a3b014e04ec099834101e604045c08a2f0ec6256c608891f1446154c20a88cf121b18044868a2a923f037451d85051bae4a0a0ecc0a9014e0d040808130839f19d406e8a3b011602240468a2b19fe17e430085ff119e1d7c057895b182231340ec8341123e287c72e81cf1446040c50780df144e2d6c50b82f7073e0c6a081c10324c139762c48d618d521df20e7c0dd14761d7c4ad8be7189a30448f38d6101c214144e7809d1322073c4de8e5c839f038462285e3139e02744c8860b0c1e1a7c0e74d618a0a273c04e89910046364c28f858b0b1248a248fc08d0116022467f8601123e17fc46786751ac1397606e8a3b0ebe256c62285e31b7b2e7450d41d99456037451d85f9145e1d7c4b08919183e256c6268c4512ca17fc30088cf015e195c33a87590bc6022c03282011b7a1aa43558e5d1426089c1a589d703ee183c4d2841b1cf207642118a1f0a6a030c19d41d9932202743fa89cf03b2081c3e84e79989a30441d88f39064107664e7809d13221fd469487d110a60be413081d89cbb28bc46785e30156029c0468249040a286c22f861f088e288c6f2c10f0ab136f606e8a3b0bf228bc3af89611232256c6088c450bfe180446780af0cea178c4e780ab014e02740458089132202343be8dc30c161c7c0fc81f10836128c5098249040a187c1fe8b391a52162c50f8d61944e14d4062857499ff28ac06e8a3b0bc633fa33ac0dd1476178c6b08a2b0cea17e467fca331ace1a546e1467581ba28ec67f8a431456169c3bc80ad015628bc44d875f146e256c4ac8c4518222f543ce87a1192a1b343708a330cea368e3e0874a8ceb0efc3ac85e3139e02744c8868b0cea1df43bf860b0c1a0e440b9828d09460e1c7e28a169ac3286c06e8a3b19fe290c29e8a230bc602346b0895b188a247c2968a1f1456345c34a8a330bf24cba6b0c0dd1a9f1d7c51d4d1d8ebe160468e4d4b8a5a350e29a8d1181ce159a67fccff01ba348451d4cff9436247c6958581143e14b429a80dd1476288c3af896112321d642f18567025e039c0928b81145e111c6664c8982d22e9e8c684fa92af1a7c67f491f8822019c21a49178d1e39e2364c08b0112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25946268c3f0fca047c0798d2d067e0efc1ea83f307ee285c1c8839905c228fc51b87bb0f2534b6180898d142d083e1a989cf1322083c5e3830107f6285c1c9876312b6259462687e523b64b6c96c887d9aa60832107c0ad14860d4c50d82050c2a273c04e8991038a1d9c4ad896112c625946228c4d128622bc61f88ff0fca35c419f80f30236047c6ab80d31b8a0ae41078841108a20fc5e28ef110ba21f4702819f079e021c1c98d3309a6133c26283f91a5a11ac17190f9167d381604e89910bbe448c23487f503f2183a6e2d13b0d9135c61df83d52276285a69ac5e71ae1342e3768c838f3e0ae461949b192b61794622860a8a7f384c766453d803a26c2117ce150f450766794851a8207394c3cf40ad820602b47ca815f1446320c0e740ad83b2040c36680dd015a02ac2d5822f141e286c29f8a131b8a2dbc50f8a371a6a28bc3218d0b0c721d2451f843d0d1614f269ac5ab139e02744c892648a7f286c08181d90d9a02b405580a71bb20d6451786d70bca111c51b86491a6a1d2412881eb0d16081429f860c9b8b040c50d822f141e07142d5853903b2057c3668799139e02744c88a1326a60d3c0248b6f146e371451784472476206c4548121239611ba6e2c15f01ba02b4055808b01120234321874d0c721174206801d1bd6044c29683df0eda0ce25b7c049069e071417084f90bbe23ec47e884b1046250c11d90570c123622117c799020608bc5178dd926a92c762b091828a7b16ac28285810a823c8c3be422f82060d6c2d581d90dae3a3c51b8a3f045e287c2c08e04845f02a405385610eee04ec09c8a1b0c92034407983a9088e284c2a4834303ee237c6268320820728ec1178a230a7a040c08a8566820708bc51185ab1476040c517875f12c623fc0ec86eb0dda1b5c4ac8cc316de2c742ef8bd51b8a375e1e48c709b8b273c04e88010fb6205c462928b21e12c764e7809d16392dbe3af896311fe256466189cf013a448c58ec1c5037a200440b8dd721e108be51d8103145e1d7c4b188ff12b631142f28b6f141e07147c9860b045e128c7cf422f9476040c517875f12ca1f945b78a0f06a607144ad8c451f262e6c6968963187e076437686eb0dae273c04e8991163a16c43cd80870ffa0fdc1f988631a520b8c0b7822e963b28ec0818a2f0ebe25943f28b6f141e0d4c0e2895b188a3e4c5cd8d2d12b22f540ec86ed0dd6273c04e8991163a37146944b1d820628bc2f28a3b0ebe256c6228f930c162dbc507835312c623fc61f81d90dda1bac36b89cf013a40ac58e81c50bbe3f54934502b94761d7c4ac8bd526693e4e51d8103145e1d7c4b188ff16de283c0e2835312ca1f944ac8bd503b21b5c51b86ed0dd61b843668799139e02b4055809d0d1632b43a587c10ef2345435889291b8b4cd43fe4d1585160a441fc4cad894e12842f04b6f83b2040c51786e10dae28ec0848d1516de32b268ac1091476040c517875f12c623fc4ad8c4503b21bb437585e5013a26442ae8a1b143e374468b9359051e1e6c8e28fb720622cfa656c75f12b6313462285e50152029c04e8991026604e406883571316284c0fb926b17920c8425283a70752409a081ca3b03b21b343cc875f12c2307c6e28a23195a2dbc08186df0dd228dc51993490c8a40ac50941039b8a288c51d8cad16de1d7c4b287e512c623fc61f895917aa25844578c1f139e027408187a1186a169c2d8808710c6405c2aa8a0f01e6071408f8a1b07ee0fcc02491e905130a241714cad9b8a288c51d81d90ebe258c47f895917aa258460f89cf013a264450d8cad141e04242ae8a1f1a2a4d641df879b078a0f247db8a1706020ce419f834106ae081450982db03ee3e4c1f48232a6b310a43af895917aa256c5f38c45139e02744c8935925aa148c28f85830ea21e8461a8b9d0b620a3c803535988521d7c4ac8bd512b631144e780a9014e02744c880d102620d5c50981f701b2247c04d85eb0f4230d43e885b11001345651d81d90d9a1d7c4b08c1f0f321b7c51b8d150c8a284c1a8902b83ee41f2656ca3b1b8a286c0ec86cd0ebe25943f2896311fe30fc4ac8bd512c222bc60f8799038a0d4c8f48a371a2a191450980490242047c058933521ca40ac1e38caca1cb16bc8725335a53a1b22815c9cf013a40aa8f4c1c503b21b3406e89cf013a264436e86df09f24cd42ef85e10c8216c43cd843d16120fdc1f9928d23d138de0b98b3e9b8b28ec0ec86cd0ebe258c47f8959198616ac29e8dc5146e1b7436f8e3714354d5e3f5804c9c6f28dc29c80dd139e027427c85670bbe04540de8801102e43c421e86390c82087432a4dc5947614f40ec86cd0f32345432293549a2b28ec05680ab0e924d243458a331ace3712641ce3700c60c041828a1701da0f148348d3f143d30ce2f2861a83b3040c0ec490d868a30ca0eccc83145e076451185ab0f4625fc6628e13230e286a0eccd15147614e47ca890d130a1f940ec913d142d320e06e9357142637646418a3aa6af08a43cc9355839e4d4e1808005142d243606e890ca6a31a8c694534f92fe33148354e8f8dae28dc3df8e8ea69b1ad43ca4e598da239646af534b8826117a9a4c0ad01561d343a486b50f814d1e3df93458d6a1e3a9a1c6df0e614d0647b85de818f031c3ad533f877e2d3a99ec16d07e54cee8d7897ea673) (ReplayFast.packedGroup 6 0x4c42b080ee811302b4521809d147622b4364875f12b631143dd8a3700ce283c06e80a9014e022c044808d025604ec66e8a270eb62f1c75a848f06fd04ae51d83470ebe256c62680dd01a21d6c17a8dec813b28ec3af895b189a027450b8067141e0d5c4c68a12813b0d0451d80ad148622b4364875f12b2330c4b08919183e256c6268be7188a1eec51b8067141e273c04e808b01122644046835706020f5450981f705c239dc1198a33040a0cfc0798123021204ac5118a270506287c8c5850520d6145c2a385a70b5a03643db8707145e17944d282072421112622486188d8b1b1402546c9915a1b2439087c68d9328fc3648a3b068e0ea46b381f7143618243b389650fca2584457895b18221aa43558067013a26443c08f330ff22cfc43187eb1aaa012c6524d6794761d9c4ad8c4d18221aa43558067013a264473c831906421e043ec82fb0b02353e40880e2919f09cc34146c994761d7c4ad8c1113ee1b22456ca3b115a28fc4678d4587524a12697c3a9240241520eccbe7188a0762456c8ad01ba019403187931bd60eda695c215066d14f66228c4d23f5083e02580d91e3d019e29e8a3f0752083c29e8a3f119e43b403348cf815a290c34f8e61146d14f6107806716b225843af8a3b122222b43c78793068a0e4443788cf03ee14f450948cf81ba33dc18c453d841e02b429e8a42841f019c5ac8961015a290c10787b91a9d083e0338b5912e625840568a43147e1d7c51d87bd018f2c4451b4067841e28bc2f280ad148603740338a371a8a28fc06388cf0f7a28ec3af8dc312b625943458695189a1f9451986f70d020d4c51f808b01120194031808d077a0ea45d083191ae2285c17a87b7144e15c41c448cf947e02b45218e610c19031e0568a4300ce28dc6a28a3f018e071406e809d1322359c3ad81f703f207c41a283a91bea35bc2be85850b0e2cfc42f8d551112221c4348c111a5e0fec46785751a56169c6628a232172286a6b7c3a90dee339c4ba897711fe1f941f983bf200a176a6b3c067146e02b45218d45147e39843de8a3b0ebe25943f2895b18220d4c35486ab038a02744c881f707523ccc6914d5587e60fe415782e29a470fcc1fc8b3f055e217c17140c79a8a28fc51980c70d2a15f40af8cfd1475031e6a28a3f14661a54063820f145e17946914d45818e019c51b820f145e17940568a43115a379c3dd878f0d16348e305841b1c09031e06388ad1436287c0338a37015a290c063820f145e179468b868b1b59031e50f8067146e083c51785e5015a290c51f80c70f7a398469140c7943e16040338a37041e04540568a4301ba02744c8808d14761d7c4ad896317ce304447f88e114661bdc68e868b0d561aa43408dff0b4e4cbc59f88c325ae10a49a585691bc2154c5114067841e28bc2f280c7147e1a7c305841b186207ac39080670f8e057c0fb8a131a8a14b450f8e971435351605580a71a89019e0338a3b018e28fc0e2835314361d7c4b188ff0d3e02b452184f91ace481a033c20f145e17940638a3f0d3e182c61881eb022a057c38f81f903e2284c033820506b21dd46aa8a1b1446360c20e84470c3e24546088c4d1a5f273c04e8991068a0ea48ed8f331661031e0568a43115a031c51d87b90f1e1a2c1078a2f015a290c38f8b9b142614f60f583591a5d019e0318067241e286c2148a1f0a6214f40764d2f8156029c3b98775245a0922063c3530ebe25943f288ad1ade031c0e290e2818f34bc1078a2f0bca182c20d88ad022a03740318535018e03b26b7cd2f0a22083c517875f12c224644a185e51866186482c8d6f0e3e182c395872d1aa60ff427c82ad085a20fe44c883f041935be1078a2f0ebe25844a190591232179430c8c3312ca1f944b188ff187e256c62688ad139e02744c8868b0d461e541c891db25b6071439492d91ea2133c0cf91ed100248448148d569a5f287c1078a2f0ebe256c6268be70bca273c04e899101be008c50d8d1708523a8435086a31add210e2c0869f03b1083e50d820f108628dc6978a3b1b8a37645094e058a5a3db429a4dc9885216044ab4dc5838a13e404e8991069e01241708b6f0472213c60f884b187e2edc44589410242415c238896722e21ccc398816f084e0a4415e91ec9a5f02b45218dc5108628dc27c8dc9038a0d4c3b3896312ca23fc3f285df0b4e34bc345868d14661c1c3db83bf23a934be4218a3709f207141a9876712c623fc2ef85a7015a290c6e2896112861cac36687b7077e1ccc16c8ecb142617844b287e5115e03740328067043a190421e920d251a34bc3634dc5908628dc3ae84f9015a290c51f869f0f8e07141a9876712c2258c4a188ff0e56359e6e985de908702b452180dd0dfa210c0358a12908702b4521884314760d4c3b38961183e083c024919890871ef44214d538bd6072c30646f3a62e1bca697c7331486195c30a809d1322071416f85df0bc2169c79c87b70de60efc49a8e3707e5083e50d8dc9015a290c1078a3b1bb2284c0e2834f0092354c36686fd0e0e28dc51984f905c2179c39889411c4e207c4258d2f024208ec50f80d11ace14c26a9ca1b041e28ec6ec8a13009202b4521820501ba190431d843d0c8628dc27c8b6f08e2169c4118b2b128228fc34f8eca841f286c1078049015a290c1a982051b9207143b3895b12c6)) (q (ReplayFast.packedGroup 6 0x1d9c620811ca7b720944bb4bb586aa01245da53d989ae11729ebc22507b60cda9eac7110e2642a29e9c6fb05d21d220eec1e103ba09329e8c5051b994a9637492a4a3274a648c9527d8a0a49f43af53cf9dba1ec438190a8a79b087419d53cb8e861cf415353c98aea15cc0a993c7890e01d288dc3a9111225c44bf92bd07e62c3c682828b24ea05b488d53c587e2315418c4f3b87663cea9e1c3590eed4f066c48efd13ed4efe1ed935e9c4b1b847128d84a77b0b848b84fcd8c763f3431e53bb84de005a581c5ed16054ee638987b0a76f17b49cd53b58f2a4ece1da93b1876601d29d7c3b31dc94eb63dd9302a7570f5406e87b7067e0d5c7ab47dd8bce358c34a87dc99eb1e7c61a8cf499ff0a4467f4287851a0a1a9d4c267070d4e9e3d887b30596139c00a53a587064daa984c6f90df60052031c06326114c0e0319302801f018c00750ad80c642b284ac06321293cf60318f3c9ddf018c777504380c6410a830c06320c13e1e0318f869eff018c7bf4f7d80c63df27bbc0631eed005e0318016802b018c00a401980c60062772c0631dc93b9e0318ee69df7018c77d4ea380c63a8a6efc0631bbd33c60318cf09887018c6214b4980c62d225c9c06317252df60318b7c80a3018c0284b8580c62e1203ac06300e92d0e0318b42962f018c58b4b4780c62d1a9d1c1f917360a4418c53a180c628fc00a8019002e011431f539f8d6a1a129cec0630b26163c03a539b85ee40f209fc7f5027e20025fcc5e717f14e661ab9002a72f0d148ed483180c600644184ecf80c616fc2e08ecea72b1f3459f82f91be94e4e34a8d00a7231ec47bd833ea71f12ec25e8534a71b44349c5d2e913ed4e262c088e0a70f018c58b8682a70b018c03a8b49090615ca82fc0630032417a7c4c063067618f47c4863aa70713849c0c57b179a15cc9bfc17d21853d060d98f40a6fb11142778470a6f7427c2a353798f46385461953778dae08bc63a53758b1e15e29b9c6870d020b2c13a50ef85be43ba9b8c063002e005400c88eaa6db1a049b68684a6df018c37b8f770d0a1ec49b6c60126d70b2413a53699232260436b8d8c8923137420984908917007c2458276a6cf191c31d5365821e0cfa9b1c095013211749b0c01d02254d7e38987b6a18706a4861535d83664d529adc42908d54d662f38d630d2a2384374860d1b0605cc1468b3f0b622c229aac1ab0ae94d4e27a842708d54d2690188531a514d0e07480cea66b1c0c3d7531b840a30ca98cc9711d5a37825d3c1af019d27062c085ab16aa14144bf897d13063ab46628c1111fe37846c985410efa1e044e0842b02de11343558ba6a2f31d343a384eb0d1645e42ec531789aa4412973c5051d0d4b5e0d98338a5630a4c176528d84aa198a945ce7d199e27da942c4291be549ae112863aa4d31b3492b5265912a25f43d252579c9a2382916c44724231b846f9520f93ee48366678f8e9ed3179c7b451f7891e11728f4c42923c3111c6f951df895e124a8ead2250ef9472e53f81f714bd47162bd857302fa05728ccc06f0b49438e542869f14fd430e064815c940f281c5644c4988523122854c063002a4252839c5e50c1540ae4868a529667141c0f88b3289ff09b41c344ab895615ec2b9817d096a1692255c4d5095613fa814c3bb0af615cc0be84b90b49407e8618e2ea02b07147048d18a00b086419b441f81be0d1420f4fff83060ef27fcc359071e077c1134fcb87b63f2a7ebc5c30e1a1eba7e5c70f0f613e9e2828447085213e484f8d0c9f430b4438c4f9f80c6005c00c801512a13e5660b8ad29f271f947a84f89835e2e127c0cab5157629941d4869f06863b427bdc2cf147d3db67028a4c947f018c51f4f6b80c617147c48017002a010c020833e9e531d447d34f278a0a3e8278fc22900053b361a490a89b67195c7b549fb8d3236ca38bc30513f51c56031817900e9168638a80990e2d16762ce80710b4134062f28d00933300a44cc49bd805226f275ac03d2421000e3cc80029d2f00ec80a4e8f869649aa4f9c41113e539e64db901e9cc3179c98d4e378686495a702c345256137d61a18ffe9bdb139c7bd4d9f8bda367a6f3c70125cd376601e91de9b8b17f47c04d718c024c626b7c707216d359e1ff91f696330c0458c40cb850a032a6a8c2c720e52cbe26e934a83b7076c5974d2d8bf2478266ec063002e005400c8904824f03240934ca580c6005400c801713bd3186538821d15c12f1e07380ce9487018c6304a3f802e3f5a51dcaaf15f22f8c55f4a3785c2313444389669467209446d4a2f92b22f546cd4a2b866e0efc3cf4a2399ae363250fc8cb1611286e2d5844708d646144544a17860e1d6a509c1bd1aa1283e63389c0939f4bdc0b549a581a60c724c8d197268522b641c85728d933c9c395437f80920d3c11d41cf89f21b3c72b8f1682bf46147fc412b9e4e3f2a06ec30107aa0cda063c549175a31c2056c01b01d9018e0318a2a81571b6c88e40a9873e27aa053c5af192902762be8ce6811b14b429a855d01d9022e2b0808986ba1dda033c3090eb501962f28e9680c7073c044815f00ce283c05580a700ca018c1ad830106060c141db820101160ccc1248a131a5a21a44b8808d1f761e4c50f90c9147d023604480ad14861ee43de80c7147d022e0448067141e02a405380630272) (ReplayFast.packedGroup 6 0x546e5418a7f150e497c5425519896613f2a8bd01b0ae554560ff82a6aa2715e40ad94ff9e7e3d724f1d4ff13c5544600a8020a9ff0c04a7f8436aa1f180c6f5550d87021d6aa85c041129e010c4a5890100420cec1a0925ea9d3006421b49e3a9d20eeca6a83df07762c4c2bc8019002a278c21c548b95b22bac2f3948aaa132b6c5588aed153e2be457985e71b91541e22393d0aa0b301c3ca550382f6430aa80cee10f2953a61dd94e90af1534606294d0a3e3106c8f89474a9ff10443ad54fd92e627daa74c09529d153ee064811329a204eaa5bd48929ee1e844bf897d1c4e30446ac8a0b296d356656c8aeb1ab22bc2a7cca0b0efd53de56d8ab1153e2be45728f7500c953d644d8aee9edf3dbc57c54f39512263453954e9886e10ec00e89e29b4353a46d0935d29bd47c650594f123e21e82a78cadb15e6393c7b754e99b424d74a748016a9df152c22e54ed953a2bac5718abf16422bc2a70ca0b29c22b62a75c77f073e29faa74d4e90c02536aa74c095003e006ca2c94e782ba01c421a54e584da07a2a71c3d707b2005aa70caeb0d1a2bc2a6fc3d1002d53763d0879f29261b5ca4a54db85a20b2434154d990e632c2649cc9315ed535e3f293bca9ab06cc0d58576a9a70f741ed8016a9a305e40ae54cf800a2a22a66c005150d368604b8da1003e006c21a807102ba489a6c3cac115ca361c54f54c995b2532457854cb85ee32c2a64cd5b15d5531e78b89131da905fe09b813902fe03baa62c5ed0c35530e540913b14a55306542906914ad52fe5558505157552f655485ed154d52ee53d850514f152e657c8aeb1c4a2b8aa5bc60b0efa52862c08aa49b4716fc2bb4da1a942007c20d8da3086a01cc25684b3162615cc2dc84e70b4e35c491383770f2a0c1c50b81e31b4152167138e13296a52ca6d0c6432912192404c83bf05da1d2c3b5833b01e652143d0897f1c4e384ca5994b5153a2afc5758da115c552d6a4494aea9672b4c55a8ad1152652c62238d9ea95f183c6d994ad83ee29b2a42ca9f15f22b0457284471ede371c2a44da3a44e0ddc3ca94a1077e106c1ea94850b4e137c6b88b671b46191466c8c929b47489c1bb948529420f5426c84e71b4552ae3af8ae915ae3da457a4da38f2a026400f8da300e610d2649cae915ae2b8457a8e45192636ca5b3caf715f21d7c5b38f6ea953529c3cf54a5a9125294a53891f21cf439c57454a795a61b8456854a58f3e25fc7138c3b0c1e1d7c56b54a3923e2b626d1c2ed1b4552861838b6d244e0ddc3ca83d5083652142d385b909be35c4a4f9491953a5244578549fa912282c908949d234e25fc7138e130c162b4c55a8ad11e2e2a4aa4eca9f15da2b947b791ff1da948465058af315be2b9c56a8abb291a4842a42c01f290a15caa4dcaf90b562afaa4cd4951136525e2d58ab4a92b16ac55b549395e616ac55d549195f22afc5758ae3291f4da478b548d95be111c54c548b95e22be455f8aeb15b21a343058c931b3552267408ad30bda2b42a43d487158128be517875ea90f4c34558548588fe10d2a41c5ab157952065738a6f15aa49b4577547f8da2396aa3ec7c50f1d51ee10a81e8a8f3179c48f54778bfa285aa3acaf115f22bac8d18ad8a8e72ad455d8d5b157151c61bb8794a8df0ed403a49cd939a1b5c3688d2d120951b61a0833aa0f741ec480546b80ea121c7bb5469835e06a41c754678b2634fa8fac68d0bce47d2a32c4470a0a11ac5db88bea8c707dc1a18236a89b5134619546186120e3a0ddc1bb0bb6067408f545f84121b9430d53f9802e4fe280fc5ed203d51762148c4517ce35a4a2dcb9d166743142918b330a35516691388390af147268e48534a8af489c2bc88390a69515637c86fb2151514e6f08ab2a8a305642ba544f868e341e6838b10a89b2f443b2544b85fe2242086c10d0ab151260e181c522e5511e3f5804aa88b22041e75205a40a3622a21c6550c7d50fe2e2943ea88319041aa8bcca87f170c51f543d82020d7aa1dc30506061cfaa1cd143011d50de73b868d121150d654784f90ece2f3c7fa4f41835a0c041c78f41052e09daa19ca5b1ec22bc274fc57d1d3d501e2e285c328620894a038759060650343205407844a0cfca0385511b8950c61828015044a4d92a17c39f13ee46ec1b6542d8606023aa15c15919b950a63828992a84f0e7c792542590c63552a11c1c507522c446aa542184320cfaa0fc1f1167150761ed83dd0031506e29989ff01d9506610c833c824b14d4092852ca82f0d5ca0954099bca1714a04541587ba042c19f541387ba5046082833ca81f123c340540d88b20112a05c11127a950266f285c30029501e86b833f26ca4f541aa94010081435e1ee90d6a80b0d5c0298132a7f7116c77383d107a64f9a85ad0b527f5500e7bd863ca803116432053ff821e0d529fec2c30e954fee0d984e705a24fe600a8019129942d627381b305a2005a0dfc1bf21694fde385870921514fd637f870121514fce3a68745053e0bb29f8c83b0fe94fbe2e281110c6e15629f6c48f26e54a3694683869e030b8478053eb88b2116c00a8044a7d3006400a801712a94f9e9d08ca50c4e15629f2c22520c215629f1c7c70f654f862be9090a7bf1c143819094a7bb0944127829b05dd31065498a9d1ac62a5a1aac5fd0bf6010208ec3550092))) (q (q (ReplayFast.packedGroup 6 0x226c55355d7aa2e5164adc8530abab138441c55b3a18656caadad51728b214c42e094d0ab673accad9505bab6a416aae9c87306d157461cf8370ab970d0419e55c38c024eec341505baad2416aa8ec60104d21a1a82dd5c320b6572c21a807100e612b421b95a90af257348948f7100364c2434282750a620264174951cab8b05340ab95c500e950f619f8337287a0102ae5d5cb20b55726ae48f9eab9f155c3ad810f0c020102ae6c5732b7215e2ae5d01b0ca21bd470655c3aad2570aae4c01520be4dc441895c792020e6482955c5a076023aae1c38120b61bdc80d84350d021a142bc807100e61d646a890c3067d570655f8ae31a1a2a72adfcb3922fd56f655c95a318e156eea2c82832b7306b4a6855b78896150282dd05b2b6b5684a808434ab671d6c314833ea4db089419f5095802a425451f833ea0b756a482d838124d9447e2dc85bd0aae1c5c854911f1e7d49b62d3841b203610d421b8b6700e212549ba8f71218606b4066926d0c8a56cc2dc94212b3d56cea9594890ebe256c4b08959187631144578bd521a61e843ce94a7123e182c014828f2a3e36cc4fc8a8315722b748508bd31f893dbe56d8aed15f23dbc58288e0ab632a1c56b8ae914e22bd42f395af8d2a4c82ad6ca7f1506472c2f3860eab570f1453f55a9a03610d425c8572ab4f0f1454455a58dc239f2649ca87078a324aad1c3c5150556862c88ceaaae316fc2e09570ab3f00540ae556796b22584a7e875f150d416e1c0959f203610d421b807109724dd482d9566ab3f1bf480d8435086e1ec43db807100e64dd43a185c10b7e0574759801b002a09e4169959d8c521d6aacdc1f728f15666acc86d70da22b72acccadf0dc22b9aac8d1ef2b22155a95dc3d106024aeaaa9d54f2aa62a945558d5b1551554eaa794732aa64a0c5748d5b15dd557656b8ae90bce5572acbc3d70b7e0062ab5c26b0d0d0e061c0956b2b2b10446f54e6795b62bcc7338af8ab2716ac55c55918b7242a2ac7c75b06120c1c79f5081a1022ad2aabc7590c02555aa2ad0a928aa1234342558d802e5492ac5c5bf0e1a3d0aac4c5bb0aa5561e1c1857aab0b007cabd8ded03660062ac1c56b0d02139c38e55818a4a33aaabfcd8d14f555f601f8248aab70e64aad8d04aaf7007424794d4aaf3385c53b4c17951e2ae455b8c17157555de5578505157d55ce4b8896b18762f543af879f15ed4ff622f809709ae4ff2ab6caeb153a2afc5718f1715e13a1653c800315610e061c08e852ada06cc2b5954d2ad62c0427380189e9309a400b86011e91557e0d781ab011e0c14067555ba3760daaaabc0cf011d53a625c94e89d0b55ccaaf81b32aae0e0425c91b52ab614942ab91151d0955d68da855727ea445432053fd87be1f0416893fca95300145418a7f15121a54a54555faaea55ccaaf83dea9d3406ca748434aaeb0e0404c883929d255aaab9c381097255b40d985bf07b6006421a55719f3e3b3c00c8017002a252c480869519c63d8aab7c5e30c825222ab6c3812ad6007420794d4aad70e04ab4c4b90869559e6d4815caacb0c0c1828092aac7557466d8f97a9c23e5aab0cad7150e2ba457a869529fa2d646d9555f812e06ac41c857aaabb2b5c57a895715dd556e1c09559897210eaaabc5cf2aab02641ef5553954a4a0c56b554f921e2d645fa89610ebe2ab46f08abca9d30074a6acda10af552a6a44877d12e225ac7138bd51ede182ca544f97988a30443be8d589b4305f40d5815c870353a4a6a8f972a2e553c1c08da126ba551c2d383bf203655442bc86cd09ce42d41c180190d0e24dcaa485e30bf233743d2897f1c2632d478e93e8aa9f0f447cb54e987aa3e5aa6acf97070236841dd94d5264e15ccaa7955109ce53a2aa8c685070615e2aa7c2d116020242aa4c0152a913d2e7a580149f2f55449ae83df07024d74aa88b150032545c3d68f972a9e10d2aa8c38105a23e5caa654f595ae2bdc57a94f515c1553e039936caa9b0b447c5936caa9325342d39548aa97385472255498f42335c4a75547802a137c993554596b6488c2b9554395da2be45588a9f15e6305c572554185ee50baa13ca8b284e2be2a73c55529ce154aa9fca810dae2a12a13caed284e2bcaa9eca8705ee0db2a9dc0e907720a9c03a5539800629eaa9bcaed153e2bcc5608ae5088e14142f686cf1d2554d657b8ae915362af45708e45088e54c670a8d9e846308c44cb5077868e41da858c2f7216154be17b83470bda36fa4f1c005151522b62d3952e8703278c4568da128b2056c911857306ee1e541c09530aa671f043a5864aaa630f54a98875b08223c747ae55318b4e0efca97c41b2955488e41c840f012522b69ae88ad0f2a51640bd815d003a488aa4ecaf9293a2bcaa96ca9315a6408c56a4c47953e29745798a751ede13e46239056aa572b5c5748af5153648b655e8ae10d2a48b2a94c69512d954962dc8019002a3cfaa55cb670f4225fc7138c3b2955539e08791f188aa0112456d4e726ba0efc1ef88ad2a4a47c2a93c55b06b21dd28f8c5a723e154964f1935d29ce0f7c16882c3115a0264a8c85cf0e961f0469f94d128b122b604c88acaa47103422e55218192044a936c005150629fc5448a8714be1a54936551f95d61b84571551daa321d2c3b487c0a9cf51640d595170b7e0f6c00c801529cd) (ReplayFast.packedGroup 6 0x59d42b8953525fa169c99b838f04d609c403a81832d2248b4aa35691929e2414010894d2b961b5c625533786120de40489336ad1715c45b156758af20df43435535860e59d2916c1b1019d42f62e0830902b64afcaa347d3ad221c84a8596932d160724a4483bb0702106cad485a7208e15e489490bd0ef25a6c1148435086e12543ca90ad07220df439b87432d3e005c26085b9245a5a945008a3915d22b84a9a83c707921f4c71256a5a9121d7c4ad896112b2259462288af12322f5461487e521a652cc48f860b051e1e7450fc2bd2d461b844fc86b10792287ab51c9f5068e0f243fe8e7910ba5a860e18d54a45b2bdc1a3922cad3f084c169522d8ec225943f289591986258448c8a9f15ca28244e585a71582361c77590b91a1a4b6405e887ca17b0eecad490472252169ca8596932d160c1c0e4838108365a841c3826d002e16e45b394ab17a248b43af90bd2d3d48b65748a9b245a2b5a85ed4890ebe256c4b0895912c63114457891917aa23fc86994b30f3a182c48f8db3057a1aac3bd802913f22ae485e8a96ad4310d403983bb2b52411c2bc815307795a7e4ad896112b230ec60888af1232330c3bf90d329661a5435589f915ba26ec55c8a971dd642e4686917f017a2ce2b4ecadb15da59bc57c569baa161942b4cc5051fa1091610a8337048a07a2b4bd5990f395a5610a95dead275a441dd968b07025a4c6d6960b02a60c1c20d95710e0a09b41c383bd05ce0b4c0f1875aad270e04aed5691aa16192ab47cae915ea59bc56b568baa160eec1c095450b4e411c993894f120a252cae5968b07760e04aa29047264e572cb478091083636b4ab8568faa8a411c993894f1296240420d925f00415a362b98575095a054c03a568bac662532ae5c0410086572ab44c159071d4dce7a2838126e61c1c783845caa17542c1dd96878bf237aaa85c3bb2a16406c322932728ee5a1a8e8cb090a1a4742b43c41b2b35542e1dd8381086e51640ac815b2a1651dcb434f159b4a1b4478a5687883655142d39686aa17106caed85bb0b7e548ca8585fd002e1c4caf7550b8122542c39f9570ad0f2404010894b23462532b42c3b30f295a0e0898338ad0358e4458956cab37253c48088f32b36252a11ec23d05a559fe0fb8a72acfb2bd456b8ae9075259ba87bd0f7100159ee57886d115f131de63b89a6acf35914555567787523c92b39d673004159d6139838e97a32bd457c8ae3157e2bac54e875f0bda2f42b39cb21129559c62c08aa8acdf36cc5828d62acdb0b043a555e7929e0244049808f2bcd59ae6858b409e031b3c78054e5a9ca005ab34c6f728d5599e340907b0e390eee1dd8437203610d425c96650ede406c03884b92c820e0419c90c326e9527e00296252c4e29fc52f86d1286d172e04c85caa9335274a4892112932527a13ac2750d095996ae68530acc70244049808f1ccd598644d8a7eacbf089419b565dabd24bc2b24d64914e9596ea468abaaa6f54dc5585659ab9a516441c9655812e534272ad07b25fa3952b29c3bb0702595480d8435086e01c425c96412b9a1d6c29886252ca559561c083bb2caa10dab2bc6790eb5595680d84352b5201c425c93750b8216fcae68f712b3e14c46d4870f2ca71da43d8565195aa2634537564f95a22634535564d8ed61ec2b25ca632c931a7c71b4be18bca07dc5f0898c97d329dc5448a8114f22a145f48a7aac8f590c55355f5abea2afab22c58115e1590e2c08ae2ac8315e48948eb2a41b483468250bda17a05aa7c8ca8915f22afc53985ab1f2158fe543963d9a0a333c73e563bab123c1c272845eac732b8c55f8af11cfe2a72b1bcd052ad950eea1d875aac6b2a0c5758a6d23022952b19c6e11895048e19b8123067d2f463708bd1196958c61e28a76ac5f1e84b15d62b2b4558b651f90a9067958ae370961aac53138c22f562780062a12b12c0031505588e0648040ac432edc4a3561f950e0f14a9a561d9512160453c561b878a2a02b06ca8314ee2a04b068a84ac2b06c4b0a5619a9062bdab0bc1a90ab158560d48576a13b4274558557f9cfa55fa0bbc1771d654bf624692fca5f7123497d56138b5629eab08d3711f1e4fe2b07cf7b0679583678b8a7aac1715d42bc85bf107158261b8960786d6065c0a1560586d221c4454428b8e620a2c395560394963fec53156019c1e29aaaffc37106da0ad412f55fd94ca383c55d4be989f2111c9868be908d557eeafa8d04a1331f6484c55f9954e2a846868a8c9bdf37bc83555f781be337aafac581154157ce66f817117d557c61708a68abdf32946e289deabdb1d6c11f95eb8c0257a60618040abb32a94aec8aaea0f71a0416586869ccf005483d4de395b6378c733507b9f3e337400b907b27f1579e6718ec8abcb1c3c7c555e384320b4a764c0151d915786ae18090ab6740ec0484ec99f3e337400b89011d92008282dcabf155e308452d43bba0b656cc1dd864aabbf07f40f4552182ae023aa16c30528590eee7a285f90776406c21a95a90d024dd4038870b035a567a9b9d3731e214eee81d8074a6e717e47a289950b821e9c6b78683058e32921ddc5f91e8a33ac21c83bb00e61a1c89493bb26e5425684a8219066e0cfc1ab9520abbb1c4c10d8640abb71edcaea8572ab67416c1c095692a2e51640d684350c9601c4ad955d99556)) (q (ReplayFast.packedGroup 6 0x5774ab843339b3a0d8c2c8852508722fa4208840d097215f445685bd0b4e106c2ab81090eb60cccaba91a12ac122b65f483630b22367421c8411081a0fec2d3857d083622b4ab887051f221d6a8d0c75f12b630446828dff14b53e4617a82a922425584a44875f12b625844b18c11112a22bc48c88ff1a0a434c4e38a0515d62afc56c8a9d15c6528c2ed85d90a1a07c465b8eeb031e131c5854cfda9c22d9ca3a8cfd234136761c083631abb15b49ce8d5986024822675d20112e12fa61b184b9087610e41b1856b082241ec97d80190b822c0436685a70afa164427fc4ff15ea1f2c57c44ff9a0a25c44b58c3b17aa1d7c3ce8af688730d8c1c083bb09fe568425c84390ada56049ce8c9324120c2420d8be899270c1c133838e97d30244ab894fe89ff0d8c1c083bb060215b41c7826b273a33aa1b1c4ff003a103c2088be906c615ca5f4c7950af244a43ad837b180d0d8e27f840f08221c74649801d070236745f48362988f357c5394be9ac163dc403885bb0b8216fc21d95b50ac21da43b78f572c1e1ec21b1cd9d1aba13fc20784110e3a324c1c08363188e10ec03896412cda527ca844365a9c2578c57843638b4e106c6239539291651fc323950929125664b4b92111ab22fa476494b712fa0d8c1b287ff171e3e42a9cc5b90b7a0062623c40f003a311aa3fd4e113c60014a9c96252c4e51fc53b569b8ab65642ad6c4e70e35311e20d85792b9a575c7b894670ac256b4a4f8c46aceb2a745578a7315b23b3452d566d86b24012af1caeb153a2abcb3a8ad8ab5b191ca4c5567a9c225fc4be8e271822521456c8ad52cee2b4aa42cf63209e29b26aecc931aba13fc20784110e3a367464986490c86169c00e841b290a10ec0388f712c1653dca8cd62f000a25fc71395aca90b0e0427f840f1926104438e8d9d0c8619242d3841b290a156c3b4822f295716fc2e087b10e0a0062a42c4ff081e104438e8d9d2bad08beb49822f290a25fcb17512580e2449283cc5bf1c020062117caeb153a2b8c55f95a70dc208bc65b4f9195262a9455a950715a1324e27f840f192615ca7b4c91920f13aae7558a8715ea2ba456b94830d2a483a755c75f1f22256c4ac8c4517aa56f475594ab1ed2525aa82caeb14aa33a4ad18f509d5756ac7b495a6992713fc207801d1b3a324c2bc91292a0922b620d8b67115a56acad395a30bce1a54ab3860a992713fc20783812252324c2df80191d561f1c9dc864a9d57324c2df84ff081e44a400c801f08221c746ce801d0af23dc40378279081a0e043828eab29e30ba4af14eaba2421942649c4ff081e3674208871d1926106c2d3947529c253c48d0875f12b625646228c1117aa1dfc3d08ce91ec656aa649c4ff1b3a103c89484110e3a15e400e8f7100de103464986450f823aac04c87012a3259b43204c938b4e106cb49969119255a4e5458af907325a72b48ccd72c5f58bc3ce568d8e264482b45c68d2ceb179c368914cacb707dc53151a195d22b5c577868d23414ec63ca84332761579e5e2820ca5fb4bf454b5513883e294aa87caa9083e2952a85d5dd0ca94ea616082a6a3432ba456b8aef23423d8a9b9d4a70f952c8e54b8b2325fb2aa456e8ab9245b14146864eab80320bb43e94d9dab2a13fa3e9c4d909ce1d2a38ed12925fa41ec00c44ffab5213fc3e9871d07760e0482393270af20dec755878f0f721da43b5875b1b3a53fa811cab515aa2b6c9b494b29ecb1a34b2d4ec995ba2bb454b8ab915ce56649b48cb49d570eec27f87d3208e15e40a98f4d086938063de8edc9ab35224b4e95990f3a25fc4be8e27182253e46ac4d9d83c60cda27fc7d30e3a0eec1c0879509fe5514b468307275113fe20d9047264e44a46ce85bf0b76380418384ff002d38064a5895112aa3aac010868f1c023d92755c6430f7a240449b89050f621a5422386cd1be536766ce8eab208e4c9c20d894b12a200844a6868f1eca311449b893f204536766ce8eab860e0e1c0f38dea9b3b190ca8747d3aa2e367438e83bb07025a4c3e983b507661e3c03a87b90ed212b4a8947d387020eecb4987d31b3a0e4420d8eab26e642f4482802112a224042f2869f21da182a755c38107765a4c80d93272cea17e4b314d9d87760e043ca8d9d279209ac5944d9d87020eec7858d9d217a010c020968b0af259a47554d9d9b3a0e041dd8f0b20364c9c2bc96630bf23aae75586869b3b0e041dd8f0b0fa71c741dd901b264e240432488f30c86241420d81f71792241c5ea80930122010402195a90b4e44a421a807300e20e046ce471d8fa6542c1dd8381083656a4b4996912d3648b475d93270af244a44a7809101260df4ae587610d0a256c38e8c450f4e1e3c764522d883659d425693b32d2648b485e95e6ad37542cb48838107761f4cad4969308365a6c75d8795264e579ab4dd50b2d220e041dd87d32b525a4c20d92fd2d364c9cb3386810f4e1e5caf3569b8fa6542cb488381077656a4b49841b0ae21e541c483092bcd5a461c083bb0fa656a4b4985a72d2210d425693270af2253c1be95cb0d0a1b3437b8c4b12995a4e6b885712a693aee3ac85711d755a46ad485a70fa60eec1c08f0b086a01c403984ad264e44a44a780430082024404995cb0ec225645ea8d9d9b3a59a63ac833e9b3b59a4a358d9d27f13c2e1838f0aa45b) (q (ReplayFast.packedGroup 6 0x13247f79164ad6f1b843e556b5899e14ec203844ead670e9c1f9502d8dd640b2b58c1f717f1363e3ff8c1111c2363c5c556af9a6e2b42b56c0f3023d5aae56f8d8515cd5aa654086e115052d966728b651a655a9e73e8a78ad4b2a546c58adead3b2b9c7f8872aad2724944c0566d82020102b33c5ef0c31594e79c84cf1282384c6cf563f801a20cab1bc68b161d3a96ac0939d03c9067643a897f06d61e7c12a8ea4832706740c95633873e0bdc1b5562b87523192b07c0051501064e0c9811e980705c40b68c02abc722dc88855b5827a54f233bc6770719568614c8386ab27250c76a5591a73a489aac0d39d0ae955d6775906b154d55a6aae8a9caac7124c993555d8b022a32aa3d54716b546868d08b12aa5b16fc99a552b953a111c55f54df87a6537aa8cc94b2c662412614cbd5185252547229592a9ff0c1c1c782d302b2005a33ac3090ce952de180838ca95b123c20c868109ca599a62dcc5b0f3d52ae2ba857302a6120c03a4d8f8afa363aa54c15b16b648241c4857b273a061c25785a49063005441852798df649e2a4ecb2f0ab1498600c90a924c1522e24686f90d0145d61d79174a8ff0f4400a49cf8f421e7415e857d273a1e042ed827d139d4bee37687fca49b48249ce41ed83da0be41038804a3431224049519989120062811c07323313f6e2a981090ad13dbe6908af887771f4442b438199ae39121b1cc2d1cf1099e2bd815b04ce098c022845516cd069e5708d9f15d104ce1b184b9045e0eec0d3843b0b26406c1c0857b2046430c09987b30f6e1dac9264eabac42415a099c22f0776191c0298363097210ec2c9901b034e15ec81190c30a56149421a801d02ba068409991150eb60bd409e91b523de1644321857d1d562c0459b86cd04aa4684a4d949d1b6e522a755c6430c8e51fa67ec97112e6389c4a194852a590eee1b184b925f60e040d383bb0f664bcc3e34b67803205642bd43bb86c60eec2c8955889ff2a7c8ab8af2877708bc0d38363097215f48da902307760074207857b02fa430c0ae8c0516ce13fc5804b67897246d4207857b02fa430c00e815d180a15f420d8b6719fa19147554cfdaac61d4c3a8955d1ede33f4a49949723ea3f6c5754df99c4e23ea14acae114e237e456b422f852a08baa51c5ab15412dce5b98226a93305f42bd549190e64ea61c98370a4231c643db51bbac7e2bda649d0c30ab12f4627c8a8c916353143108447152d0a560d38363097215f41c0841b0a4a164c295939d0b222f4464987b325e61edc3b586cd236a47bc8119653003a103c208857b0eb6193c09e90c302ba0bd404b809503421c6409a8b3700a209541498295049208148dd8abf153a2b8c56c8e7b116258e28ddd21127522b7c54083a923764aaa9d4cc3307d62452908ca7f1a0a46ee8dd95d0a0470d8c25c91151bd5324e5e881a706c612e48da91ef275216442c9857d0836324c1dd801d081e10442bd815d012e599ca4494912422255c8114c9397a2069c1b184b9236a47bc9d485910702106ca4c939d192609ac59b53a997a2069c1b184b9236a47bc32491150b2215f420d94a31bd65a4ca54962b2751528e5e8901b034e0d8c25c91b523de192488a84350b224e742be8b012ad61b349d4548baafe522aa4ec78112d62f54438957f06e22a2a9d4d4cf13c63414667957e97a32f441b181a707024ea42c893e2a7530e045e881a725e54cde2f6861e992716449ce8c930eb21804904815b2cc5324eab5826b0ade12346499209266e0e2a5e8c3630a4a069c25c8bd1236a154a5e8c3630b224e742be841b275252747b78bd11a4254aaa4ec411081e2c04ab584ff8d9a13faa45c399151513fe27f96190ebe256c4ac8c1117aa3414abf8af8a75355a41b14333852e1a1a0d3c1a7045f55641b141a786c616442928333034e16ec11784b9236a44542ab875b0f864ea2a3aca6f15e22b545428a5703ee0d2400853a9864e1dd20d3c36309724bec0d34ec99d922b4a99dca63155250dc5524d5994ee29e47058a80834f0d8c25c843b034e16fca9185c106c612e46ac8435222a5a3400c4f9796de296a6acc22f034e0d8c9ce85c10b7e0e042b6856b0afa106c6ac965300325794a7094890b4e3e5c47c89152c6e25c4713860b1526385c56a41a786c612e40d392fb8b2210ea7c8d49f13c53b26a5688d2834f0d8c25c843b06c608bc199939d1f223b2432381a72b2a51fa0d3c363273a3e441998ec90c8e014c208852b0a4a08bc2d3857d16022cdc97d86cd04d6173c0d881a7026646868d08af315b62a7c53a8b6f14b94686abf897d1306304447f91a1153a385c57851a18efa48348714ec986c64e7411785a70afa106c7af91a129125244a4e8ec92b32495c811d02315a13e461b1856d07023e428d0c3630ad62c04342826b07753e461dd8c9324120c247ae4d9d852e0b4a117c33306c615ac2d384b90afa0e0420d86490c8610d48da9115087614942c88be9045e16f4ac8907b1bd654647b74be98f7a52aa117c363066612e421d85910c92445432185a708362fa46f5822e97d30d8c19984b908764e7432484350c86169c5808b370d9a09ac4f180052afe29dc53d933b15012dce16393a8915b0ecc5b9433386c612e4199843a887336dc3ce433397d210e4208840d06c615f420d85910666192c32a85a719fa) (ReplayFast.packedGroup 6 0x28044e18c83885217942d785b12dee16040328c830d5625c47138ead28b5320e2f291e7265e34a43fe86ed28f624544be8c82a8f710a46228be728b535ae291851b01c235aa97dc5af0b620e8cb6e8d2925f61e7a9acc26b0cea07f44a740d78ca208a406b948926b228a44f88ad1294e2a4ca3d8ad2a6b3035ca44865104524d645028a3d15c62bac54e951f28f71d7c9e3c95b12c225643ff891917aa36146cf8e450572133c6ec8441033e200445b8bc51a920744106535981ae4d643af43a18d560e843bf535992b22f544b0891912b6304468e8a3113f226ec56e929f2dd534766088c450b4e1a546c792730dc21b9c51689f526b22a52671cce328f50916049849281af169c122868b0d723a8c06b969515b2347455240d7848a3a8c35c868b01ae169c9e39695a73a56042b981792b87406c29a53c78ebe256c6228c1128f61df44fb961c848b035c2d382451d7e4f1cb4a939d2b865602b4ad3c727f9570e2b9848700ea05340a8826912014ff63af895b18222b64a508d04a78f091409980d70cae169c32882290e424ff49e389c7140a2b8c54e8aaf151217946e8875f12b62564622947b051e0bdc0f8892d112240cc25389290d614ff69ce95810ae6121c38a8534a78f1d7c06b82451d7e169c4ad8c111a0a15f4b0e93c712b22f544b0891912b630449d28269031616bc1d185810b0a2a9c4f28a1d134e342c3fe93eda3ce34a29e3c5750ae605449e342698c02522c1348016a61357cc3fc4ebf803e17fc9f642698df6570a122c0d70cae1c8413e8245136628a456c8a7f0ebe256c60883a31a0a27dc2c29270848b01bc09980d70b4e194475f8ae3293617943af896112b224645ea8ddb048a254408783050ab24ff411f42458c0209a481d948b0d9a1bec3cf8f9f077e50b41224ddb8bfe123c20c8ddb1eed3afe2d380d7261204cc3288ebf0aea5a540628534ad2b3ae4175806f2e1a0ee40fe526f933e277450a926f15014c2606b85a70ca2408c75c82eb00de01ccb4a93092e195a5630082692076522c37d8017285a5a52984c5750ae6055c24693092dd95c568198928ae1b023c0ae857483fb07f413482a6925b271c5028ae3153a2abc2f284291ba21d7c5f581f112b6258428485070fa240cc5f381d9115e24b43f485230d62037cb86570f809611cab68c5ff091e25a206bc5a701ae1a2c35c96f10ebe256c6228c11296e572ea3d8ad8a96f1a2cb68547b95c62a74557842920e5035e2d3971301ae2b643af895b182234142be8b5b0aea15cca3d8900a953121c6b8531b890e061403a40d78b4e5c4c32880d726362b8c3af895b182234142be8b5b0aea15cc482947b82b21234b87531b8b4e5bc4135947b0b4e5bc4175807304fa5c4c98d815b061252a42bd848d0f8213f43a583d326114c6e01a8883119a25442d785b10ebe256c4b0895918224a7c48c8bd524df3cccb3540d78ebe256c6228be7182249bc32885a70ebe256c6228be71822258448c931b01ae4f229d2c58112a5035e3af896112321794b65895b188a32144ac8bd518222f9c2d39713296e09cc13897150b4a121c2bd815b274a254c49b88cd12a2572c2d785b11ba2342c8f381f101ad5c560c281530afa15ec2468ba72bbf34144a84ba7861252a45d38014a96f1d7c4b089190bca5b2c4ad8c45190a169cb8994b72bbe1692a5bc153030e52dab89c5ff091e522c93c8b66addb13f4a9955df890e35c434286f90df615ec0ad81591f3e2334b76531ba0463ae45ad931b24df2a545538ae32c8610a428d878124de148a98dc26b2e221804183903b2bbe1b3498d571192a243244a9547b8c0207f4183947aae1f180493c8016ae1b012c2508472ae170a9c33a81eb03fa374449b57098bb22cfc26185dd91861772b83cae115d21b8451c89c31fde1e7470a81a6ab0f0c04ac396ff281e1be437d88312e0b05649049580a81f3df44a785ff281d561e1e983d11062123437c95870d095c0e0ad8309295230741c797018b7a09c400a4f7d8c020c1c7be56ff861252a26e5c869223523160308b3f118a372ab7ec6eb089a18626e5cb0909f6372ab7dc205066d5be61e983d11061177658484fb037a1772b7bc6a92d7a35f65828d7cadeb443cb79cb0523cd5bc69ce93c8addf15f49ce878104d60e444c756ed92b625844ac8c11253e24645ea96eba3ce342cb6956e985fe3ad2b73c0a101460fdab72d3b326995b8e00a905eadc3130c30c4c898afa2d2428e85db0bb209f4644546fa8563ceca3756df992a3f143d056dd87463f12b66c8c109f550ae1c4838702a65b3298ac6b52d8a09ac1d98b370cea2414300830729164c54a15838cadb70efc1e28a7906023cecb6256d992c623fc4ad8c45038a32b42f0849d20e55b5e83e879f055e0ae411956d581e6046a4b7c5ff12dd5b4e2d785b116123ccc59f56d18efa15f49e456cf894e182ab66c26b00e94cf64b287e512b630441d6933d0f014a7e6088c450d524a7c83956cb807a00ec30f56c9800a29fab63c6b52d8a09ac1d98b370cea240430083071e16522c93c838d0356005ab62cb4927915b0e1e3879ead83121c25f56bf80c22cfc4628b0909f64bdc2ef4e1f8836387c11756bd88561aa430556bba07e070c2f056b9899645927f7c79d12fa1ffc608897f1c4e495c5fc8db31ac62e2c251828d02e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a5456e875f12b6256461d8c4518222f545e98d830f962e02496c4252912335c3ce87a1192a1b843768a3113f226ec54b875f12b630ec60896bf0f971aac6e1828d0efd1096a8f87ca8743035c49689c3140228e45708ad715362bd42f28ec312662a1c2128abd088e3e3c4bf897d1c4e33147098c1110e634746c191870a920e841d186ed167e2c240ca94ca884b24b44998a871536035c57a8ae115ae17947618a391402270c21285110cae14e47c7897f12fa389c60888731a3a360c1d083a30ff21f6442d882d05ee532cb198897017e050c28780810016097a695c3031a5534766228c111b063472937c57d241924ce49686511536035c57a8ae115ae17947618a391402270c212893312fe25f47138cc51c26304470f8d832d2a49bc9608abd230e343485c86ed0a1a3ccc8f387f51a521f443fe81c90316253caa385cb16b54b06212892d15c22b5c2f2893312fe384c7138e1f2d2a4b04b81894f2dbe273a960c651084a24b457a893312fa30445708ad70bca25fc7098e271c3e5a5493792c10df21bec41881b328a14b061df8651084a24b457a893312fa30445708ad70bca25fc7098e271c3e5a5493794e5129e056c5ad9311264e3074aa4848709fa0ba4b1b9532a4df15f49ce87810d720bac1c89358926724b421280d70f3a1e8436683bf139e056c18496ff2e0648242e5939d2a8e24cc0d88bc71e6b159c29649cf9efa503c4a786b91d46123c9ce920a925b035c496875f12b22f543d095ab125a2b6406b8a93084a1d7c4ac8bd50f420efc568879d0dda1b344ad8c1113e228a44d9896311fe273c64a8cc3189a30ec9378ab51a1a5afc3aa83a9068e3cd4587526f9efa5c0c9608900925b335c49680d70ebe258c47f8ed312c224644ad8c11188a1e8432b961b2b4e179464296cb192a4a7caf191e7079249ba496ccd7084a035c4968ae30bca1d7c4ad8961188a246470f969526855b7ea9a87352dbb056413454e58c0209cc5c883071efe1a0c246806f0d165bc45cd85bd03d6290ca7253438f3a1e8436683bf1efa25440ad83092dfe5c0c90483890b964e74aa381b126860ef2b4ac48f1bb6054c2c98578925b24b421280d70ca208a4390879d0f420af43af895b12c225644b189651876304448c8cc311fe1f9476996952dba26dc55b91e720162f4c8bf83a9068e0f2459f88132d46217c268942321e15a563ce86cd0f420efc60896951efa5c0cb6e8905258317fc2478eb9258254e2b6ec7a10f3a30447698c45057a179464296cb192a479cb5fd17f07921ff2b4ad39d0d725bbaa5bc0a5013e28842238470926708bc80d920b1d4524b654e8a9501ae1c843af895b12b2304494f8bd523ce3ccc4d18a1913c232543ce86ed0ebe3174b5f44258cae035c21289c3140228e45708ad715362bd455685e51d8624b446f897d0f3a1e84366893326133e3c5434ce3843228fa499c3bf155a2bd454d8065245a1a2c55e9703281d24b621485e5188a30445ce96bd23ce4cbc0f88d290fea22d4819847d112a0bec3e8840b8882102a212c65701ae19441148721084a4c249fe8657084a179449989c7140a2a745578ce31512374414782f70ebe07c4496895b094e2254b8a86b09267179432b89331d8652dc4f28a1d134e29e43af95e385ee0e7c4ad895918223134439929f17aa34141d087a122223f1442a817102ce0c7cac3c1f12bfd52de2f284291ba21d7c014895b12c225646228be718224a7c45789191a2e434cb6586ab2ae524ce4d189e1143229dc546875f12b62564608929f17aa0e8499796de884b28b44db8a9515a22a9c571875f12b625844ac8c4517ce30444578bd523ce4cbc3ce87a1057a109469489330dde1344263935a884b360c3a88424a6134c245498ad9154a1d7c4ad895918222f54661879d0f421b341df8f7d245a2ad4b8189010bfe123c4b486810d1209c4a9c94b6a613195c11487210bca561c4e38a05147a2a745578ce3085237440fc81f1125a129c3588929125e40cc98455878bca1d7c4ad896112b2258c61d8c4518224a7c48c8bd511fe321468596cb192a1e847698bd323ce4c2aa12c08702da5092ab9d32f03e234a481988912ac30c4428f54d98ebe25645ea945bac361e82086c10d14fd34761d096dc83833e3c53c410d99ae3e3a06bc0d7140228e45708ad715362bd42f2810d15d21a5437081c1150e55844fb8427083a25c44b9896b1c2624945ea81a70cc21e7c26795e308f50706574826f15c21b842f28a9b147228044e183611a3a24544be81a71b0a1e7c26782b9033e021c3fe885b038109beb7989fa83831a5490187dd0cc60ec44918d291c4e360a086c0d715ea169c328945b2b0e2a1c17b810d273a560475c8573027a121c2468075029a0544418894f0df60ba4137969f04d20efc345942e821b2a1c56b8ae10bca194454d8a391402270c13e806f0d720bac09985af0b6253644b88e271c26360c6ed810d0b0e55ca086c97110d225d42d885af2c3209f417b839f15c228e450089c30b4e55cc32f90191e5a036c0e0805106820c7c40181eb027a09242bd8c1d0432085451f8b2f021a253aa6cc5af150e0bdc51c8a011386169c682857d0b0a15d4b6e92fb027a53644be55878b4e5bc435c9586aae734a47e287fd0dda55ca6b0c5851ac1516e06b8aad15ea2a6c56b8ae11472) (ReplayFast.packedGroup 6 0x3c343d08c95152e2aa45418b8122211ce63af895917aa258448c895b0ffe52241b0873914522b44a538a9315a61e7ca6286191e1a16bc15c84411bb224a642a88b72406352239cc96311fe25645ea89611232256c622850f190a5b2c1d08ed31e1a2a5c554903128f5143e6228a2d13ea26dc54a8add154e10966b4947a8743256c6228961123225645ea8c852d9607041d08aa9143a10921d0c96112325b2c4ad8c45190a22bc21490d317d61d541d044258dc24f1a1d0cbe70852148ca3d80df1a3a07f627987eb2e1d070650c8a97151a39146cf8d850b5616bc2d88d6905721f6c3fe8d29114e113cb5a84232be5043606b87790e42195c35a8133074204345708ad7153617940e08425150e07f4287897f12fa260c4c28e1310e623fc3f28739155a1e54770878f0a6a0f148588737030604f403a8ddb227a40ec4a78a592bd20c145e347399c4e10a45ce860b051e28044e182f703e2225c819892920621ac2287c425261107f62c881fd1559109635a813306f24c2c35a837927690706328810d15362b5c1d080d70a1e2ab40e08a8703fa4c244be88730aea04f41e290b083fb10a451c89c30cae1de4390857d169209f47c7897f12fa260c75681d911fe148c81885db02d2409a0e0c4252d8904361d080d70ca207f40e0810d0d6a04cc1bc96e500e201cc24396c1264e35c439c89010bfe51aa1bccb490ad615b496041c1a51e07041bc94d883834a3c35a81330bca07043ca878f0a6a1d0439b81830ebe25844ac891917aa376cb608075052e1a0c3ac87a1077e57b20e0d3110ebe25645ea909703814c4694783798ebe25645ea86b502661e743d086cd077e0de4a37930b890e12fc3a0878e86f31d6434183790f294a3e35a8b490b2215ac2b6875f12b625844ac8963188a24645ea88ff25821e743d086cd12d2586c2f18c852d964a3a960c3b304d655ac3ac838c83fb0e8406b865103fa1d7c4ac8bd52d8e3e3c53f41fd83fa1d7c4ac8bd5262a516a0fec50f03f94aa61888cde83fb1d7c4ac8bd50f4207f4b6d90978ebe25645ea87a10f3a1bb464a896311fe17944b089192d96256c6228c851f1e29dc68b8dd1051e425a0fec5e503f94a3e5a4827d0f3a1e8464a86ed2c623e3c84bced314f240c47db930a87430e84a4183a115ae2b8406b85a70d6a194484b8eb90aea15cc2438b2f268a1cdcae28269129e03242ac50979536169c2878aad085228044e1857d169216c42128a87251e0f142f2879f12fe25f47138ead1c2621cc30785230a3630cc05b87550a0e072c3ea831701c220b484b528f8b4e2d242878aad153616c42d7827d0afa17942148a391402270c11487210f361bb43fb8087161220b442d886305c64aa443a8e271d5a183c947851aa5531094543827d1536143c55684291402270c32b82f7072634741b5888704be001c8d2c39321620fd40e181429a3b311444a928f0c1d109617586b52e260ecc9ac43a181ae19441d0875f12b621cc5688d1d0b4e5b1c53f95ab084934762d396c714fe1d7c4b287e512b22f5468e8fefab561e7a68ecb4904fa16c42d789f1145208a4390879b0dda021c43182e311470e4c1a383f08743169c1d0850f8d6a04cc2c885750ae61e5475c878f0a6a121c39b87152b8a0ecca6843a18d6a04cc45194950a1e0e8267ac5ab151d0e863af895b188a32142f2895917aa258448c88af0b4e3fbc1d0879f0c3230cca5b96db057237446ec81f91a39143e35a81330b56143a451c5a7114616442ba852d0a6a24ce2ae904491471d7c4b088af0a724aa44fa89b7152a2a9c21485af12661d442f48cdf17d617449ad8453234a228a499c5b10b5e10a42d39315150226dc4fa8a2d0ebe25645ea895b10e62f9c62286b50e42374468b828f19ea1e7c888903f126533d64fa8a2d0b4e195c366879b19ea0aa415b92c11d7215d42b98487091a571466e52c18afa2fac2918755062e0daa954c5a70bca1d7c4b089192d96256c6228c8512b22f5445785390742143c7f7879f0c3230cc0cf82b92db6133c2148dd11a2e434c0e5828f161242ac81f8bea9fdf169c3af83a10bca07f44b089192d96256c6228c85115e21cc3cd84d30dda16c47f784291ba2345c869828f1a3a2c227f7c575027a42c453c4d1da07e2e02287c75f0742169c2f281fd12c22464b65895b188a32144ac8bd5115e15f42cb8ddb0a1e1e7c30c8c33033e0ae426796db085237448698beb03964aa2287cb490afa1d7c4b188ff0d6a195c36684d30dda40ec2d8850f1263029405085e08a1f2d2413e857d0bca1d7c4b089192d96256c62288af12b21de439087f70fb62c244988b8114f2254c05782f71122143c20e84410c1611ac27986b0970317943af896112325b2c4ad8c45190a10a46e88933a51e2faa1d0c5a70bca07f44b089192d96256c43989590cae28645468a770b5e16c41d082f7112210943cd83cb0c321f6c45396b4884b15d409e90b0874329dc4ac8bd516920e84b18879e874309f42d885af143217944b089192d96256c6228c8512b21de439086ed0fb62c24453893105ee2244b5a90ab18f2072c6a9860f094a1ac20fec6b52e265b141d982eb04d607f4b85867512a5035e06b83a1084a2b5cb838af4925b05b46aa47cb9346286454b86e10f3a3fbca9844258742035c9b98425291224b451689f5136e)) (q (ReplayFast.packedGroup 6 0x9f43af895b1bbf517454f4d6d8d6a3dbc5a48d6d0e6e1e426edc08d15b6377c4b88ddb07722be41c88d6315da3e2cb7886b92e2643a45ad85752dba2532874d2a715f13e2e57c839115623e2c874868b0b021e1a874caf90722358c5768eb916b625341398b7504d2425e0ac83d3071d3e2e57c8391254d376e6ef8971111221d40468af915b62bdc4e58a411bb63e2c545839913ee358c35486ab212e14442ba813d074634a43fa8b3f10a6203c42f834720a60bdc632942321d257fa84bc08d15b62be46ef8971151627dc35586a915ca179457b8a09139629045588a9f085237443af895b12b22f9cab95035800e0bf40e696089fdf0dc41e181429f1702346ef89711bb62be47b78f75161d3dbe5ad8eb9129a09cc1838f0b071a06ac0a98ea304d1376e6ed8af69bbf0234654cca915ed376e2be8f6e9ae30c1c1c64d6d84d65c4c81d86751299324e1c0860e857f0afc3a54a1f81ae245239cc2c90711143e17b8890884b11d42bb43a184c60e1a117c59119e207069a2878f1886377c0bd9456834f042421e8556821b3a8c37d8f8a81af311462690351129023606b810d291202345708a9b15d21b840d385910382169c786897f130a384c3f28cb5157a16f41338a87074208bca2c873d1b52301c67843a18a5a157489e8a5884cf1644981873d02661e542968535076a157407682139c06019a0e0c0d7034e1644086808d0ca215d42b98eef20362cbc39e853502f20704649961e838316442ba8535018a1e54296857302b20ecc9d98377208a52ac23f8125025e253c41882130679069e086808d15d22b843708a9b15ae28e450089c329122ab421481c10b4e3c347128ec312fe25f47138ead1c261ffc6b48b9d1ec6069c0e586990882099c1c08a8684cf28e450089c306c235ac2c192dc838304340468a9b15ae2ab42148ae915c228e450089c329120704543826712fe25f47138d69173a0e847b14267ab4a2a1a0e0c65101ae043404681c115362b5c556842915d22b843708a391402270ca44836104ce3c34712897f12fa389c75687ff1ad22e747b181cb0d3215cc6b584750b064d243354267955a2a6c0e08ad708522ba457086e1147228044e194892c3216bc2d8857308ea2cbc2128e45294a25fc4be81f91c261ffc1338d850cd640fc1598b08884b0efc18093990ad2154a0e0caad15d22a6c56b8ae1147228044e1857d169209f413383bf084a0f1454381c10ada16e42de88ad10611096a418b551579099ea448e4512fe25f47138424838316549d98b49077e0c049cc9209070e15a42b782670aa5023608680d70ca202342d393730382169cb4841c18b4e52243bc82290e42143c2c893030e7a04cc3ca853507224ecc06884950ebe256c4ac896312ca31145ea88ff0fca0704769873915ba27ec3d0879d078e1b9cb5147398ebe258c47f8ed312ca1f944ac8bd512c224644ad8c4d188a3214b6583472392008c4c582fb0f421e7464a83c9078e287c584917720e5143ea44875f0b4e1c844ad8959188a2f540e0850f145a27d44db8add154e35a468b87a10f3a1a6437486e71ae251ea287c5a712b22f540e0896311fe258448c895b188a1de47868c852d9628c45548dd11a2e0a3c818873883832a547868a96811b043406b86510a1e02340e08ad315a21d7c4ac8bd5170356ac72241c186c21d7c5698a93294e2b44514948912b625844ac87ff12322f546c28d9f1e1a391415c84cf0882376442a88b70ae6352423a9203050a1982046c65101ae0434287808d03822e042ba95170ae614d43af8b2f02f225648618bd52c5e1564a4a4b8195022b7454a89b713ea28b4a448aa71ba21d7c4ad8c451ad2345c1d0c69907030bdc0f8947b1ada22520e0c10d011a194406b850f291208a40e083810dc20e842ba95171dde14d43af873d02f253444b0895912ca1e54861935d12322f543f283912d9636147868205278e0cf405080a306820fe21d0c75f0dc225844ac88af12322f54b658b811e190e060e0810d011a194406b850f070215d4a8b85730a6a1d7c597817929a225648618bd5180a56f21c0d48904522aa46e8875f12b625646228bd51a2e0a3cb178aa9137628c43bc8721074107060868a97011a58c41c0408d8ca2035c086850f291208a45ad81c115ba02342ba85731dde056439e87370e861e541d993b306fa0ddc1a394ab08fe5464b4f8cdc9ae3160c1e48e78811b2a545ad8d710aea15cc0a9901b011a52526b8c9b713ea28b455384291ba21d7c4ad8961188a22bc6b48d170d3207c4a3d85830ba240fc69484730fd640cc5e3d5f70095070606b8651021a143c5ad81c10aea15cc77781590e7a1cdc3a1879507664ecc1be83770ebe52ac23f895917aa3c344a5969f002d1ce6358947b125e160c3fc41c181ae1944086850f16b6522411481c10aea15cc0a9901b0a5a14d4076875f0aba25844ac8cf5185222bc48c879b296e5b2c73d93c715710706114872103821d7c4b088af12325b2c39c86e117034f1c50e842921a51ce64ad8c45190a1de45188aa91ba2345c14783a18742160c2bf90268383268c4f08a970dc21d7c4ad896112b215cc62287ff123211d4330869917aa0702287d489045215f45a4859104fa1d7c4ac8bd50e72143ca538fee8a1f258c47f895917aa258448c895b0452143cb6583a11da6) (q (ReplayFast.packedGroup 6 0x5722737d4550e820de4099808d0dee39bc965ceb90aea5b04a994e6fa8aa02343dd874106f204cc37b857d273a40ec73795e30ebe25943f289611232256c60886f70cae1c843cc95c90982562c246948b087a1054022857b1ef2178c23094d101924be496583bf29865b2c30c861f05761bc4102893906760d046828a3d151212a404355c9802a0064aef4e6f811a0f6c73753cb84ca4f2aadfc5c10b7e4e742b589d12bca17fcae455738aea54ceae294a5a9a214d2a2ac08d0f760de437b93c90b4e17042dd87ab04d21d7c4ad896112b2258c61d8c11189a246466188ff1da6515485e871d126e241401a8901110625544a884471a1a0d1c1d4802d23ce179485c861f0a1a0c640e595bea8ab4e742b6826b2b494f261ea8e6e93130de40468ce5068e55cc4ad939d2792313485e871d0b8209a448088f312a20ea44c4536f9e9616fc27e4e6d80e201cc9b743798ca2023437b8e6d06f254b46d6941f969216546edc2eb09fa1d2a1bcc08d0dee39b4a8c83790ca21d7c4ad89591822330ca7295491e96169c2df85c126d609a4682857d0e3a5c4400a82e90e96376c27e826500e24dba7a5c6f70f5d39b61bc808d0f761d7c4ad895912c630ec5f38c11189a330c47f95491cda4bcc2d385c10b763b4c13494e5217255d40798039109a3d2c38e9711015e4dac682961d29420e643bf86ab068e2e84a0f917ea6d72b8c9168aae8e3b17fc247871c9e9753942be90230ada15ac75f8f5b2e221d6406780d11b2634145574e6d811a39b41ee82689cdb02343d583790f7639b43af895b18220f6c7a54e6d8ebe256c60886f70afa408c736957b2bbe4db49b584870ade1a0c03a8759030a51521bcc08d0dee52943dd95330f6a0de46d655338f761bdc1eb83d904d21d7c4ac8cc32a65529604686f7294a1d7c4ac8cc30f621bdc1eb83d904d254caa52c6f70ebe256cb0f95ed1efa5a44a5281532b4a09c497985bf0b8242f400c9608ad231bdc7be857d1e9e263c13892f30b7e170400c9637802a58daaf6c3d707b21eac13497132d22551caf68950ad2315f47a7963706123b1c3ad563787d62542763c15b1d8e19d2b0fc6f7207609ac59b86830d0a1234aa883d707b20054b04cf9f2bdb4e941f555e387ba4bca736c6011cda1a0aa2ac0cf035e0f6ca2a4989805a2622ad2c6830eb20e3a9aac3d525e53d2e75c92f32e224d547a55573811a1bdc13586830d0a0f54aa8cebb25e5552654e95691a0954ce1ec95190f5e54b42d39597002a4fa466e8953245a24daa98c7b12a5a534aa8cc5bb0f5d4dbe9b78074a9cb2afcafa8d04a9b325449d28d20a94b04cc37b8075090e5b04aa887410f61520e00a8952a8f7341454e536f890e4dbaa35c91912861b6c61982ad0e59516e3508d2900460c7481986090a3d514606c89bca8971a846b5540fab9a14d2447c88f1c894f1e9cb858313794dce1a28c4517ce31340ec8b9b1a3243144de935b8eaa418a9a1c5e526854d6658b859726932d1c3c95343973626f430553158a0a3f3a985c531261614b2988d0450a614c2e82294589e2b16549d98790966b1a34b4b8e251e2a25fc10282d51c4e2cd41244fcf9f5a3f3a984c15b01254b763aa851ca5830a8414e8248a51f17946e15177962e1e520cec3c507260bdc0ce511192d25bc2882caf90d3e47aa874c3110c1d414638b8d2b2cc5404603193c89bbf09cc0f4408d811a192a6b6ca4720a2295a59dcd0514b5099e555889b155d07f655d889b157d07066228b9d03f20e02046c08d153e35b40fe85a715ee2b9459d85911bbe0e440e0873d0e8204cc3af895919860d1c8e4875505ee34345458ac127665b0413341c18b22070259dc08d0ca22a7c11481fd0b4e2b6c57285e515ee28244e58a41156210a46e8875f12b625844b18c45115e23fc68b8fb720620a3c69487f50fda07c48198cdf01b2037c59d4f6fa02210b26b6c08d0ca22a7c56d8af915ca179457b875f12b631146c189650fca304461d822903fa169c4e58a411ada14447b78a8b17a60e644fb86ab0fea2cfc407885f068e0bdca11889518ca3e2e05b80e29edf023456d81fd0b4e194454f8af70ebe256c57c8ae50bca1f044ac8cc312c224646268c11187628244e58a41068e0ea48f38f6f1582361c68690b925b61434adf4f6f8752358c57685b90b7a4fe417486fb04e258dc6edc74b220a1a126b6caf9156234762c083ea881734a4819944b167107f60468adb15ca17946ed840b1ada3474545839115ee0d1c17b876118ca256c0688c45189a387c9d1853515160d1c3b0895b189a34cc54f8a091396290455881fd0afe0e026b6cddb08160ed41d99385011a2d245ad894d276615d42b98eef06fa0ddc0ac865108fe1cdc3a1969f27f1102e6ed840b1ada377e6ef87929adb023456d8ae50bca347657b857d0b222d2413e81fd95621d7c4b088af12b631345f38a8b1412272c520834707260bdc862898d1a66419494d89bd03e22a7c68e81fd1ad5102e6ed808d15ee2b946b68f6f068e102c6788ddf8e7a1e52205cadb15da2bdc3b0895b188a27ec2f28a09139629045588d691bbe160c6948a9f085237440f8903319be03642b98b3908ea102a6efcaf715da1d844ad8c4515b627ec2f28a09139629046ef4f6f811a2bb456d8ae50bca2bdc50489cb148215f42c88b491562) (ReplayFast.packedGroup 6 0x221c89d901914b155ce39e81330e821bdc5438af518223134682857d0e3a5b04ab985c10f563b3c13480e92aeb263453840e98e821cf409996c1077203a2ab9c71d02661bdcab94b2386022c8aa0fc34b13ad4dae51694b7143131065509389157d2c8e1ea93cf272108f600b8019120107060468c4126d655d43af8961123217042df85a72b82070411e8651164658dca0f93acabdb4eb45a486c1076636baabac08d26aa07029b5c651011a3104ae0822f038208f43af896112324dac2df85c12c6e0f54af6536b811a310411795c10ebe258448c81c1047a5a549b58ae315b22a74aba8abea6d7258448c895b1822023462095c1038208f4a4496af2d3e2a4c55a936b19695a7e4ad808d26d6363ab4ac75f12c224645698add152e2ae4abace7b26d71b345bd495f8d32257a910c8e11b66358c34a8bf90056128c1c88173051a0e1c6948255116a198c9108668a49b40e45494d378ada4932620c08d2aea16ec2d387bb047a5a54591c75f12b2330c4ad8c1116463104ab495f5207234dc9b55695811a55d43d585bb0b8216fc3dd8737038208f404686512bdb0c0484a823f24120e241c790a9273a0ef4163857900e24eacae5c01d092555d6046873716f60702736d67115d53106a448e6d18820fac5754e6d87d62b62620cc11188a23844e38a05147a2abc54e95cb0d3251720e0c08d1cda3104117875f12b2330c4b08919047a522432895c12bda169c2df85c125fa58dca0f96911b5a070481ccad1154a48b455a41c18ebe256466196911b5a0704b4a4dad951a2a3c426c5050a1d07063af896311fe3b4c4ac8cc312b631143bc81c12aea21346d6868b1886182c68b8161094616344fd9038ad2b1d7c4ac8cc32d22258c47f8ed312b631345f39695134627845468a8f250630f469956958ebe2564661969112c623fc769895b188a070485c9575007221346d6868b1886370c3058d1702c2109cafc89fb03e2143459841c18ebe258c47f8ed312b62a844d589e920620702b48ca8114f629dca5d8d0ca83f2d24360941eac6f1b343828cdd002e005400c93e9126e39ec48055ed811a39b4620823d2bd9587e5688a93196a2ad2b04caa7154239ec54655edab8e54b43d792f30e0a578e2cb85952bbf0f746d8d59f003236c2ae3c7af0e6a36b2adfd52d2b8d5466737952d0e0a4982620c23d1cda52240468c410ebe256c4b08959188a304448c8cc3294a2baca8c95bf29c954662dd951925e654b43828e6f1f3d571e3d792f30e0a4dbe1ee8f9e988308f4a448c41011a39b4ae08abf0ebe256c4b287e512c224645758a8915c628f450289c7153a111c65a861f0dc61b948e8cc4d05ee0d1c1c984a9112a4b6c8e84c41a6de169c0468e6d2b8208f43af895b182231029b7c08d0ebe256c6088d050afa15cc80d936eab8316eca8c952d25e61c149308e6f8b7606bc0d5949d0af539b60468e6f0b76169c11e87bb29121d7c4ad8963182223fcae08aeb157e2a2456c8a3d140a271c6268c4505ee0d1c1c98d3313f6225418d81f10a1614347ea87d11cda1a5c3fa55c1811a39bc2dd85a7047a1eec620cd050ebe256c4b0895912c6259461d91eb189a246466188ff0fca1dec2538ed3188257044d989f115a229fc55a8ad3068e12a479991870d3a2cfc37186e51611570634a86ab15ba27e44dd8a8315723434699917f2172577aadfcae3155e14145d88ad91ad228f450289c7153a572cae08447196a10a434c85ad0c3e0aecaf98b40aa67064c02482e29cdf02343dd873d02661d0c11e94890ebe256c6228c111cde4dbca5289c7140a28f456c8a8915d62abc6b481c115395296682961d294227dc34a90c91551515654493cb87260d1c17b91c8a6df15d429a94d103564bca737c873189a304462283b90afa34144e38a05147a2b645448aeb072634cc17b89fb03d651eca2e8aaf273a0a9c12a836b077e4bca11ec08d047a1cf47378edd0dee1ad4345936f0ebe256c60887af0b7e17049e590bd00323e7c00b93a519cd4f2e2e085bf0afa15ac3d88b9107ae565cb1b536f847a3a8c7378153011a1bdc35c86b50d16164cb788b150af2170485e848f20be35147cf505f87ae3df40484e6f847a3a8c0b0808d0dee1cf4a8c86b50d161ebc2d38e6d8ebe256c4ac8963188a313466188ff1da647ac4e38a0515c62b645448a9d2b822afc2f28dc320e60d1c17b93a30a1614340f884271661376ea8b8378931300549b895c720bd0de6a528574847b0de404686f7047a54641178ddb131239b438e87af0b4e170485e82690ebe24dc4668905006a2404441895512a2256c4ac8963068e0ea401685e5188a313466188ff063231949d18d83217207c47ea90eb166139b637b939d0b1e4dbc175874a9bb702341bc823d1cde376c38e85c104d216fc2d38e6d0dee546432884fd0ebe1d2c4ad895912c630ec1748c11189a330c47f8f9f1da6578a6edc5c104d216fc73686f70b224e746ed95be9cdf02347a5823d86f204cc04686f70f761d04a2a83b90ca239bc2d385bf0b8216ec3d582690ebe256c4ac8963187630446268cc311fe3b4ca99871d2d8203a4af18f9e81d3024411e807501d214d211ec7432796099411e55e3802a4dc466e93e9126e00d44808883068e2e8485c8d0d23ce45fcaefc1f10a1a2ce2a99c5c10b7e15f49ce856b2bca)))) (q (q (ReplayFast.packedGroup 6 0x36cea4b920c8e6b1cd4b63809d193219246d9800520714a8eaae8cf52419442e1cc83c5199226ac51089e908162a82664c447199140e653d8a7914ee5874ba34db3ad8e027464c86491702157c002899f142a277453b961d23964a8c5234cbba3ae25c25c0d7430aa91cd6b638649136627c45498a2914fe528439a94972072237c6628c1111f625fc5e9910a8e6b29a453f96c71a0a25dc3f291812146294204ed6c70c92522404e8a8114d62b4456e95af15c5027639a96c70c92533c39a96c70c9202744f147cb97325d048f7409dad8e192439a8cbb2d8e192439a8b812d92522404e87cb0d2a1b849458d7c8f9733d43e54d7d94f619b63368cb4813b47bc21e809d19770014541409d8d2a1b846cf8df3122a106c608809d261d2e065c08ad115ba2a9c54a8ae30d2a10a49c48b051ec52e06b6387350c92533cb63873529ee5d14a4494a512e225ac7138e1317aa32ecb658b811afa2a5cb188e449afb35f45418a3119d2568c2054b8197022b4a6bec4290d2a35f46d957478b562d52ba2caaf14f22aa45528ab12b7e1a5494557438aa65d06597937eae7f2a5c3708a9eae7b529c56d55bf95521b845584735ad8e1ef43d9952d0f5e1c1439a81332b7e02d42c785932bbd2e1e5408ad115ba2b8c34a8b8b170e27daadfd6c70f7a1ebc38286cd2a5a57043d995bf07ba534ca0e8cdd27d2005449b89011296254c223869525095cee2c88eeeae6f1ebcb9b87b2ae732dac418572dae5a14cab9bd3831f414dfe2b9937f0af5447627c8ae10d9e17b451c8a0113862af465b84470a0a246c7098e93176e23fc4a085ad0b5211c439891330516512416c911d0bc1407e058850507321e044b88ead12d60bdc68d88910be23ee2212c68d0bca0bdc212850f203e0f041e1890711a2113475a8b0913f640fc8625735a6e6548640e841e91273ae4a9085748eaf2e7c442442585ee1d5c4498879124a42c47b9813d08495cce28e973181c25142aa7d54f26855cbe7e48abc9e070b6436d8f0286cf0d9c6df56e595be52fcb728ae6ae5b53442bd572b94d629b42f68a63109a2992b94ca79083e291ab93c4e109253ace759956500e2124ab92c1c514a95c8e2c88378ae434b648e8571f883e2942b8ecaab083e295ab8dca7f1a6a2a12b8ccab70d9e2aeab8bcef30f295c561ed87b6ae270f743db4489812e0074244815d0af55c460bd8074ae1f34cc9b84ba387e20fcc155818d17455c3621e896ead9f128cb67570b94fe2a0453c8a7b0bca36fab83c2d910c15bde1c98368a7c334149f08cb0ade71394270841901255bbe04b80950e315bb65408a8514ee29ec5908a82add715eca8e9520adcb17b4287538389ca4e0ab6fcfa127c5536600a94d8adbb17bc2f887cd1d6a43cc2a04f738bda3dcab6dc48d12d15b1e046864aa6df1ecc168936ead8312344ed56af834a06bc09c56a3a6e248cc4fb569f8efa1e041cc90e2a467005400b923312012d4e2438b52ad2b12f42b955b587761ec2aa8c7bb045d4d561ed92f2a60b0f64b7f808ea4f312bc2bd41c1873e4dc205ac5750a6a06aca68408d811a02d4af681c0a17b2d2436093048383070404680b526aa3b3c85e82a90b76169c3a0caf515ae2ba434a8ae107522c3cb4789711c4e331470992010e8229c285ed0bd0e7a3b7285ec2710e0a0f5c93c95510d09273e767870507ae273c85e9573861234da9aac08d26aa02d2910cc4518221ffc9105499891a03a4a4c8b14a223123488840b58382023405a957325e650a476755738382023405a87bb0775522e164939f0ad64d127a5c7bb1e95230ea74951681d33a8ca4540b583822a1c57a839915c22b5c2f28a0113861c8404680e9155a16043c0897112d625d47138ead198a384c47f96bd2ae6570455e930d0a0a364c214842311222ec405a82fd0f9a230c1dd95b4aae72bd455685e5150e0e642c0878112e2389cb5e897511fe384c6628ead12d628044e187210e6e55cc7838abd261a14146c98429084622445d880b505fa1f3446195b589f64bcc2d385d8aae72bd45568a87073228e450089c3077e2a6c205c5e50b021e044b88e272d7a25ac4388ead08522e74032851b0a461aac3aa850706da0dac0b281cd081503a60e0808d01d20eec9798ecf25971c143d843bb87ba0f6ca96883081d303a40e08af515ae2a1c1cc8d6312e2389c7098cc510d259bc34a8ae1011a1cdc1dd8f0725e6169c76782a92aea1d0655e8a01138608a454d8447083a343463c850d1aa621f21ddc0e903822bd456b8a870732358c4b88e2712d621c47098869182259bc570808d0f560eecaba8abd077e2bd434a8a8707322a6c2238cb7084e31e437286e31aa61d04ada85748e832a1c57a8399273a09f411483bf150e28e450089c3041a2f1409f953c877702343d583bf2d2a2a1a074c1c1011a2ba437b80e91e961ec40e0808d07b63b3a074c08d03822ba437b8ae115ae1cf4ab98915077617042dd87ab1d9e09a43288abd0e861cf454d844718f208141698265273a3afc07443bb811a4bcc0e08af515d21cf40468ad72ae65a7c48a81330e821bdc57092cb157a179454d84471cf631e415d83ba929f159c29943bb950e0bdc1df8ae91402270c2be939d2af63414aad827d2076253c4b881d1015e225c12f850b07755a7e04686f703822a1c78383bf2d2b) (ReplayFast.packedGroup 6 0x2aeca49948d27a1067604e88c315022b7c5538ae515a229ac17b8a952c9e0e4c1a188691c22178c74086b50339230e46196c72146027432787bf1dde15f446996c8a4a346e428d48d38bca001453c8a5f14ee472c52384291d9a1d544694faf8bca3eba461d6c7013a193c3df88c32d91493e71b8a60918717944f188c3000a15f453d94bb14ee4d1422385ab2d523a4a664ca9f14ea427492748c393c6001453d8a792e8e29da421cbe30bbe034402392668fbf2a4c56d95ab154a2ad42828cc887df2aa45f18ab8813b4944b63884311862b8c04e8adf15022b4434f82f713ee25cc4ba894311fe2a5427c872b0d9a1edc60d857d0fbe0fbc2f05251813a230c5718ae510862b7c54096c715a21a7c4fb896b17aa1f2ca4a8f8ea2fb2a9c571964725cd3c0e06c92509087230c571809d154e2b7cb238d0512e2389c7568ad1152a10a44214bed95e20b8452d943317da259a74fc7af0e1a4dba6bed62108e1230eb638d7d0f96230c54e809d15e235f427c8abf15120bdc2238ad90bca28f44e3864f04520e4c7818e7b2426245448d8e13188a31345db88ff1282387cb1c93530e560a2c3049449063e3a7c2f04f03813a230c5788d7d1e061b3436787b715d60f6c1ee8c1b1f3e163cabd848d0a06118427448c39afa3c0c04e92e311862a4cb6384f9156a111c327822906b258fcb96917d196a18842f19489040a1d6c3878303060a240475c848f2b0a4dfc19e517d89f229fc51489f11366245448d8e1318222edc47f89411a0a3ccc8be846b08e21cc487c857d167e512416c8ddb255a062c584572d94fe0bdc3db83bf183615f46828d652ab625c43458a0b04aa384c34185e3196958fe36686cf0f6e2b4c1ed83dd1836163cabd850308c23d0cba14e5783e258fa3efc3a90f5e1edc3b48c1b0afa53a495585330fbe25c260dd35d1bb5230e971869f0bca5b1c6be8f03013a193c4618a7b151e27dc27c897112e6389c4a18e1f1daa1cac55c86cd0f5e1edc3b483db07ba14cc9f494d11835230e34f825f14ee13e44618e571cf5230e36686cf0f5e1edc541876907b60f749b888c3091a5cb212fc69f0bca08a44fb897112e625ac7138e1328d621c49398c312d960bdc0f881f9112e142c28687d10f9a215c420820d0c3e186c59e844709a2097c50c8801078658ca971cf03013a4b8c55d564b83e22e8a971c09d15aa1794a468a9913fa26fc54296c71afa193c11492e31cf624546228c111c3e34142be85750a5a14d42b09044a5c70e7c17b85e50d9a1ebc3db8769077e230c29685330afa0344682955b12e20adc4348e13112e0c7c30f850b0a1a07c443e4f03813a3c0c8d6caf115b22a7457c8abf221b111c9b48c7e9e0702747818ad515262b6c55a94972eb636349b491ad12fd3c0eb638d7d013a372c2f283990f863eec886869f113627dc4e58a0914822b0454f8a5d12e225d44bb82f71e0607141a291d710d2225c47f87e5255a12a40f8939725c5443657983c50f8653747dd898514ae1f941a2910c9afb35f4b63809d2c963c827d7c2f71f5d5d0ea6996dd802a2402b25d7432d8d564e7ec84a907825b727c0c2f71f01550e0fb83430021407e555964b14f13c8632783592eaa3c1678289b313e22b545528a7f15262ad4a508d050a0a111c17b8e0b12e216b47568cc5112e364c2a385ef203d3c16b308f051e421a7caa1806514ed550e34f85e513ee25c44b58e271d4e36b2782cf0514f13afe2148a989afb02748288ebf1af94146ac995432cf20d9444d94a09afb3ae404e90511afa4c6675c85730eb62cbc30085591bca01026bed7532eaa55a4b3c8d7d29424c645585649ae82533c6e580032c922b6aba0d62715e53afe75f857d013a564ea70954306ca1df4ba0897315aa2a4cac98ad2aebb2bc436b8af8aeb72b5436b8adaaeb32a24557974f95f2296cad390689d7f5b1cba7809d06b23afa828c303060a598a75fc57d20465d4cbab8ebf20a25d6430096631bca2cbc71f84e526d95d663ad94db285a55949305757897a1b2aba9d7532eab2b640558aaeaea735f45798ab115b62a7c9738ac0aea32aec55588d914ad55365b9954d067d5d3e04e864eae9b25bc2448462ae975bbc3db5749ab321b3c576574595522a34a638aa0a427484c30c51879c26331455085ab230d5d0e5c087691cdf1eccb9b87af1cde3f5c1689260ae83550c44d826700ca2a62b4fc429153d372e6e58a8a81572afc28285e515e228f450289c7153a10a422384f91f4e58e43f085a90b5a22ac4548c45173e2e743058e7b051e02aa11ec0150479598655d8a8f15424c6634f80649e432a64b3c842926325a7a782caab151a13e434f844713ee25c44b98e271046384c4a18c3108e231e46c481eb008e3c126e5d661150935f66be8a9315aa2a94a5094971c162ad26bec79903fa099c44d96451532524c5aa473595aa2b4ca508ab51e42366a04ec73515c65b1c04e8c992d8e2b943248a2d13ea26dc5358a812c36593c1a18dca991f52549064735813a5b1c64c864913c61cd4b638a89013a326432480048e6b0274b638c990c921cd43e596c90c921794002899f142a29ec52f89dd14ee35f422385ab2dea472c1a183a9191e291c91d91d7120e446c5e983c92059323e2b08fbb0e7a04cc29685330afa034464755af94ca55761a182f71c21)) (q (ReplayFast.packedGroup 6 0x395e3e1931c9c1f2a845588a4b078a32c689e8fe118e1279e182895293833ac468249a195a22adc5358a530a0a2a54009c34900251876304831e83bb384c8eb8c7903d626820cec9c119622abc0ce8af1151241241c982f70682071406f831b189a0d644438e0f14e506766588ad9155e06744e0809d0eee02ac0ee8a5a81572b8c2af80aa83bb2a241c982f715b22b8c57885e5155e027483480df038a0d141df831b0f6e21ac4368c4d0d9a246461f8887083e04841fc80f3008e0b541708339067a29cc3ac81dd060a081410c90292de6279c30e970d0e3132c64e08cb11e0a23648518f051cae3ada782c34115022b7c5688ea713de0d7453548d99d6e0d042c08f0514fe2ad41cc82f711b2274a782ceb706b617942c083a90f0225c4756890d148e0bdc7b64eb7954a0d6480f4cb19e0a2e042af8cb11d4f2a04553910b14a532c678289c11702157c6588e579cae29fc8858a509caf160475b8e271d5a243452b8ea7149132c67828539138229e44d389e5154a2aac1cc869f0bca2c4417b8cb112e2292c7138869112e0d148ed8c310c16100472b4f0593823c1456f8ad1156e3e868be8a949e0b270481c85811a0a25c44bb8ead198a1f947d087510bca26cc4f88ad5145229fc55a90c51e0a29a41a195929f43270481c85811a0a25c47568e271f421d5417b8a8514fe30c4188851ca0732a94782901e9f4316046828971112e1414b308ab4938306743de952d17064dbc0ce87bd0f6654b45c18705013a1dcc3668c9913825292647c3dd27d127061df89711d5a27041ad83dd121a49724e0c96b10e225cc4928a79138242c423a90fe93832a945c58aa8833b27040ce90391f42323a81cc3592c913f267e4897e99630274665426784ce2a924e0c19d138232c47d0c3412c8e428c8b44cb1833a32c45448aaf15f2569ca67906906ba296a658c9c1033a3e8465885812af932c66588ab0938306747d08721191e4c5481c858106b200144e0419d833a4bec5408ae3154e0bdc70290a314a54bee0ce809d25f62a245578af92b4e41a46658a5aa5f7067497d8a8b15620bdc70290a314b94bee0ce8fa1013a32c43bb85810abe5882658ca79134e28744f28aa505ee0f142ba813d196250bc43988790d521aac4be897725f63e3a0cec19d191f591c647419d833a4c565448aaf15b22be455f949b0bca451e28290939f1e40ae7d6897c833b06748155039a05629e455082f707320f14638897d10e6424a815ca8b15622b6c84e82f70b0234142f29224833b40ac2c0819ca05729e45528aa120720e642d585870b0a483c35589a7143a34a44138ab12bea16ac7c7897d10e625fc66283c52bea55a4afc84470eaa451c2a4419d833a4c543aa8db29f433e8404e857d15c634144b88ead191e2a9cb07902b0113157c0444fa19f4215f404e963f2afa1ddab1fcfa10abe15f4b10cc8325c5270681c899f142a29ec5458a89297629fc2d589c11a0a1e7463889710dda0f247568cc523e64314ae3ceb50a814a8e52e910b85ee38127d0cfa10afa0bdc98a4db3a546442c6d9557daafa571c5448d0512e23ab448690a3148d571e1ac8004aafb29e4742835d2af940e681c8a789907320c53c8a89148e53566828c8199022432641d57d2e9e0bdc68289711d5a201c70289d51492283452e8c8324193db66828971112e14147b65315a072535481c95c715b256ac98a55c7a072571caf1cabf29362d5454e55c7878a4c528b4ca8115c62b94b0d8a5322d23412abecaaf1562292c68292e92279535656d909d153e4f462f2842924a14c569518db30bca10a492883990a0a26ac51089e9081540e65578ab1154216ac9064c8f95022b8c6478ae49f432a2c0ced03914fd0276b63809d033a410c2c887690a6215d4296817902662c5cb2c4ed794f62a848348a4c833b067476b93149e9314143f0c44709f21f8276bd6c7013a1ee477796c706b202743dc87b307ba192459585951dae3e849e884e129a93b5e5a4859705a21c34abd8b171e7a3d2451f80151dae0a84abe5315a62a193aa60ca6f150a0e4c1a182f72ea150ce55a8a65286e2ae29e8cda919254da6a608aaaa62b0274b63819d16561ee43d982d11e962dacaf195c699270074b93857a91a7043c978415fac1e278c36b800514f6297c53b84470b5613e40af48c3953e29d47668a5c8fbf2b7c5558ad50bca230a0ced6c711a60d640ce809d0fbe14e48518b810ed23bbc2be8b4919264b8e53f8adb154a2944960c3c520d1324e8838c931502499e5538a532c3641a2883ca9f1562297486cc4291fa713e406f81c518bd324e36b884300a2324c708ca771adb58c48348a4899271b5c2f287210852453434587912582081463a891512322f9c4c0852301be35b2421ca7921b244dc73e47df90861f7c5684843ad8e234c1ac819d19262a045538ae5156e525454a8505085213e4b0d8f8f20d225fc4c18a531d5a208c66288ff0a3e210c2394c938bca286c5458ac1153e2ac417b842909f2519250dc5e50dae236c7088cf50d461a8421484f9143629ec4d58a2113d239f44bf897d1c4e324a708c8db0bca453467aca77151e33d498a48db95424da4b0448d3833a1c84327419dad8e06743248aab15aa2b7c2f28a8515e60bdc54c96c7013a230c29c8b811fa61da406f8eef0afa3a8488388da9187) (q (ReplayFast.packedGroup 6 0x1b9c7e34eb7804a3adaa11c345284530f60158c3caa6f575c2964ba782b62e9aa1ac351286949d60519274a0df0d148374f29807a3ca277cd2731df1546659b96eaaa070bdcaad546d947e51b24aec5b312b9331e2268cc691a70c1446954fb835253eaa77d5bb22dd399e00c8e66a8930094a2454078e26501a9f3d0a927cd3d0604a8f409ed7170c7b54cab8b0632aa919c01924653ace1808eb2a93316fca4c452b8a565962a2fc5ff2b0950162f6945e826b501409a53818b764e02054c2f701514b3e1a392ce818314240604f87844a3e1a086c06f0219417e387905e8be31854ba441ed8be207b2a47c2f72ba15146abd8eb8a6f706ccacb4dbb8bfa36ea615c34b1855418611290609eff18047bf534b892e5ae28b2c4e329dd122e04c848a8343125c8b24177834205da85ac7ad2169018e152806284172cfc6948b0904162ce298ac2f70b02083a95ccd2910c22ce42d695b6885f43e421752678baa0fda928c3c3037a4ae2912c75f12b63134699834712ca1f9425489611232311417b839318ca038406c89e9144226ac4178ab508934e8c9a181f10d42218469486d908922ce2883c0a101460fe284dcce512ca1f944b0891912b60d1c1c989e5143a269c5538aa9297a38bc59e844d2e41414e070858321353f96695821507b64f72737c1bd0baa571a707c5ad037a176a105c6db0416186a23ec3930a0a11f4435886510da31345ac891919862fd4443934317623e6c25486a31a521ff4417c6db25b2186a23ec39305ee141418d8b0703f207c4a28847d0d4215fcaa7447d872634a459f88b51672112c4178889095211f448d861f0c324b64702c6d9161111f646388090a8216a423e482f88963314709882f176211f2212c15f155a2af42828ae115d217b428788d12272141457085ed0a1e23444838aef147228044e18ad71c0a001c862857d084938165778ae11472280456b868d268526d606c85051f364e8c0f89451136935b61e386ed0f452f964e18a0115c22ab455e8af72c32141417b8393078a3e3c4bf897d1306331444b887311fe2f8c2f785f12a7a3edc05c90cb1f55210e2d58f0c8fc3057c1ddc7bb077649ea3efc50d19ca256c6268d3312ca1f94622839305ee0d1c82993a303e235fc405885d2d42038a1c0c0b32bfd083e9128d04833b0bdc702839325362bd20afc19d262a057c7378b810abe4b8c1078ccd07022a0453c8a4714ee1b5c2f284f9038a037c214914d18be1a2c2be85730aea1e54a81949c8703083c0af8b810abe499c98a8e6f02be2e042af820f199a4b8c29c86d7108635b41e286d70bca453435086a308521e7c5f2897f12fa389c4118b9d21a63ecc1c044ffa27a2922107ce6f262a13fc0af8b810abe4b8c57991070afa3ae4189931882bf4c5473787e1013a057c08a87df285e286c54089b713ea2a9cb0d9495152a2b442828f1f29ba13e4214897f1d5a208c66291f30a3e11cc85c820e943750bc50d8aa5292e3f94549415f999a15943bb835902bd3336b078a848fc339bc98a8af309fe278c9288a9f09f22b04572844706ba42745588adb0fc217942148c490afa4dec4548eb901e62e7c1898ccc89ff383c27f855f170142465688aa7132f2b7c56e9505152913fe98a8e6f1c1e045427f9599132e4d2c8488a80a697383c98a8e6f022a13fcacc89972696424453d8a83291e29da848d0911f630f1473e8fb121614d2e54282f7269513fe5608ae5141229045768af3153e1b3c2f684471e2e13e4a9b92131c2616a42d6894109fe0b8416c86c4a69752fc57394931fa1407e72f8a769f93105c3014e0f932e067498a8e0f0aea15cc6d4945d00de430c0ae8559012e4d2a707ce6f033a52244cb93151f224944acc83590aea15cc6d4945d00de430c0ae81ab06720bd47078a8114f652ec80f4e0fa4a23f24707545da8ba1e540bd83b6a8bb12c43635251956257e454549978afa39bc98a9489132e428c3f095990fbe55f467a942f0a0a49445408a1b14fd50be55b8a1b1569494617b8fcf24a210a4a4b47df950a0bdc3ef47e195621f8457949979cde06749719489169209f42be9315285e14e4ac99599132e29e4a8c8a84932f5664a44884305ee0e4c73e897f12fa21a46818a0d132e275452a945d149150bea178e0f2bf25664a4482f71f930f1473e8fc91dad583e1e29368abf32b044e58a09148229747718af2ab27441c57947e195b62b04572909d0fc22a7aabecaa7156256fc46d8aa49187230c56d5519950629dca82c68d229950be53c8a7b29762a2c52385ab20294c560ce87bf013a3bbc97dc5950b2e2d24621879109b70a743a784db09f939be0ce87b9013a3ea43b892fb1cde159297dc19d16561ee43d982d1013a2dc47a5952d0ee60d047d4941d07ba534c9f4925d002a4dc466e802d12a6141406f894b072617b418d92a38a1e21928c3d0ff1d4e442c53c8a4b15520e641e281c5111d45f63d795190f6543fe87f8ab0a2d313e46b2510b9d4e43fc2c08d0512e225dc75687e52a0a1b84b1e890d148d43fe57c92a3151535fe2868d7ea0931b5c8c3501f950616ac7e84ee387260bdc28281c501be0d148348d0321360f0c1e0886510da313466188ff110e3b8c1fc8b0905be40fa7b6c81901f53c16b0e8a7b151634142d58971198a5a4275bcecb05be5122758c35d0ee5) (ReplayFast.packedGroup 6 0x2af4543842517ca141498a8af509862bbc2d38ecf05522b5c543839305ee2af42828ae1140228e44e1972f117e22446e6887517ea231c483844d20d61f8458483c3032a54f2261cecf0e0a1eecada440ba91650a2204d22d1539075e6818a50815710942d380ab0ea21d4c20589f5154e26dc55b8a8109860e4c3a68ae52c363e3c655897f12fa33144398be30a820db41b58409219602e40eb8faa8e9b16fc2e087b919ba2b447e58e808987102c55b8aa70b4e2b8cb2189b70ea234144b8915113823ab4662854109863c9a205c5e514fe102c3a685e515b6286c56a474d881617943a8874d0f7e4c7cb64474d95b22b6ca508db2881717042df840b0bca08f43dc8fcb2911102e3a690390b4e102c2f28ad90bca27063a885811a0a27048a8897100563ab46628f290a811d362e085bf0bca3a4411e44b78e9a12dc3a350398bca2a92055c42501562adc55385051502169c81c909315c940e655b85c10b7e33745538e9115be2a04282931515c61ee466e8ad120723f2c56e50398a1e241c80fd19515293a461ed83e29ab336a46034c89802a0064837440b957657d481c94e487c71ef496540ab884a169c20583e3015629eca5d8a851912407c5454c899512169c2df85c10f724dc47e596911d225832055c42507c635642d380ab19122aeca178ac0991314148498af3153e3e9c56d40ab884a0f8c6ac840b0b4e16fc2e08c8901562aec55f87b927d22ad47e5904995722a3c716c6cf2a0902ae17b835b01561ee47d4864f190e38b4790d22d198a23ec47188af1286111c7d384f91c1628a42be857f0f1e11c42ef868b1d6e3622716c5051a820f6c10c833d01e6225446f906a9a83005400c8017126d321e56a8a99085248b45aa8c8711bd02ae1ad8ad91e4202ac3bb4c89884a102c2e085bf07c6356471687b91a822aec76b93e9077e1ec4366870f191250ca6a0c7b91912350482489f1136628a47718a50a093141495195849c6f49747e58a549a832b5453794c11a8238da716c9c7147a2afc5788a051dc6296a6acc5a7155635645588f8f12fe41245464d5988162abc2d387b90b8216fc5508aa517a22a3423184471ab22aa4716878f0d7610ec4b78fcb002a41be00b89529c5b17042df85950b2e15ac5a4843b162e5794a8e896f29053566367868d0e56461449e4c8986b215943ba43e3884a102c2d383e314f62a2453c87bf14fe5a4453b88df08522d54643cc45190d0f8e2128d590816169c1f180050c92322471687bf1f5138b655f914715f13226aa4974e91cf1efc98f43e3884a102c6ac82f70b4e0f8c6448eb111ce2ad454783932b5d239e2d3840b05ee35642df85c119120bdc1c98e2d13e2493454989b3145229a465588df11c6239c223834317ce313445789190fca0c646fa91930c3e12a469492d9045a4df43fe4e2d8f7a38b42be85950b2e2d245aa84fd188629846d7898d053a21ac3a589192c6d38b63c793452b2e1a2c483924f08525212644cabf2a0e2a724bcc4471b990f8e3de85c10b7e169c71687bd05ee0e4c837856512f21dd4324834107c632249268a5111be31346814c89ab0a32244328cc3245941be9f48a4d28520efc8374c898a0a1c84ac2886510da330c5fa88ff0a823b4c22695971f363222acbc78f268a1a2c71b972aab0b0e4c17b8d03131a2912716c2f714b63e7c1c9906f0e0a38b2abec29d0e9535662058aaf1ab255263df8f05a63e00126acc5c10b7e1efc4d38aa1143a0bdc2d38aa51ab22a342238eb114c62634990834310d62194626868b12324614443878f1b5e58dc63c84a90ad62d2414b8f05273e2aa2782d57d1b9a14343718e969d631efc3248eb09ab31efc1c982f714960d140e2931f14c63b444c6868b10da1e3c46cc8ff1e25102e2d387790816236453d8a852c3a356246cc40b0ef2169c46c8f05157657d4afd903992ea23fc70b8a8e9e0b0bdc3bc8505112222544b588df245a552246cc40b0ef2236481c440b8ef2102c782957b8b7e17043de923726e1102e2d3840b2af656143bc95f5241a2b02abdc2f70b4e2ac450e8aa1134e48347c7920f078a15f4253858712fe25f444b8c1110e61434a659113027a34a42bc882709be050c0c585ce881755ec2df85c12b2e1ef437b87b1077e0e6498a8505144226ac4f48ab508162a3aacbc7bd0dee1ec437b8fcb2a625074a4155858a0a4c52abec50b08963732abdc2f70ef252944b8896b1c4e21a470988972af6141455c8ab50d2a0194547557b9542269c4f28aa9154a2634285850d1b5a111c73d8c7917f20aec0e5887c884b057c57084252ab7179456b555781c2160c28e47e19f3611f459f903f01c2147223ec6a303f22e6a212c15f157a2ab42828a87262a057c5708abd150e2a6c2238aad0a0a280451c89c315ea1f8457784250cae2b5c2148c491e9222ac6228be7173a147c06c8171062a11f23f0c15f150e1f845f247f38dd21fcaa4fc799293d53763cc94dc9cb31a3472c511fa23e154aa36d0a928d9234e00d88d2a9df1644a7755258b7a5492a24c0a12891501e1ed94069e8306cc7a04eb3a85a3acaaa7c5ff2aad030617d80c08be31c842f85415860a50529b2c30526c9474601d91d0a8b71a8ca2d404f868a013a28bcc230a2d4a1e0e192868bef134c2fb48c59da62312737c0a11cdd05ae769816a9f8f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0479d946f1eb22d2435d848729524c9c0104cd183ee0d0c2f28a3513fa26fc2828e271d5a212c4348cc50c1e3e6c28b8be30846036406f80f3272a295c3f5835b0602013419d820528c5242603281fd11b6524c6558adf0bca28d44df85050452242447d948d15321504214903111be238c6228be7115e182c5ce8c2108de0a3c8b94c878432551a484c505198a343454c48db80ca07f45538aa515622aac36b88da8f0f242438f41fd810a01943ae80ab0f7210e4345935903fa2b4c5688ab515aa073c54941fd810a1d7405587b908724d64345806503f91996701914283fb07f4a448665156e412455d47859d5a207c434804e8ccb07f4a4483610f0e23ec4918941190e199456e87b9152a54143668e648ccb33443c289a3152e19943678de385b21cb2668c7b919a23c82332c5830afe14146878a19152e1b3c396872b05be13c42e886649a1f00f401c803b24311e167a48e0f1346278450c8a970d9e1cb439582df05b21e12643d48915be1ee46438a9919a3169c8f486cd16551e1ea448e271d5a207c4348cc51c261e1c668901f15b933462828c230e3e182c8c7842914322a5c530804f167a2924102835d01b91e1e7138ebf0c1507f65538aab15521b3c0fe894117a21caa21ccf150f1d07f67098aa115523c5c546408580ca02140fe8abf15c62abc4e38a05147a5d7456c8af115f2526c28285e519563a4c2258438810b0194042975515c5199674987f900c2112c42d88bd08f6199412e9203000e186c65e93428f0b13c436785e50a0a2c247c28855116e038465595571a1e4d2c4688665173e480c59e464d87b22cca042c0650eba02ac668864d156a528456a850507521e1c5058ad319ce245c4b880850f091e1e6d98786810b2b54569967712e625d44a1892511fe383c04247878f0e2ccc11e8b979e520c240ad92be96670564a9a8faa8f0f0f5ca7183d900325b72042ccc515a228a44d99489172e225c04285a905f2378a326c06519a21d74055864d156e591c56f83a90d3e1e1c4b88ead261a10a454a464d9f421a7c599864c9f5702542e08ff926092cceb308581198a3ab471385050a3a555c862918f16653e8655d964507523e844b893890f0e2b9c3458db31f5640e4919870f04e23ca40ad95a4a07302542e081592dfe54d40108ff9891e2d9a7d5c3d707b248ca7d0cead1d7e4c32668c75d01562a9c5528cd115553ca6387827120be17fc793c48f0d1136ce2df92f9091a1c34589857b20465d5c1c18684907f179430d883f1b65378e2a090eb1d6936ce2f28cb50c324164225842c99a31a7c5508b1112e2384c9008a6306b203741028c791863111c54648078bca1414749844d11f625044bf925b1ada27143fe90ef1a5110e62f2879d12fe389c75691f3112e11f47cd931283fb30c4aec858103fa2b44a4b975b087107f60fe8ab71f422b7a0fec80703f930c65728ab11412290484e8adb15e616041d4869f0f0e25c47138ead1bc65ccc6184b9795aa2b4c5058ed5172e3dca599c3a90d3e4aac618934312ee0c543f291069477408cbab40658eba02ac03285dd8f7e42f49814065947636cc0328ad9155e2afca4d8cab0a0a2b8c2f28a3d140a271c57c84c10132025c3ae80ab0602578c2be857f2a8e3344a8f8aeb0f3a3f444bf897d05f20bec66287ff1e5101962ee89ab144227a4afa8065154117766d98fab14762ccc84b84c10e421772668c48d0df23d645c880928bbb14142c08d0512e225ac75691f317aa1772599cdb31f5628ec3ae80ab154e2a94793848d0df20c045c88f5901264c9c0ad857d1e9e34141c4896b077e334251dcdb30eba02ac51d85cf0b9606b40d881b306020ce47fc833e947736cc5998ad9155e2afca4d8cab15c62be43ae80ab0602578c2be8b5b147625fc4218aeb20de3d644a84a3b8afa2d6c557857f0602179455f8505147a28144e38ead10d233148f988971476150417d80f308962ce4694827d29562544a6f833906820d6c4c5851920b52cce81c9079135628844f495f500cb2adc55a8d050bca25c47138ead151e10a40328d830c1e1aac5995079a07236cc7d59079212f525ca508d0512e2424e662924ca0f3141439088072c8e34144b8896b1d5a47cc5ea8c2d0bbb4c348628c7108520f1c2ee506f8f421e741df86cd1ef9201e2d585810a0a34144b8896b12ea3ab466291f317aa23fc40390c51ada176473785daa07336cc7d5875d01562a845538aa51e4e0c047ac903912fa30445878d050d1615f45ad93a504d209cc84b503998e236341df86cd2dfe3df44a94fab95b62ac42c08d0512e23ab4b4f94869b671d740558e010f7a54b46d985a70b8241e47cf801519ba322400b93e912024e945aa8d409b671ef470087b307b236cc7cf4f298a82112c3e888b90fea11ec34c86609e4f56fc55483a91b1a333c6b147cf8afa59c42b986e108ea2e222eec5ab0b021414682897112ea3ab466288ff1f364c34611918f1da61f3c2ee4e81812a05642ba857b095e3d3c81185a5071a06145d38e810926007c13b4e81891e09cc0474db38f7a38043d98c9929c60f64a448015191200649f4802d1202252c9d285050d2a47525f2c1fd1569099e1338ab094372d242ba49c1a23a2a6a3a6c56b16921e24af2442589ba15ca055c0ab15c2556c21244c386ae5062212c0ab155a) (ReplayFast.packedGroup 6 0x8540f393dd071a1da42b78eee9f9315cc27485950a053a2e95580670b42019474592bf1f922b9456d8af314ea2bb42f89436a3172b74573878714d93f26acc806525960f442dc85a71bd60c04a44864f1c7e1dc43bb855723160cb497d93050f3a25f43ff928d0f2a0ecc17982d303ce3f22946c68b0f164a32982cae7152e29545b78a6ca5f72b545698a9314d23fdc6d252bf9bd6154c20a8f3f03ce1554180864f142e1dc43bb878d06560e1a745c0651bd64aac0338359200a4b2c2a9843d082a3cfc69583bf1d162a9c55892bf15513a2e7458ca6a59716e42de958ca00b0c041e890049d175664a448553142e10f420a857d1e7e34ac1df8e8b18be265c95fd54b1b3d317e54b972514aa3fc421480df18bd3a2e5688ad31d16367a955d0ef00c9462e5a4856d0f1a098c1c64e678f2a12fc9d94ca7a9122b9456d8af3153e38b45764c678bbe319c7864c6382b647a408783d1019e0e240c180f09653318c20f406780ca019c8c5826680cf0194653877900ce17fc30096632e06056c60e83d107a6399a50bc553165e15ca033cca70ef201945948a1700cd4a8eac98ada9cab0b14128406780ce598a594c779091e395451d8eb90af254e40a982710d120b44594925b854a0ef2670c10919c148662af90a320060f44a924ca780ca464c8c58ad915c6271c57c8a3d140a2bc453985e52eba0d0c8f48a5b01be07146538a9ca3d30c04851810906b6400c2dc94df25e1462e6f591b90eb247a40ad918b183a0e34b808ec6a3d318042ff87591e7e010c020876d0675329e21484f9229a317c35086a30b06343c7568869194e516a8dcd3590871464e8b98064a3171e349d98487264d45ce1808deb06b23d6430091470e2e056c08783d3183a4526521833aa28f0104021833aa1df157c85181091bd616e471f85569f4f3e9cab550bda372346284bd34f1e19424e46d8866975311ec9a58ba89e032b445348ad91e022b4a7cacf9515a93f261be85791f921d6a7cacad115b23e545494c47988e2bc2844caa515562ac45548e5914c541e6acc87a2a0bf2ccc82dcfab10cd2cce5cb801729c62cca133c267154d2d4e5a980749cab123c72a94ad20f6560c814504995e22a740e78aeaa0732a9c5559745155d407e6af8a609f4f15bc1c54867947e42a418088669ec3482413b4e6fa1922be2394c68b11f622242be85d70f2a0e443944c8789f2321a6e3d2fb2605361e1808336990f467439849c58896599a026c7e91a5201340f9823a933b111c7b0490986b203746f582052291236e2e0878587b21eca397c9e5143a269c5468bd11b1246740de85ad0bbd07f62c38585233902161d483f9110e222c608894319ce1744397406580ca07f404287790eba02ac46d878515b62b444d989f114522ad4a4b975b15aa32ac4848a6905c226744a0897f18421cb46cd89c51ada1e8c3458ad31f0a0efc13e830128de2d247ac848729524c9c480499d85c20d0c655850510d23314709854121ba112c3ce8981130626144a188ff0fca1cc4396925b133a33fc68a8df5078e0bec737499d8ff234a44978b390d660bec7e84909956a424c4bf8d9b0f462b4c1df830106b23ceca378d2b1eb20ce419b8b49090e2404b0a8c868f0b236c03281fd010a1e144d58a2113d22adc5608abb0bca1b5c48484f9229a1a2c35086a31a1e389c692899c9a1f23ec4a0873105b230842d885af16125aec8ce4c2192fe250447d8d0f0bbd267621484f90bca389c756886910462e74624847303e211046b5857d0b0640fc3ca8d290fd60e4459c939700952426547878591b607f4042875d015624243c289b713ea2b942d58cab184229ac1a182e1133a35ec47d89411b8e496c6c486df0dba3e9a6bdc42903ee389c75692ff2112419c1c88d7a933b29ac17081f706862b942d58cab145a27d44db85051b0e222447d925b1b8e1b7c36e8f291f4e1834483890f1222330c5fa8c3f10a221bc11d901f009a037c4ce898b200d407e5358343145a27d44db87e90fd61ff459f81bd074a58027d3c6a30e4639e47d0c1bd0bbd3ca62f18dea9b8f25fc4a082e10b5627143d187311abe0f1c3518f849b0f0b840fb83430a0a389c756884b10d233148c585170476150406c80df009a1fa43f58c19272a0ff43074c2195ca16ac65589f5136e08a454a84f9184223ec4a0897f24b6177c0de8d0f0dbe1b7473c82df0d463622687c7a307d21cc2610c4290a0a389c7568823198a308428f84732172036402587e918322ce45f8c1f117391e1648485e511b614140fe875d0156343c6e38bf11b0e16ac36b8cab1f4e1e14403c8fb1da6201a5f8cc2317e232123c2ce27109632143c28a111e430d0c84547859c2631d41028cc517c603cc2f285051a1e3c843c28a4506020d6c19d4f2186860b840fb85e50a0a343c7138ead109621a48c585170fc208ec06f93569b8f179446d85051212343c0fe875d0156371c47d8d870b561b5c6558fa71da6268c4034d878bca141468789cb14822a7c7d38f150b5216b445588a9188a2f9c5cf87e11b0e4ce473d4dc7904633147098f15153e2f8c63a80f31b8d3c562238c489ccb31145f387e09b8f0814668c3011b4d242646d81fd010a01943ae80ab15be524c2f2890914de07dc668922d1b8e2e72668d49319562bcc56f8cd112fe210c57394dd077e)) (q (ReplayFast.packedGroup 6 0x54128f4c5e72299477e5528ab515b6525c8ae51a18c7a3dec31c5193803e3ae4aa2518b89c2137431c51878c76139431e517d928225c46af8e7114d945ce1ec83d710cd3a9e8978ea6a2bf5cfc54a4ea7a1523a9a897c35920093a067408a5aa23f17b4331510b890612fa3c3cae315b22bc43c38a72a1df024464bc309192d41463d08ccf0efd33266648ada9f930bb4149829d070d3e5615182009ed32d6c136826329560242780ccd513413a9e180835919a2290c19c4409955e1024571421587a21ce4249920904292f965f28ab69d03294c52b889b14a139be587956c9b674bdc1f94cbd92120564b7f9535011d242604a80971ff1085603883bc82bf53847808ad480cb019403385bb02be1ef48be415f80ca019c2dd815f1cde0c045bd8deb21de1b3410a8e0312123a046d984e129c232f42b98f4f23160ea458c82550fb93a062dd83d50f662dec7bd8e3f01ba1db4ac44909812e3a0210ac06500ce16ec0af90ef00a22dec3668e6f07aa5bfc3d98359042a45cc6959005022242a4a7090912342539c811876905de094c0f58909197b3e545524909973632f44844e6f8b761ee4736c3d50f6536566a08c892dc64974766823c9af756fc5534cbb937627e45188b40994f26cc4f88a291681320e02280410ab13206858964b06d5318e084835b2292400a3e7c3df2c591686174821904a1153e324808880cf153c03380650b4232043e7864918c532062d0854f02be169c03380650f7e239c5a589e325c658bc002897f14f2291c53b8a5f069e35ea2d0c0650a9e057c2de85b900ce329c2d0854f299e01940298c811d4e4b8c7428581190516862de85b90c920d642d08776994f1efc35a93450f222d242b58297021a1a1c1ef8a3f215259a23e7c54f299e019402987cf1903157c6534c6381125d643e7d10b230e0d1452547398e720e323a7c74f0e8a0b14176454f80ce17742a780650f9e2be455891e914ba320473747cf9b2a1f3c03385dd0a9e318c5258a63151a2abc1d489e5143a269c5528b3503ee32ea631c54f1c0616047638f6914a51f3e2a780670f9e3654701806514660c047ac8c63134e28744f28aa51496298c546965b12a60d3c8eb9703077e446a631c06506023d645198e6d18c63b1e2c094d498c716f42dc830124ba318c4954e6d80ca0c047ac8deb14664c642be8f4f1d8e53544954e03955e296cb3a8ad914e62a746e3c75500253656032854f23d11f3e3df91b88a9f019c32487cf0a9e464ca7b4b358f021dfc7368695294128ce183912e8f9f1efc6e342158f9e0d641808cd10ab2527419c82150af60f4c521815b23e11f3e1ac90051b2a4b2a2a7c0651bd6019c32483590eee45cc701854f1b2a156407988e7166a1f3c5538a5315c62434519841e8f9f01946f580670c920d643bb91731c06153c6ca855901e6239c59a87cf12fe25f440f8c112a1e1b847e48aa51b1e2aba7e4d0c9083e296a6cac359200a3f223e7c0651bd6019c32483590eee45cc701854f11ce2cd42ac80f31b2a2a9455495bf14962a3455786951b1e07141a283a90f9e490440e811f08d259ba6cacd950b0253547b4ca4914aa4e4c5284d95aa3e296c575879f083e0efc4108f691b0d2cd61ac830119c248624a4d0590bca13e48ab8429173a0a2c23985df04565122133c393111223ec25483f120623edc8ce4067966a099c032806702be169c6ca855f1291365659a805304ce019c0af85a700ca329c4a4d05115ca2ac45798a7514ba2a7c2f88049038a037c81b8949104a3652828cccd2b325a5c4c08943000a3c9e53b903714bd329e084835b11a7234c0bf4b3586b2099c032806702be169c653855f1669338e51f93dc994f0d64033826700ca057c2d39489194e5664848969712fe384c30c843d0aae042459ac051194e56648489697130623fc9718ccd166a4aaa133c06702be169c03282670c9e457c6718eef95162ac417b88c299c74b8c666800514ee297c5b78a4684cf0194033815f0b7a16e41ac82670b431534671833b067a1d64181830507be0b241688f270121099e1ac806500ce057c2dc85a725961ddc13392e30b422a2c5588af314ba2a7c17b8393038a13e468185df11fe21b22d0cccd1dde16845534eef8b42586c52990691501168636b85e50f3a25fc7138e131c3e186421e896f0aae573c198911e84cf0424261855705920b445978e3f0d11019e03385a104cd3aae13b838a9d1715ec8ef8574932f2bac578943714e5099e13394892a123e548289599132d1686033806504263a2c65395992122157c2d083011bd63bbc9898eab0b4e16e42a6928d260a3894102833f29be0f44a9c86029d5701946f583012b3242441099489257e3aac0798559293a10f471f84150ae61864049857d1232078c4c0833f18be0efc7225313a6762aaa755d5991d564c4c54c8a5714de07141a78049023e20746228d24a62738b4a1b8a609d572b9c54b8a5514da3fc42148eab206d407e3468e2d203d4afe56a8a6914a22a4c02481c5069e13e481b9213128210f440f96ad0ab14246a449090a5575c947f885dea51b2b545698a511526071427c8c66994f329c5584eef9bd60d64802854f1dde3f262dc85bd0a9a28fc668454f8a9e38fc20a8cd1042a024a777c359200a37ac180855f00a2156408890a91f9211fc20b93b30126) (ReplayFast.packedGroup 6 0x35d4a5a524b812a0b447bd86650f6616ec3ac924aa48f16443c9800f248d4d7eb058534a6af16fc6365191988a13e48c853198d8604ca2eec6430bb94b1e38592c6a5f71c24b60521988ba46828f8c21d06b23e2477b4e29950a297c5418e2915113aae8c58413234110ee21d81329c03123c8e24bfd8e161a22021c04500860244a55863f0bf21c6a244c57b0ae605f4244436580ca03c41b285c107b2056446d8f110f72245c1838cfd0711245e0ac83d90b8202542ba8cfd20463aaa1b2c0f100ca0d9432187bd1c0254b42eec6fd27410d96078806506020f5448b85dd003a056c5fe8c97071216fc9d388670f722e5c1b2491787aa17f477a822327aa0374b26863a8bbb03c41ea830100ca177448b85bf10ce4f5c3b593b88bbb03c403285dd0b7e219c389809121df08942fd863a9f2f3e5c54e4dc5803e005c22e87131b893d76346919523fe3b2a110c5fd060e005ca7187130441245e0328bfd01e23d3c7ae85fb0c4a34b4a01802112a6024c4808937165625542148f9f0a0a4e9448b4f5d97fa01940788f4f1eba00646528c89047a350401086cd0e0e252c844c5e72a093d7607880650e22024c5868b2b20512ff603280f11e9e006c0ad8b5b002a15ec388848d08fe2cac5fe4f4f87ae4d7a5f6ca7317da2a7279bc77d1d0e25dc53094d71491177607880650bba178c2fd8d2d0042011402189530122024c11e863f0d9a541449b45dda95609dc9a7935f003109de38884570c7103c603282771bd617ec2fe85f901e205640d9931481e303c42ee80650c8637ac2fc85fd0bf61d6413b8f370b72318c7a7801507a250c27a7c5fd0bf6254c4a88ec712553cde2e785cb1eba138c26c84e702b6551c31f8f4d2046087417692bb174f018c3a44439844a18fa1b2cc5f1e9e558a078c0651bd609dc078862924320d942dc947f26c90d960328deb01e2486413b85cb2a8e37ac3ac80650bf248640ad85fd04ee172c7a683bf0afa191c31485e30b4e0d945a483b30cea3cdc21c876b0676040495f8e69211243bc5d380df149247c452a50ef8e6a4bea664cb77264d03c60328deb0bfa17ec3ac8277199218c427180452742173c0ad85510e72033c0c18c6301e133260328deb0bf217f42fd87590bc609dc87780990b72139c049815b2a8e3d342be8cc8a1df43bc52193390c7d43be87793a10c7e02441638c96a1df56b416590ee842b056c10a9326a62b025404783091e9933b66768016a627123c20c95592251394e729879ca57f42749ac52a389c6139c31c52798da22e3a841cabb297e150221dc4bb08753d862e7940d23413d367b0838e932f265c56c4ec9a5de29d2734caab297e2b5452b8a6f00262a6272cd2bf15552eee0ac8e8a929b09ac35c86828e6b41d456d438393be123c4ed427780ca0e0c32185dd0e6a17f42fc894d02b62d6c51d857b2046026423f8276929b500c4a64a3b82b628ec5ad473580ca0e0c3218bbb27121cd267ecf4f0ae9317e0388f4c977701941c186430e6a1bfc8c586390af6115c984473587062eec032864307a64d3a1c1c065070602646f585fb0bfa17e4049815b16b615ec257873517fb408c13bc5a504ee061c33a4735870637ac03285fd0bf6024c0ad857b09ba138423a8b5b095e15f42fc87590bc602645dd83bf276619d479b84391bca332432386290ed60cec08092a3174e422439a907501be295c52a8e5914891cd65fe873526ae317c28d926908521a3454c4cc9877e18fc19a821d019e42240688cc9174f42245d38bfda97e14148419432974f422428e88d111ae2f545ac94830e6a41d45ce842903ee5214764868d14dd1cd65fe88d086cb5384a8483650e6a1df44b58cfd17aa520c3d0842929450e0e03283830bf2521c989815b147749e473443839776537c5dd950d17760e0c98a857520463d3c95d438380ca4c545dd8ba702b2056c1c193191d7228ec59b4ba780ca4c545dd857b0aea12bc2478a3b0b4a536c0c28ba7011e4c666419318a69f46845218b850c754ce6168871aa4d31984b49879e977701949a786430bba5bfc9349403177651dc99c5269a69e1774b7f80650c862534a4586ff230e18e422b8223012525362fd85fd1a5a25344a9804312aa01144a889010b0216ac934863ea9171774032864326720c1c676801702b248241c483bd030e15d299cc5dd2dfe01943219339295652a4a45841316ce15ec38081530c76169416084bd096a1d22a55c043008a18f2a54c5730aea05648d0841300894ce6b7f93390dea3a8c4ef81531801522e2ee902300ca190c31e86390e023dec13b81591e9e0e2a586c4571619521e90c8064a9072a3c54c8d9b152d50be27084dd1b75506600c80171905500e2fd85fd19054d3e032934f1bd61d642fd85fd0126056cb7f8b5b24122d229cac099012e46642b953898446461a9accab1153e29d452e801315b54d5ea4b92faa69f019498a96ff243237aa99cd6ff197a01a400c8017008a4ce299dc63d0c720b3c38d5339a80657ba98cc45d2bde1c2c00b8c891a824fa47cf823d00421604973531580ca37ac2fc93130b2a39a490c531380ca2d6c90c52bf8da22aa2110c63b0442077cb4493a09f4f16549d98b490b2e2c5c1358fa696eb1d6cb628b750d7a1e52920c3591ea548662fe85fb0bc634b44a6802112a6240449b91f18da2))) (q (q (ReplayFast.packedGroup 6 0x424c92e96e31a8208f400a8e0196de0082675c3db277124ae0af8ce3277e24ac3b987b90f7a1b0c5b982f107722fb47524ce386062db25f6c27b2a291e1e3c391c490b35a74395872d2be239dc42c4b73843a4f72495c15f0c8e190c3b493570f66410c3d7941d29a60f749b7801512551f2e0af87770a66506c1829143018618a419d467f87aa37ac18085fd06724f5c0938f4c854f057c2b08fbb23064acc3bb87b929c21b0c099852d13fe14cc2be858f01a2039c15387cb0b4e19fc5398aeb15b22a244f5c5e7264119fe682897112ea21a447f867f2ca22a1233fd02f068619fa3e5d3bf0c5a1edc1ee91c51b621e1e8cc942f048918b69df87110c5a504c6d842a782be0f546f583011a6e18943db415f82be16ec8f7855b0f960f546f584152c7509960fb839305ee4f1212fd5f114a2259c534415f82be097c3dc82a71caa2a2455f8a9d15c6111c3de826513d60d647ab878693d70e4c5f642a784be1ee40af87bd15c62afca70904882bf057c898825f0f7227ac3de826516e60d041ac876d03fe0ee415385bf0b821e9c4e496650afa4e742c789d10eb217fc88a892b0a66005406880c32a9a1a2c33fc0a919ce29fc6758a5e854f097c3dc913106b207fc3de876d068209944f58e37054e106cad4901b003a3d644f98eb90af6380417a86cd0afa04f4a3a827d0cae0ea43c0897112d6389c43488710632472cb2790b1291e0f0412a81cd0502546442b868b10764bbc83981fa854f38dc12f87b913d60ee43de8533283641148a1857b0cf219cc33f87b7054e0f6c1784b7382be0994898825f0f7227ac3de905b0eee338c2d385bf0f561e9c7ab846316e6406c29289f30af224ac093830525e12dce1dc81ff12de24ac18292f1066e03cc06185350afa4e74a3a8b730d16339c4b8897511fe55e466288692c9e3e042a48447249e2a4a671c25f0f7a1ee40af89eb04ca416c3bb913119c61e1c752807300de140cba684612b1624ac182914325e24dfc08586792e2a42a2495c02111e6240449588eb069e27ba3c3c25f0f7a1ee44f5826520b61ddc3c38ce3ab52149475c478784be1ef43dc89eb04ca416c0288fe51d4a01cc03785032e9a1184ac58ce30f0e50b48aa808e99c70f741ed8ce2a0b7193c7ab809c84cb097c3dc89eb0f7a15841ad87770c9e02742df85c10f561e9c4e4962d2cca0864132939c93d70f545cb8a3325f2416a458c345068629120afc25f0f7a1ee4a7086c302be15841ad87770c9e04cc29685330afa039c673897112e6384c4a189eb013a2dec06e86cd040a5a74b5288b115763b5454749eb8b7e17043d5856b08c658b4695821901220cdc3ac841882bf097c3de87b902be0d647ab89eb16f60f5418082132dde5a0a4f5c25f0f721ef40af83591eae53845878c11220611d44f589b713ea28b456f8ab7152a294c0e281fc93d72c3c4b98925182227ac7b989bb13f228c455c8a972e4a07f2881c25f0f7a15cc2bd85931b523684ba5815c93d70ea45428a5705ee0d144f54f578b7e17043d5962d04320cf419b83051ead057ea70815f161e25c44b99201128629bc5308a6b1daa29b2849c5bf0b82006272acb97146639547498f9e9f571034ad4415f8752057a796c57d11c13a4e2df870d091a44442bd85ff2611395604b8faa83fb13e447c893f255a177c2f08d890b5a07f24f5d489146a27f44df8a5715762a6456a8ae704de59bc6b189eb084e25c406d91fd112e391e6948e4383e235fa71bd581273a4c423c3c7b7013a1e1c97c84e11c5315ec6d491c48f0f338c7bd8e5484cb099417282d284bf1e1c7148e431c8e410c71b8fcb06b21dcc04e85bf0b823e7c66e801500324fa49b88017047a097c0104e478f0e2e5c7234e438f0e3f2c7218e4791b60f5497c88669c871e1c7e58fbb1c52410c71b8e430f661ec497c85a70b821b349b88f9f19ba0054b71801924ba4fa400b839900420b844b38889235e3502721cfcb07ba390c3d7809d0e1a1dcc00a83232cae4712721c3dd0b7e4dc47cf80152dc60064a69925d00420d3c4f7823c9c6f16ec3e54913a036244c3424e29a63e1e1c64c85c12a5a2c8c3c386f70f620efc64c85c12a5a08bc32b83db1f7654c4abd941d1c6e3e7c6a080152dc608f41a29103110600d446681f723ae2222489d01b1a9a1a223c3c7870b7e1ecc1ea891297d3158472349138f0e16fcb9d952d0f5e13842b9857b027a15f404b80990f662e14b4d86cd077e02743b983591c522fa45788a73153a55b4489903697d346f4a6547878f0e2fa438c87af0f62170400c8015002e252c0108867077e410c9b88f9f1f760e64347925d27163d425f4ce431f762fa2721d5c120412fa61178787263e424c79687b30f622fa42d385c12af61b3466e8015002e49747cf8d4127d25b8c1cc834f1296220c01a88cd038a111c2f691851d26390c432850d0a16161c2c290ce9e5b0efc1ee941d29a6337400a925d1f3e4fa49b896e3069e252c4418035119a440c0e283990bda2224443888d05ee21a444b8c1111fe27dc9cb8f2d0a1632b486747879d221e1a91ad64f150138c66a681328f0f48d47dd87869aeb003c8b74787a4961d6c04a86cd05a23dec16282cb0cca491c3d985bb1eae0c04718833d07720d041ac8e2929c21b0c3c381ff13ee0e6415389710152057c9ce8e2701a2) (ReplayFast.packedGroup 6 0x18bc091857308ea406c42c80b50f6e1b3437e88e0a2d317ec2fe808e90b315cc80d857502be3a548ac972328ba034404b8e3700e6124c36685fb08261d6c17a8afd10b21a2c3ca839122d22ba4577868d15ad45a61a38c6490b3520442c8ce515d22b5ca1b8a7090b3256c4b08c451286216233fd17d0ebe19fa6d8c15f1ba91d0e2b98099012a20e41bc462d8c5e048c31686fd2aa24bcc32287af0e861cf409980b50b264e742c7935507ba36c43c3801b07722fb2748cd63150518b60af862d0afa1644a7091690d9a3a443af917d92b6258460889430efa2bc46c58a9ca2d3057c317862d0b2237527efc7131ba933a6a708c110ffe3f7ca7c8ce9171653aa7efcaf115d6398456c462d8c5e15cc80d847502be048c31688e10d9a277e05a87b691c35384470875f15362bbc57a8a8709f20e7c77f48e192b625843ff89432d3a19842f38ad51b162a4a316c15f0c5e15cc80d8575024645bc8ac80b50ace04bc0bc945d0f6e01cc316462f93be17042df86fd0c5e4e84877843988ba10e2317c9df2aa2057c2df85c11b8a169c317857d273a09f47ef8ecf212623827efc2a91a861d7c4e18a0114722a6c55e8ae915ae2bd42f38d0512e225d471388ff1b06176c2ec8e0f03863f7a6a1c95b12c6304447f947b1a0a3b4c4e38a05157e176c2ec8e0f038613cc7ef4989989a304468294f315b118be4ef86452aa216fc2e08dc50246057c3178ecf212626247cf462f8c5e350c90e81329a8716fc2e08dc50c5e02440af81231a8654da317c9df0b7e17046e2812319d617ec37e85c10e861eac3179120a1b734bc52f462f803a104c317857905a60574037827893bf057c2d3915513bd324e389821b0c76324c31f49df93be16fc2e08dc522d217ec22e917d0b8216fc6a093a1002a00844a584f921b545f63898438a2d3277c2e085bf02463e048d08eab081a503a4efc15f0b4e277c8aac57d0b2253848aa8a9b15de48f457a51558ebe256c608877d22072bc470e8a9c93bf057c2df85c11b8a048c4ef93711d9e424c6a080150042252c27c90db04c61d64718823d0a6a1a3406895cd005a51b48e480a909260e444a884b10f29436e0af8ecf0b7e1704366823d0d931a3436449df8b7e17046e2812302be277c2fd8e312a6e350c04849df8246277c0af85bf0caa1b0caee813308ba104ca074d11982221cc5878cfba1622a224efc713024653bc8908625a2ca103420995cd22b1048e4ef812284c716fc2e08ca48247048c82d42158bf62c3400c4123824618940af85bf0b82371410a857d273a16442b582631a223b3c470c015047a3e7c4a58cfb11c134461eb95730121098e37e85fb26f6424c60a826305ce1cf416981330c5e106210ac5c10b7e371409186250c8a1bf40af93ad16ce117410a8ecf002a28fc11e96e31f3e252cab786951d1d08569d6809106120852312cd1120b50916861875b0bfa189412287b7096251c2861c3070e7d3d5e6bf917e9a2316fc091815f0caa3444a9181331c624874aee90929a2317042df886702be17042df8dc507ae4ee41108b670122056c9af8d110a592d9e2fd8dea844316443e341238246406c5b385bf0b82088467695230dfa46849d08f55222a02440ad937496cf3d3cad4901b04ee2d9a110c1230836057c2df85c1208e0884a9191a10bf635347ab932701224e843d3878f2ae1048e091905a84ef17ec13b505b9e9e2dec1ea83010e225c144334e91a9c219fe54d8aef22d22bd2091c15f0b7e170433f86fd1d224e843d58ba70a6a14b42b38301044a048a824c4fd0e9140be5748ad70d2a2bd25d3d39d0b1e15b413182e709fa2e9c1c5467f8b8216fc0af88670e2633ac11287c70c7618fc33f916e9fcb2b5c70e8a92866346cc4c641ff94fe472c308415f82be07fc2dd8b9923de116c22c8fe51ff22d441988f109ff34dfc2498e8b00e2430a7f2c15f0b7647bc22c845b0ab651dc7f28a3b1e7d3f960af89df96a21c1c2fc8a33172e0c2474989df21263fe27c0c5bf0b824862007c76b0266003c3614f578b1e164488a86c30266468276dc1c307e53a4676d93a09cab07145284e378f6e06ac745857b1c03104c7aa4d479a0a25cc4a189251abe5a745c58a68992717ec22e492b8bf61d6a33fc5fb22c90a9e37e8b8284f745f47138d4710b107fe0af8ce303fe17e43838b51228637ac4ef848f1ef225a47e58e91273a1ee44f9940e83ff0a9c0af81ff203609ec33f85bf0b82548c49580710b1e4dd4b32959f0eda33aa495c435222a5a34849467fa0363eacad485fb091250743ad87b3064a1dac31e427ba036057c6718deb0bf64454ad4858f0b7e1704993809110cd07fe1ac835b02be338c33f81ff0eda4d5c675827b0b4e1704849801524ba5b8c6a0823d0bba380213dc15f19d64d5c75287b300e601bcaef41ff82be338c0ff916f0a5a14cca0d858f208a0c14061827b0b7e170400a83db24d909ee00e8e8b192602645c1827b05e21b0ca9d467f86b6057c1ea83010cfe1db43e5d35711b633ac433467fa2de14b4a0d8d372dfd0a9e0af82a70cfe338c3e5901b0a5624ac29294590ae644a458981271c6e548c3b991a10f563f0a495d1830eee0a0c98c47cb82be0a9c33f805119c61f2c49585bf0b8238dc3b987ab0f4e58b411290db2cbd38de2e085bf0b4e191c321876919d6)) (q (ReplayFast.packedGroup 6 0x5648cc90c306fa0f548cc8387276611fc66e93e91a82005cb39437d86fa2df43ca42e78d9a2382062c0c5044215cc04c8839012a37ec1bc417985ce4122062c15f018a1f1c1108573013220e404a837907ae1eca062c099044215cc41c80950aea45648b7837902f20314076812f012a02645bd8f7b01b914fe3af8961115e4dac4b188ff1286256c6229489136e27d454a8add15be2b4427c868d1c3a44d436487330bbe5b3c369852f837a4672110c5bf0a5e163c27e939d0afa0884aa8815f024616ec2e0808d129e20c454d8abd15d22bd4570870505ce24dc22385ed096e1d2454383990f561a2c14c878305a614fc4b8494f8442048c297939d04fa15f4aa885bb0b4e253c1548d430ebd253e2e085bf0b76169c8498cdd27d200546a080171f3e111c4a58883006a23343af895912c630ec8c288ff22fe1b8c3728e0f0ff924de2df870507ae2e9a297c2212aa217042df85bb0b4e048c0af852f10620aa43a047df99ca256c4b0895912ca24648c287e510b2187a3a1d3cb11d514be3a182212aa21c840af85bb0b8216fc2d381230a5e0aa48498015002e4dc47cf823d0ebe252c1cc8f828a5f14bc20d9459027a1f7a409c9b10ebd1f7ea44887d126e009c3ef8add14622ae454b8a8315a61d7c223834712b625844ac896519f222bc8c287e523a2131c23547df920a2b4455a8a9314fe111c1a38ce52512256c4ac8873230a1964a47452fa912144443e8937004e03442978567022a204c56e89f915722a5c5418ad3088e1f7c17b8dcc9027009c4828ad114522ad45498a7f07523bac1a38ce501624a249288c3b01f61a74409917e926f253c48289371505253e53f893785ee0d1cb1549058d2a351243ed48915c6271c51e8abf153a2bac56c8a89088e1d7c1a3895b12b2259467c91850fca216637191d080671524019861e8f0f2b8456b902f088e2ba42f68af51402270c1d48b0f2d1e25c420e8e27198a384c9008bf91a1a187c0e5850d10f91d0e3a1904728b24c9c0a982210246057c04695510b7617042df83d506022c8c84a88670f4e216427e878700e9216620d843318be09b4acd478785ce12dc3a487ab24b656823a1c5bb02be14d42968567024a04bc99442a385d6094c151874884db0c1c00b826d29c60e1a39ec39f15c50e0e4a5802112aa24dc48294c712a10bce5748aef15ea1a3c31542218b4e057c8aa82210b8216ec091815f05e6106ca2c867f07051b1e77991b6870752241c1467f9b52301cb8b8f7085e708842dd812302be0a7e12293cb2dd908860af85a722aa057c091829f0b7608843ac867f0d8e106c208860304da0e1c1c882f32d025a3c3af895b182253e2179c15f02460a7c11087590cfe1b1c208860304da0e1c0f1911500e651642dd85c10b7e42b43d394ff212a0bca363c12304421d640af829f0b7614d42968567024a04bc19c467f8b8216fc84980170c0509165748aef15ae1a34315422182be048c14f94890b76091436687a70442106c1c294e10c561d7c4ad8961188a250c30594732d3a2b4456a8b2115250e1685687928443057c091829f0b760884a70862b0ebe256c4b08c11123239ba14fc5c10b7e16ec9bd83d729c63b3c66e93e9002a59cc6a0424582be048ca4485bb0f62091420d829f07075384315875f12b62584622891928e6182c5688ad515263c5c569429f8f620914a2c8153208e4c9c20d815f024616ec3ad90c327620e1484984330d161b1c14f82d3040a0e0c315ca9b157a2ba457781cf15c10e0ea44875f12b6258462289190c162b4456a8b3d15a509160af87c70443048c2dd85bf08c6057c3ad915922de084c2b390c301d6424c20c8571090622b403a41238246091411085f9293216ec788838328a21c1cad4862b0b263a8ca6d83dd27cd18be89d8a888c5702d47884221848a048c2dd8f1107065144ad4822087071c1c2fc85bb1e9e44445b093e6848b048c12286fd1e0e0f7409185bb0706091437e8f070c56163c31683db27cd18b62dd809908b637943c3462b848a0e0c09186fd1e0e16ec60d427795b23a3c539424584ee16440af94e1048a15f43154277848a0e0c09185bb0ae615d480d8379035230142aa84590aba5c9c0398ea4848b0e0c09182450b7638dc31682772b525c8c6d8462d8b7638dc0af93e71fbe16443a14383824616ec82d424582be09142be859129c20e0c315c6cd0cfd0e0e2c8815f024616ec6ea4245824616ec2b98575203609141c1862b2c2e376a1c1c5bb13bd09162dd85750ae6057c7a78b5b02b246646418245002e1c446ea41238c5a17e409183831e225144ad48221293211746b783dd1485088678880b50e0e1ebc0af8220870718b438385f90b7e170413183830c4a43bc7c046258e0e17e4312848f08ba35bc52182c7132a1cf434146258bf22ff47ad82c913290e0e2df85c11b8a18b42fc870713a2098c091815f0c5e1174312801d091e44941c1462faa164682312c45d081a18948b7462d8c5a18bc091815f10b216444a78fab2b5253a47aa91838f661bf43e3494f90b216442be894f0d9a1bf40af94e10cfd253e42c85910afa057c091894f22fb56c44c48cda929f18bc3168e371b42253a71bc0971c6d36863db83db043a4e8426e863e929f18bc3db812302be4dfc2bd8da10356534406693cd06ae253a42cc15f0c5a) (q (ReplayFast.packedGroup 6 0x47ac622907315b1131e6a28ae2805b17042df85bb0b4e2e5c849802c841f03142df81ff0dee048c0af808d070655442dd84630b82169c4b7802d041d0e0e2c9939d0b1e15ac75184fd05cf1a141498748841f118c4b7875f041e2a746a091eb0d160a7e134829e841f083c3af8961115e4dac4b188ff12b2330c4ad8c4d1822118c4b7945523d61a2c134829f26e200549f4823d2e1e0e8c8058883006a34348f38e46853f352c048420fa7962a02016cb97166600546a08cdd27d23e7c01688cd110600d42238ce5068e0ea44ad896112b230ec626891919860c64686875112da187c14781cb1ead07fe0af85bb024616fc23185a7018a07fc5008a3915363b3c5708abd15de0aa45cb870f088e13e40c7846b0836083c110c7c71f95063e27c8447115222bc661918511fa34342a486d90bbe14340c781c516ad083e2c8915922de25bcae68567090e039c0758091162e4eea0ffc1ff0b4e1d7c4ad8c11041e08842be8d052205083e0af81ff0b76048c06285bf0b821f1c107875f12c222bc4ad8c11083658e47e590932d4508860af85bb1e6a031409185bb0b7e17040ff820f281e121c110875f12b63044231896f0a6a515407380eb23d601d434595b32d45088638793cb26e1083e2e085bf0b76169c5cb8b33212600546a08cdd27d23e7c4668883006a00842238eeb068e3394016962b09f238744b0895912c602c40b885851232330c8c288ff0a8242e436c85df0ea206f410741ff818a16440ff878f0f262c5c0bd81830af2406c8ac41ff818a08843d387ab0b8216fc2dd85a70246057c0ff829f0ace272214fc0c502be048c2d385bb0b7e17043d587a7044207fc243848f203616448ac80e701d62c5c03a903b0e8507fe2c896650ace14442c895cd22b2106c08a829f03fe2a644f08a19151e29dc6a0875f068e0e4c17b82a912b2258c9288c65198623fc7ea90eb01c6202c3fe86d9089a46120ffc5110b2257348ac841b022a0a7c3bc875f12b625844b28c4d115e1f949b581ff13d24fa455d8a7b055213e470e834708d611cc79584a9088a1f6c40088ef0fda163402584a7025507fe3af89591986258448c88af12b621cc62281150b2257348ac841b0af204f42238eeb1a1a11ac8c280f300721d443aa850d098e187c10282bb067e0cf45ab875906ae066c34086890d1609541b981fe853f27d45168a95156e2b7c540834719ba13e41c98ce505ee0aa470e925118ca25844ac8171115e330c23590eb0886412a110c7a70f5616442e08b972a8e28cc849873f0eb651bc75d86bb0d0a4cc42bc420fa452082a062c20f02be03141738af515360884091838317022a1c14f855d07322964315857d273a09f40e28a87073228e450089c31a0a0bdc1a2897512ee4abc47f87e501b6178489d84a909de13cc8ad462b82be048c5c0855d14b215cc2ba8b2f027a15640d480c927be3c1c1df953d209a3d421c1c20f05ce08844708383024615cc2ba8b5b165e05642ac93df16f5083e0af80c50c562a1c09182e705e61c8455e8ae915ea2b842f68a9b147228044e1822105ee1b142be939d1a0a083c13e897112d625d44bb850b0a1a384c43888ff0fca383c22385ed196a187c36686e50dc63a5c3db80870fee0efc431882d05c64692362c15f018a18ac54382e715ea048c55e8ae915c217b454d82210aea04f436285850b0e2bd45748a391402270c56b902f2a8209bc1e08b3f21e61e1a362ca8705ee0e6451c8a0113863414107896b12ea142c286887111fe523ca9e8e0f04b2096c3e690f3161213bc2ec462b818a057c09182e705e60884315838387064e72315c0c502be048c17382f3044215d40ac8dfb10621c0c5bd42e7818a0884091815f0b225cec3dd85750ae62cbc3158a170ab215740d482e70b2215cc2ba8b7b2baa41148ac462b95362b845778ae90d9e13e42f68a3914022af431584471e2e1a4c34892131236384c5db88ff128211ac8ab903708360b64a2491590bbe4ab482285ad022a1b1214fc7c72e6d0316062859110b214e49ce827d0afa08840918799053e2e042ae8d21138e28f454e8a8914b60e4c17b83471a2607146ff8c6512c6259406d88ff0fca178425484c509e632742db438387aa0e0a470c15f0f8e39b242cc0c50b220a7c091857d0f07348457189c7147a2afc54e8aeb151217b4672844712b625844b289190fca32dc30f86e510b10a7e062939d053e0f54110838386022dec90487050e060564433437d95722a5c73d8ad2853f057c06285910f8e0f5411087b2818b088409185730aea2cbc14f80c50ab203240d493df16f6406c1bc40c582be03141be82210ae620e426a840f2baa0a7caa88123011a15d409e95db077e3acc3ad8d4d0e920b541a3876312b6259460888730fca33ec6828d110ef60fc21bec0c5044202d414f955102460314110857308ea15d41bc85350a5a4114097948928261edc10286cd1a7a2e1a062c29f2aa208842b980c50aea05648cc8b5b02462dec36687032c6e005c11e8f9f122a363c4a5429f818a048c1108573165e15d40af829f0ab206a485484e11baa2dec173d01b2e450a7e110837d053e057c2b9847505ce37521bec123053e057c06282210ae615d45ad815923320e0c00b84e11ba90a7e0af82210ae6048c1be901b053d0df611080c50aea15cc0918b5b02a6) (ReplayFast.packedGroup 6 0x12fe1eb8501005a16ec2df85a70e7e04cc9da8495097e442c23a857108ba0244a30830904aa0b1c3ad85e30f0e194c11484d715362ba4577911d1559135e3af895b12c225643ff891919864bf442c84d701e641acb8c866a90b32a845558a8d1e2e2a9a3c3d4430f0e28e454d8ae915de2b5c55684f9232a1a34214890f188a2edc47f893f08e6177c75b87328f0f0c243af895b12b2258c6228cc3187e23fc802833f06ae03cc955971d0e8641ac547919515691d0e5258bd11a751cfe1eb87b10f161cfc0ad89208e7f192c0628dea8e7b2a1c57a8a591a0a4ba489d462f92b6259460887e51676341431746f183561b9624e857a8d971c14b8a421f87b6087c181833e8d8b05c43ec88c51a9d19368458a108c571c3cb8a425f84be2b5230ec097091a47122b5c07100de276c365848f2bc1135e1ed9420898f2bac5788f7315c5127626e84131d1505760388483011e05721d0c3d7074112267b492d288c71b3ca35825d0ccd0e0e1ec815924110de6578839f15090b9e6b38b9503410a5626481a0841f179c721850e83ff128c24e85d882f3143c544415f95d6179c56c41238f8e33aa062c5fb0bfa024205ac7c70f6100b60af80b5018a00b40ff8f4b15ea1bdc14a8a870246027456b8179012e1b142be8593273a163c6828ea309fa25c43a4886905d655d20bcc15f016a031401681ff1e962bd437b8295150e048c04e820f0afa164c9ce858f1d4605e4246868504aa4be41df950282f305e4418420f818a00b414a837883ff057c05a8a9b15de13e40168ad703fe15f42c88af50d3e12246b241ff8246057c05a8ae115ae17940ff809715362bbc27c8295150e00b40628eb90ae60e0cad48abd088e0bdc10786cd0cde2c6c73d869f122a246c57a8c4d176e45643ca846b01a20e4430e420f805a18ac2ba41ff816a057c5778295150e00b40628ad703fe2c54386848d041e16442bd8f0715ea04f41df869f2a8107fe0af80b5052a00b406288310e1e07fa14ac0b5005a03140af96f1172e118c14a864d1061045e54e8abf18f62b6205ac117098e048c0af808d018a1bdc016856b1e0e5144173845f016a06bc5e642e78dee2c542468593273a4e0475184d705cd02d6062802d0dee3c1c09180b524c115ae06281170dee00b42b587b68d8b3ae42b98575090e053475195c48ad70f742b580c50ebe256c60886c51c662c52362c1170ebe256c60884c70246057c04680c5005a3d2c37b83790afa164c9ce8ea32076572406286f7005a02d43db43799d7256a41bc40b5a8a20b0cad480b50b26163c75190488ad7031401681171e96048c5718a9d157e111c3af8961123215ac062802d022e3d2c0918ae315b231e43628205018a00b437b857b2b02123c35c903b282a023a362c117018a00b437b862b83561eda2b5c15f018a00b408b8f4b02462b8c3af896311fe258448c895b189a131c544808d15b23d2c54e8447140a28f439086570f3239ec63c8205057615ac7cf84c1162a1bc42be89391c1e021a2b5cd3303d659fc174824d04960d5c02844c7818a00b49e444898d9a3752231c70d091a2e4474943839d7215d422f81a917990ab627c828b22ae1794a2690590c320ab469484450ff90a7e6bf8894841f00b40628123162a1234244858f08c2140cac5411782be00b414f81170f8e1d7c4ad8c11041e0e0c682857d0aea06ac3d94383805a0a7c08b815f0f8e3a7c062420f841e0a7c08b80c507061c349b88f9f068e48cc9444383853e045c0af802d1ba9045e01680c50b22045c8988892853f031401696f1052a083c14f870d20bd0a7e0af80c5005a5bc414a87c707aa1ed214ac5910d7a5a12107c15f005a03145cb870f012a07fe08b8dd48383128c23541178b225c8c75c95a8805b057c06285bf03fe1bdc091808d005a3b3c4e7955115ea0e0c2dd85c10b4e2b8454d8abd088e2a1c23181c108362a1c1cc8ae115360234107871d053e222c4b98d05022e11ac4558c45083610d414a84b327a50a7e5ac88af08d613ac9e98294841f1a2ca7e8ad716b241ca0e0c2f715362af42238a391402270c4b78ad70bca373414f868b038253f45ac8d8283831a2c75194fd02c22d6430681f91c8d045e27585d70e924f4c16a8a7106860fe2016c20f083603142df81ff0dee048c0af808d0706554439085bb0b82169c016856b098e045c3159371002a350400b93e9038223344418035088e3bac672834705ee25b463280b112b625844ac896312ca30ec6088c4d115e330c47f87e517a65724699846b2172402c14785d7219e348a315c657055218ac4d18a19151e29dc672834707260bdc4ad8959187647ac9288bd3182231344398cc328f634cc18d8585051e43ac3fc87d910b620b41408143291d18ae37b875f12c222bc9b589650fca258c47f895b189a30448f582a9201618ac4d589e914f60e8c6998347051e12a459f8b0909de1114235462b8d161d7c4b287e512c222bc4ad8c11088e11ac2758d050e921dec2eb82d5068e0fe208bca3d140a2a7455f8f9f1512111c77582a919ca0d1c1c982f718ca258492880b1115e11ac23784ef022e2d5a263c9b713ea28b454a8ab715c62a0439e8cdd098e3394345895b12b2258c61d8bd304d231344398cc311fe024469990b9201602bc1478d29104e40d459c456b8e3a1a2c263875f12b6))))) (q (q (q (ReplayFast.packedGroup 6 0x123c681852f0bbe573452c80f3036e04d210ccad718922a6a05ac75f016a02342fc802d0b761c3c2d389591986102410c908288132584457808d0b761c3c2048225216e10f455a8c49151d10260468959198617e438785a722ba086621e912082f3297c8e58c68816b00b4555808d0ebe05e421e83db016905e62fc870f224102d62d38959198600b42dd8aa10a9203cc046896311fe2e5c32584c30e8502362df802d016a1c14046806507c61ef432182c3096d02362dd8179005a0aa42d3821901561024046887d0b021e0a046c0b502f2023438285bf0f7612dc16194288813269c50e8aa1155252f45538a79151a111c3ef42c799b657d41f58abe843302d416385bb02f20aa42d38741005a02d416381792912169c2dd83d70e0a0c043328219068e33944ad896112b2304460f8cc30c9a4bf492692210812310210cc30104324eaa163c3d7058e4eb2363c95b12b23044661915d29c919563af8c13294915c65568aa9154a54a4557456d950e52ec5928a7a82f300b42dd80b50b8216fc6e2856d0ae2192c1ed94292b6245f467295f512b625642828c11294a057c0bc465394ee472c2f38dd08c972ab453c8aa51f7e298a2b8c3d7060208946f585fb287915b63228c9289af2ab45548aa5120a2aba25fc69525c902d605a802d06ca01942df85bb09ae2aac5738ad5150a179c54c84bf14de145e1c9955c89af02d426b8ad30b7600b41b28a8300ca16fc25f8a6d05c20bdc1c981f7068627bc9e28aeb077e1ee49dc44d7816a00b403285bb0b7e0d9428b84d68a8747fc6c445178b4e145a29fcab514ca27bc55f452f8a0a150a28bc4bf0a2e1ee467545178a2e2a4c53b8a612ad2550c54e4517a9c2145c297919515b213e4a5091508a5f2d646228973127e27dc6c482e114e5145e53f8a5f0a0313e47ae44d7805a02d41b280650b7e16ec5548a79154a179c346932114c612fe3238c9288c71d7c4b188ff1da6256466189611232250c4ad8c45249a14fc97e8c8510b245747db8d69291a1a343678b3d1abe1cb46a9843985be2cb221bc4f90886362429785de86fb40fc59f92990bb10bce5508123a13629e207cc2a90ebe256407c812305cb5b9454241238ebe258c47f8ed312b2330c4b0891912b631345f38c452912048c55489bb13f22ae45698add150634cc89c834707260bdc109c9b518c9048e3af896311fe3b4c4ac89611232250c4ad8c4529120a540918ab5109a29fa091c75f12c224644ad8c4d17ce31144ac868d1a6a356c73b89fb24e6048c4f48a7b2e620bdc1a39012824707c46618505231e30f4287903f150221041068b3c81f31d7c4b188ff1da6256466189611232256c6268be7188a522415483d701f22aac4fe89bf297e2aec5738ad515be420c89c8f9b0a8a2ec41a389fb2e122314079812314ae130c53740f98ebe258c47f8ed312b2330c4ad8be7188a084c55489bb13f22ae45698add227214148ae906b08fa11347cd844b1a5232ec07c8f471671084e3af896311fe3b4c4ac8cc312c224644a1895b188a0a541098ab515a241ac59e80f3040a2d3a109c75f12c623fc4b0891912b631143468d5b13f635a4939842304262adcb8c8e2f0d923edc2788d291142113a109cd3503e21d7c4ad8c450d1a49cc6b489fb1ab60d844ac8cc30ffe2f9c282918f22ba41acb989139137a34a407c8853116a401c12e86d304250a565508aa5154e0d1c346871f1a6a497c36781f1107d091e2f3850e824707dc28b851928f102d601685bb0b4e158c05a812301565bb43af896112b2258c457891919865b9447f92fd068e0e4c17b8859048e319494d8e1d09f2034428c85150bbe11cc9db81b7008e2adc529928120d5091e54a85ed1b59048e01685bb0b4e048c2be82470ebe554c4ac8963198623fc76985d91fe209b41798fe505ca179c14a42f395323b7c84142e58d1a3f9214ac75f12b6311414a82d39532345c56a42958ebe2584457895b17ce3f9470e8fb31b8630f4547426d97a22aaa123ca9b15d22bbc56b8aad1c2e37e48ca4123824602d413682470f5609e63c986c70f1d09b62dd85bf0e2602d4136875b0bf610e2136c5bf0b761704389822504d9091e2df85bb0b82371438980b50caa086c136824704361d6c06285fb0f2a3b84249857902a20edc1728d9c848f195410d8713048e0b4c14c8278848f195412393d684db1d64320845d082600742bc9641180e5c5a05ac2a90b8216fc2dd85a7005a0f5c05a86cd0f4e1c4c7bd8295058e09b214ad03905e653b41a38301067e305c3b180f31bdd09b61b0879307224ecc12294890ebe424424a895b12c2258c6228c4d0ffe22bc48c88ff26d60df430d961f0c320d1c42c92db190a27ec7db8d2910a622d412e8f650427199c14a8f62816b0f5c3d887c7058e02d410983d70f621f1c163826d1bd50b1e5a4856d115909b62dd80b50b7e0f5c3d887c70a0200b42e085a70bc61d64122875f12b625844ac8963188a1ffc4578919198623fc9b592fd249a14fc42c8fb704da4ecc3c582c71cce442c2b88b7901210b1e208843684db32144fd8d691a5222d442989192d960d843ca826d0d160244305860d1a2e4d0c1fd81f1151e2a642848ba908c502d605a83d70b7e16ec25f801d192e1174163863e897f02d4062926a816b0f5c05a85c10b7e16ec25f8dc50c95) (ReplayFast.packedGroup 6 0x246461f87e50c32531421e8bcd01e6042406e8b1914960d7c1c893b3038a355c11492db092a10e41fc404d805e1b2c017862b005e013402280992dbe5c52077c02f07ae4f8a026c02f024600bc315802d0a72011402680ab0ebe25641728045005a14e4077804d01561d7c4b088af044208645698f150a0a14e43af8961123252244ac8cc31762463c4ad8be71846311415482c701f10866077802d0a72011402680ab044214e43af896112861b3c8b089191e2e1414a44895919862ec48c7895b17ce308c15480f90b5a1f6c58488bd0432399453f4221a91214143af89590a1e2a02026c0ef008a025404c802f04422bbc6b98f7b05962b845cb8ae90d9e28e450083610a720aa43cc82cd0b5a16a404387fd11020bf453882e106860134443893f0e620f3c933404d94e20d0c17086cf1472270c1b085050f322f9caab83cf01ba2c641af8391276604541f884951112212c7098cb700990bf6574822913810b365cb8ae90bda1b3c66a8a9a859332dc54c42699abe3fd43498f8484c744cc643422181de0f5c5cb85050a72011401682a9012a0264a44875f12b625844ac8c4517ce250c48c8cc31846463c13486cd059608841318bb10c320b1c180838f212a523480f961e858f14145188ae715a616b43f08b0884c728b456e8ad11ad2098a134c02f2e29098e56e8ad10b5a16a44fd91391681088629c82a908c503be01780ef02471c145b440ef81de0114017862b005a2aac0918aac84331b3c3af895b12c21ffc48c8e2f138a14ec6a4889504b65ba2077c02d008a2a9c556802f01dd04c624483a1169103be0168b9715520f5c0778aab16422a32077c7050f761ed2022c02f277d00feb73919d167e0e541f84035872a2cfa019c01d0bf6190420991c4805f00b42dd85bf0b8200bc644909327d2005400b803300ca1774010823d006a3e7c9d292e71a8100d601987b90b7e1704017801721260054022802d00ca28fc6b785dd06ca00fc2dd93e904f242a400a8c890b4e15f42cb8df1243e03bc92e835b026100ce01785bf0b8200cc66e8ecf002e424c00a88cd110600d42dd93e9005a32242d3886726e2023617b8cab19ca0d1c1c9895b12b2258c4b2925125362f9c6268cc311fe1f9418d906b22ba03642268b5701f60f0440a92d106f900ce0178ecf212617042df8015002e219c9b885bb27d200b4644803300421bf4131834705ee178c6df4033a12617042df8015002e28fc0228d6f1296219c9b8802d191216ec9f488cd110600d485485a700661e9c3d693912c5a0bd41a0875f1b7e0e4c77189590be617d46329251198643ac7dc906a8067424c2e085bf002a005c51f80451ade252c4339371005a32242dd93e9119a220c01a90a90b4e098c2f18759067e0cec11e875f077e0d0469a925f12c625946df842b084623fc3f282ff05fa3edc1438b30805f0234017802d00ca00cc4ca87b907c617e43878b970b8216fc2dd8225224218ec3b5845d22864f5c24796d10ad641ecbab9640833b00e45ab40b58bf2191c9634033805a01942fc870f0b7e16ec16682c91ade47dc344402f805a16ec05a802f011a2e5c05582c7005a16ec05a808d172e02ac3af802d0b4e16ec154808d172e02d4055802f044200cc10c826912b2258c4b286c7198623fc3f2803d087a113483580f3043e3b4c2b682a9068e06742548b5684d31d7cb0e8dff142a27744ad895912c61b1c5f38cc311fe11346c9906b1c1e14ba10ccae32c8e3482019c02d0b4e16ec0468b9701561c8415485c1134e28744f28aa1154e2abc53c875f0066256c4b1844d088e304462688ff1a0a27dc2be85850d161c741348953015e0e6417b834718ca2e8414786c4806700b40468b97155e16ec55083db0b82169c3af895b12c2256410c8c111232330c3458d050a8209a42be87510e3a279c019402f811a10240174031883e2932017c40b016a00bc046802d0b4e2e5c2dd80ab0ebe258c47f8ed312ca1f944b0891912b6313462282a9089200f42618ab7135600c455d44c3887a00f41ed875f12c623fc76989650fca256466182a920d603cc10f84c3089a15b41a3839305ee12a494d8b568adb14143af8959198602bc875809119be106c4b744c38ebe2564661906b01e6256c5f38c23007a25943f2896112860aa456f834707260bdc77184a918ca294c87584c316ae29ac27884d11fe911263af896311fe3b4c4b287e512b2330c4b0891912b63134622908322ba2adc4d589e900633edc1a3839305ee34cc2548c6501b22ad42f28448805f023401685bb016a102c2d38b9701561d7c4b188ff1da62564661895b17ce3114a5d899f13ba2a145408a7b0ada15147db844b14fe179423e8f9b005e34a405d80308a5f43ac5ab440b811a2e5c2dd802d016a02ac5558aa7005a0aa42dd8aa1172e29e43af8c3112ca1f944ac8cc312c224644ad8aa1143a269c2d391850a821b643a891d10c3d02d62dd808d0e1e17042df85f9016a0894312863a88131c3c3dd840a816b02342fc802d0b762e5c2d380b50f8e265416694db1ade1a2c21e82190ebe2af45568a8715ea14142a083991e461dfa10cc95b0d8e304455789f714f102d605a8aef011a3f2c3a6808d044a1c3c85b843d172e2a1c0168aad0b762af42df85a7043222ac45488af0ac62a6c22e839305ee313466188fd09f2)) (q (ReplayFast.packedGroup 6 0xe4c0468721291220bc16342f38a0a1c849db96ec852b00b401980dd05e5098e39087190f6e0f74a69941d26e2322400a952f1295091e0168221154d0376019802f005a2dec1ea83010d9a091c5508ab9156e33944b08963123230fca62820501ba0cfc079841f149a0d5ca1a8a64848f00b401980450e4200bc5bd82630d9a1d7c4b08919138a250c8b08719098213841238aa9068e0e543af895b17ce44e428289f91376258448c8c4529122b4c23e8f9b04160bec6df4247805a00cc02283d50e4200bc5bd82630d9a1d7c4b089190e321304270830106c22cf410280dd067e0d040798c77052a0e543af8961123217b4b658943059a27148b0895b17ce259489c82470d22082c694882706f90a56016875f12c2256c622891912860a54552868d28d5098e3908045005e2dec38c84c109c21b340168aa715ba0d1c1ca876312b62f9c89c8959198625844a18c3b0a0a27d451689b7059a091c13182fd0d222cfc3fa919d102a227439883a10fce346c94180fb214e10ba1d0c5d10e510e563b1896311fe383c2be8b128707236cb9c437da27205140604367abda2b7a17fc44d06f90b3616f86930e59091e8b08c230e5a1cac94c919c843f0f643db4033805e3a54016821f00662aac55d8aef150a091c57342cb87ba534ca0e9510848f0d1c17b8dbf0bce2b52019c21f048e2af45748ad7150e00b45568615008a00bc1988a7118c20b341a0834514b2505c418871100662a6cab29195279a243c0808041176e0b2c6dd42cd87260bdc8298a391402270c10e82cd1062505c7718a58859b0e4c51c8a01138613043888b4d153642248ca89071222389c438886f0bee099a123c347005a087c01780450ec6256c4b08959188a2f9c626894319860bfc123818b07ba1edc366839507060d9c16683e30ec625943f296e712b2330c1b3818b12b61ffc1d0925f0d9239845c784f10342096485743a18ec625943f2895b189a0bdc1c98fd903ae0e8453442cd8ec62564661836707ba062c4ad8c4d059a0f8e55c8ad3146226ec4c68ee314da29541d0c21d282d0b363b1895919860d9c3db86cd05990d9e01e8039260227a2166c76312c2250c4ad8c4d188a0d9c4d58ab505ee418c166436787821d8c4ac8cc312b61ffc6268be70a0a308c1b38a2905ee0e4c771850f063617cc2fa80d90fa21f34400881501f626a21b3c5e706ce2e3a1c1c76312c2250c4ad87ff143a27945548aa50706497c1e08e610d9241641ff84f109f23dba1caca792976267c4ee8a15150629fc3468d690d921cb4278955723390bfe016821f005e3a5430a84c10e221edc1df82ff07061d8c4b287e52dce13044ad8c4d17ce0e544dd89f915722b4c699929703e20bdc25492d12e0e228a1cac76312b631144ac8395156a42048ca8dac872b13043b189650fca2564661895b10e62f9c2828c23231e5b9c17b8393095242c4451850f18ca02cc16c85f30bea2c2a1c1c76312ca1f944ad887312b2269c4f28aa115522a9469a82f7259e0e4c89d820f216231944058bc285ff1d8c4b287e52dce2564661895b17ce311453c94bb133e277453d8a8314fe546cb8d8f9b252e0bfc8ca8423050e01842d688a708a24572123c76312b2091c644437d8b52457217fc76312ca1f9469a828712b6311434692731ad25b9c4ac8cc312c2250c5f38505252e0bf459f86d5217e2c2217ec68d0d9248e439642e5807a00e493e89e8859b1a3436489fb0e5a0abc7c24247a7d2005400c801726e208f42828247129507260e48a82843f00bc0228b7b06021c4443381590706286a026c0150099048e2148cde81df2a6c2148ad6809b322400c80171a8208f44a5908900410116016804d008a0192026c04d005e0f6c3d987b70e0a1f1a026c0ef02462a1c017804d157a00b4556809501325c541ed870f1ef64d948e2821f08262f34079810914b20bdc1c98b291a050b2e21e8c48824703bc017812315de013455e802d155a28e4500809501322e5c7a783d715d22b843db85ed1ef60b2c1808b19067e0e44079810914b2107c56b881d0d1a311462693731ec64f1c30640ef805e18ac01786cb01dd087e04c8ff9043e024210cc67321f904c653c8a7f189229da077c02f026201140778ae70ebe2b7c2f68963187e258448c8adf2e2a1b340168619087a2f3407981092e3903be0178131008a1d7c4b0896301de246461f8add2e2a1b3401694890c3210f45e680f30212543a077c099012a00bc077813107b65c547bd9365238a11d43668045005a256c4b08919043217b430c843d04d33f6c5e642198ffe398456841c994ee465453f413181de0134017802d15422ae455d8a7b277e2adc07cc5ed244903be01786cb01de0f5c0178b97009a0aa404a8099005a048c07c821916f60c043668f7b059604c41c780dd067e325c1c883b507660d040799385012207243b1895b12c2258c4b28c4517ce250c48c8c3f0fca09a43ad81090bc608c4b8e835f2d96186c8b08229041a2104855841f0fc22942134c2a9012a02644d589e915722aec84a95fd14ca070c0de8268843303e40178f4f07ae013404a8099156e0d1c78387631ef6258c61f8301067e03cc084951281f300b40178f4f02460f5c5cb804d0552025404c89a7143a2a845538aa9297a2aac783834719ca1b3c7bd82cb12b625844b18965189a) (ReplayFast.packedGroup 6 0x3760198031005e2dac01682130e1a12347eb8c1d162a4be406e9381027a1e241df843d0d0a09543af895b12c221cc45782cb0261084e0168033006200bc5b58097042608f49c18f07077e38a423a84dd179a03cc084875f12b6258c4b293690ffe30fc3f297292a1e530c10c86cf1cc25c7a11ec02f006600c40168b7b09ca09a2109c033006201148f1845b0e222f34a048335288100ce0188045005e08f40198213026b0f7409a4213805e00c4022823d07ba00bc02280310066084c12b8f070d9a08f40888bcd087a1d7c1b3895b10e61ecc14a8e3f165e15ec343813d04aa1d6c17a93a886cf29fc5a28a80852b19bc87e4257805e011417e8032826304c45424033806200bc022823d02222f3421e82e51e0e0bcc01682570d9a00cc14a94891cea41dc57142f3805e00c4022823d05ca095c17942e5835e06ac3728bcc84af00bc0228031047a3c1c93d87190497502c9f78bcd1dea4d94a06423d802a5062109d6c50d7a09ac1d98675166e084c7858c82806700c4022802f005a28ec109803301f25062109c3d929c600646414033806201140178f0724f61c6401981590af61274055c111180900ce8548b93179900c6017802d0066095c01880ab1e221c1c2fc87af042612347a296db047a1a245778d510c8210f454d8dd5091a1a2412a83bf150e00b45568ad70f1231246d188ab05ee0e4c09e95d2842700cc12b802f005a00c4055804505f900c612b8033005e00c4109870d25f21ebc3e38245891a1c34016861d162a15ec81181511d464db211ec48d0bf22e34b6d8f5b1aa218ea109c02f008a00cc016803104ae04d4a2894d307ba536209ac7b7259a1eca018c02f0066095c018870d0f6e3d2c0168367013a04d41098a7b15762ad455b85e52449084e01682e5005e13047a5823d0ebe256c5f38c2312ca1f944ac8cc312c224646268c4512c600bc38687b7077e13047a58657048a092c51a8ad5072617941a382f72272084c699424b89821c343db83bf0ebe256c5f389650fca308c4398c4d068e0bdc89c83931a6612a445192d12dce319416c80d910c22c240e6882902860da2122cc230a0a28b456f824515a108f63af895b17ce308c28289591986258448c8c4505ca28545408a8514fe3e6c1a3847d227234a4b858f4705f64ae459c86db138904d653c875f12ca1f944ad8c4d077e192c11e8219068e0bdc1c988a303d60d5c18d83f305aa092c06881b7066a158c09a4367806600c4386802f091a1ebc2fc915285970bdcb7b4219a276292a018c02d04322a84019802f008a0bf455b875f12c630fc4b0891927d20f743db86cd156a17946198619040a10f4165942d067e03cc0828030859700b42ff9312847b2d9453c42198066095c1b386cd005e011417e8f4b0ebe256c4b0895912ca2f9c4a18cc30fca0df428282e5184608641df82cb07ba45849b88cdd047a0bfc122cf9b068e12a489c919d11450866019802f1e9601143af895b17ce0df461182e512c222bc626825706ce1b343d98395048a0e6c10c913128710e6e02290a9002a28fc00b823d067e008478a897a848b1d7c4ac8cc305fe258448c89c50a0a258c47f895b189a2f9c75c8019048a15f45a4818b087a364c498827d0a8e186431080b10bca3a5c53f87c91a650e5601787b3008a0bf45408cdd15a20e541cd82198c0219e410c88932dd62d221cdcf4b15be50e45408a2d246a34ac771835714a50e565168eb90afa378461e8d3286fb00b4019802f008a0bf43af89611232095c1b386cd2c122a921b3c02f008a0bf47a5802d0f6e514416594d307ba33743af8961115e005464489011e2a350217ecf110e0e17e41ee8ca4848b3ae47d2896e843f0374418890907b2091410f4257806601140178257058f0f5497c8cbd10cd095e0198045005e095a06ec70d01ba1eba122c1592a6a0914047867b192d095e1ea830125f23ceca3788671692121c0ac8576848b3e9c5ba40dd891a2c4cb62878904d61a12046cb390fa234a441582570736050c1b8403380660114017802d048a02340558b7b07aa0c043d987c70e0620c40ac8cfd01b90236017803305e60efc0168245157a2ab457a8581008a0b1c47c8e0f15d2141451c8a01138634144b8896b1d5a21c4aab90c5011a2a1c1ee96331062096412d825709824292179d1830f6d0236017808d0dfa2dea163caf5005a3474556426387ba507400a9146848b098c019824520ee2afa122c26320ee098c0198245058d0b263db83dd1b422c4a163ca890a0a1d7c4ac815f0a1d098e0198262852b19545574263805a135a122c02d006601140178b7b07aa1ecc3e3870310ce03e648b8159003e3a2a06ec15907b20e22046c0330f8e1f2a019c08d006600bc1dd8244811b0114017808d01f2037455d927b16d6323a07ccae724f62dac1ee94d3283a00544a540dd80660234016802f01f22dac06e8a852dca2c7a06ec08d005e00cc07c8b6b01ba2dec3668ce512c2246416440f981ba17b4016802f008a03e4282822104c649ec1ee939b26e1098e165921084432dec1ea927b0e3103e6555927b16d60f7464440dd805a2a9c1b38220811b00cc01680dd011a2a8455c8ab701f229ea123c57f1a510236016803301ba091c017804504c6130414a82f3150628c43af895b17ce308c4b287e512c2246462282e5068e))) (q (q (ReplayFast.packedGroup 6 0xda61ad9019211e0424613830309c63bb48a443679132227c3fe806109a20a2a17ed2091ffe0e22120c55b04824f0a124ca8514fe31fc5404241aa4e1ee42ad876b0c8e09240849019184e0bc427189ff22de487c2e68e351dda090419e42ef8afa4c3a165c97f1302384c4a1861915be2a5456e84f90d1a1caa124c6470ab6030c32382f1021e09248f791b500e216640768d3e8493156c80d82f30c8e0bc4088841b2a4e1dac3dc82cb0b4e171c2e68099049214c42be85990f1210d488a8b011bd60bbc5798adb153e2b945768e170d1a23ec713907285df0bbc5288a5723462952177d62f1306261447f87e5227a29dc70b8a848493043c02880ed00e201bc21a911505de007c1008ec104910bce141859122550bc62ad91cf17310b2e32487bf2041030e299941b018600745cc96290aad011e0238ca8848f1a849a84047809a2ac456d8ead008e0b2c0fb81f103f229d41788ab1148228244e5909d20662b3c09a855f14ba037c7508583048d0b2e7568adb1562013402382cb1c4e2e72178c51f0a36037c2c08a5d1d622be2165c7510bce146c576857d0b024d1c57c4047809a2b6c5798e271562208c7568a411412272c27c82cb08e62b940239067173a1a8435187512aae3c0c28f4047808e07ac0fb91dd14e90b9609a8ace85971854164c065159d0b1e0fb869f23f90a562208445161509ee1fe844e84d3313444a8f4706420bec12fcb39074e34a212bc6470ee5092e2fc864723e10916959821d279a191c09493dc847b462c24942218362084a10fc7db114e1414835854116ae002422842138b9200b42e741e1897a167a0c2c5051565060632e8acc82bb2f945604157869a0bec4d2415191ae2f9c45788f908e651242f0413586b24acc032413180ca29f207cc02d14f903760f08759230e18ec385866f2252005a054c0a9150d0136558969f15b501160778aac8067216c12e40318d361a743fa402f8d4a4962016c031005e00b4032804d054e00cc02285f905fa12347a2969525f50136016803100ca00bc02680dd05ca092cb8940dd809a00bc74480dd0f5200c43de804d012e00cc016836500ca0114017902901f215f42ba91290262104c22e40f9805a00cc01790290d9a00c4026809706ca019402280f902623a2c2bd85750bf611d42418ce90b4a20740c081b501e60414b8e8ce9127e538409a863d043a09ec4cb4135a9c2191c6a38c4682631b0c0d48157029a3bd48b483b9011e10640ae80750426191c57e91f081f300c402686cd005a00cc1b294e100ca00bc31b86e503520cf41ad835928ea09ec70140dd809a00bcb89404d805a00c41b28065008a00bc02680f90f52037412b93e681f300c4016836500ca01140178c6d0032005c09a40dd805a00c4022804d0f521ef40198065005e40a410a80dd0afa15cc0a8942f29a5037601980310f7a538401680f9155e2aac13680dd1ac903e6016803100ca0114019802f205208543de84ab29c20d9402687a9077e03e40988dbb02a204d4ab284e9012611fc2b785a5030a033c19a81010c7e4da43238ed71312380c282888707323cdc12f4135802a3a2c09a91c482a31b0c01683650aea15cc09a809308fe054403a821f0772084a10fc02d00ca191c164421385e22fb209ac01502ba124a098c02d00620d9401987bd01f20194022802f2052085402683bf08ba1374ab291c526fe04d41ad83590262294470187e3156904d6018802d00ca0cec31a9142826353841a0835b06b239a47018f370a0a14fa07cd4bb150a29fc5448e8714ed0376a7089a7143a27945508aaf15522aac5528a8d1a0a179c369897312ea30444ab894311fe07f421381c30e5d0136018802d00ca011401787b30f6e1ef43668711009900ce01780310f721ecc1ee802d006201940178b2b0e0e1b343dc8c6d1d2a01140264031805e00c406e80f9026200cc01692f90e1a123460e8b150c3a054481185a52d2a4db2019c131006603e4022802f026a20c2098c033005a2ab407c8af50b020374018802f02624e0c78383bf04262f34084873c842700c4098803315d200b455680f915ea160422d8a9b15c24e4c56b413180662ba41798ae115ae00b407c8033155a2bd42c09393153503e601980dd150e00b45568031005e03e47a58aef02624be4386848d1fae307458a83bf270204f43c4843d0d0a0e4c17b8ad715360954b028c48826303e406e803300620114017883105fa2b5c1ee8f070f660a540888bcd087a00b45568f4b15de2a1c54d8b2f1c7e31242bd86870eb622ac09e825505ea524207cc03301ba2a1c0168aad006200bc07c93831e0e0efc0988bcd021241a452c4131826209a207cc03300620114017883105ca3c1c93d871902224fbc5e68ef5282a452a06ec0330062011401783d516f61ecc06e8213005e0114018803301ba0b1c07c40dd96f600b45568a391402087c06e8ae915de088438884e109ca2b842b98bcd0afa03cc0848a5915ae1a34b9a422186022dec418822127de435a07cc033008a00bc01680f9106103763dd8382806708f4017803100664e0c78380dd1baa09141df802d05962f3408483670aea15f4317875e86cf04f43af895b182221cca528cfa85974e0c7838dd5048a095c134c09709ba38a212bc09708b618b423f938084271c0c3e34131812e116c316847f177d) (ReplayFast.packedGroup 6 0x1ddc57c83950e7627dc677897100a2158402347438c8a08742fd863d08b218ec2e4840d1bce007c2fa86fb14ba12fc0f5924111ce43fa25fc4bf15ed1bee1ab9410897f2bb42f38347097e1d9457c895b12b2313437d8a8b05ee143c1c983a106361d0656780d122b11bee1808ee7067e06a47a646f9803e17f47e641eb8c920d143908115045214445208a091396239c1ac8af9153e01443bb8bc10752071456d86f915ca111c0f581dd111223ec4b88f5107f24ab4707921b055e1ff442e8d548df317d46778aed05aa358c97483f883d7239c57c85870b0a144432483590eee2f0454f83450e4207141d48359148228244e58adb03d64774129824f15ca0b54102844707f21d5c63c41eb838a0ea411481eb23ae22247a883bf1a56080413e8d228c3b1be437d801484d3262c18e802306420bec1d3922a834b0d0c0fb85e5188a313438f860f13160c7425284230eaa09a20abcd1312b631345f380df069a1a8c0ab8cdf1cba1d5430e415781be0d34011860902ae0c840b9922a834706940d1833e8e7f1b64b70872a8e7b1f342108b3e8e5f1db42aa472987a24b2238cd3b30f7e16649814713812e5552364c2c915822a7c57984f906ba15843bb8adb0d922b942f28447083611ac4558c451c3e2b3a364d16f159d19ee57e93cc8b3b1d445648acd15223724561447f95322a74549889b1529054636483650b3a19ec3df857d02a22b2452780df0e2611fc7508ac28e272f9c47c82459d362a420a8c6c9048a0d942ce867b0f721efc2be822906ba157c9598ac3159e26bc51289ed15922a4456286d709f210a42f2914d0d461a8468781511c4e384c6b58b9d039631d2122c3650b3a19ec3dc857d030a09145518f8d0d9509161b2859d0cf61ee43df857d060244bc55182450e260d942ce867b0f7e2b22122c35d04891c4e7c68ac51566382c5484491895e124233dc3650b3a239c1b2871324a61b2433d857d15862a442148a4f01be071470485228e271c4c32382570ee20d742b2471386ca2b141b286c90cf615f45488ab316aa2ad456a8e0b15a11b2e80a8a4e8d8f31bc8b98c6f0d8d1b261b28aa28d8f1ecc9dc86c58b8a005233dc3651546169c736867a8d133a6c579467b86ca15f47c68a91263e2d2c5648a4f21b22b0a33cc59300c919d675c8b5b011d19be1398d7087971bb41e5879e8ccb46ec57a4655a5464682325c5f901321c2474e462f8e121c2c00a462d8c725bcc99d462ba81a19043128a428ad315a42aa462583663af2049c6d115dd02465618ac71a6a2b22047c08f0126024400a414d829a15e230ec17328b517d610e86450b8d172638086ff002903a660e848d0b7215cc0be87090bf23d144b480e9162e5d5a2e3c5f923a517065268a65151e2a840098ab48b7f00b456445bb805a2b2a2d4c1f1000e008c18c816f1f6916966a886888b3f15cc8948f608aef4e74a07456f8f3a0af43d0456d86b229b22b5c72507f1158e1ee801483af0e4c18c81d72b0a596a2a3d18914cd075e0eb8aa48a7f10a4524452f94a62b7c6da8a9489d3164407844bd95ca12ae0168ac4888b2a4c3468a9680873c6455240198d361df200ac0150a7d005e1a3911a802b0084418875f12b22f543cc8017002a25645ea879b0979005e8548a3f2c224cfc3d04015802a010c3cc90a9147e584499f87a2802b006400b80150b4e16ac25540438042335c41840219a82151c9f48017002a0064297802100863374274844527f1010e00b8015003214bc2b188f30c8e13a40214563802e005400c852f0042151c9f488e5005a4fe42d589cd1fee1e722a3d0a9147e151c2af925d002e006400a8f1d12a6158c8a3833d06020efc83488ea8ac7151c2af925d002e006400a8f1d12a6037c29780211a8213e4466888306b25b8c0e282e1009232e4410881f128622bc44488fb1b1240dc2388967277a177c6568291057a0e9c8f645478032005400b8f3e8a7f13a49fc453b8c864092297c4e90a7649740e28015002e006429f8f1d27d242a451f834527f214bc1ac85630a8e25441178a268ac714bc1ac93f90a7649740e290a9147e0d1400c8017002a1efc3b68f9f1e7e4fa42a3c00311d60c0419f83bf18e23f8464d453f89d214bc1ac853b24ba0d14b71925d002e006400a895301be24046a089ad0eaa365229dc35b09d214be00c8017002a451c18087ce89d300b451344d780de09ac9c344c38a1617cc44a44bd8032005c00a87a118e2169c255cc8327d112763ba87770c921f0a244cab10b022be220cc4b708324fca23fc47f0911120e288847f153e12242af87710c8e000c2418a7689132a7c2888e11090703c4548447f805a2a42231cef303c10c8e27c8b6f20ae22cc41187e512824ef43cd903683d30ca41918873189a0efc699839305ee07ac1b5831b04aa0344aaf85fd03d10cce03181870bfe12e4207833300e91136512802d148111267f68982888b1b5c33685ab0ea2397a21cc4b90a6110be8fe9054883313f403982ec88170e54204c02d07050e5e03785a2806b0e5c01a43e38bfa45a4062809327410eeeabf897f12fa261440f87ff0fca58d41dd8b8b14a229a48c08a7e8777296c5398d9715390ee62d58c71175a45721d0d09d005a06121cdca7f1d222a221cacf7515f10e0e5618acd0d2a2b1a1beca9d08522b620c2c1851545)) (q (ReplayFast.packedGroup 6 0x169c2e582132b5a138c3d79697130623fc29747afa8ee3d54047452f8a5e468c946470f8b2214b41419459208a1c361ad8deb1c621dda2e7c591005a173c296828328b2411456d870d14ea150c54f470d802609041ae92b30d91173e01684e90b221444009855b0ac21da45e08a9f0e1a2b94a3b85ce8e1b00b40e7868d15b518b65738aed15722b7454b8ff12b3216ac8d78c208b9f0c2404785fb0b9e10349119193225219522e7c08f0bf600b48ac862d082644aa184c02d02b60c245ad92270b96173c9ae8f4c89d300b427483651aea1e4c2b093b31992491a382c35d04ad150e170868d0a8639da163c34316220ea416389708a7f346428d853f14a11b1e7408a5c8d7f44ec7ec8a448b83170c99a451795e2296c74d8a9c88c71c343878014883309e42318418896b0194551422f8f721b1a0a8c36120862b12031c00514bd004e009822f02a208bc53e8705045e018c32186491586299c7d78ac484c70bdc45f422d888e485c686415182a22a8a009c01300c61efc91b822d25e62dac2b1422d8026098c11687b516e2144438280630c8619242d384b50b81098e11687b500262dc4288870500c6190c32487bf04c6170473683d50b4e1ec43668f00845b004c3df86bf0f6a004c5b885110e0a018c32186490f7e0d6c131822c88331e447708756845b08b420c4263845e018c32187bf0bc652249a286b50dee3fac340422da46e145c22382630d9a1ebc2d38dcd045a0bdc53f426399aa30242d382f525e62daca6982628a2f2b44535851715011ed61178a908d7f39b41ad830107aa0ce40d893ce802708bc548822f15861efc35f8b4b0e0a08bc031864914ce004c52746bf8e0a08bc03186430c922b0c5598a67158a10a40fb8bc9120e3e3495b44b59342144468688df189a08b453f8a5105ee0d140eb422d9a1a238c48c88af11be311422384290bca1afc63c846f173a08b425a4705845e1c143df81851696293c0318a911586192453387550ea20d240fb87b5173a2f7c70c47b5845e2a8c382c7050ab61efc03186431f76030c0a8877505e20c9c678875b1dc2445238ccab71c4a2ae2382c7bf1f76054411780630c861924559850b0a1a2b0c5488a67135e293c5128a7d158a0d0c4c68049038a21ac4368c1f115e30fc08f946326fa03dc74b46bf8bca25e220ccab514f629947d78ab6845f018c32187bf045e01920a8c7bf0e3233c2033c98d18aa44f2031c4190f7e1dc43b988e700c64c0c033835b0aca2dc4777406788321efc3b888e702a2018c3c9839126061ad4345879900ce1afc2af870525c61ed43e48aa913d629e23e4c429290a244443787e51ea2561452347059c222a3235fc7bf0ee60d6c35f46c18bce589235fc4190f7e15943b8406788321efc3b881511886018c3c9817b26061afc35a8fa900cd12d617b8a5e80cf1e642b2859900ce15e42ba84df092616f42fd8eaa88331efc3b8877311ce0544031879307224c0c345822f0ab6106425a8599878a29f220cc8e70f7e018c3b98151045e0d0435a868b158608bc20c8a67045e1e4c1c8930303ee29f46798b068833178ca4485e715da48dc37e8e952546106225ac7991f1a1e841a0897f130a1f9425a8a7f227a274a25ac86923fa151c8e5448394da2984a588a64819f033c04740638f7e1dcc1ac80628217005410987051705018e3df806316e21dc43b981510d823b9470340638216054435a87bf0ee60d043608ee5188605f45a480630afa1a2c7d484830eaa2b0c25a830107120e346f581e72575120e5618ac515222ffc551410b8f7e1dcc0a88c4302fa1b0477286b500c63ea42cc810b0eaa1f245b893592d92120c3da82f714f2004c52347c982a21b043df8fa90ee23b942b244db85ee2a2a085c1510d6a1b040318c4302fa1efc3b985991f520d043b88ee509b61592020c10b0081136e3608ee516921ad42be868b16e2136a2ccc30107120f4c1c692bb065217240f3863a89b74b8c25ac4b50f6a136c2cc47b594be29149608a628907120c54644db8ea2179c26d8aa88b3307dc306891110de075c53e44db89b629b452285e72179136e0fb8bef149d12d64618ab082a31efc3c78791030e054426d807482a31efc0c380730b3212d43a78151076d1ece16782c10e8d1eb63238afc8f53097442d88bb26951e9e536869514d11e1e3af8c5d1941097e011898b04be0c8229fc53f14950c8e5428a7f14ee0c8c52f41e18f2607843c8444988923e3a3c1cfd71f963a3400a476b9ce63e3a3abc78f1fce1e423a6c72104da481a27ec4e7042512fe323808886270c24047424389c606c400a41e98c8a17d410e84bf062607a419f824306aa043c08580c927ea18fc56786e509c6173a126d3631e99090e189833f0c7a18ec2e481a90362090a0f4c5f5043a19140f4863d0c76461c9a790b50356090e3728ace83d312fc189874306b22bdc1a0876512b6090c1e981e91515090e25f83130e860d5c52e835915ee0d043b289650fca01442fe83bf043a19142e4863f0486093416a9126848719141008f95048601cc774874908b613f23a1c21d0c8a3bdc9e681af1f124fd41aa85fd0c7e043c08093d900a20a8c39dc201049d12fe322821d0bf618f422c863b0b9210346f3801f0bea2b6c25f8645043a17ec31d85c915b61d0c1e98a8b153e17d4473931f06b2) (q (ReplayFast.packedGroup 6 0x1c5c55d841b15322b7c579843929c256648f0443981e215841ad877715e62bc480d84391bd6166a38bc10905e1166e2cd87168873280c88a80e708711c5e542920d0afa5994564470fa0361c3a389c13313e64872387c9f3243a1a02378c5bf15e5166e2d3809d15910ece084835b0602014c09b435582020ecc5a38ee50f1d04063c9859b1e7903c61aa817f0ac218ac2df949301e223445ea8af31f1e040454243558c5616fca4980f111a22f545798f8f0de22a120e3c08101061bba078cad50b7e2bcc0788aab0ac205fcb13810186b60c04029813702020d546f54137867204e409b96af01d6071a21fc561003a164414180eb22ed0da607383691bd503c675f862b1576141428885bf15e604544fe89bf0a3e0364a498ac901e22a1417b8393078a3e3c1dc897f12fa2a6421f8cc523e621cc5f187d506da06547b6470d991a0c62378c0f1159118ae1ad855f202e2bfc22d86f1036618ac3ac8c628de31c5c378462b8abe2bfc22d90170366318c5c28303060a18aa378d40d0aa23bd233fc1b3269d041e032810705ce03a405a80148ce3019456444c78482131a316c2e70c9d173e2ad93c28a9f070c2ef452f805a0c248af801d2e7a547c17386492912031437086eb0dda14bc0458a548a5f111c2d582290a5e3ccc8f3854f12fe389c6628d830a9203dc65d454f937628c44fc85ab18e25afc7138cc51b0615240cd8cba8a5f16ac4b8896b198a384c5ea85490c3e31c4079856d040a3b1223fc55b0a9e030a224cadd152e19b455c42e78612031400e86c30a5e04cc016801d29c20b9c2cf815d261e15f43be897112e625ac709894317aa11245768af315ca3f7454f4449a9c2566423f969d1b162b7c78684491b3d167ea709489039e566423f866d1cb62b7a297c359003a00b4274c7c30ee50b9e00e94e129120b9a0e7caed039e2bca263c7c320410b9e56c801d005a2be428882e7098e526a173caf115c6547c57591a7234625fc4be89811c261ffc4a1873f05cd131e00e8af115c600b457c951f15d614442d3965323de10f463f8df3122a384c3ff894105cf131c39584f905cd11262d3843d23dd0f7e2ad849c874343b43094309818a08f60bf80ed896201442ad864701d9086e2e4863e819b191c1ac80cc84030e54587417f8ac20d7495940c582fe0d740328647005a03c4100821b047a31cc1ef80c48437191c04c821b26ce18fc2fd84bf08b908060bf8065005a03c41008701047a1722083c55f020e19c211ec35d0c8e00b410e81050df619ec76c86f0840305fc1ae8065003a00b43e1825682ff01940bbc64706b2338c02880cda3ba033467740ed86b208748ee8cef0df2033614d8200818b1d6477b401d818a00742be80ed02ee004c01680f1019a2ac452e8a9f009a3f4a0bbc0c5005a004c07680f125c603340bb8a8302fe29e20bbc01d018a00b400980ed01e24b8c066857d078a05dc0bf826d149608648b58e9882ff1b448448e1082ef29548348aa8819b333457940c9951e2ad40648ab8818b00742be801301da00b4078823d018a05dc0668ff12b7a283c55c4177954209b453c85ab0891033606280cd150a2b54a4994bf1f1e179c81540cd819a2a4c53f949709f21122066c6d10bce422467a40c9ad162aea062caed0742136c066401d803a03b4032802d01e2338c06280c900a6450c3ad8647043a023c3d691870826167a062c01d01da019401680f1018a03261ad802d0eb20da4080833901920cea062c0ed00ca338c01680f1228605dc06285732546167a062c013061203120bbc01301da01946719143011e1d6c00e823d06b600b4078843b161a05dc3b4827882ef05fc110857502ee53ea11ec35b00ca157c25f810915fe332c029817f0c4e450a066caf315b601348fa40c9a6ba324200ec23d002603b4032802d01e200742bc9129019a03242748f871b4e3e42274c5651f2212c61ac92b2803b00b407680f1047a0074009806506125c9c24984dd1f22191c1f1c21d0c7d0c262589500847b004c11e83091de639443ca43698bf617f40474309847a03b4032802d01e25904184892b011d0c2611e80ed00ca00b4078964116d908f6009802d01da019411e80c506121e540788ee0847b03b411e80648613004c0768065005a12c4062823d8c8e004c076802d01e23e42062c0c51c020f8c11e42cb88b23d52062c4e10e365c9c04a80c51d55073e54f81cf15c903b62c882cb06124564ae684e90f2a12c48b78561002641141b480ec89d30c248b785610596456400985912b9a41140768ee106d3489cae5430985961644a2c8013203644a42b9867f0b220b2c2958283203615cc8218d3f2252084c016871328b21584093876d0ed23f0c95142cb8b220b2c2b0870d0a590b2e165802d0026173c2ad83090c5a34b46f542cb89d21644009802d0a5e2bcc56a85e706d2173c2ad876906122aeca4980ed22b2516480d81590ae6172c10995ad09c61ebcacc948d05965a5a1b4c5910ac214b414180e70f6a0da438747b58a5e004c56a802d15e62aeca4987b528ee5a5c56f959912fe384c73d8a988f6b16442b0852d0506039c387d595011d173e2c8930a8a5f1644009870f0ab61584297915901da0c262c8801b061103b607692452e2d14be274870f0ed215842ad85cf0b22004c016841b28b2056c0ac901b0ae6) (ReplayFast.packedGroup 6 0x2f2037c0130c861d6c09c811306ce01bc09d8475081e104c29a8afd0c72034407586cd07750d9eb20840f062f14d429685611b7904ee89485770ae6103432a410781ba29e42be80bd01f22a2c18b81070b0a2a2453e801d0bf204ec35e91312876192c75c848f2cca44a440a413b817a03e45458317020e16145448a7d003a17e43ad857d02750c5e2be80bd02c2161c5448a7d003a17e458b875b02771c7408941398e363ae424792a32252084a083ca7701ba29e427c8107027204ec472899f142a27744708a7e82771c8405e80dd14f204ec0bf813909f2297c765868b05c2041c3cc857d133e28544ee89030fca3eec3e18a7f11c21e541e481bd07220fd209dc13901ba29e408384f90f321c8405e8a4700a2071409d8647098e29ec2d585df11ee0d645ea8b731b3602d4541413b89f2267c50a89dd14be3c9c02486df0276240c45988e508e223841b3843082770d3c02482e1038a209442887e5024232fc18b89668273037453c810709f215f44cf8a1513ba25044a38e27109621a44118cc511fe23948ce8139148e07142ef85a70b5629ec98791ef0836342209cc0dd14f202f40bf856114be014c1ad862b10fa29ec2ef8a7f036e04ec09c91cb01a203cc1a1823b264a119c2a441078dba041c793893d128e23fc05e895d21ca29ec0e2862b148d041e2d784f90f321c8405e864702fe131c5238a7b038a25749a040dd933e28544ee85110afe160c2c0961d14fa004c0168a85151629dc27c8a7f01ba241c4878c451c4e23fc49f88e314f6239447090e50dba07147938107148d23962d88fa091c313e48ce8c870e661b7c47048e3998613e42d5895d22ba30842ef84370dbe06f4470c7fd048d10fe2af843e8c4706dc71a4553821e0bc2124cf0d12fe331470985491966188a05ec0f90179077674d8a76826317946228d8301363114626910f2182476c598410d8836030a05ec10d14f609240098a8915022a2c0988a7f0bca267c50a89dd0aa615845238a7700a216ac223866d1d861bb43f88cc51c2615042a490b918f202f407b8e9714be19241ac81dc8fe325c48f385ab12fe45fc6eb87fc8aa70924009855304922a040988a8b021a29ec0098a8914fe5bd4114899f142a27748e583a91a5e0d0c35488db10d24bfc3f8832091b716ac4b8897f1e6642846eb856f168104360868a7c8aa7297c22fc35909390436098855b14fe09240098a8915022a2c2f2810d15065aa434a845f261e106c3058df3120e2f5421e85530b4e3c3222fc6950bca15f43be925712e2169c7098c5723dd0436098855b0492117c2ff848f2cca19e49ce8f77021a187496581111731117e09891310ab61f840878b990b72117a124ca8b02622a0453f85e5150a372c5448a7d003a164446d8a7b0482156c98796650836472c247860f0fc2241c21e8b9f0491236e5408a7f221a29da46bc5610eed234e2b0859122de406cb3248a194ee2a24587897118761d7c54383a90c8e22844668a8509f23bfc3668c72919b25c461d875f150e29f4461c5f5061122864b88c3b0ebe2a1c2fc88a0917f2a2453f85f915061a542d28b0f12e230ec6728a8711430c2453e45a594fe17e4541869521b5035e0f880d71e8d13d6089875a88a7134c15887fc839310a435182df03b224fc6c440dd94fa2a2453b8a7f133e28540e48a8708a6419c0fc857f260e15f406e44538afa29fc4cf8a150b06037412341c994ee29fc214899f142a277445f81c90ea240cc3058583048d072653b875f12c222bc53f8429133e2774af98cdf2bee03640e4904f0c16419c60c81f90fd2114c02584f508e5072653f86a10d46114a06ec51100ca07242fc8a7714fe10a44cf89dd11421a2c35e904f0c16297c60c8647016a16949b8875b2252037424780ae9143072438e851100ca1fae2fc871a88a729dc50a899f09f229f40168a8b167e1fac6948a7f0852277445f875f206625844ac8cdf115e2f54661845308e62e740fb8bc688a717942f48d2911423064624929101622f8c22941f58d4607d483348bf94fe29dc2f58bf091775094456d29f2cd5227635183a503f247ea44cc6df2d85224e0e28c509107169c2a88bf30f3921f62d385ab203229ea433c16f0a4521661a58c2b063a0c84915875305223a3a426c34b209e183ca3c90270522498a420c2fb01b20c7206bc7510eaa035a41fcef10c1a182c0f8873c8293199c33486d50da643da020c0410292033a418c43d1e1120562ad821284175b2c10545f7a0ca17da364c0130d9110fe315843e8fc7044ca1e473f8bca1cfa063c5ab018d1f8608995ce8fbf179c716462d8c5a5b1a3e7c30319c11f2e0aa93148e5339ac189430586021ca20a7c7071c19044e1818112811f053c04741498292023a0aac155011d043e087808e81cb039404740e781ce023a0adc15b011d044e182808e815f02bc047401b8036044a3e4ca73176a2a723dfca57148a3f6452347b5800629f23d7c79d1f1e54fa3d6c0f114ad1e2e77e8d888ed3071452d471ba28644c404745a5891a1c242d291868c97123432546718a0a30b2189c3070625144e3a8877d0a26182a2cdc5bf292510e63ac833b03c64bc2078c0f1087219c221fc10906b6014c46944398b7e10e42b08fbb0f8645bc56444398ac20d6c3bb8fbb08722b2421f878b026510e62df8ad501e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de414e82931b7618e47aa8759054e01bc1c180990ef20f741ca81ab0c26056c9138f4d0afa0efc6828ccf18e10a4e035877907ba115c27184dd000a01bc1c1857b28ee056a035c3dd0356184c14e8a0b0d16191403583e30eb217ec774845d05260d643a141ab8ef206ac20542c3a80e3daa0d5c4d908b2044c0d5840902220cfc31a8ef505860bb4089811106720d043bc902f0ec2256c60883a9078a1f2c1cd4409858606ac26c84590226116c21e852b14161de48308015067e0cdc15480f3088604241a086430c8a104c81787a700921d8408e896112b2258c4578bd5187e11c408f90f50942313c20442c38356136422c811308b610f42958a0b0ef20b0c8308015067e0cdc15480f3088604241a086430c8a104c81787a700921d8408e896112b2258c4578bd5187e11c461a87a1023e12840c9840982d21952161c4d908b2044c0d58111067e18d416182ed881237ac03742c38ef240bc26c8459022606ac088833f043a1e9c19c83410ec225645ea8c35031625943f2895b1822341499e877b094e22fa0d5c4d90ef2116c1618015035606cc17642c389b20efc22c8113053a282c3458779055208941ed82c3072a15442d284430e8e0cec39787c08b4b282c3bc86450b4a190c81745a58ef2148c3b0895b12b2259499e8c1117aa1f946828c350ef6129c6d986548aa313643bc83db072a0f4411283bf08b2044c2d3855106760d04505877917ae40bc204810689b30a74505877907c6148c31b83bf0c4a1bfc2ac85a70e02136431f8643205e1d844ac8bd50c520f6c1e883951f1e1692314c5a70ef200542e187a107291366380868b14160a7431b86ff0aae15643128779044a18a4521943f09b21d143e0862b0ab6104c76385768e030a7431b86ff0c4a1de43208f8707051bfe6dd810f066a17ec320463794160a741f18dbb0d161de431b902f0c860b2c31c863f0812044c0878fc30b4a08942ab8fc90eda1d1a31bca0b053a18dc1f1c64507c518de295829d0ef21e9c291876112c630fc37f86370ab11bfe0798109203a104a197c759065d18de2d9887d070516ce112966922410a7631b829d0c26116408985b28c6f282c2e4829d0c261de408886fe8b671de450586fd072a16cc81785c9053a184c08886cd0c6e0cec19f834111751bfe60283828b6716cc505429d94160a742d9c7790e021724204806f06020f4c1c1815928ee3d3214ec77914161bf41ca86cd144640ba149c779205e0d1c50586ff01320e543b1895917aa375c14e806b230e18e43d3822308ae16cc0898292853b1de481783470ec625943f282d501321d642fe85fb053a1e9c14985b2853b17ec2fe875914161bfc3bc821d0c7e138c14e962305db1b941c1429d843a0cfc1df92bc85270bb414e8293071a056c1c148cd87a61f2a2d9c95b18223414253877b12ca1f944ac8bd50ef20e6c7c783c50b664cf445fc3f105ae195245dc3bf17b52286a4b879c90fb16f42dc801488131de41c18409005a00122eecad10d2a2b72204ca0b0ef219241ee83950812184c1c185cf018910262d5920d0b0215dc3bc83830612282c324836106b2235c20991372c5d0f763bc8408854f1a2c00286430f7a33ac37e82a7182a1d141ee84d90bb920563bc835b102910c63bc8430902b10c45058b1d15a252242b0877921aa235c3de86490a560e54b9e866d156a00141d981068e370014037444388b2116c0888ced021d04662d5876312b2258c61d8bd511fe2f4c8058119210e1c6a08cc5ab0ec6129c4b188ff1da625645ea879d1986258445785870e36020c3738c2d18a2110c4dd8ad30a1a152435587f521f6205c08c80fa8e371d8c4ac8bd50ade375c32ac64b15a61aac65d464b8d3a1a5465345b58b6a4cca309cab90d2a2ad22bbcaa90d2a2a92295ca970d2a2a4a291c523068629ca291c3430f4d119e3368ab4886301941c1441394aa1a54528440f8bb2176c2508a12877734a412381f90c250d9e64a86eb25850c8e4ac8bd512c2246468589650fca22ec4ad41dd88521d4448f8d1703ee07e40f890330fd234a425384a10a4611cc06f804a82f31d7c609932e827707c430740f98dd62f2a06ec6ed2656513205ec60724ed01be05e806f0c5605dc06e8a7914ee29fc214810701f22a2c05e806f0c560c8c523406f81f22a2c53b8107150a037453c806f14f616ac70b88fb1d5a37842148a7e820f041c523813b017a190c800413b94ee05e42af8a7b14fe004c54480dd14f210a49868ead12e2004c09d4179948e041e0098a8901ba29e403794d481bb0374544810700de02f46828a891142233487140dd820e03741ac8051020e090453d8013150a02f412b87b902f22a2c47b85ab17aa369406691311505041e0838977120604ec00981791509041e8e580dd14be29fc5238107151204ec4b8899f142a27748eb8a7682f30374523806f03b904ee0378d051511041e42880dd148e004c5428cbf14ed037605e817f06b63eec3158b1d14fe29dc5428a7b14be01bc05e834305c203743dc8a8b09f216aca4f85d90bf223ec47e884b128605e47938d89040a1b3434591b10c8103761638a88803706bc00d406f820e2a1453e80bd0c86037453c857d00de156c69f930f0c56453c96582250b8e14aa037c0dd14f2041c54280bd14fa00b4545857d00de041c5428013117e) (ReplayFast.packedGroup 6 0xcc4530447fa60a11fc4f5868d159111fe5378a451d3645ac35f44198f72007420c4467837209d600e8ace837306e4016846708fe06e401687350a4659ec32386d114de5ac429186d104ea2aec0dc802d2cf61b0c09994e116b225cc3be857d261e59e213ac5230da206e42958a8504ea0d92295c5230da214e40dc802d2cf65384a49920e8a4706e40168aed08fe1cd457586470d8604cc291857d2ce24c3c55c852d0b561584982452395ce00b45768a6d03ee3664794962483732b1c23f94e10c8e2b2453385230372150c561452395b2150c54e44dd8f1639c223fd59908fe136401684a089b317c457244c582d239e2250cac509071b3c563447fab321bc2212c42515d9119e57985f115ca191c191437986ca509a13ac275003a0de213ac27508ae16441bcc00f15e109d60168af30f5a2a1413a857d06f2524c3b5437984ea15f42c8939d06f21fac898855b021e1f84b148b9886f32bc40168af3091e5b4436683791ca6169ca49937f173109d689880f104ea3d642ff8eb9091e59046f691292256519c109427582261d6c13a86732b9a14d49c7843484eb09d40899131005a2bcc078930f0a6a5734af4848d2c4e3d9c109835925ad09d63f59131005a406c21a95a90aa601cc7af85cb04e9115e1808f591bd644c433a815b060a15e4913801526ba3aea224c4291ec509165278245159110ee3448a9e886310ec3f5845912dd0c9e2ad865d00ca157c0bb83270cb9104e37a86828817108c30743dd87ba1ce42ba857909be00521eec15916b90e8e3688e60801f37ac3bc802d0f861eb40788759001e0e8c1ee400f8f5a07141b2802d01e24114205857d1a0a25d447f84130a661044007860102b5104e2ad94930bb5003e2928771001e1dd2205c0f1208a1d641b2802d0ef234fc29a8abb0822056c5b691310b3d0f763ac836507ba15d491385791a7e14d411082132a9e20e21eec3a90afa4e74682920912ee0efc7c943a387521de482282fd077e0f4c1e88f51002a221c9138c11254d0e0682282fc800716fc0378af306b2000a195c0e3000e0e0208ec11d19662ed2193c00506ca01ba191caf915b62bcc1638a7485df2bc493c8aea854f1b6c7024293800601ba148c64718e508b6a448ad12e7a2a4c2338ada84133114608860b0efa106c17741a78ac20d6c7dd8b1d0eee1ef4324856100d62c3c4b88e1304122b4c5688adb2966069c6cf4209961e25c470985611a5e29ac0318a750766120a0dcca931a5e2982098c3f905aa1d2a035c06b0a5504661e48f2e81f312e488a406b8ef201ac20540dd8c3e0aec30c406b80d652241cd8779026240bc3af896112325b2c4ac8bd512b6304466982a701f2463406e878105220eb432a807707925b4c3d040dd8ef204c481781b902321d7c4ad8c110ef60e8c2c38b350d2a1aac2ae80dd0825079e1e48db2837301ac3bc8131205e0e6ca448cd30c261d7c223896118760e0c4578919005a52dcb658cb50c3e0e5415d973d01f21fc208cc1b90ef61de40f38209081604643bc8131205e01ac3b0895917aa58bc1e29294841301ac3bc813103ce06e42be8a0b0d160c041ee839507065b1c50b85a7259608243e087b307a2104c084833e84131de4098902f0ef601ac3b089650fca441ca44839b12c22464b658963187e25645ea8cd314161c8407c879d0dc2529c3d086ab07920374601832283cf1de40988347205d06e63bc81311a4240ba06ec39b00d61de4098902f29120d4c3b38961123203e4b6589650fca258c61f895917aa256c66982a714161c845188ad3167e22b406e885f079206e43d0953307ed04c63bc83830262184c035802d00ca079c0358a0b08fe156c00280c3076601ba103c55b06b6030a0f3c1310c2601ac032855b0d1604cc3bb82f10ef200b422f8327065600140378deb082244540878c5f03ce0e1a098c131073614e403594890ef2081c34a83dd072a11242978382840f04c45058431263d04c61cd87790f4e148c116803b040e08242098131073601aca448779070600b41494431873601aca448a0b0ef21ef4149c3952e7a19b2098c04907520e6c223806b2912334c1538a0b0d161de434a86ab03ee28c48eb8131109222ac48a823b08e232d416a84eb0d9a1d2c3de88db072908263d3839b045a082401d806b0ef2148c1d4948919a6282c40a869503ee28c41498fbb0f7a10c41ca8ec30fe2110e4348cc506321d54686422d80d60e6c22394890c3e2454622822d0862110c2098fbb102a15dc21494ae888701ac3bc85230f4e0e6c22394890c3e2474428891b187e245460882a700924854a3181930472131456982d71e66192a218ca0b0ef21ef42d58394845b01ac3bc85230f4e0e6c22394890c3e2474428919b0c9a246c4638915189a30441d48cd3054e08b485c87550a1a0c6418d90cd02e23412212c02d158d0e8e569869d14521d7c4ac8bd512c224644ad87ff18220e6c035948919a60a9c07c94a71b0a367c7868e45057211048f68dd9074624a2204c5c30d890e6e03585dc852701ac21841ab82b6033a08cca830d2a29fa035c1ab0c261de41ee83950a5601ac2918293023240ba153c6a90d362b4a14ec4e308490a4e03583dd14160a4c002810685270a4c505829d035601ac5b3864308ba36ec31f82a7044a01bc176c8cd00290a4e505864300d6)) (q (ReplayFast.packedGroup 6 0x52433184cd010d06e61b08af715e629044e58a090afa2b6c0d5878f0f262bb434583912766179c24a84bb068e37043b0925f03f207c44ad8963189a1ffc47f81b91562472417d81bf03862b3cb9d85a719422a7a0dfc5e70ff21fd442d87d107fe39840ddc6690daa09720dcc5830a3247644de41aba6921e3a0a6c1870306053424780ce8267039c29941078afa163c6b286cd13b501360df804d257e06fc52e8a9f009a2b0408380f100262be40358af914ea0d240248a41141207141d48b0f12e225d44bb881f11fe1f949568c9b12ce0abc00281f4820f29d40df8a5d06922a7c024804d158229044e58a0915b607dc1988af90586041c487884f10da026c11b90c1040a04cc38f8ae50c86171a099c6a90d561fd41d491db25b61f42083ca9f009a2b0453a81bf14ba2b6c0fb833105860b7457c81330692012461f8bb7118e11c4237841b03721a2c0dd85a71f1a17442ea80110242047c752810701a203cc1358729166e44c40d541bb953e013456082dd009a2b044f18549159e28cc6f5830108ae03cc2ff8527035506e65678a9f14ea06fc52e8049009a2b0456d8bb71b0243ec47f8c3f03ee0cc416182dd069229044e581b915ca1c7c4f1890708ae44c46f58b9f0afa17fc63c81bb015e3a5a16ec43d088e14ec57242c395f20d240248a411396282457984f913de2b3c03782dd176e2674239847115ca106c21e85f912de0b0a16ec69f03ee0d244878975128e21b404d860d209e0b7479987530bd6109c3fa831d01a61f42198c01315e60c8e65f820188ce213a099c77914ea2b6c0fb81bf14ba2a7c0268ac11482272c5048323038a0ea48eb8d2f111223ec4b8868b0d521aac4b38f51255a3ccc6828d29167e0b54157857d159e1ff4879818b0bbe14b430e84eb02661d220fac3a9039e3d4407b887e83df2c5c9d841bf837e2b3c1b289e2837f0d6c0298561037e004c57c81a713c60c047ac8137146659b20dfc4250c9e03c40dcc5f91bd61c6a026c053009a157c0dc8ab10c561c5c71a901713fe487a0dcc04d0a2210fa0c9cdc71d9901360dc8a5d14ea0134009848914ea0d3c0e28ab1153e0124100881d245d013652e834f038a2ac454f80491482272c5048af309f22b6c0268b6f20ae22ac4598823188a2f9c41288510fca25040fa81bf039e04840c98df7197e4ef481b80b1057207bc26990a48403004c1f58af8837329d454f8a5d009229044e58a090ab606e42ab91ef01e6169c0e2834f039e2074410881f1822313445788fb04ea004c57c82012016176c572857d0b0e4c3c69f841b01a22bec1d48321272e4332100c01315f2190c812820084eb3284579420988de22cc41281cf838a0d3c08f41b98372103420d843d14ea2a7c52e804911622b6c21a81f708de12e44558d3f188a31340689324837306e422c81cf0fd603c20e7c55b0a660344987857d14ea2a7c52e804900262be445881c502424f6c68241b98ab6030a078c27515da2bcc57c868f01e225cc4a18151153e362c57940f1839e297457980f11562054456782e714ea06e454f41cf82a22bcc13a8af915da1a3c76480f104ea2be45588aed02fe2b942f68af30d1e2a7c0e78ed5158224fc1048ada865303dc07a8b0a858b106467782c516e506e681b8467128d03c623f87790a220de4567400f8372003c07886cd0662120c1948acc8907003c23fcacf066300b400e8af8845f2a446da8a4e82a30cc40dc80f10d9a0ca436680f1037208bc23f84a1066200b42418150894312c4148821d083215943ac81291b4d120e5488ac70302299c1708acd0d1e137223fc331005a2a440788331084a00b423f8a4e86532cac59387b907b606cc3b980150652138c31f447f8d9a03c40dc842500a210640168a6702a213e436682e108ce251c4468ecb22e253841df8b2688cf0d3c02481c509f230fc5db88ff0242415c74d80d11aed0cc61988151001e2a7c53a8aed0a862b6a212c35b11ad10668ee8291043a0d646778759066e0a6c97a4331801e0b9c56742c386261d6a117c0f1045e303c6658773066200b43dc815129c2060420c422f866208bc01682c30302119c0a894e10833109420c859d0a7d10965f38ead11f225c43be851688332abc5258bd124850b0e19881b901e21b34165902108321d642fe80f92bd22e643d582c281f3156c69f80f90a651066078833103721b3431c863b08322e642e29060883306e407886cd065a18ea198c151001e03c4212822f08ce297457c87c3204212247388e3b087508be07881b908fe0cc4117855b083111fe007827488cf18ac0dc4425801e1092198c7b90ee106e60a8800f09b200b45628151001e1364016848282a31bc4007c1b90006054457840038ef206e43cc80f115921f0c00780030ee50b7616e86a71b1106e636881b914da054457582c720e906e63cc81510f861b4407882290ada1dca0a8c01d02a22b22078c1b9003a2b1c07881b9003a40220a8c6d1158d03c623381b90f7200740a880f11f760cc43238ac71522299c561850115450cc60dc801d094105460dc83310c8e1b3459383d50832007456486cd164e0f5403787b9003a120c0a8433183721b3459383d516561ee41df85a7066201bc56a8a9304f21afc2be8d9111190cc60dc86cd16561ee459383d500de0efc2d3801d04f215f4982847f1532) (ReplayFast.packedGroup 6 0xdc41e681428197313417b839f063e30443c0817113ee129c0138b0708020ccc44a80cb069a034c5008ad718324fb2065c2f7182227dc0358657189a0e7c18f8b070802032c1a38ad6819730441cf878102e227dc2538027066621cc17b91e71e8e1f643fc882d1022216c19580cb2bfd065e20c8197045200120cbc36d06f230444fb869f073e1e048bd8f2510e6065a1b6cc11080227dc34f8ad6832f065c0b3948f06da07349628856832f00a460889f70d3e0e7c3c084a722f63c94199887305ee1f643fc8331105a20f442d889503f60db405f81cd2c0d032e608932f073e1e044fb887305ee145406c88950286065c0654379873e31341a38b06819758cca658379019502060a1808107860a04b19436d873e0bdc1b6948f056a0a0221dca0113862c2a20cc419005a2b0a210c0d10a22472405b841b0a62038c54881151a26159c4b08539115e20d40058afb03f510660168401066621cc6268c11073e0bdc56589af283e3ccc4fb878123ce358c2538581167e1fe43fa885f10b6203c1a3831b06561d8461c94228803108460889f700d6100443984190d160e7c3c0857d0216281a198c28f27e20cc2085c7bd19321bdc3d883bf036658cc12a86851226137c987810a884310040dd8ace8833100460892e0880306ec608802d080210642108ada883300b40f4804c880306ec0168adb020e3134622839f05ee2b9403285e5080214b470f8418880306ec56d8c11080210865888af2880315841ffca5d03d601321f5d2a30cfd0a7e0c08d04837721cc6088b0f078a1a2cb198255037601ac68e83eb096a0a7c626898d0f320d8403183c510e63044587829f00d60ffc17b93e10b4e532c09e8d050afa489c345963304aa06ec1f58167094e444c1998c4d188a0e7c1b0864908023e3c4c287e50832158410994c30316179464288951a5202fc5d944198eee14c41a08f1a87ff0ffc626854687ff06ec1ff84018c92173a1ffc1bb0c920bdc6088d05161e1a2c43983c52c66095414f806b07d6532c0b384a722261e641998c4506c23e345598f8f12fe26146628e130fca1094a6184ff088e179406e85491d8632144f68a4f01ee2d021f5c5f908250a7e6088b0f05ee21cc1e291131a0a129c19994cb02ce313414f8bb90ff22e84b19883d039a3c7c0fd429f868629a40dd8d1d068a0d043248a5111ae2a920ddcc111a0a21cc1e294cb02ce2c3c253963305ee444c1998c4d073e06ec01380b30ff21fd4694883d10b6203c413829f07fe2c441f58b07068a038c28a81430102032c44a43eb839a0fac0fd43ff9556340c3d643eb9a0a059c1b082292c4e59dc14083798102050a14fcc11161e34142538873078a532c0b382f722260ccc1cf8c4d2c6606ec01387f5101e1fe441e8d29016603442be85111a7e038c1a28ba1039a3c7c0fd83310d3e27f414f8aba83770c6c18f8343068a00a40e687ad0ff22c440dd4333889a347450e83331472028c0508c4d18220e7c3bc82f70f320f1468283f50afa22145ea837914220fac068831b068a28342b0845e87d734fc6388a2086f326345144333989a0e7c17b91a918220ccc34589f68667289468e8a1d18220e7c4fb878100d615f438e853508360ccc298807b00f201dc02c805500ae0d3450687eb0aba39e450c8bfb296d0cce3b08961115e434a198c60521a1085601689ec826b10048424107805a0134083864903d2019421281eb14b9041e016804d15b62bcc17381350c8e019454f859115f21a7c27c82150eb2044c2478106842b00b45798adb009a04d432380650b222be434f858f0a060b9c898939d0a222b942f28a9f0afa3d643ad8435042a14cc07c8bc108c22c6c91e86cd0b4e02747a1826b02b63a9ca3480ce842b00b40268359026a191c03285910a4e127209ac02d009a0b9c198802d009a01941b281350bf24b1c10e84f50c7a556422c821528be1bec2b24331805a01341ac859109d10b761ab812685b3056c1c642c380d200520fac30f25b900ce0198ada837f2c3c57c403395ee00cc57991050ebd06e62288ffd085900ce54f87c500662bdc1a384db03722ac45458af30ec2256c62681bf15b60404770865707260c6c06889650fca12a44b188ff12c222bc4a18c45148228240fa82c30a6a45642be843b1c3a29742ae8f8c858713e420d852508d61e3c3459073240a362c16c84d10de507d62988533066610d20dfcaed00661f1457b834709b606e45588a8b07262bcc56d925f18ca106c3a041bb907a07ea0dcca8b07262bdc3b1895b189a0c6c06c8adb15162bdc3b1895b189a41946998c4515e629044e58a09113a07c44de81490afa15fc6948c191f4505265f3944b03b100ce3e2803315da46e456740338f8a06e457b8adb15e6179c3468a41139628241a3876124be37044ad896112c625943ff89430fca00cc1a3876112b631344ac85e706c229044e58a091122052405b850906362b3c55883910b221e4a0a4c34724be179c3b08959112210044b287e512c623fc4b0894312b61ffc626868d1b8207c40fc8e8f0fae003442d8863113e05240df83a720c6070c21683f905b24a1a0a4d0f9092e06ea019c1f103f2179c346836105ea0bec188830d029206fc87c8421092e1b543eb80330cd105262f3868d06c2070c1f983f910060efc16c813d032e0e3c1e782551102))) (q (q (ReplayFast.packedGroup 6 0xec4f480a513fa004c502807f00fa00e44c3803d0b56152446f8cc5182223ec4bf900b1b1a27c45e991e7167e0ea449a8d630ddd00ee01b8039007a27c44f081ef13aa08d44ec803b13ca10a4104403b83de275411a89d9069e02944fa81bb13c200ec01b855b18b227f41008df6846b07bc052817713e907be052862b13e906ee05289f50c5606ec00989fd014a27d401b803913aa3ecc4598825039e05dc4ec41bb8376156c2af89d5140a3b1c4f241bb940a02944fa81ef13fa06ec25889d883771ef450489f1014a27d4321803b006e518c6978849073606ec37a85f900de0b2cac741ef8e4208543e14167806e00e40e2823882970d5c3e741398ebe2802052c0a5007a00ec500834719f227c2052c0a513d200ec01b803d13e20854504813913fa226c63a8a05123624745db885128c6276412089e51892278209cc21513e2004c50280a513d200ec01b803d18f2245448e8c1110a23414a31832708be276205fc2151411029601d8039007a27c463c891b118e028e4f6802d141216ac2a440a18d962a8a04fc3d907123c2c7ac815480f709cc13581550296121403a40799592004c56540778e0e17e414840598602092a02bc5891f31009602a8025006e2d0202ac05500ae288413a8ed311f6208c9b54057817e28440518a3906b2028c51c80bf1422015c120855b0272127202bc055014607bc51c4055814628e405f8a1109620164510844d00aa28f43cc816700ae23e41df81bb2482285202cc055017e28440518a39096228f40518a390abe156c5068ec71439015e05080a504ea25146384055814628e400982dd017e284402b8a1d256628d422680a1014a01541a28a0d0abe08d45104057817e28440518a390c8e05fc02882c480ab02fc50880a314720b74323844d0142029402a8a2104ea14142ef88fb198a2f8c2a080f3087a19ea02ac0bf1422028c51c809f00f601e403b80590142015402b84bf194e2864506842901be434c7ce812085bb02fc50880a306b228e2164c6cf240d082e3469206811f023c03a40f1866e0b7419f40a3868e02fc50880a3013e02843b180f112c6259413a8c3f11fe1f945108931220e0fdc105857d07220e4c1df8a3d142a0c041c49399208a283409080df143a14d43ca8d4d0eb509d62d5844c8473314c08f42358b56177c47d88fd1046250c11a916081e3028405280f0846b1b3405f8a11013e029436886d7146228b410e85f90c8210f488c40f19c36177a05fc0bf01e211320f5c5a7203103c603b807900ae01ec02a805901e239e40f58a3d002628d436b91611282212c790420b8752441a0f7c065144907ae11483430752441c444884b0c9903c607880bf94720d2c05f40f183d628f4078801d144907ae078805700f6016403c805500ee32ec0f583a906864bac88341eb80f601e403b805900aa192a0b3ca411da624c42d58327144104e63cc844c81e304e451e80a300f601e403b805900aa029402b80f1146a329c34f8733027228f40788a3500ae016403b807900f60154653869f02cd03c65148139147a03c42e3820503d60ea460f888b0686441a0f5c1f70146027c11a4167a402250209cca29068603c409c8a350bf208a405180a50c9a212460f884b189a222c4a0898d220e1ccc8b08a1507221a2c36684d70f2a18e43408b49092104e60098a3906a203c4051809f0ec2258460f8239040a171a078c343017e28e450c8643146a015c02c807700f201ec02a8ca70452028c050864d1092213c60f884b189a2edc47f888b1282434c2148a1d01e228f44c68a1506aa1ee41fb91611da61e6c02340f1814602948e040bf84521d844b08c1f0c9902d62fc864127ee0cea026d66d019d011e0268047016a02fc078817f0c8e1dc43e18acf020f45bc80d82f281e32b6c09c80bf016a03c40238167159e041c8b7901b0ae615e4b328f5f02a62e440f7815a82cf2b3c05a8af315f21a7c57285e502722b0405f8047020e14b420d860b121e2edc73f8a9e82732b9405f80b501e22bcc023804d098e090457c8adb153e1a7c2f28acf020e14b43898e1f0d9a464205ac0b5017f011c172804c816b0134023801307fe0d7424e4047809a011c2b08a5d03d601341ac80bf009a03c405a80470ac2191c0288b72817f0134023856114ba07ac078851117822a7c5728acf020e115c5458adb017e032e2d395171ecd02fe2f2839315e60d140e284471396290413a88fb1206389c4348823198a384c8d787e508fa34e48ed935321721b64254820a808f02fc2af804712e2032c57c84891a09032e02680130d9203c432385f9159e041c09c4047808e2a7a05fc04d02ee0b22040c419000a02fc11480cb00520ccc4398c11073e0bdc4fb8781051e129c3ec8331105a22540b38081000e07347f74197852a31e205fc419017e100457b8c4d18220e7c3c083471e55059e06588732c66073404040bf982227dc1cf8781094e032c1478029032e0ccc43982f7078a58cca6581cd02ce1fe449780bf112a3c7c04040bf851e181432d86ae8103032c60889f7051e0e7c3c084a7066600a43fc885b0fea20ec3ec882d10e60bdc0fd8d632bfe02fc040428580524262065cc4d05ee0e7c18f8c110f0205c40138b070196145405b91c318220e7c3c089f7094e1064199887305ee202c40888270fb2479c142911315b6) (ReplayFast.packedGroup 6 0x388458d839795861a2c34f878f159908be22384f91586179408a83bf03be0f54260806f068a44ec444888d1c4e21a44118e1311fe11f4b678d3908e2037411785ad0049091608a80ec83fb04540fe80ed158907f61228ab3158626bc1cb8ac9095e011c3dc8acd0d3e071454881fd18222c42257cac3221a2a421cbc24515662b0c2f289af00261ef456680471f1a0ea47f18359077e0f1c2cc8a911b0e111c7618205098e384c63c4245839215f4120855b261e2b3420d84b1158a091456487bd08bd0916561869f1c9e41ca0e4c1c9154609145f48a4f152212bc3238ac5072e2b245619527156644340238ac91d36240c3f288fb1c262b0c73d84bf0d9a003c5668b2702020efc83644af848a4c721cbd31f048b07245518245002619243de8acd1a0a25d447f808b149e07141ac8c0f1f1a176a122c1c915462b0c5648245159a09043dc8ab3008e3e341cb8a4f02fe2a448868ac4872f2b0c0e285db11ee2a445ea910d1b363e3c5628ac700b201ba122c1c915460e5c56285c312ea23fc0bf8244872f2b24561869f03922a8c673897112e625d46088e271c26250c47f847d20e6106c5488ac915861a7c3bc89af1daa362c74d85a3158e1b3452790df15664c3c2af83972eae12bc34086010bfe04ca2d1c5e50d3e07f46c18e7b037a070c05182a68abf156c98789ff0b4512fe5618ac9221a011c2f2869f247a374c58d41c99522072456684bf158a34144b88ead0b8a293c56184290c56514a25fc1c9159a2b0c4d785e51522340435586a9085234144b88e271d5a2e740f8844c839317145278ac30eba01e454884290b8e1ee402381c9158a12fca298f8d1981072656181c909f226bc2f28f490dae2acc8a6855f0d4212144118c4910623fa22e3c5c5149e2a443ae807915861c149298ac51e922aca2e2c0df15861d745488ea117ce23e446a8acd1d3601e22e1cac315921a7c67340c7887a031a14fcc11053d16a66f587b48b4b250c81b8a908b3f07cc03f45478726299c51b85468b3b026404a82128607579c100401b8606006a2bbc113021e4bc22b1cd3f261e0344b6a82f08aaf22d403f4551817e24bc359453f82260cfa1cbc073072d14ee5268db5151d14be03783c5227a1efa249c5a719162b2a1edc8b70411085e10b86f8865b044c19680ce83bf0f6c2b1409382a2024a0a6c9cb136e1b844dd407190fa1b948f7401f803e01c4484848f0bfe44a49ce826b2ad60a94924401f80e2007c0ac809506020f4c7a6409780d61df2038c15900e2560418983d3241101c60388313036606c469b814d225101c61898097177606cc69b9129092601c40ac838f0f96077c0ac94590a5a14d40d881b3015a04bc19e409381262ba2295caf51ac62b5a0a6c159071248242439535029a01d2293c6db1bc5149634e869b00fd148e2dd96188a2f070c0de8bb300fd140e2b08a528a032b146868a908497092c41644e9874e3b6a0cbc21500fd01560f7807e806f00dc02a8196850b0154142443b80aa10ea198c0550661137602a92708293015401b814883bb00dc02a81dc865300dc02a8328877701541dd440f806e015420742a7806e015415344d9806e015447044d380aa2132268c055006e2162266c055006e20fa229c055006e114a263c055006e1fc225dc055006e22b225cc055006e236a01ac0550069055e01b805502ad091e02a8246896b015401b873c893b01542d4425f80aa00dc12f449780aa00dc86641a5806e01540d24295806e015414a426980aa00dc134401780aa00dc00b421f806e015410f4491806e0154915408d80aa00dc04642ad80aa00dc156420f806e083a01fc037007d10de02a8037086d00c602a8030831f00dc02a818e84cf00dc02a826683fb015401b81fc833b01540ce4489806e35fa242c055006e343a241c055204d11fe01b880688df00dc02a919c88cf015401b9342809f00dc02a804e88c300dc462445180aa00dcb69444d80aa00dc6b5440d80aa00dc88d43ff806e30621e6c03700aa4a9209fc055006e04fa1cdc055006e48ea0b5c03702d50de601b927486e300dc02a899886db00dc02a89bc86bb01546ec435180aa3ad21a6c05523d90cce01b90aa865700dc819432780aa40fa179c055006e3f1a172c055006e17da16ec055006e40b2165c03700aa2182162c055006e3f12148c0371f0909d602a8037175d003601b800c849700dc3ea4239806e1f3211ac0370fa1085601b8b38841300dc02a8b08840300dc02a880083df015401b87fc837700dc02a87da82cf00dc02a87f6810f00dc02a8086827301543ec40bf80aa1fe2030c05500c1029602a87f48147015459f407f80aa34a203ec0551d2d00f602a80370fe500ee70a8e7a80732fe456c8aaf02be0df4307401b8676006c19b40378076280401b807d13b100de01d8a01006e00f401c89e9184e028a01cc03b0072280201ec03b140200dc05289f5007a0d1c3b0895b00fe27541ab93cd05ea0c0408989dd081a0e4c04091c9140a16444f6407f807601fc500403d8076280401e80a393aa01fe1a98166807b00ec500810913d200e63af8959198600e201bc07f13ca258445789e113e200dc01e90b280ff00ec09c407d86a200ec500876112c2307c8cd4039807200f4051403b93c200ec4f48215141201f401c803d0b5634c203ec0bf00aa)) (q (ReplayFast.packedGroup 6 0x177c2f184650c1d04ce099818f0ab612c40c08132831f04cc0c78a730c8e042c72b418f8216526c578808b1f2e2b62099cae3021646b42ad81330c9e38e2099c55b08bd022e099808b0c922fa408587c282670d6c0c781c90602003c6f5843902122afc57184250ac2042c57c952b1c62526c1248aeb1eb244c409941c98216533a0c9c1b31485063e21286430303042c57c82932d0e06020c2c10b00ca01b20c0c151132d05fe02481ce82fb29ccb3f8349046d025604a83d91e99053e2ea83f8826f215410440038006003a03cc0d901c2065a001c003005a011c03c8292800700b400187790f8604dc4618064826f0d640018779005a1f0c324804700f201bc1e285a7011601442d08137029e17fcad4864901160144037802d008e1004752897d0d720bac3cf82530d9a076c15193170d09053e898806f005a011c2d3875b09ea3004247813d1ef21b347d8413782fa00b402381370612525209bc02d008e391404ec08112f901e6016804700061de43e185a706ca007c09b817d0602027439b85c9084a053c03c83591d4e0ce427083bf0ae630a40bf407980061de401687c306ca04dc03c414f86ca007c09393610af61384745409d80061de401687c306ca04dc0a78079813a01e20a7c3651bd60c040be801f005a011c2d3864906b2022c7538051029e049c66893cd0672078c1df815b18524e540bfc96b1e5a525a0a7c57b2b0213541514137803e169cb78861d14661ae413596d1010b1a140ad848d060a0052001c5a7000602140be8c991f1a053c037813706c9053e042817d0006169c64c8f04810b021403c8657001e02760168047292e01ac6974085a63e000e085800280f302745324003808e000c32b8151010a01bc0a7928a8007169c0be817f00063aa47c6400382fe02742cd808500de053c001802d008e525c1e283990ee60d049c68079149a1c14532417f813a1de4085815c810b053c001800f005a011ca49808502fa525c44d968729290216007802d008e0d943b887730682524c368809d21be07141ac8a6505c202120bec09d1571053e2cd869f156a02762d5810b008d000e0858047029e166c001869f292d000e2cd80470b563e342d3800300de02743238a65151e0b849e04003808e16ac3bc80032d0e0572001cf8d0b36011c2d5800305ce50ca0a7c10b008e16ac7c685a70c86192404e806514ca2ad409b86131a5d04de00f96f11466187435c826b2da21ca434282d9262e55f2085c02d001d041622a8e2281130d2c04440c7817e218a050c817040102260fb8bf680b3093c14d825080234034007cac300b2299c0088ac901120284563800f286d02860088ac900b201b40448acd0f7202841aa806f0a8e30da050c089159a01b43dc80a10f2607840be87910d160044564805914ce0b8456181f70686031c1c98b6300dd02860088ac900b2299c170806d01122b343dc8ac30722028434581f70686031e8fe8889128238aa050c06d01122b343dc875716ee053c3c7857d002201647708e6d018e1e0c2d381850141031e3278fa8811301645338ac30112004602c8a671586004c56680c700b2299c5618013159a01b43de86f70f6200441ea806e80230d0c0fb89d7002234bc432857d0cba1a2c438810a81130b1c56440798d3e0b84976406d80b21c6c3ae808900f22b34561805914ce01b4063c3831a5d01b63ae808900f2011c0368aa306023d6402c8a6706862b0c0fb8acd135e2a4469786ab0d525a1c6f58ac50c02031c559855b0766154c06140c7875216ac22184b8816b1b74104408980b201b45518a67158605fc04481f7016a293c1918a90816b0c04023872100da2a8c02c8a6715861584212835b07662acc54880530c9e150c09b959d158e03cc0828d87016a0efc063417f80b20d0c5334089808e1664037805914ce0b841328ac280db01b4548851100b2299c5618193087e293a036cac3008e01643ae8ab31f1a2a44214806d00f244348d18ac5158e17e42d440779d9647fc827406d958610a40368acc80b32a443ae818100f2063c009817f154607242be8ac300b21ee403b8397158e05448f44059831e191c02c808902ed033667180cc80b3011c0bf8aa30eba060403c8ac308522acc7c691a3158e063c2fc864702fe2a8c8f8805915fa166421e83b8831f1d740c0807915862b142f2817f154607242be8229135e2a4421484f90b0615fc0c787b9008e1b5c8a6868b0d46091c3ca8485014a0e4471388691046384c3f68b9d189211cc63a81cb0882012c9cb8214831f06043ae8ac302fe2a8c21480790bca07242be84f90fbe2b1c0d5878f0f2601bc17b868b072251948398ab31222494c4378d03149d06060bf8181039105fe0fe8a4f01161924564817f158a2a44561818f008e443444d8ab304822b320c7c1fd149e022c3248ac9158605fc56285e515222fa40e4857d0f722b3434f818f1636362c559894112164c3a0c7c1fd149e022c3248ac915862fa43dc8acd0d3e07242c38585152213e40bf8ac50ac215f411489af0d9a054436d86d9045e09145598447031e16b40f7846f0fd236240258d7c848b4c3c69f82f10e1e27ccaf5418f89f2111c2ef818f08e206f402587ed040108be561869f0bca23ec71391cc83fb2b0c1228ac50bca07f454881c90afa0d6498f8c0d15922acc2578047045e) (q (ReplayFast.packedGroup 6 0x4b3c4ad895912c625946228c4d11fe1f9469992d107e20b540e4868b0d6a2b0c563820f1ec607fc03f4245a4f62dac0ef423b92b631340078acb068e0bdc1c9831b12ca1f942548959198621cc559823b21d6152412287b1077e077c7a8836b098209640ce42458d9a1bf48c28ac48477003c56587bb046f2b34672841912b505de1ea83010e0613f411081ad02ed08be8f3800f159626bc18c878112da0be4253807f042a026c5484211801e100a0fec3071bbd07865578d211559076e04394448323064467840dd8bca31e406e8302839f0a442ef41c98fa62daa0c8d3af275906061ec83d7002a1c0c35a8b6b09be1a141ba879082ef3d04918833e82db170476e801508121e120a8c589014504ce3b089650fca258448c895b189a0c648fc82f9105e083430d41178e4a0a9c086c3f103220fe2085d32d0c3602940e592c480ef01dc0868ae080ef3ef408584a70d1601dc3908ad103ee0d0c2be89b70ec2045c4ad8ae3188a04cc553884103ee160c269851909a104ce3ca839123f20c8430780d1083645645624117894e0d0c3b0895b189a31140fb89b707521aac18c91f906420be417d860f02e2029411a841d1529043603b834315a215f44db801315c616142c3800f005a2b940868865189a21a4438888712e22c3c8f3868b00d604e438e8457226220b4540961b015e42c42548142821b01dc0098ae3001e590c5538229246a0124035810b80ee15f456881f70686042c8fe8971022e31344ad877f19ca043208bc1f7068647e47478d2f021b2b840098ae282172b441c883a915c6004c5708e8f269a522203bcad100ee2b7c11483430afa17442eb84ab15ca042c345869f0e462b8c3ca83912c0222145ea879c821713e42eb849f05c207dc1a18229136e042c0b983a500c2227c086888912820fdc6af82bd07920a42086c1f70686389c4348ef9209e1464134410bac0247f4444407795be0b84568822903ee0d0c2be810b00ee21ac6268943183e256c3988ecb0ec241f4345869f094e1a8c5708ae30f1e1e544dc87b907222b94b0086dd079205b473c407782162b7c1708ad103ee0d0c2be89b7021a1ccc03b89410836128c7138c3b23fa18343b08173074a1d4c2f585e9017a2b84052831d046a2a9c06880d30a0614da086c1f7068608a42be868b0d3e129c3518ae3021a25044258c690f2a0e4496c8116821b0b840fb8343045215f43988ecb0d16129c351810d15c21d844b08c1f18d241f46e78117936e580419092db02d208445e280a4821b1a2c3c7879513721ee41c882bd15ca580419086dd07921312085cadf05c22b440fb83430afa22244458885109621a461d894317aa31a411d87610e623b2c15d8ae10d161a7c25386a315c61e3c3ca87b907222b9419086dd02e2046401240f799fe0a1c94740f5834e0192076c0a70dce2b7200cc5850031031611a88b881871a0c958874a80fb042c03e408ba80e1022042c62b02ed01f600785110ef20d94037807d000901b60a88e4d012d019e0a18829041100e61b2800e8037042c036810b00362abc56c806506ca01bc17b807d14e659fc0428aeb0072244443780670c5646ac52d4067aaee019a042cad90216006c03e8a732cfe0d9403782f700ca2abc1be8af90bf2569c1a18393131a4bfc435887511122d641b59117209e0954578868b082501f60328359018a095c2fa87c280cf2b64575815f233e00e2024c30108ae007c7ac8679273a18748988ea304d6021200dc01b157e156c085845f14e6022c52d8a9d009201f42d391ef173203cc0e78821115e10f454e806714e6156c0458a5b021a44b203ec08b14b6006c55f855b0216117c539834f0ed2019c5718af901863c343d0807d15d5030e4bf8983103e23fc789856280fb156c033808b02162be4ad383011466030c7ac85528037019c5718ad9153a042c57c85ab0bca3b0c29c952b011601440998a5b138e071403e8a730c92006c102811701da236448d401b86b214e400d80590e7503b60338ae302162be42d585392972045c48c8981159a31c422b95a680fb07142d5834f00920e6c47b8847103622a4891817f0242360407a80f71faa01f41b8823680cf03b40338a7282fb0f3403f40ed811603b2033c08b14b62b640858af9138e08a43b483452cfe019c54481810ab63ca454e817d0136183c20d84270a6627fc0688dbd015a32e4057881d189a097a0bec08b14b604cc0c0855b0c8608a454e804915b2042c57c806715120c043b4890f122230fc428817f197205f407980d1040a155407c83eb067d063e62781ef2d9906060458a5b157e042c57c949b15b2019c54482292cfe1da44e38a9d030203d4794818f0eaa0be40e4890717aa330c616856f21720ca20e4c08b14b6012456c810b15f2019c54482292cfe0d143b489c70136183c11a84272d0e2bac4fd80a501b641c412f418f95b2022c52d810b15f2019c5448f29157e1da4114967f29362a740c080f7138e063c024890f122230fc5db88ff10a221bc65c90fb22463f541bf8df501460b5c104418f8116296c55f810b15f21da4114834515b259fc0338a8929362a740c080f7138e183c20d968715d627ec0c78cb901a2036c29a82f30afa31aa0c7c81d1042206c6268c1f17aa0c641bf83e118e106060248ad9039e207440d881f188a330c47d8deb0a92) (ReplayFast.packedGroup 6 0x183439f841b022e2a8c8e485350622039c52781c51ea2046c099c19b03b5045e7db8466821702cc53e8b5f1685026601880991521027e0598a7d08c60c0404f407b8722003c56580b314fa1e542be83470ec2256c5f3898f04e209ac7728aa303ea01ec34085e31b7e1edc2048ab280f702cc53e8f0b00f62d8a04cc68b159a003c56580b314fa0d1c567876312c2258c4a188ff01320e446d7811707aa042a08bc68b1af22b32085cac909f217642f085a707da3c3c8ab4099801e2b2c1a3876312ca1f944b188ff12c222bc60f8943158e2b34567810b0132017c25384f3094a32b474c85d908e611ac0de8447099e16dc47888f511961fbc0dd804b25b20b5c1f88233057a07dc7fa86ac8217003c56583470ec625943f2896311fe258448c89af09d2070c1df83f9055e042c56484f9194215ac2f0819f02e231943a982f905f60922085c6f7132502660078acb158e2b340598a7d159e26bc04c810b1592043637b87bb03021ec2085c3470ec625943f28961128613e40a4810b0aa102660078acb068e1d8c4b287e512c2250c5638acd016629f456789af15460d543dd8ac909f20264085ccff05be0a2c08686db0db2076a04cc4f90ec625943f2896311fe258448c8943017e0184051892f11de045c359858d055a440470e4031801e2b2c1a38acf135e0ea40188a910ec634844b6895b12c225942c385851822250c48c87e503f602648bd8d0709f202940518bc5022e3fd40998331021502660078acb068e2a443b189591986258448c895b189a0ea44b6868b1a4216142c38ac70ef202cc53e8ac90dee08ac105809904e20f5c4c786850d06317c6f4422b958e2b2437b80b316f629f2105c00f159618541a389af0b4e102455985012172111c3a887550a1a187c18c92db051e065a0fdc091159d022e17d8234806300440078acb12b630446828585135e3ccc587869d017e218c018880f0a4a21ec10583a9159e022c562967712ca1f944b188ff187e258448c8c4d0a220d1c05981fb06320c8417d80e3038a3d446aa9405079e020c0cf819b02fe11820fdc9af001e2b2c4ad8c111e662c3c018883b101e34142c2869d014614942be89650fca258448c8959075208bc2f68347046e0be417d81fb042a501454884410c324cdc371822b021a082211bc20b0752003c565834711221084632422f8476358a105c779001e082c5654223843616bc10441c78b62071c3ce421b92b625646088bd5007a1e720d8cac70bda2b3c2d78ac70dc21e7c82e866b1b3e531415c840508f622dc1ae41578c3618842f7844e829310a42f2875f09f23744409895b12c207dc0fc81f1115e05242398157064e511a0d4c4f722c505a622d821a812b2c645bd82710811023e15e808e81232b14045c00f01222b340b48acb11ba02542d3808b1566003c5658091159a0ea40d48a7d07aa05a43b189591986256c6268c11135e161c2c2822301e606c42a293d50eaa143428587b1161e0c6424b87c7070617d45334223812a169c0458ab3001e2b2c0488acd075206a453e83d5060205a43b189591986256c6268c11188a0cfc10e8a67158607dc6fe90eb045d082e0b48763053e256a0d4c00f159608dc048c095011616740d48091016629f4180833f0362090c9ea8d6f1b7619047a685fb2c4502461058325043a299c0d4800f15962d443ad8ac30c6607dc3d887bb0121082e11181a9012a022c2ce80b314fa0c0419c81b104864f54ace8b511eaa588c7a641a987aa082a04ac20b1e9e0c041ea8b7b1e221c4400a824f067e06a4a3b8094849f003c565830116f63d3c38880150dfa2b241ea8f110d9a08741118a671e9a06a419c83410ece16944b04249852a1862122c0e706bd08ee6098010841f07dc634420b816629f20e7c2d10366139c00a41cd8f3e023e15a81cc80f709c4135807b002a1204245808e839b198c33385f30932132c0e4c55708f5066635480a2831b17941b384ba82d3003c1a38aca81670bdc1c9819906c202cc2cc8acf07820f0c1df800f15960d1c008895b189a0c6c699896311fe02040b483e905c20b7c0c685a70f6e1b347f9800f1596481c4d785e1195a05c41988139112a23b428a858c82d30e4c0cc83610166166456783bf002225943f2800f15960d1c1fc81690b4e174c2ea87b70d9a4a4a0c6c3e905be06320b4c0b307820f0c0078acb068e0bdc1c9801112b6313418d8d3312c623fc4b0894310e606644d78ac303e207e40c6816907d20a4439982470d42181442988950d1a57fc05b8284831b26bc7ea81ce81670e4c0078acb068e00444b287e507e60bdc4ad8c4d063605a40cc8fd907e24b446998873135e0dac85881cd031a02cc1558ba3028620ac416883b0272059c0fd84ed0da6082a0ccc39305ee0d840078acb068e0724567859919ae39f47c78c3500ce0fcc1f892f708a6202c008895b189a21cc18d82e52162070c0e28bc280cf0e4c17b8889110e21a4439831b06d642c415b81990166059403341c995920d8410785a70391083e564800f15960d1c3b0895b0102091456641df9b7e2a8a0e4c00f15960d1c3b08a7d12b625640408bd5159a3e3c5678a7d0f76003c5659237048a102455981c9182a1ec456286f7158e339411d84471521072612281df077e003c56587bb246e10245598a7d135e0bdc1a3839319ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2400e801b005a011c01c801f06020d6475380f5077e07d42128c0f00a201649e68c2912d638cc07a803906b200240fa8c0f0602007c753842500a201643ad8cd103c6489c0a981b102b5016619a812700b256420fac6490c8e18b207ad12f06b2002400e801b060200e43ad801f248234ac19c8f4d02b61054173969b01ea049a0efc1870779076e30081fc839306f41e483f28383009c014832083631d6c20883168337038c18f418180de2a1a059c04715ed027e1a3923e806f120c35884e9038624bc1e483c721ca021a007c1f71d1e022418c816f048d002e2ec854f2d9e01fa004c037001e2b2c1a3800b159a027c5638ac31a0e2b240598a7d00121e643e089af0b0e1614108895b12b230ec6088bd5081a2c3c8f38119078e1a2c03f845103de312c37586cd158a05b62fc85f500d21a0498b80c2813f002c566800f159600244d78010806f003c565800b1a422b32008c3a9068e34843b1896d0b0e16144ac8c3b0d3a2f5420680a302320f1c111400b801e2b2c1a380b314fa0024008895b12c225646228c4d12322f5408c809f158a029c8c6820910aa2b0c2f2816d0cae002ca268c750d9a2b2435a80af006e0be40f8880527460982057c601119d00de004800f159600444ac800b135e2f5408c809f158a463456185e5068e33e40598a7d060205b4053820912c22464057889105f600dc54840af935e101c11c8f59015d002e0b68657001e2b2c04f8ac515860024008895917aa04648c680a70402205c4b188ff1986256c6268c450ef226bc00587a10f3a392430b819b03020c0c559839b21e1066e2f2834705f2008c0f88d5327463f5448f8191894a120a005c00f1596027c5628ac3001200444ac8bd502324634053820912b60d1c2d58191000e002c7a380d7106d064600487991f1a003c565809f158a2b0c008895917aa04648c680a704022f1410489650fca258448c895b189a31141a389af02ee0604274879f05ba08320c0c205002225645ea800f0012027c562918d014e04640598a7d077e0c04181833f066e08a496f41778bca0d1c9d180f703f20bec3cd891f04720ff463e416d813e2b145618009002225645ea8119231a029c104885512c224644ad87ff188a02cc3cc8ac71e1a27ec6c292030361058610681d100163522086c22906be5bec6c2409f958600240078acb002225645ea8799021a3e343ce8ab3016629f404f8301078e04644b188ff1986256c6268c45135e37ac5a885fd0bf62b1c05786e704122a440a4c347217208e44fd802303e23f54179410d813e02cc53e8301077e00444b188ff12c2307c4ad8c4d188a1de40078acb068e26bc0868a4f02124e6419f8a67040a2a4406285a7158607dc634814915462eac31a8dea829307dc7db90310852134a09ac3c70232176c84383e903de167c119410d8a72002404f83c7001e2b2c008895917aa04644b188ff187e256c6268347135e071462882090402205c086841f02161f9c07f410d801e2b2c008895b189a258c61f800912b22f5408c809f0a720f1c47f81c518a2080440b810d03de23a41df80b314fa1de408285a71bfe448c2c6410d874e355c9cb80fe8217107c19380ff074a4e5a082c3011bd62d442fe85fb0f96043c9f2833e813f003c5658009002225645ea811912ca1f944b188ff12c222bc0598a7d068e26bc2748c710f421e7c55985a7018a293c0e28f5107ee0e94229807f013e4ffc6f540c582120c0480b855908b24fec801833f1dea04bc196815520c102de08a841f01e615a204fc559152210f427981c10bc102561e2837907da20a4051827f221102461e28bbd24fe3e3a03dc7510c0e337a004cacf00120242018c79507224722004c031159a2b3c03d865700120254564868d15850266062847a812b02cc04c8a7c8013195c0078acb016629f41a389af00120bec04a8ac901330f543dd927b02da05dc3d840098bda003c56580b314fa0d1c4d7809915921d8458186cf059202544ad896109ee13c400480b70ffe250c6328f73059a0e9c0e44099801e2b2c3dd816d1566077c3dd8190812b17b43b086cf0592256c4b084f709e21ffc48c8f730cc638bc59e840508f60744062407b816629f456783d5159e003c56580b314fa00c45668ac7021a2b2404c83470ec225844a1852712c623fc48c895b188a26bc0858f0b013e02541d283a700f61aec35e8ac30bca182c306873f08360c3444a813502c2143428480af15662a8c2ff810516c20524513853504e21c541c541618bca18340f8860b099a119c10a800d041220cc03f85ad03fd025604f800f159602cc53e810d15920d1c3b089611286149c4b287e512b2330c4d781610eaa0be417d8b7b012a169c55985410a8a0d440de819b07e5058604f800f15960d1c3b0895b189a3114632816103022a8c06c8467158506060078acb016629f41a3814923922b0c20d907282930d543c4814882c3003c56580b314fa0d1c0b09063162e2a8c3ca8149931e09ac772410b959e003c56580b314fa00c45668ac7021a2b2404c83470ec225844a1852712ca1f944d793b3092a042c36684630e561cb40c584f108de076c274410b801e2b2c0598a7d1efa0ed41c88acf021a2b241a3876112c2250c29389650fca258c47f8c3f1232256c62287b10f1a042c2f185ff0f6e2b0c05785a70c16) (ReplayFast.packedGroup 6 0x31cc20a87590e8509061a38136847b04241ab833a821b1d642fe82250bf6043211dc1c506a6177c6ee83f8821b043c19f40038006043205bc003016d08de00190e68467000c12241e180060782117c0030a4508b600184928457000c2dd4227800614aa111c0030ad10846001843a8417000c89f420780061992054c00301510116001804481df000c07741ff800615c20fec003205d07ee00196f883eb000ca7a41ed800654f20f1c0032a35077e00187e283af000ca6641b1800651f20d7c00318c1069e001865e830b000c538417f8006270a0aec0030f89056e0018ae882ab000c577414b80061f0209bc00315e904d60018a9a8253000c2b3412780062af2083c0031559040e0018a5881d3000c57040cb80062b5a041c0030ca101f600180cb15ea2ab42c0802d016603a42d3800900fa1b3430e8665197a0efc1d4810280fb000c57a8aad019603a400485a7020e25c44b58ead10e201f40018af5150e0e6401680b3078a00242d380052a7a243409e8a590af630040a585f5021e527203ec1270cea020c03e902303be30041898388824f18040578f7f04e60c1c4a6815320220e3203ec6750106408c0ef8c01062601f2041c1530106056a03ecc1d0e72300403e8014820f000c57a90c9155903a60018aad0b0200b405986570e4248340c080e902321e743d0856f077e0c040838087019a082442d89390dde049c02f849504c204a41c8942b001104a6001858113861e0471e897112d625d40e28ead11fe29640ff93990a3629c40f68332824f000c906818106021e841df80ab138601fc1d587811c7a25c44ba81c507ce212c47f8a5902124e6419f8a71040a04d2083ce41210d03a60018aad0b0236da065c00315ea2ab401680b3157a148c1d480ca819b04642b781ee819714142c087811c7a25c44b581c5037a3ab46628bd5185a14742a290eb0ade0672055c3ad038638f204ec0032cf902160dd893a810717fcb688b5280fb06cc0d7857b2636033a037c347016501960018af5157e526c592406384e20f44a7840599bd60c0400f80cf02aa00541e883392842014e001835e808f2be452e80338aba0c0480c8c27021237ac2718415003e039c067828302aa173200fc30103c6537c19f401d8ec202ca00dc0030065004e04181428007004c28881850006004c288807d0036007c00484310039007e001801300fa006c004801d0bf21fac074845901564682009c003003e01bc02c806300262a9c17b83930c5602144589603111221a40eb4013805a01640018013003e011c032961b00a610941ad809d0c9d014e00f806f2986221c040801b0482014a032c0470006004c00f806f047a18ac032801b0102221c2974065800618ac2ad81070011018e02c8013003e2b7c555823d00c6589c0234063802616fa02cc02d00ca0d640018615013a0612001c003030a000c009801f01960d6c01680630c8e087425884a1019a04a402c833d0c62139422e83eb2672514400440cb80061594258806480b30d64323867a8007004c00f806f0eba000c3d6839315760164056c3c51fc5000e00f80650026049c016813700ca08f4009801f008e000c004859102ba032c056415d803e01bc5248a8f2c6232c209bc065026e08f425e801f00de2adc529961b196104de009801f024f2fa401687c311a60022009c02d003e01bc00280470026006c03e801f00de049c04083c5110e25f489e908d1f1d049e11e8013030a00b40328003808e006c22f855b0006007c039806e81f3111454c40f58b220022056c6d70f5e25fc4c191af11fe14ea04ec24107bd01ce04e8f8e80cb00b4031c01f0e35014e031805315be0194535801f00de0e4c1a18ffb2c02188c5294065803e2224434923480c7004c00d807d003e01bc0318a6300ca2a9432e954280e316bc7614063803e01bc0318c0d0f7a0012031c01f00de004c00d8081103a0d6c103841b05e203cc038806314d6294c0bf8a9480e329a4528817f1525018e009801b003e0ea4037966f17c2018c2b687bd0f0501b609b825c80b300b4059405190b6480a024c593001100b601680088073482c004402182b6002200fc30100720024016801f008e00847ac84570fd644c42c8939d0092056c13587c324120c141c68fbb077e00541c886c7183a3f8c0ae4021801200e4180801d00420d6c02c838100a248249ce945680a3002400e801b060200e43ad802106b601641c080f9000600b4028804702a6049c19f81e302b617ec20881b1044e14cc2be82c1059e1db43b7917900d901660108009003a006c1ad8051060200e43ad802d008e007c1df83d1002a01640a9904501f2000c0fa8531036214d414e876d0ede056c20d84351a9a36e403984b30e9e559c83c4059803a006c016804700e2489c2be8003034d00860288301001200e43ad80210ab6303c718930f0a6627fc02c84150c4e38fc2718577214602b202cc0390012007cb4d91ef07a23572010c009003a006c001830100721d6c0168047003e01642fe85fb02b603d41df83d10042489c0fac57d034f11b404b40f58602597c7a6405980a2002400e801b060200e43ad801f087201641df8d8703c6180c9b08425034e18b202cc009003a006c016822d000601ac18080390eb6178c0238c2920a2241c4b583910c16025c20d857d0a6a049482283dc80a3)) (q (ReplayFast.packedGroup 6 0x125408d905c801b0034065411b84aa4ecc1c340a197aa30b4066400d81421d54006822d02b608ac05982b70d321a5c08d82f905f6051c4bf8ead02ea0c3c188830b01c2097c97f41758a3a160c12f851e828f05fc722879f023230d40fe814301d21ba402a807f10520c9c12c80e1074e051c0ba888682871e7c3748141823230d4104411b8166056c3aa817f05f20bec1e483c7023601540f78167041201fc41683272aae03841d38ead027f051c3fd411b8dce16bc3ce897f12fa3ab43ff9557017e01fc42d821504ba11e45bf40a1801a0604116815b045602cc34c86970bce05fc09f80e9046e098c2848505024e050c1df83c707920c040de8103038a05041a280df103a25f408d80a7014203fa0dec1092732400c19f8185068208140fb8a1f1865050e11682630a0e14240ad85e7045602cc006813f01d208dc34c817f1c8a25fc4be8ead10d2384c3ff8143030a43746198c7d046a215c45c920316fe13246a44143801a0604180822b016604fc11b80e9028606f409a4143845a056c34c869702fe050a131c22b016604fc074800d02b61a642f3889712fe3914059815b01d208dc7e885af0b62179c44a8915112e248c1e3820910aa05f412e81d11b0905f610488b70bce2dfc6a484051b3d04fe116815b045602cc34c86970bce05fc09f8127045e141444b88fb12fe375c7db817d0f3904fe0068181027e096e1df82bc827f0adc116822b0166056c34c8697027e22244bf825882832f9c626814084b305fc3cf8c3503fa1b34374805500fe090cb5941fd82320f343cf413f8d321a5c0bf8ead10d204fc0a1c1030283037c1a290631c32008c03f86090656147a09fce270bce04d40e78d250309004e11180f3083d0036116815b045602cc15b81fd0d321a5c2f3817f05ee004c2d385b10b5e04fc1e2814110d2096c131820904b2225c2f385090a0e00340308139117a20b46a48143052a249a006c5070a12179c1ce90bb06d607c443b800d124a22f46a4426390d20c9c05182d1217607c4199425b90d2179c374889708ee14240ca414182b605fc43a892302820dac131839d02f905061b0815b02fe096412d820906660c9c05180e1073a07b409e8141055a092410882a307f65c9c12191e4827f02cc2d785b102b6179c11b813e84c70dcc335813d08ea09220cac17f0412084405181f1217504fe73e83c5072625fc4be889708ee21cc284836b04b2096c108401382b608ac11682f7027e02cc34c86970bce05fc16b80130dce1ba416781270a0a225c131887517ea231caab906b01460b14104819506e50b3e1e28c2f05a9004e16b80b30d321a5c2f3817f078a0b742848507059e1e940f8897f12fa21a443987ff21760dcc0308139117a20b40098d4885bb02cc2f3926485b3044411142d781660f1412d865901661a6434b85e7059d0b56834898d0206073c0c242d181c23ab443485210c1242ea167c17f24ca1e94195897f00fe3ab4434858321761824226413f82b6179c34c822b045a1a5c17b817f02b602cc11b83612c5e3f3c1e283931f6225f44c185090a0e145c43988ff06d604d412c825b21ca08d409f429590f20dca116c1fd020e08ac15b868b01ea1e540f280ad045a14d480d8251001206b46ac422d816606041e2815b01d239144c287e505920b1c296822d0aba44f4081422d8166049c01d8134815b02cc0c083c501ea1e541c8822d05920b1c29680ad055a04f44998127052a31c2056c4df015a172410980150aba15342a585b3044a0f8c1978053067502b60c180b303020a7c09380ad025a04bc75780050c8a33ba056c391015a040a164c2512b720022163d04710725954156422d816603d43ca83910a6a406c07a8009027a08b40c083c50f420a564be887303d9079607a8795072202cc9d981e502060a54093813500760da429a8531203610cc128800922ca056401085c91b750b062fe85fb01cd00ee0ad80e9046e00ec421429581ea15744cd852d203610cc12880e7053608f464f8c26847b17f4ac741e58166045411e83bf07920f1c0f2829512fd079607a815b05820af407481e51e190b06180815b024e210c16380e8852b0c041a280f510d2384c9cb8295024e0b04163cdeb0bfa17ec0108f4d0b3a0ab2160c0e9046e39ec09a429582fe04d415e80e9046e30cc63e92db05290af66f581050bfa04342fd829b05d908f608a80f501663d444428bd50f4207962d3822d055a12b40f241bd9cf6049c6198205047901560e181bd00a90aee6fe8d5484870d041a182430309035606a825e856f056c0aa868d01950abe55c868d156909de13b8a5a82d3191410e8168850b16ac142400185f20002055c587015502f63a980bc801315e400442ad8aea0022155c58f00110a9e2cb800882a7054c004415982b20022151c59500110a7e2de8008853b1234004429b8b720022149c48f00110a462438008811b0bdc04642858dae11fa000c00109390a0e93984cc84d300ac134427f8e9a041a13bc7c9026d09ce1a3889c84cb09dc09b4079804e01e2020c113008106e61fe81b884c300ac25a425f8056124212bc5fb2801073e1ab8109039d064e9cc8193047909462b98008849f21f400441cf843a4f3419e875902261164a0081cf0ab109262bd8008848b1d7c22389591986461487886eb0dda0282121c64507c6) (q (ReplayFast.packedGroup 6 0x194c541412f87ee0a241f9401f83a60832007c76112b6313462281ef001e0c0c6a9801f25b504b672c80ac82530b9473e4125989a31145738ad514de1a642f381f701ae2104307825f01c209a2089c2af1575043e5ea86711132375c65d404380862aa2080cc4517ce2254ab08b9c81f311bc123872c81eb2c5c0c440eb87a23bea042c0850ddd02b666b96a68087010c55285e7068e1d846e0895b12c225640fc81f10ffe250c5ea806c811b2aac5738ad50bce1d7c4ac8bd512c2250c4ad87ff188a023481e80f91ba20c44091408d8c1a07e40f8808b00da2a5c68b8aa880db369495a86d11e72067c036408b85a62aaa037c2f9011500060168000808f0ba425b403183e2247a00fc3a7048d00760a983888003000400f8047016601bc26d8a8b15b60e4c00e895b12c6319462688ff013e272c288877901ea02340188a5d0b4e071406d80588107073c0814047803e0004288877901ea00c42d3808d008e040c0bf80cb03020d140e28393227a2224446886911fe34e458381f900b1011e000801f011a0d1c3b189650fca011c27f8a76808f0d1c000801f0ec625943f2896311fe25645ea80f50062011c2d3829f011a3e3c0418a46811b03d44cd82ed201d020e89880f5038a1e1c542861d0d6a0b3c3ca8113021e0e445a883f304760efc11f8082808f0d1c12785a701ea0b1c2a6854b0ec625645ea962f0f421e741df86cd0b6500ce6f585fd1bd604142fd83d107a6043c9f58558803f0d8400085110ef203d401885a7053e093c15480ad003e2bb405989cb00de011c56d8a9f1a2607144ad896312ca311461f88ff0fca27ec2ef805909de355c09984e8803f000407a8031053e093c05685a70ef2007c0bf8135019600340ad820b011a25fc4c18e27103e23fc01981030a220d140e285df01ce04840688fd50a6a016420d81f90c21039e2348f62811b1e743d0808d046d02b607a835504e2057417586b505224ed202cc5db22460b8200fc00101ea00c414d801f133614c429a854d20360e1401c815d18864ec402c401f800203d400f855d201e03ac11693b30866039c11e81bc803f03d401885a7068e1d8c4ac8bd50f420efc127829b208a0bc4004852d0a9a0c046f582bd2842007c20b8206811b0efc0868dea80630c3c15682510aba0c32000c00101ea02b401880b3139601bc26d8a8b15da2b6c5608ce50726179c928895b12c6472481e8c65188a313443984c311fe106c80d850d1a66182c12881f10d2e169c7ea808c815b03d40008101268a1ad43ca83911dc205ec1db8eaf052e0a8418b85350a5a03441648129052604b409780e70c022d0c39b8253000a472c0c083471b5500c607a800102020b1c0948031026a049c0658181045e0e4c1e28f8f007625f40568873188607b4075813d061500c600080f5058e04a408083470ec6256c4ac8c4517aa00c429a841b20360bc412881ad0b4e084c27e962f0f42138c1f195ab000a1b048e5860e80630d1c07a82c70a5203ac62181252c5e0b0467b8030824b03d4b0982f70061000607a810100021ad43ca93b301db0a44004802185a2056430e40018002032c080818318860792000c02115da0d1c3b1895b188a2b6c54f89fb0bce2b044e5896311fe25646618961123231340808511030608b41c893b3092a03b406885310a6a04a480d811504a200042d390b91faa43ac0cb40ed95b6008c18d8dfd0eaa29d40f48ae51a1a111c5d885ad01b900860808183188608b49d980ed0a6214d4094901b05e24ec4259825106ee0dec0ac802122ca167427e8dbb024a3f240418748824b0d5c69540ed830608b49d9849507220404981877901a209e408a80ed0836406c178825102b2169c2ce801509820da4a4483470ec625943f2896311fe25646618bd512c224644ad8c4d188a52cc307856f0c160a3c173831b1e1a1d5417d8ab70b6a0a92076c279022a0d1c3b18961123225642968125025e0da461483bf067a081418f876312c623fc4ac8cc317aa258448c895b189a311465794b30e32312c2b780ed1bae457c122820923922b7417d8148863f525ca4a879b18650a960ce854484f304a482282f10a59060e0a982f10a6a14b40758128820303d40c1815d04f204043c7817b162d060e0ae801b06aa0c7c07a83470ec625645ea815d070a14d40c1852d025e049400d82a5077e30920c1c0f503050c7e09a81550196056c1178e82830704a40ae85310a5a406c1c282c882f7060c0bd85352036002218bd01b222a1a1a187d0c704a10c3682295c286170bc429a406d80da2e3a184caf3078a2a12183d6ab15e50b1e163853085e3002482382ac845b08b46218794858f0b24163852c85db406c16442eb8c3a4e7a0dfc395037d0b9e54b879913760574390803685c3163409c88ec854b03d43cc815d054a169c3d042a58f1e1e4c1528251055a2ddcb8842dd853a094216bc6690cc61b9c23d42d182a60b3c7bf8020859f0a4c2ff8680858b35845828d82816b1b7c05a42b79e66161c5d242338bf21c24119418983121a0214ac681129a0626148807481cb054c337818901ca0a4c00442638ebe2f3c6c5425982a60ab212ac29104a108ce14e8680845b05743c9422b868a040a067c2fd019d081e08982332cb906f66139629203105d609b8581040d051e093822f2d3101b615a806c8237) (ReplayFast.packedGroup 6 0x22e074815506860d1409a80ef030a06bc08184f9216e073c21e8127045e427c8ae404b8036057401a80250002041c0148035004a055400d86d701d217e4366804b003b0efc1e281810602135c07a83b50039012e3d0801a807f0004012810702aa05fc01a815d0086060416a886904ce04d2014c1550dbe1b740bf85b10f36010c05a81ef03021fa41c990691e3e019c02583f107e613a401f87270e4a174c215813503b2302a012c029003600041a3876112b63114657808b01d600940508ad118961d842d885af12b62f9c626811312ca1f944ac8bd512c2250c3cf918d021e0322089d35b2aad043e2bf84f725250326653846f05160e940a740a18002006c0148347011603ac012876112b63114657895917aa0322012c3470ec2256c6228caf12ca1f944b18c3f12b22f544b08919128631345528aa7014241641398c7f087a312c2d385af0b6215640798109149607146ab811f08de00941e383f681d71d844ad8c45195e25943f2895917aa258448c8aab15aa2b7c62580938bca39d46268be7188a035c3cf918d06ba0ccc0bb95571f360d32045c001003600a41a3876112b63114657895917aa058c04586d701922b42045c01b005200040b18035068e1d844ad8c45195e25943f2895917aa057456a8adf00563e3c542804383560a9c15193b31e7900ae37686eb0b621e6c06b84e901ee0b2a014ccd7006a006c0008093005200ac02183470ec6258c61f8e7d14fe17e41808013049e09c438580ea802703140098a508087024c045801b0ebe256c6228c4d068e009c3af83470192256a015c01b0052024c04588a100360d1c08940298126022c01a85f90cae057400d80010d9a1d7c4ad896312ca31344398c3f11fe1f941a38125005226cc0158f8f14fe0c04087804305be0e941f883f9077e395477d80c504e2093a087c6dd019900ae36f85a70b621e6c05a80b710aa29440bd80c514fd00a63af896311fe256c6268c450dbe1b7408786a30d421c8c47280b5020a009e015802700524c92087c75f12b6311408741258bf21b3408994971f1e29fc26b830101ea0a9c1da8153007219dc3cb41138ebe256c5f380e50191041602a83270bc1039661189aa8127022c01a801b0002024cb5380a1068e09fc34580690466093c00a80c505b102866c68aa081270004552808b006a006c049875f0dbe1b744d3877912c2258c4b2894311fe1f94546826d0142239435186a10e4a136402a854f0bc21e6c0b983f48143258c47f8961115e1b3427c812b11ca298c05a821d039e232485b8a4b087a071474d93530f0e16343cd81731945024e2fc8aa10ebe16ac4b18f8f11fe29e454686cd09ae16ac70b87870afa06dc0e280f514960ed4072408b99ae00d42fc801b011639f46f58a848117000455580350d9a1d7c4ad8a9901161a2c046c2cf0fd5022e5f38c4515aa10a468b906725aa07642f585e90afe07e403c40439f6e01fc2bf9144806b00d40aa8001020e056c00d80930196422409a40358ebe006c01a959912b63114657808b011a14e44ac8bd51cfa010c0508ad3068e0322050c95917aa258448c894312b61e7c6d282cd023222649488209037622dc19388a7252613e40508ad11c5e5ad413d8bea81431ffc62280a11ab5010e00d80010085023600d80350116256c6228caf12c623fc4ac8bd512c2250c61d9599032e04143cf8d9b011a044c1f2872c820b2ae45698add0b563edc142408dab3225645ea8e7d12c224644a1895b0ffe3114a448c4b059a366ca4b94950226186c6a9806c811756644ac8bd51cfa256c6228caf12ca1f944b089190ffe3134a448ae715aa0c1c56f8f0d0f3e0ae41b38119041205f442a81d102ee480a01accd70002023401a8cdb00364a4408c88990412215462688730ffe022cad1817b1505022e9488347020900d600d812d137e2b9c56a8309150a022c34b86990ebe256c4ac8be710e62f5473e81fd0286196403f8035064e0dac1b7816525b9041608c8899041222dc36892b51cfa56ac0f180a183420e8a045cae70ebe2b542f3895b188a022a046c08d06c2006c0008347008602843b1895918762f54082857d0fce04944d98ad515a61a4c348889902324a440b38055194e20b41d380e1027d04963b18963187e25645ea895b024a1a344dd80c8824b31345f389bf024a08a40e78a5720fe013a082c1b1011a000434580a186c2006c021834700361d8c4ac8bd501422b545698da5256a169c1df810481430d1c00d895917aa256c62280a1021f49cc064cc45189a09cc5f3889902324a4406b820905960cccaab40a192b6311457385e705a5010e0218aaa811b057405082a705464ecc3c880752766065c00d80010d160a641a38763060225641c3808d17aa0efc83a94970f4502860cb815d003600040d68797068e0e449d98763092a25645ea80c9068e1d8c4ac801b12b631340e08be7188a02340898505227202845738273021d02862d58699014201fa0d6c1970036000434583470ec625645ea808d01932b545698d9b1569023600d83470ec6258c47f895917aa2584457894312b62f9c6228361019249cc2829483011a3e6c89c8c490b5610da0cbc01b00022aa45558a2f154106260fc8482830731145f388952ac218420bdc2f70726471c69940038212000a0a4c9fb00fd02b66bd80ac8267)))) (q (q (ReplayFast.packedGroup 6 0x8041088817084603fc0c19520805315f415382a30a36147403a827d01a900960bf8127045e051c84b8843198e02ec4bf897d1d5a33143ff8f9b22ba447c330844b03aa0262009c0030002041c0098505024e00940c08033053607ec15e402581660f1400290690105004e00980030416056c000800d01660094014897d1f1e1e8412d81808053032c08380450305009630a80b301960004083801d024e00a446f897d0b6a2f8c8ae879d1f1e1e842b7843d0d9a1b9c0c083bf02ce090c1f18301004a20640c2811501f6087c05889ac8053049c6558c45112a060c17d836d0c19004e001822f0b4e032c1058001020e02cc0198181078a143c43282d48017112409a40038ebe000c56d895b189a2f9c622800115622bb42f389cb068e035c08989fb00960cac44a82fb04be147c188947880071d7c005800312b22f540098ad31e1a2b42009c0350a7225645ea800300160004a44802900562b746b689bb12c623fc7db8f8f12c224644b2895b02320d9c0b3820104120d1c41688190026035c0a280fd059603040fc82350846247a01ac95917aa000c0058001003a1c84a44802900562b746b6896311fe330c4ad8be715720fbc28282ff245a3e6c08c8895031e02ec2ef81c5033900ae4b188ff1f6e25645ea895b188a3c343ce8119136e00aa014caa92d6e2a9a005c75f0006002c01a8ad3003a00044ac8bd51f1e1e843ce856f023229fc1df86cd0dce0af41a38167103208244ac8bd51f1e29fc180896311fe3edc661895b189a26cc55a802923be2f8c08a843d033a0f8c003884114d207cc16540358ebe000c005895912c62f5461f8f8f006a000c00087a10f3a0efc366808b049e08940868257110614fa01ac00312b2185400e8721006a2ae45ea879d0ade04643388084806b256c5f380e512c623fc7db895917aa31143ce811900570f34025402992b62f9c0728959198600940098a4c804b2f8c8ae80f3087a0ce41f180528027258c47f8c3f12b631340858d268017000c0008aa90016004c4bf8c3b1a263f0452581cf14c5004e0008f8f0f42096c53c400b8ebe00045508aa5003a1de44ad895912c625946228c4d17aa330c47f87e50f3a15bc6eb86e702ce20641a383cd10ba1b9c36685e7134e185439089fb0016004c878843d07c6298cb2d827528f2017423281b8802707146ff805902e605c415d40038026522401a85b10b5e169c1a3876312b625844ac87ff12322f540128ad32e7a2b443cf918d077e56ac04381bb0602211445e8e75298a10f40b080030ab10096000801d0e42004c1a385af0b62010c3b189650fca25645ea89611232256ca448029004a26ec0498adc804b1d8c4ac8bd51cfa258448c895b0ffe31143cf83c7010e06ec422885b117a00ac012944c80570f1c10083bf0ec6256c3ff8c4d17ce26dcb0d83010226046c01f8e7880530d1c3b189650fca256ca4485b10b5e05343cd802b0ec625645ea86e9079a00a40a1402b80562b72021c34715522a945538d7b015a51341b0876112b625845ec8c450ffe24641e389fb010e01440be402582c205f44af9202802700d40008025068e2a943b18963187e169c05b8a510026073cb644025806a169c0008025068e010c3b1895912c62f5461f8e7d011700cc04581cf0265022e11180f32e51012e6b4814880870d1c000876112b22f5401996a6804b185401a85b10b5e169c00e872100021e6c1a380430ec6258c4b28c3f0fca009404282b1016e228c52a80c5150500963b189650fca258c47f8c3f12b22f544ad8be7188a1e6c2d885af0b4e1ba41e68143006600940e78005026500962f3872104620092021c3470ec2259401987e514f23a140e78218806b16ac55c90810b5626ac0008aa1156a16c42d7801d068e1d8c4ad895917ce31343ff8bd5022600d473e879f2c260efc1e3820103de0c0408d807f007f027c34c875500de108c0c14035868e1d8c4b287e512c623fc4ad8be7188a16ac4d585b10b5e1c84374879b079a009410440298ec6256c4b18965188a2f9c47f87e5004b23046b48025064e01fc082805509f60fcc2148866804b1a64143860c803b00fc01280cb003a03a40148001020e055400d803503020f1473e937712fe26044c18e271046250c47f8949026900d601a815d008500fe00e8025019603a40148001020e055401a801b0b4e16bc2d8803f0302012c04582a704b1022e9d9803502ba3cf2025c2a304a900fe2f283c51cfa0bdc1c9897f12fa260444b8e2710d2384c43989430a0e142423e8c7506d641641598194803b03244bf8869004a032c0008107006a057400e8043003606041e282d4803b00fc064898311fe25fc662897d004a032c0008107006a006c0938fb70a0a2f8c8f9801d01160f14025818081171414439817f009606048588fad219602e42f4824a809718bc384815903f60c04075401d806a17e4012801b003a00d40128001020e185404580c912fe032c0aa80a1003500fe012822f00960004083803502ba010c01f40eb87120e3c9d9867d05460022064c02900361e7c025c025003600d40ae83c50086060201fc18120d2040c0e781d6805300940658001020e055401a815d00361b3436b86dd01d217e40458029009625fc00e801b006a00940748001020e055401f80a1909603a409383b9087a42dc102820f035d) (ReplayFast.packedGroup 6 0x2a24ad382f70726335c73e8f8f186a019c45181e707e60ac4229885d05c6016c02f92d121c20252002c001000a2b6456a92e500022b640a58026800b00040028af1137e5d04537876103ee0ea4697895b12c2256468f868b00d61aac3548c11189a307c5ea8cc30afa004c03491f906325b5c0528025123e01bc228916715750016000814b000a4b94013c68b00d617e437a86830d024c5c15f80c2800b0004002800b14e659fc544876112b63114626802f004e0994827875302be106c18e803f006d009e000876112ca1f944b08c1f000a2a24005868b004e00dc5758301005100de2fc86f500d20a540248024805300043b0895917aa04644ad8c452cfe29cc4e3804303d600a2017c0010ec225645ea81190c2a2afca4d879d0ade00dc13287510bce00ba01bc001000a2a243b0895912c623fca4d8a9d17aa15bc3ce811912ca1f944b08c1f2cfe29cc4e38615004e00a40428037094e421a014c76112b22f542b7879d0232258c47f895b189a311401482750026103a021c001153a59fc53989c700a6296c13b811d01b608141798a2a808300040af8aeb0c1a182c4fd802903e21074213820910aa22dc12e82d6807b000456c876112b630443bf83af12b22f543ff8e4b0b0e16144d98029043600f40e68ca6807f034475180490a6900be61680848057256c60885f50055009e0008a730d1609f434c8cff05b6080c57583bf040a076c2fc86f5216e4c8c0ef401382e205cc190400b8026000401380cb026e002c0aa869f020e0ea4588804512e20e847138ead062a49543054013805a000401380b3019604dc00581550d3e041c0bf8013110e24fc4be83a9162210bc4b881f103f2389c756803f1132079c017403f866600fc2c580e10082148417d8423047100fe0a880a3050610ac06c852080730ebc0fc91fc805f082405a8c4f237d004e0008027019604dc0058155020e05fc608802f0d3e1df49978c450a2631345f3803f017a004a019d15702ad002e0008027026e041c2c08d0512e2389c03e815b001a002c0654027868e00040138aaf154a2a343af895b010229e46088f3323ce25645ea8c4d1876269c019802d1562358405181e1161e1dec08c801724c60f1c10480712d0e2a9a013c34700024ff401380010ec62584457895b189a2f9c62289c7153a0df408980d703ba048c7cd81010ea617a404f8078804f1d8c4ad8be7189a30448f38043188a009c01c40438ea61d442f585e900ae01e403d831c80830ec42c580e1255d00fe6228be71822035c44a91e7265e0bec12f90e90a3d00c6285850d00c201fc44f8215085a00c2010c1531d46008201cc76512b6035c3af895b1822479c62281792d7a01fc195903d05f6097c954891e806b01ac972403380022abc1d481fe8057000456c806b161d00a62d786e718950096127801d85ba0ab40ac80148027147c1dd80d907fd000601680008007010410940018006195c00e872100021de4009817f0166041c065802503020f140158029068606142fa80e90f4217944bf89831c4e23fc09a80ef20623edc30781890c1500a6012818107260bdc05983c50cae00a407487a10bca25fc4be89851d5a21a444b88730fca044c96883190a123202015c01301660074001802503020f14000810720d2040c17b80cb0b4e08bc2d785b10212156409a80ef00560d0c0c285f501d22cbc2f28251049215f409e93d11f6242c428385090dda21d41088e27027500ae09a802503020e4c17b80b3078a00a40748b2f04a209242be813d27a23ec485885070a121bb443a821103e24bfa014c02500520602009c01d0006009432b872100021de400989cb15622b6c54580290ebe2b944ad8961188a2f9c62688af068e136c04f906307260c6c06c846709063e6c0ee8a9e802700740018025000200ac1e295ab078e0f244cf8a79068e1d8c019895b15022f9c62681130bca1d8c4ac8bd512c224644ad8c4506ce035c0098201059601bc0fc840a8057007400180250cae00ac01a83470ebe256c4ac8c4d10e62f5401c83cb028221540bd40398ebe25943f2895917aa256c53f899f01ee13a406b8c35023246341654035805600740018025068e1d8c4ad8959189a21cc5ea803315020e4c0948f8e80671ad437a808c805700740018025000229e40148aa70cae1d7c4ad895919b231344398bd50b5e16c48c6808710b605ea014c5f50009009635a8021004a0a8c0764025860a0c049d98389071a0f4c135801500ea0a741538038802717943b1895917aa256c05380d7207a0ccc1044003800602cc009823701d2032c0ad8001001a041c01287550a0e141428481470052040c01585a71e1a25fc4c18e2711fe045a014c17f038a0d1406f803300523c34633897f12fa389c756881f10d2069409080e7009d00a62d785b1005100ce1a281c5078e3914447897f074e389c233402981be0d140b382111032008c07f8b28804b000c0598013046e03a4065820b02b600040068107004a14e401481030056169c14d8f0d1fa225fc17a8e2703261c7c0c2402b8212156421e9285026900a60bf80df006600a4786897f12fa3ab440f886903060694015403381be2254448881d120e2344432871f0a3e00ae214804e805316c42d785a7068a071417c802b078e3914934888f12fe11d41d38ead00520942015c2f905f6)) (q (ReplayFast.packedGroup 6 0xa60028013000e02cc06580110016006c0c0802f001a34bc0148184805f0044013868b1a5e17d40c240278dea05b200dc01101020f147c788872276069a003c00500220ea405980cb00161444074800706c2009c006815b046e006c587842f04de2e243ee897112d607c47098bd51a161ea4786402780220ea4013897d182200dc68240278e4202cc00880a70232009c6978b0f085e06144b8897703f2384c3f28d0b03de21741718d55257a07141df810306024e62013c0b3002205fc01285a7007e0084156824900920a4c14e8075062607ec90440258d521aac3458119014e35b43ce80cd00aa0824366807f001e0adc4bb84eb0fca04c2007d1e71ac23ccc0514007802206040038695001d0006000817480470004120401f800201f200dc001013900660008226802f000417e4015800207d2009c001029500460008136801f179417b8081073e3b4448a897d085e0d9c6c28d0b253a07c418140078002179409b817f03020bdc040839f122a25f41b38d0b253a08040438209101e216c003800f0efe02a4217897112d60a0444b8871291e05947c5400f873e0bdc355800f1e66161c4b592af0e1a21c40b29586800f000409b8181073e05fc003800f0efe02a4217897101a607e47138282801f1aac0cc4007873e0bdc2c380db255d00160168007000a2b440078ad515b65d6c0008bdd15b21d844ac8bd50f3a067c4ad8c1122f6258448c89431366029c7988f330352329c052919705722294019400f805a00040038ad907522b6c39080051366003ca4b8ab50ebe0044690896d01563cc44ad896500261614048868b09ba0a3c3668c4d0fca29fc68a8321015e0b3c01083131caa0344026400f80022b6456d8d1f001e15f4048802514fd004e0008adb15b22b444ac8bd5014e256c6088f330ffe26ccb9e8ad3012e01ac3ce879f003245d42d8808f194d003e0008ad915b65cf4569806b189616c401e4007805a00040028007001e2b8c6838ade801f000400280070ec2256c6228caf12ca1f944ac8bd512c224644a1801b001617941b38d0b023207bc1008bc500265d745788c4b20b2186c07c85a72936003c1d39019003e3fec36340139822479c79984ba800f0004002800b0a221c840038ae315ca00c40008ae3075226dc3b080411a3e256c4ac8963187601dc2c3809118222f5447f801714d62a048f38119077e0f1c18093991cf2224c529400780020014005876112b631146088caf000e2be40408d05037e2a2c2be802100120ab4149829d0626004c1278015044206cca9a80ce802700044ad8af901020c14545400780021d844ac8bd512c2246468585e506ce330c4ad8c4d188a1c8400981190412008c0038abf006a210c285850d004e08e2011c76112b22f544b089191a1617941b3811903de217410488cb040225943f2895b189a311402d805d074e070c6aa81f70e3e2f2418c86b100de0ff46cf40078ec225645ea89611232342c2f283670232082440689650fca256c6268c450a22001c1d281f92746262c29e82fb22da3452003c76112b22f544b089191a1617941b38119041220344ad8c4d188a144405196cf2db200bc00380e3004500be0008a5b0ec225645ea89611232342c2f2836704122034100896312b6144401787551f1602248a080dc805f028c622889505f601bc1418261184e126c21e880880271c84021876112b631341d88d1f005e07dc00940438ec2256c60885e5188a00ac4ac8bd512c2246461d818d0792005a020c6a90b0a392a01fc2ab0d6e03b201bc57d004b00940108304806326dca4a8ab70ec6256c4ac8c3b18222f545e98d6123ce15bc01b87550ec6256c6268c3b17a630448f38d6100fe12240f883190ea202fc49c895917aa15bc4b188ff188a00c49728bf9038e1dec0b5403799862f542da8362806b179444a8f4705f6000457c89c7157e01942da8350805f1d844ac8bd512c22464685895b253e17946228c11005625943f2802f25ee0f2499e80c7025d00be2f283671a16063404383ad10c624b468f402b8d561dfc146860c804f00042f289c705f207c4011809f06322e6c307816f032100160168001000a009c57c944f15b5009e0028027006a00ac3b0895b12c22564608808112862f548bd8f3314fe4a4454984f9132200bc587403580021c84a70944f0e6a098c549402f8d161a94653818b005d00ae002944f004f00143b0895b12b2311462688730ffe2f5401586572522226408c808710b65a1c013402b80022b643908aeb29920bbc1d18da5256a0ad4265934b033e0f6a013c0011512569c0bd40058002001457c8af3153e1d7c4ad8c451822313479981e900022be456d91e7139629d40fb92a10136029403783a906310016002802715aa00ac6724027800200140138af1137e0ea43b08d1f187615f4048896d081a2a14345806b077e0874180823300d20cfc0128221003900be11982c2804f001401385f5006900a6322821d005e17240b480470029009e00080050452009c0a58a9d0ebe25645ea80290bea00043af895917aa04644ad87ff188a08a4013836115d600dc02083c7208100de3458645043a00bc2e481690e8e0ba400a402f86020564088829f07a6068c0da40298002191455f949b18e2312c1df821d0bea0c0436680f11dee0cfc10b83e306ae0932013c001138e) (q (ReplayFast.packedGroup 4 0x602000c02d000a001c11581150002001c117812701d202cc0bf8011000a002c06585110bca04d422382c5007619b436683430752061403980ab0302018c001897f12fa389c4348cc51c2630440158d0d18f204e403f87550a1a12240e588110335000e3d0906f077e000a000c007001e001c00280b300220d0400481070b02007c006823718b600041df83012005003e11580048013406461384e3016604540d3855d00220d041278343030a401464f852d24de0602003c347000b00b400280cb000e005400580110752055400880b30d3e10bc0f88b1112e200e44b58bd512e624944a1801b030201b4b43815a80070c0401f8021002e48241c48075030e00740048293053a000a003c013000a00441d480b3019605fc003822f024e003c074802512fa304404080190efe06040ad868b004d00960748127045e004c05980111b1a31c47c786cd077e060418080251a5e2c3c0c281af12e20f8c19f8cc51cc50096345816d0019003e2f2802512fe25f44c28e1318221f94b7e800f039208241e386ed25b24de2012c5e50e42029c08c856f004a03341008d2f161e10bc42e897112ee07e40f882e31c261f9406e83f908960d4402a806f0a1a16148ea40078026001400883a9000e00bc4be8028805f032c0088c11010200640c0802f02b5) (ReplayFast.packedGroup 2 0x4001800700220ea40aa800506820d0c1a281850206073c004802d1ea602cc1df80cb0d3e08bc8284009800e06040168007002200141a1818500060d1408181cf016608bc0394003805a000400380148003001400086150046001c1218343068a1b3437a86fd0b9206140d78103001a02cc37d83d32516))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h32 h44 h45 h48 h52 h58 h59 h61 h64 h90 h91 h100 h105 h114 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z896 u90 90) u114 114),Z3973,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R u1 Z1649 1),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z295 7),Z3611,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z4084,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1881,(R Z2747 u125 125)⟩,⟨⟨(R u91 Z503 91),Z3763,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1255 91) 121),(R (R Z2062 u100 100) u112 112),Z2839⟩,⟨⟨(R u70 Z674 70),Z3884,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1466,(R u48 Z2341 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3436,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,Z3995,Z937,Z937⟩,Z1699,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3642,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z4113,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1921 6),Z2765⟩,⟨⟨(R Z553 u44 44),Z3803,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u26 Z1295 26) u58 58),(R Z2142 u58 58),Z2859⟩,⟨⟨(R u71 Z714 71),Z3912,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,(R Z2378 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3500,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,Z4013,Z987,Z987⟩,Z1749,(R Z2646 u123 123)⟩,⟨⟨Z391,Z3689,Z391,Z391⟩,⟨(R u71 Z1142 71),Z4131,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1958,Z2794⟩,⟨⟨Z586,Z3828,Z586,Z586⟩,Z1375,(R (R Z2191 u44 44) u59 59),Z2902⟩,⟨⟨(R u48 Z752 48),Z3932,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1536 32),Z2424,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3548,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1028 u5 5),(R Z4036 u100 100),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1796 u100 100),(R Z2721 u61 61)⟩,⟨⟨(R u26 Z440 26),Z3719,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u32 Z1181 32),Z4155,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z2000 71),Z2817⟩,⟨⟨Z633,Z3862,Z633,Z633⟩,Z1428,Z2265,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z832 65),(R Z3955 u100 100),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1589 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3410,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z3977,Z905,Z905⟩,(R u1 Z1656 1),Z2560⟩,⟨⟨(R u71 Z301 71),Z3616,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1071 6),Z4088,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1889,(R Z2752 u125 125)⟩,⟨⟨(R u91 Z510 91),Z3776,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1261 121),(R u57 Z2074 57),Z2844⟩,⟨⟨Z682,Z3896,Z682,Z682⟩,(R Z1477 u125 125),Z2346,Z3198⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3443,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,(R Z4001 u114 114),Z951,Z951⟩,Z1707,Z2624⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3652,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z4118,Z1110,Z1110⟩,Z1926,Z2770⟩,⟨⟨Z562,Z3810,Z562,Z562⟩,(R u91 Z1353 91),Z2158,Z2875⟩,⟨⟨(R u71 Z723 71),Z3918,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 (R u26 Z1494 26) 32),(R u48 Z2387 48),Z3246⟩⟩,⟨⟨⟨Z161,Z3509,Z161,Z161⟩,⟨Z998,(R Z4020 u100 100),Z998,Z998⟩,Z1758,Z2691⟩,⟨⟨(R u65 Z405 65),Z3699,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),(R Z4136 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1971 7),(R Z2804 u114 114)⟩,⟨⟨Z607,Z3832,Z607,Z607⟩,(R u26 Z1389 26),(R (R Z2195 u44 44) u59 59),Z2908⟩,⟨⟨Z792,Z3936,Z792,Z792⟩,(R u32 Z1544 32),(R Z2430 u112 112),Z3317⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3566,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,(R Z4041 u114 114),Z1037,Z1037⟩,Z1812,(R Z2725 u61 61)⟩,⟨⟨Z454,Z3742,Z454,Z454⟩,⟨Z1196,Z4159,Z1196,Z1196⟩,Z2005,Z2821⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1449,(R (R Z2275 u100 100) u112 112),Z3095⟩,⟨⟨Z840,Z3959,Z840,Z840⟩,(R u32 Z1595 32),(R u57 Z2496 57),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z924 u27 27),Z3981,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u65 Z1676 65),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z309 71),Z3620,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),(R (R Z4104 u45 45) u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1900 u69 69),Z2756⟩,⟨⟨(R u91 Z519 91),Z3783,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u26 Z1277 26),Z2117,Z2849⟩,⟨⟨(R u7 Z694 7),Z3900,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,Z2361,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3454,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z4005,Z972,Z972⟩,Z1718,Z2632⟩,⟨⟨(R u1 Z370 1),Z3658,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1941 70),Z2777⟩,⟨⟨Z574,Z3817,Z574,Z574⟩,(R u91 Z1360 91),(R (R Z2166 u105 105) u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z730 71),(R Z3922 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u26 Z1500 26),(R u48 Z2392 48),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3515,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1002,(R Z4025 u114 114),Z1002,Z1002⟩,Z1769,(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z421,Z3707,Z421,Z421⟩,⟨(R u71 Z1156 71),(R Z4147 u114 114),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1977 7),Z2808⟩,⟨⟨Z613,Z3839,Z613,Z613⟩,(R u32 Z1393 32),Z2214,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z804 1),Z3941,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1571 91),(R u48 Z2437 48),Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3589,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4045,Z1045,Z1045⟩,(R (R Z1824 u44 44) u52 52),Z2730⟩,⟨⟨(R Z473 u90 90),Z3752,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R Z1214 u96 96),Z4163,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u48 Z2019 48),Z2830⟩,⟨⟨(R u6 Z651 6),Z3876,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u61 61),Z2317,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u26 Z854 26),(R Z3965 u114 114),(R u26 Z854 26),(R u26 Z854 26)⟩,(R (R u32 Z1609 32) u64 64),(R u57 Z2503 57),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z929 91),(R Z3991 u100 100),(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1687 u105 105),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),(R Z4109 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1914 6),Z2760⟩,⟨⟨Z532,Z3789,Z532,Z532⟩,(R (R u26 Z1291 26) u58 58),Z2135,Z2855⟩,⟨⟨(R u7 Z701 7),Z3904,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1485 32),Z2372,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3488,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u52 52),Z4009,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1744 u114 114),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3665,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4127,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1949 70),Z2783⟩,⟨⟨Z578,Z3824,Z578,Z578⟩,(R (R u91 Z1371 91) u123 123),Z2170,Z2891⟩,⟨⟨(R u32 Z745 32),Z3928,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1529 u90 90) u96 96),Z2419,Z3291⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3522,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z4029,Z1019,Z1019⟩,Z1786,Z2704⟩,⟨⟨(R u26 Z431 26),Z3713,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u32 Z1172 32),(R Z4151 u114 114),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z1993 71),Z2812⟩,⟨⟨Z622,Z3858,Z622,Z622⟩,(R u91 Z1410 91),(R (R Z2222 u105 105) u123 123),(R u121 Z2943 121)⟩,⟨⟨Z814,Z3945,Z814,Z814⟩,Z1576,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3327⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3596,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z4079,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1864,Z2738⟩,⟨⟨Z487,Z3759,Z487,Z487⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4167,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u48 Z2028 48),Z2835⟩,⟨⟨(R u70 Z664 70),Z3880,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1459,(R (R Z2327 u105 105) u125 125),Z3158⟩,⟨⟨(R u26 Z863 26),Z3969,(R u26 Z863 26),(R u26 Z863 26)⟩,(R (R u32 Z1613 32) u64 64),(R u121 Z2525 121),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z897 u90 90) u114 114),Z3974,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,(R u1 Z1650 1),(R Z2537 u114 114)⟩,⟨⟨(R u7 Z296 7),Z3613,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),Z4085,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1883,(R Z2748 u125 125)⟩,⟨⟨Z504,Z3764,Z504,Z504⟩,(R u121 (R u91 Z1257 91) 121),(R (R Z2063 u100 100) u112 112),Z2840⟩,⟨⟨(R u70 Z676 70),Z3885,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,(R u48 Z2342 48),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z35,Z3437,Z35,Z35⟩,⟨(R u91 Z939 91),Z3996,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1701,(R Z2620 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3644,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),(R Z4114 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1923 6),Z2766⟩,⟨⟨Z556,Z3805,Z556,Z556⟩,(R u91 Z1349 91),(R (R Z2143 u44 44) u58 58),Z2862⟩,⟨⟨(R u71 Z717 71),(R Z3915 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,(R Z2379 u112 112),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3501,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,Z4014,Z988,Z988⟩,Z1751,Z2678⟩,⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),(R (R Z4133 u45 45) u114 114),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1965 7),(R Z2800 u114 114)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3829,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u32 (R u26 Z1386 26) 32),(R Z2192 u44 44),Z2903⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3933,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1537 32),Z2425,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3550,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z4037,Z1032,Z1032⟩,(R Z1797 u100 100),(R Z2722 u61 61)⟩,⟨⟨Z443,Z3721,Z443,Z443⟩,⟨Z1186,Z4156,Z1186,Z1186⟩,(R u71 Z2002 71),Z2818⟩,⟨⟨(R u6 Z635 6),Z3863,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1429,(R (R Z2270 u100 100) u112 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z834 65),(R Z3956 u100 100),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1590 32),Z2488,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,Z3978,Z911,Z911⟩,Z1661,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z302 71),Z3617,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1890,Z2753⟩,⟨⟨(R u91 Z512 91),Z3778,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u26 Z1272 26),(R u57 Z2078 57),Z2845⟩,⟨⟨Z686,Z3897,Z686,Z686⟩,(R Z1478 u125 125),Z2348,Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3445,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,(R Z4002 u114 114),Z952,Z952⟩,Z1710,Z2626⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3653,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),Z4119,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1935 70),Z2771⟩,⟨⟨Z563,Z3811,Z563,Z563⟩,(R u91 Z1354 91),Z2161,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3919,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1496 32),(R u48 Z2388 48),Z3247⟩⟩,⟨⟨⟨Z162,Z3510,Z162,Z162⟩,⟨Z999,Z4021,Z999,Z999⟩,Z1760,(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R u65 Z408 65),Z3701,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1152 71),(R Z4137 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1973 7),(R Z2805 u114 114)⟩,⟨⟨Z609,Z3833,Z609,Z609⟩,(R u26 Z1390 26),Z2201,Z2909⟩,⟨⟨(R u1 Z795 1),Z3937,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,(R Z2431 u112 112),Z3318⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3568,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z4042,Z1039,Z1039⟩,(R (R Z1820 u44 44) u52 52),(R Z2726 u61 61)⟩,⟨⟨Z460,Z3743,Z460,Z460⟩,⟨Z1202,Z4160,Z1202,Z1202⟩,Z2011,Z2823⟩,⟨⟨(R u6 Z647 6),Z3873,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),Z2304,Z3096⟩,⟨⟨Z845,Z3960,Z845,Z845⟩,(R u32 Z1598 32),(R u57 Z2497 57),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z3982,Z925,Z925⟩,(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z310 71),Z3623,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),(R (R Z4106 u100 100) u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1901 u69 69),Z2757⟩,⟨⟨Z522,Z3784,Z522,Z522⟩,(R u26 Z1280 26),Z2122,Z2850⟩,⟨⟨(R u7 Z695 7),Z3901,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 (R u26 Z1482 26) 32),Z2362,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3456,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z973 u52 52),Z4006,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1724,Z2633⟩,⟨⟨(R u1 Z373 1),Z3660,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),(R Z4123 u45 45),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1944 70),Z2778⟩,⟨⟨Z575,Z3818,Z575,Z575⟩,(R u91 Z1362 91),(R (R Z2167 u105 105) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z732 71),(R Z3925 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2399,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3517,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1003,Z4026,Z1003,Z1003⟩,Z1772,(R Z2698 u100 100)⟩,⟨⟨(R u26 Z424 26),Z3708,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨Z1158,(R Z4148 u114 114),Z1158,Z1158⟩,(R u7 Z1978 7),Z2809⟩,⟨⟨Z616,Z3840,Z616,Z616⟩,(R u32 Z1394 32),(R (R Z2217 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z806 1),Z3942,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1572 91),(R u48 Z2439 48),Z3322⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3591,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4046,Z1048,Z1048⟩,(R (R Z1825 u44 44) u52 52),Z2732⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,⟨(R Z1215 u96 96),Z4164,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u48 Z2022 48),Z2832⟩,⟨⟨(R u6 Z653 6),Z3877,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),(R (R Z2323 u105 105) u125 125),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u26 Z856 26),(R Z3966 u114 114),(R u26 Z856 26),(R u26 Z856 26)⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2505 57),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3432,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R Z3992 u100 100),Z931,Z931⟩,Z1693,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3633,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),(R Z4110 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1915 6),Z2761⟩,⟨⟨(R Z550 u44 44),Z3791,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u26 Z1292 26) u58 58),(R (R Z2138 u44 44) u58 58),Z2856⟩,⟨⟨(R u7 Z703 7),Z3905,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1486 26),Z2374,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u52 52),Z4010,(R Z977 u52 52),(R Z977 u52 52)⟩,(R (R Z1745 u100 100) u114 114),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z382 1),Z3668,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1129 7),Z4128,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1950 70),Z2787⟩,⟨⟨Z579,Z3825,Z579,Z579⟩,(R (R u91 Z1372 91) u123 123),Z2181,Z2894⟩,⟨⟨(R u48 Z746 48),Z3929,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1530 u90 90) u96 96),Z2420,Z3292⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3524,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4030,Z1022,Z1022⟩,Z1789,Z2707⟩,⟨⟨(R u26 Z433 26),Z3715,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u32 Z1174 32),(R Z4152 u114 114),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1994 71),Z2813⟩,⟨⟨Z625,Z3859,Z625,Z625⟩,(R u91 Z1411 91),Z2252,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3946,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1578 91),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3328⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3606,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z4080,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1874 u5 5) u45 45),Z2739⟩,⟨⟨(R Z495 u27 27),Z3760,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u57 (R u26 Z1226 26) 57),Z2034,Z2836⟩,⟨⟨(R u70 Z667 70),Z3881,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1460,(R (R Z2328 u105 105) u125 125),Z3178⟩,⟨⟨Z868,Z3970,Z868,Z868⟩,Z1640,(R u121 Z2528 121),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z898,Z3975,Z898,Z898⟩,(R u1 Z1653 1),Z2548⟩,⟨⟨(R u7 Z297 7),Z3614,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),Z4086,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1884,(R Z2750 u125 125)⟩,⟨⟨(R u91 Z506 91),Z3773,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2067 57),Z2841⟩,⟨⟨(R u70 Z677 70),Z3886,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1471,(R u48 Z2343 48),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3439,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z942 91),(R Z3997 u45 45),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1704,Z2621⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3645,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),(R Z4116 u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1924 6),Z2767⟩,⟨⟨Z557,Z3806,Z557,Z557⟩,(R u91 Z1350 91),Z2154,Z2863⟩,⟨⟨(R u71 Z720 71),(R Z3916 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 (R u26 Z1492 26) 32),(R Z2381 u112 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3505,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,Z4015,Z992,Z992⟩,Z1752,Z2680⟩,⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),(R Z4134 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1967 7),(R Z2801 u114 114)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3830,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u32 (R u26 Z1387 26) 32),(R (R Z2193 u44 44) u59 59),Z2906⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3934,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1538 32),Z2427,(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3563,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z4038,Z1034,Z1034⟩,Z1800,Z2723⟩,⟨⟨Z448,Z3722,Z448,Z448⟩,⟨Z1190,Z4157,Z1190,Z1190⟩,(R u71 Z2003 71),Z2819⟩,⟨⟨(R u6 Z638 6),Z3864,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,(R (R Z2271 u100 100) u112 112),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z835 65),Z3957,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1592 32),(R u57 Z2490 57),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3413,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z919 u27 27),Z3979,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1670 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z303 71),Z3618,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),(R Z4102 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1892,Z2754⟩,⟨⟨Z513,Z3780,Z513,Z513⟩,(R u26 Z1274 26),(R u57 Z2080 57),Z2846⟩,⟨⟨(R u7 Z688 7),Z3898,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1479 u125 125),(R Z2354 u45 45),Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z954,Z4003,Z954,Z954⟩,Z1715,Z2627⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3654,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4120,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1938 70),Z2775⟩,⟨⟨Z568,Z3813,Z568,Z568⟩,(R u91 Z1356 91),(R (R Z2164 u105 105) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3920,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1497 32),(R u48 Z2389 48),Z3257⟩⟩,⟨⟨⟨Z163,Z3512,Z163,Z163⟩,⟨Z1000,Z4022,Z1000,Z1000⟩,Z1763,(R Z2695 u114 114)⟩,⟨⟨(R u65 Z411 65),Z3703,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1153 71),(R Z4138 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1974 7),Z2806⟩,⟨⟨Z610,Z3835,Z610,Z610⟩,(R u26 Z1391 26),Z2203,Z2910⟩,⟨⟨(R u1 Z798 1),Z3938,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1550,(R Z2432 u112 112),Z3319⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3569,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z4043,Z1041,Z1041⟩,(R Z1821 u44 44),Z2727⟩,⟨⟨(R Z468 u90 90),Z3746,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R Z1210 u96 96),Z4161,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2014,Z2824⟩,⟨⟨(R u6 Z648 6),Z3874,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),Z2306,Z3097⟩,⟨⟨(R u26 Z847 26),(R Z3961 u45 45),(R u26 Z847 26),(R u26 Z847 26)⟩,(R u32 Z1601 32),(R u57 Z2499 57),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z926 91),Z3987,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1682 65),Z2594⟩,⟨⟨(R u71 Z311 71),Z3625,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),(R Z4107 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1905,Z2758⟩,⟨⟨Z527,Z3786,Z527,Z527⟩,(R u26 Z1283 26),Z2124,Z2853⟩,⟨⟨(R u7 Z697 7),Z3902,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1483 32),Z2363,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z88,Z3477,Z88,Z88⟩,⟨(R Z974 u52 52),Z4007,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R Z1742 u100 100) u114 114),Z2636⟩,⟨⟨(R u1 Z376 1),Z3661,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),(R Z4125 u114 114),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1946 70),Z2781⟩,⟨⟨Z576,Z3820,Z576,Z576⟩,(R u91 Z1365 91),(R (R Z2168 u105 105) u122 122),Z2886⟩,⟨⟨Z735,(R Z3926 u114 114),Z735,Z735⟩,Z1517,Z2401,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3519,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z4027,Z1004,Z1004⟩,Z1783,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z425,Z3710,Z425,Z425⟩,⟨Z1163,(R Z4149 u114 114),Z1163,Z1163⟩,(R u71 Z1988 71),Z2810⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,Z1395,(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z809 1),Z3943,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1573 91),(R u48 Z2444 48),Z3323⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3593,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4047,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1852,Z2733⟩,⟨⟨Z478,Z3757,Z478,Z478⟩,⟨Z1216,Z4165,Z1216,Z1216⟩,Z2023,Z2833⟩,⟨⟨Z656,Z3878,Z656,Z656⟩,Z1456,(R (R Z2325 u105 105) u125 125),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z858,Z3967,Z858,Z858⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2506 57),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3433,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z933 91),Z3993,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1696,(R Z2617 u52 52)⟩,⟨⟨Z315,Z3635,Z315,Z315⟩,⟨(R u70 Z1097 70),(R Z4111 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1918 6),Z2762⟩,⟨⟨(R Z551 u44 44),Z3792,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u26 Z1293 26) u58 58),(R (R Z2140 u44 44) u58 58),Z2857⟩,⟨⟨(R u7 Z704 7),Z3906,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1487 26),(R Z2376 u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3495,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,Z4011,Z981,Z981⟩,Z1746,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z383 1),Z3670,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1130 7),Z4129,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1951 70),Z2788⟩,⟨⟨Z580,Z3826,Z580,Z580⟩,(R (R u91 Z1373 91) u123 123),Z2185,Z2896⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3930,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R Z1533 u90 90) u96 96),Z2421,Z3295⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3545,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4031,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1794 u100 100),Z2710⟩,⟨⟨Z434,Z3716,Z434,Z434⟩,⟨Z1176,Z4153,Z1176,Z1176⟩,(R u71 Z1997 71),Z2814⟩,⟨⟨(R Z627 u69 69),Z3860,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,Z2253,Z3052⟩,⟨⟨(R u65 Z826 65),Z3951,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u91 Z1579 91),(R (R u48 Z2459 48) u64 64),Z3331⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3609,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1057,(R Z4081 u45 45),Z1057,Z1057⟩,(R (R Z1876 u5 5) u45 45),Z2742⟩,⟨⟨(R Z499 u27 27),Z3761,(R Z499 u27 27),(R Z499 u27 27)⟩,(R u57 Z1234 57),(R (R Z2059 u100 100) u112 112),Z2837⟩,⟨⟨(R u70 Z668 70),Z3882,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,Z2329,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z872,Z3971,Z872,Z872⟩,(R u1 Z1644 1),(R u121 Z2529 121),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z3976,Z902,Z902⟩,(R u1 Z1655 1),Z2551⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3615,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z4087,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1886,(R Z2751 u125 125)⟩,⟨⟨Z507,Z3775,Z507,Z507⟩,(R u121 Z1260 121),(R u57 Z2072 57),Z2843⟩,⟨⟨(R u70 Z679 70),Z3895,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1476 u125 125),(R u48 Z2345 48),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3441,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,(R Z3998 u45 45),Z947,Z947⟩,Z1705,Z2623⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3651,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z4117,Z1105,Z1105⟩,(R u6 Z1925 6),Z2768⟩,⟨⟨Z560,Z3809,Z560,Z560⟩,(R u91 Z1351 91),Z2156,Z2869⟩,⟨⟨(R u71 Z721 71),Z3917,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u26 Z1493 26) 32),Z2382,Z3245⟩⟩,⟨⟨⟨Z141,Z3508,Z141,Z141⟩,⟨Z995,Z4018,Z995,Z995⟩,Z1754,Z2682⟩,⟨⟨(R u65 Z402 65),Z3697,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1148 71),(R Z4135 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1968 7),(R Z2802 u114 114)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3831,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R u32 (R u26 Z1388 26) 32),(R (R Z2194 u44 44) u59 59),Z2907⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3935,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1543 32),(R Z2429 u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3564,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,(R Z4039 u45 45),Z1035,Z1035⟩,Z1803,(R Z2724 u61 61)⟩,⟨⟨Z451,Z3724,Z451,Z451⟩,⟨Z1193,Z4158,Z1193,Z1193⟩,(R u71 Z2004 71),Z2820⟩,⟨⟨(R u6 Z642 6),Z3866,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1439,(R (R Z2274 u100 100) u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z837 65),Z3958,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1593 32),(R u57 Z2493 57),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z923 u27 27),Z3980,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u65 Z1673 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z308 71),Z3619,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),(R Z4103 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1895,Z2755⟩,⟨⟨(R u91 Z516 91),Z3782,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u26 Z1275 26),(R Z2086 u45 45),Z2847⟩,⟨⟨(R u7 Z691 7),Z3899,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1480 u125 125),Z2360,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3452,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z963,Z4004,Z963,Z963⟩,Z1716,Z2630⟩,⟨⟨Z368,Z3656,Z368,Z368⟩,⟨(R u7 Z1118 7),Z4121,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1940 70),Z2776⟩,⟨⟨Z569,Z3816,Z569,Z569⟩,(R u91 Z1359 91),(R Z2165 u105 105),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z729 71),(R Z3921 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u26 Z1499 26),(R u48 Z2390 48),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z164,Z3514,Z164,Z164⟩,⟨Z1001,(R Z4023 u45 45),Z1001,Z1001⟩,Z1768,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R Z417 u105 105),Z3706,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1155 71),(R Z4139 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1976 7),Z2807⟩,⟨⟨Z612,Z3837,Z612,Z612⟩,(R u32 Z1392 32),Z2205,Z2911⟩,⟨⟨(R u1 Z802 1),Z3940,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1560 u27 27),(R Z2433 u112 112),Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3570,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4044,Z1043,Z1043⟩,(R (R Z1823 u44 44) u52 52),Z2729⟩,⟨⟨(R Z472 u90 90),Z3749,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R Z1213 u96 96),Z4162,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u48 Z2016 48),Z2829⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),Z2311,Z3098⟩,⟨⟨Z849,(R Z3962 u45 45),Z849,Z849⟩,(R u32 Z1604 32),(R u57 Z2502 57),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z3988,Z928,Z928⟩,(R u65 Z1685 65),Z2613⟩,⟨⟨(R u71 Z312 71),Z3629,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),(R Z4108 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1912 6),Z2759⟩,⟨⟨Z529,Z3787,Z529,Z529⟩,(R u26 Z1286 26),Z2126,Z2854⟩,⟨⟨(R u7 Z700 7),Z3903,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1484 32),Z2365,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3486,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u52 52),Z4008,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R Z1743 u100 100) u114 114),Z2639⟩,⟨⟨(R u1 Z377 1),Z3663,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4126,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1947 70),Z2782⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,(R (R u91 Z1370 91) u123 123),(R Z2169 u122 122),Z2890⟩,⟨⟨Z739,Z3927,Z739,Z739⟩,(R (R Z1528 u90 90) u96 96),(R Z2408 u45 45),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3521,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,Z4028,Z1013,Z1013⟩,Z1784,Z2700⟩,⟨⟨Z428,Z3712,Z428,Z428⟩,⟨(R u32 Z1168 32),(R Z4150 u114 114),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1991 71),Z2811⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,(R u91 Z1409 91),(R (R Z2220 u105 105) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z811 1),Z3944,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1575,(R u48 Z2450 48),Z3325⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3594,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),(R Z4078 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1853,Z2736⟩,⟨⟨Z481,Z3758,Z481,Z481⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4166,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u48 Z2025 48),Z2834⟩,⟨⟨(R u70 Z661 70),Z3879,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,(R Z2326 u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u26 Z860 26),Z3968,(R u26 Z860 26),(R u26 Z860 26)⟩,(R (R u32 Z1612 32) u64 64),Z2511,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3434,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z935 91),Z3994,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1698,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3641,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),(R Z4112 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1920 6),Z2764⟩,⟨⟨(R Z552 u44 44),Z3801,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u26 Z1294 26) u58 58),(R (R Z2141 u44 44) u58 58),Z2858⟩,⟨⟨(R u7 Z706 7),Z3911,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1488 26),(R Z2377 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3498,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4012,Z986,Z986⟩,Z1748,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z386 1),Z3672,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),Z4130,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1952,Z2793⟩,⟨⟨Z583,Z3827,Z583,Z583⟩,(R (R u91 Z1374 91) u123 123),Z2188,Z2900⟩,⟨⟨(R u32 Z751 32),Z3931,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1534,Z2422,Z3301⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3546,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z4034,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1795 u100 100),Z2713⟩,⟨⟨(R u26 Z437 26),Z3718,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u32 Z1178 32),Z4154,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z1999 71),Z2815⟩,⟨⟨(R Z628 u69 69),Z3861,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1427 u90 90) u96 96),Z2259,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3952,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1584 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3333⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3610,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1060 6),(R Z4083 u114 114),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1880,Z2745⟩,⟨⟨(R Z500 u27 27),Z3762,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u57 Z1235 57),(R Z2060 u100 100),Z2838⟩,⟨⟨(R u70 Z670 70),Z3883,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,(R u48 Z2340 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z895 u90 90) u114 114),Z3972,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R u1 Z1647 1),(R u121 Z2531 121),Z3384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
