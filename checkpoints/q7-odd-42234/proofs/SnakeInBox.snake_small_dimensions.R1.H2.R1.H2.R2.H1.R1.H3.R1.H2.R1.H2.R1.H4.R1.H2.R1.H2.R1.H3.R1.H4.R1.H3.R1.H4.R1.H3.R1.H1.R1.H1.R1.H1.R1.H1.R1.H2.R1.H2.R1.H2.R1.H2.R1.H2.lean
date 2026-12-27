import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2449821 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408169) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (lf 125907840311491) (lf 8265145767599913156766)) (node (node (lf 385055) (lf 3408215) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 120410416439491) (lf 128108474212521)) (node (node (lf 711652314142883974) (lf 3506557) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916265447589) (lf 1794263) (lf 16040943791)) (node (node (lf 2214846487) (lf 1835015) (lf 2214846487) (lf 2214846487)) (lf 851282596235411612) (lf 14832853147) (lf 140754603065534))) (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 92370185240710) (lf 15033909306) (lf 92370185240710) (lf 92370185240710)) (lf 5839069255) (lf 9445746397716005191888)) (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (lf 8707709976289488486564) (lf 14027432139) (lf 13355938164155175485482)) (node (node (lf 119309428007061) (lf 10200743941) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280873) (lf 14832803989) (lf 17248886961)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 12839492372788972978204) (lf 3187075))) (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (node (lf 128104447385737) (lf 119860995244116) (lf 128104447385737) (lf 128104447385737)) (lf 1477224663142154248) (lf 59930162520133)) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 6375989323) (lf 68726792429645)) (node (node (lf 102814874558611) (lf 1835013) (lf 102814874558611) (lf 102814874558611)) (lf 103916399583387) (lf 119311441764505) (lf 141303956185305)) (node (node (lf 1335331) (lf 15704342545) (lf 1335331) (lf 1335331)) (lf 175926021685296) (lf 139103053717709) (lf 3195149))) (node (node (node (lf 368669) (lf 3490121) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 128657491050586) (lf 102815948431523) (lf 102815948431523)) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 8781650092566125297862) (lf 16980484301)) (node (node (lf 4093878293) (lf 10200743943) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 136903761928345) (lf 139104127525053)) (node (node (lf 55528088969251) (lf 125354526933016) (lf 55528088969251) (lf 55528088969251)) (lf 13624729795) (lf 12913148743045081579550) (lf 3375385)))) (node (node (node (node (lf 548883) (lf 3162411) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377215173) (lf 141302345490653)) (node (node (lf 1433745) (lf 3539287) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 981897982156300482) (lf 136904835670185)) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (lf 101167217803412) (lf 1794195) (lf 140203773485231)) (node (node (lf 4228112411) (lf 15704342535) (lf 4228112411) (lf 4228112411)) (lf 1135011022027194524) (lf 122610245001371) (lf 141304359002361))) (node (node (node (lf 303109) (lf 3408183) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 138550948364346) (lf 26940786663461) (lf 26940786663461)) (lf 98530627489893313900199942) (lf 9445746397715736690848)) (node (node (lf 1450129) (lf 3457381) (lf 1450129) (lf 1450129)) (lf 4228259887) (lf 14027432133) (lf 131407411765419)) (node (node (lf 7969822186296669536392) (lf 12080021509) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136351858458792) (lf 990910679573102740) (lf 1071986469257216176)) (node (node (lf 8191210140627843104918) (lf 13422362641) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341855) (lf 139103322218715) (lf 3260675))) (node (node (node (lf 79790579942186610048679940) (lf 3359043) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 136353669906516) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107132035271) (lf 1603340847750594628)) (node (node (lf 46732801122323) (lf 3342701) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 7449862223) (lf 15906726117)) (node (node (lf 120409073901723) (lf 15704342533) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 136903762043081) (lf 140754200363192)) (node (node (lf 6644080675) (lf 16912449553) (lf 6644080675) (lf 6644080675)) (lf 175925887369248) (lf 9298167940976811344028) (lf 3326221))) (node (node (node (lf 1417361) (lf 3342667) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 15302656100) (lf 129204361715875) (lf 129204361715875)) (lf 58829979623499) (lf 7449665575)) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (lf 417811) (lf 123709085573321) (lf 9298226494919463764140)) (node (node (lf 10537361557) (lf 12080021511) (lf 10537361557) (lf 10537361557)) (lf 8389107757) (lf 9150562459341049888920) (lf 139104060407996)) (node (node (lf 55528357437477) (lf 139648178307096) (lf 55528357437477) (lf 55528357437477)) (lf 46734143692867) (lf 140202833862875) (lf 3162395)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 2751782947) (lf 128654940913716) (lf 2751782947) (lf 2751782947)) (lf 8412670170696942895236) (lf 123710025179297)) (node (node (lf 1695879) (lf 3490139) (lf 1695879) (lf 1695879)) (lf 12684992683) (lf 6241755211) (lf 61030211084363)) (node (node (lf 1261025489527685140) (lf 57349) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3422871575) (lf 186923151433796) (lf 16040960209)) (node (node (lf 6375858207) (lf 16912449543) (lf 6375858207) (lf 6375858207)) (lf 8523341883) (lf 51133398294605) (lf 141304358969569))) (node (node (node (lf 1351813) (lf 3522871) (lf 1351813) (lf 1351813)) (node (lf 1333088032240467976) (lf 119860189937736) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 927851487757353094) (lf 6778806339)) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 15906480325) (lf 129758144315562)) (node (node (lf 50031738724379) (lf 13422362629) (lf 50031738724379) (lf 50031738724379)) (lf 33539064422427) (lf 188022797295638) (lf 811059)) (node (node (lf 10625473221738958618640) (lf 14362001425) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139650796044462) (lf 121510733455517) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 3178821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 15034138710) (lf 1400875) (lf 1400875)) (lf 128107132035269) (lf 1603340847750348836)) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 14966989007) (lf 139104127639781)) (node (node (lf 1286173) (lf 16912449541) (lf 1286173) (lf 1286173)) (lf 4094124085) (lf 136904298930389) (lf 1153058409375531192)) (node (node (lf 3422904355) (lf 92369177608216) (lf 3422904355) (lf 3422904355)) (lf 6644342851) (lf 1826911) (lf 3260687))) (node (node (node (lf 1679493) (lf 3342673) (lf 1679493) (lf 1679493)) (node (lf 1053937981860438178) (lf 17047486590) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175256455500821782594) (lf 196819158614054)) (node (node (lf 47830836387863) (lf 3539321) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834789) (lf 14027432137) (lf 7449960495)) (node (node (lf 12684894365) (lf 13422362631) (lf 12684894365) (lf 12684894365)) (lf 95509714816837451367415836) (lf 51133398212635) (lf 210015244632158)) (node (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734412161093) (lf 123710025162911) (lf 3522847)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 3154436131) (lf 109963645616186) (lf 3154436131) (lf 3154436131)) (lf 47833655337027) (lf 141302345474265)) (node (node (lf 927837191354318982) (lf 3162463) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906250925) (lf 7315529805) (lf 61030076801067)) (node (node (lf 101715631349911) (lf 139269) (lf 101715631349911) (lf 101715631349911)) (lf 170427658059798) (lf 1531274456545656852) (lf 17248919785)) (node (node (lf 12819112095) (lf 10200743953) (lf 12819112095) (lf 12819112095)) (lf 8523341871) (lf 68725718605853) (lf 17249050849))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 136352864600136) (lf 101716705222821) (lf 101716705222821)) (lf 40136939708425) (lf 811043)) (node (node (lf 3422773267) (lf 3539303) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 5436465223) (lf 59930565189709)) (node (node (lf 10404368998033204142098) (lf 14362001413) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584825526706189451290) (lf 14967054551) (lf 3080313)) (node (node (lf 725166411895472272) (lf 1835025) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228358193) (lf 139103322218709) (lf 3178761))) (node (node (node (lf 368657) (lf 3342663) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 138552827412566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119311039013001) (lf 129757943210180)) (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (lf 11879686313) (lf 16040714443) (lf 139104127639725)) (node (node (lf 6241361947) (lf 139271) (lf 6241361947) (lf 6241361947)) (lf 33539064504365) (lf 136903762026649) (lf 208915598770236)) (node (node (lf 11476983971) (lf 116558433779736) (lf 11476983971) (lf 11476983971)) (lf 11880144576919061954627) (lf 69825364451407) (lf 3227925))) (node (node (node (lf 918828892453732484) (lf 3473749) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703019) (lf 139653278580836) (lf 3288703019) (lf 3288703019)) (lf 129206509478091) (lf 15638241481)) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (lf 1387141674136125460) (lf 1761493) (lf 8523735087)) (node (node (lf 14832607389) (lf 14362001415) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 1558297154224209946) (lf 1720444884026638398)) (node (node (lf 99517413499043) (lf 125355600674856) (lf 99517413499043) (lf 99517413499043)) (lf 97926090784102505085681668) (lf 140202699612367) (lf 3178789))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 102266661453876) (lf 125906229469349) (lf 125906229469349)) (lf 125908377182403) (lf 9371954918370892693662)) (node (node (lf 647199) (lf 3424599) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 139654620758136) (lf 4094042157) (lf 4094042157)) (lf 129206509461699) (lf 16712016073)) (node (node (lf 963853893275631750) (lf 3539325) (lf 963853893275631750) (lf 963853893275631750)) (lf 103915996881045) (lf 1761475) (lf 17114718415)) (node (node (lf 4228128799) (lf 1835143) (lf 4228128799) (lf 4228128799)) (lf 1135011022429913260) (lf 121510733373595) (lf 140754602934462))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 95668787273862) (lf 125356808634426) (lf 95668787273862) (lf 95668787273862)) (lf 5302181955) (lf 8302034753247350751392)) (node (node (lf 663569) (lf 3375461) (lf 663569) (lf 663569)) (lf 1433647) (lf 13758980293) (lf 131407546245323)) (node (node (lf 101715631349897) (lf 10201636888) (lf 101715631349897) (lf 101715631349897)) (lf 136901614280857) (lf 121510599237829) (lf 15638077617)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 12839492372788570325020) (lf 3195139))) (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (node (lf 101716705222793) (lf 15034122324) (lf 101716705222793) (lf 101716705222793)) (lf 1477224663142137864) (lf 59930162520101)) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 7449731147) (lf 68726792429613)) (node (node (lf 120409073885339) (lf 1835141) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 123709622509769) (lf 141303956054201)) (node (node (lf 2617548835) (lf 15704662122) (lf 2617548835) (lf 2617548835)) (lf 175926021685280) (lf 139103053717661) (lf 3244301))) (node (node (node (lf 630829) (lf 3162443) (lf 630829) (lf 630829)) (node (lf 129204227498147) (lf 136354072559706) (lf 129204227498147) (lf 129204227498147)) (lf 8560262142083443769480) (lf 7449894983)) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 1712209) (lf 16980484269)) (node (node (lf 6241361941) (lf 10201653272) (lf 6241361941) (lf 6241361941)) (lf 4094074925) (lf 9150593986187843240136) (lf 140754468831452)) (node (node (lf 29140078338083) (lf 128653061865496) (lf 29140078338083) (lf 29140078338083)) (lf 1630403) (lf 12913288357382577569822) (lf 3408153)))) (node (node (node (node (lf 548899) (lf 3195179) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 119858847760436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125908377247941) (lf 123710025212065)) (node (node (lf 1695889) (lf 3359067) (lf 1695889) (lf 1695889)) (lf 7315365933) (lf 1053955576194228418) (lf 1117020815994978472)) (node (node (lf 18143619768341) (lf 3441023) (lf 18143619768341) (lf 18143619768341)) (lf 103366241058964) (lf 981902380739608722) (lf 1144045712696787118)) (node (node (lf 6375596059) (lf 15704580202) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 14698504347) (lf 17249067261))) (node (node (node (lf 565253) (lf 3424567) (lf 565253) (lf 565253)) (node (lf 26940786663433) (lf 139650460008506) (lf 26940786663433) (lf 26940786663433)) (lf 118210990497987) (lf 9445746396616225063072)) (node (node (lf 1712273) (lf 3506533) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 14832771277) (lf 130857723322570)) (node (node (lf 7969822190145161576584) (lf 12080685108) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136351858458776) (lf 1761367) (lf 1153052362329948336)) (node (node (lf 1318945) (lf 13422960712) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 123709890977949) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 3391811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 138552693194836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128107668906183) (lf 1603340847750594596)) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 100949364644900102929465414) (lf 16980484331)) (node (node (lf 120409073868947) (lf 15704563818) (lf 120409073868947) (lf 120409073868947)) (lf 103366643761306) (lf 119311441666201) (lf 140754200232120)) (node (node (lf 2886000675) (lf 16912621692) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 9298167940976811278492) (lf 3162383))) (node (node (node (lf 1679505) (lf 3457359) (lf 1679505) (lf 1679505)) (node (lf 129205167055019) (lf 15705309290) (lf 129205167055019) (lf 129205167055019)) (lf 58829174300739) (lf 196819964149830)) (node (node (lf 1677910035) (lf 3449251) (lf 1677910035) (lf 1677910035)) (lf 3959840803) (lf 14027448521) (lf 1957999)) (node (node (lf 12684861595) (lf 12080701492) (lf 12684861595) (lf 12684861595)) (lf 8389107741) (lf 1794139) (lf 1153060608667254972)) (node (node (lf 55528894308389) (lf 98967321215016) (lf 55528894308389) (lf 55528894308389)) (lf 55530236715075) (lf 123710025195679) (lf 3195163)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 3154452519) (lf 136351522422836) (lf 3154452519) (lf 3154452519)) (lf 8412670172895966150788) (lf 141302345490641)) (node (node (lf 1433759) (lf 3195229) (lf 1433759) (lf 1433759)) (lf 15906218155) (lf 7315497035) (lf 61030211084331)) (node (node (lf 1261021641035644936) (lf 1105925) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228177943) (lf 186923151433748) (lf 16040960177)) (node (node (lf 86441664369572614550798358) (lf 16912539772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 516143) (lf 68725718605909) (lf 17249067233))) (node (node (node (lf 1613957) (lf 3359035) (lf 1613957) (lf 1613957)) (node (lf 1333091880732508168) (lf 15034024008) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 963880284776317062) (lf 6778806307)) (node (node (lf 3422724115) (lf 3424615) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 15906611405) (lf 130857655943338)) (node (node (lf 50031738740763) (lf 13422862408) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051498) (lf 188022327394326) (lf 24831082546)) (node (node (lf 123705863954589) (lf 14362484822) (lf 123705863954589) (lf 123705863954589)) (lf 139650796044446) (lf 139103053766861) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 3195205) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 125358687682646) (lf 58827831877675) (lf 58827831877675)) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 83418980732527781374738436) (lf 3309935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11215841098488869093392) (lf 16040730831) (lf 130307900350669)) (node (node (lf 2214830107) (lf 16912523388) (lf 2214830107) (lf 2214830107)) (lf 4094124077) (lf 123709622493337) (lf 2072701)) (node (node (lf 6644129827) (lf 98966247473176) (lf 6644129827) (lf 6644129827)) (lf 5033746499) (lf 52232909938767) (lf 3293455))) (node (node (node (lf 1417373) (lf 3375445) (lf 1417373) (lf 1417373)) (node (lf 1053944579064430763) (lf 128658162139236) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12175328513094859710530) (lf 196819963920422)) (node (node (lf 5838675991) (lf 3187075) (lf 5838675991) (lf 5838675991)) (lf 33538661834773) (lf 15101206733) (lf 69826438324303)) (node (node (lf 14832378013) (lf 13422878792) (lf 14832378013) (lf 14832378013)) (lf 103916399665325) (lf 1558297154291458122) (lf 210015244632126)) (node (node (lf 95119098552483) (lf 117659019165736) (lf 95119098552483) (lf 95119098552483)) (lf 55530505183301) (lf 140202833862863) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 116560715481146) (lf 319523) (lf 319523)) (lf 4899528771) (lf 123709890961569)) (node (node (lf 1187857) (lf 3277151) (lf 1187857) (lf 1187857)) (lf 12684992677) (lf 6241755205) (lf 13355938164705535475786)) (node (node (lf 101715631349909) (lf 1187845) (lf 101715631349909) (lf 101715631349909)) (lf 170428463366166) (lf 14564368581) (lf 15906709713)) (node (node (lf 14966595743) (lf 10201735192) (lf 14966595743) (lf 14966595743)) (lf 8523341855) (lf 68725718556749) (lf 17249018081))) (node (node (node (lf 319495) (lf 3277117) (lf 319495) (lf 319495)) (node (lf 97318121808009) (lf 138551887888456) (lf 97318121808009) (lf 97318121808009)) (lf 1477224663142154308) (lf 7181459523)) (node (node (lf 10134659219) (lf 3359083) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 6376005711) (lf 59930565189677)) (node (node (lf 10404369013426366930962) (lf 14362386518) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 3080313)) (node (node (lf 1008894837821505680) (lf 1835153) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228358177) (lf 123709890928797) (lf 3211529))) (node (node (node (lf 630801) (lf 3375433) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 139652339056726) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262142083443769540) (lf 129757943210148)) (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 14966972615) (lf 16980484325)) (node (node (lf 2214830101) (lf 1187847) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 136904298930377) (lf 208915598639164)) (node (node (lf 93469629776035) (lf 117657945423896) (lf 93469629776035) (lf 93469629776035)) (lf 13356277955) (lf 69825364451359) (lf 3277077))) (node (node (node (lf 253969) (lf 3490133) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 136355146301546) (lf 3020251173) (lf 3020251173)) (lf 120410282221763) (lf 15638241449)) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387137825643986964) (lf 1794261) (lf 13503584176538449985582)) (node (node (lf 8117414157133615939732) (lf 14362402902) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 122610379350219) (lf 141304358756543)) (node (node (lf 125905692565667) (lf 128654135607336) (lf 125905692565667) (lf 125905692565667)) (lf 97926681079912863791333380) (lf 140202699612319) (lf 3227941))))) (node (node (node (node (node (lf 548869) (lf 3457321) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (lf 117111747322053) (lf 9371950412022486253726)) (node (node (lf 9961593105864873607174) (lf 3473751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 139654889193596) (lf 7315267629) (lf 7315267629)) (lf 129207314800843) (lf 16712016041)) (node (node (lf 963857191877664902) (lf 3359103) (lf 963857191877664902) (lf 963857191877664902)) (lf 103366442524836) (lf 1761427) (lf 17114718383)) (node (node (lf 6375612447) (lf 15301640199) (lf 6375612447) (lf 6375612447)) (lf 1135011022429913244) (lf 14967070923) (lf 1153061708313116862))) (node (node (node (lf 73733) (lf 3522869) (lf 73733) (lf 73733)) (node (lf 95668720124038) (lf 128655343566906) (lf 95668720124038) (lf 95668720124038)) (lf 5839052867) (lf 9445746397716005191840)) (node (node (lf 1187977) (lf 3391845) (lf 1187977) (lf 1187977)) (lf 3288719403) (lf 14832738507) (lf 131407546245291)) (node (node (lf 6789122479188201341064) (lf 11274616837) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 121510599237781) (lf 1153052362330144976)) (node (node (lf 14966579351) (lf 12482723857) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 123709890978005) (lf 3219847))) (node (node (node (lf 1630343) (lf 3522881) (lf 1630343) (lf 1630343)) (node (lf 128105521225897) (lf 125358553464916) (lf 128105521225897) (lf 128105521225897)) (lf 128106595147973) (lf 55531981545509)) (node (node (lf 29138736029715) (lf 3195245) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 6375989319) (lf 13429720636300764741676)) (node (node (lf 102815008776339) (lf 15301640197) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637226) (lf 136904298930391) (lf 136904835801273)) (node (node (lf 2885984291) (lf 16643981329) (lf 2885984291) (lf 2885984291)) (lf 1441185969645944864) (lf 9298167940976811344076) (lf 3260685))) (node (node (node (lf 9887797121271134814212) (lf 3195211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 138553095848026) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443753096) (lf 7449894951)) (node (node (lf 7822230218758660702340) (lf 3375481) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 483379) (lf 1513254010252525584) (lf 139104127590605)) (node (node (lf 6241624093) (lf 11274616839) (lf 6241624093) (lf 6241624093)) (lf 4094074909) (lf 8265118743802991411352) (lf 140754468831420)) (node (node (lf 55528894275619) (lf 136349643374616) (lf 55528894275619) (lf 55528894275619)) (lf 1663171) (lf 123710025195735) (lf 3490073)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 15033860148) (lf 1368103) (lf 1368103)) (lf 7822338331541218279556) (lf 123710025179345)) (node (node (lf 1302663) (lf 3391835) (lf 1302663) (lf 1302663)) (lf 11879686315) (lf 1679437) (lf 1925227)) (node (node (lf 18143619768329) (lf 3473791) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163456660) (lf 1744981) (lf 16040960233)) (node (node (lf 4228112407) (lf 16643981319) (lf 4228112407) (lf 4228112407)) (lf 516155) (lf 999920078253801626) (lf 141304359002337))) (node (node (node (lf 1122437) (lf 3473719) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 116561655005256) (lf 26940786647049) (lf 26940786647049)) (lf 118211393167559) (lf 827491)) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 15906513101) (lf 130857723322538)) (node (node (lf 7969822190145161560200) (lf 12482723845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136351858360472) (lf 52232641372183) (lf 1153052362061512880)) (node (node (lf 2214846489) (lf 14227767313) (lf 2214846489) (lf 2214846489)) (lf 140200551866527) (lf 121510733455565) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 3457347) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123400) (lf 139652204838996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128106595147913) (lf 1603336999258325028)) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 14027448523) (lf 15906726093)) (node (node (lf 837756402579759250) (lf 16643981317) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155389082) (lf 136903762043033) (lf 136904768684216)) (node (node (lf 3422871587) (lf 17046683665) (lf 3422871587) (lf 3422871587)) (lf 4765294659) (lf 9298154428528259072156) (lf 3211535))) (node (node (node (lf 1286277) (lf 3178833) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 16644833400) (lf 129205167022243) (lf 129205167022243)) (lf 58829979639883) (lf 196819964149798)) (node (node (lf 47830433718291) (lf 3473785) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 15101206735) (lf 8523735147)) (node (node (lf 14832345243) (lf 12482723847) (lf 14832345243) (lf 14832345243)) (lf 68723570810925) (lf 52233044189259) (lf 2089087)) (node (node (lf 55528894341157) (lf 102265856147496) (lf 55528894341157) (lf 55528894341157)) (lf 46734412128323) (lf 123710025162959) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 138550545711156) (lf 3154452519) (lf 3154452519)) (lf 8412670172896167501956) (lf 141302345490593)) (node (node (lf 1695903) (lf 3277149) (lf 1695903) (lf 1695903)) (lf 11879686309) (lf 5436448837) (lf 59930565173323)) (node (node (lf 1261025489527685128) (lf 1089543) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 170428463464486) (lf 186922681532436) (lf 17248936169)) (node (node (lf 10805829787) (lf 17046683655) (lf 10805829787) (lf 10805829787)) (lf 516127) (lf 51133398294557) (lf 17249050873))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (node (lf 1333091880732491784) (lf 125357748158536) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 963883583311200390) (lf 876643)) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 50031738707987) (lf 14227767301) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051482) (lf 1540282755446259734) (lf 2039929)) (node (node (lf 123705863954585) (lf 14630469649) (lf 123705863954585) (lf 123705863954585)) (lf 1144019321196232862) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3227973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831894059) (lf 128657222615126) (lf 58827831894059) (lf 58827831894059)) (lf 128106595131529) (lf 130307766132901)) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (lf 11879702701) (lf 13893198023) (lf 130307900350637)) (node (node (lf 1946378261) (lf 17046683653) (lf 1946378261) (lf 1946378261)) (lf 4094124061) (lf 136903762026697) (lf 68726792364093)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 6644359235) (lf 69825364451415) (lf 3326223))) (node (node (node (lf 1679517) (lf 3391829) (lf 1679517) (lf 1679517)) (node (lf 1053944579064422562) (lf 136354743648356) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12175328519692063703115) (lf 1612349146315407398)) (node (node (lf 2080563219) (lf 3219847) (lf 2080563219) (lf 2080563219)) (lf 29140480991253) (lf 15101206729) (lf 69826438324271)) (node (node (lf 12684861589) (lf 14227767303) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 1558297154291458074) (lf 210015244501054)) (node (node (lf 99517145063587) (lf 119858042454056) (lf 99517145063587) (lf 99517145063587)) (lf 55531042054213) (lf 140202833862815) (lf 3211553)))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 385063) (lf 117660227125306) (lf 385063) (lf 385063)) (lf 47834058006599) (lf 123709622460577)) (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (lf 15906218149) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 119307817394325) (lf 1089553) (lf 119307817394325) (lf 119307817394325)) (lf 1396149972701069334) (lf 14564368533) (lf 17248919761)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 68725718556701) (lf 1157564759124410592))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 128104984289445) (lf 139651399532616) (lf 128104984289445) (lf 128104984289445)) (lf 12101424440460528091144) (lf 7181459491)) (node (node (lf 10403094675) (lf 3391851) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 7449747535) (lf 68726792478797)) (node (node (lf 102815008792731) (lf 14630469637) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559979) (lf 123709622509781) (lf 3080313)) (node (node (lf 1008894837821472912) (lf 15301640209) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228259873) (lf 139103322218701) (lf 3227913))) (node (node (node (lf 237573) (lf 3408201) (lf 237573) (lf 237573)) (node (lf 102816082665643) (lf 15034171482) (lf 102816082665643) (lf 102816082665643)) (lf 7969930299079227113608) (lf 127558718357668)) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 434227) (lf 16040714439) (lf 15906676941)) (node (node (lf 4093911069) (lf 1105937) (lf 4093911069) (lf 4093911069)) (lf 68723570860085) (lf 123709622395033) (lf 1711436585126035516)) (node (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 69825364418639) (lf 3227927))) (node (node (node (lf 385041) (lf 3539285) (lf 385041) (lf 385041)) (node (lf 4094009387) (lf 138554169589866) (lf 4094009387) (lf 4094009387)) (lf 129206375243971) (lf 136904835899593)) (node (node (lf 118207768879251) (lf 3441021) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 1745091) (lf 17114718443)) (node (node (lf 1302559) (lf 14630469639) (lf 1302559) (lf 1302559)) (lf 139100905971885) (lf 122610379350171) (lf 140203773386943)) (node (node (lf 125906229436579) (lf 136350717116456) (lf 125906229436579) (lf 125906229436579)) (lf 97926681115943859833552900) (lf 140202699579599) (lf 3309861))))) (node (node (node (node (node (lf 286739) (lf 3522857) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907840344261) (lf 123710025212121)) (node (node (lf 1302673) (lf 3490135) (lf 1302673) (lf 1302673)) (lf 4094009381) (lf 129207314768067) (lf 15638012073)) (node (node (lf 963857191810515078) (lf 3383707) (lf 963857191810515078) (lf 963857191810515078)) (lf 103366442524820) (lf 1794243) (lf 140203773485263)) (node (node (lf 2080595991) (lf 15301927012) (lf 2080595991) (lf 2080595991)) (lf 1135011022429847708) (lf 14967070875) (lf 140203706269886))) (node (node (node (lf 172037) (lf 3359031) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 136351925076026) (lf 1384489) (lf 1384489)) (lf 5839118407) (lf 9445746397716005126304)) (node (node (lf 1319057) (lf 3424613) (lf 1319057) (lf 1319057)) (lf 3288719399) (lf 15906480331) (lf 130307900137643)) (node (node (lf 7969714099905612644488) (lf 11275378728) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716906541208) (lf 121510330671253) (lf 1153052362330144944)) (node (node (lf 14966841503) (lf 12483436602) (lf 14966841503) (lf 14966841503)) (lf 8523341871) (lf 123709890977997) (lf 3227907))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 128657088397396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 46730922074131) (lf 3309933) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 7449731143) (lf 13429788191944845393964)) (node (node (lf 120407194820755) (lf 15301910628) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637210) (lf 123709622509721) (lf 140754200363224)) (node (node (lf 3422855203) (lf 16644186232) (lf 3422855203) (lf 3422855203)) (lf 175926021586976) (lf 8265136760400524181660) (lf 3293453))) (node (node (node (lf 1286289) (lf 3244363) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 139652607492186) (lf 102816082649251) (lf 102816082649251)) (lf 1663051) (lf 6644359207)) (node (node (lf 7822230220957683957892) (lf 3408249) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 417827) (lf 14027448525) (lf 139104127590573)) (node (node (lf 10805813403) (lf 11275395112) (lf 10805813403) (lf 10805813403)) (lf 8389107765) (lf 9150593986187843240088) (lf 140754468700348)) (node (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (lf 1613893) (lf 123710025195727) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 2751782947) (lf 125356405981236) (lf 2751782947) (lf 2751782947)) (lf 8412634141899923931268) (lf 141302345490649)) (node (node (lf 1433735) (lf 3440987) (lf 1433735) (lf 1433735)) (lf 11611234469) (lf 5167996997) (lf 61030211084387)) (node (node (lf 18143619751945) (lf 3539327) (lf 18143619751945) (lf 18143619751945)) (lf 4228276263) (lf 51132995510293) (lf 17248936173)) (node (node (lf 6375596055) (lf 16644104312) (lf 6375596055) (lf 6375596055)) (lf 4228341791) (lf 1810525) (lf 17249067257))) (node (node (node (lf 1220741) (lf 3506487) (lf 1220741) (lf 1220741)) (node (lf 1333091880732508196) (lf 117661166649416) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 118211393151171) (lf 7181475939)) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 1269787) (lf 12483338298) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 188022797295686) (lf 1153051262549885104)) (node (node (lf 2214830105) (lf 14228267092) (lf 2214830105) (lf 2214830105)) (lf 105015844126878) (lf 139103053766869) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 3490115) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 119861129461846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119311039013061) (lf 13134568224772871192612)) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 14027448519) (lf 15906726061)) (node (node (lf 981871590655615122) (lf 16644087928) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 123709622493385) (lf 1153058409375531192)) (node (node (lf 6644097059) (lf 17046839422) (lf 6644097059) (lf 6644097059)) (lf 5033730115) (lf 9298167940976408625308) (lf 3244303))) (node (node (node (lf 1417349) (lf 3211601) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 16913268860) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829979607107) (lf 1612349146315407398)) (node (node (lf 2080579607) (lf 3506553) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 123709085556937) (lf 7449960527)) (node (node (lf 10805813397) (lf 12483354682) (lf 10805813397) (lf 10805813397)) (lf 68723570810909) (lf 52233044189211) (lf 69826438225983)) (node (node (lf 88253503491431971867082756) (lf 109962437656616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042021443) (lf 140202833862871) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3260721) (lf 1335431) (lf 1335431)) (node (lf 335911) (lf 139650057355316) (lf 335911) (lf 335911)) (lf 1630279) (lf 123709890961617)) (node (node (lf 1695919) (lf 3342685) (lf 1695919) (lf 1695919)) (lf 12685025453) (lf 6241787981) (lf 59930565173291)) (node (node (lf 1261025489527668744) (lf 1106053) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170428463464470) (lf 1531274456545656852) (lf 16040927441)) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (lf 1040447) (lf 68725718605901) (lf 141304224751841))) (node (node (node (lf 73735) (lf 3440955) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 128656283091016) (lf 101716705222823) (lf 101716705222823)) (lf 1646665) (lf 811075)) (node (node (lf 3422740499) (lf 3506535) (lf 3422740499) (lf 3422740499)) (lf 7449600047) (lf 1695823) (lf 68726792478821)) (node (node (lf 10404224882845128286226) (lf 14228168788) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455803985946) (lf 1540282755446259734) (lf 3080313)) (node (node (lf 123705863938201) (lf 14630920282) (lf 123705863938201) (lf 123705863938201)) (lf 139650795946142) (lf 123709890928845) (lf 3383707))) (node (node (node (lf 237585) (lf 3342661) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 136353804124246) (lf 58827831861283) (lf 58827831861283)) (lf 128107668971721) (lf 128108474179749)) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 14966972619) (lf 139104127639757)) (node (node (lf 4093878299) (lf 17046741118) (lf 4093878299) (lf 4093878299)) (lf 8389107771) (lf 119311307448473) (lf 208915598770268)) (node (node (lf 11476967587) (lf 109961363914776) (lf 11476967587) (lf 11476967587)) (lf 6644392003) (lf 52232909938719) (lf 3195157))) (node (node (node (lf 1679533) (lf 3424597) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 138553766936676) (lf 1417261) (lf 1417261)) (lf 120410416455883) (lf 16712016101)) (node (node (lf 5838659603) (lf 3375485) (lf 5838659603) (lf 5838659603)) (lf 1387141674136125476) (lf 8265082710607389065360) (lf 8523735119)) (node (node (lf 14832345237) (lf 14228185172) (lf 14832345237) (lf 14832345237)) (lf 139100906021045) (lf 1558296054712582170) (lf 1720444884026638398)) (node (node (lf 125905424130211) (lf 15033761832) (lf 125905424130211) (lf 125905424130211)) (lf 55531042086981) (lf 140202699612375) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 119859250413626) (lf 96218610196643) (lf 96218610196643)) (lf 5302198343) (lf 141302345441441)) (node (node (lf 270353) (lf 3342687) (lf 270353) (lf 270353)) (lf 15906349229) (lf 7315628109) (lf 13355929156955920744490)) (node (node (lf 101715094446217) (lf 1187973) (lf 101715094446217) (lf 101715094446217)) (lf 101716973658265) (lf 14832804037) (lf 17248886993)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 12839352759550854397980) (lf 3162371))) (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (node (lf 128105521160357) (lf 117661971955796) (lf 128105521160357) (lf 128105521160357)) (lf 1477220814650114056) (lf 1876069)) (node (node (lf 1220755) (lf 3441003) (lf 1220755) (lf 1220755)) (lf 16040468655) (lf 5302214727) (lf 68726792478765)) (node (node (lf 120407194837147) (lf 14630821978) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559963) (lf 136903762043093) (lf 3080313)) (node (node (lf 1008894837687255184) (lf 15302008932) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1441185969645944864) (lf 139103322218653) (lf 3178765))) (node (node (node (lf 368645) (lf 3457353) (lf 368645) (lf 368645)) (node (lf 129204361732267) (lf 125358956118106) (lf 129204361732267) (lf 129204361732267)) (lf 8560226109437932765320) (lf 129757741613220)) (node (node (lf 117110136316053) (lf 3506547) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 16040845519) (lf 15906676909)) (node (node (lf 6241394717) (lf 1187975) (lf 6241394717) (lf 6241394717)) (lf 68723570860077) (lf 136904298930329) (lf 1711436585126035516)) (node (node (lf 29139809902627) (lf 15033630744) (lf 29139809902627) (lf 29139809902627)) (lf 1614019) (lf 69825364418591) (lf 3277079))) (node (node (node (lf 647185) (lf 3359063) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 139653681234026) (lf 7315234859) (lf 7315234859)) (lf 129207314784459) (lf 136904835899561)) (node (node (lf 118208171548823) (lf 3473789) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136010772) (lf 1745043) (lf 16040943823)) (node (node (lf 2214846491) (lf 14630838362) (lf 2214846491) (lf 2214846491)) (lf 139100905971869) (lf 14832853195) (lf 140754603065566)) (node (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (lf 125907571876035) (lf 140202699579551) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p2449821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2492601c559177d300637e8afc97ff00a40138325124a0b7417d881d0f5a20045f84be197c225325fec90711452fee1cb877497e300a40128bf097f32c942974bf791d6220a5facacb0a5d2fce483887e973b2e74000892106461d342af894097e3085c1184bef9622228a5efc67717292e763428925005200945ce867704622f7c4a24bed84062fae33d865a800303cc0004b7f86fe0df45bf4be98c6a2f9e210866a8f4b00a401382dd0f492f96101867b17c71b2432d44bd897612f25bfc6e100f122664798898800300045bf47d5913e1eae04287ab0fa92dfe5bf894c800303cc0004bd786ba0cd25cacbcd1289000649c8b9501d2000449c8be109f224d45d3893112822df40158027004a21cc43a87b70f5a222c3f1885d022e10fc22181ab082e138c29d862b0ba217942c78bd697c31e6c4a04bdf977a2f325eec6dd00f1201e3da8806900723ac4014bdb9696228a5ecc6f70ee12f5e2ba893c97ab24143db88a30c992f4e5ae8b0c97a3209c3ffc7b70ffe08c25e7c6b50eb12f36015802916792f2e204865897931b743974baf8dc22eba000c0f300012f1e546881e978b2a3443b4bc38c5a19aa5e0c62d0ce12efe5be8934977b2ec44004b718f022dc43c14bbb858a02625dccac3120912f625e8770976f23ec40e4bb58ba22ece5b48770976323ec4524baf8dc601e25d6c8ef175722843f24ba996461dca000c00112712e9e3418746974b1bb433a4ba3904e241c41f4ba18f5e23a23f4c8f30fd12e7e47488eb10852e76342821712492e6e4218b7b8f5e23a439c4b178d122c5a000c001004e00945bd81169733069c1db4b97869e1d9a5bdc7e30f5a21d4015802716f52e562a289408f9b021409c87cd0fd723d43f54b8d971a206a5c9c73b17232d343ba4b8f8a5e131c3b84b8d8f6e24143ba400181e600025c5c377068d2e2638184ed0e552d8e1ab875a900b1ec44024b538e662a4e40d890711ad000e37380788003000c49c818701d20002488c73d0eb6239c02ec8fb11f100060d58941025e017448c800112220e5c1c6839312aa24b409b8b530fd612dc549400392722dfc4a6800316c52e1e40e87ad100208c2224c5450f2217bc314853b0a06133c3a3844908612df601580270a292d8e5b18925005600a4013802504622df44004b63928215145b182dd12522e163428b1697071eb44584b638052009c18a88270f6e206c17d892916c62c5a5bfcb7f12712e06598823096ff1cec015802711ce2df63d6887516f7145427c893496f32a84413400381e6000a5bbcae705ed2dd6482877296e71f3437c8084904b1ed44124b718bfe1c1404c4b6f90ea2db63d68b6b91ce1cea5b4cb4d0e751e9639e88e711f6207417d40039272085c492818701d20c441898003129a1e945b1c67f128a18b45b14b678a2a2d963d9887a96c700ac0148b618c9a2d7e4518b3b8f6e2cea5aec51516b722a446a887896b321ec5abc8a110452d1647d8874962f0c843a6483395ae20823d2c9410663151458d4003843a24e45a28945128204bc02e89190002244439e88e50f6e20cc4828003162e02143e687a50fd60cc409b4b17835612dc58b892d16a625545aac6f70ee52d4e48d89130bde2bbc1a681a90f0e0b0c04c4b17968a2514198c333069e0d5c4a8879900bf1b6c3b24003962e0cc439e88e90f5e210c47287b700be246400187a110260b4c1e04b518e7e2d3e3b98b4d91ca2d2e4838904968b18b45a24b498e7e19ac5a3cb1111c92d160158029168719345a0cae90e792cfe20f866a967b18b4326400380be000c404825b0c6a2cee46b873296730ccc59bc7b710652cd616f8b338052009c17d4b31900a1ec4597c8ed0e792cb6477843f10c31ecc4304b2b8da21d92594c5550e8d2c9e213852f099219aa592c883164723ac4854b218be218a258fc6350e652c762e984270a5d2b9e39e8ae710392c6e3cd87469633109c31a86ef0cd52c5e02f805d0006000409b8259162b1fbc407c8d1101d2c4e16f835d05ed2c4648388ae961f12bc03c4b0d87ea1932585c62d0c952c263c8855f0e952bce2528af2960f0b74482890b0f6e1ebc40d883f10560be41e1810b062d2c1632e865b09621b7c03c4b038cba196c258840c95ff137457f4b0184da1aca45dc8f7120e22ea57fc2c901312bf63c7877e95f7129c149807895f3099c1a64af7920e1ffa57ac53101e6277a579c4a70ec52bc612e834895df0eb41d5809895db1c0c575c78b0efd2ba64528ae791f6239a572c0f901ee2a5a571c9df019a2832570c3150cda2b7e4168add91aa22d256dc1dd0cbd2b663248ad78f6222a256ac0f3062d2b4e10b831495a3277c2b08a32959f0334566c5310a262b2e561887e959317ec2fc8098958f1eb440e82f8958b1eb443a851295871edc4394ac1801a07b45554abf8b6601e255ec37b0dad2aee35686b3053e129c03c4ab9841a2ade0ee81da956b1f343e0c0650f4a1f02559c79f00192ac624386b0955f033c556c00d155701943cf88f30f7d2aa639e8315154f2394552c907104d2a8e43f8aa18f6e2a7e47287368daf1b6436b8078953b0e843b94a9b86ce1d6254cc73914d92a5e10d821d152b003404287a311ea1f32549c7a515231f340424a8f8eae2a363d788fc95171ccc39c88d7120e2392544c3dd0d552a1e28185050041) (q (ReplayFast.packedGroup 6 0x1f9618a822907811e86123899f0f4207ac4d181dd0fca266c639c0df06151f96123899f03d6268c0ee87e506152aae1f986488fcb091c4cf8c730a4a271c3d0873d11de1ecc3f280c301e6044c02389ab0a9e26ea42fc247133e07ac4d181dd060a1e846398525138e091c4cf88f911b2270c1a78c7d10be272c35b875c90bf07740f589a3194e266c39e88ef0f661f9447687b110be18bc1bb89a7193e26ec2a789ab0612030c2108047087e110424a8aaa995303cc651c38d062d31f61a78247133e07ac4d187a10a4a271c47c88d9114a270c317858f18fa0ddc4d3873d11de1ecc3f28c9f1946192435a87bf1375329e06f8308994707ac4d181dd09360c2406180df1556266a63ecc9913852aae0f081e912b6246c04d89bb0a9e26ac02383eb022e00340d78aaa8f4314944e38247133e07ac4d188a510ea07744e18067123e26bc65289bb18fa328c184830507ea030c1a789ab0a2615744cd80e3015a1cf447488ef0f5e1ecc42187e50f4131f64e1887511b223e4123899f03d207840f589a3114a26bc31781dd00ce247c65389cb191a266c6548c7d061602fc0714ca9994a144428983ef192531f64e181dd10ea229447c8247133e07a40f081eb134614944e3862f11b226bc6528ca713960ddc4d3873305da0d3c646899b0e7a23bc3d987e511d21ebc42189bb0b1e1e8432486b50f7f1e643b147a183c207a44ad891b01360fbc287800d0f3e1e843df8065035e31f2653c9bb135e3294317895b1236026c033891f0d6e192462e83ef135615744cd8c930a26167403287bf0f421e7c00680ad01c60c2c1a78c96993f0bb43994c8d824232341854c739366327c639476b8f321daa639c525048e26cc1968c729943085c3384c9f8a8e26ea553c73d154e0c5a639c247133e21d46398c9e96eb1edc376839716e9327e0f589a303ba26bc6508c9e994b18bc35c83f70c91327e4dd854313560fd428a4c7d879208b408b4525848e267c0f589a3114a21d40ee8c7d193e328c29289ae991f209c48387e08a4b270c31786490d6a1adc4e58c8f0a4a0c22651c5151943030c1844c9f938618bc3a187450c92327605580a90d6a1cba64dc4210a6532664e58c978d6e1d6263ecc7d192b26ac2ad89ba990b02ac0528745190a117a649c95b1236026c06380cb1559324610b8318991f1e543b14c8d86ee269c645c2e50e6532262a4853f13560fd44d74c878a6610e408947a391ea1e8a55acab50109321620b8532990703cc2994c8181e60c6263fc9ab18fb0fd44d78c7b8aa226ea63bc39501f20cae16e8316848f0774123832a98df1a8434e849308e119be35b8a9a848f270c1238743138e1cdc47287b7120a22bc452862f0c7e02ac05480a500d601a463a89cf0f16272c37486b718de19244d583e70d0e117c1248729082e0834375866e98eb1bb46044c6f8e86271c39b88e50f6e22bc452862f0d6e31744d78c6f18ed091e31780a9014a091c127820d0e82271c39b88e50f6e22bc3368c6f8dda31b64e7879313750cae4e1832b0d6a1adc4e5876511b218bc39982dd13460ddc17289a69543033428a432b914a270c317832b0c91150655088ae8657270c31781dd07ce31b44d583f5135e31bc4e380a9014a1cf447287b7115e0cac123820d18ea19c2195c9c30c5e07741f38c6d13560fd44d78c6f138e1cf447287b7115e209c1f5863f015602a4035806918ee1bac37686f10dde1cac4e786e9065619c421089b30a82266c3c0838b18d131e61a883c298d3256c48d809b062a0c6c0e382e901de2a52195c6ef03ba0cac3768c69139d0cae044808707160ebc19589a306ee1d9c292830a8657256c48d809b05de0b7419583170a822b944d94c778cd631d621089b318e714f44dd4c71818a2a5a637c0ab0152029429f85590d0a26cc4cd872d0492093c21086eb041a0c8433789a3116a0b7407987b1105a0c62636c0ab01520294045808912be1a1c396824908be1bac10684170cde22bc3db88e50e7a271c2a48225003e10d2635c2df06a20bda634c6eb18cf1e2c3c04c658f7e0192631c3671221318639b89c698bf03342894c5d87ea192262dc3f516821922559c7a11565316639b88e518af1edc43f8c55884214ba629c6b70ead314639b80cd11de313e5b28512989b0d9c3ad4c4b819a0be2547ca8f114d31263ab8c4796da23e2622c3f518871924620cb5b0a2130fe12982570aea15cc098813508de11a45564c3d9066192a3bbc3910eed218e4798862870b0f74251841287070e14039838298771d9c3b285c3175d30e647b87b7120a2a725e4c4f3179130de25684a90cb130d65798488986712cc03c85bf0dd130c6257840c985f29a42a28a52985b30b45198545145d30b62a4855b14a130ae25784129853029c05589b3137615143144abf8b6a2afa613c4d9099a1cb2612cb3b11ed308e2ae86289843163c3b34c1f8ba22fea60ec72f18370afc3924c0d981a24d260cc21f0495305e5b78514982b235442f4c138d6a1962608c4090a51303e4a486b71289303639d8b7d168a239a605c29b00f130261cb8772980f0c8c3a54c0586461d22601c7b710fe14ba5ffc75717c32d2c47b4b9d8a9a1d3240ec94d17c22e744948001124200a40138bff05ba0bec40e882110461eb43d887b3100222a443d8c030ea22f344a2867f17e2) (ReplayFast.packedGroup 6 0x4143c1838b0abe266c4d7858f159a269c68c89a300bf0ddc02f4d318036007c2854d1981e6033416e8513062e2a944394acd820a1e0c0448087065e0eba413c9bb0c3204142c78acd1a62209c4d7487f869e1d92413c9b70baa273c2eb85d30e76239c47688e511f623544838875116a209c43f85130a2234dc1c587850dd634642968d39862619ca68cc95b0136246c2998421084a26ac2ae899b018e2a5c68c4d3792b6026c48d8d370a660c6c18b842505d22a5a69bc95b0136246c29680f3133615744d583e915ca19c469ac731062934ce18b8ae506291f3e3e780849a6326ec2a78553133626ac697c73711ca241c43f8d2d8842320a566c9bb0e762394483887f0a5e34b42ae8acc9a5b2394483887f18f5220e475888318a934ae210852f110a34a646a88b50cd5349636d8c9e9a431bac3954d1f99ee0c5a45dc8bb0d393476183830b04060cb2681c4fb0b9531ee65b899a8f5b163c3ad460986ba1d6a082cd211396347c68e858f0116021c08286090ef61e3c30089c70afa1cec47387ad11f2340a3dbc7ad11f23132082c58f020a34744d98d1f1a42272c05580a918f6271c3db8d250e551ede4e586eb0dfa349c4e18d2b0e6e239447387b70f5a22bc47c866b0eae10846944d2b939602ac0548d250e5d31ee4e58d2d0dd61bf469389c31a56267c3428c7a9a57085c6958c7b98f61d1a695c6770cda26fc45786b71a5534b64e580ab01521cb439586770d0a1a0c35a89bf133e26ac10b862d084219c44578d2b8f6e23dc3ab4d298d6e26ac33c89be9a4f1bf431a89c29a4b1ad46244d238cf218b44df4d219a3a041404580870b5e16e43004af78e6608c457b88d69a3f3474082808b010e180c2d286049a3b13e40824d1b8c5a328268cc3190e6219b2482c9cf0112021c1db8bfb120a1edc47b8d038eb60d3c1ab8d029a2f037c0964d1597c21d6a689cbe10ee134464528b0a9a1f0b7417b4d0d869e1ad43b24d0b904e22bc18a866d07161bac3c04d09865a0c22683c32901be0cb25fec1eb1615181e5fe8826820b01ac03381050c0e17bc2fb85c68c0f181c4dd4d058a9a301a681c347134d1ebe45987af12161dc2680c6b50c9133f62888b1110e531a62a4874c9773033417d4607939e04144d785d10b1e181c30485e5136e33bc4e3874b0e8e31a44d18cfd137e34044cf83250d12266c4d580cd07ea14645dc8bfa9a0326fc31681eb0d0626ac5868cdd114533fe3368b839706236267ec67f133e0b7410b8cfb872e2fec67cc31519ef242c415c8eb105531a660383211336267c6348677137d31a610b83970c5a1a0c4d583f5008e14444398875120e1eb4413888b115e20042b9866d0ce208c426186f9083631a267ac90b19e723ac4594cf183d60bdc4198b0c99df273c676c5d119d133ae5c589a699d31cec673c8e50f6e24145fd4105820a26ea672c3510669338e44388a1105d33866458cdf862a236447d882899bb0b7459d4cdb910223ec46c4c9188420fd4565c52f15961442082c9af136617442c780ab014a181c08289c70e76239447387b70f5a21fc43a852f0a22105c1f38c4f88ba2b3621089aa820b022c043806b00ce041430486030f12173a082c1050e951ec61a7875a820b04144d989af0ba2163c05380a5137618243d889a3159a266c09383250186267c16e8747135e26cc64889bf03d60bec6278822992319f44d58bf588422b3e5fa8512959b1ec466589a28f6707ac17f47b186460c844cd899f01e614c443f88850f6e1ec443988b50e8e1ecc4d58677197e26fa3d9c0ab014a19f44df862d042e144433883e7082e1172082c0e9136617440828ccd138d04164d7858f0ba204144d180e913661ecc567899a8f67268c07489b3014e0294043895f020e0b7405d812d064a267c648882f0f66221c2984105814e0294043895f159a336c4e38105064604b266dc0e9199a26ca566c0e91366030c5664cd997e6239266bccc911c933565b7851299a7030c06683071345334665b8aa3138d333e16e82f8999b2a8c2984ccb819a144c4398cc981e61edc43f8530997332e417c4cc78112021c662c377075d330e05580a90dfa3306365872a997f0fd42884cbd869e0bda65dc5e90c4d32e65f9881a996f03cc2984b4196822c3265ac3210e9132ce39f8ae90c9532c62d48766995f1cec47287b7120a32b63768770994f18bc3254c9f8f161d9264ac78b0ec531fe487884587861ed63da884496db085c336485f8dda19aa123c1dd048e1eb43f1885f138e31fc5b6899f03d6268c18480c3193e26cc6538c951335329e2af89ba99331edc46b8c8a992b03cc64a4c7f90be271c12387ad1052270c64c89a30642267c63f89a7193b0e34642c2e515a531fe42f89c71386091c3d688291932268c191899b0642267c3a2874311021f8c0ee8ca7136603cc64a80c3061632741f38c8518fd32560898047192932764e18c9d0c5e0d3c1bb89cb0c9232ae5468c96994f217c4e38c9f8a8a26ea64cc74503ba18bc05480a503d6267c19282491336083416e831901e626cc29f8c89135e0334561c7330a2a2b0c46b4c7d85ca0c5a5b6c0a9014a1a141274a8d951a229a42fcb6d048d1e8621086708a4b1bb433642479386236447c8247133e149442f87a118fa0cb2646c6eb0cd931f61a781eb134618bc64c81dd1919))) (q (ReplayFast.packedGroup 6 0x288c1a882df1ad52b262a48ba68a471404564876102f231c43c780691ae61c0c38282dd0dfa0d3c6c2807700de0a6c6c38019131618d46be89870cee36043a385231861361e04c85ff0f0606640d1844909f2171a6bec9731afa259a6c2cac902f20bbc1c04d8383d60fd45ad4d818cee1982564c78f00d235cc16e852b192a1b6c38687470a9a2b22638c78f00d235cc38182dd05de14ac34287490e8e0c942a48545048e36043b086db15931cd43a98ac90dfa0d3c63889e114e6033431a873315272a4c17c4d818ec61cbc0bc82970701091e38882469ae701a43c7877f0f0217bc2fe85ff1ae61d1c2a483af057a35fe393872d0dc213da6b9c78f00d21e043bf85fd0bfe17bc33b86830d0a22946b94d7d99e213e44bb4d7387160d3c1d782bd0e561ad436584f905ba35ae6618a7313f2085c66fc635198f337c3994cc39aea322631689ef13e22b661fa890595b21cca452c71b048f13dc255876280d31e3c295806700d2352c4138cc3192a1d9c4df834f1ad6269c1238781070214ac6a58cc70ecd091e35a89c30c5e1e3c38687490e8e15342a48c89048e266c4d5864f114a22a447d88d5100220846b189a3064224126b5c78f0a56352c3b3834f192a1ad441389bf1986270c3178377134635ac38687470a7e15346448247135e266c32780cd05ba22b441282f89ad7209c4df80ab01521e3c3968685133e0b746ba4d6781322bbc2ff878298e31e2c64a870d0e8e1c4c35a862d069e30b41fa8cf10c92228c454890711aa208417c82f7019a07744b1892313a2014c124820d1a152b2638187051ace2b246b58d73192a35f438687470a7e24ec5d7837b143a0b7c4bd809902fa1554517855913b624e44bc89b10d6a18b41a786eb18e135d60f58d7517f935f627c8a569af7263c04c4d738c5a0d3c38287030dd628fc5248977126e26b44ba8935013232540be86b50e1a2ebc3a3837b0a9a152450d89d9145a0b7c638cc8b11af237446b88d5120e22a445a881b0c9219ac33682f907d6107c6384ac98dfa35ac31687050e061bac6b98a4712ee24dc4d68975126a026464a817d0d6a1b845d7815106f605ac50d82df159235ec5204ac9959235de2c683e5091535ce31684fb0dd61bf43818c951ada1c146b9852909fa13fc6bb4cdb9916336c65b4bbd977a08c26bbcd7d0aa2250c2a88555053e1ad45d7837b04e635da5c1c4210e662e0c3354d779afe35dc5104d7f91ba235445488b50cda19ac106842112e6008455b8b0a9afb1ad44c7894f138a26344a68a7b14c602645d7817d02a20dec51382df1af71ccc46e88d911aa23ec46088810d361a7458e846904a635f26b9c6eb0dfa1c0c64a870d0d6a359c38283e700662ebc0a8837b1ae635ec3a3898f138a26344a68a7b14c6289c04c82df02fa1ccc46e88d511522304327869b0d3a07b423684691afb095455a47cb91e61f2a6bdc3e71af62b6656c88dc9af735e42aa8d77144d35e650c8d7785be1cca6bac83305ed35ce2108d6e9ae30f742454d6f8cd62fbc3244d6d805e05d45d74d6b9ace29d45228c950e1a1d1c2a88a689ad31ccc66d852e96ff251c5bf8a0e9acf1e2c3c78a809acb32543b38d6509f224ec5bf8a089acb281c49b8b7e919723cc4654d1191f634426b1c2df05ed2d6e2888b5b0c99358656f83149abf07745854d498f121dfa43acd4910e935463c78746989f02ac0528417189d22be10b867290eb172c6a889cb1a96041405580a700ce01ac2c789af0b9e1e6c314855f0ab6266c4d58421115e26fc05580a90cee1cbc39686b50d921bac4e1863510ea23ec458866a90eb21d447c88bd11b21444289875d0d3a1ccc1f883e903a209f464948af815602a431683f50a2221cc43a890711f622bc42e866b087e1bac023899f0d0a1cb26aec3f50eae356e5e2851090ef23ac43b48a791d6229a694cd2912192e8e1e18ba3062d354e16e8d53189935663758c089aaf18d43768b6c9aab0c2c4d14b7996f20c6a6a9c8fd10560c5a6a5cd4b136520c642388309aa316944dd4d4f8dd61ab2474c73711d223ac6a6c90b1811352e28085ca9a93172c2d489ba9a8f2b744424b4d969a1dc26a2c90b17f534f637689c296471ccc3b88b2311b531b627c89b28b9734f4033806b0b9a13e42e54905933e085c02382308c331bac3b945cb820a02ac30c80a700ce01ac69e85cb0c5224146364d43988e2d8a482c9b3136e17543b68d3d1396163c5fd890911f622342ba812f120934f630c81050156029c69e4d41954614ba69fc4170a5d34f661489ba979719e45e54c298f3218a2413c6db015602a43ca86770e5d1866082806700d6163c4dd8619104e26cc614853d0a86151c4e389af0b9a26ac5b78d3d137d2d5e43d8b5705f134f64cd89c70b1e1cf447388fb10ea14441f38c5113461b6c48f895f0cbe07f45434b6f87ea2b365b78510904f26ec30c89b7020a163c41389c70aa2156c4d789ab159a26fc1fa851110e6241c4578d3b139e17546484d3b8efe1bac69bc421178534662108bf90ee133ae0798cb7072e2fd66718316959b209c4e3806b00ce26ec2a885cd0ab626ac2af899b135e26dc04480870b1e2b344e785d517ea268c1db80f3196e0e5c440888711f62284446882f0aea0c5c09782e519d52fd60668bf4959b26ec30c806b00ce209c4e385510b9a) (q (ReplayFast.packedGroup 6 0xc943a74d7f864a35fa07dc03901f50b4e05082d28363027c0d840d3804e034a0f7c02903dd07c601481f0885300f421443fb80560fea1fcc02b07f1012e012804a8093009402444e581461392026c0250099034601380d08a4702ac2914c31806630c2615c033185510d60228434886701142194431808a10c2208c0330821015601f805489ef02ac27b40e5805e0392071c02f01c5039e01780e685b702a416d41b9814e06e20dec0a70379014601f8050837f029c0df4053807e014a57fc04515fd040602081008207010408142238086088a083c041020d1036019840c841700c410541bb814e06ea110c043044108960218224882700cc209440f8066103a20ac033082908260188208840f00c41034d71894635c21c2c033070936f633f874c8ff307d40ff82708f3f18b431b8639001a07c43cf88f30ff136ee39882e703de192a6dcc1790b9e2c7e03b838891b323ec46c8b1e9b6f137c268872c9b6b1c9c269872e9b67013c2314db1890a1382460c8d5118136a66d4873a9b5f013c0964dad85ee207e475881e9b57175452048bd91f622f26d4c8f911cd369e0b683469b4b06841a34da38d9a1b3c03c4da18dae1d926cfc26506891f2e3e580849b3b0a4c1384d9b8bde1e0a6cccbe9148d0ff62208443079a0ff26cbc36f0eb5365615b82b50629364e0b182f88f8f019444e87c69b2317542974d8f8e4e12b43964d8d8a8a1d2a6c5c62d14891e8e3d1800c90ab238c42a4d8985520a9c18a4d87869e0d12429c8f510a51d3e34485610e9d36160ec83449b0309c41a24d7f809e15840954d7d81e627626bcc04f08c935ce5f0875891f323ec47c87589ad715843a64d67851e0d126b2c6eb0f0d342e10d86390cd933fe1368344998f19fc3a44cc58c6a291a64cc4070cb132261a6834502d62aea5eec6df17b9311617283a106690ece5fa8c8287630ecc04983b0987f108439b8cd90a692ea61d485df0ee92dc633988b3975222ca581c2c304e12bbe2e185c100f12b862de85bf00f12a4e03a8077070122d639c8b470ce122a6184830502ea038a452c357144914e658180330cb9148e25684f6848f18b462240698f1e01a42918247011a023c48b896b06a614e46628767193e1b8c5d781770db6245c00b8209061514e6123852312d61e3c1a98967042e1e0437586fd131618d433688b511aa20b429c870d193e0ddc4b7876185ca0e3418a45398f1e1e0c29c874686a71a1465a4247952601a43c78b7115261e3c5648069048e1c1415e877f0bde35fc342878f00d22b2454985230a020e2c577824705461c1415e877f0ba217bc6bf8353114a1cac454892f14062ebc1bf87671876163c3b08a1a91531e3c0348ac91526148c280838b15de091c1518705057a1dfc2e885ef1afe0d4c452872b05ca22a435a84f9191122a610b862d0716331a3ffc829089323ec46c873286a719dc452894714be25144c289bd144627e43958baf05ca085c3658b7f02a20c545398767105220b431a858f11f6235441a888d116a15d461f85730cda04cc19984c308d20d4c55a424780d22a4c577838b0a461e3c56480990bfe06640d1877f1802112437582470a0610c429d854d115233fc3ff867714e6288c4fc82e5042e2a1e31a8ae08fff1e3c2918cff04462a4c03480990bfe30045648749064e326436d86e3128e28d45398a2313c227e41398a8705ca085c023863503b6342c0ee87fe99ff1a143a483211256283c54386db198707dc32d48a9952601a404c81a30f1e0664224852311521a143a48321141922a65498069013217fc31681a30f1e2b2428184310a7615343bf86eb09f206642248aef071622a450d89f105ca322e10b8ae0915314ac034878f1592148c2808a93013217fc3bf8c01198622a4111862d048e1bac6b2870d193e05e42e3807100ee2a1c13981db03ba2d6c1fa8a1913de085c67f8c8a9acb1e3c3a483270ec2326664f872f06fa0b6a3b0c62d0d6a1d8437085c702ee0c2c0ee8b5b0c960fd44518c991431330e316878f192a1d9c6b286b50e1a1d24193837f175e24cc4978ba785ca2b62454c78f0b1e32543b3870d0e920c9c1bf8943175d148e28082ef0f1e2b244548ba7002e006448b89870cee1b6c3a487470ec6327c29f854502f230c429183790b8e3604255820704721cba5d3ca9300d21e3c5b88cc311522a4c3c78ac900d22bbc5d385230a7e15343b38c9f0b1e1b6c5398a23148a278431a82df019a21ec2894bbb80862eea661ca9300d21e3c36586fd193e1e046b9833d15de1abc00c8c34915313e43168a930f1e2b2403488a90d6a1d8c64f858f0a46310c16e8d6712e625dc638c3f511af144443dc87b0e66228446f48a995261e3c56480691152235c621c70507561e0246bc2dd18e2359a454ca930f1e2b240348ba70a4622a42a685450ece327c342858f096613dc65f88d6952717f457648d785ba31c4316809902fa17fc3bf86eb15260b7450d8a2d135a25d449a89d906a2235c3994a938c5a0b7462183f51432275c1a880cd152635e2638c62d18e132fe16b87050e5922a65d3853f0f1e2b242918c9f0d6a1d9c2c782dd115131c64b98ad912ed2e9e3c78ac90a46327c36d86cb0d6a1d9c2c787470d0a1c343c084f907160b745d388a98c5a322466181eb0c9622a446a887906a2286c65f8a18974f) (ReplayFast.packedGroup 6 0x176452189f71c0629a44dc894113020b7c0648b7b12161ce447384491c0a29ac71086eb0ee60e8c70bc6370c722a52702c5db0bb238a431e87a31c722a42591c9f71c0629a453882df1c2e290c52e89f716460d644dc8941130229c4067873b11ce23945a2886b169614442ba85730eea1dc4099848f09863812591c9f706b226e44a0898114e2163c2c885950f821ce44728b23169617642ed8e37152229ac71cc3a31bef1bd43b94b239372260453888e516961dd43b88e37074a0e8c53586f315211f965c68a4314ba27dc5378a7105be2c8c3f28df714d238ec4ef80cd1c72206c4118b3b16ca144c2c78e370c6a29aa71cc2df05f20d3c5958a6b1c72144c4398e3d8c6a2cea71cc2df05f20d6c2ed85d90b2215bc71c4e3b8a9a19dc3a34e39937225044c082df05f60be40f3834f0f822cac5488a6b0746095437a833b0ee620e44874e378d961d8a3f2c7e513ed385e17c834f1656385a71ac3e70a290d6616f83589c671bb43b94e318d8e0194464453f8a7e1d1a717ce2714d538b64728b4b1c571bb454e4e278e72389c4734e298c761122713c2df11b1389610a82111529388e0ee8c6a9c1f077432d4e0d8db61c9261bcc3709ed0d661ac8c3583ce0bda5c6c4f91645100e368840315de1d8a201c6e70eca0a6c148865f0d5a1ac420184d918692c8e5c68e0f14de29c45918dd31c1a375c52b4e0d9ba62c8c50682df1c1a29b2710c6d10d561d8c70ec76515e6171a591ca710cee283416f8e1d1ba62c8c3f289fa9c3b1b443b187650cb212bc2e3c1790b8d383e5c68dd31c1e387450a89ff0fca2a1270eca711c3a283270fc6351a5538766e9839106a21dd4485881f1ac6386e0ee86db1c3319dc32d4e17964629aa70ac7d90fd9384e1d08316964718d43768b229c1f2e346e98e0f142a2a0452c8a8505be383639d88e711ca11245a58e0c9c1f28346e982df1c1e2a0c52d873b11ce23945db844917e614bc63581dd0c6a29fc36884210cbe102451e4e118dda2952707cdd3130e242c5d08a989c1b1dc439d88e517e6198c2974b8d9ba62e344fc8a0f14f21f9616f89871216243c40f882b0f6a0e441a887e51ac5382e31a8a729c131bb45394e07874a38161d18ab49c072b9c49f4b8d9ba62e32700c90b1bff0b944244dfd826a2ab26fdc49f18c92e3653889f7171a28326fcc2dd089137de16f8de313ed26de4db8019002a005c4494df58c5a2cea6f9c81b127d37c65068def85be378e3168de29bdb0b7c2244de59bca242a6eccdd9026d37ae35d88fa9bd3130c54847dd8fba1f3a6f3c4491211379631688489bc71ccc412893e9bc3220462a4ddf87ee14426eec2df1bb5219e23987a710cd376e39b896711cd2e361c88b8d127d37663f58a909baf1cec4728dd59696261a49fc351127d374e5388a5d0baa29426e8c2e50629097e12f86ae89b7134426d84629b9f0e341ab83c09b9b09b46444dcb871a0cd26e4c1a1029d371e5ee80791b8b102c32f4dc385860b1c0ed4dc184da368c3564dbb9b461aaa68dc4db0869149631a8524932f265c5e3ca7f0d6e29e24cbca7f131629e24c9c62d0d6e19224c7c8dd118a262e3178648930f0e843ba498394f2346c500497f8e2a1c64355497b834a041a02ac0a500a925de07989dc92e728843ac835d1419257600d895c92df2f1c3ac496b80ea05324b3c62d0891258e356865f120f075c483495f83d62c4a4aec0d912a70c24183829b041124fe16f891783d60bda489c67d0e99241e147820691f707a458548f585ba36ea010c93b004123ce49b88f291d7254c47548e39286238a470c94f11c1237e4ab88de91bb252c46e48db9266236a46ac92b11a9234649188d0918b251c46248a1924e228244ec92f1139224e49f88928133247c04c4891923e2242446c91d111900fe016803e806b245401a483d804620f202ac02d00a90146016805080a700b4029404b813a012a024c09d0091013604e804c809700dc0254049806e0122026c0370099026648b80988033006404c4017802e026200ac015013100864bd802091e725dc01048eb93260082471c983004123864c7802091bf265c01048dd9316008246dc973004123564b5802091a3258c01048c5930e0082450c967004122764b78020912725fc010489192be0082446c95d0041023e0478020811b02340104045808a0082021c043004100fe01f8020806b00d4010483d92260082048c09100410106020802080cb20f40324085913a02123e2c8d10f891ea646887a8801b2344006481791a2205a3d3c8e30f4d1fee47187fa8fbb238c3ee47d991c61f623dec8e30f79222e47a88c4910f23d4449486591ea2192405c8f510151f5e47a87d6901323cc404484991d621223e9c8fb0fa521ae47d888c906b23ec41a47c9920e1f22423c9071115064e42381929073211c41c47e7908e1f9a3e8c8a10fa1213e4508890909b228444344cb91aa132a1ecc8d507b11cce47087329097237c399484991b61cca3f8c8dd0e65132e43584ca87b321341ec47d390960f623e8c84f07b11f2642483d883271fc40c940858fa602123e2c7d1010901963e480648f871f0c03247a98f8a0192006c7a900191e9e3d3800c9b7f18bc56c4d6f8c5a35ba572c03915c92a5e01d8a968f3f00a43cf48b58c5a22d25bfc6db16fd2e9631a8ba48e9f)))) (q (q (ReplayFast.packedGroup 6 0x18b44a34e83814602747414f098db61d8a783c5d90ee13c162ea8a529e071b6c3df4f0191b22daa77fc7990ecd3bf60668e949df7071413d825a9df307240f84e7f9cfe2a4277bc1591d2d3a060648e809de720dc4858ef29deb13ec5244ef386661a4c3b94ef191ee211c2b94eef8c6e11223eac7d50bc13bb65ac85149dd7030c28a4ee9814e02ac6a5862680071b940014e639cc607ac4de4ee587e210ea082c1051dc93b9e0178033126e16e42944105814e02ac082862a9dcb029c05586289dc700f401c853280971ee40254ee18af215cc09a81310b222ab276fc4e30c55226e3e28a91113617843e083f11dbb16442884edb927e297a73dce7b14193b6615582b504653b5e14487589dab1afc3ac4ed385da0cd275ec639042219b2742c3dd0946103a73dc35914e138ee210843a96733b2421d497385be38f23e6c4190a5d0d6616f87cd1d7a26044a089b913ee1e54537835d07220d6452189730eea2d543b986f91cf62ce447e88f71206207c59b87b51c820cd41e1818b1c0b3ad40d84b39928226e41ae89810eb21ad4702893f162629a40ee8e1892e70d7416f890b1212243c40f805d106a1ed47208609066a0f0c2c9859b02fe38ea1accecb0a1a0e444dc89410eea242c484881f00ba2c4c1ac8b3903be15ac4b94e7b86ba0b7c625881b104a2cdc48183350c12062c2c98e7a83a7074c7424ed1903e0be273fc1eb1cfe2112767c56112253b3632d865f0cfa1032765c4f909f6374a694c6f7083e34a45ec4ec997e6216a763c6c318c93b162108a589d871b2432c4ec1920e1ac275fca7b0c5e29d275ec9f71d4e29b275dc86b0af13ae63768a7c9d6f011c21f4eb58f8a1fda759c4670d553ac610b823286b70b7c1ad4b8d85be0be419a83330192062c5c64d938da21da21adc35b1b253abe24f87c09d5b1ce44728aa519093aae12886ac8f9b1f345064ea986be1d6413f83329c270b947094ea785ca0e84554c21715513a9625084f69d470fc42214e7d9346005400c801711a937560f486c31615257e02e8b628f9b1f3453847e59baa23da3e6c9f70f9a0b7c3f2835d14ba0e444af881b104a2cdc5a58903066a1dd42b7860892bf0e447518e7d14860d746b1835912be077c534897311ee2d2c3ba86770a7e374a4b9ca5d137225044c082df06ba0cbc4b98609093e16643e184f91ba61dd44858909109220d419a81350c6e1e9a73eca5d05be0d742c9860911fa23dc40f8b4b05f2257c3ba80cd14d239f46e94ea394ba29b4623835d05be182439c88e711ca20d45a583350ade1dd2750cbe10ee90f5e26183d715291f363e68a709d3f1ea43f783171d3b061c05a81389d3710842204a9985660aa411947cd953215ac3f289f7072226e44a0898105be0d7459c88fd11ee207c59b8b4b05f20cd43b9877516aa055405886f903161f3274cc7eb02712ce616f835d0c121d6424f8b391d2e05640b1833505f2207c41b4e978b3e1ea444a4e9595ce0be2749c01711413a4600b88e09d1f20d419a4b3985be2ce2746ca8d0eb13a2e05785309d131bb453d4e878c6a2122742c69704b5000601380250002044a741c44313513a066b183591cf3077c5564e3b85be0d6417c87a901621fbc09c4a9994e21f941c889f7153239e416f835d1d021dd44858909103e2fdc41a82f912be0cd40668a69030e277c2988e3b14a13a0616f835d0316177c19a8a51106e207c17c895f019a29a473ece3b13bd39e64fb856b1cfa26e44a082df06ba1be473c87729cfb27dc4dc8941130215ac73e4e7f81920bf273ec2df06ba39ec5aa8e799216242440f805d106a39041ac8609066a166c73c87e918c939ee16f835d0f8a1f2c3f78e7b0c121d642cd859d18ca2ce61ac827f1672206a73dc2df11fa23dc40f8b371cf20cd254cc2df06ba2a6447388e500ba20d45a5875906661dcc35a869304a21bac3568a6a8d331a6412d4e7985be390417c80c9027139de06485129ceb2b743f84e738c5a33c25c7c5dd171d39c6263852e97f317745fc8bd89cd71f2c7358a908fcb1f945064e6f8c5e284268fc0e91a3d045e06581169cdb1d9c3b286e7157d39ae63283ed0f45211631986310f451f963f28a6f108a386e27d8a42908b29c44fb89b9128226041a888451c0a24fc6b18e1b14d1397e3768a6a9c0b0d441c882df1036208c5db8b3716962d94420833506661dcc3ba83c30782062c15884c902a60b443e587f318ca06c4066851309361452422ca6d16d227dc5388a6d07220d447028a69137226043b987750db613241a8873b1cbe23c40c288449cd30f9c32e4e678f7a084402582309c9315847244e6596ae144a731c09d014208d2730c2ab056a08ba72fc56b0e76239c5db8e41106a0b7c3b28763069e163c19a8333171a39760648cd487db0fb42884e5b974220da3eec3171b2a1f7407d4e598a220f9c32f4e578192145272ac5311365394e16f83511ae939461fa8650962b04e458a825a9c9f1b6c4a34e4d8c5e2952725c3f50a31392633e87469c8f18ec4244e4584c61ab2721c0f313a1390616f835b1c7f033c17c4043803200540214e398daa197a710c047088538160f58ae71ac5380e0f58650971b0ac43e647e58fca2832591c3f514091f965c68a6f0fca29b457389f71c0629a453882df1646381417c834f165638ba702ca5d0bb6) (q (ReplayFast.packedGroup 6 0x44007803118c6253c4a582f7064a22840f589471e3719dc32e4f0b805e00b40078129025a3b9e0cb8106929700cc018881b103e2cec47e875d0d6a197c78548239286252c2c7800f0026004416e882311c23f1c4758ee711e613e449d80f306ce247448a80230e76239c4728bb7154a2fcc78d82f7062e3c7c18c81c31e2214cc65b854f1e4224cc78e87a29f9f0fbc3d34fc7801e004c008882311c2250c4a5858f05ba3f1c1a787670ed21e344ab83970e72239c4728bb7154a0c5c079802109f224dc0668fcf05f53f8e3ba8b550fa93f3e7e78e4e9f8f0b7448e891500260044011800f1dfa23cc78884f90a9e24ec39d893301e6239c4728bb7154a2fcc78d82f7062e3c7c18c85331e3a32dc0e18fb38f463c824a5c00f0022004c41188e11296314449b4ee786ce3bf24a5c0130022003c4a58bf589f6224a4a5c94300260044007882311c204241778bf5072e255c4a585d11dcd252e5fa839712ae003c0098011071a22741c589431046238408482ef12963b9e7738c6311d5252e2b58943001e0b7403685f30bde17d46e4809912760d341358cb71296213431a884a97eb250c16e8fb31fc6255c7e385ef127603cc5fa4fe380260044007882319d223827d9c0130022003c2e88fc712ae17547d94fc79286004c008800f02120bbc77388eb1aa603cc7d9c4f900413b9e286806f00da16e4773878d0ece1dfc1c081bf0f06189c1d583ad1ebf134c04c48239046250a7a8cdc901322d9e161834c90470b740098011001e2d9c49d80f31ea21e5c7e380cd1ebe32e45ab82f9190e17442c7882311b62eac2ad8111035618927afcb6712763d447e380cd01e60b746868f5f1f653d465b3893b01e60b740098011001e23ac1b38fe30aa2156c49b8933190f03347a882f91036208c5f98bab190d3f8e0078011002623ac1b3806f00da0bbc1c48b67127603cc16e8fe30b1e2d5c47984fb1aa60e2c1c68397113a255c1a387911b921e0a7f2c685064d2d5e0668b5718bd3f8e1b38b67127603cc16e8033005e14a449b80cd19720be42e8881b10462a945d5831702220e5c0d589570f221892686c0130022003c1a7836711d61e5c3b34b678a8a13e449b8d0d0b1e033408482dd05de004c008800f0a02224c2c988eb0f2e1d2c3a38767064e0d3c33f868905f2251c499882307ea2d9a686c00f0022004c68688eb1fc30d9c16e80cd05f2207c47e8c4c9a1b151408482dd05de1e5c7e3874b0e8e0334193867f0d12251c49983f50c5a146443c887d15ae20943248d0d05f1340e03680711a063c42647c113191e0c627efc1e70f811eb61a787ac9fbb1bcc3e543a987520c5c7edc18f0ee93f663608e031faf126c3ab4fd5816204da7e9c3a901de0c5a66cc73b19b214ca7e8c033006219ec330483b8f5220ea7e7cb450a2a19142244fcd801e004c00888f30aa63b9a7e5c82f109a32da1ebc0eb07ad3f263168d689f8f004c008800f11e615447734fc589863f0e1e784709f8320c418c4bf597ea32da7dfc0f90a613ef635a875e9f7719ac339863715c93c960668f249f731ec41854fb7967623927dac34f1b513ece2c7851282bb0f1c0ae83c09f63125424b85109f5f3eb41e1815f02b6144a7d6c16502c2144a7d5c9471c9e197a7d4c5e90f053e9e1ab87589f4b086c18a4fa385122ad27d0c3a71f3f36543b94f9d84d61ab27cdc39706293e665a58c089f2f01743ab8b45089219042884f958e6e23827c9c73916eb2dd44724f9183d632ca7c7c5f315d92e8e017802d025a04a40d580e917453e3631682171ba220a44168bb1100a305456e86490466110c33686b5059a138c6904f8b8c6218cc5594eed83d60fd477682fa9f1315347c3c3250e953e162a289428e83189c3a0862292df25bc17c4f8388423e06425884d190532e60668cb9196d3dfe0968129032e06ea7becc5512ce22027bdc6d11d993de610b88a09eef0adc55a4b5996b214427bac3f707de2ab2308c317105e213469641bf837e06e430881990f053dce0cd81ba9ee31b0c1b4875e994f07b46534f6f8daa1b4c03c4f6d842e18dc18c80f70f4d3dae06f83069ed301d403986e89ecf0d3c1854d478a66351c33843bd842e03cc21080471906221444488050fce20c41198115077a0c6a7b2c68308c93b26210804719063b2422043e387c6133c21a4f63884a109c54a4f6186fa0dfc03c4b0f8eca1d8c1be837f161d302e3b287630cb605e46054f5f90e621f455287e7062e0eec0884f5d871a3d6e3ff83169eb314cc7abc44911013d564248f5391fa1d627a8c0cd16ae14527a7c4f508c53d361ed84349e9713d43154f4991fa229c3244f478dd61c9a563cac710513d161c68a2a9e870d1c148834c9aeb0b741b38d74855b0ab40e582589e830d1c1a582c11b393cfe101865a9e7b0c5c78f83950f953cee453881f0c963ce639882f69e6f1884315819b03713cd64dd8017002a238a799c63305c22122560c1e515813cc61b68f2f8d861d62796c63305c21122795c03d0f823c82794c4f913593c9e5528b3b062e0c5431b80eb01de2a5a792c35d0b263992791c19d02013c86262819115213c7e18b82b306313c7620c85329e37031417182f89e33013c2304f178caa195c25a4f15802e00640204f138bb22f62788c02f006614a2787c5d518a93c362ee8bd89e17) (ReplayFast.packedGroup 6 0x61455a40719046248c00780130022077c010854705ba00bc016807112ae0e5c04c85d10c1618545fd8d1f024d182e0388957001e004c00881df004202642e883971046248c2a382dd005e00b45fd890b121e20ac3da831701d2049c0d5860b0a172e5c1e140998f320b740388957072e0264074831710521124316803300623eaa04cc50b00e2255c41189231f9a003c009801103be00842a3802f005a049c094853b036a105c30c8099099e10b4310858f12660e5c411892300de004c008800f12f6228416d821716e21bb466088dc92f7004c008800f064a238456683f5128e19ec706461980e2255c007801300220e5c0ef802105ba1864470894b8e72239c472844916962a943b986650629186604b8013159210c2285c07112ae0e5c4118923001e004c00881df0042151c036802f005a1bac30c81270a0214ec28581ab036a053c26e809905861dcc1a6890f125e1a3e3da8c788c3301c416e8957072e03a418b882b12161862109c2c9076d01c64118923001e004c00881df0042151c27c82dd0bde1e343bf878319160b2403888e10426142c08c80ff1ebe18a2285c547123e00bc01681270a7606d457f42139046248c00780130022077c010854705ba00bc016812901d22a9a038c013002201c4007803116120c944bd88a083bf208c49182dd00260044038800f006214ac4a581df0abe3c2c19288a10426255c3c8868f1916142c4bdc97b0c5a18d44a38f7b11b9142e009800f0a56084c4ab894b0bd2142a645c06d00260044007838b071a1e0c3c0889d0be617d42f48f50984309ac1d5834c92f71e443bf86eb19151a3e0ef821312ae1e44177806f00da004c008800f11d60e24347806d00260044007838b071a22743c183470bd23722347c36703be084c4ab8791002600440078823124614ac2af8f0b064a22844a582dd005e00b434783c30356049c074897b1aa6163c312468f86ce004c03880311086210440f805d05ee2a6c0f586b51d9a251a109c2130026004400788231246077c295855f1e160c94450894b126e0b741cb8c2111d63a843b98b5517521a3c75183148d1f247448a8a9111160d9c011882900ba2edc2248a9b0eb60bdc3478e7f0512166c3624ea3802600440078823124614ac78583251ef13a861b3839705ba242c4878e4f903e20ac3da82f7062a08a471f4d0d8b2617547508c4c98430e5c0098011001e208c49181df0a56157c78583251142252c16e80710062085c18a8829089218b44a38e4f1d99084e0098011001e208c49181df0a56157c785832511420b741c982cf04260c5441588431842255c71f88eb1d46224c2d48d0d07813a8e007801100260e4c41189230a563c2c19288a105ba084c18a882b1216175473cc6f90ef138fe1b383c098430e4c16e80130022003c411892303be14ac2af8f0b064a228410983151056210c16782a3005e00b43c88c21024e041c4bd81a30f0530863c8806f00da004c008800f035606d41df8099069e0d9c1a885f311d622743bf8cb10e0e053c138834a83bf0b740098011001e238439e88e5154a31dc0ef87bd8726087418a41df85ba252c49b80130022003c470882312463c742ae873d11ce2edc20c88e517e623b460a893305de247448a802f005a077c3dd8a91083a14bc29984bb01d203dc21d844107e20fa402482270652049430f861b0f7a0bdc1a783670ece23aa3dec91d122a008c0f1c1e71cf1077e16e894b126e004c008800f11c2208c4918f1d0aba3ad44ab873d11ce2edc20c88e517e623b460a8933123a245401181df0f721ef43e5841d0a5e14cc25d80f708760fc41f487c30f460d8c0f182f688330d9471f41df8e7a239c5a2891d00260044011800f03be0d3c1b3836311d61f043c68c2083bf1cf447388ed176e305417c82f70192247448a802308321e8c0ef81e300923a8a20cc91d00460fa420c8511087610fc24b8fdf00912e7e39d8b9f07853ad641189231e3a1574499894b126e004c008800f11c20b7448e8915072e1cec47388e511e22d145528bf30f6a0c5c7d780f91fce3fac7d183c3078206c46c48eb49f471cec4728bf31fd6003c008801311ce01745db8b4b154a2d141cb88f10f6a3ebc16e831701f23e8c475891d122a008c1a783631fd22a443e08c2187e230842884feb8bba10742974fe98e7623945a58aa51f3f0e5c16e8f9e9fcf003c0088013129624dc470873b11ce01745db88e516962a945a2839711e21ed47d782dd062e03e47d1879911d53e8e1cb82dd123a245401183670ee62a6c62682f716aa36542cd8fa29d471f047d88ea29e3b252c0098011001e2384295882312460b74017802d0a163c744ab83970e7623944788aa50f6a0c5c074812703560f0c1a7836711d61e646584f1d85de01bc03680130022003c2f48f1d07160e343c18787113a1e341c48347068a05247e34f1d9046248c177806f00da00bc01680130022003c7f3878d0e7623ac1c488e511e20d9c55287b507863c740d581269fcf208c49182dd005e00b40098011001e1cec47288f1154a1ed418b80e9024e06ac1e1834f06ce32c44754c79871a31e27e3c2c301321c1c1384f1d8a560b740098011001e03a4083819d062e068c1c683471139252e411892300260044007850d0aa63f344758823124614ac7858f110b1e0d9c16e80330026))) (q (q (ReplayFast.packedGroup 6 0x12e41428bf311ce2d1445083f3059e24dc6608d53124615744a14d538c32247448a802301e606b465b831b0a66131410787cb1bf639aa684c0330a86250a681c61900260044007803305d20c5c07580f71246152c0104cc180260044007856f11c21cec47887b511ce2d1430c8fae991b0ba422444b98026003c008810d11b618642b788e10e7623c43da8c8b07820b34115820d045a3de21f9c56f006601bc495802f0062155c684422d805a00c43438248821b004c008800f0ade238439d88e71762043425c822d07e630d631686488973004c008800f0ade2384645810d0c321cec47887b50782239c5d88281161508b630c80130022003c2b788e10e7623c43da8c8b0782043411582a70786239c5d8891d004632340af87c1102a3304169893704523942115c0130022003c2b788e10e762394552861900de24ac6e8889d1b52340a086c0130022003c2b788e10c321cec47887b519160f0c1e088e5154a23b460a88e7176201bc48e891500460a14086815f093e1f0c63287fb04560c6c18a81810e620ba417387a707d619340f7822d059e110c21f84b90f9508ae48e810d093e008c30c80130022003c2b788e10e7623c43da8c8b07820a141e1815f0f8221bc40a88ed182a0a9c66082d3126e08ac1fa892f888610fc25c84e4821b18640098011001e15bc470873b11e21ed464583c1050a0f0c4728aa511da3054037892b005e00c468f8c8d07e61264360844311d608ac61a8927061224bc18f82e511a2043418b4c8d80260044007856f11c2322c68f86190e7623c43da83c30782323466088f29a3f004c008800f0ade238439d88e5154a239c02e861900de24ac6e8889d0eb6340e61a88ea998324740118cc10f822054017803100de24ac184856f00660a9c1698227065a154c4a14cc1806606bc4a18553124532360098011001e15bc5b788e0991701bc495802f00623d9a4abc0af1559253e1f48aac92671ad46d44619872e255c4a18793191515be009800f002200cc2b78f85004115be009800f002201bc495802f00620c2419188d10642228401989430ab60ef4499406d8be61dfa019c94300de24ac017803106160d3c0368957072e003c008801300660b9444e8c3511d60b9c1748731123a2454011856f0eb623f447b890319e62e845a587b50e722d543b9877507860f044a782ab0ba206140d5879b0c322a4431487a309ea19c420d89328adf01bc495802f00620c2c1a7830900da255c1cb800f0022004c01982e5113a30d4475858f1e2224dc2c988930ade253c19083230f3622844688217191a17442f28bfb1276242c079882b06353236009800f0022234431084e309ea24cc7648501004115be0078011002601bc495803305ca227461a88eb0b1e3c4449b859b0b3a01b44ab8397123a2454011873911ce2394478805d16961ed43ac877316aa1dd41e183c1055606141428ab480db003c008801300de24ac01982e5113a30d4475873100da15bc2c78f11126e164c4a188930bd2340c1a78d1f11c21ce447688f115ba1ed4660838b061e1e4c64687849a3f1e4460387830c4a0eb40dc4cc18bd23302681c06f125600bc018830a99830f0c0d587930c4930d6017803112f70ddc185456f80de24ac01780130022003c018875312f623cc68184f906120c2c49d834f0eb623f44158ba10e72253c2b783230c322e8e4688b9781e60c6a4bdc06f125600bc0188fb9128601bc495802f00260044007803111fa240c43b882b17421ed439c894f0f2215bc1858c070c320d3c468831b078603cc085897a96e30fbc2884033928600cc1cb89570f2600cc1cb8c8b12ad2a9e2c786208adf0e5c4ab8791191500ce037892b005e004c008800f006215bc414882d105620c45d88b4515ba210c4788739129e0c24185832106460d3c45088d107860f0416782d1035a06bc4a186190f3600cc4a3862d0ce22dc455388f296e3247448a80230ce219b42638a910f820fdc324849f0a2100ce01980311e352a9e009800f002213e449d84210e8e1a0c46d456f80260044007856f10862e847ca8619062915c62c9875a8adf0c542b78619129d15be18b831501d201bc495891d122a00bc01680130022008c007803106160d3c1e183c10356049c39f88d111ce03cc0858b45106a21ac01084f9126e25ec4758377125e140428985151126112419a8333039e0f442b7857104f23b824bdc00f0026004401088230a02224a411c5930a251866037892b005e004c008800f00620c241908f788c2b20bc4268c548c170d8c61a41df86c60bdc04cc281078101be037894280e31314335406f80de01b41778071071202644ab800f002600440ef80210bde208c49186150c1601bc0098011001e0e2c1c6889d068a3f1c3c346158a8e00bc01681b501fe049a305c2dd001e0044009807111d60d9c411892303be00842a38ba30132255c2f7860b01d2046418b8d531062163c47886250f223e52305c3670a8e00bc01680130022003c09384f90a0206ac49b88930786164c3db88408133003c008801300e223ac1b388231246077c010854705ba247448a802f005a0e5c04c831701d2049c0d583c3108620fc40f8b4b05f21dcc5aa83a9015e1f7204cc367123a24540118829105601745db884312162a6c62682f71c7e0f0c3ba877316aa0a2424f815f0556) (ReplayFast.packedGroup 6 0x23940668b4500ba20144d185110ae21d5c1f383f107d20a2c32f8c9303ba080c4cf80470462073c0e68b3a9eef0a2c0c484c31eed347668e834f0d6a209c6d489caa06b311c2b84d1d8a1a1ad439a8827139602240438067011636a439d836711ce268c02e87570b2626dc28480e31a39404e80988e6a06714044db502d8a0a038c185500d86d20f02664c39715a9209e3cc8827138e33244e780ab014e40b4676862699af18b462e4cc9a066332436d89be9993209c4e38ee9205a02ac05386270ba20414664854f18b226aa664c62d1dd240b481986b50156029c31385d1020a26bc664855d2019332641389c71dd240b405580a70c4e17444cd8cd70e79209e0828551135e15144d9855f1336156c4d590330d6a02ac053902d0c4e174441389bf07ea30d466488a2a06740b43b1503198aa26aa817c6350d3940ae05580a72056188a816c5a90b9540ae2f28c1f136540a60e181eea04f0a141e050258f1a1d9a811c6cb0f7d40860d683c2a03f052c1a5501d8d6e192a80dc35d05f140662cb8756a02f164c47388e500ba21ac5a587570ae61a443b850158112021c0458593137617a44db501380ba40462c98756805b00b41e1500f99e62db2806c9ab08420fd4297864917622202805c5450209401e1728e749dd326cc2f78ee89ca311244148ad498af379c1154c4f825a04ac05d8106983f02ac0528c4f0e6e23945f98c1f18ae26ac29784170cf2118a627c73711ca2c445a589bb010e022404585d5136e029c2e880ab0c4616944d785a91396163c2ee85df12b6026c48d8737159a239c1f38b4500ba313c28987570eb6058424e828b0f822a4437c867305661dca60fc9bf1376041439b80ab014e23945a587991396394460f86229ca3239c02e8b450a5602ac052809b1236022c2c785cb0eae169435a86b7135e270c28985111ca20f9c1fa86eb1356401c22e500988c63d342325007886a0f843554c3d83d630f449f50059456355c512500384da1ac27fdc309060a05d47fd5001860a3ffe1b9837500f13ff618483050cb619740ba84b11ff70a7c03c4ff987561c243c34ff784d60d1416486ac9feb0c8419180509fe712cc0bc8078908b059c0a742b790d615cc2ba8775098606240588155056e1f143e78a910fde1e9c422813705d611227f8cfed0b7e2b845d78fef86f21d926ecc5790ae606240ac8dd89fdb1d9c3b1837b175d3fa636b837f0ecd3f9e453881f1fbf3ce43264fd189ea153c3104aab8d822aaa7e6c77316aa00c41558a908ca300ac01486509f93323417387a69f8f019446486c49f73190c79c4fb381b203840a74fab9336005c00c801511a13e8e16e8fc89f2b0b7418a43e388ca0f8c23040e5817e03927c2cc8514392c3e18480bf1151003e0078b0e9ec3003c7b04f15801e3c52001c00f00053dbe0078f6e9b43003c6d04c0b801e302a736c00f1cd9010e00780429b8f003c6e34403801e100a6e0c00f1b8137360078dcc811f003c0474dbb801e36ea046c00f0119010600780408123003c0484045801e0112577c00f15dd2f760078bdc95c3003c5704c89801e32226d1c00f1b4522a600788a89877003c61d4c33801e30ca5d7c00f175d2afe0078abe95f7003c57d4b05801e2c1203cc00f00f12aee0078aba8daf003c36b4abd801e2af27bdc73b11ca0b746fa4cbb8156029c65d440f8962103a7bcc5d50ee13d9e3178a8a9ebf239c5d88c349ea3155c0934f1d8946122278dc5b90f7d3c464858ba11f293c2e147826e969b17545a64eed8dc61d92770c16d029d3b2616e8b769d6b0c1c185832104113a8e3c687628ebf0d9c3af4ac187ee0fbc5604e7f8e6202cc3b887730cd619b41e681cd05663eca728c8e711da23945a2805d15ba2d2c3ab875b0ee605841458511093a1f1c46386c51f2e1cc4187866c9c1b06e43134dfb964e109423a87d09a3f18b46458ba31a12347a6a9c533098a14c25d1cb0b11f62e8a68fce25152208bc14287c09a130854730866c9a0703c42988185022133060d58626991707a45d1c1e115592dfe28a81eb16fe0fbc17d82ff0e620b8c7d6864b0f4e0a2c3e14b7f83ca0b8417d4b5d81e604424a3c68312752476066891c92871a1458d47118e22189a48ec3f516ba247249dc55b0e8d24de1b181ed05fd24ae07885d70a61249e21083f51d6d12e602384b892470dac2cc875a923f176c3ba491d83d63bb43988b0c922b0b34394461987d618c4326456f8baa14c225ec4bd09c912e620d843e87e715443c8874a854f18b4336422d87362ad2115c5d50ee904363c5878280df18dc31c87a680671c1c2fc87868063060c0c28774805f1e1c38a8782805b0174420402385c61122008c2b30021004e0e681c305ed004615383c0801f247c01780130022003c018806f125615bc470802d128e0c2c1a78023124e3f4435a8b7f1b5223aa011c013001e0044037892b005e00c4185834f0c3215bc470891d122a008c39f88ed11ca23c456e8aa50f6a0f041e182d1059e085c18a8731063619c433681811a3e08ac263815f093e2ad2016c0130022003c2b788e10c3201bc495802d00621cec47288f1154a1ed464583c1059a043446d8d09127600cc343822d049e083418f8ba2806718640098011001e15bc47080330e7623c43da8c8b0786043446d8d09127623945528d030782)) (q (ReplayFast.packedGroup 6 0x267e7af873693372f4418c495b85ba2b5248dcd150ee5209e7b28f4d08c5172e1fb8acc85070a1414583c8820b0a0c16940ab87361dd2053c6b70c5e325c32580a5869e0774182406b872e01aa045c90b17ee14c2035c773121618b480740679376041480b8067135e01ac4d5854f014a029c0558623011633ba04dc6b515b5022e3c98104810f057c1e1406b810e271c41389cb00d6269c0458b9b1b9d022e03589a705ca0e3404389c7104e272c1ab809b1236022c4d98da90e760a1447388e500ba20d45528b63066a2b5424f81590f521fdc5cf817f0361022e03589a7010e271c0528067135e02ac053852b0a7a270c31185cb139d021e03389af18da04143c880a7014a02ac03389af0aa2188c04580870a5613ec30245cb8ba2375a035c067135e256c2a9899b020a01ac4e78791138e34bc2e5495b80d6273c2e581050f22256c4e3406b814e02940558067135e267c4e385510c4617440358c611a3226ca441c8831215318603384f9135d307e1b38cce933f01ac474495b820a307c805406b820a402c0358d3c9123232c632406b80ce26bc375806a8b97019c4d789b30a7a270a035c08b00d613ec27f84fd09122c04448410580ce26bc082853d136602ac05380a50c4e15444e3854f135604ee2e88c58814b019c4d785a50b9502263ba818d0a61019e41389cb027602942ae89ab00ce239c02e8875168a02ec044487586d602a62ce875a8113019c09d80a50a8e26cc05489cf0112256c43a406780ce31824adc95b013623945a58b8f206e1f2a43ac13b00ce271c04488271396042404d891b0fe63194095c1b106d21cec6d488f1050a1ed41e440bb8b360fc428840a58152273c03389c70156029c60f8d4b0c4617445fd806716d2271a033c0a9139e0e5c03340898152273c1cd8067138e31ec5c94067814e04ec2af80a5104e272c28680a9139e21d405586230ba2019c191812b01d21dd4485890917ee3954435805d1975019e0448087011639f40338325133e3a845fd4067814e0294033812d025602ec0734cbb814e21d4055813b0abe188c2e880a9104e272c0448087011617941db89b70b2615c45b18575069e269c649c12f068d31ee05489cf02760224043808b0bbe176c4d98d4b136e151c81540a98f2602a24e1c0ab014e26cc6a585ef0c4526fe2b9875708ce1ad435540a998f626fc09d81050aba26ac2af89c7104e272c64980a8937f209c4e580ab014e163c80a8626815302a4055872b0d6a091c4df86c90caa270c5b58b4500ba2364289875d01860bcc1a78d54992704ec082855d13563ba4210855f138e1bac6938b4898f73ba409d81050abe271c2ae89ab015602a439686eb1a4e268e2108b48827731ec6308cd1139e04ec08289a31336209c4e580ab014e0224043808b10ea156c3138cbb1356174480a89b71bc22d1402e85130a2215c43ab83e707ea0d3c35a89bf0cb21d146694c7b827602ac0538c7b0ba2189c43a8827139604ec473805d18f6174405580a70c4e163c4d18b45133614444728bf301e614cc1e6851301960414295850d0136246c2b484370eb61d5c24e828b00ca324c42b82e71a473e5c1fd4c7b91ca2fcc63d89a299a304ec08289a3133602ac05480a71a46189c2e88e7f0ee21bac3968cd11346266c2ad86770d0a26ac4df899f124e1084601885a9cff268c05580a70276348c31385d1020a242c5fb8ba118c2156c8184d2390ea271c5b4850d027604144d1852b10ea15a441389cb18c2163c4ad80ab0152026c48d88e711da2d1402e8add0a2614443ab86b50e5e1cac69186eb1cfe112209dc13b202d227e066836705ba2b1c664413b904e272c09d859b0b2616744d1899b12b6026c48d873b11ce23945528bf301e614cc6a9889f06d231943e18f3d207b1cc42128fc8a0770e9c3b9489f8e7623945f980f31aa632dc41389cb1b521cec47887b511ca2d2c04d891b20760a1403287c1113e40f42f181ad072a2e7a81ec95b01360e5c7e683c2a077256c04d83c107260e5c1ca90398f56227c2f14f77819a0bfa078c0f10bbe14c2738c4c91ce12e3e5f98b4b171d064e0fe830a82773ddc4d1899b104e272c04d891b0f361e4c4e389cf0e7a335447388e511e2031c0658b4500ba2d2c288875b0eae2d8c24e828b0f521f043f7813b0326256c04d8f0d152240de1cc86f90ee5064e07885df00620e6c0c950338a0e10327bbcf7720171e4c4e74f779346175480589bf1eee405e3cd89c69eef256c04d891b1eed402e41389cb1346029c2b585cb015614ac04580870eda181431185d50a1a1e6c4e385690e7a19e44739017168a270c28886c907ce19624d1c9b31346271c3cd900a9827242c484887700ba14443ab83e7182534765e288229347268c4df89b3104e272c4ad809b0112021c48d808b1a3a17442f785e5139e26dc2c98f778e76335447388e5168a2d2c288877107de0ada68ecd4b1366209c4e580ab014e0224043808b0c46150c4d583f50e7e239c5a29037136e164c28849a39336352c4d988271396256c05580a701360224043891b0116268c2a186230ba217bc2f289cf136e164c39d8cd511ce23940658b4500ba21ac5a585110ae21d5c2ba85730ee21dd42478f76934726ac4cd80870112022c68e89b3134640ca81bc5011365268e41389cb0b261cec66a88e711da) (ReplayFast.packedGroup 6 0x13f401084fb215a0dec0bc816b02e229641a6875903ae1ad432f865b14a2146c3c987810e2e18aa856c02117ba01e485681fb052229540ed834d041a372431a8d650cd9334e27c84ff09fa008427d807500ee371c0ee81d703fa42bc6698a08a1670c2c7ca8a08a16301cc13090af868a0d2c1d6814ea15b09b435690030e0e1222855c2dd11b1428e3fb81b0a1430d3c6874dc586f60de403c49af88d22ad238ec07900063712036c4f900da296c27d8a4f21461cec4728b4b11da2b7447388bd00ba26c44bc893909fe42a452c89af069e3b841a58345033e0e2c0a788450ee62d543ba81510dd6174476585db0e3a295431786b718a61bd42cb856d0f961a7c13e8c648e3b1ab4850871c935f26c44bc8939192e1d643ad8a550d6a1b0c36085990d5a319437587730ee206442ec89aea15313e47f88a5080db13e40368a59214b1e2c6c3d0a718760de4577406da1461cec473805d09f213fc27e802109f601b438187051e16005c3ac83ad1b0d01b60368a550d5a1b34580848909ae1dfc3c98a5080db325c1a7834b068a29440cf83ab0f2601b400b50a38e76239c45e84f909fe13f4010825104ce09b452a862f2146296c8528a590d6e1a7452886eb0f261e043bf83ad0be6005a853c78b1fd9429627c84ff09fa00841368a550c5e1cec4728b3b05ba282427c84ff09fa00841308aef2146296c1bb87670f1a2942683c3051a0e0c2a851c4f909fe13f4010826d14aa1cec4728b4b11ce22f4376876d09f213fc27e802104da295431782510d3a1dc435b8ecb14b23fc63cc8ff0917718bc64b86b71175428627c84ff09fa0084136851d214218b439b88e711da23942248add16960a9c1878772a14318b437586ad0d6a1b2c52c87371966239c0ee805d08921d641a782f10616282284fc4211ad1409e145902681330a1c04c420f85ce083c7cd4ff38d561ac416186ff1d25019e0338ff29feb019c7fa4ffb80ce3fea800c06720013fc60338ff09fdb019c7f64ffd80ce3ff2007c067001d3d860338f608007019c0014f6f80ce3dba6d0c0671b41302e0338c0a9cdb019c7364dc780ce371a201c067080537060338dc09b9b019c6e64dbb80ce36ea00bc067002d005603380148033019c00c4aef80ce2bba5eec06717b92b860338ae09913019c6444da380ce368a6b6c0671ad930ee0338c3a9867019c6194baf80ce2eba55fc067157d2bee0338afa960b019c582405180ce0142029c06700a52bfe0338afe80f3019c03c4abb80ce2aea36bc0670dad2af60338abc9dc30d2c7708344a13b006c0eb834b1dc3067c77045b183da2c2c14582f68b5b019c2d885ad00f13dae0b88f6aa1370b7c545501d8c5e407284cc7931b35425e0338f610eca425614e830a9d23019c00c8e909af7019c2fc85fb1af5424e03382031e7e19742588ffaa1232c445528ca1211f1cc418c508d872e0c5a845c0670bde366c3bf83ad15fe14ec2828100a1131e6c564508796d208aa7ffc0671ffd1f5e3eb87f48e23019c36b86ac8e1f1c3c3884e9380ce00647494da584060c225dec4f90a0a038a456c1a71b49201e5de8b3c8773085c31681eb0c9a228c4568aa5100e209418a822f07720bda59ccb390a6542163168b42a107019c2db85bb00f1420673f87c2a0ff33d4153507d8d621aac161826ea0f7019c00b80150032227283cc38d1a6541de160826ea0eb019c2d985b51ec236827f4c0671fd21d8a839c0670db63264605507189aa0f84244506f803e120c138471d8c4a1c74311506d82860d2a835c2650d5940a610b9028a0d339fc2244fd58aee15cc0c58fd4a0cf17cc832c7030efd418e343872ea0c308341534fb785ca3eda82fc6b509c61c92413c8270487019c1218050a0bb1334752505b81e6274a82cc3a105ca0c7282bc75720ab2f845fd50538e4e414614682daa09f02e409b504d953a2f847d34d6f87ea35ba825c3a12093112448487789a27344c62941d183a2096a823d043142d41162ef8775031a14da821c6ed142141063f28fa6a07f1bb4035503187ea40b62108d6ea0571a0c2ad845aa02f0b945015015984a1d5a807ca2303d627b2805c1a3075d3f2603985ce9f8331345074f1580ce005478a4f639486164c52e4f5f87de34ca7a6cd690e66109c21288311a653cbe2fe87070efd3c964ff8a3b0e9e279a563cac715a93c8e033801700320054475446188c2118c25484129e430b1c021c06700853c2e35b86fd14a90d6617783589dd313e48164cb985ba32e2653c6bb194d1726033816900f117162e280750b9139fe3988fc8991700a46454ac180522b0272ac03d1ec50d663b683589c4b00ec7124de185be3c9242fc63510bd09fe01e8f2083a709fc0e94d5583ae3c2a060c0c11e452eee0338bba8087005c0214d4b8e7e0d3c4738bb71ac534f631b8aac9a5f0b9446c4d2787423742688c01b03fa22a2677c3671a1d334e1a78ec8818b031417d4cd18d7e1af455a4bb9980a15921f2c3e509112e1e0238b871771333e06f8cbb863e0c2263ec35d0eb131ee1cb8f9498db3f0445c4c6180ba2a6a5e8c1d7041120ee1bb876886e320ec1b849cf84da1ab24e5cb450a21271e1c68c7c85530f0c1e482a905a5270e16e831893770da43ac49b38c66070c32549af8f9626ae37c877305660a9a1afc35f1e5d269e39b8d1111cd))))) (q (q (q (ReplayFast.packedGroup 6 0x436a5edca7b14ea2a047198bdb132543ce47290f1969638cc53550ef8e6e2ba44cb4eaf9c163abc7048b431d1143763c98620a1b7436c87286790bf21c0c28090dca1d743ac50b50db803e0e1486d90e49d5f1dcc48588a71742193475750db8bf21c0c86d50ed968629e2875ca83140229e4874c1eb16851e7616d879d0e553e161908f84a1cf29dc4ff8a1507730b741dc4e0b8c5a382a872c097012a0eda871c62f168543862c6833f0ed1437e16e8aa8a1bb007c20684a3095210cc27050db89f6104c20884a9088a1382793c44f0952103224bc4971d2d05d60a181750695385e7938b3b074e385a86cca97062936ee03c847f1b75435e35686cd1b4641b67ff906ca1ab068c0ce834ca1a70b141db50d1884210ec430884aa19f07ac11845418a820a9a866c21521971bc433650bb802e42ea776c37d1dd94326395872505720a3433d82da984713d461150938cf6424a863c2ed167543160fb85389bfb04c46fe50c38f163772633c70518cd25be066896ea1830d9c1e150bda17242f285fc2bd0e553bfe3b18e271dfd42f60d384df059242ee00a801911bd42e626f81a70592005a08bc1af022d42de396872505320b6a85ac7fb0f8542ce243907ca16305c40dc4bad8032005400b80208227011c39f8bad02252e060238b809fbb07f4184461f80aa04a4092861f0ac53ec638082d70e511bd637a8fdc9dcb3ec47724e1f8dda387a857c5930aed42a6390871905413abe39d8a7492af0e5c332863712ad38fe1b3884311fa242c71f83c3153631341428fcd02be3aba6cfc3791b3d40962dc9024a13b1e346cd4ddd9876389c6ee4de38aaa1a0c6a84ddd8eca1d8c2e08f6092af0d9c16e877312162424487881f105601743da8315062e313454d81df05f2004c0b1849f12ad334e0fb865c92bf0e444af47af8dda1ebc292495f89f2378c528895f0eea174466984f900da295c3cd87470e3638cc3108a550b76368a669c4f912be377452c835714a2378c0368a5705ca1dcc375879b0e8e19dc7198a5314aa18b4356884904a2334a69eceab0665257e27c84fb1bba2964484895f06ae13fc27e802103820b9452785990b2e242441a805d121626c44bc8939066a212475481351a793e160fa83049bbb13e40368a571bba282452887970b72396e3b387631c4f1b847b04de389f201b47138a569bbb13e40368a571bc63774713c55114a1378e3cb8a509bbb0b7c27c806d14ae1d1c33b868514a6378c4f949339f0a27ca28fc1fd0cbd01b639b88f10f6a23945a588e700ba13e44998a5b0a3e29640368a1d09f6293c4d889791272375e1ab839116c63e9c1e183c10b2e166481387c11f99352e3328448926724cc3c984f914a124ce27c8a5109f2147c52c806d143a0d5c49984f900da287427f84fd0042352c52a8dc985ca3c026a5c6fd0efe1ab42f985f504d309a400b471d8b723a8a28fc4f909f601b450e871d0dc22ebc2e1851f14123d843b38eff0f16374c6eb8a5a8a3f13e428f8a5300da377450e4cd3906e0cca38ec4f90a3e294c0368a1d09fe13f4010871d15de148455c8ddd14112ae60fc837d06151c7627c87630f32294228fc4f900da287427f84fd0042147c0fe8a0903ba07ec577871d1a961da238ec1fd1572282228fc4f900da287428d8a0905be1c7428f86d11e02295228fc7690a3e197a38ec4f900da287428d8a090e3a2ae63688e2714a91c7627c806d143a146c504871d02f20d3c16f84ff09fa008455c81db04a2334c52d8ea314a1334e1c887391cb60cca38ec4f90a3628240368a1d09fe13f4010871d0522076c55cc20d0e7e2394552838d1f29146e28d837d06fe1c7228dc30b215e1484001876880db13e427d8a4f136225e449c873b11ce239402e8bb7169601b45298ab914b642741a7851b07160cf43b98b550eea42a437585db14b21d643ad86b5093e16643568a550d7e1bd455a451b8e76239c5db88e5169613e40368a531572296c84e834f11da2b7402e84ff09fa00844d889390a3605441bd816b14b20d343ac875b04da075c35a849f14aa196c35f867b0f8227cc376852510be38cc3b8821504fd146e39d88e7176e23945a584f900da294c55c909d069e13ec02e84ff09fa0084858834d2152053c6e48a59032a1d6c2c78a510a3607740fe8d0f1411146e5ee8b050cbe334c28d90ad8e3e189284ec4f914b613fc27e802109f6427485683452163075c1308dc6a15b0e2c858834b033e053a84ec4f914b613fc27e802100e642b41c587750ba23b2c7f8908314b242c41a5819f02ce42740ee81fd19de282284ec1db058a427400b50b184da38cc52a50ad89f213fc27e8021068a0d1c133826d03ae05b409e816714aa005c5288e3d213b13b46694e3d8ba232b2669c6230c4e146c32f87190cb92ae627c806d14a613fc27e802109f6334c55c90b100f238f41a2834704ce04f400b87030f0e17cc5284e3d89f201b45298cd309f613fc27e8021157242c403c873b11ce2edc472838b1c7a07740fe909d1412429c687836714b138f655284f909fe13f401090ad04da29548578a0905ba38f2857c0e1061542b61a581db02d208348594ab989f201b45298cd30e76239455288e7176e13fc27e8021069e3ffc50490ad07160cf46878ab91f2942b61a784f900da294c669873b11da2b74473805d09fe) (q (ReplayFast.packedGroup 6 0x75c13490850bd6464a842c6eb210a29c48cac3870616030c8ca8a27182e286a8caca9d07224554485518f86ba0ce28bdc2690d59448e13186b0a21f005c47150ed827e051c03c8e450119405e1c68aa89d1f0b7480b479d87ce448c27d85091856104c2088415070a01d403b84530d0e1e743b187690f320d3c747858d0ba229c48878bfb12162e8439b917a9d1f04bc0a68093011a09cc7478223221e076c0ee90ed22f7085c4fe50ed9c1643b45a1918ca21f29b439b88ed15ba1494535479d80ee01d43ce85d1221d1e762c6814d012a024c0ca870b0c461e72747ca2b15061cf4172838d1d1d443e887918f14ea29ec4fe8a8122f6264a8c7d18f221f382c53c8a2b150a2f1c887511ba2362a0a8c8c7750ee21bb48c4518f8e6e239c4728bb1169646443ba8ee78742463a4aec12d12ba3b9c094519388a611443105191945238ac53e518f9446264c512518d8722288a8c5c391145146261c88a24a2470ed41f384fb005e30ac20885e9192a1a1c8918eaca30f07ac50a51858b5e30aa4c7c5f90bf6263a8c1c5e90f2618848acc5a518553ab6514838d1d59448e5358a690d6e264c56b88ed22461cdc51350e383d6438a452d1590eb6314c45251818bce13828bfc2c1057a0a828bec3ab0bf2006288fd03f13f943b6705911f21d945ee5f78d56a2f30eac1d680190bf21c0c2704e4d9c9a294a8bbc73911ca2d2c3b990431c6645d686f89faa22b285c16e9114a29b450c39b88ed11ca30545a5914ca2e7296450a895b13cd36c62fc87071b6145c637e86aca2bf457c615516f957e0de4736516d84ca15fc358516ba00644da8b4c57b0efa1aaa8b3c5ab00f10ed628383b4a2cb291c7198a4c90f729245138a7b1426144431a82df10f5458e0bb817906150ed627d83b4a2c3287407989d4956f0b243bf43b5956e0ed48afc679186145765668a1aa10b39ec5118a27201e4212756ca2915023ab44ff515996c6288a8aac82b17421ce45138c8513f942fe16490be956f13ec55b4d7b824e0c9a4c7cf231af6006400b8015131d44b639b88e700ba1d6c5374ab7956e0ed2788ca45159a29d255bc507185516165258acd15010ed627d9159156e0e2c2c2912d0a120ed433e83ff1e210ed689681a7076a456488b8585156e0e2c8a386ab09be006433b9154a25b0ed48ac912d22ae3b3633c91468b0b0ed4766877d0b0a1aaa766d12d075a0ed48ac91170cae2adc1c583e70a0e14248ab88f3012211fc8a38ecd0d023a444508aa9182e0b740618e7d22b73ffc185515989f644b41da8ab707160e14886850922ae4564355877d09be00642e884110d0644ca8acc2c91512023a8abc58d06861ac28aac0151e21454e284808ca2a3451c206807720f942ae16486aa876b13ec1da4f1191be174478843b5876a19dc8554cf599ea38ca855cab7076a44b489090aaa26723845c988dea20b1cdc88288e49e233c443ba50ab8cae42ac89983b6a24f237c01088dd1c3e236a855d133075642ac2fc9126a29f006479a50ab875644cc1f38509224a44ac2c680191d220cfc47988dd0e6e239c60b80c3061642ac73e4b2d950628f45008a5b13d2108439d8047165945367198eb7946e27ec52a8eb713c5452e3498332a29329f46ab89fea00b40144f6514789460f742065145944e284c16f83349d6f108475b5143950629ec51c8a57228338cc2108cf510bd44fe0008920a27b287489dca1913da44e61de89d4a26f141c89ac50911c544ce04a8d7122193a3e74788e699cb0b7c6725131944e29ec50982df225f18d46f38e32966b2cd4496512d956e141c2849121011a0eba1dac4fb076944a63768778a24b35c41ee8090a01f403c50150e1914e33cc32490f899ef29f450a8a5913ce1bb44ad8cf70ef125ae18f8306876b0ed41c2896b21c21d8c3bd9125221a0eda4b5d125156e25aa574c2db0e55263e46e88c50e6e2ba44c9496b870a44341f3912b00320054791841111ba231435b898f15ae23b439b86831d210ed655b9125070a44341da8385225625ac894512b8a0e14240485129a1fa1634893c0190bd23cd24b5c019002a25ac2095125956e4482891c8ff1f4d44862838509011d105622884a90829447e5a19118870f01d403b8386888b11141ed8410a2170d9c5074d7594f2285c5008bc71ae9436e1b38da8956f13ec86d801f22162adc32b911d002e05240d3858d1ae211fc33c840ca23b0b14889c26703b53abe1d583ad002d2ade88590db003e0f9c1c284111d5e1a0c0d380170756099c5dd838b20062adc889511ba1de2a12757d003071643842c681490686005c5dd83ab03b607743418eaea23327e453991119c6633d46ab510ba1b6442c33c9110a22f0b2416086aca22b28045548a82a223436c8858451003e104c1c2910d00ea44441d84eaf9c1644545a18eaea22b2f6c54151139c161744757864d11462b5c5a588ed0eea1cf45414eaf9d5e29e2888c01b029a163400b82bd05921dec395510f85ca2412885c01f0822103432b84a3221644360d3819f0b19442e00b8bbb0582076a884c07304e5441e73d8a20a20b2d2c71947a194b61e8451e4bd785be2f5a881c097012a0eba880c6350cd943fe10b89f6a1fb17e42c650fb914e33cc87c90f79c1643da87cca7314a628d4210885ea1ef19344c98a1121eb07ac4fd50db89f6) (ReplayFast.packedGroup 6 0x295471e8a5a965b2cb41cb914c9acf015428084fb0a12039c219858d09c2052488981bb041a041c0938501165a47a475b8738968f09b41a648a99ffe359c8ad41e989f607a23d0c397223107a68af81e908a6104428087a10cee158a3d0c1e908a6104432b85090f421d142af88a88f430ed401991250a0214240f484530822103403a865700ee3c9c1f3867b224e11443d088e111b6008446e8b4711bd1e86280856922d647b430787a0a2d70c2c09083049b872a045428a5914fa28ec5a3c7370c6a2d1a307c5e70c1e370a3d0c5010b1a0d040ed820d0f4247a439b88ed11ca2b745528525146e27ec52a8f9b08421cc46505127a3da142480191df0d622384479809122d6174460b858d01860d0418541e9a24e10443419127006610441da912503d21a1c8dc850123c132ae6558992a3c31424209848d11c620ec80183e723d629a26e1c0172226370c15d872aa3730ed401981e9237247827f9ca69168629b20f4d12708261234019883b082a10441da91250a120f9c28091ed0d0e43740f48ff323d7446c70591eb23de47c439b88e711da23945a191a517622b745a58bf3171e452401489930c923b8c4e086c3175247ce4d58ab4a3e327cc81f8a54a3df27c481f8a46a3d70e5c5ed4ff39c1625144de8a7513f229e44628a5314e647ac70481c10e6e23b45d98a8b15ba177c05990cd1caa217a0f4c56b0d1a400c7f988e111e6231401a883d111a23ac010862d159a1cdc5a1859d11ce23b447288ef03d21f0c032844915ba2fcc4348dfb1cfd47b60a485eb0b1947ae53a8c171489449e33b9126a3cb448413851db921633cc2925113a226005a8b5c6ab23361bac7488bb32175449e01983b5224a478c893916b14e229b439b88e5169631d4535512780660ed489285090cae19e4206807523c612a403b867b07ce14048f291db0ba2179c2f59127002e099c2c3834ca3b7140431181ab23d6030c8ed91cb23d21cdc60b88ed13e22b746ab51eb86160d3c8e591e91f26479a8f4c3972285479e53d8397173d47962848dbb12fe466c80186eb0dfe18848e08e91176a237a8f1c679081a12a486e91b900660ed48f0d137005e17e42c38af91e6943762f490dca3bf1bf46dd51dd811a3cd28edca7b182e291a892c4a3070a3ffc32b8345068e456c0a585c904ca098489251d994460ee44f65005921633cc80251d79056328a8eacea11811474e5b689eaa2bb32744f550178a12149a019c4fb00651e765528c9c806700cc3ce8fa98d0610424e5d15114dd1e7633b80328a4f0c2c182832301c514663c88fa880671e7401985270b5e30c4340858f0cae0f9c28c8a2713fa292464e89cb1051146655f85af0b1e457439b85191d1e2b3480b89f08a330df418580c311ce23945a28aa50a321ec664e89f08a4f00cc2c7879d0cae19e433d8c310a4e1ec451389fd1502471e5b188fd236b20ac64e47e58fca2d8a3d8c58f0f6130e661c8b628f6316943d85193886214ea3d8c73711ce01743d88a6e934728cc5288a6b0c6a268a3d8c7b1061645463ad814786ae0d9c5014033806645443ce8679028e2a0c28091c6828f00cc8a891d30f7e051a8a8c79d0066051c33d87630ed21e644bf84a32325051e019879d22a219e433d91b5028d472673d91c90e7146d627c91cb238e38b639c88ed15ba40148da8e2d0e6d33b62108cec828f14040a351b5944a3a9c4fd4ceda36a1cf20a3c79d0cf200cc8a891d522a21e7433d80330cf209cc0a3814d944e29ec4fe82e51aae18d473a4147806645443ce86790cf609cc0a3914719da1634284814c84e728ac53f8a0105ca085c31a82730fe147568e991c71505474e538873711ca2d2c8e1ca6b0dda470a5a3c6ed168e2f9a8e8c3911431473e0af83c8a39b397c3b84147a2a200cc3ce86570cf219ec27d8146a397280410b87a0a3932d1c8024eb791da305456e85251d6d1e865418a7f0e6e18d4476827395ba1e820a3c0951ae21404049840d00ee09cc11181db011a051c2c685d10bd629c48e3873711da239456e8b4b130e40120cec1a50339471e51383a1228506760ce858ca2a313ec8a851c5a1921ab28e1ca9d1441465638a87170c4d45463ce867b0cf200cc32b83e7228e10348a886ab0d6225fc25486eb0dfe09a48e08a71232a441a8e0c5eb0b1a065431351bf84d2076a8ded07b130e42ea8ddc3390666062409c4e2f97ce28ca354ca211c5e2832019d1b900650abe19c8335055e096a09fc6a904c6163409f8078a37317ec1da802e806713ec01951b7966624a28dac8ed23672b7465051b1865204926e5c83505ca372a8d7c42119412bd650e838d126500ce1da803308a317a4017414d829a01d40b3840d08a6114431140338f3a0ed457a80331e6a1c248bd912095eb14042848af5005d46b607c8e5495eb0f9c33c867b081a01d402a85630ba206ec0838af5144e29ec51c8a57084218d41728d6895eb1cdc4728bf32356305c0618a51024e2bd28d5ca3f18aa28b28d4c0cd182d469e85a81eea34b305c0b18acca347382c8d0c2e50891467e07b8e54a0b7416c504519d865a254a8cdc6ab05861ac28ccca9d144546165258a151542279a842c1f303b51e763ce9085230a465e27d8e37070a25fa8c9cf61220d42163ce83e709f630ac2098411070a01dc34386ab0d6225fc83e86fd0dfe))) (q (ReplayFast.packedGroup 6 0x10bc8bb8452890345d45084453840e0a5448390450292114a217c48109c210bc81951878a12237a899d117034e3562893c50911c144561c5913297ff2ffc3b950d5828646e2668d16708af189c22b8624897b00cc33d8cd1097a47dc7ce90bb21aa47dc7ce90bb029244545a39126a22b0e2c88a51278cbe41164839187040d12f66688f9d23ee19e433d8033097a356482290d58cbe07f479a5045a3ee3e746ac865f0292077448386b1208a11fc1038079168e05d427d90d50332449c8d9504585360d2a6acc0151d2112f666886790cf600cc6ac865f040a07f428084bd1e6b141c8a944bd9f3a47dc00c8015175a223445088db006a108439b88e711da23945a28c1516962fcc78684fb208a47e447986eb0df23b9479a86ab1b761eac8b3858b06ea21c425e8441008e3eac0db80db02f535666ac8cd0969f0e2c3758b4ea3f71bac72251f991da2b744574f9d8e023e728b3c5a722cd356633d80330e6e23945a58d58a3ef121437f86aa9ab3197c4838d590d593b561b68ed4a3eb1afc55651eb94220e5c8ba4cd189f633427e4c0771f9147a64fb8d5714d545de1c5917696072c0c86451d5a3ce27f45408a7b14261bb48ea51e7872e1ce44728ba11696479a8e5c34706960b0413851b3949227f451c8a1313ca0b7410b8b86931f27ec10b898e99a3142433c867b0a0233448e580332366197c28381fd11c146ce33d867920670e5c8828a3714aa27ec210873d155223b439891b299a3472c8f4894d131a27145248a39150229ec509914314ae0e6c1cc9033084223f45fc887519a22a6a8f4c73911ca2d2c5d091e711da2b748a48bfb0ede44948568c0d18ea00ec4e08a371422255c5f351e78ee6410c71991e3938226244a48e3f14f947068e091e193fe2a0486f8a14a38344548e089fd14f6284c7508e32a38345dc88a51b985360e228d8c8d511c2437c4505197840a197a819cba120661ce42108a38a06733cc5d0873920662a0a8c3c29b069140ce42f8a7a806700cc25784fb2066141c209518386ce284a8c0c2910ec9457e1c88f44a29b289463a8a2aa24f01548d8512593e6295488fc217220144663ad8584a1eb3ffc293503389f600cc2578679206543a610b89f0a1c7313450850e194f62b3452350ada20219cc2108a369fe713b48c04fbb8dfa2a227d4c6350ce13dce14886b095f31e3c57c4eb7943232744f74e3da23e29d270fca0114561e7639b879d11c92bc61bc8af09c071cdc473805d189a28324e5c8e700ba272a676cced004100ce28380329b871e6c8e0495381c6254a5dace0b21c12e7e2f385eb00312cb6596898b14212cb64c58e0313f52be62fc85fb0f021c1400c49a39aae27ca4cdca35213e294a4c7ca3713f62e044f148d1a15a188a32bc49f0eb1161e1c68a228977281c0f589f088ab0d9c678445380320884165444596da27e220ac78f18850ed652a8cb913c50c3e35b8a6a85e329ec5398a1113f607ac76441bb808e03cc4cd4033837613ec7d4803283d329e450083b9142d06ee33b8032833b280451e8a5b077a27a2019c5090a0213ec01981e907ce0c3c2098411082a0e14222807500ee1234229845501ce0bc43b18769069e32548cb86871fe21c54705820b21d60ed40e08a6d0e6e239c47288ef17622fcc5d581bb029206742c685d11ee626e4093913f0f4247bc8f88b430c92469460b8ee30a5e14c414480af084a2ab20ddc4fb14da142407381bb1c1643ac50684fb0a021cdc4768add11ce2d1447284bb09c238f407481270f4247bc7648aa103d6274225dd113041a1e84764852521e90ed647088d5118a228487188dc85e313ec187841108a60e1420a850900660ed425d82f120061aac4bf88e111c6237c3758bb50c410bc61da8033061e13ec209807703d21044343820b08a601d42228385082a0f9c70585871c3e382c5348ff30c1e43dc4518b3b14d628341788caa8c1f461c4ff458789f61044343850907ce238446a88c521d2228225dc4fb0822114c209807700ea105428483e7230600bc8ef88e30b0e2be44c744519bf2239a189c76f1c7d0c3e27d831308a6451c280850903d20f9c18788e111aa236c41e888d0042108439e88e711da239416e8c1515ba2fcc46c843b18aa326c46e84bb0d561bac7dd430f806607a432b831308a613ec79391470a02158c7f8843323da103403b8075076a400c33d860f0a0213ec2b184511b8647b41c48d852226460437587150c4e06ac8e591e90e6e239c47688e515ba2d2c3b988d122020c3c46c48d194220d9c8f343138cae142428084fb03d20f9c33c840d228e01d40738b2d13463adc470803f11e6235446d804111d60084210873d05ba239c47688e5168a236456e8bf31542237464d88d10d56049c37581ab0ce60d9c1898b9e9d6f00cc27d9147081a12a403b80750a0210cc0f483b51c3f0e248f683471b0a161c88986210e2a46026b3c8bd0d39268e28488e30a0213ec33c91470066400c6b38a7114da29ac37689a29acf13ec8f14b2d80663fc427d81e90a1219e4206807501ce0f9c59688e1007e23cc46a8041011a305c06681bb024e2342596c50109f600cc3b181e90a1219e4206807501ce12a48a3865707ce400c64a867b0e2a01546b385d11ee62cb409380e91c7a239439c8a3914ae2a0c70f8a7a9c7b17445a58bf30a62) (q (ReplayFast.packedGroup 6 0x23ee81388faa2df1cdc47388e5169629f44fd84fb22dd46c64728aa511da2b7410b86710636105c074853aa30f177c54887c11f5b16747d6875aa2df2ec452388ed15ba26ac4728aa51baa01744c489c10ad621d48b7917996aa45d28bbc3f70d8219228bac2170ce20c6c296818f0fa945be523894913821dbc3358f2b07ee166c8704eff8b521e6477f515589823f0a8a6c8e711da23945d8805d15ba2d2c80e899318a6325c42f89ab1c660a1c24d81651e55450e2cd83fa9c4b053470591e70ea63e4c4e08989129229cc50889fb09f6291c2d8c1eb0e72239c5d8864d07de3e4424e88ed15ba201468488f10f6a23945a58bb71c4a1bdc2d8839b228516c63e588c30d8e01842d882e31a3d450e81386c71186231c3e587c700620d941e14e2583d61ce44738bb10c9a0fbc39c88ed15ba19ac33688e51696239c5d98773098a06440118e24a23f065488ac167037143f627a85430c4116962d28fd0a1e71ce44728b4b11da2b745d9866b0ee609fc1e6885307f1387e26281910fa913863768a2483ab426c515414d829a2a0c27086db03aa387a6c9d0f31b25387e33d8e1e9b27081455f8d92a1e70a6c36881fd1ec211fc83e50f1953a286a651c2e519ca328c0c380b5152d437e5b48a9d229938b604a85eb1aed33b6460890c829b138432986db03aa33b40a6865f040a07f455f907d1b2611fc7b0414d9c5a138436d81d50cf60532819d1b5121538b627086db03aa19ec7164ced89c2411436d81d50cf6194c67686db0cbe40cc3b18e6d05362afa676d1c919d9411636d85a90f7d3a9e06d830c9ac318dc335409b976e017463e809b162534e6473805d17420d7463e8b778d6a353a4b1c4211a72326a270c4e10ca63584364896316ee197c10281fd20fa121c8c34b77950a28ac3648653142e0b7c1ae865f1506285c0ee8b7692c7358436484e10ca6258c32f820503fa41f424391270ca6258c6b086c90cbe081427081fd0cf641f424390451d4e142445050458a1222724b1c4e11ac21b2433d8963208a2a0224ac7ab10e21252822ca13144e0b7c1ae839122aa353e41b890b06661dcc1288d4e92c713846b086c90cf6194c4b14f1786ba0b7c1994db98f9e2b6e31c8f6c92c71ce44728b4b15b6258c54e4adb9d1e1ce44738bb7236e239455288ed15ba25b44d289ed1406085c5548319074e2b6c4b1c6eb12c52b6e5d9866d1d7a19cc13f86370f4602bc56d82fa892b10fc220849509c93586270867b1ac236e45154ec5835e2ad26dcca010f3a2a0a6b0c4e10cf638b40a646538ca600ca676ce8f14f627f45138d57042e0e846b04c618a12141c1a5834704da4452353c58d0d4e0d2a391c8bd0d35195654d8a0c89c3075432a86c90cf619e436e8bdd0e4613848ad900115ff036c19644e18ba21ad48e0898f0e7213844738a8518c2285a4c7c39715051c8e0a1871b0e321c8c7ff915b22c60d1c0b7838b0c4e14048a1873711ca43c453847238d6a47545418a8521b6285a25ec3ad0756005425e461f842e0c6a2d6c73711ca2fcc194c3290b0314bc528432994a21084519417585ba3c02020c6790cf60754019865f02ea07f402083ab075a14248958580808300cc32f817503fa081402083291ffe07542d691e5069916b60a58149068244ac33c867b04421604382808f059611ec3918f168b0300647488e9311ba236c31a850119d90ca68f2834482eb00cc32f81dd008219e433d81d5120e1604103801b0b5a2bfc3c991b9028605d41a683ad09f60ca428081070c3e46cc4c7873714a2239c4768add0c6a23645c4c2dd140a46bc4f54aff840e006c4838aff07560cfc25e82db21fa1c0c266872a95ff43541a645ad806645bc1a5871f028601e42c584b48b0319ec48381d5053607ec80f912b068a12f61c583ab075a12f474843018bf24192020c6790cf60754019865f15fe1c542c0820503fa16b48bb8303060247945c483ab075a141c28085092256236c02088a10042187c1de8faa97130d342be878696073b1451d45818f2619ec4838b030b5a36e42c0834a96071e4c27d8fc895ff00cc32f867b03aa2bfc5c4820503fa45dc7ff84ab160641141d583ad05b63564381872aa08b46c40ea4b898cf607544838b89040e16b48b39174971319ec48381d5052a0a6c8798b8921be407c1d583ad1d212bfe019865f0cf60754822820503fa45dc7ff84ab094a2c0c39b88ed15ba46c41d583ad05b61cac3758aff0e0645e400a88dd223e22828d8c34d0afa00ba8bbc5812395411633d81d5120e411487982070b5a45d66dc916f86960d140a183ab1d5e01e416d870309ce1caa879c67b120e0a6c0fd8fc9203e437c1c584fd2361437e4838344a08b19ec4839167052a0a6c80f834507160eac1d68b89097b3a4c86f8e7c83ab00cc25e81d50cbe114c39090338cf61c5448386ac8e4345bc3b144e1995e47aa0eac1d5097a12067f88a7083ab12f4019865f08a619ec0ea8a7b13fa284c217c2171aae0b7456f8f9a83ab19ec01984bd0cbe114c4838ff1085e07ec0ea8abf0ec61da438f87150e420dec03c84b508ee12041c590f30e7112061a682cb0292005a217c67b097a00cc32f8453120e081c14d8769203e10bc2e8857d208a0e2c657848088a720ec1028abe885f00cc25e865f1fe219e433d8207053639b438f871511c6) (ReplayFast.packedGroup 6 0x37d2842c2df167537d651485070a122a748fd88ea91ab235403148fb85be37d246ac73711da2b74283856b0a1223ec13188d491f7089c4798035111a20f447d506196c622720f9c5d1029a018c34381f30d6a368c27d81430e6e239c5d8805d20c241b67998a76a0c31ad43ab87590b1e0d3c3534f339476335c5254e918286459c353854182e2189a0f9c14d03e600cc39b854114d1162e23f90028a8323945a5850718c2162c03c850902861504462458b84ca162a6ddc17700f107ce27d81f30e6e23945a585070a1236ec2c5c6ad0d621bac2c5877307160d326ddc26d11c5334603a8dba969f41b403c48d59c8a4214375906083e700cc63080630c5a08f40f980790a0e14240a185010e6e239c47688e517622d1402e8add16962f348a1854111aa223447588f300423cc47eb89ab171e461a2a0c26d168e2d3c35641f3844e15ac1328ab10a1233440f98e4503b61bac10685409c7b28ec5b78a4a847b00cc11e8c6189e643ca11ecc61047a091480044f186e60b642784cd1806a20f444688eb11f623ca630c3131ffe13c403c81430a0e0d2c13682c1151b454c1db44f184ca07fc1504063951a13c436580631e652a360318f3300c62a345138a81029a13c435a8a751b4641040a889fd09f62a045248a271f4e3a4447b859b1696471a546c0631e66018c27887190d9e368c36684fb029a1a2c53a89fd19a2050c6308a1303d62a0419b9183151931867ff8c6099a31744536814322ce33440b886a689e3053403184f11c7a29ea278c06309e244660958a6c89e3018c2788f3393fa053453a903f14f513c6278814d00c64462546ca49150218b44e2898d129a2a343168f3312162f648f54f33903e3f9c799884905fe0fbc1718aaea23327f453a8a1303d62a048c191e4951b0fdc2cd9177151a44628f5c8fd1c7e479e1cc822ca3cb27144c6894d131e343c899c81f1c7d13c627d84f08b071bdc213866a89e3018c0a68a750d1627f42788583144e40cc4c3458394da13d468083130b06179c89944f1a3ca13c46808a6ca3cb2a045248a6d0ba2160c5138e910b3a166c81991c786ae0e4434689c5131a25345aa87730df207448abc82919390cde6ea8a8d0b9107465d888351baa1f1c3e088111522062c19b81d106693a468e38a268b073ffc18985830a12141c8ab88e1090a09b47ce834b02923a422c1d16704ca2ac480f834b11c2160c80151d5813e02841e3517980ba45d65b18a2080c713ec0318ce8a04739ec5114e25802a3a4a6cfc47f09e212d22d8cf610ed10c4e7ff8347068a050c8da40639c4a018c189812b13ee1ce40958a43025626e409586cb11da2b74316914311ce2ec45e687530d1a16c45068d9f11ca2d2c5aa90229b3f0e2c1c88a211076367c55f502391da2b748d8862d22e93406366803321e50c4e031831313fe27c44ce8965124a15ac47dc73911ca2d2c4768add135623c43da88e71fae017443a85c91fb21f1c3e08b5510322a441698185078d172636189ba86271cdc189806314de26e44738bb11baa23b456e91b10c5a450c4728aa5169615ac5218fd922f10c4e39b814d0d1613d4031862d1c4a239c4768bb1100a2b74680831321e6472481191b10b9223ea8d8c2150df20a9a2e4c38b23163ffc1a28cff068e099410485c9061523ee31688ed15ba450c4738bb1179a23c43da8b450ba223ec8d88a590bba292c52c91cf0bbe3ebc55a48fb91e21ed44738bb111f5473e52583f70b0a470624f8648a047470481151c98142027475851c191ce23945a588ed15ba26ac5d88dd50ad63f645aa862d11da2b748bad14311ca2a942b59174a36b099403c50f38d9a11fc2d384b4a047239c7eb88e5169623b456e89ab176237545e6862d086e15ac81188e516962d544d688ed15ba450c8798a3f0bbe2a443e0808791e21ed4473805d06d6021c3ad50f38ba246c2811c9ad0c5a23b456e91430ede0644153866b098a09fc3ea8853084a408a7ebc05d17621b047eb8c34a04726b44738bb11baa2f3447887b500ba3cac1fc836b167a446411491ce862718b44768add2286239c5d88bcd100a1a348118313142a16c452543138c5a23b456e914321e60c4a8a1c03d007619c2879c8e5169615ac4738bb11baa3f645aa862d11da2b744d58aa522e93f6631688e7176245dc4728b4b11da2b744d58bcd00ba2d143b78191054e19ac01d84c51fb1408e73189a09fb3461c3ea431391ca2d2c4768add1356239c5d88bcd00ba2e843168437140e25d425d89ad1fb2193418990f280c70534712868b13f2018c788c12b14d122be64e8a22825716a481140638e6e23945a58a7711ce23b44728add154a450c81b86390c6e15ac0958063099222ba095c7310322063c3b986650639018e5228985137a251421b87d50f9e1f1478888550f4e1fdc030806307f6305c063812aa28729a42b58437128a26f44c28a4522861dcc37c8b5511e21ed447391b5201a3c428dcc47f09694036168900ca36b174452991b18a8646c2788c05d168a29144c289bd128a461c2cd8f11236712743ab514391da2b744738b450ede064475e866d0cd60854262827f0faa214c72a8425089202cc2899143182d02a61b780a8915f13144574e259c4a33a2680c3e71a0200ca8b7c28f17a108b643a822c9c4b3e4c0a68a731c4a382c8b78eff14d5)))) (q (q (ReplayFast.packedGroup 6 0x28f411383f516821cdc47388e5168a316c0e081ee98b7001c17581c523752f6e343879d14012d860108bdb16c12fa63138a7096c305340108b6117aa23f45428bc70eb205941b488bf09f62d84542832f14f218b44aa89cd0ad629342cd8c651012218c62d8a7f14f218b45418a010e7a2fa44768add2199316e5268a85178e29e4541868718b628f25f4ca850b3629fc5e38a790c5a2a0c39e911b11ce0fbc46c8cb3038e096434e869f0dde11c25edc5090a0e237c1368cff0696067c0a18da31be92f560108b7b15052d865428a83178e3122470c5a91fd9150638d8541175d20ce32688331a1d14d6160834684bf20c418d412b9b461c0412f40638036038a010c14d004204ac0318e0b0a6a289c5368a7b1dfe284c16f8de71c5514d6031853514d9202e40482ac8a6b3fc4010427f89e61caa031c12b00c61a1c0a6827f0e6e23b456e850121f109fe095827f0a6a1bb486f4535901604ac0a680630d0e008429a84fb1c16291c39b88e71762317435a87bf14d5202e0318687025628dc13f91d1220909fe010812b04fe32bc7f88a6a84ff00840a680630d0e04ac29a8e0b09f61a1c2b5880b1fe209fc39b480b94661e647f645358ad616a42d787371c1629a44728b4b239a28cc13fc535148e26b413f453591da30541fa8e8314d609fe376827e8257008488c814d00423c44316812b0e6e239c36585350ec61da4224871512fe1ab423f82910b6201e41bd87cd94420b7c50645358d962afc2bf897f23021ac20afc15f055108b614387588043018c343822d147205342808a570842008453a862d1a5227144a6880b12162fdc6798bc10f9a2b9429a480b931e1dd211ec987140508b60108ce88147028c04e8e9b136107ce3b887750df208b20e0cb3b05ea14520d9c4f31a0100860a680630d0e15ac0108a3903663bd453d86ed14ea2a0435b89c5131a0fd46b78bdb132640b4262819111461f5458882b30a4906ce27d80211502053453a862d00c61a1c51c8a4907ea08f40d98a1303823cc43618f488383289c16f862d184a289c16f835d07ea18b43ad859b16c22714054894d18ca20243f482df06ba0fd4346862d131a15ac40581e510e6212441b82af0316395c09c41b38042018c34385d114da07cc0108063047a29b42e881c1216600cc8b381b28383008411e8a8104ee0bbc51380630d0e28e40a68a7514920fd431689c5129a089c0e088fd114e21dc5558b0d0a2221242ce82eb234d070613b82ef144e1a1c51c8a4907ea27144a682270a0e14247d3887511c21b043e381c11c8a1ff437581ef17aa2a7211ec02114922a0403186870ba208f45368be903e71c6438d86cf03e6368a5f4cbe90a0e00cc630916700f214240a188e1168e09b46fa8199232a1ab25f4ca1300c61a1c51c814d14ea0fd45f48d5b18992fa6283858f0a1229b44708e451bea1c5438b81490c4e06647a1423d8042018c2e884f1047a1c6438d8da31d2229b211ec063004208f453644f18d9e13c20d9cc6100f206cc893480b87ea18b405481e518ca218c59d82e31566106c3e484c108e909fe47388ed11ca2ec445e8add1696149442f8e330566131413f841b1016219463783a1055a1aec13d864a804313ec010814d00c61a1c2b58d39137a26147048a3514e61cdc47688e515ba2d2c292885f17d2335a69cc021029a382c03186870e6e239c47688e51c3e2ec456e8b4b12a2272453e8a3b14963ccc292885f1c660fd465286bb1a71387e70f88e7176238f435b865118ba26a48a64e3d91ce2ec48bb88e5169623b456e805d168a15ac4e08989129228dc4d58b4118ba0a247ec8b55230e140452a4e1f948e26b449a914c9a730acc8d28f2a99af38cc1598e1e91f726b474b48d58d6e1b044e08949146e291c1fa859d15421f043dd886f009224ba010c5d100c61a1c0a680210e321c6c3678da311aa13ec0f98a6891ab00846d186cf0e361c6435a80630d0e13ec2e881f30e6e239c5d88a3319ae290a0f9d1670c42189c0db85010ad1008627d81f3029a00845118a770e6e235450782df074234e246ac02103e623542e88063029a42cc534803318c2459c03c81b30a1223120d9c68703ea37d40d988d10a02471a010c8d50066018c34384fb00421cdc4738bb11e6629bc5258a3b0c5a2d0414489c912a21a346308e3d00f2127c0a88e3080431cdc0f988d52166018c3438227004223ec510850911ce01742b58a43137245ec16f8f311fb234e247dd0b30066318403c850902a223945a588ed15ba239c8f2850111f601745a28bb1140a281c4d0892912d243cc50451e591ca2d2c4768add11ce01742b58a1b140624b44b689a5113a3cc47eb89ab1bea31947ec817d16aa1f2a010c8d503e6018c01085090d0e0bbc47390b3044e45ea6fad1f71bea005a8bdcbb11466250452189b911c618b47eb83f50382317458686c303de1ff48d287c6847f05dc8b1823f060d42ce00f90b2804314242e891670a0e00cc63080790d0e1404010917b0e2a1c5c3108627036e15a28bdd1f703ea1a1c8bd81b311a2471e2b480db197500864728b4b11da2b74473805d168a2ec4479803511b6223441e802121e70fd43168fd7135617745a18c350512461a6fac70122f523560f9814d11aa1cdc4728b4b1446141c2848a9d23f6231246ac4fb03e6235439b88e51696) (q (ReplayFast.packedGroup 6 0x22be45789f8861f0c3c5344bd1993a27e2558c0210f161e4c48bc0d70e6e239c02e8a6f0b172884534830f1f4d035e06b86cf1b461c6c38c80210b16245c2f48e90922f008406b87190b16368c0a18c210dfa1dfc2fc88978bf6142400c910e8f630eac6e6808e8b17035c38c80210dfa15ec27d80d70d961ad439b88e700ba2ec45108fa71d5a1a1c836458991ce01747d388e700ba2a6c501423f802a006411f40d789f6035a2b3c5630bf213da25ec07500ee477a137cabf0b660b6427b872a81af008437e80d70f6209bc343873711ca2fcc25e8a511466158c2e88c548ac71bf43bf44bd80421bf42bd80d784de1a1c01087930e6e23945f98a3301ae00bc2e885f718aa294206bc0d704de1a1c01087930e6e239c5db8b450ac61e2c1c1871f00661bf425e91b90a0e159c6fa8e4521da06648ef817b1d1e030c71e8a4b140e406c50d456780421e4c89b44bd8dfa12f22b1c26f0d0e008437e85630e6e23945f987810dfa0eac1d68df50acd15ee2f4877e8ac71bf43c9857b1b9a1ab4135802f0bf217ec28485628af71e4c1d68df5226d09be0108ab104de2afc64a426f8e7209bc4728aa500421bf42b5857b0f621dfc3c085e90716162a2bdc02101ae09bc39c88e7156242cc41a86fd0f2614244718df50bf61ab4017825107163ab47478a2106ae0cca25ec57f0d5509be06b873911ce2edc55880210dfa477c0a1858904de17e425e80210b1209bc28485fb0bf21bf42bd834f0d5a09ac00c8e7d1d26231416e89168b1337d41d68b468af700843c9826f0bf217ec284877b068a09ac2b1c01911c512f625e878084df0084017912b0979090600c801511c5035e27d80d6847f418447540d78042225c68086fd047e1c643d8873711ca2fcc473805d17621b343678da30e361ad413786870ac62f442bd8a3320da1d641a780d7003e07d42198db10f021dfc2fd8bbb237d035e06b87b114a21e043bf90770ba217ec61f80e9048206f40bd85890d65090618f82410251035e06b850711c515ee36787190dfa1e043bf83010bf615ec359826920ed0906120830c97a31a1c37e814306262d3c610826d0acf0eb43d8877f060217448be8015175a315446d426f8042225c68086fd047e1c643d8873711ce01743668da30e361ad4345826f226e007c2098ead0eb20d3c5e880510ace117468d877e97a3036c18581dd0e6e239c5d88aff961629a23d8c5f70efd09be36686cf1b460dd45a78bd11ff62bfc185423f9a02008444b86fd0ad608fc6d786ad0f621a1c65d850104de07d46fa85fb005e0e2c521873711ce23c43da8b45176238f4061830b069e44b42878a69186a409c6fd4e3d8a2a38ae51983f514d132ee06d826f03ea32ea3d8cdaf00421bf4356823f1a02225c2b5826f1bea17ec280802f0e720e2c4728aa50b171ec4756873911ce01745288c0d11ca2fcc4768add106a23bc7158a210b160b947544e2b9d5a387e39c917911cd09be039912104dd1ec63d88a1a956300846808ab09bf71cdc4778bab227e23945f988ed15ba239c8968a510b1629ba6d7cd010042477c558c6fd1c8a2ac26cfc79d13e12ac655886aa8b173b8c5348a211372162a11fcd0100421bf411f807500e62d3c355826d1563142424388e2847f00848ef84f1047e00cc3458d9f00f2008468086fd1c8a09941b98c591562238a11fc021047e225e3c588969a730eb47578019002a23ca11fcd01004236bc3458d3902f208fa6d7c6871a0200847e486fd1a7205dc0bc86ad17a20c2a69ccfc923bd34ce1a7875b1e45340601086fd0bd21e4c3bf4cd781922b02657c181036131fe63f8e3298df18b45858ac10c91316e1ca8d3298b3099480f4be98b6637143b24bd58b661d8a5bfc39106a20b7c6a748e18aba0c7c06d81b71b5d225e83a8fe8838301743ac887508920da43e181c70ff607ba0a6c065112e168209dc26d03b504ae1cb8e3e804300840958687147a07045418a710ba2179462c8a5a825700840a68a83025629c45008a790e7a239c77f8a170f322edc49f88e1145504ae0108a71025600840e08687147a179452d813b150504ae010812b14562a140a681c114f22a0c5ea873d06ae23f447388ed11ca23bc3ad875915ba2fcc3618a710bca13ec52d8a2b132a25544e6856b0b162932095c14d004207045ea88fd14e22a0c39e88e517e6239c54284fb0bce17ac85d85e514b628042e88a790c5a2934298852f084a2fa40d98b7f1ffe04aa5bfca79176245dc5db8b45140226544aa89cd142e43ac3db850f16fd2fa653c862d176245dc4ca8955139a2f1c43a8449016e2e8a095c1b304d60d2c5a78589028604aa2c5c62d08920bac1768bb122ee1674632886317d22acc4c98dfa8903431c55941d58d9a162a0e0c021029a29e43168481150607040ea8a16838300840e08eff14e12fa61f7844905da0bac5594481838200842404b6196c21d9a5edcc9d14012d8638c876891bf20ec38c8fec8f5b09840fc90a8838300840a68a7917aa23f45b081c1150a0d3c64b8a7f0f5a237c38c871b053e368c7488a7091bf2a141a78c9714fe141c28488df04da37d435681490e2a1c5c1a6819917d11eb63d68a8496c32d840e0c4fb029a008453c8a8517aa23f45158fa70d861b041ab88370c5a2a0c4aa89cd0ad6293443a8c650f861fa43fd8bdb0d16) (ReplayFast.packedGroup 6 0x3fe428386ad23ee09b42809153175a005439b888d006a236c450883d0842085c47688e519b22b745528bf318aa063c65086730e6218e47b68d9509921f3a2b3c78b0e4112f637e86c9097a159c8e240d78042035c2f480a70cf217dc2e885ac81af008406b802e8b0b0e3451042f19452372453e40d78042029c2c282f101ae194c3d6887b0efd1eb68b386df232d035e33d86530e6e0e2c3d68e8f11ce236406b487b8e2e1c143138199075d0bc617880a68f6f286c8748dd081af035c4fd873115510bc639b88e5154a0e2c33d82f08f5b1bf4364814c8b0b0084053867b0f261cdc4728aa507160bc651082e521fe0c520a6d1170d5a355432f411f957e1b8c7f740a7814e008422b8021005e029c010811f07560eb46ac83010042029c3c98a6c823f029c010814d0a02295c5138a750c5a0bc422b878b200e047a178c0a70042053453a82f108af17a453642f180421e2c1c5850109f609bc2b4858f157e3bb43168a571492289c17284491162220441489c5131a253443d8b271ebd09be3c58562829b029c5408a2714ea18b4010814d0bd21e4c1ab82e5109223f464b856314f505360538a6c823f1e143758be70cda28e410b868713f904761ab805d106a3e9c19986b51d55035e39b8fb71449029e06b8e0b004204740538501023e13ec3d6826f05e205344a289bd130a29145298a770e6e2a2c47388ed11ca017456e88751bf61a1c22b89f90b1e459c10b875704ee19c435e8425210105361788021023a09bc2f480a7023e1eb427d80d71c16053434584570b1e459c13b873711ce23b44788bb1168a017456e87b518a625444c889c9149627fc8e7858516da0fbc375878512ce0e2c73f8faf0f850536178811d014e047c3d684fb05de140406b8e0b0ad6089c343873711ce017455888ed182a2ec438f87b712a2292c0a68a3a8f6f01745d88c970d6e40744c9865103811c7e05189a88383126c143816503823a5a178c021023a09bc053811f0f5a13ec28080d71c161db453989c1131225245238a550e6e29f447388ed11ca2ec402e8add17e645dc59382f1146e1a1c22b89fb0b1e375487083ef10ea420454542f1884234dc1fa8c5d0ce20ad437d91a50d862242137c021023a029c08f87ad01ae382c39b88e71762017445e826f0e3e29a44dc82f114dd1eb67768abf11bd0bc62fd85f90ad60bc48be8eaf22691c7e053811d004214242838301005e3abc471426f81ae29aa08fc0210a02047406b84fb04de17a408f8a688d77005c00c88c4823f382c2f485d114d6047c35d858f214d1aee5288c0d0e6e26e44728bf311da2b744738b451762450c5218ca50a262b3474583ef141a3cb46538aae8cdf17a42e885010b5909be01080a7023a035c337873911ce1aec5b084570b1e09bc3db46bb8ef60082337c4fb0042140408e80d71c1615ac34582270e3e1eb435d87370cde23b44728add1bf51aee2d490a68cdf1cdc473805d0d7628ec3378a048d771cdc473805d15622ec446a89511392292c0a6d06d239e0fd435d91a5029923565558993192e40745e683f502ca0a1c47d47ad9c1629cc50889c11292291c51b8a550e6e2d041fa842111ce23b40f690e1234a2ec45a28c1518ba3b9446a814c8ef7429c55f86e306f2327a38fc7370a0228cc52888ed15ba029c0108d3b14d1029e08e80d71c1600842b5878b0f26029c3bd873708bb239c5d8805d117a26e45358a6f14d20bc66298993192e1adc80e802b09360d3c0b28287068a319412888630d3a3f1434f41219b6228d208fca6f0e6e239c02e8e3d14d1029e0108793023a035c65d82f10e6e29ac53480210f26239c3c58a6f00ba2ec434380210e3200cc38f8793192e4074629834f03ba163c2848507014e0c2c01788e3065a047c09087ad1d5e036c22e807909aa12d2178c0210f2629a401080d70f1632ec34382f10e72239c02e8793005e0e2c8f08e3d8d6e1952137c73911ce0174137805d18a6285416e896685e329f4508836705e132ee010878b0f26035c7058cbb05de13ec39b88e711da23945d8805d15ba14045358dfb156228cc5288a6f1326325c80e8aab00560fd40b28287135a1f0c21087fb205219c26fdcbf3146a294c2108df59936372e3388311167532ee010879316c3035c7058a0d08a3114439c4ab198a6292c51d83f50b091ede53e87b7142109be7e08a76823b0084558811d04de17a448bc5a90ad109be0108ab1023a035c13786870e6e23945528e0b19762d8448b4cbb8e6e23945528e0b157e3bb448bca2121364572137c0211562047439b88ed15ba239c06b8e0b0d16140448b85f90bf634041378b61197536c662a8a529b5f42145024b61992a389c5b04d1b943a315450c426f957e1b8c1374d018dd61c1400b801500322eb446d8d371189245e0108ab1023a035c7058569157e3bb47478a8a8ad31dfc3868c94823b2ac406b8021122e047434384570b1e3ab462388a488af13d42f4845721ba157418081bf00ea059c6bb411d81ae382c39b88e7023a4684514411d89f6008455889170a021cdc473805d0d1617a406b8e0b114a163c6808d1b0b1a141c3bf830109161c5c1c390dd0c4e15a408e896a9a37035c27d873711ce04bc7058bb11a360d5c6e54d1b9446289450c8a1b0d6e3172680c8e51d1e2cea65dce8f089130fe473805d0b15))) (q (q (ReplayFast.packedGroup 6 0x278451a838d01e60b943084f2584e606ec7924fef87223f22792c79b0e913bde49a89ad148a27641c68a2d147e18b41ab82e515aa20a45d8805d106a2aac5b18ea91dee0cd2139c2730f1e1e0c0dd8501071630047058fef1452292c53b8a5905ca1fc43998add10623e0456a8c9d1e493fbe139878f15fa06ec3a486eb18023fbc1908e0b0b1623f447b8cf316760b945b689ec9fdf09cc6008e0b0b163f067478c2484e714041398a6f128226044dc8a69144229c4528862d07223f0450687cd1fcf212471f4fc186463f02139c50104e53f668eb8e3e9f930334768ced11c7d3f161fa8caa84e729c4534862d03763f14139874c9f8b29445108fc193be2f9e172844910523322139ca6f14d2290c538856114662f9c3168a6f1486158451983f514420e441ab82e504e53e364c38ded1211380670089869f0318b43f88ad707ea34dc86886490dd6417a788c0bd02d2038a6bdc3250e9931c63168c7096c329a448bca7113ee40fc53545419436291451f862d16c106ee27d80e7804206ec2a08789122e008434280e68ad330542214125940e283c1238a0481cf3c440dd80210a8235243c4878305921a0c03480550ad216d41d7900b0332142407381250e8a35ea092c74b024a15927b6c16b02e235dc2c684cd0c4d3d7e7368ab11ec1150601081bb1ebe1e5c2d48cb10a821d8a7afc0210d0a3c448834f3393de394c5024d83942e28f46c18a009e2300840dd8eff8f2a3bb455f8e5a9c4f389c3b34ee7a24a2b7c4994ca3871a328a755c0151189010602089e69d0329345ab89e897ab33cc5ea91249caf466453c4daf87ea28f25bbc295052e0c2a1d9c42113c203cc1d946bb802a1aea553d1a122ad09ce482884916ed06ee010867704e630040dd8a2b0d0628f4342850114b6108453c862d0ca628020ddc1bb004219dc53b862d0d061a14280895d997629620ddc4fb0375249e5108a511466249c4fb425f81be0c8c2ac895c837700843418e570a0219dc34281bb128a261451a89bd148a288c4fc825f141e0b7c1ae918d1c7e21dc40f884901760be472086371d01097e33b8a530d0628d4210868513f21e6c1d0821704be07444f0425f990603cc12f88888377008434182731cae140433b86850c5a3aac0dd892d134a28744f68a1b12da2864501900f08420fd419b836716b62fe47f3859b23d506ee31686850d0606ec4f78daf1be628120ddc6851dce0d5c316879b0d1a0fd477a8e8f03762124868855f11fa138c55391509deb27cc50482df19e13b9e49a89ad12ea27c4503893f072244ca755c0211cae18b434185010d0a01547558a1d13da286c50c8217077a10841fa8d470ce2275407488b10646157c0948b451dd53aae01086851cae1a0c280862d1d563adc8d088289d5718b475589f3136225e451f83f505ca194c64e8905083620a43608bb100ba3234586887519153aae316879b0842074449389d11d370b947c04927884218b432941d18abe301a0ddc62d0d0a10840dd83f517f23a6c59d81d110e62a844f541bb93e243a425d81bb13b107461fa862d124e217442d8bb1168a37b45888bf317be2aac324851112d2268469b91b118aa16743aa876f03a13a6e4e989d105be07ac59d88a316193a2e1fa8e4497a70fd41838305018607745e94e5780421a0c72b8501144218b43428a3313ee19bc5284e57804219dc5344e45808e0e847c64be794d20fd45388a6b0d6e1bb48168a5084e713ec139487b9496286c5238a45149a335c5f34273804219dc43d86850d0614041394be78d6e4132139c27317cd38f61fa90f697cf28bc52c8a55147e294c70883f5224a2fbc4c942739c16395c1398e3d1d16462c5f388b115ba2ec47738e9307ea39143f84e938742286a72bc52b1c1609cc71e8e571d1727bc51b8a19200e355a72bc8b317cd39161728a229c7b36c427086ed0842194c4fd4e119c22296a6fdce0b17ce22c456e8bb1121a1dcc8b283f5132d36c651b86ed147935be7048a7899af291c3768a4c97ab20ac6798bd4997728a451d866f13fd21ee43d80210f1e1dfc28086850cee1a0c3758a511c16329c1728a2090f713ec010878f0efe14043c186770e2e1c14375878f1c161a14341887b075e163c0cc86290abe32ec65382e5227532ee3758a2f147e294c89283f519f9329e3f8873315ba20c45eacbe71d6d2d86516866f13e12c5621086b71add2ac63728bd48aff2afc2bf86d922452abe0678cd691f720dc19a48df9f4e37fc47e48d593f618d484289ea9123136424547ad993a27ea390ca5515aa278a38cd1a114410a961e083c3054a05fc58a4589893647022b3c62d141d115e2c4873881af2b6c3e140a7884e109417290788083292c62f8a148043008406b84570042029c3d6856701ae1c6439080410dfa1b2446a4721814e035c01087ad06021c6601085670e321c54448872111ab3fe428386ad1ab209b48a948918e3200842b391f70e411eb606b802108ae035c51380a70cf228e433d89fd00421eb4137850114f6295c31a866e8f5b035c51380a70cf228e433d89fd00422a042808a5708420b943298c9d071a18d44148a7b0dfa0472337c4210ca7327456f8ca081af029c33c802101ae159c33786528acf1b6c2b34653814e035c01086790cf6194c390804180821c343bf47218e320102329c6fd0d92) (ReplayFast.packedGroup 6 0x3a0450b441387ea3ada072c0e50376104c22cc7951c6e16a461386e10f2a38dc3658765157e3bfc2d48c27052e1c9c380872f05361d243a3832708b209242bf82248827039477f8795082616a4658876315263db45d7441381ca1e540dd8413099a309c370c5610e8d13363ca87630ece2ebc370850702d61d242c68d77064a224404b84cd216d309e2d985b5157e2ebc3b2829708bd104e280841288bf1cbc6da84f68827039477f8e8f194e1e540dd8a2122be3d6c77f87950826401473d44138f2a1d8c3b38baf0dc2141c0b587490e8e104c2c68d770aca309c26a84cd0486117a802ce0b0b1e16d455f8baf05b21d94393834f0dd628347408de70ee5329e0728d490f121e0c16483af194e06642d4870f19293c9617c90851035329e0728eff04de01a40dd87890e8e1d246a4878307161bac7ad8f25064a15846534f5b95621b6c6054ca79c163a3c3998831194e24ca678ca73146e33c44fd4f259d1e15948398e0b14423d6c6be905b1e4a277a7fec7e902713c961a8812314a135f66be8a3e81cb14040724e9d993a27da563ca251456403c1cb90051c6524ee62589de88ab129c32c427383fa3ff2091c0cd158d039609181bb01ca09cc22a8a590f3624ec8038a3b13ce403c65dc3bd13fd1156072879b04e6285452c8a4b024606ec22a893b197607de0fb8ec0997728a41a88a7d1e4a18d44f38cbb1d0f157c74e44558f361152139c12301ca09cc7434d35842e34d45b6427384e606ec3cd893b1fb2401c807913d17ab403c5ea819ca01f080c1908ffc97ab3d1c4158f0b0f5a1cc43768bd49e8f0e441ab884311fa242c1e08fa70ee60b3435a8f46a00f157c191875084e714643c8877f059209cc1d74d5b819a21dc40f8aa11ab60bfa7f7c1dd1a1d3e0631391150b193a1e0728e8702453b0636486590cb6451c7604f2585be312c40d881f167618d453f918923c53a1e0dd8f2512761e6c7438e8f147e287449c89b112f2282452d8357071a3f2471f89db1056157c4998e9d864a1d42722c3911c893a1e3cd87490e8e157c19381f71d1e3a1c50d8a2b1406227c4ea4e8786ae3a741c68961195220a45db88d9189628424b0c9d313d224844b0899913c63a1c71f4e9d926a26b44ba8a4d140e0e344ec80f31d3924ee3cd893a9e4b1e6c0dd84558a322bf46a887490e0a156c2af83af064e142428390c5011903965378a210376048c22a8f2501ca3f641728f809fb31b2432c865b228e08140fe907c9e4b1154072812303763c927c0ca71238629ac7b2c8d912113c965108e7b1cea07de36486590cb6451c10081f720f903960728a20977335443c78bb881cb3c940dd878f180a0392792ca2108aa048c79280e4854b086c1524f2586ae3a3c0dd8c0115fa1e3c38287030f061d241d78325033e14242838c37011a14e40fd82db0e5e1ad436e8d770b1e1d7447e8f0b9056212431a87ac9def07f429c4ef3a33635543584ecf864a1d2222aca2103763b3c22a856106461d3222ac12308aa277c5288a7106ae0e345f38ca905ca18d44158a6b0d92353a767ca2108aa06ec73d87cd0ac235ea73ace8f06ae39d43ac8a6b14e20e3431a88491de539d647e88f71696470c7438a7e8f9b290c4ef87cd06ae25044c089b9141a3fbc5384e6986463b3a6adc1dd1cd111560dd8d510ac22884072c78f0f06048c0dd874915fa1c141d78199033e290c07282738f1e06ec57e870518020d4c11185090a0e02340fe8b052212076a072c38306ae0c9c284850701ca02340fb8b050cb619740bd86b507ce163c6ad875c8247140422a8a4b14b228a413981bb1dee296453b879b024628ec17288278c5a39d2091c79b0ab61d4409188269def115453b8a2904e606ec3c887470abe40b44f34e9d85ca3f6274dc82b05ca311442483331d3a074c10e90589c8b0d5c16f8fc899530b946544c2d8f221d1a22ac2730f3606ec22a85450e8d11561398f251dee06ec6168a230c5a39142af8323064a048c5018e8f13da115450c4e45943a1e6c0dd89d51c8a28642ad84f5104e18a428c8afd06020664382907a9c8b0fd421083bd190627b44408321168a2a845014c2d84e63c940dd8c2d128a26144de8a53071a0b941d98e4506460c940918a0f13f228d464e84211056194c71f8e0b180229e2722ca53076627840798ad5105220bc224884d1c1614cc6008421104e28d21d9c55b0abe0ecc51a4c2d84e63c9477b81bb0c5a30b474d83571c8a0c8c19281231dea28ba722c2e5071a0d5c4bc89b112721e6c0dd89db1eca28bc1fa8f0b14b63f247228a09064227ca7b2c79b09ea209c314851915fa0c040cc870517593a6e3168ef70f3606ec74d8323064a3a3c22488291162048c7c08eb682471e6c27a8c230c42048c7b2846307b6456274dc62d0f3606ec6a888272052401a413c79b09ea18a4310817322ce06e404a8093104e1cbc39686cf0e1530b631682731e4a3bdc3cd81bb0ab6157c803905f127226c44bc8c2d06ae0b941c68f0b1d36403c7e4832114113c2e17283f50c5a2bf47858904a0bf1e6c2ad855f200e18b481690299d360e44814502d8a320e2c814c2e5203718b47284ef794361e6c0dd87470ab615142af856b1ded403e6168e8b13e5401e1728ff89ff718b43ff4e9b947a296c4f484211d353fe631689d713b639d673a8f808c23)) (q (ReplayFast.packedGroup 6 0x24a44d08969141239f46bf838b1d1e3d3225ec78f01ca17ec2e88a0d06a612f42c5878f06a62ee433b8a5313f219bc51a458b81ca1e3c1a985d11a9e1a0c2c58a5913fe279c7e58c9c8b1717e42fd878f0eda17443bb8d7f15f2005400b838d111a00d441e858b17591dde81683af057a237c35a8726897b249c3c78683097a1bf43c0838b075e0af439386b511be29644a889c91322162e1728f4c897b12f452c8951139226441728d00897b18fc2c588fd05ca3c2a073c1a501ce12f42f48a27149217443bb862d0c6e18e453a904515060e441a882df131a27144a68a8120821f944c3849f0b3a242c484881f00ba20d475490388eef3e3454144bd834a29b2103caa517e631dc7ca852f043639520d2c0e70ba206942f585e70bd212f4103907b0c5a18d45118a2505de07de3bb81f6840f081c2d487971cea38dc70542078ba217a4177862d0c6a081c0fbc93b183a19dc0fb918914aa255c51b4c1da31a294c51a895791061dd249dca7914fe19dc0fb42078ba217a42f385eb0c6a18b4177879b0d061f3449d82070d6a1b248208a7c840f156c3cd86830ea213d42d9872f0cb6005c14a8239040d24ee316873114ee26f44a28f4710561f4e4ab8f9a8f9b42ec53c8a7f0eef1b242d944bd81ce06942f485e70bd6174425e8a1d20f628ac50d82ef0ad61ddc2d487970ec61d9c14f838102e21f3450c86b5143639d43658a2309c240c23e6c79712751dde15189a5125a25b451487771432108462a8d69084e22045fb82e105c62d1448580bb0eea32b41cd87ab152221a43d1847507d21f4a3bbca2905de16cc35a8fc1153512f607381a50bd2174425e87970b521d9c1778763053e0e040b886b505be39d436587cd12761ddc52d8a2f14a638441c883f50ef22ed4485477790961124426890918aa28f46d887769277156c7a547cd85be293466b904a897b039c0d285e90bce17ac2e882df097a296c6f38986897b0b7c49d884b1676112442688f7121231547d391bd0d6a12f42d9c79b0d0613d460e44bd930e28f222ccc4b13c10ed616b8c38834b039c2d98a21076a18d431682ef034a39d470590230d0a11620d2c2ef1cf61a1425e81a514d207dc53544bd85de1f3453743b5948617ec2fc85d1165a28843c786350c5a0ed425e87051afe0af453486771c92148e39685230e4d12f63c780150032005c46e84bd11892cb63c78e751c161bf471b86cb22d21e021dad14f076a2cb452c43b586ae0ed446a8a68965b2cb44f348d591aa35fa729c42111b524fe00a8019127d35fe3c787050f0106962b0804f0d12136c30181a5033635fa46dc0150032005c46d4d01871a3d32596c35119712b461928cc6927f005c47945b38b66288246ac6c9222d16ce0738ad10ba20bbc2d98e7b11aa36cc49dcf8d1509235616f88911bce2fea2d9c0e715a216cc73a8a6e8b67039c5688a4305be1744177893b1a9e394c6d985b314a6208651783511de916ce2e88ad105be290c2fc85fb1ca629a43c788d50b1e16cc2da8abf192213dc5d789ef193e24fc14b88210e562b7468048d585de1d8c71b88d50d6a228c79983f51659394e52c909f1475235617787631c6e1ad472988d492770d4449d4e758f2a19dc7ad4db38f2a1a147674d4f8d0615846a84b7f9cee31ba568ca210ba20b7c56888491216261c5384ad195a217e42fd8a430f1e1bf43c08b7f097a0b7c59d88f71036453c5348a9b127e0af435a89f718731a143934b7f86ae24ee16f8b3b103624ea25ece4909792b461778e750ba22dfc33b8d51148629441ab82df167635a440d842118962b425bfc2df184a162a0a6c9c30cce14ca073d08101ca0534073862d16fd039e840814d01ca039c5bfd04514e9039e840814d01ca289c52b8a4901ce16a41a882df0f32209c59d8a39103613d462586210aba27920a6c0e51a9e2a04072863514f618e431b862d01ca29d4513908114ae29244c689c5129a039c364814d1506109c5bf8877103e36cc61c80cf0b3a144a61cc35105be40e42cd8c391cee1f9437c85df1cd536ce36480e5144e039c840814d15062dfc40f8a49138a25344c68e4513ca3db416f82ef04ee182c85989fd086a07dc2ae84f51b6540e66328ab301920be20a6c6c90f261bf43c287250d56053427a91469a9f039454080e5144e0d445248a5705be2cec47b87590d6a212484082ef20722a0c1c88d4f226140e61a882df167623dc5b1858f1036312c4f28449110226344e2856b0eda425c51c8c55089222042108533031e1fc456e8b27170619c415a9038a12f13d42ae90dca123033c289508181ca29b274dc3a11d353f261b38fc8a0f31b248e2412385ba048a201c4fb08053f363cc8eed15c2396a5d1c31701f203dc86c42b7804e0ada5c6c4c9171919463288ba292af00ec4ab4e9181423f325c4c73117112fe60398e90884f109c5fc48f58ca223d283bc077212d41d610b9090915301dc45450738c6a43323d8c7090f6141be16f918ea0db14ac036502b89ea40aa82fc32f22bd416e2479154a0b3025c8374fc3891e3f0a816c77d217921160ca88449e3b0f7478e4067853e019a814c09f01420f22802c6d10cb539e61cc8e788de31bc410e91009edb1b248fb4e8181620aba653c5070a71309e51f8ca913b1224652d8a2b13d21b8617287ff195115fe102865a899b) (ReplayFast.packedGroup 6 0x3eac86bc3bd1c49433685e90c78cee1e6c73a50bd8cee42ce3cd855f0e8d36f608f8dbd0cee1e6c74380531e4e42a416b8bc9215a16ac0a18d76a15b0b5c33b8bdd00f20ed41008f21049142a67918bad127e42ec7d5889f1cf936f63cd8e27228e141c618840d09e618842af8f8083ef19dc08f879b012a024c3a381f71b7a1c2c2d5861717ba1c920fbce270a0e34048a38c31221906960d281f6a12f2fdc84b509f869e14d284bcc55146d420609189e8a0f3206c6875041840a43d2816c031078536f60a491ed1c5a451c22a4cb1864a36f25f4c7970b5232c45f4837b1b8a12b457986270c4247b42af81b89fcf25244c489c115693f664a28985137a2ad274ece9d14413cce3428f329f9f149c0a185349f9747bc52245358a6a0d2a7e4c72f0e4a0afc16d4fc1946a36c403589ee9f1b476c3b94f85949629dc51d83f521cd3d7e35b8a1097df29dc51d8a7d161a2fbc2924b0793b2292c5038367160d3d6e16e8fc89e9b1dcc71990e31d713d1e20b8cf4973b0c8c5ce4f359442290c4ef8a0d06a2312a799c32517393c9e33f8321044938063168e00823f140408f4f0b94d60e5c67accf510bd3bfe1cb832b14193bd616e8a0c853f0a7c1c44ecf8a9233e6344874697a733e43b9448ba2de0d12229c62d17a5022e079808b1959090643b88490a220ba41738fce823f1cd425e8241023e114c2458b60823f047c7768ecf14853bb63c783529d9f047c77f848b08a625044c089b914d229c45358a6f072e1bb435b8773225e242417482e700ba1d5c3ac88750b92166c1a787c30a123e143d383cb11c5307617487a689171cd425e811f091607561368bb921ae1bfc00b8149069607547ff448b8a121cd424584bc97731c0413590d68917141c60e808f23b9114e39a84bd023e114c33b84150f1e2ee41808ecf1d82141c64c8ab100f2122c0fe801722c6050c2fd858c99331b7464c4ecf8f1e19dc6a885071c4e1bf47939078951b07f409d44538e6a12f408f8a8d0cee3b04229801f03fa2c1403a916306ea050c5a7834704ce0edc04a848b2219114e760845315613b06039820516092ac67ff80790286472a229c6dd08a61962546c735097a047c33b8e270d923e7432d81fd08a60c4c2838a8c88a7100489a40338da2114c32f80330cb5047e08f8a50912f10543c783011cda2eb208fc11f0e6a12f455886eb1d8229c420a878f15fa0c0444b4ec18dd61bb453586c91eda3e7435586ad229e3aae28487cc95632ac44858735097a30241208a709d373d0c1384e75864e1d226b0c4251ac13086610914e956328345588e749c4f19dc7614ab18e6a12f474d811f1c4e33cc55886771a9e3b0487f90ac9ab70e4c72a4ab18e6a12f408f8ab11486277c537867706ce356a713ca0d1c4e39d608f882b128226044dc8a711cea29bc3e9c2dd0fa62f52713ca43023e1cd425e8ab11c4e3a6e20a878f060239f4736c5fb1c930eb43c14e279c4e1e3c5684e27903e29bc1b389df1bf70b746254d7ba1d231ea3afc05d0ebd2ac63c48e6d156237126b5c4150f1e0c044c8893f0bf61e0a563c62d158d35a616e8397174534e601e80390076351a5f4cbe90ec530861d68d008f631ec40a58c209a0305245a38f3499f70eac75783ad00323aaa66dc5610d1235ea3d8c70904d61ec424386b298732c048954991875634e208fc735097a26443ca811f1fd9307624286ff0a0e2c040484991941a29bc4c88a7114d218b44a0898113722f525edc7750ee20e2c3758dcc97ab0b741cb8fe6965b1a0c6b54aaf955e0bda57ccc4d11fa2b1e16e884893231cd425e8241882a1e3c18088970481244e16e901491ab28fc5228cd7145a0e5c6fd47cd890e09b404642418f1e10543c18eaf075a09022a0c0f9233d0aee07c80f7152907de0fb8a0301ca17a42a085e70cee0aec7ec8ac68a8303942f48a1b0bce174477f8a230c5a28ac4d2892d143a25b451482bb14323154648888117ee166c694805d121617240f942bb8d061f320fbc1f7057615043cb8f5e8a83150431a80e50bd2179c3cd8677200e1f347ec8bd514f9150607285d11c021502448c67f1e7d1f363cd855b09ea1d447fa90088a8303942f485e70bd6150431a8a7f0c7e19dc3e68fd88a8303942f48a5b0ba2150243dc55b122515063cd8677200e235215dc1f71dfe03942f482bb0ba215ac2a087310c5a29dc53c89bd128a0d5c3f290410722261c2cd859d1216242402e88351d5231943f488091d35150607285e90ba238043cd889105ca401c224868510522f6a15dceff01ca17ac2f3893f0bd229342e88a4b10f641043cd87010d6a0ed42d9854083ef03942f485e70bd6174473e82bb0c5a18d42b381f714210aee07285e9142e17447004225840609cc127824b0576089249dc78b1dda2afc493ce27192912f625e8a6c91ab336c4f444bd944212f407380e50ba223545068eff0c5a29a433b863512763cfc493493b8d6a1b2453e904114fd235631a80e50ba217e42fd8b2d12761e3c1a9863513222be452a88d517592be63c78677180a2be446a877713c52be63bb8faa932318b43988e0b14ee27e42c386fd193a0474414493b8ace284446a8e7c897b288407384bc924f29c487f82e519f5237e4f08777996e162e6718ca8897b039425e85d11c0229c225ec0e50ba217e42fd84bd1dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e141da8fc111aa1e8471e88a323e22c447058b89167507e64538cf31c7a43e20eac0930f360ecc8b3825d05aa1cac165806703a9040e071813f023e3fc4045879b1f0a0ed4081838b057a0b1439386b503f2082e7e081f711a907e628481f283ef382c1a483f521f6242c47e8a9b208e1dca0f9c093012e141c367808f0416444a081c11f020613cc7f8879b21be0a640a1807905aa1c9c165829f03ab361411041b39b9a4372081c0930f361cb415e82d522ce0eca071c13f0116047c7f8879b03e6038c08181f90e2e06cc1db85090766169c2d58fff091643d20d9c717012a07dc385819903aa06cc28387411ffe023462c916683f3047c045813f02063fc40f980e303f213cc276871b046e0edc00a8019002e2eb446d90bb06260e5c8a088dc846f3ffc0a4824d069616ac8b7901683f31e6c0fc83b70a1208dc1d9872b0b4e16ac8b3821f853a43d20fcc79b043e06643a086290b4e16ac8b3855f0e8a142487a81f912a5087e0a48237068e3d0c1a6872b06ea459c57d91ec8207047c7f8808b027e07cc0718103043e1c5c38683b7012a0664385874122da459a10fc103023e3fc4045813f03e6038c7c283b7029206642088741043e459c14b828d0695104609f808b023e3fc40f980e31f0a0ed408183b7071613cc38d824d0b1e459c8358fc111aa1e841fa90fb11fa242c7a64349928a26144de8bd5141d09360a4850923da38b43e686ac843f0ed408f879b0e821cac2c786b503523f0446a8d5d0f41040e08f8ff1011604fc0f980e30f36040c375871703ee0ecc2c78f85076a087c37f8fc111aa1e841fa8c411c79040e08f8ff1011604fc08182370499040e09f814902060b6c14b828d06910ed65268a3d14f2285c500836705ba39ca126c11f049a138c27686bb175a236c49f8e7d0c5a0fd416e90d0849b047c0f9879b0e5606a47b4829f049a0d121d9ce0d0abe1882126cd9d15f6007c00b84331fe506a65fc8da2820704fc045811f1fe207cc28480e30f360524680824d064e040c0d4874b0c3a186c6e1872b094e38b2126c11f0292157c0da88d11e86459a0f9c5d10bce17ac5cf80151e46389400b86bb175a236c49f90bb066e20f401a888d0c5a324462a8d290b3622045fb805d121607ca071c13f0116047c7f8879b049a038c1db809502920ecc385850703aa454a1d9d0b709e63ffc1a590530526459c35386e881c7047c3cd824d200e04fc0458ff10a1208dc1d981f721b213b46da86ff1c1a3da48b380e311510ece6c787271ffe0c4c3748f69053a149a126c13f023e1e6c1268e7485af29645258a77206228ea126d0b3023d08de16d828d052e0d1210fce2500d61aea0fbc0951a021c2a09fc11f0f361a147438053027e17442f385eb043e0b5c0fb83210ea2093430682c70e5907de08f879b0d0a3a1c09f85d10bce17ac10f82d700a607dc109872d0c1a1d1a0fbc2d70d0a3fc43cd87470c1a07dc396421f975a236c85d839712ad04fe08f879b0d0a3a1c029813f05ae08dc190824d043e448211bc13f05ae024c08f879b0d0a3a1c029808b1fe208dc1c5821321a60ed43968d8f0492138c0ee829d22ce01e437481430d4e0d3c3a383b3149a28f453c8a1707ea18b44194237827e047c7f88299028608dc14f90df068908de16b811f0f361a147438053046d0a6686f834c846f0ed40fbc093012e0b0c790834d068a4354124413f823e1e6c1a9811f0f361a147438ff1027e0edc85484ed1c1a16ac8b382d91b6a0a4c14f8344827f1a1408f879b012a05240fb8199027e1c2c4a182370c4e1c94396829922cd08de27986171c5904fe08f81f703320e2c0a4879b0d0a3a1c0458ff1027e1b3c6d1916717f2189435384e312c104fe08f81f70a0e047c3cd86851d0e022c7f887470e9204fc16c8239046e459c28491ed22a61f340ed413f823e141c2088c61071605243cd87270e5e138c30b9153027e0d2c4b0c34f0766293452d9081142d0ece4b083b3126a26b44ba8a45140e25be3168bd487670ecc49c89b112f228247ad89da87670ecc16e89d3140a283c079842107ea2ce21d9c79b0766406c7fc496194b2292c50a812313cd07de0a480950f361a1474385091a02040c38581a90e8e186c30e8dc31c5a129c392408b823e1e6c33b81f70bce17ac045896121b2431c4b78213057a0b045e487270dbe2d3a4b7c96f02863c445ee88a900f213cc60d8bc892df0d1c1a68fff05722f224b0d0bd023d022e08f81f70bd6179c33b8ff10f363a1c0298f2721520b5c5e490ad0286427c08f8ff103ee17ac2f3879b0cee3a1c0298f27215236f42e8896f12c2084c1da86b50115258608f8ff103ee1e6c33b8e8700a63c9c2f585e721520b5c5e490ad02862c1a045c96105ba274c504808b14212c1e3cd8e871fe242a416b87470c1a2d9c396496f949a296c50b8cb913d1258667b8961072e2c1c5fd496192c228244b789da92c30e5c675896099ef0e5c67b4dbd8d923e720fbc677023e1e6c0fb8dbd012e13b41db8509219a42f470685a70b56459c8208e74a19b13b433b879b1d0e38342d5916717ba0b646da4e0d8c4e447c0dc8171068d36f608f81f71fe236f485e90cd21b238347e7c5a70b56459c28490409c1b1e6c2848e0d1f9e07f486e50df8a12099c86ec507011d38367ff837509e6383286ccbad11b6) (q (ReplayFast.packedGroup 6 0x2d9c0728507225607f429c865d19320f9c775915a81cb117405384fb229e122c0a4801f03fa039429c41c18ad61cec4728bf315d61cec4738b4516fa29ac02e8bb1137229bc53488750d6e314c64b901d0c5e32944c58a9b03823234578428f851e09c25dcca6d177229aa5e1c2e5151519d633a903d06292ee649d8b668e331cdc47386350e312d9e0ba8a0c95d700f401c853312f12ac63e58ab301ee354a467c0150032005c83d86bb1cfa2d9c46e47b194720fd453a45fb9c56290a22ec4fb011611722fccadd178117de49a89ad1496286c52383570e760b9447388e5010e36a441a8aa50d7a1afc74f83348b030d3c74a445d94da11742c0870514de047651082e50e760e3447388d9023a29aa2d6ca211a5e29aa2c0c0a707561c143c3457d960a080403c454199b20c44338445d814e1c1457540a78bf617e4053914e84cf239c472844917e618e429785410a61081e3d388ce814f099c2be85f714a213ec2e885f70546081c3d884bd0e6e23945f989b908ba2a944738b4516fa00f4053457d89f617442fb82070f6212f42c0873688bb24b450e852f0a6203dc07c8e550c720b9c5454267840e1ec42fb84fb097a0a8c2e88a3f143626b449a838d05ca1cfc4728aa51ba20c5c10d80f701f23954601420789f6022c2fb8a510bee13ec13384bd0ba2081c521873711ce23942c08bf30a6226e45358425168a2df401e805d0c6a112405b8a2114de45d47d382eb10ea166c8fa42078bee13ec13384bd0546174449d873b11ca11745f98949138228945088531071a03dc103445d84ce24ec4728635141a4214510426794da17dc528857d0b5a00842b58bb904ce1cdc1d58e0b08b9099e2fd85f919323b041338ab097731cec27d85d10afa290c47388e5168a2fcc5be852f1dc626e402e8a6b141a29bc2128a9b11b202a435f86bd05c60b84556457d875615f4853458191ca2fcc2c04821904228225dac77713a12e7e3b08a2082070b340814b678c5e4212578c3ef191515f655f857d15e116b62fb85d10b5a29b25a7c51314852ce615c86ac96530eb43c34b1f8aae3c6258acbdd17952c264d08e6313390b2e1658a0e960f019c84a4afb978629da4c8c1dd22b525d63408cd284cf3ffc13342cb8b0e0b2a4b0c65b0e520ae46aa49579432288c69b8a1c92a7081471c48f994a234dc53448d5841a2f02127c73711ca2a9474e41ff85b207fc12748ab80a609220fdc1fb0cb5115e35b845684cf005c1338eaf0689225e53b8a151f2227fa430ca7b14ea1adc54047cd8c5e30f23a0c55919611cb61c6907a8d9f0d5c47c88288d4f155458b46259f4e288230ec7470e921564193461b8ab23e1a309c55519f1183633e8b288b9f108410b80f318da328228cc7970e8d134e50d8a19144636fc512448b829211661d680930765097612e8a0e88ab20ac195443399da1a82208cd150ee10ed68b7834a87673a6c1a643498abe32c219fc60d0c261d1a16bca0f0597294c4ad89e08533296c50b895b13d10976522820b08b1093613286cf0d59039664c80e503fa173c0bb915a846f01d458f421f8d3633b43b9420b85ba283a091c62f1b0503962c68d7709461152045c08b023e1e444a3811f011617a40728be90f221dfc3758519075a0eac28081231ad60c04600889711b63abc00c86bb002a3c8c58a88dc8247047c04585e901ca2fa428c87910a02082c18086770246157c6a8420b8116047c2f480e50a320eb41d587910efe14040fc80531e4e436426c84d31f9e3e020fcc3231611048e1d683ab071639f44c88f23175a048c7d541f388423e8a0eac79b0d0a3a1a045c501011506ce0cc86288117047c04581a98ab61a0c58d41a5872e07da091c367024504fe16e8de68117047c39a808b0349040e12882ca81c7294c51a91af13f1022e08f8ff10f36022c09f80e30126040c0d4870105860b247058345069e3ffc27985a7076617440f941a9823e1e6c045813f0206038c1518ff103520e2c15e82c103662ee40ea84f30e363ffc5a7827722fe07740fc82371c161e847e088d5161a228c4558ad716962fcc5b2886111fe1dd48f88b550bbe21d47718b7d0e3e02ec55a41f99c16292c54289ff042e2fba0eac11f1fe2038c081808b027e1e6c0d48bb9217e1ad47b481d5041617440fc821f069e08de5268a3d14f206741918452843f1e847e088d507ea2ed46a2420b8582082c80f85350a4e0a748b386210c4e157c88f420b9ffe0cfc03384a70b1907565428eb905ad06ce6c787271ffe2d3c80f8073043d06a608f81b3069e3ffc27981d50ba206a470581f383e607e60fc8a4d147a29e47e28a7e83f31e847e088d507ea47c45fd8cab212e242a0f9ca59150a28ec75c8d2a83670d1c1a28143029645bc293410381c604fc08f8ff10116040c37587011f0a0ed47e088d503f23532081c0e3027e047c7f8808b020617440d9838b058a0b047c283b50eea242c48488a7105601740f9820b0d5a07e47e0420b9af6281a0f9c3b50d6a1d641a7910b203e07cc7e08e3d11a907de6b98774835309ac3568da302860d32081c0e3027e047c7f8808b0f36040c0d9838b05823e141da81a90e361ab47e088d50f4207e40fb884312161b0c35b86c123aa2d544a4898923d628420d4c3b5071642fc35a81a9041506ce071813f023e3fc404585090366) (ReplayFast.packedGroup 6 0x21cc17488cf1622211c6008ca10ba2107c20d88670ae512a61398019002e005420688c5054e18b43428e2511e60fd44758069175a1084329889d07720ed473e4273802e006400a88f3054e022c4db840d118a18b43428e25095223ac3ca82730b1e3fb4553889c84e7006400b801518e2453c1728272895342ec31683f50032005c00a888d107a00d42c9806b048e144463886f70d8221cc43c887705d22d2c5888ad7100a23f45fd8ca110ea176c20d8d1e854f2d6415384a906a639f2254c019002e005420688c511e60b744138bad0662453a153c019002e0054153808b11250a9e8a780170032005471282a711d63fc444e84a91f9a39f2254c2e50032005c00a840d118a329447942a7802e006400a88f3081a231471283f50b26144443c887d15ae20941538e7d03d60d9c7ef42a790f230544398b110032005c00a840d118a389447983f5200e3eac10b82a71c421bac27190b6881b005c00c801511e610dc33b808b136e14e473e900f1c4a2be47918593081a389c4678b590952401c7d583bd06622eb2254c6351c4a10dc00c8017002a223441e803509ee1bac5b688b1168a017464684490a2221d43ab82e707d21e9c46e440d803214e473e8677201e103425484b100ee3f245acc79b229d2be633b87950db6196420684a900ee3f2229cc0170032005404589b711e614e42c7859311d61e547844539802e006400a88f30cee14e447587950db62be416e873311ae20941f3866103ba42843b24af98db6006431a8659119e30c471b4539802e006400a88f30cee0d9c57c86350a72233c0ee8e271a1e0f9c5ac4cb1842e03cc6968ce31385329e2ad8ca6995716e471b4603872e0b743014ca78d063d3a652c3511ce5325636d8c9484e73fc444e40fd8a96013c18f80ff01fa09cc02244f78a4613dc85b4bc5978a313215bc2b70ee131b6028846498c3296c4f487771455136e804809509b606e6310862902e606e249dc4dd08c5197e23686ef0d350f7603381790cbe12bc1ee8f7300f10bce02e8b450ae21d5c288828b02c2127463287a900ca1f6c42b88c918c231b406882f3127624fc2244c6d801202cc6914c61968a144424e886b07ea0fa4362893b01a202cc05884490d2a42ba49dcb450a22127473b893b1565316e00480b1215e15d462cc4c108e5310679d8f5289ef13dc03b82da987b277c6548a20834b29c40d28a6e924f163c053878f124e2ab2497c871125d30e616783c6986f290c2fd8510876b1e547f683770eca2ebc8b1816d07692e9e5298a2f1c9a2e9a610c34b068a067c1094c1b947e29346be8a410ade2c943b94c19872e3d125fccdd122c20c6a5e3cbc715092fbe52f8a650d6e29824bbc977149d2fa64118515179328ec1fa8a76977335f418d4b6789e63f225abd05f1ba12bce2f7862088ab2fec1cb845512152bc634287950a7d1b663b386d915c12abe20d841f15292ab67b18a6e953f1d943b1837915c124fe7c5863b0d8924ee79682e10d8a18f631e84488c070d9c768460187820f0c1678ec488c31804053860284e7007c0fa82731832005c083842d08c1031617180c4920702cc0b08aac825b038419185591ed604b2227c2db05720af41a242bf8f62196404b82bf089e1c923d8c6591b6a1cbc227c44f186d1a7e3cb87650ec616f47b044cd81160c8450b8a4d05ba0c945338a710a322a141b3859309990a76183900101c20a7403c46758a1a022a2f4c367072e313471f8e4f1205158e1b3859316ad15061cb8cc90a4f20ac71f44e99ede197c10281fd20fa129403c43018f323f42112c04f0d0208920c0c18303020c5a178c2590d3d07065268daf14f1039e3d88a48814f13ec04580a70bd2039c557856282ff13a46bc40e7955e0c04073415382fe054c70240e78a0207045788d59155e39b451382e509f6292452b8a7b11b220a40738a13014e17a40dd8c9d195227f44f281b5184628e44138a750406329a0e0c50105e215040e08a55144a0b9427d8a47138226244a4838d0e76021c47388e500ba20d45528bf316c63aa42cd85268af727546fd8a0283830bc42a08aaf0382372450e41c1814e17a43c184fb0ea615ac0e0857b0dd60e2c39d88e711da23944788b4500ba2b745528bf30f6a2df477191d5127618d433a88d88af715ec05345418a0215045578af11cda0c04467454195e20bc45578e6d060213ec5d6893f0032005400b8635111a20f401a873b1516239c476805d15ba24ec2a08e7e927721d446e8da90eae0da42cd87c291bb1af435f87c28ceb39fc33a842506223362467c019002a005c46e4541884a15023bdc1b1078d0bc6557877b05e22bc4557877b1cda0c04791477b95e62bc4053877b1f1e411449d88cf153d2ca62ae862095e7029c2f487830b52067c8868af31c592bc605385e9155e2ade382877e95632adc6cd4aaf8f26029a293ca8b0c6e18e42fb808318b5029e27d808b014d12f665489e688bb458c293411d9c2a0342053c50109f6117405384bc81cb2d145db8aaf0a21029e07280a708ba29bc37e811c84df0b946ed40a781ca029c13747198dfa1e1a22ec0e50e321c1c22e8c208e33029c59480e50e32121461c471988ba453a2fbc7c318ca1e9c55880f71e3d039653680e509171c6453541c194360e342fb40e59772008470d81c10e76239c5a284fb14d6))) (q (ReplayFast.packedGroup 6 0xcac0ef87c30ff6045417d8515038607c456083f501ee236c3a08bac822b0c4c85d80a7136e03442ca8019002e005441e888d0b2205341398d590e76239c5db88f10f6a0b740ef87c10fea2394552832b0b2623ac8a7878d0b1e0334657850a81a3006400a801701a2227417283132176029c4db82731ab206140a6888d107a00d439d88e711ca2d1402e886b08922a94288823f0aea15cc1e88dd108ce123c0e7862d0c6a37f435d88cf04ee1b4483e40d184e635640c283132176029c4db82270032005c00a883d006a0cbc10c82dd05d20b9c66a873b0186239c4778b4500ba21ac5d5851106e215d42b988c502aa0f3c1fa8e7f001a2acc3f687db0f7204dc068804d035a061c08a42198032086473e82731ab2061400b801519aa1cec06188e711ca2d1402e8bf30a220dc446283f511b63e5c475837712d63eac65b869486e339f4101897b1a660c2a10cc2731ab208646318f2284331d4c18990bb065e09cc6ac8185014e26dc0a68019002e0054446883d006a20bc20c873b11ce23c4566886b08921ed42b983d10c72077c24783712071061600b8019002a199447583132176029c4db82731ab20534446883d19aa1cec47388e5168a2a942888185113a0ebc4e382e51ba2063c057844907a22a5c2e983b3175906161398d590e7623c43da88e5154a239c5db8cd5002e006400a866511d6053419783ed07860f040ad8185043202646878e7d1f9a453a10cc3132176029c4db8b450a2221ac0a68019002e0054446883d006a219c10c8c650f861fa43e58fd51b120f3c73f4867862642ec05389b70032005c00a888d107a174c2608bad1faa453c3f787410f520fc446d43ed865e005c00c80150cca23ac1f683132176029c4db82731ab233540b0873b11ce2d1428888e5154a19940a68019002e0054446883d006a0dc41f8821911b6174c34acbad0e82453a1f6c34f062642ec13b914f0f1a2b843b34219968a144443583ed091e15dc7ea80b103161fb43f587a7152239fc10c831486e333540b0873b11ce2d1428888e5154a223441e803506e2319416e8f951cba11240e783d11565199618990bb014e26dc1398d590032005c00a888d107a00d439b88e7168a017443588230a2221d45b187570eb60a2c24e8c650f861fa44318fd5079e130473f84730d2a11220a6c3132176029c4db82731ab2006400b8015111a20f401a838b0cca3c8c39b88e7168a0174435814d11e6164c2b8887520c21d5c288834f06d212741a38c6507260e5409787cb0aea1304857414d829a1cb627c8bac8ccb0c4c85d814d175a0e2c1d9d09d229d05361c583132176029c00c8017002a1994475814d0e5a39f400a83b317161b2c0a7816d107505361c98395029910362068a9e829b0c4c85d8019002e005416e82731ab2029c4db888d107a00d439d88e711ca11245528bf30c6e18e458e8a910f4603dc0a6482f84e62b9c6ac46658e5a0e2c1c983950cc90ece00b80151cfa0ecc0a7807306ea3602332c2731ab20c4c85d873711ca2fcc473886b00ba029c4db801700320054446883d006a2c743e58665069e0da41b5834718ca04bc2cb88278aee124c3ab4665802a005c00c82731ab20c4c85d80a7136e1cdc473805d176e13c473e888d107a1d6c6d485990b2e1ad463286c317da1aea278c88d107a313416e8367153616642cb82f705123192189c39706250f4e2ea8dd90a5e0f4c23943138eda0edc3328f23104e1be441788e516962d543ba88f10f6a2a94473883500ba006400b8015111a20f401a8313113a0b941ab8dd707520f0c19a87d51142054a189c82f1742006400b8015111a20f401a86651e4638fc73e8087104e1be44728b4b0dd6219c46784f1113608ac4498cd1062522865f98aa515aa03cc17482e71caa14ca44dc6651e4620bc4728b4b0eea17445aa88e700ba2d148a7801700320054022888d107a00d478a8bad0e8214ec46d853d0a0223cc4db90110ae2176c145889a90cf2dd44174665905e23945528b4b11da2b748a783971f9a39f47ca832b0ee619943348dca905f09cc39b8d58904f09cc5a88d588e83005c00c8015008a00fc2a186d989ea1a1c231453995463c3a206cabd0db10aee18c831b05d20b9c6ad4273802e006400a8045007e09cc46d8ca7229d09ce00c8017002a09cc29c86bb104e3eac15d874111410aee1398015002e006427c8bad0a721aec2108677081a42ec15d8ca1116e21347878bf48577085c2108019002e0054446883d006a1cc431c86350c6e3e6c467882d105e1b244028add109a196c33985331fd6077473082ba904f09cc27c8827175914e613984f9175a14e47d58827a1ae103485d82730032005c00a882711d613ec4db85d50eee22747f8914e904f1a1420690bb04e6006400b8015111a20f401a914f0f3615443a883211cfa150616e85408a732d6431682730ab213e45d68421081a42ec1cb861b180e389473e821719422b7c7ca440d84e6103435d86771aa215448a7440d802a005c00c827309f22eb4210878f0c7e18b420688a10c363bb47d58e7d0953320c16e8f56881b005400b801904e613e45d68421007e089c1de8ca11f5622c412f82a788920b7473e42738032005c00a883d006a23cc20688c507ea0a9c342808b1c4a18b44db82730952164c1238b5b0a2231c435b86c1038e) (q (ReplayFast.packedGroup 6 0x3923edcbb1168a2dfa3ceca0d14a2332c4ef4797875a0eac00a47419486174404585c50e821dfc3c182c9075a2bb400a474194e2022c2e28dd31d9e05842c78a5d0bb617644c08941137228341cb82dd0e5a21cc552832b1b66277c0758e168e5b144c28880cd0bf62b444ef46e5848e30ba36cca0518aa2822367ca01193a28aa35dcd1d20211a5641185110176032c063894e8d0309b41a546659eda1b246de86ab0d5a3aac00a43a38df20e8c3b946478f26419a284c4ff09fa023420489748a0f196c32c8205081601e2048c593149d023e2848507011b0234048808f002916be3678b568a5b164c52645218baa299228cca911fae1f0228ac76d1ba608fc16e8de517f5142e4ed89f3145e28fc48e8a5289e30b9450e44af8aba013c36c449584562c942b740fd885603f2112c31f0449123e2ff85fd002911762ea8d2a88072a7c00185bf06f61d9a1f6c6d107a31d8c32c84af18150ece2a28518875f0c9c3a5439f8ece16fc6d0439d9db627d21b8cc5714110c4e3cb86cb1c6e16f42df85a90eca2b841488abb0dfe0f9435842a78f2e0a4e71b8ae10d961d94148917084ff20ac424862d115d08fe52988df14450866881878109be1e0a104caef0a422ae2103c3f513ad063627d808a82c31e541bb8767031a05842d7808a831b0ddc3b287670966017c00d81771b4201e47a080bd20ed05de03981771d6905861bb87650ece12cc02f8ee105262bbc03c845d02ee075c75a4045943228bc3bb89d6808717bc558403586fa1d9200cc59b0d7a1d5a00bc047092900561398d590086389401f90bb0e7e23945528b4b11da2b7400b8019002a0114446883d006a3c5410b8397041e0c6c7cd873105d22fec08a87730ce21744296818f0df22eb4548853b0f46106c46d8543229d04565ec86f7098a19ca01fc2731ab21cf447382731ab22cbc00c8017002a00fc462862d022a3c8c2248bb10eda010c712883d006a201456e8161203a2cf4316821716da0ba41738d091782131c1e682070df5058600c8017002a09cc01f88c50c5a029c4db81151e46112416e8e7d1762010c7128dd500ba2d14446883d006a07740f0816111e60b945b6889d0dd60634683834f06e63ffc3ac82db0d6a09fc47141618b26208c8bb851107de191c481875c822b006400b8015007e231431682a71762006400b8015007e231408a86b5161607743c58e5b22c62eba08ac2731ab21cf44728aa5022a09cc6ac80431c4a005400c8017193a22741bb897b1076341c061858f19aa23ca08ac017007e010c104837d04321d9201fd14f022a005c00c8015007e3fc447541158032005400b889d04e63564021879d1c4900fe1398d59002e006400a803f11e61cdc473805d014e26dc2c99061002e006400a803f11e6029c4db82731ab21cdc473805d0ae22d1441181610b261d5c145883d111a2b3424e87c7118e31943f487c310d618fc01a832f1faa0f3c73f88d90d8900fe08a803f031b006400b80150f26238a08ac019002a005c44e82731ab21cdc05389b700863894446883d006a1cb44728aa5042e37441ce839f05ca2fcc58e8db91f6d00fe08a803e80972394552821711da2b74336873106320c540c686370ce63af45f9880512c603cc07b8e551566012c54c4115814e006436486fd0d5a1aac24484a1219100fe0218e25042e09cc6ac81151e461cdc4768add014e233c31a86f1220219c4263823f069e010c1398d590032005c00a803f1e2a0d9c73e8d07040a472c4228fb3060e0cb48368f511ca62eb211fc2731ab21cdc4728bf311ce017405389b70032005c00a888d107a00d448887590b2e166435f84f90f822eb4548814d8bae3efa08ac0431c4a09cc6ac8019002e005439f88e5154a327444e82191b0d03465a28e58808709cc6ac873b0086005c00c801501a21cb4479404391ca2a94021814d1f2a08741958bf311ce2edc02e83132176006400b801505ba045435d80d111e6029c4db888d107a00d463b8b1d0f962b942788e29229e23ac467878d080508663c6914e8087005c00c8015022a1aec73e820301a223cc1398d590e6e23945f980430d02236c6678fab1a5a1cb2021c8f10f6a239455281150d7639f410180170032005406888f3029a223401f883d0086092c124831f059a3eac1e381ad09f22eb407988a1043a0c6a08ac62d062642ec05389b7002e006400a81151e4609cc6ac873711ce017410c883d1b520da40a68087111a1d5c2cb87c30ff62ec411388f5089108660a682731ab204547918737062642ec05389b7010e005400b8019043223c43da88e5154a23b456e88e7044e223441e80350d82409c35b87c318ca1f0440a862d047e1d541b882e71f490dc631688cb0ff621ac0f78b4308920ba455983cd079e19c43358573043a132437d423f87820b4c00882ab0cd908664738bb700ba0b741b38a9b030b3ee42244115802e006400a80d111e604542dc914e822b0c4c85d8019002e005406888f30f16377473e90a71c6e2274467862f04e6426c6ac40d1862642ec00b8019002a029c4db80d10b2623ac8a7878d0b1e09cc6ac81151cfa3fa47518767119e0ddc7b0889d0dca0b947b388c4822b09cc6ac873b11e21ed44728aa511ce2edc5a283132176029c4db80d1229e16542c8814d044e006400b8015111a20f401a82dd1f2a) (ReplayFast.packedGroup 6 0x3df450c4123824609741ac8e8f0c5a3df441043599446294c51a861517a10cfe50b8a79145637bc50042cb94a60afe50e8a091bde27ca12eca35140a28646f789ee8247291450d89f11bde281a022c11f0d0a0c9c3ca874b023e1a0c34283d104ba15947f88045047e3a3c09182bf13a627644ea8ca513a10afe747823f0c5a173c5da89ec84bb047c34283d10f2a154412491070432104c29186eb0dfa097215ec3bd13b9097611f8a21071a3b9c6f88bb484931e543a78c3a82ef28847058c1921fe20f2092ca6714be28c44fa89dd143e3a2c52041238a16282208fc1250f2a048c72d87490e8e22ac0bb87950e8e1d24092811f0246396c7f686cb0d6a0f4412483270abe153412e8a1714f229fc51587cd1401097674783d10f2a086420985230dd6382c3f8844909a62b74414838d224a038c75b90310f6d09263ca81231cb6049408f86cb07a205dc3b687471fda1ad4124855f20463a3c15e825d1676281450c8df313dd0af644e862f06b2289212ecad9148509263ca87490246396c092832683970e4450f4177824a1e540918e5b0c39049608f8baf0f2a048c3b38fed0396306436587471b66396c1a7815107a205dc2a289470aa20494124881a824b306474786b5236e0974092833f10921ccc42587f1106e20c44268ad70666309c57582bd03ba071413d8849106e0cd4399883110861ad441e8317041a02d415f82cd077e027c7ba890484933a3c5528b3b11420b2a0bbc11f0f2a048c7f686cb1b66396c1e8824902ed0cfe44e825d0c5e278c6258a46857b193c6b18b228493047c3ca81231fda072c60c86cb1b66396c74783d109f62bc46e98e0b14422124399890b10620a642de872083971e546d981231cb63fb408f8baf0ece05c41a786cb0d6a0f44053806904320cfc20982bd0a46378c375871300a6382c510838d1d1e2124399883d106e22fc3f388251062271c106803b066a0ccc89f872112ee09240e5869b04a6077423784691bfa358c4d0433f867e1c3c57e433f8be60cfc65f410d98ce17cc08642bd87a205de7058e8f115d04962bd8a1a8247047c37186cb07a21e546198aef024a1c4c09180690f021dfc29182bd08c20b6c1eb82188247047c3718aef157e0f443658c330c2e048c1eb81771b66145244ece6f141d185e3ca81771592047c3718aef07a21b2c61986170f2a1d1c2a681771ce9185e2c783d71d1e0f4430b45159ba6227428a8c60824b047c36586e315de0f44619812507ae05dc7478db31c1622be39988251e69148e3c081a70efd04960bb87950e92048c0928d4f064d104e00a84610e0a2bf2092c7950246233c0bb811f0dc60f443658c3300ce2ebc35a85230e0a005403483d115de163c092879505ba22bc2098a45076227c2209ce0b0b1e23143c183ad0892235c5348829082523162e881a71b4e2312467cdb715d92316705844909a620a44408ba718aa3ada457caef07160e346d384d28247047c36583d102ee1e543a386e315de2afc619858f0d6a22bc73a854d1ba6048c0928fcb05ba0e5c70590491336235c1fa8db0915f1e543a387491157158419348a18c5e1c82091ca79149a048c53f41778f2a1d1c08f86e315de2afc1e886cb1866019c5d786b502c20d4c450806902ed22862c781770a92185c8b181dd11420b9451548a19c163f2c534864b16b6228c1fa8aa51d6d185e705884b16ca30da0bbcd3102ed16f61d0912888bf3c1452f427f9d1e09fa15fc1d51155047e3ca87630eca05e43a385bd00f20a5c397861708be155408f82be8b7b1e540bc80770b7a17042558fc907ae0d4c1c043d18db619dc3ca83d0913b285c4e98a0b140628243d8c5d50eed0a563d882950cb5226e33c8c98912727ec35b89f88ed718e422481cd0ce1081e10389d88dcf16e43b545c7863e3a9a274c01f1ded0dfe4158af486fb19fc65a42bf8ec6171c3b24295857e0a5416d405f85b61ca2001c4e906fa0dfc001805e89d31e34373405f95c23a8a007c05f0da23fa4595800f02f213a2373c7650ece1b9c57045f58dce15fa2f9c5f30be9137e26f8460911b0e2c3c0487f8d9238622fac5f50029219e2a88b1a908b09b432c882f1e3a400a38ac6830e991c0638b87150c56066c31046a58dfe1c0400a46a38f86399c7ba46079de21d5a1d8c2dd17fa181c56941a58dfa1b2c6d186c90d461c0437f8015034a067c352834b076120f61728ce0834b06640d386eb0d6a019c886870f069e29bc422838b034a2ab441e484586ea0ec241ec91b14f2285c3168912834b13e46e981a4905f1ab426c86b08183030404b826b068a0b24253c5030a0205a635686b3094e1222060c0c1060a0c1c8b7816906950306060826d0a0903061a2834b07da067c06080150bfa1c1c79787430a761354359416982d22ef209fc13f17f51416282850301191f6e1b38f768e9f37143ca85c11fd91d062ac832301be04a2396ca4314420b9463846e193ae05843708a1887af022c2e2879507ad0bd6453887710922c3417a851687db0d2c1a2819f076d0f5e04585c502c2163c3a0868507ae290c5068a5105ba1e743a78a33065232444408a6911b20fb453543d7948601a47c48ecf130225044dc8a5d141a277c53882dd072e1cb44398b4b154a211c59d87791dfe3e6c7e98573039e36541eb40e5968a1f6c28986b510fe)))) (q (q (ReplayFast.packedGroup 6 0xeba1d8c2dd03d62cec83c43af9c7e0d9c6d6435981be3dfa19fce5f14e10c4e1cb8a16858b0b14111411983d23ccc01781e90a9a13e4280831303d21534198879b0cee1d2c19f8119140224944b289eb133a27fc4b789f88233085c280833f0a06141408c8a17141e159c1cb806b107a1bac8218a031b823734580807521ca122208cc33f09f20b741ac81190d4a1c5c0da8b20823313e419f82dd06b2140c08c843102ee03fc2f8853a823313e419f82dd06b214142f690e50232373412e4359842e382c22488291f3635d47c24119867e13e42808503023214ec21884cf012e13743148621036e173403b84b315d1046610b80e90232270c46880e50b1e29e453b8945130a26f4153433f8a06191c2f780430862005407f853a862725044dc8981148628cc5068aad14de27dc16e82a706ce39cc5388a6905f719dc6a842bf8bde1dfa153c2dd0bd107a615384f90a0200bc0f442a78a8a0a9c193879b0e950a9e342833084d3045c2ca8ac50fc5097e3168ad884931d1c7f2874a83e717f483241e9955a29bc5068a431fc2277a0bbc50504d2129a091c7070e12005208fc9d318d62752034c46d135d011616f884a805f047c341868500aa0f440bb802f049213e412f825d005e047c34283d10d0601540bb84f904be0114124818d00d227e4511845f14a629a453c8421054e382c3294069805e047c34283d10d0601540bb84f904be01142e88249031a1e5409180691a6e1bac6a4833f0baa07ca071c9f50baa2802034c02f023e1a141e8868300aa05dc27c825f0492063445888b9176e20c4071802f023e1a141e8868300aa05dc27c825f008a174412487950baa0cfc74e8afd0b721c343b1402f82ee00bc08f86830d0a0f443ca8a45145a27c431681e9147e01a46828a4d140e03946bd41e98842194c50d8ff1148505de0bb87951bba05dc0b0802f023e1a0c34283d1148a28b44f889d9143643a431682e50b9e20f451f806901ad05de017811f0d061a140bb81e9049228b44f889d9140e12ec874862d008e0b7457b41e99d1e05dc017811f0d061a1431682bf145a27c44ec84bb21d207a215fc11f0d0613e40bb862d1d1e1a1415f89ef13e63e0c4e842bf823e1a0c27c81770c5a3a3c10b82bf145e275c07987ff06310afe27c81770c5a3a3c15f89d30b9e282215fc1770c5a3a3c0f582bf1bde275215fc21703d3011c57b4177805e047c341868507a2283c4fc8a35148a278427c8cb114a500be28683d10f2a05dc03481e9005e08641898fcd124e0d642098a690a460fd437582be805f00bc0bb80690a1a047c341868507a21e547f883b50aca0eba017c17700d2047c34283d105f63fc41da80450ba200bc57683ad08250bee0f4817705f60c4a1acc18d07a21e547058e370d961bf470e86aa862701a408f868507a2011474785d115fa30043758e0b17060b2a17dc1e902ee01a428683d10f2a07e449382190826148c37586fd1c1629a41fa82bf8a22235c2788873162234da0f4c11f0d061a141e88a3513de18b40f48aa7143109fe1c6883c83d3047c3418ff1146505de08f868302ee1a141e881e91fe23f3412e41e9823e1a0c519817783d23f340f481610a1a1e5408f827f0d0a0f440bb8fe90b1e1cb213fc3d11f9a29a20f4c18d023e1a141e8804503e607a46e98ff1067e175416541e987a2047c342818d03e601142e8879503d2283c10589f914d229e47f88545072e10bc13f8a230e9629cc41b8351064e38dc19985bf04a21c4438b86a5036a30a20f4c62d023e1a140f48a1713d60e5c10b8a0d107a3fc450141e9823e1a1431683f50d060f4416e81e9124a267450085d9072e1ccc42589f7106220e47f8831523b20d44651831319e2106c23787d083d30b7410b80e51f3607a20f9ca5f13ea299c50582dd042e03947cd413f8f5e2952091ca53145e27cc50e8c9d01ca377450440d79d262932022c11f0d0a0f443ca804500d2035c50789f914f2085c21783971f2a29cc4158e370d96242c3b2877902f229a43758ae105222aea06bc0d7024618b408f8685008a01a434183d1027e1b3c12481c103d1048e08f868513d6048664e8a031fe2283206bc62d023e01140348685105a2b7406b8a1723a6410c1898a0c81af1e541e8811f0d0a1a0c022806901ae20ac4858069023e1a140728a01072e1de437689f7062627ea072c82d15ba20144148bb10c5a085c65081eb219e10e459e40d7946a28144f78a3d05ba07ac10b83971f360ec441486b5176e32f43b24045823e1a0c34283d1008a092474780d7146a3fec75b40d7808a092408f868507a21e5406b89f91446294c21086531c1638dc2dc8a6881af0114124811f0d0a0afc08f8685008a092406b84210c5a32840f989ea81c7282c1ce8a1e81af2b743168e8f0fe1011608f86830d0a0f440228a3f148a28b44f891ab042e10842fc8884808b1e540918fed0b1e047c341804502121a141e880d712e224c451a8a0513de26a416e83b90c5a2d4c1fb81eb0c16106417d80e50192200435140d78f2a048c7f6858f023e1a0c34283d106b225144c289bd141e082c4fc8a5302421084440888511122b3c5a28bb7182a2b7441880cf1dca182c06b80e286b31e540918fed0b1e047c341868507ea14444398bf318aa1b641dc89f28247047c341868507a23a3c1ac8123143a) (q (ReplayFast.packedGroup 6 0x2fea051c0430ea62f1c21b81e910c2382c60788df11421cdc2108d3911ce23b44728a8b084e305456e8b4b17e6028c3b5888d21f2217c5d48c9b1b222a4405b88650f4611d41f587c880871d4c0f488611c16010c450841f8e6e108447688e515ba2fcc6fa4043861e1e4c3a981e910c2382c46f85ef0e7e23b456e90990efe010c0f9838b0dd60054043866b0cda05f420f821d115d223633882b50cd515361cd902c83d3255c450854d03d2255c450888d0a8a0c3a446c95711422e1427c888c805b00b43ad42738f1e10540f98272911b153436f8893008e1d4c0c68bef1c16303c46f88210b2609a44b18a73130a26f435f88dd18ca20cc1f4888d20d222c2446c753031a2fbc4108593181e153436f88df1126011c1348963137a382c4c28a730d7e22344478ca116da41cc20f8691115e15cc0c58576906720cc46b49638d6e1b0c1fa8c711312270463288338a220b9c17488791566305425c454d92ae22842a688330ece301c49fc79b061d20ce2228957114220cc1fa893e90670d9c22289571142382c41981eb1e66224a4abc75312ae06345f749578842382c187879b12ae224c65083bd11621b7c22482dd03a21d9a4abc30f0ea6108470581d50dbe320c4408bf71216253c5e38eed1bf21d9a4a7c397045524fe27c8820924f1afc6568e331e56217a455ce0b2286303c46f88af115641cc539491da1063f42481c5991b2d23d616e8b531bf523ce3c988eb988617cc3bf48e385a60f1a46fc6c10d7a29ca46dcb4d0e7d233e6158620918b2cec4398822911b21dc42482e70d29111639a844503aa0c3a222c893042e1d4c4308a73088a2234191820b11b12236222875310c2233c53988d9118a2e1410544458ea62184222875310c223140ea8a68888b22c44148e0b064a0c8c22287670dd635bc7ca878f111923462c982f2919f157c18748c58ea621843d08bc70f1e1d2c2af8a688c7b0b9c31e48af915e29cc3618fe6915f1afc35b8fd891571adc36189c10e1902262ef80889143295435b8a529043291c35b8a448fa328dc35b8a348ecf3d7c50746df93c61adc4f046138be61e12306c2d920c517fe36f8bca80e32f6437b80708bfb1e6465545a58dee2cfa055c5db015515ee1b3857087630d3c1e24219944206a451083b1217a08621d8c219076214562a283f28763275450c83b11436014c10c8a1d22c210841de853313da22044448f27176e1f9c4188a030af6256c06683bb16b90fce33b8b1a87630fcc4f682190cee0ec43c78de31aa214fc2d28a190ab228745018cb113a90ec628a8a030762169610c867707e627b429f860d143a286408391388a2b00bc51483f313da085c515892d134a25b460c842e87e7086433f886714410ec63cd8a20843316943b385fd09f217f42d283b10c2628643e889d5143a45842108533110a222456e883112ae1bac3bf87810432069c1c5846115aa0fcc1908e8e87630ec44ea85a513da17f427c8a1d1bc614521d8c5a51442288c4f6862d03f2280c4108147076116962ff8a1d005e28a451585fd125a26944b68a210aa21e6c2d2868503aa1d444ea83210a82280a2d2ca210f3617f42a885ff005e28a451589ed042e228434185a50ea230644858ea11056280c1918bf89143288c2fe85ff143a28ac3168a190842328445b884d1e1e13ec50f45a594421e6c2fe85ff143a28ac60c8bfb045616922ffc4f90bfb022c50f85fd1456288c50d862d125a26944b6802f1452164c2ff875710ea172436087c30f8209044858f1317f630242ed8b728bfb17f451088838f22251a2feca230116287c50d802f1452164c3c78a1907ea091c28886b50d6e21cc5128bf3108e300437e85d10f0215cc68d8467215617f2410c02f14511ffe2ac874c8fa3075451046678e62199c18c47cd89ea1e563438cbe8b9716242e542ab89920aac3e547678f222882041c5750ae6316c09b808308e517fe50d859311fa21dc5fb851107ce0fd450c85ff144242248158d3f143917fe3418a212112156c50e8d510baa28aa2fec5fd0bfe41ea28dc51b0e9f07f427f47419c162a2a396c59d01963352390c73b11ce0174389c59b23662b32387c875003231948f386f50ee5169650f85d10b491c367eb91f28e1317cc3c146d99ede141a367ce41171909a60658268800b001449f46a38eda3f0232fc02712050c0600f90c4829f18d432f40d98b720c02046c0d9011905060a0808c828b051404640d581aa02320a5c14b011902fe05f808c817b02f404640ad815a023200ec01d029d006e00d814e8203006c08046698a7617fc2fe81768ca706ac311461d8cd20c6a1f8c59107e22b322ddc0dd0b7630422b1c2dd0ac5059e0b881670d01185e06188228c2b0e5c5424273891e392413945f9827a2d1a2e7c5311102017432a45c38eba030c2c785288a6314c462a80f313ad149e51089df0eee29420edc1fd03b5148e3c887830f021c242f94515877a286227fc4ff09fa0232285c58f1891134e39e84bb91da23940258add154a2fcc83a8ca101f21cc456d8e711b2a1f3a179cb4505e6144a21cc5d5110608aa083c0550e820c8c2ac8d17032e13fc27c8106885f149c7ca43d781260fb21e8c62d0456315c48582e705d220ac679831b235a2f021dac2dd07690de61e88379157a2bbc3b143d18ece170c6d043b583d6) (ReplayFast.packedGroup 6 0x28320f2c76d06262d420d9cfff0181047e0d9811f07e507161de89e28367071408f8791185a07943c182c90e061c5c0d9801483cb071438285f2838b1e4415f81e50f22047c3a5832103f223ac0e2821905ca18b41c681e913a239444f941e98c5a2a9a0f2c1c50c5a1e4408f8c2d11d608640f28685154e27aa0f2c11f185a1a140e288830f22047c61681e911d6029c08c862d005e257410c82cb10921fc42248b3b04ba20dc56b880515ba20a440d842117062f7c5558b0922860e74589888d03ca07b41c68c7719ca04c46fe87c107d637a41ec41e98f2223ac74741c5838a1114479870319f507162c3821903d200bc53b910b141e082c0538a5f128a26144de811f0f2230b41248685021227e45e88829105601745db88351dde210c677860b1e2e33940e28dfd026204cc09a85970f461e9c3ae87f5101a1af40d8825b059e0efa0f4c1e907161e4408f874b064227e40fc89e1128e28d410b83bd14a609cc2f7821918020b9466f8a7283d31e443c18d7f0be5047e2d982190a8a15442af80a7063a293c51f89db023e28246f0822e823f151418e85b309e2157c4ed8551147e029c527855b145e047c1c5879103d22964001869f185e1ad412f41e989e208644bc89391362164c6388c2f06fa27cc0238217126620f4414882d0c722d1440281e904620a04119431d8b66086408f838b0a8a15442ad855f0f22029c18e85230fc620a44408531005e0b942c5837d22e6309c654913f0ac226644ee85d30b262e8c31b83e911ad162e3068c850431148e18e85b30432047c2ad855f0c220b9422486350a46162c4f146118d92445c2f98c00863b16cc10c855b0abe18442d982190c5a0b9422485b30432029c3c885450aa2157c2ad865f05ca14c42e8862d023e0e2c414885d11621c7c5938d3b126228b451889d70bae03cc4ad884b1eb20c745028b65084a1b8454b80c717d1197e31688810b66468410c45b3823e0eb41d580150f2217cc832411f888a047a2b0ca31140a28b46f089d68a4728dc69689e283d3164c34a411f843207a4291855b0abe1544053802f023e29f45308a37148e278c6f08a111dda0ef44fd411f83d215142a8855b0abe1e4408f44db93ba0334520411f8c6a029c26d85b31676212c399856110e6206c3f0884d106220e43a28531227e17443c287050e0600540be811f0c1b274469689ee823f3b8c0178219196a309c13f838d1952271c10e821b22e6274c4cc89dd023e03dc78b8e410b262c7413d8e6a8b670b9410c45619096213429885d10f0a1bac3a48685170627ba26dc6350432085c172884b0fe2213456e85310ba21e143759100848718d455341e98a4615142a8855b0abe1e440538a2f149e28fc4ed8a550c6a090c2c981e9088a08646f08a0906fa2a9c4f944458f22105438442438a8a08be0178a5883d307a437240438ea618345e3822f10c2090c36f84450d6e27044c480430fa215843418e0b181e2f543b38323127e1d42187c753045e218402187d102121a0c35a853f09b5090e08480430fa21d4c11788610d061ad4306865f0a920c3c3cd84f50b661d443978725048624ec385465f8ea608bc430893f0ea608bc430810900861f4435a84db861e1a0c27a855b0e5e1d4412184da8c1b1d4c11788610f1e010c3e88947061d08be0218e0b181e237c3a98755178e029c5f787c90c1a224c39c88e711da0174435880515ba450c3fc822f1042164c2b88b63159a3354224828b18ca01943f488cb10ae3f541e7865f07f6071c75e86b71a12130c37d422f845e1d4c39c88e517e61f243aa8bc7014e2fbc02187d111be0c3c27a87930a9e22942c7862115e617cc45082a3163a24ac45748a580861f44117830f0a9e1d4c3aa8bc70f260424306873911ca2fcc4768add100a239c02e88930f92029c5f787351c16237c4888c4d114a0d3c3b3908b11422c7449588af1a120774683422f8f921fe470587530e7223b456e914311ce1d545e380a717de010c3e88c0f0dbe23444108557045d1fe646f807b00fa01fc457422f8ea61ce447887b511ce01743aa8bc700861f4435a830f09ea1e4c117876706ce31342c786210c5617cc0d587050ff20f22117c7530eaa2f1c187879300861f4427a86b5045e163c31085f30e0a42fc3c0422f81be1d4c3aa8bc7061e1e4c02187d109ea183439c88ed15ba20144498e0b0d6a24441a7830b03ba2db410b86eb045e1fe6166872a8c1b0c3c02187d10d0e1d4c3aa8bc7014e2fbc35a84f50f2632fc30687250be61c0c48e80151042164c63187670e7a335447380c300ba1d6c452834f075a0d143fc830a8eab1cd402187d11c161d4c39b88e711da239402e8add16961d54010868700e22fbc44980ab124622aa3aac0430fa20c3c27a873711e21ed44728b4b11da2b744738e0b0d6a1d5444987c900e222ac1cd80310ee60f1c37589148f931d4c39b88e700ba0dac43a875b1042166427d8bee8eab089c39b88e5169623b456e8e0b00e20e5c39b88e5169640dc47887b5181e237c8ea8087204e1f044578815014700c4471404380861d4c5e381e910c21cdc47388e511e22d145a587b501460e6c01887730eea35bc2ed8bef09f620841e183f50eaa1442051c75300862f1c4728b4b206e382c4768add0b4a450c473805d014614ac46f88af00ae0dac3ad85990faa))) (q (q (ReplayFast.packedGroup 6 0xc6c0c88cb6804b015c01280371569015e02c89b500ae06344e24059937201ec02c89b100ae271408f89cd00fb03cc1cb849480f7015c4e2809d133a26640ea89b880b70c9434287fe80b3015c4e283d5013a267402b89c500b20c844d082dd064a26641b3835b1086207c6258f2880b326e402c80570f36271202cc057138a36344dc40579372016402b89cc80b30e5c2544057813e27243cc807f00fa01ec02d805700b204347e680a1071626844d2829323aa3f9c4b9883e813f2e6c04f40a18f2623cc621870303f1027e050809f078e373c1c58397134a27343c98c430e1113366e290248283050403c44a99736475221fc02116d510a62c784b31a42246a15dcccf03ea13fa04ec0a1013a3ac415d8b3113890aee15d83d5805e27221adc36720510aee15d902923aa0d3c1ab838b134a0e5c4e68273023e1e3c3c18781115a137a15dc84310064722019d005006617d436886591de60aec251914715de16c2019c0331b250ce61488ae0855f17742ec8a4e84632a1475c8afa84233af41088bc1098e10a20f1c1e30b32165c3e341e38eb61d5c1b586c10f8d06760ce864314e2156c118419d94e21e6c0f1819d198e078c0ce8a710cfe3a1c4f48643055e151452d80f3005e2a145268a3d0642285c16e8367190d078e3218a7103c6296c2a28230855f13340ce423194e206743cd860883c7190c0458a6714f218b451e81c1149a29c40ce8421005e1e6c0ea868506a62a144f48053142e164c0f18aa116b621cc0ee8b1111aa092a0f1c19d064a12a44f441d38aa20fca002c0290f8e231c63280c9089200140f141c98be20052010c05d06ba1d6c63e849f00422edc16f844916660d6c12e8fb911b23f1a0d3ca450b26297a0c2c62d14a505664c6894d1529026e0538a5d014e01bc02e835d0eb629b40ac8a690ea62ab41ae805d128226043ad85990a1a31f424f8021106a2edc16f8b1305f20a243e387c310221f6422484130392026c1f3840914661ce44768c15030a08c41578047034e37f20c2c8351c521a5c0c241a787aa10fa0c2cdfd0671056602e8c7d176e0d7416f818480df01bc0e9805d18fa010c41a81590d6a069a209c289216a18320d3c11f0f1e300437e87810716069c78b82510d5e135c27c841280df05640378643833a29c4308c68510cd05660c6806f00ba0d740ac8a670ae22932304c685099b13343a84159831a01743a9811f02b10bf608f8a5c83a72edc02e867718fa2c4c35a8e0e82b32ab4304413983ba21fa037c1d300ba2a6c16f883507223aa4626849f00422f5c0ac8bb716661f1c46386c51e2e1a5c6f6402180de271401089cd023e26e2010c021135a028404f835d07220f1441f8b4b09f226c4115813880df016c02b807d00fe016403d806f1fb2074e16f8966827313ec4da406f804226b404d83e708121ce44768c151d05008602e86090a1a164c4da802101162712010c2df06ba164c02e8c7d0d6a1cd44da8bb7168a112403780c905fa077432189bd004238d4330406f85be112402e8c7d00fa01ec02b883500de1fb4406813903a641ba037c2df0892256448c806e8c1b190c77c46058b3224422d9cfd50a2d162e31982eb167515863d487c30fde1e9c1e78fd48a7b007c1be45238d7a249a28cc45f13c232dc52944efa3621be41cc88b289b31b045479176835f06bc1b5802c888b2f84808440789de101c23243ff9b5628fa1dccd55012e3c7215dd0050da23bcc32c8f1d080e0ffc04b8d5506f906765388a01035228f40ce83b9020e27a427c82ba877306a451e8a01033a00bc5428a1710ce19dc53c81eb0772296c210898311622edc67743b989f206762228a17033a06a450083f314f207041dc4445949a00bc542808b14ce164c0ce879b035228f450089cd12aa26542228d0507e627a453c81c1008e18b4123826910661b0476344458f3629340178a850116299c2c981a9147a280452d82bb084227a48038677038233f44c1419d835215142af819c8577296c0798421042e320c6a388890e6220c415d441184da13fa1cec4ff04da2aec340437d8d5a1ac426c848886b3164c2ea8410863b01dc2598fc88597025c04986048593214c1fd42bb9902296a140cba9164a03c212fc39b035a4302096c3230ab204b41ac425d86da3b5c79c425b81561f2c37a8f068463034c0038e80845f174c2eb87ce83d3077459e41e5941a3fc4747412183ca28544f581e914261cf44728aa5024107964f581e91426085c4e989a1125225a439d88e711da23944788add16962a943da8c9d140608bc50580a7142e0c4c0f28115206e410c043900d06361bac07785190cca283a117c8e517e62a945098217134224a41178a0901e6336449582ba845f23945a582310ba208bc5fd8a16846323b456e88e5154a08c407780eb01d223c43da88e7168a085c4d0892912d2096c04383150e620b9c3388b6d082e131c29d825d140e14f4506425da01a164c4118e6b021630e212dc38b06261e1c37591010e322842118c21706360c641c583130e6208bc6b28b6c845f17bc50641f98be6392400a41e9864e07a40fc8a0510f628320fcc1e913a627ac1de8a090a2a28320f4c9eb064e274c0fc8a05077a28240f48545141907e619381f91412152438a41f993d6159c10b805113a603cc6a38417194e28320f4c74b0f36) (ReplayFast.packedGroup 6 0x368c27985451e6e01ac21484a50dd60b6c13586ae8fcf13e40f1ca4f033a29741d989f509b6297c0d481e314611a261d98a5d13ea1a244ee879b03521d2c5188545077a293a344ca5d0a831e6c0e8453f94c214fc0ce43b59416136c52f83b313ea24f41cb83b48a7f0ecc4fa84db207e297a1d9c735013a14fc1d98aad023e06745328a41127a1a143cd81d5196a277450580cd0c050ece1d98a410a7f14fc34287470aa229721d9ca5d076607544ee43b38766282c29f8352877741fc3b943b3819a136c52f8735076628c47258bc5013a29921d9cfe114ca317c439887d154a1f9c41283b3149e03345ae895b077637ea1d9c6890766297226dc4db0a7f1e6c52e44db8e6a027445589dd05fa067453286770e92136c505832113ea14fc5278a5d077a06a4518453f8cee1d1c2a28a5c89b7277449e85410c06293c29f84da91572b444fa82fd033a0e5c49e8217114a29942178a0b0cee3012452c7350139228633287fe8fc72c445f987e2913f0aac269406984aa094c03443e388120f8a27bc1bb1ba513463c78afd09ee134485b48838646220a43dc87b08e5082610484fe9127025c381805e9107037c7ee84fe90ff277c52880f31dfd11862308ab7002921ee432865e90cf037c18f8da49067102c41948578e8e214e3cd8a6e907f147c27f423d847a285a41cc5570a5120ce36e8660905b255437689489043126c40ec1650d3d20360218756900708e459d47ff8d7e1af426942c1802a2eec16081da8ff3172443a84d28fdb23945f988ed15ba1f8e6e585328e17277c03e8a5c857b19fc32c42af801a1fba071c217044e0abc0718939149e28bc50489db0b26176c16e80cd008e323c28980eb0e1621ca071c5d501c60af451847e196222a9469a47dd8e2a20ac3c847d98cca134a24acd7d09291f561fa8b0d0c920a243e147d3872e03cc44f849514151f4632184d28f3f1e7c105ca090872282a0d3c1a704151e7e16e862d1676228c5e6879e8acf296430a8a65087228ea0f1c62d042e108465088b1116e2ec44268bcd190627741cb84ef07a101fe017856703c601fc2ea893d0c06282a2b3c93914b2180c50441e3872e078c3ba845512162fdc29b8421035228120f1c0f30e6a20741cb802f0eea242c67981e30c06282c2b389d318ae07540d48b8883c729dc5638a14827b3fdc1f64037806e04f202bc05703c5001601b80570009056602b81588827015c20947cf80ae3f1a2b0c03700ae1582095c03700ae04aa117c03700ae08ba24bc057092d1f2e01b805711a1148e02b85228f9300dc02b8fe284b700dc02b825a80d3015c01b80688557015c01b82aa8e1b015c01b870c876b015c01b83b4885f00dc02b842e875f015c01b83ae854f00dc02b82a6897700dc02b84ba85e700dc02b82f287a3015c1e8470f806e015c38747c7806e015c557404b806e015c02543d380ae00dc1e947c5806e015c7ba4603806e015c3014601806e015c3004017806e015c00b454180ae00dc2a04153806e015c0a9426780ae099a3e1c057234d17de01b80570bed1f0602b88dc8f57015c5d147a9806e015c81c47a780ae38c23d1c0571ad1090601b82408f3f015c01b8bd48f2300dc02b87d28ecf00dc02b8e44890300dc240475d80ae00dc6374751806e015c8f5472f80ae00dc3ea471f806e015c8f34719806e015c6fe471580ae00dc71f46f5806e015c37a470b806e015c70b4709806e015c6ec46e5806e3a42370c03700ae322a36fc057006e347a328c057006e1942368c057006e3cf2367c0571ca91ade02b80370d9d1ace02b80371c0d1a7e02b8e968d3300dc02b87dc801b00dc0064695806e1e8a33fc0370f4d199601b8ab28cbf00dc02b8a908cb300dc02b87ce8c87015c01b87ca8c1b00dc02b87aa8c1300dc02b87c4810b00dc02b80848beb015c3d445e980ae1f1a032c05700c9148602b87c28a0f015c3e044d380ae3192264c0370f3d12a602b8a96887b19dc5ee8506856f015c01b84270baa164c3ba8cad1cf202ac3d58869087a2b3c2978acb11020fbc15b443d80ae00dc31685d50b26109426c84730c0e15cc361884f1202479a1fdc057006e281451d8931054e27ba105c057006e283c105894513f217a453b435b86b629d21ead003094a14f21adc62d04f90cee02b80370842134a13eca27154e27f211cc2e5144d07e65418a271c0229d20e4c6b309ae05a201ed1a311cd00ee02b8037106a0b9454e89870742384c7d083a909921f7404280b510221124622833b04fa1a6201cc5ed039100de01b897906b607e401d803d07aa18d43168989130a1b2401c86730dd619dc43f83310e4e1d243a3823905290f568a18039917220c401b897906b600ec01c831906360b9410c839704e626520fcc1f906b7263401d80390e7223b44728add154a423c8a141f98f3626020a2c79b0d92389c39284ed1e3a1aaa01bc35b12fa07e401d8037007200f40a2898d07aa14dc4428c1515ba2f043388673130a18d437589890d9219641f389810f361c9427184f5087a25c21adc18d028a26320fcc03b007a0d6c4c281f917810f564c085d5023e06721adc1450cee26320fcc8b7109a3b8a0a2caa31dc504f61738c1c821b0f3c429886507f61adc239409f84da09940a2813d08fa01e204ec02f14c501fe2908a5880f7166c6ef405981e6)) (q (ReplayFast.packedGroup 6 0x143404581250b2607440ce81a711fa242c2b88c0905160924360820707ea144443c8c150876110c43a80ab098e0092119c115023e038c162879b0a1a022c09281d1033a1d140d388fd121615c41a782330493117c5fd423388a6081e49882b7145d069e0928593058a143408a811f033a229c43b8bf717be144c2888519040e190436180c70196212417387c482af14340718115011604942c9879b03a20d4c162811f033a04e409f86b516721c9a09fc5930a1a404435d88fd114e21dc5fb85110a32081c1f783f707ea031c065865113dd04e602186a3048e1e8208cc6ad20a21caa071c50d022a047c0ce879b027204543cd811901c60b143a9850d023e06742af8f870116069c092862d0b260d9c3ad83fb11fa0fd417a4119822a047c0ce8313058a28140718a0f0a1a022c08c879e827309242a2823304d1038e16281190cea04942c982c5022a047c0ce83f30abe038c2ea853111022fdc02e886b121615c40ab875681c704541f9855f058a19d409282c7023e06745048a2f13e6276c16e821701c62e1c09c813e858f045408f819d069208ce2b5823314121f4c4e942338ac608cc4ed42c583520452110c22104460b141638dcc863314141368a8d0d5a0b1c11142cf8056009c28b42af88ce400a153c0511fea369214ac357043106260588155026d055e145857502ae1ad42b9849308ce1dd43b88e7903121bac34884c30d563f9a066c0cd0f95075682a880c822b0abc1728219022a1a0c14a8c69054e283419089f70a9235445ce819d03aa29a45b080c100d60dd43758dc10a09075628681150d060a542a48d51054e28340458f63033a0e5c0ea86b50d920cfc5ff41d583aa196a157c50d022a1a0c14a85491aa20a9c506808b024a3d8c634832121fe27dc0ce839717a62b4c19f882900ba11248ba90110c5a1ad453488450a090a9e08a8683052a15246a8819d072e25041778603085e2b8c66d90fe852b0a54538850d01163d8c0c681151a9e277c528850d011604944a0879d01e632dc3bb8eed1102222487f8b4510d620c45cb8b4f0a2215cc2ba8319072a031c06583cf05ce0abc09b42958a1a022c7b1811512820a545968cdb064627dc1538a0c852b2944286808b0e1509a60458124822b045424c4233872e343208ac4b90a1a022c7b18677022a1e3c77682fb180a159413982191d3a0d5c414805d1f7a0a5208ac4b9033a19dc19480530a1a277c04581251ec618fc51989411e4e43fc4fb804704d213dc400882910ba22c448482331f36083c08a80ab059e0ba43e3801689ef0e5c5a2805d10d602ec41185110eae1d6c5b180c7051615843e782e7225d0ca6286808b1ec604944a08109173a0ca4179888089730bbc286808b024a3d8c25c819d14d228cc31684d90a1a17ec4a08c37048e2d6c638887310ee1b0c0e38b4b11fa3c4c05588750ff21f0c2778642897328cc53484b90a1a17ec4a0878f1dda27dc68289df186e011c123887904d21b043618c1500ca24ba25cca51031a324224cca0d0a1a022c092857b11fa2fdc08c8329831a0ca20eac1fd0a090396017807d8c3601f204ec3f71db901f60ea809d01ca022c537854500fa29620eac09d0abe29ba083c1070361027604e849913fe07545c28a1483ab0394525808b0ab629dc51d82dd18e20754556449981ca292c2ad809d1792089c8738853180d02762ad80e514962f2451d8a7709ee279c30a808b0c5a02742b382e90cde011c10b8807097209a437085910a22091c43c84990ad112e625c841b10b62c44650466f8ab603945258bc913ce19bc50a8b8513fd159e2ad80e514962f2451d866f09ee022c04e8a770c5a2a144a88567089231c459d80cb105216444518f9b15a6086c3ea466f81ca19bc525407d89ee02744f3807d150919be06682dd0acf0394525855b14ee18b456140e581ca1554341885681cb28ec27c80e513ce296465d868510ae154453741078c121fda072c05b0ace0394341810681cb27fc10b84f7150a156c53b8a1518f61a0c0728a3a8acf156442b455b89ee2a14337855b0efe022c2b3477f83a629ba337c677066229ba30dc1a914dd156e537855b07e513de08f8a6e831b01bc0c6878f1ba50c9606480cf0fb101be0378a6b0ba23004337406f8ba201bc1928dd308c2086412189f6864b01bc4fb80a7033a0e5c888406f80de029c0ce83530116186c1cb8e33121620ac43f406f8ba2374c0378461043101be1a984f7065e1d241928a51141a30f403788288d13382c80a44f78ba213dc33784618f061dfc1d6870308c119be0c68dd289ef174427b82190cde174431a8c0114d519be52886830d0a28cc33789f68c3f1bc4367453f91ce23947778aa50f55136e47c8a32885341c421884dd0d550ed62f4881887670ecc533812514c61cec4728aa516960e6c3ba818f0c3d0ece0928a630e76299c4728b4b076640dc39743b3824a298c39d8ce714cd0bf615583c683d70da41418da883c7049439b8a62824b0bf404ec1e3043206741d989f509b6297c39a893d013a29940e58125141607ac16f83ae824b29743cd81d1024a1f9c520412594ba1e6c0e883b30352078c26d850d0249078e0ce88a514ca0ed429f84db07661a2419184290182078a214c19d0d12136c1d98a5d0a7e0e5c19188a514ca297c4fa834f06e60dd47ff879b03c6) (ReplayFast.packedGroup 6 0x298c39c802d14ce099c473805d1f9a299449e835716c60e3412641679ffe102c41f40d9821e0ff201fc7c70ce100b60168a651fe2287c0068430805b29040168a3102ce00fc0f188e700ba0e5c0438bb111da30544728aa5169624f45d0871514161dcc37580d9061e1d5c35a8369069e2d5456e845314be110c36084d30a4211f427c830b149e07745d486190c8600dc6ca447da106038403c8dc109e6023423e8a890969114e35a893d0c7e114c070807917da12344fa8d570f9d114e0c984fe861f0da4520802d146224f440e8497093613e471d8a4e81b30e5c49e80d9049b239c478830f00ba1ed48138758807f04945318397127a287c01f82e506ae1ce4473830f00ba20d47544167849a0d5c0b38a1e849b093413b812514c60e5c49e8739061f239c043805d0cae1a7a0b3c1250eda059c520413d84ca04f2126c1250eda290401f80d902cf0d3c1b38a0b02ce110c12682651841059e0398bdd040a2fb468340d9824a2444531403f824a298c6a18a1e805b29040e580d914ca00b4533839703c6239c47288f100ba2d2c3da8c750ee62984375803f0b1e420c5b1824d143d00fe0e580d914ca13d42a784ff0c4606ac1e18357143e059c6e0402d83960364532812509ea153c53187931fa22474314858f005a1c1438186fd007e06d44ee85ff061e3122016c1cb0f2618a40d5858f0f0a0e2c0cc802d03720d9c50580df16ee2c1c3954443824a298c52f873911ce2ec402e85c9024a298c52f893d14c21d544068c971042262a214c12514c6293c49e88750651072e0e58428885f058c24f82890d3d099e0508a1e8397049453185f3054610bc52785d1127a1cec6a08ccd01f2099c17381ca820723c43da88e5154a239c41a838d05ca0d5c3b08dcf0666083408144319f9a282a217c5ef0853299c1cb85d11722078a1bed1b506f9104e7098fd301d612a20a0c19105661cba04fc26b04ca027c00a847920b205021fdc6c10a0d0f8e31680710e1908a6533879303e5072e07b86ce82170e5432f40af93660b9c18a400d86a20b7c19781cb071a078c47388e511e200340c08bb7154a1ed463582f90ec2271c0ef83c1002208a4057810b07c5072e0928a630e721a3c478400d801a072c1fd8a5c8397287c16f835111ce2edc17c88f10f6a23945a5883514ce072c2ef83c1078633940ad86e501623a621fdca1f11ce0084532879911ca0a4c4b98a60801b287c473802114ca0b7c1a88bb705f231ac47887b511ca2a945a5893d130e29745338799052629847148761138e31e465481c301ee056c657800d0fed0f8e07d82d3102e1f7a1d5c12514c6311c092871314c50dfe2cd8acd0e7612743af88e686930fbc322803716750cc61108a8d09fd0c5e07c831703223332194c73b11ca2e3c39087d08643292c6318a488633430c3c58d871d1d0b162cb82c485eb014433e855509f20f8a165c05d10d626fa163c3ad0756005438186cb15da135c357833d0ec907ce0f98c43002a123c72442c5911e23f441342b7856e165c2c989350a0d0ade49e8a410b36141a0c0c8f10f6a2394552839503020f0a0c1c3c103060f22155ca410b3a166c02e893d0892104c3ac429591e21ed44728b4b11ce017438f84d30a0e1dcc15587f50ef502460488a3e84d3085c5bc424980fe0392119c6790812153c27a850918d9081e23485910ae502668138099134d065e1368cff046e14f203fc13909f204e427d8197023e06741778119004e01fa0eacb251b21069e1b388fd121631343ac81150b321ffa0cbc1d302710516874813f872e10ba09cc11f033a038c49a8119872e1f7208ac0ab1e26190a078c5d50c5a2c445f98847180646c42c180f10ae6109443d4101815e0c5a074c6c90631038e2868115023e067404581250b26038c1f986770a8a304c60486eb028a2fec2ea8e1081c704040748115023e038c2a2850d011604942c9879b03a20d4c162819d0ea604e409f86b50466065c08c821916c61f9447e85d506fd065e03b8b6682330d4c0ce8fff07da45bc132915b05b6030c3938be90dd63e6443940e9858a038c08a879b06a6074408f819d0e8e046427184f3032e069c45381d501d206cc70587a118ba1a8a074c115023e143404581250f360464279810109da00543a384e3032e069c0ea882b0be21c6c2c982c504323064172868905ca0c5c0748503085214ea0eac0e3022a1e6c0e88353008606cc0d3811501c61e6c1a9882b04322f443168dfe834f038c08a850d011604942c9879b03a20d4c47e8571101a0d3c0608294832f038c08a811f0a1a022c092879b03a20d4c162819d027e069c103890b206d0466080819701c6045408f879b0a1a022c092859303a20d4c162819d02ae04e409f86b50231065e0718115023e1e6c3a3850d011604940e88353058a0674375871702ae302409f81a71215055e0ab80950be218a40cb85032325055e00a85ed0371040607181150f360d4c286808b024a164c0e8811f033a024c08086eb0d4a203447e88f719e62d2c3b88f790ba244942a283310e2e06e2080c50d01c6045404581250b261e6c0e882c5023e06740ab85450a0a024c04b801f020210c429d81770ba207520abc157058a0454071879b03a21434045811f05960a8c049812506a6067409f82070466138c0dc4207822a047c07182c50f36))))) (q (q (q (ReplayFast.packedGroup 6 0x20344fb82e907d6166432840a380a601bc00d891680df00bc03e80530c7e04e400d811f0aa201fc3cd894303520674351839723e2108467a8a1113f6301c0e240538e6a05ac0f1811f14d200bc03e81390e6a05ac0f1811f0f1e01bc0cb8de300360bec2ac8053033e14c444080a31e4e29ac77a88d881470bec2ac878f0cee1d2420a8139023e11846f1801b09a20c9c26f877d02ce028c45688a903fa06961ba8dc6833f04e408f8a50832f1cd40b581e30247047c091416b82d603920cac2dd11b229aa0b5c39702d6242c40f882b17ee06540cb819f034a0b745998790834b006c02181d31419067e1cb816b121620ac5fb8195032e006c0218883033e1a9c17a419f80360654021839702d6242c4158bf7032e220c0298f27072e05ac485882b17ee06540cb801b008633cc0e9801b23d1065e00d804301c60e5c3b68139011624d41ff8791140e46ac00d8cd7011604e47348c1a832b0e5c0b5890900ba242c67980e30272006c0ca81970116290449a8a47147e33143ab875918ae342c10f859906d20ba40e5419780360e5c0b5890900ba2a6c4858cf30272065c3d08a0f0d4e43e20cbc1d3072e05ac484805d153606544858cf3141a04e400d888302ce0a9c79382f505690656071876d0036335c6b781d3067d05ae071876d0272006c3b9916517f635bc0e9818c82d300dc290416781c210f20abc80b174904e627c801b02ae00bc03e80e304e606747e584f902c2048c072854502722e14503416181c603920abc51509f2048e017812281df047c0ce839701ca038c060c54502ad006e06080ef023e067407280e30036022c0b090e902ce03a41ff839717f6242c41590bd1771059e00d80ef01ca038c133416181821b2407780e501c6006c4488266818303bc07280e30036030409c879b06a6281a0abc55f092a28fa060c0ef01ca038c00d89f1148a24d408f819d01160014874879b027206a4503839700d613bc0e883d10dd628fc060854503660dd436684f31e6e1cac0ab82b902c1048e03e80e3148503be017807d01c6290c00dc12302d21bac27d800509fe33fc5a3816b025e065400d82b70dae067476590031812119c75d89088037048c27f84fb032e065427c807d031a13ec002812309fe2d1c67f812f069e03bc0b486eb00361e0c0ce8771121201744358213055e15e200dc12309fe33fc7ff819509f201f427d8b47058e05ac1a781690dd6006c35a8f6f0962059c29483030276088458b819f0eb1059e03e851d0e860c243ac81dd11fa229c57f401b824613fc0ca84f900fa063427d8005168e04bc80184670af2223c5fb801b0aaa15642988a508037048c27f8b47025e13ec002819509f2063480184670af2223c6798cff02d6006c04a8f1d058e059c04981690dd614a4181813b04462c5c26d4195824613fc5a384fb19fe05ac00d8195058e03bc2a8802f0c46065c7ff84ad0942400a0cbcb4719fe05ac0cb419f91fa33cc26d41698246373427f416189661294357412382c20d0c27d84fd033e048c0b481c9180243920b0c4fb02c213fc1368681034a14f40178236834b13fc3408abd0d6a0d3c27c826d003e13ec1c581a505923abc38381c918010b2603e818d03ee06720d2c4ff09f609b400f811f21ca06940b442c784da019c1ea42b78f120de20b0c4fb02c213f41c584ff09f21044340834f1ffe0dd41ce86eb2172048c04a8199075a06743b9890b121233cc02e821307aa400c0b384a309420adc21a84db0aaa1a0c22d42b78aa2188a109cbcf00f9048e0918212853f05e41c44197853e065a15aca6b14a218d4717429d9ffe0a72155c36714190a5660a801684cf01fc50341d583aa08aa124c249140d04ce16f8133109223ea126c02700520bfa114c219144d078e0ce8a82839711bc23487d8837f0b6415041019b9a322436481670d56027c1a3402380461b3a01dc0b30201001e5aa82e50076001c34c41b98592197a0d0c6fd0f160b1c3c041818cce14ca092c2e30cfd00160028a5c81df33fc5a381a102d6006a051c1a108b101264e78504805b06b40778110801b13d42a181b8800b0014505800d1f9a2992006c005141600341cb812514c600b439d88f10f6a23945528b4b11ce0174286893d10ea1dcc5fd8b5500920da4051852b17521c842148295056a2e5a051c12514c600b4286800514161cec473805d11ca2d2c47887b5001a0e5c43a804906d22d545fd876d127a0ecc1d584d30a0e226440a85e10102028a024c3c30eb20f043ad9027056e1b92006c12514c600b439d88e5154a239c41a805d127a3f345328875037e28c400684e30092293c11483ab143e0d5c1c682e5138e3aa419a818109a602d47fe4049824a298c016873b127a23945f988ed15ba30544738421193612ec3b58c830876110407b83e900921a543dd400d94ce3f345328793024a298c39d88f10f6a239c02e81cb001906fe5338fcd14ca1e4c0928a630e7623c43da88e700ba072c27a800d84ce0d5c5b1838d0786163c6604005801a287c0028ff114c900161b382dd024a298c016850d0e76318c6d488e70b3a166c5db8c1f1a1e0a2400282aa805b0494531893d03c6282c0168a6506ce3b2416e8c631b5210bc74a402d83c6282c520802d14ce072c2dc871d204a1e340068a1f099a0dec25686210c4e154c0df41e3824a) (q (ReplayFast.packedGroup 6 0x5de00d835a82df350c66a8a1a8117006c556832d161e022a0b5c6fd02c204b4053816b20e201dc250805e82d71bf409686aa82cf006c096809f0dfa10b426a84cf0d161abc394828d1125058637e812d0092059c37e848f0f0e04b408f8091013e440c28184a70a0a45bc13186ab05b60584752872882cf006c37e812d023e024404f868b0a0a007c4e786ad0d5635540b0c48f0f0e029c80591030cd213e4244854b155a01d41c38ee90115026e510809b141904b609686b5023e024403f873b11ce01743128a6e82bb047c0488a6e825b048c0488da30d9a1ad408f809f014e29bc39b88e7176201743ab8655155a29a4070862d1322192a091c01b012229b208fc6cb193e1e2c71b811f03421bf40bc838105221c4208fc6cb0f161bf43b28fe91ec212943554103911a1bea048c6fd013e1e4c09680910142184c0818a2914ee0e34316811f154e13d43ca89fe8207040c00d86fd013e1e4c09680910142184c5138a75071a18b408f87cd04f9040e37e809f0f260afc04880a10d1a1e4c30982a3014e00143b6873b11ce23b40818bb100ba2b744968a230c5a048c27a879513da085c5b68dd5116a131c37d805711a504b63c9829281cb18c431985f68123006c1c586fd0f260afc04f86470f2e0a4c08f84f5012208e452b8a2714ea18b4224827d105232a409c89e481231bf404f87930716191c3cb8293023e13d415f8091125a28a450e8a230c5a1cec04388e711da239402e844915ba0b9c17480e50eae3dc435a86c109a61c943328687084a27b46e5826881cb0e2c323879701221bf43c982bf052628a404f811f014e00142c7859302c2286c2a780e481231bf404f87930716191c3cb8293023e13d415f80a702ba2964278812d1552163c04889f31fa21e542f9415d8dfa027c3c9838b0c8e1e5c149811f057e029c002815d0b1e0584072854f0e7a23945528c270b2612f2072c01b09ea0e2c3c9862b0c423cdc0cd90b10ba217cc0b78795217e0cb435a823f0e72239c0728bb11abe0c320b0c4f50f2615743158621036e17cc6d190be82bb0b9427a8d4314ee18b45538e5113fe279c09cc687009e1574804411f857e1a3408f412d9a86296208fc01b014e001408f8109025a253411c8a571472289c5408a7506ae18b441e806908922cec424821d043603e407b8841114620dc5558333066a04c409c87f309a606c413c83be827320243328efb0c3104b60918731030a18b44a2873711ca14fc5f98b1c8247048c20f8bc31431048e2788a8a823f006c08f8a75128a08fc5118a530e7a174c172853e823f006c316811f11ca1cec11c8a571ca2279208fcaa517e62cec5fc84f105ca0c4464d8a1881df239c16e853f030a1122072c8e5154a239c747896705ad02fe00d8a391492091c53a409f813e1e4c37e86c901ca432427686ab014e13cc1f2409f81de027c08481a10dfa1b244e7807f014e001427f8aad0e76239c5a28a6f14862df4179409f8dfa1b2407789cf09fe1bf436486ab01de068407289cf013e09ac05385c5023e1e1c1d6833d002a06f42418479017e05ec1be411f81de06840538aad00fe1bf436486ab08ce00142e8857316f6223a077c6fd0d921aac07280a701de19e432d83b91d8503be37e86c90d56039482e89610cf6093c03f4097812e024c0bb40e58d9245c2071c01b150229ec45d8a748183006c4a68a2714f604d409881ca8117272c39d807f803629b203eca031452318c114406f8e72078a034c2e51eb901560538004805f1a74034869a803701fc037802f00fa0154084801b031a149a02ac02f00a9016e421890b02ba0f1c5aa80ab020d015602a806f13be01f4071805b14850156037807d003601544148e9c80ab01bc4ef80e31486156400d821900422834191812d0e9a1a0c02a407f805e01f4071806f09f2290a037c11f033a006c10c807f072201bc07280e3023e067404580050182250a037c0e501c601fc124807f01ca038c4f8806f0a8227642a2801b04320d5c08f819d072224d41f9808b148a00143db806b042e0cdc41586f70b5e210c48586c101561802037c07f01ca038c4f8807f01ca038c08f801b043206742a082e5147e0d5c1c88935184e2764414882b00ba20d4421890b1f4e2d8c7548b55175201ba03fc01b0432039408f819d0aa2074c3cd86110e8e1d2c4a3807f0646306427c80ef105220ac5d8805d1086242c4c38b550ba206ec002845f0baa176c1af862d13e624e451789db15560d5c30040ef803608641728ad31c26390c57a407f8036086408f819d01ca01fc1c8879b128e281427d84f90415028e27d800480df127c300405383ae0a3a00dc161005e006c029863f00fa010c0378a470146022c00281390c5a048c0ce8cd707fe344c55680ef1285048e03e808b023e3bb45568913140d028e037812300de006c029819d02c247ba037c13900de2944037801b00a618fc017807d008618b40518167084205ac785819c82d700bc03e8eed0caa1f8c47b41678146016c09c802f00fa01bc0c6801b00a618fc021873502ce078c6f18eed0b9d059e09c802f00fa01bc0c6801b00a618fc0218397146607dc35382aa814701bc00d80530c7e028c5b08de31465028e017807d00de006c02984210146029c0028a6b02ce22c487f8bc082cf18fc021862d1762017446c89931556) (ReplayFast.packedGroup 6 0xa3635a807f037e026c0f8815d00aa066c0c6816103c60694053816703860814150825103ef006c31a912f1c66246c17382e9121624241b58877117a1ffc28b86a110c619942358fc283e3092441d409b837e026c0ae8ff100fd070e14682d507d9026e0e181e30036070c0d280a70b2606fc197816103c61afc0b3818d12361dcc1b589090ffe1fa404d41c3837e028403f41bf8386027c11481a5014e05840df819b02ba008441486bf0c7e0d441c681671f2a327431a821b210a0abc40d80cf05b633ba0dfc07f0d6a1e640df82490ec506fe11481c3013e0d441c681a1034a029c0b081670d6a06fc31a88d9034604cc1578849107a22c440d80cf106e087410d8d0f06660774144869303e21ae40fb84d30cd6108c32141f197d6022a0e1c07f03863f340cd41c38452058435a824317da05a20dfc1690452090c0b041a5837e0b2c35a81c303421d3c5f6816f06e606920e1c161037e1ad403f82cb1e3605740e1822906ae2fb41c68169193a085c4148a87106a452a0e1cbed02d2085c050816103c6063400d8a86837f058435a807f05963c6c0ae86bd0d7e18fc0b3809f03160b740e181e30f2602841148383071a008441482eb19de077464e876102d2086c33d81bf03e220cc03c87fd02a217a2175c22910362cdc19986970345070e16e86bf0c7e059c1cb813f0c060ebc38a81c3105631fc569815b05b707c43fd87c085b318d42108f5885af35c40d942cb80fe1ad478d819a858f0c1c185820302d50b0e33d8cc28553085c640427585ba027a029c34b0a6a014a0fdc1a12095079643581e508de15ca0fcc42507de2b2a0f2c86b089215d41758718810329646a0815c804b01240128a0f03ca0b1c04041e5813e1ce44738a1103ca2362040ca11013e115c50a4025813e24a402a863f009228441638a03141a07e450a81470596281c0e48a050e72244447388ed11ca23c42cb859900ba305456e8aa50f6a3e9c35f87c10a0e215440a886f0102274c10084e507fa08cc02381fb004908ce31a80112195080631a86ef167d020640a87f50212327415481b1010207ee1698182837f19ec16c81fb0e4e08cc10081be84670b0c13a41c98466072458a42cb942a027c50180550593164c6a141f9941a280c0248a110c6a349464a8a930b7e2a9c0fc89ea813721ac31e88d905d2072c04d42c78142283215fc3690a0d0ae62c982ca856f404c39b42b5984a15c2157c2df1e4906de0db82630c450aae0db8baf0ec50a9e39887e28527108425d428f8ad6173200ec56b0039052e2b58488800b052c002427d8b6a00120a1c143000905260a4800484f311ec00242738bd60012135c5e70009099e2f2800484c716ac00242498b520012123c5a7000908fe2428004847311dc0024237890e0012111c47f0009023e04780048433140400240e58e620392013c0270ac1020e2c980828423002c10842139622372a105c89702b904b6096816683f319ec2be41f7804e0c92086c49d0219075e255831c83a700ac3e241d180521f0a0bfc55d02fd07262ab85ba838b1e940b341bd8daa15fa0ddcc0d02cd06ce2c680048037006c74441a980360c820d1c01b1005068600d823882b3006c0ac419f803607e20cec01b1d7d039e00d80e68337006c4304197803647820c6c01b131d062e00d918282f7006c8a2417980363ab20b7c01b1a0d05ae00d832c82d3006c4fe4167803625320b0c01b14f5057600d8a808247006c51c411f8036295a053c01b1491027e00d8a128123006c4f2408b803629d2024c01b0d1a027c048811f0092022c53680a7155a0014096812314dd04b60158acd1269048e5218a6914a21cdc3168911159a2a2c47388ed11ca0d5c1b5836907de0fdc4358add17e6134c59387e910c602b6239809b8ae615dc0c5904e8117047c048809f014e001404583cb00fe026c53785990b2e29a44a0862d0e6e2a2c4738bb1015a27dc6ea8168815b1bf404f8091025a0124045807f1f761aac1f08a690e6e23945f98a510906048c05689df196e294455285d1187a1e5c3c3412394a218b451984210fc502b63438b1e813729bc534862d0e6e2444473836b06d22ec402e8b950eae1b0429080370891022e00d809114da022c0538005013e024408f8049025a1bf439b88e711da239456e8bf30246294458e8a0d14de029c002805d0eda1a342cc859714d2026c79889410c5a3cb44e7852109a602b433f88cb012d048e0458091023e380c537408b813e024408f8049025a1bf404582bb014e0014048809f009201fc5288a691282277c3168737151623b44728add154a2fcc593892b01e60ba43f682e702071094367808d89520e4c18d408b803629b405380050eda1a3439b88e711da23945d8805d100a2b745f98b950116294458e8a6f0b32165c53489f70c5a375454580570a42234c04b808d05da02b44e78a20812f10940818d60811b19fc36f8ebd01021bea045ca6f003624441a7808b1c3e273c046919c811731cc8b786ac8093022c37e812d0091022e04f80910116048c11380a7000a29a439b88e711ca23c45d8805d154a1ed45ca815d0c4a1b0c510858500ae0d5c172881907821ef4169408b8dfa025c00d811f0122027c37e80a7091e1e1c0b081670f2e00540d181991d5a05ac345844b089a13e42538aad22de022c09380c302de))) (q (ReplayFast.packedGroup 6 0x3f3436587991fe22cac3b180ef1526039457041539f9a3fc40a5cc191d1e252a077c7991c6e0ce41cf40dd9fe2054c07786db002608647f8852b1f9a1ce447388e501ba2edc5a5867b1812196c2708e23208d037660c88e711ca03745a58aa50e6202ac6048b55211a0c547d084e1105a001c0e786590f5a03ac31d867e81df3fc4705873901bb239c4728b4b1812468427040138f3203743658fcd00263fc4595876315262b84124829101cb0a6c41786b107ba052a009c0dd1f9a004439c88e711ca23c45d88b45176e2a945f987b51fe230647478013149a29e452d8a1703be18b418b85cb01c9004e7e688e7176e3a3c8db8c1911ca2d2c5aa82db01de004a16dc799049238da06ecff102a63fc460c80110e76239c4728bb7106a2d2c8b28775181213847e680dd208e0d4435b42d9826a1322169cb6911ce1dd454e8bb7106a1ada155ccc3011d054e0a98a7e84f3176425f857284e7239c172896684c706c41414105878e04141e140e59456078c4aa8c191f5e0b940728a8a84b30fbc15e4257831a1dca129c125151508f6139801482e31cc416e82e70b121f520a9cdc914550526100872e82630b747b2405b87d20492008c01100b601fa05ac8290dd620d469e405b816a012402d40b5826202d400886a88263429402d412585c2049202dc0a3029202d4008894114e21ce447388e511e22e845db8b4b154a1ed478980ab206e021440c813105ba0e5c554805b03be0b4a0a4c0b500222832098ca0d1dfe03ac16e82db18f5001600281490d4903de4728b4b04c60bac3b78bfa81bb1cec4728b4b2322175450e8e111539004e50485d5047900462dc8011204a3a8c3c68baf02e2004c2a78f4a802716e40088ea3204a13e46b68c950bfa02d407b80dd002503de2dc82791d45037600885fd0b72325418c87408027047c091809101e6058401282dd05b100462dc80130aa600443cc84f5055618aa008c0130aa6042405a85b90bfa1e647f880a31d1e306406e81670246078c04f81610452257c1a8822b0baa242c484890d121e115441588350f6a03dc7cd8ce506660f0c008813102a6095c12981ab03961bcc20e8edf0995037627c8ff11832004c2fe85b901ba3c0c17940dd8f3216e478480b51fe23a3c05185fd0aa616e417a80dd0a5209643df40dd9fe202d474780c301ba2ebc2c086e685eb22741b842d58dd623a2160cbdb09fd0a6627c811e841313fc2ea8bda802717f47f884f9002608240514013983202d4747873b11ce23945db8b4b154a46dc14c877516aa028c11582c10bb6282452a8a1d1f3e0cac63d8e2906a2196407580130cfd08260f1809104521ec408f40b5a18608240fd906d016a0ddc60c82d501450bce53c8a2b14fe0a361728f66816b08247b085c1016a069428d828d0f7d0b064ed822b13d102d686182c104120ddc1a781fb014629c460c873b11ce2394477883516962a945d58bfb16aa2e7c89f8a210bb6384c1728c45016a0b6e77784a8858317f416d420984120b0486182da85d73de4528413f84c617541c5813e85b707ec39d8fcd11ca2d2c5358c7514e10b5639f88e516960b5216bc3ad00390b561318a70859729c419f88e885831b2c3b4428d81be09e62a982590a51098e1158a5084c3267c53c41a581be069212cc3df081d09562ea80a283f73f3403f41a5880a20e2085c393021505660fd8228806b00bc3cc80c10b7a174487e402f8dda18d412485b9014e2b8413b858f0d1a018c0b38035109220dc45f869b205e11bc7f882290722069412b85db005d00d657086e30f322a7c570822905be00d404f40c18246022c376868d00c618d45c18905023e13e407340758bea225200fc01f1b822c0403a814a805f08a40b080630d3a095434d8167005e11b406083551da6056211fc2230d6108de2c99014800b050c11b8dc1000908de11b86aa840f0e9c37c821d077507c668581f10c6e19fa0f8cd0b0cda19ac10e87c683cb08fc0edd003011d076607c80f702b106fe22e811e834b0e443bc890910d6081c0f2407380ee01cc147413f992615d208dc46309ba402204dc67b02d1018e031809b00aa06340b081e3037e0694053807f02363fc40ae411b813e0b740b386bf0d7a062c38a813f0c06207c7238013019e1ea2031c09b037e01fc35a81f10336018c2c7824704c63ffc03c82050616030c14640638d6a01fc0df809b03e2066c08d806301860c2c0c9820504f2014a08dc6b500fe06fc04d81f1033601540c68fff03b2076c08d41f790120a8c12c41db80aa06340f18161094610040fb800503b6083400d8f8c83ef01541a681b3011e2e640fe911c83b33ffc279805503c609441a081f7094606cc047827304d607f40ec911283ef058425a801b08ce18d42198e3280c71ad403f81bf013607c40ae819b02c20694053816703ee16743e080630237147c047406382c20154160818d0596018c29a834721ca2e6416b40638686050c002814903fa064c0318d8504c2444c182916b023601e4273826b0c450b2e02a81e302ce0b2a160c055031a078c0b3834507ae0d2c87282c1000a0b2e1e58037225d07de35a807f037e026c0f8819b00aa0a340fb834507ae0d2c87282c104f3050c002807904f213cc20084b483ef1ad403f81bf013607c4128809b00aa05740c6816103c60694053816703ed) (q (ReplayFast.packedGroup 6 0x1ce45d98c4911ce15b439141f1895207c43b783148417112459380970249008e0118f7b0049008e10580230e72239c5d88b95045a3dec50b422d844e00c639c88e5169623b456e89ab11ce3f5c3168bb100ba087447887b502be00c41cd8087076a04120afc62d00e226ac1f1808506d620640af8910843b1b0c3ac82870c95086e39c88e5169623b456e88e704360d84302421b80ba0d7c31680711fae1c34359891e8417000c7bd8a1480473dec01180c91252285c4f5873911ce23b44728bb11fae2b745a58dd51356079e05181cb8e7223945a5811509a606461b5860482b70ba417386ce821f0bb404486cf0c1a197c6c888690d2a11d41ec407589a6072c40482f08047000c3168a850c1e27fc50a80c90a1a1ce410588e711da23944788bb1176e201456e8b4b0f6a008c001868d13fe183c59e849d0c5a01c44d58a150a1a01d45d4806c80eb183446486c706c60b44141893701a6043c11a402380062ec459e849d0c5a2a1403889ab12a23ae41188a7d17661dcc75e8deb0322008c03a872e81a701840f382d10c160bfc1e482e303621f5c06941558156086a03ac0030e7223945a580ab11e21ed4473886b176e2ec44a88075043a0d947dc87b305ee1934059815502b60b842bb83c30aea0f3c1cc85d90579087600180ab12a21e9c269821b8dea40ec12d40758006254403a816302ca0bfa03ac0750b4508460b2864b0b120a1c34f41fb833a33720efc0cd11cd073e0018a6e81eb000c0ae8e8d0c9d032607a808b014e027c0e7800300920b74031815d0c5a033c064800305ba0154462815c819318b40648b5f0eb9073e07a80a703c6022c13a8003013e05740e7800302ba027c0b381de83db166c26c41df8c5a112459d88491162242445188f70e2a01c48bb871e839f1b0c1b681ed1881033e1b7859d019e39920c2c85f0a4a38cc15986ce81eb03d46c58451140d05362c98c62826b164c096810a81eb03d40248134800b050c6d1800481eb053453c80f5000629dc0b6c9450e6e05665d0812a829b3dec07ac003141e285c07a8a1512521ce410388e711ca01747eb8b4b043215c4808828b10ea0454269410b81361cda07ac003142a24a45048737084e239c47688e5168a017456e8b4b17e63eb4044870d0d8608b44d340dd8e7623945f98b4b01120ca2068c73b01ba026e3e588e680233c04512400f8cb2197c33f85070b2239da001c0d100fe003c001802501a20b74024816101ea32542c78d25069e1b6c3c58011014e100c11482430136042a068c0d116d5042e31a88d70e660f9c4128fef0cc10346085800f01ea32542c78d25069e1b6c0018025176e343c0ee80d08217003c0248003004a004400940f581ea01fc00180f5001e00947bd8a6881eb003c024800f00aa05340b0819d00c6000c01282dd0022029c045816711b22cec42587f1105221cc40d884f11821ef4017809d029e056426985070da2190c085818701ea063c18a85790436072a0acc1ed06c6343a0a6c003001e009402a814d0e7a239c47288f1176e20d455287b502b23a3c0b6909d071611243168a2315a6077c63582d919c905b639e88e717622e544728bf311ce11240c2862d0b0e2c7429f41598f1a10320a6c003001e04d60128e0b08a1004e0ba8a46800707ec00780490e6e04d40078013000616b44734135801e004c1bb8d2481cb0534022c6350269004e0078049002500f664681d28027003c3c58013008a00f45114045801e1e2c0098045144a00f601e8736808b3f341468a208027396c1bb8045175e458c0b68052801f004c007807e80671f7c07d400f802629c400780130e76239c4728aa5169628341cb82dd18f6352c3b9400f802601fc0098a71001e03940198be500260cbc127400f8022003c072803317ca004c39d88e7168a23945a58a4316fa02ac55286cb072e2d5451089f71076085c107858f062a0c6c81b85110e620ba4109865f079a1a52019c013018200cc03f873b04e629a2060c07f14d23dec5064033802601fc0098a21002629c4674801314e20394365883b0b1e003c00980110bb2176c4a08a4314d218b439c820711ce19645a280370891003e00880e50d9603040ac800f002600cc73d867b055500ce0098a20801f1b2c00780330cf225fc11191470b62254c0e7415981ca1b2c10880e50d9600146e28681011d03060ac80c08423088c0ed41cf84fa01e20acc01302b229c20c4c1d10f4e269a0acc01302b2039439d88e516960e5c36587730dd6273c047417b842207845a0403796e200da0acca6904de28820a9c3a90f9104ce5a2813281cb004c072807e826b239c22488ed15ba23941538c8d0c7a187a099c86b0a2606242ba40ef98ea29ca072c013059503760e289288183004c03f404586ee1d9201ac0b707a500be2ca909080271e6400981e3031a00bc36580350ec6039412440359f9a027c16e86cb0d1a00440538799011618b47f8822906a237bc0b482db008a2124399827f00d223d4099884d106e242c412821d02f60ccc01a8d63026a03ec77d880f0fbd00d62ea8f0f0ef2048c37584f50d0e1c92017c01303c61e640b0802f1e12004c0b081e3033a006c7f882290342030408f88d9121200d2060c1a1045200bc3cc8be702b2030404885d109ea2ca2009c01301ba3f3410c80e502a6285c7bd8a7881cb) (ReplayFast.packedGroup 6 0x17c40da80ff0c4614ec001829f01820f5c22389070cb900e62a181c90cf213d41b387391222164c01c41058a8617c40da80ff009e188c00180c1880e36ec09340158a56010400a804784e6285c1b389110b2601b4526401580820054023892904fe281439c88e711ca01745a5903709f2281c2b883f106d2072a023c0470182065a075d0370395011e00a8041008e09bc39c88e711da23944788bb715ba2d2c55287b51e2640dc05581150cb21fcc40980cd04fa02ac789828d05a20cac3ba82dd01d63bbc0f840cd844e042427c82d104ea041416e84190361011e011863f008e13e439d88e711da239447788f100ba2edc60a8b4b17561ed4789913f019a276451681a904be0d9c54d90370b2e190c0e5885110da07ac14484e501b3036417f4047821213e40688b7b008d005604f832f0082032401181c9002a24a413f8a070263164c39e89111892239c472836906d62d144358b4b206e3c4c05580d38396197c24e84930fd616ca00ac0c9004601040698015032e032401181c9029a046649a8144802b005408c812b82ea0a1a08cc12b0b2631444908118825713d433c81c90a8600e439d40158a8619e427a86c902b21a947d886ab0e52005426a823b08c500e649a88e711ca23c402e8b4b0f6a240c6268a9b206e04542c785970d6a1ffc2698a4705063ec40d580390c45034e01180c9008204ac0cb80230192010409581090392053449a89f106ce1cf448888e711ca23c42cb8bb716961ed481b80ab01a6072a095c1c90cf213d4257842d002a04ac0a582d1050e04c4719414b8e76239c5d0805d0af6011a095c6c91f61011e49a812a802f005c02382151db219ca066cb45019a208a04fc041013e052c0c18272819f17c42a18628813f057404f81e30452008448480cf0722029c115829882c7109c21281b882b319e45f14157942e281429c8a08824b096c29c826e820f01745a587b505d63e9a054c4f9087e24b40ef8a1a80fb1744329404d852e070a020c07300fa028c0118041149a09cc4aa8a1706ce086452d837f0e76318c6d488e711da2394478859d15ba2fcc3da804d14fe18d43e087ff11b2226409284251a8233640c78b270bc5013635a863f0d1a07940ed8f9d0f9e088c00a8277204e01e41c585f9011d010605180411252281c13f821914121cec47388e511e22d1402e8b4b17e61ed47d68089206e0ca41b48da90626409a020c0a30046010402680a9051a096c143873b0c6a23b44728a8b15ba2d2c17082e317520612054c63f02b21ce41b388e711da23944788b4500ba2edc56e8b4b0f6a2df40548a9b189a40dc2a6849f0a4629543e78157171e07ac084810682b324d451f8a470e760d9c47388ed11ca01745db8add16962a6c6268ed51752127c34f816305f20b841718184809b010402681179f260a1a026c0c9008201f419780a3009a1cec295811682af278c3e782890fb5045e473805d015223c43da88e5169623b456e88bd176e2e845fd8367153640dc2a6824d0f921cbc0ac876f0982131431a8ed50ffe055c350404d8a56335c6628a4706ce01345168739176623b447288f115ba2d2c3da85a5206e1534397404d84ce13d42a1839705b6246a020c0230d9201f40f28f9d002a05f410c80a3050a0a3413a825b0e76109c47388ed11ca23bc5a28c1516962a945d590370c121834321889510e21ee4020826f05b23b94272843b07d21e8a020c0c900461b240f28197086e09d41138139009a09f4020829b022e126c2d042858c7e1a3415782850e710abe49a8a3f00c21cea142c00511ce2e845a28b7d0e2a0e2c5a3808e827313d409c407d80fa09cc0f18183855e285a03ec0a300fa027c0538229019f0574010890910820d7416f8167019e1d9c1c88a9d0a9a0f0c5aa86f9020d01f610c80a300fa09fc13a823105221cec1a882d280fb051c03e8929140e280c50483910e76021c6d488e511e22d2c3da83a3204e037203ec43f028e24b450e8a1b0e421cec03e84271b52239c47288f1174216743a88289050a2edc5a587b503d61f6c0c19037020d0bae8138e330f9d0b6e63f858f0ca5018603088e6855f10fc51541fb8ffe406426941df8b261cec0ef8cd4832f0b440cb41c580c6006c0c68bfe8193032403f419d98ea0a1a0acc12b1421032650681cf14e2030639d81c502b1008e01182db018203240cdc0a104510326011815d03160b6c024819b033a027c16e808b018203241c684f9023e394404881fb120a0abc2a988f707ce170a16dc02300e7027c0f1815d02ce0462001c00300e50a3e001828e8103000c04040e38006038a03ec00300f90a7e001829e8353000c0d442d980062c0a168c0030c290af60018be8855b000c5e4419b8006066a020c0030081065e00181968557000c8a44179800605e214dc00323090a46001918a851b000c4a84287800629f20aec00302b909fe0018a1484fb000c4f342758006292a139c003150909be0018a3a84b7000c52c424980061ba2121c00314ed08d600189fe8463000c514416d995a1ebc48482ad1acd031636183fa8047000c0118a0f14ee05b4024804321b5018602e8c4d1536127c010886b176e23944788ba116962fcc3da87151e1a2ea481b865f0c862194443888b0fe61b1403082830512167c0d880c507a505b6001802314ee283c0b68a78845b)))) (q (q (ReplayFast.packedGroup 6 0x1e4c0064097800e015439e88e700ba3e9c15b8a1a8103042c50d402f8e72239c02e8007009200bc0218fa7000201745d88043144628945858c9703ba0d3c0b7402f8e72001c02480431c1600bc473805d010213e47d38085943a107c50c40818f2613d43ca85f30a163f42039c2bb000100be61f8738804723945f980e51449006639e88e700ba008a003c001003209cc003817917ca045a00cc0010032001c0178a2b06ae30641728aa914022f9453f8635056a293443389e91ca201b2017c019000e0204042802f0c7e1a34039873c810b025c040cc190032001c042802f000218fc5f28739010223b4492880517e1021604284e111d10216000892d1832006400386c917ca2f2c39e89ed1432239455482690fc22d2c39882e705d2084c37c80ab0f8d00be39c839111ce2394478808500ba2d2c3da8fa716c63c4c719802f0746409c24f8fe680e70e441ab88e711e2021402e87b50ae23e9c5b1893500e5025e00c892d0262286a00cc001000e00645158c1905ca2aa45008be51b9229fa044c38f2041006604480a303760062044c0a3000e0b54043c0010d921aac04781fd0a3e3b3432d40618c12428c0f540198e7223945a588ed15ba239c45e805d168a028c003863f010e01848c88f0d0dda18d42928e330bbe43c46b082b30c1a00647d688690a4611c434d4087800e18fc39c88ed11ca2b745a5919100c218d42928e3300e20502030d189144a252404040138002102c369883e801f03540944007800e004c146823104e6090c12d862d0e72239c47688e517622d2c5f9800f014609d40308a8a8027001c009895514b628ac53c862d06ae1ce46a188e711da23945d8805d15ba2fcc2c48fa7192e08740438a4d0b16167459380c509a6233404b8480810f004c53c873911ce2ec4316805d043a28ac1ab8c971a8616244728bf311da2b740038a5b12aa028c02b8b1d0b32234c224858b012e134c17686648027004c5118945231a020639c8d4311ce2394478808500ba2d2c3da8fa71c6601ce813849f0f9d004e003862d0e72239c47688e511e22ec402e8add16961ed45ca821d135601cc0098a1d143621d45d483288027086c040801307c602161c8808681030d5c1c8854d0f9101ce39c88e5169618b44768add1356239c5d8805d043a2e547eb81e680c3162c3168add0b060bb404485cb0746061412c810e808f20743ac400789f2018460c800714f2288c4a28080800f018460c84f9000e2934515862d06ae0b9415a873911ce239447880871762017441a8c8d154a1ed410e8c9706660cd41528dd0800f01840238c1909f214ac39c88e711da23945d88add16962a945ca89ab000e01cc0424047983224b40238739066e09a447388ed11ca021c56e8b4b1fb60f8a042c0d705ca054a040ca450e72350c47388e511e2021c2cd810680e70d5c39c8d4311ce239447880870b3601745a587b506be261c54e854d113e0f02030c2430c5a016e5e18230800f00bc10d8f131cae0b941d08d27000e3bbc2094047925a28ac0188a2280830bbc000402f874a247a012cc590105008e3ab80218b26290a009c5df074a1dd2000c01302ba062c000804900c6058401282dd0c6a3d52009c001004a01240958001004a012402a8021005e004a010c041000202840208023008e0004012804900aa051c0e48da900421ad416184fe80431cec6d488e711da239402e8bb700422b745f98903166a289450c8a1d13da1ffc2108b1d0a5e41cc2eb8642808f00040128047009204aa006c4f5001a033c0cc9098808f0004020879303e6009405480548083000401280490e76065447340399292295451b833b13f500be2c98c5101a1005612d82d1210d003e148822b04b500060008072800711143b840018082008c31f8003001e00bc0ab801518c6164c0008a4c805f049413940158c7e00544aa8a5b147a0d9c2108737122236a447388ed11ca23c42cb859900ba2edc56e8bf30f6a2c7462a85d7005e196432f80850c86141c46987ff04ba082a017c3670466223412e87ce802b143431f800186ce1cec6318da911ce23b447288ef11e22e8400a85970b322edc60a8b4b17561ed40008f13206e04540d3885110da134c03084e505120a0c06c8a2e802b0d9c47388e511e201745db8b4b0f6a240c6268a9b049a02ac81b81150b2e1fcc13184d2801f000c02080c9004618fc21b81c9001e285c13f8a071412164c2ea8721210e2b346a083990736058a007c1c9001e09cc0a68a4c801f003c146825b0baa421c213808117660e641cd84250cc6094c32c400f829a072431f8a3f126a1cec46d86ed00c1000e020852b008e010400184f9001e24a413f8a05140e164c39d83f1122223941b48b4b01d5003e27c8003002a05f4020814b051a09bc13a83f10e76239c47288f1168a2edc5a587b5005e3c4c81b81150cb21fcc40984d306c6003c13e80cd032d003e8d4805b1895000e0648023039219e427a80150082000c13f819704ea0a340be810504fa1cec62882dd11ce23942ca8efd08923bbc5a28b4b06c618e47899037001d000e0648023039219e427a8015013e010401c80c100060482060ca070b2624a431f810513a61cf439688e711ca2d1402e8b4b0a221d6c3ab8c75093a0da43e740398192008c0e4804106ce00e481a81188007150c0e4867909ea) (q (ReplayFast.packedGroup 6 0x18fc39c88e51696012c019894f147d012e0008005044a1ce44728aa51696003c006863f021214ac01980d713e100ce020873911ca2d2c473886b00ba2d145d08109000e0cbc2c982cf202215c414580ab10ea00cc5aa870f0f9e0b1424e84930a2e3f54058811c80671ce4473805d10ea23945a580ab202215c41458593168a0b3c4358007065e0e6478980d2801f0004002800d044a08640078a5b12aa280439e804b0dd6021c53f8045072a03e4134400f8002001400784f50aba089433c80330e7101365c7806101b900ce47887b511ca2d2c0038005072e2fec3b985d10dd606dc5ee8729059a01341e0834f089d003e002800d000e022406480010cf2226c7608fff00f2050c06d8193239500160078243000a08d439c88e51696239c139810905a22d543ba80670156175481b862d04d21824646803280cf1ce44768add000e00f606482aa801f001401e873911ce2d1402e800f00ce29e45008a3d149a21d405d80c080cf003c002873911e21ed44728b4b11da2b74473805d00ce01b44888c49051604240408bb1172a00ea040c0a5148901b608485930b32165c49a8a450b9202ac2fa84d3072e2fec3fb877303620bf2007c001007a1ce44728b4b11ce01745d8800f000e037c2a980810a5201b427f83e71d0a0f7c2079003132d0206000858f210620341b98b07027901b603680a2807b0014084803d019e01bc0848739015e020447388ed11ca31242958bb115ba2d2c5528b9501a227e406bc217015640dc78983971f360c6c30482e900650346488828b007702ac01d40cf8002001401e800f0aba001c06f8739019e239c476895514f228045d8805d100a2b743168dd516da260c02b84c711a603442c785b718a6456c37d81dd1a11034600080df034a14a48ad83e703d1033e39c88e5169601b64a7806c81030424057812d02161cdc4888081148a239c47688e506d20e6c1b58add16960f8a057c5930b2e24d44f88a45066e13bc0e5403d800a001c051873b11ce017404d8a01149a21d40648a79176229fc4cb862f1bd618f401e409b8146019e39d88e700ba001c03380c91019019e39d88e717622e54472805d000e03243d080431c1647bc2c48cb30c9208742ce83490a41003e538800f0136042439c88e717622e540858a4280770dac1f1400f819a0b2a002c0010212089c00280af051a090c13982bb04ea003c13782ad16de469460b873711ce23945d88b4b154a02ac16890870ee62d5401d81710d31003e0008007019e0aec0578273000a0c7c02786870aba13d447084af00ce07fc232807907b60a1c00a83850962400c07e800e819f073c057c00105760014084806f00020aec11381090e6e239c47688e511e22ec402e8add16961ed45ca87cb148a02ac2e4815e811300840848088813741b407b873681130294521406f92aa293404d806e800b001c002827301920a1c39b88e516960b44719406784e612bc1688f46800b000400382bb000a032403381c121dd019e000800701920aec113821900cd00160008007015e0c7c0278687095e105c002808f03ea092c1068089116a29e2044c0431c161a1c027855d09ea11941f384af082e1cdc4738bb10c9238245a4400580021a1c18f804f03fe238403c8219000a022409c40678082010c6d4873711ce0174406816511da2b745d88e0b21f2019c0f68cb3043a31740e88a37038e2362057c22714e2033402080430e6e36a447388e517620174552880d06d60da45348a6b072e02bc317901d0b120742066c0070193023c000800504da1a047ff86cd047d03061fa8bb1042e18b459e88b5191a106c37040a5959a00ac08540198086006204fc0011b5202946594089848e09ac11c81b2810b09ac11e4081972604d42ea8a3e80cf2e546c5821080b713ac37f8728805f000427a855d044a0c7c02781ff08ca12c412440238e7a239c4728449154a2fcc0c0400d8002102406f85570a5213fc41f80670325001e006800700920a1c31a805a8023000418f879309ea1a1c2ae84af009e1e5423283db03fe17cc48e88ce801b001c0248081001a004439e88e5154a008c6e48a551952278a011ca250c6a021200bc421163a005a008c007009202040068011005e01540e4873d11ca2a9401182c9184d004600380550e72239c47688e511de23c402e8add17e62eac3da89df227e28843128d4306ae16640448a6b14a21ffc1198b1d0c85003627c809f000e0204060800d00920154008873d11de2eac89f88f10f6a23b456e88e700ba025c7d38d4306ae16642c98089148e28b411987ff0402190a008c73d11ce21ac02e8b45000e01544ea8a1913da286c43a85930a260fc42b88c4900221444063828b004e07340e38b80813f0004003808101820034017867b09f213a42824081805e001c024809f0102032401c86350e7a23945528af5083e3ada064c001040619ec5828f3f0b8e1ad47da4081813e0424017800700aa13e40648081000e01541648d9e819319ec18085048183001c024848a8153424c000409f800200bc00380490cf2089404f81c90152001c02a873d0046239c4728aa51a5e1eb2054c55d09ea1e4c02a85ef15e6308c0eb8173051d027e000802f044a093a00bc92b002d025e08589d88047239c5a28bbf00462872040c92d010100be0038049008600bc04b400d8bde) (ReplayFast.packedGroup 6 0x29344ec8a3f206e3c340648007065e236c843856f0baa1bac0768eb30e11008e004800b81d2001427c816b01761412004c00b000e0094005873d11ca2d2c004819d04e500661cc8df68013002c00c8275000a09f439e88e7168a090c01180070192027413988e5169602ac34688f10f6a23bc5d58bf311da2b744358bb1051a18b44d58071022a183432c8a8b11862164434802904b6009c11a817b001219fc1cb83ef01321b1c61a4009801202cc05b80b908e6144c15e81110af2163c2a184f500f9009e00380c90d1a089c0134029800e0cbc84380350add009e39e88e7168a027447887b5051a0b4417380370132165402040238016073a00cc00b0032001c01180258142073a011c00b022e09ca00cc00b0e7223945a58049014609cc00384f90412096a00bc15509a500567e1869a8017005c02a800b0092005400b80490086002c002873911ce01743ac834f17622e544778bab11da2b7440288bd00aa31242cc85971c160da40b580c10a0e027c03681dd13c227e453980c31a12053c016865e802f005c021800b0046009400c8c48804b008c00b8e0b0086002c0028007065e143407d873d189236a465988e711da23942cb8599069e0da40ee8029176222f456e8b4b0a4201bc3248855018600ac50089e914fe078483980750e82002405b811307f1008e00b8e0b0086002c00280a30e7a31246d4836911ce23b447288ef02ca2ec456e8bf317562e5410c8023149a28044f4826114fe296c2cd90730a1e2c9c2838d030cbd008e005809a802f1a340058005002e008c06680270e6e009447388e513b229144f88a3f1fae00640784027800a002c5268a0114f225544f48a5b0b262b3466a873d0c5a0fdc1f780cb018e239c47688e50dc22ec44028add17e6192c684892b163a031432f4023802e1a34005873911ce23b44728bb115ba2d2c5ca821900323124488828b004a293401d8a44803302bc2964017800e001400580510e72239c47688e5176201744028c1515ba2d2c5f98b9509f2028c011816b0032163c2cb8017004e1b3406d4017802e40dc0e585c914a63c3c51a4017800a28044f48a5b002e28f2015c0ab07c5009e2a784f509fe273c35287010235008e005873911ce2ec45ca88e5169623b456e886b000e008c4888a51069e04fc5384023976216645288a6913ee29c45d48dd507c5006600580071892244435a834f1fee0fb48b780c08017008c0058007004e01540508018804b164c003832f0e6e244456688e706d60da40158b4500ba21ac4118757093a01942fa88690fde3f541e78024804f0124005c00b1c16010c01182270e76312447388e517622d1402e8b4b172a1d64077803102ca01ec10e8cb300662a2a005c0230e6e239c5d88b950d1a089c00380310192001439b88e717622e544768add10d601745a28007065e164c4118571012e21d41b485110eae031c24e80270f9e01942fa800b0ed63e5c43487ef010613140564031949a00c452240238046015427c80d7044e001401c8e0b0e76312447388ed11ca165c2cc8bb100ba2b745f9875901fa27845298a7312562c741b486f11fb103f62cc8597043a192c06c81c7167503be0778a7881130d3c04440fb9c1629e45398e090459035e02180398092008e0518227000a1ce447388e517622d2c5528bf3172a13e401c8a5b13d232dc07985d30bae008c66c82e705d2040a01cc031129e294a019c1c701b1003e11080d70a09003680180d4800b001c00280a1039e001400380a1000a0154084873b11ce2d140068bbf0f96290a006c00f001a00cc01c894113ee294419d8a32808301040c4400197da000207cc83f000103de163800081d7040400040e997ca0002072c867000103860de800081bf1b6400040d581aa000206ec0fd0001036e14e800081b301040e840d7951a0002069c8e1000103464b58000819f456c00040c182de000205dcd11000102c67ff80008153400400040a581c20002044c3050001020602081ee80df0c2c000406d860e0002033c2050001017e0fe8000809b080c000403f83ea000201ec31f000100e6002805509f2022200ac0431c161ce462488e711da164c2cb85991762112456e89f1148a291c874901d13260ba45e083cd0dc1003e00280070142073c00080050092010c02a80190e7236a4473834f176229a46af8c72800b00e40078273002a0494007803904e600140198235021214ac39e88e5169602ac81b8f130c121f7c168826915520ba407d4015800e0014019800f007209cc00a873d11da2b7402f82aa8073003c00380050e7a23b456e8273006600f2007c00500660424007803912aa280451e8739007e042c52684f90526296a01fc0050066003c01c8739147a28044aa82930432296a01cc04d001e001c00280330e7223b44728add169600fc27c806100722fec2ea89a280c30cc4000403f8e7223945528b4b11da2b74030893513e228b41cb80ab206e085c1078ad30e620ba401f406182120182026c00f000e001401981090432028c39b88e51696032401c8e3307360e6439b88e7168a2efc47887b511da2b7402e88e500ce21d40268a2f1c2229540a48bb280cf28b451f8cd71b3100ce000831f0151003e0028109001a003c019806e80c3164c052405f80020894074404b80021b247ce81bd00bd00ce0078005001a))) (q (q (ReplayFast.packedGroup 6 0x48c27a8019065e18b4343801f06b23de4001834f06d20dac48589090d6a1b042fa884910d63ec43f78575025e02e41a3813702fa0eda00fc005000e022c006811f03c600542ea801d014e164c005868d00320cbc31686eb0dee1be400f8091050207e4304860d0fde21a409981ed121211cc11586070d86008200fc007000a003408f81e3002a1754045801d014e164c64881230d0e002c03f8019007a04e4257804f01a615740c6809502fe0f6c6d18dc117f6313c02d80d5121e06ac16680d10f6a0ec200ec005000e0024006811f03c600542ea8019065e022c316801d02c2018c00d8cad121201742e48057102205b200ec00503c6022c00e816900d61bac27f8dcd21ca007a00ec005023e078c0398091003a3de4485882b09fe00fc09d818d041a2e5a00ec007004e172437b86f9003a1d5c3ad836b0049007600380090b32165c283801c804f001408f85d511ee2d2c160401d800a024400e811e804b001400380090122047c062801d8502197a00ac005000e003408f8019065e022c31681e3004a029c064816100c6006c0138169066e13bc0f6801d0016177c2ee80150cbd007600380090b3a00ac2f48811003a05b2013c005000e078c045800d004a0064064816100c6006c00b811f0c5a009c0488281084e005432f82a3073202147198bff043e023c484858f08ce00fc02e81b30eb23c441a7806e802b001400380a7084e018c0b0808b0c5a2194014802b101a23f447f887711820054288402b800e00242cd859d0a0d00a6003800500c60584045862d0b920da447f88f701c623045a5827b0d3632b482d80f4804f001400c80250192018c006811f0116029c0f1801b2062048c343801709ea00f409c84af009e1574017818d04ae025426e8729121e313c04782cd0f6a06ac01f80890789009600280070012143400c808b0c5a078c064816100c6006c0c6825717fe087c484849100ba172402340239e261bdc485890919e621ac13c866a80430024003839b0b261c7c32f88fd11ee031443b88470196145c2b98e4b0219003610c800d09f20014048808b0c5a078c053818d0042176c2ec8207000e00242c980250cb2197c0628023202100960d780068043001c2c98bfb20ae242c48486c310ee212402e8c8d05ce21d40e98510801b0014003808b03c600340b4833709de13e4053821900d61bac00d86f7000e00242c9862d03da00842ed86590cbe141c43a8023848223f2010c00717f60ae4484400d800e002400280170212006404581e3044e01cc053818d043200842ed85d9004600343e58161121238ca011c005000e029c045862d0246039c10386590cbe1fec0118f492021008e00480070d86031443a836b11fa0ad445382e701022c32006c03d00e6151c27a8687095e013c069846501ba10ac6d18385001a04a2010c007000a029c2c982270c5a2fec82b890b12121b0c36088a71092017464682e710ea03640e9864c803b177c2ee865e8033001400380090032029c0f1822907220d5c045862d003a047c0d081a3033e212447b85df0bba20dc4858fa710ea0ccc60480c50562197a00ec005000e0064053822906ae022c31681a1056a086200cc00503c6028c27c811f0baa067a00bc00500fd004e002800703c6018c00d904c8017001400381e302c2006c6894009800a059a003c15d000b0014003802500150016002800700160074009805500121cf447388ed11de23c45a2805d15ba2eac3da913f003203dc0618f1110460d1c4ec8a470f2e1bc40c8802d096e190c00b40198016004c003834f0142002c00c8054803b012400540138026001c00480010042001c004800b000a05ac014805501ee0304052805f003a014c16b80bc803b01541a2834704e202f4049801c8043002400380b108161b7407c401380120014003802101ee029400980df1ede01e4033826500520a8412280c08043004c058400b800a002c13e873d11ca2a945a582730012001c1688c750ee60a1c37586c901d2273c11a8217172e141412d40198042244200bc1fb0ffe26ea005c73911e21ed44778bab11ce2d1400480050046002c5be8017003227a453f8a5b005a011200cc73911ca2d2c015873911ce2d145be88e5154a2d2c00c8a55072e332407987730c3a0a9a00cc73911ca2d2c00c88e700ba21d44768add0c6a38cc038839b0061005e01180050e72239c02e8b450012001c01380c88017008c39c88f10f6a23bc5d588ed15ba239c45e805d00120014005801712aa27a453f863510ea1bc4646802d00621bbc5a48d0b097e108c450869a8063190c32f87ff189236a42cd82be805b00140d68395005a00c41e140178a561ce447887b511de2eac4728b4b0012005c002802b072e40dc3e4854d005a00c61a780c301ed00ae0028c7513c5005e39c88e51696239c02e8b45001218fc2c9857120220b3c14588750a22127400b87ce801f03a400740278ae20d3c30b80f680471ce44728b4b0046009c01580230e7223945f98aa511da2b740048005000e0004018803312aa27a45008a7f20e6085c1548fa900b2056a019c73911ca2d2c12a8bfa80633844892402b80461ce44728b4b09f2009a014c07700ce02a2013ca4d072e4592000c04d0cf600044198bdd014a033a011c73911ca2fcc5a588e710d6002400380e9004601843648005000e) (ReplayFast.packedGroup 4 0xc00b87930092058431a806303e608a41ab8759034623da005c237014d000e002800703c6002c009800d002a029c00b800f023e175400c8005000e002407481690006048c78784210872109c440888507360e6414a87ca8007001c00480e90d1a17542c9863f0cf213d444d80e1009601e4375815106b23de4001836912121f3c43584930ae5003e002800700260054053859303c60714006800f00150066031801b0005005600280130016078c00a8161003618d403f81c9024613e40df4015800a0034005801303c61b245e5812309f2047c2ea8421002a1bac68c4015800a047c075838b03a9004e00281e30026028c064816100c6006c0028007001218d4053832f03c6063412b8bff225e24242cd859d05ce017445e87590d3a0d3c1b4825109a607dc1f64013800a002c0f18229002603a40b480150dd640cc54e4015800a08a40518013010e002a006c0050452004c003800503c608a41c8835700161b2407481690342327410b80b517a5002e00280070012078c045862d001a047c00a85d5003a029c2c9800b0d1a00640b4833709de07b4011801f121624245fb805d10d6404443a85750ae60314032865f10d2061c23984250a6d007e002894f023d00660038009000a0074045800d023e078c00a85d5014e164c005807f1922)) (q (ReplayFast.packedGroup 3 0x3408f804902c218d4004809101e60ef40348169000208a2004c005000e000c00b804902c218d405080e504522a9c0b44007800e0014004800300aa003408f80170092058431a80630116003c0538593017e004c008809101e6002c174801511fa21dc4158bf70482144465b892b163a08bc1f7808c802b00140039011014d002e002800b000d004e003800500120154053859302c218d40318169042e004c47e88a7105633cc424898b0de22c6433882e905ce0fbc0ec86cf072a0c6a009c757000d003e0028017000601240b08635001a047c007809101e601a40cd400f800a000c00b80a100e605da006c005000e) (ReplayFast.packedGroup 1 0x280010006005c02481610c6a018c02a800b01420682000c005002e001c0e481230006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449821 : (runProg 6 (evenMask 217) (s2449821,get4 s2449821 0) p2449821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h48 h51 h52 h58 h59 h61 h64 h91 h105 h115 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449821 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3509,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z4047,Z884,Z884⟩,Z1725,Z2430⟩,⟨⟨(R u7 Z295 7),Z3718,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z4165,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1889,Z2689⟩,⟨⟨(R Z521 u91 91),Z3878,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1306,(R u121 (R u105 Z2102 105) 121),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z691 7),(R Z3963 u48 48),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1528 u96 96),(R u105 Z2309 105),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z948 u91 91) u115 115),(R Z4082 u48 48),(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u51 Z1754 51),Z2482⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3763,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1105,(R u70 Z1935 70),(R Z2726 u61 61)⟩,⟨⟨Z569,Z3903,Z569,Z569⟩,Z1416,(R u105 Z2150 105),(R u120 Z2903 120)⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1547 27),(R Z2353 u48 48),Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z993,Z4114,Z993,Z993⟩,(R (R Z1824 u44 44) u52 52),Z2547⟩,⟨⟨(R u65 Z405 65),Z3806,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R u7 Z1973 7),Z2770⟩,⟨⟨Z612,(R Z3923 u48 48),Z612,Z612⟩,Z1462,Z2253,Z3095⟩,⟨⟨Z792,Z4005,Z792,Z792⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2372,Z3373⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3658,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z4135,Z1035,Z1035⟩,Z1849,(R Z2593 u122 122)⟩,⟨⟨Z466,Z3841,Z466,Z466⟩,(R u57 Z1225 57),Z2005,(R u120 Z2793 120)⟩,⟨⟨(R u6 Z650 6),Z3943,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,Z2269,Z3204⟩,⟨⟨Z849,Z4025,Z849,Z849⟩,(R u65 Z1679 65),(R Z2404 u48 48),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4053,Z894,Z894⟩,Z1733,Z2464⟩,⟨⟨(R u71 Z302 71),Z3724,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1076 6),(R Z1900 u69 69),Z2693⟩,⟨⟨Z527,Z3882,Z527,Z527⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2109 105) 121),Z2847⟩,⟨⟨(R u7 Z700 7),Z3969,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1533 u96 96),Z2317,Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3574,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z4088,Z952,Z952⟩,Z1768,Z2486⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3780,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2742⟩,⟨⟨Z577,Z3907,Z577,Z577⟩,(R (R Z1423 u91 91) u96 96),(R Z2169 u122 122),(R u120 Z2908 120)⟩,⟨⟨Z735,Z3991,Z735,Z735⟩,(R u27 Z1553 27),Z2358,Z3323⟩⟩,⟨⟨⟨Z162,Z3621,Z162,Z162⟩,⟨Z1000,Z4120,Z1000,Z1000⟩,Z1831,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z431,Z3817,Z431,Z431⟩,(R u71 Z1156 71),(R u7 Z1978 7),(R u120 Z2780 120)⟩,⟨⟨Z622,Z3929,Z622,Z622⟩,(R Z1478 u125 125),Z2257,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),Z4011,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2378,Z3380⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3670,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,(R Z4140 u48 48),Z1043,Z1043⟩,Z1860,(R u51 Z2613 51)⟩,⟨⟨Z474,Z3860,Z474,Z474⟩,(R u57 (R u27 Z1232 27) 57),Z2042,Z2804⟩,⟨⟨(R u70 Z664 70),Z3947,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1496 32),Z2273,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z858,Z4031,Z858,Z858⟩,Z1695,Z2411,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z902 51),Z4058,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1743,Z2468⟩,⟨⟨(R u71 Z310 71),Z3739,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1091 70),(R u6 Z1914 6),Z2703⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3895,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u27 Z1336 27),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z706 7),Z3975,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1538 32),Z2334,Z3296⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3579,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4104,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1795 u115 115),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z373 1),Z3786,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z590,Z3915,Z590,Z590⟩,Z1436,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R Z761 u48 48),Z3995,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1582 u91 91) u96 96),Z2362,Z3335⟩⟩,⟨⟨⟨Z188,Z3632,Z188,Z188⟩,⟨Z1004,(R Z4124 u48 48),Z1004,Z1004⟩,Z1837,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z442,Z3823,Z442,Z442⟩,(R u32 Z1174 32),(R u71 Z1993 71),Z2784⟩,⟨⟨Z633,Z3935,Z633,Z633⟩,(R u32 Z1482 32),Z2261,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z809 1),Z4015,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1650 1),Z2382,Z3386⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3696,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1053 u69 69),(R Z4146 u48 48),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1874 u5 5),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z481,Z3864,Z481,Z481⟩,Z1274,(R u120 Z2049 120),(R u51 Z2819 51)⟩,⟨⟨(R u70 Z673 70),Z3955,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1506,Z2285,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z868,Z4037,Z868,Z868⟩,Z1704,Z2415,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z909 27),Z4078,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1748,Z2473⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3750,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1099 70),(R u6 Z1921 6),Z2713⟩,⟨⟨Z559,Z3899,Z559,Z559⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2143 u44 44) u58 58),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z720 71),Z3979,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1543 32),Z2339,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3596,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,Z4110,Z988,Z988⟩,Z1803,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u1 Z385 1),Z3792,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1139 71),(R u7 Z1965 7),Z2759⟩,⟨⟨(R Z602 u5 5),Z3919,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1453 u61 61),(R u105 Z2197 105),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z786 u96 96),(R Z3999 u48 48),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1589 32),Z2367,Z3351⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3651,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),Z4130,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1843,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z457,Z3835,Z457,Z457⟩,(R u120 Z1202 120),(R u71 Z2000 71),Z2788⟩,⟨⟨(R u6 Z642 6),Z3939,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1486,Z2265,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4021,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1661 u41 41),Z2396,Z3415⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3712,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1060 6),Z4152,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1881,(R u120 Z2685 120)⟩,⟨⟨(R u27 Z493 27),Z3874,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1292 u28 28) u58 58),(R u121 (R u105 Z2093 105) 121),(R u51 Z2824 51)⟩,⟨⟨(R u70 Z679 70),Z3959,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1516,(R (R Z2302 u41 41) u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z876,Z4041,Z876,Z876⟩,Z1715,Z2422,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z886,Z4049,Z886,Z886⟩,Z1727,Z2433⟩,⟨⟨(R u7 Z296 7),Z3719,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z4166,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1890,(R u120 Z2690 120)⟩,⟨⟨(R Z524 u91 91),Z3879,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1312,(R u121 (R u105 Z2104 105) 121),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z694 7),(R Z3964 u48 48),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1529 u96 96),Z2311,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R (R Z949 u91 91) u115 115),Z4083,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u51 Z1758 51),Z2483⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3775,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1110,(R u70 Z1938 70),Z2729⟩,⟨⟨Z570,Z3904,Z570,Z570⟩,Z1417,Z2154,(R u120 Z2904 120)⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1549,(R Z2355 u48 48),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z994,(R Z4115 u48 48),Z994,Z994⟩,(R (R Z1825 u44 44) u52 52),Z2548⟩,⟨⟨Z421,Z3810,Z421,Z421⟩,(R u71 Z1152 71),(R u7 Z1974 7),Z2771⟩,⟨⟨Z616,(R Z3924 u48 48),Z616,Z616⟩,Z1468,Z2254,Z3097⟩,⟨⟨(R u1 Z795 1),Z4006,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2374,Z3375⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3661,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1037,Z4137,Z1037,Z1037⟩,Z1850,(R u51 Z2606 51)⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,(R u57 Z1226 57),Z2011,(R u120 Z2794 120)⟩,⟨⟨(R u6 Z651 6),Z3944,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1492 32),Z2270,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z850,Z4027,Z850,Z850⟩,(R u105 (R u65 Z1681 65) 105),(R Z2406 u48 48),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z4054,Z897,Z897⟩,Z1736,Z2465⟩,⟨⟨(R u71 Z303 71),Z3733,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1077 6),(R Z1901 u69 69),(R Z2697 u115 115)⟩,⟨⟨Z528,Z3883,Z528,Z528⟩,(R (R Z1320 u89 89) u122 122),(R u105 Z2112 105),(R Z2858 u115 115)⟩,⟨⟨(R u7 Z701 7),Z3970,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1534,(R u105 Z2320 105),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3575,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z957,Z4089,Z957,Z957⟩,Z1774,Z2487⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3782,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z578,Z3908,Z578,Z578⟩,(R (R Z1424 u91 91) u96 96),Z2170,(R u120 Z2909 120)⟩,⟨⟨Z739,Z3992,Z739,Z739⟩,Z1575,Z2359,Z3328⟩⟩,⟨⟨⟨Z163,Z3623,Z163,Z163⟩,⟨Z1001,Z4121,Z1001,Z1001⟩,Z1833,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z434,Z3818,Z434,Z434⟩,Z1158,Z1979,(R u120 Z2781 120)⟩,⟨⟨Z625,Z3930,Z625,Z625⟩,(R (R Z1479 u89 89) u125 125),Z2258,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4012,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1640,Z2379,Z3382⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3684,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1045,(R Z4142 u48 48),Z1045,Z1045⟩,Z1864,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u27 Z477 27),Z3861,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1234 57),(R u120 Z2043 120),Z2806⟩,⟨⟨(R u70 Z667 70),Z3948,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1497 32),Z2276,(R Z3210 u122 122)⟩,⟨⟨Z860,Z4032,Z860,Z860⟩,Z1696,Z2412,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z903 27),Z4060,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1744,Z2469⟩,⟨⟨(R u71 Z311 71),Z3743,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1093 70),(R u6 Z1915 6),Z2704⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3896,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u27 Z1339 27),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z2889 120)⟩,⟨⟨Z709,Z3976,Z709,Z709⟩,(R u32 (R u27 Z1539 27) 32),Z2335,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3589,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z976 u28 28) u52 52),(R Z4105 u48 48),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1796 u115 115),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z376 1),Z3787,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z596,Z3916,Z596,Z596⟩,(R Z1450 u61 61),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z769,Z3996,Z769,Z769⟩,(R (R Z1583 u91 91) u96 96),Z2363,Z3337⟩⟩,⟨⟨⟨Z189,Z3633,Z189,Z189⟩,⟨Z1013,Z4125,Z1013,Z1013⟩,Z1839,Z2579⟩,⟨⟨Z443,Z3824,Z443,Z443⟩,(R Z1186 u56 56),(R u71 Z1994 71),Z2785⟩,⟨⟨(R u6 Z635 6),Z3936,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1483 32),Z2262,Z3158⟩,⟨⟨(R u1 Z811 1),Z4016,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1653 1),Z2393,Z3388⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3707,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1054 u69 69),Z4148,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1875 u5 5),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u27 Z484 27),Z3866,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1275,(R u120 Z2051 120),Z2820⟩,⟨⟨(R u70 Z674 70),Z3956,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1512,(R (R Z2297 u41 41) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z872,Z4038,Z872,Z872⟩,Z1705,Z2416,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4079,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u51 Z1749 51),Z2474⟩,⟨⟨Z315,Z3754,Z315,Z315⟩,(R u70 Z1100 70),(R u6 Z1923 6),(R Z2721 u61 61)⟩,⟨⟨Z565,Z3900,Z565,Z565⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u105 Z2145 105),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z721 71),Z3980,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1544 32),Z2346,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3602,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z4111,Z989,Z989⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z396 65),Z3801,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),(R u7 Z1967 7),Z2760⟩,⟨⟨(R Z605 u5 5),Z3920,(R Z605 u5 5),(R Z605 u5 5)⟩,(R Z1454 u61 61),(R Z2221 u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z789 u96 96),(R Z4000 u48 48),(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1590 32),Z2368,Z3352⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3652,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z4131,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1846,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z459,Z3837,Z459,Z459⟩,(R Z1210 u96 96),(R u71 Z2002 71),(R u120 Z2790 120)⟩,⟨⟨(R u6 Z644 6),Z3940,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,Z2266,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4022,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u65 Z1670 65),Z2398,Z3417⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3713,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),Z4159,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1883,(R u120 Z2686 120)⟩,⟨⟨Z496,Z3875,Z496,Z496⟩,(R (R Z1293 u28 28) u58 58),(R u121 (R u105 Z2096 105) 121),(R Z2830 u56 56)⟩,⟨⟨Z682,Z3960,Z682,Z682⟩,Z1517,Z2304,Z3247⟩,⟨⟨Z878,Z4043,Z878,Z878⟩,Z1716,Z2424,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3512,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z889,Z4051,Z889,Z889⟩,Z1730,Z2434⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3721,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4167,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1892,(R u120 Z2691 120)⟩,⟨⟨(R Z525 u91 91),Z3880,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2106 105) 121),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z695 7),Z3965,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1530 u96 96),(R u105 Z2313 105),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3570,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4085,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u51 Z1760 51),Z2484⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3776,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1113 7),(R u70 Z1940 70),Z2730⟩,⟨⟨Z574,Z3905,Z574,Z574⟩,Z1421,Z2156,(R u120 Z2906 120)⟩,⟨⟨(R u71 Z730 71),Z3987,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1550,Z2356,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z995,Z4116,Z995,Z995⟩,Z1828,Z2551⟩,⟨⟨Z424,Z3811,Z424,Z424⟩,(R u71 Z1153 71),(R u7 Z1976 7),(R Z2776 u56 56)⟩,⟨⟨Z618,Z3925,Z618,Z618⟩,(R (R Z1476 u89 89) u125 125),Z2255,Z3098⟩,⟨⟨(R u1 Z798 1),Z4009,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1611 32) u64 64),Z2376,Z3376⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3663,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z4138,Z1039,Z1039⟩,Z1851,(R u51 Z2607 51)⟩,⟨⟨Z471,Z3858,Z471,Z471⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2035 u48 48) u56 56),Z2796⟩,⟨⟨(R u6 Z653 6),Z3945,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1493 32),Z2271,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z854,Z4029,Z854,Z854⟩,(R u105 (R u65 Z1684 65) 105),Z2409,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,(R Z4055 u48 48),Z898,Z898⟩,Z1741,Z2466⟩,⟨⟨(R u71 Z308 71),Z3735,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1086 70),Z1905,Z2700⟩,⟨⟨Z532,Z3884,Z532,Z532⟩,(R Z1321 u122 122),Z2117,(R u120 Z2886 120)⟩,⟨⟨(R u7 Z703 7),Z3973,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2326 u125 125),Z3293⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3577,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z963,Z4102,Z963,Z963⟩,Z1777,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z368,Z3783,Z368,Z368⟩,(R u7 Z1122 7),(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z579,Z3911,Z579,Z579⟩,(R (R Z1426 u91 91) u96 96),Z2188,(R u120 Z2910 120)⟩,⟨⟨(R u32 Z745 32),Z3993,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1576,Z2360,Z3331⟩⟩,⟨⟨⟨Z164,Z3627,Z164,Z164⟩,⟨Z1002,Z4122,Z1002,Z1002⟩,Z1835,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z437,Z3820,Z437,Z437⟩,Z1163,(R u71 Z1988 71),(R u120 Z2782 120)⟩,⟨⟨(R Z627 u69 69),Z3933,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2259,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),Z4013,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1644 1),Z2380,Z3384⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3689,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,(R Z4144 u48 48),Z1048,Z1048⟩,Z1866,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z478,Z3862,Z478,Z478⟩,(R u57 Z1235 57),(R u120 Z2045 120),(R u51 Z2817 51)⟩,⟨⟨(R u70 Z668 70),Z3951,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1499,Z2278,Z3211⟩,⟨⟨Z863,Z4034,Z863,Z863⟩,Z1698,Z2413,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z905 51),Z4061,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1745,Z2471⟩,⟨⟨(R u71 Z312 71),Z3746,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1095 70),(R u6 Z1918 6),Z2706⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3897,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z714 71),Z3977,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 (R u27 Z1540 27) 32),Z2336,(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,⟨(R (R Z977 u28 28) u52 52),Z4106,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R Z1798 u115 115),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u1 Z379 1),Z3789,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),Z1952,Z2753⟩,⟨⟨Z599,Z3917,Z599,Z599⟩,(R Z1451 u61 61),(R (R Z2195 u44 44) u59 59),Z3052⟩,⟨⟨Z772,Z3997,Z772,Z772⟩,(R Z1584 u96 96),Z2365,Z3339⟩⟩,⟨⟨⟨Z190,Z3635,Z190,Z190⟩,⟨Z1019,Z4127,Z1019,Z1019⟩,Z1841,Z2580⟩,⟨⟨Z450,Z3830,Z450,Z450⟩,(R u120 Z1193 120),(R u71 Z1997 71),Z2786⟩,⟨⟨(R u6 Z638 6),Z3937,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1484 32),Z2263,Z3178⟩,⟨⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1656 1),Z2394,Z3390⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3708,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1056 u69 69),Z4150,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1876 u5 5),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u27 Z486 27),Z3868,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1277,(R u120 Z2054 120),Z2821⟩,⟨⟨(R u70 Z676 70),Z3957,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,(R (R Z2299 u41 41) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z873,Z4039,Z873,Z873⟩,Z1707,Z2418,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4080,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1751,Z2479⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3756,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1102 70),(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨Z566,Z3901,Z566,Z566⟩,(R (R u27 Z1348 27) u59 59),(R u105 Z2147 105),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1545 27),Z2348,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z990,Z4112,Z990,Z990⟩,(R Z1822 u52 52),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z399 65),Z3803,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),(R u7 Z1968 7),Z2761⟩,⟨⟨Z609,Z3921,Z609,Z609⟩,Z1456,Z2250,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z790 u96 96),Z4001,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1595 32),Z2369,Z3353⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3653,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1032,(R Z4132 u48 48),Z1032,Z1032⟩,Z1847,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z460,Z3839,Z460,Z460⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2003 71),(R u120 Z2791 120)⟩,⟨⟨(R u6 Z647 6),Z3941,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1488,Z2267,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z845,Z4023,Z845,Z845⟩,(R u65 Z1673 65),Z2399,Z3425⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3715,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1065 6),Z4160,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1884,Z2687⟩,⟨⟨Z504,Z3876,Z504,Z504⟩,(R Z1294 u58 58),(R u121 (R u105 Z2098 105) 121),(R u120 Z2834 120)⟩,⟨⟨Z686,Z3961,Z686,Z686⟩,Z1525,Z2306,Z3257⟩,⟨⟨Z880,Z4045,Z880,Z880⟩,Z1718,Z2425,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3515,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z4052,Z892,Z892⟩,Z1731,Z2462⟩,⟨⟨(R u71 Z301 71),Z3722,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1074 6),Z1895,(R u120 Z2692 120)⟩,⟨⟨(R Z526 u91 91),Z3881,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2107 105) 121),Z2846⟩,⟨⟨(R u7 Z697 7),Z3966,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1531 u96 96),(R u105 Z2315 105),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3572,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z4087,Z951,Z951⟩,(R u51 Z1763 51),Z2485⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3778,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z2736⟩,⟨⟨Z575,Z3906,Z575,Z575⟩,(R (R Z1422 u91 91) u96 96),Z2161,(R u120 Z2907 120)⟩,⟨⟨(R u71 Z732 71),Z3988,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1552 27),Z2357,Z3321⟩⟩,⟨⟨⟨Z161,Z3620,Z161,Z161⟩,⟨Z998,Z4118,Z998,Z998⟩,Z1829,Z2560⟩,⟨⟨Z425,Z3816,Z425,Z425⟩,(R u71 Z1155 71),(R u7 Z1977 7),(R Z2777 u56 56)⟩,⟨⟨Z619,Z3926,Z619,Z619⟩,(R (R Z1477 u89 89) u125 125),Z2256,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z800 1),Z4010,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2377,Z3378⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3665,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4139,Z1041,Z1041⟩,Z1852,(R u51 Z2610 51)⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,(R u57 (R u27 Z1231 27) 57),(R u120 Z2040 120),Z2797⟩,⟨⟨(R u70 Z661 70),Z3946,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1494 32),Z2272,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z856,Z4030,Z856,Z856⟩,Z1693,Z2410,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z900 27),Z4056,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1742,Z2467⟩,⟨⟨(R u71 Z309 71),Z3737,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1089 70),(R u6 Z1912 6),Z2701⟩,⟨⟨Z538,Z3886,Z538,Z538⟩,(R u27 Z1333 27),Z2135,(R u120 Z2887 120)⟩,⟨⟨(R u7 Z704 7),Z3974,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1537 32),Z2329,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3578,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z4103,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1783,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z370 1),Z3784,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨Z580,Z3912,Z580,Z580⟩,Z1428,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u120 Z2911 120)⟩,⟨⟨(R u32 Z751 32),Z3994,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1581 u91 91) u96 96),Z2361,Z3333⟩⟩,⟨⟨⟨Z187,Z3629,Z187,Z187⟩,⟨Z1003,Z4123,Z1003,Z1003⟩,Z1836,(R Z2566 u58 58)⟩,⟨⟨Z440,Z3821,Z440,Z440⟩,(R u32 Z1168 32),(R u71 Z1991 71),(R u120 Z2783 120)⟩,⟨⟨(R Z628 u69 69),Z3934,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,Z2260,(R Z3103 u123 123)⟩,⟨⟨(R u1 Z808 1),Z4014,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u1 Z1647 1),Z2381,Z3385⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3690,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),(R Z4145 u48 48),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1869,(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u27 Z480 27),Z3863,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1269,Z2048,(R u51 Z2818 51)⟩,⟨⟨(R u70 Z670 70),Z3952,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1500,Z2280,Z3231⟩,⟨⟨Z866,Z4036,Z866,Z866⟩,Z1701,Z2414,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4062,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1746,Z2472⟩,⟨⟨(R u71 Z313 71),Z3749,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1097 70),(R u6 Z1920 6),Z2707⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3898,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2142 u41 41) u58 58),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z717 71),Z3978,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 (R u27 Z1541 27) 32),Z2337,Z3302⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3593,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z4108,Z982,Z982⟩,Z1799,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u1 Z382 1),Z3791,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1130 7),Z1958,Z2758⟩,⟨⟨(R Z601 u5 5),Z3918,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1452 u61 61),(R (R Z2196 u41 41) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z778,Z3998,Z778,Z778⟩,(R (R Z1585 u91 91) u96 96),Z2366,Z3341⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3641,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z4129,Z1022,Z1022⟩,Z1842,Z2583⟩,⟨⟨Z453,Z3833,Z453,Z453⟩,(R u120 Z1196 120),(R u71 Z1999 71),Z2787⟩,⟨⟨(R u6 Z641 6),Z3938,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1485 32),Z2264,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4020,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1659 1),Z2395,Z3413⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3710,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z4151,Z1057,Z1057⟩,Z1880,(R u120 Z2684 120)⟩,⟨⟨(R u27 Z490 27),Z3873,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1291 u28 28) u58 58),Z2059,(R u51 Z2823 51)⟩,⟨⟨(R u70 Z677 70),Z3958,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1514,(R (R Z2301 u41 41) u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z875,(R Z4040 u48 48),Z875,Z875⟩,Z1710,Z2420,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4081,Z925,Z925⟩,(R u51 Z1752 51),Z2480⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3757,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1103 70),(R u6 Z1925 6),(R Z2725 u61 61)⟩,⟨⟨Z567,Z3902,Z567,Z567⟩,Z1415,(R u105 Z2148 105),(R u120 Z2902 120)⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1546 27),(R Z2351 u48 48),Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3614,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,Z4113,Z992,Z992⟩,(R (R Z1823 u44 44) u52 52),Z2541⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3805,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1146 71),(R u7 Z1971 7),Z2762⟩,⟨⟨Z610,Z3922,Z610,Z610⟩,Z1457,Z2252,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z791 u96 96),Z4002,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 (R Z1608 u28 28) 32),Z2371,Z3372⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3656,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1034,Z4133,Z1034,Z1034⟩,Z1848,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z463,Z3840,Z463,Z463⟩,(R u57 Z1223 57),(R u71 Z2004 71),(R u120 Z2792 120)⟩,⟨⟨(R u6 Z648 6),Z3942,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1490,Z2268,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z847,(R Z4024 u48 48),Z847,Z847⟩,(R u105 (R u65 Z1675 65) 105),Z2401,Z3427⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3716,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),Z4161,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1886,Z2688⟩,⟨⟨Z507,Z3877,Z507,Z507⟩,(R (R Z1295 u28 28) u58 58),(R u121 (R u105 Z2100 105) 121),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z688 7),Z3962,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1526,(R u105 Z2307 105),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z882,Z4046,Z882,Z882⟩,Z1722,Z2427,Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449821 ok2449821)
