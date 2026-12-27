import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 105565196386356) (lf 548869) (lf 548869)) (lf 3288703013) (lf 5839167571) (lf 3482023)) (node (lf 927837191354318982) (lf 11363464596172608667668) (lf 6376087639) (lf 3277117)) (node (lf 120409073868947) (lf 68723839311917) (lf 7047274537) (lf 3424627)) (node (lf 99517145063587) (lf 8338874188302428700867) (lf 7449960527) (lf 688135))) (node (node (node (lf 73733) (lf 12483231802) (lf 73733) (lf 73733)) (lf 4228259887) (lf 1531274456545771540) (lf 3260687)) (node (lf 10403094675) (lf 1396149972701069334) (lf 6913024067) (lf 3162443)) (node (lf 12684894365) (lf 106115557138589) (lf 13355938164705535475754) (lf 3441021)) (node (lf 6912548903) (lf 12027736546106338197510) (lf 811091) (lf 196625))) (node (node (node (lf 1630343) (lf 16912449620) (lf 1630343) (lf 1630343)) (lf 4362477615) (lf 52232909905995) (lf 3178789)) (node (lf 83418980732527781374738436) (lf 66524279119897) (lf 59930162520101) (lf 3359067)) (node (lf 14966579355) (lf 4228341807) (lf 68726792478821) (lf 12483338298)) (node (lf 26940786663433) (lf 129207314768067) (lf 206716307046456) (lf 15435874321))) (node (node (node (lf 918828892453732484) (lf 128658296356966) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959840787) (lf 51133398294557) (lf 3309873)) (node (lf 10330428900450345598996) (lf 855787295844155546) (lf 56631493189671) (lf 3457381)) (node (lf 2886000675) (lf 7121298999747529801888) (lf 139104127639725) (lf 1089656)) (node (lf 58827831877675) (lf 15906611405) (lf 901214) (lf 15435874328)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 6107619411) (lf 3178761)) (node (lf 401425) (lf 828761849185206420) (lf 6376054815) (lf 3440961)) (node (lf 1946378261) (lf 95507501207548606221221916) (lf 66527500738601) (lf 3375481)) (node (lf 99517413531813) (lf 55531042086981) (lf 131407411994831) (lf 14630469639))) (node (node (node (lf 1122437) (lf 119859653066816) (lf 1122437) (lf 1122437)) (lf 4228243495) (lf 52232641470535) (lf 3522835)) (node (lf 14161207443) (lf 8120639541) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 131407546245323) (lf 1105925)) (node (lf 96218610196643) (lf 1044949476048404616) (lf 2023651) (lf 12080783412))) (node (node (node (lf 237585) (lf 15704342614) (lf 237585) (lf 237585)) (lf 91880723694654925561987088) (lf 12765570287405265141786) (lf 3162407)) (node (lf 810733704834072708) (lf 106115288703145) (lf 59930162274341) (lf 3244381)) (node (lf 8191210140627843104918) (lf 106115691405487) (lf 68726792478765) (lf 1089620)) (node (lf 89464347826477860678582280) (lf 5167996997) (lf 208915598770236) (lf 983057))) (node (node (node (lf 647199) (lf 138554169589866) (lf 647199) (lf 647199)) (lf 12550824099) (lf 68725718556701) (lf 3522869)) (node (lf 1269787) (lf 35738222026805) (lf 13208364209916567142438) (lf 3457383)) (node (lf 11476967587) (lf 9445602264933327044768) (lf 1135037413930598572) (lf 1105937)) (node (lf 10994736874783114616866) (lf 6376005711) (lf 7382745150) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 6107586579) (lf 3195149)) (node (lf 1450129) (lf 4228325415) (lf 2105565) (lf 3227973)) (node (lf 4093911069) (lf 106115557187741) (lf 15638257833) (lf 3473785)) (node (lf 6641602578041397330052) (lf 15369543875) (lf 7449976937) (lf 15435874311))) (node (node (node (lf 1105927) (lf 12885884992) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 1540282755446358038) (lf 3522841)) (node (lf 46730922074131) (lf 3825541145) (lf 15369789603) (lf 3391829)) (node (lf 6375612447) (lf 4362592315) (lf 1071986469458690218) (lf 1187973)) (node (lf 783718705347707014) (lf 12175256455500821782594) (lf 1859763) (lf 688145))) (node (node (node (lf 1286289) (lf 126458467762266) (lf 1286289) (lf 1286289)) (lf 434227) (lf 999920078253867210) (lf 3162411)) (node (lf 2080579607) (lf 34638576115755) (lf 13134568226422339960868) (lf 3211615)) (node (lf 10625473221738958618640) (lf 105565935485086) (lf 8389501005) (lf 14630821978)) (node (lf 128105521160357) (lf 6241787981) (lf 141304224653501) (lf 11274616856))) (node (node (lf 1433745) (lf 31339638579237) (lf 14832853197) (lf 3506487)) (node (lf 10404369013426501156891) (lf 33539064504365) (lf 9076843046387410583718) (lf 3285391)) (node (lf 55528088969251) (lf 5570601027) (lf 1957999) (lf 11274616839)) (node (lf 129205167055019) (lf 7449731143) (lf 3187075) (lf 11274993704)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 51132995624981) (lf 3326221)) (node (lf 1812111379) (lf 1396149973103820838) (lf 7181475939) (lf 3162439)) (node (lf 6241624093) (lf 139100906021045) (lf 61030211084331) (lf 3219847)) (node (lf 2751782947) (lf 1630279) (lf 1657385143260479536) (lf 983047))) (node (node (node (lf 581639) (lf 15301640276) (lf 581639) (lf 581639)) (lf 16040452263) (lf 52233044189259) (lf 3277083)) (node (lf 46731190542357) (lf 35737953542169) (lf 15772442819) (lf 3359063)) (node (lf 4228112407) (lf 532543) (lf 7315742821) (lf 11275378728)) (node (lf 26940786663461) (lf 129206375243971) (lf 25233924200) (lf 14630469649))) (node (node (node (lf 1679493) (lf 126459138850916) (lf 1679493) (lf 1679493)) (lf 483379) (lf 999919527894007962) (lf 3309867)) (node (lf 5838725143) (lf 11584825526706189451290) (lf 1044961022799544484) (lf 3309923)) (node (lf 2617548835) (lf 11806208975238511067168) (lf 139104127639781) (lf 15436128358)) (node (lf 8560118005452542083208) (lf 7315628109) (lf 140754468700348) (lf 688152))) (node (node (lf 1695879) (lf 11363464596172608782372) (lf 139103053766813) (lf 3440955)) (node (lf 120407060603027) (lf 68723570860061) (lf 7047274597) (lf 3457393)) (node (lf 55528894308389) (lf 6644392003) (lf 909415) (lf 12482723847)) (node (lf 1417261) (lf 5436465229) (lf 3318163) (lf 128654135607336))))) (node (node (node (node (node (lf 286739) (lf 12080283700) (lf 286739) (lf 286739)) (lf 4094042157) (lf 6107603027) (lf 3514795)) (node (lf 1187857) (lf 101716973625493) (lf 6376087631) (lf 3350935)) (node (lf 837756402579759250) (lf 68723839311901) (lf 66527500754985) (lf 3473779)) (node (lf 125905424130211) (lf 1613893) (lf 7449960495) (lf 1106004))) (node (node (node (lf 172037) (lf 138550948364346) (lf 172037) (lf 172037)) (lf 7449485359) (lf 1531270608053633044) (lf 3293455)) (node (lf 12013707411) (lf 1515577) (lf 6913024035) (lf 3195211)) (node (lf 12684861589) (lf 139101174472885) (lf 13355938164705535279146) (lf 3473789)) (node (lf 6912532515) (lf 15503777987) (lf 811059) (lf 1187864))) (node (node (node (lf 1122313) (lf 14630469718) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 12765570287955625001034) (lf 3195173)) (node (lf 99516339626131) (lf 66524816023593) (lf 55531981545509) (lf 3391835)) (node (lf 12819095703) (lf 4228341791) (lf 59930565189709) (lf 12885426181)) (node (lf 26940786647049) (lf 981897982156300482) (lf 2072701) (lf 15436226662))) (node (node (node (lf 253969) (lf 15436021862) (lf 253969) (lf 253969)) (lf 12550840499) (lf 68725718605901) (lf 3375413)) (node (lf 10330428896601853558792) (lf 846779546229620890) (lf 13208364209916567371846) (lf 3359079)) (node (lf 3422871587) (lf 9445602264933595545776) (lf 139104127590605) (lf 16912449541)) (node (lf 58827831894059) (lf 8707854109071898132676) (lf 901182) (lf 15704342552)))) (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 5839151171) (lf 3211529)) (node (lf 663569) (lf 846776247694688404) (lf 12913148743045081579550) (lf 3522881)) (node (lf 4093878299) (lf 95509714830349899919622172) (lf 8121032745) (lf 3408249)) (node (lf 125905692598437) (lf 11953868503918561476612) (lf 131407411994799) (lf 14630838362))) (node (node (node (lf 1220741) (lf 125357211287616) (lf 1220741) (lf 1220741)) (lf 7449468967) (lf 52232641470487) (lf 3227925)) (node (lf 7748434236364146507923) (lf 4362543145) (lf 15504023779) (lf 3211601)) (node (lf 2214846491) (lf 139100905971869) (lf 131407546245291) (lf 1089543)) (node (lf 127004935774371) (lf 1663051) (lf 2023635) (lf 12483436602))) (node (node (node (lf 368657) (lf 983126) (lf 368657) (lf 368657)) (lf 106114751783081) (lf 121510733373595) (lf 3227943)) (node (lf 1237015) (lf 12886417576) (lf 13134568226422340206660) (lf 3277149)) (node (lf 1318945) (lf 106115691405471) (lf 8389501029) (lf 704517)) (node (lf 89464347826477860678565896) (lf 6241755211) (lf 208915598639164) (lf 1187960))) (node (node (node (lf 647215) (lf 16912449656) (lf 647215) (lf 647215)) (lf 12550824083) (lf 12839352759550854397980) (lf 3359031)) (node (lf 50031738707987) (lf 35738222026797) (lf 9076870068535266394310) (lf 3391851)) (node (lf 8338730055520019054755) (lf 1597507) (lf 1067481769849749676) (lf 1187975)) (node (lf 10994736881380184383522) (lf 7449747535) (lf 17249050817) (lf 102265856147496)))) (node (node (node (node (lf 1335431) (lf 105565599039546) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 14698569923) (lf 3244301)) (node (lf 1712273) (lf 4228276263) (lf 1153043565163184288) (lf 3260741)) (node (lf 6241394717) (lf 139101174472891) (lf 15638241449) (lf 3506553)) (node (lf 8412490009117514285188) (lf 125907840311491) (lf 7449976881) (lf 15436144742))) (node (node (node (lf 73735) (lf 138551351017536) (lf 73735) (lf 73735)) (lf 12819226795) (lf 1540278906820018198) (lf 3162395)) (node (lf 46731190509587) (lf 8120639529) (lf 15772475619) (lf 3424597)) (node (lf 2080595991) (lf 4362592315) (lf 1062978719843958954) (lf 196613)) (node (lf 1035920284480454790) (lf 12175328513094859710530) (lf 1728691) (lf 1187924))) (node (node (node (lf 1417361) (lf 128657491050586) (lf 1417361) (lf 1417361)) (lf 3959857203) (lf 999920078253867162) (lf 3195179)) (node (lf 47830836387863) (lf 34638576115739) (lf 130307497681093) (lf 3318163)) (node (lf 10625612834976808796176) (lf 1581121) (lf 8389500973) (lf 15301640197)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 139104127525053) (lf 12080021528))) (node (node (lf 1695889) (lf 33538661834789) (lf 16980353243) (lf 3522871)) (node (lf 102815008792731) (lf 33539064504349) (lf 9076870068535266164902) (lf 3375473)) (node (lf 55528894275619) (lf 6644342851) (lf 7449960551) (lf 11275395112)) (node (lf 129205167022243) (lf 7449862223) (lf 3195139) (lf 119858042454056)))) (node (node (node (node (lf 1597603) (lf 125356808634426) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 46734814781461) (lf 3162383)) (node (lf 1812127763) (lf 1396149973103820822) (lf 6778806339) (lf 3211591)) (node (lf 10537361557) (lf 139100906021037) (lf 59930565173291) (lf 3375485)) (node (lf 56627600613411) (lf 56630687883331) (lf 1657385143260282928) (lf 1106040))) (node (node (node (lf 1122439) (lf 15435874388) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 52233044189211) (lf 3178785)) (node (lf 46732801155093) (lf 66524816023605) (lf 15772442787) (lf 3408215)) (node (lf 6375596055) (lf 4362592303) (lf 8389501035) (lf 12080021509)) (node (lf 31338833174565) (lf 129207314784459) (lf 206716307046456) (lf 14630920282))) (node (node (node (lf 1417373) (lf 128658162139236) (lf 1417373) (lf 1417373)) (lf 417827) (lf 1810525) (lf 3522863)) (node (lf 10134634630) (lf 11584834533905444192282) (lf 1062975421309026468) (lf 3375461)) (node (lf 2885984291) (lf 11806208974138999439392) (lf 130307900350669) (lf 15704342533)) (node (lf 8560118009301034123400) (lf 13758980293) (lf 1153060608667254972) (lf 704536))) (node (node (lf 1433759) (lf 11363464596172608782356) (lf 16980353229) (lf 3522875)) (node (lf 120409073885339) (lf 35738221977645) (lf 66527500755045) (lf 3482023)) (node (lf 55528894341157) (lf 13624713411) (lf 909391) (lf 12483354682)) (node (lf 3020251173) (lf 1513254010252525584) (lf 3350935) (lf 11275272232))))) (node (node (node (node (node (lf 548883) (lf 12080300084) (lf 548883) (lf 548883)) (lf 7315267629) (lf 5704933443) (lf 3547567)) (node (lf 139273) (lf 846777897163571364) (lf 6376087583) (lf 3375425)) (node (lf 981871590655615122) (lf 68723570810925) (lf 8121032805) (lf 3539315)) (node (lf 99517413499043) (lf 55530505150531) (lf 7449927759) (lf 704519))) (node (node (node (lf 303109) (lf 12885590080) (lf 303109) (lf 303109)) (lf 4228243499) (lf 12544200348022960848916) (lf 3326223)) (node (lf 14161191059) (lf 4362543157) (lf 7181459523) (lf 3293515)) (node (lf 14832345237) (lf 139101174472877) (lf 13355929156955920744490) (lf 3539325)) (node (lf 6912598055) (lf 15503843527) (lf 679987) (lf 11274616849))) (node (node (node (lf 9739988966106397196292) (lf 15301640278) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4362477613) (lf 12765570287955625000986) (lf 3227941)) (node (lf 85771907383428) (lf 66524816023577) (lf 59930430971973) (lf 3440987)) (node (lf 14966579351) (lf 516143) (lf 59930565189677) (lf 12885991488)) (node (lf 89464347826477860678582308) (lf 1053955576194228418) (lf 68726792364093) (lf 15704342545))) (node (node (node (lf 385041) (lf 138553901154406) (lf 385041) (lf 385041)) (lf 12148170915) (lf 68725718605853) (lf 3391797)) (node (lf 10330428900450345598984) (lf 855786745484361882) (lf 13208364209916567371814) (lf 3408231)) (node (lf 6644097059) (lf 9445602264933595545760) (lf 139104127590573) (lf 16912523388)) (node (lf 58827831861283) (lf 1695823) (lf 770110) (lf 983064)))) (node (node (node (node (lf 1335429) (lf 128654940913716) (lf 1335429) (lf 1335429)) (lf 11611234469) (lf 5839151123) (lf 3227913)) (node (lf 1187977) (lf 846777897163456660) (lf 14967070927) (lf 3547567)) (node (lf 6241361947) (lf 106115557187765) (lf 15638257893) (lf 3424633)) (node (lf 125906229469349) (lf 11953940561512599404548) (lf 131407344681134) (lf 15301640199))) (node (node (node (lf 1351813) (lf 126456722931776) (lf 1351813) (lf 1351813)) (lf 7449600047) (lf 52232641372183) (lf 3277077)) (node (lf 1220629) (lf 4362543129) (lf 15772459235) (lf 3342673)) (node (lf 2214846487) (lf 9298023808194401632412) (lf 130307900137643) (lf 1187845)) (node (lf 127005338443943) (lf 58829979623499) (lf 2023603) (lf 12885426193))) (node (node (node (lf 630829) (lf 16912449622) (lf 630829) (lf 630829)) (lf 106114751766697) (lf 122610245001371) (lf 3309863)) (node (lf 1677910035) (lf 1531963) (lf 13134568226422340206628) (lf 3342685)) (node (lf 35736342749209) (lf 105565935583406) (lf 7315693645) (lf 1089622)) (node (lf 97318121824393) (lf 7315497035) (lf 1711436585126035516) (lf 16912449553))) (node (node (lf 9961593105864873607174) (lf 837768498751226002) (lf 12839492372788973043740) (lf 3408183)) (node (lf 10404224882845128286226) (lf 35738222026781) (lf 9076870068535266394278) (lf 3441003)) (node (lf 1351717) (lf 4765294659) (lf 1135037413930401964) (lf 196615)) (node (lf 129205167038635) (lf 6375989323) (lf 17249042624) (lf 105564391079976)))) (node (node (node (node (lf 1597575) (lf 12482936890) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 14698569875) (lf 3260685)) (node (lf 1204243) (lf 4228276247) (lf 1859683) (lf 3293509)) (node (lf 4093878293) (lf 103916399665325) (lf 128108541542568) (lf 3539321)) (node (lf 8412526040113556504708) (lf 15369609413) (lf 7449944113) (lf 15704342535))) (node (node (node (lf 188423) (lf 704596) (lf 188423) (lf 188423)) (lf 16040452267) (lf 1540282755446259734) (lf 3195163)) (node (lf 46732801122323) (lf 8120639513) (lf 15504007363) (lf 3490133)) (node (lf 4228112411) (lf 4362592303) (lf 1071985919098699946) (lf 1089560)) (node (lf 1035923583082487942) (lf 129206509478091) (lf 135255098540210) (lf 704529))) (node (node (node (lf 1679505) (lf 14630715482) (lf 1679505) (lf 1679505)) (lf 3557187619) (lf 999920078253801626) (lf 3244331)) (node (lf 5838675991) (lf 11584834534455804051498) (lf 1062977070778040516) (lf 3342687)) (node (lf 12953329823) (lf 11806208975238779568176) (lf 68726792429645) (lf 15301910628)) (node (lf 8560118009301034123428) (lf 6241755205) (lf 140754468831452) (lf 12482723864))) (node (node (lf 1302663) (lf 29140480991253) (lf 14832853149) (lf 3359035)) (node (lf 120407194837147) (lf 68723570860085) (lf 9076870067985174806694) (lf 3408241)) (node (lf 29140078370853) (lf 5033746499) (lf 909419) (lf 12080021511)) (node (lf 837765199746654370) (lf 16040714443) (lf 3219847) (lf 125355600674856)))) (node (node (node (node (lf 873787397950718084) (lf 126456320278586) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719403) (lf 51132995510293) (lf 3211535)) (node (lf 5570256915) (lf 1396146674166186006) (lf 6778806307) (lf 3227975)) (node (lf 12684861595) (lf 139100906021021) (lf 61030076801099) (lf 3391869)) (node (lf 3154452519) (lf 56630687948871) (lf 1657385142991847472) (lf 16912449543))) (node (node (node (lf 1237127) (lf 15704342612) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 51133398278219) (lf 3211553)) (node (lf 46732801187861) (lf 31339638497305) (lf 1876069) (lf 3424599)) (node (lf 6375858207) (lf 4362592287) (lf 7315742797) (lf 12080685108)) (node (lf 22542605918217) (lf 129206509461699) (lf 25233924152) (lf 15301640209))) (node (node (node (lf 1679517) (lf 15301804132) (lf 1679517) (lf 1679517)) (lf 417811) (lf 51133398294605) (lf 3211569)) (node (lf 10604437638) (lf 855787295844221098) (lf 1062977070777794724) (lf 3391845)) (node (lf 3422855203) (lf 141300197728433) (lf 130307900350637) (lf 15704563818)) (node (lf 8560118009301034107016) (lf 15906480331) (lf 139104060407996) (lf 14630469656))) (node (node (lf 1695903) (lf 11363446580124630417428) (lf 16980353181) (lf 3178813)) (node (lf 102815008776339) (lf 35738221977629) (lf 57731273498665) (lf 3359091)) (node (lf 88253503491431971867082756) (lf 15235326147) (lf 909359) (lf 12885426183)) (node (lf 4094009387) (lf 1712333) (lf 3416479) (lf 138549740404776))))) (node (node (node (node (node (lf 548899) (lf 119858847760436) (lf 548899) (lf 548899)) (lf 4094009381) (lf 5704933395) (lf 3383707)) (node (lf 270353) (lf 846777897163571348) (lf 6376054863) (lf 3408193)) (node (lf 1286173) (lf 68723570810909) (lf 7047258153) (lf 3252619)) (node (lf 125906229436579) (lf 55531042021443) (lf 7449927727) (lf 1106006))) (node (node (node (lf 565253) (lf 12885606464) (lf 565253) (lf 565253)) (lf 7449468971) (lf 1531274456545656852) (lf 3490067)) (node (lf 12013723795) (lf 3825639449) (lf 7181459491) (lf 3342667)) (node (lf 14832607389) (lf 139101174472861) (lf 13355938164155175485482) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 1035941177349128326) (lf 203416228479026) (lf 11275477032))) (node (node (node (lf 9740061023700435124228) (lf 15435874390) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4362477609) (lf 12765561280206010400794) (lf 3309861)) (node (lf 98966046916740) (lf 66524279021593) (lf 57731139018789) (lf 3195229)) (node (lf 14966841503) (lf 516127) (lf 68726792478797) (lf 688133)) (node (lf 89464347826474012186542088) (lf 1679437) (lf 208915598770268) (lf 15704662122))) (node (node (node (lf 385055) (lf 15704457322) (lf 385055) (lf 385055)) (lf 12148170899) (lf 68725718556749) (lf 3424565)) (node (lf 10330428900450345582600) (lf 1548349) (lf 13208337187768711561254) (lf 3424615)) (node (lf 6644129827) (lf 9445602264933595480224) (lf 1135037413930598604) (lf 1187847)) (node (lf 10994520702001000833058) (lf 5436465223) (lf 7382745150) (lf 16912449560)))) (node (node (node (node (lf 1597573) (lf 12080578612) (lf 1597573) (lf 1597573)) (lf 12684992683) (lf 6107586627) (lf 3178765)) (node (lf 1319057) (lf 4228325427) (lf 14967070879) (lf 3195205)) (node (lf 2214830101) (lf 106115557187757) (lf 128108608659625) (lf 3449251)) (node (lf 125906229502117) (lf 13758931139) (lf 131407076245678) (lf 15301927012))) (node (node (node (lf 1613957) (lf 128655746220096) (lf 1613957) (lf 1613957)) (lf 91277957943850287122169894) (lf 1540282755446358086) (lf 3490073)) (node (lf 29138736029715) (lf 8120705081) (lf 15369789635) (lf 3375445)) (node (lf 4228128799) (lf 1564735) (lf 1071986469458690250) (lf 1089553)) (node (lf 127005338427555) (lf 58829979639883) (lf 1859795) (lf 12886089792))) (node (node (node (lf 9887797121271134814212) (lf 125358956118106) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1466419) (lf 120410684874907) (lf 3457321)) (node (lf 47830433718291) (lf 34638710399019) (lf 13134550210374361710628) (lf 3162463)) (node (lf 35736342732825) (lf 105565935583390) (lf 7315693613) (lf 14630469637)) (node (lf 128104984289445) (lf 5436448837) (lf 141304224653533) (lf 16912621692))) (node (node (lf 1302673) (lf 1482805) (lf 12839492372788972978204) (lf 3424567)) (node (lf 10404368998033204142098) (lf 68723839311931) (lf 8781695141208057757862) (lf 3457387)) (node (lf 29139809902627) (lf 5033730115) (lf 1135037413527748780) (lf 1105944)) (node (lf 129204361715875) (lf 6375989319) (lf 3162371) (lf 11274977320)))) (node (node (node (node (lf 1335443) (lf 12482953274) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 51132995625029) (lf 3293453)) (node (lf 1543675923) (lf 3422871575) (lf 6913040483) (lf 3342661)) (node (lf 6241361941) (lf 103916399665309) (lf 1925227) (lf 3187075)) (node (lf 1368103) (lf 1026932878448541828) (lf 1657385143260479568) (lf 15704580202))) (node (node (node (lf 319495) (lf 14630469716) (lf 319495) (lf 319495)) (lf 12819226791) (lf 1794139) (lf 3244315)) (node (lf 29139004497941) (lf 35737953542185) (lf 15504007331) (lf 3539285)) (node (lf 6375596059) (lf 4362592287) (lf 1941613) (lf 11274616837)) (node (lf 1384489) (lf 120410282221763) (lf 2023654) (lf 1187926))) (node (node (node (lf 1417349) (lf 138553095848026) (lf 1417349) (lf 1417349)) (lf 3557187603) (lf 990912328639266970) (lf 3260715)) (node (lf 5838659603) (lf 11584834534455804051482) (lf 1062977070778040484) (lf 3514795)) (node (lf 12953329821) (lf 11806208975238779568160) (lf 68726792429613) (lf 15435874309)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 140754468831420) (lf 12885426200))) (node (node (lf 1433735) (lf 33538661720085) (lf 139103053766861) (lf 3391803)) (node (lf 102814874558611) (lf 68723570860077) (lf 1908841) (lf 3441009)) (node (lf 55528357437477) (lf 6644359235) (lf 7449960527) (lf 12080701492)) (node (lf 1053937981860438178) (lf 1712209) (lf 3227907) (lf 126455112319016)))) (node (node (node (node (lf 1089541) (lf 128655343566906) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 1531274456545771588) (lf 3244303)) (node (lf 82814444134824463330082835) (lf 1396149973103722518) (lf 7181492323) (lf 3342663)) (node (lf 14832345243) (lf 106115557138605) (lf 13355938164705535475786) (lf 3416479)) (node (lf 56628003282983) (lf 12027664488512300269574) (lf 1657384043480219696) (lf 16912539772))) (node (node (node (lf 1368199) (lf 983124) (lf 1368199) (lf 1368199)) (lf 3288719401) (lf 51133398278171) (lf 3277089)) (node (lf 83417800140907063963435012) (lf 66524279119913) (lf 57731139264549) (lf 3490135)) (node (lf 12819095707) (lf 516155) (lf 7315742765) (lf 12482723845)) (node (lf 31339370061863) (lf 129207314800843) (lf 206716307046456) (lf 15302008932))) (node (node (node (lf 1679533) (lf 138553766936676) (lf 1679533) (lf 1679533)) (lf 3959840803) (lf 68725718605909) (lf 3244337)) (node (lf 18143619751945) (lf 855787295844221082) (lf 1892455) (lf 3424613)) (node (lf 6644080675) (lf 141300197728417) (lf 139104127639757) (lf 983045)) (node (lf 1400875) (lf 15906480325) (lf 7449862207) (lf 15301640216))) (node (node (lf 1695919) (lf 11363464594523139899412) (lf 1826911) (lf 3195197)) (node (lf 120409073901723) (lf 68723839311925) (lf 8121032807) (lf 3391859)) (node (lf 88255274378863047984037892) (lf 15235342531) (lf 7449960551) (lf 12886007872)) (node (lf 7315234859) (lf 1728595) (lf 3449251) (lf 102266661453876))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x131c3d3850902f21ea40b881770e3a1bfc36e86b102da1f1c24c80510e621ecc2008543132a109c4cf8289050a02b417384210f46031416380950b7e269438687130f9e17fc30183230d1218bc0e187ae884f1f1c35886ff098e1e9c0bb817102f21ea43db86dd0f9614243d98543093210044ca816d0ece1cb4041807300aa014439887a3084e116c4d3828b117e03141c38019012a02940508009078a17bc2f8860f009e118422b87ba884f150c2138421070e265a4d3c7c702da1ac436e871d098e1e9c0bb817102f21ea43e585090f6e126437f87b3080226542a182a3134a1f3c18c87ab0b4e098419187af05ce1e8c2df87130c0618bc38685ff0d1217d40e1c17102ee1d9c3968083070e107400485ef0be2183c027814f038526963d98543080212643b3872d01060144398854109960e1c3d18997084211a4027860f0be217bc0048095018a0a2c173899c9347101420388a093430994133801c8a8712642a183890995070e1ad81c301cd109e24c84cb084e107c2a18405132d267e24c8401132a108c0568288933b15042e449978ece1cb404180b1017222824cac24f0b4d131e3e584c70f8e1b742fa498985460a7c14e833904a2265a2fac4990a72141426544c78bea131a456c14f016e03822f9c7190be5181e456806c898f131c2dc87090c0e1ae43e185110706024c04687b307521e8c3db839908021a5606a84328bf3262429245f58f8e126429c857309f206dc36e816d0ece1cb4048808d0106132c3e585b90e121c3438986070bfe180c37186f70c5e139427185970b32065c0ac836d079e0f9c10081d3133a0a8c0be86410c86191c3d185f10bea17e44ca85ef0c161a540048047071602c4071499d836e1ac433287670e5a024404680830b721c2438686070bfe19ac37186f709ca138c2cb8599032e0db41e783e703a60a8c4ce85f50be618443478009009e0e2c12b80b3080e09ec08c8420933b087c3b380830c3a197434d806d04920e7c19b80d91337094414d45278a4e14841e683b0933302dc13d490b8176242a4cbc7a905921eba4cac7670e5a020c06680d10349264e15d825305d209e24c1c3991306132a4c8c60f009d263e19785e2910b2214386498d880202ec210498b858216f24c4c22703cd261e2f18985865e0b724c1c3830751228e2f888a28d6b1c4c35a8420930317fc38685bc92ff0bfc2e5497d817609ea4bdc4cb110a1b7a350c7170d4123d619388f492ef25dc4bcc47b0ac617524bbc9090baa175c23e88f488ef25bc2b1856508ed25d63ac875512e712ac26c447788ee01844b8c3270bb125be2ea85d7064a11de23c847692db0c8c143496b874a13aa4a3c47f128d25a638885ba928f15c42f046698cd2251c2dd4967872213624b2c8bd0b71258e2e0896191e21c2a4afc3390bc5257625984ea92b723c421349598c0e1ae4217495786720d524aac47f12a11af638786bc92a71c9c35c4951867217924a7c8c90db5252e4a58756929b03543a5494b91c61d4a33fc7190cfd23ee012802304a223ea498c3e91261252619c88ec928f181438a46cf8e2e1b3a4a2c263061a0a12312c6d50bf701b42fd862492870bd416b49418b4a108a49fc3230bb1238e013802511c5220e4418666927b220c359493b8af224e624b84e2926f125c2bc84f909c924d62c385e2926715e42f0493187d61782497c5850bc124b638f866492571c7c36e49298e26249e36b862e924b17fc38646338e2e18ca491c70d0e1e1a22490c14706a1247e2f283f30bc5247603680ef0c3a246e38c86349233120419785e4922f15ec2f0491586320b7a489c4810bc924462be85e2921f009c011890a921b1c4445c84e492171004211464f85de172a300c6010c9d24262b28060920f172c482c70b12071c7c38e48d1804e008c46849018bfa1b9247fc5710bc523f6302866891f323e435848fb84fa199447cc5fd11ef1c2c2de48f5864a0182479c70b0e3e199413e46b58c061ad2478c71f0d6123be24f857f09c523b62bc85e291d7152c3a948e989c6239e464870891cb1c3438786f691c7125c26748e18e1216f246fc7070c95237611585e291b70b5433ac6070ce90f9603683e50101236621783f10bc1235e012802304f923562ac85d691a70e7421783f309c51a76383869c91a3100c21148cf8a1a13c245dc8bb0cc9233631c86578de2195a465c25305ea09e2464c7270dc5231e24b84cc918b15442a9804e918707cc29a48c1893214e429048bf8d621b7421184cf015a05b414548bd8dba22ee38f870a91731bec37441a583460694444c889001122de08084528dc3180437048b581aa0a6a44fc00902f6227a23bc47700c122ce134826b003922c6298853504320f7403048af846e05aa456c61d1157013c454c5f50c21229e2b984e4914b17c405a88a38bde0022450c009113f013c2f787170c1d227614c889b8e122266393866a912f141426648958c361c5c35448938ac2157c030489184c60c3416f488f867e178a446c54b11170bfc2e4488980da17cc38c861c910f187403648858b8e220e2ff872091030df41bd852e90ff13fc2dd487d8a0a16ea43dc2af0b7921e627f85b890ef063426c487589fe202a439c4ff107521c615482af100121be437885d09f2218a437c50509fe2162436c02b0142046c081806f00c1) (ReplayFast.packedGroup 6 0x16844c146118a2216da2edc5370a96210418985d6871f20e402188350f661d243ec80d506be08f4126883f056a16fc38587110e121c7c37d87270e3a1be433586b9071e20ec2888569144616644208537062628042ed45698ae215d441e84b309da13ac0cb8399053a1694219438f936e20fa1afc8350fb20354021836306d20b9c186814b10060944153883f0b7e1c2c38487130e3e1c9c36b86650cd618bc13c829d145e0d760b68a1e83ab14e441e4043906a15a42d4883f0b721c4438486fb0e4e1be433586b903aa08f40218513144a200c12882a90fb2035414d829d032e16dc2f58841116603262b885df071d010e2b485ad03aa0d7416e824d047a20d441f85b90e261b5c31787090e4e19ac38886fb0df20d4c3d887810e9220e406482871006094415487d901aa0a6c14e8229032e16dc1a3851106be07640218a2f01c602dc2f58153108218ec2a587170b32186c2bd806c871f10d41cc84ee86bf05a40ca40c98ad216b40ea835d05ba0b7c126824b0b5616a43c187b30e92028408d80c900c225140c081f706be0e3c1dc8381074616da2b4c835036e1ec43a3878103aa08f4125824d06ba15a441c8513144a200c1288699107e0aa42dc87110e121bec39386f90cd61f6406a829d0bd6065c4208611107613b42b888b38b3216742a88a288d3316c425684b10c3b07dc16e456983aa08f441a87b10f0220fc2dc87110df61be43ec82b50bd621042a589bf0b3e166450383d112620fec2be889486bf22cc30e801c83ab20d42b48513144a200c128869906be075234cc569144a200c1288513106a0d840a5883f055216e438487130e4e1b5c335862f145e28840ed4569906a20e450c8699061a0d7c401825103ab20fc2b485b90e161c2438f87270cca19ac0ea8a21832e282e14e86e981aa1f6234cc839143220d41b0814b107e16e438986d70c5e28bc0ee81db02da065c2dc87130dae18bc38487270d7219ac38886fb0dd21c2c38f86dd029606dc3d887470f02282c3ec80d5056a039414e80470b46169430484cf086210cc38b848706da1a641d04a19907e16e4385871f0e3a286441a883f0b721c4c36b862f0a2220ec1b0814b144228be02187d901aa0ad40724a2d8e3e1c742e44a21907e15e42dc85eb1442152c420495d8ae215d44ae883c8c230aa42dd87110df61ba42bc81a30df21c2c38f866504a2178c1a383450c21068e0d184a309c928ae3d9874905ce0c4c188830f04f22104030816d072a172429b84dc94531ec43c085e10bc624c41fd813d068a22524dbc7d9056a15e42dd870b0e221c7c37d871d0df2288c420831306c608f44db8598944f15fc2f04895912a01b2462c1f305b9187605082de8c2315e42cc859d0aa624c4036861d0e32184432188c502fe02dc13e41d585ce0d740ea4a25831a2512511c54b0b32172411e82e706c5075613c816d03a9288624b870b0e221c7c37d86dd0df21ba4266859909ca05b411e8a1f832e074a50ec1df1181286e22d89c69427284c2714a1985ce0c4c4208a178a9617224dec54b14211b8e4de86e2942b102441b4a138b4210ca508c5990b92240c37a4a0f872a1352458c2e505ba0474458456985460aa4401830d06c1159e2b3805f0ad1283626684d109360e2a505c4970af21392504c50713550d3e12c833f05ad0d3602e805b0ad501ee1a7807b0699281e1a38a0589121792501c8bb04f1280623d847d00c10f9e1f3842e93ff0a241428123018927f640f82ef105d27ee01784d893f3096419882988dff1bfc2d349f78306135a4fac497093221824f9c7170c3527c61bd83c4929f138c4a784ca93df04243e787cb0f7e116c442c505110a16e24f6c54b0b8d27ae129827893d315042e349e7848e167a4d0c7310ed62682359c70f0d6524ee2ba895e8dbf1c3c36f48c98a9624ec46485c693cb127c2bf85fe8ce71a3433949e3867e0a6a084c473021127863e189df8af2138a4eec45b137d276e13189d9895a16d24ebc6fb0df12756240868a93a716e44e8c961083d273e28684d4821304243db48e98956063428784d8821304243e546b18a7218d2338c671053504263dd84810211070e3e38539038618d624c84cc8a3b187c03642d391d216e2084c7bb08121d9c041845b139a16f438587090e3e1c9c35886c30dfe1ae422184450bc217942178431045a0fc409c8375013601b430e87190c6a1a8c3d989a7083e04241e480ed07660b4c28e85a6939b0ad43d149cb8a261e9a4e4c33f0bc9271e29d85c6938b152c26549c3881226b24e0c2f50b9526fe43e88858a962212464c8c90e3526f639386f29377098c16f49b9910a16ea4dbc5370bad26d60bc88c6936702ec13e49018342169c27289010dfd19be387866e8dcf1c3c37348f991f2108235ac0bb0d6a16fa4d8c3330bc91afe16285bc8ce31afc36b8670935f254c38449ad81aa10c24d5c2470b3126a6200841e934f1004210496592ca13324d2c8bd0999267e23985d8932f13dc1d449958aea22fe19985e28d1715d42f0460f92a21eba302c2b50b79180e302868a8bff068427245cd927a17322fec1c30f9517c619c82988bdf15d44c744c784b20a6a0e1c1c30bfa1c2c263454389f616e2263c16d0a86131c3d34543812202342dc84f703ba0a8c2de44c78a1216e2213c0d506620a6a0e1c7cb0f6e)) (q (ReplayFast.packedGroup 6 0x1eee3dd80150022004c36148a7914e03b2494c5d50bb20c9c44949158712107a453c91b110d1e7e3cf82c305761fa23cfc7ed057e2002393c2e90e4d1e6e12c82988f2f07cc458443581aa10d23c9c2b505661f420d7c1af09e905160a2803c8f1f127c453478793921e1a3c5c5730a3d1e1e4a888128f071bfc36b877f8932132a3bdc02d13f51dde25a84ea8ee7141c285885c8edf0aac15687d08ed714ec2a5885a8ed303543ee4765805a00ac1464751808200fc27a471782d21c5a398c50b0b751ca61448287042a064a393c253056e05e413c471f86620aac1aa47198a5e084429a4717841a06421b4c25106d11c3e2f58976838714140e1401d8e9a0072383c7490e2d1c163a2870e8e071d9438347018ec21c1237fc75d0e051bf639e87008de31cd437f46d98eb21bf236bc7550de11b4e39c86d88d8f1d0436b46c38ea21b4a341c7310d8d00ee39786c2805300a401d40318e5600c2040c01f0d0501160428044808f0214023404580660112023c033008d005600a80808027004c04040118022020200ec78700391c5e3c1801c8e1f1dfc00e47078f3e0072382c79b00391c0e3cb801c8e031ddc00e46ff8ede007237ec79300391bc63c7801c8db31dcc00e46d78ef60072369c78b00391b1e3b5801c8d871da400e407780ee007203ac07500390106020801c807f00fc00e403b80760072018c03100391a0e394801c80f301e400e404f8d06013a036c6d300d91a9636986a48c2b1bc430a45f78de217da349c6f10d25002638380088c8b1c1c322462b8e0e18aa306c7070c191b0638c86c68d471c6435146538e32194a321c7190c85194638b86508c931c5c32446278e1e189a346c71f0dfd19ee38f86c28cef1c7c33b46238e4e188a32dc7270d8108be346822e813f1a3404f46318d1a19ea314c68d0c61186636b86188b4f1c142d346278e02169a311c6fd0b4d188638185a689531b64254422f8cb608ba04fc629013d1866313809e80db188c03646158c4201b2027c619009d184e309804e8bef185402740098bee0022461c4bb1185232627c88c8915b125c4a741a5806e069235ac2c10d6919ae256866a85730ae445648fb84c6245227ec4fd136922ce15488fa82a7021c0a94151810e0542060c02301810926044824882fb00940be417f804a05fa0d3c037034d0e7e01c839e874300e41d0438d804e0e321c5c02707150fee04583fa808b008402240478042011a05fc023017d0e9e1648a2481bb01041d340c78056031a062c02b018900f601e80dc81b700f406d41b5807e06d20d8c03f036106ce01f81b2872f00bc1cb4195805a06520c9c02d0325064601681908ddf0f6c4f843698b46096c0be84cc80871bbc02187b3065e1d241b48841062617642eb8a010ac21c3641e83a58aea178a1b4c83f074a16ac2d480430f061ecc1a4834b01020cbc1b446ef907e0e942d585a900861e0c3d983490696020419785eb10820da641a892910720da42de870d0e1e22cc2f285e30a6e14ec24085710dde20f2494c5050a9616e449288b38e42171c2f285e308b611fc2408575106e20f41df84508df70c4c4cf46ef906e0efc29743a580861bbc3c187b306920d2c040832f074a14444ae85e28ddf20ec0218579131d18be15388b4871f1bec377435f8a0a20e2021c83f0086141441c862f107e010c282883906d20d7c164838e8c5f20fc1b4835f144a0e3e40187d9107e0d4c0db87b10e8e1e0441a80d50b7a1c4c2f086d7091218bc1c788a9868a178a439c8350e3b12042f046f990e620fa1b4c2a305520da2333c70f0ccd1bae2e489810e411b7638f86ea8d73156c1ca84dc8cd7156c29783db09a915a6516870a86bf010c27b8579107620d441f856905460b243ec880313160354128835e8ad3010c2bc883b107e141441c84f7106a289440187d904a20aa44c580d506bf1c24393866b0d7215a414e835f05351a660a082de8d23102441a468f9126175a332c1ed05b9192e08b85ca8c3f27cc036461b842207da30bc3070b951846116822b053102de05b830704f517ce08b827a8bb7013c369861687cb14ec2e44369944a200a021c043107e1f64164880304a206dc1a982a3106a03542df87090e4e1ae4335829b053a065c3c087470f621c4c36b862f068a0d1c1c783690bc10e3e243806d0c42186c37887170c7e182402380e301ca02dc0a943698af215d441d883d0a2212cc06443658be600221afc1970b5216dc28880c886bb15e441d424b8492013c454865c839b1c1c348414b83e20b72021c1cd144a200c3ec82a704a2144c0218835107e16fc385871f0e3a1994125835d029628ac1b2424b836e1ec43c087470fb220d40e68043107e289440182a70b7e1c4c36b862f01aa0944385871f0cca144c38487270cd60a740cb81d902da09e417383650296039402386090e2e186c14d822906be092c3c187b3068e05541f2435d8b7e24a451741cd86d2010c41c838f106a1f6406a883f056a16fc385871f0cca1c24393866b0e261b5c317835d0bb608f435c87110df61be436e85a9036e1ec43c085990b3e15c41fb83eb0b6e26dc2be8611086a1a641cc81cd09dd184624485df00da0a7c14d861f04b61c1c32581a686d318441c743638e321a3a1aec36306d20b9c186814b100628bc128827906ba0a7234cc431086a) (q (ReplayFast.packedGroup 6 0x15c42bc857b105e20b454e882b0cd20bcc4a787cd104903ae2f68253139203ac435884b0f961d84240885514ae20fc0bc84010fca0af405d827d0cc6188c24c847910cd03ae15f87310e1623c4496846d057e1cc4385892d144a094c46b87110c0224ac2858277106a28fc075884502f21f3452f827d115602ec20d860b0d1a011424d849d038e00dc178432792521a3c1928a0081d70afc398870b125a20d451f8a2504a6235c38889d70a161a4c201868d090619ec3a687b50f0a1edc19388490aea27cc2f180eb150e253c1d684468d271d343db8477108509de15f82530e621c2c49688d70e12254c38886011256142c240890b08021a3413b81790f9a126c24e8a5f05e200e401a843284ef0afc398870b04a61004346892d147e12044788693136e09dc52e878884ef0cfc1d28276936f296c3dc42778902121c24482bf0e621c2c496825311ae1c2438886010cee23c4285833f0bc615f413b46cb8c120112349c40101762634211837307aa0e3423786930d95242e15f890b106e20e42398a530cd1242e3d9874908ee20da452c25305e629ea178c25305e228fc13e88a513211f361c4854d14650c9e46a83270e1d1e7629c84ca8d9b117420f45ed93921b342f6833f056e089c393c8fd125a1c54343879c856f0afc15b8830844f0cfc11385e30ae215d42bc87270e2a180c4cc8826844f0cfc11385e28f3b1cc44f842278902121c2448227067e15c42ba85790afa1e74393c7311062219c4318727153a21723cec25311ae1c2c38887090e2a23c433b86010c0627c428589990f5a1df441282778a3a298413b422784a60af419f879d0f9a16ec3cc87c9106227c417486890d0e199c33b82f113d60b5c11382d48f9b0af4129870b0e2a24ac496860311ae247c2f185710aea15e42be87cd090a120448589990f5a1df4415888715622a7a4ccc2e9136d242e4248a9d108d1f3615e82530f9a242c4be80bb05d209f40bc882a9217209439388388f9b094c3e68473121625f417382e9152e20ba485c83d153a20ea3e6c853153a21423cec2530a1620c44f882e90d12199c4be883e8d9b17ac4358ab30e1623c4496846d867e247c2f1857d08da1f9a13bc8870ca6246c51282bf04a6100451f891d0c4622ac533825304ee02d40e380ef02ca2a2a236c84d057e26643b187cd0f3a122424085fb110e1b3454f8ab507aa242c2364ab5931a21024f8c83105d227c2559c9b510d52ac60bc854d04fa13340578a68955f0bdc556c5530b912aae10485c8955315242e4419b8946066c2724a9d896615642868a9d0a6128361b188ab02ee2832551c60d0c2529560b68a549533100c20f41c98442072228dca9902a1059e0b3851a951b199c13d4a7d87f6166a465c5db0cb20bd412988ca844f247c2f1816f026e089c4438575151925f615e897c9107220c13d48cb919629f45514aa78486154c2cc4aa58046009413f4a5183be15c42be81e90cb2176c3e28a510f812a8e16c816f03d12a86532868c953f0af44cc82f11155260e1748982953b1c5c26b4a9b8ca207a21d0c867093221721bbc37707412a6630a863e952b19dc3434a9384a62a5248ec25304f60b5c16a80b5026e2472543ca8715260f444554a978ab2177254ac2f30be52a4e2ef8a870b2e2a461ec88aa951f221c546c65303d12a2e0f482da9333094c179899895130bdc2e481ff05a925762be895c950f0d0c1a0888693c709644f1489d8a06068444e85ba950b1ea4008801500261bf2099c70b0cee0b5c21d85e4813704cc04d80ee94fb04d453e48db84a60bd44e085c907b2236c235810d022e0b5c13d86670cf111ae23585f70d952a0e00986d29503004c38048db84a6236a53fc097081a10c228dc51b03d125360118021129a038a53ec25305e209ec2fb80990c7203ba53cc25305ea185430f863914f227042e4846708d2264446dc2f103fe236c3314a7984a61c8438d86670cea29e416b4a7b817a09fa53cc253147e09ec05a80ee94ef101c05a842094eb121c21848d9890e2362217c3f1085d29ce243892e94e307a416c4a6f89322032536c579101529ae2ba880c8197032c2634a69893a126c1b24a67934e0f542114a65880a101c1b2496f895a135a23cc479112625ba531c6230db61332530c60d0089297e0428089039508ae111822b03892976395876708ee1e3252dc72f010611dc3de4a5986e61a3252bc7610f9611dc42e4a558706136a529c2e70bb129462598530949f15e441648cd81de23340f44a4d8d1620ba525c7550ab215d43ae4a498aea216a523c575105d25c624c884888f311e44b84a45880a12943134a43880210c2520c4010c4d28fe12982f3147b02f413d4a3b802a004401f4a39895a157426d4a378ab228d634587c68cd305e4284866913d528ce0bc84d0946315e4432491d844e2472517c50d12e528ae25084a3111127ce242848313e6129c1b28a2b110d28b62ba888e94570d04514c5830bc5289615f82f184a60bc2511c27d0837168420d84ce944315e444749a382de05d44d14a1f880a101c4514a1993e61a34208c411001127ee1a185e48f231f043c8860693e71294207868c93e3260c3fd49b7848e0d52178c2f102ea09e24dac2bf0b7925664ac8708931f0cfc3cd4983848e0adc1aa49778d3e0e824aec23f0b39253e1a183410c0d) (ReplayFast.packedGroup 6 0x46408a89a684db003c006800b068a0ce419f83470e0a1b1c13186fd0e0e1d94538870b125a24ac3848aa50b621cbc395802f005a09b42bd88870c3e1dec3aa8a4b09b51dee53b824f0e5e1cac00f8a9d14d2153c2a686231322299405e817304f909b6552826d0ef62a7e2f585d68ef71d9453887090bc22a7c552826d0e2222e44eb870b12561dec2d8872f0e5600bc01685370b9e165c1f48887153a1d5426c88d514bb29743ae46b588061ad252ec00f001a002c52e4a9f954a09b454f4a5d94ba14343c786d8953b29dc3bd824f0e56007c5348623099a05cc5324765954a003c006800b0e020a8c54e82a90e0a1cf41368764956b09043088598954b002c007800d0e06002c007800d154a1b1c13186fd0e020aa43a48ab514e21c2c48185c70b920c1408c84670e12254c44c824f0de2007455bc72f003e100406a89ad053624244cc8432954b2adc55a82a315721c2c48185c905ce0bd45524ab9801a003c00587010ef616e254fc5eb0bb129de007800d00161c045588ab9153e003c006800b0e021dec2dd824f001e0034005870911320a6c385892d11e21c543a48407067e0d1c36382630dfa02d404f842304fa09ec085820705ce29dc397800f001a007c005845b07aa26442ec86330e06117c0784abb86721d1252ec00f001a002c286851314ba1b623bdc00f001a002c38085b109ee14143bd4a9f849e2a7c3a28a9d06722ae455d829a9573003c006800b15712aee339871514e12a7e007800d001617ac3818ab314e21c2c38487131206254c55a85c708b61d2454f845f0d862aec23f874d01ae290a55dc5b30e92101c127800f001a002c22980e90c322ae606b801c956f29c43858903156a171c3a484670b92046438488990cee093c397872b003e0cfc54489c9056e247c14d88ab0276221a55ac5b114a300bc0168a5094e3003c006800b0e0216c42dd887d14e12ace005800d001e1c04558c2b50e692a963b2873c953f02c439a4a9d801e003400582af0e012a3e1a286110bc52a2e0f88530950f1bc453dc0d50039286650c83b094f3107413e4a7189ee1dee3bd875494cf14240bc89a5934a16ea530c49b093a228a508c5791421297e240895094bb06843694a5b94ee05ec0b980bd14af0e24529c3871141294629b854b09b61d52512c6230e3509b6006800b06460c4c136463582f618d2506c55d0ab601821cec39b073a2222194c329065601824f9c2df041e0b924dbc59711ca16ea471c9bb05c608cc30d48c9831a135a456c2470a16167244fc3fb141a1aaa371c303029e0d6a34dc29b12120cdc30f45198dbe199c26684f98b4609e220dc41b099510a60b9889e873f0c141c5c5570b910d8e24e82550d190bc62a5849709f215e41b184e3115a232437286e7004e0f5449589030dee231c2e482f10b2e0464103851886c715e42f185e109f2125c2a5803907de1b8c37b86f50dbe1b9c48188c70996238c49b85c706da0d8c34d839f085226da1b1c3d502b20d8c1b2838b080e26de1498626933300e44cc46e38af217841f780390bc61b8c09e84f9092e152c17885970c3e1aa44db84cb0dc21c8c2e389f187a20fea4dbc3ef079e0fea4ccc8ab12451b8e2bc84f90a9608a411089370dc616624bec8990c460a6c14c84a1019a03440d24929896a12dc37f492387de242e09e888692130a6c114829c815f02bc12b827a91b714242dd48cb890624ba3e8c4830bc11e9620184448cf303ac0b787a50e6e1dc419f87ef0cf21f443fd467985ea094c38589251206270455785e508ce11a445586788fa3262c3e846798cf20b5c15b891f026e221a45dc0bb1316229645d827a8f5b056c0fd81e88f3f14143fa473982be05fa331c401086226bc2de4519915624c435583fa857b19e428c416f81d627240b78739057a198a39cc16f0902212a331c16f0e721f243cc875f0cc61c6c3cf883e8cc705bc39c87c90f321d7c17a825311b61e7c33187ac8e730bd412987390e42199c41f87ad92fa1f9239cc7c90f321d7c41f8739090e212a3cfc2f504a619d416b82b7123e04dc53c443b8a96165a0b7c2f504a60afc28587310e161c44481892d0cee275c4e085c9155e2a9413c82b7152614dc2a8853b02de10ec16a85e30af2294221dca9304a60bd455285df05e226444658651087629c228cc2d50a32178a15ec2bd0fc91ce64e08aaf08d2119c4a7472788c611944a746c18e36196c22146b18c621c92349c693110d11de28384768c4b1894245469394d2188a334c57f0bc517b623e85d888ef05e4358446d8bc21a2c2bc886081d703ac3fe87a50ee21fec23687ed0f3e0ccc2f282b70bc6247c2b885750af21fe43fb8477153a1fd223bc2e904a621f4385892d0cee264c16a82d702e605ec09b8a8e88db03ac3fe85eb0ff611b423b87f088f31aa41fd44778ee21ce439b87a70f4a1ff41298489090e12043f984770fea1fbc28284010b721c2c478892d0d1a0adc44386c114d202d453b84230712130c452846e88db11b42f587390f4e0c9e494847d064d11b634587f888371b8431042f393ae165a178c08b0112167215bc341122109de2b18908844f29a434640eb81d60adc113883315660ccc4918998844f0adc13b8227067e1c9a13bc277136220c213bc2b71362142c39887430f5a1df4385892b125a28942f285e10d16)))) (q (q (ReplayFast.packedGroup 6 0x2a2e10c8060951314142dc48af897614a410b88af11612a1e110891094f7171c2e5855105f22642208c3e1024e0182207c40f0821229e12f868c89db11242218135021a229a195c893065617620d6c1ad09d9088e2f1891f025e088c4434a71804e0094268400f801e096c0044a5d90fa22f42fa46f18f46004c00a80110de1296e12882a50531029605280c694770a2405289fe86530914303400b80160ca213bc00b04ed28360058a0c8d1f002c3474a19801628ea3cbc00b0f2d01de005807680eb002c03a4079801601e201fc00b007d010600580408ea3002c3a84a0180162802458c00b116127fe00589fe8e1f002c38748f5801623d2030c00b00c1224e0058892919f16b42d888ce9407296c4d342f385e61c424c3cabd0b710f6e1ed83c29217152c463486d8a161414369818d0dad1e0e10681f48e03002c52e44298bd60c8c380893f0852175a30dc2a904a2280c2dd45d387d2242a214c4290ba6098c363833f074a1bfa2e9c00b0ba60f8421486ff0a6e1a0c018803b010211f413b80610dae085c24c85050aea0a1415185bb136e1c2c49586dd0f061334460851f0d16178c30d8931079e056c112836f027a1b1c2fd851d05a21a9c50c442980161a0c2b08a01130e1c144af8339001615641a9857114e21a0c449832b0abe158401f80410af21b6425984f509de16ac00e891308521b0c3c3851108fe064c229886d051529c600585b10b5a098c363833f0bc629762b885790ea21b624c3c68302ef002c0bb461b801601dc30d898694a305840d348a189120cf42f3442980161c1403a80770d0615d437f889306a20ce447d891301f61b0a193c389070e10a2069c0d3091210c20bbc5eb064d05c60bb81711141292e0b9825504f928f606a80e0946725842114a2f8966162c54549af890226c21f5c3eb07f525d62ab83010b911d5617d817b05011d0607281c106b11cf624285e484db1024136465f867a181a136c481086104be09781310bc9058e1aa85c912061a1a075c5790b3100b628984dc803f08a400f402b82c6056413c401f843e0d52007c25d080e1a32006c8df0cbd002e007800d00161c0407587031566007c39e826d005600b41458755157103ae007800d00161c040758ab3003e1cf44d789750e82170412c870911322a1c14d4755801e00340058754935f09b4015802d130b0c6414547558a76152c52886ff095a1d5246ac45f0b951d86201845f08411d7617d82790eb308041aa409f816a027a3a2c64502fd1cd61f784e2803f007c39a472f82ca237c0d345cf85fe0d5219bc251054a0cdc06c829a8b030bf451e401f8016003c006801f0e8a0a94380825112ea0ce42dd8709113229ec14d44418bca247c31240eb9576007e3b080eb04da00ac016801f0e7a0c3414540578aea230200fc0eb001e003400580570da626bc3aa8441003e1c0a017c5810c3d007e017802d003e28bc3ac401f8552173c2dd870911321c4445c870b12060944397802f001e003400f800b005a068414c878f068a1bfc25684db0a6e171c2e48307060a15e44db85e109d20f444cc45cf805e00b42e74441801e003400586d3135e1d54017802d0882173e27b85031585110612882a9001e003400586d3135e28cc3aa85bb0e161c4445c84410a6e173a220c6dd0eaa0c4c46a85cf0dba110434645cf805e00b426e84db095a2972220c3ff0eaa003c006800b0ab2292c2e7875d0a3e17841d5844108fe2b0246ac75504da23542eb875d149614842f181df130928ce3aa802f005a12542d084db09b2156427b875d14e214343ac49af8e6a0aa412881790a1216ec385892d04fa003c006800b01761c1a4cfc347053604ec2f249738aaa28cc099c3d50b8d016604c80ec80af04cc02c80568e9b0c145564749868e034414d472b8b7a1ad64d7843280b30aa4128800f001a002c2de86f10e9a1d2438488bb08ce11a444c8953060a2ada02bc133055226fc3aa85c300ae00bc02c802d0a2613742b684ad09b104ce075800f001a002c378800b001a003c381831312ea04ca339c04701cd04ce005800d001e1c0c2f5800f001a002c4cf85d90d86116c35a874881d71d0409980ea833319cc38a85be81d71cd4007800d00161c1c005800d001e1c0c552800f001a002c38086fd067e00bc01688ed033203ac3ac87550a1e25ca0ccc0bb056a0cfc12c872f0e56007c4c5870b0e1224b444c827d1392178c48f829b0532056409d8611019a221c5348aa082671d043b081330e7a2ac419f82590e5e1cac2de870b0e12249448186771132178c4e4891f05360a64308813b00da19640cc42bd88ce171a0ccc259067e2a24136802b001e0034005802d05120a2c16482e70da6172416a8199057a07a2099c00f001a002c564870105ea0cfc12c872f0e56007c37585bd0e16240c496867713822a242f189c9123e04cc54983d9123a11aa564c2a70e692b1e1b783b0958b036421846818bee1a04184497589ee00bc016850509fe25d2561c9730eb12b0622886c2957f16ec55ec6230e112ae617386ea921b0684159890d0e612a96136802b005a0c8c1454a9d861a0b72538c573093e2402136c00f001a002c136801c8ecb15ec24385e684db093c3b28a710e122264136829b01aa1cd2088c35902220d5253bc3cf07a226a2532c77b06ae044c08789a68ef7) (q (ReplayFast.packedGroup 6 0x244037807100e612043dd80950f7e14dc3d182c50a0a16e43848899012625942d18109867222d2049c08f0f9617ac3d78109012211fc037807100e612043dd80950f7e17443d182c5080214142dc870b1256070c38a86030e12226447885c302da024c211842107120e1c26181d284c3098415c41d391e21d9c396833914ca22d4237800f0d91024e05680bb0f520a2c2d989a107821142047c7cb139a023c1be87b6811f074c049808f0212124c23f8a3686fb024c04781090926176423f837d0f520c8c18c87af13621eaa1bec7cb0f7e23843d987cb0b7a1004049808f0212124c23f89530862176417382618e26249c385892d11e210043b380830e5a1e8c06780bb131a108c1408a4b070e0c9c0bc83650226182c33941d3821217520cac1090bb9037608485dd0bbe17ac3d782e702121efc28285b90e1624ac38a860311e21d9c041872d0f460b14196835506ae09141238223029e190c45587b30712132c02a84d1093a05f204ac7b3012217ac3d7809512761f1a04ac43702121ebc0288767010601c403780730ab22a5c17382af067216f4385871511e224b4301835506ae090412381310f4e257c1f985790bf61f0c36a850f0916232406e80951509037624384890ece020c2ef857d06ae299428d40958176015452a8280812317ac307405180a21f0c25981950f7e17f43e58495157201443e184b30f8e065429c87be811b14e44b24055858222ec05d894080a301cc26f8091032a01541be8093011a01441d4409186fe0372028c051139a1f2a028c1950f7e1f2c27d87b30f6e16e438a86030e2222e438588f100a21f3c084849501061cb424880910a6e177417380950f520c6419187ab0f5e0cc45328355040a074c4d481dd07b2184c322832d048e13940ac817c83a7024402887cf032a042429b85dd06461ebc17387bf0f9613ec3d987b70b721c5430183190f560cc41aa82050e1623c453284950802074c130868c83a71ecc0ca87bf070e0e2402887cf021214dc2ee83190f561f2c27d87b70b721c2c20084950ece020c3968613114e002204ac0510f9e065408485370bba0b9c3df87cb09f6186c0ca87bf0f9613ec3d985b90e1623c420084c9084602ec3d14091832a1efc3e584fb0f661edc2dc870b125a23c449584df092a1d9c041807100de1cb403984cb118e0e241c385fd097612e4341809509a6024420e8a84812306543df85fd097612e4341809502da1f2c27d87b30f6e16e438a86030e1623c426f876701061cb427e87af01221e9c0b8833914c9024624a81950f7e1f2c27d87b30f6e16e438888b908021c244a988d31132024404680830e5a074c3d189ad01aa12240d2898889fb01443e781950122023c191836105921452269c1950f7e17f425d84b90d0602540b687b709a61ea428a8091011a01c403781d305920d42269c7b3032a1efc3b380830e5a10765018327083a0464128827a892306543df87cb032e2ab2196c5370b261774173835483bb16e445e84ce832b01cc25784ab00a21f3c049808d032a116c0ee87b701ba0ea4269832d0ba906563db84ab03ba06543e584af0126023403980dd0b721c2c47883a9070626a43d9432d80aa01cc25684af078a1f1c2d7807100de1a2c23f848109222ada0eec9cb092a13dc25587c30f9612b43e385731219065625587c309fe1f2a028c7cb01260234039805108b61edc0ca87b303ba12bc06e832d0e421acc49289a90b720e0c4cb432d83ba01442568a1b0f8d07763e580510f6e06543d9845b08021f0c3df84fb13a6150c38589030b8e13244854195895627ba029c541099901463d180510f960244046819500de01c403985af146a015402884ad095e0f1422887bb00a61eca0cac2a305820b1c3d487a7031a144c0ee405388be12b43e387cb0b7a1c2c48189c680a301c403780730f7e2aec56084b3097612e43e18683012a06541518051150a1ecc3db87cb0a861c2c478892d12060e7c02980bd0ece020c396832d064e242a196c92b092a2712029c4010ece020c3968a4b134e108c234846714a501465608abb097212ec34187bf0f9612cc3e185430e1623c427e8195120616c402987b300a2064c14582e7142d01463e585430e1623c427e8903146a170c2d8807100de014c02880730592242c0b6828b05ce0cb445b88d50f7522de2d788b692171f2c2a1870b1256242a0cac7bf0f9612cc3e185430e1623c449584b909761a0c2d8819509fa0a240b6890a89fb28d42d7807100de01cc05680a108a61ecc3b087ba832b1efc25d807100de014c0398a85032a152c27e464b925a240c183864b050113f63e584b30f86150c38888b90e16240c49584b909761a0c04a84950ece024404680830e5a171c4b284cb09fa05ec0b983d50f4e074c0cb84e706da228c4c884690f652b0655d87bf0f9612543e385fd0a82259255dc7bf0a0a1f2a55cc50512c928d655c847f14692ae625984ad0f860bc43df497b8a9625ea1cbc45f0b8d0df61be8396956f11443dd40a98d1a19b445a40a78152029c2da45e7868a15f42f3422f868a15f411f819d045d2ace1c184d489e716a42794ab1899e168c13e4aad89f616ec38888b9126d2a9618c826305b92a5629c851e8e3f0cc412c871f152a0b52545c1f30a65048e144828502462a2a550c263050a2a4e18a831700c1) (ReplayFast.packedGroup 6 0x209244ec2b31139280623a806093ff2104200884c824f0494093828a93eb205c06a87d48bdb088c2f6496392c626a24f7c81b0c9e20aa4f0c223050d273620089d2939721ec145498d90ba263443549c5856a1f7a015c31b063a0e54030401f8056007a4a6c401129926962c686969347088c145494d8a762122399c94d0e65268612982e905ad040e05081028c6318c42d3479d90be1e7443449978ed617224c6c2f110c526263b5885f0a7221a211dc23b046614c24c2c7fb104205bc40741038236040a4a1c253128525f651985b892d710044244969902e100440a457f90b615fc42c496593ea216c24f885892af0e94433494190d2023442f4701863a018236cc7010af215d438286d8927b0f44235493592fa188c1a28a2a91cf0bc436b470f90ca117c428437f89f60dfc47385ba8bdb0634164828c89eb17ac2f6870e89d7098c4c242898b620a220d8c4ab09d613d428781b08d6b062414646b18d620b5a324c6450c25007600a8011002600722c1c50b0fed111e09280c4805f160c017432188021ad42dc427988be111a111c321063e0182102c45308a203ec1dd8060803f0bfc00f835504f21d740dc81a70c9205fa089c2ff0d121c842e78357111625fc102822302262a42494c31b0cc9248e15a82af0fad243628589b68e4f060c26c43298e16240c15b83290e4e1f462bd87d08e4f0d0c55787270c3e29ea194c2b70e16240c55785e5123e121430f8887065229ea3d7c3310f5d07be0f78012921717ac49f48b7893e22da188c311061e018247ac5dd11c30c7418d8060875b0eb43034759840e1d62457c8af0fea140c42c48af89f614243fb405180a222ba208c051082123760288aa082ef01440bb400b80a2002a13bc05104ed23660288a0c8d1f0144347479780a21e5a009c051002500460288010802b014400a48d380a22802458c05111611c3e028870e918f014447a406180a20182449c051112522f61058680880b100455e85bc834b101420381a49177125c27d84ca916f2af443f40538932014a453c2170515227e02880151501048e028818d119213641ef81228f5f0abc3d785ba90f7014454947ff8432085c14647cf90f60cc43d747cd80a2224c298469980a200545414147828e1a623bbc5ad0b6213c43bb823903611f2e28289a483eb14cc297823503e91f1e028801300220054363432b80a20cac2ea47c380360ef40fb46fd84d609a437e47bf83da14c2324c6490c811ede180824506a91ece4c886130c3e19141b48ab48f5f1c54301870911321c2c33b890305de09643278073155e1e6c16b82d507b2043429d8991003e058454d4059888e110c09b80588ce30cfc12c867085430cfc12c82a08f570cfc2f447a984b21ffa3d3ca250b8d1a0e2a5881a8c6b0144009801500221c0a2a2c0510d0505be0db816e82130ab408444f38a8a18d2277c4f309dd022e045889e801f168c0074171804a05c21cec503121900e601c839c8cf309bc33c47a3804a268a3c8c2bf14cd1e0e3ab87908ecf126454a47418a0e1f322e9c08b0ba512de01c8922835f12dc0d741ff89762a2a0b3c1ff02cd1cb60b487828e0b12cc49446e180a2004c00880150db11b2602880130022005438246b792d61a5e0288011002a004c3a8468380262862314c6290d6d19ce18985d88c5f05b41c184dc8c1f005c0c389fe8c170aa454245fd854e26ca2c9c2f50b91150e0c682c90509150619c8a5a8a2b05a40c944fd86321772269c6e112d1131e19884c68923094414e446f81a20392218c49d02b21332046c50509320232217c5870bc608a41bf438b85ee0e2a20ec2510c5d0ea619e85e486ff125c272437d8a9e2642028c0510f650ca6232846311550c9e00b8102857304e4218422f860607ae23485ca82630abc14f40bf84820ca2041c0bf02a204c453f40558886171c1d585370a5d01463e587a3056a01543e7805108ce11a43db84010f461d9c041872d0b7a1c2c38887090e261c544eb889912a6249c30180d5135a10cc53a81eb0b8a08bc18089910c261a6c2d1800f07360ae419a88dd053d0ae604187670e5a264434d825b0bb619344558999110e0a7c0a68741034d08be06a8a750ece020c069822f0406098428e85fb0c2a1834356863f07f6054c2cf80e50a16011a130c57d115108be3b380830e5a013c45586ad110e0fec2be8a870b3507ae2de870912a6035421989ad11321c5402a87cf01061cb4375822f0f5e07ac48488b50aa62662117c5bd0e2a180c041872d12ae0814455876701060ce4111835683d709643d582510f52096c06a8a7500aa1f3c3b380830e5a152c29d855301a61efc2ed88ab074e196444387a703d608ba0e9c3010aa61baa0e1c2030b3d06562a985c90406166206ec3f3085d02564a988d88127061c1454091867624d2028c0510f4618143e540518f6e10043d180550f9e0144041872d0e161c4447889031172108420f85cb0b8e02e41c183d7041614dc2a5804f0f7e1a5c26a84f70f7e0e34286837306da2782047c93d0ec101ce17785c880e30314145406f87d20fcc2cb40558f6e1ecc04785eb0f5e1f2c039807100de024424087bb012a024c0ca87bf0a0a16e406e88bf0f560c6454282bb05ce1c4c493870b125a23c43b380830e5a1e8c05780bb00aa0a0413083268127023c3e585eb0f5e))) (q (ReplayFast.packedGroup 6 0x20921e6c5c70b960f3408588bc86fb15341be431b8bae175418d88d2951b0bfc5464a0f80c209dc5074b4f946626341908a7a969b100c20088428d6b088c35a8060939f24ac029817309e6240c24c89e9133a22ec13983070d1a184c207846a843f12ac4e7415988f6002a006c159043e08040d3800d04912d2e1a380d915e90d9e5248a5284330ab43f24213842608641b34add831e135a4b1ca77136e0f5c1ec8962955f143c46446ff861a01c410682dc8a37005400880130dfd0af62a882bc833b091c0ce851b06b1231e5578add118d2d2624c8505130d2bbe1548aee85b303bc16c420d841a07da5a3c2450a7e1662577c25108091f1e00e8011002a004c3e38afd150a100457786fe8f3f05b405684ea85d71dcc3cf87fa8113022405f88ab05d60d525a2c2eb11552bbe24c8aee968722bc2dd48a78822229a49cc85f12722192564c84d0fce20441608ac890e32c2c438880e8e4f144c3934b4185520ad43e948f391e616ea59fc22b0016229a59ec8690932217a1d1c3a307012cee28288088f9f063c51c47c18f82207210ac27700c2177410a84d68f831d5c3e0882d0f9e219259cc9230b7925ee282885e85e714e417985b88a0f141c4bd41ad8b1606b259bca470bc52c9e5938824966b14dc26a89889667162c29a403f808200fc03b8b3309de12cc2c644e3867220ca172c4e305c9282e5058834966700fc02084f096630944404477787461dda597c575107908a6114820580be11c41024b2d963e1f9a595c49f0a412ca628089aa91ff23fc4614b27904e1f5c592c40113592c8e37089490d912c8625681ed11b214ca53dca7b108d2c7e3f082f10fbd25e64bc882c8f8b04bc1ab47958eb61e543e286068f7b1d4c3c687bd0c0d2c764088251102217f43f3423384660b8a073c0bb01cd2c6e14d89e314552c6619c8ad693370a944cd48839106172a58bc25d001115b602e805b0ad927ce2568263030e05aa271c9f303ed0cd619a824106b105d61cd84e2808b18244c8804502ea072a58ac949108d2bce405880905e2204253dcaf3108925e6178882a8c430e3c310459b87e60fa42cd48c7955e29ea028c26900a109e62018278813f095c04f44f58bd613d44bc88c68f6729c43d9408b94e2022a3e7c2af0f9d0da6538836895ab098c56a405183e60142217c4fb085d238e13188e282df09bc0b74a35802a28d2561c05f15851dde00d8776813f101c04f4a2584a62892563c3c9158d1f0e03f87c28dfb098c37e43db86f60f6a208c219082125be2ac896e94cf02645334b1392ca1a32588c835104a109c3ec456b87ba15aa374c6e910692c3e11a872d0a65109e12c82ad084d2c36337811296170a9415387d6951b2a34089411b84b21a343368108818b028408d80c49613202429c880c8c1f09943074afd80222bf2583c33f1029086e0c5821a8d630964177807306621ac2520ca4110952c1642488b50fc52c0e157882e919b0d541ab821d02562332580c3bb0a5d22ee1ea88ba93df062c51c478b893e1e2a4f6c9ed13dd28d600880130a961b5a4f0c2c913c10c7e18f8a3495ff0b24143479b902a2b4c3cd4afd8026005436b429789ce0a5c311412d825a0542149c2930d19247648f891c95f7223c4af881295f3224c2ee4af7905a0aec40541c387f6070a57ac2a9133505ae0f9816a95e70bc44264af184d20b8a119c23305bd2bbe1298622944724ac4968a230d19005e00b80c492b7256c385427584ea25f2114c31104512bb613a84228c9f193c40a4797897609a43cb4aeb8e42044c32fc33b0cbd2ba6131887b04510226043808906b11a6600886988e0308a449487008457002c2ee422985be0b7407d8554838b08ac2f182210452071245dc3d9099515560f680608267240c4958555026622ea573c58711512b961eb85c683d70c1c0f54515841a145232fc22f0cbd2b8e234877b0b952b861c4855509952b1e1f68ac695bf05e40294add88d2119c4c844e38942138a477c06f07de1bdc37388ee95b7218444741c985ea094c16a419f833e072256cc5e50bc215e455b4ad790c2178a108c30f04220b72500c87b05bd227e0f682e1940208120c8c71705c2064211dc011113d052e11d814a940311c45004ad593760b8c11981f685c308541704ad383421fba561c9cb04c608345614ad186220b82567c9070b712b3619c88009597200c0bc87ee959303542484ac390f60b7255dc68b15752b0619c8830957b0abc15987ec9577254441748c584d22312550c26915412ae619c882e956f0ce44164ab58dba1482556c2ff07c92a860f982e480e3098c1868070953714bc11a858e91cf01dc03c807511cd2a562bc8a93911e2082548c5cb0b8e14ec4fe47af80ea1eba545c0d513c52a0e29d859895030b5409a80ee94cf0b6416b822503d11ebe44f80130f8e18d4364808100761eba52ac64902f91d464be811713a506be34b81af0ea1229645285ba8e530b2c3944a33907228cc42042358a5e08d42994a53911e206a473c0110c6a1b8400988e6946f0aa413d4a3583120a12519c2f1107528ae19c8812944b0bd416c4a1b897607bc29847a984a21ea2081c1410205286619f8822941b283440d4a17903e0ccc4174a0d866220aa430c5790aea2182118c2330462086a501c1ed0a6525c64b888449397098c4e5464f8c9e) (q (ReplayFast.packedGroup 6 0x2d2c128861100e206c44b9839f02f2192c13e88ab1322184c53f88870c5629841f88a23086a03020d8c571001e1b8400980150022102a038c23b03b21c2444c80290d320afc1288611003a2d2c38580150026004401d80810062177c1f98af5110e035c215868d14d2149a01fc1d70d92003c3708013002a0044542803f0bc617942b8847f003a244c36181b10a3601c4382869680e316a42d582e1113e016c298821700e106c61d2803f8d92075c542830d002a1bf40098011065e00fc2b885e108fe06c42d582dd003a1c74361889f0b1906c604b86350476076401f85710bc200440098015068e0d140eb82cd0e22275c3858903001e1b840148699008200ec04080310a8a163425984f109ee2a9c0d888870cfe07dc18488ab0aa217220fbc23b03b21c2c48188f1002a004c008870715c600720d8c487003900fe0088a850026005419786c903ae0c3437e82cd0476025c31a81d90e16240c495800f0dc2010401d80810a8a13bc27b803f0d2e06c424a870509661b5c16e81f7133a27a40fc811911761a0201fc013002a0044542832f0d92075c18686fd0476076438489530b5216ac44882dd003a08f401f80fb0dfd08f60088a85005208f43dd826d01aa1bc211ec1ed05c203ec226852f11b2145403841d7802a004c00886c7067e066e00a801100261b1c11d81d90e1222640148699003a0acc12c88b50de1025e04b86c9033605dc28d419b812e1b240cd84f515f9066e01486990476004400a801308522a144da870b125611da09dc5750a35025e4af8013002a0044383823b001e1b8409d84b3067200a434c82c3012e1c54301870911321c2c4788353008200ec0188571035e0d4400e85ad122629942bd86c303ae242438084890d8e263c213819c827724ec28d40978b7a08ea007c23b00521a6400786c90586140c2e0870911321c4445c81a106720a7c2f885a312a2139c216801c801f025c00980150022003c0bb8702812f00540088013047600a434c8503001e1c0c2148a85057e16fc38888b913ca146a007c23d002600540088707047600a434c85030b721c2444c871111721c2c478803b010200c404b85e30bca247c2c382b30342227414f81db0b46097412d800f052e04ec1b680390bf6107c36a845f0915025e499823d002600540088707047600a434c85030b721c2444c871111721c2c478803b010200c42ef813d03360d1415981a10bfe041411385a3094217ec14e80090daa025c3b0848a85cb0684113423d847600a434c85030b721c4445c8013002a004401d8031047a178c2f2891f0b0e1474244801c847b00a434c823b0a0600540098011007600c40d08345068e1474113c92f0b0a0fbc27441db8b4a168428185ff0bbe22720cfc57316510416384889903420acc38888b90a0613942d1829d053204e425084e90336180406a80d70072228c365819e807f00540098011150a1bf4172810500b60c5c30e402980521b2419c82270a3600fc31a81db124a08ec01486c90026005400880410076020401885450bc617942b8847f045a2a1436c85790b561b84277801d06a213dc48987af0d8608161028ae8845b0aec0894227874a00a419c86c8807f00a4591802906a2144401f41d78abe2c0201fc6c90026005400880410a8a13bc01f85710b1a16ac2d688bf0bc20074363847f090224a417086c28053007411d801500260044014870303ae1b8443c89330e12120411386c283af004c00a801100521c0c0bb80410a8a14442c684ee8053004c00a8011008215142e1802911ce144427785710bc2122424380150026004436b823b03b21c444eb803b0062141451a88850b2e16641e883fb150e2252014c02903ae08b453986e08053144c11d81d90e22275c385892d0026005400880410a8a146c3838029047a16342ba84ef150613fc370422d83ae1b84289823b03b21c444eb870b125a240c00a8013002200ec0408707005208f4126858f09fe15e415e859d0cd616641fd80610aa61aac08388aa83af12b42898013002a0044020854503ae1efc46784f10d8615c42d585e30bc2223c197847f04521b1a113c0150026004421485eb02ee1bec27a87c70e0d076e0ec823a83af1204204823b00260054008804100760204018854503b21c2c3848953012a244c2f0826d027215c411684ef110e143c11386d6805300540098011005215140ed81d705460b240b68a850de209444d9460b86720a941288a8c83b316f42dc84f70546005400980110052151415986d303b221b4305490992a21b223e6c48112651efe28684ee844f035c14a82268bd3016c0f687cc8a4f005400880130b6e15c4205c0410a8a13bc2868afc82c315743df40e9803a03a424385e081d3007438488991696146c128870b08160aa40088013002a00ec040803101d20a7414c80d7068a221c1b284a70d1a10ac2f040e9803a1c2444c8b4b0a360944385840b0e2a0aa42d680110026005401d80810062058425388a9110e0d9406b8af513c60cbc36382e501d2027c383416188161a342048161110e0d14484842b0bd1102e20584a50d19058635186dd0d1a149c206816106c928062d68a00920f241c2dd4279800a026413c87a5168b0fb41d942ed85da2d1250aca15169a20d2515c33f14552d563b4884296a70ce44144a15969a28525a8c83308be) (ReplayFast.packedGroup 6 0x59e289818d050a16c4060c96704cd021e1868afe810b0214493871302cd01d603a8060810b030404280870f42039406a87b482cf16f4060c2b50f41027651583a480cb0afc46d40638bc6178409e806300ca221c3dc871d0f6901963c4871d0f09018e24384831085012e5438248809312b456e404192060124032875f107e231c328863303d6010417a85cb0b2619dc496825302de018c025827e80cb010448185930a961d3417a83e50b9619dc032816f00c6043451282d702b61d1432a4063804a240c2c9854b05ea172c1ec874d07ca012433b82530bee176c03186390c8e1964346817f05ae02740ad8a8080cb240c17a85cb0b260f643a683e5009219dc496825313d609fc1608023022e17dc2ed86390c5a1964060804b883202d4346804b06820d0c0b382d8809707244a1804b02cd010648182f50b96164c1ec874d07ca012433b892d04a610dc46a846500821d1c3c085f70bb6184c316865902de01944f5827f05820302032c90305ea172c232859307b2012433b825300ca130216bc2f504a60b5c51282250f591306031868c887f152c41c440f8f321d7c444420988be20e2032c43f081e056c512406384121924260404b80ce03ba024c7b1120627043e4892d05ea094c0248419146d0126303825305ea117c4968049016a28da024c2530d1a240c2c9806500c6012433b804b0c6e195407781671449012e129868d009624b417a864509820aa44f544c189821ce2303c90308be164c0328063009219dc49682f504a60afc19f827b0392250c05a841901de1a3431c865702cd0dc61b88a588bff119448345fd945e003a283c5b911ca167a1e4c0ad11f1097e24e825f0c4504d6222854b0b8e1c8435985e10bca179c2bd8135110e1a8c28383c9070e0eca283c507084a026453445f394be20ca141c4ad0506030c46c84d68be31ddc13345d98aea214a2e6c387099d170606180aa8b5315d43b344f9860a2aac27c45a5867628a2060c0c10006299a2c7c4811385015e02b88688b1b0cf43e2458788ca185a2c2c489158915ce4c8837d02f613422afc92f0b0a1cd20a9c12f02a515162dc890503d5149e1548251133d146e12882a9060e17cc483422d867208b21d4c485075113c62618a7889df0fec2cf44e7902e275440f44e5819e02c4211862901c51386243891685e7168c270829c84f305cc179836280d3100c222844304f203b403483b28317062c46940b9817223e224ac5bd0e16240c2338ae507b5075e11781d71322197c01785e2888f04cc217860685f7153c17d817b09f2225a21ac33d140910b62be833b0bc510a615d887d120a22321d6c257016a09f2179c5a10b4a288a155c64d034d08a653484cd099605cc114419d85560672152ca3f1239040615283ac81ef1414179407581ee01d207ec0fd00e9031e08080748147028c03a40a1814201d200cc019018d105e201845d079e274a06dcacd01b5105658e88408827244c476884681b729b42f140a7814e036a205c70f10750ebe2bc8afa835b06b41d743f58e8e243c4b085b881f303e403a40eb90f213fc38889d701d50fce20089590b790fc619c882487c3100404a43db880227442de426b84d209aa1d7c00f0b121ada191c5a10b8e105c26540978646025c2eb43ad961a296a1c2c25102f2298a1a8c825102a2cbc45f4237846e06d21a5c97910650cae2a9830114210c6e1d783ac862f20a41998818815702ac03a42fd94de2022171c3ed03ce1964352806d090a2b1a08fc3e10822047a170ca030bd20fd41ed42c381aa0ac433889ac84cf099413380748187030c03a42978aca2b72135c26b00e909763aa827d14960a0412b82fd14ad08f636085c68477125c24e81a683631a2439087b7045e06c200ac07d002908a61b283851155084613182e282b30cac0ac801c827f0b8c16e813f06a1047e16f8211023e018210bc2510bf908164998864811f023c1cb41f783e62bc203bc50f00ed07662d98a3a83ab141442741af94e21d4a0cdc76108be173209dc5890b16003a074c34b001d025e19182c90bd6025c133896d050a030c10b806107c224fa04bc5eb0592025c3ff88d3127d025e2f58447127d020620a841300e901e654489c50b7901de255812280eb01d403c8077001d01c624089c8808320fc22f8854807f096440b403b9132272421589e2806300d401b849080530c6c13b847d063a176200ec5d908fa1a3a00ac07f06a1004e1d288488023075441c400f801e1b8401486990476004c00a8011008200ec0408031012e18d40ec8925007e0d4c161833912be044c2f2819b0ae22a1423f801d09021b0c038851b0e0a06bc1a885ab040901c649d803f8476025c31a81d90e1624ac0148699007e01c428d813b03ee2bf4074800f0dc212ac4d241f78a122b7a074c0e9047504ee038813a83af119c2a385c680e301c400e41b1857a22aa038c0970c6a00fc11d81d90e16240c0098011002a003c37084b30362151402084f109ee01c42f183450bc204f40148699057e23c401d80810062121c44387070e9a07ac4b188aa836301c42f0847f0bc60cbc0eb86c9002a004c00885ab0b5a007438e82290d8501c600786e1096600a434c823b007e0afc04b863503b21c244a988990e1624b4481892b0026005400880410076020401885450ae213bc0d784f7003a))))) (q (q (q (ReplayFast.packedGroup 6 0x9444cf8af50ed21102074c34901d100761d285eb003a214a07bc0f710aa09cc178885106da16ec38482cd047103de42a80f704e60bc4428836d0b76098438889d70e16240c13783531086138450383410cfa1aa41b989b90b920464184804d03850dce42a80f704e60bc4428836d0b76210c2708261140e0d04385890311e21d3c2a98551035a2b8c41b4371868e01bc30a436d90aa0db40ea42f190aa03dc13988ed09fe15e42f0813d10fe1c4445c82f1109e1d3c1308a2110320e9c3f985030342089c30a436d90aa142c3f981678592059a07bc85702ee214c27a884f0a72126442a8575151203dc385892b0dba17d42d48521074a1a2c49883cf06de0ec411286a30ba508e640c889910aa08e412c8a8e862f0adc14ec3410c3d09ce1398854843b035c01c41c98862096c14c412b822a1872077c353059a0c5c174885505760a7438a860306ae094c385892d04f6043c4c183550eba264c33b874f05aa26840ad812b0132087446680ef0c6e18e432282b305b205fc1fc857703910a7642a82bb0b7909ce15a87dc837b0abc282824f0bee191c1b481bc84d31c244a9871113ae037403783e7136d06f606c829b027a198a071c5bd0e12025424a8294815f09442de870911322a3c385892d12061a3427c81eb053a0a6c05787db092a1cac2d88662815f16f438989270e1624b412880bb042e23e407181bd015d0736134816a81830b2406040af88d2119c49688f1084609f413d84f102be0c143a2823c800f20dc496821710aa20dc4c58711117202ec478842108d21d3c233890305821d3411e864508460e0c2e1816d015e001c1c3836d06e20dcc0bf884f04e6142c375853709ba14344ef840a815f02ec478842108d2119c48182c1125a1d3411e81cd035a0e3413d80af02ba10621c6c0bb058224b4478842108ce108c139868d09e20e321f5c6ab07d50086010802503950cae38580410652201a11cc7dd10320ad4545833f04b21d2422040c1831a0304091423780da19820c5c8e1152e062c4b741b5848a0caa01ac481006906ce0d981b5046e08e43cb468f804e008c2124689818a07da340cab3083d059e0b388e9072a088a338c607099d13561fd804f0d590dee55e85bc84cb12bc1bd84d48127099404946698ca60ee231ac0b5017a18d2281c503020a16fa170c2e113dd0afe15f850902f223ca0b1c54b048e058a32fc57b0771195e1d288528637098c54e41e183c6078418d46558d4206b2324c539105511e62598478896b02241dc44798b1214d21d1c4b5074510e635183b885230d0423c400189fe00042bc88ef0bc1000627f85790caa1a2c000838f0dba1c8c37a85c713e2165a000c4ff0c9223b409e82db0d4e0ee42bc878b1656000439086e7124a1e3c14885ba800317242e3811903fa0f2c21c81c700020ec232ac4ff0c9215e435485e1068204f43344649893e15e41d28a87044a19245414651915e26e2325c76b0b8d15262ba88668a8f15242a381ac8c932ad437a444591be0d0a1e6c6c50e42111422189c9079918d620c81ac881f28b44244295868206b2018c031052903f601880fc810b0214207422d806202141164633810a24f22b9c0850ae51106018808508810c6e0428031063508a604280310451111e0428031088d040601880850201075e018808503ad0b8e018808505c50bb604282ec86fb02141be41b1810a06c212ec08500620972082c031010a0412316c031010a295a305c031010a182a1e6c085079918a60428031139d18960428a54811300c4044419d810a00c40ce461f810a231a125c085049501160428044817f00c404280be8c3b02143404617806202145754615810a00c431246138062021432f4113810a00c4089460780622982017c031010a00ba302c031010a24d2194c08500620ca22fdc085117917de04280310f65069604281a489db00c404284ec82e300c404281708ba700c42e945db810a00c434d44b7810a12da01cc085007116c604289988b2700c450f451d806229a2152c08500620a92288c031010a1e8a260c0850062253a235c08508d50d960188364801300c400444198062228a1dcc031010a221a1a1c031010a14721a0c0850062187a16dc031010a17ea16cc031010a1852036c031010a01b2159c0850bed093e04285da809f0214027423d810a184a0e3c085115506b60428990826b096441041318a2212cc0d6410b8592059a04dc50b0fe100fe01f899e810f0b5416d810b013500de28587ee806b0214018845f0806152c11e85c70e36196c345813480671fd417887f680631e64018877d0eda0b142de8709113200dc01a8130806300c4159878c80631e643b681c70ee200dc01980350a0a16e438487131132249c15a82a100620a7407187790eea093c056808685670b64384889905650b663cc86050ed90ace01a803705421de40e3877105660e9c16c42b3838e1dc43cc8037006a0a841548779074e1dd20e3c7990a161e6415987990b7600cc01b87110c02071c38989270e12226401a82a109220a7414f8775049e0ce40b687790efa0c340198035051602b4071876c82630ce409842d980621dd214ac25b162d03f604289531486035c1f085e50bce0a5434940f383e607b407e80f30772018216bc467122909fe04280211546011a042c0850f9107262828539136d) (ReplayFast.packedGroup 6 0x1a040c3bb000d01a60408006808b117c03440218042011200ec2a9003908a6538822885e321bc5a742e1967a1e720c8c2670321087606c821c8577101c27242ad85760bea139cac910d509763e0886284732504435404b855a012a11bc0230c690886013862c84330094312421385921ad2106c4b10e4d07e62598b3283cf22cc3af409b8136212a024c55d009107861fa875e83ab0d7c41f41d189562aba0e7cb3b101d073657b8862839725ec43541c39606219a0dec875101d06e622a800683271164003419180c2030c4d189e1032505c64918219106100360dc800c82db14840f0851e82d305a410641558cd2079a0a5c0d70a39040625d81cc81e7008c012828080c7052c09f40398072095c03140ef8b42130c4be40df85e610ca06ec257001103460e3836c819f294404340b18b460bcc0668604810707b4469404b829a0344070400790aa012c42b80ef100e001c42780b10a1613fc3f98851010612ac2b28aae810703bc403804b10ae020c1e3800b000e213c07988d3152e195a058c0ef100e012c42b8007109e020c1e3800b01e6215441b8843074a214c54b845b11a604044e6400781de201c025885701060f1c005804d10aa20dc4218b4d000e20a4282854d071216e44e6897d0e161c4438483d1015a24ac4eb889912a6279c2cb84cb09a203742d1849d02da05f4146864105461da42ed408390aa001c41482af010614dc42a88371086001c414815503aa16e438a86030e12226438889d70e1623c4495884f01e62d343a78a6504d2033c05884cd0eb206f2058c855106e210c003882902aa07542dc8b4d010614dc13487150c0603cc38588f114ca1c4c427874f0b46127424d842d086a0b641a183b9017e18e431f8009011202c41ac40cf90aa20dc4218007105205540ea85b9169a020c29b82690e2a180c079870b11e2299438889d712561c4c427874f048e26ac4f3835901be168c24e849b0afa10d416c8343077218e431f8009011202c60a880b1019e03c430c40df899a1d6426a408384e6215441b8843000e20a40aa81d50b721c54301870912a61c44300870b11e2213c077804b10ae03cc3a78a650322116c46983db134e07e41c381c7047a18f431581c30fe6091c1ac80830162037c0b881ca83871c2c47888371086116c4d380ad0096215c077880711a611ec3848899000e20a40c489cb0ed2131c40c4191800e20a442a8837108605540ea85b90e2a180c079870b11e22994025885701de201c3a784fd10321d9415b84350969055642a800710520abc07788070096215c0798855106e210c00388290e9e16f4385871511e2180c3b283a514ca214c21a80bf06aa0b9c54b845b11a60f6c080c3830f9d03be003882910aa0aec41b80f3108616f438588f10e2a180c532870911321c444eb892d1256012c42b80ef1032266c19b841d04a2296c06b875d02020f1c53b8191025a18ec31e81550eca0e940ce834110a61fcc120857d031613dc2ce419190aa001c41480ef1032012c42b8101078e238441b8843057616f4385892d0e2a180c07982510eba1c2444c899b01ae0cdc4788a6512560d6419a82470fe61d941d283b910a6055454b8559095a0b84469415590aa1d3c42781d50a9a08a2080c83710aa001c4148843057616f4385892d0e2a180c07982510eba1c2444c841d066e23c4532874f038e18f40a883590eca02fa025c0f304e6001c4148855106e210c2de87150c061edc3858903086a10b402540f78ea202f4264825c81e7001c5a94075934e1d5421183d5070e06b400482570b01012e139885510861d3c5a6822f01c5007e17f810104a2007a003c007128e012a031c40d0d19012e025806310ad012e02585eb0baa17ac02588d3064a175a025c85501ee201c02580f30471012e29b806310ae2154003857101ee201c1a9870b0e2201d449589d702ae224c13b8853109e075423b868b074a13cc2cc806f027a088411b804a80eb14dc03188570bd6215400385710e22275c03a849307ee165c27a81d480eb17ac23e88d31126084c2f7885280c703dc4038837142a09cc42a874f16aa02ba00ec251151d001e42a80f7100e001c42b806310a601d4166831309ea213c24c85390bb205543e58a5d10fa17840b9817b0e161b7400e876711820894171415581ee201c42a80f385821f7203ac063103228b44294063800e05dc42b400781ee201c178870b1206018c3a6800680c707ac41b400787ce070c07b88070e9e0bc438587110e120cac48189d7113220643cb838d0a6e152c42784ad0a5e14c40f883cb000e172c173806305be09ac13283bd1102003c26d8155032207440e7836080c707c40f680f3001e0ed43e18074800f1d3c2a881ad0d9e071c07b880708d6018c03585e70916100400387dc80c70ee42bd80628797149c42a438d92060d4c2e3838d0af615f41e5885501ee201c3a781ad0a4e0d021c6c85504e61d3c2f085e30796071c1c686ab00d62a1c53e43e790aa09cc07b880706a61d3c429853b05e21764385871112061b744eb874d07ca271c1d2868b060e0dcc112838d0797119c41b438d827a06b40e383410cba174c2cd890d00950dce2908523094a0f2c1f6865507610db613083b885e309cc11c41c390aa03dc40382a910aa0cbc07b8807038608e62de885483871c2444c85e30afa)) (q (ReplayFast.packedGroup 6 0x203440f8a170b7221c417485e50e1612044968677054a22fa075c50713ce09140be401180260cc400980eb04820f9c00883f503c216e438587090e2a23c41f08603085a10d41a082010a720df450b81c314c903ae00980eb04831414100c82b149222fc40d40eb84de02743ad882f107a216c424881f142e03ac200870b0e221c2438a85e511e2275c1f0825f0c06122415b83b90386190c5328089009a0e2453b85c309a5067e2ba85bb0bc229744db870b07d20f3c1fd86dd0d5216a429986a1158d05ce4db8a5d12620e2414840eb838616ea009c01301d60f9c00980eb161221c400883f502e60c4c2de87090e22275c385892d11e2216c524853f0a7a22841f0842d0f7a0ee41a0877b0b0202f432186a9050209541fd88ad02fd05ce18985bd0e1623c4487892d0e12100428285390a9e153407b83e1085a10d43ca40eb859a11540758849108a25c4402850502e503ae0758825105e20ac4008401169213c424c850504aa05ec13886ed0dee0d52075c3750a0a03ac0cf84010b721c2c38888f113ae16642cb88a1048229dc438837a833f159441e40eb8a0a07845978a6b10e201d628285b90e1624ac49682ad11e210042be857b04f210d42648343068201d405e80b50451004e00980eb10620c4c433854910ba212c431819f0ff6080438e845284030d340c28200833f0e94280819e84030d341e1856b04020604236871d0aed080618c820087870c6413184ed078503ae00980eb08a621844af8457904e1f34416420189da13aa075c537002621bc4b282cd163220bc415882d079616e427880eb0e161c440ae820108ad0dee13482908027004c1458452802711540098a47105e20ac59b85050b720cbc27c870a80270ce400941858632098c46984ed114d004e29b818505d6004c0f0837b09ca17a438587110e2a100447889d70c0609a41d2837514ca1fe450480d913ce15f453b834107471aa42ea4185869a0c6413184ed09d606140b4818100c215ac281851f018e0f7c03483a28bd32cbc4af408384c60c6427e808300c50d5e410832b0b3608ac17384b903be1c7a18ec49b093a208444c8435085a0d0c24988df04760a82176c4b306560d5c176836106be17a4261800f063a03ec0f882330a6a0aa413545ef855e27e22f3c40101f90bb62c5858905da17761b0800e8bb312b42ac81ef098601a407c83bc8a5313542ce4357865612cc17685e9086d0bb62c58589001e03fc0dc80810a5223d2087c40310fa1c54301870b11e21744176808906ae118408788f88bab0df405f45d188060e2436640bf87f602fc2cf45c393ce05f201fc2af007e036624480d90cc5130e44984c2886f0cac21b808105522384030847301f607da21bc8c3086d16ce256855904920cac2cd81ff010223822d8c51d130d166e19585dc8173118405c457788fe10da2b2c0111072200c24c817390e216ec3e5870b0e2205ec0b984578dba275c1aa427784ee174407d845681a7034c3f244dd89ba114a1aac68b074a15d4037813d06a913b600b80c511c511ce034847286eb20ac49d885a81bb095406e4005800a0dd427644dd81f609da1aac155118105361aa8357029a1372269c4d309a10a2e28f8503104d0616145818505160624394453b93622932299c533105e275441345338a6621244ca88168a67244c4ea8a168a3f120455d450392762122280c6f5065e13e636e8a1d154913ce489884a89e3023441544e58ede2af441842718dbe249431384cd04e216ea15cc13d057113760a780be870b1eac4104299870a1fea006c00d0531136e17d83be851b2c3c081828c89730204299448b861a123451780e9001e03fc4dd447b80e2212a0f7c2a9097214ba0a0c48d010207d400383bf028207ba126c1ed140603a41dd8ad0846b0bec074418384c217842e985e28203060c0d581008437093418781ed043507fe11a81ff001e01a41b083be84930bec02d81ff08f5019e32e86d10492019c035848a899315f432f448d8966162424644c3896a14ba25dc3e1062d12d6040806089630f8450383b883df003c0f781f88927036406b8084813f027c1b2448f8e9a06b2246c2fb0a5d11ee238806908ef0bec1af83be88eb140427f87fa854f2d0440782a70fc910de195843688e7031c1de4471864a0cd4030445981fe0d8422bc2df0b660ef222acac112ad114e19584fc8627219c1898ac107490c4e22783db10d614dc1898a9e88a31c74425444f904228b44334331904220c41988956889b0a1c145818d0595112e1c1821e886f01a41df4431896227da20cc1df063505561128154882f0a1c14280c502d1102e56085e287f3005c04943ab87560efa1fbc4af0b6905a6108823302d1040e1df8103000d0fd6324882e87db212429d884c87cf212429c884487b714ec43343d5909a21ac1f9884080ab117c20189030cf601521e9c5b90e1623c41f48a77082e18521e8c59907a616721e5c827104a10044c343c78b4613c2170c1cb05c10f0e02f8b3e800314ec000405b80b62c821e0c4370785001e22b8006877f114400343bd88a6001a063c0c7000d03e607c80068777112c00343b7889a001a07ac0f5000d03ee07d800681ff03fc00343b5889e001a1c6c3b7000d0d86247800686bf1234003433588ea001a195c473000d0c96238800685f70efc00342a98782) (q (ReplayFast.packedGroup 6 0x2362de870912a61c2c36e8505101a29ac5848805011a2d241d288c104d216140ad82d103f60552038c11d065601c4002817701df03bc42d89d5108903be15380a701dd04760028177023904460bb800481df03f428287d104c203ba07ec4030d2103be2de870912a62264385892d01fa094429389870772147408880ef106903f6401880501b203f2077c0b501de0eb2090c5bd0e120adc2828899133e0cfc4e4888f13c6110426480d7085616c208ec07109be00142f58005023a19cc1b3411d854e16f438480a7023a1ea409089690076103a090c5050b7a1c2c4c38b4912e20bf441e84e10235047633980048237094406c8505080a098413c849b06861a74004837701ae0c82088c0d704d903f64018805090203f2038c00502ee04441958071010f11f400281770bd60614043411192160012038c4e7145a01c442440f78c421482075c23704fa12fc07740bf84c60b2c20b4025834a0a4a011c02700460094558873a814f079c39d4089921e1d2a043c3190bad020e12b822115da133a03fc8450afe1c7203dc2a3054e048c2724063907a126441c403f81fe0d841de402b908e01c440e401b90c615e4205401194ee1352005c835135e2052002c171000a212c560801b074a219c4898011095a1564418832b0b3600a400589850a2610c410a8069023a25541de402987fa0e540e6401b9582004422a89130b650016002807b1456004400d84ad0ab22bec3c3857108fe14bc2988029082614344b7866b04ca1cb403f83c0805312b42ac85310a5e0cac2cd808105f6083c03085d90242047450d83bd029216ac0534005803600ac00885b308ae006c00885b300560b340148005162900ae00884ad0ab2020c286821f12de0e541c888e1031609ac38b8062800b100c2de848112661c2c38483f30cf60f8421a85e5085a0012014c19f0b65006e008803f104a291c41788270802275457d83a50d160cac00d8029065e2b3423f827704a200ac45b882c807f004401f853315f628ac38688ed10c215d42bd857d017e1434255875b1092207c14b84010b7a036412c8a0f0e161c2438a84c90c46041c33b88990c06246c3298089098e27e4043804d02ca07a201fc03f1631006e19582630632137422982df0466006c471403f8516004428684ab007e137c05f895e8057166c015821e817f2cbc2ba857b0afa29ac4248ab915de09442de80d90e161c2438a8343125a226430188df0b0210742a0819d00e900fe195826306320a5c26e845311f62b54119801b8ac6248400a801b078a06e2009c3ad0a390046009803f1062208445f803f1096004c0b8857d0af620c421a83410c760d0c306882109920ccc41f840110ba1d7c00880f7017e1a143b9859506b20444044804702a20e2415d851d023502fe2be857b106210d41a088210666244c19584c90af2218c2598571107e10043af80bf036e091c4c280eb06ae041c29b80f70d5e1bcc087c3a314ee279a07bc1351042226412f86231636126c24940bf90420ccc200875f017e1b6c35786850c861004532837d011201341c484cb0846134424e851d016a05f205fc135063a188a01fc01315f6004c01f8839108a15e4200857d0af6206c506882b086a26c4264834105b618ec34f80bf0b2a0abc12c85bd080a1c2c384871506ee23c444c89530c0610cc5328109025a0d6205fc06d0c9a20ac3a985b90e161c544788603017e0abc5328088817f16e438488990e22275c38588f1080220ac12083d313ce09642f7868d00eb05940d3403f802600fc41288271026100428285b90e12254c2c284c902e216e43848899104e1d0c12c89e302960f2a01fc01300ea20d41578817066615f42bd874b10fa1c2444c803f0992043c22040758a0a297c0f084350af615f42648341017e09bc438887d0e161c2449681c3080201d407b837c8387070c40a40bf855e02fa075c8930986017c11540bf848a10d419585b90e2a180c38889d70e1623c4495857d0af60d0435484c90c860784515878714ca0cb405f838907a6134c265849d01d5091621a84c9102a0abc0f0887d0e161c240e1c89904b200ec263814b0d19034e41f884b0802034a04ec3d10a51004e04e801308150276009884b002215e443182ed1582244a009c011038620944158827048a1c741768013105a02744004245904a14142dc870912a610043a18a4f05da12042c285e684830f5c1ec89a8839b02041f141c392be0b3400885790af615f40e18241039a211442c840110e20bb42de84810e160fcc33d83a91226001616d800512ed0736282857d0af615e412288470eae29b40e684010b7210d403a870b06820df449680f6848b14142be857b0af20bb420183a9099201b43268a5f0e962014438887d0e161c24495892d06c6226412287f102f20eb428e85cd06c909160db81a70a81090641a883b14be0bb20e1c0110026070c100ca5f1089070e2bc81c30022004c131820109fa020c46984b31252246442342018a6e224c083857d0af60ea41a082af0a0a100c43e870b0e2224ac47889d7035e0e8c1c4845d09a61e7c21241c38022004c0cfca5f1069027624b8aee80270c64195845300262be429580fb0421004e18c82630656114c57c856101f610dc119814706be003a008c01300220cc41208201013a20bc1fa8871033d027604e883d1092) (ReplayFast.packedGroup 6 0x2b9c28d88d701d6154415e89b90c66165a138c87f0e16240c3a6871113ae24b4138403f91da13fc2bc85e1027a21fc38589030e9a1c4445c89d7125a0af40f58251068a235c30a82e5007d09c612888d7007d09b63a682bd03d6071a01fc4ff0af20984075400f807e11dc007426b891227ea075c1c7049603aa134c18504cb23b40b6406b80d6059211cc2391005097605d88f1125a108c31789b284af0f8430b4255954201a202dc05b08e10936447899f0c221102122c04111ed08e60b78041102908d61c98380805f00bc4548340800b00141ea422b800a0fb2102c0050409015e0028056845300145184221800a2cb210ac0050829083e00284e2840300141a541e9800a2d420f3c00513fd079600282f083c7001413941e1800a29ea0eec00504b9073e0028238839700140e541cd800a2cd20e2c0050ad9070e0028a32834b00144c6419f800a0b820c5c005131106160028a18830700143b1417d800a21a20bdc00510d505e6002883282ef00144084173800a1f9a0b7c005108105b6002886482cb00144264159800a15ba0aac00510bd05460028566826700143fe412d800a208a091c235000d046e2ab85c9040e1332088c4fb0b761c4445c870b02220be42ff411192060e2c27d84970abe04cc22384c10e7903de18185fe81d7060c2ce40998aa2118c4dc408d807e022e24685fc810f0aa429a4083840220aa035c0050be501964df854b10fa1c2c48185c902321f44194846300ca18740d6842d07520d02032c87d0e22275c385892b0a0a090c045859e8047046426688bb040e11aa009c2a70046019441f880f10ba020c03587210cce19b43af884b08021384128899f04c2189c1dc84bf002501ae002886b0ebe07ac035884b140e13841b64083800a21ac3af8903125a07ac1cf82bd035a212c20082510d1a181c25f83ac80cb001403286f50cda008c42e886b0a9620fc407875f010e1c8436f86b3010609444cf82610166019c0e3822908ce0e2420380b50849021e002886b0ebe07ac0358251133e09840334083860a05ec28c406b873e0af40e3406787721324498843a80cb0014011885d10d620fc407875f12060af42a585c703d624ac191892d11e2020c1e3808c8047008c41c81d5054e00144208803085220942a58747137e21f438587111256240c33d80410c5218041cf85c9102a0c1c02187ef159625cc3c881c508d6071c0d685a10b46126c30387d107721a8415f83b301321214224402380ca008c40488710b7a0014415885f0ea61c2c492890302261d3415e861309c22112011c06500460014579806708520d2a033c871010d008e032806700d61414438802280d70014032806710e2137c3b181cb106616ec3858709125624b413c8899055a10b427182510a82149c48f8581068201b40d6864d0e82069a033c2a7000a03aa032c005022221bc07b8353054e16ec032870b0e221c243a9885f10b2240c4eb88b903d61d3415e857911da071c2f0813d00d612dc2e987bd096213a42ce88cb0342019a035c06b150e0272032c86f06a616ec385892b1296021c12885bb0e16240c0f5839f0e12226438889d700ca149c547854b057a071c12584c90b31021e002886f0b761c2c495894b0e2222e4518886506fe178c49c85e1092e021a088c00501ee0a9c088885f166202cc2de800510be1d4c385870912061d3415e8261038e12c442240118b7a1c444eb870b11e21c2420083e10022257404b411181ee16f426f81110a0a008a088c0050e1623c40448709109a0f8408d40f7854e001440480eb9022152c0e7873b137e16ec23384690e1624ac4818323100a02a62dd870904c21c2c48185c90e22275c06c83e1012e0d0410186a909dd008e2de870b11e224b4481839f01d624ac01180a881d7168c07540a9815216f2075c5a1093a126c16b80ea81670c1c23480bd1105020e49588f1120609e4346839f03d6020a054c70b04f216e43858903073e24ac2a28ae1035a164c4c38257044209d40ee40658a1205e4032870b1256240c4968279073e07ac4b983ad035a088433840978b7a1c244a9858501c501fe4a98899080212541f08585038e00741dc4071877e0aa42394005800a13d403880050bd602a40ac8549012e0bac096886707420c4c42e875f00fe20fc4108403026a0e143118627083603dc24284830d5e1bb41c381e503c605b4042846101661082054c00502ee01c442e883f101e025c17583a100e20c4c0548401109502a614c8097824601c404b82a7101e2174088831310ce0e842a4884b0fca0354128883f0176100434685a7015203dc35d88fd05720cfc53a8a4b04f607f40aa405b895a093417d805a82970e942ba832f08322302067ca21131e278c12c833f019d052626d83bd01fe003a091c4f50009025e00285eb012d03be28587ea80e3001427a8070811b0234211407582de01d44c7408d8ae602d43034087827a0fbc012407f800a17ac043867280e300140bb807112ca01fc153808d029203bc1958122829320e45778844824721bc15385bf0e161b74091825110de16fc589870a811b202408e808c80ff01c4430896510de04b407e807f130e0a3c2f1407f90c221bc03f871d10e6104c130884907ce0d1c0b9412d800a0cac485412387fe048c4b5883c82471a2c2d4847f0755047640184011009)))) (q (q (ReplayFast.packedGroup 6 0x240c45c894b023610bc088804c803300643ab881d00ab09640904019892e13ec2dd870b0e221c2449588f1120619dc45c894b023610bc2af804d005209ac22382f90032172a026c81712d2038440a40418b7a226c5454029867e096444c824c803f004c46a812b0ec10066086834e802709bc001c0030052203c5858013097a00a442580031062203c3af817b0032137c560860b0226199c337801f066e1a1c481888b12fe1d34270842d0081011e034800e8083154408b82948053000c4388029000620040bb873b1006201408e85bd0e16074c481822f007f10b404b4029805205bc001887102ca16f438a86030e122264385892d02f2094457783370b02138419c81090a82067419b801909be138421685410e5e0d0a014c029000621c401f80410d0e0ce42f185950b9d010601f80291206222c2c8895e807f00fc01482ff000621c42dd89070e161c542328903125a180c3a680f30b1a00e62168038807f00fc00188710b761c2c4818029155a1d3417f890711160f6429b892d01e61c5430187090e22275c22d892500260064089858d065e0104136861709920f84498822b115a02343f8810100d1010641e808b011a03fc12a403f800621c42dd870b12061d3401482ff120e222c1ec892d01e6010449287090472095c40b402980060944438882501661d0c41385bd0e161c24481874d00fd0066001801b000621c400c8029008e20b43a18a4f104a00fc43f8251020a12540598270808f000c4388029003225243ab8981045900fe0018871105a209427f80dd007d00a60018021841e099200cc00301b50036371809c80070a9c0014005861e1992001c005101e1d7c0bd800d09be004c25e84ab00320084166884b090220fc4ea88670bc20944059845f080615ec2be85750ae20154336899f099201b448d826d0e421c6c313865b0f4a110c0768379000612a2010c019000a11ec4104019800a20fc42580190a9200841668867101e05ec0238489090e094413080b30051011e00280190d16219a014c40104a21d7c0bd83b9123609b407887210e4a291431384a70926027a010c00515250066009800d0042007418880190492022c074805b08b1006600e83110aba2364238801880430014425800d09be203c0bd8985104206dc12980410cda09ac15b84e100da0b6432686391392278c03a80cf085618c2006c00510c6212c3e6800c803b0c94256855b010209240ff400d800a203c41f817b001a0f6c4338863093e212c200875f02f609440598a410f4e289c39084670912121c017848e801b0014407883f003a2084425840110c615e40d2875f02f600343fd847504a2068413080b31202178c251834700421bdc3908aa704da138407540218cde1b9c248821d09d10036006847100420c44030801982ae03ec09481f7014a00640518233001d00862ad8028803b212c431875f02f6094c17a826b056e138418b87210cce290413d84a1094602d4042400d8aba086a002c2a7008e05dc00e835300de04cc33c816f03ce059457787310e12138444c852704c20d0c34e895309be0ddc34a850b0e621c2c478816504a202bc38484e11132149c13083430d3a0ee433f83410e2218040c184df000a0084026824107a60c2c4db85070c36177c00640af8ef602f445240218042090c0e3406f803a011c0bb84df036e09440b2816f0b7a101406c870b0e1224b444c83e104c201b4326821503c6057c0d34047854e011c037873b100a1fa42de850b0e1623c4481811d015e200a037c01d008e004c1a985bd0e161c443848713120624b44eb889912a6249c03784e10e9a1ccc255850d04a2149c13083b9068209b431d87d90fde1ba4505841d016e142c0cb8153019203940e0809c80df16f438989270e661c2444c871113ae1c2c496890300261f6c3f8809b106a094429382610a3609b405d8217057a14341dc80d70a22097429b806e815f12545718011014f154c0544047814e20143e985bd0e26249c385890311e206dc1a9826109c2281c1a0863b0c120354023880301ca2b8c0a940a7836e0d4c05385bd0e161c243898903124e1d34057804304da0af40f5863d04fe054c07380d10fb502be122881513ea25a4057412f838e1322070cae3012d037e097846e808b2d1402240dd88be100c2dd87d10e161c24478890311321a3c13682610a4e0ee206bc63d0b761c4c49381530bc217940708139099100160b284df02de00141bb8aee81a3098425840398fa2026414a401d81a205cc0b2816d02ee0b0443f870912a6226438888b90e1613fc0c1822911da178409e80d5003a068c50982f30071034615380d1101623b40de8a6d0bc204f42dd870912a6226438888b90e762014243817515ce068c1dc834306ca00c420680d701be2afa068c0d104a208dc423817f0bc21224243826101ba1e0c2a983050dd508de059883a82ff0944423857d0af61f844c5870b120624b43a680b7140e1e0c06ec4951075034606880dc81d70ee411f809c81a321fc38589030b0e13fc04c874d0af223b43e687d10bc204f43a580d081bb03ac43f871111721c2c4968903002612f41a9857904a2235c06e8105007e20d206ec74d09fe1fbc39b87f103d60af40ba824f047a191c06e8405094608dc0bf827c81d706dc43f870b12061d3438889d7125a13fc1a9857904a2) (q (ReplayFast.packedGroup 6 0xe0a58002817f02fc001412989da000a093c169000504862458002823b1134001411790ee000a089c9db000501de03b80028223004c1e6410d8636000a049c09300050126024800282170a0c00140c38186000a083c267000504160ec80028207084400140fd83a2000a07cca01000503d6009821881e727cc00140f180261872077cac3000503b6093800281d7272c00140e78c1e000a072c7ff0005038e00985fa81c321ec00140dd91ba000a06dc8c90005035e1d3800281a326ec00140cb91d2000a064c945000503064488002817b004c18440bb850e000a05bc263000502d618a800281670c3400140af831e000a055c187000502960c480028147063400140a18302000a04fc2c9000502764178097802612642e3811900160b34538877f1176046c027824f0c3a1a9c32c833912a2257c56381c90bf1008e0d7883900c6008a00bc8f11206007a005c00b002e05c2046c201058a0882044c4ff0b0501f63f782c70fb101ce13583168083162417d8718802f005c3c9800a806701cc58f82c70065005e1a9800b036e01f402e8041002e00fc4e280790a962214282870b0e2201fc23484671256275c17b81af056e092c0e3859907d6141a03ec00b011201f200bc01700150226001818d0546144c085805d0c1e076402080c105ce088c2578289072a0284056802d0a6e0f74208819b000d01f603e800a80ff15a42dc4029800611dc17d8335064a00a40c9407d856a088203ac5c1000501ce09982c702e5017615a817280ab0d7c2ee4041856a1f6200bc2b50fa9002e005812d002e015402e804100d50176005801700aa04b40c2804102f2000c0b7850d056e0e9445f891f02fa15c4024866b02ca01842de80d9020e1c2c3848715099201b433b88990c06246c326898f084e067406740418006059c09981730a1601040b24055801601540c2891302c901560058155025a060c02a403f82ce000a01ec401012d006629b8018805723ac0d74029818a084a005c03d005216f438589031522002c01e85bd0e1200a4385890311e201bc548835108d200fc29d802b045617144a68095091201d2015c03d005616f438588f100de00a44818a9106a211a401f85c900e6022428587ec809b000c29b81cd09ae0e541c8818f030e03e4030402b800600a4015803d002e074451585370dd60e944fe4029802e00ac01e802901fa16f438589030016171c29b821f07060132014c003002e00ac2868049007a28ac01485bd0be21c2c38488f112062264037807d0a6e2364083803f00e61fb4285805c80fb000c00b802b0a1a12ac10f84d7072a0e440c3806100d2030c07c81070156032c01f4029800600f400b802b1456074446c81070b7a1c2c38488f112062264037891f007e0984014826b053a2c42015c03d0b7a1c2c48189ed001600aa02ec03d0b7a1c2c48189b90b92046401f807305ee1fb44138011104900fe01e8813102a205c4b481d3007d00f602e803d0a6e16f438587131206249c2e3873308be01f202ec003007a14dc00b807f02a2059c2de86eb0e16240c2e3811900b902161fc800280ff000c01e8537002e00ac0b388d9020e01762de8713124e1ccc385890300ba026c077826b0a16138418b87ee80bb16f438989270e661c2c48185c70e1201fc40a881712d2119c054402b8b7a1c2c38487131206249c3998085011a00ac014403d802e01742de870b0e2623c448189270e6600f403e840308be192c225841e80fb0ca440a403d8006017400b809d095614340b3821f09ae17c41ca8391031e061c0308069018603e40558145007a01f43778192813b16f438989270e661c24385890306ce0214046c50500fd022617b81190b7a1c2c36e80890aea1a2c1d282cf06e5022641e884900221fe202ec05d0b7a1c4c49387330e12254c19487d50b1e205a02ec003002e12cc02e850d02ce087c26b80490be20e541c8818700c201a407c80c30156051419a83bc80bb16f438989270e661c24385890300ba0bac042807f805209ac270831700821f6202ec003002e01fc2d68267026207bc1b0857100ba2774529407f80060b2402d801700fe0c7c238407f896601fc02f814080ff000c1648223050a01fc0c08189032102162de870b120623c440a8683102e206c4b4849515c61414054405d80060b2402d83bd077e031407a80810425016e001806903020762026c5bd0e1623c4481841f0c9d002e0f4845f001500ee2dd8905132d00662018680802f005c0ee83af002f09a401d8017067e104a00bc019002e0224192805d0099005e001803b0032016c164818d0446022400b83350a8617b40ec808504cd016e2de870b0e1223c44818899005201bc02d826b0975022656d803a802f00642db800300c2063c51c84ad0722099c4d185b5002e01a2042c2a9020501fe00182a905190136256804d010201fc46c8a9a80ff01f41af8327037101d61f28317107900b6001818d005901be044874680b720ec583879a809b017c25688d9010207d201dc817009a16ec384896912a620542c2870b120623c4571871113ae1cfc40e803b04c2038a026c4ff103900ee2bc8194803300640b6812d02aa059424b84fb007501060cc8a8a807709642dd870b0e1200ec34640198032206c422802b80821f7a00cc0190056006424b84fb0b761c2c388892b11e2) (ReplayFast.packedGroup 6 0x1c4c49387330051002600185bb001200440108713124e1ccc3848953026200a607b81d300710086005801f0596039c0108069003a11c4070806101f6004a00fc0b7014603f4080855b11b201a407080fb01da044c11980288023002400585bb0e26249c399870912a61c2c48188f1059a0d4c0088099003e20d42c787d88023002c0018011024214dc2ad88d9137200ac07d845b02450026001800b016e002456b846d065e00042db812d0166120406080fb010a01a41fb80c680032adc0008ab88013000c00580b70b6e2764019800915b2120409540098016000c05b85b713b200cc2dd80990e16240c47882cd06a6035c004806f003f23541cb820b003d00ce05b806901e607cc0d981a90066035c070813e801320ec3a3835d0fa223b4130834700120d0a019c4ad0ab612e2004c7ef0fb216ec38488990e2222e4569839d034613a42508009019a0bca015c0e1016e034416e80fb0aa9009e00580b70b1a012c1738025815a0472010c05f015e037200bc3d701c5001620180b88007000c0b9815500160b3400281790d7e1c2c388892b0dba275c010817d0b4a073c2ba819f00ae16a43458b47002d0086001816f02e600140bc86bf0e22275c38588f1058a05540c1842d00420ea420187d10ba20d0405c83a28043000c0b9815502de00140bc82c50d7e1c2c38889d70e12008421687150c0623c40c180230266091c0b283e1086a0d04012837d021d00960a7877b06b5008e259800b041e010c2f185e500d215c423f807108e202d40f687190776040a002c00302aa002c166800502fa073c2dc870b12561b740cf80570b521a2c1d2822503f6005e0ad82e2800b0014005800302e616e43848953001a003e2c78164801b12cc08680b700220484007811f08e201040744005800605540b6849702de060c102822911da16e4169813d0e161c441f788b9004a24da001c5b90e16240c002899705ce003400580bf001600142dc870b0dba0d4c00b8839000620f200bc00d0b721c2c38889d7000a240c32589970f260464495802b00160b3423380f1040601640334013816e08cc02a83bc800b00342dc870b125600ac28b8005004e01f40098838800b003400285b90e16240c00580b7002e0b2c011807f0b8e0b9c01980690d1202ea019c45b001602dc019800f03e208cc1db81f88067002c1de8149077e0314517808101ca0562011c00d002e0b2c55e80050966002c05b853700ca28bc24680ff0046241c173813f028e07dc0f6806900e202ec0c981250969008e29b845b007607fc034808101c207da00bc00b000a16e43858903021a048429b85c708b6003c008c0b300d207cc0fb88c5076a11e4074400d8b721c2c36e890312561c240db800d0c960044022845f00c500462dc870b120600344cb864b002e0dd43b581b71256008c2dc870b120624ac325876b08ce265c08c81710e12226436e805900220272006c0170b721c2c0b8892b00561c244a9851700b60034098807f01ee00ca02dc00b000a010c25985b90e16240c05b806900b601fc2e382e708b601c40a3813b001e07c411983b70a69016e0058005008601a400b8171016e14dc0328a2f0076241c173813f028e07b4029c47100e1010e25980b7014206ac0b54017800a16e4385892b00561c444eb890300160b341a98043013e005c02d804f0ed6265c325811908ce03c4101820700ce0c8c08d805312e21f8c15a80a880cf216c5248a8280b316e43858903132e192c23381190ed624ac0158323023602a44b8404f8016043409085370b8e00ee22d800e80670c0401c40298292001c490808101f1004613f876b00fe16e438589030c96046449581af08ce0c0411e8645035a1c4c493870911321b7419c891f00221f7c42d80df005d004604b836916090036013843e800b001400582cd001a1dac4b28139006600ec3288b4302321c2c388892b1206275c4a5811b1176071c0788ad7067a0cec033400d8a2e003401381c2801b00140f081c300522af41008221000a16e438588f112062b8c495894b001a1fdc0e98010801b16e438588f112062b8c048800d12ea00f2014c00503c2002c08680b3006600a422d800f00d223140fb832f076a23fa006c5b914e61c54301871113ae1fd42bc8247036a0032022c76b0c9603d410440278806117c00582cd0b72005c56789d30e160c0c180802711e2240c33d87610b8e0f5c02782b30d4e18e402c836f0089001600281b70b721c2c3848715125623c4481889912a6180c4a5822103c202340e1840115c600a423380d503ca29d4100809500fe0c0411e81ad0c8a176c01883690736216204ac2210b8a0ce40a64029838616e4385890311e22b8c200892b12961c2400582cd0b8e2b3c12080e3041602543098911007900160058353008600144b2876b00160b342dc807f0e1624ac48186dd1296192c234846702810016005810d0086027c1a980b7002e016c007805508e200a40748004802f16e4385890308be005c2e3414181e2046c0fe885910b615fc595410d869207c408640178806117c00582cd0b722b3c4e9870b0416009c1eb801681eb119423184cd023603d40ae815b0c46102421e8525109104e642c800110b504c63eb858f104d004e00987ee825b211c000884882572c544134039875200e2032c5370116062a009c01300c9))) (q (ReplayFast.packedGroup 6 0x219a004c005000600041ed400580020034418884b14be003400480b7002200142ad88d901c200ac07d823303ee040c49080690a5a064a002c00b0012022c07f80b7002212cc286821f0092135c1ca839100c202ac015806900090036003800300020d4c425800d0902102441f845f02221af459287e4801b002c006800980022084425800100121fec41f84010fca0ac41618a8b090e19bc0094011800e000c000883f0022217400480150ff500460008003002202dc42e80090ff6005c4188019065e13940b182e70036015409f851503da07cc165810500a5006e005858b001602dc2598a2f03e208cc0438535018e0204028815880330004005800300121fec12382eb10ba00ac19280190ae204ec4de82e708b10066005802b064a02dc25988b10f2e07c40234017801600340084015806a212a008c001107e208442581350006001c000833f00120bac42e854b0ff60adc2008a0709c20d0418b80130d521c8c38d86df0cde189c4eb825f0936124c150829b037e06ec2cf84d107120fea004c00b0002000c00880090a1e028c35c803f002a007c07580ad011e20fa00ac0010016002401f8ac109e6002c0008003001200fc418882105de04d4560850f002206dc25985c9117e1ac44d887210e3615c42be857b026e19bc33a82d900da0b5431c864d03be033c043810700f500260008009107e000c0008011072e1c8435e87e51096120459240098002005456085e30002003c00a8ac1107e20c4425885d036e15f42bd80170cde1af406987e502e201b406a810900120a7a00bc003000e1c841178975057a281c09740158016003400081b7104204d44478001109620fc20087e501aa21742be857b002619bc35e86270542034c222823a8027000c003872100e50046001800b000214dc2a580fd10b9003e26f800b8002006c000800b10c615e4228400b8002000c4318579034a20fc4258011001e219c510882101ae1fec23a89e50dca1b9c48186f70b8e0984553800a801f0004431800f03490046001800110c606941ed800f8b6e003c0198112801f000454a400b801e002c513400f8006001c2338469038d002e24484870771001e000875e800705ec000c00b000613dc00080070396142c255813301b6028c00740078002000c27b8007002612ac00a8011157a16f438588f11206005c22f80190b8d005e0038011157a000400985bd0e26249c399870912a61c2c48188f1124a0054001800b01360f8401084010b0a009401c80bf03ae0b9c5544011800e1e4c1a9801500160b342de870b0e2623c448189270e66005c22f88d500221d8200bc00700021e4c00580b3002a000c04d800d002e125400387930dd60d4c00582cd002a16f4385890311e22b8c38989270e6603c4101840100061c244a9871113ae0f842c2850b0ff200bc2ba801d8d5229f200bc00b0006000400984ab09ee02dc29b804d024e135a00ac007006e000a009c00705d6000a003c0070016028c00080fd001f032c1ef80eb01c20e4400781c50251003e00580a3000203f406583df01d602dc03b800309ee040408540078006003c009800f013e001a009c50506e9003e00180010016010c0ea80790e1623c4481800f00260e5c22f8a99098a020a009c70912a61c2c48180010016010c05b8069002611fc038845b064a11c42e380e1005607b40528537046204fa009c951164d003e00582cd06a6003c3b0845f11a22354008c5c71532045400b400f800201a4027400984b60aaa003c00b016602dc06480bb018a049a000c003000213fc0b640018012000c00780890df2028c003840308be00440008ad68023000c27b800b0d72248c1e480ea800f0024001808901461be4007800b0022001c22d8325066a03840758129015a00b459c838312b5001e00580a3000613dc05b800701c203ac062823301a2004c02a80150b5e06e437784d8800f002c00184f7072a045c106802d0b5e12bc06383dd000d0046004800b006616dc089400f8012000c00580d7011100264378002800b050c03a40038006002c05b8005030605cc00484ab00ba16fc38487130e2a2264493860304c2003c0bc820f004e178c1d2891f0ae205f41a1816102ca01ac0848023003a00c416580e100c20dac07380c30175003e002817300ba16fc3848953001e002c059800502e605bc00180090956059406a8321073200340be83a5065e030406280fb012603bc0308069018e0e3411a4009800a05cc0c18003001605b402e85bf0e221c2445c889904520814476820f068e035c09981a103b60e7411380b109d10016002800302e2002c06b8792800b002401485bb0e26249c3998011013216ec38889d70e16240c00582cd000a0f944e38575023200f2002c5bb0e16240c00582cd0fc620f404c88d5000a0e5a014c029000600242dd8713124e1ccc384870b120623c44928abb004a140c21a84870072074c1d281d707e100e641e8ab904c206c425840258e66002c05b8825105e1f5c41383e115c6036401785470c7617240a982e7004a28f2014c353001216ec38889d70e16240c014803b007100f60ca80f0807716ec385890311e22b8c20082bd0e26249c3998261014e00f201cc22b10921a2c1d2826106e100a600582cd165e20d441e819509c2281c1f289c7005e046433e80bc800b001407140118b76) (q (ReplayFast.packedGroup 2 0xe3c13084e1140e178c16d832f0d3e0b740ef8521094a129c1bb84930865000e00280010006001c0058009107e003442582cd06a615241f289c7057a046407881fd040600442918521094a09842708a0708720ec2008c0050002002c00485490dba1bd42708a07005e0072006c001000a113a005c0050002) (ReplayFast.packedGroup 1 0x2002c00189d51095000e000800508aa0014004800b001e000400680b7109620fc20080b30a92000c39087230d7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h56 h58 h59 h61 h63 h64 h91 h100 h108 h112 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u112 (R u108 (R u100 Z2254 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2260 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2266 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2267 100) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4050,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u6 Z1069 6),(R u57 Z2067 57),Z3335⟩,⟨(R u71 (R Z314 u69 69) 71),(R Z1295 u58 58),(R u63 Z2394 63),Z3602⟩,⟨Z625,Z1496,(R u56 Z2654 56),Z3837⟩,⟨Z873,Z1687,(R u63 Z2820 63),(R Z3957 u106 106)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4087 u124 124),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1118 7),(R (R Z2140 u44 44) u58 58),Z3386⟩,⟨(R u65 Z399 65),(R (R u27 Z1348 27) u59 59),(R u57 Z2502 57),Z3661⟩,⟨(R u70 Z673 70),Z1519,(R Z2722 u61 61),Z3876⟩,⟨(R u27 Z907 27),(R Z1769 u36 36),(R u57 Z2926 57),(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4121 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u56 Z1172 56),Z2287,Z3488⟩,⟨Z443,Z1391,Z2548,Z3733⟩,⟨(R u71 Z727 71),(R u63 Z1549 63),Z2758,Z3912⟩,⟨Z957,Z1895,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4153,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1235 57),Z2336,Z3550⟩,⟨(R Z550 u44 44),(R Z1478 u125 125),Z2610,Z3780⟩,⟨(R u1 Z804 1),Z1634,Z2788,(R Z3934 u124 124)⟩,⟨Z1013,(R u70 Z1951 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4056,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1076 6),(R u57 Z2076 57),Z3351⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1319 u122 122),(R u63 Z2401 63),Z3616⟩,⟨(R u6 Z638 6),Z1502,Z2662,Z3858⟩,⟨Z882,Z1710,Z2844,Z3961⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4093,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1127 7),Z2181,Z3410⟩,⟨(R u65 Z409 65),(R u27 Z1379 27),Z2511,Z3689⟩,⟨Z682,Z1525,Z2729,Z3896⟩,⟨Z925,(R u100 Z1848 100),(R u121 Z2936 121),Z3984⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4127 u107 107),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1184,(R Z2302 u61 61),Z3498⟩,⟨(R Z472 u106 106),Z1412,Z2560,Z3745⟩,⟨Z735,Z1562,Z2762,(R Z3918 u106 106)⟩,⟨Z976,(R u6 Z1912 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4009 u124 124)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4160,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 Z1260 121),Z2348,Z3570⟩,⟨Z580,Z1482,(R Z2619 u59 59),Z3789⟩,⟨(R u65 Z824 65),Z1638,(R Z2801 u120 120),Z3941⟩,⟨(R Z1027 u5 5),(R u7 Z1967 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1093 70),(R u57 Z2083 57),Z3373⟩,⟨(R u71 (R u70 Z344 70) 71),(R u27 Z1327 27),(R u112 (R u108 Z2473 108) 112),Z3635⟩,⟨(R u6 Z647 6),Z1510,(R u100 Z2683 100),Z3862⟩,⟨Z892,(R u100 Z1722 100),(R u56 Z2860 56),Z3967⟩⟩,⟨⟨⟨Z88,(R Z4099 u124 124),Z88,Z88⟩,(R u71 Z1144 71),(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨Z425,(R u27 Z1383 27),(R u121 Z2523 121),Z3708⟩,⟨(R u7 Z695 7),(R u27 Z1535 27),(R Z2748 u125 125),Z3902⟩,⟨(R Z945 u91 91),(R Z1874 u5 5),(R u121 Z2943 121),(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4134,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2323 u125 125),Z3517⟩,⟨(R u27 Z480 27),Z1439,(R Z2567 u58 58),Z3752⟩,⟨(R Z761 u48 48),(R (R Z1585 u91 91) u127 127),(R u56 Z2767 56),Z3922⟩,⟨Z992,(R u6 Z1920 6),Z3199,(R Z4015 u76 76)⟩⟩,⟨⟨(R u71 Z302 71),Z1271,(R u112 Z2357 112),Z3578⟩,⟨(R Z604 u5 5),Z1486,Z2644,Z3823⟩,⟨Z849,(R u1 Z1649 1),Z2806,Z3945⟩,⟨Z1045,(R u7 Z1977 7),Z3318,(R Z4038 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4081,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1103 70),Z2124,Z3380⟩,⟨(R u1 Z373 1),(R (R u27 Z1344 27) u59 59),(R u57 Z2493 57),Z3642⟩,⟨(R u6 Z653 6),Z1514,Z2704,Z3868⟩,⟨(R u27 Z900 27),Z1746,(R (R u56 Z2881 56) u64 64),(R Z3973 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4116 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1155 71),Z2278,Z3446⟩,⟨Z434,Z1387,(R u121 Z2531 121),Z3716⟩,⟨(R u7 Z703 7),(R u63 (R u27 Z1541 27) 63),(R u56 Z2754 56),Z3906⟩,⟨Z952,Z1884,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4147,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2328 u125 125),Z3524⟩,⟨(R u27 Z493 27),(R Z1453 u61 61),(R Z2591 u122 122),Z3773⟩,⟨(R u1 Z795 1),(R Z1612 u64 64),Z2784,Z3928⟩,⟨Z1001,(R u6 Z1925 6),(R (R Z3207 u122 122) u125 125),(R (R Z4021 u76 76) u106 106)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1291 u58 58),Z2365,Z3593⟩,⟨Z613,Z1491,(R u56 Z2648 56),Z3829⟩,⟨Z860,(R u1 Z1659 1),(R u63 (R u56 Z2811 56) 63),Z3951⟩,⟨Z1057,(R u56 Z2014 56),Z3326,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4052 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1071 6),(R u57 Z2070 57),Z3337⟩,⟨Z315,Z1309,(R u63 Z2396 63),Z3613⟩,⟨(R Z627 u69 69),Z1497,Z2656,Z3839⟩,⟨Z875,Z1693,(R u63 Z2821 63),(R Z3958 u106 106)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4088,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),(R (R Z2141 u44 44) u58 58),Z3388⟩,⟨(R u65 Z402 65),Z1375,(R u57 Z2503 57),Z3663⟩,⟨(R u70 Z676 70),Z1520,(R Z2724 u61 61),Z3877⟩,⟨(R u27 Z913 27),(R u100 Z1775 100),(R u57 Z2927 57),(R Z3980 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4123 u107 107),Z141,Z141⟩,(R u56 Z1176 56),(R Z2297 u61 61),Z3489⟩,⟨Z453,Z1393,Z2551,Z3735⟩,⟨(R u71 Z729 71),(R u63 Z1550 63),Z2759,Z3913⟩,⟨Z963,(R Z1900 u69 69),Z3158,Z4004⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4155 u124 124),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 Z1249 121),Z2337,Z3563⟩,⟨(R Z551 u44 44),(R Z1479 u125 125),(R Z2615 u59 59),Z3784⟩,⟨(R u1 Z806 1),Z1635,Z2796,Z3935⟩,⟨Z1019,Z1952,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1077 6),(R u57 Z2078 57),Z3352⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1320 u122 122),(R Z2404 u48 48),Z3619⟩,⟨(R u6 Z641 6),Z1505,(R u56 Z2665 56),Z3859⟩,⟨Z884,(R Z1715 u36 36),Z2845,Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4095,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1129 7),Z2183,Z3415⟩,⟨Z417,(R u27 Z1380 27),(R u121 Z2516 121),Z3690⟩,⟨(R u7 Z688 7),Z1526,Z2730,Z3897⟩,⟨Z928,Z1852,(R u121 Z2937 121),Z3988⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z4129 u107 107) u124 124),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1194,Z2311,Z3501⟩,⟨Z474,(R (R (R Z1426 u76 76) u91 91) u124 124),(R Z2562 u58 58),Z3746⟩,⟨Z739,Z1563,(R u56 Z2764 56),(R Z3919 u107 107)⟩,⟨Z977,(R u6 Z1914 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4010 u124 124)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4165 u124 124),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 Z1261 121),(R Z2351 u48 48),Z3572⟩,⟨Z599,Z1483,Z2641,Z3803⟩,⟨Z840,Z1640,(R Z2802 u120 120),Z3942⟩,⟨(R Z1029 u5 5),(R u7 Z1968 7),(R u112 Z3306 112),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4077,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1099 70),(R u121 Z2107 121),Z3375⟩,⟨(R u71 (R u70 Z345 70) 71),(R u27 Z1333 27),(R u112 Z2485 112),Z3637⟩,⟨(R u6 Z648 6),Z1511,(R u100 Z2689 100),Z3863⟩,⟨Z894,Z1725,(R u56 Z2863 56),Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4100,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1150 71),(R (R Z2194 u44 44) u59 59),Z3441⟩,⟨Z428,(R u27 Z1384 27),(R u121 Z2525 121),Z3710⟩,⟨(R u7 Z697 7),(R u63 Z1538 63),(R Z2751 u125 125),(R Z3903 u76 76)⟩,⟨(R Z948 u91 91),(R Z1875 u5 5),(R u121 Z2944 121),(R Z3994 u106 106)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4135,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1223 57),(R Z2325 u125 125),Z3519⟩,⟨Z481,Z1440,Z2573,Z3756⟩,⟨(R Z763 u48 48),Z1587,(R u56 Z2768 56),Z3925⟩,⟨Z998,(R u6 Z1921 6),Z3204,(R Z4016 u76 76)⟩⟩,⟨⟨(R u71 Z303 71),Z1274,(R u112 Z2358 112),Z3579⟩,⟨Z609,Z1487,Z2645,Z3826⟩,⟨Z854,(R u1 Z1650 1),(R u56 Z2807 56),Z3946⟩,⟨Z1048,(R u7 Z1978 7),Z3319,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4083,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1105,Z2126,Z3382⟩,⟨(R u1 Z379 1),(R (R u27 Z1345 27) u59 59),(R u57 Z2496 57),Z3644⟩,⟨(R u70 Z664 70),Z1516,Z2707,Z3873⟩,⟨Z902,Z1760,(R (R u56 Z2883 56) u64 64),(R Z3974 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4117 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1156 71),Z2280,Z3469⟩,⟨Z437,Z1388,(R u121 Z2532 121),Z3718⟩,⟨(R u7 Z704 7),(R u63 Z1543 63),(R u56 Z2755 56),Z3907⟩,⟨Z953,Z1886,(R (R (R Z3074 u58 58) u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4148,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 (R u27 Z1231 27) 57),Z2329,Z3543⟩,⟨(R (R (R Z524 u76 76) u91 91) u107 107),(R Z1454 u61 61),(R Z2592 u122 122),Z3775⟩,⟨(R u1 Z798 1),(R Z1613 u64 64),Z2785,Z3929⟩,⟨Z1002,(R u70 Z1938 70),(R Z3208 u125 125),(R (R Z4022 u76 76) u107 107)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1292 u58 58),(R u112 Z2369 112),Z3596⟩,⟨Z616,Z1492,Z2649,Z3830⟩,⟨Z863,(R u65 Z1673 65),(R u63 (R u56 Z2814 56) 63),Z3952⟩,⟨(R u6 Z1063 6),(R (R Z2033 u36 36) u48 48),Z3328,(R Z4045 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4053 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1073 6),(R u57 Z2072 57),Z3339⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1317 u122 122),(R u63 Z2398 63),Z3614⟩,⟨(R Z628 u69 69),Z1499,(R u56 Z2658 56),Z3841⟩,⟨Z876,Z1699,(R u63 Z2823 63),(R Z3959 u107 107)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4091 u106 106),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1124 7),(R Z2142 u58 58),Z3390⟩,⟨(R u65 Z403 65),(R u27 Z1376 27),(R u57 Z2505 57),Z3668⟩,⟨(R u70 Z677 70),Z1522,(R Z2725 u61 61),Z3879⟩,⟨(R u27 Z916 27),(R u100 Z1778 100),(R u57 Z2928 57),Z3981⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4125 u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u56 Z1178 56),(R Z2299 u61 61),Z3491⟩,⟨(R (R Z469 u76 76) u106 106),Z1394,Z2553,Z3737⟩,⟨(R u71 Z730 71),(R u63 (R u27 Z1552 27) 63),Z2760,Z3914⟩,⟨Z973,(R Z1901 u69 69),Z3178,Z4005⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4156,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1251 121),Z2339,Z3564⟩,⟨(R Z552 u44 44),(R Z1480 u125 125),(R Z2616 u59 59),Z3786⟩,⟨(R u1 Z808 1),Z1636,Z2797,Z3936⟩,⟨Z1022,Z1958,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z4029 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1089 70),(R u57 Z2080 57),Z3353⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1321 u122 122),(R u112 Z2410 112),Z3620⟩,⟨(R u6 Z642 6),Z1508,(R u100 Z2676 100),Z3860⟩,⟨Z886,(R Z1716 u36 36),(R (R Z2856 u120 120) u127 127),Z3965⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4096,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1130 7),Z2188,Z3417⟩,⟨Z421,(R u27 Z1381 27),(R u121 Z2519 121),Z3696⟩,⟨(R u7 Z691 7),Z1531,Z2736,Z3900⟩,⟨Z931,Z1860,(R u121 Z2938 121),Z3989⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4130 u107 107),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1200,Z2317,Z3505⟩,⟨(R u27 Z477 27),Z1428,(R Z2563 u58 58),Z3749⟩,⟨Z745,(R (R Z1582 u91 91) u127 127),(R u56 Z2765 56),(R Z3920 u107 107)⟩,⟨Z983,(R u6 Z1915 6),(R (R Z3183 u58 58) u61 61),Z4011⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1263 u91 91),(R Z2352 u48 48),Z3574⟩,⟨(R Z601 u5 5),Z1484,Z2642,Z3805⟩,⟨Z845,(R u1 Z1644 1),(R Z2803 u120 120),(R Z3943 u76 76)⟩,⟨Z1039,(R u7 Z1973 7),(R (R (R Z3312 u120 120) u124 124) u127 127),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4079 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1100 70),(R u121 Z2109 121),Z3376⟩,⟨Z368,(R u27 Z1334 27),Z2488,Z3639⟩,⟨(R u6 Z650 6),Z1512,(R (R Z2695 u120 120) u124 124),Z3864⟩,⟨Z896,(R u100 Z1731 100),(R u56 Z2866 56),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4113 u106 106) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1152 71),(R (R Z2195 u44 44) u59 59),Z3443⟩,⟨Z431,(R u27 Z1385 27),(R u121 Z2528 121),Z3713⟩,⟨(R u7 Z700 7),(R u27 Z1539 27),(R Z2752 u125 125),(R Z3904 u76 76)⟩,⟨(R Z949 u91 91),Z1881,(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4137 u124 124),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1225 57),(R Z2326 u125 125),Z3521⟩,⟨(R u27 Z484 27),(R Z1450 u61 61),(R Z2588 u122 122),Z3757⟩,⟨(R u112 Z775 112),(R Z1609 u64 64),Z2770,Z3926⟩,⟨Z999,(R u6 Z1923 6),(R (R Z3205 u122 122) u125 125),(R Z4018 u76 76)⟩⟩,⟨⟨(R u71 Z308 71),Z1277,(R u112 Z2359 112),Z3589⟩,⟨Z610,Z1488,Z2646,Z3827⟩,⟨Z856,(R u1 Z1653 1),(R u63 (R u56 Z2808 56) 63),Z3947⟩,⟨(R Z1051 u69 69),(R u71 Z2000 71),Z3320,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1113 7),Z2135,Z3384⟩,⟨(R u1 Z386 1),(R (R u27 Z1346 27) u59 59),(R u57 Z2497 57),Z3645⟩,⟨(R u70 Z667 70),Z1517,Z2712,Z3874⟩,⟨(R u27 Z903 27),Z1763,(R (R u56 Z2884 56) u64 64),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4118 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1163,Z2281,Z3470⟩,⟨Z440,Z1389,Z2541,Z3719⟩,⟨(R u7 Z706 7),(R u63 Z1544 63),(R u56 Z2756 56),Z3908⟩,⟨Z954,Z1890,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4001⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4150 u124 124),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u27 Z1232 27) 57),Z2334,Z3546⟩,⟨(R (R (R Z525 u76 76) u91 91) u107 107),(R Z1476 u125 125),(R Z2593 u122 122),Z3776⟩,⟨(R u1 Z800 1),Z1628,Z2786,Z3930⟩,⟨Z1003,(R u70 Z1941 70),(R (R Z3209 u122 122) u125 125),(R Z4023 u76 76)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1293 u58 58),(R u112 Z2371 112),Z3598⟩,⟨Z618,Z1493,Z2651,Z3833⟩,⟨Z866,(R u65 Z1676 65),(R u63 (R u56 Z2815 56) 63),Z3953⟩,⟨(R u6 Z1065 6),(R u112 (R u100 Z2048 100) 112),Z3331,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4054,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1074 6),(R u57 Z2074 57),Z3341⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1318 u122 122),(R u63 Z2399 63),Z3615⟩,⟨Z633,Z1500,(R u56 Z2660 56),Z3854⟩,⟨Z880,Z1701,(R u63 Z2824 63),(R Z3960 u107 107)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4092 u107 107),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1126 7),(R (R Z2143 u44 44) u58 58),Z3408⟩,⟨(R u65 Z408 65),(R u27 Z1378 27),(R u57 Z2506 57),Z3670⟩,⟨(R u70 Z679 70),Z1523,(R Z2726 u61 61),Z3881⟩,⟨Z921,(R Z1798 u107 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4126 u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u56 Z1181 56),(R Z2301 u61 61),Z3495⟩,⟨(R (R Z471 u76 76) u106 106),Z1395,Z2557,Z3743⟩,⟨(R u71 Z732 71),(R u63 (R u27 Z1553 27) 63),Z2761,(R Z3917 u106 106)⟩,⟨Z975,Z1905,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4006⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4159 u124 124),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1252 121),Z2346,Z3566⟩,⟨(R Z553 u44 44),Z1481,(R Z2618 u59 59),Z3787⟩,⟨(R u1 Z811 1),Z1637,(R Z2800 u120 120),Z3940⟩,⟨(R Z1025 u5 5),(R u7 Z1965 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4060 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1091 70),(R u57 Z2081 57),Z3372⟩,⟨(R u71 (R u70 Z343 70) 71),(R u27 Z1323 27),(R u112 Z2412 112),Z3633⟩,⟨(R u6 Z644 6),Z1509,Z2677,Z3861⟩,⟨Z889,(R u100 Z1720 100),(R (R Z2857 u120 120) u127 127),Z3966⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4097,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1132,(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨Z424,(R u27 Z1382 27),(R u121 Z2522 121),Z3707⟩,⟨(R u7 Z694 7),Z1534,(R Z2747 u125 125),Z3901⟩,⟨Z937,Z1866,(R u121 Z2942 121),Z3990⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4133,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1216,Z2320,Z3512⟩,⟨Z478,Z1430,(R Z2565 u58 58),Z3750⟩,⟨Z751,(R (R Z1583 u91 91) u127 127),(R u56 Z2766 56),Z3921⟩,⟨Z990,(R u6 Z1918 6),Z3198,Z4012⟩⟩,⟨⟨(R u71 Z301 71),Z1269,(R Z2353 u48 48),Z3575⟩,⟨(R Z602 u5 5),Z1485,Z2643,Z3806⟩,⟨Z847,(R u1 Z1647 1),(R Z2805 u120 120),(R Z3944 u76 76)⟩,⟨Z1043,(R u7 Z1976 7),Z3317,(R Z4037 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4080 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1102 70),Z2122,Z3378⟩,⟨(R u1 Z370 1),(R u27 Z1336 27),(R u57 Z2490 57),Z3641⟩,⟨(R u6 Z651 6),Z1513,Z2700,Z3866⟩,⟨Z898,(R Z1744 u106 106),(R (R u56 Z2880 56) u64 64),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4114 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1153 71),Z2276,Z3445⟩,⟨Z433,Z1386,(R u121 Z2529 121),Z3715⟩,⟨(R u7 Z701 7),(R u27 Z1540 27),Z2753,Z3905⟩,⟨Z951,Z1883,(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4138,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1226 57),(R Z2327 u125 125),Z3522⟩,⟨(R u27 Z490 27),(R Z1451 u61 61),(R Z2589 u122 122),Z3763⟩,⟨(R u112 Z781 112),(R Z1610 u64 64),Z2771,Z3927⟩,⟨Z1000,(R u6 Z1924 6),(R (R Z3206 u122 122) u125 125),(R Z4019 u76 76)⟩⟩,⟨⟨(R u71 Z309 71),Z1286,Z2363,Z3591⟩,⟨Z612,Z1490,Z2647,Z3828⟩,⟨Z858,(R u1 Z1656 1),(R u56 Z2809 56),Z3948⟩,⟨(R Z1053 u69 69),Z2011,Z3321,Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,(R u7 Z1116 7),(R (R Z2138 u44 44) u58 58),Z3385⟩,⟨Z391,(R (R u27 Z1347 27) u59 59),(R u57 Z2499 57),Z3651⟩,⟨(R u70 Z668 70),Z1518,(R Z2721 u61 61),Z3875⟩,⟨Z905,(R Z1768 u36 36),(R (R u56 Z2885 56) u64 64),Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4120 u106 106) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u56 Z1170 56),Z2283,Z3472⟩,⟨Z442,Z1390,Z2545,Z3722⟩,⟨(R u71 Z726 71),(R u63 (R u27 Z1547 27) 63),(R u56 Z2757 56),Z3911⟩,⟨Z956,Z1892,(R (R (R Z3076 u44 44) u58 58) u59 59),Z4002⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4151,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1234 57),Z2335,Z3547⟩,⟨Z538,(R Z1477 u125 125),Z2594,Z3778⟩,⟨(R u1 Z802 1),Z1629,Z2787,(R Z3933 u124 124)⟩,⟨Z1004,(R u70 Z1950 70),(R u63 Z3231 63),(R Z4025 u76 76)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1294 u58 58),Z2382,Z3599⟩,⟨Z622,Z1494,(R u56 Z2652 56),Z3835⟩,⟨Z868,(R u65 Z1682 65),(R u63 Z2817 63),Z3954⟩,⟨(R u6 Z1067 6),Z2064,Z3333,Z4049⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
