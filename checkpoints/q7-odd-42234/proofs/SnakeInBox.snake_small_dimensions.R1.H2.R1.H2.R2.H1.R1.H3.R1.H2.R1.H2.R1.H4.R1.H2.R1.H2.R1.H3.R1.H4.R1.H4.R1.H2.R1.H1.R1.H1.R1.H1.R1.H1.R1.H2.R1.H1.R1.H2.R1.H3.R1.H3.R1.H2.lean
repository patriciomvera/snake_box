import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277079) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 12483436602) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913260) (lf 1024085)) (node (node (lf 385055) (lf 3375425) (lf 385055) (lf 385055)) (node (lf 1333088032240467976) (lf 139650191573046) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 55531042086981) (lf 61029808365607)) (node (node (lf 47830836387863) (lf 3408231) (lf 47830836387863) (lf 47830836387863)) (lf 11879702699) (lf 8560262142083443769540) (lf 8523735087)) (node (node (lf 981886983952621714) (lf 12080021509) (lf 981886983952621714) (lf 981886983952621714)) (lf 101167352037526) (lf 1745043) (lf 1720444884832075870))) (node (node (node (lf 1089541) (lf 3522851) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 16912621692) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 8523603999)) (node (node (lf 270353) (lf 3162439) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 138551887888456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670170696942895236) (lf 1071984270166769830)) (node (node (lf 118209782145171) (lf 3506545) (lf 118209782145171) (lf 118209782145171)) (lf 3288703017) (lf 7315497035) (lf 202317522370640)) (node (node (lf 12684894365) (lf 15435874309) (lf 12684894365) (lf 12684894365)) (lf 1116994424628641944) (lf 52232641372183) (lf 17249059068))) (node (node (node (lf 1368199) (lf 3522857) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 98967321215016) (lf 56627600613411) (lf 56627600613411)) (lf 1144019320927797406) (lf 1144036915530023070)) (node (node (lf 10403094675) (lf 3424597) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 126458467762266) (lf 3288703019) (lf 3288703019)) (lf 118210990497987) (lf 1117020815994978472)) (node (node (lf 119307280507029) (lf 3162491) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 5436465223) (lf 141303956185305)) (node (node (lf 10805829783) (lf 12080701492) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 999917878962077846) (lf 3514795))) (node (node (node (lf 368669) (lf 3408183) (lf 368669) (lf 368669)) (node (lf 127005875314855) (lf 117659824472116) (lf 127005875314855) (lf 127005875314855)) (lf 6644359235) (lf 55531981545509)) (node (node (lf 83418980840616371454885892) (lf 3375457) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 15906250925) (lf 1477220814650114056) (lf 68726792429645)) (node (node (lf 50031738740763) (lf 3441023) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 16040845519) (lf 13946306041455445753914)) (node (node (lf 270361) (lf 15436144742) (lf 270361) (lf 270361)) (lf 4094074925) (lf 8255168603) (lf 3244303)))) (node (node (node (node (lf 548899) (lf 3473689) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 14228267092) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 8389304397)) (node (node (lf 1302673) (lf 3506497) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 119859250413626) (lf 92919941079177) (lf 92919941079177)) (lf 112713432342723) (lf 1612349146651181094)) (node (node (lf 47832446984211) (lf 3539303) (lf 47832446984211) (lf 47832446984211)) (lf 11745452199) (lf 8560262142083443769480) (lf 17114718439)) (node (node (lf 4093878299) (lf 12482723845) (lf 4093878299) (lf 4093878299)) (lf 101717107974297) (lf 1794243) (lf 1720444884026638398))) (node (node (node (lf 565253) (lf 3309861) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 98966247473176) (lf 125906229436579) (lf 125906229436579)) (lf 96114251522628260181950494) (lf 69825364451407)) (node (node (lf 1319057) (lf 3375433) (lf 1319057) (lf 1319057)) (node (lf 32438747504683) (lf 125358553464916) (lf 32438747504683) (lf 32438747504683)) (lf 56629748359235) (lf 128108608659625)) (node (node (lf 7896026202252887867526) (lf 3424627) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 97318457409680) (lf 630853) (lf 202317522141232)) (node (node (lf 2214846491) (lf 16912449541) (lf 2214846491) (lf 2214846491)) (lf 67624059232299) (lf 188022327394326) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 3260715) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724199971) (lf 116559507521576) (lf 30239724199971) (lf 30239724199971)) (lf 4094042145) (lf 6376005665)) (node (node (lf 1269907) (lf 3359063) (lf 1269907) (lf 1269907)) (node (lf 4094042157) (lf 126459138850916) (lf 4094042157) (lf 4094042157)) (lf 127008023060679) (lf 16040681643)) (node (node (lf 119309428007061) (lf 3277179) (lf 119309428007061) (lf 119309428007061)) (lf 1387137825643986964) (lf 6375989319) (lf 140754200363224)) (node (node (lf 12819095707) (lf 12483354682) (lf 12819095707) (lf 12819095707)) (lf 103366643761306) (lf 136903762043081) (lf 3211529))) (node (node (node (lf 1417361) (lf 3522871) (lf 1417361) (lf 1417361)) (node (lf 127005875364007) (lf 136351522422836) (lf 127005875364007) (lf 127005875364007)) (lf 1614019) (lf 1603336999258325028)) (node (node (lf 99516339658901) (lf 3490145) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 128106595147973) (lf 15906676941)) (node (node (lf 10404369013426501156891) (lf 57349) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307581975) (lf 663631) (lf 1711436586065690684)) (node (node (lf 88521156264080) (lf 16912539772) (lf 88521156264080) (lf 88521156264080)) (lf 8389107741) (lf 14967070875) (lf 3358995)))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 14630920282) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 6376087639)) (node (node (lf 1433735) (lf 3424579) (lf 1433735) (lf 1433735)) (node (lf 128104447402121) (lf 138550948364346) (lf 128104447402121) (lf 128104447402121)) (lf 125907840311491) (lf 131407277777095)) (node (node (lf 84023517546408279781031942) (lf 3285391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452263) (lf 13893214411) (lf 17114718383)) (node (node (lf 270365) (lf 14227767301) (lf 270365) (lf 270365)) (lf 136901614297241) (lf 5704818709) (lf 141304358756543))) (node (node (node (lf 1613957) (lf 3227943) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 140202699612375)) (node (node (lf 1543675923) (lf 3490121) (lf 1543675923) (lf 1543675923)) (node (lf 11611234467) (lf 139652204838996) (lf 11611234467) (lf 11611234467)) (lf 47834057990211) (lf 136904835899593)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 13758980293) (lf 811059)) (node (node (lf 2080595991) (lf 1187847) (lf 2080595991) (lf 2080595991)) (lf 94902964506261946789871642) (lf 14564384967) (lf 3260675))) (node (node (node (lf 6198790635083801870468) (lf 3522863) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88858040197222780681601030) (lf 126455112319016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441185969645944864) (lf 6778806339)) (node (node (lf 46731190509587) (lf 3490135) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 136354877866086) (lf 7315365933) (lf 7315365933)) (lf 7896134315035445444742) (lf 15839346858)) (node (node (lf 7969822186296669536392) (lf 3391869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 14027448519) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 14228185172) (lf 14966841503) (lf 14966841503)) (lf 4094124077) (lf 119311307448473) (lf 3178765))) (node (node (node (lf 1679493) (lf 3473723) (lf 1679493) (lf 1679493)) (node (lf 8486322024707362447494) (lf 109963377180726) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1613893) (lf 128108474179749)) (node (node (lf 6641530511650192507012) (lf 3309923) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449485359) (lf 128106595147913) (lf 139104127590605)) (node (node (lf 120409073885339) (lf 139269) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973036613654) (lf 663625) (lf 17181941948)) (node (node (lf 3422855203) (lf 10201735192) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 745549) (lf 3522835)))) (node (node (node (node (lf 1335443) (lf 3522847) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 15436226662) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 6376054863)) (node (node (lf 1695919) (lf 3195205) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 119860189937736) (lf 128105521225897) (lf 128105521225897)) (lf 125908377215173) (lf 130857454854342)) (node (node (lf 118208171548823) (lf 3408241) (lf 118208171548823) (lf 118208171548823)) (lf 3288719401) (lf 14698537163) (lf 7449976913)) (node (node (lf 10805813403) (lf 14630469637) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 14295802005) (lf 140754602934462))) (node (node (node (lf 319495) (lf 3408169) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 126454038577176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 860289795624386718) (lf 140202699579551)) (node (node (lf 3422740499) (lf 3293515) (lf 3422740499) (lf 3422740499)) (node (lf 12550791339) (lf 136353804124246) (lf 12550791339) (lf 12550791339)) (lf 98530627489893313900199942) (lf 1117020816129425608)) (node (node (lf 1261025489527685140) (lf 3449251) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3959840803) (lf 15906480325) (lf 3080313)) (node (node (lf 6375596055) (lf 10201653272) (lf 6375596055) (lf 6375596055)) (lf 94905178115550791936065562) (lf 14967038151) (lf 3350935))) (node (node (node (lf 368657) (lf 3473717) (lf 368657) (lf 368657)) (node (lf 100616656707747) (lf 100067638165556) (lf 100616656707747) (lf 100616656707747)) (lf 4765294659) (lf 13060754226330580041762)) (node (node (lf 46732801155093) (lf 3195229) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 139654620758136) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 7315693645)) (node (node (lf 32437673631771) (lf 3539325) (lf 32437673631771) (lf 32437673631771)) (lf 103366442524820) (lf 14966972619) (lf 8389615675)) (node (node (lf 2214846489) (lf 14630838362) (lf 2214846489) (lf 2214846489)) (lf 33539064504349) (lf 977398781112287384) (lf 3293453))) (node (node (node (lf 918828892453732484) (lf 3162431) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663433) (lf 125356540198966) (lf 26940786663433) (lf 26940786663433)) (lf 55531042021443) (lf 127558718357668)) (node (node (lf 1237015) (lf 3457381) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 128106595131529) (lf 8523735143)) (node (node (lf 120409073868947) (lf 10200743941) (lf 120409073868947) (lf 120409073868947)) (lf 101717107859607) (lf 114912656949392) (lf 69827243663455)) (node (node (lf 3422904355) (lf 12080783412) (lf 3422904355) (lf 3422904355)) (lf 139100906021021) (lf 6107602973) (lf 3277077))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 13422362641) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913244) (lf 696349)) (node (node (lf 647199) (lf 3408193) (lf 647199) (lf 647199)) (node (lf 1333091880732508168) (lf 109963645616186) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 97926090784102505085681668) (lf 56631493189671)) (node (node (lf 47832447000599) (lf 3424615) (lf 47832447000599) (lf 47832447000599)) (lf 11879702695) (lf 7969930299079227113608) (lf 69826438291535)) (node (node (lf 1286173) (lf 12080685108) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 1794263) (lf 1720444884832075838))) (node (node (node (lf 73733) (lf 3178789) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 17046683665) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 52232909938767)) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 139651399532616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670172895966150788) (lf 130857387475110)) (node (node (lf 118209782210711) (lf 3539313) (lf 118209782210711) (lf 118209782210711)) (lf 401453) (lf 5436448837) (lf 202317522370608)) (node (node (lf 12684861589) (lf 15436128358) (lf 12684861589) (lf 12684861589)) (lf 1116994424494424216) (lf 188022797295686) (lf 17249059064))) (node (node (node (lf 1630343) (lf 3162411) (lf 1630343) (lf 1630343)) (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (lf 4228358193) (lf 1144036915261587614)) (node (node (lf 1220755) (lf 3473749) (lf 1220755) (lf 1220755)) (node (lf 3020251173) (lf 136354072559706) (lf 3020251173) (lf 3020251173)) (lf 127007083520195) (lf 16040960203)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (lf 33538661720085) (lf 6376005711) (lf 141303956185273)) (node (node (lf 12819112095) (lf 12214255623) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 119311441764553) (lf 3547567))) (node (node (node (lf 630829) (lf 3424567) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 119858847760436) (lf 100617059360931) (lf 100617059360931)) (lf 11880144576919061954627) (lf 59930162274341)) (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (lf 12684992677) (lf 1477224663142154248) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 3473791) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680295) (lf 8781650092566125297862) (lf 2072701)) (node (node (lf 88521357631641) (lf 16643981319) (lf 88521357631641) (lf 88521357631641)) (lf 4094074909) (lf 6376087579) (lf 3260687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 14362001425) (lf 55528088969251) (lf 55528088969251)) (lf 4228341815) (lf 8389304349)) (node (node (lf 1433745) (lf 3522881) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 125356808634426) (lf 128104447402149) (lf 128104447402149)) (lf 117111478853827) (lf 13208364209366475784230)) (node (node (lf 47832447049751) (lf 3309933) (lf 47832447049751) (lf 47832447049751)) (lf 12819226795) (lf 8560262142083443753096) (lf 16040911055)) (node (node (lf 237595) (lf 12483338298) (lf 237595) (lf 237595)) (lf 136901614297269) (lf 1794195) (lf 14093884496544365527102))) (node (node (node (lf 1122437) (lf 3326245) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 100065759117336) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309487) (lf 69825364451359)) (node (node (lf 1450129) (lf 3408201) (lf 1450129) (lf 1450129)) (node (lf 1342097980676988962) (lf 126458065109076) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 47834058006599) (lf 136904835915977)) (node (node (lf 7896026205551489900678) (lf 3473779) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691421747) (lf 7315497029) (lf 202317387923504)) (node (node (lf 2214846487) (lf 16912523388) (lf 2214846487) (lf 2214846487)) (lf 34638576115739) (lf 1540282755446259734) (lf 3195139))) (node (node (node (lf 79791760533807327459983364) (lf 3309867) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003266595) (lf 117659019165736) (lf 56628003266595) (lf 56628003266595)) (lf 1441185969645944864) (lf 663585)) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 136354743648356) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 15973843146)) (node (node (lf 6789122479188201341064) (lf 3309947) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464594523139899412) (lf 7449731143) (lf 140754200363192)) (node (node (lf 14966579355) (lf 13422362631) (lf 14966579355) (lf 14966579355)) (lf 104466155389082) (lf 119311441666201) (lf 3227913))) (node (node (node (lf 1679505) (lf 3359035) (lf 1679505) (lf 1679505)) (node (lf 6715398561535624495238) (lf 138550545711156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624729795) (lf 1603340847750348836)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (lf 3288719403) (lf 128107132035271) (lf 15906676909)) (node (node (lf 102815008792731) (lf 1105925) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973036711974) (lf 5436448841) (lf 141304224653501)) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 14698504347) (lf 3391763)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 15301640209) (lf 29140078370853) (lf 29140078370853)) (lf 4228309039) (lf 6376087631)) (node (node (lf 1695879) (lf 3457347) (lf 1695879) (lf 1695879)) (node (lf 101716168319113) (lf 139650460008506) (lf 101716168319113) (lf 101716168319113)) (lf 125908377182403) (lf 131407277777063)) (node (node (lf 87421443301523) (lf 3309935) (lf 87421443301523) (lf 87421443301523)) (lf 16040583343) (lf 13758980291) (lf 140203773452495)) (node (node (lf 4093878293) (lf 14228168788) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 186922681532436) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3260711) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 117657945423896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866527) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3539273) (lf 1812111379) (lf 1812111379)) (node (lf 12550774955) (lf 119861129461846) (lf 12550774955) (lf 12550774955)) (lf 56630151012419) (lf 136904835899561)) (node (node (lf 13745439023113) (lf 3375481) (lf 13745439023113) (lf 13745439023113)) (lf 3959873587) (lf 15906480331) (lf 203417839222834)) (node (node (lf 4228112411) (lf 1105937) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550665770) (lf 14564384919) (lf 3285391))) (node (node (node (lf 7379382255801213173892) (lf 3375413) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811084653856798556166) (lf 136350717116456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 175926021586976) (lf 6778806307)) (node (node (lf 46732801122323) (lf 3539287) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651620) (lf 138553901154406) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8486430125394151096454) (lf 15973564586)) (node (node (lf 7969822190145161576584) (lf 3416479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973625493) (lf 14966989007) (lf 1153058409375531192)) (node (node (lf 8191210140627843104918) (lf 14362001415) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124061) (lf 136903762026649) (lf 3195149))) (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (node (lf 8486322024707295297670) (lf 116560447045686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734143692867) (lf 130307497435301)) (node (node (lf 7822122132367603810436) (lf 3375461) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3154468903) (lf 128107132035269) (lf 139104127590573)) (node (node (lf 102815008776339) (lf 1187845) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579116744491030) (lf 114912858317001) (lf 16980476092)) (node (node (lf 6644080675) (lf 11274616849) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 1024091) (lf 3178773)))) (node (node (node (node (lf 1597587) (lf 3359011) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 16643981329) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341855) (lf 8523604055)) (node (node (lf 927837191354318982) (lf 3227973) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 125357748158536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377247941) (lf 130857454854310)) (node (node (lf 118209782161559) (lf 3441009) (lf 118209782161559) (lf 118209782161559)) (lf 3288719401) (lf 14698504387) (lf 7449976881)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 833265998702641304) (lf 119311307415701) (lf 140203706269886))) (node (node (node (lf 581639) (lf 3424553) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 1144019321196298414) (lf 1144036915530088654)) (node (node (lf 3422773267) (lf 3342667) (lf 3422773267) (lf 3422773267)) (node (lf 12550758563) (lf 138552827412566) (lf 12550758563) (lf 12550758563)) (lf 98531217785703672605851654) (lf 1117020816129425576)) (node (node (lf 1261021641035644936) (lf 3473785) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959840787) (lf 1062963875027697860) (lf 3080313)) (node (node (lf 6375858207) (lf 11274616839) (lf 6375858207) (lf 6375858207)) (lf 94905178124557991190806554) (lf 14967038103) (lf 3416479))) (node (node (node (lf 630801) (lf 3506485) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 102266661453876) (lf 127004935774371) (lf 127004935774371)) (lf 5033730115) (lf 1876069)) (node (node (lf 46732801187861) (lf 3277149) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 139654889193596) (lf 15906218155) (lf 15906218155)) (lf 40136939708425) (lf 7315693613)) (node (node (lf 32437539397651) (lf 3359103) (lf 32437539397651) (lf 32437539397651)) (lf 101167217803412) (lf 16040714443) (lf 8523833435)) (node (node (lf 270367) (lf 15301640199) (lf 270367) (lf 270367)) (lf 68723570860085) (lf 1117012018962530456) (lf 3326221))) (node (node (node (lf 253969) (lf 3309887) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 126456051843126) (lf 26940786647049) (lf 26940786647049)) (lf 46734412161093) (lf 129757741613220)) (node (node (lf 30238247673875) (lf 3506533) (lf 30238247673875) (lf 30238247673875)) (lf 7449468967) (lf 128107668971721) (lf 7449927759)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 1761493) (lf 69827243663423)) (node (node (lf 6644129827) (lf 12214255633) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 8389353549) (lf 3162391))))) (node (node (node (node (node (lf 286739) (lf 3408153) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 13422960712) (lf 93469629776035) (lf 93469629776035)) (lf 1135011022429847708) (lf 1024077)) (node (node (lf 647215) (lf 3440961) (lf 647215) (lf 647215)) (node (lf 1333091880732491784) (lf 116560715481146) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 97926681079912863791333380) (lf 61029808136231)) (node (node (lf 30238650327059) (lf 3457383) (lf 30238650327059) (lf 30238650327059)) (lf 12819243183) (lf 8560226109437932765320) (lf 69826438291503)) (node (node (lf 2214830107) (lf 12214255621) (lf 2214830107) (lf 2214830107)) (lf 104465886920854) (lf 1761475) (lf 1720444884831944766))) (node (node (node (lf 172037) (lf 3195173) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 17046839422) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 69825364451415)) (node (node (lf 663569) (lf 3227975) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 117661971955796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 136904835916005)) (node (node (lf 6715326495144419672198) (lf 3359091) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 401449) (lf 663629) (lf 1657385143260282928)) (node (node (lf 846764701413228692) (lf 16643981317) (lf 846764701413228692) (lf 846764701413228692)) (lf 1531963) (lf 1540282755446259734) (lf 17249042680))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 102265856147496) (lf 56628003282983) (lf 56628003282983)) (lf 4228358177) (lf 778321)) (node (node (lf 10403111059) (lf 3490133) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 138553095848026) (lf 7315234859) (lf 7315234859)) (lf 118211393167559) (lf 16040960171)) (node (node (lf 119309428007063) (lf 3195259) (lf 119309428007063) (lf 119309428007063)) (lf 1387141674136125476) (lf 7449747535) (lf 141303956054201)) (node (node (lf 14966595743) (lf 12214919222) (lf 14966595743) (lf 14966595743)) (lf 104466222637226) (lf 136903762043093) (lf 3383707))) (node (node (node (lf 9887797121271134814212) (lf 3473719) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 125356405981236) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 1603340847750594628)) (node (node (lf 99516339626131) (lf 3440993) (lf 99516339626131) (lf 99516339626131)) (lf 15906218149) (lf 1477224663142137864) (lf 13429788191944442740780)) (node (node (lf 10404224882845128286226) (lf 3506559) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680279) (lf 1712209) (lf 8389615677)) (node (node (lf 88521290514576) (lf 16644104312) (lf 88521290514576) (lf 88521290514576)) (lf 8389107765) (lf 12765696389844702937114) (lf 3293455)))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 14362484822) (lf 29140078338083) (lf 29140078338083)) (lf 4228341807) (lf 12839492371139302883356)) (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 101716168335497) (lf 126456320278586) (lf 101716168335497) (lf 101716168335497)) (lf 125907571876035) (lf 1612345298024710182)) (node (node (lf 84022336846697872777953286) (lf 3342701) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040452267) (lf 1663051) (lf 16040911023)) (node (node (lf 2214830101) (lf 13422362629) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 981902380739608722) (lf 141304358887647))) (node (node (node (lf 1220741) (lf 3162407) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 102264782405656) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309471) (lf 69825364418639)) (node (node (lf 1712273) (lf 3424585) (lf 1712273) (lf 1712273)) (node (lf 1342104577880981547) (lf 136353669906516) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 56630151028807) (lf 136904835915945)) (node (node (lf 7896026205551422750854) (lf 3506547) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959857203) (lf 893005) (lf 1007715)) (node (node (lf 4228128799) (lf 17046683653) (lf 4228128799) (lf 4228128799)) (lf 67624193450027) (lf 1540282755446259734) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 3391789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540137507) (lf 119858042454056) (lf 56628540137507) (lf 56628540137507)) (lf 175926021685296) (lf 193520355377184)) (node (node (lf 29138736029715) (lf 3424599) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 138553766936676) (lf 4094009381) (lf 4094009381)) (lf 127008023044291) (lf 15973843114)) (node (node (lf 7969714099905612644488) (lf 3342715) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136010772) (lf 7449862223) (lf 140754200232120)) (node (node (lf 12819095703) (lf 13422878792) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 136903762043033) (lf 3260681))) (node (node (node (lf 1286277) (lf 3391803) (lf 1286277) (lf 1286277)) (node (lf 8486285992611741450374) (lf 139650057355316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630403) (lf 130307766132933)) (node (node (lf 117110136316053) (lf 3539297) (lf 117110136316053) (lf 117110136316053)) (lf 3288719399) (lf 128107668906183) (lf 16980484301)) (node (node (lf 120407194837147) (lf 1089543) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973036711958) (lf 5436448841) (lf 17181941996)) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 122060489179290) (lf 3424531)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 15302008932) (lf 55528357437477) (lf 55528357437477)) (lf 4228309023) (lf 8523604059)) (node (node (lf 1433759) (lf 3490115) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 116561655005256) (lf 128105521160357) (lf 128105521160357)) (lf 117111747322053) (lf 128108608413863)) (node (node (lf 100615582834835) (lf 3342703) (lf 100615582834835) (lf 100615582834835)) (lf 8781505959783715651750) (lf 14698520779) (lf 140203773452463)) (node (node (lf 237589) (lf 14362001413) (lf 237589) (lf 237589)) (lf 136901614280873) (lf 14564368581) (lf 140754603065566))) (node (node (node (lf 73735) (lf 3309863) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 119856968712216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833775) (lf 140202699612319)) (node (node (lf 3422724115) (lf 3162443) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 125358687682646) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 128108474212521)) (node (node (lf 18143619768329) (lf 3408249) (lf 18143619768329) (lf 18143619768329)) (lf 3691405347) (lf 14027432133) (lf 2039929)) (node (node (lf 6375596059) (lf 1187975) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665754) (lf 122610110881991) (lf 3293443))) (node (node (node (lf 7379454313395251101828) (lf 3391797) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811120685952352403462) (lf 138549740404776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 175925887369248) (lf 6913024067)) (node (node (lf 29139004497941) (lf 3391835) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 139653412798566) (lf 11879686315) (lf 11879686315)) (lf 8486466154191170060422) (lf 1941613)) (node (node (lf 7969822190145161560200) (lf 3441021) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 16040730831) (lf 8523849851)) (node (node (lf 1318945) (lf 14362402902) (lf 1318945) (lf 1318945)) (lf 8389107771) (lf 136903761928345) (lf 3244301))) (node (node (node (lf 1679517) (lf 3195197) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 117659958689846) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 129757943210180)) (node (node (lf 7822230218758660702340) (lf 3391845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228243499) (lf 128107668906181) (lf 1135037413527748780)) (node (node (lf 120407194820755) (lf 1089553) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091751) (lf 114912791199888) (lf 140754468831420)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 745501) (lf 3195157)))) (node (node (node (node (lf 1597603) (lf 3391779) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 16644186232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148527) (lf 6376054815)) (node (node (lf 1187857) (lf 3293509) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 126457259802696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7822338331541218279556) (lf 1071984270166769830)) (node (node (lf 100615985488019) (lf 3457393) (lf 100615985488019) (lf 100615985488019)) (lf 401455) (lf 981897982156300482) (lf 7449747505)) (node (node (lf 12684861595) (lf 15301640197) (lf 12684861595) (lf 12684861595)) (lf 1116994424628740264) (lf 118761551593620) (lf 141304359002361))) (node (node (node (lf 1122439) (lf 3457321) (lf 1122439) (lf 1122439)) (node (lf 25841275035683) (lf 138548666662936) (lf 25841275035683) (lf 25841275035683)) (lf 1144019321196298398) (lf 1004422578034032798)) (node (node (lf 10109040946669330530323) (lf 3375445) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 837765199746654370) (lf 139652339056726) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217821735768159698950) (lf 1049465172316979368)) (node (node (lf 1261025489527685128) (lf 3506553) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1482805) (lf 1695823) (lf 3080313)) (node (node (lf 86441664369572614550798358) (lf 11275395112) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559979) (lf 14430036119) (lf 3449251))) (node (node (node (lf 237573) (lf 3522869) (lf 237573) (lf 237573)) (node (lf 100617059377319) (lf 109963242962996) (lf 100617059377319) (lf 100617059377319)) (lf 6644342851) (lf 59930162520133)) (node (node (lf 83417800140907063963435012) (lf 3342685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879686309) (lf 44535120437257) (lf 8389501005)) (node (node (lf 50031738724379) (lf 3383707) (lf 50031738724379) (lf 50031738724379)) (lf 103366241058964) (lf 14966972615) (lf 8523833403)) (node (node (lf 2214830105) (lf 15301927012) (lf 2214830105) (lf 2214830105)) (lf 68723570860077) (lf 1117012018962432152) (lf 3162383))) (node (node (node (lf 385041) (lf 3326271) (lf 385041) (lf 385041)) (node (lf 10920688686960707141640) (lf 136351656640566) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55530505183301) (lf 1892455)) (node (node (lf 47830433718291) (lf 3539301) (lf 47830433718291) (lf 47830433718291)) (lf 7449600047) (lf 128107132035209) (lf 7449927727)) (node (node (lf 981871590655615122) (lf 11274616837) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168998) (lf 1794261) (lf 69827243532351)) (node (node (lf 87650737709102135901454371) (lf 12215001142) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 8389353501) (lf 3211543))))) (node (node (node (node (node (lf 548883) (lf 3424537) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 14227767313) (lf 1351717) (lf 1351717)) (lf 1135011022027194524) (lf 1024029)) (node (node (lf 9961593105864873607174) (lf 3473729) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335525) (lf 117660227125306) (lf 101716168335525) (lf 101716168335525)) (lf 97926681115943859833552900) (lf 1612349146651181126)) (node (node (lf 47830836371475) (lf 3506535) (lf 47830836371475) (lf 47830836371475)) (lf 16040468655) (lf 8560262138234951729288) (lf 13503584176538181550126)) (node (node (lf 1946378261) (lf 12214902838) (lf 1946378261) (lf 1946378261)) (lf 101717107974313) (lf 1761427) (lf 14093884496544365527102))) (node (node (node (lf 303109) (lf 3227941) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 92369177608216) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 52232909938719)) (node (node (lf 1187977) (lf 3342663) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 47833655337027) (lf 128108608659657)) (node (node (lf 7895918115861830975622) (lf 3391859) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 797232803100295312) (lf 7315529805) (lf 1657385143260282928)) (node (node (lf 1302559) (lf 16644087928) (lf 1302559) (lf 1302559)) (lf 34638710399027) (lf 188022797295638) (lf 3162371))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 109962437656616) (lf 56628540153895) (lf 56628540153895)) (lf 4228259873) (lf 778273)) (node (node (lf 1237139) (lf 3539285) (lf 1237139) (lf 1237139)) (node (lf 3288703013) (lf 139652607492186) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 15906463915)) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (lf 1387141674136125460) (lf 5302214727) (lf 136904835801273)) (node (node (lf 10671579287) (lf 12482723847) (lf 10671579287) (lf 10671579287)) (lf 104466222637210) (lf 119311441764505) (lf 3178761))) (node (node (node (lf 1286289) (lf 3506487) (lf 1286289) (lf 1286289)) (node (lf 127005875298467) (lf 126455917625396) (lf 127005875298467) (lf 127005875298467)) (lf 13624713411) (lf 1603340847750594596)) (node (node (lf 117110136283283) (lf 3473761) (lf 117110136283283) (lf 117110136283283)) (lf 15906349229) (lf 119310502125765) (lf 16980484325)) (node (node (lf 10404368998033204142098) (lf 3539327) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 5436465225) (lf 8389500989)) (node (node (lf 88521290481808) (lf 16912449543) (lf 88521290481808) (lf 88521290481808)) (lf 8389107757) (lf 14967070923) (lf 3326223)))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 14630469649) (lf 55528357404707) (lf 55528357404707)) (lf 4228341791) (lf 1826911)) (node (node (lf 1302663) (lf 3391811) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 136351925076026) (lf 128105521160359) (lf 128105521160359)) (lf 117111747289283) (lf 1612349146650951718)) (node (node (lf 84023517438318590189256710) (lf 3211631) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226791) (lf 1486237360290627659) (lf 17114718415)) (node (node (lf 4093911069) (lf 13422862408) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 1744981) (lf 141304358887615))) (node (node (node (lf 1351813) (lf 3211559) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 109961363914776) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866551) (lf 69825364418591)) (node (node (lf 1204243) (lf 3457353) (lf 1204243) (lf 1204243)) (node (lf 11745468587) (lf 138552693194836) (lf 11745468587) (lf 11745468587)) (lf 56630687899719) (lf 128108608430249)) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 14027432139) (lf 1007667)) (node (node (lf 6375612447) (lf 17046741118) (lf 6375612447) (lf 6375612447)) (lf 67624193450011) (lf 14967054551) (lf 3227907))) (node (node (node (lf 110512261243017) (lf 3457327) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540203047) (lf 125355600674856) (lf 56628540203047) (lf 56628540203047)) (lf 175926021685280) (lf 6913040483)) (node (node (lf 46730922074131) (lf 3473751) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 139653278580836) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 130857723052202)) (node (node (lf 7969822190145161576596) (lf 3375485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447589) (lf 14027448523) (lf 136904768684216)) (node (node (lf 14966579351) (lf 14227767303) (lf 14966579351) (lf 14966579351)) (lf 4094124085) (lf 136903762026697) (lf 3326217))) (node (node (node (lf 1417349) (lf 3440955) (lf 1417349) (lf 1417349)) (node (lf 8486322021408760414342) (lf 102266795671606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1663171) (lf 130307766132901)) (node (node (lf 117110136348821) (lf 3228003) (lf 117110136348821) (lf 117110136348821)) (lf 4228259887) (lf 119310502125705) (lf 16980484269)) (node (node (lf 102814874558611) (lf 1106053) (lf 102814874558611) (lf 102814874558611)) (lf 1396146124410372118) (lf 663629) (lf 140754468831420)) (node (node (lf 2885984291) (lf 10200743953) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 745557) (lf 3490067)))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 15435874321) (lf 55528894308389) (lf 55528894308389)) (lf 8523341879) (lf 6376087583)) (node (node (lf 1695903) (lf 3178821) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 117661166649416) (lf 128104447385737) (lf 128104447385737)) (lf 125907840344261) (lf 131407143297191)) (node (node (lf 100615985504407) (lf 3375473) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 13893198019) (lf 1144045712428351662)) (node (node (lf 499741) (lf 14362386518) (lf 499741) (lf 499741)) (lf 136901614280857) (lf 14564368533) (lf 140754603065534))) (node (node (node (lf 188423) (lf 3375401) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 125354526933016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551833759) (lf 140202699579599)) (node (node (lf 1812127763) (lf 3195211) (lf 1812127763) (lf 1812127763)) (node (lf 11745452195) (lf 126458199326806) (lf 11745452195) (lf 11745452195)) (lf 56630687948871) (lf 136904835670185)) (node (node (lf 18143619751945) (lf 3424633) (lf 18143619751945) (lf 18143619751945)) (lf 3691405331) (lf 15906513101) (lf 3080313)) (node (node (lf 4228112407) (lf 10200743943) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550600218) (lf 119311441649815) (lf 3326211))) (node (node (node (lf 237585) (lf 3424565) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 139649252048936) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 6913024035)) (node (node (lf 46731190542357) (lf 3178845) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 8486466157489704943750) (lf 8389501029)) (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (lf 103366442524836) (lf 13893198023) (lf 8389615707)) (node (node (lf 2214846489) (lf 14630469639) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 1117012018962530504) (lf 3260685))) (node (node (node (lf 1679533) (lf 3277117) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 119858981978166) (lf 26940786663461) (lf 26940786663461)) (lf 55530505150531) (lf 129757943210148)) (node (node (lf 7822230220957683957892) (lf 3424613) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468971) (lf 119310502109321) (lf 1957999)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091735) (lf 114912791167120) (lf 2089087)) (node (node (lf 3422871587) (lf 12080021521) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 8389353557) (lf 3227925)))) (node (node (node (node (lf 873787397950718084) (lf 3457315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 16912449553) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705591) (lf 8523604047)) (node (node (lf 139273) (lf 3342661) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 136352864600136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412634141899923931268) (lf 127558852591782)) (node (node (lf 118208171532435) (lf 3482023) (lf 118208171532435) (lf 118208171532435)) (lf 3288703017) (lf 1679437) (lf 7315529777)) (node (node (lf 10805813397) (lf 15301910628) (lf 10805813397) (lf 10805813397)) (lf 1116994424628740248) (lf 1761367) (lf 141304291885304))) (node (node (node (lf 1237127) (lf 3506473) (lf 1237127) (lf 1237127)) (node (lf 30239321546787) (lf 139648178307096) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196232862) (lf 1144036915530088606)) (node (node (lf 10134659219) (lf 3391829) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 1117020816129196200)) (node (node (lf 1261025489527668744) (lf 3539321) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33538661834789) (lf 5436465227) (lf 3080313)) (node (node (lf 10805829787) (lf 12080021511) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 122609976533143) (lf 3482023))) (node (node (node (lf 368645) (lf 3359031) (lf 368645) (lf 368645)) (node (lf 127005338443943) (lf 116560312827956) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 59930162520101)) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12685025453) (lf 1477224663142154308) (lf 8389500973)) (node (node (lf 50029859659795) (lf 3408255) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163456660) (lf 16040714439) (lf 8255135803)) (node (node (lf 270365) (lf 15435874311) (lf 270365) (lf 270365)) (lf 68723570860061) (lf 1794139) (lf 3211535))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 1333091880732508196) (lf 138550679928886) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 55531042054213) (lf 61029808365639)) (node (node (lf 30238650343447) (lf 3359079) (lf 30238650343447) (lf 30238650343447)) (lf 91277957943850287122169894) (lf 128107668906121) (lf 8523735119)) (node (node (lf 981886983818403986) (lf 11275378728) (lf 981886983818403986) (lf 981886983818403986)) (lf 104465954168982) (lf 1745091) (lf 69826438225983)) (node (node (lf 11208532131) (lf 12482723857) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 696397) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c3dc87e6907b03e4632810312d2261441e89810e5e009c0128023190d20f65fb8025004631f441e88af17d92fde3978027004a008c5fb8981190f0d24643885497ef2f8c5fb89a90f3a26b45f18409004a008c0f0861b027e200c40387c50f7a256c44288e5191f1e24646c4530e3a1932645c3db0769314e2b8864c96e300a40118c110d5a26345b889a097eb23fc4ae88a892d303e46328103130a04044b481e1004a008c09f88090f7e20f44578bed130231045fa8c52991300a40118837107e1f143e0895b11621e142d084e097eb0f946204969930a25a43a281e10046009409f88070f7a221440187c512b60dfc204844f189e26b43ce842f13520f544c4496983c2008c012813f10121efc41e88070f7a239444288030f8a256c4c280271912260462083e513521e744d6861b0f0a19343c084090832110c2b486f906fe25a45fa4c89804e008c5f18b5b0716102411d874f089e0f341408357051625f2643c7bb100a31ca642c9a11907318c4ce4bab8052008c2b88baa99031eec5b34c7f915630a2629c3cd18a531f63df880918e531ee4d6879d135215ec63cc601132131d6195834898cb265463a8c65132131de1c5874e98cb17bc6324c758af62652639c1e1027d31c61fa8772989b313463148418f862102637c7030f0131b649c883a98d70744187843e95cf26841338ae6982b305441d4c69976e2d42633c61f0f1131962c1899898c700a40138b8698bb126433a4aed95da215a5b8cc5d095e2dc44834c618df2317e327868698bb08ec13086b70d6626844c6899d095e316e327868c98b32fbc4c84c578c9e1be43444c5584c21a6a5f6c029004e008c5ad838b04761d2c5f8828117da2632629c7711351314621783c6989f186c3c24c4d91ea20e2625c63718931c4c3ca4c4789921a62622c2611775310e5cd88e09883009c0128023027e0d3461fcc2d100930f6187809a98771ef44724b1d963a256a61cc4a50d0d30de1c5874c986b30b44414c33901630c63e0893d0e7530be30f864d0a8a1e025f8c02700461adc5f84c2d92a62152615cbbf0f0130a60148023184f15c427248f592a623d2612caff106d308e475880a973f1cdc37c8b9e9843305c39c4c1f8992170260ec85f183725744404c198f7a24da407c943101d305e49b8c1592722212609c2471341304635b8ba8981f1e142a68782981b113c605c3cd0ee11f7e04381670fbe20464a388109813009c0118c07864a0a12602c6d7169d300e5fc88529803186c5ffc73b173a1e125fec5a30a961e025fdc6ff0f012fe63e2895b0f092fde3ac8755131210bc4d64bf5871e09f44be4bf387ea0f1a5f8c28112f92fbe01480250b252fb6270897d095e09844d04beb8e1e1e525f4c93b17cf2cbc3444be58b2626425f1c38b06fd2f863df883c8de71bcc03c4bdf926a2f764a9895097b717143a74bd98b8a1d325ebc5c90e912f56013802506560d241b58bd395fe214a5e8c8f50d121eec4804bcf8c2a1e125e6cb6b05012e165c2883c97972dfc42f4bc9966e0d1242ec7c310b92f1e2c98bc5917e2f0e3dd8bc1926a1cea5dfcb9d0e752ef639e893512a621541a44bbb870e0e025dcc7c111892ede2c98bb591f22ece48f88c2976323145d7c8eb10b52eb64a988be97571be42728783173622a25d4c3950e9d2e9e1f28b4c974b19a45d1cb2710b12e8639f8b9f8f062e764998b9b92ba256a5ccc4a50d3d2e5e36b899c972b1a1c5c9cb5312652e463348b8f96721cf25c6c937171724e448d47b38f66059a5c4c4ad0d0d2e1e3278668970b247c49d49718f52210c155496992e200044b4808704aa1f84418c93110612e0e1e783b297030ecc435c7c510d52dfe3e289330e792df61968b7b804e00941a44b79850a2dae5b5883c96ef12642854b7596de20fa5b9c6a50e912dc62708b6f8f8222c25b6c8af16d71efc49d873c96d31b9c3b74b67917e164a5b2c5cf0e912d8e25b85a30a9a1a1a5b0c8cd127225825afc4c90d3d229649888a496bb188c25b85a2966f1cf4424cb3710a91ece40a87b310920aaa5adc38b07012d6626486ab0d3d2d5e488884896ab0cb41ed834496a7257447f4b5188fe19a25a7c64f0ccd2d36195895b12c21f143de88531102218c1a3844f02620db25a5c6790cee14e424e4b438abe2d0a5a4c7150abe026a5a3c2bb0da52d1612d86ad0d3d2d0e189809a968308ec1024b3f8e5a0c9412382170d122cf613f88ff12ba20da59dc5330ed92ce647a8b3792a624d259ac10b02122bca599c36b0d122cc64328b2f923e2412596c2070cf52cae21986390f352ca623c8664964f1efc47c4b2582060db2591c24706d52c8658e88c8963f1eec42a8346963b1f1445e4b1b8cf619d435982329633214c58bc7c51192168a582c00b04322c1258ac3f915f52c4e36686d305ce14cc03c4b11861e0812587c23b040e08123e9c7df0f5b01943d687d2961b1ea40698b0b8f4e002a584c51b0da12c1e0058b0580ca1e9c4a187d096070dac580c93315ff257442f4afd91fe1a1a57dc6ef0dda01e257cc41f0f052bde36b8af587ca1da2579c24d049e2bc600580870f56251c3ef4aef8fbe021a576c7bd12a92bae492895d12652ba623386ca95cf16142c3801e95cb096c34f4ae384c21a7a570c57f0b0203b400f8adf84420d6a56ec0ed06b5) (ReplayFast.packedGroup 6 0x1a7a684c1e118a5341e208888b83c2113a3e1c7c31115341630d87809a07078464f4d0188fe309a67fc38b06ad33f62b8872099f715c43954cf9871e0a9267bc4af0d1933d605580a704c20a6a679c689143133c61b58cef84ee1132676c47d0cc933ae23a84a709c133a60818ce788160db2672c6d50ee5338e123868c99c32c041b64cdf90be25744014cdd936225cc04e80cf01ae2c1a66dc3cd06ad2e2e5c5880699b317242e28a0508fe282266bc41706e133560ee80d50271334e204838499a3002c41787ab928e1eaa667c1e108a91f4e3e98086999b12942d44ccb820616a2664c2cd058e1152663c10306dd33165fa84de95fb12bc2b88721122e257457e4cc386560db2660c1db082a114a65fc395054932f606a8346997703642c94cb983c2193265bc3cf089d32d611d868899670cb41e7834499631abc34c47d18fa20192657c21716a132b623f866496170cc43d4c7a9161532ae25785a2995303641a34ca79746199a3c3c4110f0d22d64a188b48807119c29884a28803100c039840086f307fc1bc835a994b09841514ca38a6e14d433a4ca184ca1a7a59dcb3b0a39327e023813e993b2af42e28ab097ab131c34c485597aa215264dc1c306fd32661308380992f08bc1ad480b90162612644c75b1925321e12b82a0976709641c048af915e2ecc2c948f998321cda45fc91f115d1eee13e8027004a22fc4c087bb0e5e2ef23ddc27d16f223e413e88bf1302202c4c280f90af6265439d8933126a1f143dd895b10aa2df44c4837f081210bc62789ac91f309f445f8981101626143f38979071a23e263cc6d50ce9319611d86a29853099c1c04ae1894a1a8a45fcae104fa1f9c4bc873b126a24ec3dd87bf117e22bc5f789910ba230a44c64c0984760daa5f2c41f189d2f16178845296f326445e28bee95c32de413e87e712f203e44b9896b00421cec49a87bb117e2fbc4c880ed02a22f94570805497cb2de43f3897901f209f439d89350f7622fc5f7899101da054402788f896f309f43f38979072623e647c897c96e308ec34d48f9804e008c1928b7884fb09f44d287e712f223e43978027004a2dc45d58981069221543dd874d10720e645f24bab872e1d32573c3970e9523e64d2827d0e5e1cb40148027004a2b9c5d589810692215447c88589757269413e872d15ce30243a187410fce25e407c897312d600a401280211756164c4c880ed02a2321c02a4c098052009c45f88c311f31eec3df883911f219a44ce86b317cb30244be4ae784fa1cbc4d287e712f200a4013802518ca2b9c4c0834910b61f04462874f0ba62f92573c9a50fce25e407c8029004a1d3c2e985d50b9a26444c689950b2622f43e288c912b631e44d68ae70c36168c3c484a5095e1bdc34c89a098f31f9c4bc89a50f3a31e44d44c65934a09f439787e712f2009c0128023072e0e644c0897d069221543dd8839180d2fb63468bd184760e025b3cb9b129d2c762e6874e90771ac43558c8484fb269413e87e712f220ec4c08bd1004e00941c88399130a25f4195834910aa1eec41c8c08907b1b54393427d934a09f463247bd8f7621545aa427d907626043f38979004e009413e85d30baa26444c68bef16ce180446287bb13521f04471879d10b626b41a68571163a186c222864c84fb20f413e89850f7a264430089a90f3a2fb43a747bd84fa261441e874f0f7a1e745f6cbed135931363e2895b189d2fb607c802700460dfc1c08409047631345f6897d131a322414047bd935217cc2be899884fb20f441d8981004e0094195834910a6215442b87c50f761ef44ad88391106255464a89ad0f3a09f44d4874f12fa2bdc359899c97ab254c41c483d907626043f38979004e00941c883990e8626144be832b0692214c42a87c50f76256c41c888304fa26b420b8bd50f0608ec12386f70d36268213ec02700460c9413e83690f3a20f42264c958c36324a5b3c029004a2d9a649c4170f09324630d8c4f18ff2d842d14c7b92722332590cb210b45304e4ae88c890771f9c4bc839710762f463a68b718ba617544c8898d17de22fc3dd8c7e907720ec3f38979072e03e44b9896b00422f443a08c7b135a304c4c28be316b610dc11d8b7117da01540a98151033e0792609c7e712f20e5c07c897312d6009c0118021190e25f4192828510721eec45f8bef132203b40a880550d56304c5f64c878d661ab4608899d1342263463188f518fd31ee41d8bd101f22b9c3a087e712f20e5c07c897312d60084627895b0f8a22f45f7899101da31340a8859d09f201525e8c7e712f20e5c5e889ad0f3a26a43a78c798ba631e25e8c7e712f20e5c07c8ae70e9e2c762e9899117de2c746274bab98221aac5f6897d134208ec1238b5b13092b9e204841717c6261241dc9950fce25e41cb85cd0e9a31ec4ca87e712f20e5c2e6874f01f225ac010883b130a2f8c5ad840904762fb44c68bab15cd20ee0138023082e2f444be8325050a20dc41d87c50f7a256c442878518fb191c2294bd18d661ab4626899d13420da432786f917a2318a5f8cb5311e52fb635886ab17da2fc2626c6b30d5a26744d08c630df223e43c187bf12c52fde0ea815297db2684626899c90eb251c43a4969895e1a1a41ec3e51351202e013802506562ef23f3c83d134a0094011873b127a1f044058c728f73)) (q (ReplayFast.packedGroup 6 0x127e018849e846f00bc11b4235805e08d2119c02f0465100e018840291931acc3a7485f82061cec499895d10be23241b8823b199a1a823d3c64f0caa195c005821d0f4e250c4114ec78e620cd410d866685ab0b541944ec580ee101a761c4cf0d453b064ad87829d7f14643654ebd8a321c2c3654ebb8a32158a621cc430c993ace759873a9d73013c0aa4b9984762e6275bc93f0e75215e49c88569d6b1ba436585310ce93ace4a889349d63072c1e34eaf85660f123eec7dd010d3ab628886ca9d5715943264ea9859e0d12243c4e309ca11642434ea785fa0bec1b54ea5884e3a8e31087849d4306541a34e9f99ca1caa3ecc06511be1f6274ec6250b453a6e2f98aa69d3311c426f4e97862e0a9248ec91d123e239a74ac32b02060dbc69c85aa9d272f744654e9186d204e2725ce4b0e413a3e11d80f906dd3a363aa87689d17193c5544e89899232c2743c7c90f571eac005489d91be227244dc93111353a1617782ed06d53a0e15c83c49d030f341e24899928e22623a8c6b70baa1d4273fc201046d39f6027814a9cf71c2434d4e79894a142273bc203078939d637b8e73894a1a62738c64b0e5539be02785d502a539b60818a309cd72d84691495192a625443b44e698e121e6a733c6f70f35399637b86989cc7093432b86889cc31adc2e487509bab18546ea4e5f85760f1272ec3171cb708ec14d4e5988e239562528e549caf07543264e558aca140a729c6b30e9535e636b8e4c91ff35e447f4e518d6e353a727c6b70e9d39363918e4b8ed239265ee89189c8f125c33a4e4587960f140ce8b129c87021c3ee87c69c831b543954e3f8dce1b3271ec6d50d9922864a188a09c771c245554e398cce19ac32884829c6f09841be49039272240c3444e358666107c1da4e3384ce0e1221ec4c70d3d10ee21e8095087538c60f08d23089e306e60d88c89c5f12bc716c7371a5216aa715c4271c5318bc3c24d7b9af62be26c1c68f120b240c4828939123e25844328d830f05389e1928411089934961e283c9085a3492712c42d1685388e3978bc885270a54149850a9c4318643268e1f8a82168a70ec07500ee0ffa70dc391023638740a984f11c361d3270ec19f1936079270dc5c106fe0e043c88c6a9c33074421f4e178e722e4c3464e1586b60d5c0d180f296972d2c01886789c270ccc708c40b06d5249e49387329667091c5994c3d808230f2707c32d065629ba706c4370c721e62704c2171c123572705c9e501351f764a187dc9c132e8c1a24e079586173c54c4bf18d0e2fc43324c3b8e6630ec2d14e058f4a1e526fbc14d094a37da701c21307c20cbc1a24e01810e04343f18911100137fe17c84529bfb10243cd4dfb8db60c8c3954df9865a0d126fbc0f90b5137d621783849be71e743ca4d058eaa34126f8c6d51bdf0c943954d93815a029c25284af1b2537b648b8deb864a1ca26f4c409070536e62e78db8918324e44604de38f3a365247bc93911ed201e49c88069a6f378c4b148b19a6e22c26f3c32508a522b649c88ac9bcb2554431836c90d322344344de3965e1a1a6f0c4171449377e38e84529bbb193c36b8cac9bb71bdc3664dd9818a0f1a6ebc40908a537563ad8c2a9ba712bc6e8c5a30d0e373e59788ce9b9b02b405389b5011a1424285848b09ad2dfe5bf88fe9b970fd421c4dc99b66221a6e3c9f11b1a27e26e2c8cd12a9370e0a689f09b831bdc3654dbf84b61a6a6dec40906f936ee352869a919b24e446685a29b731ac45bbc0ad014e2dda6dbc9631b6b1ca46d9c91f123936c62578daf8ae2137a6d6c08d00d60074100851d0da12ebe11786a90cf123164628baf068d36ae20887829b531be42578da798fe1e026d2c1031a46105c69c836c9ab3356434c4da3803200742c64da18d5219d26cfc3690d1d3676398836a9b370db459a836a8fc31f840434d998206365e25785a8972b2e5439b4d958e121e52474c8eb11d1364e2818a049b2308bc1d04d8f85760f2a6c6c0a9014e0e5c2e98d769b171b5433b4d8981f2169a6c3c42f0f2d361660988e09b071cbc1b54bc3978625426c0cd410d1d35fe4ac885d068935f62b886f90f0235ee390895b92b635e64ae89169aef03b40aa4d758e7628726b9c6f9185535c642082849adf02a4053811b1adb0e440a94d6b8d5a27d26b4ccb31401359e19583449ac7358c22947bf8f7e1b5448e8cfa9acb10246b087229ac710246b0c6f70f2d357e1ce80ed0741357610b8b4e9ab717345d54d598dee1e026abc2770e45355635287169aa71b543324d51815a029c26486ab0b9214226a7c5c90e9d353606c83489a97091c3444d49872227c26a3c417192635161b58d4392c2218e49c88629a83258469fc939120534f610b834517462d4269dc4a5162d34e64688d3791d6219a61dc8cb12a6249a49bcc3b126d301e0238217180d34d63528a191a67091c698c325050534be25285029a5b1c243cb4d2b8e7a169c694cc1312651f06468810308160ccc3e0886706d9349e04480671a4b03240be4d238206169a690c089136a031c0934c319862234268fc06712ee030c07b47c58f8a23242d34d199a320d1a68ec3250e45346e05580a7071e329268ccc1310a5345e2c5817a9a2b0e3c1c04d13879a1dca688c3950e95343e5c7866695d71ccc575873c9a1b099c3514d0b84ce) (ReplayFast.packedGroup 6 0x266a79acc2d1335151e01d854709763cce00588a69e633c2c5638c0314993cbe1968c2d11aa0d246fc86510ca6036c06983d70f523cb62ff87d09e5723543278ab69e53091c5f34f2794c618445304f25954e18445524f238e122ada790ca851e3f17bc5444f1d95623c6e2f78ac698071044601899a9e3320445774f17985e17fc3e94f158e7624cc5cd8ee69e273c44772499b879e266a788c75d0eb62a22787c75d1dc93c2e7858f0d8c2a186c5594f0b957a18445634f0986660daa783c6370c72005a782c5530aba1422781c3d508993c0615d8e449dff15bc2b487d29dfb040c2d54efb839605f277cc04705093bde2f98ac69deb126c33d4ef3861a0c441024ef184ca1a8a777c0990ab21b4c16d82bc9ddb154c2bb4eeb9bde289a774c55d09ad3b967728ee788221e12772cc9314dd3b8e20f87849dc315c402384e29dbf158438b8edd812a190a31fc02f005a0d6a31dc63f012e18ea76dc093011e190a76cc7590eaa2a4a76bc1cf024d3b5639785a71a720dba769c4950a053b460e7812c9d9f029c02a4ec78be62afa6b7ca35020629da4f6c9e512961da41ed89e98be6298a4f2c7570eb22a224f0c0ed029d27762f988ee891f119c24789c8937300644dc49d98d361a8c27686c093ab0f6c3ac86d713822bb43b449d18086010435149cd8c9e23524e4c6cb05b61bd24aec20112b92716514839114b1270610b8b54937b29e41c88a369373039c4dac35b06b20b8c11a49b38b9e26ae355874e93370cb410b834492ef102c226496f8b9e25ae358874e85b71b2c16d86d292bb0b5c11949538666102c123836b129b3074226494b8be62a224a4c2470506348c0254947842a2d3a4a2c883123239c422a494386563b1a00fc997003d25064c989409273261c49c4931935624c2497c9a7125d24b64d7892c9257263c4954929930624a2493c97b124d24964d18924923f267c48f491192fe2442478c98b11e123be4cd88ee813725dc04d48eb92ee23aa46fc97511bd00f6015803c806725b4019487f804221fa180c02f1add0b5618082d480ab00ac02a405180560142029c02b00a5012e04f804a8093027c024404d813e0132025c0350095012601a8048809b00d4026409b92de026a00bc0170135005600a809a8027004c04d401f93aa007a4a0c9d1003d24e64e2801e926327a400f492f93ca007a496c9ed003d24ae4e6801e9253270400f49279372007a492c9e1003d247e4ee801e922326f400f48f19392007a477c9d9003d23ae4da801e91bf26cc00f40918122007a047c08f003d010e021801e8083010400f403d807a007a019c033003d21fe4b5801e8127024c00f403f807e007a032c87f00c9002e43f800a90fb21fc43e482b90fe20aa3e7c87f0f9d021e46f80868f6b237c3da48b991be22e23ebc9110fad1ede48887b68f6324443d84833922220ca3e6c9110f99196649886588f5f24c43d748279262209a3ffc9310ffd1fde49887f68f9724c43e54895928e225246cc94711b122de4a388b6908b251c4224825928e20923fac9470fe9224e4a1889290f3250c43c48439286210a416c94310591fee4a187fa909f24e4427481b9272206a3f4c9390fd123564a98926903b254c40e42d392a60b4a3f8c9530fe102f64a980bc911b254c46a486d92a621b2426c95d10991fb64ae87ec8fb725743ed4817911a205a3f7c88d0fdd06f644681bc8fcb22343f24873911a21ca406c88d1019206647588188fc723ac3f148d191d62342231c91f08c50bfe48f82fe83fb247c0fe476192921d8244ac9450ec1224e4a08760912325343b0488f92961d82399c92f0e6521464968732909f24a4399484d924a1cca410c92b0e6519664778658903f23c432c44639126118a40ec88f08c5206e44884629033225423142ff909e0bfa40bc85105fd0b4e42682d283fb207c0fe47f1903a07f23f7c82103f91fb640d81fc837b20640de47eb902e06f205ec7eb01791fa63f680bc8fcb1fc405e47e38fde02f23edc7e90179021e3f280868faf1f8c04340658fb601923eac7d500c91ede3eb806480171edc00547b58f6a002a3d8c7b100151ebe3d7800a97e3193c5f84b35806e2cd2579c03915e51e9e01387a69c2f193c70b47878eba1e1a766c79d0ed92f963ae8be48ea30e643a84e258086389221ec6a7087939be1cc8e6e9693010c5a4410f806e043a06fc02501bd038601280e095f31d7457c421f804e087a10dc02704350876013821c822300dc088410d806e0432129c03904a5094601c825084ab00e412a44b9807612e225ec03b097912ee01d84ba890b00a424244838052120a025c023009501260118048809b008c02640dd804a0372765c75515e93b263aa87829cff1ac46a74d6f85ae39fa16ac0ab05a9346e2e68d6e999b1ab468d4577815a15da26bc04309ad134602184d089ab010c26a44d38086134a250c0310941015601e80548af302b42bc4575815a15d2078c02d01e103d601680f481e700b407940f7805a03da193c0ab064d079e05481e680a300f402841e9815207a2029c03d00a52d0e0218b42824b00fc0924127807e049a095c03f025504a601f812884e30104138426b808209aa096c03f02591276018849c865302ac1944239805e08e20f2c0a903c909be020826e84e70104139426d808209b2251c0310945))) (q (q (ReplayFast.packedGroup 6 0x3e864b387c312be21b44b08857065a10441e78fa091bb019446e860c9f473e8c7fac57d15613e8e2be8fa30c363fb62c18aa48fbf0bdc3ef4fc3868e0ed4226888b089e02cc0c2831901be1fdc3f04fa3865a177c20883cf1f461e121d5cfc307563d327f4c65715e13f2e439896687573f0c1d58f1c9ed311c41038c038dce19ea4dec5cd0e921d3435283911ed22b521d5cfc307563d247f489bd1e2a18545538ac518063fb27b5c6030bfe1eb2797c32d1f95300e39a8f6a937b3ef47a48c03137a18545538f2f1fd93fce2e687490d4a2b0437c8daa9fdf22fc4044f2f842e185450789d71332191c7978411110632da5e9cbd31335300e6018aad1fd717bc5614c0392c636cc4b08c030c2a2a9c7f58abf1fde1a943588ac115321be47f8c5711bd53fbe40387490b9a172451a8a9901b2191c64f4feb92c2215c4cd4c039fd6300c7f6cfa9157d3fae4b387c312be21b44b08857065a10441e783b51bf2113c1d9844d16f60574104821301420c64155884b0be21f627f4ca4d1fcf17bc5244fe58daa33ea7f1c45909793f862e287489fbf285c4ef87d29fbb078409e4fdb999e25dc51f839115013f6679d8e089faf09141208af09fab0f3c1a34fd3840e32ca7e8c6790cea3f3e17282329f9b046c1bf4fcb87ae3f2610983449f8f0a1414181ed04a93f1645088969f8715ec1d54fc1864a333a7dfc57112c636cc6f54f699ed22a027a1c8b50fa10eae1d58f431f523ef65578fbb8bde2b1269dc73b1a7624ca7b1cf6315493ee623882070cf133c619683a5072229dc7898411079e25844b3885710c61f0c6788df89f6f1ec44004fb5803a07fc5a54fb396c21e027d6c5ef15553d0e1d58f0b1e923d0c7d48a6b15762b6c7d687490ba610441e78a3d1f63313c4458faf8f86259a7d3cee3083e091c7d34fad8d4a1ac45698fab9b522a827d4c6e70ed93e9e6a18f089f4b0c942264fa392c2257c4b3885710da1f0c7d0c347076a222c2278185016606a40b380df0fee204a7cfc41f06d93e764af87809f371fcc06f4f998abe13427cbc6e70ce93e3e35286989e870eac7858f491e862b5c78a8ada9e873d247a18a6d14d23e3c5304f438cb63c2c7a4832d1e862b644d689eb14ae2af439d8935126630b446a8c130b46169c23083cf19660d1c103820901621ed440f86e7095e19ec24c8aa29f232a8c7c0c32519f53d0e7858f491e863c545294f578ba214027a1cf0b1e9226f44b08c191eb2259c3e18f4310da30b4196858f08220f3c4458347076a0ecc6fc844d02ba058c0f7821306323cd606f89710fe53cc6075859c937b3d2477343ab9e1618ec7a483a51e620eac5278a65159e0cb478a8acb1dce25844b3885710c61f0c20883cf111637e42268a3704ee174c1b589bd0e99251618d8728875718ec1d28f311e163d244a28f351e163d247ab8f0b1e923e445368a41130226fc4fb8a6914c63e0439b8dd5126a24cc44688d518262e6c19c833b0b46169c3c2854b036e10841d587e10bca117c3d74f95884610843e94f919e163d247c88ad914ae3e4e59b899a9f23300c5298f8f8e7631362088c4d126525167858f49128a3d5e55e8a4b180629824a2cf49128a3d5c5634f8d81be1ec43fc4f7d86663cfa4a2cf49128a3df479aca6b1e6a29527bec4091efa29b45208c4f1f17258c4b387c31b661dc43b683cd0daa0c9473884509efb10241968f7d109a2354429895f0f0a266c52b4f7d9f163df452b4f8b8ca619441968409180626b44f5899b079e214c616886b11060ed41d9844d02c60c6418f87af108e0aaa7c4c5d31f0f0e443a649459e9225145368a41130226fc4fb8a6b1f021044627896112ca259c63d884f11d21f0c2d3833301f229641bf89c5020207843268e21089e114c1e883190fba14940cb87d09f0b03e41bf4f818e6219443298411189e25844af896318f621b46d98f810b453e0e0b18b069f0327dc4df89810ee21db41e686d5076a0ecc0b081631a3a1ebc2a582f70fc125167a4832d128a295c7be8f7f91aa3d0a7bec9bb12fa0cb42c786510ca610441e78c4f12c2257c4b3885710da1f0c1da888b02ba058c3d487f31ef7037c1a34f798ffa04327bbc7f70fa925167a489451e6b300c56d49459e6a25127bac57109c53dce2058a809ee3173c7aac6ab0e913cde05280a10c9925163b687710daa0f3419289449e633d547988f371e413dbe1c885d50e993db6327870915193cde79b875f157e29345318ac5042e3db456183cf1c453db66f983130e121c3c5608a11086e3da453b4a119422005c009801511dd3cde79b8f471eda297c556832d0e7624d446a8e3b0f293db67a585ef1ed726644eb8a0f149a2b0c10b873b1e5e24d27b4c3cf1ecf0c944a94f379e6e3d1e7a38aa89ecb12147b0c00b113d3cde7b08a4914be2abc1968df31e6e38ee3278e3a9ec717bc5594f618bde29345318ac5065a37cc79b8f5f8c9e1c245604f5d8e762ae27adc32d11a93d6639d8ac29eaf29346018a629eab1e64798cf311e413c6678c81649ea71ebc4094f5188f212ea7a7c3910e953cc67a48f311e9b297c7a5c5ef14c53d263ae875f158d3cc67858f3115622aa46018a489e633cc47a3c5ef157d3d163ff87e09e6317bc7984f4392be3b9a7a0cee31e7f23544af4f3d8cd63cee36a876c9e730cb479bc73310ba) (ReplayFast.packedGroup 6 0x418e2bd8a609fe718042be8a5e9fdb091c581cb030e7133c61ea888a970327e40098017002a24a24f6cfd70d1127061d58fed1dee3fb41d589c10be629324e0cfed074a0eac76c84110c0e17cc4cc89d7141e41f439d8ac31382214c42e8b9b12b22e043c249c18be6283c4eb89990c0e426419683db074a37e479789c104122afc6788a3521021e144af8bdd10da27b41da83b30a5a418a678c5f319e2253c5cd8c4f1fe62aca678c5d30be6283c4eb89990c0e2e04678874ca13317cc84bc601154d417e37c8aaa9fdb417c7f68ff4a12b06c405b8166a127159c25584e2a12306dc0d6813ca11f06ec30c8aeea11b0bd4155508b9022059a844cb37068d3fb682f83ab08223fb42be8a48a10f174c3a65085802a24427f6c3a51db23fb2841c015125d3fb62be8feca0c71f64831884b01020aaa83fc73b13c53fb64e78a071322177c7f6860720fe420630f8621065a0f6c5c08955129e215c4358b9b068e0ed41d98783019a1f7a5c0c61f0c420cb41ed87690c0a2e043d68aef0e021e0c4b0895f10ae21b483183b497030cb45c04fed940e264419683db1fda186c627896110ae31ec79783470c0e41cc3028f779eee037a83fcfa10f0941f619683db126a24cc616886d1736181c1da87850c0a1884831507b83de0b0c15550798ff6043283bc61b20eb15ec52550738162169a838c5670c991f9e01280230fce04ea837c11b02a1404e8098aeea0db1394501506b90b6308c09d50699bf23cbc833c209160d419605b85a6a0c70cb479783470f6e02cc40a8166a0c32cdc797505f8c020eaa82cc80f0fa12e0679782c51702214a5fec62d17f93e2e2a585a287af18b463f8c6e87570eac1eb8a6d14d629042088f8a981b07846064f8b8eba41647c58784a0bb12043e9505b8df2299a82cc61b20a7160c530504b87a240f2818c47f09c1403610a903c9f47194c32887aa96d3186c2d343d7865a0eac7d183d715b62da451e84111e793f6642d8c2310b222fc06c804708fe327c32584e49ed3080c15e4b698eba29542ef8b6915ae10441e78f6913362b347ec8abb189e25844af896710da1f0c81290309fb317347c3874914fe1a947b38ad29ed3214c5cd8c4f0b062aea5b4c75d143e279c39d8935185a10444ded04b19650f5e7d1832d07560f5c3ae8a57137a28fc06c8b69185a220c3b883cd1f812da61a38349079a085c5b48ace937b1d7452b872d137a2b641e7832d1ed217547aa8ad51f523f645674fb781b6034c3e887d50f521f2c120804b05013da65518d3d20a926f63ae900d14ad0f5e1eb832d20a626f451f8f3d879e40b24ded05314ae3edc56c8a23135a177c1e789bd157a3cf45408f691bf2081c82c899b159d4166540903f20af1b9c33b503f8d4a3d9c56a501f8baa40fa7b4c3cf065a214c6168aff10d6220c1b683b5204a113c2268109030a0c7c80f4f3d937a2af41e783910e961d342ea8aa31e7a085c56786a515aa0c942b884af089a22144568f6909bd26f61e789bd0b9a2b3c3a6899b185a220c1928fdaa0a7295c7db8ad9144627ac4d6832d20a62af482b8a3f01b20f3c206840f03c20d1c429885b185a304c47488831c42333c30185ff0fba0c7c3e8505794ae3edc56c840b15020e443a6874b0baa2a8c79e821720ab3ea45674f3d879e0cb46fc885910a62c9c6d98be1109a4154567847f1e7941563528ad5064a15c413f86810e51414e19683cf08162a047c38a3f01b20d1c80ecc2d11063f027c3c5cd1f0d3ede51189ad065a177c39d8935127e30b443687c320363cbc1e7834701a640747db902502ce0ed27dbc73b126a30b41968a2313d626b41e7834701b2034c65982091e5e24cc609840b081a103c2c1903d157a18642d385a3021a12c47db5051813e028c142504f854e1b32826c2f105f609fa825c73b12662e6c3c2861f0c421e0c49a8c2d203621b45d682130412085c013832d0bfe3dac3ec8aef11aa1c1417b881f08ba0ecc1a18592a08f117446a503d9ed62bba7a2c36d1d4e3d14087503b88e219ea81ac9fd13e2346c50643d787ae40ec81a90470efe40f44428771079a4126323844ea08f0f5c81a903d12c23b9a822c47f0cd5410e2e48f54a06b409c10b8ee70c3640d43b6504187fe1dc281ac6e70b062ad2813d0350846409a81ac5df206940fe3588748a07b215c659503b9b560f5c81cc41112ce1f0c81bc3cf1f4940d64b0895f10da259c3e19030a06717547aa503190ae406c1968411079e11346fc8347076a0ecc18c831f0412034c3d943d787ae186c817c583149540b606c888b205730d41a3502185621b321ebc4110f0a259c3e1895f10da258442b83cf082225f44f985df1bf240941eb9020a05310448108784a04f259c3e19025879e076c22743d787ae0cb416184110765408e0818a26a043258442b901b12be21b41968411079e0ed41a380b3203f059c80ec8150bfe1eda80dc32d07b2406606d83469f470eac7d1875d1fe9405e00b80130081405602382829f9f19e433a81ff1f9d404e408884505560ee40598166a0231bac33d500f808e1392806c7710eda0f34800900b8dce2b3a804c6d90ade1c82803c73b200b24d449f8c2d10da1f0c7e1c32d08220f3c7e150038fea037a800c2171fff2cdc6fc4ffd91ea3fee10b866a9ff3177c7d04fa39f460eaa7fbc57b1575)) (q (ReplayFast.packedGroup 6 0x11ec26f5117805e00c46015115807600dc2d451138fba44463e3804aa21f2c343e8510d89021b647fd510b8a522c1a864c99b157d015602a90c90c0217cc52f857d14c5442688291078c0e18143e8510587ba440e36f87689aaf315c36b8d57169d43ce17882fb0505432602a8a6d14d6432487986150c3643f2880c10d0b4d43ce208875d0f0a259c3e189631b66290419289f7137e2604226845307a60f440ed90f30ae233ec39486d50dee1c0437c86ff14ce2bbc36687ad12ba1b6453286a50ced43ce208875d0f0a259c3e18a41064a114c0ed844d07a20f4c87f8a2912c636cc4b08c6d13ee26fc4c08a5d21e61ca42b78eff0f5a1f240258283048609144e289ab14cd43ce4fb89bf13021c0437f90f315de3fe453287ad0db21caa87fc1e108a543f653090fb8b06298a87cc2471e1143de36d8722a1eb195c1208688a1e71bdc37c8a670dce1a9c7d086cca1df119c298849e9fb71a9c62e405580063f6c02a50d78c022ac281fc6b1093219e27edc60115620eae2be8ef680ab000c52b8a2313d626b41d58adb21920f3c1928055207e2b3c10b899b10b230b46d98be111060a1413f8977199e11547ed844d008a0be45408a3f03aa077c32490d70e562af436c86db0f5a423a81fc05514ae0c941e7903f185a220c876503f94ae0f3c6fc8207065a0d1c065805520ea2ac46548a3f21de221445690f30dce19dc3a1903f0d622a04767811b0b9a0542879cabd0dce19dc33d86b10d4a11c45518db115a943c625784dea1df295c19290ed8c8e115202aca57064a0f3c02a8acf042e266c42c8c2d17c2220c13f89771fb6113411d8dbd150140be36c86db1caf1f2c3ea405594ae0c941e7805510b2214c6168db31826220c4bb8ccf08aa3f6c5408a3f03aa43647678aa30ae21ca437b90d7157a168c25284af1f1e2b5202aca57079e37e4103832d068e032c8178ab1195228fc19286e70cee1d043a186b100aa3b3c551888902aa15c44748e5680ab289466784551fb628fc0ea815521b20152817ca57064a0f3c8768853185a304c4418977199e11547ed8a81147e07542e990d90e9e3b3c55186a502a62b5407c811b205e2af2876c3cf1bf2081c373857b157a19dc33d86b10d4a11c45518ad50ae243ae25785a31e6b3cd426f50e98ade14ac390503b840e40ea873c4a70b4543961e690a4a1c702c408750e185de0a0a86fc57d158d43760fd82aaa1b7215c1a350d98baa25aa869c601149141de33b867b0d621272576caed068d41d62bd857d1e1534de38184ad1a6e31ba817c4af0b5540a663d85ac9ff3029477f4f35982622a2179c6a50e9d000e809800314920bcc30a861b205e2932179c2f30bde2932179c97d13e6177c1794bf782a2054c0cf81e485e70cb41e7875d08221e144af886d0766259c3e1896110ae37e481282c32051000e80990770b1e404c00184110eba0cb43c2896112be25944b3885718f623a43e190c5144e174c7fc8a4d05e6290c1c890d31d9e291c2b88bf720e90bce196875d079e104443683b502c605741d98d471bf20d1c17981f505863cd2869c5d3072226ac4b58a51139a293a7fcc75d0b1e3fe281cc6ab188d404e3ae832d207210441e78325089a2214441888110ae21b45cd83471bf23cbc1da87850f06303c0c38209036a185438089d7141e404a81cd03921a5435e08d85cd02a526ae2ea89aa9adb046c2e68d6ca1ab118425d50d38bbe1d741968ff30c4210441e783250f06113438088851106215c4368f2f068e37e41da83b30166061c10487b297ef169c32680f917ed43462089036a19f193c42750cd8a1619d42838537219715442ba50c18fee037a813c67b1f8725743684fa192ba19da001cfa100062efc5568feb00063e845df8a53155a1d748134fa180063e848608a531586431c3ae8a1b13c6163c4b387c312be21b44b08857065a3cbc20883cf204a3f0c1da83b31bf20d1c042815d02c6082479a50c98f460eaa863c9670f8643127cbc4991f2d431620890c3879e222a860cbbf00053e862ef858f00061d747d050bf8ae242f60c8864ca177107c59250b9854e0eca773c3cd19c9000e3ae80031dcd42de44685e4a16b08ec57050b3808e1382858c5250c9942be13486a2a157098c1be50a78d322b22802d0a70e75000e0018615200a42aa856c86d110542ae2be8ac2a00b185400190050afa2932802c73b0c3e188430a80030b1e1d742be89d7141e40127f1c04709c63f8c2724f75807600d47ba89ca9603091c39c8b011e1142a63538c46937b194c328852d160d1f7e1968347076a0ecc06981b50fbd000e3ae8003137a3b9a853c93d11d23cda4dec61513ae283c5268aa7158610444de40038eba000c77350a58dce1dca001c61b000640ba851c8f910dd270629687ac8007187c310875d00062702850c7c308a5000e30d90610006160c50550618b062ae2001c5ff0c0618842ef875d065a418439d8935185a21b45be87d1101e10444de800302ce427e1e783b4937b1cec49a8c2d0eba26f27eac209069132f639d80d9126a30b47ea43d9865a0f6465e509d88223cf61968f3c84f309e4347509b8092138a803c93b165e1a3a7f9c75d1dcd270650389cf200e2ab21d5c3ab13823fcc4f4508187ba1da416283b2928b1c044a24f9f86663e7a83ec41119e13fce4e08ff30755) (q (ReplayFast.packedGroup 6 0x3c00683c7080e1e748ff526d930e0044007800d089e32dc1e6926ca51b0f1c945c79d080d4a2672b8048a50f209c10e52858a921a1a90ac71324294a0e18486cca50320c4129527f8626110293ec30d013549ee15c8431079549e61f2844ca4ef0cac20a810b06d9419e1099066a0330f8c80c52758c5a12ac2d1527383aa0532938cd29195532de2058cb6a4df261c2cf832b0022003c00680f9025a071c1b681cd081649b61e388f0937b25d44b680210cd626f4334526b8dee49a63078794a4cf00b4015800d02a205540e0812ca4cb1ab43a75263880e0f1a929c2b90795493e006800f0022261c929892f0e7624cc60992631326493c2f79257003d498e008800f001a15f4477857b132e49863088d22a4a70034007801124a6497e91d8930a4bb18648385253801a00440079253003e496e2bd89930022003c00692598bde495e2c188eea4ab1e743b85253930e0cac0368011001e0034081924f128215f447786111b4a169c4d788d30f3a21a41b6840908161e643cb88f11df649461e586c50ed9493e4c3810303c20cac4ba802101b204e44028803185a2bfc609834706da454c2d385a90bfe180c1f0915e9fb303647ec4aed95da1da2926c26b0d45492e2c884dea493225c3e3804b01b2120a213c42706da06e43c2510387d6440a923c42701fe0db2922c56d0fa5490e39d8d290b5148ee008800f001a48ec4ee48778f6e21da920c4a715e146ce31291b2a47f193c61d523d933e2dcc4d1523b8022003c0068601247315f44a052378572026a91ac6a1134548ce6558924a463042c2d351098eb24422917c3cd1d6548b61238be997d21ce2915c4092453183c3cd5025881e40928f9c0f9023647ca211c75d08463a8a633c6ff18cd063e229818f0899489e18e8ea70e5148960cb92238322113a910c23b00de00ac01782e90486093c194897f13461abc14f521f8db63daa90ec6ff0c3e1e0290dc64b08a9486618e8ea70e4545063169140a42f0f543b452158e2a026a909c3db1d6548460698346a41f08641f08344a41b0bec16787d2a41710947538782a4130ae4366520783c2249a902c41706d536ae3ae8daaa40721343308592a40316441a451ff8e7624ba8fec1ad0fa547ee26489a2a363085c68751afa35e46c40f251f980da00b401591c4a3ef03e48fac1d5029547ce2d38996a3e307848f7cc21089d47b65b78888a3d7085c4ba896d004244348e88b50a3d3194432987a89fb3085c7ec8348a3cf01bc015802f23cb0a8415283030651478e10b847f17620d228f0cf3b0cc9477e6058346a3bb17348edc3990e994766192827ea3af091c13f51d5864a474e3aa86f91c9941be016802b20dd47463288653160d473e6d98cfaa39b0c944bb51cb8d3e1c341354d1981b2346469151c9842e0c948bb88850899471e3128c88a38b05540a881c103c9432e018802b00e2141c865850aa3871aac26851c18c02264a8dfc601126146f62408479160d46ee388809aa373072421c51b7881246d63888796a367219c4688d22a363070c3cc51af838a07928d6c61b1e1d46ae37586e900f146a6123865506de04243d751a7872e46960768358a3470c6417e904d0896081c8d0c3cd06b9467e2d48dcf9b9e1a328cec4af008e1a345facbf509c5466e1238103095e011c66588cf11a62f844068869050604f42238370a33311b42a884d6a32f12d425b8af0a32b0fec1fe8078a32721a439951918c1e168a462c0d9118a164a8c7c46509ad463630c8efca3170db458fcb1f10c1462619583e51c11461e1ea8f66a30b1c848c1cb8d0e7146061178676a2ff0f9410b91769bcb105c1958de51d9545f668e917b91ea24628bcc36d22a610543ee517791ee215c8bac66722e71cc41a247878f0e256c68e517187162d6c1be80bf085a049a8b7c42f078945b623f9121a24219928b5c22f0dd61ba41ab835b034601e28b3c653065e213a582c211160936f611d8dbca2bb0fac37187689aaf194c19788d486c71d5436b864f0df2355c3c183630d0e240469f8bdd12361da4221872286c71be43aa8d570f06457420487810c9e1b5c8b3891b123223dc69f8c1917ba2d3c3328c6318ae1da411d8529032e0b348af8737109e286c1b1833f13f627dc8b4c38b06f9457e01d915ea2cf1d5437c8d570f02459636b91638c8a1c826abc6f90c9e1d5436b896112be258c47b8d3f17ba36cc5a7866518c6315c6ab8769223a0b340f68529032e1f644148ecb043545862c18a0ea2bf1eb48ab515d8df21b5c17c82ef18ae23fc391515b8c6e1c4c3cd5159838e04928abc54922ab06ec577515386da0be41b75151894e16a28a7c261071e0a828a6c0cd06620d1a8a5c6b5009e141a8a4c015002e00fa8a3c02d00621672836c0a5013e41b28a2d07b0765450e06c9088909321241a351418dfe12ac6d3513f83e608726c5c2071b1544f606c813aa0d70094011827d16f641ac4bc513b827a44e640688d2a26f1b5c39551358dae1c82880c0d322013e562fd85fd1f2921ce4398958a2671ce45c28282a263058c0ae80dea25f0c74226512d95de44ae7d1884ca25311ac2ab84d0a24f31ec6554bb19762164a851d0a30765449623891238196164a890cb271041447e10b8280a23b0294051872888431d7421087010f051bce37886f2a237414410b8a12a233) (ReplayFast.packedGroup 6 0xb40158011001e00343b788f105aa11142b5886510ce36cc4688953086210cc04d812d029a052c2ea83990e8a1d1c4c7891104d63b443ca860f0aba32ac91a4ed18dee3fc269ec5710e51254e69e833d001a0044007876f11e20b54222924f12f600b40158ed1029a254c0a54ed19a7a15ac434893f001a0044007876f11e2496c19e8ed1038e4a3c3cc495380de01b43a287970f32254c0e592629a7b15ac43388d1067a0034008800f0ede23c416a844524b6265c927897b005a00ac096814d029617543a2898f0f2e1e6490a860f246515ae19e800d0022003c3b788f105aa111492d8997249e25ec4c3802d005649dc2b5814d0296174c2ea87450e8e0e644c9898f122246bc3b8893107ca34f43cb8799078e0f142b081cb24f934f6195897512da00c4010802f1a7946be19e800d0022003c3b788f105aa1114016924f12f600ac2b5814b029a17541cc8911131e174c4c987470e8a261c92d899724ee0cac4ba896d00de01b40188021005e0f3420390931a7b1024218843306da0dac04d8109048614f45778679133e3e8c69e50938f2e1e642b091bb12a7072c928456b85aa003492d8997067a01bc036812d1da20734937928b0f311116037806d03ca070c0df928d235d0b560068011001e0b544a9800d0022003c497873b12662bfc49f87c305aa3f24222909324b6265c0068011001e1dbc478892f130e1cec4998aff127e1f0c16a8fc90812111493b893d11d2304c49a8c2d249e25ec195897512da01b4016802b004203e40a681d503ca06fc71083c715de0f342b58f6a9f93261c927897b065601b4016802b06da03e4949814c888b261c927897b065600b401584131d0a454c22980f924e50b564c3925b132e0044007800d125e1cec49e88e91266304c57f924f12f60cac19e844513260b5413a839d1f924884209824306d548864c3832b24b6265c39d8935185a3dec4998aff24ee25d44b6802120793f26016802b0c3238848fb85a69ef70f847e442d5a4b611142eb89870022003c006892f0e7624cc57f832b05aa104c910836a85ab25fc4c3832b24b6265c008800f001a24bc39d8935185a11144c985d712662bfc93b893f0f861dbc478806f005600bc7bd836d06d6042411d9297254207b4126834513460f34357829f05aa0ca421883c4a5431cec4998c1312ea25b4010903d0c32168c8cb8cd189623344129529787c20d14940c2c708993dee92d84450bae261c19589970022003c006892f0e76264c4998aff24ee304c3b7897512da0084204909302123dec2d184a5250224948cb84b70f724a5a94fc7ef07c20ab294bc011001e0034497873b126a195c46a91bf0eee1d8c2f78890a50300c40158011001e01c400686af0a0a17bc47792810c6a18cc90a809b04be1a82940c79b0e2615d27bdc73b127e1f0c49a8c2d12ea25b47bd5093930e0cac92d89970e7624d46168933127e1f0c609897512da169c7bdd08f12ea00843238f6b07c215ae6648344888b261c92d89970022003c006892f0e7624cc57f92771826493c4bd832b12ea25b42e8898f0f9a104c94b8445000a04241b785a70b52186425792810fc1111639d893d11d224ec45f8935185a25d44b684450f92424c57744458b1e1fd42b581df088a3dea2b5c7f50b1e25d4008800f0042003475080df068e0f843d6857d0ad623bc308864ca52f261c0068011001e1f34209925b132e24bc39d893315fe49dc49e88e91826493c4bd833d12ea25b4016802b04ea0e7494b908f15de12ac92e91f70b554a5e19e8275073a0034008800f0f9a10242c78987125e1cec49a8c2d06561fd494f92971d430f8c750529f801a0044007925b132e24bc94ec73b1266304c94dc5a70c224a662be88eea52f261c92d89970e7624d4616800d0022003c3b788f1249e25ec195806d005a00ac07c81090296037c0f281bf068e4a561e683c68f9b261c008800f001a24bc39d893f0f8624cc57f924f12f60cac19e806d005a00ac1b680f9247a1f3413a839d02964a4e0ea81e503864a460df926ca47b0f8c0ef91ee8f9b496c4cb898706561cec4998aff06da04241b5858f24ee304c4ba896d0022003c010800d0f9a0f842be88ef0c2217c42d187ad0faa12ac2538aef04921eba3e6d25b132e261c195873b12662bfc1b6810924ee24fc3e1893b117e24d4616924f12ea25b41a387cd08991dbe4c3925b132e493c4bd832b12ea25b4008800f001a102c1e7876f128248f42e985d1125e263c39d91ef126a24ec499893f03be076c61688bf15fe1f0c6fc83471e120db422680b104ee1f3674280df0fe61fe43ee87cd21270124849523d801a0044007876f12a7451c4a0476f8022003c00691bf0022003c006924f12f6496c94892672526269c1cc8911067a01bc03683a507fe0f3c4c3840b0f3a1dbc36a832512a6472491e5293867a01bc03683a507fe0f3c4c3840b24b6265c927897b005a00ac39d91ef1266075457f926f02994a4619e806f00da0e941ff8011001e0034948873b134e180492a8930a5230044007800d252246fc19e806f00da0e941ff9254a523261c1e78935185a37e492d8997081624cc57f8f09047649dc195893f0f86304c2c7897512da00ac008800f0042003401785d7089a0c5c1638e8504ee40f44bf8619053e168c35784b712494a3e037806d0022))))) (q (q (q (ReplayFast.packedGroup 6 0x3c006801125394a6e007800d002200b401591f90b8e265c39d89331826050c0a580f92535326e30885a6828706fc036814319360792952c06d005a00ac2e991c4a0df06fc2e6906ea5471f344cf864f037e0dfc1be80f9023608ec4cb84af233d4a863078798a52706fc015802f229f1ab48a7529186fe06fa8fac1bf005a00ac204837b23ea1142947c1bf07021a8c07c84a5099e16a44cb528d84c238dc937829aa5170d6c4c152838e1e18cc3cd527d835a06bc3c252738e121a8a937c305065149b613683112505499e21a84370135498e187826ca4a3078406c8138a49f1be4920c32507ca393291ac44d0ed248ce5ee8882a4431cfc49d8db31a3948562f3851ca40f0af436951bb80da00342f48efaa35f08ec1c251178812222a7e4c33111a933be19e893f0f8624d46168011001e00344888735037e08ec7e4840919dd3f260df837d070a3ade08d83a299df10bc4c583cf19de32ca4c3c2f9130d2f160fb81ed0689261e176844c92a70e1c1be47cd80220034007923b222e24c2350c33711a915ae4c1802d005e468214cc47f0b2506fe008800f001a0a6449786a1130e06fc4c1802d005600bc39d8933127e2bfc3e1856b079a11342278317064a07540f0897f12f60e4c0a5829b01f208ec1b846a18022003c0068987037e1a844c1476f8e3e115214cc1bf1306261c008800f001a0a64350c40b0d410a66008800f001a06fc4c1802d005e0d6c1cb8927072a24441ae83cd05321dbc00f857b0b92264c4c781e1008e15c42278885100e22b409f859109c91dbe008800f001a06fc4c1802d005e0d6c1ca8911064a0e5c493835d079a261c081876f129a0db23b7c011001a003c0df8983130e0ccc350c8f1088a497a14cc00d001e00440df8983130e0a6419988f1088a24c48a391c08ad706fc4c1802d005e0d72222c02d005e0b561fa835c853306fc4c18987005a0044007800d005e0a6420588f106ba0fd492f4299837e260c0168011001e0034017829910c621a4442893f0e760b5214cc011001e003414c8885183247fc14c898706d608ec1b681bf130600b4008800f001a00bc1ad8395072e244449382470206268c00f8b590af6263c4c98047110a22b440381e1027e15c42c8900e85ab269c1ad835d072e0f3444589268533261c1b680f9037e260c016802b0022003c006802f06ba0f3422781d5029a481a0dfc98705aa26bc20b81bf053211144b387c31f9111160df924f12f600ac01689870656496c4cb82d5135e105c14c836d01f205340ea927724ce186c4ba896d0022003c010800d192a1e243ad8ea71f9223bc44288890afa215c63d8c1911d2264c39d89a71c420e645778911064f3dec7b54299837e0c9c92d899705aa26bc30d8987082e493c4bd806d005a00ac433886311a222142d380f9088a05320dfd25b132e0b544d7861b130e105c927897b065625d44b6802d0056008414c856b0e76269c2e985d51326263c0df886110ce218c61688d1110a258491285a724ea17fc94b878901f2042c3d6814b15de07545e241bf930e0cac927897b05320b544d78327082e01b4016802b06da03e40a581d503ca06fc35089670f8649b2350c06d053200b4927897b0056261c195925b132e0b544d7841706da03e40a581e5037e0754084836b24ee15ac39d89a70baa263c193861b12ea25b4008800f004200345f2878911e23a9c1e3926d079a221442b8c7b068a49d42d181ed248115ae193898705aa26bc20b924f12f60cac036802d005624cc49f8aff0f860db407c814b088b075494881e48533496c4cb82d5135e186c4c3841706560cf4008800f001a1114350892f073a1cec4998b9b15fe304c3c4836b0dee168c2b584a50d0a1dbc4d182990d391a86222925b132e0b544d7861b130e105c927897b065600c4008800f001a00bc2e985d507321d1c4c9898f12221a841b6836b0212091c4d18679133e11fc10b869b0dee1e244b0896711ee215c3e192251ef626f2350c86710c623444b08cab0b461e244d184a50dee1a82222d25b132e0b544d7861b130e105c927897b0656003c11d836b10ce218c43488d112c224fc3c4873b0dee269c2d183990e8e129434c826e864f261c16a89af082e493c4bd832b005a00ac008800f001a1f3404a81cd0386052c193823b04d60dac1cc88691d6e24ba193c7cd0386493c4bd802b005a07340a5809524b6265c4c382d5135e105c30d832b00de0044007800d088a0c9c1cc8299125e1cec4998b9b15fe304c3c4836b0b461bdc34284a5246911163e681c3249e25ec015802d039a05340a581a7012e496c4cb898705aa26bc20b861b065625d44b68011001e0084006876f131e15ac2e983991326244422286f70f12258442b886318f63dec80c836b24ea17fc12187d28f9b496c16a924f12f601b4016802b001a0794096844124fe05340a58099060a0c3c222c76f088a263a2b5c98f130e0b544d7841724b615aa3b7d25b132e0b544d7861b130e105c927897b06560cf40158011001e003401785d5125e0e7439d829f12661abc5cd8aff182624943c4836b0d0a168a222c98705aa26bc20b925b249e25ec00884d909a211144bf83990ad71f342eb4445930e0b544d7841724b6265c19e8011001e003413a839d0e8e1a8449284af048e1be46c142d5a4b6265c927897b067a) (ReplayFast.packedGroup 6 0x3aae3e6899f0022003c006864f24b6265c497873712762cbc4998c1316c624fc3e18be10286168c65585a7096a24ac75589410afa23bc8d1897b0ba2451a8d1c7cd133e0044007800d1222193c4ba896d005a008409781e1020203f41d185f50be23f5c34489bd23461f4a755c011001a003c49787371266304c92d8997195624ac2d184a5127a23a449d8be1126a23d4018802b0b1e3edc49385db03c23aac28151bf828600c401585a30c9a12942b285030e8e141282ec10120b906f60b0840f0379417631385a69f6f1f344cf8011001e0034488864f028606fc1c88389125e24a439b91b1042e24d45c38b51185a3eda4dec31f042a09fa13dc7cd133e25d44b68021063e0c6413d905d1379148692d89970f9a267c008800f001a2444327873712762cbc4998c1316c624d447a893d12ea25b401085a91c2e040407e82451fae2bbc23c8819116e1994290850ea16712bc23f90b29f6f4a6c29584791f6e18fc8df529b8f9a267c10b88f5185a35745c3834d06920b441f1928a8ad70f3c2b5529188121e62947c3cf065a3822945c7cd133e25d4010852b24cf11e431f87d0a4b3048c1c251fb81fa465a8f3c62d18dd478e63d8b68a127085c8f1873116a1410623a86510cd118fe4b6802106620cbc3d44143805a00bc0a1898f21264a2a0a1c011001e00340a1892f2082479c488873f127636cc49f87c31266304c0df863f135e47ec4cb928f094a16a492c80f913460dfc2639266a51f0c94018802b00e214142b2872b1bd61b5437b8575037e01bc00780990aa6153c3cd86cf085e0af28fdc011001e00341928031005601c48fd85050a0e15942e58deb0aea249c37b90ff0aa637f28fdc7cd133e06fc008800f001a129426284c924ce24941be823b1c2d18fe008800f001a050c497904123ce24443e6899f0e7e24ec6d98b2f251e129431f8c6123f6007a947c031005614142b28deb0dee1be434c89a28c7f0044007800d028624bc3e6899f0e7e24ec5978933182606fc2528c610b52268c07c84c706fe47d44c5800f001a004431f8929079e41040a1892f0f9a267c015802f08121cec800893f12fe1f0c152928d862e1132933d267037d47d60df842d0856026a849d0410022003c0068143125e4a6c4c987cd133e06fc015802f08fe1cfc49a893f11ea2eb461687c3212625fc1508261054a249418b864f16a2320406c834312f647d495152598f9a267c0df85a91c2e47ae07c8bd0a38318942d35041805a00bc820928a9f6f1f344cf84790902085c4ba896d004203649248fb705960a128dfc7cd133e085c4ba896d00420d247bd80d91f6d424e3e6899f042e25d44b6802108fe2d447fd87310ca61944296859320323dec88750418022003c0068143125e1cfc4998c1312762f8449a8c2d0f9a267c0df904112221aec10b8325133609fc478823b06fa10b4215809b0e164a3a820c011001e00340a1892f0e7e24cc609893b165e4a6c4c987cd037e410449286b921264a441be87cd133e193c0df800d047609743448c570dee26bc3cd860f039e47cc04d86371dad424e008800d001e4104492893f0f8624ec59787cd133e06fc037802d005600bc204926f053608ec1bd8c57135e10bc4c5832d079e450c227897b03aa39f2820c1bf00de00ac017928c8287003c00680112536264c0a189af237e18fc037806d0f3a41043ce81bf085e424a837c1bf081210bc79e898a8287003c00680110c7e24a40df929b1326470449891eb0e9a1d2c0a1892720de0dfc1c084090476496449586b70d56498a92cc00d0022003c3e6899f03c2036492c8c9f12fe4a4c4928c5712121f0c6065259900e2214606506f83c20364008800f001a03e409c880318262da42d9801e828700340078011238224c48f5874d2536264c4ba896d005a00ac010906f0baa050c4cb898f0296186c07c8b690bfe180c4678c7b1b6623943b686d50ae233ec390864d06460c7437f91f983b61f4a8f5c00d001e004431f89290f9a267c94d8993005a00ac92c8997256625ec8fc85d502861d044c7814b23ce11fc07c891116d2232c47a8bad1ff6164c36d80d3032a47aa959d259132e186c94d89930022003c006863f125203640f086032566193495b813922722da295bc011001a003c2b8892b0aca186c31f8929037e1f344cf8031005603e4080837f0702102411d92b5110a31ec69f85a318ae12944d186ab0a094ad60f0896d0042222c22983e1063a3fe2959d29b132649644cb800f001a004431f892903c203640df897512da008447288e111da201c5cd87c3027203e4080837f0812222c2298c6707c24ac618e903ca54b1cbc3c05259801a003c008929b24b2264a8e0d1c125370044007800d25364ac44d792a5124e15ec4cb81e10c3615f447792b30c9a15c48a385cf12554ace0df88e511c231ec5cd85a725524aae07c92aaa5630044006800f25364a94493857b132e18fc49481e1247624c43ce857d0e9a23bc2e78611131e4ac44728c52a5631f344cf8011001e00346368c7b1956268c9498c0712214abe20c92ad88361f4a954c75b0c4a1e1294dc011001a003c497929b124e18fc49481bf03c24aa439d893f0f864ab4498837f081247bc86183cd11e21dc421787a2a55b06fc1f291ef255710241bf52a9801a0044007929d254f15ec00f529d81f2)) (q (ReplayFast.packedGroup 6 0x23c2010c211065e0d22008c1030271003e06c8030801b0034008800f0f9a267c0df8143005625ec1c48929071a244410b8391125e1cfc49a8c2d196623c401689a300420dd48fa870b0d461a6c26386c080430034008800f0f9a267c0df8143005625ec1c48929071a244410b8391125e1cfc49a8c2d196623c447a802d1346111403680710daa3af41f5809b004248e21f5c70d241100860df802b12f60044006800f02860e4449787cd133e0e34488873f126a30b41c4892907d626bc10b8cb311e224f44748933173624ec5f0897512da00840d3811702ee0e141e381d304760f340ea89bd04fe388c1a6831901b63c5a038c7cd133e085c4ba896d0042199c33587310ca619442be8f7b068a0d244c983e30902443a036c00d0022003c3e6899f037e050c015897b071224a41c68911042e0e44497873f126a30b465988f112762f840368071078e05f408b838504764762038c00d0022003c47783eb135e0f3430a87cd133e0044007800d037e050c015897b072224bc1c4892907d626bc1c68911042e1cfc49a8c2d068a1cc48d886d5069a02d4477875b196624cc5cd888d12ea25b403887850f02106c20c86f70d96143428e85e50a7a065478c4445801a004400787cd133e06fc0a1802b12f60e24494838d1222085c1c8892f0e7e24d46168cb311e20fac4d78933173601b4038860f088a23bc77d875b078e1e041e686f7068a1cc48d886d50d96156428e44458c1e0044007800d037e050c015897b072224bc3e6899f071224a41c68911042e1cfc49a8c2d196623c44998c1312762f8447a8445079a0d341a2857d0e62264c8d8866923e6036c94583850ad708ec4de4445a3760f1a1f5c00d0022003c3e6899f037e050c015897b071224a41c68911042e0e44497873f126a30b465988f1085e24cc609893b17c200b44d1832504fe08ec67787090d460e144cb879b094a03e430785aa805707840a181bf0056260c1f58445131615ac008800f001a0e2c497838712221cfc49f87c30c7f0c9422a43eb8022003c006925e84f71da4396866680df45741f58e2280570034008800f005600b44d1806f18da30648ff800d0022003c4a087cd133e4a4c4888c071256173c35590ca80df22140df806f0c7e09ec88b838484f704bc19e802d1346050c0df826104f60e8a31fc00d0022003c0158941005a268c2bd8997253a09ec4d3406f801a0044007802b128206fc01689a3025e01bc498857b132e25842be88ef067a050c1e683cf11e218fc1d1826112fe0e141e38bb7838e049a4bfc1bf081210bc95489ae8c7f0034008800f1282050c8a387450ee109ee008800f001a4a4c7e0891080df09ec31f895500dd18fe01689a304f60044007800d183247fc3e6899f0022003c006929322fe2442037c06f00da0cf43b18407037e0044007800d15ea3b2c3ab8759135e23bc478842f18a245bc9418177246d09ee3e686d7133d00ae06c87cd133e0044007800d00560f844c78c2d110624d47db8911063e333a015c0d90f9a267c4ba802104f6085c01588c3118e2c9c42e8349069a1cc41f1897f0f9a19a44cf402b81b200ac2c9403188fe2edc849402b81b21f344cf827b042e41bc4028143067a04bc13a83a3005a268c4ba896d0022003c010800d090211fc23c892b0c7e0d2442c8b27237e265c30187d100561d1491d81e1126204e407e87a90eda194c36a8666805703643e6899f04f6085c01689a302860cf4097827507460044006800f08fe24ac355906f123220e4018802b0a1615943e6899f042e00b44d183250e5209fc5b8c6f716e146fe3558031005613242e485068c7f25d4010863f2347180c3e8506f8f9a267c4ba8021175a30b41a4834d07c6164c4bfc48124cd09ee4bf8fb7126a24f4611827a9f6f0044007800d037e050c1c791fe84f703643e6899f12ea00845d68c2d1f6e40648378c80805b0034008800f037e050c016838712520e3c497838d124e09ec4c987cd133e09d439b8935175a24f46118c2d01b2263c7db901919021f344cf8975004241be240847f0f5a1f240268c729f6f03643e6899f12ea00842c9848108fe11e431f87c70fa201340ee813e931f0f8410c834c84f70044007800d037e050c016838f125e1cdc4998c130afa23bc13d898f0af6265c755c4af0a4318442d1427b8022003c00692a7001a0044007857d11de050c0df802d071a249c0f0838f125e1cdc49f87c3127a23a44998c13070e24a4018802b253a326c30881010b4619342fa84a50aca14141478cd3256900b60068011001e09ec4a0857d11de1f344cf8911028606fc016838b1252085c1c8892724b6265c4ba896d00420784308852116ba326c2d18cab01fa040425a892b1fae46fc4728c6d23b114860068011001e09ec4a0857d11de06fc0a1802d071624a448887cd133e232c47a8d5d0daa17cc8a389310e8a1db213dc011001a003c0df8143005a0e44493838b1252496c4cb87cd133e244432780d92536201445588cb11c6240485981e1125604e48df85a10c1e186c34389af0dee41bc3cd402f81f20e12016c7cd133e0044007800d1222193c92d8997125e1cdc49d8b2f1266304c5b1893f0f8624f46118be1126a23d40a1802d005e3aac308861d11de15f44c98fb7124e0e8c0f0852106ba16841e68139027a333c06b80cf04f5) (q (ReplayFast.packedGroup 6 0x4bde39b893318264bdc97dc06b0b46364c97cc46909454bde39b893318262e6c4d8809d011602244b9808d0b0215f42bf91cf0b4e23ac508810101fa07ac9548dd505fa465a8fdc59f25ee27c497c89b1013a022c0448973011a16042be857f142223ac31292a9238207ac2d1841b083247ea97cc59f011602240468a190b0215f42bf8d21142223ac3ad86252552324c2048e3313f94bde05480a7011205540a6838925eb160409652f38cd21cc41a452f18a12463c28552ef89ae11ac36552ed87aa29ba975c6a90de94ba61c7874aa5cf0fd41e252e58976228c45387ab0f72082c177827ea5c70e04931837ea5c3006c07952df88160ccc4bb90ad07654b7615d86d0a5ab0d6c1ab81a325a94b6e1ab92d987e20fcc03c52d786b60d5c33b8679034614e496ac2e700f124563dc8914a5a7186c3c085a30a9612ea588c6c305ca2c4472252d18d5a2ea2967c395072e0142966c331160d4b2e2c5858912713c662f281b303163c624bac97515f54b2647b885722e619a2963c25f0d354b164fe80150026005c49c52c38c8e47ba960c783181e49f41788aeea57f2a447088a7ea57b00a4013866aa5771a6c34c84c304ce010a95cc6a1066a1eba95bc65f22e54ad620f8af925670dac37b8c64a54f039c077817ca547031c76b529d93e2005400b8013124d48fe195923ea5370cac1b5529386fa0e040e68126a333142c8cc850681eb030c07a528ba1f20dac1b68247020628e291dca4114ce29647b38a5aa1f32adc87c8a86a42b08ec3598a150d5a286435b8a052476485292fc75f11a948563a0806900d61acc37a877105161ab43a3808b011a37cc3cb925f24ce09cc00e8203242a1b4a933c06900ce10bc1ff525f8116022403483f51b96096415e835b0da611bc06185970bce16bc2c6523b8daa193c37b923aa4b70d6c0618e14a4771a2469f891b19f948e605580a7053e1d1c14d523783c21ce449f87c32413344c22751ff936202744b98773079a113c22a82ef23eb0c8c3e9406f843201ba8f9c4590b45473e0458089011a15f42d186111421442e39f893f0f86078466489331826163c4d8809d011602244b9808d08b2473c2c0857f0afa23ac50881eb0c2241cc0ca910aa39f116439f893d184607844d88973027204fc07e84db0a52120c44b889f0f521f3c105804ca37f1b5438d91ab8ee60f3422a51478e7e24f46118935185a09d426c909313e2172c1c68a0d228e27f28c8c65b067a02ac05391ab2322286432787371c2e24d449d823b11ea2cbc14f8687040e0c0437b8e3d169d464639c893315fe304c3848c470d363154506823b13fa0cac1b5840923221e6a8d5c4a5235628648ddc7090d3146ae05380ad094a1414238865b015601ac3278737126a24ec49f88f5165e1f0c33286690daa081c14f823b0d121bdc38d8ae909461dcc2e89195879a333c4f8400d801a46528a4c00d22911bce00686f2a2d700348d55155801a45aa80bc00d202d3c060068f00812300340484edb801a3b6a047c00d011d00fe006803e812700340494041801a0102021c00d0085274600689d09c8b00347224e15801a385258dc00d163501e60068078962700345894afb801a2bea58ac00d1629451e39d893315fe49dc609893b165e0cac4d8809d12e61abc50c864f16c621348a384b51b36104c2058aef0bde22528a3c64f0e7624ec597893318262d8c57f9277127e1f0c49a8c2d065626c404e89730d0e16a470b86fd06d2432e94b903ca12702744b9906f81b207844c7813f1ed61f240264f178c0228842ff8603175a30b4837859308b23c5c3008a210662477a837cbad0b2611fc50a86011f52288278bcc0b1e2d3ede3578a189e2f26c404e8973068e0d3419787cd1ec935ee29c849e99df1d6c3128780980f17440a649af8a62147216fc2df0651269e0ce817a93471d6c4cfc61517fd265e16b82bc931700344c5499386562f224c1c54322a925ee4bd892f0e72003449f87c312662bfc49d8db3126a23d4373891f12f624bc4758afb03061b5401988df10fe265c49c8993230a1c8c68e90090ad20c7419187d10fb2260c414894322f1265e0068041007e2eec1c28381122210241c4832521fe249a4c9c00d12f624bc373891f11d62bec36a800d0e7224fc3e1893d184624d447a86f707fa0104021803311be21fc3518925169e1bec103835d019603a407789271282078466486fd027203fc81e498b8dee1be44e889249307003439c893b1b66060c01f803d006621fc8c287231a3a15c4191891112563fe407f810b124e007c1c980e90b9605424bdc00d11d62bec1fe925512f525fe1ac835d072a08d24bdc00d007e01045ad893911d62bec1fe86ed0dde1b9c36a808f012200f449684410652105c4bd835906ae066c11a8bf3054623c435686b70eba249449586f90ae235ea4bdc00d07fa010c01e8093072e0e544938911046a0c941ae80ef09461dc43a285750a0643fc49591cf110d25d61fe877092db18bc20d87888f9b120423c8b04888b2d8c25a850f103106be327807100da050c0d741bf8b5215242d3406d969e251c03641af9fae2bbc13f82cb0f59050e122904d0d11026e08085a7035e04e2038c21500db082c583402d8b26085c010847906920d343988331032e199c3d782d10fa900ae0068041007e0cac19689391bea) (ReplayFast.packedGroup 6 0x2bfc3c2872f16494ca61fa8ce4a64f160c5085325857623aa3b7c76f0c994c8e1998ce6a6430d6c05f8e14a63f17bc508531d8596113298dc6d50e361dcc1e6844ca6330e14147837ea62f02b405384990a091fbe4d8809d12e61f543e887af10860cbc15687eea4e349c439b53158be62842989c7c31f814c466098520a61f183c6e9530b8eda2882981c79d1d1d4bde139829ea5eb15c423f872122f619926f3cd410f05356646a8861164927b679f92a892ef39dc135448b93da27d46ac83250e6a167c1b08659073a379c39f8935127624cc49f8bad1b66304c3e1897714020fd42454d598e6a167c1b0865913da0e742cf8d58a2571804504512394123a3e3008a209bcf1cd42cf83610cb227b41ce83cd13ea1cfc49a893b12662eb46d98c13091635665108601141202a4053808901da4bd40a6448b815a029c0358773064a1b5467d8a050a12142c26184a50916473c251448b88e2122c3398a0922460d724f6c08d011602242cf83610cb20e4c5c089ed07ca28841f183e1079a1ce44998aff24ee0cac3b986d50e7224cc57f893b1b6626c44b992191ff2461439586f7088634ee604869a93db1ce44998aff126a30b419580ab0152029c4c98347040e032c14f8e8f0299196605480a701124bda245c6a716ed08f62458a050e7e24f4468823d0c36439a11ecd591a7603e44f68a1922561aa44fa873f126624ec45f8be12616122c50289b10152029c04e808b011225cc0468659019602c40a689f10202011c8fd8de710624c443d78b81047a035406c87dd1f8e2824190859d0fa211c42b6900e9fab15fc9814de7891628144f68a191ab244ac69d80f90d5227d439f89330cb2186c8fd80a70152032c0a689f1008e0404058893b17c226c404e87e1047a379a32cc73f1266186c6ac8d3b13da286489586a913ea1cfc49d8be1126a30b4985865b091628144d8808b011225cc046930f26222e047ea87af0cb202e442683470eaa0f348528a20a62320c44fe80f9136225cc98889f101fa011c3d7823d064a3f1a987c48b140a27b450c8d59225647ec5cd8d3b01f21aa44fa873f12762f8449a8c2d261627f44d8809d261e379c7ea89f9262227c408080470fc208f618d823d05054c4605480a70712054a7eac32f1fa94c3e4d8809d020e1f84986c70108321e226f3c9b112e61eac3fe848b140a27b450c8d59225647ec5cd930b0d5227d469d89b1013a1cfc49d893f17c21f0c6f38101008e1f84380831b0f120be41414de7821a06dc0d58de6a61727b450c8d5922561aa44fa8d3b091628144d8809d12e6042c084873f12662e6c57f8c13260a186c87391fb15e210943808788a60b0cd411f9204a3f7304c93a4817884a1c0418d8243102d44ae4f68a19142a1cdc4998b9b0c36122c49a88f5140a34ec5d6893b17c222fc609930514124c243c2878105fa1bdc0db8c2d13620274045808912e6023493a85a315de1f8425284a7225627f48fd86a3170209846ab89f50f5e085c0588331069144ae4d8897302120d9489551fb93da286450a873712662e6c30d848b126a23d45028d3b175a24ec5f088bf18264c1450493090f0a102449e8c2301f20e141bf823b04c20e244fa89f123f6011c14180cb088e04fa982c0f90152029c23f92750b26370c065819513f205344f88103020204cc4fe84e50a4a4c1439687550eba2d445108a01040e0b52982c9b1013a25cc3c2878108120bf41c28aef047609843d689bd13e935662458a0513da286469d873b12662e6c609893b117e2f8449a8bad0b3e02346ac8a150c364c1450493090f021bdc34c857f09a14c260458089011a1d6c2be8a10a60b03e44d880a9014e02744b9847f0b46164c25284a701960654839814d13e2040c09989fd09ca149434f823b04c227d403882809ab327b450c873b12662e6c6098d5914421d5430d87810dee186c739ce730b453566373848b13da286469d80f90e7624cc5cd893b17c224d45d6859f01160224046867508e24c145c08dc31412124c268808b011202342be8a110eb618946ac4dc38152029c2c980cb01b2370a982c677040e19d423880f9140a02a4053806b230208a44fa9305141212742c98465019605344f8804705024c1e11d869ea60b124c98152f782aa054c05f812ca5cb1b9c5104d3b8c3634aa245c61b0e6e24cc60985a713da4bdc69d87371266304c5cd893b17c224d46168bad11ea03e450c86af13ea186c50a80ad0152029c24589f1029a4b9423893050a054b96065808b011202342c98a0901da2e0410b92f2891703e450c86af13ea186c50a84d9136202b4053809d12e601ac081810101fa27f4982850308e2122c50484a30b46164c22b819525ca1cb433286690db201c2972ca19136202744b987810f0a1bdc37f86a304764b92982c4a50b45122e24584e9260a1e242048e3326054c1637b86a304ce4c0e2c088ea9a77186c05680a71a761422980c73b25fb2c5c49952f793da286405680a70d4e14242528c310c36168a4f6c9b1015a029c04e89730c361cdc49a893b12662eb45978b9b18264bdc97f8a0525fa28242d385a3094a12d425b8d930a1211c435a859313ea41cc37c87810f121cb40db89eca5ff304c65552fd8932364c58b52f78c361cdc4998c1325ee27c497d80a9014e473c65585a71b26281407c8599180d)))) (q (q (ReplayFast.packedGroup 6 0x27d406c85ff00594e560458089011a4e549b7ca0d26f2160c9b753958eee022c0448069011a186c682878114421d6c508938505760f2c97385eb168e1c5c6668267272708e4102538ba71628326e6c57b1b994dbe50892fb8c2a1e026e6c6591b8f02242be85810afe349c47583cb04060df41c28391024d25de4bb8a190c9e4dbc50e938b141a186c3c4896112ce23dc4038c6d10ae31ec69f87c319561a1c34484a5096e12d411d8a05141a286432780ad014e4bec50485cf1b9a140c35b847113ea19a4192821721fe371a97dca050c36196432d89b1013a022c0448973011a163c5b480f90c064bec5ad85d5170227c47c580fd0bfe06bc849538b8116022404685830af64dfe50885ef14114de60458089011a4de29b7c08b011202349b749778cb2022c044808d12ee27d46668a1d26df1cdc4998b9b26dd4dee5df8ec892ef4dec4b18db312ee288436b8d1c9a4b01a40338357046a07fc15d83811a4a03e42c18b6914193b060ff823492ef4dec4b387c312c636cc4bb8c8f879a3e924bbc7730daa347232cc9fd0cb227d44bb89051432323c9bf4d898db61f42482c4170c9e091c4828688991f25dc32c89f513fa105c1928c8f110e22046d98b9b0e521e242b8861b140a35445064c8f8cb227d41928977271e1d8c4fe8417136202740c78453089a076c1e687730daa1c8c760891b122e1cb4397875d11ee218c5cd8667240a319c10a821704860fbc43ac87515dd25de37c8a19271e27f432c89f512ee258460c8739143a259c3e189631b6631ec20b89b112e60c94380931b21fe063c229844d1bde33ec4f881db0c923fe450283e11aa217544fc8d89141925de4fe808b011202346448a1112ee1cb49c549778df22864044808b011a27f46448a11271e1bdc3bb8441272625dc647875d14024e5c9734977a71e27f432c89f5082e022c3bb8089088202345c08055042e28049ca89770d9a4e5e15d938492ef27d4192808b0daa1dac333897711ea1a6c48c86ab19f628129cac76d0ee21b541e691c8a72727f49c7865913ea105c3bb8a1d0e7224fc3e187a3064a302c2264c8f8112022c0468c89192a323a9c8c64b08a53b067608d1ca71f28849c6c089011602342f98a110c0215f4504538b992a42d29c4c24712054e1e50893858b16162447553838156029c15281ff0545322630a8c88a70311ac269537f943a2efc4fe841726f7022c044808d26df1e0c3c4875b0c36323a85ac5831419323e9938a0c8cb309d44fe84170eee26c404e89730cb228743d18739126a24cc49e893f11ea2e6c57f88e90f86319c85a81e1191e113c22983cd05920c743ee87e115de208c418936f0df21c6c4a1836d240a03ec1298fa303da343a9b7c9fd082e3b243b88a20a16b287439c893318262bfc5cd84170eee4dbc50490b520ea1e2285ac6f70df228649b8861b192a1cbc2d190b524094dbe50e87391266304c5cd858f26de283430d823d0b461e242eb84a50dee1be46588a18a6df09d40458089011a167c9b78a0526f63754993537b8dee1be47448a18991f105c31081db191d4dbe39c89331736319c49d88bf1b6624d447a809d12e615c423f84e509be01243e387c911424dbc25e86f9230a402436d86030f594dbe04e89730ca2410465682cf1ed519663bb80ab0152029c0458069011a4dbc504865926f627c41cc85cd02aa4d7c5d58ba918221e843568a0514321c5c37c864f25ea1b54366877306aa0fd47b4829aa6f719649b78a0913fa022c044808d26f64df630a9326a6f7078413a8417013a25cc9bd896112ca259c47b886311d21f0c301864d089e114c2b7856905921c7c9ad87d5248e209c4a1537b811602240468c9326f31d6c9935377882e234c63d87c311ca2584647465993fa283430d865913e24dd66d28d230e5e31ec4b08c948cb34dbc5048a0d04ea27f420b812f073219642ea8a0508fe4dd430d8b9b18261e2465585a30dee286425286ad0d314dd62b8861b136202744708917110222a4912864d0bfe139426f81db009212ac3e3935b0fba1c04394536f93fa4dbc50285710af628349ba89f10ba60e6432c53758c36105c0f0932b26e72384326536f93fa105c05680a70116022404685cf18221adc5c085090e9e0cac252839913e24dbc9b8c57b14194dbe30d8b251a723bf2596c6d516594db6065834701da27e29b5c3e526d30cac1a3536785f62bba9b2c08d00d615f42c0857f0a3a2d1c47553638bfa17ec3d6448f8926123a9b0c785036e169a9afc0a9014e019c0aa8153017e03da9aec3910e9d362605480a7072e36240a9535b936202744b991f5863a47d29acc6df06461c8a9abcae10b514d5633a867b052a1afa9a9c6d50d954d46352874aa69f12bc58b88a8a69b110410183ca9b8301ac37b8dc10d9a146c4ae9076a6971c042128ec8a6930f9c36f8eb29f17040431785a68a9b15347c54bfd98262e6c5fe53479362027420c841b15dd4d16114835c98f311c463c53258f021bdc366851b26494d0e1038280a42f1d6490b53418b0e03cc1ae533f864a3be22a1c5430a9a1c8299ec207169d4cee20b8b24a6731c045775337809a04fa571c6a915c54cd61928d659aca1132999c08b011202343568ccd24721a644fe8dcb0476129474a8b80a66311bc28e858b11d54cbe06c89f0a65b3da4366532b9736) (ReplayFast.packedGroup 6 0x32b22dcc659144a196c05680a700d616e426086bb094616c428545b981160224046806b0982160c2c385bd0b7214744758bbb0f362d1c21c4691811a11b426b45b5825e16d450288750fde27e46668a1d1ad61abc39c893318261a4490484c90d2a283473d89fd02064e2a904d209015a029c35185030bb6022c95d83a104d64be600c81ff1c294aee133926b8b0e161447552098cb601ac97c46918d261a449cf4d6b999a21d42da8a050cb22894097865b0e124822666c659144a1c2443a85b5140a1aac3f789f91ad61964512865b015a029c03586990986128c2858ccd24d61aac34d865b04ce4aec1c580c3136949ae35586990d363544506812f011627f41358103003207fc9c58e1511a61d14434879708120dc2666c659144a21d450485b5140a1fbc4fc86ab072a4c0c3a547ef8b6a28146b58659144a1c243f78a1d1aa21aac506869924d627d466689fd02060cac1b78d39271549ae32c8a250e1216d450287ef143a1aac34c84a51aa228349d28875141235ac10b926b0e62199c47e884123b149ae06c834910a618046098a210b46183c6f947ef8cb228943848875141203642da8a051ad604bc32d873524121abc4fa82170e7224d449d893f11ea30b45f0910d25e60d346a6827f08f20b24398832d06620c6c30187eea41302b4053806b0d32311c26185db0946142a4bbc9770a15243e195836e90eb15fc32c8a250e1216d4502808b01120234035857b26ca15f42c0851d0c7a23ac369879b040639ec21c45b59ad6196c32c8a2500d201ac26c8875143a243c4fa86ad0b6a1bd4046806b0e121b2c34c846b09a247e62c1851c8b6b21d450e8d6b121e27d43568659144a1e743b887490e961c2469687950d361a6430785b5050e4ccc506490f83c215c404e8973008e0c949ce8283107e2f846368c2316de221c48d813f201e138c66790ff0e561ca40c9847d05a20bf48af48758cb228948fc857103c21cfc49e893f11d21f0c326860f10ea1b54384879b0812482243ac57103c21cfc49e88e90c9a183c49f87c312662bfc49d8db30cb228948fc87631ad626c404e87210e56150c37b831d06461e6c204844f032e243c4fe8f0906e24a6c1f780ff10e9243e2b8873f127a23a432c893b1b661c8437b872b063a37bc4fa893f0f8622fc13086a3094a243a8fcc7350ae219645128a210dae1e940f0873f127624f46d988e90e4249ac32651cf936202744b980ff01f62bc27c0c57b239e28326b5d1f9140a15c411d93a30d4612947c08a1d0e7224ec45f84df08fe28240468d6b0daa1b2c235857b09a14e9e32981ed0ccd4d1e4d8809d122935ae32c91f9140a15c46b588e512363e0450e823b27461a8c2528739127622fc8c282fb110a243e26f847d121d245648a8706921f1cac512867d013a25cc0f083230c9a183c2a1879b0e0e10244879347089d3e066b5891b23f24e8c7c093a58cb2289436a86d71d9a28827c0c23b0d361ab44fa8f81140935ae8fc8a050ae208ec9d186a3094a1a6c4568c1909c61ce40238d6b14394e8e32c8709144947e611d91f913fa39ee32c8a251cf6287439c8933127e304c3e1939f271603e41c28409085e280486181e108a627e41928bbb13e94e7e32c9273144947e69cf8659144a08ec08191f8a73f1964512823b1cf6287439c8933182649cc9c5c4a5099216a450651f9941a13249394e7b8cb228943558e7a85f31c1476482f926dd127e2ce857f093d37361958b2499e735043c449778a1211942514659a716186c67989f123f228149d18dcd12ee1964666939ea7474e744fa53a18e8a0dfa9cec04703c20c942b8864d11ca239c63688ad1b660a14807866319f547e66e689770dee19648fc939f0d561a6c1338fd4a3f319644bb8dcd0dee022c044808d141217bc50886f914321aac2c592ba9a4b17bc9c34cf38cb225dc6e686f70eee4e7450c8ccd19e6282474787770cb225dc37b8dcd273a2864666839119e627d419287010c360d8432d808b011226ac50293a123f2169c07c8be3087e0fd469251f992ee1bdc6e68659273a28642b88777199a33cc50489f5064a1c0437f861b136202744b988cf18f636cc4728cfb0c9a180c2ff86db23f14e86504847f136202a4053808b011225cc0468b811a3e085c0a5803101f2034c2d388cb119e23d45f0866904fe194c7d1882f04a933ce6c6805519e54e7e37c8a189b9b373450c939d8df225da9cdc2cb05a211529ccc08b01120234993c5ef264d37366e6938aa0e3187c8385347832e1eb26e6ca1d0cb225dc37b8737127e1f0c49e88e91266304c49a88f50cb626c404e89730b3e186c11e86ff0e0237349cc812f03c2176c326858f0ade1c7438c845508a6065c20d93471dfe22641668e38a733281411e861b12ee1bdc39b8933182624ec5f0809d12e627c42e88a090c0617fc2d184a50d321a8c357823b13ea0c944de82830f5a4e5e3e4804a9b9b13642d184a50d321a8c13086c099e74d9450049778cb225dc2048dcd143a1cdc49d8b2f12662e6c679539581f2046c92889f0a6df193c3444cf381160224046936f01160224046861b1a561e046ea80f90e5a28441c29385047638cc6794dcd92ee104450086590812196c4d8809d011602244b9808d1b9a28249ca896111ee230442b8c7b27162da407c8be306fe2e041c8838f13e2)) (q (ReplayFast.packedGroup 6 0x1b6432f87d111aa17bc449511786561ce449a8c2d20322eb449986d522160d1c1e78f16a21723d406989b1013a25cc2ff85910cd6199410c82110ca22c1a78bd0190cb202744b9898f069217fc2f787d9111e480a743c08d011602245c080cb23bd371e6b58dc71d0e442c78b8bc0a2171964512877124ce3f54849c25906f93c5e065808d011602245c080f113e228249af8141070208ec1308a191e2e385a743c0cb011a022c0448b8113fa0cac39c8935185a477a6e3c08d011602246b58b8101e227c405480a71cfa055407c85cb0e72283449d89331b66304c0df85a70c1e187432c8a250f2a1e6437b84091e764024391923d26b535ae3b687710daa0f341fa8d6b13ea02a407889f11b8e28241c98a010156029c045808900d2023439c893b12662cbc57f8c131d0e038c1aa82a505361abc11d8f6914324dbc37b86d30bde284428d88eb04b2384c4fe4e87815203c44f88393014e022c044808d1cfa055407c85cb141a326c5088e7b86b608849c24dc7872617440768eb89ad719645128737064a24ec49f8db30f86359266cca1d0ae21db436a8cd913ea34868c18dee99eb085c39c893511ea30b48ba4cd9943a1dc4034876d0daa15c40338cd9141233d439c893b1b661c8437b936507fd33d666c8a090cb228943b686d501e227c405480a7072603b40aa814b0b8e03e45068add040e1cdc68789330c9e304c2d38a190e1249a266ccb8f01e227c432c8a250eda1b5466c89f907261dc40458089195a41143278207143234b467a8dca99b311fc2b88739126a24ec47a8bad117e1394666c47f01e226c44b98cad1ff60a6432986510b7301240698e8681e303c49c745b58dae4622078c0f1164e24ec39b8a1d0b72333432c8a2501e22c9c49d8737143a23f43e181e10eda1dc41e6844f08121e64307845505de2174045808900d2019c0468b8107fe336410b85b513e933661a2834d065603644fe8a090af6371a2dac0f111fa21748a68ccd11e6304c2da8a190cb228944d8809d12e6081c10887ef071e27f41958415068e0364504857b141a465c77e4ccd81e22c9c49d8659144a4e3c3ce8d7492a712dc8c6487589ae140a078c0f1271d07663e190fe81e3196451281d9143a1e743b685b90daa16d450c864f025e1964512808b011202345c08d5d169e19944fa82070fde03c41c7887481e3196c05580a700ce01ac14f92390d6e281423f8a09093e1604078487593fa11c42da8a190c9e02b4053808b011a08ec139828f003a1d2466c8a0d09ae040c282919f095e28123f7c0ab014e1d2c3a69215053516e60f08659144a1e743b68771079a1b54045808907ea28042dc89fd1b960ccc2058797089e1bdc442888710c636cc5928d1d0e4228344fa8571072a398450245b98cb228942da812f0cb60e2c61b874b0b722d6c90a86bd25c6173c97c45b98b6634820ecc5b514321cdc49f87c312762cbc32781d90b7207843f7936f0d0e08ec43a86d50ee60f341fa8455089e28041928409081627d44a989fc90eb16d450c864f169e21d433247ef83b216d450c8737127e1f0c4998c130c9e07848df8b4f0cca21d47c045b98e6e24fc3e1808b011202345c085b90fde07848df47ef811a022c0448b810b7207642da8a190e6e24cc609893b165e193c5a786650fde1a3443ad10b26e11fbe2da8a190d0a3e022dcc1d90b1e16d450c8737127a308c49d8b2f1b66193c4d8809d12e64dbc34390090b7235745a786650e421c8c9d3821908b215c42b482ed0906225c44f882d0f521f740328251020a33522dcc5b514321cdc49d8db320122cbc327868726de24fc3e1893d11d2308c49a8c2d136202744b986d50db61dcc1e6914d178a07843b78987111615240dd915f0fc2465c66a87ff06d204420ecc08b0112023450485b90dee1fbc5c081d90daa21d20ecc5b514321cdc49d8b2f26de36cc3278cad0e421c8c2b482ed03b121d639b8935185a2eb468980d91976198c1a647ef8b6a286439b893b1b6616e437b9009165e193c343936f141224fc3e1893d11d202744b9833d0fde1b5436d8773079a07843b78987246e180c8af47ef8b6a286439b893b165e193c34384a526de28246d98735025e02b40538b4f195a19943908723274e281423884790ad20b1c13b821b0a06208c2ed88a10b3e12e22dcca090b6a286439b893f0f861cd432c8a250c9e04bc05680a700ce16e43f789f910ea33345a78665040e11c428185db1ad64d041e6876b222e1e5a6b5c08b00d2023403587730d9a1b2c1fa82bd003a47e2666c7350cb616d409780ad014e022c03486d50ee60fd436686cb14020af4201923700320804282840b1c2a1aec1c389fc90eb16d450c8737127622fc39a865b0c9e02ac053808b00d2281435c8cad16a215c423f86d5040e403c366877313ea0fd47b4829e8fdf282439b8935175a03643f7829914091fbe2da8a190e6e24d46168a090b7224f461184d90fde357484947ef89b228242da8737127a308c49a8c2d0e6a196c05680a70daa1b2c20185050d7609d484945b9941216d450c873712762cbc39a864f01160224046806b094a1a34343823b05f61bec34887ef09b213042dc8b8103b21b548fc86ca83b316d450c873701b224f461189b1013a25cc6ae8b4f04323dac81e87c903b24cda3f7ca190c9e0234502938126a6) (q (ReplayFast.packedGroup 6 0x1241918e568fdf16dc07889f10cb228945d585d5140a15c46c68a0908fe0e5c3b6877110ee032c1aa85930fde230c4fa8db31bdd21de36a88770dae4c2a43bc5b70cb228943ce86d714411dd63ac8af68b6f0224045808d01e227c443b80a9014e27e450e938f0e6e24cc609814b01f216dc4fe811b141a326c5088775170224fc3e1857d037e169c504861d1a5e036c6e386d50db2191c8ff4dc7811a022c04487751702036c50e8737221624d2697c0f113e216dc4fe80a910ee029c4fc814b0236283450e938f0e6e24cc60980f90b4e1874044808b011a326c508857d141206fc3ba8b81127e1f0c49d8db3126a30b44d8809d12e6263c81e85ff0c06191c322831d1c8247fa4fcca1d011a022c044877510ee1cdc4998c1301e227c405480a71a3e25dc2be857b02a6284450680f9193525de2cb8d1e8eeb196451285b713fa21dc50e8775271e1cdc4998c13126a2eb407889f101160224034808d12ee1dac1fa89f906b6032c0768a090b2611c423f85ef140a28442c18a0d199a0dfc1c0878f2659333605680a701f2050469785a893f325dc2db89fd01e227c450e88770e6e24cc609865b015a02a4053808b0112023403583550296055407c811b141a326c2d48a11094a15f49c285891cf6175c0ff84a30a0a4e7c35d4977a71e196451285b713fa03c44f88a1d10ee1cdc4998c13126a2eb447a808b011202341ac877306ae469406586d5040e282414c8b4f0bde281450c8a110e124e1413383810d4603e49c545b790ee4e3c32d806912ee3334204840b140216dc4fc83f525ce0d5c6b5c201046916de32c8a25199a102c500840912ee27d41928a1d06c221dc39b893b17c224d461680f113e202a405380890656085c13f8993069208ec12383cd019628640a581550e121a8c6ec85b7025933369c78a1d0e6e24fc3e1897713ea0c9422683cd08a624ec6d987730daa192c6f74977a71e287443b873712662bfc49a88f5199a28044bb823b1b8e0dac94d8d6b13f2081c1fa83569b8f33345008877271e102474089f907ea371c1ab4e81a71e105420989770476287443b873712662bfc49d8db3126a30b407889f1136202a4053809d12e60cac1b780f90296032c4c78347079a0f8c2218eff1d3d25de6668a0110ee287439b893511ea196c05580a701160224046829b040e35ac4bb84091b8e2e041808e811325371e43b938f0112019c1fa822117e60d64060938502f935ae9c787310656199c99489f892ef029c05588770536081c1518ccd14024e3c50e873712662bfc49a8c2d175a23d407889f101520db407c814b01960d244fc83f501da25da666d38f143a21dc39b893315fe24d46168bad11ea03c44f880ab0152029c205833306d60db411d80f905460a6c0a58207019632cc4fc80ed06aa25de3b98a090daa0a645a78fb7140921de50e938f0e6e24fc3e1893315fe24d461680f113e202ac05480a7011602240468877140225dc4fe833308160dac1b6823b01f235ac4fa8393170232cc1e78cb7040e08441a3898703be0a7c06580b1029a3c5c6e38ccd14093c5e07889f10cb6282406f85d10fe61ae4416867d04a535ae4fe893f0f8624ec6d989b1013a25cc8e6832504860f341e883d319821dcc77f8df092ef03c44f8808b011202341c4838d1702266c4fa4877943a196451287371266304c49d8b2f17c224d46168bad11ea03c44f889b1013a022c0448973011a21dc4fe8389071a10bc5c089f5042e0c9413f823b070a03e408d8a0d193628442be8a09221a169c01685a90c1e1874069879b0e12286432781430482465a43bc3a5143a19649c78737127e1f0c49d8be11b6603c44f889b1013a25dc4fc839307ea27d43b983250daa1cac3918cfb0a8a15bc6608877268e1f7412387c71a03012c1414877a71e0c9449f87c312762f843b1809d12e6104c121844d031e26f41f7c87707dd25de1b083a5143a4e3c39b8935185a2eb449987630cb60cf4195839d04ea35ac50490191a02333450289770d5e28648a3910b1e2d30e661c8502a28f193c195938f143a1cdc49a8c2d203224cc57f893b165e2eb43b180f113e226c405480a7013a25cc36c86db1e2e1f543e880cb01a6053407c836f22f2093437d87af205f12cc3434977815a029c0358976999b24ec45f8935175a23d4078809d12e611fc2b884e5199a40bc0244d0186564e3c50e8737126a30b480c8361067a0e7413a893b117e2eb4499876301e202744b98f1722161b6436d87ad0f9201246e38d011409371e32c8a25271e1d8c50e9147232135ae1b0833d073a09d41958a1d0e6e24cc57f893b117e36cc49a8c2d01e227c44d8809d1ad60f344c9936d1d0e171c2e88a0d140a49dc2b892271b8e198c26f84e50956390c0244e878152029c04491170299371e49d8db301e227c42e88a050ae21c8437b93649ad71dd432c8a251ad61e3c9b24d6b8afa349c1e34cf585761b323bac775271d3366076835c84f70f9410b917f12aa2e3c13d4775943a3364502808d011602246b58b810eea27d43b687710daa0f3467a4775811a022c0448d6b170203c44f880a9014e371c1c689fd06561ce449a8c2d1d0e1dd45048c07222f16042bd812c8eeb1964046808b01122e0439c8935185a0cac3b1809d00d2019c4b99019222e1dd41e683ff13260d1c1d282192216) (ReplayFast.packedGroup 6 0xf341fa8dcb14021e64205860f1c61364e08181e10c364ddc5b44d4981e228540358a050d6233344fe808b011202342e48749271e160c3ce8a1119122892666cccd1a4b03c450a806b140a126468d8fd50cf533368918a1d141203c450a806b140a349435a873f13ea24d449f8325175a1f0c68d9399199a3524892867a999b28348918a1d0e7e24fc3e18933182603c450a806b140a1a9c50c86b513ea0c940458671045209b46c9838925c633348754d93941a27c42ed90ff1b261024895c02f0b5143ae1ac837d079a10242264d4986b60d741c491949a4b28240458089011a34949938a0c9a4b448c50e8a090e7624cc609893b1b66167c0788a1500d6281405680a71a920e241c385db13ea142469284a50452168c33b86451be135265048a1d0e7624d45d68933182601ac50280f1142a02b405480a721d644ac1148d490b46169c25280f90a0a44940a5512b81e2285433c912506b543ae50480f121d62852891c0f1142a01ac5028db90716282486c90eb9a4a40d600c82291c2934960458089011a34926f6c3e51acd36b620b824725352db6234857b093909e66898344847b0f344c9406b81e2285481a806b1a3613649c7876d0f4608f435286770af609e211ed03500d628942b8823d08e228642bd8a0d11d7186c875406b9a362db450e8ecd144244ac68d8b6d143a3b340788a15047a01a4033808d00d6124c2be85810a3a23ac96e84051bd92db668d8dad143215c411e8471224628342578b6d09bd448e2bd9035847a13640358469093937b60458089011a15f450887730be628826d6c23d09b20234035870915d21b2c24e857d0a3936360788a150b6f346c33b4279811a16042bf84d111d607fc34f423d847a03c450a8d1b0ce908f60788a150b6e283411e8a1d0d661a944fa8a19095e09e468d867b045235242d184af0ae2022c044808d119e22fc271804713e236349c2937e9a93022c044808d0c224e1a13cc23d143a16dc50680f1142a40d40788a150d6627d43528a19095e26c404e806912e619bc4ae823303fe09e45a98c130b4616a430c861d01f21b3437b86870d1e19541238fd713fa03f46a4838084f303c450a86a5143212bc35989f5011a022c044866f00d208cc00c895d0ae202a405380671152138c02389f104f2241c46885a30b52184407c8a110afa03dc0a58747029909e625785711152138c48b86cd0dee09e43944d69962e37b211ec5b7141a13640788a1501160224034808d0e6a35a435491230cde4644512861b047a175c7ea8b8104661cec0018019126628045cd92dd1b5a4c249924fd581e228541148fd4a323023403587090d9a1b2c1009330a31311bc28e512381e240d450a4d6981e228546b490358cf6346e0788d1b142935a62db8a0d14320234045808901e2285439a84d90d7e08bc5c08737126a30b414a828b040e40d4512912313fa35a48a3c42f06f9448e046808b01122e044c983cd22160f94510510b81e2429450a50358c3649c269ac5ab16c2313a693c7312409337608d8389070116de0788a1500d215c46938a1d0d6627d42db891b19ba0c946f787290daa1bdc58d867b04021b3268dd38d25c933764fa857119b9340e37e903c99bb03c450a8def0daa19ec114926a8b6f349c50e80f1142a1acc352859f0af616dc69f88ad10c631b440388c1141228644fa85711a0627f481a838b1a36011c807847b08e6347c1038229050a0a049718321048203e466e813a9a3f3854990801925c5340e2bd8a0901e2285435989f51a0627c40238d349a0703c450a86b313ea1a9450c82470152029c1cb85cd02aa054c06580f906de1cc4346859309b634d22dbc863100e282450c89f50b3e02a4053808b011202345c08d030656091c2db836f13e203e42e68d1f0299340e4fa808d011602245c0903501b2340a693c8f90e6a15c488586d51a4e28943d1876d14421b7436f91229a4f442c36a80f1142a022c044806900ce02349c787730cf60f34103858324d6349c114820117020ffc4c983cb24ce27f2891c08b011202349be89610eaa487447289b1013a25cc303864d0f021eb493e9338a217246c2b8938d0e4228840788a150dee1b9c366867b040249aa7dbc95d0d993c5e3aa8c949dff1d649094aed8eb20f6c5764e8787aa47324bbc6b312ed3a0620b8b4d192539ee30f8c6e9bb303b46e3c39306b532fe1178cbe9a5f0f6c3b449f987aa3aca4bbc5d310ef0e643a747ef882e4a6a32cc2cd059209fa2dbc247065615c40238c6d10c622b4141828106de403c271831b0412116425691ce81e316dc32c8a2501e21e749c740f1811a022c044897717021fbc51088770b6e03c44f889f91a5e3e243a689fd1d0e0e6419580cb07ca27d4576936d042e1cb46534d2f8fde448a4fcc5b701e227c42e9912a92ef1fbc51085b701e227c46c6912a8fdf16dc32c8a250ee20f3443b80f113e2022c044808d0fde2e044fc8d1f12ee15f42bd874d0c7a0e643cc89f5081247224fcc08d011602243f78b810cb228943b883cd10ee27e44fa821722ee221448d933493f3196451285b70eda1dc407889f10152029c04483990e9a1d2c0a585cd242a031c096926706f91fbe2db887701e227c404e8973072e36345d58a090baa281423f85710fde0d6c103904511f623d45b7891909ca37bc67d85ff0c06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152038c02700e11f3601387cc93e300ec8cb49b18eb242024cbc0391fad260e4d08fde92e70e9478748758eb244122a3c45f0a8d1a462b08eee8b7b1d6469745b7814a260a1cfc03b22ad0dde3ae8ee2858b1d7471a4279858a43720a2c3091ed103c61008996815b03148ac40ab8ab21b4a054c067002a004c00b8924814f2f54046409d818a2eda046c0670026005c00a89d08117294c1308ad08113019c61e406b802a405a034cadb16d22aea033c06b140a03c450a809d0d621ad43538a1d13ea2864192873712762f8468d806713fa091c13f82070cf611c424c84f51bc1019e0788a1500d6281404e86b1143a1ad44fa8325011a022c0448ccd17021cdc68d893f0f86019c4f88ccf079a0f943b98a2080cf03c450a806b140a027435386b5199a346c03480671412126443a867b003a08ca033c0f1142a01ac502809d0d6228740338a0d0156289435a808d011602246668b810e6e346c4998c13126a30b403480a709ea19ec1038233196607fc500842f028a0e12053c067141a163c0788a1500d6281404e86b1143a02ac5128ccd0d6a1cdc4998c13127636cc4fa80a9014e4d7c05680cb029a03e41bb85a724521bdc3228dea815b03c450a806b140a1ac450e86a70e6e24d45d680ad014e164c23886910a05019e0788a1500d6281404e86b1143a1ad466687371a3624d405480a700d2019c2bd811b0b9628240a680cb01ee320400c8471025708cc33d40ab81e228540358a05013a1ac468d87770f464e34985409d813a02340458089199a2e040358a0501e2285405680a7015628746dc9123141227c406c8279144a04ac50685c91aa2160c9bc850b1432284423886f90c2a32047ce412b84f228940358a05015a029c0958c130c360e7c73c85a284f302ac50e938d14421e7413c412b81e228540358a05015628746dc8a09011a022c0448ccd1702027489189f101b24e34510812b10a6122e872834c873f03c450a938d144202ac50e808d011602240358a051b72282404e8c1304f21e743a28a2516d203e42f78d1b142219dc2de838084f303c450a938d144202ac50e808d011602246668b8100d628146dc8a09013a448c4f880d902561d2c3b8838f079a27d480e834c815735d4046808b011233345c0812b013a02a405380691b1a0e7c196873b140224d4499893d127e30b46098c230f8609e41a680cb01b227c42458a0d0b6e05140a5838d13ea08cc19280ab08a905160458089011a03e40a28b691936289450891470b7b07fc9c245b780d6281405680a9014e37dc284448b811a022c0448ccd170201ac50280a9014e4e542e5814c873f02340458089199a2e040958bc904f34e3451083cd221504ae0788e31142902ae0f5808d011602246668b8101a60d844d8897303b6191c2d19101094a1ff468587ab096a286204ed38d144202340458089199a2e040788a1513fa0cac6e08a1d0e7624d4616809d0b6e02340458089199a2e040788a15040e19cc13c409d811a022c0448ccd170227f46e08a1d01561cec4998aff00d628141cf8a090256172c5069277065624d46169019127e1f0c60980f1142a26c405680a7013a25cc33c8505040e12941a285a307c217fc7b586190c8e4d6c577841308a50e7e6e08a1d0e7624cc609806b140a03c450a9317094a3e02095cccd1b8227c4046808b01122e044fe8a1d0e7624d4616832b01e2285406c8d4d040e19e42388c808157370450e808d011602246668b8113fa01ac50280f1142a02b4053850b0a122ddc2388a090e7624d45d680ab09922834245812b1b8502ae6e080f1142a01ac5028b77015a029c28584711bc227f4046808b011233345c08a1d0e7624d46168509065602ac0548067231e372c1cf85bd029a032c07b83490032081c97b4de1811a022c0448ccd17022874504873b126a0e74640935f265d37064fe80f1142a38c40788a15271a2884046808b011233345c0806b140a36e4504832b0bde28446e089f101b207846a6885b184604e408190b49b8337844b080f1142a01ac5028db9199a17549af839913ea449450c8d5116e628343ce8a25082e186c3c48d1b1b813786046808b011233345c080f1142a01ac5028db914120cac05480a710ae218c6b383491a9a0f3406589f10baa05343b880f90f3a37841b65125864a02340458089199a2e0419582471a3609fc7668837144a2bfc902512380d628140788a151fab0e4486c4d759412346c6ba4e8f8e5a1e02718c2070b6d372e0788a1500d6281435a80ab014e022c151938304e535d60358a0501e2317450a487580d628140788a15015a029c04684990af6174443a4d25883e3c22666cccd12c2306469280f1142a35d4718926a9aeb35d450e8e8f224601ac5028ccd12c2306469280ad014e2834348938d0a1228842ea8dca9d1f448c0788a1500d628146a88a0d1d1e4e3486c8a211b97372c4f84d75977e3332692c06b140a03c450a86b11ae933366668d25141133369c68a21199a03c450a808b011202342f78a11270a38c611485b69a9308ec7844ccd9a92287466689fd01e228540358a050d6a1cfc4fa893f0f86346c3b983cd07ea47345004d49999a03c450a806b140a36e45048d49141a3a3c86c8e3113e13a3e506839713e203c450a806b140a36e45048e319d1e372e4fe808b0112364c512879d0ee2) (ReplayFast.packedGroup 6 0xecc1dc84e509be10340b184a5026e12a49398ab6826f1ea43d587f3073e037c09b864ca14710448514ef58af64ebc5308b3b150e16042bf801f0de63bd433d867705b2126410293b384761cd439f893315fe4ec453a840b25354ec613382590d7d4ebe9d783fb07fa3bd29d7d3a9275b1bcc3b953ab879207240be53a981de0d7259dc57d0af62cec9c2d38715752cee2bd8b3b156a1ce449f87c3126a30b42c0857f003e15f49c293a9040e07fc11182291496298419286e70ee60f341fc844d199e359c2048a3314ea0f2c1c2811702f94ea637393a58cf6126c9d1c773273f0fe41fb8078a7331dc43b683f90de53bd603c86f31de94e5620b8a74a71f2d1c3668b1505ce464629986f496772cec39c8933173615ec55e857d15661d6c2c0857f003e3c2c5e78efb8f02102437b8f00967715ec9c78abb270a1ce449d8b2f0b0215fc00f857d1df61b5436692dd0dee1c443878f23167600549b7878f04760f141e592e7040a0f340e38a61040e0e144c98a749df715ec9c2938f15761ce449d8db30afa2acc4e989950b0246441e283cb07f23bec0be879b034e1bdc390872306460c742fa8ff8a32315ec9c2938f15761ce449f87c312662bfc49d8db3126a223461688f50b0215fc00f8a0b13a62654204842f086610c453a80150a7a46441e683f907ea0fdc227844d00f2298419283230a3e0cac1a3836d031a06ac86e5191886215ec2c0857f003e10cc00a853d085e29d4204857d1566282c4e9899507921dc40ab817d0f1e060c5a3850d23221cbc94f8b0f961e0daa8c8c5e50be2191430b8def23221caa9c7c57b271b15f49c3538b88e216729c3c5f315654e162bd85810afe0aec00f4d5f86ae357c1ae5383857608129c0c7130f361574351537f895e189454c531d85a24c72940c2cd25014b3e57d8772973b2e746d5406780ce4b3a96ac06725a94b6e03392daa5af019c96b400d80ce00328a4c06722911bce03386f2a2d7019c8b5515580ce4552780c0671e01005603380148027019c009401780ce005a70dc0671c3538960338e249c8b019c7224b4980ce2d22028c06700a1014e03380529687019c5a1407980ce01e2589c06716252bee0338afa962b019c58a537d84322d3c1688344a6f3131c34e537780ce01ac0098017002a010c34e53718afe16041ad8221007d4db60d091a4a6cb0cb457541598faa05643f0535f85c608da9adc3cb26a706740be5347871a3f329a0c2e506b9420e03380172105382e03386330c6a382a701c7ab1c061eb299cc067045e460433c853925a94cde5a98aff19c64cd6398836e92e325c439c41258b0e0492999cbbf25514b6603392d8a66341f49199216a65f019c35585050a021754028532d8e76102c4b8532980ce2bec366532780ce0fe41fb83bf00f214542f6508580ce005c8424a1d80ce0e0434f8a1d0d354c9621883c5061a1e6a758c1d11d614c5e256856709c54c2e123864f042e19a447988fd15fe210442e836b04fe110c1a24f359e6a16a2984c32521fe28f41cb844d079a063c50f89e71352193c1238357040e09fc41c883711ea2d4c57f8b4f0cd21a341b586d90db611643ea89fd8e5e27f2981c6f919e733cc62b52f7882e1e22972d2b90b161624498875512594aee30d8da4a5734ad456d8757158d4ad63aa875b15894a7e3968d0ea4d7019c009801712f549a636886cb061a0af287bc32321ed499e03380150026005c478523f8816366a91ec7f50ff948e618582bc92eb019c4ba876ca46f241c46892278c3632aa90ac55708d614720adc7ad0f5603440ad87e496bf1abc5af521382420e12904c2231de5480e00d8126a3ff1c543cd51f987861b428efc31306161b328e7c47f09bd46fe353869aa36b05c41e451978a5e14dc36551958bde297a8c8c32321b94566027829aa2af15a43905125905a208a891c437086a2e02885c247049a086a882c3e706461132880c56d08fa137a86ec7d10faa1f744138943243125c649f87c312662bfc49a886d17ba1d641ea8333242e21d478483b5076614b40c587d1130e07d44b850b58a021414840c04f0bb5405e252927297272e4c9b7411f823e023a7efc41f06660dca089c113011d3f5e02a8a5a9f03076c7fc4f6984b60a82787c2690d353c1e46a895f0f153bbe17183c49623019c28d851502e205e403c8b1101213b8e90b8b671fe539e68e1869a9c6b146c2684bf188fe12bc5f84e3194b60ccc52c45b59516291454685b514dd37de54582171489378652d83d52475372e0e684389b871b5c5454dc1881633c26d7c47f1b5d36e60338013229136363008aaa9aeb193c332454f8a9e14bc2ba4d5183aa39ba697c25d06f9346e0f281e7033e013c0a84ccd8656193c91f873311aa333425b84b510ba232c2058413082a169c3f0808702122cd43d7884b04224a7c1a24d19871e0f2c101826c999b30ec39984b7096a21a46cd4c81933630d481b4c3d886a46d25f5c433079e2a425eac63717d52f26257847f0ae22ede79a8caa96ef0cac08180d903c22c9466f8138963f2c7c5924a2580ce005400b80131261288628385090a6a128a50ec1cd1685286615386d2942b0c44035c06700d5283603386391e0e005400992c5008200fc1c24a0986664ad24fac27513e928161958d189403019c0cd807893fb1cc495c49f58eee)) (q (ReplayFast.packedGroup 6 0x28eaa41ce0f0e7e0d1c49f87c328a6520c06c8a73290b3fb45245483944e3fb4515548189e6100ca3d801528ff0c4c365547d803a128424e86710a6251e6a3c947b83a207242f65479802a02241858204a8ef10dc21a801489e715f42795473a8e651d602a8a90a8e701545498a8b06c62a32a38c19b02f533de55e8ad519ee2a8a645c32d191513ce28c84f2a8df2944546903714cd51b60a88153033e03daa29ca8d14ce430c51c44f3a8a6025c04c843f28a6025c00e80190c6651a40bd8075093a13a4279870f0ac551ae3008aa8a8d318cc2f654678f0a258460c873728cb18045565463a1ae2b6aa30cd8d15a53e661ca8f98a8bf0e541ab545d959a2b4c52a8a7f14d64c2e195930aa8b72b6c30d8abaa8b3186c55a54578c362adaa2acfaf1ffd514e28c92dca8a3186c55c544f8f461db2a26c35706ba0e4c079544b803a127429892dca893218449a873714fa28ec6e68ab8a88f0fe403c544595e60daaa21c363123d46d696c91b4a88307340e383caa87f0c3c220543d838e0314096543b95a617dc5605439895e137c5b7885097272e4c39c53f1802a4fc2a1bc6d71a1d3da61108f68a86b0cec426543384b64fdaa18c6990d461aa4135542f8e12311aa16c6a92857088c5a55429864a509a63ccdb3117e1c8463c84dea513077c0f0928890f721ec2144f819f02114aa13d18319f55096354869a9f0705747c1542388061412a10c6390c6e01aaa0fc11507455076032941b921a1b92a0cc0eb0ed60692a0bc1170745500e54b85710e7e2e346f554019dc228f2610cc210c6e500c3c8878d141a16fe1348385280216fc7785403984218dc31c87090f2e10d40464c218b0e3084a0b879b280638cc2c280410709505e21a84370f1e4f740468585012530866258799281e10242178435086e448c93393dd002624446109036a82b255c57a487390e60ed2a09c3e308a9504612e8384a81f10d421b8016a81b09741c15407871a501aa05cf3d1471502621b811d07094de63899378a80f10dca02c1170705500e09193c0a80349641c2921327824fd401f5259886e49629ffc3e5089d4ff61c68ecf02994fee2678e25085610b404653f3a7de4fca9fcca150d3d4fde354869ea7eb133435153f383a2158418993f18026005c49653ef8ac207441898014a7db4a0418f8284a7d70e0435193e98e1a1c2c6dc53e7904e1f529f2c51b24d14f8e1c38e36a7c30c9472653df899a133c0098042a7bb099c00a87131d854f6e00b8013002a007a9ecc0b102214f5e1e98ff8a7ab18dc9e553d38f4a1e629e8cc211ffd4f3e6dc8435142a1e6a9e6c2a305420b7419453cb8e1e1e6a9e4ce1501e64f1e0398234979b011c5e653c584520d6a9e1c269086a0df29e0c7130e2a36e2960cecf02a549e6217879aa233149488c512587ca261c2268345252e09dc1299125043927061f28755110a25544b09279089e3b2c16592c1032227029dfc863109e19546cd53bd8da60b6c0a253bb8b12162c49253b995ce2eac2ea86bca76f113461a8344a76b0e441c780509d5f0fdc75753b38d6e173c1c7874ea71b0e1c96a52dfa52609640204e4999f6392490b48178eba0c9496f83d307a22be44b189671b661f0c40b8729270333047fc5363844619e2875c6e90d4a3e3c34d921504061b4a800c5310da13ffe19290fe9f3308841ab4f958d363e6434f4f23845219ea78ac75f126a24cc5ee8b9b1e2a3c8c37f86290f013c8e43a8f949e2b24cc5cd8421126a2f7443a875f0f0a303c315936315dd2cee0288502826f15ec09b938d1575267e20583b28e0f0adc00a41378af62cec5438137157a10442be8ab30ebe267a09bc57b0afe160459d8a870afa2acc3af8137156a1c1c78a8a61003e1ce449a8933127a24fc4368aff18461f0c7ff9001079a43ac1ad9381081629d412c8f22a70308ec2268f09064a29d412c8a4aa1d715ec2bf858116762a1c2be8ab30ebe04dc55a87071e2a29841e680cb01da0d4451981e1089e04e4204840b01f20dfc53a5001967615ec383857f0b022a1c2be8ab30ebe04dc55a8f15200229827ffc57b150e3ffc1e69001a7524b3a7ffc57b0b0215fc00f8205054e15f4559875f1e560ecc2268333064a29d4525838706b603b49494f2b8812102c53a837d070e3c8e1c48a4b1f8228ca78ac01f065a0f3c7958205054e400447c8739149621bc49a83b311aa10243278ab71e464e04939869b12271abc26847078af62cec54382070e0e298444ecb3719651c1e2bd85810afe007c1108a4b03fe081c09b8ab516762a1c2be8ab31416274c4ca858f1e2a1ce41928207126a24ec49f88f51b662f843e18fff0ee61b543338d1d0e5619ac5a78651209a15142b885230e0e120c44e89129fff0c941e6834f06aa47348758a749e2b0c943af84110e723c5449a893b126624fc315862911ea36cc5cd87c308421e0c226818f0fba4c6c1e887d10e56148c3354f2b865a400439c8a4b126a096c79541378af62cec54385810afe007c09b822914c2081c3738773079a3ffa09bc1372149428e351869b0d4e134209bc6e7026d3bd638a8796826f15ec59d8a87275e298477a8183079a0cb42be8ab30ebe16042bf801f03d6282c4e989950b1e19ec33b847109322a5c9d98205054e428c55e85710e7e24d449d893d185a21b445f88e9068e) (q (ReplayFast.packedGroup 6 0xdfc07c953f154a29849288a32aa7f1cfc49e8c23294e24fc3e18933182624ec6d985a72a76506ca9ec64505971ca41658720aa7728c47e08a48a8374474a8985ff0c8a0194a0d8720aa7318fc528508d877242341da55378c7e292aa9ac72d12d154ce36482b10bda05b403c54f58eb253d2662ccc50d1d549ea93863507ee4f4a5bdcb7b130143c65388a750ae243c2a93c57d2a4d54c65978ce2aa5f2a1c53a840b21f154b65388cab14f543c653890f114f554ae7b392caaa4f0fdc2c592832a4e1c44a94d4f32919549e00a9525a9422892a91c263070954865558aa519562a52a8fcef32919547606c8bc6a9830054a608a24aa372a3c5298ad1230e29f2a8cc60115495436a5894bb2a1600526e1cdc30eda1e8ca8680951b8615f420186d101e2162c0478203054e1b2c25184a103d613e428f8773079a52042c183f708e218d48a485ed0d76387416f815702ea09d419e829b072654645478ab9147629f4199840b07622c94431886eaa331cdc49e8c23294e1cdc49a88f50dee5474a8d8731066629cc53c89fb2a31547639b893511ea27fc5458a851eda54663019518aa371cdc49d8db3126a21b447a83b907621cb4a8a9513223a54642058a78aa332e4433286db2a2f4f9c10d5515881629caa89c195178d5446391950f864a293aa86c57d094601dc03a84030b161b2c368817b24d154260468ef113a1519e1279165821227c26d2c3331b49370e1fb84710afa162c25184a1080601d403b86cb0da2542c934820302f6025c6e187170c6a4f4a6e1c6f70b0615f438486af1b864594a7481750bd94596a31948722ca2a3c56b945114fa107ca335165a90e1cdc49d89331b662e6c3c095090f064594a6f417b82f61c1c2b085eca9ff2aa4a7f8aaeaa171b2c18686d0aa132a2c57c8a78aa0f1be4546837714f5510e0098a2501520054a2193f0a92f2abc5358cbb1479522604a8716855f1c4415786cca29339a475e8d2d0c6a1e3493986cd061202326e1d48928ea015449a8dc3151637dc47a866a84bb452412e837d070a0e34a4b55058e2a097c351550386c629e2a80c359052a0d72a7fc363155553f649a94fb90da0ec2a7cc41714dd53de5498adb14da3b64a7ac3db077153ce38386cc82eb071c0ba83850406023aa0fc38506fa507c01f54f1828a0e12a77d47106b953b655d8ad319562a82a75c40b14fd38c67078e30a9d30e141be83892545539e1bf837d007e098c6dc54e5883e29caa71c4b50b4553866a0878aa293004c8a4806b0709537e548841f14fd53762088a8aa9b7104454854d9842e29aa580ca9114fe102c58054d7957629ac53f8dcd14793aee319870f1d7553568ef82b329a71b3436885190e2d53460e68db8a99f341454354cd983a3ffa6f0cde114d553166548a3ea987015454954b9950a2ac40018a5ea8ff0e1c1ad53f3950e040c516537b86261e528fcc38906b540065488a6b1aab0f3c2794b01952229fc5698ad716022952279ca9114fe2b4c7b38a5487ef51fca6283f70afa13ca1fbd0a507ee0fe41de900100f113cea6284f3081253348fc858b1aaa1ac4246892d12621d54a5c4d55a3f20744a6291df299a13cc20494b10d9615849f98017144a1d546aa94c2a3f35334a6291df0ce251fc27984090b12162c8fc94bf012624b44988515296241dc353908301521be49bd54cda99a1e4c2f386caa99b51fc219842f298a477c33884f3081211c42c4858b23f225040498041008624e428a94b124e641dc35a80a9210624447f68bc70056032c5c094c9a5b20d72a62c57d28fe13cc204840328f6162c8fc94c50d961e4c9f98561002e532436894cb877a1dcaa64c60f0942024c4988755296e531e3558716a98b0c4c5748090a3f347e42f654c3802652e2a3fc57d28fd53060098017294151fea3f84f308121624a5d86b50d62162c488892f294642941e6873f182e3e92a5fc58b011d52eea5894bb093951fe279857d28fd21265498a6d0e6e0cb442454bd95962b6456b836315a151fe201947b28fe523c2018017094652ee03b9268a97324b43078bff125d52de4978bff125944965e29124a96b15e42b154b3951e2b644fa8a52a95752ac54854b18a62119c24e54af95b62b4c5cf8ad6a95b1be454654ab93ea295287cca7521f2292aa54ca8f14d20cb41da54a78fce25e2a52c5890b16528e49894a18c02250284fc32d213d527e5df9482997b0cb465e4b7d96fa2622a4ec0990871526e3328a789bef37dc52d549989d21192781cf031fe5119623284d0a92f0314093549591f62c9c5b7893b0e7a2a7c55c90f115a1524e1c98358a49b1ab49265491807e4b8aa47c5890b16024aa38c0c128e152362c4858b0121522e03a8077080952062748465094113ce2be84f29e073ebc83e44f389e6007478194810ce25124a3e801502ee07442f685150576127436686a70e2d51f61879479856a0812a24c43108660052781c4f328fa13a427c84f508e2520433886a70d6a125c358947923be00540e891df002a07342e094491e05522602a8739151d3c0e20487a30eda518ca43948312c2259c60c87c30e7e294c5478ad7064a3c0aa43ced90eba2a42a41c7850f061be4a2b5449a3be00540e181cd081251dc138820505621b2403c87950f4a1dcc00683cd034648ec0a69449175a30b4a418aad1976) (ReplayFast.packedGroup 6 0x1cb4a6c4eef9dde08caacbc67b0b1208a449755959b9237baac9cd3d154556461f28a68ab1f186459a558d88223dca0a4c00d0291562e2b88a94ab1329241238a72ab0f193c4b454efa9d62a42a6ccabb154225a45694db59b6a239aa51ca83148e2a74aad8a70a903076c577544ba2fe25527ecca6b15422abc52a8acd1fb228f2985c60114e5269e4d394ee81ef162407b4cc794e6331c5184cc594be085c52443f7882e29f21e0c25906fa0a5410241e382ee0f2a0bdc55d0ac21a8a07bc17b03c60fdc238857d0b1603dc1e08cc50942100c35b92dd2a1624a4020803f123e024c04793bb12220e1498592c4998b15f407b83c10b16160c0bd83f708e21acc35894b125ba1b2c020892b007e4eec00f89110dee0e1425792cb0ae2091c6624ffd95aa295c5518abd1502466c51f43c18d4a1aac25040f782f6512c3b9876d1ffa15f407b84030b161b2c36894730f1a0f02a25c57d01ee100c2c594a302f54526a6c8a549ffb03dc7fe9149289d3ff607b857d03c6128435784030b1605ec23892dd125e24a448f893112221cdc36b8ffd126945262be914881ef160c2be80f709ea175a493c41714f50f061e085ec81ef15f40f1858b2902127403a80f708e2512c497803d128224a401f808f178e03640f2814d124d512e2be817b2902512aaa0d52d14e952062be86b509f2162c0f183f708e2520449789411252010401f8385178e0364493839d28d952060bd83f725ba17ac6c741e38afa078a0a4c35d02920d5a12bc01504ae51e28a4d48107ee45220f1c17b18e20fdc0f19540ab0b51ac56642f985f21f4aaa0c58b29474b74a515479a8f20052a39d2dd01261b2ca858716974b17b41e086d083c714c420192d90ce20f141e394c9056628020bdd54128e61dcc0bd8e1d0afa128a0bdc57d28e655040f1877307fa003429883fb174a05ec250558396d22adaac0d4bb024d51ce2be94729dbb026476e54438122024c0479442aaff2b4c5668a5514fe55f637c8904aaf70d8c5455571aae22b6aab1c26906f951ceaa08ba503c6128435b86ab2ac651ca0bdd50b0d9649a4368858b298e025c0bd556383c6550425086b70806558c2515579a06e290aabbca9315aa295c7b38a80aaeb1be434755739482352c52c55418afa5502ab8ca9315aa295c8c38a80aa83078c35886a52a822e960f19571174a1a94355857d094155c676681e28b6b16d452d556f959229444cd8a66aadb29fcaad95698816218c4429308aacf293c8c38a78974b15f45d25077881629ea5d2c1e308e241dc25184a108061adca939563174a2aa45578aab2acb292452f86d7251d2e96ab38601159a2954535864f042e2e944cd556380ee162cab1823504021b42a78c3d52ac941dea9381e30ce241dc359858b2ac653c4ab4556baa322aeaab4cde11aaa0f543008aab149255967b38a72a9e3078c338907707ee1ac4a58858b2ac6160c03b84712aca2a545558aa5095e15c479a80f929e21b42ab2d5652acf1804569556588e218045508abb2ab212bc2b888ab1e6a2eb407c949707220dfaab1c075291655861ae8357072e03caaafc7a51a59557637c8daaaab7091c709555995a62aec6d88aa0aaaf0f541f28a5a902f3ebc6d541e383c6513c40b55558dee36aaaa9c411150555460358db90705553e51189ad152654fc56d554d8b16309a062c0c5007d552e5b789209ee73dcc549554988222a32a5dc1cf297554aea288ad8a977071c2f650079b56533c5484dc395b22b545518abd0e6e12bc803481783c6370ca5d95490d4e1aa42be94b10d961b4437b82a728c6521c40b873912662e6ca86cdab29f21e0a40bc9a513c62a3c529881714f952eeaa4952b07ee15f475e94b1297654343688e3302ea073c2f65549aa56078c2be9540aa8f0e1c1ab552b83c6370c24c86a72a555516a5c860128e9550e3228728aa8352c424e94bb0d961b44a858075003205ec04b8716aa7f4cb4540552b8b0654dca959462aa6f519456b552ba90e1cfc4998b9b29061044a93ca912a3f1804542541f87720ecc0d98166a837409457748c5a22a1a245b1824f010d078ea93877303c623127bccab71a4628e2613c38500d6548c02048c58afa0f346e1867107ee4a0ca8686a70d6a125c00688c50d96179c3cd48c58b16547c50a801524ce02a4842941f2a55078e6e195270b0615f42c58773079a19c432d83f708e2025431a808f05be1e6c73486f703c6127435f94b10a3e387436885ed054e080c0ab8175118a2a3c54f8ad1157229f41998571095e102c26f83b110d622a2462c73b127624cc49e893f1b6622fc6098c230f8623146e3839301960a6c5e38045184e2a52462c33d0ec6529c4628a8714663cac44548c5a0da43c44628a951556366451848c5918a0b2c2b886451a4628ba462cbc72a261edca0d87f91a4641cc06e41e38b061bdc04a857d0ee60f343b186710cb60fdc23886b5092e0034a9986d1040a17ac11d827103c626944f18a1b151e294c5688aad14d20c9419688c51476045c0e981d508aa221446088571a7e164c80d868901a617fc32a906883c70d840d3873f127e1f0ca9f812f022e074c0ea81e32a6e01e415f873f127e1f0c4998c1312762cbc6d98935185a54e4344873116f63de431f8a489ef344745e3941b1ed6169c8398f78aa7f1cfc49e8c230746)))) (q (q (ReplayFast.packedGroup 6 0x30e472e561b8f461db46f44c398df2013c1c68739126a24ec49988f5165e2e6c61c8dab0b9629bc54396198c364bda3efca1713be299c5559549151a1d741968739211224d449980db185a21b45cd8dab0f0a303c3ef5617973a37a2b0ac2072c26299c44e8a8cac27193c6874d538df224d449d88f51b662cbc39085651873193c37c8d53187158462c194bcac1f58146f4560d8b1201d4adf83fd06ae0d7414780e5033625ec2f686c704095826b048772ac170fd46389609a926581e0748afaac0b1e8c4ba56038aea140ab00c57b156137a66f495f2a97b16242c592de9bd315f41139585044e1aeca5e8de928c257f41b18737126a24ec49988f5185a36cc5978b9b2c020d8c37c900914d6287c4f389a90c9e1cbc80c937d0fa2160ca2d95fb0f12574c4b684190fb9550e3ee831d2a85580637c95c70f0137a6a30958506c61cdc37c893b12662cbc5cd8c1318ae08ec2c1806928b603e4ad38789070e37a2affd55d1521067e0cf81a106b157f61b18aaeabf70d8c55d55f9a86a1f42222c4450f5150d6a1a87a8abef08d410095d4abeb30b46b355f38afa518aaf8c005067207bca0f48f991f22b625d1c6691746359aaf7c30b078d345e68b85ecabdb0cb442755eb8afa2aaaaf4c341178d579e1e7844cabcb2a1c1968a60abc7186c54b55e19fe6296aaefc0a5013e282c25784e2abbb12bc77e55db872628eaaecc32d10994f9600e93e4abaf145496e55d5a36a145436851b5a36a01e2956c4192559574e38184b70d0d57463008ad6ab9f10b42159082ab9b012c14255c1a5b25702ae5c3d52585572605080a308a5571e2c1945aab8b0154545508580264212ae1c5410d0d511eae08eaf288d57061e383c502e256daadfc00d0ee556f630f954e9ad735ac57755bb848a1c149b755b98a5a1992adbc2b300f156d649f87c307d2488aad9c8f50dc214a46ba55b1807600e434655af8e0a56ae20c8782ab53145429d4d5388e2354c07b4d6b8c0e1eb216bc2d71ad54ab630592acaa9f188481e54f789021b8433254d981b60f8c1a654d381f204f28f5d1eb2149089e11386e7289d4d564f88686a3d70b8c3738229001a14549344dc39b56296a0d8c333213e339c0d880b715e52e763d1877090eb3e9452142279682534caa794d9173a553c35a94d315b6089c549875915b22b544f589ad14462d04536832d0b061cdc49a893317ba21b443a85bd0daa1b749aa8dc30dee1bf437d86cd054e53dc8fe81b303161f4a6e1cc1315462b5455e8dc323d6365aacfc0f90701553ea698b9d15b6089c56c94c314ae2a4caa783890e7228fc49f83d52625553e5a094b70b1219ec114959ea9a72e74113954f15b12e765a094d32b5253645ce8ad10df2089c5478ad7168256ac53455ad81f2365aad5cdab165a257aad4c227173a2a3c56b8a532b52259c3e183d51c4d56a65ce8227151e5574568559181fa27c29f0c3d527c1534e5ce8ad10df2089c5478ad7290e2d0453e841f15f225844af8d3f17ba21b473195912b5208bca69867aab532a3c56b8a1b134a29a443a85bd191647f429686d503160a9c36686d10fb21464425871705d20aaaac8cb9d044e546c56b54d9870e533e11791550cf52e76a678227173a1cda08ac115007d2e76a43858312662e6c5ce8ff30efe520aa69c6d5242d533e1138a910e6e2a3437c89331736160ca6754b78cde1ba496a549f8caa1a1a917d26d245e098ca694b2d985a2f742de8b2d16a9426e3e5909a9b3f12bc6cf8d96a5cb162c478524590224252917c20324d947f61ed832d076546a632b91a8a3ab015454650e1848a43825a0c66d01ed089e11386d50cde1ba48b5818302e256a45a086b5296e0f348fe8ad115b22b5c8ea8a52a3fb1cfc49a893b127e2f746168db30f8648bc51189ad13d62b5456d8a5714da1da46f783251f4a1494397872308aa3dec17e86fb23f948be49d8db3126a2f747468ad314aa0c9437c87229683160cad481830daa2d044d289e314362b4456c8ad7153e29a455c95910df21d5476591d312ae253c191831d1b662e6c390896d23ce49125a0d5a902e21b549178ad515b62a8c5368abd07ca1ce4759893b12662cbc6098b410c1e32aa917d22f15a62a8455d86f90e6e12bc49994d9162e183c3be949ea45f05c436a8755293e183c91792e4a93f05c42f686c30d8e3914204949eab5305c496c94b7ab52183c972c58b0b120f241e382bb08124b94a5b55a98bda1b1c1e44b418e5a17b42c192e50d8e2d0467b55a7ab4a1d545698a7f0df24bdaad2c7850f021be449343f787ee2b62ad1caa10c022a52ad0caa1095e2aea113c0f7044e19ec2c495a1214a0fe403c85150b1651caad0c2e3214908f6216842b0029089e113959d047a1624acfc58b1259089e96e82bb2b36145428c86cd044e01e438b817123be363aacec589124b162c497423d81ee08f433d82290b12162c9dd94730e6e14542f586f912664b645cd83c708124b943c1423d8e7a08f42c4858b25ca51cc15d85190bd6249211ec0f712662e6c33d85890b1651cc28c85eb047a0aec492cd8f0d9a477c38b423d8b12162ca3985eb0a32081c4948091007e249438b86f90d9a1e0c4ae840926320f1c11e92caab374b7415d82050a321b341888716a107004c84155998b1252faa6cc933173624ec59787831d92) (ReplayFast.packedGroup 6 0x21b447a90892c725454205840d01a6447453d935514e957e65b18b348f670d1484481ef0166061c175c44d089e0bac0d487b29433089c4b8857d0b12162c3ca879b143242e457d897b0442583285cd44f2b7d286639b893510da102413a95f91c6259b4b3890b90daa2bec3b58a18a1731dcc36683cd217159b639b89350812160c3b187770bbe5284b3686d515f61dacb3a566d8bbe1ddc3b18737126a5284718886d08121dcc36691df2cee0f3470e82a705b248e40d383b100f207ac0c181598e5a1cdc49a8c2d16f624fc3e1893318262bfc49d8b2f2cda572422692812cf2299c4df8a5f14c2086c18e85ff16c60562b3cc737127e1f0c94095c90e5a24d447a90890166059c4098815104e1edc10e95b98a5256e2afcc737126a23d42048763086a10dcb3b86d515f61dac0c196792cf628660c18737127e1f0c49a88f51266572450c873106720cb453289bf14be260433386650bfe4a0423c95f8943321b446a8a192cfb29943278a66acf72a2c4e38a8d13fe2a1452d864f09f60cc457556798e6e24d413a87770bbe5284b3ac72f0e6e24d46168b7b030624fc3e1886d11ea162c2c495c91432299452f8929253e17fc0f592810faa209cb3a4a19879e113c84481d5019606940ab85eb14320ec2b3bc7730d9a3afc38382d9057959d65328a6704362d3ab37d671081629ecb378a78ace7102c962567195162a34b37c64f15d558e639783cf2bce58e417583b0ac731cbc5bd872d2b9259b4940966f14ce26fc52f8a6114b217fc5b192252c720db2b37d2812b921cbc39683cf089e42241d8818d03de0aac42588470fb2209c10e86d90cca120423b8aab139e2a945398b63247d59b6397872d2b9232cc5328a67137e297c5308a5917222d8c23c8d9aa94330b447a872f1516262454689ff150a296c3b085ff26fa40643db4ebf8e1e3afa59dc5db167525c699686f72cda2b4c4b894a10d6a295439b893b165e43d44998aff044e1c3c3888a25034e2a4450f89a90b062aecb358a7f0666091c7f6836f0d1e10748b2566d8afa25c499682270e221c3c5a08737126a5304b34867b01e22c242c5808f0452549c5969648acd710dc9e951d7948a475c53754a1844e25c435f857d0e6e24cc6098275265a1c4438785832cd62aeca508ad3144a2a8453f8d97086e03e498c566b9682089c38787110d7e15f42c496252cd219ec11194beacd345acb33c6c302da17b2b10c6550cae1eac4f8908f0b4552865508ad3157612bc2b88a1f13ce26a45578737248624ec499810b0206042445f8b2f18265564271962108e6012430c8af30f8e1a3432b87a89d77004ca5044d581321464b3286d30d960af4374801d0af23aec2c184d4accb146416d5663845a4042b30c64f109925c64b88a910f4a089c99686f70e1e58a453f873715a62b343278a1f13ce26a449d8933165e2bfc3438583157612dc25a923eac531e641899628a65b381411349c98a3227224b8c7a5044e1e643ca8409062615f439b870f2cbe24d4a3088f5265a318c30095272616281c4b8565fa81e10dcb12565d896e596e25a8b34a47f0ccc91f5659aaa2045c98c565796260b64202532d933a284c545932d14f159560e181cd02a5594e36b9216ac4b004cb125651952229fc199884cac9f01d468b5641ac822b42b26c4af2ab62cc4671564b950a56247848a729e5f3cbc812903cac93180452f51fd8eb247f2b23d1df2c8b1b34078867aac870ccc1ed8e08ac83556c53e4159904e0562827c3d50eb22f74436921707661b54827563f886a420ab1ec33311a958ee50b95df140558e608587d2ac6f005400b891eac5f58bc54d56358d1a0d9c4265633956a29e4b138a36ac6329fc55d9627147958be5648cab15695766aec8a5cac5b2a345438cab150558ae5558aa52b0e2a52b14c4371449589e0f08010ac4b0054a50562388623c04048562199562b4ab0fc7690eb2549ab0ed2172a4d586e3188794ac1f16244a0544f8a2a1b2a6f4c4332892005c009894090932cbc6d986fd26de0bb43914227817a089c56c8de90f462b3c56a864f13d6288c4ba8a6d0e6e24d447a876d0daa2becaf58d0f1aea060c54983cf10923fd461cc0d30f9902f605e82271bd22b2437c8acb0f461cdc4998b9b1b562a2caf5944e817b02f4568960f187237a227dc64f09f557ae58a877089f72d3c3e68664817b583c05e8a6709f628e439c8933173624d46168de92c3657ac4d089df142e5874b108a8c8f9f1f3c44f40bd844e1aec35c84d91bd2583cb0d86d504ea177c57d81832c3e1cdc37c864f126a24ec47a8db3165e318c5a78d75223a1c8c39090e92b62318462b821104320bb42b480650fb21f5422c8ff9113e229c41a87af0c42120c25c825101a602f2b10cb151739587e327905b13ee260439b8d0f126a24ec47a8db3165e1c8c8048c57058e4e9ca8b561d8eba0cb42118421243a450c6a682cd2079585e2a785750aaa1b2a05ec4810656193c7ce88f5169e08643e687b7021202f440a8b6902d231ec0d989610f113e763ae8f9d2c2b1d747ad4d5388323fe227dd60f1bd213ec5688c39ac2e1e8c61c8b150ed930e637c864f14d22a3c3efc75d065a3cfc6d544fbac1e37a42ef9617079a586c36a8b150afa1f7c11386b90d76583cb0a87370df2013c49d8d531b662cbc27d872318ae)) (q (ReplayFast.packedGroup 6 0x523438b9644a44f31ec9138aa4a45f1acc5a0838b296e162c2c4867b245e08a4b26c03f16b501b62c1806cac7f11fc55156399b722d6aabdd57b1525565e9178b5b22d20734ab6d1df087d01b60ac806d159a2abc68186b72ad9340e55d864f143e279c4d48aa108fe2f24aac86190c3a22ac45488f516a62d443329587059e340aab6c06d159a2a440ac8a552c7255b42c58589126258fc04b870f2b2d58fe1c5947717c645a4a7381ff022e347ab1cc64f15b6516ca4386f90f02258463d8d3f00d2315c6a580f904762d6c53f406d82b201b435b95272c7251aab1bc0132c6d58e61ca95190c02397654a85710dae12bc90b895512ae23dc4568d3f1b6630142718c5b19f6081c0228e5c80db01b4a93560d8e1e499a036d46b0eb21af40ac864f2c1a53c436b921712aa23dc41d94f70c9e23dc33284791a7e56c44278333067627ec521860300d953c6a788a48ac1b539486b95f98c0216242c587591492250436b93e10dee1e6c21b94772b2f1464b2789c8aa67081c065835aa9cb5394a35551b87164ee42c585891a3e4a4c0ff9442a9cb1804afe544d983a556a781c61b1e054f96468885098d311fc1ac83570196081c634532d83fe0102584c4af192125c6a728a84924b2a54539964d1491118e378876c875f1f0c3994159875e2d040ac8a8f15a2089c23186e71d7e19ec8f58a69079e249435f8a5312ba3d9c58486cd0da229f438885150b06420c26b84370afa162cb0b892f167607fc08b8384924b1b9c33d9663044613f69f2892488c70ebc5a08159044e2b5c2c4858b125e118c99686f70e1e1c448418a53151e1d64a8d93e1086e1b5433d959703fe0df4a0b838488c705642c4858b125e0ebc5a08227044619ec996870f0e2259a484143af82b2118c56586b90d762a3c56882270e1e1c444b885890afa160c2c58aad157224bca99897504421e3cb0683af15f6513453e80f72b7e0f3416f833308161454ad486d10bda13f4153820302ae0a6c1d8839310de28ec4318b24aa6724bc0f58ab90e221c3c84181a70dee193c5478a1b13c62694534832d079e097453e840b2bf2462c4f886871202242447a8c2d10d2359c80d929b040e13ec11d86d5040a1dcc70e9532abf30c74127844d26de2d4c440502188163cf24b8c15908c6089c388870f21062b44565864f151e2b5c3ac86d7242e2554b3595f890e3036c61c44638d721aec0ac8ad1044e4cb42be85890b1624bc23190b90442583457d44638f3610242c4858b125e160c55c8aad1596193c5478a1b13c62694534832d079e3cf451d804f10e225c453e918b08c6408457d818309f623cc47e88f516a62bfc609885d0f8624645b19277219540868c5864f0ee64084a798e1d00f2069c0c184fb11e623f447a8b5315fe304c42e87c312322d8c865d2192195118e0f5864f0bbe1b5436d86d90ee61b34365902129e63874153850d00f2069c0c187d50fa2203c3d7847908c5462e08480d32315118e3d7816708c521c604c85192cca3cac19486d3277a0e34078829a88c70ec425a846310e125c64b8963890e70ccc3ac83d5242e102c4395639ac7e1e6aafcca7d29430ccc427549d9a3a29128ebca8514b6494451650598de61dcc33d82e307fd3db6117947e99c3102c6704f2b812e527250cc4350f3525c621b879a82b325c40ac86bb0dce089c5a0867b23d6257436885150d9a1c4458482071d7e1afc2a7857d0b0617ac26b90a50eda1cfc59d83cd05c61e3c49a823300f230b400a81a103a6045c7188345247523165468a45064a475a1e0cb811966499a0acc97102b22d0437396630cf64f94103822f04461cdc49a8c2d0b1623c4659892882b3089c50c87110e1e1bdc35c89710ec6177c2c4857d0b06162c39b8935127624cc49e893f10da36cc5978c1318461f0c0ac89750f1e0ebc1e088c5034e023c110960d15f6513407b95bf079a0fec16f85152b5217b4368856509fa055c153814505360e4ca538f6d0e5e1cc419983b714e627ec7954f6d8e6e24fc3e18933182624ec5978db3126a21b41dc83b10e5a545488e8f2b8e520b2c177840b1e5629ec4e18b632079231600a926b0ee656fc1fe87b38a2a345a1e0c6f70eee2a2c4c48a8d13fe3db49338a8711e229bc9b78687034e07ac12788c513e2223c35043af8b060e1cb2c94bc82b3089c4b88a190e1e1c442be85830e6e24f4611893b165e24d42c585890dee1ae426c82750ec6177ca50825d1c620f0404781590ee6599c57d415983d6069c7188737127e1f0c49a886d185a1bdc2ef83cd02b22354b3783b32cfa45cc1da82c30f65061605982ea82b31cdc49f87c32bf20ebc0ac8185089d0f0639b8935185a2dec49f87c312662bfc49d8db317020054b3992c52c72237c48f89412032402494b8ce720b2425212ec70f07822bec36185ed02da067412e878f0ee10f06388870f0eda1dcc3c78e1d263236e401f95330781528661686f704ea1ddc5458989151a27fc5428f6d14b6499ca50936f11aa08ec8378e0f280e28b2b1cc739126a21b45c09673213e1ce449f87c31266304c57f893b165e24d44368c2d11ea2e04b399638abf31cb439c8935185a2dec4998c1315fe24ec597966d14ca299c4fb8a5914c24dbc343840b06da12d4afc566d8e5a1ce449a8c2d16f624fc3e1893318262bfc49d8b2f1b66) (q (ReplayFast.packedGroup 6 0x55de09092e297a31acc3588bd1256f47546b4d4c30df201545438a45150612bc30d85711ad131a658b89170e512f465a086e72cb1118e3b88463001924162c18bd118d238c40368159120a09d435b90f1151a26844ef8a1715562b545648a7b14ce2adc54e875d083e2f948a0896112c6259c47b885710c6213c6d987c3079e17fc912929724ee4adc86e490597a231a4036890523a92f462c18bd0a13b2a2c5328acf1552427451b538d95064e0652e95531e7a28ba5e8c15927021adc5e8938d15912f460ac93810d6e0e3c6348bd1151a2aac56a8a67156e515c54e847f0ae255247f98f3d12c2259451c91f7918222b463d88e90b2647dc2724bd18c9e23ac55e8aa3156212bc23f85711b5e3cd445480f916a62f4467b48eb8c9e1be4aa595972aee11fc2b888eb0fbe2a1aacbca6123a22972abbca832bc63e72aa5ca95154a48dcb15538198d201b42c192afab8a475479cc64f29723f5c02a94c3131227fc54389c7148a37dc37c861b1ba212d425b8f39079a1dcc36a949d22f6357279cc3250c361be430185ff1e7238249db86db255d3ce63978331065e1e043d789610faa1b6c8bb4cf38c9e3ce2634c06d02b231a467986b7072a160c8788a8d15562b545648a7b153a2adc3ae9457083e11fc2b88c4f12c2259446088ad18f623a42c984e51ef247de5b4864d019601148fb4cf398d21af467984d9151a2aac56a8ac914f629443ae8333083e160c56a8a1713be268455b9457290625846368c7b109e17fc5b48d230ca2194c08487ab0f920c94301804b00e20a12634c159071631a45468aab15aa2b243ae841127021adc2c18a9d156e515ca41847f0ae225844b288c1115a31ec474859309ca2da432680cb008a03e409981d5029628e29c0c15900da0e2c2c185b4a1e34e3432790f1157a2a8c5588f7308fe12bc6d788ab115222cc47a8b530f86199498d8686a1e31be48788a8727022a0a878c6f90c9e1d746d5896111ee22b463d8d3f2c7658ac343868918c643c4af18a9714e25286b2e85a6a1e322b423f94a121e131a6679858302b21adc2c484a118d24e365458a9b159e537455a933d8eba2c22634c06d02b20e5435b8c69267a2a1c5428a8323a3186c5e44c698c9e2af45518ab108fe12bc2b88f3518d203e400683fd23a22f8a99ec64f0df236ac4b088f71a7e1a2411d8b5b22d2073421f80990aee500436a86ed267a4e32a00d5a92b7d4e0691b9586a3a31454a3d8d16a003258447b8b4e99e70564036858312ea1d0c2da8905920a2a4c5458a452afa29ba482cf7d1cb633cc7d386f90f0e241453a4fa7864a26b44f58a812aee556c1e883d310ca218c6d98849110a4e046f747878df2186c3c34f7d94ae293c521875d0df236ac3278f7c99e7396c6798abd2afa29d272dcacf28b229e43ae8fa699e71b5436d86d919e6344c7b34cf38c9e2a04539898513f6270c3ae86f9082236ac30d8cf31ba2258412084b518f6213c5b480b90c062c1a2dac9750b161624acb897b0dda2bec3b592d506b207fc074929280db15f403644d581a64742036d4610afa01b40ac85b50d66135480081590b6a1354b35494d929a4a6a26ac1590b6a1ac472d858309aa2a843598a55157612bc0368a6b15220f3ca00954b2aa150061928a3d280247b46675551ac521e5226ac4d52a3d53de3cc8795187a10dcb0644d582b216d435990d302b201b42da8e5b0b0659243ac8b4129ee552c3a184d50dee1c443c7870f06fe554408e8589252600fc0ff867b0daa490226ac1590d621e6c26a84352cbd552e0ac87410722552c388878f0e1e559e1bf81172aa1552e0ac83910d661ac4767879b09aa10d421b8db9002651b2a7bc7990f2a30f421b870f281e589272dc57d00da05642da86b32a893776aa584e28b6b15f42da41b1881606c26aac6d70c9e1d6490b89552bda255447b8c05040e255c6d98d3f115a1b5c3278a5d0ae233ec25784e3062e1a340228e5a97a708441754b05895e48dc63045b58b0616d2439cd55152116d603696851c62056443986b70b6a2a445668a5514fe29ac1238bd3257d16d60ac86b72ace056435b85b50dae53dc5428a5f1492590c5394873acce51acb42806d2a4e193c6ee875907aa1b5c7188991140e273c52f8a73152a2bdc4398955224245dc57680b3030e11d423e8b04ad0b056403685832cf558a63879628ad07004c48f567bacf6136435b967f1522279c50f8acd14aa2aec53591490c9e0cb44cd8325079e21644298c2d276e2f845978c131106103c206828516c6333c889567facfe51aab40c40d2c4159fe35b95652a4e53de36b864f0d6e485c3ac895511ee301433294f708f234fc32795b1109e0cec1968a4113ee180c0385565aaca2a12b3dc6bd071e599caecd46b2a32180472e4ddd8dae193c90b875912aa253c47b8ddd2bb1397672e8a84acf3000c53256778df22b6ab3ac6f9159d522604b9488acdf2a445578adb147a29acb36d4db1e79599e5668d03155d01b62be806ca02308c48085567aace2a2ab01c0430126580a036c15900da599c54886b314aa1ac45508b41064a598c53f82472ab621946d98be104fe081c7f2867aaccf01b4b3381592cd71acc3009669a9e22a12b33c15900da598e359838b168252dc33d858b0b125246114949097eb2fd434356598cf608c411492690a32) (ReplayFast.packedGroup 6 0x33a4081886710c6308c44285ff027a48942278fff2cd108b6a7b825d02b2530cb5f96a317da1b9c1164beda9ee056412e94c32d7e5a8c5518571157a2b54257839915622b3c878864f08fe36bc79a88a901f22d4c5f64fcb882236ac7e5909ead53162c2c496a9265a088c01f83809aa30e5c91390d91529339e4318e3114be29ccb25922719ce32dc54a80f91aa15b165148a5902062da2b61cf7914f55b065528a3119d229cab2dca39145628dcb2d936ead7f2ac4b2c8a92ad7b2adc4758ab4acb32af44d689eb144628fcb5b8a6c9cb7396c52752bb950e2a4c51692bb14dd53de12e879d12ea09743ce81592cb23d3ca7b565984ba1e74b2c56bbad7629caae2d5c514c15aee5528a5f1462430c60e8dccad73203c0b34e6d9cda2a9231fcaaf0c7e29aab58c3e5048e5aae192894c9d2f3a5c228425d8b060972b28c22f2a8d4b5e11492d6963f036458f4d9d848e36746a552df81b2230442b8cbb1f720d32925c6d50e4109760ac825d25be492cb288ad32d565ac453f56ab95221624b558b4b14aa081c192955b048e2194b4dcbe104fd594655d8a912d3629fcb288cbf881607840818ce910ce218c6118885027a3ffc229804514aa0c5c65f5651ad2e28f2925d2df152229ac1e7832d155e2aec5698a1f13ce26a412e81590c7e1d3cb2896b7147a175455084af0ae216245a58207249622142c58931265a088c1be8a55081240da925c857115a492c1a556b7879e0cb40f08f3d1952103c206885310b630b460988e91106388422a8aef06463daab28c25d02b24b7c5578a6b15a618fc3a78a91157629fc2058b77147a175455d8aaf152229ac196858914fe102c1e78a1f13ce26a4b28872d1696081c6b393b710b2214c191831d165e2bfc6098f6b2d6b2d8cb59d27715dd594655d8a9114d62a84257857114fe102c1e785891696081c6b3885910a631e457f96510d024a6a96fd2df28c108b633a8677296208b41119268ad630e2ca48d3390b161624a488b4aad4b37bcb5256af8dfa2bbab52c32325114b7e30092df04ba0564b52858b0b122504b56c22916955aae11796a98b122d2ab52d2df04ba056452f8a850eb216245a596a512aa2bd436a96a78cea542ea58907daa1641f2b52c20710ae2d5296fc15925be1804b52968b8baa5a2ab52ca852d1e5a861c5966aa5bf549c96f815900aa5a84b51c5d510ed5a8676c86012d3f2a945588a5f14621044b4ed0c51f5e313ab4bc39721b14b7ea93825d2d2e5a6c30092dead370e2c86c966aa5bf0f544e78a0713225a5c3ac825d14be0cb496f896b07220e3c518953b110a220c42b884f17ba453432a86570f52442296fc3d52d2e09740ac85d50b16162496f874529ef53dc3ca52df92824b7c949953b03fe220c33b8bdd0daa587ab4ccf2b0f355a5e12e86012d255a562058a2aad2753c4b47969187324362b47d515154a29cc5188cf12d1b3074674568b872e1d3ab43c38b0e9533a61998ce8aa3f12942b28500a89b2aa452f89d51491097612e8a9115a62abca8f863f14d60e2c1ca839714fe295451e840b289a3ffa31fca91079e18fc51e8399072213ca31fc3cf065a078479e80d908160d1c53f8c2d071e220c31f8a54aa3f09745668aaf152205643a795f9147a547c2c196852cd629fab42c40b06662b4c0f08a1f13522aec6818b25020613644338863184622142ff813d2612113c9129669809a0f4472b55f995a617342ea8d02aa3f2a4453583cf065a2abc79e80d90812102c1a38a7f10b6308c7c2925084bb547c12e838b072a1804b348aaa84bb51acb42860104ba05643a785d50b9a2a145558aa51cba57e4b3456858c02547c5428aab0eb20f5436b876912aa23dc60282070b163852b2ec601150a2aa452f95650eb22bdc1c7839912b25454b2e8a30aa3f5184b4287592a3d5a163008a851552297c3278af7065a213c4aa55fd8666464caad4da5abfa2aa212ec58304ba51846d28a91159a2b6ca2d864f290e3fcc4b0895f109e58541998a6b071629fa6d2cda50c025a1a6d2c38b072a0e5ca9386011b49436e86d89c084bb160ca30968504ba2a445668adb28b629ac32796899fe658544af5687a1ae3b645428aa9154a297c19684110c9e3cfc6275685a8c2160c2ef825d152226a44f38a1f155e2b3456d8abb28b6536c32794871fe625844af8c7b109e21b42ff80690b460ccc19c833b0c0603e425a84b714fe2f8c5ad87b10f5e0c3c40a87d5087e42541e881a7076e0aa43f0425d82b2549c300874f156255ac30d8ff312c231eca9085d504b959ae2c5858925264cb470a56678182066c079565f8b9a21dab21c9f10b4541f607886d09e0728fc79e8a6c9b4b2abc55895151462592c60e907c920b369451e425d955e2ac45528f03146105662be806d80da0564482825d2bdb1e747d455c5950e2a9479e8a3284bb57140368159120a37cc3ce8799062657b412e9642acbb1f0c861425d82b2160c0368df30b16162412e55ed80da0564482879d2bda59663cc8df30626590e21c81c90f3a37cc3b686c30bd951bea379629986a55bab12cf67064a29e4b06c217276d57b6482806d02b237cc3ce86bd2b8a3dbca7b55e39a3a2902a7bc799086e0c4c20494f70e1e448ca07947700264a7479e8940ab8b241403681592b2f1e744ba490580da0564482858317a1))))) (q (q (q (ReplayFast.packedGroup 6 0xcb43078f7f15615a2e25a8c3aad03243c34185a8ac87257c6d552118fa248443d44c01881e427a222c22d15a230043278a8f155a01b419e84450c02590ab35cf6b2cd31b6c10c8b4e980308b45568601045a2b4455c8a8f067a111454f84af0bbe2ab44f18a1b134a01b4b21847f1b5e22ac5d6859301a60654600564395ae4adc5655625879e58929e7c123279d27b63ad89ec963f0cac58f56238b0659aaabbc0192aed4a2605092888b7f10d42df561b8e12586c6968c4b0f2a18e404486a3011a0c2c36991df0a664852a22c36d02160424a2250dda57a4372016cbef0059432e05090caac3f008cb5249499956252270dc5d51c3538e695e8e38ac2f1d8cb0f5603807a580a9f0c75927c10f5e25b83d692874af44a14fcb8eba3f2a0bac1c902e94a2601192888b7f1c542df538f85764e3a588c6c71621283631b8a0ca66f091c99b424b8cae092aaa6c5892a9950b600e942c979f1d6c5e753fda7fa053a935c01524d52bb61968aeca35b0e948d6558d8e22588aa7ac32d29e9322e3ac8c8aaaa3167c09b52a3874a56322ddc5bb254526be23389aeaa171eb43e88aef04961ea2a7bc7d1207a1ea430e94e2a90f43a4242540b8e524d563248452a41b0b1c1678cc90c921caa8fbc40f03b647ba8e8c737126a30b46598207127e1f0c812893b165e23d419683cf2112036c06989d31416265445a902f20ae2ad2817d37d09f6084436c903d0fa21bec81787a8989b02840518454888b111411681590bbe26944f18a1b15a22ab455c8a69065a0f3c3018c4d0e5a193c32a865715961b9c33b8675040e11c41a2885310b630b44358c131772220c2c9902501a61ec440a81672d0252a2865c1db0c92590a125c6fd04961a22626c3cf065a2ab455c8ad1143626942ef8c390dce19dc33a820708e212341a2885910b630b45f08b2f1772220c2c9902501a6162c49781eb0446080452986cd02861bdc9aa4c39879e0cb45568ab915a2286c4f189a515963004069834710b2214c42d8c2d164e2cbc6098bb911062d8c2c9902518722d3c36d88b5207930e610c8663109240f2600c3cf103621644298c2d164e2cbc609888309f62d8c2ff90250db61f443ee88b58dfa261c344481b879e0cb41a38df90432084461c85ff079e1f443d688b50f5212d440d8885204a2064483868d0d0e261c4fac6fb15dd206646888190b461864287481b896a31ec69f881b16c6143a222d527045a54dc2ef822d13ea1e9460085b502b2177c19683cf0e76180449a893b126624f449f8ad31352279c50f8abb15b623d4616886d1b662cbc57f8c130f8632cc1a3901b204a081c0698c4d0e5a2d8c2228acd0cee1b54aa88a7f0816432a222c0d30bfe4df41088c3900ca1f4445d8444989b0cb457586550cae1ec440a81672d02427a4fac7a5155e27d462683d5252247c27cec4190e0a1e22626caa515621cec3ae8c4c9e7326944f18ad1155a2ae45348ad92a560cb41e7875d08223fcc4b0895f18f6213c4368b690caa195ca548603212a41947a94c018eee521c208860115ae300455d49f5955a2abc4c88a0714be0f543ac873b065a3acc49a8c2d10da181c1a283470c0a0b3c3db87d1102a1fe442195f101be16e6059908c8b6b1804535425d8c0228f2116c58329ee09740ac822d1e724adc2dc85b5151a2aac55b954928ae2a74564875d1f3a15c4a41847f072e25848fb89648b6b0974a7b822d1e72056495b85b912ea27d47ce839721e216d42c4960909421dac00683fd2802145468b80970aed3e7612e94f7045a3ce40ac92b70b721cd4b508f7893eb2a145438a8323a22a2a2dcd20d025e5af44758a8d1342277c5558a672a92515c54e8ac90eba27d4a41857108fe258446088ad18f6459c2c984e521ce16e2475d6bd0df223aca2c8a9b14ca36a4545872d1f394ade37386752a1619da906c5d9213a48343a7838f256d3ce60ac8f392d16056412e8f392d7e08b4a7b87352d423de45468a87145a29bc37c861b1cd64bda7bcc75d2b1a433ca41945714f6258463d8f78a19f1be43ae8dab2b1a258443196c1281629d455a8333219d502e37c8dab12ce1f0c4b288e912c2258c63d91151a7e218c37c875d0c362da42ff86031e6e168c13e84b7096a596c0f08ce91f1603f453c864f109e0ce44f887af063a21243ea82d108a13ce611694f704ba056479c86e70cea19dc24b82072c2e122cb5185d512ba1b3436886f70ab6463c28480451faa01545438a4514de186c19292f7173620dc142448b8dce19d424b96170cee081c238848b0eba59a4b4f905b0df21044a05448b950a28b452d80d91976231c42e848aacd31b9c33a876d0cee081c24684712cd2162c9969293276a0e3c3a2895d0a1238fc2af918eacd31d74b4f8dab2b1a2584ae288c110ae31ecb628cbb145652f61e78d669e7353dc12e81591e725a8c9574f39845a53dc12e909d241a3ce454689a113be285c5558ab714ce5adc51c4f39a13a3ce41c794bca41b38c495d875d2b1a520c4b08967109e1f0c3279452845b53dc12e8159157a2ac456a89ad13d6288c11696bf159e193cb348aa30c0617fc2578bc908fe36bc30c861d115622a447a8b5316a2199467b920d2b0d59a60ac822d09b25a2cb3456bf8dce47ac33b5669a9ee28fc1168ab1157a5a845f6c1e1144626b45498f731502) (ReplayFast.packedGroup 6 0x32aa458c6b70e911f7e42888d511a2257c6558ff3154518fe6548a3683f7111430785df0fbe1cb4398863f13be2aac4d08ab7151a339c1e788b115aa55247f9860312c2257c63d886d16d2168c1da83b308c2419484a81fb1ea522c655586330c6a1e7405488b11c1e2b22458ca17151a26844ef96b714720ba41e78731067a196c3298711187a1e5c53d8409231651bc7d182750ea21f244178a9d0092094c2b8847f253622c42724ce78c7e5182666c72d1f562b6a475c48501fa3d8231fc63f0c9e1cb4307833d11d62a1c5498a8b199a36a454186b11faa122ca9348eb8c7e3b74327833d1dbe01544759519156a2aec35989258dce415c07886cc91d718fc19e80550e5a2494327860f19ce35a48db88eb0d664ada475c8eb159d35a619e80552cb242743598da909164e02673c33d00aa1cb4492864f0f42339c8db95850d663d3c951872d0c022b6c5848aa0924b2a145528ab100aa5a7c20891b716122a5231fc6350c66193c30789250c7e1e747bf8d691516383c9334f7f956a383c9ed4d699ad21e743278f7f079e383c3ce864f187a29e47b38a4f0ea2587c54d4f7f8026005c00a8fa9123d35a63ce8d690c9e5b3c707c6e70e22477c3cb4d698026005c00a929d11be00cc43f96b68c7f2494307952719ce193c300863f1599339e3008ce69747180456649258c6a18cc327872d0c1e2a145548925174657b45574ba390361c44552833d2d26562c54a9521095e232c4678bdd117e2bd426f86d508e253cc1578b1a924b4bbcb078aae8fbf11143ef8a8d0c1e2494b448ad4924b2adc31a86331556183c3008ad30f3a3ea450b8a8d1342277cb5b8a390c061804569879d01520f3c196833d159230f43888a7b0f2e102c8c58089060a51bc1cc8751153a15c423f8ba3040e084410c829b008a13944548c130bfe439c583481b8026005cb6647df888a183c19e8f7f0fbe2a1c548892510362a4c66683911ad22f4486c92b69ad32a4c54888eb236e4aba666c6f913fe26247078a6f082e4bdc4b0886318f649dc1b5836d0b46093c126916490372a4430785df0eee18cc31a879d24ce0ba440d8a87150a3334545901f2d9658b45418a45119e12bca984ccd93fe26244e38bc9199a2a0c3a88a45048e2cfc76a86fb0216225457749259efe2a4419e892515264aeca0d8d69255e2f44245541b871e584295dce0f25752496542860f145a2a1c31986350f3a499c605881b987a29ba3efc445124a3dfc307833d1036576402a87df236e589455e941b2d795896b448aa317922b3ca0dcbd1256d46de2ea804f0d6e3c1432181cf038a39ba3efc33d2cb21be43ef481b888a24947bf860f0c6618d4b59881b15764f6c3ce83cf236e5b2c5258f67283546de3ce93db156a46dca0dcc3d14e946de1e7879d27b63d9c52583990ea22a5c2b8847f1746081c388879701120c1414d804509ca5974455481b8bbe206c8db83911faa58943ce96cb283612bc6558dd111a61bdc3e18797081210d481b9084acf71b9cb235625944a10d485594a4a36f0f3c31f879d203e5b2c8db84af1ba21bdc3cb86e723be10e28dbca711ece291a31fc3cf065a0cf431f90d929da232c4678c2d117e0d1c2c8955890370cf440d91b70f3a3dbca0d961f995631ec47288cf117e36cc2578bc90ae2284c2ff876d09c6193436a961f19f5506e61e892b8026005c00a892aa36f0e44566967b2bf21d3a40dc3cf067a5aec3ce96b510360cb49628a43236e589240dc603079e0cb42058f67231627cc4be89bb210a293c174941b1632206ab5ac2750ea20cb4b64840b2d6a58bc54d88cb119e234c63d84af0ae230b445f87c311ca138c32685ff252e4a22b5ac40b079e0cb48c586031792263450189cb103621644298c2d164e2cbc57f8c13110659ac45a96b4ad9329e45e48a70ad7718fc56684f3179257e47278aa0ad6711147bf86350c6624943078ce72bda1e7419e96b32b8a46dc9ed4c0b98162812b59c79d2d665b24b5d96cf93b6267450996b7146d5aeeab2885910b62c9c59788e918c656c479b96b7187a4a72947cf3b251d5ace196906b2d765acc51b56bb879e28144fd89c32d6d5ace4f789b7253a5a5451582e9283637442d186fb1196234c47a88692cd65acaa0dc32d096e12d4a22886110c623d4442966b2835339e4d48a1f1576279cb5b8a3c924b183c19e892515621d742088ff32d3e25844b392270f862a5467390370baa0e447278a48924b3dfc5578aa50c1e1e7497796bb203e562c54a84af2d96292449283251e9e2d0463486f70f2e10d43739644ad970e6472956bb8c1e4bbc3ce86350c662aa4b5d876d0daa1624b658c3d00265b3600a8940ad972a9454a84af1322281c196951514e654846e888cb11a61bec47a88690cca11d4a224f8d9ace0d1c1088f8cad770cb47b787512a2a589452452ef8f3a0cf497796c92d763ea455456c9871e59fc2ec874cad770f3c524953b186a266ab3fc6b725d1597647a91e0abb35a2456d5565879e0cb4654899b144d4bbea8a96ba9eff1d8ca938f7f0c0218cc3ac832d0c1e0cf4552960f25de5a4c54a84af18754bbe3b1965d1552559436b95d9224259fc2ea8751009e11c43c685070a164bbcb63c5370ae9583e31a86332d1e162c76b960f2d4b0054a3b9522ad273f54b4956a19ff219327bfc6010eb2)) (q (ReplayFast.packedGroup 6 0x2b5c0ec897514fa1f0451d83a914a61d4c31986351c161e343d980e301d22beca798589125d1ece1c9835b044252323a9ca8f155a1f0451d839315a201b43a943a994fa102c56889e314360c94b208f671f56091c43283a90dfa0bfa3a9ca8f0f8228ec5e48a9f06f2013c0748afb055f1dcc1aa8753054a025416f41d9828207ec5348aad045a2b5c5658ad115720764307806d055e1ecc1c483871476176c0288a530c8a16242518a9f095e11fc8598047292a22cc5fa86650f861bdc6fe931a894701b451084d7012e155c2a88d170a1601d425147b382822ab455c81fb14d22b2c307806d09160abe5478a7d0666102c4288733177221a43e1964119d2294c51d839306f2032c074859315f6191c23f8773153e0f341aa804f1d2d07660a081fb14d22ab4547822d15ae2b2c56889e31436269455c82af14fa25d40ec84fd8f2218cc31a8e0b09fa0e242c58ed72a9907660fd814115a22a3c5348aad045a2b5c55c89a51436278c56582af14fa2f2454f806d0f660e241c38a3b0bb6014452983250b12288425284d70b46157c4698dfd03b11ece53e848b89161d4c3b9835915f603a4b11475387fa1ecc006448b886e0dfc08b9622888b16241bc844528e217b42c58519125e51dca734445ab3a10dc849437986b60884ace42af86662144410968b187623445938b2f096e17fc2d386030216042459a950b26de1b6c37e8b4f041e27c2116d465028308b430781fb0bbe050415789df1556268450b8ab7151a299c2228edd15aa518470c8ff312c2257c4b3886318f621b43e18b690b4617fc30180f908c22f8c53d8109058a2b247218a51260a47343d783d10fa90b1632991e90f5e1f4440983d1212a0b12157c1410e5a08b430781fb0c9e0abc5438a5b15160de45498da915061ac4b5f9526855f0504327872d045a07ec157848b0ea6354476e8e190c1e2aa455a8acf29ba3fcc5848961153631ec5b480f917c62fb472d47538c9e1e8474c956b17461d4c91796868ea74a8c398872d0c0226a450f89e715b629fc3a995fe891708b45368a5f0b6a0154b3e8bd1256e46dc24542af845a18cc31a87df2b2e08b431a86330c1e55ac5f382af18720e2c2c5858929ce022421a96389873180453f87c1147a0e5cb4b94ed1542233c46984af0ae222fc43484df2ab611c4a678a54855f206c1578aae97cf193cac247df94be59f45c0860114d61e74707475387ae4efc4b04141845a183c0fd8141156e2a3453387531dba2b5470c875d1fe625844af8c7b16d203e45f1963d14f51d4e555844594ce1804acb8ad2828308b40fd8141150e296c22287531dba2a4c70c86f922d22f8c11d80f916d22f9c4674753871608b431986351872499a222ca8713fe2624116860f14de0de454986f9082e1e244b08c7b1a7e2da42d184b7096a2cd43444379ab2e549a0a0c22d0c1e07ec2228cbf1dba38643a9814114c22af48b48ff30df208ec4818960828308b465f8edd1c323b7c3ef805522d22f8c136801904060de476b80e9028230dc99487a08fbf32fc1168edd1c320e3c84987df17c6073ca478db88fbf3b7470c838f0c1e29b4af0896118f63e145b4478781f2478c4b0475383f6111465f822d0c1e1d4c3c38a61157a29d43ae95a512c2218caad8a4b1c863de48db90f08f0f07ec1168445197e1f7c3a987871aa32f44b5f47879aa207ec1168445197e1f7c3a98edf1cb63df43c38e5d8daa42e23c3c7871f4d35460fd822d088a32fc3ef87531aa2390e1ca822d1dba2f4411792d704e60a7416f83569aa307ec1168445197e1d4c8788bed89b246dc8678bed147d1f7e3078a6d1c621d7479f95e08ea732fc116860f0f4216d46a887df072e46dc2ea95710ea61ac4a72957e997f08b465f879d12ea183c31986350f3a390c61e8b809c87390c4ba8a609c8725d44fb89bf170229641748fab14821f0451487512d9629745e48a648f831f046914cbf845a18d4319860f197e18045358e5d144932fe3008abb143e279c5358a2514fe0ba47d58a55197e53b455088cf11a631ec2578571117e21a44728dd109c6193467486fb0092076c7214fab864a556c432886710c62f8459788d1110a2d8c4a48cc11c8532fe55d86b71822175451e8cbf2d0a2b3279cd18714951f7e95187df15762b6c99e8aa08fbf1d64a8c87df06664c2a6a8c60115762b6c4828a7e888b08b430781fb14be111476e8ab11fe6258474c9227152a386479c8aa917a235441c58fd522d22f8c96b826d045e4c826a8c8631aa25b0279ccedd1c322ac4208860f26063ce411d91689e732ac4208860f2606196c7f98961244e2a547bc91b72b113a66558822d0c1e3fcc4b08aaf0f4236949138a950d625a1c6a8968e888b1114acb8aae888b08b431a86331036111455482af8e220abc1c5966329224364b1142af954a545453994f1055e0ccc359822f152a562c8278679095e22ac74c4445845a18d4319881b088a39761c58c39886a13f6855948c888b2a94b4794f1055e0e4c72e42afad1e53c42ea8c1083f707ec56884fd0c9e2b2c5478aad088a0cf42ef8f390c6618d47058711055e574227ec1fb155a2a3c222833d0bbe3ce430086330c6a382c56b8c390e220abe37394f3055e13f27bfc2071ec3415c7a9c0f70cf535a61c6940c987307ec5568a8f0bbe180c61c4ce796c2) (q (ReplayFast.packedGroup 6 0x23dc9648ee72089026e5288325042e2b5430d8603142e277c4d08e03110a23944b085ff1d321c0437f8f411ef2199c47988fb11fa304c611884110ba0a147be804b01b2026c4c7903c9efb285c4ef89a10f8e1f243ee87ad03b60f84a9c4f798db61c644c18f5383b619327a0cad50e5a0edc9dd4e9992c2246c192861b12da1e243948d1d08321b6c7fc4e03864a085c47b88c118da215c63d910d005a0a142d180d301b2012c3e387c923d2380c70cc4590cd12ed656a861b0c06277c4d08275176a15c470c88e5123625842ff864d03b6396c38086ff13060c8c36d8cfa9cb71e2422387289c3311fc47b88c1115a31ec65d859309ca439c06980490f8e47a43d4821116a12ed656a861b153a21dc51c8e43020603e472d8a7a9617193c6f48d030ea61cd403687b31c322ed4585861b0df2180c5e48e9919ef239479b87de961733dc26c8b0a976b2fbc5da8c629d3323dc6368c631d323bee88d89f29d3334fc62b823b18f62da407c88630c9e186c37c8dd1096a12dc6a88e991872290c5138edd87220e0274cc3251d312c2e32787b30ec60e942ef89ad1446295c1928e99110a246c58586190c3a3b7437e8aef243e19146f74edd864a37f439486d50c9246aa585c3251d32239410b864f0f66180c58586fd0df63b746ae910d2cd21c643d694810c993b7647988fd182621042d1868504fd2c2e30183251d32246c10b864f0f6637f480487291ba21b6c2b484b50f5a1f443e48893161620e4465890102860a142d38aef0202012a585c8d51aae2c2a74cc2170c9e1ecc47b88c118da215c886802d2cd60a1406c93969c33193c6f487b31a06386474c88e519ee186c37c860317923cdc4c687de99ef193c3d989ad14462a8c5e48e970c32187445588a911ea2d4cb358cf726ce561a74cc64f11ee22b463d8d3f18c658ec5b18e9715462da46308c5701f212d411d8b351a2a29c274bc4af1b5d38663278de90f66340c39a84d91c32239448d88771d2e186c37c86031e6e1f7c13e8e4312f13a5e13a864f0f6626b45118a3f01b2078474b86190c3a3a6437e8aef0fba1f1c026813f100a23d4b354e998c9e1ecc80491630db6180c30e86192a861f4274bca3f1c8603e40818a811cb734542c482590b160102721d2512272169a70cc4d904ea23dc63d8c6310ee386430d8b690df203e463d864f1a7e2d8c13a868726de08ec68a8e431e6e247488e4e439a7e30e4b2d4e19944630e451f4de99a061cd40368aa51556264450389cf15522ac430d86f92a9613646f48a49198a0c946fe86db1c1e221448d89610e5225b47ce8ff903be504a707c6f91bfa1b6c36c83250c9e23dc6368d3f0cd2050c63095d321ea11642418897113e1f743d4806508360cc41f193b69bfb45f46ae4de98df2186c3278a0713221adc68c8961100e218c69f8c612ba6315c25a823b1aa229cc1c7874f06fa0e042ea842b01f228c49e68da583c2011409e4d518656105ca224d19a5ee1e245398409071e16241bf90930b1600fa681c7530e6a01b466fc79d197f57ac3b64c39900e215c8374c0b96ee302c20492a0925f0c7439147b3807600dc01c919e8ea71cd4036875314ce2994535836314da2e8c5848be717011d4e49787a10ea62aec5698aaf1352279c50f9677159a2b6ca2d864f0c06340c6e887df096e12d442b8c7b1a7e1ecc0348c570e5e2cd41bc8f6f2cfe28f48a48d4c925f1cd4036892f17db2c245d18a2517cf10cc5e84ba3974605e493d4bd182ee363cacc4bb98862512421980172d0524be300892e90ef175435b8876925f1cd40368b09115e162c5d1881b02ee16244974ba38e220ae4ac6851b0da52c2628c870f09f924be6c78940915f10c46f447df8c9e374425b891b12c217fc7ce896d0fba43dc3e847b38c9e1e044b088f722ce213cb3485ff25991d4e86b860129fd13f65a3948e89170dfc68c838488c716d452f444590c631ec93b929b06da519c2d143b79df61e121d4d5fb15690de6a818a7e855f042c8b242a99b4a2ac20fdc6b3230105063ac875d15b502f63ae83331e8101b60a081fb14d22a3c5688aad00da2b6405e82a90c9e180456596bf15ad0aa655c8ad92a562b44556875d08223fcc4af896118f6168c5b4860312ce1f0c2ef84b510da2ab44f18a1b134a17fc46a833b06721ea43d787d110260f4484a83b705820aa422881db13e108b611792d703b101b60a081fb14d22b44036864f159654dc067c6e723d63d4cb5f406d828207ec534822d15ae033c231806d0f1a1b9c85c406d828207ec534822d15ae033c03696be83b30a94150830304e5033e0a081fb14d22ab41168ad715a2278c50d89a515722b2c0ec860f0c32187403680cf088a0ea42458a9f14a60e242b8847f14764674a4a8245201a2d42067ca8f15a2278c50d89a514fa033c52996411ece21941e983d1165e17fc6a587ad2d5d033e5478a7d08162b444f18a1b134a0abc1c98a3b03c233a408184a310ca219c43180cf01ae2cbc46888850bfe16a422984b50646542a157ca7d151e2b441bc80cb094628ec0748afb055e013c54f84af08fe22bc6d744a383c233a466f801083b305041168ad703f629a44ba8acb155a2b4455c8bc9153e076427e8445828207ec53483a909160e242ed80510b12128a1d4c387088907660a08acb157207ec5348a8f045a) (ReplayFast.packedGroup 6 0x16d268cc4af1dc123ae39a806d013627141398d19143e26a4431865b1bd229544758e9914fe1d4c1238109121d3a6663d842f07223f541bf95ad154123ae69f90f513ce26a440388c1147a525c06c81e124a217fc22e8c9f11d537a650f89a91a7e31ec45688071aa60e64b488aa129da55642578d970c3211743478b350476451c53f4d53947a0364928963101f210bc1c7837e9a3318041394cf98cb63d9487a8e63195f291c7ea8a4288bb12d422e86868fbf17fc7b247539a7e43d4431824724ee1a3c94d841313e109ce04d873500da2aac52f8273110a239448d89610ea61bec37c8ab1138a32bc55786050c0e0f9467c87df14920c9490d8dee8fbf5a443ef4cf9939e281c4c88a952b1633ec8fa81db198f187432647df939e281c4c88a31283607844458a7308aa10548fa47538ea629241928d1d0e52562c3ef8fd514e632bcb0c8ab08fbf292419287290ade347452f865b2a760f841f183e51d311d4e3ef8ab1195e1d4c51887212d22562a3a9c1e114be273c4c889c5155e32bc9ac93ff0e461c843038409063a3fe45d19283034e206a139c09b14be31b442b8863115a31ec3a9873500da2aac37c8ab1138a32bc55786fb0dfa09cc524832507ca2aac6638cf9152a33ec49195210f8643b267cc12f1492273c50384d91faa29ccac4927722260a0a663ca49064a0f944e78991146254ec441888717ba36cc3b486070e561cbc32285a71ef604047fc42738e6a01b43598aab0df22ac45d18cc707325a4454a958b095e138c26f804508e24f3433c81ff2d5209ca663c6f71462506c5398cc7065648ac5924cc7946229cc1958efd0d0a331a46ec41b1aa51f7e30d8d188ea7026c39a806d1556215c3a98ab1244e2a546f487630d62186c69f886314be196c3ef8a49064a43d446e8f411faa33e27a0ca732b121fba67cc61b140e264451881e119f20f846da83e31d3136d62b78db5216133e68a6845511022e6c58b896d1f3a27c246ecd1d122e2e6c37387890cea102424b94468fbf026c39a806d1556215c3a98ab1244e2a546f48a5f10ee28c40f082750ec6186c69f8857100e273c32d87df11ba33e474c83e319aa03548a680f902060d3453987a7196a345274cca071322507267ccf79216123769cd8f4111011f7e51881e1244e2a543588857100e1f7c1f18cd501aa340c081834d027e0c5c5398207008a33e23efc7630c36281c4c885df1462078474c87df07c223727bcc8e11e832e6c68c47df8c3628c40f08e991a060c8c3ef4e998ade42c448e87208fbf09d430d865b28361f7a6f4c6b11562297c55787a107ca34144af896717ba1f0c76586d50cee081c6b38a731faa59fca9d475394be27145578caf0ea6187430c83e51a7e273c50389911bd228c474c8a49064a191c6814e998d665a4454a958b095e25a463c872d282937a630283e503c2340c30391f49a071c8c6e484548fbf281c4c887b70ff21f644148c7b10c6215c539832b1ace0d1c10e9073049a037c0978cc68ea727146578aaf07ca34fc63d8cab152a1d4c5248d1d2482248c39687c30d1254ec7ea95888ea731ec65589c5155e0f943a986070fbd32be36a8ba31d7e22be4578bd110351d4e69f8c7b140e264419186df26b2393448b872d162e1a242d38b63096a08ec07c8b350ea527163ce93988fbf0f943028275152a201c50389910cb61eb43ec87c9105201343ef8a73085e3f541c78a3106fe0784a6947df9a7e215c6b38e6304391d4e68a8a728137340c04d89f7137e26045338a6114be2994b3e8a6d20b6186c6e887530c061f7a3a9c4b5096e26044fb8c7b1a7e2da462b80f904762cd452c8d15070229044e295bb21ea3e2cac8409b9a061d4c3b1873500da37a404d8acf159226744ed8a13156a5164b3a8caf149e0c94193891b12c21c8c3c486d50812511c2c495d71d310c9e192860310ae31ec69f85a321ea0c9c4b189671b661f0c39487230bfe507498e939b1ef6106419890ca864f12dc4b68f9d0f022bbc3978326995f32bc4b092f70f1229e4204838f2126162474cc58b123d32be55a86031426276c4ce8ac910c631ecb178b690b461adc07c84b7096a354453c838f0e9e0dfc2ea8409146e1e240f08f8b12ce17fc8fa90a0976b186c3278dd1096a12dc47b8c7b1a7e59a4886966b0c062da4add90f50faa2bbc585c1070f5d026e6f48d030ea6026c4ca8a0b13a62adc55e864f0df22c2c2b892f50daa1b6436d8e5b11ee32bc5da4e5b92361ca418e95bd1c07258448d88e51cb619325dac47f0ae2193c47b8857115a2d446d784e5042212a43018f6b0ee61f443e483cd0f5245340244b0b81362adc6818abd0df237a43a9873500da2c2c442891b12c22ed452583251bfa1ca436a85891c0610249aa87889c07511c5c3d5d7170d2ed65858961176a246c4428603157a187c3108ab70df240244e98a0b132a47d439487230c921b6c7fc841908a52ed655b8abd0df24bdc3c48a7508120e3c8498589170f162c00f4b0b956e2af437c89d31416265447b8c6d10ae34fcb348b0b1496085c192910d21ea2e1c142847929b21eb43e887c90f52012c1988d4c96172a5c13a86b72d46282c4ca8c391465026e6f48d030ea61cd40368b0b1342277c56a861b0c062ed452883250136380c472891b1d3217fc67d87010dfe3de2701c47f042e)))) (q (q (ReplayFast.packedGroup 6 0x271452a8aa114fe1d4c3588a3d064a347466786d5079a3e848b7432782d2258404d873500da0c9c536861b1a0a1e2453584090dce162ca2385892bae24a2193c25d02d2258448d845d0ae20c9c394832514ad1176139825d02d2258404d87b31aa2258448d888508ba121456d8a57147e349e1f28fc0890b246c88e8961110a186c682896d1f3a17fc70186031352279c51e856923ea3fe41f08cce88bb117468284848f6709740b4827301361cd403687b312c2586452b8aa31236347436a8caf8d6219d424b93a298f31b5447288850c9623ae3b983cd0edd1ece3b189611236221439a84850f6623ac30d8a57147e2c3668e83251dce333a475c91b223a2394442860311d60784721864d216200dc13e81010ad247d43918ee708a923ae4b0891b144e28fc68e87891c061b542048565288e125cad447b3931a272c5238aa3145e3474192861b12da3e740f087290c064e6c7fc4485a23a196c0978caf08ba3474192861b12da1e047ce85ff0e52180c396872f0ad21ecc04387dd12161b9402f8f7b10aa1fa212ec27302d2258404d873500da09742428de914ba0c9c536448584ba09cc04d873500da37a424248c388260c74229448584ba05a44b08a6d0c361e2420b88772836296212ec09b0d6609cc0b4896112362394442873500da097426c84850bb2230c4e288c9071e2c3445e88c716a62034a5388ea961b27143598bef161a23ae63c8d2691870c9c47581e124ba136430185ff1a9a15c46634485895e1acc39a806d073212144e28db5117a230c5a98c13162e22fc67c868f1aa616a430c95df04fa2cd26dac4af17de180c6da8c79120e24245b788d110d2577c88c9115195649dc30c8c9e98f312bc67c868f18f232ac2d4861906d2572459a4db58c062fbc2578d53120e2dbc46895df2232445465586190c3a327e2b88c9e9aa712bc347823b228e349e3008a7e890b180c19384af09b21acc2428a811a4e241c4848b6f11a221a488c8cab24ee18646a64d518c0220aa6a6ca2313d626b48fa95929a4f288c4d684af19f21a3c63c8cab2b1e16a263cc8cf0ae231e2242c39909b21accb5443278c363a3c6e9425d84e6026c13a816912c2246c472873500da097409787e7090a22f45a98c13064e445430d8b6912da168c3c08f371f3a1e2425b872d082e3532242c73500da026c139816911ca246c4b0825d0fce0e64693845d0c361e043c4872d081212144678b2f0d1208ec1be969114e11d4e53f8fd51541121639a806d0fce117430d8f9d12da04bc32d91151aa2241c5b7875316d2168c25b84b50fae1f84400889b021a034c2c985ff0909354688a812f04ea349c22e861b16d225b42d187811e6e3e7425b872d1a9b021c3eb8689106a200412880050219349eb4896191545327e8fa872890572b6ca2d92f68fcf2714b4895a284bb09d412e88eb01b2078441588bd118e2d4c609880d10ba33e488a87e724a204fc07e804d0f8e1ea432b832f0d1207b46a6482b91d6078406c82750cb620ac46788d3165e203467c8c9e90572fbc13a865b11d603640f08cbb0bfe38844158907184604fc04f804d0f9e1f248f9953d1ed520ae0f080d904ea196c67c87cf090a04fc44f8805105630b4693941b222a2a044fd861b1f163e743dc4d278656398c6548d4d07c20872475ca3f0c364bdc74c425d938a097447588d284bb271412e88c711d72034475425d938a0974586c907184623ae3008d5284bb271488a865b19f2506c12e860103c232ec6a98a1f14fe3884a4388030656040c44b8aff22f11f7e65d80fd0fbd05a6139809b11d605a45368c7b0c3632ac52e8981137e27dc69f88630cb62c345208d5114523f5452c9573048e349a6a8cd3f21ea0c9463d861b0b4612d425b8cab16d231b446081e101fa3e2c6da89971eca0a0c0998592961b31ec30d8cab14ba1ac42d184a516d203e4586941b2d89327e65d813f0bfe1f3a586c399009e1754737914b0a12346c24b80970ae911765518fd515010c9eb488aa282d334fc67c827311d631ec45688c10136196c39a806d074a177c5f78d51193e0c9c0b484af1956365caef868f0c32186c07c823b166a3b7454041698cb6327c1938c7b222a23045f786031a7e33e44568c6d02d232bc3a9832521ea17fc22e87e9161a164a67cc4b5293d1fa63e387d10096084c142445d9a7e215c32d845d090a33e444f83311ef601923a9d63b1faa27ea0b4cc7b222a23045f786031a7e218c32d832b24ee398c2ff81690b26034c3f48753048e481451147e98656295c4f987e8993f31ec88a88c117de34fc40380d903c2494465d813f0bfe03f422e8ee11956327c30d8a569dc31f3c87a8f64864f23043008c7b222a2fbc51f89ef144e186c1934d5184e623045f788eb1a7e31ec4568d51095e32ac4b48d972bbe1a3c30c861b0caa03e411d8b351a2a2a026a8c09b04e623ac6a883990d663b847ea96a89dc3026c13988eb1aa23b8443b8a709dc323045f78d3f115a0cac73196912c762a8c3f4c61b082e11120b4cd3f1cc611742c884851eca225c08487e9101e05a26a8c2751a7e31ec40388c10cb6354406c81e11976004409f85ff08ba1f3c655861b28362a023e7c04d0f9e12126a8c8c117de31ec4318a3f13de186c2d184b7096a354474cd41b145523ae139809b0e6a01b44758de9938a) (ReplayFast.packedGroup 6 0x3bc2950c1d11b1d0c1e18383030d3549f6184830d0d353b16020809b02f6026404b948f0bd2099c9a643bf80ea3b12020c04101360efc502c5190e162d1a4e8c55b0aae34321dfd48f0083026c50286ab0d4a1ab44e8801d0032010495d82bb0b064a840bb83c9271e1a4c10282e304720efcaea4a05a57627440208a04a3573e9452b4a0581364b340bb8095047a102415d83c905be51ec1e687a101361d242c1801d0a2a4b648d5938f0dee4d9c25284d10baa49f43008a04a6cf1a7c5a2823b26ce4e043c1896110c63df41b5832b08c54e063aa8a7f14aa5aac53551ab8e961d2400e80192356407c1cd8b4504b6088c277829e93a301042c4858b0b06023c4e853778b12162c95752cda43602245a1869a80834aec04d92cd00814d9e5368a812d56295a966d32705761dcc1e4817115f501062c592cd0b12523401f8041011e32fc220874307014b362c492af8082010c34f4a05a8b62aec53f8a3d140a29aa4e8c5890136523402189d1255e531c95052bb8b064aec966809aa67b29941958a78a5df2ac45518a6d14ae28fc0078acea59b162c38585891e02024a95dcba50b16026c5e8858925421aac95780431e021c3400a52afa7f25422950c4d12a121c34a6041e38d36099410181e326ed49f65528ab114e6489e30d9226a4671d3c27782a2974b511c3768515174a1dca917c6ef0ee548ae1c78e36a44f31fcb0c521f956a2b3ca2c85a2a4371a7c50a8698a3c71c2c05351ab89a246ac5a551b78ab6155c34c51b58d36157c34f51aba65a1a7a88dd1ab1b72446a8d5c38f1a5d444e8898a3ca33b2b545408a6d2d62295a6d6cad315b629fc5358dad14aa59dc1958865048e2cbc344872d1389461e5698acd14d637f452a4f3f86563cfa8bec4170656459612391638df227121dfd2d9077e14cc2f64b678eaa1e145b38e8c846f0b9411b514b803a3f4289cc2b322d61b4288dc38f1a2a02241bf43a987522ada88cc32b1951444e51c8363146d43de93e844ea1e319e4172867486f32a041bc8a7aa19f2aec5698aa1147a29548cd8a7ea197599c1ae50b394ce29b4535836314c942ae03a80730de9428618886d2a13726744ed8a130fa540366a18ee49f572a4452a955b14fd3e9eaf783c89b5b2b4c5358a551b5a29fa7d0c1231b713e6606c813e9efb4c2c53f45358a12141c29a85749ef325c4554958926053d9653c955b149d2c761cb8b1c9e83208c10e4efdaa0e3bf2781c88b14613bf64b994f90f113b8635b965e9dbf193c5a786690daa11c4a00422d8d660e541164edd95263dcc7818ab09d77330c52f40f781ee5002757c3cf110a409422685ff0c0647d274cd2890c993a3e20d8ff89bd32a0c7f88a449b6b0e3c7274d53871e394a697c42b1a5d14ee3b9853b273d30fe61f92508137160c04d4d4d85c608e2203c2e7080d2ece08d8bb29a8b17244584b87807e01041c04b1b8dce4e8a4e2cd450f05117616b83c481371cd4036845d01362e8c5848b1b2b324f6a04dc45d01361cd4036956b04e627141398b8697db48cc667482b8f021d544158a7e88bb1cd4036809b08ba2e8c2c4959717da2c2458d95991d752c6e5d1801528922f4222ec45d0e6a01b404d8b1b00320aec5c387a11a9a08146a9951b04e20c3c1888e449aa70aa41ca8e151aa62eaa154c2a91555354e30095f91599353639a806d0136117458d8b870f420aec1038221044a546cafb91b50daa14cc5a386f71dbe17b40bb927f1cbe0f346578d4d1aa33a3486b4d4d92aa253c47b8b9b1a0a2b545a78ace995f55fc56d4b87857600641fa92e71f320f240b88afb2ac25354afb4b1b8e6a01b404d89c50b12162ca2149c596360fd45c382d506ae0e5c4e24b8796362e1c11a82e529aa3aba5c3c3f5072a0d64b0589c5acce2fcc2c4948d13892c6e2c585890082593222ec45d0e6a01b404d8273174620f458d8271294a2dde114938296370e2cb3192d7071620f42c592e30b1200fa4e2d4bf0881117604d873500da09cc22e94a492530e5c3f3483d8d660e5499c47e7a5b24b6c1ac823101d201e222ec2290576566c37586e9236909ce3738c7082d319ec07b8676813705a4ab5816901361cd403686e7214a16245c3939e82d3026c39a806d02d209cc5d1845d086602a43878519168e4eea22ecba325060c9e5e880a884e71cd403694610dce16242c594730a2a4e8a12ec44d08a60f34325883d0ee505a639a806d013605a412e8273064e180422e448580d636e46fa92c488bb279c50f89a914d61ddc37b83a50bbe1bf437d845d14fe0cac242886318f649dc3dc8891277e213c33f9621021216a2242c45d090a29fa3d9c3e11ff112164428a6b090a28f419589e7143e26a42ff860312521ecc52a8325048e33045778f6b1ef6084cb4d88588f67239413a87e70ae21eca494c60f0c3a191c3cd91f51bad1ece2578cab0c9a233c0ed8753917e426c3f0448582062ddc9158e4288bb10bc2c585891e0224c2193c2730c021cd4036809b02d259dc12ec6f70dce097436586cd29620acc15d8b1a84bb1b9c65741698e6a01b404d8327138a09740b4891b04e611743008ff114a9117639a806d01360c9c4e2825d02d209cc22e8601135229544f3891b110a34741928cc10e52180c325939b11863fe222ec09b064e09740b4891b110a09cc39a806d0c02)) (q (ReplayFast.packedGroup 6 0xba45d1806d0ec61cdc4998c13127a23a479b9505127e1f0c57f893b165e36cc49a8c2d11ea1c44b078ab7132a29d4301840b0666556c784836d2a5e093434186851a7a58e453080cf156a42e436a9618ac732a5c1998995079e359c1a3902523a202c481786b51569583e01d85df0eee15f4307863105d22e8c03687630e6e24cc609893d11d23cdca828aff126a2eb438886350c662fbcb0784b7096a48fc96587070bce1b4ab16c5a71c6229641e79143068e4094b12d0731c01583e39b893d11d2183c30189331826169c49a8bad17de00ec49f87c315fe24ec6d98c2d0e220ba453d840b06663c24084810b19a2299c85c85ff0daa582cb0785692c3f152c8c24cd180760f3c94b9037178a334481e56178bbe1ddc2be860f0c620ba45d1806d0ec61cdc4998c13127a23a479b9505127e1f0c57f893b165e24d461688f50b463b6c55b899513a6102c199955b1e120db4301824d2c2e29840678ab50c9e1a1c98d9619969e35d494085292a2d585e199840b079e359c1a39025252e02c481e87a70df61a1aa82c989138e2a345438a6f0b46169c25b8109021627c45778657066a22545754df1974618c42be80f700da2aac2be860f05d218c45528ba3150a2c647498737126a24cc49f962d185a304c3e18df09d2710d43888631217253a42c5858904c625ea6f8c4af152a281c4c88a5f079e0cb46598347204a081c83989f1042208245548a490d6a415a58cca07132229cca8a83330e7e24cc57f8f0906da0934084810b13e22c5a275d61f0e7503de2be86311746183c07b87a51a5a0c3c8ef92730daa1294b0f873715722a3c56b85a307aa3a4cb0b40f781ee18c455c8ba3151e1c44319860f09d609a421a86a32c4a12945658df114a653a45348b19133537c613487110d3618c431a86330d5e519ca4644eb8afa2ab43188ba3151e1c443078a7d09d6245c44088a90c0637c45299505094a097a6f8cba3151e1c441748d4884bf51cc12f94250d5e2b2c6d78a9e9a93102c4f189a5064a40dc8e68cc114d20f4485c8ff91be113ae6098aff157229f42d1840b094a352493940f78e7658e44998c130c621c445d182e90c1e13ac21a830f061649cc99484a50306168cb0c80f71db513ae49d88bf0c621c445d182e90c665904543860301ee29d413486a30d3658942528ab51b5e2a5c35794e91f2503de31889d3132a24fc3e1893315fe24ec45f8db30c66102c784823b24e61a6cb1284a5156a36bc54b86af09d63e4c52580f7064a3e9436a872b2c9b33041e88ff8ac8324cc60987110c1e168c252963d9de25232b1cc57d17462a1439b893315fe58f42529638ac7b1c4493990af047629cca8a8f08ac7315f4318962d954a183c97e5625a37e16242685621950a5a3c557561f9266304c2d1956a9f272ae45308f93149558665479301150d58465568a851552297c7c98a48aaff0e2c9e14d3d8c0615c42ff8d3d095a55fab07c7371266304c2d381090216348c88a85a315de1f843fa88a501ba12ec8f98bc6841f12d408581092a1627c436d820f1a1d582e2b884ab19f655feabf864cabf70f346b355f9812a02649668e6897d308ec5f44c07809e301a9bcc26126f1548e21a95229df73bec4fb55f7999e28b2af7cacd18be2b4aaf5c7111c094d8e35a9362a82310d4a0855df894628ea878c6a721e1576e535899314fd4d06adf800d26814b1e35792c6abb338743b955d78d76014428255d584ea357a639cc7314552f9e5f39082aba32a0c5459587150d56f6413910aab5b15c41658d3d0c9e2e4c804868705da1f4425687dcab471f74884559b8caa5a2aa0fc2a7283d56661c4837eab2729f4b208ce92bb6294a6c5d2171b162d52ac7c6f300f21dcc1718676aaff076c8fa4b398e6e2ce46ba557387264ce2ab7cd1d14a9556653891cd148d552e3d28796aa8733ec52e4e999d32138aa9ec25f2849542653f8abb14aa2a44a848a3caa635a54516551b83c228daa84d68d1ffd541e3899698aa0709849e64c8194aa2b345488c8114d553fe10b83cf065a4eda8c7d18f0a6953c604e8384a9cb18cc31a8016a9bb004c00b803ca9b31024733418583de0612a6ad67324cd25464a88860a9a7173c60854cfad1a3702a63cd850c9952963278afca93f12bc2b88c68a92b43bc36951db8ba6476a47fc8ff1fe152461b68c1d27fd521e5928c1d19e15206ab78a8c9163173c4584b658d622d92a39c70d258d272638589c8a437134490d541396963f44119807709395036130838f143a38da9e4d3c913694aee38686d283c7026c15a81e30c6a10cc73441e3856a026c95d86310c66078c3559467281a504aa37ca5515424e7451e5467803a005426894438e2a3bc2a09c2b52576026c3198ba32825506e5248a95155250569ce8a30a827005c9d1c06b008649ca0f1c2b5257618cc04d81e3274650365d18012a7f30e5c4d553bf872a48ca0f1c01528921c540f153a3856a4aec319809b1746005c95752bb856a026c9c792bb2745067e0cf81e4a747026c15a938f291e4e5e384808ca71f10c48ff5381aa1e11329b3c71309961a629a6c86319854aee5028014a543105c53f4edb8b4629d2762c7ef14d517a62ae85610d310ad6020809b1d8a3b6c00e85830bd20ad276dc58b008216242c18eda856b4a8400a82b507964b3418986ab09a2) (q (ReplayFast.packedGroup 6 0x102c1998ce91c220db451c823b0216042479685a3209615a4255854b1bd61ca454e8a51062e013c1c982a2a0972fbc8258aee9ad31cdc49a8bad17de24fc3e1893d11d224cc6098aff185a33446b49143014227dc4fd8cb713fd450e30c861d1c621cdc4998c13222a24d45d68bef010e2bbc96392e522862962972c737127e1f0c49d8db3126a30b4659920d20794b1e44796709ad344542cf8f370b4635a4a824cd19c62285c5468a7b14ce102c7089277079e462c7968cd10b45450e20591428c6715f45d1825f01ee056455686330afa2a1438896bf20ae286452f820714e60f3c4c94ceb8e7e24ec4998b2f15fe33e491f46338afa2ab412f8ba3150a03dc0ac86330c32281c17489cf0c3a1f843e58aab1322167c04c8aa90e6e24ec4998711117e2bfc50c8a732d825454aad8ce9247e592c024845719d6135c54a804f25821e6c18586d2a583153ca1146339746097c2be8aab155a167c17480f7163218c63888a1884bf03dc8ff938f0b1218c412f8633151e162c30c861d05d2278c50d87e10f962bbc04c859f0e2a0c3c21a8a7d0616102404a809128ce13649638a53064a278c4d285ff209622146368863040a33a410395cc8c67186430e80990b3e1c5418790a3086a102417485df0c6602bc7968a6f138626144fd8aef0e6e450e49f87c30bfe412e9128e0a9e5b186430e873b126a24cc49f8bad10da304c3e18bef222a4894ae487d715de1f7440a81671c020ccc7968f7f87a2113416083b09c1757248fa87ad07a21132700c73b127e1f0c49d8db3151617fc7d187ad241a1b6c68746338132167c38a830f086a102433e82e9012a024435181eb28ce129426c92c724861cdc01b87bb127e1f0c3198a6f13f6412c43a4d49832e0f443d646338e6e24fc3e1893315fe24ec5f0803702064894ae4808715de1f8441a87cb009618cc784825327da3daa319d5c9148a17fc9f687ac84bf18c407b91ff061e18cc80b91ff086a29f49c78a8f0e2a0ba42d188cf11a636cc45f87c30c06097c6a48a528c6b405c2d1463181ee18c2319c739202e4bf2318c57d155a47fc21a8a73271e2a1419989cf140e167c185830f08121c5417480990d46129439f893b12662f8457f8c13164a0db40858589291a168c10284d10c32081c26c92c70fc22924107c7cb064a573207bc57d0c6618d407b94e500d6004c00a8043041e49cc04d420f8c6a18cc07b801529ca004c2be820f2a4913ae196873b079e24d4499893f23ee450c6168c130f860d1c2d385a301a612dc700810d081a1ff494b8f6a841f03dc70584eb0c6618d40548737126a30b41078361090a18c4b1b86e7019e3dfc1e046318afa18cc31a881b041e0d842429267002a539400988df006636e4035863127b6183c32792c1170225d43c88384a5831cdc4998c130b4612dc49f87c312762cbc19683cf116a58626f8cb8117764212107c6330c6a4b14a7286350c66004c00a857d10361cdc46f887f0c624f6c30789331826169c2d184b7096a2bfc0198603247e499c10796370dce4e643b9939f0f1a513a107c109096e12d40858af30e6e24ec597864f0bfe083c4eac6fd26dd13ae07b86330c6a0054a728013274509a6035927281ef03dc4ea857d013613ac696871104d21a6c3a193c293ab37c430089d4a05f00dc7004df181ee15f404d8d3d09d634b43ce8711174618c43078abb152229fc52a833308160c94a848df1094a168c46988690f860dac1b6903708a608ec07c8a6b03aa1a6c9fc83971c6b1d049604df18afa026c388963c93ab03dc2be809b1a7a13ac696879d0e222e8c5428aaf149237c4134957f0d36297c35289d5155137c62be80f7013613ac6968d3d14922e8c542879d155e0f543888a732a2a0ccc8e6904f110534f6356947289d715f404d87110c6a18cc318830f06164b3493986d30d5638d2157c9351266235460986570b460abc2d340f78afa18c469e956b0afa18c407b8ba300da1cec2be860f0c622e8c07b806d1a7a18cc31a85df09d610d44998c130b4e03e4aa644eb9d2655aca93946109d600ec25b84b50e7624d4499893d175a2bfc4748bef1e6e37c2749caa5155e2a1453983d50eb2545439d83332b6a24d4499893f17ba21b457f8c130f8626c41d983b51e1207d483282ea9be348fc7be4b19954a2c645424d69896e12d491f962c9a7b37c407b92e51a7a3a4c2be860f174618c40368737127a23a479b893f0f8624ec5978935185a23d4174960f007635a455b8995205d35a601d84350e6e24f44748f37127e1f0c4998c13127636cc49a8bad17de169c07c95232c2e12dcb12860306c20ba4af190251ad1578e5778e0103c217fc7b591f507a211526b4c0f903b6103c080864d08a628a438f871d1ad2578ab12c0af0b120242b0cc7371266304c2d38935175a2fbc49f87c3079e5adc81296252111585e39b89331826169c07c8935175a2fbc01d8361127e1f0c49d8db305d2299c1e7832d2d6e40948448a3920e635a47008a510ad2152c6f5560f8e6e24f44748f37127e1f0c4998c1312762cbc49a8c2d11ea168c55b899513a640be5308603079e0cb465990252112081c069902f156a3d863738f60a05f193c81752e58afa18c407b8df11a7a183c5d1806d0e6e24cc6098a870b4e03e4a91858925c934f6b0b803b0bbe1ddc2be860f0c62) (ReplayFast.packedGroup 6 0x1f0c4998c1315fe24ec45f8be11b662e8c0ac947b0a1a069c2048763244a572458c88b904be10e40d385df111e07ac9dd4b19951a2a2c8308e970bfe47d454190812582291402289fd848e0a0a42fc32704be217c37389251682591242fc819118a097c193843928f614542c4840910be29bc39b8933127e304c3e185ff13fa1a6c34c84a50b4618644fd89851386069c91291f52bce114c2268a5903c20f3458c8a2a93fb206419388c50812097c21c858928f6145442f8737127e1f0c0d389fd04be0c9c21c947b0afa100c2a78589081249cc5d29273064e29bc2be95790d8221d452c8b3b079a2c625d2c25b297d27f639b893f0f8648942ff8933182627ec4c289c3094a168c30c91f518f9217e39d893315fe27f434d885f04764a6c7848ba514b527f639d893f0f8624cc6098aff127636cc2ef89fd066638441b6823b02121a8c25285a31e5a3a14753940a9773192439449fd8e7624cc57f81a70bbe27f4939823b25360dc452d8103174b00345168b198b164cb43b9960706b927f639d8935175a2a2c2ff893f0f8657244998c13216a48945f7893b117e2f8425284d10b4616a46d786af0c32040c0848a4523ea3cb470082430f92340240cc0f7118a097c193843928f614340d38589081215f44c88a07139e2a14539833313fa056426b8aab0e7e24d44998aff1c220db4b25824f049a042458c89f10c3233ac59a8681103a11c4b3d881893fb10e40e18dcb13fa2c263739647168224924fec57d14e62a14199873b12662bfcb608e1104761a8c34d84d109da13c4357814d2c2203a457d90b8918b03dc3cd48b98e6e24cc6099061126a2eb45f78aff127a22bc7848ceb049e1a1476f85a2916f37dc46248af8816104c57787e1010e22dc4fe488f975a2fbc50b8a8d14f641dc5648bad244a21b42ff8c87111e194423c881d04ba12c48fa488f86660db408487b1271e20540b38f7e90332aa48408475152913f696292671036004c00a80a910fe00cc46f873b126a24cc49f8bad15fe304c3e19061117633ac2ff8c86864f097c1938b0917cd0c9e58484fd086615f4193825f298113f619380f727a50c9e12f80f709fa2c2419393db08662e9227ec361085e4a0ca2384850a2a05dc2f6432781ee13f419393990f1e2e92193c4fd0e1e1bdc45780f70ec6097ca0783a50eee177c39b8ba3126a24ec4998b2f18260c9c219881901510c9e07b876304be503c1d287770bbe0c9c5e8881999f22eb45f792c50026005c00a963720c222ec46f864f26de093c5798aef112a1a8227ec0f709fa1e6c99390a489fb03dc9e188af04be1cdc49a8bad17de24cc6098aff127a2e8c3b183a50eee177c3cd8409291a13f45dc92c52892004c00b94f30c9e17fc83088df0e5e223c6cd88b9096a2062a79c0f7264e097c5dc92c50c9e213419594e5970249ac3b9548da786503c27e80a8915f097c2be948d0e1e22baa46c0f704be15f49e1881b09fb146427e540f9cd21c24219808d140a523a9c7c7d50fa21ebc0df810922a52e1e21b940f00262e1a7c0c18f1f0131e649a8bad0bfe2fbc4998c1311ea306430e91f7271e169c1688c79020e4e9c3d45467927e1f0c49a8bad209624fc3e181db1bbe4e3a63cc64518f1508e117839306ad418625b9060a80f44745f787230e4214948fa53ed86562baa9e1c4330f354e8e127936ea71f24f44748933182618742d381ab0c992d26571826123fe501c5a451ff84c250928e1c1172b3142d601d80370b52274a0dfc7dd0f5204240df50618c32168a643c33308163a9c2a6904a974700ec01b924313a5286694484e48c6711fc5e342e9ac4e28c212fc58301ee15f412f809b23fe0c3c2c480992bf2470c939425f84be4184643858301ee42d45d186330afa1c4450c825f154a2a1c53a8ab5156e1cdc199840b126a24ec499893f11ea30b45978aff0f860db41b582e929194206201854f2582420428042e988160ccc7f68a4b0c9e274c505899505d2025404c870729e64ca436a81831aea343c6568481250258e4ade87d4a16b03dc3888a191746097c8ff95f9061e0c2c2c486a326521b340c186d50b0642d297eca5d1b5e2992972ca85151636bc54150b585d202644ca89d3150e29d426887370d5e24ec49f8a4b1b661f0c8e683252c9a37ba6b4c7dd0fae17fc40a87d1212a3dfa12fc25f190f03dcaf542d18e6e24d45d68bef032e1f4416882cd1a1d22ee30e923084bf097c319c09501321c44373952884bf15f42cf825f174601b407b871114321cdc49f87c3127636cc31980a5014644744fd89ff0e56102c98d46338bbe0ba42be859f04be18cc5d180f702b201b43888a190eee1d8c6b491430e6e24cc6099115126a2eb449f87c3127a321c30e8619010e1ee43f088bb13fa17fc3cd840920953b7e30c840b247e001c79649fd975a2fbc5458a6f111e193c2ff96710d420cd44fe89f1103311e440c4c878bbe1ddc174857d0b3e097c319806d01ee1c4450c87371266304c88a8935175a2fbc49e88e915fe24ec6d988f502b21d8c2d385a30c06541425284b5096e48fc53c952d0c9e17fc6438aef23ea1eb436d8665128e1cac2388a430aca42d2643c1db0202041c3268a2b0aca3b7c103807114860e4c0278c8703b1450e39b89331826445449f87c315fe24ec6d98935175a285c5468a7b0bfe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1c50d89e3134a17fc4cd8a530432084443887d12b3a1ea48f4825b15c220720b6c33310c2220c70890370476294c34d89130d45007e07b801f02da1c3c70241bf8666398c67c81bf0f52093c20e810906e505b607b825f02da15f400f93d3086e53020b6c57d003e0c9c2ef816d04910b4637e93a2849355aca3082492a4e1cec49a8933127e2eb44368aff18261f0c5f78f7d216a418445d833308163844ae4922506da093c6b44249955e3a4c54295152b9505b600f80f70e123812067c20304d5007e00f80cf0dce3afa067c0f704be0c9c00f81750e1e1e6c795857d019e05640b68249150e2ad45308ab70c9e4742124cba304be05d429e87630eee177c12480f704be14f4387879b081205d439b8935175a24fc3e182d117de30b417689f714ca59f4387879b081214f420186d51d7d100e49a8bad0bfe24fc3e1893b165e23d44248d7528ce412c23c8c7926dd0bb619690252bce4a5cae492b085a32fbc50b82ed14cd092639b8935175a2fbc4998c1312762cbc47a8ba313fe2a345458a5b0bfe59a430180650fa21f6444892c71aae0cc4a7b87a90dfa33e2067c0f704be0c9c00f81750e1e14643cd8409019e1b4c5438a61054e51a4196873d079e055ca7e41758a321c3c04b86d30b1603c44d3946882db2a1439b893f0f8624d4616840914be58441688085065a0f3caf38207071a0d1c2278317053a0a9406581d506f6013c2eb93fc819f15f400f870f01ee0c9c28c879b1e56102404b825f1d7a59943698afb054e48e4078858b28d234344d3815728e2066425284c70bae1cdc49a893b126624fc43688bf18261f0c2d480f927fa4b9404292fd065a0f3c1d8408594be430c518401f81ee0c9c12f8085150e007c04681590e6e24d4616816d019e415c7e98a6082db15f40428aa501ee097c00f808d156e1cdc49e8c2312762cbc9ed84370f361bdc1938159156a193c9b78687047612941c2837d01f2045ca5d85db1466153c20192510a022984a0183871495007e0428327150e03dc53a8333003e1cec49a8933185a2bfc708823b02da0564067905714c2081ca5e416d8e121624851401f864e02145438a750666097c9ed81a70afa2a9407b89d31416265455a8737127624cc49f8db3117e2cbc57f87c302da056455b801f0812162487c84d71c2205d454b908128f5007e0428ab501ee0c9c12f93db14ea15f439b893b1b6624cc57f893f0f8605b455b864f02b22cbc45f893510da2a1c19981a7154a274c50589950816384487c823b0b12135c0ba8a9723a24204530879b0b16007c11082050bda0a9c36281571a260ec20bacdaf08fe1a14a8995ac82db2a1c19989d3132a39a438484090b12384411d86a30d3613443578f9314964734192824307a23e0472e872a810b03dc193825f010a09240ba86e70eda1e3c2be808d019e056482b82070dce4adc33a84970b1612349968737126a30b4852958f078205b40d094bf03a60df4111941685a32a1444e8a5e82eb0c9c04282490dee03dc12f808d0e6e24d449d8933127e2eb46d98c130f860b445d18bef02ea10243c78437223a25d493380a922464184176c5ff204a180c8fa95e682eb03dc12f8085011a1cdc49a8bad05a22fbc5d1893d184624ec5978c2d064e09240ac82ed0b12135c27e850f1516284c0d387371266304c830893b165e1bdc67c8935175a2fbc49f87c31b6630b41b081750a2a1b0ca5f81eb2b7e1dcc53283cd065a180c65984eb280e483429692108a1f1bdc2be958726de08eca04838506fa023c07c81170bb6143ca5d854f0a2a1b243618403040a14041038cb32b7e2972287d5d123ae28841c3805089fb097c6dc954c85db03dc12f808d015216240ba85150d8652fcadf8a8d142e520453390932d6e0e3451c41758bda05b40ba8afb0da10b462be80f704be02140468737127a308c49d8b2f064e092437b815910362aac554843726de38ecb15823b0d0e12942c4838501f2045c2ed8a311b4a2882124c0f704be02340ac857d0f361624a3b843709ae02a439b893b117e092449280131036537448f92c11d2e24aa124c6d305b648e2046ce690e1210dc046408581ee0c9c2be825f10321c240ac80850dce033c82b92b70cea38c4103848d0e7613f449a8c2d214a0f342c58345011e088c91d408581ee2064384825f064e217c5d187371266304c49d8b2f02b21bdc3bb85df010a29ec53792c514f241849b7864f04921034176893f0f8624ec6d9825c84931cdc49a8bad14f217fc0d389fb17de2e8c49f87c315de1f843ee883105a2092412881eb25950926192922108aa1b6c0ef87ac810b1d8c39b8935175a2fbc45783331266304c45d893f0f862bfc49d8db3185a102c70895c9244a22e456485ff118a0214124850f111d23168a18cd08a1f2fbca03850f0db63d0a457c7371266304c45d8aff12762cbc49e893513fe2a34545906119f24dbc4578af3066e366a42fc57d0e6e24ec59787090dee264450389cf150a29cc5558aa91c761a1c25b8cea90330c9c12f80f7118a162440c885f02b2135c492832701ee056412f843928f6069c204857d0e6e2e8c49a893b126624fc5d68be1117e304c3e18b1913f629ec5378a7920c23a5c2ff8a7121024b04521804520960c9412282829633177c3bb857d064e03dc12f84390e6e24d45d68bef127e) (ReplayFast.packedGroup 6 0x450e30d861122772a0400f8a76a24729ec54086f90c2a1d6c3c051199c16346287cc7550c3636a2840ca8115260ccc84050dba4c228da85ccadb0c2a2b12850d2150d9540fe51e903f14fd42067b98a8115b62af451f9487152541862c4937704ce3e5205fc9b5017e4f22827c5831ad1412e2c4858b255e096c7ca4f1783c635a2735c61b1cd63c5a81fcadb28b64dd27f1ca3d14aa29fc5628aa1157607849308047020644ea799c04703c2201c43188ad027a4c14271900f1fc603ec22c8f32a05b00747ca502b8bde29da7fad2ed14fd3f661e483c5039249fa7b9cf73254653e27e9cf0927e60dc27c9cd6f15653dfe2fb85931e5b2a8423f8acc9057105c53b42e9a8c63cb406596671efe0ba430785ed1e190ba64158961100e180453982e915493dfe51e8a7f082e516c55d96312656200a796c35d29920f34b10950d12ce1f0c3008f2c9e874a8c7844f2d947a341c5484e9786563a5a78dd2b915b659dc3c04edf912e227c3ee80650a960b2a76ecc93082e3afe9a689609d7b185453b4ebb8446415a74bc3cf205632da749ca8b18c22a32733ca59145643145374e5d9f5e430a47cc5d30b39135626a88f89b131b646c444d589b221c456788f7156222b44608a2313d626b42b88e5d09ca2b54733904516a21b6436d860309aa164a733c045118223dc51189eb135a081c10b821914ae453c5408e670cca180c2c985ff09a9399e42b8a23135a1b5436b8adb1ed61dcc3e483cd2232012272ecab10cfa391e04d8f1a9c770f3446088f70b260d0c67290449c2b31ec6cc4e11823651b2705c8a918263aaa700c7c1150137c61308b5e9bc7085c36b91769b97215c5588ca9065a2a4c15a8f1a9b4b0f84664834d01b22ac49d98d671501366e25484ad15e112e622c84b884ef2d3c39193a7058e09dca8b4d69a1323ef2680c5ef155d13c62788ece99c330b446a8d57069a0cc43d483e30fa133461f290da98f31ab43a54297872203b42e98dd90e9e0a2c14b837d18f20552643d1a701da003424a859c98fb1ab4a064c79acaa067a61fc47f11ea2eb48228bebaa66164a5f3cd1d17a3256c6d54ba5828a42825d1c1cf0c7915ce2c98ab0897f01e43798e468913122400b84bf0ae518f631e801f0c85089e00f822696831cdc56b45738ae6141259ed0991f750ea61d48abc86330c6420690fe96331a9c33a46718ce240fc114892c8ce303bc58c867106ba08a459e492d8afe24b259ec59d092624b62c0892c8ce32c2451f8b190ce22a0403a83cd001a4b6456d8a931ee63b642bd857d06662af45638b2510c21f0443685e3076919c6077838b18ee0d6c338859c96772b1c2f98ada963315f407780751dee2b6c00687710e8a0d62584c9771d9e2b8607783970ba64db40aa4a21848e2cf46a54a17873249924e4c38f1e3a0e541cc82b51db9269e9d9894d81363c7247fc8ff01f229b454983cf065a28fc04d8ab1298a30b44418edd03c240b422a8409064a0e0c1308a5691ff29b454983cf065a3fd451f8c3f298922e65408a3f03c2040c51189eb135a23fc45c8a9319d2128c3e0886110ce218c06586190c3a23d461188d1110a04f42d488c31ffe113c3f08aef14ae0f340c987cb072a382c026835f0a5a136c103822f0cd62b3a492c35925b603bc172807891ff10247b98bf307ea05c496748c583c63c7245cc57d056920be129882f106a1eac04386190962168a457c863138122763c6878f03a5224657d9400911f06b40d5836c90e32ac4b1f8ace903b08c433b481b9b7201ac6f8408d9cd210d4046450f86663382280ce670d111076354918085cf10bc3cc425fabe2087207bc22902d1007e2be80f704be007c04d870905ce3e3c280808d0b061072280c57d0136131c287441d803e0b9c2be809b0e123e3c0f180f70b121404268881b083a2074b4b96210c0213aa40ec01f05ce15f404d86a50e12078c07b8e690d36097c40d826b04061b348b586d50872070c8dc823b083a10040d280cb103a549c5769648903b102453f8a5514d60c945f5894c903715f400f809b0e120b9c0f180f71cd2162412f84390d4a2e9434d42e78b0615f400f81e304be03dc04d8e690e12107440e84390b12102440d86ab0d3608eca3d94bf0a2a162c12d820303fe1b3437a807305ce55840f18e311902549c985904f10c23c2242fd44d15092076734808d086e1464b2789c8903710742be801f01ee026c384879503c639a42c4825f0a02372c21c84d1038649cc34c86ad0e821d0c9268ecf02a600640ff96211c2a38c43008fd89033215c6b3450f8afa026c3529367236a2d2c2c5932c8a0315f40f19507013513f63568d1089d72a44a75950888d711ac268441d8afa007c04d80f71bc5100e436909e86e723fc6a54327953a3fc452842ed9d7629ca00fc583003d0926a8a808482eb41dca29416d87260a7200fc25f01ee15f4193801f00da39a4384879502da1464b3286d3028a1a8c25284c7153e1e9428c86d3054e1024547857d155a0bb40ba8daf14d251a4455832d079e055ca7d416d864e03dc2be801f00da1c243ca825f0f4a023453e8e69210607240e1858908121c245478ab90afa2ab4a3d850d0a2a0bb4124816d14d1092600690b915f6069406580e92bbd05b653e833315720f3c301816d23160922176cb09159509261e78c2d068a)) (q (ReplayFast.packedGroup 6 0x21b419e801f142209d401989110a02121447883c10ebe0f3c84f88d5068e02cc3d3450192662bfc01e8383253609341278cc31826216c9f88017002a004c00f8a1111be21fc93b810913e2148211bcc311b2d00f60358015002e004c021819f2c6e4fdc0548237258a2e04117850112820354841873b1266304c01e86b51256376494e8d99026d00f649f87c3033e58dc5c0822f002a005c0098383007a01ac150829f07260c5c87f929c846f09d440d419f90b64fc400f8a11033e17cc512419f81aa420c32d8015002e004c1c1885b27e2007c508827511be00f443f803300d61cdc49a893b126624fc47a8db315fe304c3e1819f067a00ac35c87730daa08dc498829b1222184464d852112f64a741c692c52536486493b8109274e5284417497b8706216c9f8801f1422005c00a80132186498424288f092630b8419446b990b64fc400b80150026067c01580d521060cf439b893f0f8624cc6098aff126a30b432d8383007a01ac1e6935f05be0d1c226844f068a0a7c14d80cb063a084435c888b25391ae60ea885b27e2005c00a8013005603542808941070609d446f803d10fe00cc6dc838d180e053496286b90b8e4a6c661888f0cfa4f6c084882e833f035484180150026005c39b893f0f8614044a0803d1b722e04a7283cd12624a741c980ed033e052a498c88b07070e0c488c0d52106005400b80130a0204dc4a0450190b64b6a1c1c275002e0054009838312621404488881b29a924465c08017002a004c4bd8c708a03216c9f88015002e004c00f8a110b3e102406a90830086237c43f806b255e23c42428413082a2444396927301521cec49d8933165e304c31e85210c225284280491190b64fc4488885b27e2121400b8015002600ac06a9083003e284446f887f00661cec49a893311aa2bfc60986550cae2d7457787ab02125a02957c4091b7201ac1c296728707216c9f8801f1422102413a80d52106005c00a8013006636e403587570e7624d45ee8c2d255e23c4a6a83d5242e0e0c5dd881b071a0f04015929d059e23548a693970f4e02a2957c85b27e21214209841501aa420c42d93f10e7624cc609801f1422005400b80130086237c019806b24e602a45ae87dd0026005400b80d52106216c9f8801f14221d5c46f887f0bfa17ec9a487d0a5331bb4a27524b845e415a909c58327b5216e0098015002e216c37b804300d61a8c37c80a890b7484c92589611832216a925cdb9002e005403580130f12102420b83851271484e00b80150026186c30a92129f7f15dcad4485b81aa1cec84147eb848e1e0c4e289610e624e22201c75f02c2075c20786270202100c3f547e3865a058c07e80cd229a1f8c42d4fb3a38218947d9498b8eb618946d44911a72e02a206ac9111256005400b8013008600f44c5853501aa007c5088015002e004c488892b0b9e4afa4c5c017002a004c488892b0d62247c35b908501aa007c976863d262a24c43ce879908121db43b889750daa0f348e48b8081ab244449580150026005c9f8898b01521be40098015002e2444495898b01aa02a24c5c6ab255d035697693db27e2186c33e898b0f02258469f80d49317005c00a80130eb623bc3efc57d0135035697693db19f219f430d891112560054009801711be21fc0198db900d61e041eb896112be258c47b88c118f636cc2d387df0d122cd449c8b5b1702262c48f90091aae59a446a80b91a2a0e043d4908507221f4410b8ce101aa4a724c5c015002e004c021803d0d6214d42e792e48fbf24ac97693db002a005c0098043007a21fc0198db900d6193c32b96370d6214d42ea85cf253a250469187df12722d6c5c04911a5da4f6c48880a913164fc430d86f913bb48dc4b4872d1b51262e00a8013002e2444054857125da18f49ed801f14223aac4678db313ba24c43ce8df30eda1bdc9254911802a004c00b898b12221ab4957498ba72e4fc497693db0c36005400b801325fa25044c58fbf0f021d6c94c52fd802a004c00b92ed27b6163c2f788ef003e0ad49f888f10c36262c3ae8fbf0f014b969728940a5db005400b80130b0628442bd92bea5cb026c98f52dba7e24b2e00f931ea58f258464452c1803e4c5295fc5ef12814ac620b832b19a14a8e431888508a54a0e204929a8a771d6c31286f91b6e1e0225fc093011e024424c803f0a7601d403b86f1097e3f6c33d86b50d6202a48428233210631c4478873f12662bfcaad877312720d3c971453b81261264021803d0aea580c28285cf0d4e089c28e86e70cf614ec83e526780e60acc9945257802e00540098c4f179e484e92b93da8f67330446187b308a948463d0874ca41b41c420b844f08a60b2446185712a9e1932887d10f1ad2026c15a966f25a2443c6b4809b147a2abc81f8adb14aa1e848218b7315422b3479691d6a21f15ec81fd03f15753fa60848b350d1e1a3437e8fe8a21b4afc548833314fd08fe1928217082e324c1958d4712c24edc11f88f710ae213c1f083e3221a0d24328910ea4132a8c2c7938d056a17bc54c4d6d872e35b47e681c3033d475e2b8939d201e22cc45687c312363ffc3bf8ff0a397472c7c751d1845e19cc8dcc0510a153e8657184cd04c21aa48da91ff24264abc71992091f41469e5408abd147e1f04549518b871e23228a7ca0f003e288a89dc7572275) (q (ReplayFast.packedGroup 6 0x494a737c5d3072e03b40a84da58716588a4e4c097013210fa47fc3251bde1b5401e42b58d6e0ad455885cf0e9e469c53682b515624ecc540857b073228fc2be81e1157a040c19589eb135a2b1c78592611196234c63d85f5185a21a43e188e522a649dc6d296a0856b163c4e4858f234e39bc04d82b5135623fa737ce511e1639ba8d3d1a729a62ac28d3c3951ca22af4079858f234e3c2c04d89ab045622e28d3c3950b1e469c7234e6f8b1e4b2c7234d1b8baa013c35b946d1cde006c68d809709ae14d2965c58f1356469c2f78ac7056a23fa8d3c9ab1ca203cc8d3822ba7f21adc62293e304c24c840e6822b087e49bc18993bf0d3909deb3486db04ed4b165508a9b06c62a72960c40924554afe1e483c503921102957c6f919dd3bd643088cb29c65112625cc4b1dea4a76219843100253bd662587991dea49ae31c8012a4af29746558a60a4271884ad14f1b9e362b4a903c38b25ae08bc8b892e318ee16cc093517187164b8c04a81cd04da45a288dc2bb0791438632a88d4a19316042bf808f09324d8a842c09d024e07040d2431580260994383870d062908c68b586770cea08c424d8078a107004c135817a85cb0b9411a503b8d524ce24a0c709128249ca813c0990e16481a7bbc533242a3dda800c2e50de91c9e48e87269ffb4af44ce4fad93ca1da27d3c70b0e1a004a145c69905161a8a049c58b0b12023a048cf110f01023e04780930122004a7bbc6c30d3117762ce857b0bb93be656d95f31ded36e62fb8ab09b3f296452082471c2d36663ae875f157a334e00f8ab298ff2a3453d8ce91471301e5198a4b152e2a940078ab497f32efc1bb4b99950e0ccc53a4b8187123f325a1c23b13892c760ff826a944b4aa45b091c09373189463f92a8934f08440028021068a064c7bb497b886a10dc9bc80129283051436949398d6a55ca495d1ff1f4209845718b43039a0e0248fc0ff082a0db2488c0370072243c4e148f18f020bf43c248ef8d5a000a43fcaef0df6347240dc6b518b920065408cef14e91bce5f088bf1a622e6427046cf886e004a31fc33d079e0d1431f956519891ae68648a4c8c7f18fc55445a19e561e5c2b087988a9306040f381a4897f026422040f384e603cc2a480e5097d1526079801907ea25fc29bc077268112165fc88e0870717bc55242698a3a1b3a079c8010f3a15241fa8c710daa09a40f1827307060d5c1ac80f32cce01d41e483c70d8a0aec36382d708121684242842d2236161423691710c76158c11d82610af214dc29ccfad158114de78589a726063d1a242c409040e078c29b87410b0a11b434c84848a6f081c35c8585090b121429b8ab314ea2af455a9001191114de2428f0b1e3a14dc5538a731cda1d6c37c8fb28a6f40ac6c98a37146a4c0c327875b13da1be41b38fb2890b28e429b8ad487072004139826903c631c436a879d0a920fd419e83950716019c3a1874507060d74ab080cb2cce060c1e48fa7078e1b1415d826b08121a6c2d0858508d246647fe8485147214de55b8d9314f51216785831f12c2258c47b8807115a31ec6d99633294e58eca9093030bfe1be413b438387ea0b9416b823525ce0f247ec8443003a072403a84410da6026428e426998e220041fa82690de61bc4077892505aa1d14339859c84d3206c63883f510fe09a4477838300f203bc15d897e870720042a485390a6e15f41c18051090a1d0c28548ef98e22bec37680ef093d09a640083f50e8a09a243fc80118e21e741fa92e710fe09a246fca391a122a7243fc3c903920e2c03387430e8a3f64220943f01325b1c2bf857b0afa1a6c97892a71af6167240dc6ef18e120061fa87708d73499417982d68b43024c048808f01a9110e1fa84428a930fd41cb835901d212fe57d8c70890b0fd41ab835913720b5c0778443a7564b9a1c1c3f5072a09a6376892481533c1429a40439f2a11b434f403d9df240ec8074017963a17346b68cdd02360a4427885c0802b18547f9401390b64fc400a80170026010c0158269015100ce30487ac8057005c00a80131b7201ac019893919a6005c009801500564fc401e875b11de484c06a908300564fc439f89331736186c18fc6f90f1100f606a908300564fc439f89331736495a019c0d5210600f4842802b27e21cfc49f87c312662bfc5cd893b165e005400b80130086237c43f80331b72091c20b930506e248143978731066e324c1c187830d1a183c2d081b90e0a4f6c57787d70b821eac40084a9021e24ac2e1894121fe0c7c7b5438398de1c0c2a4868e80570354841873d126a12fc6168017002a004c1c1891f0c9e0354841801f142200f484286b9170200ac39e8217068a235449d89330ebe2f8457f88f1090a091c94d844304fd1ae693580d521061ce44998aff0cfa1ae401e90850026005c00a92c52ab631c447846b9807a421406a90831b720054035838525c610241c493d12539140637390268707005400b801307064b2c4a04383870612fe9608a24878324cc57f824712762cbc344873106de0dac0db86550d1e43d46098be11b3e040c08489f10f5244448704383802e004c00a80d521061cfc4998c13097e24ac00f8a11033f3aac09b403d802a005c009804300d6067cb1b93f7015200f41c1885b27e2005c00a801300560354841873b127e1f0c49a8c2d252e) (ReplayFast.packedGroup 6 0x2cce708857b0b06494c3ce8e3b16662ac45538a5f155629cc19592689667494c2c1857b1c221e7471d8f1d0bde298c5608a4d14ee45f4397872d158e2b045268a7710561be45994fe5861e09c271dc7a11c7630d63528c349c773c7471d8a95154e297c5248a73155232241958217064a105c4b193b7297236cc1e682bb19f63f6471e4e3b9e3a17bc7a38a9914c6293453b882b08fe0cac10b8325276e0f3471d877312363f92a27c2bb040a19bc97e4e1189a6494c1c88e1117663b3aa26cfa90d79511e33e8a4114da416c20b87eaa88b0cac95c83610cfa105c6d689c52b12091ca1fc5f7149938462e6857b0b0e0e44708542b8f3a586a849c32b082e4eda7e1c4bf25d9378e57b83e51bc625522d8d253168a16c493248c78d6650aa269c57b0b063d34269857b0b06494c7e18f1d288a3d1ca1f88c71462562c553940903c219344708b9b191229cc63e838f0a72424c204831e918f17bc23f899913ae283c51a857103c203642c988c7175a20343e188e324a2483432680f91d7a096468a54458b0615ec5b68d68a87f3f0c9778f47287e28c4a04939d149150fe2f78a35001e2932a16c313184d4d4e2c1858724a6309c9f78d8f26a6397aa0bc1cd1b1d4f56aff8ad2a227444c51f51d38dbe0f9c8e953a1aaaa296a269c5830af64164706857b0b06494c269905927422f54a2453a18af646ac2c190210a72134c82c84091c621db436a8b6d274228c45538a5f150a430c3af9417075d4e8629c8f1f27aa4e84a0bc64f1e8d4f563af8a351e7a298a9d0ce311e3e4e8479e8f4aa74328bc8b68a36a04315ec82744d3a7aa15ec2c184d320b21e622d7ca3d14fe29ac55790211521134e26992530b5e18e400993a10f2e1d243a68ef3052a0e6a9d0c6390f1a309e929870725d9134e2c3858509a618e431b85bb184d134e3cd84d324b24aee38787110025134e3cc91ab0f361c3c2c284d3142a048c9d085c0a41351dc2678d0ca357586c2c1857b20b31e746b44fc3a4122a5201ec571064a3fc448d8c6d115a00f25b6c4670dce3f0c352857b013646ac7d4879d24a616142c38b6d2962300c4ae92fd0d9a147438b8075012a0c4c0be8d8f20b12db692986e70a024b745b68e1d214946ae2bd8fc312ea1d0c81a92529f87119c2bd8c358dce19d482b92b7296203cc7e144678d6630d437390570cea124423391aa9d7735143ce82b4986b1acc2c38ebb011d2d7e2bd85870b0a023ca16825b16bd092652f8a85079e092461a8df8a15f17bc542430b861642bc23592ba8d2334b43848d9503a218f42d086910aba3432a09c4ab09bd214619688509b9f12bc6e78caaa81f21043994ed786fe0df476b801904d92e1ea3b8b86a58f102c98a526994e64b1c93454098c2a2a9a4b8c971156150165238a4b19562942a01ca9b14ba2a0c5238cf315394ff65548a8514922aac6798a5e9cbb3dcc5438a3314c229d472e8c929c032a4c7008a3e980f301c53053f188222a22733ce6715014f6e3cb81d10f290476549832d14d900fe08e803ea7af2adc3128ac0a7930c94aa1444387ea0b541e480c10336110a49bc739126e314a9e1ca8b1506475c52253bf881a103c1e893d6a777104400a93ab9f5e43fa8f2c63124a653a2706cbd5187a38340094f2794c23c9c30d801f14d90b861ca822f083a0a94170822f23c9049605485350b82025c09253a3803a5ab29cbd07d236e26ba9c6c1d10c79492e359924aa7131acc6885379850e4fda963c863258d4db6074936ca6ef49b41c25375864a28829b6c38906b1472e25293f688cb3f443a5839b2066472ca0984cb08c94d9e2b0863ca4d329ccac49204a3572c6c83e4bd197a23fc270dc6ad2cbd347e00e846f24d1163635b809b07160d6c68f80c31c3616327cac55d1aff073c009492d871a50121d5c3ab15b521fe549857d0af624b47a48abd10fe25dc1118a3f20ae19dc33c8adb0daa16541ed91ab23162554540886319d121fe549857d1e920cb419e8f9515b60f6c9b186d510fe19e41038d7f23571da456d487fa2d6060c36a83db14ae15f47a4892d065a288c4f589ad09322a8c57a895512ae2564192924110ae36cc3e1872b0dee3dec22a91ab0ada43ac0d6840d0f5a21fc56a53638cea19dc83e895d201726bc2ad86cc9f2b1b9c82b867520fa25744d7855b1c7d254656789510afa24b48a58f9520162b6a7cac57d125a452c56387571f29452e15d867525fa26bc96e4f9587ca1b548b58af512b21f0c8d584091cbe06746c74951959e25dc1c78a3f150215f42bd892d157a0aec111810320ae19dc1028adb25721b5411d83e512a2243a670d1b50d3e3e54232914a8043263c1a48021069a0cc41f191bc98d7085c32788f5185a3574334898f069214ac23c872f19c1005e1c88fcd19ba31ac00b535fa0fa19ea9a6c1c303820e129a0c6af071e4cae3d0874aa64f1becae1872080672214882860b006512fe04b84be9bcb35bc6f28a76a63f1eac23b87aca62b0ccc8c98f08a5fb1b342ad86d09d871c2c76140ad815a026415c83c506264bb62c2858325b71b3436985330a3902b6056835706b20b5c96d83c8815b0e2c05692e58576494a056c3c507924afc0e480ad002618dc3878bd50e8a17042ab86d2a5b715ecb3352cb9e7e324a929c5870b0a023a8d3c5a30b5218446b751538856)))) (q (q (ReplayFast.packedGroup 6 0x1b9c3398ccd0f2e1e5436981d10e0d13ce33882e9107a01b48b586e70daa154c666822927464ea42bd83cd09e63a6c4aa8faca2c7556454150a38be63bfe2b88def14993a6e4318c7b294654bc63f84af234d19ce03686e70e221b141388ccd045208122a9c83d0ce20ba4072806d0dd21b9c2a986731e563a6c774c5cf1ad13a6e02892f1174b15ec6b44b099d362aba339c6e901ca0ba43398553107a19c4028806d0dce2c2477487451e0a2e92774cb651ad12e963a2878d25e218e46134b09907a19c402882e901ca1e649e5879b0e8a1c4436292f123a209c410292528ce720f4338805105d2039437492d50e9e4b5c339925317ce17642a9850508da135c77489288aa715d42a989299e564f2a338c06d22d61b9cb4b8b091ad10ba6072883d0dd61ba41c594b725aa4b5c8b892e3018e481c047892908de0ba421a8ba523c90ba615e80d50e1e1b4a072d16b0dd20ba496c89290ce20e2c67f94b706b203949034ec58c4a4e526a8c6c70df21e0c4b18db31a3a2954a1f8a488ce30ba437492d90ce201b43738ccd9ad22f9e2c094c08ce30aec1148e5f28fa4afa174c2e900da45ac3738671071652dc99546718ce24ae436a8f730f424e245b28b0917ce15eca41896112c61be44318db319fa528a5f3ca8d1582294451c8bc3864a4eea482c61515810ba6373806d0daa20f417494b7107a0ba499544ff95b62aec5698ac513162a82174c38b2ae20ba436384ff0bee241227fd58909fd24165268a890df22f9a363d43b1555162e37c93d688472b6c5488a7f120a2aea174cad31f56350c9ea406d80da1f7c020846300da15f42c586a50b06007c37381410dd21e8423287492d0e17642c4808f045219e42738f8f0dee1b0c174406d88c6010400f86e90846160c036858b0b12023c114826725aa08141c486c70d8a560485189c9070901b62c186e7003e01040a0806d15b62b5ca2d84ef9ae62b4a036c5830dce010436a806d0e7624d45ee857d2c3901b62be806c884713bc00f80410daa160c2118ad9151e51447714423803e01042ef84231526453c4d6953e8847010421186010afa2a12211c01f0dce01040a0873b126a24cc5ee8b9b178627ec4e18985243a108421195a29787007c373804102821cec49a8bdd12662bfc5cd8333083e2fe457c8f9f181e3a9c01b857d0c022644503921289df007c373804115b62b5c5488a7f2b8e2fe2231c57d0dce118ca9b86e7003e010427795448abf015453744ef8dce007c5e1855f1aa213bc2c185d889df1b9c00f8bc31aa2010436a855f268217242778ccc9aa31e845b94ccd82822b6ca2d94df0f0a350ca6b44efa8c61804ab5861b09dd24ae3d090328abf157c3738041003e55122afc46317861b9c37586e925d6157c56b858310ee412a2afc6e7003e18042af8aac90b751cc8d4455f8f4245f2231c6e708c6007c3738bc30082050437586e9199a2b6ca3a92eb1aa22b8c62a94730abe216cb378ae3094a09841c6892b15763244204892c9aa32a4456d814129be29fc39d893317362bfc3c18f090dee08eca124ccd8dce0104a9386d51dfd2f0e37380410daa2f0c00f8141199a1cd400f8adb0282536ca574ccd803e33345498a8d0df246143228c2a999b007c77f8a6d14ce26fc4c089f70e6e35cc49a89330c3e2f745cd842124252f0e373857d013654da43fc6f928b621fa4b8cadb28b62b4cb3b887f95762a84666923712d1190e5498a8321f22a1a0a0c1411db22a4227fca85156225c45398aab02820ccc8b144ef950a297c558897107b62d9a0a7c87f14d90106934814f0afa51942be814f003e1b9c020916b0daa13bc0b883cd2236007c94a81d1291e160c32144ef97863a34a31439d9b1e4fbc5a3414fa66e1b9c020916b15ae29ac0b8814f079a478a0a7c1710126363c15d93ef03a21b4c2ac873b047a0224a3c893514fe081cafa4041a66e45ac0b8801f0dce1b542be80410126363c88d82bb08120f340d181a10bda160c28c86c3047a354455d8ad728b634ac07c839d1aa240fc0a7814b0bae13fc277804f0d3236b26a8d4630eaa2d9c759952a873b0e7411182050476354439d8ad713c629a456c8a7d134a286c4574d51926a24cc57f8d5114fe3b1456d4d5197ba354299bd16b02e21ba496c91e3a236024a8d4d1e30025250616d8940a22f50cca184e6f914212ea671c93b12660f045978aff18264cdc671810b0e6246a42a68ea70fc135b608d83911d9e55dc6b6946c99cf189467392a883833b3c73783970ba635dc0e09116a98315fc04754bf81da47e2814d02912c1123e877848f1af61b2a457c8af253552f62ea921090ab3dec42a89bca9771d6c965508387fa0d627dac37f02a60544b2a80eb03c92b9e3848d2d1b2a1a449ed8431210618f42ac8b4688cb1a947a78b732d961a9480f85d315ce11947da8ce0988f1e743a44b438d561324623869f0dee2d0a614c391023630a4929548d83a24b32a43c6ab28f713246859252a8e303b48e254698b9e4842a33c41714d9450e8a18a74a8c3174c50b4f919f22295a776ca2d1a2f29bc6c98a8695bf0e3c93244cd8aee3bb404b8d1687ff0e5456f4355899a1a62171c1a305c60d541ff52698afa078a8bec39918f138ee3268d851a45302e3ce8c0a967f0c94123872f042e2cfc13f86f7106e1e5c57f84091645) (ReplayFast.packedGroup 6 0x326064808e8187030c04740c18182023a063c0c7011d02be057808e8037006c0be4019803205fa5a5c01902f9060600c8180824f0064093496b94aa4cfc5504587946228d42fb8a3c8a9313142e585c08803494c4b5838104060dfca3b840122d64bf2200c96b06fe10dc2c3801f085e0e049299523284251dc2c2932d0af610041ab8f1f169613142e085cb01ea15225a5d3b1169510064b5838124a60dfca3b842f0b0e1614996820304ce068c1ad84010ec632f278fce7f1c2132f66f292fc92d7494c2c3801f024625ac217914704064d6c73b496b92d6494c2bd811b206a196c65e857b150a007c78f4cbd8246161c08d85bb0b0a32f43cd870f29cd32f692981eb0af6102421a93dd197a007c51a8f398bde28c265ec01f1e7232f47a54f39803e297c553875f079e0cb44e7899115561cdc9b29089126a24fc32a80cd185a1f0c3d48df91f4a4a5c7a0496b8b66494c2bd811b206a25ac556801f1fd525ae4b58e109e6b2724a16843e9e37289c81b8a2c8c73170431c8637184d3bfe95c8adb2cee3b5c3c14e9bacee1bdcaa54de58dce370455786e700da3eea6e0c57b1ac71b9c55d866d15ae370451e806d158a2b4c50f89e7135245ac0c186d50f4a066439f893b126624fc2f88db31736304c3e1867116ba326c08091f51ac61c8a6e0c6e70cda2b5c036895122d61cfc4998c1329da35a40758db98ba212642ce4dad8132025431e86309aa3189c9184aed955e1d5c55349e98c2228d24a8cac50c222aea338d0b91e3519b6373806d065235a22ccc6110ce231ec472858b1d362a822c5c6110ae219342f981988b032b1c5608a9921f22aca194c12d21921acc072806d0dd645ac37386d50af616042bf8977011e088c33c84710b2a16648c5858b06522b4c53f8aa1147a2aec2b884af02063cd2194c9e906521d5c5608a991f262acc2b884af1e690ca6029866d0802555c2a48fad012a25544ac832910c631ec3e1829f0476254448793f31fa63704b4a495194f629c453a9143195519b633682bb0e1e3914102840904762bd44aa8863253619ce2f98a768b1704b435985810afe023c11186790b2a23248c589770af64324072806d0dce1b5432d92b909fe162c536814f92a2053a2c5c67314c229d420b858a8ce719cc3128de514c519cead2896118f619c2321ca6300062a22279c7811fe652b2096c6e7025a1b1c2798aed00da4ae407286d50f423e245b2857b0c8619cc785857f0b02023c1db895f12c62f746d98f388c873e242bd867300aa190c8ea4aed825a1b9c0368b3a92af29348b28ac0924f2b1453f94d7147a46cc55d46738ce62aea363c6e700da04b495c80e50daa35443638aed1bc23b5c4938af512ae36cc7c849278dce04b436a806d01ca1b1c5768ed71bc24ae44934aeda57236b48ce8aed14b2290c9278a7a95db162ca238a668b173b2c1f2894f16ce2e6c3c1857b0b151b1e6dc8dad15da36b43638a770bee29ca363ceff0df21b1a77fd2b90d8e5114a234d51825a1b9c072806d0daa23e46a88db99b723b5e9508ada9b73378495c8aed124f36e44934de1a8ce29626dcc6f9082e49045214d518dce039409688f900da4ae436a8dad1aa22bb66dc8ac691f31e845b2412d80da1b9c0968d688e8f070c0d2466d80320074ac680d52892433a0ccc1e1147904b62bd812d01ca01b48b586e70daa066433685d30b0215fc2ca808f11f22bb43a087471dae1e543cb9293024e5a942ac842f27792bb604780e500da45ac37486e70daa19e49c2820115da19ca47cd3851bc219ca336c6e7025a0664072806d22d61b542c0857f011e23e433685990e9e0e449c286731bc23bfc842c42f1e013bfe20090851dfe10dc2a44eff8f360e149de8559135d23e68b58eff01d623e277fc57f0b0204b40cc80e500da45ac37386d5214615fc2c0808f270a19cc6f08ed7024e3bfc21784092aae3eb44aa895918f61f0ca2991d10c2229347ff8a34a3a317cc8d3ccab15313bfe3cb874306fd3b5e04a84370f2e1e6c3a18ed69bc3060c37b87110e1e51dc06a81a7219e555c4f28eff1c96378472680a50ae215bc2b48027139647d2867c16b1b1d428e04780e500da45ac37486e70daa1d2433c9385040e07fc100867315da1bdc388870f0f1e03541c294412aae378477fca6314ce2904514911914b937867d6895512ae215c6d98df929392bb6369851d012e15640f39279080206040d280cb0be6298c5768a888ce72b4c5628a551542446451e41999faa1ac42e7849900a24662096c0e522d604b44b785cf09323cc41cd412d8af601b437393850dce45ac03680e5214603ac76781990ce650f40968401034904b6a1e85810afe023ca0b812c83331b9c8b5806d01ca428c2e980eb0daa07540d081990b3a124c2c0808f2236378443995571f5a25544ab895910c631ec6d987c3294654e47558efea1471b5485193848253031c09450a3a19e428c8a190cf1d3618445268ac1233628d2851ce9b0ce2233c6d990a29e732bd49e48a409d3717cc54c467381d6174c0a64671ad8654b42d38cab020628ba2a9cb4717cd13ce373806d1ad10ba653a8abb156e3ce454340e581ca01b437486e7107a0ba427992d90aa633341148b771e0251f413845538e221c3c36280d508660f12279c2e9107a039427994b70e861ba403685a12312)) (q (ReplayFast.packedGroup 6 0x2c2e30f857100ce51842bd8a2d150e07848fd9372897b019c4c489ff138e163c2f785ff0c061804a938a89003e2a4c5858a8317f62a2c25e88f311f623d447b88e91232306c2c18a869adb18847a94c0d8ae247d464f872b0e02303260dcc130ae2186c8fd85a31c061934b05870103b630363ee8d8897f71a9495b4b0b80ce007c549898913fe271c26c8b0b1516160c543861b17f604bc9fc88771356296c6fb8a4507220c945379093047e0f341f0872d0ee61eb436a87c90cce012c6b888fc97f7007c54980670b062a1c30d86ab0b1e28b47768c7d148a369452d8e4301f2024c6858e33094a10242d18c1b1ffd2c2e03386ab003e2a4c8528f612d7e0f345858b5f10ee31f47764b0b94b6081c03386ab003e2a4c5228325212629bc7ea8a2d2bee4b7c44246f3808e2f843798fb9267d18b63168bfa80cf019c79048b78b9a35b22ccc6b118b9019e2bd8b0b1506019c2cc8a45116e2a345438c0d1e522a4a606c01f1512446451692071f112c2e0338599116e15467ea85cf09321ac402885078a16141c2a896c718b9019e2cc88b7151a2c2c60685cf12de12643588067219930365228a6f15060704516919b22c92c2e5468599148a29bc52d8b0b15262c8e37c8b229617007c5449207116e007c5448fa923c916668b28b0b0b320e645168a6f116e364c0f08a93003e2a243088e3b0be615c45488a830f3a2d922ccc8b70d662f6c5438dd3116e25bc5858a6f0b3e303400f879d151225dc2cc4c0d9526421c6064dd39ca622da606cd9314592c2e45b86b3231622dc19485950ce9252e6c28eaa916f2a345458f211616007c54488b71296481c9d98a83071e007c544864f23b61d3451685c5150e18447558dd311a61bdc3e185f30f2e2a442048c0c92972c2c00f8a89240e3c842bd8f21161622dc4588a8314de421c5468a8727e612bc2d488cf165e574437b87950f2e16849c648b7948a2c2c00f8a891e422a3445b8a830d7a481c3a48fe10ba62a1c88c8a2c916f2c2c00f8f210b9e479c51691d51f122eac5378a5b1bee22dc4a588390ee230b4afd51d5a3aa2c2a8f3cb0b003e2a249038a45025e3c842e783251616007c54491e7186e383452d8df7150e252c3088771079a57dc4428c6d10ae31ec142834d0266169a8f3c5cf0e9a04bc00f8a89073625d48f24d6b92c227048f38e29083235aa749c38f24212c2e7908b0b1d1f15f45444b0b95261d6c30a8a8d0df21e044b08d3f18f63c845458b0b145a3a3c2bd8a872ba2348c9d98a6e96172a2c546957b15222a4c30a875b0df21e044b08d3f12c636cc2fa900918f63c844c489ff138e3a4c522949d064a56ec87a857b0db61ca45438ff90faa326c67c8b0a9e43026c79050af8ba61d3a843c7df15120e6494a8e930f3a421c85752958fbe252a8c7ca831d562a1a749ca930fbe2a24546929512c231ec7498467150e3aac43b8a829d272a3454987df15124a544b08d3f0df22a2c7498c57094a08ec8c7857b215d463e1cc8a8d2ba2013c2ea86b70a0e463c04c93cca3731cc4341836e9e5315f45448a8d148a0c9437c929512c636cc3948de90aca1ac47ea85cf093246e2591c32b082e091c59189c510ca1cb479452959e221854279494b92962a42949d44b15e9493e5488141003e2792920c72d2b71235e3ee88d70c19468e60988ba97631a94b538168897b2a245488a83151626244ff924114b612f4547924f208a08642ff8bb12345493e545898913fe180c5d88d88897b2a0c39b893b117e490452d8a8b08fe26244e39513178e5474069924f1ff6199482291e904321f1c25e80490ada1392927ca8b0db21b6c25e524195122a442c792410daa162425084cca4832a445448a831516411410385890b1e12844ba801f15262a0c545847f099a2bec3b5835d019603a45e38a2d151e517c9e14bb18b1e026c5418a8b08fe296c5d886d51ff648dc5224bb194b62a0c545847f1312271c3b983cd248219a439891e901a62ec41a552418b1e026c6fb92378d5a3c7a25eca8313fe26242b88a89003e2a4c3d687c915222a2c23f858f138e1cdc49d8933178e22fc5cd8c13097a13945a886650daa162425084cd14b6085ca8e8048899b56fca0080750a2a133225ec64f0ca21cb43e888a123d236bc90e80b116d212f2918c6db042a4112903c79d23cb17cc54851d58f3a2a4400f894aa3a3172460880510d56132463b81249d1f1be452283251312271c2ef809112c2258c4b38d3f1b661f0cadd949d0e5217d47ff86db1d1d46ce9d7822917cd0be6ad982f8a2eb1b6c1f0821922e938a620d8e2897bf1c04ad54af78e722f7c57b519d8c3645962bd8a86a19f20d41294fa39f46199c3328211263d42ee36d86d90e3633040c787d2a1730c94660818f1f021f746c48dee9dc71b5c77150a38f3a1e5a830c26717cd412e3278dce858b00dc1624febab62542a7f4c10b1fd109de03182769adb30a46b64e5d8eee39727ddc7632c3921fe43f8ada84574ecc1154b3d8b1e2cf20bac17515193d7e19594909def193c9934d358c3634d2735ce6b1ded3d0e1b08f4298430d8461049418e122502463c01d118d3d2e19990ba9e83160c8304f1f8b06412a0bfc57d2c4505f638486ca81cf007c7af408f81ce023a0b7c16f011d05ce0b9808e8243048404740e381c6023a0bcc179011d) (q (ReplayFast.packedGroup 6 0x1f748bc81d7066e038400852959c0e342451a4f8b8d321a6c252823b1f154a161c890aea18f2af47858e3a8abb15746f94f8b89c62dd65ba8d309a73431c00a4b619c522d847c54beb91ea2eb45f58668964b298c5148a5924c234e459241bd820206f2935c3cf276d2b861cb85d315c251c292dc18d1305481eb3b8ad28157046c7e692e3057608f42a493ef015548063528674a2a317142c19098a1fb1e8427e50fb8d5e32922dcc0df000a16e2313c6230c4e1f82829d2af1a82315a283c4990d62173c2834f4d8d5e3152314c75b0dfe18a46154dc18d460e1438986ce966f2cdc1a64d9f8db6199a5d0ca431fe229c2095c0770de204aa34ec73b14f905567a68a63174229ac5208f3314d21a7453380511452296482986f70bde297c39e893b126624fc6d98aff1826556c9308a6102aa37042e18a650d7604942528d9ea0c71e543cb84311ce5414e8ca8a5913ee26044df87390782418a6e0cdc10d9a2574601905709321afa7a6c69d14ce3ccc5348a41003e378452c824714521ce44998aff06e2040c8294ba18d3a17cc531801f14da1d5487b469d8d3a479c34e8f3314d228a452c8ba114c2040c6188c9a97431d8c34e8f3314d228a452c8a4113ee26044df832517424f4439f84150826102c49d893f1b662f843e18ccf02aa3d342fa83ef1ff214b46f74f4d8992196411d927282ab28a44fb898114ba4f2429685f502a92e867998a690d3a29645368bbf19111a767998a691482298c87e8bcb14b228a40818a69003e29b45d086f71bc227dc4c089bf26764c141b8872f0e620cdc11d82fb0e7624d4499893f11ea2e6c6098bfd0f8638ac2d48aef0fba12943d5869d08b2454452e86a714ca0c94332818f1b113cce1cd8f4d2402298479990faa3ab01548cec1e300cd3cce1cd8f4d14b229049008a61240e29b48ce8a290dfe475452e867d130226fc64485711e662582903c01f14c6481c2e29194a40f007c531874d0f3a479a900ca591452475452e9201003e298c30881e10ae238ea900ca2914b2364c53651d58d5626cc3a7874b14be17245308d9314da18043ce8a6a9e9b475404d8f4ca3cb1d6c87b51d594822964533839b23ca47542e78a650e9a55f4536801f0f3a298c8f3c5f314d5475652c8a4114ce475451451e594ce28a44b791d594ba466c8314ba18eee37845d08a590eee3784514872f0eb6298c39d893315fe2c94829519d94521ddc6f08a41233a51543c1519d8eb61d74531926900cd43de3bb90f6a2cb2b6c5678de314ad3f0e92982bb1f863c0287bca67288e29624fac6fd13e9421e18994d09f7326d492d80c3278e4b827b0d0a30f321bdc9874f55946a03645534e2780ce1ddca3a96790dae485c0338003148225643e195571c4d3d4e1f58be725ba0aec4e8823d002651047194f299a3a3c864ad8cee9d47106c7514eed8d1a0bec3434edf883643da747c389234939ce31b926a9ca7350c5f24df7871a37da572cae524a537de08d8c989bd318bc9b04dd392aa253c60c8b9b0e761e1430a8ac28037006c0e38b4a803703140e3801a98df1f446c482190cd51c0e63787032509287650e837c9b6f1c0c5c4462b8c56106c3c24da58cc248026bbc391135535c63d08f549a2f1e74348d61b0d212d663d09686961715649c648dda8c2235e9fc81c08ecf0e2c4d994610ba603b4767815115c235dc08b81e4897b0e2c133837d16b6054e0e6812680cf12f4542806715261d9c0a985f11d1d1d9e25e8a850bea3a3a033c067097a2a1400f8a890be62a443ce84878af61a420a9c777097a2a14033815315061aac2e787490f42121c5168767148a4ecc2bd8d168ecf28b40f080670d5626cc4c489c704ea0c94028857b150e186c6c98a6f0716296c3b388d70aca193439488e50dee31ec73948d780ce15ec543861b0b9e1aac28484a50afa2f9c2d1826718f61a6c4b086f701211d9e19281e11242248c47487c30c9a333c7ff83e111b9121e03384bd150a26cc3bb946127f20e445228a5b1c6229bc7b98325090e1d9c2b486ff1b6e319a3b3c067097a2a14a308a45064a1d8c4c489ff138e1d9c229844d0c8e0f842be87ad1e222bbc1218d468ecf2214440886317364814644824311ad121e0338cc1110a218c902927704762d645434153897a2a1403385711616054c24394610ba61d9c6b6806709b237a42b88a451bde1b5438086f7131227fc4e38c0d15de2a2c3d686a505e636ec33b82bf072e08ce0ff82328ecf019c25e8a85090e51840a98571148a37bc36a83250ba62c2c3bb898913fe271c47088ed17361f0c6b883911f120bcc3d08a8b181a1dcc20d81db079a1142243c153097a2a1458584d900ce28b402984870d5a15ec5438d9314de0e3c26dcd3d2a05121e2b884d9131227fc4e38a451bd237bc023870102aa23b44598d6d09c6303476f848682ab011c19281e1101a21043e1813f267e333c9cd83430ece0fba0a9c4bd150a2c2c2b8898913fe271c48d8917124223dc636885718f62e6c4748d6d23ea054c51681e1233a19320a9c4d9097a2a1403394610ba629147678d71072230a48ce82f3150e193454581d51aee05540a98a5b1bee032c07c828525e6136c2d54d71897a2a145378c891d1d2c2e26c86ff161637a448b892111d21bfc30f8b9b25ee29bc03391fb20e22a1c0f08c291459) (ReplayFast.packedGroup 6 0x1bd40e9807303d11c163c08bd70f05161e0a185870342078c0338f732a1a257c4b38bdd0f86594c1ea93808b0f068451e8ed714fe2aec3c1810312c23ecc4318ac519d246722b9d5bb0e0a10646f344d5a5f23cd48b441a1a572078c0a040f78d622cec07b81a11cfe0e6ca3d8b1a88c71ac40968572834330fc07b84d50d62068404d84631632024c68584e71ae1068607b84d50286068403394752972000c59041a189aa4ae461f8361167603dc35881431b4615cc7e886d50cda45ac238848d02de02bc06391532352069c21683cb078e1b141e681a11f1e074c252860f18d2161c5358b218bee298a2c3c5870f0223c45904c69955e2a946e2876896432c843b4895518f64b7c4f78a330b5a1bfc8174b21957628f45908cba8b0f25844af8bdd0ed2161c96f8aae987f03dc59d84d50d62050c799839b0006019c0f185730cda1e849a84bd79d8a20aa07bc4d51ad201b407b8092976f05bc1e34b3bad2e13544958b1b8d6204b404d85738cee19d44ae8497091a4c3a26ac6b109aa15cc4a6d0570dce257433a8865a0161b4240cc6b117ad15ce8ea84d58d6203ccb5f80f3029f1ac482b86e720fa19d44d78497091a0264078930e8287053c0a186b1068615cc33b881909aa03cc8f58f1c89ab295c0a781430d62206419285730cee081c33a8497068629b458d8067023a4d8c1e793b701363dcc6bb84d49033050c0a7834328c515ce0a7814306861b9c036909915b50d0e3588f9711f1050e40c8acf06862b5452b814314da38242b988fd1aba1b54432887100cd231637b88b999ea2f9a438c7731a9a0fe45f382bb16264bf495f4865828601522b9ca57159e050c536834315aa20640a78e09042e210442e91d9133608ec03385cf0ae60f349cf834d092a032c2ce45738ee61bbc11c938317cd0d0e40c8343029e1aac0a18a6d159e295c5f385731aee099c51f91b510ca019c1e7901d1335219615d8f53162a4baa2b9c81917ce053c52b8143068615cc355805500ce0aec187876b273e353496e86cd092a08142a78697265d20660a188c52985135626a8a6c8ae729b47b8903309ab28fc78e81e300ce0f3c6e588851f810d0e0a18a6d029e2b6c3d091651ee213520a1c14f02860d0c9fc91d08687053c0a193f906860e2c4d98fb88687050c0a793f906862af493488b92101050e4a6857b14ae050c5408ad5048e2b3c327814f0ae61f7c40c80f300ce3d249634819872e52f22b9c1430fbe0d0e51f8abd15023c2c7358e0101e62b6a0a1c14f0716050ca34894c82870d0c567814f0286173c4a6414394ae0c940798067157a2b540a78a23135a27ac4a68c870afa41d45f38a3f158e07ac0f083190bea19348588569028622147ff93bf199d050e3278c6d18f634fc2908c9b096a03f4578807102850c6647288ed18f61f0c290905d19360c64ac843438716053c2e4921101e6005c2bd925325f22d6c8b481231e69053e77c834314da053c51f8aa3266e2af452b8819159e4e747858573129a3ee445c4573954615cc52b4819868629b407991b317f625321a1c14f067a0d0c9778f1d28c61b1e0f18bfb01350d0e52b814f147e2a8c02386c710322b6c373886503c222cc40688410f8604fc99f83431f8120663638a57029e28fc19e8aa3008e4cdc55e88190daa219445488b3182621044388ad51d56437a438c6a519c219dc11d934290cb053c51f8aa3266e2af452b85711a32219480748198ec61b1c52b8aa3029e28fc99b8abd10322dbc2b88b3b1a32403c0368865a4562b5240cc7630d8e0cf45518921167633f403686f71f6e05a2363ca57029e28fc5518573959e133683a939c829f133454085730382295c99b8aa3157a15c40a78ad5048e12bc40c8acf0d8e219433d816908e23c2c5db486594ae0c94103895d04fe1b3463686f712363fc240cc2470c9e41d46e7414f899a2a042b981c114da295c2e98aa3029e196c10b8ca700aa019c5f382bb10325254798932890332a0437b8fd91fe20f3440c891a8ae72ac499b84cd150204bc5518abd14ae288c4d6894d28c630d456788710bde2b1c0f180671ee6530c19e85ff0c0630fc47a8bad246215cc3ea87f701ba02c4991886510c636cc4428f9126363fc261fcaa314ae288c4d689eb10c2220c45589191e8636bc7c88ff1048612ac85d44d5a5c23b62266cc691562391c5518c690ae20e4452b90d715b630d478e81e309aa1b542c484a1099913565678ab11bde246c48c84d5187e29b2266c4cd298531a67678ae1250a3e245519337157a295c3d08571064a1d8c9ad8ad50d7a358c257857d158e3c2c7558c69119e1bdc45f86cd09be25742388c02a6b73b3c2e98391266e2f9c2bf90611f6a0df408b93e91a1a13444e88b4713914d0602a8066a66f58042c785831e39053e5368acf0d4a053c1794fb9871612f47dc532d83922d2a993cbe705762c4c88d4e0994ae2b3c56d91650dae0f943978e08994f2b6c52b8acf22ca085c36b872d194e37b2987c6cd0da2156c28e52f18afe2f9c96e82bb25fa14741df92eaa57f3bcc38b50a18dee428434c4f219e421ca2187c3c51fb24afc187869aa5d70f14216842b00254b860f192b895e3040407e8af0a45711c4900497b92f648aa95bc97b27c54a866f9948d2145075e4678db31bde2954a308d6881c3040c3ea87d10fee))))) (q (q (q (ReplayFast.packedGroup 6 0x8c44c18bc1143e1be488e89171736246c69f8c6d04ea196c3278c571a9608ec4fd8efb01e645a44ff84090eba1e0a5e0c23117821d8c03d807d00b201fc02b805b130617cc507914f003e026c1b188f914252f065e08a0b00f601f402c807f00ae016c1188983140643e45ac4bc1846217cc507857b01352e2e12389fa93fb01ec03e805900fe015c02d82311306028c04f89fc96e3007c6b443ab813635a21b4cdc908a50bd60f18a0e853304fc4f74231853208c41d58a1a84630bd450f80a300fe01f403d805b00ae029402c823121361b5c395891917ba594c2f989ff24d2283a118c2f5143e2dc414c8b8b140e08c403a8369189a57242f983d50812283cae089fe97170bd43008a1e970b028c04f913296e327dc17a8a1f014602841f2836908a91c9639c8b8520a10bd617a8a1305321b9c3928c71107f415c373867520fa14c4adf472584ea0a6417a8a1308963ea44a6801f0f45112e7d4879d089625342be80f71869112e373867520ae03ccb5f939685eb112c50d872506d231341e682f486d30a64051809f110a221c6368db306d10bd607989ff0146028405287730daa1cac48d892318da1f0c8288453040e102c17a47258cb609d405180a51df62f84636888712363134773872a88970a641d5c0a3013e1ce449d8db317c20da688e8b7105050bd667f89fa85330eac50d805900b601ec03e807f00ae0bd484d82750146028414c89f71df620e441f8be118da30b447488871236112c50f899b13fe0da465f42998756286c02c805b00f601f403f805705ea426c051809f014a0a6411d8283107e2f8463688e9110e246c3929137143d1c9605180a112ea0da63ce8453223a3cdc3bf814285330eac50d86ab1406027c0528299107e31b45b7891b09c6129435186f722390a661d58a1b0d56016402d807b00fa01fc02b82f5213609d4051809f050641441b4820705320d72225c0a3014a44da1b4c3cd0d56280c1038bc113f6028c04f80a105320d6c1cb874313de1c94459880d0f8604f41b4844a8e4b280c051809f014a41b4271847f094a281c351927312ea1bdc2be8a1f257235e214cca03040e2f04051809f01420294065829920da138c23f8663094a281c35181c10dee27bc3928b8b027d0a66065809f014222ac4598bad101a04fc4f780ed0532281a5e0c0a3013e02840528cff22d20e2c5ad83cd081207349f584a509c622cc3e1844a8757016402d807b00fa01fc02b82f521360eac56fc3cd15471ce460b8c4c87570eac0528d2087571b5436b8773143d0bd635286a71406286c051809f014a1cf449d8db317c222fc82884e5040e11c4720867a856b494c23684d10aae0b6c813427983162f020a1c143075609e417a94610d5a2b7c3a48a3f0af62a043d081e1056a2a8c2b88bd685eb09e40a182f5159e1acc3a9c3290cee0f6e1118be685eb30fc56a8279028609d432782f5056a2a8c2be8abd095e15c44f58a23158e3c2c1ed8eab1ba2076c0f088cf0dfa1bec3a94c3f8af609e21d5c2790ba628fc0f085cf154617140a1857107560e3c61f43ab8756050c69e82790b9e2a8c2b885d3147e078435680530b8a540c61fca8117af15f486347bd9ed22f9a2dec6b326710eae13c85d3147e078456a85cf1546163c64e85c507560f6e5638f0b1d56361462943ab8afa09e217ac3ab04f3050c13c82b528c509e678e8143246e026a0f7c4af1826332a0c5c775067a062c13a805483171ef45ee85bd0dae1d64881886d04f2062ca7a82f503de4a1c4234279804e2f742de87590a5a09e41968b5711a90bd63ac83db065a0ed4a7a82f520f52e3636b8aa896ab193c55a4b2d935e19ea3bac5f317ba1d6400f860713321d8c1ed8d690eea3b1c2c785bd0a5a1b5413c886d185a0cb45aa8347059e1f643ea87d110961fdc40785b9229a2cb424d8493283e4c3a3bacbdd0ee906ce0d98bdd0b7a2e3436b8ec696af0b3c9f38b56971b06cc4d88bdd003e1dd456745e9840e37e20d9c1b3003e26c40a186b3185a2d54103806d0ced16562f4948c836706cc3b18d690b2a2cb20d9cc2d17ba362c4d8827910da30b45ee875907b60cb435282270b7a1b542969103068e1d643b18d690afe009406581950b3a1f643db849b17ce212c40a930f03d6423415380b3076606cc2f9816690cb0a9c43249b197ba3b2c296886d0822322c0c5832d136209e41ed8759185a0d1c01287d910522d548098b5711a92d662f9914e84f309e42f98a0e84f309e42be8a0696af197c89f427997ba17dc8a785bd00fa01ec02b886d185a1d641ed832d08220d1c8fe8c8b01a6059c46a881516ae09e259dccdd24c63f3258dc57f011d089e00f82271636050a590c3eb00252c6e359822696331cdc5c6872a823b047477c47cd89763f1424146f58ca60ce4426411dac0a179c54987a315b229b408e83cf0dea2ac439d8935126623d46168cb3068e3ea45678c13144626b44f5857d026e41d45638f49032a41cc42691e90cc217c463746f595260f3c56c873b126a30b41a380d320aa2a4c56c873b126a30b480d8cb311ea288c4d689eb22ea1f342ff87d123d247822f3c7a3197d09ee36b827a841f083c3ea4587aac6559a21dc01d261d09966b487a101ee026c0f186ab27f2410c5ac843b0b0e1bdc049869b0252080c13293bd0d9a46a428a85eb0bce) (ReplayFast.packedGroup 6 0x274c01c80351fc21acc4e3cd311375252e4f187d313a6252c4f5879f0e76271c70689c2938f00e401b89e692971cec49d8b2f138d1e7e3cf89f313851e7e4a589e3007200d43cf89bb13632dac698479f8fa6274c3cf89bf13ee276c4d889b71eda032c4a589e3006a00dc619813a93630e1c4d849f79296278c01c803b1c2d27ce4a589e3007200dc39c89e7927624cc5978aff266a56c23cfc79f13d6007c4eb87d313a6252c4f18039006a00ec70b873913b624ec5f088bf165e1a3c37b857b24a6273c2fb89e71c7e0804698905713761ad47ba49c7807200ecaba479f9296278c3cf8bcb12211e7e4a589e30fa61e7c09b89ce8f3f1ddc4a5803b0072278c70b89db0f3e0cf43e989d3006e1cec49d893d165e308c92889b713de01544e3868f0dee494c15d8e3e93df0e344d8cbb324a5252e3e989d3007200d401d89b113b6252c4f589ef18ae241c4848b6f108221a488f87ef1376270c2bd838f139e39446d789ca93df27bc4df49c996260aecb2b49b1936227ac4a5c01f0f3a252c4eb49b1936226ec01c8035007627224f7c039007627bc4f3879d01e627ac4e386f91b0236aa4f7c7d313a617cc4f2c58313ad272637c868f1212210469849b18fa6274c2bd89cf08ce18044f3487d9fba26da3e9c7d313ae21f44a5c5f313cd21f62ae89e310fa1f4c4eb859f006e00ec3ce89eb1e1640a4957487d807200dc01d8fa913b6193c8cf47d38fa6278c00f89eb007600dc30d8e2c8fa719f43ef4725a23e26ea2aec73d1a5244521b2c0571826169c0848b9b17fa1e144788365225914ee1c58fb9017e4b8a189c5a315650c2e4e4843f06260c2a26dc9e50ebe2b12214c433078e05ac967434385760acc0b9816b0a2601e217ac38506fe0e3493642998da63ddc366421fa2863b6a052c70503c65432051cabb12a22a842b881d70b450286356870900fe1a6c12d801f1999027e3088e9480ff1a642ae92a080fb01dc0a2407b828642cca6992c480b7015c0118e570099016602b8023006a1f4a02bc0a100ae287c2f98bd680af02845eb80a105ea282c03d807d00b201fc02b805b013e260c14c8a1b043e27cc0518a230f3a22c4501894b0e49028e17a8a0b00f601f402c807f00ae016c04f89830146029429d42f58af6028604f8299141e286a04fc87d0eee087c4f9829914361ab404f80a113ee1e8468840a18532286c10f89f3014227ec1a18a0b10fa027c50f8755258210a2050c87d0686282c04f8a1f0532286c10f89f30142105c9ff8f5f1106220408189b1173627bc4ff92a928c20bd21a1c09f143e17cc8b0409f90fa087c4f982991436028c03f807d00f6016c050805700b20d0c26d8a07013e27dc07989ff08221d742148a0b08ce394484d8a0308fe41b48f684528853028405284291886313a04fc34309b6027c50344db90fa087c4f9829914361ab4a30857b136627bc50580531b26136c4fd409f843e27cc1a1887d0142029404f8a0b0852193447288ed18f61f0c5b495c901f2105c64c89fa813f087c4f982991436027c03f807d00f6016c050805700b2119c7288e1b2136280c4f7847f01b241b47f7813e868721f410f89f30532286c051809f01420e541cc838f13ee27bc4fd84170656114c442880710c64cec1a18a0a90fb087c4f9829914361ab405080a51446453c5ac8a1f0f3a45f43a589ef071e284c4fd8fe1141610a471d4299853227ec05180a510fa1cdc2048417127624f45118db311d21ca437b879b0c1e3cda43ec739182e572243cc16f00f11c963088f3685330a644fb821f13e6028c04f80a10e76401449e893f0852308c3e18a0b08a610249a389ef068704fc06c857b140d0a6614c873b01460284052893d127e23a43e1864d189a114c1e684091d1e2e045038a0b0bde0d0a214c6110687186c8a7429993de087c4f98387013e028439b893d184604fc0658adf06b109e61c386b5267109066ec823184422f9a10fc21f00f601f402c807f00ae016c11889830686286c37c91832239087e511807b00fa016403f805700b608c44c183431436028c0528299143e087c4fb8b8504f21cdc11d824713fe24ec4fd842f1b661ca439583850dee1b5436686cb24f20ae42ac8d7e843f0cf41a18a1b0532287c03d807d00b201fc02b805b0462260c051809f0142029439b8725127624fc6d98be10f8637bc1418c4d08a61b5c120824707aa087c214887910450a663b1807b00fa016403f805700b608c44c180a3013e21f44fe828305322e2a4fec34316d6286a14cc9f720a2081c1a18a1b013e028439c8aa3127a0f34611835d06ae032c1c4829890fb0d0c50d807b00fa016402d80a30142029439b893b127e1c946d98be10f86085c6f789fd189a114c1e786e5085221f4486434384620d0c507ca07013617bc507434386862f5e2be8a0e97833b3c57043438686280c03d807d00b201fc02b805b0462260c2bd8a0b1c1658ea1a1c343229e284c5e08a1f0686288c5eb86f7214610243ce80a300fe01f403d805b00ae01645b28cbf12ea1dc484d89ff13ee0f34196960c97af2f0450f834314461e748a7807b00fa016403f805700b608c44c18275223a246c6368d3f17ae426c3278d4b13f617bc50385cf186e3bea5ebcb65142717bc503434384ea1ddc5eb8a13068603da5ebc07b00fa016403f805700b6)) (q (ReplayFast.packedGroup 6 0x10d43674e2d9e462f9a095c6a90255383e24c881b0a01382e48d88e518a6379c67d4e09abc229b2700c0eb034937de66584549bcf076c5094dcb8fba041c3d44dc58ba216726cdca6325ce2a221b2c38106fe08ec1b2492f8dfa24ba6c5cab92a56184400f8ac29b13095441887e09b0b077c0ed96b90fa1360e7318d8193c6317a6a2d6350b5134f62e98a389a37050c78595a512c231ec7b185a701f2213c68d95210bde34868d38ac09a37050c68d80f71a7a34843278d449a370e6468d4c7f98fe2ada43ec87d152d1ec63d888149aff0f8c9114d799d162aaa5aacb55156d0d9620483649ae32d4c57f8d9c9ad71ea43e84d4988fe2d4433282cf17ad339e3ee87d08fd71be46738ab314961d6c3f54ce799ce1be41238d8326fe4bdc4b088631a7e36726a2c9a115824f5c5558a510eb608fa69ed1e514c5339e5268ce7148d34865648a4f16462992685d10b0cd12d5e32789ec92072584398890286cb53849b74035806a0d9202bc05716ad083e02b820e8c4f00d402b86268633015c18c4af1806a015c5784c6f80ae31ba070c057006a03824fac03500ae27d2606c03500ae303260dc057006a306a67bc057006a3e8a675c057006a42e217cc057006a0be2671c057006a35aa457c03500ae22ba66bc03500ae338a13bc05704ed334602b8d48999700d49df4ca780ae362264fc057006a4c7a4d3c057134d00ce02b8032993b015c77a4c8b806a015c9094c6b80ae00d48334c69806a015c6354c4d806a015c6cd402180ae00d401043c1806a015c1e0491580ae00d448a47b3806a1eca621c03500ae483261fc057006a3fa261cc03500ae46f2417c03500ae20ba619c03500ae4ac260bc03500ae334211fc057006a08fa157c057055d2f5e02b95169797015ca5041bf806a015c0df4bb5806a015c9c74bb3806a3e025c5c057006a582a5c2c03500ae33aa5b7c035280d2dae01a80571d5d2d6602b902e888b015c2224b35806a015c64f4b07806a3e32162c05705892bce02b8fea95df015c01a8e5a95cb015ca0e4adf806a33da3f4c0570fd12a8e02b8c389447015c01a96b6943f015c01a8e0e943700d402b8bb4942700d402b91f4941f00d4a1a44fb80ae00d427d4a0b80ae00d491f4a07806a015c7974a0380ae41ba0d8c057036127fe01a8057255927f601a80571f05270602b8035138127ee01a91e893ef015c01a8f1482b700d402b815a93e7015c01a90dc87df015c1f749f1806a015c78c402d806a015c0164071806a015c03841af80ae00d40d745b7806a16da4f5c057006a45e21cfc057073d279e02b910693cb015c88449e380ae27c24efc05722bd276e02b8f6a93af015c01a906893a7015c01a903c939f00d47fc49cb806a015c7a249c7806a015c84747b5806a1ed2005c03500151ec601a87b08f5700d43d547af806a1eba3d4c0350f51270e01a805715dd1f8601a80570fc11f7602b80350fb91ee601a80570f711f5e01a80570fad021e01a8057010d1ede02b87b68fb3015c3ec406580ae01923eac0570fa91eb602b87ac8fa3015c3e8499780ae265a3d3c0350f4d26fe02b8b349377015c57949b79b2628a243ecd93145d219e69f8c7b2bba561c51b485b930a29e402b80350c9e1be43ad92af12c2258c47b8d3f109e459c6d9966919f20cc48048b06830307240c041538702054c1be479f8f2e0f2c0e593668e972d6c8b48437024d1c963a5874d0b921af22d5c6d30ab24b6a2d2c6af10b5136e26d924e8abb090c1278a50855718445534189914e12ea09dc2ab00770ecc1dd8189212900de3aa913a806b00dc01a40399862148201bc5a513c6157409b40358b4a278c39289df006a00dc4e7887d137616ac4db873b127624cc49e88bf1826308c85a813b138e032c4df8039138609847b68387188a276c091803b139613249f540398b4a278c3cf89eb0e7624cc57f803910cd16ae4e9887d13761e7c4f5872513be00e401b893315fe304c85a8df70b5500ee01a803b2061274e2d2907e90fb16944f1887d0e71271e01a8037227921f649d8be113cd219e01b8cd68fa71324572479f939e007c2f789d68b4b169460987d3216916ae66b89c28b4b200c2d289cb0fa6274c39289df007200dc2d589c30f3e26dc9fc89bf06560dbc43388d122291e7e01a80371fb916ae401872513be16944e58035006e16ac4df93f910f916ae2d589cf100616944e5872513be00dc9288d77136d16ae401872513be16944e586ab006a00dc942887c8b4b16944f587d313a6186c01d87d313a600dc2d588cf117e13647ba45a589b21f4c4e980370076007c4eb86110b4a1e7c467494b8d4a55ca3e9c9e50bde15ec4e7479f917e3dd2392c7d313a6252c3cf867d007200ec392864f13b619b44e3868f0dee244437c89ea92231e5c3ca91df1ce51c9601c80352b62242442089c713b627cc39289f32b62271c4ed890910d2241c5b7894b0f3e1f4c4e989111cc227dc4e54911871e24424fbc7d313a6252c3cf8035007627da4f9d5b1138e276c4838b6f0fa6274c4a5879f006a00ec4df89f31a8a0e544e589f797b240c44e749f3ab6224244dd884113cf00e401a8d30938f2424420894b0f3e00e401a89e7137e4e244e349e7921221a44838c2313ce273c488894b0f3e1f4c4e98035006e3e1c89e89b693cf21044a5879f0fa6) (q (ReplayFast.packedGroup 6 0x215c4318c7b26d6359c93b80df0412001c5da429f807a29dc3c9830302861e745628999025e07843008aa712ae2acc7c98f5f0826105414f910315ea181c30289cf0daa1eb42cc89c713862a6432684ab11ca31ec8c6429f8606050c0f0832b0f261e7456283e512aa2564403885710c61f0c09e8d6706de349c22a8045040e08ec52683170d660a7a4abc30302861e4c3ce8ac512071804455c57b154d00f618181430f261e7401e8ba5156506ce7ea85cd231615ec45b403d92062a9c01e8499025a240c553803d09322a64238833d0f260c0c0a1879d158a2b046d888ab0eea019c19492f0825b1a94730403d92062a9c3c9830302861e74562803d0d4a480494286d5146a2bd40f089590f86349c9ff92c1149900f64818aa70b3e0cf43c9830302861e7439a812d146a06cc01e8a991c0e1ac44b793b51e6906ce37b8dad06524bc4b22403d8f260c0c0a185710f3a2b141f28e4b0daa19d401e86b3149904b619e87930606050c3ce8ac512ee3f545268a991b5a04b4152867b00ce03c40d986cd12323b42481c7930606050c3ce89dc8aa32b0437c8a4d14ee20ac123895712061e0a181c5510eee1e843c942df92ba3bba152c12d25e1076611786b3072a0a84152830305c20b7c67f81d893bb180456247eb8af62aca2a8c5512496154407993f11e2227745598c4f12ce1f0c0338a4d1ffe28d4b4b8bc115321fac5e849dd8aa203cc033877708ce29343e78a9917a21fac78c8b6c8fd71be461a8ac08aa31e4c3bb855108ce2ccc3e7c4670af603da2a8c55115821a943e786f71d6a1b9c85047cf8aa22b043bb8f0b1566298c3e787eb14ee20ac19592f7244e2584252886318124fda3f5c6a528191f3e61e85518eee3c2c5598a630df21f3c52683251646527c53b8a990aa203da3e7c73515661ddc785865b04ea1fac53b838f2316277451a87cf11ca258494a831f154e10247c28e428f9f28d40f088c1100e31ec8938e07154e3d5465d813f0bfe47cc3e749dd8fd629dc37c8ab30eee3c2c7ea89dd1531253e6558c7b1c051fae37c867d0eee3c2c5598d9325ee28d44b0969118f634823c9c7350916050c4a78361082e1e4c3f58ac116be1d4458b86f908ce4e243c18f931d7e298a5afc48b02862b1495c87eb1582253c3c98a35082e1be43c1896110c634fc6ce8a4d27122e9c53147eb8f2628d44a7848b02861fac6c98ab28fd71a943f58b5f08951fae3528fe11ad11e4e3f5879315811fae80f96cb149a122c0a1894f082e26641238b17158a22bc5318d5b0fd52c5e33e8a4d06c21cd43a88f3b1646019c07990f6929f29dc6a9894f158a2c5c61ecac10d4a112a58bc48b028629dc6a98a4d1f222a6437c8b1717a2019a58bc94f27322b124a7ca771aa6122c7c8894f1f0e454461b84d2929f29dc6a9848b1f22253c1c593510b01253e53b8d5309163e4454c8143149a1d8c5318643129e3b2c36a92f11ad1253e3aa8ab3129e2e6c7148bdf12aa34fc42b8c6d14c60f941928a77133247ec0438835212e3e2451a8047229a34c47e389970df233e23c9cb730b9a11922cacfff1ae22202245c595158219b458b8d531c1a30f45268ab316ca183c58593670f261bdc0e781cb17c6122c1929363293e1ac454c4b6585ce3e3258bc5951f5229dc5d28b168b2b1a942ca8d94962f2acc7d48ac515822c5c3ca87990e1e3a9c219806707aa533c7b38a352d96293258bc66d15822acc7d48ac50c1e2c2c37b8b65153212bc2b8949f162e0c9419188e11152181474c4b6596ca425a585c79716161b2a2cac5951a593e465b280f69e770ccc20f89568ea332fc561875114ee3ea44ba8a631e22019c0a18e0d0d222acc5608f3b154e3e2451a81e11f1a183c7c888b115323e5e2b88f609f230f3c526901d0d713e3661e8795087e1e627b0d4c719553cee5618fa9157e1d4453b8f1102861a445608e0d156630f4033897514c626643968a23146a3dbc54c8bc91ec2183c21f87948ea332fc3a84bf1939e37ba3a8cac306c23c4403381430816168479d8ac312ea298c1e78fa9157e472452680a115823e345538f3d146a47743a88ab31d4e2a649ed86f717e13e3656180a115821cb42bd88b115663a9c54c93db0dee2bf27c1cded14c50bfe04c80950c7907e60fb81f905fd3e063f0883104a135163978b53182635127bac1e11fba4f6409f4f6ba79e45a27b4ca71145e533c54b4f4b914a1f824b5c96b147910fe21f870f0d9d3d161c593c49e6f023c8b892029e6b12648cc4f33848e373a78cc3971e313cc698e8bb29e5f1bdc37c90a3028510fea44843e990f173c6434147893225bc35891990b3a43240a34f1d8daa1b4278dc42f29e2314278cc0ed278a2f9a78ac4bd17cd3bee3d09687207d3be638586d29deb026404a921a9db728cc6848a969db329e45158a4322864e745384ec79e963f4c4bc8a35144e08ec12191cd064a1a6c1e886f717663c82762cabf21b629e2187c2bb061d3abe4b083b6936f29644db8a6084bb284c12e4ea78c7a004c9bd87988e4f1c9c3264e9580ce10448628f1a9d1703b41c985d1009e4dc40a84e6b99a2270a730cbe70af6099c0214c9781da0e4c64b4baf975e2f9a72dc6f723fd051e0a380509caf32246a19204975f096c816459b845e4b441ca8baf0b360d6a723c7f70fa9390675389148d9f) (ReplayFast.packedGroup 6 0x2acc785858f007a2afc0f78a4d0d5635dc51a831f0716298c1828f55042e17fc07c836908120e1411d91d9107223d45d68c2d00590da60f78a4d1ffe12a4440431f9aee28d40a18f0b0b1e07bc526803d157e0c1407c8d69063e03cc531838106fe085c11d840923b230547ff431f83de293403393f128aa3fca182cf0b146a2acc2c781ef007a390c7dc8a6283df0c7c63e81ef02860da454c8877146a0c7c3568a771b261f4c55941ef860a0da454c8877146a0c7c35681ef154e1ddc3ce897b1d7634443a84369863e028418f8c7d063e1ab43c9965f146a07840a181ef154e17fc301803d157e266441587bd0c3e1884509836918191ef60a1882b063e1ab43c9965f146a07840f78aa70ae200f455f864d11ca23844568b9b1b5e39d43c44793828607bc55383050ae200f455f847f0bfe180c18f86ad04ea26645598f0b0f7a20ac3c984a914c6238448b80f31ada303478891408f7b31f418f47938ae2266453b882b065612a4470888110a622a46219297143112a65cd8c130f1239d42d1431f8f7a2b0418281ef154e12a454c8877146a0c7c3bb879d1d763444b3f87519566298c6058a76863f0c1454c8877146a07bc5538275007a2afc4cc81430df20c7c47988fb11fa2e6c611885d1b56280c03380f314c50c7e18281430df207bc5538a9910ee28d4301803d157e193c13a8999063e298c1ca80f31ca2019c9f88f111e1636ac9818f0712be258c19c833b1b662fac13b8c38863f1be42ff8603154659a44b08aef0fa215a4322831f1f3a106c3ee44a9860a07bc55385ff0c061ef401e8abf1582193c13a89990ae21d443ce8143160a1be455992f52cbe1b5436d8ca7146a1dcc57783cd11ee215c4568d3f16a236bc62b81ed09521e4a3dec305007a2afc560864f03de2a9c13a89990d6e2a6423f85710c0617fc3a8879d02861be497a86d50db6329c3b98aef0faa0f3447b8857115a34fc3e58b511b5e139462b81ed095201243c9cd49229a1ea23a8c3050e6a1d4401e8abf03de2a9c23f864f0ae225d465f8a630eda1dc4033832d0daa0f34a1c8d75156623f48ee885d195228d2182cd6903df07bc51a946115820e643c9803d157e0c140a18b050fd50c160f78a35007a2afca308ac10c9e0e643c991db0f3a2b1436b830515fa1faa182c1ef146a00f455f91db0f3a2b1436b86070c0a0e643c9857128c22b0413a89990dfa1bec182857b156612bc3a5861d0fba284c3e38cfb009237723a5c571095e19349a784e303b6160602484218f961f82182c03d157e1b5c4cc88e511ce31ec6d98cfb142615ec559861d195507be18288b1153220f456081ef072a2f6455985710842050c3a585810dee1e5430781e11ec1160601e94a5157d07be01e8abf107a2b04327830511622a6453181ef071e2f643a68ab30842050c2c08d6115fa1d2e01e8abf0daa1b5c3b68ac48b0312bc2b8803d157e193c097873508121b3c217853d00ce430c442888911ee215c4568d3f11d259a4adc83d909c63bb42c0929483df00f45318abf060a22c454c883d158215ec55981e10ae229dc327812f1ade07bc47988e11102200cb3495b924ba19344618cd5027a160630e8058860b04bc4598a63072a534c02987bd0b021ab49f18ca5060a540a2c0c8b314c616041ffc3ff17cd160656088b314c604bca6987bd0af62acc4628ac50b0215fc04782590e951ef63f5803d157e22cc53183950f261ef45608a771332231456286050c0e078470a85710dae239448d925d19f6331c50948c58f3a10840a147bd825e22cc53194d300a60e5435687bc916722cc560883d98fa15ec5598a771b2620f2459c57b15660cf401e8abf0c9e10840a1879d158a181430386d711660e3c9d987931aaa2bf403386f7228e10bc3cd823b0c1e373a459c3e503c22acc097899914ee3e4c7af8413082a22cc442891b08aa0c8c50989cf0df644d2459c8f7100e31ecb34813d12a60162210c03d157e2c1454c93b3084120f605081428f271cd454c8e071c9d16663d689f48843364c53b430385a2278a0ecc94512b6108201ec735007a298c1818a990d625a5c0ec80510b32381c24c90cc83b300f4531830315325a5c3588c11072a08bca69903503b213dc33c4303807a298c41e8303158200f453185991e3228d40f08a4d008e1e4c53b857b15663464459880d17ce04fc0658f448f27466c3f5475387164b5c5f343038606050c01e8a630b323c6451a84d900a61e4c2b886a505c2293402386f31f1620243c78fdd0af603e45f18f92854b231c0ec8053129603940fd403d8f260c0c0a1879d1ad20c0c0a18373007a0a921b9c6b301421d4a152ca350f260c0c0a1879d158a29340288d270a0e22144438a9918da22b46d9857111fd00f601e87930606050c3ce84db0e5a0cf44bb8a4d12061a943588ac106520a9454c8a77118a0dca481cbe70afe452c15d83291eee3be438492da807b1e4c18181430f3a2b1401e8903156516663c9830320b2050a14fc6f7245100f62cc895510ae0a7c51a803d14ee0cac3c9830302861e7456289990c0a35a4300860712ee29347bd89568b330a7c51a803d14ee1e4c18181430f3a2b141f2899922062bd430386051ad2180436a89770b32293454c832512ae221448d8e87089a3fc403384090dee25667808be692af1edc3fc832b07ca)))) (q (q (ReplayFast.packedGroup 6 0x124c77a823b15422aec00f803d12a229542b88a6b13524a1453f8b1d064a19dc36a8cfb0146075c48d8921094e326c63688e9021209fc85f85f118d51d4e3528945003e2dc478c87530af63f8a4a2c01f06e635a2491c01d099650c216dc6a50e1239a4afc8f8f1b763ad490a86cb05b61b4c875923924f209aa324c64908a923ee0ce801a89ef19b433b4031806200f43088031270d0b8620483b2854b08bc3568ba905c219e42cd84f705491e56509845489cf034c06d8d6a806300c43b1801f0f410b764828ab682d3241452541598f6a433a018c60f05ba00c46ca8f0a80630b7448288fb00ce056400f814302d2516420883d50eb24cc40188a3322fa292a16ec2dd0fbe3c2a16ec90505b905a6036920102d22dcc9a88795003e15f483e809b296203dc27393788f2b183c3ca41598daa056430786d7120a2ad447d86770cea248c3cacf0b0f2a41f438789ae924715f4a8c49058c3618440a1801f007923ee307926911f63c2a0acc9051e16050c0ac86d728b21a943ef41598286186c785860f1246019c0ac86ad0d56292c54b83251c91248e9348f0a920b007c481c5f3007923ee3cc879508661c3c753447587821cf2155c7371266304c327893b165e2d8c49a88f518c624fc3e188bf1b6612bc6558d972b0e316c776860f1e1606e437b879b0f2a10243d288fb05562f9c0f5857109be11d461f8f81263637ba47dd1cf0e3232b2463c73712762ce442485290906372c44b48c59a3a33f452348b7946a0f6454448b38df22412454cf491e222a4a44dc0cb271521c61c6811507010ea655d83a905bb17cc66942a3842e2ef2150c2a105ba0a8a41ec38d1d711d961f3939b1d6507be01e8f58811f30dcb438f890b9e171478a86bc807b00b40478ac50f3a1dc40f78a4d064a00b40478ac50f3a00f455f83cd0eca1b54376800d14c6085c3f5d177110a246c6b24765805a023c7668ac48c873dbc35e8f4e811f1d8c0f78a4d007a0c9404784db0c8628d43b28d27199e43fc53183cd08120f1c1e28e5f05ae0d7458d96668ecb1d8c6b481ef149a0c9401e8abf0dae221c6d98cfb153237bc2b2808f0e5a221447b866508e231ec32180510e6a381c28184a50c8a168c3f546438c8622140f78a4d007a2afc36b8643123637bc192864b011e1d9422a4643a132023c396803d157e1b5c0f78a4d11ee45fc3338a63040e0e5c56e449fa38629da047c7631ad207bc526803d157e378c531808f15c203b41cb85d31d9e42bc060c4f90b39023e2c781ef149a00f455f8de314c60c9401686d7133228d406086f7093e37bc67d856f0ad2190c1e683d507ce0fa403380ad011e2acc47988fb11fa2bfc61187c321fe102417e879b01c216ec5f18a768c872fb43b4408f8afe163c1e683e707d21f5444d8e39040e0d74077808f264e4cb472f449f864a24644918bdd0f86594c87f806708122562060c32527c23474726806712460f343e1857f21fe10241e383c51cbe0304159897e80631b5c1929234805b050c0f78a4d007a2afc0168aa7093e4ae478880f314c6190c78881ef007a1f4c01848058c3e188430287878c0e339a266c61b224e338a24fc02d154e050c0f78a4d007a2afc24f8ac506c62b043d08de31ee2298c54c8ecf15c2133451a45518dfe270a24fc03d03de00b4553849f14ee15443c387d381e63d4c5f386ef04ce0aec9c9478783de293401e8abf01e6298c0a1864395821be46fe86d510e115460a193f100ce127c53b81ef149a0c9401e8abf1332154456086f90ae636ac4b189671b661f0c68e87290db62eca2a8c14327e2019c0f78a4d064a00f455f855129fe298a2a8c02d154e07bc526803d157e1d9c1c58a351366133454c449f83de050c1b08551082e00b4553849f11022e6c83a8784893f07bc5268143007a0c940168aa71ffe113451a83cd0ba61dcc96786ed01d6127c5f393f90d560c3c321402d828607bc526803d157e26640168a77167a180c018878701e6019c20f87d31ffe473451a83cd072e200e96780e906b11f4e1928793083e221c4408db317360ddc5ef8c670c8a1ef63ee8ca71bdd1e4e7518faf19811e1e01e8abf006207bc53b8a4d1332298c10b882b064a424c1e687730daa08fc32386452b2a114a018c03d03de29dc5268abf13321cb43978f1101e6298c4158217064a424c1e683e10ee61b5433388f311fa23d45cd8aff0f862464633921919d500b62c78d69005a050c01880f3002e03cc0338a3503de293401e8abf08223ffc4408b9b063e2a648e8955d15810c7e23f91d68063050c01e81ef005a2afc2c78a4d1332298c0188a99063e28d47aa8787290e2b023c3c3250df231a46fe88051106240448c86db24a23f047ff95bb0e5206dc1b4c3e3139d0c7e0a181ef18520e4405586428063163c0f78a4d007a2afc26c800f116e28d2016c03d157e163c0a181ef149a2664785802d153211fc59e8571063e298c3218217001e28d46d186030062034c3a886d5194e0da44fd86f70cd223dc70147519bde45ec7fd436987221b34365846f022a532c1bf431f807a2afc5598b05158207bc52680f307163ee46d18067136a2f4407480c30dee2bec23786ca805b3c2c559858f028600b46b48ac10df207bc526803d157e26641828a6301e60e2c78884f30f0e0d92182c6f90c06286c56f402d8286) (ReplayFast.packedGroup 6 0x440a38125011e03dcb488a3d155e29fc0088adb15763b5c1528a6b124e2c7c0f183cf00cd051e00888f8824b004447c812507160e3c00880551ad2078c548412580221ac499540a383c659b4033408f811e173c04d8fbc811f004404786b124224ed479a809b0249023e569801115b629fc04788772d2e295453582470656395c3ef8ac4811f40fc008c01f014600440478493024b35a4056c5cf028d02a67b692e2811f0044569808f0146136400f815f0dee1bec37e80ad06c204946a785c9071e4ed41c5848f152210bc8429279141a3c1405482b924f613048b7816f077e101c13441258146023c00880ad01c22b4c0af86fd0df61bdc26c8b710b9e4ecc63b8051091e2a4493c857f1e0a135c05440ad8146007c774830902be023c00f803d015a2ea45358b710af6066451e8a7f1352254455d92610bea38ec469871d0f861eca056c011011e1d3c1848a3d15a629fc56680a3003e00f452a805103ae0e6c12381250b3212940568c5b079a4c4c48443098022023c21080a282bf004404780a302be0c2451e84218baa21dc3a783970b29101665b8c1d26450c260af849314fe2b340088ad30c9e007c01e8abb24c2040c46588cf11a623d46d98b2f101a40246a585f51ad229540978acd00222b4c05184d929a629ac0cc966900b604f20afcacd00222b4c327808f0146007c2498951157603846b485cf2766374463b8051094a14d405493cb081210bc64040e18baa4d72008c0a30022023c6bb8877019f007c384869b0d32131c26192db013f0c240674011811e028c00f803d147a066404f91d112a22aec5b894d30b9e29540288c7714fe13ac9308e3b11a6159440687c30a1600447ff8fc1092a12640658409079a1174a64409f892628f400f8abb1ad21c24535808f003e00f434d86990476129404f906114fd023e05186b714aa1aac569808f14fe091c3588acd003e00f44d4858d12a22aec0af8a3d033249840818e3b0bde17d429288cf11a615a45f08b2f101a21a44de82d1121e03820afc01f007a163455d8951080a028c35b8a55011e29fc19286ab15a6091c3588acd0c9e26a42ca87530df61bf4210868d096a1e7c442888118da31ec8ec8949040e082c3e387c906b61eac3ee80cb020a0cdc0af87da8f3f028c3558ad30d622b3435b8a55011e29fc00f85950f3e1664202930908123c044da80ed1f791086483890911a221043e18949198210823a9c3250c9e352c48389091a7e234442087c3123625249848cc10ea51e7e00f858d1576254405186b714aa0c940478a7f0d562b4c3588acd0c9e1bdc388870f1a96004c48389091a7e069c46888410f86246c4a493090ea71ca43e384130ad21f722ccca7f048e019cab4910c8b2b295453f832515a6091c566864f135229ac8a4832b1442476442a86fb107220dc5f0945d11ea30b45a98aff110e35746b383490d1a243c66086d907c611640588af28b1b007c01e85ef0af62aba202c0a30d6e29540478a7f064a1aac56982470d622b343a184050b1a4ee451e81990b321bdc38885951ce64a422ccc79720c61024951910c8b1b29541928a7f15a6193c535914910e6288437b9062880b1d0c05186b714aa023c53f86ab15a6091c3588acd0c9e007c01e81d7072e29ac8a4832b167e503c8ec41d79576254452a8a7f048e26a451e839b0332498419e8e3b0bde17d429288cf11a615a45f08b2f101a21a44de82d101c1023e05186ab15a6075c00f808f0e861adc52a86b1159a36b41128a6b080a019c26d8cf2880b36b400f842f228e09b46d18e771b1e4bc40ce8406844b007c2028cff06b608940d1842f228e2f8c136801b1b1d101616b82d922d21e3c36986cd0a66400216cc1ff04d9089600f8cff06b6068ca459657080a4b5438782d923121b420ebc08f0e86028c0eb92530b0a15ec112878d0f1e1c3c7b5837e844b1adc35586b1210a163416b82250da6464436641d781461aac56986b70d6213640eb86f70df61bf42478a91085e3c04929448f94aa29ac5669149064a0e941e7899b19022164616840f17c2220c3ee82851f8244420ebc0a30d6e295453586b1159a452404787430e820c943558ad31352461c36d81d700ce32041e7899b081e103442c8c2d1b66220c394845503be273a0ebc3250c9e02ac8a380510476476441c883718da23d45a9891b0cd21a2c72c8728811f383405186ab0d6e023c548842f05ce1e5c3cf85610d8a0aec5d19376811f028c3558ad3003e00f435b8a550d622b343af8cf314d6023c7de40a383ae2a840518571003e06642478493803e2e92247c9511ec22aea0ebcad316e2028c0eb8acd003e0284a37857b12a1028e00f8d690af62a840518ad30ae2007c01e8951157656847b08eab03be076c46588cf11ea36cc45f8b2f1b62138c2f88471008a2b84535848f128a358c33d8a5512ba376c7f8448f95a626a456695ef2cd21662051caa10ae2007c5b894610146174c52a8ecf159a2b848a48709091e124c6f786d502fa1b342bd859d17ce15fc0758203056201e4351851109a1124e48d8c6d18f6476411d86a3094a15ec4a885a31575075e4a28a55003e28f40eb80a31ad1075e550801f007a2b4c88c8ff71ad1028e4a28a55154215c43a986a50af6338411d8fcf08e2028c51e804716ea403a051c6a50af625143a98ce11f9e)) (q (ReplayFast.packedGroup 6 0xf84032889f0042221448d84531a3a0bf420d89ce8043085c47b88571c723fec2c880208b6f54e48bb88848a7f0c9410b801f158217cc569879d0eda1dc436a83cd0fd50a961928ac904ea085c152853f10b230b46d98be1126a1ca46f78739209a1b5436b852d0db62b44569876d0ee64c6c3ce83cd15aa54e437f841b0322260a29fc2a5041e0c945648217134214fc3958751123611c429488f7183245dc3338739032e0f8439886530ca2369456887d506921ebc55580cb019a34f42ce453f842e09d436a86d70a5a1b6c569853f123631b48ec8773079a09564c382548a7f0c9410b82750e5237bc36a852d0db614fc568873912762f848ec904d1a2609564d09539069a2f140c6825510621f5229fc6d50eda1dcc98d879d079a0bf456a9539069a1bfc20d925a854b0c945648217110a221c4408c6d10ae30646d98b9b23b20a1439c87291bde0bec56886d50dae14b436d8ad30eda1dcc3ce83cd15aa0d141a686ff0e5e06547518058841f2b2410b820f054a221444388571b66359c6f687db1bdd0a961528ac9041e0c94660853f10b236cc3948def0daa1b5c569876d26361e7420b8ad48a7f0a945648275041e0cac19282171ef6359c6f683cd032e2b4c3b987710daa1e74395875115aa245c29484170ea62e6c6338982854b0c944d08ad10e7224d449d893f185a36cc3e182a51592085c13d8d6715a60f343cf8ce51bdd0a965688739127e1f0c49d8db3126a30b432d88551f4a359c20b8413082a081c29f8525054914fe56a801f064a1ca46f786f7122a1b5429e8b2d0d950a965648ad1065609d439c8935185a3dec49f87c312662e6c49d8db3111a268442a8fa52a7247348448413082a06343ec87b70f5a260c48588150a8a14fc1528d1d0dca16dc406801f15821d5c2f24855879a0f948528ad2901b0d8456a95a7082e323c852420f93420c943cf88871b66221442b8217041e359c6f68d1d0fb70f346728ad2841f1c642a282170a4a0cac19289a111ee31b442b886322ee199c7fd8285209a0d247bd81970ca2137492489cf041e1ece07f89ea8f3f192c22a81970f651d4e10b855d08261ade8ec8c25253519c600f85388b8b1c4473945bf803e2b04af685998be62b4a2cac0eb22d5163698e92812c2513fe0a187550ec60f943008e9309fe15ce2be890289ff026c5188a7328123a02235d1b708d513ae19191d286170c2c049826722d11306058836c84e34aac8e0426f84de09c47f283111e0112a6b33911a89273b1455a448f83be284a231c42f08bb1e4434844238b7e39ca202ce3324a50eae3848e692412494a036c06d01350a96059818702c909a60b388111385099610192da8493007c231406d83c601b45d8408fa32a0e947188f3920d60f3c2fa875f074a38c40478249152a54545398aa903c20864445864f1d2e101444288830be2033409980ff115a34fc870931715e5023e65488532cc23d1a03dc0f906c900b63d78846802300b403d8011011e0eac3d09042811f01ec15281e30136004456d802d011e516c132892b084509960f1826904ca389a0fcc173078d04c63e888c116c203f450989c313f61c0420c884f03f230e42c9813108a5068612c9382805b0a940478acd002201ec016826914aa06848a481e300ce29ac5578f2d091e2b6a134c09b071e1e8463c41a1805a0e2c03d809b002206840478adb18fa160c0498abb1f72099c1be8b5b0812045c64881d9894a4faa016c08f00f62abc7968aa1002206845668adb14fe09a40168a5508ba173455d82a503c60764033445d80f609a42ec8583054b01ec6b4402d80f635a403d82a5005a00440f190fd0b5d0a9603d83ab04d200442e6945b00f62aec0978a7f011e2abc7968aa1159a2b6c4d486ad0bde2b140f1806729be0a9405e84a9021223cc45e88e113f6164c2ff90bf0fe631bc06e426984d200b422e8a1714a9123e1e792c9110a434222eca7f08ba2b1403d81e300ce004456d808f155e3cb455081a1159a160c55d81d9a2822aec56d857128b62f940ec896112ca23dc4568c7b11d248c42ff84e5117642fc02c445d80f610862ef8d68805b004403d809b1a0200b2184c70104862712134c011221d028e1db8be680f715ec03d826914aa1ab405142a594fe1ab40088adb00ce0504a6f8be51a6a25842528863260e3f7a051c0a300221e84974903e84d30044a2d807b0146023c56682750f423dc4a3741d79ca63e7a03dc07b14aa00440478acd15b62b4c2be92b90ae600b43279207014628f44d481d721ea15ec55d95d319f22bc47d941d7965e258c338407b802215f495c808f159a2b4c32781d709b24ecc03d8a7f1e7e3bfa0ebc57d0146004427f85c51d26443a0afc5cf1c9d028e05180110f42476a051c15f01463e220afc15f011e0044657415f80222b6c53f8a55011e2b3446b8a6b229215f45f3857f064a52ac84982bb079a3f6472f8125897e4b6a051c0110f41023e051857d0022057c81081251df60044051815f204240fc04781251cc200440168adb2042057c51e8a6b1a722a44051903f1ac64bc2051c0112042057c81f8a3d024a023c2ec8c7714d6028c6b4416f973633ba0afd0210022057c56987a108c9057e0089021011e21fa0a3c0b116b10496810808f00221a944b840a380222b6c0518aae811f023c0a3904e811f) (q (ReplayFast.packedGroup 6 0x16dc53f42278262003c53d80f7015a01445218a2b0a0e29c4113801f14ee44642ea4227844e29c42b880f7145602b45218047001e29ec54086f90e5a2fd45b684af14e9089e5388a810262003c53d857b14ea450c6d4413194e61d4c007c0ad148603dc5158131060e29c400786a514f2089c5398601051a29fa113c57b0261003e098848b001e02b452180f714560c1c53880470262167c11381a7130a180453f80f314de0c5440488871eea3f043fe83d113b50c561838a710ae203dc51580ad14860c940238db317c222fc3798cfb267e13943318a78801f02b452180f714560c1c5388047026229641cd8bdb14e60364639800f10121bcc53c430781ee02b435581311a9e47441cd4131815a04c43a88a7f03831e745734131838204c418341c1a28629cc0e08a81015a290c07b831514550c1e3a88a7f1502450c0568a4301ee28ac18380f3062b29bc3ae8f7328aa3b92187c0ad01ee3b62183c0ad01ee3b641cd89b2844f02b4521832501ee28ac3a88a7f044e29cc18386ab0af626cc2e78c4714ea0e6c54080f314de3dcc9d591ac860f089c53980ad026203dc2bd8ed8844f04c453c875114fe02b452180f71456089c5388ed9051b0c7ca158a80844f1aac8d480990e1a0c1c93e92cd062a1b4c36680931eed04c635280ad0ea2112c53f40ad81ee28ac1878a75228602b4356875114fe089c538813102be22c4a6985cf0f3a296454084cd0afa29dc3ad85a5012e0a342528e9d18f63abc5f3428d8a6a0a3434f44cd950229bc7b9875d2d3904c607b8a2b015a1d4453f81e1061e29d48a186ad130a29cc2668a5909fa03cc3ce8a6f1ee62a043ae91ad16c225844b1896512ce31ec47487c316d242c43018e212056284c22896bf07a233440988a78899b29cc1878a7501ee28ac4c2902b03c6288c537422781ee28ac056875114fe078418791430d5a13642b8864d11da1f0c2668a730bb24b446238226899b02b4356830f09b22eba187c0ad061e0284540448b8af629ca187c777015a0c3c52c8487872a16c2187c0f7145615ec539902b03c629bc7b98f3c844f399c0e0c1e3205502b63ed80f7044e0c3c45894d30b9e296405681c114fd02b652c80ad14ea29ec3ce8a810afa29dc2fa885a861f03dc515822714ea450c0f08a7b1f2e29c2182c57314fd089e2bd87da838316dc27f40f7838203dc52c41c1860a15f453b82270382321c179c5f314fd089e182820f81da0ffa07bc22701ee1d0c18285d3041e1acc0af926514f229c453d875114fe1e742bd8a81160a29d2107c22701ee1d0c18285d3061e25bc1798a7b090e1e7454086f91742245c5cd820e890f29fc2db87a0861f290c07b8a79061e121c53f40f7860a174c07b874e861f290c1138a79067a0c943ce82170ce62a04182830f14e215c42be857b14ee29d479086f70afe2f9c15d81251e010c3e1138743148629e410b83250f3a2a0418285d3135629ec187820fa246083a187c64f0df225844b188f718da34fc6d98669050a31843948471008a3952113c3050ba6476c5d58a4314b2089c538901f14f2121c53f8cbf061d121e01b8de2861f0c142e9822714e240cc53d901f14f22eac52c91db14864a3c5374227860a174c5d58a5923b6290c3a4822714fe0c9418786a514f2085c65f84870ce50c3e26c944c844f0c142e98749061e29ec266822721f21752113ca81044e17cc24544cd899a16dc54044cd94f20c142e98bab14b2476c521803725261b84371830f14f6261426685d58af629d2187c037060a174c5d58a5923b6290c3a486a51bc629e2182ca73061e1b1c53c88010e9a17542e68a71228629d45e48a7b22fa29cc3008a7f0bde00f4182897514b12006539875314e640ac1878a730c0226ac5388a7f0f3a1b1c53c81e314de160c540875d14e615c44c28a75235a45044b189650bfe180c6d988e90fd735b460646c7861e29cc3008a7f21b21b1c81547db94e61d4e04d902a861f29cc187902a8ce729645378f731c6249aa187c399072e0c1452c40f78afa19cc2be87530732174c3a48c4715023af407b830f0dee1be453d869b0abf027c366430f8ba61d241cb8a590732290c6238a8114f23af407b8a77042e1dcc1e6857b1002258442b92c911360d3207bc76b072e174c62383990af62f9c07b830f0abd1d4e1cc839712990c1600f81e31502000c53740f78e9e311c1cb839914b203dc3ef803c81ef29d453d8a43064a2a0437c949f14e226148918f2912c21b5407b8a79042e0c1450f40f798ba03da339c67314fd1d46300857314e516de00f86728b23293400f8a568a7f093c209836a8a4b24fc3e1893315fe1054447844e89bb1cdc49f87c312762cbc49a8c2d13260d148b9832f116a094434442a58e3627d40d6c44d035a1152011c023004e0a1213dc09b0a7109561958935185a0d1c49f87c312662bfc94b8cc311161f5405890c0841f15f401e40219592085c13a89a1064a083c152852500422b4439c8935127624fc47a8c2d17c21f0c8ba91d9050a09540cb8065113e09ec8d88ffb0e62194426e8da5090509ee13a82170a4a1ce449a8c2d127e1f0c47a917512762f848ec825504f61f6a010c275042e1914325853f15aa008436a86d70e322b4c3b983cd2a722214440885717364a941a240218ae2192c2928325042e09d44d085b7032e) (ReplayFast.packedGroup 6 0x102c53b8167081a103c20481ef126a30b41a38cb3127a23a44cc818d064a0c8c0d48a4d0c1e13343cd8ab30dee015c4e789ef116d015e01e8ac3230a2664296819500ae23520c6c3cf03de24fc3e184550c8e06320d4c447064606120c6c1ef126a06a40b380b3081629dc1d293f1158e1034207803d158630b46598207065a0f3c1a3893f0f8624cc609893b1b6621b419e899908aa06340f081b5149a3dec4e787291bde1b5412f8ac118422acc33b90730d4e14b454c90e713ad097e1968f7b079e0d1c15286fb0fea211450385b8836b11540f08a35031a196c4cc827516922b040da82cf05861c8c1dc848b13e906d64e787290e560a94408882504bd06a60b380b3081a103c19683cf03de24d46168347196624f4474893b1b66266455f8219030a063422389cf0e56197c46a41859332067a0b3c3a501664fc4563840b03de24d40c58ac5081a103c2048c2d1966081c19683cf068e24fc3e1893d11d224ec59788bf1b662664396816708aa33241928a4d030a2afc10881a90c1e067a0d4ce6903522b020cfc195033d06a65268a7713321e6c31893cb0dee004c344823b1f0209444968ef7105a22dc65341858812415c60186b508e22a6462985710c1e137c3cd839f032a1bdc27f41678166111c19683cf03de24d46168347031a062c562840d081e32cc103893f0f8624ec45f8db31332059c54c8185149a1ae47bd90571806273c35384990e522b0455386fb140d06160f78935074a02cc2058a7703c228d40ea832d079e30b41a380cb1266304c1c689ef1cfa2acc07c84cd0b4d059e4cc8cfb0ae20b3c394852d0fa21edc3ec87dd11b6242c2a5860d239e1b92059c1ef126a30b4659820703162b1419683cf068e24fc3e1893315fe24ec597886d11ea4a5c227844d206e29340c2831d0e5a06d455f90570dce300c35486b515822a640598865076102ce0c681a90166059c40a88110fae27d45c441b583aa06341e7832d133208440da907b076206a405981671026205440787af0f6e329c23b8664836b032c4cc884b108e210c3ec8ca70cca120423b847d154e1ebc54c80b1019a4c8c51a8a770ba220f20c2c3cf03de24fc3e1844f065a24d46168347031a4a5c659886d0766061484f4187879e0cb4442888310ae21b41a383b3213e0bdc0da80b3030e09a2283c7290e460b3c29387ac899b167c3078a89079e00f45618f0b0e7647dc30c8935127e30b443687c3099a102420689c70f361bdc8768a89081a00f4561832d079e1cec49a8c2d068e47dc191819509ff00f45618999139e1eb42969184899b0cb41e78347196635fc94b844d21860c74043884b099a02cc83d83b0899b1f743f9899913a6037a245c0b3211510f60f08a34863f1f644f9882912860a6218dc933182624ec6d9854d0a86387c8c243158b262a9a187cad5003e2b02183cabf003e2b3a14cc10b06da06ec695428d8b26544c06e42818e7624cc3aa8bfd0c12339a119cb090c0216ba113c6010021033e24c828d0b3a0a04864849921e21a9c33c8227046646fc34f8c5d0dce173c37b84a5019e0a62179c57d026e1cec4998c130b4616a408189e8853315ec2be92b920ea04743c0896118f630642d18f5c85030a0435390c9044e0a6402882f30b9e0e8a182cd290a410bce24c86a721990a666dc828d8b2e432424c90f10d4e19e41138233087a3174146850b0b2a0142146cca30ae90a0635390611439089e24c8be7045219e2098c6d10d9a52242ad8a1481ef021c43d40ad801e29f407b8a43015a17442e391431862007c53b8a750a425504252927304b62f9a056ca2b015a29c40078a7d0e7e24fc3e1893d11d224ec6d9801f14ee26140f08d090be217d430786130c2e284c59a94d908a502b61138a7b01ee290c2e19143003e29d45158a77130a02b449a893b126624f449f88f5165e304c47487c31936148482e8b5d0bea03f425a82f303c242c40988a7905021dcc1e687948503193c4c286d5169e332457941318262206a113c0f71486007c53b800f14fa1c24113857b0d5e29d434c84a50071089e515801f14ee003c53e898514e215c439f893d127e23a43e185f103c219342fa860f0c26185c7348a131bad04d636a916b1d6603bc8d040f781ee29e400f8a770262007c53b80f714f204d4538800f14fa09d42b882270b8e28ac023873d127622fc80784e308e2129433a867b0d7e081c38486a304762f32113c00f14fa09d48a18c31003e29d453b85212a821294384855f0d4504d60078a7d130a174424c85c3145629d48a1873f127624cc49e8be1182623a482e8c9b0a4217d407e81311fb619ec53d820716ba12d44cb827f05020c6c1908135033f273c32641318dce0bca07bc275003e29dc0078a7d130a0a3439c8935127624cc49e893f11ea30b46d98c1311d21f0c07b85d10b8628ac1d08a7522863f040f08fff20ba17d41e6864d19964b3c537877300ea1b544928d1d14b20bf48ba89ce81ef003c53e82750e7224cc609865b003e29dc53886c101ee067c53d40f7803e1c244ec809f053102b634e800f801e2a0400f8a7705e6003c540879d0262089c2e7874d015a03dc3ce89750735003e007875114fe1ddc1828a772246259c3e189631b6629ec37c80ad148603dc5868a2a860b15f40984227844e04c42bd830e844f04c41138304851b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c37b936f04761b5c6028207031a4e0c7d64091838641d40f781c301d624cc5cd8ac715821be40488f011cbe363ca4483f91695070e0e581c314c607145448135157e03ac560803d158615ec39b893f0f8624cc609893b165e2acc015864f03d626649e5879b0e0e1bdc3628b63034e4dbc5c2877314ee0f348e188b5146a3f047c041cb8386298c0e28a89026a2afc0758ac1007a2b0c2bd87371266304c49d8b2f156600ac327899916c61e6c37b92bb26de2e1411d8a77040a0df49a68385069e0d4c0e381a5259d071615d92e6838703ac56087770ec604d455f864f007a2b0c0f5899900ae1cdc544893b126624fc7808e5f165e1f0c2bd86f725760f3462f8ab3034e22d425b89e30fae0cc43b0884c826b03ac56081c31512015c53182290af62acc09a81bf8dce06fa09ac03d15862b1426d81350e7619ec49d8471093222fc6d88a9883870604075801d007a2b0c78082bb1cbe363c38892bb079a0674a20916b0622126c24f867b14c6081c11182d913260e1453b418181d606045448f011cbe363c0ce9489169506065638f49030106fe11495bf0936300a0c0c03d15860e9439c8933173615ec55993f1189d00ae0158e5f1b1e072c0ce8b4a805700ac37b860f01d62b040f58a8903461e3495d85c5156606fc0c08ac4837f069c01e8ac313321cec49a893b12662f740c58b2f15fe304c4f28a6319f21ea40df85a701fa0a920d1c561291219020c0c97509fd00ae00e85ab04023c04544802b0ab21b2c0c0879703462bec3b593a909fd068e36a8a89007a2b0c56284db13f100ae01581818af618ea015cf01151200742d58203056e03ac560802b039e0e1453b8333039607140d382010c1e39cc3cb8ab303021b2c4d7851d00ea068c96783cd1c3a1f047b38a351bb229320d1c0eb158200f456184db0e7624d433d89cd157d0606544833301d62b040f5803d1586266436a8181158a136c39d8eb32b3624cc1ef83dd15fe304c3028bb483030ac43768afb0ed6068c0d240eb803a0bfc38480eb1cd216ac10182b724e61a6c0bd8e7309a2526410440eb85fe1c2400e81d105fe00f46ca87a505fe1c242bd84091b2a03ac1f186d3056e2d1c0c0817d094a03c453b803d15862bec3b5843905e6070c70043e385fe1c2400e855725b613444d782030d36082610484ed0b3903ae17f80f114ee1c2401e8ac324e608ec0ff82030d9a1b4c299873f12662bfc1b58f0906562a2453180eb29910bfe17f8409007a2b0c563873b12662e6c57f8c1307c629dc09b90750b46313c3c484a50e5e4aca1f1c13720ea168c3c484a50dee343217fcac707c629dc17f8ac5007a179c5448ac30e7624cc01e8ac317362f9409b42ff807a2b0c4cc87550e760bfc49a893315122f745cd8f011cbe0edc75286f7079a187c3c18e8d084a1b7436f878687c738cc07c803d158604dc83a8d2a85ff0ccc20f803d158626645fc8dd30e76187c4998b9b15fe482c64541d18b560744101817b0e0d08260758a8901e229dc065803d1586015c53180ed146a128c09b40eb8e12007401e8ac31e022d1c15d84092892155c2d586cd189249cc12d87a5149a4f4457d80eb146903c61048d6901e22a24217870912b103c607883a508ba08240788423199a38cc133817b17450826078842305fe0f8c1048435870a3e549394209807a2b0c078860f13320984526843504120e2451a81e108e607bc19293d1127a24fc47487c31bee1932239c43504120e2451a81e1067a0984526823b0ec603c4307899903de0c9449d893d127e2f8447487c323b242c422a8cc908c7065c1f7420984c22934133823b07c600f456180f108462acc307899914c61cec02b893b12662a245f08c1305be2f9c553832504fe082410b8213157e1b9c33d867708e21a9c5e38a990bfe439c273443587c600f456180f108462acc307837f01f234aa1f1c46301e303c41308a4d047611f45448057064a298c0f7893b127e0f8c5f087c30f3609fc2048375040e336c7d240f188fa2a2401e805714c607bc1f1879b086a1b3c6ca92731c0a1a6c263855702fa1b4c373876b01e2551c36043e3927e1f0c49d8db3007a2b0c02b8a6313321bdc38987150d9e004c9f191c3149a28d46f593d119963f020c8c739127e1f0c49a8c2d00c20f8c80c80db166e0cbc1988bc708fe11cc0c887a908aa208c192821c8a2f0fd4929826705763b0c975450b836e06ec2d3448b8df224cc5cd893b165e54d4245419b83360b5227fc05714c513364c785930a5211e43e887af0662406224fd2d9093638b2245c6f90c5a12bc4b4868f0cae3e02162c65105890d8e8d78b92834728040d180ef22360d8a23ec70924f111de15c8e4487d32f9c2bf825b0d361a8c0bd891287630e245f9966705a90e7e10b91d886c7298c02b8a8886870f94457832b22490c46adb930e861b0cac90542f785720acc1a180130a22145c43c42a5893e28d2134c10913c5097e20a89c2836b4e9c19a836a8353486448f8914831b00f4561864f1a1e081c1f28a6307aa2a241f383e906c62b1c327803d15861d8c1e68737126a24ec49e88f51b662cbc4248c231dee35a41ae80cb01da28d40f0813f027206340d380ff254e314453b418dab7201620b3c3c507960fe400d40b3861a0c448a983c511f60e1202bc32d079e0e9405993f1158e) (ReplayFast.packedGroup 6 0x2b0c2ff899901e20e24560821d156633745c0823b08121b3c5c9844f089a4c7429e81db03be0bc4673421d81e22b0401e8ac30bfe26645b1821d055610241bf837d01f208ec2d3829f17250aae226931d244a1f443ee898705e22e4a10ec1db0a16113a106cbeb0dea0aaa09dc12b005642645628a63079a00f45618aa7158e266439d893511ea180c2ff87730daa087454c813b07a2581c106413b807a2b0c5638ac502560f343b986d500562a9c2ff86030e7624cc4cc83ef0fa21bd4421880f007a2b0c39d893315fe24ec6d9893510da23d44cc813b0cca0aae23c8a0e82771cc43278ac101e229dc2059323243204ea10eccad208a50a432982cd17ad08365318a89057e196c16a949305ae3b0452682351b36251ca248ac10e26131c351420981da524a100c32527a23f041e68ccb1d3d07f69e883a71f81072e36c86db03be361465383bb03ea1ea20e1c529090504ae563803d158626640e18ac101e229dc195812b054a1cec49a8c2d11ea45d46ab8c2d11aa17fc3288da509ce2f1a095c1bf158a04ac3738abe82572b1c19e8057151206fc56281c3158203c455f870902fa0fac36682bb2862155c90a89af02563ad20e1c03d1586015c5448ac71332070c39b8935127624cc49f8c2d1b662bfc3e1892f039610242178d7f14ee0cac661929b252e09340fe88d50caa1a043d487210ade1f420fec7371266041442689cf0d0246120e5cac7007a2b0c0df8ac503861cdc49a88f503fa072c68986e7157e193c333833f11a9072e100803d1586015c5448737127636cc497893f0f8624cc609899903960cbc198832b14ee49e4048860f1566168c2d389e303b606dc22741cb840200f45618737126a23d4844820900562a9c06984fb157e1b9c0e5420983064b3a100c057151210a495d41fd958e00f45618057151206fc56281c30e6e24ec6d9892f127e1f0c5978935185a23d44cc83cd273e147c0fe86f72576347467e87210e46069c2b483231426270c3f08d7f104a226441880f709ba0cac731821d2032193c3329047090507f602b8a8907f24e7c58a8ac7007a2b0c02b8a891e02147c1e68737127636cc497893318262cbc49a8c2d13322c4c36582a7057214442898013015e069c5958ab30f36183c015831b0b462a9c4f184b50c060cbc32b8bc503fa083457941c3837e2b1c01e8ac300ae2a244cc8737126624fc57f87c3038608042048431086610bc4458d7f089a113c98e8a1114ee0c740ed853d0656330c4e189d3211202c48014201838600f45618737127e1f0c49d8b2f158a266467282010dee4aec0d382090e620cbc198832b116a1a243438a770476278c92c8ab28413015c5448ac5273e147c49a8c2d13320d1410482a580562a9a104c2cf126a30b449990192cc22b92100cac503863394100879b038600f45618737126a30b41a282cf2112015c5448ac5273e147c4998c131332183c1048ab32b3641cc0ca87d515ca08443d7420980ae2a241fc8e7305724ca2100c03d1586015c5448737127e1f0c49e88e91266304c49d8b2f0e620cbc198832b116a29dc93c860f040211dc739420193322acc2d1876f03b6278a0e5c0571512072c1e241d1a37216a20e5c6cb007a2b0c02b8a890572397c39b893315fe266417b8c510f3629dc3078e730a7e0abc55941c3879a1b543b98ac4837f00ac84c418d86621eba0c0cec3026b08ec581402b80562f9a07fc0ff0a1e1cfa075d25305764bf2048d16f24f20ae4739402b807a2b0c39d8181127e1f0c4998091026a1d8c01580eb15820634531805715120aeca24842f197a29dc55f832b2cc1063609a803d158604dc2bd802b081203ac56081bf12ea2afc32782ab1532063451a93d123e229341e68221038a1dca0c6c03d1586174412080ed149a16747d28471079a2e4474782071abd060609a803d158604dc396893f0f8624cc609893b165e0244015840901d62b0400e89990302298c0df897516c62afc3c7818d1512070c10081c50ee656fc1e6851f089e11348fb848e838b2bec3b593a8838725d401e8ac325b64bf499486d50ed64a7c10393a8831b00f456182bb18e2110c36a8207253d060609a803d158604dc397893f0f8624cc609893b1b6624d461680910ec61ddc015840901d62b044cc8d7f00ae4a5c544889511261f4415d9449085e32f453b8abf117627d48044135812200ac0758ac1007a2b0c39d813512662bfc49a8c2d158a00f456184090e5e136c2178a771fda0dac526823b2706081c1108f82826b24fc3e1893318262b1401e8ac3005610240758ac1026e060455f864f026a2bac544832d0666298c53b83d519e2113c9618a3503aa169c69085d1071203e44f04181927e1f0c49a8ac5012200ac204818d15121dd40c08a63045252fc6788a34831b007401e82bb28921c3c2d58e04830329dc4998aff126a00f45618091005610240758ac10eea0ccc5318fed06da08a4526857b1bb23e4a09ac03d158603ac560893f0f8624d45ee8091005610240f5899905765124217870f0d9a56d42c686d50ed2584c57a8605079a081c5eb95d514c50246015840901d62b0401e8ac3158e024495c8b9e8123024401e85e6812300f45618bbf0056102456388a9007a2b0c6278136805700f45618135157e03ac5608091158a1ce449d8b2f126a2f7447a802b0302)) (q (ReplayFast.packedGroup 6 0x26645598da316c6038c237812b01f2365c2d38a99022209e455f412b977650441bf842f170e1c3c9de41118c0617fc322861d14261cac39486db13b627d206cc6fb22ad035e3ee8f9a80e3035c15f8a63025601c40f78935126623d46168b9b1d4603645608e7b2b5e270c42281110c9e0bbc188832f04221fb49be82ac862301c401e8ac3057e298c0f7893305de266449a8b9b1d46036456095af0222193c70b82f1156639ec4e18bad11ea213419887ab08b219a42bd834106290bc67e489e285df00f456180d9158201c46b98111057e298c0f789351aae01c43bb8f0b007a2b0c06c8ac10222193c15f8a6303de24cc5cd8ea32b5e39ec4e187dd127e1f0c49d8b2f126a30b447a899905de0bc4186cd7f05ff56e43e842f184760afc0f78933173600f403880d9158256bc73d8ea3081220ac20b8f81070a0df413a8eb685df193c9be858d04320cc43bf8b910f56116462f411180e207bc4998b9b01b204ac5448777157e044478582ef0f06102441586e724a603ac78080b30e2d0bbe038811101b222ca152d2e50d99044606c8ac1007a2b0c6b9807081b30afc0f7893318262e6c0958a8900e21ddc17784091056044478587810dee036455f91ff0056368c18982df094a1a6437386a7180652c436540d980e21ddc0888f0b15660bbc20b8419007a2b0c15f8a6303de24cc5cd8ea3126a30b45d68999054a34ac5fe8d570fba1f8426687ff01a60364086411180e20bbc4158409022228d408d84048223167c03882ef082e106415f8a6303de24cc5cd8ea3127a23a46118935185a26640f08c2f13861f843ff82a524a2276c08883e122990bbe03882bf14c607bc4998b9b1d4624fc3e1812b1512313c3c18c0f15661bdc1778a7705e628d4015899905e22a9a179c11b24a638cc9fd8d0c85e30784445845307c20bc44e942ef80e20afc53181ef12662e6c607893f0f863a8c57f8935185a2664195830d252e270c01589db154d0b4e3ee88050c0e42c43e842cd859a1fcc05a80dd0326488a05ac0b509810b363fd87dd21c60bec1b842bf80560afc84b8ac4857f04ac54480710eee00f41fa8b9c825700f4561807108222ffc01e8ac301ce0f44208877713323c2c310861f0c8e1cec499893f17361f0c6d5845305e2270c4ed88aa81cf10445df92c31fe501c60158d690256298c0388abf01ce2a24852800d0de2147c1e68ac713320b3451a81e103de24fc15f87c314ee113c20491b3053e29341179181070e4c8498c42cd958e04ac5318071157e039c54490a5056e003428f83cd007a2b0c4cc91b3015229dc39d82bf8666102c49a8933127e21b457f87c326460ecc1da844f089a0b0405b8d84815303c41c484011b46031c07180a8856f003437883cd007a2b0c248867b040e08bc1a78a4d0e7224ec49f8be10f860c948e68fa504fe36f453b42b1a6da4eb2155cb810d9e046c31b8548853f00f4561873f127e1f0c49e88e9127636cc0f0803d15862664106d3d11f821024665864d053e37aa073c12b14c601c455f8ac7007a2b0c1fa91b301ce10bc628801b2cce1cdc7b6934505aa24ec526820717c24764062c23b070a3c6c2c280c481cf2b1c0958a6300e22afc01e83f5158629dc39d893b12662f8460980e7146a508c5268325041a081c114818504fe08ec1238ac1042b494c80b8312841b0fd41ae80e92759061601e8ac30e7624fc3e18325198224ec5f08db3040e08a413f82850486091c9298ab30c321f743e3804b122a3fc209dc2471229039e01e8ac300e22afc0958a6307ea46cc553873b127e1f0c1d28763133204bc0f0813b01ce0b242298409078e599c16a8d9106b104ee0f0812f007a2b0c39d893f0f86113c7e08409149a0f1c11790ca81cf180c2ff83ee80e301c406bc02b1ad101c60158aa7007a2b0c09d8a350e7624fc3e1893d11d2308c49d8b2f03c204ac5318ac7133201c41e683f5001a11542278a890a3e0bbc204840f081629dc0788ac10c9e3f041918a4d070e0dfc1be80f9047604e4346818501ae277a038cce500562a9c01e8ac3027628d439d893f0f8624f4611893511ea07840958a631332039c1038cc906ba032c09c81a90cca120423c88d503e202e4301807117ad06a63308bc681cf00ac553803d158604ec51a873b12662bfc49d8db3126a23d45639613208a343c5608a990e62039c0788a770352293435785a51a7610a42058a88835334746f78545035104ee01e8ac300562a9c0958a6302760aac39b8601126a24ec49f8ac51b661f0c1068a8907ea200c1c98a4d13320c9468e8def1f4a11540d682fd0812077c6cd89cf054e085416942af81d24b3a00dc389085e4db4628801b06fd08364cc803d158600ac553813b05561cdc49a88f510da24cc57f893f0f860abc53b812b14c62b1c0788ac11aea11e4240893b1b6624bc5978ef70c9e0e241588339067608343d586030fa2270c19181ac85632b1c0788ac10c9e00f45758ac2855f0ccc2059323089e11341da83b3036a077c05b82c105d50aae563812b14c61b5409d803d158600ac39b893510da0aac398864f01ce2b046b480f118e229dc3668a89054e267a155c02b007a2b0c5538737127e1f0c4998c1312762cbc49a8bad027604bc0958a63158e26642ff88d5043a29dc35083350db6180c146c7d518721fdc146421d807a) (q (ReplayFast.packedGroup 6 0x265455a8b551fe20c743e887b726de34dc41687dd0ff2094420d8005065e084444580df069501ee66f873501521d6c2ef80f3032615ec785807b152e35f455b407b8eb606fc03d86f90dfe1c0482d89a115922a7401085f50be2129c52881ef11ca246c5c541ef871e268463d91670b4e03e45788d1514724a142e982911f6901ee3ad878112c636cc3908571118a2a6c54e8fb3071e01ea0dfc75b1b4e06e637c86ff13422b2454e85f50be215c474e88cf18f636cc47287ea832731f43e941859426115446183e119cd04fe0338a8e81e3102c65b90ad213d02a60a18ad880af191c2f2403d807a02a453181bf158a01c402b85e7151103763978ea080e3037455f8777037e02a453181ef126a30b402b80710e5e266444980f11d42329a078c0f115822664038872f0152298c0df81ef126a30b406e8abf0eee015c449889511ea45d449e88e9127636cc42480d91386069c0ed92bb027e056e8588ea10fa104fe0548a6303de24cc57f80571512183c0dc81bb24f2330c53b40f1933200f456180710e5a1cbc0548a63037e07bc49a8c2d01ba2afc3bb8057112604440788a4c8223085c8d882a3068a064c65340f181e229dc3bb80a914c6015c0df8071112a224c06e8abf03de24d447a8c2d22ea24fc3e1893d11d21cb44cc81110256183c7348409061904ae85e82fe822302a453181ef127e1f0c4cc85690ae215bc54c87d10b4a35fc0d38413138503763bb80a914c6015c0df8071112606fc56286e701ba29340df8ac50dce02a453181ef126a30b401e8ac300ae2a24038872f13321dcc1e6939f068a0d1c28f8207032a415c3e886b5059e0c8ca138a9881bb06fc56280a914c607bc49f87c3126a30b402b8a8900e21cbc4cc8f7b064a1dcc062c3cd273e115428f81df0fa102a60df8ac5007a2b0c088812b0eee0374526873b127624cc5f08c13064a02a453b82af018a0b541ac8207074209fc097823b048e2b0409f8185268a085209fc0a914ee03745268325007a2b0c39d893b17c206fc5628111018a0b54103827f048e2b0409580710e5a2afc16b8d0f0e1238f2062c12b01ba29340548a77055e0c9401e8ac30e7624fc3e1893315fe04440df8ac515124294709932308160a7caad823b01f2114c51a8ac103aa1c2493989d90d3613c40a640a981ba2934192802b007a2b0c39d893b17c204ac08881bf158a04fc55f80c51512429414f82b7015228d2062c3f505aa006c2178c51268a081c062827e827f04fc51a865b007a2b0c06e8a4d0e7624fc3e1812b022206fc562829f1f822a241e682d505ae45ba09fc03d158604ac0788ac100562a9c39d893f0f8624cc609893b165e0444038872d071247e41ac8207079a0874b0940dd8256044401e8ac300562a9c0df8ac500e21cbc396899901ba03c4a3f83871eda2b041038359157e0fd439b8b9109022a2449a893b127e11e447a8b2f1b3e04fc20483ad081e0dfc1be80f904764dbc3f8815b13e904fe01e8ac3025603740788ac100562a9c0888f6d157e1cdc49f87c31266304c49d8b2f070e0d641e6947f040e584c038872d043a10f422740dd807a2b0c0158aa7067a266453b873b126a24cc49f8bad15fe1f0c13c813f0b2617fc30180b505620f34227844d03c203741918e46856301c401e8ac314ee1cec49a8279027e23d40df8ac50e5a1dcc36a86e70cca2afa13cc12b037e2b1419e84090816104c20a8d9b15120fd45448777037e2b14038842905722254508853d138504fe01e8ac300562a9c53b873b127e1f0c4998aff127622fc08881bf158a01c4397899906da03e409f83cd001a1494227844d0a3e07540f081df146a0e4c73e814b153201141918a1308fe15c42718ae52c3d04fe0158aa7025606fc5628a77027e2a248528abf08fe2a64038872f007a2b0c39d893315fe0db41b5893f0f8624d447a81110e5a26641ae95012926081c51a8f931b3e078407d942f089e2b041e9824d187104fe01e8ac300562a9c39d893f0f8604440df833d13320e94a498a3503c217fc22784530592118a095c03d037e58145624111807a06fc5629605019600f4561802b154e06fc56280710e5a17fc301873b126a24f449f88f5175a308c3e1859308e209e455f847f02221b541588667040e04ac1ab8275072628d40f0813f1992016a158c6ed001904460158aa7019600f4561811114ee1cec49a8bad0b2606fc562847104f22afc23f8a99127e1f0c4998aff18e21dcc54483cd06a20b8c709840b025608ec227844d03c20c5c8ac8a3484f31b9c638877305c6300a095c03d1586044453b873b127e1f0c49e8c2312762f840658a4d02560abc1ab8279040e03a451a8fff23b2078474842af807a2b0c39d893f0f8606fc56283cd07ea47345444279837e4b3c562412b807a04440df8ac506a20abc1d04111819600f4561802b01e2044451a966703c21cec49e8c23027203e40958a4d04f20ab61c092f925c504ae1c38bbb0256096423780c284f30d44628829f151104460748279005606fc5628071149a0c9401e8ac301e22b045538737127e1f0c4998c1312762cbc6d983890e5a26641568ab31b462d8c97180f90b4e191c0888455157e0f3415842ad87122e0466e8b3b0d9e080c387932884f327bc038803d158603c4560802b154e1cdc4998c1312762cbc6d983890e5a) (ReplayFast.packedGroup 6 0x1fc65f41019cf2135a06ac70f020101fe3ce8b15004201fc3628fd880ff01dc58a8afb24a61e74079802b03c6008406a8099097e01fc5db40d595f62c5403b802b024a0ae406a816b03660f1c061874683671e7407981e30042494c03fc457028600f4007807f025a0cac8ca407f801e01fc2528383082e26e2096cf0b007a050c3ad800f1a3656944b0880710c631ec29c94a71ec648142d383d7137d049601581e325b611bc369407fa49a1a6203bc02b03c6008400e82bb00ee2c5457d8e5f223605ac65f879d00fe049203bc02b03c600f43b6879d0286185401581e3007a0aec3b6879d02861d6c96e850d25fa33d46d180f3076e257c44685e502ae363c8ef93ef210e1c5c03b84d30b92307a03bc5cd1c3617042648b328057008403b812d0dee15ec2be802b17ce397c6c7819d02ae06cc66f8afb028641d496e875b0e0a143485b895e836700440d2c57d0be600aa0b3c7a10263007c2f98070825b01dc4ac40e1a7ca169a03bcbe700ee0f0c2be857f265a01d498781c9004201fc96d85ab097e337c098407788120084007857d007a03845f382bb223615ec096843b25ba33d48ef92fd00ee14c429786f728920efc0a1875b1e1649bc38b878b240225844b188631b66059c064823b0d2e4cbc3f781a394ba3fc452041678af600745a2825b0d5a134491993830b9e0a4a096cbe722362c5436a83cd0af60aec00e80e10afa1024203812d28921c3c2d58131a15619b41b982da825b00440188b6702850406219843101a903d6053801081c315f401e80f3011101fe95d927e804301fc2be803d004202262f980108043337c03f802117cd01ee5258ff1152d0086053801100fe008403d82bb197a022471f407b819e04b2010c07f014e004401e8021276601ea010c021014e004407980c9a706353491782388043029c00880f3007a050c3ad807f04ce080c12c907501920edc098895f12c61b5458a888d1b66397c88d837b06ea055c2f2850d0da61bdc01083652a210086533802114a10326133807f06522f9c15d8130814f17cc01e409da5b22492044c0a70e2d01fe78b81e3034603cc080803d0366022403f809d0192038407a90a3028613642f7899115562a940df8961255d03d608080f309b2078c01e8409085e050c785875b0f0a25844038539294e07ba064c1e301ea10bc0648167028503d60f190a302863c2c07a81678df214e207ac03d07061d6c7d9878101f225841c28c7b047658bc8298538813b078c0d18da300fe022408086f7014e09b404e80c9070a0df41c885d9188e031ca4492028193078c01e8409085e050c78587890167258463d85ef2a41027608081e30346368c03f80a704da02240708051013a10b471280130aaa14242828469018e069497140a7885602ca04ec38503c602cc080808901c2014403f81a3013a363c1e38167273e031c2dd846909124664a44874505cd01fe04481b303c6068c01e8da3019201fc0a1863b0eb603d46bb80a70dee073407c8fb30705073604481e30346368c064807f0c7606cc0a180f51aee029c385810100a20dfc1c286970a6a06963a28cbe814f3c3c34c80a7098605cc06383c703a60fe40f4407f8e1201fa07ac1e31b4603cc080803d0eee3c2c31d8f4701ea0e442f78a49282a2a5207ac1cd06fd03260f181a3011200f4204842d085e4b340a1870b0d3212944dc8382811306cc0d18215197e04043558ecf03c6368c079803d0f3a1d0c3a081430c7607341c0837f0d261a54216808924ce2fdc07a81e701922bec7568078819301d41fc85790ac611bc06481a4839b031c236846f039a045c9f593e906f61b2c2c386ed2969073607c875b180e02749018fb3039a1bdc1e38b150d95085608081e30346368c10a821d25c508560f181a31b4608540b3821d8e8632fa10ac1e30346368c06381b3020210b410a86432405059e08081e302ce0df415c826c842b078c01e879d02861d6c0d180f90366040435e84d901e61024a41896111ee31ec41d958303df17bc0dfca4914be2aa45528217143d06ce0d180f30202078c6d18fa9129a1b9c3a186a524da0e04063846f08d214020d1c0f30202078c0d181b3129a1ac45b641a3837e1724a4380f30202078c0d180eb24a633d411e80b319be1c5a0d1c6ef162a08e4929858505764e0c72f823d22de0dec26285c1034616aa0dfc0f31c21040678b8cdf0202078c0dcc5ef0079040663e8aab1e2e0e3c0f1803d02861d6ca0486f9197e1e044b0896312ce34fc6d987c3020223246da8aa9152a4dbc1b28cfd2b0e08ec36a8aa506fa1dcc08d8409079a3c0a080d40915561be401e875b0f022594474838f0e820404728965f2b1632e45184101a8122aac37c803d0eb61e044b387c312ca23a44b18db312c231ec4c8838f2a422a9443b8b5d1f6628c407c810103c217d41bf90b1081209720c9c025004e0d3203dc07b0daa1dcc1e6852d0e6a337c054875b0bbe03cc0c9857b1e1606fc37c86ff0e02416c5648a9d156e00842fa86db037229444c184a70c5607bc4b041bf8a5a1d6c3c089611a7e17d40df8a9b131a297454b8a9d194e193c67c884f22ce0cc43d441bf8eb61e044b089631b6631ec1b0858f0ae21ca40df8ac914ce2adc193831d2282439c0f741bf8f02258c6d985710e520b2c4b387c312c234fc42b912714c2)))) (q (q (ReplayFast.packedGroup 6 0x1ee2f78d78802f00ec3ef803d10ee008400b82970286185401080670eba02cc2794077872e00ec010807b00ee1f7c04b81ef02a2368c57d926d22e255b48b4409783ce35a203bc07700761e849dc4077804200ec03d814303de026c01e8f0b00ed01ee01081430076356c00b87a103de026c01e861500ef17bc7bc8aaa807700840a4803b00ee1bdc04b86ad00f61a941cb8d5b18521e742c18f73028600f445486151e26257c436810126520546074908282030084033800f06660a9c16b8cdb076501ee0a4803b00ee025c35686f720722db403d40978dee40e40108e6506aa1a6c267858304ca0ad203bc14900420a4401d81490042019c03b80971ab64fe470d879d0286160c01e85ef014b2a545e88a48812f00ec243803b029201ee8e880770b0600f404b879d00f5025e01d8583007a4744b0d807b828617bc30a941a80ef15ec01dc14900421cd414f807700760e2c03d84bd02fe00f45f3838280f7052401093f904ba2fec03b8149012e00ec03d891b115a4fe4010825d154a292c54b8067156a36bc25281511a1a1bdc5e8407b94964fe454b802104ba0c9403d8cfb0dee1b545fd86cd05ae054467f8da32532003201dc02100ce01dc2088149012e292c1928d99132a003c5cc8793061200ec51993f904ba2a5c5528bd10dfe2fec4e18ab5014a221448d91cd07a233aa052c8f72462276a01dc02100ce3664007841117320c2419287930eee3ffc9dd888511062204636886310da2e6c7a18f9f15f2303c11d86f713861a6c40888450d5600ec54b907b267d025e03b81490042019c6cc8995072a13f43ce814304f22a9415793f9045628cc0078b990562187c31085a5012e02942ff82b6814b003c0a1802100ce2214440886317363d0c0528a0904761bdc2618100856f07844618e6b1a0d0ac60f08c9312c225944b3886311d21f0c923864d2162230c68385691cd50abe03b82790d5a0e0c78f803c84f31ab4a698bae829301dc0108067002218040a480a7154a00c412e83d514663b6c47188ed17ba1f0cb298fc1156a166c52540a78022160c0534167802218045844149a7f24744008860100ee2a940b38f7080ef01dc0a48d6900420a4403b8279029200f4482802100ce0abc35582b114621f04007838b2d0e1e740a1822b17862922158c14903710abe2cf807704f2052401e89050bb24b442f7941a853f345c054427992ea0e5c9fc8149007a1e740a180770b3e008413c8f73144a03e4482806712e62594474829303aa0abc4b08863053e003a157c6ad1c690a7e0108067008608ec69242938c9a17bcac5427980ee167c0a48da302a331f49fc8397004230d44da80e901c62bec2378d1f20fa0fec67f414980ee24142cf8021003e09e414993f9029205444ba8c7d1e820c2c76787412caa470a0a8c1430042019c00887a10c0211947718aa8829301dc00f82930286008403389050b3e25cc4af8bdd029200443d086011f7611945c64149920a007c0a1802100ce25cc4b18db312c231ec03b859f05264fe413c897517f6024c2c485a30b4e128425280f9168a3b3c0a4874117ee054404b80e90aee22420a4c093168a4fe43a780431942399434c8b1d118a1c2c0a486d51f7d0a4e03b801f04f2050c482802100ce05fc4b9895f10da258463d88631182167c03b801f0286177c482802100ce003cb60860117de169c69185ff0c06004405e8109058a28dc148c6a5107d09e60a189050b3e00840338735072a0e5c1c5800f1ee625cc19981d712c2259c13e8e6d0206042c4318c7b0f86168c5139225017a17fc98291cd08c20f445da40778afa008412e859f00ce00f413c800f0522166c35280cf089600447b4858b11ca23b463d87c31d0e01da148c279001e00f4010825d0b3e019c07a89750f3a050c7b98be512c2258c63d8db3092649842fa8979052221f42f8927511763032148c279001e00840338be512c2259c3e1886304ba167ca6986ab1d8d09e612e859f1e2909763b388dc8473108c1d5421d936a3cdc971421580424d020f7cc871781043e08790d083cf4a142e98ae101da030476741e3abda00420e9c1d305ba294454e8a39273a16fc56441d3803e008403381d31496298454b8a33079e4e141928fc10f3a221c3df876c83a7007c0388089003e01c401080670ebe1e740e98fa92805074e3088eab0ae2233c7b08db303c21db436a8eea839b1e7404441c98f3a38320dfc38b0f3a2f643a685b3055906ce37c8bd0825b026c84c41258042019c007833325163e7c811952e821f1be440b40f381e60d842bd8a4b003e0084087866d0d6613dc33a907d135e1564494410f8af603cc525801f16aa043c8ed879d2709043e01080670816007c038875f066628cc0f080a700221e743b883cd075e113a079c27506c20084033857b1ece0ba41e6925481ab173c3588f3480ff0cac5834077944e4984525402b94be0bb46bf80b51116037c91e810e804300840158f16804301dc929807f01e600ac0f1803d0042003c06a8773197e0f343ce81430eb6105c64989670f86049422683251fcd049613a803d0706003c0a1875b1926258463d88630b4e0424085873504fa259c3e188570bde297c1958d6729761fbc09281f3130e20ba06ac02b03c6183c7858df30f3a03543cc41258cfa00f40a1812d0eb643844af95a480ff) (ReplayFast.packedGroup 6 0x521c518953b14922a54ac58885110e31b442b88ad1b6623fc31f40538006005c02984d91c21014e02980a58af6000a029c67d0006005c0108a950b9236d4a5c81c9002e0084008824910bd000e00b802100ce014c052832d0006026c01e875f017a03545528f2502922a547ea887727f90526555802100ce026c01e875f0e6a12bc61d8d691b5235e4af680a8817b014c01080670006026c01e80a5017a050c2f78148817b014c001809b014a02f40a790591aa5053e0298003013600f41c1802100ce02941e780530006026c01e875f065a241406a8991155628c46bc8aa903c2100c3998821109e21743e18b27165e23941a388b52cd2067a06ac0530006039205ec09b007a17bc00b809b007a2a945558a31149202f488c82491529000e010800301aa1a42001c0a50042019c0a18c7d000505265528a31079e0402093cf7b139d029600b805314be0294087c01f0bde01c2052c0171e4e29840298a5f0042019c0a18ff300aa258463d8b6901f203941c78c9880a7005c05293b318fa043c0298a611e4e29742b881250286416c4a74125802e15c45308f27003e01c42f98f61002207843ce91db145104063ae84111f61014e0108067065a043c0528c7d2766014c4bb8101028615f401e8f0d1fe625844b188f718f634fc6d98c83024a3aacaa98b571535049637c8a9716aa2ad47e58db7201205840ae8c0c8203029402980d523b5014e0108067065a043c0528c7d27660e3c0298101003e01c406a8d53024a049c51989951db62a5c5aa8ab5079e078447288ed10ae34fc3e1914d068a0ea4861902508aa081c1088409081a0c5c14d8f2f189a08ec34541278ebe0cb40a48a2f131a2a6c09384030bea0f3cacd864f0db21b6c65387e311aa30ec3d687a9120212dc12589c282931d7c2b88eab1ec22344a8d864f10a1049e3af832d145e263454d81e1080617d41e7864f2242213c61d8529110a12dc3ca4125814a31f43078b648203043c0528c7d27660304010806702861d7430a81011a7228ba087c0a518fa005c533802100ce0cb405293b3002e1cd407a8c7d13420b7455b8a9d1472237c08783cf0ae2078447288e711da02a418781bd10ae22b46d987c30b7e03542fa9453159210246b0834519fa402433194131669043e01080670eba2adc51c95492d3903d6010806723b651844bb89a105ba2adc54e8ac90ae203540a184111fe615f44b18965007a36cc47489b90be217d46b684ab181902960528f890076035600f81cd00e102ce4fe85e4814b005c01080f51fae02cc00b80f51452078452080a514ce26044828051003e01c40e985f501aa2994b3e810f110a22246368c7b1a7e23a45ae905d0a42169c85884b501fa2bcc4cb89bc821f0c940108067199e0f341ea9255002103d60598905002e0144052802100ce0cb41e7810f003e01c40e980f50ebe03544be8a51144e293c0f084030c9e21444278c3b0bea23a444284b721621e52087c02100ce050c7f98faf1d2903d6059801700a202940108067003e01c40e9875f01aa02f451c8cf3146d02f60108067079e241400b81e11f82100c62085f5110a2224636885718f623a4a408b5d0a4242c425a85a701fa31ac4cb91d88167014405280170042019c39a8ab714c228cc525810f079e02a47e081d3110a035442b899b1569029601d801f00e202940e68f70814b007c03880a5039a3e22052ce6100422f9c83081530e861a4201dc017042900c600f8070802f00ec0108067002e00c404d803d0ebe0294007833302ce02f405980f5155628c4a8a8d791ab22a942e48c1114925334b2540f5807600c4072c09b037102fe431884f0c9e3d92052c0a5017b00ec018809b002e02f4acb8d68817b026c01e802100ce050c30a875f0bde28c420881e1090a0a4a052c02100ce00ec018809b007a1d7c00b8d69014a02cc05e967f0f3a050c78584f312c234fc05f80f9177608ec01e85ef1e8e315c55540bf92c231ec8e08382817b026c6d1853a816700840a740a5802e00c401d809b071635a40108e511cfe06fc156812309aa02fa018c0170076008405e94d30b9e01442bd80d500620e2c61b821d02a607fc101826306b633fc0778b13087e2f8c09394890f3a0892018c03b017a005ca69857b0062005c05e94d30af600ec010806712ea1e740a18f730eba02cca414031802204c4018802100ce1d6405240bd8af6008403380bd12ea1e740a1875d002e00ec83a84f312ca23a446f803b017a039400b89750f3a03d4010806702861d741ca85bd20ea0404aa98a9b260608ec0a98be6820313cc4b08965224e23a476d40f58042019c0a1875d00a600ec007822d1ee621f4a41896112c625944b388631b6623a43e18c7f0df203d44338eda81eb008403389050c3e1884a2c89951466402415b40e58042019c05e89750f3a050c3ae80170076039400780a510fa05a40d982dc81cb46cc1c586bd043a1d3c2cb815303fe0d6a060c57d007902f601d87df01e902960a180211ee60292059cd43024902968068124812f227495d4017802e2b84076809707fe3b3a04bc0ed0ba60e5c85780c115c1005e00b959716e101de0ef8de6802f005c01d80e503f6050c78c96970042019c03b8aab0df2029203bc0172d2e3c6403681b8802f00840338143007601dc3ef803d0c2a005c007820f017a)) (q (ReplayFast.packedGroup 6 0x2c3a01dc5ed003e05041ce80928043174479a4017826e2f9c64d82592b3d004600185f315ad003e08e80038076014c001800f0e6a01b4054807b002e04bc04480110c022a94a3080f3156d005e03d801700a6008403380030e6a01b4054801f00e202141e7800f081600ec0478a332b8a222c0f08883111203c40c588e900221e7445885e31db501ee001800f010a008403383cf00f6215c0c98863002e102c71889051b9a3c2404d80a11472093422240a1813600840338003001e102c03d88631e121cd403680a9002e014c01d8e31011e0e64050884f0d0619c40af80f481432414466409b8e6a01b405480a1007501ee39a806d015200ec050873500da02a4010808500ce0f3c00f8071002e014c00185f300221e742d08ea727b61bdc007840b110a430c044844d063a023c437909f02c6409471895ed00f628dc4bc81750c9e23544808d8280f71cd403680a900420214033801f00e2005c02980030be60044af6879d0b423a9c9ed86f7001e102c44290c30112241401d8e31011e476c338807b1ba2235407084b704fa3272044c0531466005c0298021000600ec718808f0f3a21dc8ed917d2d961db454b8aa5156a2d5436a916c80db000c00780850042019c1e7840b0076014c00b8e31011e01b4437888512c20ecc8629483189e36ac1538a3311de1bdc7328399135611ac369406d810a000c007802100ce0f3c2058053011e022403686150c3e026c519888b169a035204dc05300da1ddc78586210c3e18540448003001e0084033840b10c6021400b8e31079e215c1a380b51f3e04bc2be89cb21c62a947e587fd20324912036c0530112000c0078085002e00847188863240a019c7cf80f900da0f3c42b8df9042208642058347016a032c0c988ad0076023c1bb8e5d12ce2d341cc87c3204a35fc65b898721c6273c0ea88770ffa052c54b8c9f008a1392044c08500da000c007802100ce0f3c42b8df90422218c00b8e31240a064c01d8275120a0222036c06d0006003c042802100ce0f3c205803b04ea014c00b8e31011e2ad4a2c899d1b262f940eb8d47146e25844af89670216042463d886d0f860ecc4c381f510ee2a6c893882e80db000c007802100ce102c052806d06ee026c4b0406d80a61ddc01d801700423c2c2be806d10ee571204dc003001e021400b80211c62218c902823b10ae029403383cf081600ec029808f06ee39744b3809b0f864a32052c003001e02140108067079e102c01d8275002e38c40478735120a2f940eb895f04fa351c43683b303ea02265f289670f860f3c4c3896118f6075c084810b0816022204dc6b30042019c1cc85e905390216001800f002e014c5308f270042019c205803b1c62023c0428a650136050c70489b71a8e258443b823b18f6495c2d191cb14cd026e00b805314c200ec01080031c62007c59289772d96297c3ce8226811f008403387350ebe1d740524085802e014c5308003001e0084033840b007638c439a80850152007c0388b2510ee29742f78a5f28c2049453340858006003c00b805314c23c9c4c0802100ce102c01d8e31136e57846a381d710ee25844af896312ca042452e8c7b10da36cc4748571160a439c85f864d14ce518452f85ef192217fc0e58b8a8077021401d4089888a20ba042c01f00e2022402980030382021400b802100ce000c533907714a240dc2df9628810b007c03880890006003c33e802100ce007c038875f002e014c718879d2bda16843b88ea7079a069c9ed923b0dee3d9c5258a4f12fa193c05e88d5258e0424480824d0aba3602029c0170042019c029808f00a9014e029857b010a19f404d846702cd023e029857b010a19f409681e280a7021433e80530006005c05f80a70f3a023c39286bd07361734623408f814e02fc07280170042000c033857b010a19f404d803d00a61cd404740e58f3a477205fc02100ce15ec042867d013600f43af8003002e38c40a186151dca258403d884e810b15ec13d8085235600ea042c02100ce005c001800f1c62014c2bd80a102863dcc05f80111c360214233909d0eba03944c08a5d14520ac430185ff0c3e18846068dc9056d03960108067002e000c0078e3100a615ec05081431ee602fc0088e1b010a119c84e875d079e17bc072896112be259c42b886d1aae1f0c1a39019252e427c1d980d305d50396001800f0bde0084033875d1b563fcc60781870c8e32da042c75d14be264454a808514620f3c44481e1056234e45a688e920e203560c38daa817f000c00781430042019c3ae8f730af6167c00b8e310c02555c52f89910316305c430888312be109c01540538af6014a05ec64f08161d7c8c98cc280a702f4029801f00e217cc008879d2086206400f80710be6004400b879d0eda1b54001800f0042019c3af8e310ce202fc520967d2bf902fe1e78f6712fa2924527864f224202fc46a92c708f221bc48d886112023bdc0d840bd80a6007c03887771d760222029c57b0006008400b806700aa3b8405e809b00a608cc3e7909c817b000c00b802100ce003c0a1875d1ee638c45a140538042005c001814300ce1d747b98e31013600f430a8efd12ce1f0c0ba86f90c9e3c1a001c0530b1e000c07240a5807a007c05440038006005ca438e1080a7000c00b802100ce014c0528a5f15560cb41e78c2918fa) (q (ReplayFast.packedGroup 6 0x383c52f427b806243248ca42798932465213bc73b01e909a61338a1c84cb1c8c293872884c731846a092ae843b246c60d40618c36087202fc06100bd0006197800084bb1cc46a24257895e335a038ccf500e107ee38981fa83bb54f40ee424f80e644e200cc5df003109262ef8b4a8467177c6d141718bbe147201ec171007908b628c803c8457146c01e42278a2a00f2049c093007908962c1803c810b1cc4042421d8df22b7a10ac64f1a15017e02f82768047008c3f440018002269a052c0a5025100e601c8128841f009c2834191a57a33da02ec10b04d1007e02e81908037007c00d41fb8132248a0fcc02509cd07be22c87cc83cf0e2459d41e38eb618aa0eed1ff222d075e3ad8fb283a700a461c41cf804e2f5a0e6c57b07d1072e35792b68393202c0a141c18dd620720dfcb79028506f64ba80368373013c357826121f60a849378e36816f38c409f80f5025a1d744b983cf1dba351c4af896710da1f0c0b583b31afe113405b82c103ea0baa0d9c03709de04a2001c0031b1506c600185dc833f000c74d417f80064f4a0bcc0032bad05de001959282eb000cae7417380060fda0b5c003295105a60018b0082cf000ca59408b8006022a0afc00313b1057600185d682a3000c1d0414f80060e8a0a4c00314a5050e00189a48283000c3d141358006176a096c00314f904a60018ad6824b000c3d2411f80062a7a08ec0031571044e0018aac81eb000c53440f3800628ea078c0030d7d03960018ad081ab000c56540d180061b0205fc0030d7502f60019536814f3a8c47887dc814b568401c40a188d61a6204dc4c50d9e0e1201cc0391575023e73987911d0502264888b0a810b19443298bb4807f210c3d4907b208100ee234867a806f000c3968037007a4ae426d875715ae00ec37b92bb0e1210cc569803f011e2fa41c2407b822e0bd2036c01d086616148e184690cf608bc9369147069e3c6a01fc003007e00dc01e8757257200ec38484db257610cc0368acd1bca2b4c37b8ad70e5a29fc042807b078e0f140b582b300f2124433d822f245a295203dc003007e007401b803d0eae4ae401d870909b64aec219806d159a37945698ad70dee1cb492984690cf619d416f86b500f502160018037007a1d5c53f803f003a4ae401d870900da2b346f28ad315ae1bdc4d4872f079a494c234867b1576081c39e8475126a2954616822f011101eead08b94807f00dc01e8757257200ec38484db257610cc0368acd1bca1c4403d8d8f007e026c53f92530109026e1c2837f04da0a3c1438676810b000c01b803d0eae2aec26d92b900764aec219807b1b1e02bc3848ad315ae069c37b89a916fe1cb434486871cc6093c4f1403f806e136c95c803b257610cc03d8d8f0226047c01f812880f700dc26d92b900764aec0e38173000600dc95c803b0e1e136c01e87570e124aec219806d159a379496e89af1cbe0f3456b867b040e07fc11483852bb501b6036803709b64ae401d92bb0866397c0fc83c5056601ea036c00300da00dc95c803b0e1200f43ab8ad315ae136c95d84330dee1cb45ca93d3006e00f43ab92b900761c2456985c5157612d4042408f800600dc95c803b09b64aec21981cf27a502261a28a6a810b000c01b803d0eae2aec95c803b0e122b4c56b86f713521cb430787371ba22e4c49984b7137e1f12036c037007a1d5c95c803b0e122b4c26d92bb086629fc0428003006e4ae401e875714fe0f3401d870915a62b5c95d81a70dee26a43af92b50e5a045c0918a3d157601b45c98935127624cc49f88f5165e304c3e18b63116a1f7404380f7106a47bc7d2825103ba329c9d3407b806e00f43ab92b900761c2456984db257610cc1e38157038e05ac2c28079010a29fc001851f006e00f43ab8abb08ae4ae401d870915a64aec0d386f715ae26a4397807b096e15fc576806d172624d449d8933127e093c4df89bb11ea36cc57f8c130b4e0db43f280d104ee277a042c0030dee0d8c56b407b800600dc01e87570cb64ae401d870915ae1bdc5bf95ee80e31b3417b86ca80db000c01e8757168100ee01b803b199901ae001954a80cf000caaf40418e5e2c0a01dc003006e00f43ab84db2572421453f8ad71e022d1c00e82bb25b6155c2048cf50e5e00ec6f2813524e500ee001803709b600f43ab8ad708121b54397872d159a1ce449a893311ea2bfc333836b040e08ec9c14037803e050401b81770b1205e415d803b0da6391467a8b110a3208f4220403b806e007c0a0858902f200ec02085eb25b900ee00f8141006e019c2c48179057617ac78e803a80cf000c054875515ad00ee2ef803b003e050401b81770b1205e439680670eaa1cdc49d8d0f165e081c9c18ef3047601ac62b8a0515a5019e2ef803b003e050401b81770b0615f437b858902f21cb44d68adb15622af439b9221286e24d449d89330b22081c47a8db315fe095c0d092410c164d6429e8a05063e0de2029c003168100ee5668755060d00de00f814123c600ec00f814100ce007c0a0803b079a024c6c78053081200da033c3f31392024a029cb471b1e146411e4037803e050415d80368077007c0a0803b0a2a146436486c307960f248ef8409079a4b64009842d006f000c00f872f012600dc56b8a6b00a629fa01bc72f0eaa00dc0548a6d00a71cec4998e2315fe) (ReplayFast.packedGroup 6 0x1d40f48019012d0226739879b0d9e022436540c5993628ca059c153018e0e02046c0770daa1c2403e8d87085e01c45f9812480fb1c24366817d00621a44092823908de02cc367808d02e201f4a7440b382fa022628895be80ef011433e80f5130200c403b808914ba02cc53281350d5e1ce45208935127624cc49e893f064a23d46d98be1182623a43e185f314d607c40aa8a6119361484252870924e608ec4de8215000e19448f988d50cca1d7c36a8a5b00e2157c1b0842f078e0f3406281ad199e41e210ac521042a42f46f78deb194e153473742158a4215a42b784bb114617d43d641ab813e09ac36686d3003a1bb42ac817082ab01140448a5d026a03d439c893315fe1abc03b84c9184229640aa85cb0356170492994431ce507c6022808914ba04d407a873912662bfc35780770c1e3c9c2648c2114b205542e585c1035703e408c836f2782319209ac045011229740188709285e09dc34c8a611266129498840b3808a022452e80b30061026e2f8809a811300c404482931e4d0226044812501ea011433e8981006217bc52f813701771cfc49e88e918a6076c2b890bd006217c449f87c31266304c49d8db30eee14842558b8b166a245417e931a811303d439f893d11d224cc609893b1b66011438489810062586c6ca8a611e4e022485f85210be21b545c540778062479c018919500ee011407a8277126a1c244998c13111a1cbc33e8981006215ec09b8be71e4e326c29081eb017212942a38d0d0bca38c40ab8cf5162a446a03bc0bb14ca03d413b893f0f8624f44748933182624ec6d98077130200c42f7857114be15ec09b8be71e4e326c0f5813521ce0a0c05c87a904fa0bf439440bb808a1c2401886e71c7e1b2c05985ef14be15ec5f3912904061a8a059c0cf232901de022807714ca03d401885ef14be033c09b8a5d0e7212ac18240778ad200c439880f50e7224d449d88f51b6601dc687872b1bde07c419195b9050901de01880f50e7224d44998c13111a184c041872f008a260436a86d90db605f428685e50bea17bc05d8ca714be203c0b28137067202cc2588520808b03d4533804514ca1ce449d8b2f00ee1bec14b8c5e80ef06ac0228a6501ea1ce449f87c3127636cc49a88f504f61d8cb3e8981006201dc1488d0f0cca1cac291864b08a611546648214852301dc0228a6501ea1ce449d8db314ce260436c86db0522077c3d681db13ea0a6e32587288523011453286db0db206ac07a8739127e1f0c13d8763130200c42298455042b0e9c2fa83ee80ef06ac0228a6501ea1ce449d8b2f126a23d4533967d130200c4191831d064a0a4436c871b0e3e01dc5c98c5f03ee0a6c3f08f81104e0cdc4dd845904290a6e07a8739127a23a401886170c990a46192832301ea1ce449a88f51a1e19940f88529050b17d40e7427d831e09f2141c57118a604d485e81db050506ae07a87391266304c0188a6703563aac14d41ab850a0a7407c81ab00621d7c52d804514ca03d439c8933182624ec5978a6713022e4c62f823b052218445e58df514b106ae01885e10062011453280f50e7224fc3e1893d11d224cc609893511ea59f453389810522148425a85ef038606ac0db8c8c83871bf437d89f50fba22640e18d750db61c64095429d806203d439c89331826326c14d4291852200c214dc5ef026e297a14bca67006212dc148c29314c10a1602280f50e7224d4b3e88d485071f7413ecca719f509ee0988a6a84f3494c075929d1cbd068e33a867b0d6a2572028c5710e421ca402884ad026a185c296809b8bea284a028c5710e520c741658deb09c6137c874928904f1011607a804514ba1cfc49e88e9127622fc6d985710062026c13a81a309c6137c02882cb0e5243a4944831d04f3314c30b86130bea0162028c0510061068e018804514ba299c07a873f1266304c7558a61127a23a449d8db3095a068c028c29700a1068e2b8898105961ca418e81350c2e15ec4e189db14bd04d62b8864d0be201da028c09b0062011452e8a6701ea1cfc4998c131d56298437b80510cf6088c929409b8062011452e8a6701ea1cfc4998c131d56298449d8db30ae2290414881a328521bdc36a80518d9604dca58404581ea299c4c0803104f6011409a827914820c940288a610e7e24ec499893f1b662f8460987c305060a142908c9b048a1a146f58d1d059e2ecc2fa81b7139d014613d80f5026a09e40288a41008a299c4d8823b048e296408d809b0b82494ca918e7284f300c413c80f5009e1ad451481e10e7e24cc49e8c1311d209f4149c57b232909f65308f270a42547c326413584f60a6c0278293219204d213dc03101ea09e413d873f05361ad413e893d11d224cc6098a611e4e14842f784a514be14142e88565197228a214dc0f50e7e24fc3e1893d11d224cc609893b17c2299c4c0803114820c941498a611e4e148464d8b5d096a46542e88a2903c24f44667905d0bea03f432690b11996265c2f9865907dd0a4e018827d8b86465213dc03101ea09e413d827d0e72299c018893b17c20a4c14bc5f31bc90a4e52083250062479c5208c03040e257413f86cd0476091c95d925914b10a465208def1bd61b5437b86cd12222574601812484fb00c407a827904f62904530873f127624cc6d98c130a42129428185650a9e37bc2f786d523ce))))) (q (q (q (ReplayFast.packedGroup 6 0xfc5f3415f977e00520a9c6150eb62efc772414b8a261b2a059c141197d02b61c681b8813b030408e811f01aa027405680e5095e098a056c0c117ce02b44b08c7b0c4a398413380d1071a38dc64c842d01f207642d640ad8c4a1d6c1db409d97ce007408e80c1023e262c0728e6104ce034405982950341025e298939e80e71894021c75b014500fe5df83b6803301cc02183fb07fa46cc00c80ed056e00fca5f8389012e03e409b873f1266304c64d8030812f0dfc1c084371d820794144814a807f01cc021800d00320ad415b95510e7e24cc1fa803f012e29d42058a86812f304c0188611012e102c4c28a711d5602ea01fc07300860f341fa800d2366006415b82b52aa21cfc49f87c312662bfc49a886d11ea00c428f844d089e02744ca8a97156a29d45438b9903be3c2474283230ebe0ed41d987d102c600fa04ec043079a01cc00691b300320ad415b873f127e1f0c227844d07ea1bb44998c130062147c0ef81db0a42025c7d2831d0646027484d84ab15350276018875f2aa21cfc4998c130a42129464d8611127e1f0c57f80ed0dea02742ce8241015a1eec8b18f0902124bfc417409da1de41f44a08dc72809025e018861113122a0c97f80ba803315ec021809d056e0ff40f48031001a46cc1fa807302a6125439f8933182625d4376807d17ce04dc09180190a42326c25280f902f2025c8cb41538086027415b8031001a46cc1fa83cd00e61cfc49d8933127a24fc6d98c1318461f0ca53815301a21bb4050813705723aac5178fc1148d054e1c381528277159c309864c818b12ac31185a2813b010c00691b30a3e0fd41e68073013a00c42bd80c52a621cec0f08933127a24fc6098c2311d21f0ca538455027629d482e8e210135031639d8933127a24fc57f8c1318461f0ca53844d089e0c8c0f081db03be546c5158a33018a28b40428fd306ce057a01fc1f5007d04ee20582c0813b010c1fa8f73079a01cc060809d1ee6268a04ed1f1147d010e04e80ed2366010c10482b70eee0d7410385d11d1e01cc3b9859d026e1b54238873f036224ec4998a79149e543c6d98be1182622ec68e827f0a9a0bec09d42c1945a498454342018c9e057e3af8aea813b01cc3b992cf214a1b5437680ef056e02741ae83590afe081c1c382d705ca1cfc8b78935127624fc47a8db30f863ff40af82b92c2628dc527820115150ae65468a51040228e20afc0310e12057a0e2c1710da5027696780ef013906c65c7866a82ef274477c409d813a2f9a080c5f5039e0b1c7388cc880874b3c852877301de06c415b8031214a1dcc36a897500e6554439f893318262f9c09b81c5048207fc10380d1008602543089613280a50a454e409595362ad47558ac880e701cc4ba8095079a0fd400691b30ed604fc0bb857b092a047415a81010062000c03e8be703d6048c07280f303c2050c0a48fc1063222143268c7b0aca168c25281788203003415a80f30af604741fa813f079a040405442b581da0ae20bbc0d50286047c0bb80310ae208c408e800300fa039432784af1d56412c7b085f51ba2233c63d82fb03c2076c37d8db311ca1ef43a54231847202220bbc13f015210443ae857b023a000c627896112ce31ec3e18d0701e652fc1c48be70b4e07fcacf415f8da627440b84095846201cc15b91b302bd022604a808882bf03542bf80311d1e03cc0f081430ee64b3c36a86ef0dda03bc1ae83590af6081c1c3800302923b0416b82b5064a3c6c2b2813f02ee3ffc442888711ee36cc3358d1d08e21bdc2ce86d302be05c42ab8178846301cc74791b304610ad6326891d1bdd05de20494e90f361bdc6818ccb0e4d048e1c382b4813b0d741ac822102a101ce4ba91b3028202740768975025a15ec03983cd07ea00343b5813f057209040a480d11ece0394050c17d0e120282039c0ed0eee035409687730daa01cc2e88e8b19b216740a4820708e20c9433588fd11ea21043e1891923b233046f78d1d0486091c2b4891480e71dcc96780730af6000c096811f0ae2048c09f86d50af604741048cd9234a05240688ec11bde246c431804302ed048e08f857b023a0354091820901ca05243278f32813b04b404e813f0af603cc08e80030f8108c6967877301de06c60d884691af502761fa8c71259e1bb404e80ef02a208c4a6442bf8af60472091c57b01da048c10485371d820344816823482a7054c5f342b9892a371215bc14112e90ad62bd8be70482054e12c81528567193c37d8b888563099c0a940df816a037a157c6171385097e209825e84ab24fc3e18d7f04a90ab60898aa91af2343a115c22b0d950a8615c87110d99088e111829f84b64e0a14ec7010aa108b6385822c844f1b2c1138078852f00f488d809285271c54a9e422d845a1b2a148c7a9194d0a163ad8cef11e237a4969854d1e95008635a80cf009e008213dc037185604a213bc3890fcd09b624c80e5103619ec0a4820726e909ae1ac835d045e05420f3c38925ae079a10ad5d90939080e2f889fc83e30fd49738bf32cce0d641ae838705ad06b679e899b01e627bc0a4415581ea4da4096413583be076c673412387ea336204cc123012b025404c8711184d048e04680770246049470641238daa02262bd8e0d0062022438792bb0f1e49648e1812306fe0e1c16c826d0762007410186d102e2) (ReplayFast.packedGroup 6 0x1400c801500ee013c09f8007110621841e7832d00621d7c096840b239a32dc445844d1afe0754079831d0d221c2404a885310d605ac1d98157054e1b34a0c9328812b19f419680d50b1e0d1c1a28211025a1d7c98a80df04a620cc3fc40078cfa006400a8077000a013c09f83cf065a0354616886d13360d140a48207000e016e045800980621d7c3848be7039a081473482a705c1001e00c801500ee001406a804f027e0cb41e78c2d068a084410c886d00621d7c0a1812d081605ac00386510405001e00c801500ee0014027813f000e00c2002c04f0032005403b80310b1e02ec0028a8b15921d7c19683cf0e72422449a893b126624fc616886d1b66304c3e18cb3204a002402d928119920b3c161840d03c203641dc87d70ff244c202dccb3006215ec02d400b83e61e9c00587ab064a24344fa872304ca1b9202dc1f3133a2ad4308852120e61e9c4f1840d206d00263af9364800f0cb492f40058176006400a807700621ce449a893311ea30b44368c13190a00143af832d079e04ec90783470ca602540588c9b0af62d52002c019002a00c403b804f01761ce449a88f5190a24fc3e1893d11d2308c4998c1312762cbc45f8db3185a163c546864f22ea056c03f857b150e001c30885f516ba054c00280090422092c80490f50cce016c0f4800115e6424438f8bb280ff193c04e40078b1e2a1c03f861119363aac5ae800720e6231c773908882b700c42c7832f066215ec03f409d80a21bf404e407f950e148464d85f51d5601fa09dcf5b00ed02762b8809d056607a205dc019009e005403b80310cfa02ec4ce8a8b0ebe0cb41e7857b156a1cec3088935126630b446a8c1319660d1c0f9852120e611843da881e8177005400c804f017615ec03b80310e7624d449988f5185a21b46098b7d22ea04ec3af832d079e1bd446a8347012a02c464d8136812b19443af87b51096025209dca8700aa2f9a070c57103c2230c09d81d8819317c43e840bf8ca2056205dc04f002a1cec4998c130afe1c240188be7026e14842528941041249cc6588ef1013e06ac9948e6900ea3cac0b840958406423202ac0310a42326c25280f92a460252027c019002a01dc018857b17ce0154027814301aa047400180bb01ca02fc09680c904ea193c15d81eb00ba168c6e888cb119e234c37b86fb11ea36cc434932919ea59a493b81830daa17c44f9405d8656079432784b700ba038464d8ed51196233c4698c7b0d0a23d46168db310d22394804966913d604d40ad40bb80ee1c248428f01168e04b4204929d0866155c2d29273029208ec10b86b6809f015426c8be703d615ec00a8031003204dc39d8935126623d44468aff182602ec64280bf009e2b2453c933d1936148429f805c817f0aec00e8019085e42148b78d8f25761c3c9cf8b15038e135c24a92dd070a0dfc2a78259029e02fc7ab404f802a04dc39d8933182600c4290801917ce005402a84d9026e15ec39d893511ea22344998aff182602ec0648c8500ee00c439d893f0f8624f44748933182624ec5978db3126a30b447a84d903d6163c8ba86111936013c53d864f16ba054c25a9009118e1b540e18773026a0f3445a404f8e7607ac49a893b165e24cc57f85f51826326c3088c2d11ea45d4252927702120c0cb61802f009d032613780c8809f174413a804f04b61b5496e87730a9e3b4c9cf425b8e7624cc57f893b1b6624d447a831b0cca14a44f940bb857600c42c7867d0e124ca48428f0119ea2d1c1fc8409253a1b542868557223614f435181570476184429085e50be21cb439781ef06d6526a04ac2671b8101565f3857b002a006403b803100aa050c06a811d0006047c05d80e50e1208248948b4680ab2f9c2bd8015006204dc39c8933182614842528209012a1ce44998c130062326c3dd80f90a4218442c78055153a193c0a98b9304762f2c6fa8a70841349cc384825b01a21a620fac61100a907a609a81d883cb0b44598853e83b317d432687ad055d070e36a88ea82f307840bc864d18be1c743cf41b984222e420d8c73b127e1f0c49e88e9126a23d45c88665067e1dba0bcc32b03c217d4326815b139e15043d941538e7624cc60985a3096a24fc3e1893d11d224d447a81c30a16076c64640bb8ae23aac257864f1ec2232c6e885f111ea1bf437d96690269027636c8cec80ff2d7425a8291118d015693880ba805f17c40424015801e02cc00a84d90032163c060857b20ea1d6c017814301ea035409f811d1fe610441e7832d00aa34e44b0895f13da03cc42b886d0bea193c328909f01ca058c03f80ad025900be060875b20ea2f9c09b809d0e7601544998b9b18261e1477285a708120964017409d81821d6c5f381eb026e1cec49a8933111a2e6c6098bfd11e21e143c08de91d3a169c4e187e1007e1eec3d588a5017212ec33f88d4807f001c22f89f0807b00f41e34015803200fc007857b01821d6c04e8143023e03d408e80d5027e104400a89b912be258c255886d0bea36cc84f85f102c2303204ec0c10eb62f9c09b873b02a624cc5cd8c1325f62f3c74e86f72aa612942578d0d2a9100fe007803f0af6047400c80f5023e2f9c0f580c1013a05e2021c043018105e60a1875b02e604b46278a2513720cac084896112ce129c42b87c30f5e4a5c2f88d7f0fa900fe060875b20ea)) (q (ReplayFast.packedGroup 6 0x24cc60988f518321c0437f80db08361dec3ee87b902b605844538a6100c6168c10e816b25a5036e39b893f0f8624f4474893511ea1c0437f878524824a7c940813480b3003c38086ff0dee013c0a0873b126a24ec499893d127e036c61688bf15fe23a43e1810514f2105c4ba8a65267a1fbc94b8d7f047604ec3518a9b094a15c426f84e31ada11ec02c4105985a23d400787010dfe04144c282b714b2056c8ba87790ef6490409ac135191906360e48980820b322411240db801e1c0437f804f028224d4499893f185a1f0c06d8a79156a105c64a91a30bfe48944ba872f21364a5c53240db926a2eb45f7893d11d2003c06d86db0e3235b44ed829c81b724f44748933182624d461688f51832003c37f867d02824af40828a75043e17fc301821d12ea296406d91750e5a058433288a11ea1041649a88f5257a24fc3e1893315fe1c0437f8417036a25d40c48c930c061cb4397929f0cca0db494081d302c204143ee41898ef2056c793404f8282003c0028aa9009e04440c2cdd5044904464c88aa50e6e186c4b68935127630643c0878911ea30b46d98e03037a1064804856914be270c8ba80dd0f5903ee6bf818514262ee2027c00515520504007804f01f629cc39b87010dfe1bdc4c88763127624f449f8db311d21f0c0c48a952b1604446b686db0db21c6c6068135217a1dfc0cb8450822324f4474893b117e36cc38086ff0dee26442b8942919f635b45248323053a09844f788d90d4628c425281e1220224dc0ec860d0efe065c8f840fb800a003c0a0804f0e021bfc37b89910cfa105c39c8935127624cc49e893f11ea36cc5f08aff11d21f0c07d8a952b1635b43ee827d0e3606d408840fb801e0014264813b141232c411d8a8501f6045a088c7010dfe15c4a148cfb1ada0c8c14e8087104a20d44a182532409013e38086ff0dee264455287370c3624d449d893d1fe623d46168db311d22a140278a7302222a547a68a4912ea297c6629175031a064636c8719026a19320c6cdef0ade4a7c71c80a7112d044637b92670c361c0437f8991050600641fc8296809f1bdc30d8ff3150a499c39b893f0f8624d461689330e021bfc4c88417191232548d180190e5a1cbc0de829d0fba060c0278a5f194e018c088825a831304ec0bdc26724a505ae86a8b2882c3180c2ff87d082b723d4616917517be3a8c90e89d282af0cb41e791451965052619593ed21c2195c3d7810903a1047e3ad873b0c4a35cc49a8933260222345cd8bfd1c521e145ef811e8277132435140bf828605cc0968cc3253608fc9658109017d04e64e187dd0f5a329c2408d74826f106418e88b5031e09941f7412b83ee094208fc7b9007e062208bca49198a476206dc737126a23d4616917512662e6c5d687010dfe355c714829d0fc21f7426680db01a6064207dc3f50a2e3f0c92982bb1fb1037e791925281b31f74066ca13194e1c8a04ec7dd194e2dba04acac9214e1a8c13080d0809f329c3d692811a1d006657d8226800f270c06987aa800b0064002804f01ea001c04a8499019e1b9c7d48c030346206c10386cd0dee4aec388878f034e0b6404e812d06fa0e1408b814e813b206c0a48325019e03940a1832b04da091c13f8839106e31b46168aff123645cc7bd853f06d21ca204ac57b009e0014003809d01ca1b9c04a811e813b1b9c0664095823a000c65588cf117e36c423886750cf60f6c078404f8032001c03b8777000a013c04a8499019e1b9c601881b0346081c36687390dee4aec49a893b127e069c6168db317c21f0c5be8cb3151a29141928d1d1bd609fc2b48245048e03dc7984095809e00640038077000a036439c89331826037c2bd8739126a30b45be893f0f8624cc609886d006203ec1e7875f1966016c05d9089040e415c60180f108e209d404a8a9d152e18442909073013a235204ac739127e1f0c49d88bf006215c404d84e509be2adc25680950b0103ee8c78a8c81bf01dc018832d0af62a345418eab2bc9036600286e7000e03362bd80a18e121b340be80a122521aa49399061013d027632b89e2813707d4018404f800a4e6400c800700ee00c4373804f25761e3c5f38137274a10a415d86d11b1e1cec3088207079a14340ab89351c4642da027c6e71171005606680fb02710026197818c800f00140a08fa8800b00140038019002a01dc027813f01aa00c42bd8008812b078404d845480b71d7c0b08c008013039432783cf065a1d7c0a1811d11aa20844418901164e409405d85f52cd2273c00486d9194e1eb43ee89f5096e317a004c64f11aa24644808ef701361caa003c015009e001409f80d5003201dc003883910c2220c46580090ca6194402d857b1b5a025410b903723b2102411d84351cd10256001811d0cfa022c31a405b827e01dc1e780bb0cfa050c09691cd2646384c0ac8109057d00260028019002a01dc027813f000e220c4718839079e035404a857b013a214c435805b0012052481b91d9081208ec734817b17460e12004c7090af601dc196826118aa002493986af060244a4369405b8cfa04fc1968207042e016c0a4409d827e0f3c05d857b0006409433e832d01aa050c4cd83450292022c1038219013a1c24004927318aa21bc35788f708da1344095853d0fb902ee206912e813b050c2b889cf023e0f6405680f2812b) (q (ReplayFast.packedGroup 6 0x2aac6bc96130ed62bec46a936d146207f40804055810a018c0028a8500061cdc49980310ebe1bd4609893b165e24d44c88aa50c22148464d8055155635e49388b63096a2354463833b052101560188c9b01f21484252805500fa2504622846f05ca030c3b5835c810b000c0188005011602140018031000a17bc018899114e62a142f8873708160ccc3af8935127624cc100886d117e2bfc6098aab1c261c2411d9273094a1484552818102764bb4ac58a95054e137c37a83b30776411c1e889fc810b000c0188005010a022e2f78aa8810b0214043c10f000502160028a730e6e24cc609808518e21b541fa92cf12ea001400180310be217d439b893f0f8624cc57f893b165e36cc49a88f5132210a495d833d011e4c943cd8013081214f40da808715560ab4168858d19d6073a043c3f51d86494c0ff819b2235021663886ef07ea4b3c002800300622a943088d231462582407482d5046608d2031c003000a0fd4217801b03e1018619980bb239a0ed40b18158809f1cec4998b9b0bde013a02fc1df07a6113a027cc8914e500f67938c9314b100665b48aeb01720432001c1411f52013c00281130bde018c001804f000a044c0a0800f12ea03d4059813f02ce104479e80b713de03ca001c04f0032039406a864f00be001408981430282003c08e80031ba225d425b80f50c06018447b9669007a258c4b289671b6623a43e180850836106409c408580c231ec5b485ff11ee02140ed8d6d020e114c38f84fa810b284c14d8452807b25b47ce8138803305047d4804f001e00640a080dc8033013c00281130bde018c04e896110ae013c15b80d5000a044c0a08019197e03d4007813f082206b405b401980c602744b387c312c231ec431885712be013c15b80f501aa0014089800f023a180c5b485ff22ce03e400c803d02e61044042813e807b3e9c0d380f910da03d40a1803d010a04fc84f961520ca425432887b0810b1c2c0ba8e33012500f607a8143025a0cac965929701090066027800f00321024208803d027d0066027800502260adc33e8063013a259c3e1896101ea0354007808b063a11341e683cf027e499c14b801880c7013c0a0800f01ba013c00786150006021c04e89670f86257c436896110ae0adc07a80d5000a044c0a08cbf1afe04fc031832d079e427c0aa9297068a0ecc0698bd280bf05047d4805e813b017c0278141001e021c06e8782810f013c007814108220272031c0f5027e3cf407989ef02cd017e02780d5000a050400786f70df21bfc38082b700be021c4b080630812104409f80950079018e0078141009e037407a80050226022c2f7804f01ea05040078063197e02da045c86318da039408e8c9122ce129405f86a304760e7c0454087801e050402780dd00be021a06ec75d013b32fc09f4087809e003c37b80050226021c2048411027e17bc01e40958bde044a01ed26700320fe401e40878f0a003a031c005009e044c0a18141197e04fc0d6885716d5017e07a86ff0c2a1de43bf8cbf027e0f3c0c39048809f05047d4804f0282003c0028763056e1ce449a893b1266306447a8c2d1b662e6c642809501ba017c5648a650c06018c61587891c063e74397841b0bfe15a44e18087139e3dec509820f106a0f8426e40638e7224d46168603127e1f0c49d8db30c3e1884031872f0efa4a5c4e9831d125e099457240638c42187c301893f0f8624cc5cd893b1b6656bc2ff909b14260b2c1f0864880bf1d8c002800f009e0adc0a0809501ba1ce449a88f5190a24cc5cd893b1b66306480480630e7224ec6d99009126a23d4642893f0f8624cc5cd8c2d0c3e188404e86210c3e1ce449d8db312662e6c6d5893511ea321449f87c3165e299cb3e8b9300be04dc4e940dd9baa1ce44998b9b1552089408840d9897235d204ac005001e013c15b8739126a23d464289331736050482f905b0df22b240ad875d197e2a32027c1411f52013a02cc6e70d9a1b2c4ae94b11805013e5df804f00b2061400740638f12380c301841b083215a406c404f801e0164027814100c602544ce8ab528b225b43c0878912ea1cbc204841914ca1cec6958603126a306407c8c2d070a098452781271c0502560a0800f0e6e30644ba80950e6e24ec6d99009126a2eb45f780dd0f12180c20d841901b1037639b893b1b66402449a8bad17de24fc3e18c2d0c423c9c04ec15b01ba1df4509940a80c7003c39d8935127624fc60c8bad1b661f0c0318a7928b24bda031c141001e25d403180958c3e15a47014063a0122fbc03187890c06106c20c809c80c718848a18f27082e03ea02cc04f0282003c37b80590e6e24f449f88e90f8625d404a8063133a299406d8ff3151604140b0832307c21154179951a820b1c0437f80a70fba1dec0ed8ddf1ad9036e30a822480c71cdc49e88e9126a30b447a80630db61c646b6829d13b600a60148025004e4bcc4c040638e6e24ec5f0893511ea306438086ff0dee4af4082860301b6106c3bd87dd02b605840318e0b14ba37c409d856b1481041639b8935127e1f0c310877f053a041419193551631041647a92bd13b5025637b89750e6e24cc609867d020a2ad4a2c921f1fe61294686809509b2047c04941058e6e24d45d68bef127a23a438086ff0312041436d8190820b1cdc49e88e9126a2eb45f781890c06) (ReplayFast.packedGroup 6 0x4ac28041001a00ba020c0050002014c4998b9b126a26a401785ef0062056c007403b94be2aa457b8aae806f024c72f82bb02ee08f2006c73b126a30b45ee806f001a1cc401b400d800a003439d40378ca619443048040805f00042da402b800a18bc5ff81b71c5d006e1f681952111005603287d1113e1ea424181b8801b24d46ab80050e6e24d45ee915d0c162bac19881d32bd22e42005c0050e7624cc6098b9b1bd20a02004c22d045613446868092800b000401b40038a6205c2000c07d000600c42f7800d000a000c03b873b126a30b402c8b7b127e1f0c49e88e9127622fc6d9802f0002196c018876315560024373808121120d1406582071806415c00a8a850ebe4094870801b042a13e427a86b526ca2924a9d83251ef6115400581d5015e01740a6401b95d2123437b805115290056000905718061b9c001842f0076005472f809725b900560638385263249b2004c02f000a2aac006800300ee1cec49a8c2d00b22dec49f87c3127a23a4611893318262bfc49d88bf1b6600040188a730a7e1b9c0409089068a14941039057003607cc6018655002a28c4038802b0012102c1508a8480e317d4041400994e600c4552802b1ce610243cd86f72576014408c8a9509d213d4004401b80b22bac0008005000600c40068077005e1cec49a893b1b662cbc49e88e900b230b45bd8a7315561b9c45f875f150a020471182071806415c04286f70d9601c4a5885310d6a4e7c1e384090035021634480512b121ad454a40838c222d74930907301ad0206872800080b3000c39d8933182624ec597802f006217bc02c405d823608ca02cc003001a01dc196832b0e6200040188005155629cc542842f0dce0a8402c8aa50466326c07c82f5070a0dfc0a78287051e415a02cd25301d6421400986f7196a496202bc32f065a1cc45ae82f10fc203dc34688311f4a04aa017c003006217bc01740558e7624cc57f893b1b6624d45d6831b1c822dba024c52d15ca0f84754402f805e00040068003000a1b9c384817d215252c46d08058802b078400a88c30f5e1eac3f080850ad21932017c003000a264439d8933182600040188aa50c22026c2d18a95094a1a9c8dd40098c7217142e04001800601540438003006217d40028003001a01dc000802f0e7624d449d8db3165e24cc609893d11d22aa401888f5117e26445558c2d22ea01fc0048aa518460124397808f00ba1eb402b81a7257649e484280911ce60f3458a939f1c46052c66281212821017628f9009273e1bdc0484057885e1f244fa936f0476451c1c280f9023628c40a781e1027a09d40264049926a24ec6d98b2f1266304c49e88e9155200c447a88bf13222aac616917500fe00245528d79127e1f0c4468d57013223549b283310092069c04080830c2e076c95d81b1216202443e883cd0f52113c22d89f0809324d46ab85f1127e1f0c49d8b2f126a22343e887ad101e1ea44fa816526de317c259845f14261f7402b8dfe801330b447a8aa922ea2aac6bc89910062184464d85210bea054c07c84b526de402411d87d5001237d4047402f810e00140008aa9000a0034001873b1266304c49d8be1006200bc93984a50a4208e4552402f8476098408b4001801a000c00280770062063401785ef0e7624d45398aa91af22aac19585f511aa1cec49e88e9126a23d449d8db3117e2cbc616809d00fe24cc57f832b0a7e24fc3e195b90bc21f440bc88a10002012402e8083198207a438e871f01b22e5202ec7ad127a23a449d8db3139e27d4394864d088e112412a40498e7624cc609805d0a4100be01885ef005d01060fc81a9069100be384873b127a23a44998c1312762f846d9818d00ee00c45398aa9065600bc3af8a8500822a945958049081239a48ad935280931c245958181184d010638480310c22148425292730d3208ec08b80410d5e104c54a84ab050500be03b832b0cfa1cec49f87c312662bfc49a886d006223546ab8651005e0254542402f806201dc39d893315fe304c49a8c2d0656483c0178aa50e1224ec5f08b2b016617d402440b38b4a04ec11d811680931cec4998aff182624f44748935185a0cac907802f154a24fc3e1893b117e562c54a85f10656483c3e887d501c227ec3e58049016a02c4204890f1e0208ec9fa80ae80930cac1518c7500921984272402fa4ee17d4017409d84320f846b340999af24d945424095879e102c0308e12811f35e492f8a84810b184c157400d801a01f600180558062001404a401ba90a2aaa006c0030062001402a80850dce25d411882331b5a01f4045926d003620fc078808f092e0034852408fa6be404423782bd018e1b343c7838480370fd400d8f1a81173db4117803b018501f6118870900fa05f493c83f50ab23ac431e4089870e40ea042c003006217bc002800300aa1b9c0318031132229cc5558737127624cc49e8db3117e2bfc4748085011220fc54295151c26592c11786b51806562c54a847109be1a14028408987ea09e2042c005000601543738063155629cc39b893318262bfc4c88031154a14845ae84b5141609cc54240638e1205f420e86cd013e49cc8df94b101be44a202ac003006200140458003006217bc00280030e6e24fc3e1893b1b6624cc49a8031010a018c542875f0be217d44ba833d0dea015411c80990112)))) (q (q (ReplayFast.packedGroup 6 0x1e40218087005201bc39b83cf065a422449a893b126624fc06b8c2d10da22fc60987c31bca45cc02d80bb040e19ec23884990106064411b84e116ba02c40998b5880f30004026c0951c19010e0988000804b10bc018857f17ce421472f8d8f0e1e04ec0ce817100f1008e0bf896d0356270a000c001003702f40d280988003003c000801b02c6072200dc00f0002006c39b893512662f746168b9b01e6009409286070c4205fc0ea401b94ce37840574001801e000401081c7001e0004010873b12662e6c0f581e90c36010c0bc40018002003c2bd873b127624cc49e893f1b662e6c61187c3294e008c00d8169030e023c0c4817f1bd63474301939b139d006e13a873b12662e6c49e8c23294e363400d8a5f0c0a063427589ff015d006e0a7873b127a308ca538933173624ec597893517ba037c07986f9015e056436e840906fa08ec344868f0e62006c0bf89de80471cec49e8c23294e24cc5cd893b1b66003c0118097010e05a40c3808f012206240bf818d1f32180c3ee85ff0f8e2cd402640239b1a592439d893d1846529c057815903761cec49a8bdd12662e6c0bf81d88003003c0008021034a071a010c1b3001d0006010812f001e15ec05380a3012e021c0c3808f007e1cec0578001127617fc20c841b0c3e36cc5f089c30fba180c7f88022814f076c0c2402186c20034007827503ca029c01081b3038f1cec4998b9b03d61cec4998b9b03d2076c68240a78e7624cc5cd800f038e029c0f5d05b1a0a2982053c73b12662e6c49a8bdd01e607a40d581eb03de2684a2b80a713cd07be39d8933173600ac0bf848a83d72a7437c8d0483d31cec49a8bdd01e624cc5cd89950c0e05fc0c481d483cb003c39c8933173615ec9a38409013a061c0edc60120bd008e01183210f590766079860703ab04344e186050f59074e31485fb19cd01662958ae4804f1b7c39182c900b10096012802718ea26120e7c0f30c12182c3d641cd8062021c05189f50be21eb203cc24f00f107260578086836704840d941c7824201bc04392710105070e0378163266506f60678e60837317bc04741b78026132c9f5413d802200c202bcbd520c64a742e2813c802b003400a8098800b001402b4061800a018201ec00500790066002801882af00140ab4149800a052201ac00500690006000827a8023000400841b3800206ca0dac00517fd02f600080bc814f001405340a5800202920d8c00129dd00e6000803880d7000403540678002019a0d6c001084106ae002862c8353000485541a3800227220cfc0050ec9066e000896a8333001437a4191800256820c6c0051cf506260028ea2830f00049034181800a38a20bfc00517bd05e600284f282eb0004889416b8002067a0b4c00103310596000903e82c7000476b4161800a43820adc0011efd05660028d7282ab0004796414d80023fd20a5c0011ef90506002950c827b00040bf413b80020efa09cc0012add04de0008faa826b0004b3b4129800252aa093c0010551049600095a682430004a2d40538002014a08dc00102d104660029482822f0004a4b41118002401a086c0052439041e002936480d300040344105800a4d22080c001221903ee0028bfc81ef001435040f3800a440a072c00515d503860028eb281bf001457a40dd800a273206cc0051099035e00288d481ab001475240d3800a38aa068c005189d02fe0028c92816f001464a40b3800a30ba057c005173d028e00089a8813f00143c0409d800a1e0a04dc00114fd02660008128812f0004535409580020492048c0011479023e0008aae810f0004569408580022b6a041c001154101be0008aba80bb00045664059800a1da201fc00114a900a60008a90801b00040068acd002b17cc02e400d800200a401f80310b320004002803f00ee00c4014800d0b1e193c39c8935127624cc49e88f51b6622fc5978c1311d23214b34807f0af60ea42fa85210c2212d446a81530662402400a403f800200a4859803f00de2b4a01fc005000200a439c893511ea32144998b9b12762cbc859800f001a193c3818ea3007e59dc615857b28b500fe0028bdd22ba181c17c4029800200a401f8059006100a6002803f00ee2bdc01440818002169421980668053000401f80770052020400087391266304c57f803115761484252807081030494b0d402980021ce449a88f5185a00a44998c13007e01dc018800d0b1e295438480811ff615ec0008933182619f455d8521063614a425281ef0d3213640684081800201dc384914900621b540be86cd0a1a0204610809f0d3604ec06840818002001444688f5157618442908d570bca17d48328ca713f638643d4407d800212943848933182624d44368077157644a436985a3054e183c734840900fa154c548407d800a0cb45c14071800249cc11d826100ce4a0c53f403f80020014020803f15b62bdc567403f801a03042f98001001a26a456687391baa18a430a8935127624cc49e86f70e0222346d98b9b182623a403e8071000219f426c8f4d1d1229fc55d8be5007d01f600080050c2a028ca55407185062a8201fc005179e185401f852080df001457b4065845a2c8202ec0c1001900fe01f828480b317cc5664041801a030400091e6801b000400680bc807718040894037800a3b7a017c3cd006d003600280010076) (ReplayFast.packedGroup 6 0x20c39c8933182608e40378027006750a401f4027800209849f18c45086e03e49e09356804b0014000808d0eee19f40e5803f0e7224ec49f8db30f8604e41928def27221514207840d1229008e2048bce80170024014873912662e6c0428ff301b60482004c131034a1cec00485f7004500260d280270002009400686d5083a002c0d2873b127e1f0c4998b9b1832003c0048f73028200dc06a80d1044a0a7455289950065002611280090dee0442021c06300010106091800080472644011403d972e3ff2005c00d004a002c01dc00100621a9c38481c11d6a46fc34c8145098e130c0e2400b8be6003401280cf044a1cec49a8933175a2f745cd8c5900761b548b58183242e002a01dc001001a009435386770452024a01bc14d10e9002e0068025019e002c549402d812a586a013c73b126a2f747dd400b950a2a1c082800a804b069439c893517ba51ac36b8fba80472ac44fb8a84803300046f28e2c802f12d44f1899713a9005639e89351266035c57f8c1303a100360068031003206e400c8015001a00a40488169010e1cfc49f87c3127a23a44998c1315fe24ec45f8db3014600c40118017013604dc0d880ff089e017c1e890c9039a01440414017800200c4012803f070e005a012c0a30419008e00c800d0052021c018805d0046026c19982008047003400c8095010e00c40118e0d0149008e00c800d0052005404880870e7e00c402e85f10c9e163c4998c13127636cc05184d9009a01bc64d86110a4217d45ae84b520ba066407e81530f52033200ac00d006200640518087012a005401180830e7e24ec499893d1b6622fc60988e900a23aac37b806f1bca2442011c031003e06e200ac019010e028c006803100ba1cdc49a893b126624f447a8db3117e2cbc4748015010615c46fd807e802b304c01881b9000200c40768e8b02360e2400a94bf136a01bc0ff959f1935007e000849901da371200cc131001900561558000801b0054006808502be00a200ac00d0052021439c893317363fcc1128120801b17cc007800d044a1ce44998b9b0df20442006ca8d07aa039a002c33d00030014000813d0151000600f80150cb60014006811d0eee03d40a18099000219f409681731866270442b8863068649dc441888117ba2e6c06f80f3035605fc00c401f802a1ddc0068005003e059c05e8001018206f42bf906117ce4e0c15d944f0cde4bac01686d0803f0004002811d01ea050c04c86a918aa1bdc00f813f004a044c03888cb18f62f744b081cf0045009600280010d52315437b801f027e09845718e25070a03e408e81d70181007e00280f50132062cb2140198dba0654673400d800a02642bd803a801705fc0054005800a1ce4499893f17361f0c0068a410032007c5308025000a007c530807714da1ce44998b9b02fe025c4c08a5f0c1604140054025800a01dc0218a6c803f001404b857b14be17dc1124019800a01dc53680971c12370caab877f1f490036002807714da1ce44998b9b127636cc49a8bdd00820034530803d000a01dc53681ab012e260400091ff0dee3b240138cef0182297c30489fe801b0004002807700821aa4536873912662e6c0bf893f0f86025c4c0800d1bc23b24ada91050dee54f40ee8dbf27be069c0ea400d800a01dc536800123fe00949d04005800a0164037873b12662e6c00c809b016e0014022808f00b201bc39d8935185a006404d832b203224cc57f92770146003432d80010cfa012402a4019800a0114047805b06c20014022808f00b201bc39d893318262e6c49d8be11b66028c00680010cfa06040d5817f006e1f844e187ff106201c401f83251f8e01cc00f804700321eb4296856d1bdd006639d8933173606046098935185a0f841099173003101ce000800d000a0164037873b1266304c5cd803700e205fc0c081ab0fc21f2c1d28083023e012c353812f029e09a40494071a3fe09845718e25094a44aa02dc10f01090166112800503720116002857b00de003400080cf0e7224cc5cd8aff008a0164042809b24ee0cac49d8db30cfa028403e86d500e20c6c720813880b3026c3bb8121017d0116002800d0002033c39c8933173615ec0378045010a1c2403e90610d45011601b804380e6030201bc001005204a472d8daa805b04ec0b84025a3fe2b8c7128fa0802305fc0e940058be600c40078739126a2f741f28c2d032624fc3e18933173605fc01b81d88003000409e80050002011401880430146021c04d8737065624d44998aff182614fc008806f16ba0a640a487e08023010c000804500220f3c003802880230014021809b000201141959089000a010c04d808700020114195873712662bfc29f893502c221b461680a3000e00a40d8810102ae02d4126802c800f025402b4005800200c40088001008a00c4006865b004a010c0518087011e1cdc49a893b12662eb46d98c131bca01e40378b5d0bf200141e683cf07c200a4217806b1cbe1bdc95d807b034e045c02c8b6e800b010c0008045010e1cdc49a8bad0062009404780790bf201bc4998c1316ba003449f87c312762cbc6d98c2d0146196c1b08777000e00a4217806b0dee4aec0d38b6f00921cc445a8004800f00040228737127e1f0c49a886d185a00c4196810700b602ec0b083470cae001a012c001008a00341b08031004a)) (q (ReplayFast.packedGroup 6 0x28c0049551011e008c0128087012a312a012c8f50c9e3bdc5a78d7501b203dc23c83350f6a1eac414825f25020152011c00d006a002c39c89331736004a002c00d004e00d40058739126a2eb400486d5004200140118087014e0204384817d011e019c0ad86cd2252032c1de828b00a1008e006803500de002c39c8933182624ec597805d0136028c32782d101b20cd419b8d5113c60972002c00b006a1ce4006802100121b5402e80050c9e021c38482a4800b002c01a8739001a5544047805d0db61b6449a8bad1266026c051812f01ee036419a85f9000900864998b9b006a004e04d8c890109003601a800b0e7224cc5cd809b0062021405f8121006a002c39c8933173600c40428163015e021c04e86f7127e1f0c02e8e892aa20092005c0350012008400580e3001a1ce449d8db3027202940c3808d0025003601a80210016003404785ef004200d40058089010e035c0418739127636cc497827506c200c4112808500de00ac245400d806a033c00f803f2852020a005c029006a002400680a5010a011c006807b00ea00a402f80b5001607fc031400d806a01740108361025e00c4042822500de014c49d893301f636cc5f08b2f173605fc0c087e10f9620c4006803f02720c9409a8fc72852012a006c029001209d4006802304c2023469781b710e1008e0108361006a061c043936f2c2607b41284021805200d40048021014a0214011804780de014c3128933036a304c1384023806a002401080a5010a00a47e6873912662e6c0114021808e0024014822500b200d40188020808f00d4051800900ba011c0478049014a021439c862912662e6c0bf81e30fba17e46534075806a06e2024c035008e023c02e80a3025e00c40428049007e1ce4192893b12662f845cd817f044a01bc07d81810fc21f743e58ca72a2611fc33195cc809300d40188085008e023c02e8361014609d4112806f00a624ec4998b2f173603ec0c0817f0fc21f744188ca72a26055432e80ad01b2061c043812b26dd011e0048029006a017c05a80bb0092011c06080a5010a002c0318ec10e72068c03d89330dee05bc037401380ea45ac1f58fa71d5a004a053c7091171029621780a5257601aa032c49b00ed015e13780a124a500460f18010806b17cc01a404f804e035201ac04f034a00d411295190062003c39b80e1037e24ec49983cd032e36cc5cd80df0156434a027c1a50012013c112951900ae4c2c018800f0daa14b436f873b00ca24cc0d38b9b037e4d2c0d58786806b00c400781a500ae51ac98582252a321ce4499861b1736034c0df803481171b5ca3540578be6013c014800900ae0166049803b04ce016410283bd06f9015e004804f011a015c0d2808b012a029c00790d30e6e24d449d893311ea36cc5cd803d01520384a8c81970157186c068930d08360f9c5f840a98daa0192046c42d0149022e0bd807a80af013c014800900fe023469782610e6e1024217842d1266003c0098b9b013a1bdc35184cb001a0452027c5f300ae06940278031001e1cec499814b1736105c08c40578be6002404a804f014e015c045800f034a434c0548737127636cc06240a9809e06940148009012a029c02b80e3011602ac03a8491092e3b3c0ae80f1238a02a405840c58c02417c68e40ab809e002404a80a700ae1b540778092814f10bc1738d87014a4d9a045c00901d2029c0718033079a038436a867b092200340584057834a022a027c0950012013c02b800e809f02ac2bd804f044902ae06280f3001200a407680ab01e103162bd80f30012009c06f803301ae03141e6809901c21b5433d94b109224b7405840f38be615ec018808b8c02049a000c08b00010226044800081df3c8c00040ed83ce0002074d6510001039e135800081c709dc000406d80da000206fd42300010016002828c81b7127c00040d79272000206ad03b0001033e64b800081934d1400040c58fce000205ece8b000102ee7478000816b52fc00040b181c60002054d3a30001029e7b68000814b470c00040a196ee000204ccdc70001025ea648000811b3114000407fa7c6000203ed035000101ee66e800080f300141f74077a5b20002039d1a5000101c68aa800080d346040004063936a0002030c0ef0001017e076800080b703a4000405986ae000202ac005043501461af8000809b0d64000404987e20002023c3f3000101161a78000807708a40004033845e0002016c221000100a61c48000804f0e4c0004025800a023c0418aff1736021409781ad031200940b1809b01a2319c04e82cd0c6500960428b9b0312023c0418c13025e0d84112806f024201a431980fb261a051a006c00104420682005c241000100260048029014600340058031004a009c037802d01061cfc499893f15fe304c3e180330136031408081b119d24c8c11d8091021600ec01f8325239a090c0c783d10fba032201dc0010d5210741178293126205b2019c0050002020c044808d006500de041854d007e0c94048819b20ba011c80a81ed21e63622016c00d004a00ec0054025801600c400480290146003433e805d004a026c1998739126a24ec499893f10da36cc57f8c130f86009c03780e50332194408081b1264608ec030810924e60f4c4fd87af094a329c90c86270b45009e006802d00150096002808d004a) (q (ReplayFast.packedGroup 5 0x5fc08681891386114c19189da801b028c0c390090c060332003c009000e00340058085000e004c2bd816300de4ccc06040078016017400f8031010e193c00280910e7224cc609893b165e2f8449a88f5014600242f88007004201bc01f85210bea326c82e8b5d096a039405c81ae804300c400280910012001c0378041002d007e39c8933173602140c3809f0af6048200bd26101350046204807f02c5002e098800a801b00c4053870917ce06a4780932708660922005c5f3001a00140d280090016054400f80e1079a024c254804c80170024005808b005e0382006c1a50e6e24d447a803d12662e6c00b800d0bee03842fe83e700222ac200bc0090016005c049401f834a022a00bc02d053d004e004857b000a2f9c15d8267056205dc9c1804525d500362fb8b8c801704c439b8935126624f449f88f5173623a43e18c85000a05d400781e10312067c059817f05a5001601a80090016026c0028021002e004c0378029127624cc6d98be11736304c8e38085001a021c027803f027237bc2a2801f1aa22454021916b0dd2413402d8207012d007e00f85710105003600980291266304c49d8be11b6600d403780170042002c04d80a3025e24bc006803f0272095c0124013802e008400280350016002439c893b126636cc5cd8023009e04e437b801280470024002800b00ae0036002802700e20032010c005006a002c00486d5004600a401080870086017c5f380db019100a601a8052804300d4010806f0daa003401f80170016026c051812f127624cc12b83c117c2304c37e80258df634cc02587c71aa21f72011c0350042005c00581c30109008636a800d002e001400580090af61ce4010804300ad005e01a800b00620894037805312662e6c014400d800a00d401980cf0cf60264047847101962f1a002c035000a00fc0058739127e1f0c04d8933127636cc01181391bde15145cd83250dee00940378029001a4e443bb8413082a2452006c03500161ce449a88f512662e6c49f87c3000a00fc011893b1b6637bc09c86f70a8a00940378b2f00ba026c0518247169e003406e8c5b0416105419b80168053026c05b8084804b00d41928009004a004e009809520c500364a38d750a460032012c09b006202140b19355017d008e01a8005007e002c39c893f0f8624ec597805d01361b6436d800d0812058c03380870c9e05ac6a5400d806a0c940518009074a3e940c78078800b00d400681b9006a008c0378005001a009c39c893d11d224ec6d980a3001201cc05e80770072020c28f86110bea2e2a011c00504ea00d40058739127e1f0c49d8b2f1b6624cc49a805d0136) (ReplayFast.packedGroup 4 0x1b0006003c0038009000200c4002800d0466019c217929d008607ec37480c300ee039a001c00f000e00240008be70076029c374800b22d500060088087000a024400987371266304c57f893b165e24d400780310146001c0048de5000601bc82e8b5d0002026c08192432372005425a80f7066a26ec3d589f50d11000601882330001000e00380111bca004c00280090006015c929806900fa0a3c0504013800a00440488009001e00c4003857b00de1cfc4998c13002e00640328012800310bc000926d00d60e1495d806d018d004e2178e5f17cd0046098800f800e00140078013002200340b240118026003c04280070e7a24ec4998be11736304c002808906c219f400483a5001a0044037811f19de136401b4013801e0214043801302c602ba009c00f030e021400380030e7e24cc5cd8121013d003e0078739000a24f461194a711d224cc5cd817f020a04340c482d303be0752008c09304ce0282006c009000a494c2bd80030446054403e4003800a00242bd80030dd2494c03b807d01420dd472f400b80c2025a001c22524a603ac00e80ef00064b72003c00b000e023c087800b010a001c047800501221cec4998b9b02fe002449f87c3127636cc02e80a302d217bc0c4810d0fba00340098163002200fc0178fc08027))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h48 h52 h56 h58 h59 h64 h105 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3988,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u96 96),(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨(R u7 Z295 7),Z3614,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z975 u28 28) u52 52),Z4076,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1710,Z2607⟩,⟨⟨Z481,Z3786,Z481,Z481⟩,(R u71 Z1139 71),Z1846,(R u56 Z2815 56)⟩,⟨⟨(R Z632 u69 69),Z3907,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R u121 (R u105 Z2100 105) 121),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z35,Z3486,Z35,Z35⟩,⟨Z873,Z4012,Z873,Z873⟩,Z1549,(R u48 Z2392 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3642,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z4111,Z1001,Z1001⟩,Z1743,(R Z2645 u123 123)⟩,⟨⟨Z516,Z3831,Z516,Z516⟩,(R u56 Z1176 56),(R u6 Z1915 6),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3927,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1426 u96 96),Z2188,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3515,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z4032,Z902,Z902⟩,(R Z1585 u96 96),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3710,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4134,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1774,(R Z2699 u120 120)⟩,⟨⟨Z557,Z3865,Z557,Z557⟩,Z1277,(R u7 Z1965 7),Z3095⟩,⟨⟨(R u71 Z717 71),Z3948,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R Z2221 u123 123),Z3337⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3574,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z933,Z4053,Z933,Z933⟩,(R u1 Z1656 1),Z2551⟩,⟨⟨Z446,Z3758,Z446,Z446⟩,(R u70 Z1099 70),(R (R Z1823 u44 44) u52 52),Z2770⟩,⟨⟨Z596,Z3883,Z596,Z596⟩,Z1322,(R u71 Z2004 71),(R Z3129 u53 53)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3968,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1492 32),(R u46 Z2279 46),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3436,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3994,Z847,Z847⟩,Z1534,(R u46 Z2346 46)⟩,⟨⟨(R u71 Z301 71),Z3618,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z980,Z4081,Z980,Z980⟩,Z1720,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z490,Z3792,Z490,Z490⟩,(R u71 Z1148 71),Z1850,(R u117 Z2843 117)⟩,⟨⟨(R u6 Z641 6),Z3911,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1404,(R u121 (R u105 Z2107 105) 121),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3495,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z4016,Z880,Z880⟩,Z1560,Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3652,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1006,Z4116,Z1006,Z1006⟩,Z1749,Z2677⟩,⟨⟨Z524,Z3837,Z524,Z524⟩,(R (R Z1213 u96 96) u120 120),(R u46 (R u6 Z1923 6) 46),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3935,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1437,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3318⟩⟩,⟨⟨⟨Z162,Z3522,Z162,Z162⟩,⟨Z909,Z4037,Z909,Z909⟩,(R u32 Z1601 32),(R u48 Z2444 48)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3716,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u6 Z1071 6),Z4147,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1780,(R u117 Z2742 117)⟩,⟨⟨Z569,Z3870,Z569,Z569⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1976 7),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3952,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1479 u89 89) u125 125),Z2257,Z3352⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3579,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z942,Z4060,Z942,Z942⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,Z1110,Z1828,(R u117 Z2785 117)⟩,⟨⟨(R Z604 u5 5),Z3895,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1339,(R u56 (R u48 Z2019 48) 56),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3976,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1497 32),(R u105 Z2315 105),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3998,Z854,Z854⟩,(R u32 Z1538 32),(R u48 Z2383 48)⟩,⟨⟨(R u71 Z309 71),Z3625,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z987,Z4088,Z987,Z987⟩,Z1725,Z2626⟩,⟨⟨Z500,Z3823,Z500,Z500⟩,(R u71 Z1155 71),(R u117 Z1881 117),(R u117 Z2847 117)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3917,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1411,(R u46 Z2135 46),Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3501,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z4021,Z889,Z889⟩,Z1575,Z2420⟩,⟨⟨(R u1 Z370 1),Z3658,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1037 117),Z4122,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1757,Z2687⟩,⟨⟨Z528,Z3854,Z528,Z528⟩,(R u57 Z1226 57),(R u70 Z1938 70),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z697 7),Z3940,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1449,(R u105 Z2198 105),Z3323⟩⟩,⟨⟨⟨Z188,Z3543,Z188,Z188⟩,⟨Z919,Z4042,Z919,Z919⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2496 57)⟩,⟨⟨Z428,Z3722,Z428,Z428⟩,⟨(R u6 Z1077 6),Z4155,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1794,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z577,Z3874,Z577,Z577⟩,Z1307,(R u71 Z1991 71),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3958,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1483 32),Z2264,Z3372⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3594,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z949,Z4065,Z949,Z949⟩,Z1693,Z2583⟩,⟨⟨Z468,Z3773,Z468,Z468⟩,(R u7 Z1120 7),Z1835,Z2796⟩,⟨⟨Z616,Z3899,Z616,Z616⟩,(R (R Z1347 u28 28) u59 59),(R u56 (R u48 Z2028 48) 56),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z800 1),Z3980,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,(R u48 (R u46 Z2331 46) 48),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z4004,Z863,Z863⟩,(R u32 Z1543 32),(R u48 Z2387 48)⟩,⟨⟨(R u71 Z313 71),Z3633,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z4104,Z995,Z995⟩,Z1733,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z507,Z3827,Z507,Z507⟩,(R u32 Z1168 32),(R u117 Z1892 117),(R u56 Z2862 56)⟩,⟨⟨(R u70 Z661 70),Z3921,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R u105 Z2152 105),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3509,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z4026,Z897,Z897⟩,(R Z1581 u96 96),Z2427⟩,⟨⟨(R u1 Z382 1),Z3668,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1045 117),Z4129,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1768,(R Z2694 u120 120)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3861,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 Z1234 57),(R u70 Z1950 70),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3944,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1453,(R u105 Z2207 105),Z3328⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3568,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z926,Z4048,Z926,Z926⟩,(R u1 Z1644 1),(R Z2511 u53 53)⟩,⟨⟨Z437,Z3743,Z437,Z437⟩,⟨(R u70 Z1091 70),Z4166,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,(R u56 Z2765 56)⟩,⟨⟨Z583,Z3879,Z583,Z583⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1999 71),(R u57 Z3112 57)⟩,⟨⟨(R u48 Z746 48),Z3962,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1487,(R Z2271 u112 112),Z3378⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3606,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z957,Z4070,Z957,Z957⟩,Z1701,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z474,Z3780,Z474,Z474⟩,(R u7 Z1127 7),Z1841,(R u56 Z2811 56)⟩,⟨⟨Z625,Z3903,Z625,Z625⟩,Z1356,(R (R Z2063 u112 112) u120 120),Z3225⟩,⟨⟨(R u1 Z809 1),Z3984,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1517,(R u46 Z2336 46),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3991,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1530 u96 96),(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨(R u7 Z296 7),Z3615,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z976 u28 28) u52 52),Z4078,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1715,Z2610⟩,⟨⟨Z484,Z3787,Z484,Z484⟩,(R u71 Z1142 71),Z1847,Z2823⟩,⟨⟨Z633,Z3908,Z633,Z633⟩,(R Z1373 u123 123),(R u121 (R u105 Z2102 105) 121),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3488,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z4013,Z875,Z875⟩,Z1550,Z2393⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3644,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z4112,Z1002,Z1002⟩,Z1744,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z519,Z3832,Z519,Z519⟩,(R u56 (R u32 Z1178 32) 56),(R u6 Z1918 6),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3928,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1427 u96 96),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3517,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,Z4033,Z903,Z903⟩,(R u32 Z1589 32),(R Z2433 u112 112)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3712,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u6 Z1063 6),Z4137,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1775,(R u117 Z2729 117)⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,Z1286,(R u7 Z1967 7),Z3096⟩,⟨⟨(R u71 Z720 71),Z3949,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2251,Z3339⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3575,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z4054,Z935,Z935⟩,(R Z1661 u41 41),Z2560⟩,⟨⟨Z450,Z3759,Z450,Z450⟩,(R u70 Z1100 70),(R (R Z1824 u44 44) u52 52),Z2771⟩,⟨⟨Z599,Z3884,Z599,Z599⟩,Z1333,Z2005,Z3158⟩,⟨⟨Z766,Z3973,Z766,Z766⟩,(R u32 Z1493 32),(R u46 Z2280 46),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3995,Z849,Z849⟩,(R u32 Z1535 32),(R u46 Z2348 46)⟩,⟨⟨(R u71 Z302 71),Z3619,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z4083,Z981,Z981⟩,Z1721,(R Z2617 u52 52)⟩,⟨⟨Z493,Z3816,Z493,Z493⟩,(R u71 Z1150 71),Z1851,(R u117 Z2844 117)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3912,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1405,(R u121 (R u105 Z2109 105) 121),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3496,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z4017,Z882,Z882⟩,Z1571,Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3653,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4117,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1751,Z2681⟩,⟨⟨Z525,Z3839,Z525,Z525⟩,(R u57 Z1220 57),(R u6 Z1924 6),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3936,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1440,(R (R Z2195 u44 44) u59 59),Z3319⟩⟩,⟨⟨⟨Z163,Z3524,Z163,Z163⟩,⟨Z911,Z4038,Z911,Z911⟩,(R u32 (R Z1608 u28 28) 32),(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z421,Z3718,Z421,Z421⟩,⟨(R u6 Z1073 6),Z4150,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z574,Z3871,Z574,Z574⟩,(R Z1294 u58 58),(R u7 Z1977 7),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3955,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1480 u89 89) u125 125),Z2258,Z3353⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3589,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z945,Z4061,Z945,Z945⟩,(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z460,Z3763,Z460,Z460⟩,(R u7 Z1113 7),Z1831,(R u117 Z2786 117)⟩,⟨⟨Z609,Z3896,Z609,Z609⟩,(R (R Z1344 u28 28) u59 59),(R u48 Z2022 48),Z3199⟩,⟨⟨Z792,Z3977,Z792,Z792⟩,Z1499,(R u105 Z2320 105),Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z4001,Z856,Z856⟩,(R u32 Z1539 32),(R u48 Z2384 48)⟩,⟨⟨(R u71 Z310 71),Z3627,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z991,Z4089,Z991,Z991⟩,Z1727,Z2627⟩,⟨⟨Z501,Z3824,Z501,Z501⟩,(R u71 Z1156 71),(R u117 Z1884 117),Z2849⟩,⟨⟨(R u6 Z650 6),Z3918,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3257⟩⟩,⟨⟨⟨Z88,Z3503,Z88,Z88⟩,⟨Z892,Z4022,Z892,Z892⟩,Z1576,Z2422⟩,⟨⟨(R u1 Z373 1),Z3660,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1039 117),Z4123,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1758,Z2688⟩,⟨⟨Z529,Z3858,Z529,Z529⟩,(R u57 Z1229 57),(R u70 Z1941 70),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3941,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1450,(R u105 Z2200 105),Z3324⟩⟩,⟨⟨⟨Z189,Z3563,Z189,Z189⟩,⟨Z921,Z4045,Z921,Z921⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2497 57)⟩,⟨⟨Z431,Z3724,Z431,Z431⟩,⟨Z1079,Z4156,Z1079,Z1079⟩,Z1795,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z578,Z3875,Z578,Z578⟩,Z1309,(R u71 Z1993 71),(R Z3104 u122 122)⟩,⟨⟨Z735,Z3959,Z735,Z735⟩,(R u32 Z1484 32),Z2265,Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z950,Z4066,Z950,Z950⟩,Z1695,Z2586⟩,⟨⟨Z469,Z3775,Z469,Z469⟩,(R u7 Z1122 7),Z1837,Z2797⟩,⟨⟨Z618,Z3900,Z618,Z618⟩,(R Z1348 u59 59),Z2038,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3981,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,(R u48 (R u46 Z2332 46) 48),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3477,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z4009,Z866,Z866⟩,(R u32 Z1544 32),(R u48 Z2388 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3635,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z4106,Z998,Z998⟩,Z1736,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z510,Z3828,Z510,Z510⟩,(R u56 Z1170 56),(R u117 Z1895 117),(R u56 Z2863 56)⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1422 u96 96),Z2158,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3510,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z4029,Z898,Z898⟩,(R Z1582 u96 96),(R Z2429 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3670,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1048 117),Z4130,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1769,(R Z2695 u120 120)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3862,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1235 57),(R Z1952 u110 110),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3945,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1454,(R u105 Z2209 105),Z3331⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3569,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z4049,Z928,Z928⟩,(R u1 Z1647 1),Z2541⟩,⟨⟨Z440,Z3746,Z440,Z440⟩,⟨(R u70 Z1093 70),Z4167,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1803,(R u56 Z2766 56)⟩,⟨⟨Z586,Z3880,Z586,Z586⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2000 71),(R u57 Z3117 57)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3965,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1488,(R Z2272 u112 112),Z3380⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3611,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z4071,Z963,Z963⟩,Z1704,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z477,Z3782,Z477,Z477⟩,(R u7 Z1129 7),Z1842,(R u56 Z2812 56)⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,(R u121 (R u105 Z2093 105) 121),Z3226⟩,⟨⟨(R u1 Z811 1),Z3985,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R u46 Z2337 46),Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3433,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3992,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1531 u96 96),(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨(R u7 Z297 7),Z3616,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z977 u28 28) u52 52),Z4079,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1716,Z2613⟩,⟨⟨Z486,Z3789,Z486,Z486⟩,(R u71 Z1144 71),Z1848,Z2824⟩,⟨⟨(R u6 Z635 6),Z3909,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1374 u89 89) u123 123),(R u121 (R u105 Z2104 105) 121),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3489,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z4014,Z876,Z876⟩,Z1552,Z2394⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3645,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z4113,Z1003,Z1003⟩,Z1746,Z2675⟩,⟨⟨Z521,Z3833,Z521,Z521⟩,(R u56 (R u32 Z1181 32) 56),(R u46 (R u6 Z1920 6) 46),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R Z682 u110 110),Z3933,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1428,(R (R Z2192 u41 41) u44 44),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,⟨Z905,Z4034,Z905,Z905⟩,(R u32 Z1590 32),(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R u65 Z405 65),Z3713,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z4138,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1777,(R u117 Z2730 117)⟩,⟨⟨Z563,Z3867,Z563,Z563⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1968 7),Z3097⟩,⟨⟨(R u71 Z721 71),Z3950,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1476 u89 89) u125 125),Z2252,Z3341⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3577,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z4056,Z937,Z937⟩,(R u65 Z1670 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z453,Z3760,Z453,Z453⟩,(R u70 Z1102 70),(R (R Z1825 u44 44) u52 52),(R Z2778 u53 53)⟩,⟨⟨(R Z601 u5 5),Z3885,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1334,Z2011,(R u46 Z3168 46)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3974,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1494 32),(R Z2302 u41 41),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3996,Z850,Z850⟩,(R u32 Z1536 32),(R u46 Z2354 46)⟩,⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z985,Z4084,Z985,Z985⟩,Z1722,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,(R u71 Z1152 71),Z1852,(R u117 Z2845 117)⟩,⟨⟨(R u6 Z644 6),Z3915,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,(R u105 Z2112 105),Z3245⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3498,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z4018,Z884,Z884⟩,Z1572,Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3654,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4120,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1752,Z2682⟩,⟨⟨Z526,Z3840,Z526,Z526⟩,(R u57 Z1223 57),(R u46 (R u6 Z1925 6) 46),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z694 7),Z3937,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1443,(R (R Z2196 u41 41) u59 59),Z3320⟩⟩,⟨⟨⟨Z164,Z3528,Z164,Z164⟩,⟨Z913,Z4039,Z913,Z913⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z424,Z3719,Z424,Z424⟩,⟨(R u6 Z1074 6),Z4151,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1786,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z575,Z3872,Z575,Z575⟩,(R (R Z1295 u28 28) u58 58),(R u7 Z1978 7),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3956,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2259,Z3355⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3591,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z947,Z4062,Z947,Z947⟩,(R u105 (R u65 Z1681 65) 105),Z2579⟩,⟨⟨Z463,Z3764,Z463,Z463⟩,(R u7 Z1116 7),Z1833,(R u117 Z2787 117)⟩,⟨⟨Z610,Z3897,Z610,Z610⟩,(R (R Z1345 u28 28) u59 59),(R u56 Z2023 56),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3978,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,(R (R Z2326 u110 110) u125 125),Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z4002,Z858,Z858⟩,(R u32 Z1540 32),(R u48 Z2385 48)⟩,⟨⟨(R u71 Z311 71),Z3629,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z4102,Z992,Z992⟩,Z1730,Z2630⟩,⟨⟨Z503,Z3825,Z503,Z503⟩,Z1158,(R u117 Z1886 117),Z2850⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3919,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1416,(R u105 Z2145 105),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3505,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z4023,Z894,Z894⟩,Z1578,Z2424⟩,⟨⟨(R u1 Z376 1),Z3661,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4125,Z1041,Z1041⟩,Z1760,Z2689⟩,⟨⟨Z532,Z3859,Z532,Z532⟩,(R u57 Z1231 57),(R u70 Z1944 70),Z3052⟩,⟨⟨(R u7 Z701 7),Z3942,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1451,Z2201,Z3325⟩⟩,⟨⟨⟨Z190,Z3564,Z190,Z190⟩,⟨Z924,Z4046,Z924,Z924⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2502 57)⟩,⟨⟨Z433,Z3735,Z433,Z433⟩,⟨(R u70 Z1086 70),Z4157,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1796,Z2753⟩,⟨⟨Z579,Z3876,Z579,Z579⟩,Z1312,(R u71 Z1994 71),(R u57 Z3106 57)⟩,⟨⟨Z739,Z3960,Z739,Z739⟩,(R u32 Z1485 32),Z2269,Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3599,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z4067,Z951,Z951⟩,Z1696,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z471,Z3776,Z471,Z471⟩,(R u7 Z1124 7),Z1839,(R Z2805 u120 120)⟩,⟨⟨Z619,Z3901,Z619,Z619⟩,Z1353,(R (R Z2061 u112 112) u120 120),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,(R u48 (R u46 Z2333 46) 48),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3479,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z4010,Z868,Z868⟩,Z1545,(R u48 Z2389 48)⟩,⟨⟨Z315,Z3639,Z315,Z315⟩,⟨Z999,Z4107,Z999,Z999⟩,Z1741,(R Z2643 u113 113)⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,(R u56 (R u32 Z1172 32) 56),(R Z1900 u69 69),(R u56 Z2869 56)⟩,⟨⟨(R u70 Z667 70),Z3925,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1423 u96 96),(R (R Z2169 u110 110) u122 122),Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3512,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,Z4030,Z899,Z899⟩,(R Z1583 u96 96),(R Z2430 u112 112)⟩,⟨⟨(R Z391 u41 41),Z3707,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R Z1051 u69 69),Z4131,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1772,(R Z2696 u120 120)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3863,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1269,Z1958,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z709,Z3946,Z709,Z709⟩,Z1456,(R u105 Z2211 105),Z3333⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3570,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z929,Z4051,Z929,Z929⟩,(R u1 Z1650 1),Z2547⟩,⟨⟨Z442,Z3749,Z442,Z442⟩,(R u70 Z1095 70),Z1812,(R u56 Z2767 56)⟩,⟨⟨Z590,Z3881,Z590,Z590⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2002 71),(R u57 Z3118 57)⟩,⟨⟨(R u32 Z751 32),Z3966,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1490,(R Z2274 u112 112),Z3382⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3612,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z972 u28 28),Z4074,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1705,Z2594⟩,⟨⟨Z478,Z3783,Z478,Z478⟩,(R u7 Z1130 7),Z1844,(R u56 Z2813 56)⟩,⟨⟨(R Z628 u69 69),Z3905,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2096 105) 121),Z3227⟩,⟨⟨Z814,Z3986,Z814,Z814⟩,Z1526,(R u46 Z2339 46),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3434,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3993,Z845,Z845⟩,(R Z1533 u96 96),(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3617,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z979,Z4080,Z979,Z979⟩,Z1718,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z487,Z3791,Z487,Z487⟩,(R u71 Z1146 71),Z1849,(R Z2832 u53 53)⟩,⟨⟨(R u6 Z638 6),Z3910,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1403,(R u121 (R u105 Z2106 105) 121),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3491,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z4015,Z878,Z878⟩,Z1553,Z2395⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3651,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,Z1748,Z2676⟩,⟨⟨Z522,Z3835,Z522,Z522⟩,(R Z1210 u96 96),(R u6 Z1921 6),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z686,Z3934,Z686,Z686⟩,Z1429,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3317⟩⟩,⟨⟨⟨Z161,Z3521,Z161,Z161⟩,⟨Z907,Z4036,Z907,Z907⟩,(R u32 Z1595 32),(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3715,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u6 Z1069 6),Z4139,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,(R u117 Z2736 117)⟩,⟨⟨Z567,Z3868,Z567,Z567⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1971 7),Z3098⟩,⟨⟨(R u71 Z723 71),Z3951,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1477 u89 89) u125 125),Z2253,Z3351⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3578,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z939,Z4057,Z939,Z939⟩,(R u65 Z1673 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z457,Z3761,Z457,Z457⟩,(R u70 Z1103 70),Z1827,(R u117 Z2784 117)⟩,⟨⟨(R Z602 u5 5),Z3886,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R u48 Z2016 48),(R u46 Z3178 46)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3975,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1496 32),(R u105 Z2313 105),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z852,Z3997,Z852,Z852⟩,(R u32 Z1537 32),Z2382⟩,⟨⟨(R u71 Z308 71),Z3623,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z4087,Z986,Z986⟩,Z1724,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,(R u71 Z1153 71),(R (R Z1876 u5 5) u53 53),(R u117 Z2846 117)⟩,⟨⟨(R u6 Z647 6),Z3916,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,Z2117,Z3246⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3500,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z4020,Z886,Z886⟩,Z1573,Z2401⟩,⟨⟨Z368,Z3656,Z368,Z368⟩,⟨(R u117 Z1034 117),Z4121,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1754,Z2683⟩,⟨⟨Z527,Z3841,Z527,Z527⟩,(R u57 Z1225 57),(R u70 Z1935 70),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z695 7),Z3938,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1444,(R u105 Z2197 105),Z3321⟩⟩,⟨⟨⟨Z187,Z3540,Z187,Z187⟩,⟨Z916,Z4041,Z916,Z916⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2490 57)⟩,⟨⟨Z425,Z3721,Z425,Z425⟩,⟨(R u6 Z1076 6),Z4152,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z576,Z3873,Z576,Z576⟩,Z1306,(R u71 Z1988 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3957,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1482 32),Z2263,Z3359⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3593,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z948,Z4063,Z948,Z948⟩,(R u105 (R u65 Z1684 65) 105),Z2580⟩,⟨⟨Z466,Z3769,Z466,Z466⟩,(R u7 Z1118 7),Z1834,(R u117 Z2788 117)⟩,⟨⟨Z612,Z3898,Z612,Z612⟩,(R (R Z1346 u28 28) u59 59),(R u56 (R u48 Z2025 48) 56),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3979,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,(R u48 (R u46 Z2330 46) 48),Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z4003,Z860,Z860⟩,(R u32 Z1541 32),(R u48 Z2386 48)⟩,⟨⟨(R u71 Z312 71),Z3632,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,Z4103,Z993,Z993⟩,Z1731,Z2639⟩,⟨⟨Z506,Z3826,Z506,Z506⟩,Z1163,(R u117 Z1890 117),(R Z2857 u120 120)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3920,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1417,(R u105 Z2147 105),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3508,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z4025,Z896,Z896⟩,Z1579,Z2425⟩,⟨⟨(R u1 Z379 1),Z3663,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1043 117),Z4126,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1763,Z2693⟩,⟨⟨Z538,Z3860,Z538,Z538⟩,(R u57 Z1232 57),(R u70 Z1947 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3943,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1452,Z2205,Z3327⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3566,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z4047,Z925,Z925⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨Z434,Z3742,Z434,Z434⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1798,(R u56 Z2764 56)⟩,⟨⟨Z580,Z3877,Z580,Z580⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1997 71),(R u57 Z3111 57)⟩,⟨⟨(R u32 Z745 32),Z3961,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1486,(R Z2270 u112 112),Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3602,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z4068,Z952,Z952⟩,Z1699,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z472,Z3778,Z472,Z472⟩,(R u7 Z1126 7),Z1840,Z2806⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,Z1354,(R (R Z2062 u112 112) u120 120),Z3211⟩,⟨⟨(R u1 Z806 1),Z3983,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R u46 Z2335 46),Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3483,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,Z4011,Z870,Z870⟩,Z1547,(R u48 Z2390 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3641,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z4110,Z1000,Z1000⟩,Z1742,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z513,Z3830,Z513,Z513⟩,(R u32 Z1174 32),Z1905,(R u56 Z2875 56)⟩,⟨⟨(R u70 Z670 70),Z3926,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1424 u96 96),Z2170,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3514,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z900,Z4031,Z900,Z900⟩,(R Z1584 u96 96),(R Z2431 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3708,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4133,Z1057,Z1057⟩,Z1773,(R Z2698 u120 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3864,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1274,(R u7 Z1962 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3947,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,Z2214,Z3335⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3572,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z931,Z4052,Z931,Z931⟩,(R u1 Z1653 1),Z2548⟩,⟨⟨Z443,Z3756,Z443,Z443⟩,(R u70 Z1097 70),(R (R Z1820 u44 44) u52 52),(R u56 Z2768 56)⟩,⟨⟨Z593,Z3882,Z593,Z593⟩,(R Z1321 u122 122),(R u71 Z2003 71),(R u57 Z3124 57)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3967,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1491,Z2276,Z3384⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z4075,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1707,Z2606⟩,⟨⟨Z480,Z3784,Z480,Z480⟩,Z1132,Z1845,(R u56 Z2814 56)⟩,⟨⟨(R Z631 u69 69),Z3906,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1371 u89 89) u123 123),(R u121 (R u105 Z2098 105) 121),Z3231⟩,⟨⟨(R u65 Z821 65),Z3987,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u96 96),(R u48 (R u46 Z2340 46) 48),Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
