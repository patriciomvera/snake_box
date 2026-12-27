import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2223041 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1067481769849749676) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 3506547) (lf 10805813401) (lf 10805813401)) (lf 34638710399019) (lf 6107586579)) (node (node (lf 253969) (lf 139104060407996) (lf 253969) (lf 253969)) (node (lf 127004935774371) (lf 12214255623) (lf 127004935774371) (lf 127004935774371)) (lf 4228341791) (lf 12765570287405265141786)) (node (node (lf 7822230220957885309060) (lf 3195173) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094042157) (lf 100066832859176) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 1810593)) (node (node (lf 87421711769747) (lf 3342667) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148170915) (lf 128657491050586) (lf 12148170915) (lf 12148170915)) (lf 129207314768067) (lf 1071983720075411622))) (node (node (node (lf 1597603) (lf 7449960495) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 3473789) (lf 12013854883) (lf 12013854883)) (lf 105015911211163) (lf 120960776315028)) (node (node (lf 270353) (lf 3293443) (lf 270353) (lf 270353)) (node (lf 26940786663433) (lf 15704342535) (lf 26940786663433) (lf 26940786663433)) (lf 1441185969645944864) (lf 68725718556749)) (node (node (lf 118208171548823) (lf 3244331) (lf 118208171548823) (lf 118208171548823)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 15369789635)) (node (node (lf 1946378261) (lf 3473751) (lf 1946378261) (lf 1946378261)) (lf 103916265447603) (lf 13758980293) (lf 1925227))) (node (node (node (lf 1122439) (lf 1657385143260282928) (lf 1122439) (lf 1122439)) (node (lf 88255274414894044227608580) (lf 12080685108) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 68723570860061) (lf 122060287959190)) (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 6789194545579406164104) (lf 13422362641) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 16980353237)) (node (node (lf 10330320810210796666888) (lf 3506487) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11745452199) (lf 109963645616186) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 13134568224772871192612)) (node (node (lf 14832378013) (lf 3375461) (lf 14832378013) (lf 14832378013)) (lf 34638307581975) (lf 7449731147) (lf 129207851638955))) (node (node (node (lf 237573) (lf 16712016089) (lf 237573) (lf 237573)) (node (lf 1368103) (lf 15436128358) (lf 1368103) (lf 1368103)) (lf 1135011022429913260) (lf 14564368537)) (node (node (lf 83417800140907063963435012) (lf 3227927) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129205167038635) (lf 16912449553) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 14967070927)) (node (node (lf 119309428007061) (lf 3195205) (lf 119309428007061) (lf 119309428007061)) (node (lf 97318457409680) (lf 138551887888456) (lf 97318457409680) (lf 97318457409680)) (lf 50033081278531) (lf 61029808365607)) (node (node (lf 10805829787) (lf 3506539) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 5436465229) (lf 7315693645)))) (node (node (node (node (lf 286739) (lf 7449960551) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 3408249) (lf 2885984291) (lf 2885984291)) (lf 11584834534455804051482) (lf 46734814781461)) (node (node (lf 1302673) (lf 770110) (lf 1302673) (lf 1302673)) (node (lf 100617059360931) (lf 13422362631) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 122610245001371)) (node (node (lf 30238650343447) (lf 3211559) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 98530627489893313900199942) (lf 999920078052524192)) (node (node (lf 120407060603027) (lf 3211601) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282388627) (lf 128658162139236) (lf 12282388627) (lf 12282388627)) (lf 1679437) (lf 136904835915977))) (node (node (node (lf 172037) (lf 131407411994799) (lf 172037) (lf 172037)) (node (lf 8338730055520019054755) (lf 1105925) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844155546) (lf 1761367)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 1333088032240467976) (lf 16912449543) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 4765294659) (lf 12839492372788972978204)) (node (node (lf 118209782145171) (lf 3195187) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 8486466157489772093574) (lf 15504007331)) (node (node (lf 4093911069) (lf 3391835) (lf 4093911069) (lf 4093911069)) (lf 103915996995733) (lf 15906513101) (lf 61030076801067))) (node (node (node (lf 1122313) (lf 811091) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 12483338298) (lf 99517413499043) (lf 99517413499043)) (lf 8389107757) (lf 14564384981)) (node (node (lf 12013723795) (lf 3211535) (lf 12013723795) (lf 12013723795)) (node (lf 8560118009301034123400) (lf 14362001425) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505150531) (lf 139103053717709)) (node (node (lf 1261025489527668744) (lf 3440955) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (lf 128107132035269) (lf 128108474425509)) (node (node (lf 8117414157133615939732) (lf 3506533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1396149973036613654) (lf 14027448523) (lf 1062978719843958954))) (node (node (node (lf 630829) (lf 136904768684216) (lf 630829) (lf 630829)) (node (lf 30239724216359) (lf 16644087928) (lf 30239724216359) (lf 30239724216359)) (lf 1564735) (lf 16711885001)) (node (node (lf 117108257235091) (lf 3424537) (lf 117108257235091) (lf 117108257235091)) (node (lf 129205167022243) (lf 100065759117336) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 7969822186296669536392) (lf 3211591) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691421747) (lf 126458065109076) (lf 3691421747) (lf 3691421747)) (lf 12175328513094859710530) (lf 1612345298024710182)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 136901614297257) (lf 14027448525) (lf 68726792429645)))) (node (node (node (node (lf 1204357) (lf 909415) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 3506553) (lf 3422871587) (lf 3422871587)) (lf 105016045559987) (lf 1531270608053633044)) (node (node (lf 1433735) (lf 2064632) (lf 1433735) (lf 1433735)) (node (lf 6715398561535624495238) (lf 14362001415) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015575691422) (lf 120960977551514)) (node (node (lf 47832446984211) (lf 3375401) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992683) (lf 128654135607336) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 6778806339)) (node (node (lf 120409073901723) (lf 3391829) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (lf 7315497035) (lf 136904835899561))) (node (node (node (lf 1220741) (lf 131407344681134) (lf 1220741) (lf 1220741)) (node (lf 55528894275619) (lf 1187845) (lf 55528894275619) (lf 55528894275619)) (lf 4094124085) (lf 52232641372183)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 128104447402149) (lf 11274616849) (lf 128104447402149) (lf 128104447402149)) (lf 97322144410151951708749891) (lf 16980353243)) (node (node (lf 7896026202252887867526) (lf 3424565) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449468971) (lf 116560447045686) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 1876069)) (node (node (lf 6241624093) (lf 3244381) (lf 6241624093) (lf 6241624093)) (lf 846777897163571364) (lf 8707854109071898132676) (lf 13355938164155175485482))) (node (node (node (lf 79791760605864921497911300) (lf 1859763) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692598437) (lf 14228168788) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665325) (lf 14564384969)) (node (node (lf 29138736029715) (lf 3326223) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994520702001000833058) (lf 15301640209) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042054213) (lf 6376087639)) (node (node (lf 101715631349911) (lf 3408193) (lf 101715631349911) (lf 101715631349911)) (node (lf 3288719401) (lf 138550948364346) (lf 3288719401) (lf 3288719401)) (lf 8560262142083443769540) (lf 128108474179749)) (node (node (lf 4228128799) (lf 3424615) (lf 4228128799) (lf 4228128799)) (lf 105015777091735) (lf 13893198023) (lf 8389501035))) (node (node (node (lf 1679505) (lf 208915598770236) (lf 1679505) (lf 1679505)) (node (lf 56628003266595) (lf 1105937) (lf 56628003266595) (lf 56628003266595)) (lf 516155) (lf 9150562459341049888920)) (node (node (lf 99516339658901) (lf 3195163) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053944578930204834) (lf 117657945423896) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412634141899923931268) (lf 1827033)) (node (node (lf 32437539397651) (lf 3408201) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959873587) (lf 119861129461846) (lf 3959873587) (lf 3959873587)) (lf 120410416455883) (lf 128108608643239)) (node (node (lf 14966841503) (lf 3457393) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 5839167571) (lf 130307900350669)))) (node (node (node (node (lf 1335431) (lf 909359) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 3375485) (lf 11476967587) (lf 11476967587)) (lf 103916399648923) (lf 119311307415701)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 8486322024707295297670) (lf 15301640199) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4094042145) (lf 68725718605909)) (node (node (lf 84023517546408279781031942) (lf 3506473) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906250925) (lf 102266661453876) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 6913024035)) (node (node (lf 981886983818403986) (lf 3539285) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1387141674136125476) (lf 138555109113976) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 6241755205) (lf 1117020816129425576))) (node (node (node (lf 73735) (lf 7449747505) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 10201636888) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 1540282755446259734)) (node (node (lf 3422740499) (lf 3227913) (lf 3422740499) (lf 3422740499)) (node (lf 128104447402121) (lf 12214255633) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 18143619768341) (lf 3359031) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (lf 12101424440460528091144) (lf 59930162274341)) (node (node (lf 12684861595) (lf 3318163) (lf 12684861595) (lf 12684861595)) (lf 846777897163456660) (lf 6376005711) (lf 130307900334251))) (node (node (node (lf 7379454313395251101828) (lf 3080313) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021021) (lf 119311441666201)) (node (node (lf 29139004497941) (lf 3195157) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816082665643) (lf 15704342545) (lf 102816082665643) (lf 102816082665643)) (lf 97926681115943859833552900) (lf 6376054863)) (node (node (lf 88520954912905) (lf 3547567) (lf 88520954912905) (lf 88520954912905)) (node (lf 3288703017) (lf 125357748158536) (lf 3288703017) (lf 3288703017)) (lf 8560262142083443769480) (lf 1044961022799544484)) (node (node (lf 6375596059) (lf 3359083) (lf 6375596059) (lf 6375596059)) (lf 855785096552530070) (lf 16040714439) (lf 59930565189709))) (node (node (node (lf 1417373) (lf 1711436585126035516) (lf 1417373) (lf 1417373)) (node (lf 88859811084653856798556166) (lf 11274616839) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 516143) (lf 52232909905995)) (node (node (lf 6641530511650192507012) (lf 3178785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3020251173) (lf 128653061865496) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 1810649)) (node (node (lf 50031738707987) (lf 3539273) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 136353804124246) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 1071984270166999238)) (node (node (lf 2214830105) (lf 3359091) (lf 2214830105) (lf 2214830105)) (lf 1116994424628740248) (lf 6107619411) (lf 139104127590605))))) (node (node (node (node (node (lf 286725) (lf 1135037413930401964) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 3539315) (lf 725166411895472272) (lf 725166411895472272)) (lf 34638576115755) (lf 1744981)) (node (node (lf 385041) (lf 7449862207) (lf 385041) (lf 385041)) (node (lf 100617059377319) (lf 12214919222) (lf 100617059377319) (lf 100617059377319)) (lf 4228309039) (lf 122610379350219)) (node (node (lf 1237015) (lf 3227941) (lf 1237015) (lf 1237015)) (node (lf 7315267629) (lf 102265856147496) (lf 7315267629) (lf 7315267629)) (lf 56630687899719) (lf 1777873)) (node (node (lf 102815008792731) (lf 3391821) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148170899) (lf 136354072559706) (lf 12148170899) (lf 12148170899)) (lf 981897982156300482) (lf 136904835916005))) (node (node (node (lf 873787397950718084) (lf 7449927759) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235080355) (lf 3539325) (lf 15235080355) (lf 15235080355)) (lf 102816351084699) (lf 118761551593620)) (node (node (lf 401425) (lf 3318163) (lf 401425) (lf 401425)) (node (lf 26940786647049) (lf 15704580202) (lf 26940786647049) (lf 26940786647049)) (lf 175926021586976) (lf 68725718556701)) (node (node (lf 118209782161559) (lf 3260715) (lf 118209782161559) (lf 118209782161559)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 15369789603)) (node (node (lf 4093878299) (lf 3490135) (lf 4093878299) (lf 4093878299)) (lf 101716973740197) (lf 14832738507) (lf 61030211084363))) (node (node (node (lf 1237127) (lf 1657385143260282928) (lf 1237127) (lf 1237127)) (node (lf 95119098552483) (lf 12214255621) (lf 95119098552483) (lf 95119098552483)) (lf 4094074925) (lf 118761685827734)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123428) (lf 13422960712) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734143692867) (lf 14832803997)) (node (node (lf 1261025489527685140) (lf 3522871) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (lf 128106595147973) (lf 1603340847750348836)) (node (node (lf 12684861589) (lf 3391845) (lf 12684861589) (lf 12684861589)) (lf 1396149973036711974) (lf 6375989319) (lf 1071986469458690250))) (node (node (node (lf 630789) (lf 16712016057) (lf 630789) (lf 630789)) (node (lf 25841275035683) (lf 15704342533) (lf 25841275035683) (lf 25841275035683)) (lf 1135011022429913244) (lf 136903762026697)) (node (node (lf 83418980840616371454885892) (lf 3277079) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816082649251) (lf 16912621692) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 14967070879)) (node (node (lf 6789122479188201341064) (lf 3293509) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318457376912) (lf 117661971955796) (lf 97318457376912) (lf 97318457376912)) (lf 58829979639883) (lf 61029808136231)) (node (node (lf 10805829783) (lf 3539307) (lf 10805829783) (lf 10805829783)) (lf 101717107974297) (lf 5436465225) (lf 7315693613)))) (node (node (node (node (lf 548883) (lf 909419) (lf 548883) (lf 548883)) (node (lf 3422855203) (lf 3424633) (lf 3422855203) (lf 3422855203)) (lf 11584834534455803985946) (lf 51132995510293)) (node (node (lf 1433745) (lf 7382745150) (lf 1433745) (lf 1433745)) (node (lf 127005338427555) (lf 13422878792) (lf 127005338427555) (lf 127005338427555)) (lf 105015844192430) (lf 122060556427466)) (node (node (lf 47830836387863) (lf 3227943) (lf 47830836387863) (lf 47830836387863)) (node (lf 90673421238059478307651620) (lf 119858042454056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 98531217785703672605851654) (lf 1859683)) (node (node (lf 120409073885339) (lf 3244369) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824099) (lf 136354743648356) (lf 12550824099) (lf 12550824099)) (lf 5436448843) (lf 136904835915945))) (node (node (node (lf 303109) (lf 131407344877774) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 1089543) (lf 1351717) (lf 1351717)) (lf 846779546229620890) (lf 52232641470535)) (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (node (lf 1333091880732508168) (lf 16912539772) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 5033730115) (lf 12839492372788570325020)) (node (node (lf 118209782210711) (lf 3277107) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 8486466157489704943750) (lf 15772442819)) (node (node (lf 6241394717) (lf 3490139) (lf 6241394717) (lf 6241394717)) (lf 103916265447573) (lf 14832738501) (lf 13355938164705535475786))) (node (node (node (lf 40134926082057) (lf 811059) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692565667) (lf 13422362629) (lf 125905692565667) (lf 125905692565667)) (lf 8389107741) (lf 119311441764553)) (node (node (lf 12013756563) (lf 3244303) (lf 12013756563) (lf 12013756563)) (node (lf 8560118009301034107016) (lf 14362484822) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 88520954929301) (lf 3522875) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 128107668906181) (lf 130307497681093)) (node (node (lf 1302559) (lf 3539301) (lf 1302559) (lf 1302559)) (lf 11437260579116744491030) (lf 14027448519) (lf 1071985919098699946))) (node (node (node (lf 9887797121271134814212) (lf 2072701) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628003282983) (lf 16912449541) (lf 56628003282983) (lf 56628003282983)) (lf 4228341815) (lf 14564270233)) (node (node (lf 99516339626131) (lf 3473689) (lf 99516339626131) (lf 99516339626131)) (node (lf 837765199746654370) (lf 102264782405656) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 122610245099679)) (node (node (lf 7969822190145161576584) (lf 3227975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959857203) (lf 128657088397396) (lf 3959857203) (lf 3959857203)) (lf 12175328519692063703115) (lf 1612349146650951718)) (node (node (lf 14966579355) (lf 3375473) (lf 14966579355) (lf 14966579355)) (lf 136901614297241) (lf 14027448521) (lf 68726792429613)))) (node (node (node (node (lf 1335429) (lf 7449927759) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 3539321) (lf 6644097059) (lf 6644097059)) (lf 105016045559979) (lf 12544200348022960848916)) (node (node (lf 1695879) (lf 3162371) (lf 1695879) (lf 1695879)) (node (lf 8486285992611741450374) (lf 14362402902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4228358193) (lf 122060489179290)) (node (node (lf 47832447049751) (lf 3408169) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218155) (lf 136350717116456) (lf 15906218155) (lf 15906218155)) (lf 118210990497987) (lf 6778806307)) (node (node (lf 120409073868947) (lf 3424597) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834789) (lf 138553901154406) (lf 33538661834789) (lf 33538661834789)) (lf 5436448837) (lf 128108474212521))) (node (node (node (lf 1351813) (lf 131407076245678) (lf 1351813) (lf 1351813)) (node (lf 29140078370853) (lf 1089553) (lf 29140078370853) (lf 29140078370853)) (lf 4094124077) (lf 1540282755446358086)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 101716705222823) (lf 11275477032) (lf 101716705222823) (lf 101716705222823)) (lf 13356277955) (lf 14832853149)) (node (node (lf 7896026205551489900678) (lf 3473717) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243495) (lf 117659958689846) (lf 4228243495) (lf 4228243495)) (lf 44535120437257) (lf 59930162520133)) (node (node (lf 85837127663781805736280084) (lf 3277149) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 846777897163571348) (lf 1695823) (lf 131407546245347))) (node (node (node (lf 110512261243017) (lf 1851570) (lf 110512261243017) (lf 110512261243017)) (node (lf 125906229469349) (lf 14362001413) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665309) (lf 16711885015)) (node (node (lf 46730922074131) (lf 3490067) (lf 46730922074131) (lf 46730922074131)) (node (lf 10994736874783114616866) (lf 15302008932) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042086981) (lf 52232909938719)) (node (node (lf 101715094462601) (lf 3440961) (lf 101715094462601) (lf 101715094462601)) (node (lf 3288719401) (lf 116561655005256) (lf 3288719401) (lf 3288719401)) (lf 7969930299079227113608) (lf 130307497435301)) (node (node (lf 6375612447) (lf 3457383) (lf 6375612447) (lf 6375612447)) (lf 101717107859607) (lf 14966972619) (lf 7315742797))) (node (node (node (lf 1286277) (lf 208915598639164) (lf 1286277) (lf 1286277)) (node (lf 56628540137507) (lf 1187975) (lf 56628540137507) (lf 56628540137507)) (lf 4228309039) (lf 1794139)) (node (node (lf 117108525703317) (lf 3244315) (lf 117108525703317) (lf 117108525703317)) (node (lf 1053944579064422562) (lf 119856968712216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670170696942895236) (lf 1827025)) (node (node (lf 50029725442067) (lf 3424585) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691405347) (lf 125358687682646) (lf 3691405347) (lf 3691405347)) (lf 129206509478091) (lf 131407277777063)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 6107603027) (lf 130307900350637)))) (node (node (node (node (lf 1597575) (lf 7449960551) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 3391869) (lf 12013838499) (lf 12013838499)) (lf 103916399583387) (lf 121510330671253)) (node (node (lf 927837191354318982) (lf 3227907) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 1441185969645944864) (lf 51133398294557)) (node (node (lf 100615582834835) (lf 3522857) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992677) (lf 109963242962996) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 106993846205060452603936802)) (node (node (lf 981886983952621714) (lf 3359063) (lf 981886983952621714) (lf 981886983952621714)) (lf 1387141674136125460) (lf 7315497029) (lf 1049465172316979368))) (node (node (node (lf 188423) (lf 7315529777) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 11274616837) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504349) (lf 12617996332616565440534)) (node (node (lf 5570224147) (lf 3178765) (lf 5570224147) (lf 5570224147)) (node (lf 128104984289445) (lf 12215001142) (lf 128104984289445) (lf 128104984289445)) (lf 15235342531) (lf 139103053766861)) (node (node (lf 13745439023113) (lf 3408183) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (lf 1477220814650114056) (lf 1603340847750594628)) (node (node (lf 14832345243) (lf 3342687) (lf 14832345243) (lf 14832345243)) (lf 1499191) (lf 7449747535) (lf 130307900137643))) (node (node (node (lf 237585) (lf 3080313) (lf 237585) (lf 237585)) (node (lf 8412526037914533249156) (lf 15301640197) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971885) (lf 136903762043033)) (node (node (lf 46731190542357) (lf 3227925) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204361732267) (lf 15704662122) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 6376054815)) (node (node (lf 101715631349909) (lf 3391811) (lf 101715631349909) (lf 101715631349909)) (node (lf 401453) (lf 126457259802696) (lf 401453) (lf 401453)) (lf 8560262142083443753096) (lf 1062975421309026468)) (node (node (lf 4228112407) (lf 3391851) (lf 4228112407) (lf 4228112407)) (lf 828762948696850582) (lf 16040845519) (lf 59930565189677))) (node (node (node (lf 1679517) (lf 16980484317) (lf 1679517) (lf 1679517)) (node (lf 88859811120685952352403462) (lf 11275395112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 516127) (lf 12765570287955625001034)) (node (node (lf 7822122132367603810436) (lf 3211553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094009387) (lf 136349643374616) (lf 4094009387) (lf 4094009387)) (lf 47833655337027) (lf 14832836769)) (node (node (lf 10404224882845128286226) (lf 3162443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 92484965266054652776169490) (lf 138552827412566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 120410416439491) (lf 1071984270166999206)) (node (node (lf 10625473221738958618640) (lf 3391859) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1116994424628641944) (lf 5839151171) (lf 139104127590573))))) (node (node (node (node (node (lf 548869) (lf 1135037413527748780) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 3252619) (lf 1335331) (lf 1335331)) (lf 34638576115739) (lf 51132995625029)) (node (node (lf 647185) (lf 901214) (lf 647185) (lf 647185)) (node (lf 127005338443943) (lf 12482723847) (lf 127005338443943) (lf 127005338443943)) (lf 4228309023) (lf 122610379350171)) (node (node (lf 30238247673875) (lf 3309861) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009381) (lf 109962437656616) (lf 4094009381) (lf 4094009381)) (lf 56630687883331) (lf 1777825)) (node (node (lf 120407194837147) (lf 3457357) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550856883) (lf 138553095848026) (lf 12550856883) (lf 12550856883)) (lf 1053955576194228418) (lf 128108608659657))) (node (node (node (lf 1089541) (lf 7449927727) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (lf 855787295844221098) (lf 120960574849172)) (node (node (lf 663569) (lf 3326211) (lf 663569) (lf 663569)) (node (lf 10920688686960707141640) (lf 16643981319) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 175925887369248) (lf 12839352759550854397980)) (node (node (lf 100615985488019) (lf 3309867) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (lf 7896134315035445444742) (lf 15772475619)) (node (node (lf 6241361947) (lf 3539287) (lf 6241361947) (lf 6241361947)) (lf 101716973740181) (lf 15906480331) (lf 59930565173291))) (node (node (node (lf 1368199) (lf 202317522141232) (lf 1368199) (lf 1368199)) (node (lf 99517145063587) (lf 12214902838) (lf 99517145063587) (lf 99517145063587)) (lf 4094074909) (lf 999917878962077846)) (node (node (lf 12013707411) (lf 3326221) (lf 12013707411) (lf 12013707411)) (node (lf 8560081976655523119240) (lf 14227767313) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530236715075) (lf 16980353229)) (node (node (lf 1261021641035644936) (lf 3359035) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16040452267) (lf 117660227125306) (lf 16040452267) (lf 16040452267)) (lf 128107132035271) (lf 130307766132963)) (node (node (lf 14832345237) (lf 3424613) (lf 14832345237) (lf 14832345237)) (lf 1396149973036711958) (lf 7449731143) (lf 1071986469458690218))) (node (node (node (lf 368669) (lf 16711884985) (lf 368669) (lf 368669)) (node (lf 30239321546787) (lf 15704563818) (lf 30239321546787) (lf 30239321546787)) (lf 1135011022429847708) (lf 119311307448473)) (node (node (lf 86321931657363) (lf 3375385) (lf 86321931657363) (lf 86321931657363)) (node (lf 129204361715875) (lf 92369177608216) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 14967038159)) (node (node (lf 7969714099905612644488) (lf 3342661) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97318323159184) (lf 119860995244116) (lf 97318323159184) (lf 97318323159184)) (lf 58829979607107) (lf 1612349146651181126)) (node (node (lf 12819112095) (lf 3195245) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 5436448841) (lf 8389501005)))) (node (node (node (node (lf 548899) (lf 7449960527) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 3449251) (lf 6644080675) (lf 6644080675)) (lf 11584825526706189451290) (lf 1531274456545771588)) (node (node (lf 1695889) (lf 7382745150) (lf 1695889) (lf 1695889)) (node (lf 127005875298467) (lf 14227767303) (lf 127005875298467) (lf 127005875298467)) (lf 105015844192414) (lf 122060556427418)) (node (node (lf 47832447000599) (lf 3309863) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686315) (lf 125355600674856) (lf 11879686315) (lf 11879686315)) (lf 98531217821735768226848774) (lf 6913040483)) (node (node (lf 102815008776339) (lf 3342673) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824083) (lf 138553766936676) (lf 12550824083) (lf 12550824083)) (lf 5167996997) (lf 128108608430249))) (node (node (node (lf 565253) (lf 131407344877742) (lf 565253) (lf 565253)) (node (lf 29139809902627) (lf 1106053) (lf 29139809902627) (lf 29139809902627)) (lf 855786745484361882) (lf 52232641470487)) (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (node (lf 1333091880732491784) (lf 10200743953) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 5033746499) (lf 14832853205)) (node (node (lf 6715326495144419672198) (lf 3375413) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 15772442787)) (node (node (lf 4093878293) (lf 3178845) (lf 4093878293) (lf 4093878293)) (lf 101716973625493) (lf 15906480325) (lf 13355938164705535475754))) (node (node (node (lf 79790579942186610048679940) (lf 679987) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229436579) (lf 13422862408) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 136903762043093)) (node (node (lf 801725406134829203) (lf 3260687) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1400875) (lf 14630469649) (lf 1400875) (lf 1400875)) (lf 46734412161093) (lf 9298154428528259072156)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502109321) (lf 130307766132933)) (node (node (lf 2214846491) (lf 3359079) (lf 2214846491) (lf 2214846491)) (lf 101717107957911) (lf 14966989007) (lf 1941613))) (node (node (node (lf 1286289) (lf 68726792364093) (lf 1286289) (lf 1286289)) (node (lf 56628540153895) (lf 16912523388) (lf 56628540153895) (lf 56628540153895)) (lf 4228341807) (lf 16711884953)) (node (node (lf 117108525670547) (lf 3490073) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053937981860438178) (lf 109961363914776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 1004422578034032798)) (node (node (lf 7969822190145161560200) (lf 3342663) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187619) (lf 136353669906516) (lf 3557187619) (lf 3557187619)) (lf 12175328519692063694914) (lf 13208364209366475784230)) (node (node (lf 12819095703) (lf 3408241) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 14027432137) (lf 110016824868412175078228012)))) (node (node (node (node (lf 1597573) (lf 7449927727) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 3187075) (lf 6644129827) (lf 6644129827)) (lf 105016045559963) (lf 1531274456545656852)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 8486322021408760414342) (lf 14630469639) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4228358177) (lf 1810525)) (node (node (lf 84022336846697872777953286) (lf 3424553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686309) (lf 138549740404776) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 7181492323)) (node (node (lf 837756402579759250) (lf 3473749) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 29140480991253) (lf 136355146301546) (lf 29140480991253) (lf 29140480991253)) (lf 6241787981) (lf 136904835670185))) (node (node (node (lf 1613957) (lf 7449976913) (lf 1613957) (lf 1613957)) (node (lf 55528357437477) (lf 1187973) (lf 55528357437477) (lf 55528357437477)) (lf 4094124061) (lf 1540282755446358038)) (node (node (lf 3422724115) (lf 3178761) (lf 3422724115) (lf 3422724115)) (node (lf 101716168335497) (lf 12080021521) (lf 101716168335497) (lf 101716168335497)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 7896026205551422750854) (lf 3506485) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449468967) (lf 119858981978166) (lf 7449468967) (lf 7449468967)) (lf 1477224663142154308) (lf 59930162520101)) (node (node (lf 10805813403) (lf 3342685) (lf 10805813403) (lf 10805813403)) (lf 828761849185206420) (lf 5436465227) (lf 131407546245323))) (node (node (node (lf 6198790635083801870468) (lf 2039929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229502117) (lf 14362386518) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021045) (lf 14564384921)) (node (node (lf 46731190509587) (lf 3522835) (lf 46731190509587) (lf 46731190509587)) (node (lf 10994736881380318601250) (lf 15435874321) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 97926090784102505085681668) (lf 6376087631)) (node (node (lf 119307280507017) (lf 3473729) (lf 119307280507017) (lf 119307280507017)) (node (lf 401455) (lf 117661166649416) (lf 401455) (lf 401455)) (lf 8560226109437932765320) (lf 1062977070778040516)) (node (node (lf 2080595991) (lf 3506535) (lf 2080595991) (lf 2080595991)) (lf 105015642742935) (lf 16040714443) (lf 7315742765))) (node (node (node (lf 1417349) (lf 1711436585126035516) (lf 1417349) (lf 1417349)) (node (lf 56628540203047) (lf 10200743943) (lf 56628540203047) (lf 56628540203047)) (lf 4228309023) (lf 52233044189259)) (node (node (lf 117110136316053) (lf 3277083) (lf 117110136316053) (lf 117110136316053)) (node (lf 1417261) (lf 125354526933016) (lf 1417261) (lf 1417261)) (lf 8412670172895966150788) (lf 1826977)) (node (node (lf 50031738724379) (lf 3457353) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405331) (lf 126458199326806) (lf 3691405331) (lf 3691405331)) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 1318945) (lf 3506545) (lf 1318945) (lf 1318945)) (lf 833265998702641304) (lf 5704933443) (lf 139104127639757)))) (node (node (node (node (lf 1335443) (lf 61030076833839) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 3416479) (lf 15235063971) (lf 15235063971)) (lf 105015911276715) (lf 120960776315076)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 26940786663461) (lf 15435874311) (lf 26940786663461) (lf 26940786663461)) (lf 175926021685296) (lf 68725718605901)) (node (node (lf 118207768879251) (lf 3162411) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906218149) (lf 116560312827956) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 15504023779)) (node (node (lf 1286173) (lf 3408215) (lf 1286173) (lf 1286173)) (lf 1387137825643986964) (lf 7315628109) (lf 1117020816129196200))) (node (node (node (lf 319495) (lf 202317522370640) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 11275378728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860085) (lf 122609976533143)) (node (node (lf 3422773267) (lf 3195149) (lf 3422773267) (lf 3422773267)) (node (lf 128105521160357) (lf 12482723857) (lf 128105521160357) (lf 128105521160357)) (lf 15235375299) (lf 139103053766813)) (node (node (lf 18143619768329) (lf 3424567) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (lf 1477224663142154248) (lf 1603340847750594596)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (lf 34638307680295) (lf 5302214727) (lf 131407411962059))) (node (node (node (lf 368657) (lf 3080313) (lf 368657) (lf 368657)) (node (lf 8412526040113556504708) (lf 15301910628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971869) (lf 14564368585)) (node (node (lf 46732801155093) (lf 3162391) (lf 46732801155093) (lf 46732801155093)) (node (lf 102815948431523) (lf 16643981329) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 12913148743045081579550)) (node (node (lf 101715094446217) (lf 3490115) (lf 101715094446217) (lf 101715094446217)) (node (lf 401449) (lf 128656283091016) (lf 401449) (lf 401449)) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 6375596055) (lf 3441003) (lf 6375596055) (lf 6375596055)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 68726792478765))) (node (node (node (lf 1679533) (lf 16980484285) (lf 1679533) (lf 1679533)) (node (lf 96218610196643) (lf 12080021511) (lf 96218610196643) (lf 96218610196643)) (lf 4228341815) (lf 12765570287955625000986)) (node (node (lf 7822230218758660702340) (lf 3277089) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7315234859) (lf 138548666662936) (lf 7315234859) (lf 7315234859)) (lf 56629748359235) (lf 1810641)) (node (node (lf 10404368998033204142098) (lf 3195211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282405043) (lf 125358956118106) (lf 12282405043) (lf 12282405043)) (lf 129206509461699) (lf 1044962122311188646)) (node (node (lf 10805829789) (lf 3424627) (lf 10805829789) (lf 10805829789)) (lf 1116994424494424216) (lf 5839151123) (lf 1135037413930598604))))) (node (node (node (node (node (lf 286727) (lf 1957999) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 3375481) (lf 2617548835) (lf 2617548835)) (lf 11584834534455804051498) (lf 51132995624981)) (node (node (lf 9961593105864873607174) (lf 901182) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005875314855) (lf 12483354682) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 121510733373595)) (node (node (lf 47830433718291) (lf 3162407) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 56630687948871) (lf 1712289)) (node (node (lf 102814874558611) (lf 3178833) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (lf 1053962173398212802) (lf 128108608659625))) (node (node (node (lf 73733) (lf 131407411994831) (lf 73733) (lf 73733)) (node (lf 15235113123) (lf 57349) (lf 15235113123) (lf 15235113123)) (lf 855787295844221082) (lf 990910679573102740)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 1333091880732508196) (lf 16644104312) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1597507) (lf 12839492372788973043740)) (node (node (lf 118208171532435) (lf 3522861) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288719399) (lf 128654940913716) (lf 3288719399) (lf 3288719399)) (lf 8486430125394151096454) (lf 15504007363)) (node (node (lf 2214830101) (lf 3359067) (lf 2214830101) (lf 2214830101)) (lf 103915996995749) (lf 14027432133) (lf 61030076801099))) (node (node (node (lf 1630343) (lf 202317387923504) (lf 1630343) (lf 1630343)) (node (lf 125905424130211) (lf 12482723845) (lf 125905424130211) (lf 125905424130211)) (lf 8389107765) (lf 122060220711062)) (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (node (lf 8560118005452542083208) (lf 14228267092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412128323) (lf 16980353181)) (node (node (lf 1261025489527685128) (lf 3391803) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (lf 128107668906183) (lf 128108474425541)) (node (node (lf 14832607389) (lf 3457381) (lf 14832607389) (lf 14832607389)) (lf 1396146124410372118) (lf 7449862223) (lf 1071986469458493610))) (node (node (node (lf 630813) (lf 136904835801273) (lf 630813) (lf 630813)) (node (lf 56627600613411) (lf 16643981317) (lf 56627600613411) (lf 56627600613411)) (lf 1135011022027194524) (lf 136903762026649)) (node (node (lf 99516071190675) (lf 3408153) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167055019) (lf 98966247473176) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 14967038111)) (node (node (lf 7969822190145161576596) (lf 3162439) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466419) (lf 125358553464916) (lf 1466419) (lf 1466419)) (lf 12175256455500821782594) (lf 1612349146651181094)) (node (node (lf 10671579287) (lf 3309933) (lf 10671579287) (lf 10671579287)) (lf 101717107875993) (lf 12396576851988690042896) (lf 8389500973)))) (node (node (node (node (lf 9518817198302440767492) (lf 7449960495) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2886000675) (lf 3473785) (lf 2886000675) (lf 2886000675)) (lf 11584834533905444192282) (lf 1531274456545771540)) (node (node (lf 1302663) (lf 2072825) (lf 1302663) (lf 1302663)) (node (lf 127005875364007) (lf 14228185172) (lf 127005875364007) (lf 127005875364007)) (lf 105015844126878) (lf 999920078253801626)) (node (node (lf 47830836371475) (lf 3326247) (lf 47830836371475) (lf 47830836371475)) (node (lf 11611234469) (lf 126455112319016) (lf 11611234469) (lf 11611234469)) (lf 98531217821735768159698950) (lf 7181475939)) (node (node (lf 120407194820755) (lf 3375445) (lf 120407194820755) (lf 120407194820755)) (node (lf 6863008549520194945170) (lf 128658296356966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6241755211) (lf 136904835899593))) (node (node (node (lf 1122437) (lf 1076488969238724782) (lf 1122437) (lf 1122437)) (node (lf 55528088969251) (lf 139269) (lf 55528088969251) (lf 55528088969251)) (lf 1548349) (lf 47834326425623)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 101716168335525) (lf 10201735192) (lf 101716168335525) (lf 101716168335525)) (lf 5570617411) (lf 14832853197)) (node (node (lf 7895918115861830975622) (lf 3391797) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243499) (lf 109963377180726) (lf 4228243499) (lf 4228243499)) (lf 44535120453701) (lf 8634112179769926238370)) (node (node (lf 6241361941) (lf 3195229) (lf 6241361941) (lf 6241361941)) (lf 103915996881045) (lf 15906611405) (lf 13355929156955920744490))) (node (node (node (lf 79791760533807327459983364) (lf 203416228479026) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413531813) (lf 14227767301) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 119311441764505)) (node (node (lf 1220629) (lf 3293455) (lf 1220629) (lf 1220629)) (node (lf 58827831861283) (lf 14630920282) (lf 58827831861283) (lf 58827831861283)) (lf 55530505183301) (lf 1826911)) (node (node (lf 119307280507029) (lf 3375425) (lf 119307280507029) (lf 119307280507029)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 130307766132901)) (node (node (lf 2214846487) (lf 3408231) (lf 2214846487) (lf 2214846487)) (lf 105015777091751) (lf 16040730831) (lf 7315742821))) (node (node (node (lf 1417361) (lf 208915598770268) (lf 1417361) (lf 1417361)) (node (lf 30239724199971) (lf 1187847) (lf 30239724199971) (lf 30239724199971)) (lf 4228341791) (lf 136903761928345)) (node (node (lf 117110136283283) (lf 3522841) (lf 117110136283283) (lf 117110136283283)) (node (lf 1053944579064430763) (lf 116558433779736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 1827037)) (node (node (lf 1269787) (lf 3375433) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 138552693194836) (lf 3557187603) (lf 3557187603)) (lf 113813212455107) (lf 128108608643271)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 941365585509941392) (lf 139104127639781)))) (node (node (node (node (lf 1204359) (lf 909391) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (lf 103916399648939) (lf 121510599237829)) (node (node (lf 1695903) (lf 3195139) (lf 1695903) (lf 1695903)) (node (lf 8486322024707362447494) (lf 14630838362) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228259873) (lf 51133398294605)) (node (node (lf 84023517438318590189256710) (lf 3457321) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685025453) (lf 100067638165556) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 3490133) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661720085) (lf 138554169589866) (lf 33538661720085) (lf 33538661720085)) (lf 7315529805) (lf 1117020816129425608))) (node (node (node (lf 1105927) (lf 7449976881) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 10200743941) (lf 55528894308389) (lf 55528894308389)) (lf 8389107771) (lf 1540278906820018198)) (node (node (lf 1812127763) (lf 3211529) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160359) (lf 12080783412) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 139103053766869)) (node (node (lf 1253401) (lf 3522869) (lf 1253401) (lf 1253401)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (lf 12101424440460528091144) (lf 55531981545509)) (node (node (lf 10537361557) (lf 3277151) (lf 10537361557) (lf 10537361557)) (lf 846776247694688404) (lf 5436465223) (lf 131407546245291))) (node (node (node (lf 7379382255801213173892) (lf 3080313) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021037) (lf 136903762043081)) (node (node (lf 46732801122323) (lf 3178773) (lf 46732801122323) (lf 46732801122323)) (node (lf 96218878664867) (lf 15436226662) (lf 96218878664867) (lf 96218878664867)) (lf 97926681079912863791333380) (lf 6376087583)) (node (node (lf 119309428007063) (lf 3522881) (lf 119309428007063) (lf 119309428007063)) (node (lf 3288703017) (lf 119860189937736) (lf 3288703017) (lf 3288703017)) (lf 8560262138234951729288) (lf 1062977070778040484)) (node (node (lf 4228112411) (lf 3539303) (lf 4228112411) (lf 4228112411)) (lf 855785096552530086) (lf 14966972615) (lf 68726792478821))) (node (node (node (lf 1679493) (lf 1711436585126035516) (lf 1679493) (lf 1679493)) (node (lf 88858040197222780681601030) (lf 10201653272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 516151) (lf 52233044189211)) (node (node (lf 117110136348821) (lf 3522845) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703019) (lf 126454038577176) (lf 3288703019) (lf 3288703019)) (lf 8412670172896167501956) (lf 14832836817)) (node (node (lf 50031738740763) (lf 3490121) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 128657222615126) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 131407143526599)) (node (node (lf 2214846489) (lf 3539313) (lf 2214846489) (lf 2214846489)) (lf 1116994424628740264) (lf 5704933395) (lf 139104127639725)))) (node (node (node (node (lf 1597587) (lf 7449960527) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 3441021) (lf 11476983971) (lf 11476983971)) (lf 105015911276699) (lf 990910679573102740)) (node (node (lf 139273) (lf 3260675) (lf 139273) (lf 139273)) (node (lf 22542605918217) (lf 15436144742) (lf 22542605918217) (lf 22542605918217)) (lf 175926021685280) (lf 68725718605853)) (node (node (lf 100615985504407) (lf 3195179) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906349229) (lf 117659824472116) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 15772459235)) (node (node (lf 2214830107) (lf 3424599) (lf 2214830107) (lf 2214830107)) (lf 1387141674136010772) (lf 100344827939109294114947140) (lf 1117020815994978472))) (node (node (node (lf 581639) (lf 202317522370608) (lf 581639) (lf 581639)) (node (lf 88255274414894044026257412) (lf 12080021509) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570860077) (lf 122060287959238)) (node (node (lf 82814444134824463330082835) (lf 3244301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 128104447385737) (lf 12483436602) (lf 128104447385737) (lf 128104447385737)) (lf 1017924579749298371) (lf 14832804045)) (node (node (lf 18143619751945) (lf 3473719) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040468655) (lf 138550679928886) (lf 16040468655) (lf 16040468655)) (lf 1477224663142137864) (lf 1603336999258325028)) (node (node (lf 12684894365) (lf 3228003) (lf 12684894365) (lf 12684894365)) (lf 34638307680279) (lf 6375989323) (lf 131407411962027))) (node (node (node (lf 630801) (lf 3080313) (lf 630801) (lf 630801)) (node (lf 8412526040113757855876) (lf 15435874309) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 851282596235411612) (lf 16711885013)) (node (node (lf 46732801187861) (lf 3211543) (lf 46732801187861) (lf 46732801187861)) (node (lf 129204227498147) (lf 16644186232) (lf 129204227498147) (lf 129204227498147)) (lf 125907571876035) (lf 14967070935)) (node (node (lf 119307280490633) (lf 3178821) (lf 119307280490633) (lf 119307280490633)) (node (lf 97318524526761) (lf 136352864600136) (lf 97318524526761) (lf 97318524526761)) (lf 58829979623499) (lf 1892455)) (node (node (lf 6375858207) (lf 3457387) (lf 6375858207) (lf 6375858207)) (lf 855784546461073558) (lf 1712209) (lf 8389501029))) (node (node (node (lf 918828892453732484) (lf 16980353213) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 100616656707747) (lf 12080701492) (lf 100616656707747) (lf 100616656707747)) (lf 4228341807) (lf 12765561280206010400794)) (node (node (lf 7822230220957683957892) (lf 3178789) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703013) (lf 98967321215016) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 14832771233)) (node (node (lf 10404369013426501156891) (lf 3293515) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12550840499) (lf 126458467762266) (lf 12550840499) (lf 12550840499)) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 10805829785) (lf 3473779) (lf 10805829785) (lf 10805829785)) (lf 1531963) (lf 6107586627) (lf 1135037413930598572))))))
set_option maxRecDepth 524288 in
private def p2223041 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x216c5048a0f142222a445688af132225d44768149039e0464470889d1196326452f8ca7149e340c3788c9d0c8d32a62dc8d06994f329c32484690c820f7c3728cb299330df464c8469189f0f7c1ec826107c2313a64ec02d004e13e428d8c9c98f30a940818a6714a600b4013885b141e22b44ba8ca90ca21bc463c8a4a91a326ec453c087114e2342654ca6710b62824454899114a611dc6818ca8999b10f42044a2f939a28944b742a5945e04340818a430056009c4478a6b1a1a333451f8cc518820df41f28cd108d2098432f8a4f19aa333c2178499132226541d888a9115a244c4e382a519c628ea666c02b0052009c223839f199a24bc2348471092e22a45238913070a0f641ef83e904c23362668c88f14d600b40158027198a31041f2886908d209846688a3b055231dc4898a5f11521e0c4e18d1a9a1b223c5358029004e052447388e911d622a445588ad1322254c48b8d0d147e346469d4d0d888e343269ec8510f8934ee0158027198a31041be83e508d20984434849f085e0aa41d882b1147534de4268610995b12cc2934a2f94a6194c69b81db08d2294c0818a2f0002289c238847708f2291c5218119070a23841ef889d1196021c2d98cad1a7232cc52f4d399046221269bca530ca6294c652c103194934d62ae867e9a670f944344d31832610b248dc8b1123532ce5188a29051e32ca48aca0d122932ce659809a9a5f349c4394d2d991230ca695c02d00563192694c4eb0ea9349e5d489309a4b0e142134d239752264a690c8111a3f1c343b24d1d8e1a1da268dca5b0fbe1d0a68cc65f199e293a68bc70d10221d9a68ac2870ef5344e67f89129a23146c3bc4d0f850e323a686c02b0052009c0a4839f1a0a239a685c3470135342668289509a0f16ec4424d05943a24ba681cc4514ae340636f864099ff28744e14cfd9792244267dc9bd11d933e628d864499ef139c30e4cf5927228944a74cf390b233c64558a0a99df282c506895299db1e5463e4ceb83e21242674c8890b8e221a673c37f084d3396043817d119223c650b88f099c700ac143825314be296c670c7df1861337e31985c51109337640b888499b71b444444cd9854a28ea66bc455084d33360158029088e0e7c4978ccd12613356015802719a228ec154835d19a7245c24e88ad12a933461438c7714bd333e0168029198d333645488ab12a2287c443849d106e21c2665ca0f13a61d9a664c4ed00fd331e2f88610998b0df41f283d8998710dc4394cc1915a245a65fc6e90afe1a4a65ec4e10c3932ee3fd807e99731b3c4424cb7943a286a65ac64d10d131160168029188932ce373864099632f244964caf9152273a656c6cf0c81313e51d802b004e313c1544c6198c2245a64cca2f144e222444385c7193132ae0168029141222a44c886111953293c653c649194b1904651c6cf11112f165e289389943201c3bd4c9f981e0e6264ec53b1495326e356868c993320940434937916224da64bc991192b22a4649ca0910b5324642e8a09143a24bc1ce4c8f86fa0f841ed4c8d915e265a645c8a913861cfa644c611190f271c4f98994990b265c641c9bd126932064b88c7f943a264263ec3ef10d131ee600893298f314ec27c864698ef20444434c758e161c746378a5a98e71d94638cc35140d31be016802b18db1cfc635cc1110b931a65058a0d13dd319e280876498cb1c3439f4c6392ea31864f98a0e98bf0e241c38022921728144854c5d880e2516459894498b70d9c4274c59805600a41ce4c578a36310a627cc4f122d3156275855a98a714ec628c91912ef22bc4bb4c4f915a3136507885e9897141c31985c70ec9312628d877c92d728144b54c4789f21d92622c5f30c21310e3258642981f2174607892e98830df41f283da987f23d4491c9e9124530f61b5843d073130ee1b4826d073a30e63b48c37925a30d651289cc9867134439f4c318e1a1cf2617c5f3109d30b63268640985712ac2c6856709ae25ec50a895e98531d643ab85ad09dd307e2ec8c1e984f0ba43e54c258e1e1f3c3d64c239322270c308873f019e08ac1db4c218e1e1f5c3d549d9944a276260fc34b01353076394802298371694189807e983316943484c17939a28944884c1588321a32609c72310a530464e18c0f943a2822606c113022209ca605c93f13a727cc4e94c098732301e115875a980b109c0f8868c9807064c3464c01915a271a5ffc10d07892ff6268860c97f709b41e14bf397e6266a5fcca0901ae22a4497839a97ef1c944294bf5915226443074bf39166263a5f8c00f04722f525f7c6bb00fd2fb622c8bbe97d70e2c1c6802297d31f143e5831f0b4a01fa5f3ca1711f52f964648be380d6226445e4be190121d9a5efc89501ae2f76449800e97b71cac2c087c897b31cac396802297af003c5eac06b17a7224c5e8ca1511752f3e43e8424979b21741e18bcb940e2f2651289389783021c2f38bc1118d2f1e4cd8bc591662f0e5038856978328544c34bbf8fee1fd403f4bbd90a22e825ddc47d110d2ee63ef8bb7888e21c25dac51b0c7d2ece2888bb18af612fa139c27304ea2ebe0078087112e285c4644bad9192021a5d5c86f175322ac50f4ba7896e12d43e14ba587ce05aa5d1c1230c852e86143877c973f13943114b9d81ea188a5cdc031018606dc0ca808900fd) (ReplayFast.packedGroup 6 0x2abc07d80af10ba282c50888ab115e254c4768dbe98472b6c4c889fb143622845598235045e08dc55b8d8b13862b1c6e1870f0be2316c1158a6f14620274046807100da28d46eb8ae31b662abc6dd86951bb20edc61180fb0996007c05780c3001e16144498895117601ac34d8691159d36ee6e18dbb0c1e132c6da4dd995b608ac4c889c3143622845598235045e08dc55b8da315be362c38789fb158e17c462d8dc31bae2b8c22a8abf109e0de42178db3155e217450888af11da282c45589531b4e36fe117823514de28c404e84cb0c16003c4498895117601ac0fc8dbe9baf2b1c6e185f10e1e29bc518809d00da28d43eb873b1aee132c561866b155e36d430786a300d622ec44a8893001e02bc07d83b71bab10bc6e54dd386f2213a6d9c16107c60edc6d98aba9b17362c5654dd1898218926e7c7cd110137365718dcb8fae21c26e4c26d0ed1371e2fa85f717ad2f2e42e8bcb0789362e4e18adb0c921c3c56386511b1537161c083830045370e38787d91b83134c39d4dbf894a0a8c0a44dbd80da28d41d883b9070603ea6ddc70f0e76185430687d91b75368e4e18adb0e1e368c4974dbb8bea36d26dcc70f0be2316c30880cf0769368e6d18db78cd22b0a6daca6f1462027406980db17ad36ce22a8abf1b630dc442748bd8116022422a848e914308ac05580a7117a2b5c4508adf0f16219416548a191422b6c4e18da69b5f201c3bc4dad88ee0f226d3c70f125f1f3c39d48a1917a2b5c4e1892f04562b6c3878a6f146202ac053809d0e72228455d8287058a0b043c683e107ce2b0c42f8ab7155e35dc26784c5140e282c508823104722b1c45988ab115e266c4a988ed0c922b2c6d38da900d622ec44a8893001e17f40688dab8c6e14c40a24da983f203640a14da794de28c404e8103020e003c4498895117601ac0fc80d9088a0e6c24f836708d20f7a6d2ca17112d2f965f280869b230c145e8c2ff0939235e27c86369143215c50888af11da282c45589ef140e22cc4cd89390e722b5c14d89db13861c3c5378a3111ae1e345618d77099e131456386610c922abc565810d11420f1c42683690c6e364429782ff108d22860868a6f1462027410388a10c6e14bc2988847107a05140a382ff0656069c13c88a380d62f4448348a194de28c442685fd078a003c19988a104f2228c48648d7898208ac05680ab014e0b1413088d709a22b0c33586510aaa2abc56584f90be2364e08686369b23082c1b88375047623fc44a8893123a003c25587ab1ae735cc3d748d7958e29bc518865d0cc219245618aaf1596131408683c7109a082c1ba83690c6e003c2988893028a038e0a3889503f2235c0714963821a0f1a45ecadb0e1e1f3c404829b138608ac5378a310156029c04e873b1b222b7c42b8a071416284445988ab115e27344f788ed0ece1d9441e883f04c2081c25485930a5e16dc17f82c1117a2adc11d83ed07c223fc4808905155e2aec44a88991146364c44988b712c6003c02884d501a605126c8c4c10ebe36445618da389a2368632f8ac69b2302b405580a7011a022c53986570f2a0b14165855507d2364245ec29b132224bc5378a31013a215c5038a0b116622ac49c89cd13de1d9c3b2883d107e12a42c9852f0b6e368444c8897117a2584007806b09aa0dbc06a85f7073606c43074da1864e29bc04e88c9121225a404382770a12367e23a81131b3b0da41e24d9b8f621eb42c885669b33206c68d4d9781b20e6a663c0dd198d3656218849e9b2729bc518809d020a04241394d91853200842954d8f84c21d9a6c6c36b08620e626c5cac31b131f3c6bb4d87850e0f7a6c2c8bb00d5360e2238d819ac621ca6bfcbab141535f64548a1b1ad535ee2f88d7981ba183a6bbc4d10e7535d6635873a9ae70cc41684d7199121cea5eec89517b935be28186329adb2844646860e9ad7111c4394d6981ba0e6a6b3c7d11acb21bc6b1cc9514353586268873b190e18325e9cbd3001d25ee50a897a88c712d42d084f488c3118c03c84609abf03240964d5d850e0b226adc5a90b4e1d526acc5ab09dd355e3298b729aab19a43298b549aa716ac27a4d518e3a1d626a7c04b02912fbe35e8bee9a9b14643bc4d4b8c9e190a6a4c27f07b5325e64b8a4e9a8f27cc4ba4d458f9a1d526a1c2610f01325e64b8cce9a831bbc3104d3f89d6189a69dcc7f1411346e23b88869a331c2c130877a9a1b13ac3114d078e4a1de2681cc7f0c29338e32d886899b305ac66ac6f50c81334650e8912996711dc444499f941a267a655cbf30c65329e512899a993b0fc43368868993300ac0138c7586ba0ab2627cc3513812f9e52f8d2b14b524a65f389ae913b1c54152c5030ec900061528a67005600a4013885b1412284445488af125e23b40a48001073a0e7c1b38495110e2044405885314be1c945314001854a299c44e810d148628fc1be800114be31d44294001913a0a94533885b147e0434521837d140e22cc4fc810b020632644648899125200046278469111218b44278c6f8e16214a627c37d189d000651f8a4306fa000c000884b06f631bc2388a5b110e206c5318c798e3e214a44ec103054a299c529889d005600a4013885b1412284445488af125e23b41cf839d029212544268caa913b0a945338a3f18f2290c1be8a53020600a40138001144e)) (q (ReplayFast.packedGroup 6 0x1d6c3c2878704562b0c559835d10ae28245078a1d13e626444f889170c1a211429982ac9c8b022c046875f1065390e1c1885299071c7412987870eb1265e4cb8c830735390623888869c7f1f3c71c4e3d821a316c23b8db3078938ee5e4898e87432b6c3e783a11c731c3c39e4e378f0e1d5271ac84b078538ce1e28c0d0785232e46580869c63140c31b4e2f9c5235ac56d8ab71c5b1c7c715c37f10a538a63e8886e9c4f254424f4e25803e064c4574e238aa62b0a710cd8315c5387e2c08bdb08461a4a697cd2f073133466688a1a9c3b1f343ab4e1b8d2a21ca70cc43d10e535fe42c87df1afd385e61a8a189c2b288c49b83989c2728944f54e1190661f0a707ccb31575383607a816c9c1720444424e0997a6204456d8bf715ad381e05480a7024638161f5816a9c072024700c7150ec937fe1b483989bfb033c6fa4dfb81de0eda6fcc1231a9537de1fb80f507f537d626086229be736c44294df1846e30c26f7c2370e7d1efe3df842c9a4b2afc6928aba9bdb109c55f4deb8f9a1cea6f4cc35131d379e05680a71bcb146c3c486570ab1378e32b88689bc303741ce4ddf84da1d9a657c26d109e1d9c65789fa9bbb283449e4ddb941a27426ecc237073231ec6194dd781ba35b66b6885c8f4f269c4fc867b109e22142ae870b0f4e201c3e18ada9bab20444058dd195ae2b6c39287c29b9b01b451a8123025203ea6ddc431081136ce4d189bd128136c600e801f0e5d2fce3198bf30c1930765398a350e4e3072655ccab1415368e1ae82aa9b43329c5034c5b821a18d2459c8b3133618d25eacbd5073522b61ae883e915722b40a780e315b61c3c33686690cbe2abc5618ac701ba17c46198ab71382271445988ab13f2287c62d8865111e0ecc6ea8ae29b1717c43064c958156029c611c3e91ab92f56653892c915b19a44564bd390162212456c0e315b62b0c4568da0975311a444449c787d20f6a456c70f0be213443088995115a271c3e78740938731ac61948b1885e22020a7c0cf01c622c44e1814f15bd282e2f8860e829f2b6c38780e3029d270e56d870f12eb217c608873c92af0a343c048ed851a1df20a7c653029e2b2a458c7cf15b522be2c286929153303c1cf48a19aee134464448999162255a0a7c6690cbe2b0c56385f109a232243a040e395b61c3c11580e31152239c49d89cf07422b7c4578899156608dc55b814f06fe0ed40678653159619b455788a10206043455d83d9119311a445ec80b110d053e387822b11322acc11b8ab700de01b455f88c9019e194c56588ed155e199c337814f158e2b0c2f884d10c22263c45989f91b62316c55d83b107b222f423248ed95662afc46480cf0ca62b2c04580891142375c081810d1576123c1ec48c9845602a405383b506ce0df455d846b078a040c0b18aaf1bae22ee3298aca915f0e844328ade914305140258db6913302ac05382c1059609843c58be115ad21de5d489c48fb30f941be83b087433254071cadb13f6286c4508ab31b462b7c6c58c2310ee038c1d08aaf046e2adc217885d141e22b44ba8a0b1156254c117823513861c3c6e58ae308aa2afc6dd88950e1e29bc518809d03f21974561804b0fb122561ae84a4874310bc42e8a0b1156254c50388b3127208dc55b870f1b9a0f8c55d83a1085e08ac6d98455109a2afc23583c3053a1272071cda315be362c4508ab310ee217450788ad12ea281c4598939184608dc55b822f046a286c4fd89c304562b6c3878a6f146202740718aaf01ea0f8c33283b715762b0c1b3837f18b62afc2fe85f908d62f4c56783c507862b8c317829f0d6e374429d40e39b462b7c6c588a11566217450888af11da281c45989391846180c11b8ab7045e27ec1158adb0e1e29bc5188895076e0d9c1be8c5b157617ec2fe810d078e003c464829f01c6224a44acda315be362c4508ab310ba284445788ed141e22b44ba8c23045e08d44e18adb0e1e29bc518809d019e23240838899029207e432e8ac30fb32f540078893112a22ec03587d91ba7133c39d4bd5898a13ec29d4bd38e1e1f5c39d8dcb098a2f4c5ea489991422acc44c8c229b731b3c3454bd58e1e1f5c225873b10de166403548c9828a226602588978cba2b0a43bcc231b462b7c6c5862911422acc11b8ab70456374c557885d140e284445988af127223b443b83b107720d9c1be80cf157604341e3829f028921de6118d8b1b462b7c4508ab3143627ec56d842f1b72225c57187d710ed225e1158237156e18a46e98aaf10ba284445788ed141e22b44ba8917140e22cc49c822f0e1e29bc518809d011229cc22a8abf1b761974561804b1bae0ed406780ef0292051409781cf021a2aec5ea84fb09fe003c44b83db1132098446482ab06a2021a5eac04b0a7614f42c98bd49baf0d9c1be8abb021a36fe23583c49b7310bc4508ab3046e2adc6c58c231b462b7c50d89fb13862b6c3878db908aa2afc42e8a11115e23b46dd8dbf1b4d374e05480a7011229cc07a83b502c60e0c1be81349b7f1a5411b8ab70982166431280cf01ea2f545574dbb8bfa374a6dccdcd15b52f56117823514de28c404e865d1586012c2628149001e07e45ea4c239b462b7c6c588a1156608dc55b89fb138626441158adb0e1e01b451a8ac70be2370c62d8c231b720ed41d884d1019e10bc561860f0cd6) (ReplayFast.packedGroup 6 0x1f422f4ea983e2123a753c85918e21da2752c3b50762070c07d4ea3886e2d32614cc291d4300d43ac4e9f86e211ac1e149fb93f6213a74ec2470ead3206640853a9a1701146854e9b806200d43114e998be62ff274bc36b06d22cb274ac64d0c4130be2688c2f0e7630044ff4e8f846e3a3c6f84e9383da191a748c70d0e1e2e3a463ca15118d3a3e63d83989d1712d42c24c4f8eca313c39d4e87806200d4312493d8d9a2b8c4748adf127a2b4a73cc087022a23344f488e29c470dac1cc48e98d9a23a26e2c36917fd2f663eb886e91d3101435688e897570d7442349f1957e1a5466149c58e762eac4e2499b815a029c27c85031c4523a65718ac70f4e23a456b8629015a029c539808d0d2a1be44cd8ac313e22b4c38687df1cf221bc27c8a1f0aa6283426089c50e7527c63c7855b0ab2137c295499b91d22b5c40887a70be21a542818e7915a6266c5128a191c5235ac6618adb156e38b455f499b9336273431b876b110e040c13083c108d211c455d8abf070a0f7a4c9ca3514e63712474ce8713e21c9420287a7015a029c51a80710d2a1ac43568ae3158e17c44748ac30cd215642ad8515098213d44348e8f1d2123a63d386ef13e210143588ae30d5a2b1c2f88e870e4a18a4045806f14e6023434a852d1d16201c7418ad30df221a47488a1f141a264c5ec8887155e11dc4744e9190de35ac3e68ab707461d5a5ecc60f0c1a03742608bd9156d3a0e3ef8e829d1f348c3064e8d941a264a745c7250ef2149401085810f961a4c1758e898846214a743c4050f4e1a543c1878915a62b0c3668ae30fbe1ab456385f11d0713446b0c60d1756264a4f8c7a7080a1a5456d89f10f061e245698ac30e1e1f3c74186b7158e17c46b04e838f9e1c3c57184050d2a21bc50f8a0d138a1cec2688e829d0b0e144294e838d5a2b1a4f8cadb0d9a2b8c3e8869510de28844f9880b13e2221c23b8abb192a22b45594e81941a27125ecc75907470e8c42948e987d62aea45dca0d11d11e9e20286b117b21e9c45d8ade9cff11dc6e64e7d8f821a4a703c35d09452f663778acb0c82040c31f8bd915762b8c34a84771b9a2adc44388111cd62b5c2908e5e9b9b0da47388d6a97b32b2c3d38adf080a1bbc34a86ad0ca62b1c320863f1c0e04a46e68aaf15c628d45398e7b156e0f941be83b510d2214c60e8bd909761d2410e872e9cf7111c06e8d6b143e28344c98931073621343074e798fbe348470b886e92e728344b947a78f4e2b2a73bc64b176939d635684049ce71c5440d8dde9ce3287c6ee83c4928725644a14e6f803e031c4574e6d8f8210b2735c81110162b5c3928ada9cd302240368e6781960652732c85318bf28d45398c5e9cc702240368385071206523d3c6f90f4d398638e8e569cbb007c290812d0c8d395e1be88529c431c343ef8d768f4f1bbc51a8a730d2a1b3457187a70c8204a47108ab706fa215c5048a1d143638a472b8ada9cb71f7c4374939900e1f123d3c6cd15c61bbc34a8e5b1cba2b5c42b863f0a4228245038a1d144a286c49c87a697d7134430a47a79c522b6c3928103157628d45398873085e397c55b8e1906d22afc1e28beb08d210943d382e9023a008a72fca3514e637144294e5d9cb22aea72dc6ef0c8139664088d1a9bdb11a4443482f88ee2aea3d3c08914e604b46af80c7084d1b3635884058dde01b40388695159e1be441786cd111e21fc43d8adf080a2b2c3d38887011a01c44088dd11bda2b5a417c6c1105d395e5ec88529cab140c726c6330eca38264e989a09bab245c4aa4dd1900e37524e8c165155d20be567882f0d2a274456585f915c62b4c0378071100a1f7c368886f143228944d3867b110a2f4c2ae8807102237424e8c6ef0df201c4571882f15a628d453986951c122b7c616863f0fbe13e44378a1f1436283450e89d112a2348456b8de70a4239342788abf0c4611c421b80c1110e127460e8023100e0d74559878b05021dea726ca3514e601c46f3852109e22fac31180c1183a214a704c82f15a62b8c49ec6951afd20be37c882f00da01c43668ae31c121bbc34a8891185a18fc27c893c9c5f201c443493d9c9a2afc7178103127a2aec1c28e5315ae380463c8ada9c03204450f8a0d13a23802729c3851ca31c74429493d943e283449e84770792221c13088071016204456d8ad70e3e393e3c1877a9c9b040c2388cc3143e283449e8887100e202c4088adb15ae1c7c3c1877b10d209841e983c91575391e6b18cc29c132b3c4178e091c8d392e7058ad69c132b2c368806f00da22142328e0f070a3822723cacb159e1b447234e4990b62b7a692c46908ee11c46924e4781160224037806d111232cc234847115762afc1c28425084e065c00e8c7905d9101642b86d10bf228245038a1d144a26a42024e45978e18ca417c88f15be21ec43f882f0df22b3c37786950d822b1c2f988571412281c50e8a25135210143688acb1c8a221c3d3c4690f4d391604680711016204456d8ad70e3e1f0c6f6c5830a4218fa3d3c08900da11dc2388abb157e0e142138197018e1902202c7a70cfa22241b3816f08d210146f64c55815a029c62a491793e627c2417c82f111e2b7a417c82f10f6245a417c08b011a1c7c38e882e922f201c56786951c8a2b5c3608ac70be6245c260899190ae34ec30649178eaa))) (q (q (ReplayFast.packedGroup 6 0x18be31783c695371f0c5128804943b086450e4a9795ce0fac58b4a938e3e1f143ab822514392a3e11b8c3c95172cdc1f58af4950f03bc541c3b507660c6c12c4a7f8b0215e434184f10c3929ee3318a778f1221a2539c36b14e308dc1cc4a6d88d6127252cc71f09ca28d62c084be945b198c514c78f10d128963e183130f9528761878256942f0dc4235826d0786285667a849c941b08d46184a0586d23cba011ca55004528065288a0093ff29144ff49fd94da27f24fdca6913f527e653289f893e729344f949e9948227a24f2ca3913c926fe53089be937b29744de49b9947a26e24d7ca49135d26ae52c89aa813728d404d49a9946a26a24d3ca33134d01060178040806f28ac01b494d804a2532501c0331dd90ce619c8f2c80b300bc02c4055805e015202bc02f00ad013e04f804e809b027c0264051813e0142027c039009d013601c804c80a300e4028409b945a026a00dc01b0135006600c809a802f005c04d40239526008a500ca8f004527fe541802293fb2aac01149fb954e008a4fccaa3004527ce545802293d329fc01149e594ee008a4dfca9f004526f654d8022937329ec01149af950e008a4d5ca97004526a65398022934f29c401140918122008a047c08f0045011e0238022808b011401140418082008a01bc0370045253651480228127024c01140438086008a035c94d00d5003e4a6800e921f253448740879372021a4bfc9b912fd23064f488c0914b27a4452489f93d2227a38dca050e35226e502889a9207281448148e1940a238246dca0511b522e650288b89347285c4f24985942e26ba4beca1712f9247e50b891e9203285c48048d9942e236248eca151239241e50a890691bb285446e48f7941a23da4c1ca1d13f5233e50e88ce89632874258495d943a26a24a3ca1d128d235651288d492b328944d3430b92b20c2a0d9c959036502fe4ac80be929725644a548ef92b223ba466c9bd119923164de88c492b726f44d5492b937a268a2cfc9f30b3d213e501884e924f280442748f793fa213a46ac9f9109d234e4ff884e8e3726fc38d459f930a167a467c9830b3d12c64ad84b0919b2574258437b92560dea185c927061506ce47b81b2817f235405f48c591a602fa043c8cf010d2306466808680d7231403548bf917e01aa452c8c100d5003e452800e913f227c007489b9136003a613c72d184d313e3868c4e981b00ec6064273807a09ca6f9c0cb1be5397600d8e5c912700ac4494ea78e1a3a9a788c71f1e213cd6404889c9d6b011c75a4ebf870e3afa66bc37f19ad045e01d811683f702840fd423f805608fa11dc02b047509060158240847b00ac11e41198076046208ac03b022909e601e827884ef00f413b427b807a09ea284c03f0a11143e01f850e8a1b00fc286450b807e142a26bc02d09ad30ae0168c2a89ab00b426a44d9805a13622f3c0a50bcd013e013804e809b009c0264051804e0142070c02901c13cce3c78de29ddb0c3c7764f2d81563cb2656c0471959356601a8d58992b1e2c64a4d53806a354a6afc0431abd14ae023852a8a4b011c2924529808e14a2293c0470a4d13ce01a84f280b3010402c45ef815a17ba07cc03101f103f601880fc81f700c407d40ff806203fa1b1c0ab06c50d960558364840702a410140558082015202bc04100ad307e0238c1e825b010c096412f808604ba099c043026504c60218130852f011414b4291808a0a4209ac043026913be01a84ee820300c4080436181560d8212fc03304bd0a5602282948533011414c4293808a0a4a27ac03509e913c601a84f089ef00d427b425d8066097212cc03304b1096e019825a84af00cc12b4eef80623bba745c5a11d15118e01a84629e631e4443448d787920f14130884d11ae1dfa449c70d0e2e1c64007823d1126285447f4f2f90960dcc11d873c9e5b0c341b04f2b870a3b0a794c07d08cd3c9e29187809e4b15fc39288270f853c8e2bf85dc9e4312cc3be49df93e6277a78fc51b0ca2154278ec6cf0e113c6e328863e9e33014c0b64f1784c213e43be4931941a24c278ac6d116c9276e50e89da9e2713a43ae4f118fe21f0c2d087549e1f216c50d8a089e1b07ac2134f0b85c21092463c8c7010d3c2618982ec9e0f0cdc19a83c2918701ac4dc88c29e0b1b442fc86329e07212439d4f0199e627ba77fc7d110e136ce1b4810d078e36cc31c4efd89f218fa766cecd10793bee3868b669b4b36940074d3d9a7a109277cc329064e0f0a77bc2e708493bd6067839a9de7213462d4961942e2582778c7cf16d53bbe06181b701fd3bb610c825c9dd71a544404ee98442087c2124ee789f21de2772c0530ab53b8e2178a1b943a286c4384ee1861e109276fc5ed0e113b7640d88849db70ba42124ed98a26190a76bc4df0ea93b56289863e98e331c442b4ed19da21d92709c7df10e1273670989cc9da717e45b24ed1909218da767c83f1d9b21c4765ccb713d93b2627487549d8f10b421281b917d11ffe3e688468ffb1ff403e87fe92cf28544b34ec58e7a1d0c38884d49d870a1c1eb4ec186e211f42044ebf851a0f7a75ec07b00f22002246c1ed03e230b2245c48d012a122a75dc4851d731b6c44448ed8e5223b275bc35d08e2127275ac489183d3ace1a282ec9d631b2c364807e9d5f1b14363807e9d5b16dc3194eab80f6) (ReplayFast.packedGroup 6 0x16842784ec592c22f8c11a8ec4a0af1e1482b50e18cc634327f9c22b1fe5437e2f9860ca1bb13ec86350db89d6435a86cc0cf0c49435e325861ca1ab1c743ce50d38c9e1882843c6b70c411e9684381fa842b08543d2505186d61a5433b8e950812033c82850d192620e6a867c5e7108541b63378a28845b33a4443822d03b20cc45d6880b20d9433665b893aa1971d5c3ad878f09dd349e6938e18a193349c1cd50c78bf618ca85fc7e70fbe42fc5f150c5996e3292861c3590fce20fa860cca712dd42fe52d878314bd42f63c18868a1771fac5f150b98f12344253bc66f14ed3816091865b1c0942de32b8bb4a16b10ec21c8be2a16711c4858c4311f2942be3858c46a15b02cc20750ab8cc640d2854ce95214f41f434650a58ba21612844d0890d15428e6d29060a1431d6c84fca1d0f9142761c48852a13724741695099972a1c3c5c550978c822f2e0818bcaa12b17943e9883ca1270e1c848c72d10a5423e1c38c129b9f10bc6e7508d8cfa163c340508b809614ea844c1eb0d21421e46088fca10b0a3c3c0508382060512840c28907ad41fe5c38d07171141f60db80c301f141ee4a38950a0f3341465250778f0a344283ac7130e2216745eb4ce586d60e6c204840701ae076467250738fde2202838c59d17c541be5d6906d923e0b4a835c22d073941a642d80dd14123eae6828faa9b2f1fbc3ad443b86d610ec6cb5067941e274c3b55065859a1f12831c43f10e20bf42034f8990323e22830c48108fe2eb282fcca90b8a14f282ec3711b7d416e266853ea0b32adc00b801b003227a2549ca9310a5415e38e8d28a0ab20445b4505383aa02dc0be4c5d86d610f470c88710b3a317482781a5035e1024828c39b12622522827c6a5114a26ca826cc0f0735412e00c89b8a09300644fd504790b62a9262ec36b18b941063279040a08b21dc4385043816217f431a504182460f646a583dd070e0e2430e84b3008940fe0678e948f4b1e94169503d8052009c0008144a07713ac3ae5039926a33ec0a250378e4a1dea81ac4eb0c3940ce1168bd6a063139430e502d86d610f446088c711ea40b470c88710d421a8c6c28c5d88720bf462e892ca05b0dac50f8a191262251481684088f531ea4169502f8cb63ec2816c36b1fbe0e6c06b817ca05717dc06b860ea053274c4694cdf8db2337a813c5c50c65409636c8d38898f231c2638baca047134c5f2502190222c9280fc80b164d407606d8148a037134429d501981b6034c263cd85098e369280bc7130e22369280ac43108e20dac49689351a0a251464689510812101c4438889093e12740ec83310b8e067c1ab88c7175a229c47c8d8511e226ec0fd817d0dba03742fe8a0b0b321842809c5f50bee3692808c0b70231403e2608758a01b1c7c3ab500b8e3a3e3c2908c28a013087c1754ca5927632941e2500781be035c6c288bf17ba22e4133804f055140164cb8a0aa007196428d8642a0030a342918fda9fff027c05182ac9ffb1344306884918653fee1958335054d3fe642d8a0918fe35b430a8fbd09a636127fbc16f08113fd62fb80d71ad9131e2fa84c70c193df66788948822f0f147838f7d022d3fce260875a9fe31c943e24fef89a21d0a61fc17d187e0b4a7f6ca5d0fde202c5324feb90162e227f4c70f16ed3f9e1308be09fcb34241cd4fe38e5a0b7c3e24fe18be218d27efc36b08763f7606f839a9fb7006c00b80449fb3012c1554fd78f5a16443d84fa58eb21d5410b8fa49fab1c7c3f9875a9fa7012c29f4fd1846e303c7114fcf99fe3f3611b874299cb0cc46724fcb8ba63a2a7e4c31b04ad3f1e38885689eef1a5c7bb4fc590162eea21cc36b08713f0e1ce86099092182439f4fc190222eea7dfc7831aa13ef62fa85f717b93eee367810318593ee6300889a9f6f2b5454e8be49f6b08dc6feccff1a0a1cfc6fe839c9f67193c7d8c1230c813ebe2ff89829f5b09ac1338bae9f5710c41cd4fa98c9e18727d3c7590eaa3e9618e82569f473e545894fa182460f6221cc4391f3f08cc1cc4f9d855a0aac103827a9f370d744224f99898208ac6a84f978522008410b8c289f2b0d7424e4f938f061e3c5ad4f918bb214927c7c71d0f061de27c6c4e5097d3e2e38e87549f130d4c4224f87890211fc5f24f8590a20f627c1c70f13052b3e567801b002e00644d54f8186ba285a007c4d7001e25927bfc36b13053dd67ba817a9efb23844654f7b84c20aaa7bcc38705253dde269860c9eeb23c45d648d991b20382539c43114e53dce1b883c29ee30b6c3e34f6f88d610dc24e4f6d85d23b1a7b5c10d0c713da659d87d7166d3d9e02582ac9ecb0d141a482289ec70a2c3c04f618132174c7afc7cb144a0baa7aec0470086190a7adc1ef02653d665758f4b15d12f8638a8be09ea33d447abc47111113d5640487aa9ea73a443eb873a9ea332cc5964f4f93f226f47a6c70f0e753a860198ea09e9711f44444f49806600c41da4f478e5a3d161c088529e871cac4294f418e4e1de279fc38110a608741d84059814e016279ec7d10fbe2e22547cb37151e2c5a79dcaf3021a2cd2112c021044a160c3e54f398c46071430e4f3782520f62797c4b509c22a6a543c01d07062a1a796c77b0f02151c3cf4eed887a1f7c5478aab9a4e21c2553c07b03292a8e019803107712a7e02380450f01)) (q (ReplayFast.packedGroup 6 0x7fc09a83851492472411651c1911e473c8e08a38a39f29541be8a4506fe29240088013002a223c4fe836700ea01cc086846508fa10dc55183c507de37744dc8953239b0d7453651cb8cbe3a6a8e4c7910f1629741de89be97ab17c406e8bd518b5471e11b835d22e2254c24e51c5866e2f928e1c79510d1470603a807306fe0fc42328aa2a37f40ac11c8231237b037c8ddc4d32373132c5eb51b7802a004c0088cc3135e0dfc6b589e8a36b1f343ef91b38eb629728d8c8d5143146be2e98690a35b29041bf89aea357193474d51a98c92188271cc2391c71469e3f987f100fd46961f891a381ea0eca8d0c42f076d467e31b919d9c121da28cdc26d021a140c0258d931342269466088ef12860aac0a38497079146662828507175d465e22d845d00fd125624a8142a32b062c34851938be2464606e8997932e18428c7c4b30a554636189842aa317109c188842ca31310dc7c051879e0220f28c2c1e10e11460e196820f05a14606673842b06863c228bfc2530ead45f6223823722e145ee385913d0e7539c623b83691ce22eda8bcc70f10161cec8bbc8ad19fe27b2762c5e71d8a26228bac44b03f212928b9c3c522a611d446351719d0224c48b7c73d22db212c1cc4a7fa2421ab483e868d14fe1a428b5c58d09a9444e889873aa2cb1c4c1b688f697e308c45f85161889a1fac438515f8e260db44c143bd8fbe1c344088887077a1d944e78ddb196e27bc4388493107d0ef6408888722be11a4442870d0fbe00fc8b085c322ca27bc4f68e811bb633c465b8c310e7634ac68b886f10e212a4130859903620c148b3916b12d2142431583bca2d71664130820719e211a44b08da509aa17dc1dec85711ee2b741b383bd07262ae455a916987ca0f5a8b3c03f22cd459640888850b86458401f888722be077c38687df222220f4463898722ca1cec6008a2110de16542f351658b86164c2f3516190222214281881122ca20443ef9169107e45846958c011442221c2498870a2d300fc408870d0fbe27bc4f68e81196e30c439d8d2b10de21c44438305099e06c48af916797c6455a8b2c70d0fbe444456489ef13da3a0465b873b1c4221bc2608ac50d2a458e324861ca2c300fc408870d0fbe20f441f85e50a5e1cec6008a21110e21bc438915f22ae06c41808be2a2bf20443ef83330652345c8aec9cd107d32161cd8c850c1d456e0f3812ca2b31c9c39489f8a2af170c8aac1df1759454e1e28333078d45462fd84fb0c6d453e14383e9058d4536068836f0735452e22389311d020e7c1cc80d901a2212c1b6873d0e7e1fa43f584c517ad33263108623038e33228a4c74f0ea216c27afc8511ebd451e27390d6a28b006400d8042a14713ec27f90a2a2871b5469c5141806200d4313513f8c86175c656513d8982187289dc0a5013e14fc56051398daa221289bc6d116e544be2f9867c98bb030407c4a938d821ab45c2422d845a001c2388a79156210f41b58a9318ba22246b18a7914762ac421e836b1c3243bc35086a317c633cc4a4840908fe33a40ec8baca1f303748264c5d94f22ac421e836b18ba2a4e589888908fe221c6748807101620445888b0f1526287c50c8931128a101c20481d9010e249461e905184120be41694a938e4a10f443887cd0fbe2c343c18a9298bb29e451d8ab111123174649502d841a08f270ec5f108732f1c31a4007845a10e47ab8471000d317621e836b196e251c70c887121de44bc20487e5034a413a003ce1d20a2317487c8007129e42ca003ce190d4643bc35088c3124a10f443887d10d320dac4a2902d080e11fc00382d298bb43e470e8c5ca1f30dac62c8d051ddb25448594e1d9dda10f45688c7715aa1e0c859895312a21c744988cb7187a21c41158e1c98bb3174828d0f91445317621e8e1918ba1b448978a8d20a22a4289ac0dd028944ce47789a4a2631f7c423512f8dae1b5470c90ef0d3a1a7c5f1847f175940b621e836b128a102423f8ce903b240b2896c7df10793df650c89590cf5252e4a58a228a73314429c422d9efa08b44478b14a2571844894cc8d124d449e2f88b06845b3df41b58f57111e2aa45708471086208b2892c543224712cc27851218d5a1882468c8d10db9447e80b88d4a23b12e42e885249c7f08dc71f511b990a1842837c88517a620445c74f7d86d610e458a8ab114f22c4c2388431111211fc4438ce9100e202c4088b11161e1c948378b0d0fde1f1416684071efa2162837c43106d621645048d05128e36342038409046208e40ec906ea233261c2f351178dce1b947ed422d845a42c288ac401110d444e60088d2a2230294051884488ff11fc887c819110d32ee3fc8cbaa21b3ffc11b8ad0a217133429a51098e3e1fbc01980350eb5441e018803514a21b0431351058d821882881c03f007618da880c715130543fe2f3806b13192f7e5ef8d84a1f7134c3f08fcca0ef1c7483b443986d63d5c87d8aa515ba11c421c50fd91822eb44db86dd0be62f8c26686970c1943ee42c8a1321f322648594fa38af217ba21ccfa3086208b64a989511262251c21c8e23081208b420350f78ca243d63609034a1e719743569034976b19445da4fa388623e8a878c765109218ca840c387210143be21f90ed8fce21c23eec7dd10e143ae1368f72a1d31c641338766a1cf1874872c4b521c7) (ReplayFast.packedGroup 6 0x21ba902c3c5196332c41cd52018956159a8ffcbc9078d47be323864b0a4d479e0288144a367216446a8a069acb10bc7874ccb84da32be66588588cef202438a8cae84df0054009801104de27fc6b28a51070a29240098011002a0df433b89e8a35b17cc3074fab902e1b64445426f86ce0054009801123ce281c5e48477078a040c9048a131132282463f8d6514a209bc8ff8fab093e07e490892009f5700540098011235929c625181a9093909be1b38015002600448f38a0f122e281c5e4826f23de482423b83c5241a359452883c304c2282467f8fab10a228cc5158035005e00cc8d9883d108e205c1a7835d175a28f41628a7114ba1d6c3c387ef137e20245324a71a36629c451580251b83405c6e051b390a200d401987cd0fc246ca8ffc36723ce283c48b8a07179209bc8f7920908ee0f149069205146628ac0128d85118e205c68d51ef86aa3c1c422426f9aca294490291e7140e2f241b384770786284c44c8a0f122e282463f8fab10a228cc5158035004a00cc8f7835523f609bc90584a3093a1f342cb8a4d085e06a43ad88811b0a297434a8fbd17f947be9048367002a004c00891e7140e2f2423b83c5241a359452892050206284c44c8a1119f6282463f8a33145600948f780230c8247fc32889e5149a17942f18bad17c607e406d849f029206c42998614a3df48241b391e7140e2f2423b83c5241a35945289205142622646538a0918fe3eac5198a2b004a47bc90892131b0a231c2dc8eaca427164c2ca8d8aa423483c24f81ab034e282a907c1b1035a282a906c103002a004c0088113021248028d6c435088a46b2905c26100ea00bc019832304d209d41b08a3d14c21e34162520588ee479c509889906b6481424e52098d9e32ca903c41705d5481600a8013002210cc22191aca3f70d54783883e9f57004400a801313fa3eac4d7837f13d2479c5048cb723f62eda901c6d919b93eae7d58a1f19e2479a7d5d1fb17f310dc4384a71802a004c0088a7113f6324c00a801100262fe44f2920513fe0df44f480d1070a29241b38faa97f300540098011240a27fc1be89e9070a29241b38035006210c45fc862314a2035c1cd893724052fe60098011002a48144ff837d13d20e14524843114e227ec1b3866110be2fe45284d65802a004c0088a7113f600d401886250d2a1b044fe91fb1ac948161b38477240e48141e25207806200bc00a80130022040c0888105004628e432a86410dea0592902c9432407284c8f35201804628e48ffc6550c8147f65f181dd175947ee42891b5806a00cc8da4677886219da8fcc23908860e628fbc30717c947d64ff8471070a26ba8f9c4831e0e221a8f8c2e70f8947be01a8031002a004c00885f90be226ac50091ed8d6e18928f5c477078547a639b8610a3cf0054009801114e2479642d89faa3c709a45d651e18a362982750c23712e919de23880150026004453889fb06ce28cc515802510b628245098c7f1a0a251c44c839b07323f7c2038409110e2224674849d01ae082417f833103b2339433b84c6954707d40b14a7194e229047508aa306fe01d40399133911e1192750c86510c629c4520837d148a0dfc524846b22660d9c4288015002600447508a5d111e27f421b87df143632928efc9730a7d4776388871317b929c60088013002a29c48edc88f13f9476603a802f0066475e16382cb06760d828e9cc7f1949446e2688c33073a212488d4dd986ba0a9a538ca711bb229748e4c015002600441de87df176e298450f878b236f45f44dc4dd994e244cc8d58851002a004c03b80110066432c3c187910f9a26fc4dc8c3b888e0d7461cc8111d9d29c64288ea114ba44cc8d58a5106ce00d401780150026004453886570aae156c43484f90a3626fc3868c3b01ba28e41f983eb1372291411b844704da30e41cc4c3b8e1a44cc00a8013002237644dc8237187627fc1e686f30c81376689991ab14a20d9c00a801300220fcc1f48447073624c450f91b70d2a1a644d586df0d1a456c6804a7190a23a8452e91332356294452684d114e224cc49a8c01191a37648e48a3d23a647563298868a3a744cc8d58a51002a004c00883f307d2185434a869913561b7c346865322b619028e4c8511d42297489991ab14a2293426882370e7e471e42486109bb329345388931143e24cc60088511d42297489991ab14a213441b38a331456005400980250022037406b80df1472196c43483f31372111c8db8fcd1bb21a843f591c18e221c4c5eb4a7190a23a8452e9133235629441b38015002600448e080dd1472196c43483f31372111c53851c186ce111c1cd5133a266472452e51338026004400a91c113d2472c52891c713ca037452a888f13fa17c41b38851006a00cc3ac878f0f061e4452689bf1372012c28191d31ad210f44d78385148a04346c991330289474e281804b01ba17c4499892d126a351c6538c8d19f614f46b7860f1a9e177c367869503ea47464308708a393004c0088015238227a48e58a51238e279406e888f13fa0d9c3ef91c915572aac1cd51cf943e21c281cd0390739472600880150026223c4fe91c1088e27a28e3c013002200548e089e9111e27f48e4844707e626e41f58a4510a2218c750847714ba1f7c8e351c98cda004c0088015238227a444789fd006200bc0b6816910d2)))) (q (q (q (ReplayFast.packedGroup 6 0xeda809ca4508ee404a8dac7d10fbe46d44fc871f14b9404e0b18a4104de00c400a8013002200cc92b8ddd1286254c509885b24aa29a22e2ca33145600943b487670b8a2eb45f184d318ca1cec117859d2026183292bc0150026004492b895319e2479492b8951196e29141e2810302c629041378031002a004c0088033076a0edc1f8842f13ca04340118e9b14a234044d5888f13fa496e34c8872a4af496c92b8a68a4b729141e2810302c629041378031005e0054009801100660edc217849f03ea059442f89e5021a008c74d8a51141209bc00a8013002234044d585f318de260a92cc5f30d32183a92bc163148209bc0188015002600440199255876a0edc1f7842f1f2a26e2929c8070efd3e7e2218f9e97a3110c5e88398a49f0a143bf524d8c9e188a924cd6b13f9491e173842ca12f170c3b245f59afa25420b1c0110026005484b89fd088e17d451c8163004619545228369146628ac018802f08ee491c1e2810302ca07d424f895312620e6c4438ce9090a02c408b5247888e28cc51580251276377465b8d0512a62edc6b5839920b6127c444888719d20c1c2ce81ab0656074c5f25097948a482452284770bea28e400880150026058c011865506d2223c84b89faa3ef242c13c515385ce1f2a85fc34b0921058e8a98015002600442fa8a3902c619b49248a51148a0da41c8807500e611dc8fb89fd08ce221c92390bf0785491e49d8ddd196e254c5db883720b542fe00a8013002217d451c8629248e0fcc4dc8a4504da29841308a33145611dc6748ebb175a221c40384470be20da4018802f249e05940fa849f12a6254449888f7196e3be43858bb70ef61f9485f524b9262377444c839907860a7482d51f7911e058a8a9c015002600442fa8a3902c618a4336924707e626e4522836908e60d4413483c31bba254c8ed905b888e1272819c2ed08553f7611990329df311147ee4dcf90b633bc24f4dc18db213fc31941638022004c00a8a45249229444fd885b141232dc6828a07179231fc23b8a13113248441b483c5022637040b189fc9b83291423b8369146628ac0128447110e2edc6b5839919d23c1c35091f682c70e44522836908ee49245288015002600444fd885b140e2f241e28103006217d451c802f1b821c140b183f705361be40898a131132283c6a38917141231fc3358a4d1f563be41aa91fb1b9e127277cd211146628ac0128bad118e22d447c804d03f6127c2218be32426416a6e0c3910bea28e4314924707ee0054009801113f60a6c9248a510be2291431485f514720da45198a2b006200bc012801110b628245038a1319fe31fc6828bc9194e22649268dc102ca040c09a924f22a60f1c31a8637039610bc2e1839b0732232c06b82071216466413c4dc1948a0054009801103ea36546e089ae9b2b11ac6ca4dc183ea29146e0842f249537062fa8a3903fe07d49248a51148a0da413780730022494424f83c52422128c221811102263be46e08427084a065c35886f50d1622043dd88bd14c93706928826f146628ac0398015004a01dc008849101320d0c21581970d621bd434588810b0a1f347d59073175a29746e08be2a4a311dc522524d90b6284c44c8a07179217d451c839100ea01cc018802f002a004c00889fd08ce111c927924d02c9493e522862906d209bc00a80130022040c09a81e7078a07b42358427135d493652281f5249711dc24f5075946628ac0128d8b0e8641d439f52498bea28e43308e9aa48f00c4017801102d205b4922c1e302693fb638689be9b571e2c43445f5948a17d4008801500260da46d589fb1fda27f491d92411401490e8a88da4a4831a547435233806a00c4324861e9fdb004400a8013148a36ac4fd85f50d2a0da4919842f006222043e6847710b228245078a071a0a245c5e491fb078a487c08680232352294406e839d1fda48fe5198a2b247b222467488d09fdb48647f68886a4670da400a8013002243e47438a0097d736948ab45f5802a004c0088dab13f648cc52880dd0bea26ac3d7c5f31ad917d60088013002a29141b48dab13f648cc528923b13fa1ac406e813710ba43e47fa8d6d141210bc2218445109217c42fa8c7f1a0a276c0118615073a1b7c346868b22b615743d789f30ca234023d7ca33145600945f584cd14ba22fc839889b1102299410487cd0f5d48ee22390f8a46700540098011006a00c491989ab24731ab431252379b0627f2919d23319662912919c0150026004436880230c923a6a6d5c88f148a48cc52a810d06d20054009801113fa111c91b865f0cd2294452680dd0be2464c1cd892d126a329c67d8daaa46f0044009801513fa29149198a55021a48dc34a8e7ea46f111c522923314aa04341b480350062189c52880dd073624b45e4923588ee0f12919c6531d36294406e8a4506d248bc1cd8d05246311dc652522f802a004c008844723b548b61b4922b81ba48a61cd8931143e35aa88dc2372235489e148878092bf207c46344d592be22d402780dd09a9121624283c503ba2222912c0b302f5488e1a082eca4431134876521f890a04241e2521d899e165429a4da190b6368431b521b806a00c48f6521998fe17cc30887371305441e0088015002628043309106a42f1b444a0892b18b548563c38d50a41b005400980111402197c883520b8d42) (ReplayFast.packedGroup 6 0x217c50789d3140e329c0b1826f09f2348431b8a61020614641ec809b1492004c00880151e9227a42189275246e27ec03b8a5d005e00cc234885b1fa2284c51e889905962f7e1a7849c8137058c244848701352a8e93a80150026004491b89fb2392294403b8a5d02c600bc01984d110be28245098cff18fe341444c8bdf147a0b1c14382cb137e0d3c3868d77186608c411c900701ba0e5c51c8aa3250149d61378031006649d4939527989fa14ea803cd0518fe28cc51580250c2218544268fbd0b3a3be46c244d580ee297426584d3046e28cc515802501ba1354803830305593ff603b8a5d046e28cc5158025073a3e7c06e900697bf01dc52e8237146628ac01284d118663ff47e6884910961c4c388859d0c223be47cf8bdea4eb00540098011246e27ec42f8a07194e283c6608a091a0a33fc03b8a5d239229440b1826f24ea26e43cc823706ba38fc53982a713f226bc130872507ae1224243809b104e49e293ac0150026004491b89fb10be283c4e9816304de49d44df928507ae01dc93e8a5ca50b0054008801324ea26fc50789d300ee297403a802f006649a4160927d84c2345a93ac16304de01d4017803324e948de00a80130022476c0098011002a3d244f4807714ba00540098011077a1f7c5dc8a61143e46de93e91b6a39348dc0098011002a3d244f4860300ee2974906865f13fa47244345241820611a41ec52378026004400a8f4913d227ec92092330d2a1b0491b5241802a0044009928513fa0054009801113f6216c5048cb70026004400a8f4913d249046b5528988f62f92942c015002600444fd8a5510b6281c653816304de486c4d585f9250a0f6408192878da218d2942c011002a004c90d89ab250711a466d528180ee2974386816304de0f641eb81030246098452a85f10a06467a93fc66d02d13d261378f48a4fb058c0178033229f1e2c8a7527b8be2260a551c163006200bc23483d51546128293cc16304de0f6c3c0810309f2148c52a92778be218da93ac2871d8649a41605273876a2902938c68b0bb61f0a935c1d103a62222934c33d06c1499e09186551a01055e1a3829280ef01dc0ab888f14d13b8e3858767084a3b8c4e74077802a0044009815714d201dc3c189bf24ce26e44fe91b524d627a401a803324d21d6c38f8a6524df2024936c35d088e3b3a935c16304de00c401983e5076949a603b826f0e8a214a03bc075006a01dc019875d0eb21c7c401526782c60fa43c891d8a4cb0d7424e926390e2497665b8950a4a3217c50988991f29442642f8a0f0b7b245c456415782ae298438e826f10a50b3e4058e4082af00540098011059e26e442a816304de00d4018802f00661d7c1ae8859141e284c48b89d3113216f43e6875b0eba1c2c38f879d14ca14b440487d3108a1d943b385df0b6e13e4130826b0aa6442421783b71bda0f5c1ef815707f944265198a2b094a12740e88bc08b7b00540098011059e26e442c8a0f122e282465b835d0b7a20fc40489f9221221c44fe45bd802a004c00882cf13720d741378031006610bc1db89e9088e21644fe8a0f2212245c2de521585260f7a809c16304de0f5c1ef812307f9228e38587648b7b2994404883e859f00540088013202626fc13780310066216c5048a0f140e276c4e982cf085e0edc4f484470886111421889fd2212299438a88090ece00540088013137e299438a8a33004a1d9449088a3001a08441078fd70f6223546c285bd12f6159c33c906e91470a6c0b183bb1146242413b49218666221a451ca33004a247c5f191831fad0b3e42d8a131132283c4e98a091a0a00540088013202626fc14d873102c60eec5158035004a00cc49087cd0eb61d74385871f0f26299452691b50fa61f5440489fd0eca1d9c27e8501059e26bc92b89e9065a11b413b89091202369411e836f073111b61999250865b08441038398859f284c44c8a09128e0a6c0b183bb14660094167921508da0cb4451827688db11b4928c3270939485613089471a0a058c1378377040e101c6c6846914820f841eb432d82c60eec5198a2b004a09dc484921512190b3e0b183bb146628ac01282cf065a09dc484890d17c648566d2808702e20de423784089243216c50789d3122e28244ed8d05002a00440099013137e0a6c0b183bb146600bc01280331e1e27f48848a6510121c548c3883f0f561eb43b3834f06aa0d6c107826104ee0b04485858b07ce0f8449088bf13ca27a421d9182a02700d401992149b2f1c7c6cb45f786ea17dc4c14d65948220ee1378031006646820b1c0150026004492e89fb107627f40b18a4104de00c401983b7236a3592522c7df238d20ee00a8013002249744fd9251148a404c0b18a4104de00d4018803324ae0ed41db8a4910be10bc1b88a09141e281c5098cff18fe351c5e48899078a127424f835d147a0fb44f2810d027204f401186490ca22944526926314c2320c52e84d1238e20ec29f5263a4a231da930c4c317ad471e26891c71aed497e0818261079146d600a8013002246d292ed01302c629041378031006621941da48d79bba267c46b50138022004c00a8163148229148098371135e495c4fe826f006200cc1da83b7085e49748da8870a4bb291423b81631482287c5118cf11132216c24e8a6906ba0fbc51e525784de00c4019925588aa)) (q (ReplayFast.packedGroup 6 0xa7e03b8a5d045e08d45198a2b004a09ac14f8bad118e283406d90190d2e2f8a298c0150022004c13389e500ee29740398a550bf226e4386809b02c628cc515802518ca30cc26589f30a6229a41f2866913d2158406e85df08de26744e789ed06ba312c26a82a7108a3eb43b181070c6d14c603b8a5d002a004c00889b918ca132c269870d1866099c4f2807314aa17e45198a2b004a215c5048a0f140e31fc4e98ca7189613542e287671d1e14c47fd8a0b175a1a6c5f145c580e6295403b8a5d10ae281c65384d50bf20054009801113721c3450789d31896245c5198a2b004a09ac7d688c7020e261c31b85e70ec63e6a26ac10b09a914c606980db05520a9c09d8d6509ab1b4c7f0426780ee297400a8013002226e4386809b02c60fac1f189fb13d2215c7508237141231946198d050a6105d603b8a5d002a004c00889b90e1a026c0b1817514a2099c1f583e313f627a442b8ea1046e28245078cff1a0a11bc6608c6518661352133c07314aa01dc52e8673002a004c00889b90e1a026c0b189e5126a0f944fd8857141e33044e987a304ce1d9c2e28815119a08bc6ec45c580ee297400a8013002226e404d8163126a0f944fd8857141e330433989e504ce3a3c0398a550e1a274c3b387a30be2281c6538c4b142622645088cfb141231fc67f8fe10db63a1c0fc88150b893a3e1ab8235054d3a1e0398a5500ee297400a8013002226e45198a2b004a050c0a380db01a6359425182a7066e08bc8cc4d6580ee29745198a2b004a0d5c1a882a3204641d2133c7a300e629542f8807714ba0054009801113721c3442b8a0f13a6281c6538c4b142622645088cfb1982282463f8cff04d6099c4668fe11aca07dc0ef82a1828e0a842514d6584d6099c46685f100ee29745198a2b004a2eb48cc898501a6282c3088a0d0286134c14f81f90d5242ec61848cd946628ac01292748f4701cc52a85f100ee297400a8013002226e43868857141e274c5038ca71896282467f8a11146628ac01286371d4e1d94085810704d63eb45d684cb119a25f439d85910f4615aa506c07714ba17c430884cb0e1a28cc5158025028a0524085810703f23eb415482ab046a0d442e24935802a004400989e500e629544dc809b00ee29744f483fd01ba11bc4b88a0d13e619a449a4a0d8a0613448454935802a004c00889b913d2279406e846f13da026c1fe835d0ac2177c41dc8111089158601a802f10c6156a0bac6ad1d0d01ce03b8a5d002a004c008809b02c601cc36f92670ac205d492b83bd13f9158600a8011002627944dc807714ba27a41fe91ab0ca6294431f80dd09f211bc4e78d208a6311bc26ac59b099613545518ffc88df01dc52e823719fe34146f88c65073e0e741848445250d05d6039867302c618a400a8013002226e404d8a4902ea29041f283e313f6279442b8a13113201d42388e41093e20940fb923e83671be43464175949201dc52e8a731a0a282442f8a69235629443398a331456009480a4073926a2924039807588623592039c015002600444dc89ab126a29240d9807714ba1c345068a410fc600540098011137226ac49a8175149206cc03b8a5d0ebe026c0b18a33145600d4017802507ca0f8c4fd89e510ae28245078a11142633fc63f8d4711323194117807314a217cc308899101b6034c2ce8be31b0a2f7403a89f30ca211bc27c87990aad11be03b8a5d0e1a28cc5158ea7119a09ac14e8561175a11bc24e4075809649e2039c26f00ea01cc01a8031006620ea0baca49036601dc52e870d0136058c00a801300221ce45068a4107ca05d44fd837704ce215c5048a0f130633042f9853114023a6c4f94a0d80ee297400a8013002229cc1b58fd1125a235453485f3235628020baca4902c601dc52e870d013609bc03a8073006a00c400a8013002200cc1f283e313f6279442b8a07142605d4500883b8c4a0edc43f8464836701dc52e870d0136058c00a801300223a3c52083e513f6215c5048cff1862283439d822f107601dc52e80150026004404d816307ca27ec42b8a13140e0f8c4f2870d04de00d401880331e1e27f41db8175140221fc312417580ee29745198a2b004a17cc26984cb11aa0de444d88bf0d3605d40fc80db03653a3e218836b1d1d24d649a921588d231da809c0dd245e0e7a49ac01100e61d7c90a8197002a004c4d5809b02c64a044f49013126a34146468a0910be29a41f591ab13ca294406e925923b54a060088015002626ac04d816304de0f9492b89fb13fa215c5048cb72502109a809c015002600444dc809b00ee29740b1826f072208dc80983eb2356279452880dd073e10bc213528780ee297451980250b364a162658aa31b09404e3af826f0026404c149834108594a0621788730d2a1a649198a00a42b058c1378013012a04ac90a4e9b8c963a6a93ac10b020e4662939c44f01b20e7a91bc5f9250d478611b911b109630ca8ecc81b110d14c675385310551472626287110e7d2a8e515802506de0db45ee409b84de00c4019809b149a2a8c9394f498ca2155a04dc0150026004491b89fb24ea47644dc807714ba217c507891713a63d2427c809b1a4247840114f4986ba01dc52e8035005e005400980110aaa177c4238f9b0f9e201c40889f91a0e298204dd1c914a217c400a8013002248dc4fd807714ba) (ReplayFast.packedGroup 6 0x1df43a68a509473197481a49ab8022010c02386470046283449a87cd012626a43988a410bf226ac346868b0b4a16145df81b70c4a18842788c6b147129060088731141a24d44d48a4110ae28245248bbf0fea13c4528c6250022010c02386470046283442881b70d1a26ac3698a4d8da22212524c3671f0627e2520c367148227e438791b2948300440238a0d126a1f3442880450ec627a432e861d0982216c5048cff0e763f3438689b9137e1e343be4a398022214402280470982152c39d877d1fd9283643d89358d82223c0088091110228e449a8851008a011c04989fb141a189426088571412283c67f89d32352008c51e87c913f2369c4de84eb13e63cd44df88310f0128f62d0858294730c449034a33862e0d82506cc0f146524d6008888110a2023c50686cf0da624d44454a33885e0d9c06783a9073627a2515ccf312a528363468c15136706e40ca493588ee47d2499c30f05d51b4e00886d28fd70da464f47a38b7245523b1c011111e27ec022804710b21e8c40387628f4700443d189ff0f9a01140218a0f122e22b464789b88f47346c0088807008a011c3b1c8110ac226fa369c80710222a7c4df460987660edc1f782588b8b17c471e45618e4a1e02298c6db08f6222a151c44710f109be26984cb17e105d61998bea82c718dc2e186348137042c31a81d3028500ce39e8235045e00cc42382a3029205140d5810717ad00ce04d81ab0286052408382a3113620fc4c58032813701ac45f898d1136179c08385b70c6d01de11a822f17ad01d6118836d073901ce0868142804b34ec308401581ba2332009cd271879004603b8a5d02c6005400980110136009451c83eb07c60f9c4fd89e9137208dc42f8a090ac229943878ea10fae1f6c4fe910719fe01dc52e873f0b8a182406f9287130500c6392882923e1009604d8163004a29040189257149201d400a801300220f944fd83e11372217c50988991d6d00ce2dd85e680630094520826f006200cc8d0807314c20054009801113fa026c0b1802514820f944fd807714ba217c5048cb71b9614c44fc402f8fd611244384025802200540098025005e27f40ba8cf1241a47920bac1750ac301cc530853184de2fda198c1e7025d05d65328a1f002200540098025140200bc4fe921b135600c40ba91a914aa00d63688bd2805f46d40178a1f176d00be0398a61236a0054009801119e2479403b8a5d002a004c00891b6804b037403b8a5d072204dc0398a61013600d401780150026004401284d51266341460089171982282429889b907fa1d8c46689f30cd21e243d1402581ba01dc52e8a33004a0cc411b86d3132a26646008937073a0e7c42584450ac201dc39f8a5c8da701cc53080dd0662026c1c8813705360ff43b186d30c2123362688c8923c11d8e03b8a5d046e00540098011109a17c41ce802312661d8c600911b14991b4e198809b072204dc14d83fd10ca037403b8a5d066208dc0398a6101360e4409b829b07fa134c26580150022004c26889f30f121b4c1ce8933180217144f68913006a00bc3d1c55b0bbe01dc52e823700e6298400a801300220d7471f8845054e27e44038261206d1d8e3c48035005e146c32b85568da728cc00a8013004a00444268aa30c1e361435191da8b8b01dc52e8a33004a31fc682839d073e213422286110ac3134c942433180e6298451e85311412284467d83308a630054009801102c6026c1f491e4866328f406e807714ba00d401780150026004463f8d050ac20e7477c82310662134c26884cb13e614c43c680230a363d22198cc7f19fe01dc52e8611200e3c0a039c09b00ee29740b1801500260044039829b07d20f9c1f089fb13ca27a442b8a09142231fc6828cfb0662294406e84d50ac20e7400880150026058c04d807307c227a41f489fb07ce27941988a5100ee297414d8857141231fc5088cfb1a0a037426a85611df248ec67f870d146628ac01282311ff21714803873a8b8b01dc52e8a33004a134c45289b324321aa22b0c0dd00ee29745198025109a184426984d109962a8c45a8d8500a207e40a44531946628ac0128d8517c62f7445b810723cd13562218239073d11be2938646866301dc52e8015002600440b1809b00e60fa44fd8857140e329c50789d31412341465b83e113d20f9c4f2829b0e1a0eec5198a2b004a05d4919914114aa197452685031d4e1d9419a82671356486c4fe8447229a0cb413b8909121a36942fd9151189635bc0ee808684cf17e43688d6e82eb005400980110d2a1b04924407381360054009801102ea26ac0398a01239627ec42b8a09196e099c4f483fd220e19844fe9141053f1a546b54267802a004c008826f006a00c401983b70c4a10bc34a86c110e627f2039c07714ba005400980111372026c0b1826700e6272c6008937141e217c53483e507d627a44f282372025099e04d8163002a004c00889131982283c42f8a6907ca0fac4f489e501ba11ba039c07714ba01cc52a85f9002a004c00889b90e1a026c0b18a331456009413389e50a6208dc11a822f14820f944fd88571412283c5038a11142631fc4a389d3194e33ec44c8c4b09aa0a7c75387670a0a158450592590d361a5c4fe8be31b0a495c5d68bdd14920cdc198807506f2101a2b0ca3314560094069919906a20cdc155813f0945))) (q (q (ReplayFast.packedGroup 6 0x2f1c31a8639109217f427c8857140e22145e4880724a609843178abb050e1de4559871d18a910e621c88b3158e39d430e48b392422b5c62f878715660ca45618a6f013a022c0448a31011a17c442b8a09141e281c63f8cb7122e329c31a92370c6e058c36d8f1d159e1a54358899115c61334297887310de0c249078be31f122eb221cc4c11a7610e4563899110ae1a545038f1d116510e669d8e751e3a10e269dc08b011202342f885f9158e2b3c69d86ad1e3934ee4908ad710ae284467d8c5f0be22b1c2728089011602342fc8acf0e9a1e1c38e8329158622145e9880715b61f148908ab3019e34ec557804b028934ee0458089011a03d40749059045a26a41748abe98bf0ca40388ad3127a3c7442b88851412281c4038cff194e18d47f08849158e202c56d861d098213c46f58ba698ab215c49e8f1d1112282467f861d15862b4c537809d146201c426084f10e7e12dc11b822f156e428c417ce2b157d0ca64908ad714de02b40538a310a5a3154569893d1e3a20bc3c68857156628245038cff194e0ca431c8635110a13e442485fd0bf6205c2a9850b098225a439f822f1b490ca64908c55105e215c5038ca7141e33045048d0518fe33fc0818ad70f1a2acc49e8f1d15a629bc05680a9014e02740458089146202341948aaf02ca033c62f8abb022604447b584c11a76154c27c86330be222145638819102e03d45d6905900ea36927b5c0cf011602240468f6b0c222b1c07a8f6d20b1317e05380a902ca033c0b5878d156602b40458089011a317c1f1855320b213047b6c23723c90ca60818ad70f1a2acc49e8f1d15a614b405680a700e2043408581071576317c2a984c11eda3dac27a8633094e2b5c5e98adb0e4a29bc04e8a31110a222440388170f0209841944c5f8eea145462f8ba907bd3db65e98adb0f1a2acc26084dd0a8622143928a6f013a28c44038819102e1e045d6828d202e26a439f82371c862ada7b5ca6f013a28c442485fb110a1cfc40c8f6c905f248462a893d1e3a2b4c56b8a6f015a029c04e8a3100e215642ad84f90966130427a885b1412281c67f8ca70c6618e442485fd0bf6040c4428889100e11a419b81db105e2abc7b58abb18be0f7c1438ab30e7e3db61178da5102e2eb2417c0a9014e05940748c1d1eda20ba78ec0ad01523c7262ac92115ae02b4053878518aa15642ad8ac709f213045e3899b8be202b405486330d9e1c2434a89909243382c42b8a07186a0224045808d0da22b3c05486cf015a1c243568ac70be21ac457186950db21b6c537809d1462215c4c88a09098231fc65b899b0c1e21bc43981ad0b360c245f18bad104a24843b5520780de01c4440868d1736115483e51f59cea18828f8c0f50c41479639f884b0739463e2ac918f0ab5476e04391cb921a09da8dfc7f109c61f0c2ec84bea36f0dfc1be91b5886e2cb28d7c45506fe10928d5c7cf0f5518be426862e8653142c4b4896d1b4a229c1178329054d438e5d390e2a34f2cb47398b4c942f0d7450b8b3b234320247205197913212720abc3db02ae0f628aac1c51ab241ee00f80fa94db11ac1b88a6d20f6101a8a2c2e90f91445e1da83b10386445a8a0c37f0762114e228845300fd446e1c08723076a0ec43ab8759038616b488bc31f00fd441e1c5838d13fd43c621586890f9143ae194910ea18f1e2c63e50bb90de21cc3f284411b0941d661a8ca721e141061f783f100a92f5e261860b073e0e6c183820b06de2f5a811c7230eb5406659b83bd16714056326861c9f7316bc0e3807e8bff17fc7dc50138e12078c322500792ba19ec89788890b82075c05981a1066e23044658bad11ea226c80b817b20030ddc4c14f758d0219ec0eb81a51ee93ff6740893122da1cfa7fdc2850ef53fe655d8019002e006c4ff4fed8e421c8c4ff4fdb910e33a4935832b17593e0e016802b0e853db63bd87790a2a0a340234f5d8bee0dcc44d4d4388fa2eec1e188071a853d268d7868c9d8f2abc00c801b002e2792758c36907853abe0e180f89d4b3a941e183c504da043457b4ea596ea43ac5a24e9b8a963562743c35b17c935967a189a89a7712a486340118022465a693c011222d332600891449977004465d4c9f8022469a60dc0111991303e008904097e300448004bef80223f6a5f6c0111ed902460088090811f004404740438022010a049c01101250116008804497d700447ae40478022011a54fc011153d2fa60088eb0977f00447574aa380223b1a534c0111d4929960088bee94c3004460d407f802201fa52ec01117d129560088bbe949300445f64a41838e06ec21449aba37e282a49ac9351356290251cc5ad09e128362788624935724d451c89bd0de226aa49ac011147226f45068935135218742608a49177e27e444789fb14a331ac6d34a49802224d4506861d0b5a28e427884c10c4226f43e68047008203dc4f48a490ab229446008a0f10ae223c4fd4a518e763f3438689b90f1a26fa524ca39137a223c37989ab13f528e60088a0d126a024c4d48cbb0ff228e44fd90ab0bde29443108a49037a1c22528ca391483197c4fd4a3994722904524c011012624d43f787f90b0a26a465d8a0d011e3d7431081b70d221bb2520c6f11473004450689350fde27e44d48cbb10a2011402180470c8e008c51c89f310ae283c4e98f35137e) (ReplayFast.packedGroup 6 0x447c44b8acaa23f1cac39291ee912f17e444b86d10c65225e2818896a0d71f7c39d4db7877e2b7c6b08857141231fc395872d135201c46db906b0c4a428e32e862ea0d71cac39689a915a61c9456b8ac7077e2b7c42b8a0918fe36dc65b8daf10d62144045808900de01b40468f8904560edc21784651806496c5674f89877e2b7c42b8a0919fe33826dbcdaf0116022404680cf018603bc3468ac724b22b3a6bac1290c8d358656983bf15be1c2c56d80e30fae25d24e2c7df1389337656983bf15be130438587df1ae90efe66e83bf1b6d22ae3e88d60877f22ac569871d15ae1c7c56d880900e20234390858519ba23a4385808b0112197c3298ac7159617c42818e4d0de21a2c1df4f6d8d3221ba7b5c5f11ca922ae7738f6b1596337439288aa9ed7194c66e4ee79a762b5a6d7c6cf183934ee44783bd15c533764748f1d1839317e25b84f4983b39ac44249d18d162b3a4cdc6cf17a524860c98690913f27b438dccb71c5118be25b84f0887312dc51c43bf8da22b3a1bdc37120510ca6064885284c7033c6b6410f86522b0c42f8a111256043c38d90dc821f18bc21c810312422b5c1bd87871566217c5078d4719820efc1948ac314de02a4053809d01160224518808d021e033c0588165155e042c025871b19ba227c48589d11136416413180d901ba231c7ce8ac706b239d43138d85098217947e9489f86522b0c4908ad70c5e0dec21c81030f0e2acc42f810f0e36337405380a9019e0594557804b021602c45078cc114de02744658263113d1c6e0458089011a21543688f1d159e187e3588890821f217c5038a0918fe187c317843912422b5c1bd87871566217c5078cc1141234141df873106522b0c537808b011228c40468bd3021e274482c899b11361c6c2fe80b911a927464858abb020629bc51889d1155e041c025889b04c60d747ce410f86522b0c4908ad70c5e0dec66e843902061e1c559885f141e33045048d05077e2aec537809d021e227c4cd8ab713a22abc085804b1196098e1a982630555274605480a707c605aa4cdc36d20d5043e537809d021e232c459c81908f2222a44fca6f1462369446f83291586248456b862f06f633741df8787156610e4537809d10be283c5098cc11132227c085804b119620641a9888b06660aaa44fc11503b6073c70343bf92422b5c317837b0f0e2acc21c8329158629bc04e8a310226044442f8a071792329c132889f21ba33741df8bae913f217c5048c7f0872040c05380a9021a2abc0b280cf0c3f3c7434a8e7514162b1a1dfc4831032222a132c37304ca47aa1bdc93d1e3a32cc21c837b0bf617f4424892115ae2b4c42b8a07127a3c741948a0919fe2b0c63f8a0f1982351c653889f158e2224442833703b634140458089011a2aec4599059102e29bc04e8a31175a3694118873f098201d4067861e86f7248456b8ad310ae281c49e8f1d065228241bd8ac30872329c4448885066e201c0ed8d0514de02740458089146202346e08633175a232c27c84fb077e2aec459878120b20a1c8af8ab3113608dc058836f07390efe5378a3102220efc88f48b392422b5c5698857140e24f478e832914122b0c21c8c7f141e33046a38ca7113e2b1c4448469142233ec081837d07be0f64130828707c62acc55791f500960aac06784970291227e08180a9014e17c42688dc10c1a184445980cf035e2adc0b28aaf021a042c09d8abb0a7e16541be8a6f013a28c4444888508d20cdc1ef8bad04c20a1c5f18e8f15650dee21c810306522b0c4908ad714de027451880710e161c743938c1d15a624f427880af1e3a187442b8ac71412281c2f884d119fe31fc6538633130622cc39f888909f60efc10590a3113e0dea317c92115ae18bc392871d15b624f478e8bd28c5f0ca4561892115ae10e442d8a07194e283c6a38cc1141231fc314808d0c5e2b4c49e8f1d13362b1c44288070ef21494259861c9337040c53780a9014e027451885f109a218cc306861109f213ec06781af20860594557810d02762aec29f85950efa09841438ab300ee0aa2317c3291586248456b843910b6281c6538a09196e29bc04e8a310c5e2b8c4cd8f1d111222140ed8807066e27443e68f0f10de06c462f8ac70be21a846e08bad08922f8a62fd0310c52023462f49d19e3a18a404689d10eaa139462fc5250ef1274656385f11dce18ca4cdc62f15c610e442d8a09196e31fc537809d14621a5443788730612266c444888503b60cdc40b8e750fca2eb4563920f17c5266e3178ae30872216c5038a09196e1a5443787cd080a329c31886ad158e266c26087548c5f022c044808d0c5e1fbc56d8bd30da23c743588ace8c5f0ca44908ad70872040c42d8a0f198228246828c7f0c52022c044808d0eaa1d5c260822b0c5e41644598ac709ca14944e880cf0c3622c6458839e93a3022c044808d210e2b3c3688daf110922ce05480a70be2184406780dd13a118be3ab822b0eaa13040818ac30152029c038917f049a2acc3178ac709de17c430884b3019e0594557804b055209843be462f89ca26a40778621210e101221cc62f158e10e449088b310ad31560b6816b018204d2459c5f115ae022c044808d1412281c63f8cb7194e18d491b8f1d159e1a5449e86b10c1a1c7457184c11a8a21ba317ce7508720ca44908ad71e3a)) (q (ReplayFast.packedGroup 6 0x1c224d5c0dd029e3fcc1cf48978dbe3e22071c0e31c1d11be2818d2081c7038c44443bf9d0a2afa071c471157e0e14429809b81362b5c3928adb17a626ac04d8ad70e4a11bc56980e3077e2b7c385897501362b5c3928adb08de1f3c56944058f9e25d204dc09b18390de61da80c114d1053e87c80dd1a6d026e367809b08de2b4c1df8adf0ebe053c563840515c61b34385808d10ae28245078a1319fe274c44c8379158630cc6bb87cd110210bc62186470c7e038c396872b1cd626a43b2876709fa140444b4c438976149a4d5c6cf080a2b8c36680ad01521c221bcc09b080a2b8c36686511e39026e2378ad3077e2b7c0a78ac70e1629bc04e8a31159617c442b8a09141e281c67f8c7f1a8e274c6538c4b01362b0c6198d7709a2140c6b783071b1618443b287690c6e48740d7833523f9026e046875f04e611bc56983bf15be053c5638acb10ae281c6538a0919fe17c40388c5f080a2b8c36680ad014e022c04485550aa6026c08186350d9e0e8439692370e5626a456780c70d1909ce25d852a813711bc56983bf15be053c5638acb10ae284c44c8a0f13a6282463f840515c61b34385809d1462026c13987cd110210bc4d58ab708aa2afc6d79211093a0c0c1bc8d8b18da167445f8903127a0d743b3820704750de6139840515c61b343e68881085e0efc56f814f158e2b2c42b8a131132115455f8daf093a0c0c5048c7f24221c2c2f88c4306f2260a6d7c85108d211ac1ef8aba9887053c563846f15a6132c269840515c61b343e6888108aa2afc1df8adf1596215c50485f10e1629bc04e8a31117e400444d49ab880a2b8c23786cd0f9a22042178ad3077e2b7c0a78ac710ae284c44c8a091a0a17c4428870b14de027451889ab18da1fac1cf84d30996457c55d80df01ae226c1ef88bf08d227c6181849c935711bc56983bf15be053c5638857141231fc2f887390c2203743358aae84e711bc56983bf15be053c5638acb10ae284c44c8a091a0a31fc67f88510e1629bc04e808b011228c4046873b1862132c071872d0e5626a405789f107be2aec1399059135609bc1b4860b03620e6a139c46f15a6038c396872b135202bc11583bf0ebe1e6438583bf15be053c5638acb10ae283c4e985f1140e329c6258bc90156029c04e8a3105820fb45578c5b021a1b6c1398dac93e311bc56980e30e5a1cac4d480af0456053c56384cb09a62b2c537809d146211a44f88ab718862acc9088076988702ac053808b01120b041f0849093e311a40a78ac708de2b4c537809d14624844137409b8e1611bc56983bf15be053c5638857141e274c2f88a07194e312c5098899142233ec5048c7f19fe1d7c2028ae30d9a2144537809d011628c413082230ece0a4c14c82b1056e0f641d0881508d21cac4d49211015e24f4618809b0e7609bc1da8ab6813702bc2378ad3029e2b1c90885f110a229bc04e8a31019e282c308859904de2adc07383b1155e10bc04d8e87093924f63e68837110210bc24e414f877e2b7c237840515c61b34038814f096e18bc49e862113e21cb44d480c11b5e310c7c4c10f159536de1ef82b707b136be2378ad3011a022c044840515c61b3449e8621029e12dc4f8872d135203bc82c870b077e2b7c3928ad7098221645048cff0e7e08dc559806f04ba01c431780ab014e13e42a18ea704c20b124f8cadb029e13042378ad3077e294456f493d80e211bc851814f93e20224045808d127a2b3c2378ad3077e2b7c2028ae30d9a1874312814f0e4a2b5c42b8a07194e283c4e9806f0e5a1cac4d480ef04ba03a455780c110a21c2c05580a70cba19245618acb0a0617e43b48d9304c22aec16283fd07b527c62378ad3080a2b8c36686250c3a053c39283bf0cba1e5a49ec40515c611bc366862515a618740a7872d0e5626a406186f10d1911be237893d159527466388f3488df18a43d38acb0e3a2b5c391872113521c7c56d808d17a636643678f1d15761944094846e927b0efc56f8071011a1c7c390858515b6022c0448bd3021e1b3c36886f913a1225e057809d146204740948aaf157609cc23a81f7093d10161df8adf1ac624f439187211352225c377840500e2023438f8e2513e124f644b87a7127a36bc56385f100e20efc56f86290d2a02b4053808d15a6317c42b8a09132232dc2688ac317b22b6c395852b0df2154a49ec71d127936be73a88969acf32dc6614d61832610aa44bcdaf015202b444b870899bb1f5c39e48978112022c0468daf00e2225c38f87210b0a1a2c5678d61159617e41df8adf0e3a2b5c39189a900de0bb456d886b10a201b442d8cdd1412283c563910113a6359c31280c301de41641b58abf08ce10aa6b3c71d15ae1c7c56d84eb1e6a2b0a6b0c089011602346d78071112e1c7c39085850d162b3c66e8649158d337634c871f15b60efc6b38ade912f36bc1df8adf011602240468ad31ac21c94396872b15ae26a442b80af141231fc6828db720b2225c5638cdd15963e2455780dd24b22b3c6018abf06d610f41cd4f898cb204742374cdd877e2b7c42b8a0918fe341465b916119ba037c537809d146241ac1378f88a0d733fc385906a99bb17c4537809d146201d450586110d461a848dc4897811a022c0448d610e5a33741df8adf0e4a2b5c42b8a07194e1cac4d48daf0c4a030c060868d159e) (q (ReplayFast.packedGroup 6 0x1c4438984490d4236d2154caaf0f4e2b2c0198ae314de02b4054809d01160224518808d0552194438486cf0dbe2b3c34c85f310b635b450480db18fe32dc4ae860d24b621bc897867b110a22242c685c085532b0c5578089011602344c98acb13560aa456787a700662b8c5068ab701361a34429837f1cd1283642d8a091a0a32dc63f8a6f013a28c4223814f1ad62edc26686a317ad0aa60198ae30be61a6404d885b1ada28245078a0701ba31fc65b8cc1156e183492d886f0982133426183090eb636d411582531566012c1548213042223524d5c03315c629bc04e808b011228c404686cf0dbe2b3c34c85f310b635b450480db18fe32dc4ae860d24b621bc897867b110a222426685c18612075c2e091c493471f340198f0f15c5264e3e6803315c6026c7878437088e2afc7158ab68d9b0e2c4d443a188921272071c5b90b8e20f2019c09b015a02a40458089011a1b344478adf01c61b3c3848033159619543248651155e2b1c561885d1412284c63f8d0511320e8456989a3159e1b5436b899310fa1fbc56d880b1b5e221c55d8d251cc6214a4c9c881013629bc04e8a31085e26ac55b8455157e11c423f849f132612721d0c88f15be02a436680ad01c61b3c384803315961954557885d142622645048c7f19fe19445618649158e29bc04e8a3109a20e845e7842f029e2adc22a8abf08e211fc674849f093a074c4c9c1f906b643f21d0c4d1155e02243e6887d1aee471c3a1870d019e03741158ad7156e0edc4c9837d1cb900ce05486cd015a223c56f80e30d9e1c2404d808b0112023403886d1159e268c5698857141233fc1d08033158e1984346865d0d16160427886251cbe41f2019c0a90d9a02b44478adf01c61b3c3848089011602343688acf13462b4c42b8a131132281c6538a0918fe1b6436d8a6f013a28c42f88033179e28342178e41157e115482c8dbd026e19ac69b8ac308f211dc268915f175a232c30888e101ae04549214dbd911e2b7c046808b0112038c3688acf134600cc5e780a90d9a02b4367870915a6215c5068e41157e115482c842f0c06284467d8a091a0a31fc3148a6f013a28c45578671229a03740a7852d1cd60e7a019c5f101521b34056888f15be038c36787090112022c04686d1159e268c5698857140e2f245048d0518fe1b6436d87cd10fa3fcc3358aaf0066212c8518f2d157500ce019888f15be02a436680ad01c61b3c38486db0db20224045808d0da22b3c4d18ad30f9a21f47f9866b155e14b43018857141233fc5088cfb14de0274518873b0e7a08ac6de8f5c9cd739ac13750a3955e022c044808d109626c482c80dd20d747a46f049b18136395a019c88f15be02a436680ad01c61b3c38486db0db20224045808d0da22b3c4d18ad30f9a21f47f9866b155e215c5038bc9141e33045048d0519fe00cc4ba8c3110962b5c7968abb1362378482c4f2d88ee2ffa4d8cadf01360f84559910906ba201c15382611e5900ce4478adf01521b3405680e30d9e1c2436d86d90112022c04686d1159e268c56987cd10fa3fcc3358aaf0a5a17c442b8a0919fe0e845098899142233ec5038ca71792283c48b8c7f10d629bc04e8a31045641ac308860f09a6132c39b8033156626c455d83e11ebb416493d836f04de0e4c735ce6b1b5126c663f8a6f146211dc9088bff0d523d744d8506b819e03748354ff38c062b7c42b8a0919fe0e84509889918fe18a4561867109a235dc8e381370e86033c1158ff320d72adc1db8993200316043454ff394de027451880d7072e405c69b8479175939ae5088cfb1412341463f85f114de02745188ac30cd62abc08380dd1af618441cf8075099609bc11b8da5035622dc028814897431e1c5d04c1d8f021de415b879e979f1b344404a0d8d9a220444180a90d9a02b4367870910ae284c44c8a0918fe10bc50681370caa19845658c1d158d283605486cd015a1c245698857141233fc1d08dd10b02284c44c8c7f14de02745188aaf127a127424f835b06ba3f6c0fc890117c6283456384d30e76053c3a18b9b8e2608ea506c0a90d9a02b438480710cba481c50649a381521b3405680e30d9e1c2404d89a3158e1984346864902de1a2c42e8a09128e2e6c3f790730b0210bc5e7880711061f14166841b08162afa5e7c09b011602240468e41157e10540c9841b025e26a43e288331d7e346c55d4b9b8d161a34045806f00da02340388adb1d1616144058625003e008444380f9240e2e6c176846906fe2f3a4d1c0e3134639aa7c4c55d0d1539ae56d8daf1576202c04d8e41077d36be4058d1a934719cc366809b14de02740458089011a1fbc839842f13462aec23b885b1412284c63f8d051132127424f835506ba074c5598d1b0b8e20444538ad713761e1c36e917f183a26ac82c49a38d9a41cc037806d13462afc22f8471110e20447308ad693470eec3669073085e1fbc3d08731015202b4367870910d6026c537809d01160224046845520b2216c5048a0f142631fc682891713a622644d58aaf0caa19ac5658ac30db61b6460e8d3708d211e45d688c71196268c47c890b1b5e12941ae8ab307ce3cac56b85030eca1dac38c82769b5f125c0fd883f00ca019c3f64d3794de027424e849f24220d543d24c1d8db21b6c537809d1106206424f92110f49225e05680a9112e) (ReplayFast.packedGroup 6 0xf8c1ed4e15803a03e2707c37d14d20de400e81569bcf007c0ca4dd1887a2aaa6dec437239936d63c88c949acb03d46a2c3ed076934962238e14994310f44384c958cce311e1f98868986f11dc7584bf3996e2fe2571c38518f12b7e110829095b709846504ad78be23a0a569c43717f249748e64acb84320962563c45511012b0e6238552957f0ba43e24abb888e45f48e74a3198fe33fc5184ab784fe0f5a559ccff1a0a45ba537c01d042e29a2518cf030c190f1e1b483c693631c4c103873c880b1c3c20249a9845625d24d1c01f01f123a6682839e8ddb0c0c18484a48d9b0f8c1d8422588f62222056c70d0ecd02ae1be916881531f5c3878dcb0e7a10bc11583b0813b085c12c40718fc63612036c4b90a4d00ce0198ae300e22afc21b822515be216c4d18f0f14123414036409b8356127a036c09d157600cc5718071157e10dc0368ac701361f443ef8adb15a602a43ad822b1c462adc721837d049a3592054c09b09ca399204ec22515be00cc5718071157e02745158f6e813b01c455f837108d6089456f803315c610dc04e8a3101522b2c787885b060628245038cb7128e2f24661840917fe16740d288a511fa373c0e681fa815301c455f80ab00da2b1c05680a90c921c243678f4a844b01c455f8471015202ac056806d158e197c56b4071815202ac056806d158e351456f865f0e121b3c0388884811b111c044c369073501c6038880b15b501c640380ab00da2b1c019809b015a02a4044808d1122197c38480710dda448430e8853018a225c3664071815202ac056870901361b7c42980ab00da2b1c019809b011a01c4112838d0c3a26a444bc4e51e5d1e9e2818ed083b720cc3e2410f803a0652055c06d1cea2b1a045c88903b618d2036c03315c602ac03686550cd62b2c56185f1021e282465b85c118fe01bc04545c18896029e35188728117043c5098899015601b432a8acb0be200cc5718a0718ea26c409b8a6f013a28c404580a7114a2f8c46388fd17e607ec131c8870656128a087c5c11c91029e2248a09196e43b2045c0ab0b822b7c4d8803315c604dc04e8a3111f236140fd844910b63c3c509830311321292037c6a1099a1832036c5c115be00cc57180ab0c0602b405480a701160224037806d011a043c56587a7112e1c2456786cf0d3217cc1318cb311122aec09183e302ca119c7778d2484c702a4053826302d917060558603013602b405488e90cda1c243678ab3186e11dc2e049b188f630dc56f89b1111130de05480ab0cda23a40568ad799461c22559cab307d6383a559c0a9014e01b40b6816b018203fa557c3eb10d126c6055808b0112023436d86d715961e9c5678655112d259622490ec905f0d5474344d78fce0d6c41f42a987b23de41ee40e181c207ec0e99042854317c44c8413b88d238ba055c2a90be22abc0198ae3013604ec35186a11a8a2b7c0558abb077e2adc1508437105d0a8623b810d013629bc04e8a31054232dc43887cd0fbe1f9c5698be309ae45fc559835d093a254c4a78ddd133e31d41e48d3723c50a8623b810d11ce24ec4a8899d0792127462d863702c6221c236835b10220a821dfc0dd088e0da46588f2c8157351456f8089011602340198ae302761a645678695055217c455780ab15ae325455989b120b203741168abf070a25940198ae3011a022c0449059045a2afc223806d00de119c559835d013602b405487cd0fbe2b4c3c183bf0fa21d5c4328adb143a43c43844965888e2edc50f8e8d126245f4308839f15a613041158fbe877f00cc571860301361e0c43486691586012c4b28ecf10e2201c50f877b122a3dea055c03315c6351456f8811077a2b4c05589b10136022c044808d20b208b41df40ab85522abc0198ae30156029c0458089011a0fa43c88f3105960b24334822b04a6098456190590a060374223876b186e0e7a150c09d14de28c46c2917306e6230c4868be322ce2eb41e481f7054209e26a2c03310aa224269dc0dd073d34de08586db0c69337e2e3902698eb329c66f4bf394de027423c847b17592f3e12683b6827704ec5e78ac317e6215c56f878f0f123b9c5694bf3855217c405680a710ae2b7c47486691e3a156c2ac84c109f22fca5e7c13b0112022c0468bcf159e0aa42f88aaf00662b8c301809b0a5a215c7418adf15a623a426b896510de287c74689150c1a35ec2608ab70eb2094c1158ab317af012c63a4965813601c43e687d115b61d5427785810d16374465c44d791d221843c18f1d1c9504ee15485f1155e00cc571809b013a28c45048a0f140e31fc65b8cc1194e183c3068d7b10e621bc06d84c10b362adc18487cd0fbe01ac56989650eb608ac1298ab306ba3d9c15684d7027612a431b4bcf80662b8c55782a9141a2adc368809b1966170672b8aba85532abc0198ae3015a02a40458089011a2b2c3d382a915be194c38486cf0dbe2b3c34c85f30b822b4c5068ab7179e1e0c7254bcf90d20f947074a4589823512506c69901ba35ac4d5cd2324b117060198ae31a762b5c6f38e8315850aa655782a915a62b2c0198ae314de02740458089146202342e086cf0dbe2b3c34c85f310b635b45048c7f0c1a221426590068b831e9c565803315c602b405487090ca22b0c42f8a0919fe31fc65b85c093271a6486f45c18fbe29146bb887110de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ce407c535985060f729aac6f126a94d5e3c6851517794d56377861ca6a74ac4310932101f14d462908046a69f111c24f532f87ce01640b24eb58a463ad42438489265d4d36851877c97431c745d0534b8a421e029a4d08307bd4d1e094931ea68b1f3c8bb873ca68736441ab82aca03b07e480e53419052209c8b5533f920622fa99ec581254d48369068424a32f465c511533b86fa0f84761533983ee2f9299bc35d1d9d4cd62908523002e011a999c1bf04054cc600d80170032008a997d2d71dce1dbc323521b8fa2486a996c28f17e2191a995c4a70ad14ca63e6900ca64f0b24163831506c14c961be83e1225d4c8e03f84ed0c394c8603d81bd0bde1c2298fc7290e4e010a98ec6f10c414c6e3c6877ea633198498bd2b10c414c5612a91170eb54c4e28b8644a52b1b8c94a53118442086c162495f9042257a885d213221536862f88da0a61f0a1c1ed530d8d3219fa985ce95202a070c2d6807ea6131a34345818b0af201fa838c65f0c411d8623b8761110d0c0e2238953143e416c24f8bb71ad60c0c7ed81ab20e14c1e24e8d0907314c161f583e900a94c0e326863e9e17115c78553018f2a198c1f48868a5ff0f841be911685df0c4417752fd848e1d6297dc81116e94be68328406a5ef09141d84f918ef63e443be52f59096101a172c2e500314bce22d83b6a5e334146c652ef8e2a46ca976c7810ef61e1429252eb851a09fc3ce52e999762202973c42b03d2065a972c3db09214b8e44092e188b24b7e22b807e8abf157c5f252dd88ee2cca6fbc3b11bee0eda4f8c30913e13ee616e8424806700cc7dc50418066410288bc033222d45060199140a23700cc88d401180660042693c0331a4d33260198cc8997700cc65d4c9f8066327a60dc03318352fc60198bf097db00cc5f640198066006200bc033002d006e019801a97d300cc5f44eb580663ad25dfc033177d2a8e0198aa294cb00cc5324a618066298202ac03300a9015e0198056983f00cc60f407f806601fa52ec03314b929560198a54949300cc52452db8be246ca5e6c26d17994b6666d8b84a5af00cc5f7801700360064023877e8d7300cc35c86b500fd070607a81c10c4133763878cdca5ab0c6c12e52d387ce3e82968c7210e4627ea967c31d076d4126019801b20914b366d28be306da3e7a965c03317d2200a964c5ad0b5e1892963c03304a645fc3ac85ad222d4b1631e8f5a88a700cc22952c3863e0c741dc52c1a4ba2fe284dc85b08d6426a95fc03314aa1f12825c0330036412a876c03307b61df4876877aa57b06ec8cc52bb8c824ae6060812c9e1b07c478649cb84da1c3411b873f1382272c5e4891b126e0f0c153849307314ade428877d1e824ad61a48290a5671884312865d09e14ac601986bf0d8601fa957c389003a31041f280c115054ab635a8690a55711dc44552a98066005c00d8762a54f1f243e1834505d54a960198019002e006c4d752a38f861f1c39692a186860baa94fc03309d640d43aa87591e7216bc18e807ea53b140c79a8e090c714a6e3aa875d0ab61c8c0298256a533174425c8582a52f00842be82eca52b00cc2bc807f0d66061434640d58f161dea05fcbe31b4a03540b880be98931e34624529382520f7a948c2471ec94a3e1c6838b13d146660f39198a51b06f4101528b8fa22c9a943c1f125014a162688534a50307a4346527b831610aa93cc5170c7d49d621b925aa4af11241ad849ca4a717942678534a493361445f88c7120628148fd5243920608fa84dca131132281c5e48a09128e32dc21b837119862fe48778f730812101c2ce81a50fa23614236820f2135489633f867b03b2489291fc127011d48ee0f680cca467260c65243cb88fa0dc41e5522f89a248764e288491d05486e48b883e817b02f40bd5219877a2c92640c04b1901483616687aca40f0a0416351fd8ca618fa8fac4d1189d47be147877aa3d33d5c58c51e389a2473e2818c4ea38b2c641b88b16a37f168c2c251b1a36221ba8dccb49046e2c0a547ca8f160146ae3ef8b48a333031c0ca51798fbe35ac5914e21963a2c947108b1aa2d700cc00b8cc8a2b71c3439d51598e1a455e26889c4a28b40a4701512f85060f5a88fc1c308cd32c66588bfea1fb00cc00c801b002e27f2878c5570ab2169c27a50ed83da307a86fc4c10aad428e1a48beea04f04ac3204bef80662fba6a1c3711a85001e14d8006a0131f3c8bc456f8e5615ba5eac36917a93d4e3c190089c731e847a947db8fb638e279bc3891e6d20b601981b700fd20ae415809910593b160528ec4a0231f7c7674077805601da137c02b04dd402e01f9198845b0e441164fad807a3eb22b7c56f237d402683b900a912f12dc44b4fb794be3eda803c70f23553d862ed8f609b131c3c6c447a3814a1e8a7f9c03f22ad3d8e3948f629f7f1cb48a24f8d8c9244127bdc4ab22d507560ea9010842b0bf410a4f798e423e323a5c341201101b62e8806c88731d2c21c4933843224ca7aec0c722b53cbe39291589e3b155c2e5855a9e1f00cc00c8017003626fa781ce83165d35366a68ee68663031c1984ee78066005c00d8019153d3a1e58982871721342e0198d0a97df00645f74e7584ae1d6a735c8ef133139a61f5906c9ccb37b41eb4e638716214a72fc0d10739392e32d8e4987e221a2711c37d0246) (ReplayFast.packedGroup 6 0x2e62819c487070a40caa16c4b7096a1f249e98ba708421a4c0f89436a85350a4a168b671b4e2daaa16d429274250b41508da7172951d617087c8a85f07c4a17547390a60e341c58bea9fd33fa45b94bcd971e2c445e68b3aa8e30e2c12d546f972a2d7c5c88b79173238a470b8f34a8db2dec5958b3f1b8a2bf29ebc37f27ad51ae9e982e10f8a1f24a34c57f1065519e0f6916aa8cb1f4459d54639ad6513aa30c02328b227eaa2fcb9516262e44594945d8fa249baa2dc61f154d1a0e34187c30bb620ca74dc6171d3551661508a00a8af214c7a38383011d304e00f858118254f469e886ef154d5156359807ea8a72dbc2f88b7aa7c30e041c18beaa7a32a9c9f093d0a8a317c4455544ba8962daaa27ce29164d51366858780a89747645b45449838a071c1db53d1954e1ab49e8544787c25012a22c3c528872d140868aeaa8832e5c5b08b7b1e6a2e4a9e8d3d10ea21d1c55385ab2196187aa1fcb4327722642a1ec229012150ee5a1822d163950e61f19404a86f176c00d543599862d229e8caa70d5a4f42a19c2870f0150c638587811d214f8600f84b5182537ce6f98194925f4f644974e398fae4f846008e38a85f025c0f48e8b0d2550b65b382a1171550a64e48c01191a283c42b8b6d1b162de29e8caa70dde4f429d3cb0f274e2e1a9d7ce91275d50565b78b7b05422e629d7c86f143e3a0439d93aea7a3118c5538d53003e304e6098692925f33fc65b886f125d304e0dd81e903292a9e23493d1154e304c651868d083e31e29ebc453076d304e9eb9287154e4f44609900118064c243468091137a024c1708415110243f409d87c50e4a0ef4787540b8f1220ca553caa7250e4f443a393d3091d4f1e46387e51b094a8ea0e941509dd2a9e5539287091d438e345868d21ca4f2c9e34aa798264f4455392870696502c871854b0c424f2c9eb868c9ec32e2c5cc83bd17212a9e23193cd28162a9c3458f610bb6317c03e92a2954f118c5538690a82b01f4953540b86963dc495153ff93f247644df515d9ce60d7440487d122b94f4660993d10ea24ffca0a940b28521242a0ac09906860cf474589210d22024420a818b09c65052a15c0170ba62482a14c7471d09509e60194090d1537ee1c18dfaa81f17c4a075425972e2cfc5c98e7316294d861b59360a847191c31f865b1eb950865a591a71605507e4188ee6a83b168425a84eea83720445a55419a2d632b43235417969e2ca41b58408a82b0c8403f53ffa7ae4ffaa09cb51045a2caaa08cb45045a2c7aa07c7d116ed50361be837907b54ffea0593ff091d28de81e8a3698b74ee45a28c5b15d5502e04b8e8b279936ee1b58dbaa7b7214c346868b019650229e8d3db18264e140c993d128133a2c25a8092a80f4d44321540586fa0ed28dcd1b9163150063249400a8071a3c9e58620a803190431f916b0252147402353dba7b64a1c24793ff0de24e149e59120a7ff0264745868aa7fb12cc29253fb818e04ba9fccb9710362e4a9fbcb4d169229445a753f587da0eca9f9c6e10035489e3c59226954f006c00b8aa709e926ce4d98880a7e306e48cc53cb81864f2a9f7c5f10ced24be5c6892f172d4fb679e8870a7d713cc27b801f154d4fa62a485a709ed4f9603d807d08c94f7e2a184b309e5304e609928700324f7c9f253e7888e2c8a79fc8631e7d4f966098e8b27a14f8e1c5939ca53b2d845cb8b9316f62bf459f810d25394f865108bf8a7b33cf49ec8b8ca7bf1cb49e953dd85c608a29edc46327a14f663e78b96a7af11a465153d5969e2d0c87c8aeaa7a70d2c1a187c4a7a311a4651868aa79f2c4c5a7800716514f360f881e90d1d4f2604b93c8a79706dc0ca4c13812e304c9e4c099091d4f1e2a58620999b0dac66653c5964a2c7c5938f3516354f0e1c38852a7832c3c5a590b1164900960128856a77f05a40b581bd01fd4ef638a8766a7772dac38a8b68a7732d142f88b42a76f152c9dac5430c7d4ece5c48b73170e3cd45ac53b1972a47645c853af910e2e2440d8b86a75b215c5c8539f8dc21a2a609c38b18261b849cf53ab87de0ec29cfc38b273e3d2420a818b08420084345857109e201fc3ca93ab043a214a4e5cb8d17262c5459f8b2b06d2272a9d5c09906c60c829d4c29704514e9e8048b8e9d233a445c48715170d4e961de8b22a73f1b849cf8890a7470ec41db83ed01f54e865b98da716ed4e7e9cf857125c54e7e347841511014e763948852a7371c8c7314bcd86d22f329cccb29164e2944591539788b201fa369c6d31022202c79789bea72b21ac4484301907e20f4438886f0bca06c4180904ea7270ef44de53918b5e1f0a93dc45324f54e3e0f380c702694e365c9869916fd4e2e0b68f3100b131c663880aca7131c749c3c6430c82175c621481d84d620743b351458e2a451292ac37f24a94e167a48e8b0d214e0e31280cf20994e066c5860d0be62dc2903c245240d4dfe32e9366a6fb214c1c08383008d4dee42883b4a6f31c743c39377848e30a29bac38307024d42327c64f23e14dce12783b8a6e31e043bf871d0f3d4dbe38e87870ef5493607a924ca637146c98d536d82360ff29b5c389070e24d29b4c7d124d94d9e38e8785253d4d9671f87cf22ed4d8e02283dea6c310f4650894b929610229afc387011d4d7606791a8a6b7192c93c40f98c46)) (q (ReplayFast.packedGroup 6 0x12c0fd49b785b651c416d8df31122220449487510e8e1304339879d27e24e14843868b0aba3a2c04b94d928b6215c5048a0f13b6351c4e9913b110e2214a1a89b728fd4fc63a8941d09de3aac95194c9292e511a951c6df0d150b6e6f98891110224a43a38aa705b61e1c9f88b13169e2204217835d25464daca828b3ca5472d3ca0e92a30f922cf41668a6ca7e30b6c6f98787112222044948747154e220421793f109da00449b593c0aa0b29b416694c1a9fe1f129e0c85914262264a6093c0a6d74dac42954c1845a3adc57f53f1a83a4a8c3e1880710ae284c44c8e4127832c0c59684771f290b6e6f98891110224a43a393c1298213b416d92a5969e2e448e5c8111c810b6e44094d124e2149c9f8829b05b63b465238a85157a2d045a58b45254a204442d85030646283c503907513a6329c36c86db054a3b443b580870e2e1c6460691ca85b72204a6882daaa07214ca6c868d2a031b3c7ab42dba4e23d5c367868d03724fcc03f82db257e53fe4038e40a78322043ce8929885e21ac26086730a96150c27587850f2613a400894d7279e50ec42c8a13113224a4408947f278124a642c8a131132283c48b8a0918fe39045818b4527722c641508cc7285a0d742988f9b094a484c0fd89290d5153f67209420a9f7043482e54f987ae05341ef54f788e22d024dbc5b31c062f8440d871523b200fc13087b103be0ccc166820f118208a44db80930dba02bc2818a4b201553d633091f0a9e706ac25254ef911253bca1a54f197de45ac1ee54ef903651faa76c5d70a4d318e6318fd2a9d71f4441f53db87024f6aa74c42f019e0edaa73c6cf1ea153965a6822d164d538e063804293eb25dc4fa54e188e22d3aa64d45b2992215c50789d3177653365a68b41299a2d2aa6fc1ef03ce1a3aa5dd4bb110953760798620a95b03cc98c52718afe49c2a4ec2e528794a8e792941d254652b43e483871d7e52740f7868e830b06149e554db86fa0f841d853f18dbe19249f854c1a83a13bc95187c30f9252fc03d801d2982025c41954d98372399aa6bc6df27e153561ae8a6ca9a74c641fd53f18d1a4fc432254cfa99e214aa68d39f0dc6061434654cf870e0e244d7822d13d14e7e2bf939ea87b1f14851943d1065533679a8b44881b1034204832f05a5532e44a8b08a9932cbc59c8b3b13a22cca62ccc59147d531e4e98dc8a98b037401254ada83a4a8ca5f8018a9374f5458c5489a67e08eaa16c025035e2642a0dc83f230b0d745864f6386e22cf271ecee71ec62a7a6f9c891285a37cc84490e50a96152437191850d1937ce448942d1c7a438c3678df327f72214444847128353f4640388849be72244a168e3d110237cc87186f12242525c2bc80110dc210bca56949b002e006495290592092412c7e889bc9c7b37cc448942d154e13d4279846327f601ec2a5854f0d161a44a4b87991cce466436786e10dbe332437a816518b7316c5a78b7916da2cf457d85f106e238f262dcbc3194e3d5c62d8b2ca90b03040214df3912250b455394850dc23a2c3489497210e13d4a448df2a10f1bc4843548989ea13cc03d807d0a96153c3c68e67032a466400e888129121bd422f816529870fec54154c1832a0b942ed868ea97f1f0c1a287c8a9371c9441494a10f8a0b6ca4d8620a97b2d245dd8b36a97720445a58f4b16714e4e00b90fd1e1e00649c954b985b652dc04854b598d652d2a5bc27d045152d600b90fd1e1e00644de87df22b552ce5bd8b6f1656331c57e54b1848608a20c2c09510660612a4ac68b0afe18848719495295f0254419535f87124d7aa56c78d1e4a1c949fd90e509e251f43e192ad00f620a40f593f2a7f71c947928d5309ea118c03e87c921120b949534cc999920a0c1eb83df07ce4feaa55c24f076152a636f863ea94f0ef459b53d1a7a24e14a458620a94b11dc59654a38c8603045f554a18e5a0b943e2549f8e5a0b7c3e454938dc61a320c2c185031e524c03f549d83ce063c1ef821f011d4db61ef83d726da010aa4dc07f05d603b404854998c86214c094872d0085525e345948b0d21525634690e3105a030ca49cfe3011d471674b91c4a9230f641eb8043051245aaa47c47d1661523611b8b00a10f4e14843948b83d64f2aa44c8530ee20f7a664c01719922fbc1ef524596a211f459f4a8782da2a1c9228168a90f2d445c98b97167e206c5dd4f69966e2cec7b48f4ca90b1a2c9e88462a9071a3c38481e1280552062388b48a8ff11c45a5547da1ca13c42d5868aa8f711c45a85471969e11c49d8543588e22d32a17c237165550b635b8d52a7e7005c0ca53d18d16438c04b8e8a9be701ec6f953afa86a21cc5ec8ea2954f2a9c2d593d128f612d425b942d285e4ebc3a893f2a8b720444058b8e9c2f4f1470b944ea75f2a9c35693d128f650b4a1784b7096a516c55385ab098213dc3ca878928fa1a542348e8528e24ebaa12c6e10bb94ebe9ec8e91275e24bc4e79424a8e33a1422b849128a251c4429547d88d201fc0c58ca30d2551eea2d93d1154e16aca3e947b0e8e1d443c190cb28d61ae2a3ed45b27a251ec3a384690f06214c1c6838b27fd51ee55394798b561ab427a54779d22287c5108e8113be1cec5c48f55170d51c61bf9470a7e71acc03f8853083e104434993f328a30d0c19e8320a86f2db45ca8b7928a2) (ReplayFast.packedGroup 6 0x109c3c4838d2a310fde55382db1db60f043a3878324e23a147088689084e10a41c682e7011e54d21e0cf2507ee0b6c55383c1296a3f3c3d38e6d12421a440488093083620cc3e347a7a83216843d34fcf87ee3f3c55382db1e4a0f04a5a84c12a5639b444089212a4d54ae1fb8f2524e2546c79283f71f9e2a9c16d83c1296a13043448881084e0e34a9354b59f7e1a24342542b8fd627fa736c8510d1239b276dc38b1db51e9ea0c86890d0a49c4367943d085a0b84173807f038652d43d3942aa96b382c4df543d871a105c0edc09103b53f3e792874724e20f0436783f705b62a9ca8d86890d0a3f3aa0cc69108361f22342c38b0d091e9e0f780cc87833c941fb82db154e1304601868b0d1a4c245ea857f03220b841e087a7084a0e2c4fd809129691e9e17081911806305418d943d0e5a54621e0c5431e4a2f5416d930905c21a340c8868b0afe300c1fb8aa70e8e1d443e288072a761e4ca95842506420e2c1c2928f069e0d7ca0c89fb137e27f44f989ff004621642238503141e281c50989d3194e22643b587a707821272a9dc2db1e4a4c2417087470f8a1d44a9d8321067e0d8aa9dcf2505b654ae60a8c789e4b0b6c55383f71e4a54aca9cc6cf20dd54ae1c5952b2a6551dea3b93ecaa6f062c23355338d161a342d0818b00fd54c642c8a0f13a6516c443929d277a4eb623b8b3a9fa32e549d68b989e4b0fdc16d94270d9e3f2c4908d53937e3b744fc43f785b62a9c6a98f2500620fdc1c582e90032064421643f79aa61c9416d83f72a622f5616d930908ae22021fbcd5307ee1c945ea878d21ca51f43e186cf1fa12f566a983f705b61c942a184c117aa54c63678fcfaa6235661c6885297ab300c7e743f79aa60b6c1fb838b18f10fde6a982db00621c9474287850f0e016479285431ab241cc217845708b20fdc984807f0d9e1bc437a86df0dc613b4a1590591ff24cc462a8a0117aa27926accd5305b635643679532aa6b1b3c6598ff8aa6731e41c695318da622126acc2db180635626a9c2db270a064c9f18d52aa5f175c2ed8780aa570b742128457112154a61c5951f8e524f741458018a9bf0b74114546187164e52a24d4411bd252ca279c7830f1213caa17c2b106994f7ea178b149f9f27ec4f489bd13fa26e442b87df1f9e28229cac0910126023ca0f529d88ee2ce2770c9db0f59399e2238efe912b2254588468585d210b22a1c2db154e0dfc2a186850b56186c35c84531dc24f5a342c2db0a8654a4a89837f0982197c89080ef0d0a1e2c429939d13723cbc80489bc8d0b150ca94865f224203bc07b8aa729ea0b6ca898ac70d0a4394a3e908925461b3c37094df198a546402b8ac706fe3efc00c82e3084a10bc1d783ab10a61e6c94e93d904460b041a7945b1d9d1a161bf86849ab34e544fe4d5393f2266ca13468589ce114c03f842505ba54622a1c2db06fe2a9c2608e670d2a16ac74d8d531ab2114c3a885430f1e109467383b7076251240c98685105a03ec0a682dd0c8a5182733c2db154e399c260951f09ea13cc9f493df00fa54a43ca87892a5554b640488acaa572484563837f2a4654647df8e91105650949c982e3084a10bc1b2945b274e0d3413082890ece542c4e78cb727d954a616d8ac71121549e4fd80910126023ca5a552588ee2cf2a91c1910dc61a3aa90c809266d4f769ee8018aa3f0b6ca89c37f2a254ec659e8477276154767df80932a371f0ca5f8832a75b3bfc50f8ddb19e22f849d64e6786fe168423184530ea2109467393d7032620b417082dd28110b6e16d888f1ccd537ea6f812eaa330244049808f2725542e5c994799cb22cfaa10c3bd1691399e16d8e67030a51e432f912128421e24a4a54e7845a2c8aa67c28f07ad508616d8e670cbe44840c29479284252568729496a843061416d8e670cbe4484a3c9517030a0b6c3ca94211cce139c32f912128f22a9ca4a94d1273e1b3c9c98f5110c6533c8408851299352140ab542185b6399c32f912101de0614a3c84e72a2e53449cf8f4701224e4a733c2db030a13d403d84631aa62a9ca6488631cce0f648cc86909ed3287c7408ddb1ed22eeca10418585b6223ca8586ad03094f6e5a88b931f822cfa0c2d3db2a1613b416d87910f061d1c0c294e7290e500c1168437164a2bfc7c08b16aa2f525c9c28e8b2a1b025c9e554e785b61d1c3c893db299d500e5818b4b163251745a641858cbe533c9388621030a539c34653dbaa160b6c3c1874727b63844a8645cd8bde025c2e69402aa2b2cec5c78f81162154363a893852112525ca8994d90c42219c1dc4e11a97e49c470853db85b61d1c3a887832a16395c3c8950d1d16025c2e985c927b6545430c88670769545631091f101ee080c38455138e8e214aa86ce431e8e54329f7cb93162a2e5c5bd8b6f27de2cfaa88c21b10a546265869189166d543e1be83e5280a214c10e8a82aa1b26e44d789ff137e46244fe550b85b61d443a390cb00f61e3c6ac941d1cce214aa84c3b707620fc407d4e678d22422473342db8c3e0b6a723ce47287d541e1368e9eaa0b21cc21b8d6b163137ce21b8447163126de08f916a925321cc43787d11d450b6e6f989b70f0e0b6c4488881125210bc3a3950509da4dac00893c1169e2e547e28b3caa0b50742778eab1cc25326a73868aa7e33e5458050879f3a))) (q (q (ReplayFast.packedGroup 6 0x2994440845906ca01fc2f685b10ae237b4a1b536d8eb6505412b831b24471ac44404fcf885a488c9b64bcd9f9e2f32a1fc26d1ce60da460591eaa86f0e2c216834d032200626b0c38d1ac15056563825514c950262c084bf0f861764a8d53ef8d7218927a7c37f03263d3c60153d18a2612fa4f9c7230e421bfc04989bf13f2011c047809113e6191c9e853e98d1a1a2c0c5857500fd4f464e89330a75f380c5cb53a78d2a3e22665cccb25a1441e0c98c0323163da2665c7230e42214438586ff137e01144dc83df19963fb27f9c91f1fe52ece5d98092a19732dc77f5049802e41227e8c385220d3bde9e98ef69ed31abca2a47dd8d5a1872226c44d0fb93d866ba8f60979b2cec593847717993d8637f86469e9f1a4c2d184531d37339c215834305d9324e56c8aa114c60c0c5cb4aa78dfe214a497c31b08cd24a6349819305ba0b64023851d0a851bfe3908723008513d65c88e0317290b6e0c284f505b616ac35695268a87006c0c8869289eb187c16d43f7a8f6221a1b1c63f0caa39720c2c2db0d620fdc7a782db0b56061427b83630f2a13d4010801f18be118c9e88695154e130434986b32332065404b80952a360a4c43183dd290e516c7b493ae87ef3d3c16d85ab030a13dc1b1879509ea4fa462f8463224a4f4434a8aa709821a4c359819100fe51d441585dd00360b6441593d91d2224bca2d93a7139e27b43b38261069a0d3c41f436385b616ac7a7818509ea4f4435984630d26007c27b854b18be449434a84c106c6065431f80972a361bfca38436385b616ac7a7818518be118c359807f28ea3a4434a84c11ec224bc649418585b61ac416d85ab27a21d441fb8185096a150c3c88021003e1d1c34a8693037646640ca807f012e0254a8d829305e60d8c19084611882521c494945b143e376ca7e454385b61ac42a14e47969a2d2c6cc8b2c93772c245ba8b77166609b49de46ff9c8e50522a1c3f7030a12d49e88693003e0b6c0dd8195012e3d3c26f84b30e8e1a54260951b0a8651bca2d8e41287d150e0dd91990df219121fbc7510e8e3d3c9e882db0b562a9c26083f70f221e3c865941d003e12cc74286930376064403f94750dba1ac40dd807f23fa4e3c2a146dd88a60dfca8445439056008414a801f0d2a03fc36e85dd00360b641a6834f062e10941b393ef1c2e518c5118899088e1274a2d85431d9d1b7602c86950bbe1bdc37f81652892518c510891728b6221c41e854388ee51921fbc2db0d623d3c9e882db0b561a5455384c107ee01fc0c581c71482109c1c5838d0d2650242c0857f05ce3a6c5f5808f13750fde55382db0e8e0fdc26f89b30a861e4c7a793d10d2a13049db86dd282926ee824801928b24cc236ec6dd28bd0fde7a782db0e8e1a54260941d28ea544c1fb9437282a1b766b1946287ef2a9c16d93d11e9e16aca0e84ef0e8e51d4a9581910966544c34a86730c523a143ce950b28b620aca318a21122e3abc36e801b05b20d7c1a683f704c210bca988fd08dbb444444381df0b6617742ef8845107a1b7487587d113762a84453553d960e09b4598553b9ad62c9aa9ac24f07693ee69eb837f061e3ee2a1ec70d054926cea3a82e10d0e15fc4d9918b287a10a2a99c04700861912a95c6931366462c1c69408aa4f1e0c3c484f6a7d72d045828b5b2a0e2cba744c3451d114f4637782da9e9f1ab416d49b387160b7421642db85b612d43458f4f05b612d425b830113664f44a7084b52a4e4fac3c49538a7d702549f58690aa4f1e0ca9c53d189ca197c9e8551f8dd21bac00d54ef8bb620c2a70c6e10dc6006aa4ed49d1e9a2c9aa5ac33f06761e02a4ecf4d1f9a2c424d9c2db096a26cc3455477a86a51fc5f089d3141e216ca70542f88e22d124d9c2db096a007c7a788910d2242244d954198b3a21c24b1cb3112c62bbaa05c46b16914ea6a7788849ed72db47b58b78a5bf11dc58b5271963a08dc583526f9102138496f4fcf910a222440d929c9e9f0b6c25a84b706023d3a7dcc45308493d3e7428f258d9e3abe5e983c09d130d043c044f399662cda1fbc2d9285e0c821e0ccb316750c068449271297e006a16dc3c105b6150c55384c107ee0c0421784f318061a2c34694272a6630542ae8e8b08364e7422b831b01323a24a3e846327b2152c3ca862117aa3abc11194f928ee272a744c7470f222f52279c3c1111e0b6c1e0830107ee3f2c34884190a8610bc279939d2a712f5674293a889e73f2c49084c113f227a44fe84f327da1f4443b8f4e86030fdc1e082db154e220418094272a660e2c7dc44f393f21f443c18791137e49bc4dc43019d123f2c49086cf098219cc4fc894d134e27f440587d117aa54647a7878909e6300467f89f30c0628844f6830097ab24843c18bd49d130e2c212822710a52f5676e89be87ef0f0416d83f71e4a300c345868d26122f5460a819108360c6c2bf82db1d121cb4a8f949c9d1315fc0488e890f8a1d1ca054f258782223c1fb8aa705b652d47928fcf12425064a05c7252a313f3e7928aa705b652d41e085d31cda43943c4943d10a53c9655382db296a0f043a3878324e250f463c43f787820b6c5538edb11020fdc601868b2612024404982e11a7a3a26419940b0f0643923d3c4230f910fde55382db1db60f041fb87a712421a44a8c87251d121f223d3c68921ca) (ReplayFast.packedGroup 6 0xd0c17486e10dc64aa24d4c3ed1e323f8c74889a900223fcc00885ed00a619ac3588553276a21f42d853b58ae215d429549a98d6222043e689a928b6536c1d8837f1c8d3f8e3588a5505b63f8c4404f198cd60fb407882011e313f8e358801110fa0e862f683a094d3224417e87970f3229a432886df276a1f72534c6510dbe3b54358868d2546118c7f195332af6214c1f0863f1b6212ec397821d14d154ce32886df1daa1ac434692a327a215e4008953f0fee29544168189076e0914a9944af895e3b727f1c6df0d621a3495192671fc655eea2d88871c8e11a48d78ac703162982aaad3ad19953f8e1f686510dbe3b54358868d254615e40088fe3105a4fd2a5cd2c30d71527e2ef883ca8d301ac4dac9b50d51476e4438983066608448ed53e18e5a08a276aced527c13f8e12793d127c2555488b801d0e5a527c7f194b928d155e61de8b6eaaef0ef45bd54df8716537aabac38b085555ce1a184269287250c1e45571a70a1892ab7ccff030955b62f88b309f8733fc6828fc3130555ae00e80fa9a07340c50455699b623562ab3ce411691559656284d12275556645b9558aac72d141b58b1e956f0e1c55b5561814a027c56485030a7945861ca861090ef1f6c43b91609b8f185430680df1b8d557e0ff93caaabb1144127837f0761556e593843d16994cf6010872b26795566026853eaaaf1cac2c08a24aaab54cc9f080e71a8948ee0ec88d0a20f0e34883923b002d49ee1bf927b00fd554e7b49308aaa325ac284554f89f213d265fc193071a441c65f842d0dd60b9c00b4bed8e5a0e2c5f6554d871a441aaa5ca1f0606552623c92888a0f208c2838764aa8f12242439048a7a31cac2c093d0aa8b0dfc2299496aa87028405184a2a097005c82555418b6e1d929cbd4971e164e5aa9fc0111101540e06e81faa92f109c212818b278528d63958a3484d709ac41280aca8e3167439d53c385c201fa9e0c6af0b61026e5098899141232dc225809b10e54e9e01f803d0ed14c565329308a54b11e444343a18af216c21abc357074137ae2cd886e814f113c05347dd8cba1f720c2c4c11bd60612565c30f15954a262e09288a15f16fc90044af903621646388a09141e274c70191d91b32170c23c81df010e232c486896b04ee12bc1088982815333fc65b80a8895f170c31584af0a113fce2d681849da307840dac1b504052f664ed8cb717b24e9c6104c8f8252144c0234bcd80fa4c523a7c0ef0c4910463a78bcc85fb104417e92a4989b20445e0ce41169d0bf67b5889105fa1fbc38f875b08222f0414d8793048e09449538a6520e615e403f81b90afe299494a868d0dbe540c7684bc19ed6224417e87ef0e3e1d6c2088bc0979b0954532907297831fbc38f9223085e0c6c3a7825727864f023a7c31b0fde1c7c12680110af24a9a17ec2fd082251c235ed45b1c810bf6a9f841111223dac5e0837d05fa0f8412983b529b611740088cbb0d761d6c3908723292e52142b88db7191e4a1c68542fdaa7e2f041be945b082222449d48ccb0d9e51fca1a871505fa1f3465d874f0d7a11741db81b70d1e217c2ae8bcd14110bf62088ccb286a4ea43ce8bc12a7e516c4488f6b2446004435d85ed0b62157417e44039c822d0a17ed47f10ae1c540ef86cf0ce6282450789db13a61eac3d890af1c062f8417e832f041e170ca2f862b1306100c55e8ff305a12f066268bc0a8ef390458c4c4d8822332ca1a947f0e2a1e4ca7b93a928b619cc62681df122e274c15287650ece00fc2808333222223425e0c4110f3a14b4a2d94e510b62214507891713a644446658e4103be51dca3f8333150a2c0c38a876506ba3e6c2e1883f0b2e2f02a9fc4112a25391e7208e46aa27332c2388e46882322442088cbb0d7a062c3f79512aa6311a48ec5513a8b62214367868c99e733cc4ee54fd8d461a846c2546f8e3e1604a04900103771a4c0dd8c9e880332dc4ed84011dfd4cde21b9336a8c7046c021545f95922a44468545986fa1d6c1da87210e4653221fbcb9310220fda857ce57215e3d82a2ac74f0fe2445aa24c0f1077150ae4088b38a7df1c5c3b2536d81c6170c4f78ddb1c05151e32385470c814b9638f8e56a5a303dc9f74939880e221c1668938888307742205281887a0dac2035149888e4132220c1d3028d10fe0fc8be4880310fc22084011fae3e1a7e7c37d1cae1c84391874929924dea7b5c74d0309354e444888510224a72665d45b110d2f364ed87aa93e71ae434649b396c2140c5bd441185b62244208871f0eb650244d98a6520e6116403f8579124254724d9c71f063651ac4d990728823224420889f325a22e545c886b118061b3c76e49f3979a104444886b10f26516ca1587230e42354c36789f2979b104444882db0f3a1c8c390885128b61ac4563888108b2115c03f85ed0b62332c3678689179a222c2348fce9997300c346841519951046a2d889105b61d6c2088b91172a1c549b68793048e09445af8a651102116403f914913f6300c9aa86cf0dbe3daa4f4c489090e0062208c89105b61d6ca0a822b28b64db4123825105620af45328881085e116403f914913d2104465c8c032502024402192e493d327a4a15ccb9180527a6049808f012227a4a78942aa2934fa42ba86f322914db644882db0eb65054a2d882b0f3a28749b6824b042e)) (q (ReplayFast.packedGroup 6 0x2bec3ee8b6d0d622e543e78b9110222b745528a6710d619cc5bc85b71dba220497085ed0b62157480389dd1176376c6d4863109e9187e22285f1172a2e444088add14ce1b3c36d868b0aba401c4ee89e31d1a24c46ed9165113248448a684f51f12345a257c7cf25461b7c328855d0d1a401c0c889db040627b4a4f8708836b05d45c8881101d62ca40c2889105fa1e5c0da8a550fee12bc30f865d22421f7483e80ed09ba326c4fd86cf1c82222c5a784690d09187e5bc8a55033a1f3457d8add154a299c435867316da16de06e870d0be235c426988110b6e26744e789ed1a6e345c41f832706b6361428388c68b6f037463f8d051af61354a3444af8dbe4c5462641b591221ac40ba8b9105fa1e5c16d83a111024b84626417585fa19cc0ba87cd036a2a7442c8a09141e33fc4ed8917095e3a44a2d8b8f0e76461c41f900717a6221c2c98ca921d648044be87a2895f22440da817505fa1e5c07581850d6229540ce8b2515ee21645048cff14be2a7456a87cd10d619cc2578b690cba44843ee917b038606f407684dd14d2398c4df44af90b228246828c7f01ba12bc424884b20d512be42c8a0918fe33fc4ba873b0472187a0dac2fd0f2e224407587990a5a05d435884af28b63dfc3e6829b10b61c345048a0f140e06d467f891713a62f2402d806100ce30c48ad883f107a4e9c6908d1704620c9c2db85e70952261c483896717ba231c13b850906de11d471947ab8cba44843ee8763a0fa4e12257c2fd0f2e224407581750f9a29540ce84af0a5a216c0dac8111412283c67f891713a634ac618915b222220f469082390b2606d230fc4d304de01ac4da902a895f408451f8ab50a5a12bc58e865d0fba153c3b144af8e1a215c4ba8a09141e33fc48b89d322b620fc41e8d2109a60bfc0dac5b721fd05d60c280eb11220bf43cc829b0f2e0b6c0da8e9128b6187c0ba87ab171d05d6a2d852d0fba3dfc440842f10b6516c5048a0f19fe31fc682891713a634ac88893a71a42345c6dc832d229a12bc0a784cb20de05d46654f7f964e1eae3d58856895f12bc5b54db9895e2be20dac2db030a03ac44882fd0f2e36e45928af710b2282435881b516ea341463f83a10fba2da466385f125c62d2c1b58f7f0e6e37826dcc2fd0f2e1e6414d889101d6061416d861f036a36e27c4c333201536e61d0870d0fba215c5048a0f122e274c9d38881085e4b844088d17222251dc7208b4527724f54298850718b70da48ed41b585fa1e5c30f818505b64f441d086df0ca2534434681b50e12151431f4a6585c235823d5ca0913b6401c5e9855d1b711aee1668c24830b061435d8b951722516c17e87970f32014c07588910d6219ac72091d9169e11a4a92926707ce0e143d5842525c217b443e82db0b624ed42a947ab859a0ce45018c25058227741308ddb17c1061617e87970a5a1aec748945b0ce606145c787cf0f55061617e87970cd6316c3cc86bb28b6014c4488a650f9e216c5048a0f19fe274c0c28e410bda4b845a64c5b85fa1e5c29686bb1d22516c3398c5b0f9a3e245c787ab94a221648c388851412164c2dc89db0bce1eac4c3897b24013e263e68a649e3309fc16046bb91220bf43cb86bb17223c6443e86b110220b6c1d092e117813c6635d8b91102222443588c5b14aa1fdc5e0820103164c240e486e10dc6039482482e708560e2c34885810121316e9118890981b0c6c18b82c08d771aec21780eb11220bf43cb86730cd630343e68a55149226a45328f18981b0bf43cb866b0d7610bc30f879900a603ac448867305b60e8497087dd1e322044606845f0402070c0b6816507ce040c42c8a071792390458c8c5b16593c6656a8a9d164a2da4a3f8b4b06d621648268a0901be34144a38e41111233966748ce4981b215c408870d062e0c6c5048a0f140e33fc48b89d3179234ac8888d171a42098427c82c129ae0f9c7208b19168a2cb4283850508ee30346ce4e478af24b8262dc4771b392b0e38689748d77187c075889105fa1e5c3cc82b7040222043e686bb14ca29a6592947f169610c41b58859209a282406789471fee0722532c2fd0f2e19ac3cc80530ec71d8c42b49a981e644823b1c8111412283c67f891713a620f42ef81848d77080403c807b0cd6014c98486cf0dbe1b8437186bb07ce354a0c2c70d1022061456146bb82d631548b58385090e525a15fce411a362cb215bca55110103ae17e879901d629a49d888910d762e4440889a905fa1e64a6d82fd1122220475e8b950f9e1e5c3cc824f057e0adc03f86f10b4a1a2a35dcb9517221aec5328011049e1d8a534c0eb1722204444882fd0f2e3f8c78c8bc0935311545e04763a9b654948ec42b797221c34115824f0e7a01fc4e085ed0b5a30d4aa7855281d7224417e879701d6197489087dd01ee3f8c7488c6b030903ae44886b105fa1e6442b8a0913b603aca2d82b708aa221c9d494350d9e3e2480342b7a8b63a4444087cd1d7a25d411594db1c8e0dfc9d1801d03264602075c2fd14d21e643cb88911352215c5048cff0d623f8c03d953f0f9a3c64075822b048a30c4a3f88890d9e400434681890ec503ae03d953f08ba536c62d86cf200203ac1c183810ec503ae800807b2a7e11741d883b7056e03ac0db87630d1e1cb43dd82289e331ac403d953f00f20dfc9cb927b2612) (ReplayFast.packedGroup 6 0xaa2011c0eb017e008c7b5874901d6218c05f86b900463dac07582551faa1ad43c7948f115e12bc3c8837b10c203bc2a78721032a1d6c29487cd1ef215744dd8401172d26ee38a8f55101227746ed93a3137522be3918f4490c309549bd92c30eb51d3e7b58c9f13f5153e0478093012222ba011c0eb004602fc79f80eb07de1e542a790e528fa0b6c34584e1100a186c961454f81d61e54a4783ef095e151c430874f070603bca9a86b88a8f28d40ca852880470dec05f80eb0f36151c79f8f4714d2130416d84e709ba153c3e68805063e0c745438dfb004626f44dc89e5135e27fc386873b021a0dc413691ff13812f368c48b4890c33d1ca8c437b817e03ac1f2837d06f63dac3c88745179a1ae43a4c8610c391d163a4874528b10dee07580bf06f63cfe3fe8e0985b629a635684818cbe18721bdc37d07ca3d1ca388f430f2a51f4a8c874f01de1ae41279404817f382405f837b290d02fe05f8e0901d63cfc3c8837b28b647f427c84010fa2380c6ed89ef1c824c52200d06b16990dee0758f3f0f220f947e740bf9c1203ac79f87910f1e02fc5b78b7b16c22e5ca2085f10a061c544ea892b0c6e040c9db8a68817f38240758f3f0f221e3c7b58673017e10045aa8b5d0e2a0dea200d45b08022d3458191a70fa2376c4f792d08803516c2008481134a41aa200c7d120d502fe1be945b017e292c5448ac116822d545ae8715110e4094234840122d2273c7f340bfa8b60f9405f9061168a12065bb8885110e11fc9b6848128bd41861f285031c822d349dc87151bda4f524d2c7151e6a273c65b89db1dfe44543d640bfa8b60df43e687e70fa21f94a2c8b4d14c62a8456c8b1116d62ddc126940f0a06480c0ab81030c6e26844d289d321d20a94443884b0e2e02fc83053b7aa623312704c0eb1e7e1e3c7b592e51c124ec638f93b128de515c429865b26fa357c3234e099e7e03ac3c792e51ed627ec64f88111c1239045a04e0990221e3c871879123962d149dc8b03165a2bac281826d1b2638243b550e387e219b40788201271527ee38f875b2812095412692a70afe27ec721809093f720cc4fd4f3faa66151e07585470f2a21849d8454781d61e6c32b85470c7e3b5495e85170a26214c43193b70e5a438c79f53b7a90a2a0a14ac0eb1e8e1e541be88530e5654646ba812900da149c6208693012e0ac49e59446824f1e6c07586570c7e144c28b8ed50a8e4edca388f4710a64af40938295290a1ef43e0848b069a0d9418a8317076d54cea8a8b6f16f62e345708a6b01d619cc408939716c21e54a99954f972e51ec45e53978be21344a1e91cf139e1f8c3f09396aa6703aca38950aaa2b0ef4a83c8112acd4f56662810327a9535e2bc86af0d155346115949f819e5012543c0f507e2199c543548f8c9a4ec24a1cd93021a250c4d24d2d89a20ecc1d880cf045634b2893d127161151c61f28f4706fa543c42981570e5652129f9cb89290247629cbcc7f272e362a40dcb43103639029f5c01f02594f568cf863704c226741eb836713054f46a478b42a72f4e5c30853b58ca64ec6680863f00da4af21bdcb0516ba2d4c5a08b2f0be20dec739481b90362daa9d1cddd1bb64e8a534cb5116c22c545348b3ea7470a949f55397835e51a295ec68b257a1a4a43ac437115a3b2c43a41b581be06d2902c11101ae48124a5c371086e2fe4235894aa7231fec125875aa62b2d2c5a6880925a322b458152a98baa1612951cb7717fe2be2933c253288d488e2f88b72a1ff116c87f4195812e007c2bd81950d25480618d81b900fd049e2a39201024e45aa61fc49d093e0c940e68c3ea4034f440218546a3b713e451a517b8b3251c287fc24f29b5438e9f28584a0d73a8ca8a50498bb2175425f80929fef2d2c5a687d11ea927465a58b41168a27445a64ff391f607ea737c7f31cdd3dfe7bf8f690d1539be7b492950d15031e0638e6f0d26168c3464fe3861e2f6a0ddc581200206ec99e4f8984a23f524fdc71f13f53d5638a8f549eff15fc5124e7d8afe2a6a719c1e503da05aa6e4c7df17f136e63468709233208047ae4d2b90de21cc21b91aa98b7005c00c87df137931362bc9390981746ac43747aba1c61eaa5e0cb6f16f635ec5954a698a06541c6058dc8920f2d2c59c8437120d1eae3d5868c93f71f14499875a93c710dc65b894717f2101c3e69064936b2b54ab08ac0915f4fcc00d88ae920f0dc420447aba796189230fc2e109e90c063958581060116de0c98e7d1ac113d63e28851085912be03c92d087430474021432793a6245c40a80ad064e20fa17ec7e11b0a01d41ce8fbd0e7218420dac0d704dd0616679900682eb073c0fd40eb81d60bf43cc879711222e2c5c3881115322b4414d867302ea3a445c48185164621644428a09141e274c7018be123b2170c0ef833311a218ac62d92ee830b216450789d317c236641308b3707c247646cc846929022cdc1bf83d682eb1ac45c388111c822d240ba87f719724c220bac6b105b60e8497140eb836a0614075889105fa1e5c35887ab030a05d457d80eb16522db444886b105fa06d427a8ebd172a1f3c5c8881115ba2a94533886b0f2e19cc2578b790b6e187c76e44af895e2f0227ac17505fa1e5c448818501d62ca40da82db172220445e086b1172a2e4440884f50dbe12bc0c5868c89eb)))) (q (q (q (ReplayFast.packedGroup 6 0x38e612994da9c6b093488d4cb18b3251a24f2c0dd196121861fb802313ca38d41f2837d155e21a40d9c861036538d671c8ddf96963964596426d84da38d46ef4e3980461ad44f286bd0e3e38e423891cb16722c3c1b88dbd12a238bc4f14e399f2629163348cec93cb1ad439880230ce638e4557906113ca2bac5238abd16962d0c54293b91632111c522871f1bf6287c1818d6b2442409423c86a1251137ee06e8e8d1262331c6fd839e9857111c1cd8aab125a24c43f287e718ea552a522cb4b169a3bfc50f8a2114323a346ed89df18ea331c79a8c2b1fed279621b80230d6a38e455790610d7a27948e58b2493cb1c7c84e8aaf06d608b41f4886910a61be41c39001140229144f24aaf8cda2aba71cc6b5238a38e48688a47157a2d2c54293b916322cb423b909ea1a3008c8e584370e3e471452f8a9d15aa2da45928b3913f651fc1168af7142a0c0c33683f3020624c46ff839b0456033c3ab81670402327a84fc3031bba23dc3b08eb09c73471435e8a47157a2d2c54293b916322cb45a684771c7141ae57c936915c941865b18b4514a62b245488b1f13f62bc2814c7550eae507484f500f95d227ee23889fa9fcf2d0c58c8b2d077e2baa71cce3906050a9e49f8cc1054d3e4e38f8f92948b03748c98a451ba13f3e1268c289f27094c8bf8c290fe606ea7b5d41d1e8b52fc49987c89c731c5447b4e2187e241b26fdc22b201d35d61f9906c8d6b0fdc6ba86b5120f472c5c346b58d6a4ed435a86530c8247f431486730a260ef45b487df17f228644a2947f120e40bc0948af7137e2b5454e8a5f1c8227eca2d8f471649241ea3f8ad5153a354c483847f19d248ea50ac37114291ad635a9507170d1ad635a8d75a8422d2a35acd371aea0ef45ba8b5b0fbe1ad26dfc66d188d35d601186691aea0ef455787df17f2288c44c8669167236f46238b0e9aeb19a469b8023077a297c54e8ad516ea2bdc3ef843710e2287c6ee94fb167251fc720945b13f62c9463e947093f710dc1b589fa9a6f2f345b44c1383c6080a5e6d57916cd2f0647b8302942b0c0c6ee8dbe93f703744ddd0d1060526961b8898312763cb2430c0fb07660ed49f2920090370c6c03f40fb818606dc07d47bd8cb6311a3d5c70d09a207823a7cb230f9e2c9a2e6c8ad15fd008e075888f00451006094815683c344a4306402383c203ac0118f6b14d1078601180eb0d5a197c53481e121ca0b6c2d685cd2905049e1ae93068047008c5b48127164a008c5a580eb0802153c5c3440180462e4c5a58ad5153a297c07587df1942287c7408e8d045a1e545ad93b509a23fbc5ba873b047217c456b806f0c221a8c06b91c0824f008c5c98b4b01d6049c5c7945b0fa21d3c3c884008e9f03ac0118b4b1726049c5c78b69170e1d3c3ca8b5b09a238e23a7c02316962e4c0938b8f28b61f44200d337161d049e0118b9316d22d2c075812716720dc423e84011ed61e3c7c993b116ea1d3c2f8819d21c6480c57b8bff1276250463f8cb7125601bc8778d3708fe3eda200c023024e2ce45a580eb08021e543d593b516e91eae0118b69170e03ac5a58b93024e2ce4200879516b613443ef837115aa2a7452f85f12226480c38887131c82252c7ab8bf91032076450f88cb1d1a226c059861088032e4c5c387df15a62c3a093c02317262da45a580eb25ca2e1c3ef812716ea10043ca8b5b0d6b51fc56b8e411eae2fe435186a12406206436d8a231f6e226492b440181d60a569729470824f4b9414a812686bf449c5828b0908022c4205fca151d61008e01180eb017e1e3c9da402381d602fc7b58a6901d602fc3c880232826008c07580bf1ed60d7a200c715031d0d7e3c78791287650442f8835f0802153c5238abd28062a145818b4110221c7c9018447031e49b43e687e70fca1d6caa5822b126245b22a7c79104591006425836b148e2af45428b0316822044901926d054a1f9c3f28ddb2a950d7e8e58b18831f40a415240bf81d602fc0c781e18d5a1f742a491d1193607843d5418f817e03ac3568a690f56439484440bf86be03ac0c7879508021abc05f435f81d6063c3ca867306be4f642a791fd09f21ad45c68b6f16c220448fa46b5877a4fca2a7c54f28424f64a2d83bd17122d644d28b7286bf03ac0c7879506be535c05fc4f7017d063e011818e880303ac33984010d691d26268911288031a34345806d28450d7e80080eb0f2a19cc200835f0d6b54542a7435fa0021a2c429806d0e5a191c6ba8042817f02fc34a93d91d22008c0758673031e1e549da881b0a56508470b836b06bd14ae5358ae10a562e321afd1b1077a488a0c7d41328420ef4a7340bf817e063c33980eb0f2a4ed4408835f077a52f22a3c66d0e02059a257c097295d0d7e5358ae1171a2dbc5b0939716f5063e07580bf0f2a008c1f48f69276a1acc2a3840110a61cb4a8c84af0202063c2bf86870f7a1f04066812527260a0c1af92150699153e5358ae1171a2dbc295cb6116f620449cb418fa57a1a4c1ec83db031e0a0c24744af87d2046c33683db0e020ae40b54401870e0e24a8c437b9c422c8a154cbc115f906562d78804817f03ac43180bf27b60ef45e640bf8f3603ac33486af0dfa02fc428872b0e5a055ca8c811b257a01542bf8553025214aa05fc853070e0e24a8c8c130b024af454d83dd0692) (ReplayFast.packedGroup 6 0x1e448e88eef00b2080c336886302d11a1e4fc89bf1b3227fa27ad39b070a3a1439086ff26c5076e38f81db0d663da464f947505c251ac9cd857f0d0e160427a954d012220ca0edd00118061c7c9cf868d26124e6c63c84230fe6076a7d1c759063a1d5230fc88f2b26187cacc8fa32b4b516c68d53cd8322524a7d1c61f012e025444793b51f46565435786b31ed2424417095191ac2441c22981009f47223cace93b50ce6187c69b852b2b26566404b80950cda3e8c34a8f6921220b84a8c8d61220e039c21780cf2b413e8e0f28097279a3e8c38455a190e6287c74086fb06f556669858b388df70da4914452b8a562e4a30fd5932b32187cad086fb2b4711a466546fb8322553409881f30df61a32ad0d3b52122023cacfc38d18f156769da81912a9a1a1404753b5812a025c9da461fab26566430f945b1bda564cacdc1912a9a04c40f987010d1956560c8868c8c3f025c04a8833032215bcaca81fd03ca327c30f807eab33025c33681ff2b2a565c02c95991c6607b41f88165234e03fc712cc030d5e3892accc66d2b2e07fc0c8888f2a9a3d6c336959700b21a34349885327361acca0e837f01fe3e9c431816cab2f0fcc7985595812e025441981910e3e15bc2f787090d663da464f82e128d613d2ac9c191070a12248c58f692925515e9ec9456ab232c949d28b2aab1f01ec03c8804ab1b298c5508ad917c9562e52d8a9915a22f92ac4c5af1005561e12f8f64ab0b2cac59f83691656378457e51c38cae470aac1c12307d651f47d054f1891e53c2ab9cb93171a1c3461952c590a20f7a1d5c37f10a6424402381931fda1bac9628017019a0eaca11d57308555056320863f023a144c37f8e6317d540be25e84bb2845306660c87c688030dfc429902f07ca1004707821d28de1c84a878acb01f65052ac0c11d0c8555fe095916a9db32fac0968ed8a847508c349509187164242a90c0dd0291531e31f8641298e145ca90557d8f2a1ef2abdc79107de4b2aabccd9d163955de6208d0b198954d65f79326aa670fa48e1543f972e2cac5c98b15287e2cfaa90cf5d237f1a4c8df868caa2f2e5c5959365162943c62ab84b721e148363e6887d241944be1c28487225d54563e788acaa0f22042d892e0aa032cdc3e78b3aa9b3070c0804f6ba2ba4a748ae8edd275926e61c6838b13f23dac7e889b9287e26faa63c63f0c8212e47ae8692a95f121c24491c0a94f18fc036868aa91f0cfc1645487863e119a0cac31f032935260918d48a90716b427b502f870a40bc09183eb1f421ba44f48156a8fb342c1ed546f808601141ed4e118e3e3844a2c8690a8c31c34696488b88d2222aa2fce8d1af551660c58c9ea757094c9d55457970e2c345c69521171151061ba889aa82b0ebc215540f917a2daa8aed45b11153fb60c985b718321a4a655c5f1195530662bc8452832b20140ca8c189eb71c8c3908fed13f227f44dc915d137d3d3e03d807910051a0e1bf8f4f03263d6c74d83ab019915be38f87f10af252fca8d8e110d0615bc34981932a3950263c883ef258d500e38f87ef282a4fce3ad82db0ead11ce8c582ec84c711cc13153ef870a0f5a282c50527dd4f760c5842ca7b71c2c742476186d21d845e049c7870a271a8bbd1771be136c66d8909ca7ab0d5441f517da2fa2c3a9dbc66f188f1e5462353b58b02150a9d8c5810f954e8e444888508d24e4e4038bec97830da423b8bc0a62b06d41cc529180461b3c98a9290a723223c5a5942116a14e2e3c8917ea6f319b49acc79118f94cbe3348a28a64355dc5b95315aa02008a986c8450fc2179a985d4a7167d2f364478bcca597094c71a92c385960b1c19d8298a56f1c4c8ee889b1b0a23cc21990531d814a5e13080aaa5270f9c9ac52919c162d2a3b0c76123d54a3e3678e0aa51335a457a4a01802e006c5005249927a1cea500c019140148ee3f1823918612f561c58bd4a17743bc85d49e586d22792200c01d08011d163a38744a3eb0e348fa52238be64c3288dc033223548061c49292a3ff3e0c92442fd8fc60bf2771c8511dc53b167c18ec497ab4e745ea4a1588ee2852883c193220d3f6e0518fda940b3e0c5024401871210023a2c71d0e890d8e2908362a3eb2144a304e9b86fe3a6a8e0c01b2725469e0e29320a0db41b49c5518186fe460262dc01b18b53ee603e8fb8a313186ca8b516987164f728aac02126f1207638a881c82cf4cbc0b3512980424ada6e8c36b1ba126a633089a8a24f1d7ca2d511b863e4c2a4abc72912ad44562d792caa1a31c8c9484bf1851e2fc2857c7232721427e2c690aea0c3026494b4ff78c3645527c9c41929b13dae1bf928e947b12d451e4033863e00ca138cbe31b0a2eb41388bdc9e27028405184a49b731fbc8064271902a09c43b3446d902a11b43b34c8f90262eb2553c71f0fde1d547b587568047223c011486190fa3c4c00846bd9b8a2cea35acb6315de53ec598438f8b4a2002064c6570c82323c31f402380461ad4430865310d203241f295130e3e4ed476a88528193218435a80230ca621a432080c9079a04a455340c990c2194c32081030d6a008c8fe86bd0e3e4ed442980c9071e086c3ac87570a821fcc7b48db88d7b0fdc35e8b19165a2d343e88e7092872d0c5b48b6315de2cc49e88b53160e54f408685030796250c49f8849298d)) (q (ReplayFast.packedGroup 6 0xe6401d8d8b0ec2550c0da4c878f9a1f1462ac70b0fbe50924dcca01052e04cc2348673111e0aa44dc93e7088e48625eacc77172528060998469199604cc234871f14024f4c3f98c9f1ed2062c651868c9767508c6b0838b0121280638f8133052e12443718e6f28d63da49e642a996f629ac5708b3f16562bf41718dc5088a110c49d8c7f055232c4a5945118cd2014c1f98e33092202642884297826611a42448487111e0a5c099846915c6332a27acb9308cf47645cb4297a3821b841af8cca84fb2e4c5c68b2b22ee2c52099c27d0266223cacc95a504fa537c27a888f2a9a0a5c173827d026656644fc89b9085e3b6c212951906ce400470f86950f9a119c57e82a91c763cb24dcc9f92b3234dc171861f08ee27949d28b2489eb0a5c04a809904fa04cc0ed888f2b32144423b8d530d9e13d46654761970e296c54c8ad10ec22c8a27ac2e72a9a13d476d84252a3221442c0892f9c5e1f2a27ad54d05ce24bc0198bdb09e924beaa69001182a02449ee872d1eca2fb2288c6690f2a014c1f9918f0e0e315214bc88f04fa04cc14b837bab4a5662171c47726410a5e14b888f026626e48e086e10afe553417195191db61a14a1f8fbe85c715fc37081db111e09f409985110e56400451a837b0d2a1abc7b484c1292e51d41b387cd05c6119eacc89f90c3e11dc43790cd17fd0b8e5c98b8d05521c34643873a852f09f409981db111e56649db829708ee332c4dc91c10dc25534171838b1db60ba439693dd04510b8e2f586e12a3214447178f2284fb04cc0ed86692a6609f404a8467111e14a4a2d82e31b6204ba171c52927b219a4a99838507be3a141308341084a10bc17194568a530e141738f43085a064c27ad0910121119e1c283eb111e0f5c1ec908104c20d0408d9519084a3d0c742842f27b2515ca2d82e3aa2e3b8c592926d161d09f63349533070a0b8c447959323821b84aa6812f04fa0f7a171c6692a660e141f583d704fb0a4c10b821f04462f52099c1db0cd21e3c44784670266015413e8099012a3c3c8c786fd0de6300c29482e284fb04cc233888f03b61e3c13e84f5052e4efc50086e12a9a24ba27ad59309ea553437080168b6f17ac384427d88ce223c38f8e850b6d04ce23381db0f1e19a4a998bb3012a04cc13e838d03260334a6c942284fb09f43908723012109f604a80992a56024413e824722d154ae26f8fa31ed24fa4a6fc6cf1aa53ba669880909767076c334953308ce223c3c785b7277e2804370954d2ada2ecca9582471e9e54743ac8ee909d2537c03f556d8e421c8c049552b9d3a2ecaa8ecf4f290d2ece5d984df01254efe371959a8b6f26e450086e10b6d26e6371959c88cf223c0ed878f1cd24efca9589b901323c3c171801f071a064ca11918b085a119c03d94af9ed21614a8e42e39eb655b41c582e3084a10b49ee818b290e1d5a787c0990e3e0b9c7878349295e55b4698c38d1a6152bea578edaaadb3e9c26f80909e1f0b9c38f8aa3071a3c3aa57c38b27ba45a2787c2e70e3e2fb43e58fa7096a02424dcce69052e1e3c447952b1e1e1b84aa6892f0b6f15fc2db86b31c223da2497cf5b125e26e4a5784df09d21d4cab68092a95f1d647d38a1d295d26e63aa875709be28744dc8424925f56843ac87551e9e24baad0c4df09d226e404993dd0eae55b6a6f8802a7bb28749ee892e9e1f3c3c72c8ff8aa571b8c0c8959d2a9a4f347ad8f692a563e8a9dfce690f1e19a402983f32ada025462a86f52a9a04d49df556da64e0a641238ee914660b2aa8ec41b0d2152be1c58424a8b30dfc67384250316064c5659508a87f062ca4346dd863a1b72a12cb7314b62a645688b230be22f029b1c31d04b94c865bd8b6f165641264f28afc9c2f00847d34a01a1fa4cc45008ff91d8e0efc82c4529aa9a13d20edd2910a521bbc0ed4e118e3e0b8464f87c88a53076c3678d5303b61b3c294906e938f0e141f489c71a160f62294c3850a52076c3708f43111e52bc7428e6d0e5a2484a8c452983b61b3c708852920dd38460ed8ae32a7114a663c90911c220e342c085289b333e8c3aa85a500fd3326ab68b3293f34c845ba49bf86d235a230fcaf7077a2bd22dbd00118061c7ca8e94590d1d14ae5c98b971b322cfa294c9ff1cb226fa1bdc58120023da4019947483b7223c0ed861f2b325694acc86731a6e14ac8488529071a064caa68c0310a611a434a85b71fda10bcad080cf019a040c4398a1f1d0237746ce837a8a535464395858120021abc27b8a9b146a4124294461f93f2568c74289f903b655a4447882b070a19cc69b852b0c3e3324a8c8227044610b41ef936327dd3326a2d93d9097612f4349868b0d2a21bc50f8a211bb6245c66488ad27660ef45874cc999921bf4a1249f9911e076c1af46878f362aba1afc3851e864244a8c81932a9a1a4c2bf94ae83b70d7c23481db19950d7e4fc8f690d2a076c447954d273613d4343872110a60d9c1bf835f0f2209443ab87cd28b6332c94e93ad0e2a385c4378a1f2b4a376c5998f35165d385e5bd8b6f16c217c40c7435fa8b650fc70b8ccb253a4eb49b4835eab4f5694a3253ffa53a4eb4700ce011c514d8e1f5833093f3300c0ed939b13f23a1427a872108d24ffa4fcc1db2736509c346818b0d16300c30f81350d0e1c842bd857527d2214c2f78fa306fe) (ReplayFast.packedGroup 6 0x1f2c3448581032a2eca4fec6e320b23b9c87e904b100e316a239c473085926f6011825b01fe1b8c36e8d61137a27f42004a018cda565a4fec82905ce1f2c6988581008d26f637194e1002e0112200ce85080124a619f833b0ef5151e1a083450ef5100679280fe84b703fc01180992a5e175c2ed87790f16214c7428ade81ff008c07f87250e3a223c9ec87290e4e096c7128f2f0122023c4fe89bd10621b4c96b8bd90f1627b4456904a84b7223c01180ff0e4a1c743948727012e026404981932a9a300c349846909221a542ea85d108021e2c3c48771255e221c12d901e88031dfc1e786f910d10b6659182b596e62cdc6e28af48553545c5c640ff940203fa0edc52323f903fe01180ff05b2223c0ed87830ffa0b6c5d8840084b73faca0793d90a5221bc50f8e81293a096c26882371609076e447802301fe38ac04c80970ce614442b7868b0d261abc7b481931dde024c0ed851f097e1de42e782a91d0a0a42154c779100e130434a8261050e04d4429854706ce0aa415a84f704a21d5c3e6886f143e3a346ee89291b16258e68d8b329253258c5b142b58cd2156415a88688a873a043a0839511ed0b662bf88271efd03fe73180fe84b7503c4438feb19ba31520edd35123f903fe447802303b638949ca80ff0f161e0c715825b0ffa4f643c4854310a60e1417182d90322108ca0f89290d2a3da4190834f10de288448b8a1f1d0238f441f4929a7d21a2c19084b929690b6671293950f161e0c715825b111e1ff4349868d09723da449482d928a210a22a1c88f004638ac0ed878327b21e243c5842f10a60e1420c8c150d261a542ae82e310e6287c5108e81122e277c71e8887107e461461093ac85c7384c59f40ff83b6223c01183491c5638949a88047190e12cc25c85150d663da42a1869301fe02546b08ee31f46223c3fe93d900461dec19f88071ed20b6434a8e2b0ce639bc212832106ce0e14115825b271e151c17182a927ce21bc50f8e81088e2c745938d8916350aa659f847705510b8e1718873110e287c498839925bd0b8e1718b3e8a8f0fcc2a34e6f812a39ba771c2d9012a38ac19d82851f4e1ff412d83211cdf3e4c4294e3d9fd6527470f940f09a238ee4058b5c9c3f220c7574e1388ee14a26acccb71c2529962a0870883b7076c500c38b273a008a0edc02314021e0c3c5888f03b6554c7158d591c3e300c5328017006600c270fce1f100e20a482c90fd2096316e62d926c9c3f2a7c2c08a9a9403223c01181db2aa635646b0954d140201143f98581003620a454d4d59a76a35640474dff80f63ca26d8c2dd0855358636e8d0b183e1dea65fc34b106132c62688b54808b0114023877c990f1a2c34681910dba12e40234bb18a3e2ec205fc35d017d31567f78b5c984f2c8c1b48b3694035534ace8031003600640238a0086931df43bc8349106130663c582850ef928069a68e3c938f145489449299062489a3b0c80b16d51bfe1f48f2a8dbb1df485187788d07008480094268adf17542e887788a231dec2ec877c880347d4429435f89d24b8218bc29722d6271a14bc3e9225d076e03e86af2611008e04e86df0046194c32091fd111e076c1bf885309760a5c28b8ced08020c5cacc95a506fe214c7a38fed2a310c5e4298c79018e3d6a14bc6df00460dfc8fe8653294e01b435786b31ed21a4c22981932a12092402341db813a1b7c011888f0ca619048fe81db1a6e564414b85170a260d7c4159569008e0e2c42982270446568c1c59437084a10b418b953686bf040c848835f2a325214acc8cbf071a064c08e910706d211a4a1183c5085e24ec6828133937e04ca14bc2972b46027436f8023111e47f40ed8653294e1a5414b837b070a4f64036869303263da449495910a221094217945b28ae09f44378a1f077a45f2288c3851d0a0fa455b84bb28dd0a5e04e86df004647f403686930326194ca538f691252223c0ed909106be5464acc902f0f96201c68d41db8dbe47f4329939b03b6505428980c9298e567c02341db8dbe223c8fe84f90ca61904a53806d0d2a1acc7b48e110d26064c37f8e850a564ffc665409d813a4a42099c61f15f90276099809d03b611a4665888f0a220a5c2b78453100a01e453286dc8adf1abc2bc9523124242fc2488c270686546439587ca852f14441bf82970e5a1caca8c81931fda1b8437191c1217e0d0c60c94228a231c7c2b782970fe63da493d82e70f76548c24841db813a144409981db28b2115422984512b32569435785791242566423b8cb30d9e4fa4a8c9393110d076e04e85110266076c3b0868293731c543d6468386fe388499789b9003a064c8c586829373223c1bf8f5b10a51d862b79544813b144409981db0cd20f94ac98a29013a11a4a388cca8a5322f45cb411b82961c2204ec1db0cd20f944348a29111e0dfc1eb83d928b2114c22886af0bda02741bc83b50236052c8e886e12382524429484db0aea1ff49e04511826629140ed4297a7a651ac2488f690dc64c22099c13308d2332c0ed8133052e26e42888a0108d2223cacc8d3717aa27e42f88d53190e31544439021176e0da42238a1f1262377447b8dff0ec21c3411b8b0e98ab1f3462a93d2990f1b3c2f884690922025c41995950d2a3da41708c87110e21bc8108a1f14460da473f84471d1a24c46ee88991556))) (q (q (ReplayFast.packedGroup 6 0x1d6aa95ce43115e38ac5f584e52a5640c2817d02f14d1572e7c7852120ee1c743c18f53042e0abc61055c98cbe448254fc889110a3d441e08469100e0dfc3928bed1e86390c54f53c1886a4f02ae3c7251c554b5e1c0939ca1031ca4840921901264b5a779cef31e59571605b8116ab872d8457e8b15167e2dbc5bd95b70096364c860853aa36b46d459f55c1885610940f490beab7f11a421294a49da73b4caa28b62ab7b201c15f54a588e252927b9cf7328860f223ebcb7d170a1f5c5c055bb9e762dc2adcd2590c2256de5b084d1171956d623b8b349da755147695569aad22deaad9c6e70ca61902ad8cb1b1ba22d02a3ed5a1195a025c95c4c0f87d63ecc60781231bf20e1c2eb848d28f936561b48d949557111c555511fa316447c21355af83de18faad6c9531bba3d447dd923481f3190c31f81ef01f13f96a7692b89b2b10c47f28d94926b4b8449a8426ab572d246908b4aab531a5480a4db1871636c2ad0c64d227e30b2a76c09703de32b498140f9a57204b4310801f0d9213c2060c62301f2030400f8c2d29da190a731c6671cc501c63f08070ab3f0a1c6244935871a24d2acec22b073d45c611b87df22e1566e27e8501175d56562548508a6271b9498955939a0a260c8af839f06de2f742228d849377111c4dd50df89f2437aabcd1a501ea21fc00884e70c4d55b6392878b18295346a688610aad32ccc4a58b44887f15bc2c24351893a127c1a8843e9cf3229c4b685f11fc218cc73c800b0a15554e03f8cbb1d9155365c88be1172955162f985f116e1397e1b78e5eaa6f1c743c28754a62f03dc0e3c0790cbe4c5a0e0c0f707ca34cca0283b30ea2071c313416d81ee0fc433381c102d945061bf83b3228203dc18e807ea5db1c743c1851125d950ce42894328beb111c1ae85f50939492e22384771ad60c0c9258a22aa6b11dc796952f9bba0c0a844c22110a214443bd88290f6a422400c552b8e3e327c3ad8255049a4a9c2d1807e9fc73f8c99e552783a2073c1e25523a7ce2db299bcbf9266e287c5888b0d160a3a046c4474996de1e0c3c493d924f62e343a48b60aa3309543ab55178f0e45faa84c2cd137153f60e6819f0f4953664f68846a99b177c5d554c795d626fc58c520b8fca482aa5cc86b27b221baa5ac35d04d21e942514d19930634641e154af847a0e7a292c4b90a49525e4958636a92355e4598548f988632b43aa4c7398e6215a98acc7f1a0a4c5430650bba1de53f485d4275902a09d2a35c21f052151663948a82a8af1c747155451819e4fd2430c25310c2536a176c30f05d950fe1ad87d5107d50de8888ccf107e20f4909882e84eb09d40565277850e4dba0b1c03f007649dc5484115822a058a1acc7d506b220faa12cb4d08d62ceaa0fc22b282b033c92a540b8e520a0428853ff89a200929f4c36925b54f9e5af84d117154f76480823aa7a7550c4178be3086612729e0c43317c54bb638e92eca77f1e0c38e86dca76b00ec73c53a5a39a278c4a853958e4a1e2c62d524f8f1a493a8dfcb6316a63cd45b44caf858a09846574693a37e1a4a9c9c05305894d3655a910d15614c866328b8c856b0ad459152cf80664b3a984cb8d1a3e2e4a97ec22b27ad0b0e1fc82c2a57b1e4c97e52af8f0a1c747d151bf8ba212e48df5023849a408a948d53f00224b3a93dcb970e1e2e32913c515097d0ad659b940b056948663938729012147d65938eff1655470612a8fd4a31f1c7c7d1517da1de497492b5177970e2d641528b72a2d31c8c1258756a20f32ec03f888106361d5a878c41b14c22202608c8571822456a864c71d0ade3a2c3aa8f4f1b3142063938729011d412e4568b14a05f1d3416d4ffb965e47345824fed8f9e461a49ac38b12693dfe38e84e52736214c1c680449eb712e47a04f2f8e4e214a794c38727393c8e14393269e1f2c545c68b5116560d7411b843106d64c1a777cddb29993ba642884be8df7111c37d42a3888e0a8c1b490c89dcf4f9ca2b4ee38e3e4a7a737d5352146523a731c0e90c452e7633391f101ea0fc4a5c866707e22e7416d8868943710dc50d893a9c7b198c6764e25a1ca1f1c87284390f95384e1f7955c99eb0f1467a934e9a6310e416d4c8789ca3e9a62dc8291ff5315629286dc984330a47d3825700fa13ba60ac28707d243b47614bd990162ddc56b8b5c97672c0c5a68b5126d22c625d8c56f09721b724fec78b050e0fa406a80450efa307c25c83dd137a4af212dc02304b60b6a4dec6f110d124863788daa8eef20a43e5419587e229da023c02301fe065439387290e4a011c0c881f113791dc638e851b0cae43c4321886902a60152231cddd1b39011e0118195008e1dc43c5871d0e4a1c9c42880ff0d9e1b843bb84630326005ca118193002e4abc44784871bfe34c48c594ae8eef03fc01181950e4a3c92231cbd31e5d011e01181950e4a1ca439380ff0dbe1b84023852508c6342c65f877e88c7118c96b877f01220d046984463a9de0d147744047804603fc0ca86f30dde1b8438e87250e521c9c428866910d2223c2318777008e4b5c0c9892128463f2c2c2855b208237fa231c5590aa201042318920937b0254047838d08e51a2623b8b3e8803175c2ed8778832b223c0ca425b8b5a549a0cac02327c6008c4de87830f1638ac12d80ff080227f4018882905ce) (ReplayFast.packedGroup 6 0x7bc95c8622ac7b2c842f98b1ca98f11c45a340cd819a023a092cb2d298e2d0a021c12500854d965ba86d116fd44de89b8b7ca16f195c3c4851b216e176cad74bc786fe115492a842b018606dc5e353458f9e22b44f78cf110ae4d945948b19268a2c84b1e84c120114d169b288bd08f211ec53e8ab50f9e22b44f689db184a401c2b18bad123e4d1411a822f05a158f6534804692ff2c6c6c48b1c8b7f16fc168892512fe021c36b909ea68b1c3c9a2563b8da23d5ab1ccb03059e2c42b1bcb5d29ee22f2754cea9091e1c2404b85eea1a343443bc544987da5122b1ad4752bae175451e563380ae475e38e83ef04a6545c165831923ad335632d8e05024633528ebc25323ad3f3e01087231f9d58c61c0962f8706023ab16c0f107c60ecab15c7fb2a3158a61f8866d2179589e32995d916c5334e1ae843708e2334c5eb52cb8f224b2c79887590a9a015ab12c78b0f790e361c6808ea92f525c4934f9180421ca47c856238cc63b8ab10c71f0eaa1d5c7a28a1d2b2728f42ea87c49eff1c7c8488c791f4e0e34272808e9cbf3dfc7d34e178a221df47c893fd1c2d37c626a839d00ea0e7c1b7844523750bf611b870d19fe34146f8873f09aa0e742cd84cb109a564a0a7c85b1412341463f80dd0fc6397c012814f109a0bf272fc0dd00ea1ce472f839f036246eab0fc1e503c60f7a7becf7d10dd58763c683e92c3719a443455419026550441e56198e1a1c4c13c494d92a6287c92b85c11299416604b9058ac2f2c84b0acb17163e3fe63688cb29ee33cec7388b34899336942648be29e4f0dfc2154beb8f8a17543e443ab904e3c9a049c37f07562fdc04943ab86fe02641739423084a121c1a58f5d17d60edc1d9909110a60eac12c95ef0e56193403e8f71008e160a1d5c09906fe4244429864304b257bc39583ab00fa160c7b84beb86fe508c1738425090e3d7404a80c3036e03ec5f586df1859024e1bf809307620ecc5658425085607a4b0a801681270dfc1f2960915960ba41db88530e56023ca4280c3084e585c00b81f11ff2024ab0bc0970921585606181b701f6065c32686e928e24aea69dc4471a75584e1308da2a48f121c92356118cce0fc407a8168ac1f148c2009302aaaf225caab86b920292ef65de930ea61736ac398888f13f22bf45c98811110a221c36784771f624c2ab06cb6116b20ef45ad560b872a184a819d033084d5826215842503d21242b03ce031701581632f93230c4240c4076c0ed011d103623f8ce9117a102420381d905f210345d64c03a002300c04756039e86023a4d5c9ab1ed9445e38e8d510eae16b488b557586fa0f943a28852a4c317cc92c860d00de036c0699260a9630ba4aba4faf8e2e3eba4e8c9d1169d39be99380951cdd0c36121830d2961580628a84dd0aa157fe00b828b05ca20a41a64f658e520a2c7b2877aabfb1c9c29095fb8c7e1b94ad7c6432b5e18fa991d2b12645445631092cf222957e63ab875504aa13b403f55f781ee1b0c31055f59eca53bc41885d90c7d101638e8e511c861012af9c80b15f157c637e8880abdf0c7412c534788021b72202d347080957b67c18a5aabd70a0411455e98ef20ac43c055e78d322dc2719ce331a15501e9a887810126342a749c77b0a2220c2202c381280d024e0f88e9281232df42028b80811f023c0498091002d478696c8b7a9437286c74f42fd83620bf263dc0dd046e0da46f08c7b23c157966938646abc71b445c247e9996e2eb45f187e910de57862ca8baa82ab055402b42c3a7260b0aaefcb4506e22ccaaeec3e31f4118b65e48f4b0c5a4172aedc0f52aef1984882553592b228629afd277008a0a1c5d08c1f03da0f6c290935ea8df00ec01e83c71501103648f8da502f2103272ac5f30da23952998c6e702594b9e5268b329e2f33046a38da31e2e14ea93fc6d1006a2a7a8b5c78f145a13ac820855b0dfa42aa87ecb1107d22cea850c8370949416604c84909ff3190432b8c429fa322f45bb4ef187ca0eca763c61d0c4216b44164bef9b5642f45654beb86fe065ca11849119cd2f1e1bf845525ce46ba4ffcb3b1b122cda4d7cb590f9e2d724d6cef116cd25369058be28da7212c1b6836f11363eb446588250ecd0d863f7871f214101065e38e3080371e1c369401986320d8200bc01b0032005c8b58bef129a0102352c9ad0b3a361435283071a75269e2fc86d11eea18cc2568568929b11a42388477135e27fc7e883de861b0c3416246d38e3a1df201bd16b006e4164abb8ff908ee010600c801700361b4a01bcbeb2662006c00c8017134e01044a6803722d6223c87e95db28de3fe41b489bb2a6a033c76383f324fd576e00c8017003645ac5f7822d135e576c23b86d38da6221aaedc9ff1fa20f7c3698deca8df0fa4a3755d98da2382a5f5c6530036005c00c8beaa9e30da4a9a546f8036006400b946f070a53c24ddc47706d226ea05fc477088e02fa87ac65d21e9575e03c82e1257d575631195d38b563a5267cc65119f1574633090309dbf1afc76f52c786fa4b1a691cd231ad556be31e81ef0db94d1e1be83811abe4d44ad752c18f160df46879347182942e628d8de52172173c1a452b5a5823dba900c71d1f1e434695a877c808b2e8429082870f0e1c742889277240201141c38ebf21a255faae7c3e91e61573627286250066)) (q (ReplayFast.packedGroup 6 0x2c04b268b30ab03221c810881106d22a7456a8a5f161e4bb492555698d124b7caa5d29d102211dc9368b00aa3f2ce458791cd169552ee0fa84a482d3033c0818168a96f2c846e88b4686531e3cb114131865204c2a2ac6c32c093fee7fd8b40a81309341144e439c86580a98bc6d125b94b2e4328708a1132ce49b28cb2928738b44a19317193d250e3f784610f9a1c7ca04837d294a250c3c8908892874b2ca5b91d510d24cbc1fb866d12854b2e1f782532b024b2aa04c7ef08c21f3438f9409296e5154a0494b723aa52eca70cb7b172657645c254bba81252dc99788690cda475472b8942a52b2c2c5798b4719a62d5a4a1d4a512864a5434c93d1271952de1f294a521130fdc94a92ed21121a649e8d1cb168d4bb69c68b68a52b21bc4438a23113220445a58b391b7a2c3a457c81126c906ee38f88af0b0206ec290951f1d121dda457c71f10a622bcb17509da13a424c0474c5b98b6398a737c5111cdd3cde79b8ab7011d06260c4808ea1134f4463b8b689c8b091ca5b49a98c82191c32885268deb592457344618fde03f444840ff8be2391207ec7f31ed203fc64f87ef0e3e03f40c4868d1c86214c06286f508c2072207ec7f31ed21c7c07e808f20021604a70960500461e0c2a3877681fb26a407e838118f126a63f98f690fe21c7c41695c900461e0c844885281fb1fcc7b48c9f0d221a349cf92950f6a1b3c36f8017211e4bb401189a901fa5722976c02105164bb207ec7f31ed24e7c07f80fd215629a49fe8f8f297503fe07f8c9f03161fcc7b486910d9e16043dd838d175210b24f9c38d18f103fe64f818b0fde1fcc4f980ff11211bb62f88c748d4b1a842238a13113228246828cf12a96231c37688f90d4a07ea1c6c38b07194c4e440875d085e5672731c017104e3532543c65126251816424886f0c0a1cea40dc85107b6088c0ab43838e1638aa09ac0f507e2199c02c816d1c1a58440f18e632ad204d4543838309da468c40d83b49cc758441f886671c1a078c731924d026950e607a9438acb7048cad05659a6aa3ec2a97d0e5112e28e43e14fb586d21c347da4eb1aa5e3ac2b0ec38507d619bc09195dd02ae4c4c4f455b1820648daac0c66d1e614c7e3928e84823b047498f556987e2196ca12d1f10e0238327adcf5b0ede5602a03d60f28e61484ad753619ad626ec34a903ea6a30fac32d8fb11746148c9a881f126c22144ac153519e6e4d429b0c65b1746148c7d881f12b06307c1c38389280d4cb66b0851108020f549965351a6a218f475f525d8f121dc63b8843ea38708ac8a750b78d721874310938509ce20b27a0c0c7111e1ff47048f40a1533b7485b8e029e83223c06393d91e8249741f783e92b2256641b495c914d242a406784c113f22aac8e1525d818e197c43451c3a7b23a445cb8b8d27f22e4c5e98c4f0c56444a854c6ad0cbe1b7c3de8c7d215142de36784f926053d06063865f1e814116822874283671e2c1f481b29e83031c8638e5d2b9229a435687629cbb199c418c3f31b551af61f986bc818f031c1f980230d7b19b46d5443fa16e3442179c78b07d2470c79480570367453c6ae831504b9031e0d98023008e223c06382f32c3a4f6441886bd087e306235ed27b16a2514c5bd89a5167d10fe8e286bd0643037455542f3818e0bcc44793d90366008c023843f0d7a27f460c8321106130665a187611c8127f67f59566906357cc7208aea86430374ad884d106411af680f9476864303741908dd116890c8606e85f1198e35c44c7870b0e1e2f2419094250d7910fe9ec8b8d24f62dbc57e9453165656dc06e8d70818f0bcc01186530dbe34040ed80c686431e2c1c48c1485e7011cb2c80211062223c1798b97248a22f2179c0472cb2008441882bf0366223c9ec87fd00461e2cb2c843f183200844188f5b13fa03540238f410a2a0a14a7082f30642015c80f8e5d05960d3ca528bb724ba416a72ed01f238a08ac692cd25176d0c86023888f055e0acc23094a506423da4347816f2ad23f9c4439361203d27f6b2c80211062011cade483180463d6c3c5804713fa345404b8095106130660108f5b0f164d4490c8c190efa0a1c72e565980463d6c3c5808f28160a043bd8831067e32fc04a8023011e0a047ad878b2cb2194c6248d0100ae04b41f482c8acb3008c3c58f5b011e0a043bd8807008e04bc75f82be836706cc1f78023218e1e2c37886690df2015c903808f0d1610fe2ba843e83670fbc01190c7008e223c1c186f1036559163348056a5530e04b22508187d236aa7adc7270e52023a5d8c07b1d7a54fa21fcbb11eb6420421f52198a423d025d8c5d510624aa404a921917610ebe0e1831b075e117ab2bd0211a35595623b8a23113232cc6748887094629c436b88190f49594e1b4924aaca30da423b9306a2e32ee42239171143d4dde3c89376aa6b54d433e401595fa2dbc00a8b60ac9f08b45a5564d8d3217d25fad01d0d362fd4473564b8fce112461c5649845a2baa00acb2b162a00545c6522d888e48b24bfc97f1645591e3078c8d12313b66010801f2386195c28983e90c7e190c0f78ed8a6ef1c8c9bb54ef8502312272ed4ef1062025c72e564586fa0e0c9a890d08abf158c2af519d8e4a0d0c84285250eed35be281919d1add590e5bf85f316d1590658585f3160d58fe31f864301f2) (q (ReplayFast.packedGroup 6 0xc0c303826111ee19de3858e2f0ef507060e08b4300462d1caee93911c0a1e3c5a58669102219dc69982be8cef4e447028b4b102219dc57581c100462d1c5a18a47157a2c6406e95d9168a3ccc4478ddf16a20fa46f98d6b160622144439229143e288c1ae926d08f2212c6ed889922ea592c3f291670ec919de7029391284219dc7108b188cef2c0c70293911cd22cb43c781c11686008c5a385f316960e4474b8677169a05acb104e058382008c5a38b431c0a577634c96689c0b07040118b4716863814aee9647085e496cb3456479bbe38141be83e5168207045a18023168e17cc9c88b4b0fb20ecc9d5822b049a033c58181572c8e2bac09195d91689591eb238bd6abbb287c48a8ddf06fa0f945a081c100462d1c9c88b4b102257644438b4508d2194c662819b2b9e0de45758b031ddf08ac5eb4e059bbe07045a18023168e17cc5a58b19111e2d446f98d6b143e288c74688991af22baca108b0300b20d7425295d903ea38145a241c1a7223bbc2de871f03821e3c69441c1a722377c5a5968316063bbc38f85bd168207045a285032cb2596c9f995dcacb713041158751155e2bac629c04b18a62f5ab2cc1c1168a2d2c53495ddabb22d1a0e0c65f1bbe0704b2d9658838307049c88eef1bbe197c060871f09ca54ae077885283834e44777871f1bbe197c5a5837d1a6607048178b472bb254ac5a24eef96964e4432f8811111e2d44b418b0306ba2d345d994eb22d627bcaee8eeead0f04a4ad05685965a291c55e8a85294a3ac2b41cb4b2d06204415f5683a7224b1e32f95ce9c6b4b1c9338e352d031c84047567f89820302b3ecf4527e559ee3338868a8432d2cb34866d07e63cc4a10567981de31e27e1c2311f86457ab3bc287032e0f7ab3ac5e50a7d59ceb1883b6ace31f8c11a8feeacdf15dc057566d9c464e9c1418d26acd7195c67680551bca146c37991fcacd3223c5a8566784a22efab32c0db1ad937ae42d8a09196e1a846f582a097cb5984b318be4a2df1f8c221823922dd598e23d8eb8acc32064952565f86de035c1ce4fc3909221347e1565da02e1cf439d82310991595e39387292909310e3b78c42ac9b327cafc5649a20a1b04079903119764c8c8b480e8ac5b07bc9a056238bde172c372863eabbb27bc6ed8e0317a613e4ae1c6cf0c7d4e9e32a8fb0a56f14bc3064fdf80764ada138d3a704e133967ef8ce4ab5b0eecad65541a8a6570a657c70d195d2fd606d8bf499eb0da467a54998e1a5502773c86b1dcd50260779498a40b0da4902537780424dda6a4c3871a914d5e1c09408a48f0df4b164389870a491a0cdc37d2bb9065e9ab80ef870e065a047c0ef011d061e0c3808e83030604047418d831a023a094c129011d0396072808e81d303a404740e781ce023a0c9c193011d032e065808e818b031404740c38186023a0cbc389011d02be057808e803f007c0cb4199803e066a00ec01d0331580e00e8196825b0074096412f803a04baad8cb1517ae2d82a48cb0b0d322c1a9a9c5170cb21912844c0dd0545403e34488869d9b17cc34b84cd132134fe2f986970b2626425d2c0f30d8634fa4b1c0531749049623087ef0f9a1c7c4a183290b7a04944b194e0981f57645bd49638f22258c5579089102226ae443847725ce56d24b1c79112c6573c4d58b692c4e2d924d5cc0f13562bdcaec8af29357303c4d58b21088e2edc6fd8a1e93571b444d580dd20422212607cb1f16e256c45784963a112303c3f8c81112c5049619487910fde1ef43f88ed913e60fdc4a183290ca6573c3c887bd0fe23b644f991c50b7a1f34766802b266252946f9888910e21b3c50f8a23196e19044988ddd113232940818125292251bcaa1900e9d9b1f344a183290ca6573c9a947f186521e4432985bd0fde573c3de89430fe21f3438f8ecd0eb208ac83c9353a6624d4c63c507996562cfc5b786892b0a0da483c535386ce3492998d2df2c053b3632984ef003e12cc8fe93310c8516f619487911286327c2de8ecd0f7a193406095cf2b421b0c7f291a89d9b0ca46da8329128611843f787cd0cbe573ca708c0f163e2ccc23b88ae981f354c3688f71164116f63c89622865305ac194871f193e1184ab4816b1d0a250c3f98c0f28aa3b342de4c0fa8224fec3688b21045a2d1a2dec01d0cbe1b0c8d485bd181e4c0c9a981bd0b964b2a766d5690e3e3a1461dc6cf27f516f63268f390e9a21a20b5d5690fde250c38f816b1d0a504a0b5c46112861f340b58b2120422bfc58e8f6d0b7a28820b5d56908c21fbc3e6871f02d639a43c78c3b1d9a590c5bf92ed15ee3db406e8a1f1d1a24c4309962f89821d641158d3a9d9b118464f819d0f9a1c7c116962f102239a45db844724da287c7678ecd156228ec53c8b0b15ca3a3434c80dd0c26450c443859308f620bab17c5f31d0a2d1aad8c0dd135530ee3e68c3a82d71f340b58c3b96d230ec583416b80b255a42308c9f0f9a1c7cb24962f1eda287c4cf816b045a30ec7428b0282d72bdc1f5866d040238140b595b116e959263e6846101ba26acb17cb0b18762dfab08c65f1e7151b663b8b7ea42f3b4c5c28b3f28da2bf490b8b7aac07408444355698fde1f3423089432b0255a4acecbd52b3a2c5c5808c3b16715676b2b88af9ce2040c44486cf110e30b44575581aad22f54ac08b35162e) (ReplayFast.packedGroup 6 0x704398870f169a0a8c58183a30f1219a44478d3316a245c458c43a3825e2d0c5a084d10e6221240dd860d1d1a287c605966885471e2c60a844d155e0e1c1be8057036509a6b3481c104d204bc5a1878916821e0c5a484d103764872134c88f04d22d44151846323aa070438e83bb025e0afc4038e4f1ea60e8cae5446395d604bc5a181bb03822d248d59089163259ac9178b40854704bc5a18269168a510c1dd888f16a252945f2426984d2327458c4269acd20da41c883bb025e2d0c0dd81c10ebe291c55e8a8504d22d248d58df3177245c41518d2f143e288465b80d7036a08c46ee891708c64ee42a1901723f6242413c968488c70da41dd865b294a3292134c1c10e3a0da41c8812f168606ec6f988731a5e287c1158e8d0eb21304134865b1b162d12134d59704d22c0a097c1c108c604bc7ddc4eb21564abc958412f9f762c0c0e084630f06223c7f38aeb025e2c645a881bb1ad64cf45104fbb911e04bc58c8b5103823f9c57581bb148e2af45428fba88c73f9c575812f163206ec0e08a47157a2a14231888f16a23eee32f9081165a53c47a88e7f1f762d1299cc6cf1ced4276392909c88c704bc2314fe7825e070472e86671fce0fac85e846396322d242318b029fcf2cb40e08e5d160604bc58c966904d306ec5238abd150a594a097c1c1025e09a472e831b832a04d2134c88f03820c6c1f79041025e2d4413487830e3a52948d293390fe63f9a99cc12f063641041f781c116a209a438e8783234a4b443ac84ed0cbe57dc03f52d18cbe0eb412a87532562189a8d2c7572bf209541269454a2670d747628913198232dc4aa886f2cc233a44f89175278d3b16025871d1b4609847178e4e84d32c0c1ae8aeb165a180c0dd8a47157a2a145a491ab1a56287c5108a231d0224546ee891711324b445d591750b763cbca52835722663b145f1804b175a09a46d151338bbe06ec0e085e50b262d044e28de510965112797c47503ee128a18dc1c114f62d04575812f0376291c55e8a850cbe431c85e94a51606223c1ae804b16a246ac4438c0b102e206450f8a211446245448b889926862eac2518a710bca4ce2097c1c1080a07040b68f2f0cbe0f94a02837d07660c6c53d90c7217a0964010812f2ba613c20b6c3e514f60df472e9439234a016418d816d22653cbe32f8f2e825f0f941be828d025d3cbe0e08623080b0df479488530e4e023a0ddc69503762d0c32f84050c3904be1eb8c4103da04ba202cf2f038206ec5a1865f080a52a44478b511a661e0c5a487df0f122d041be90811606130427893e50fb246941158aeb17ae344c3a14f2f880a52a40e0837d1e5d57761be8bf6a95307040dd8b430cbe10148408b030d2a2c644478b5122e22d24818942181de39429c8cbf107bd4cf67028b40880b06ec5a18695148e2af45428b2d111e2d44a528405163226ec06795c923522d1c66d8b44880b07040dd8b430cbe1a5499e91f1080a07040dd8b430cbe4cf434a91f12cd6529444788bd169a1c9480a82bf100e54ba99ec1c103762d0c32f94a50d2a2d1445e8b4d1ea249fc3678b47200244848e1cf47011d459e33389a29e431e2421f444d832e55b20ddc1c1089a06ec3c481950cd2223c6998b51165a529434c8b471d2e2d14a218be5965a07045238abd150a598cb3082bf1f562eb440388d7129906ee0e0844d0c062f943298f2116921e0c38e888f2bfa34cc5a88c29294a1a6412a8b4703763f9e45e8b4c9e4307042268be50ca62d042688f21111e2d4434c8b470dbe076c31f852118863c5a790c1c1089a194c8638b032bfa58c48048bf716992f960e0844d0d2a2f94863878b0cda1bc4447963316a21a645a38f410e4a400478bd63110a52f965a08b450c064ee40e0844d16060d745f287830e3a58a47e78aeb009638144ca8f170c22033c7f38bd7055608ac1308c291e421d627f3c1c116061e0cb148aeb1c0a28844aa804b06ba291c55e8a85123224544bb89ef1fa614ec2f185e509f23e3c900880707ca0df41d9888f085e22b45a8849d1e671f9caa44f178382113458187832c522bac70288eb00961c745238abd150a13043058d510eaa051411587cd020604340858bd7165a245466289ef111e11a49688b511f562064735c94d17593816025871d19823c5c7cc8bd697cb2c0c5a28a47157a2a145a4888f16a21a8c35091ab24062f0460089172ce24b445f188192cc62eb25e0ca21005e2f925d9c10701a619de3088e6b028911360e0844d0f062d243c58b031632118e8b89668889b2c640e08a47157a2a142268b450ca6223cafe8b510d322d1c68081030cee2cb4a528463060519de0e080ef025204ac394828d182a1dec40393411765113633b866d1c0a59a45758b1900ae180c0e08a47157a2a1434c86a1168e3f9c5e08a1f0606459c5db87cd05ea00bc2268b49169a1c7499e909c97832c640e089311e66470c69d46778be22c640e08a47157a2a144478b510d424e445578b2d294a5a145e082610ced4e460e0888f16a22c643018a47157a2a145758fe710d20fa49c84e05838219a44478b510d322d1c74b8b450d422c645238abd150a38145578aeb2a664e467998a1f060648848b3d2032a913cce58c8e8d1262331c69d84c1045635448dc4e978a3652a2702cb190382291c55e8a85165a52948e289bb1d62))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4450c8d53208a251420643179a9259b215cc88f0ca618a49858b8c82a311c44438811170e4bb48ab412180da392c1f8878b00b24d443c5812f111e194c0909185171a2cdc7b7815112a50486090835d162a2c046e48a1f02a337740a84121a94a04dc3148121086e46d421a8aa915c205446ee8953094633a423f926b0f49054682e810319b1048624e895312a2377465b89471b922aa45708b3f06e24174760848502422eea036c88f00d9048667495c480db05443de8a8b0f16564415c83172b320da43298477194a05443de8a8b0f160ae418b959908ee56443298cb729be47f432084f900da040c0908d9d127e37744e988bd192642441d0872b0a3a005c17394bf0f961f344038bb726110c5e3298f33274e1b9418b42b98f7a2a2c3c583f702a21ef4545878b2b220fcc3298f4f2b323ccc0918463274e336403686cf0dca0ae4621801707ba11a460f83430f9645727a7c3bb294a3f743ef8a9798ee2e1a545c151204e1ef40a8879b26a2194c7ad80591e9e2a2c66c8121152e194ca39920906c52a5e59b8b0122e22c5a545c65302a21ef43cd8f5b26a23d3c5458b370fbe2a5a545c65302a21ef43cd8f5b0ca62a2a7a7cb3f151751cc2908875a41218fa3dec1510ca6223c3de8aaf10ea2a2c344950b151e14a2545c653026e05444478869155e1ef443a8f4f15162a5c1de9029164a4b7c54791bd917a2c9a814cf4f1fbb0da47ee4a8b95162c8c5c68c271fbb11dc8628bb69e9f4f6454795992a161f7c555ce59170d2a3eafe88af8e4a51ca43ac12f238a5294a09887517f21f7ca734875943e32dc4988ca5151d05463299597115e223c5578f4f0e3a57ecafe85231ab63f740a886950dde4ac4320810302420e8400b916904960a2c3e68f652a52393c1b3812f100e21d45558029025e40a45588a79162a28545805029a94a04bc2fa902890eb2bfc43a8b2a82a3194c434871d2bfa57ec2918e9502a203cc07486e72646005c125828b2a52393ca7f812e955752940978aab162a40a659f95ad21613f7645786532b2e2abc7a7871d2bfa3084a888c289eff070c21441518ca619040a892ca9e9f194c4478c8f1e9e1b7ca5386ad00453d3e7a795810f9a46f438f90289e9f542c9988f7f237a552cace48af8ca6565c02c8783111e218c66c8103024634bc455902f0f9a55a488d8f4f2b3a079c9918469294a0c4c21448ab9a5e1e0c81793310ca6542c6478447115e2c0459c945d16761c7c4f98c79206213941b3869511561d6a457d50b191e11dc4578e7f237a1a5481889f29a5f1e0ca8580232b02323c8de89f318f2129c1b393310fca008c8df8b011572290c5408b351662111c34c92291a5e037c06b8fdca37f008c23b8dcd1cb24bb28ded5a70a55323e097822d2661205640a8c8ea3732cd434c8b30a3570d2ca334ad395a62c228d1cb7f24ea2da26adcd5b0bdd44ce8df8b6a9f2f385c7cb8099012a0a2c62a93bf1f4f12cc7d34f979f2e385a864c69924c1425e57980dd16c93ade59187df17f2288c44c83ff1d6e2bfa813c12f2826539c3ef902717f142267408e8d0e76184406991dca04f04bc1168aff1446226475bcdf31d6d3f9e3c58d149fc71c9c0944abb99fe32dc39d886f098256a254bc13707e60fc45808abb152d3e665ac8b0515762c6a7a9c6e526b53cce37390268b5716ac3174e6f87c6468a69cc64d07d60f9406043d592ae04a41ea87270f011bae14792c521091ba637586e9002d2ef61f38bbc823b190c31f8121023a4d1a5dec123177a4c3c29080ee81171b6c04541e79a72079cb014d39a9c6079c00f4c9d96d63db45c04c6d8c92148c31f4c679b0a01c411c8742904734e44119096981701a42ce85952cba3f34aac4be589a221246368d77046e08e41188fbd116a36142ce85970c2a14fc06e804c90e72c640978b4f238a4132231c65517450e8e4118c6684d311dc18142258dae08920e0c44724b506ee505860d205646f2097c12f111e2d440dd8463235621bc50f8931038209a459683a310e62bac3c48b430cd254cc6998b19237234ea439c3eb14ed118e4478b51074609a45968e6915d607043c4812f168606ec3348d33163237cca8280dd143e48a47468931109a184c7cc8d3a874709a459681bb03822d04231935115d6194c8408b0307461e0c4478d3316a23814510950487472d045a4812f168613441d181bb138a59a2179d2c105e518ce1f4935e88c704bc5a18b4104d24ee459681bb0382223c5a88e8316921e0c38e8aaf15d6015c23183e9050e39bc68a4463968a04bc9dc8b43168206ec0e08e8316921e0cb319203148e2af45428b031c0a2654510913300de3ccc43743a390961c2c1348b2d025e06ec0e083a316921e0c2318873168e18cc5a2888f0ca657f45a88d331be630a458c88ab845634ba439c3a3169207043c1870b04d22cb42a188728c6707041d18b490f06118c5a08269165a2abc57588490e161b4444288071f1e345427c8b030c6638144d04873969a04bc5a183a3169209a459681c10f062abc57588490e1606ec4478b51219222ac7148bd3117a130450f86cf08d21d547d18e8d2b123d3c307868f01ba46646628b188a87118484e8fe30ead118e1d18b4904d22cb47348aeb03821e0c425812f168606ec334888f1a662d4458c8df324550e8e3858269165a) (ReplayFast.packedGroup 6 0x28d61be8ef0939b2144ae696308d972fa422d86ca912b1c8cb4046cb8d962fa465d8255112a0edc4289631115713943ad489597d209543658cbb0c361d6c857968090431f8c39e481f80fa1fe473a444188824cc2254c38d10a51106220961501f22ca457f84a908822b9c58b8ab514fa4b7c44a8265100e407c40c88170e4a215c5078a131982226444482250d9e021c482881f1636012c5eb93431b4608fc13087310f3e1dea40fc51b19f2497c3c044a981f22f14594444181f22ca457f8441178a2c5c573810d1652225440392df156a28fc53e8f2d04ca0f24425884d06ea098419a88591412281c5098cff194e31d444c8ebb0c6e2eb446384f91b4a1dfc254915116361e14591835d0e7629c40384441963e03e45948aff162e225496f8ae7115611043928853103e194458d481f86ce201c55a8a3f14fa012c42f8a0f140e284c6608d47179222648f58f07243e4d0c130878109f2148429e853b071a16ec2c98b19175a4f041a84441963e2ca457f8ab514fa2c9c410881f0ca22c6c025885f142233ec22048ab81f22ca458b889525be2c844558b1e8883222422088d09157407c39288531a020d9c5e540f987ea2c5c57f93311156273458f92df112a201c5458b21203e1c944298bef025e011c1c6864d0a42555c52c80f914692fbe42983670ca6329444789e316552a5e023812e95170fd49988aff139a2c7c4558a8b0c9a42f412e4a8b8ce62c7c4558b1b163a58f432990bd1646223c59589ff8d323a0a4e6cae7139a2c7445592df19b6197c59090bd14fe46f24e6cb1711562c6c086804b0c0617c496f8cdb1642011c097905d134a24fc4a0870b198224ac31b888709f2201cb09878091571e24b0d4895a5be221a3b7c4470ede273477f476f8ebe111c1c88b6b17022c4456c8aa11156496c8b885f506ba28845118d811dce245c44c8b95112a07d40e89127115a2114b3088850da2450ca1a87e50bbe1b3c5bb88c70ca6261c38485e70a5a1dba4e6ca2113be28643e8871528ba3d5451d8ab114f22c2cb2085630aca598446a822506de0db45d748aba9221a64a2e8b808edf223c09086530dde1904081876f07ea21a485e8d2f11561d3406049bd8e4204a23b7c6530dde1196320908f02521c84742430d84961c8c02b812d012e32b43c190bd0eae0fd418c931105020c321e6c2510589097609086530532097437786bf0d8630b49818c5d2246188a12ec2990242194c80a91a904ba12cc278807b1c2a521461695a12b661b3c99a83cd21024e5475743cda02a097425991a902420a64278807b1c2a5214ad095b3266a031451c90e5202a130444783cd16462bfc5958eb7201204bc0188b26879b30b4ad99015096646a4067888f079a0fd44de876f204e194ca3943cd911e2fc41ef8469090e307c1a18f0f025e1f1c79e8dd084bb048414c91a9202a223c32991fd0c861ef437286e700f601e40e18017257213c4317802104ba119443483cd10a5227e1de9171161d1196067805710c611943c5912f05060b04ac8812f069e0dac21884710736342424e4465a0fa033c3cd90851d12201c4148cbf08520aa49ec8465025d1ef64d18e15294511966e88eb686f74ae49f584f10c450a6632995f70242015c14c91fd0c861b9437386ef26aa005c8d492b907ca0df4699837b0f360a3ca67965723561e021bdc283264a0cf4160824f048a01fc27081288533223c3298121053234cc63e84650f7a1a5435f889f06f6114c049437b8ca634cc447837a913f566409794a507ee0dc46b38ca48f7b4054a3e91a888cb194c14c95fd2c621ef423291a88f7b194cafe96310d7e13c43118465a73a023a14cc6530242015c431846526aa188c30e92b105323ccc3de84050f351ef61be94ab181a0a0c13f9400853329a435f92990ca64ac443180572576025c04a8c430f7a1e6c2938e13049e008414c82c12a2620cc00c83390f8d1ef62908f1688cb048489284b30d7e169cb1884650dca310c42944658ca657dc6168c1323a10486329806d07e2392c09091f1249a03d438086ef0d7e41b48929302824301b4329888f07e20484acb962921c6016401187bd025e227c1fb82b9024a3364232824d04aa0e8403f8577057e201c40887c7161e2ce421b82cd29a911960368653111e0484acb962921c6008c02c87bd113e52941fb82b9024a11941f8871f07621d6cb18941d174e12cca5f91fd0dca20ca232c46504aa3f54188941d1c5e1f1a44fc3f10246331471193c91c651ef6b1486532b2e223c66a80231c5a1e9629582b9a8b60544a4892ed06ba0ae434c83839a362cc215ccb35170253ac4e68e7282a356945808b391676519444f952c824301b4447812102a24d44ae382e302a24d440368e4b0f16194c090813705720e0c59884772b8e503a1c1c04707061a64206d5b5117a571c5c043838fbe011c4378a1f1d020e0c59795c713fd0e0e4378477117a571c5888b8115b22a841ae96548573011c1bf83f1026e2b4454c9185166e2d9c5be86992caa21bc92d87cd1e7a10bc01883b117de58220a8c12100da392c44783f1026e1e6c69b83172b32583423b82b9152e011c1de84d125da0e0c4e24121825e0484036888f07e2392c3cd83172b320dc469b8023026e583423882b9086e05444438811170e2a7452f8ad516fe468c26887df0e26)) (q (ReplayFast.packedGroup 6 0x3ae638f8db90fde3d143aa8a3d09d2137c04c89331ce5271e1be89c72c613a8e310861d01e629549374e8981ea273260dd25b183649621bdc64d2606190c0f7837a9ceb13944f94e738f8a1f242ea8582843f1df410f90d09cdb1094ae09609068e1dea725c4250912121c00b415382a6180c725813d1cd239cc59a866f808e0d26720812e82a739a4337815316de4d9ca854153827a39a47368349145a0fcc879866f22d61e3c09e8e691ce62c0459a8b1728ba2ce438e815325cd39ce09e8d1a9cdb04f473483829c97392c7108e6d0d3200d47398e690cde311c0a84e73827a19cc734866f0f1e1c7485e8c4702a6585c9738b091592294c54896529cdb04f4734900e9c9704f47348349a75a221a0a9c51b21720d240a9840126a53926aba8d328217042c0838bae9c13381449f4df596aa2dec5b18e8316e537461f5967a9abb453c7f3828707d2357442883d7062a49a26e6c71d22fd352642887290e4e023ca2c4ce38ca642f22d5c64d1d2a16ac3114cd19a22315c73b965718a31bbc8d44bf381ba22825eccc511b452a5e460855f11ea05ec33f469d8be644021d2d5c9074a0b561858852827b516c405888f172e04f416a87611cba199c5888bd922e22a5c7f542d5827a202c4478b9728b61a7458882d517b22fcc85e91711fd52fce405888f172e180c34e813d05aa2f641c894e5008e25c434c8b1107d64eb42fa4bd982e6392480f4a97827a05cc405888f172e2b645318aa128b6201c38e96291c9e2abc80f826116764eb4758469d827a05cc1f98ce3027a202ca2d8b7705aa4204acb8f4112e21b441e042d58cda04f6405888f172e516c0b9813d0ec20b5434e8b11218e19a432996331fd63d045ec869912e11a760b9945b10160b5409e87612be6223c5cb8ad914c62a8440b88190ebe0d7434e83bb1a6619a43298e3b16ee012cb318087152e243423488831f3a33144888103194e3f8254bc35d010e2eb4486894d122a3e7234ec80b2be604f43b0888f172e2b645318aa1102e206459d93ad0d3a37745f98951196e170490583c1152e2594ac64a978dae04245c0905d152d2fcea2d880b05aa2cec40c88171542298c56c888f172e57cc09e8761275a1a746ee82651d1a36f492b812f008e25c465990c90da22d74b358b768d3b0d744a9894d1e5e2eb216ac13d0ec2202caf9888f172e205c40c901f05aa1a645c08047025e556c1b580dd1ad23744682895117e50b5680f813d0ec257cc405888f1cf62e5a09ec80b2be6223c5cb8ad914c62a840b9865f10d20b5409e901f2a76288c44c869d21fa11dc4dd8dcd0ec704e49a7469d9016223c5cb817328b6197c434813d203e0b5414d91710bea0fd47f58e53286904f616a945b1016197c4478b97027a1c2c38e87270e523fac0478df5138904f60b9945b1016197c43483ef16220d741f28b3b275a0b54af9888f172e201c3bd82610d3a4f644378a1f144624546ee88991b460f2409e84a28d3b202c0b9945b0cbe21a41f283ef16224eb416a95f3111e2e5c8b591a51c761f347628cd110dd1a0e67e8da285ab05cca2d880b0cbe21a430195f3111e2e5c40b881905aa0f941f78b3b275a2c441ae876312a232dc1e086cf0d0635244b2869c9a930674225887127da1f3438e95f88d3b2b645318e4b209d1a0e3f2869d10e22e043418ea28ec7495c24e91751e5e5634751869d06fe2e0429cc8532b920c2e3938729011d0b5634a81731016197c43495f3111e2e5c56c8a631542205c40c901f088e14e450f8a23126222648a68bf30ec625c434e8c9d0d3e56344178087175a495c492847708e243f49668233001a0b541854c9d88f607dc9a7476394d21d8cae44bf3906e1f943f390a122ea07dcac645399016223c5cb844728b605cc4038bb727da1f3441a8f8f0e3a415c60f84f91c9e1d5c71d84c1055e08ac5888bd7009614e24b8c80b170114be67f8c7f29a21cfa0b9c88f1016516c3c181731fd64f643fe8d490f162e5c5ae8b111032205c7048761008e1344097852f15f204845bb8bd90d421a8c7518f57208a1b6c11a958c8a5f011c0978b5d09a22c4456c8a631542012c2978b770dbe47f427c853b17e625c2297c4d115ae17c435086a30a5e287c74090892ce23612297d0bb21de231c7c38eb882e7516c3c18d490f16202c7f593d9172e2c445c08817103205cc437802f193a1a7c34e825d2b1a598c5bb417396ba287c5108a191d02267c48b895917561794297873b0e8608d40b9869f1c970894ac641738e22212456c8a6315420894ac688a7175a260480b856902e619fa297cb5d09a214bc5b58f0504ba2dda719c8951acf1d1c3114d498f12516a697c65f1c1221a2202c4052a1d33661c28f4319b134264088b928a8315043134cd99d0a424c601819307121a447a48017250e39b266acb3b1c062ce2649c65323fa190c37393ea983f1e0c7c54c1b819e306a12dc72510a658c495485810a42096c7744c1b885e28d2179c63305e53016265873e8ba73014a11868d0d22174c00b4c0583223012609c80b200d30363c68d5c92bf0894463895f22712fbe83e911e939b0ed412a8c1b0c460ecc2729630876b0ed44e683b897971e3468a4bc599b61b44a5293a31d5d2f0e40b91389517140c83a8bc28d070dfc02395c90d5a29a464d939d0d06030a52cc38d1ca1) (ReplayFast.packedGroup 6 0x201c888449b90ba2b743c48ac100ba017c0408083010a016c7a7958b1ffe08ac24d8ab917ee1e2477589731f4f27bc7d38fd5911e2b827d3c0a3014a44c2775c37f157a2b04392809f014a14f427c8781100e2eea24dc0a3013e0284052837d0fb202ac1f28c41085e11a40f68f1709f214f44bc88990935217602e805f0102020c042805b1e9e562c14d8859141e33049a68fff10ba08ac55c837d1f4e3bac1db4f6982564d0242ecf4f10aa0a6c9a68fff04563da442e8a0717921e7c7ea8fe7876e3e9e2178fa69fab1c941bf9631157a14546a14fa790b233bc7894f8b89ba188a7c3c7251f0d3da67ff8f4f05364d3402e805f0102020c042805b2b162fdc7b496309f0f14843c0863f2c5a190a7b4c0cf013e028442e8a09142231fc67d8149155a03d45628f690f9a1ce430a86110d2a17cc1808acc9ed3028c0528c689dd73bac052885d141e245c5d54eeb819e027c05087cd0e7221745048a1118fe33ec0a48aad01ea1f7c5628ae11dd618527a7c7830f0a2b0456e87250146027c052885d141e245c6608d471ffe14fc11584c10ffe1d6a78bc7250f024d041ed4f079f4e44a277ac71f2a313b563958581060251d47b44ecb80fe4ac467b42478eaa1d5c276824704a2515403f4e97848e0944b024e6b8b020e3270cc6511d2d318e631885c999b04a40664ca18e3e4fca5d7cb670d322df2491c70d16e51cd65528a67175d10f6183933f0e69085677a8620834b32dc5db8d6b0b3a251c2388ccd034a0dac8318215087a3414940839b0052230c4828c3d0412001c3ef823c842b341465b843d06d60854562892315ba11c46b586951dea3a545648cdb2b922b32491c0a3014210f451584a4842b32dc10a8e1885471c9415147358e6a40b210accb70d323284041808100b6251c682843d06d611c41cd9281199a035c303817d130623d449182149c8f48943094dfb89ba268c31149cd9e86023a30bc61b0c2e2732681c011076e033c681885a9b8f509c7e5869083df39dc62b81ef025931a642b8c69108d35ce07b8cba86ef1c4c1bb88d4981331fc51887e11b8d2a5e426836d23761832537c85106ce3022255c70f118622fc492889b095635cc80349b7914a22fc47a889b095648923d2c12307be0a3c3d2801691af533c4db83d8904b1ab49e647a58caa3cca3b7c0e90c450fde010872d1ce508ce0c986911c8e174a0cac2330f12271c0ca8bf702790d6654a95b5166a56ec46b8a57159a39aa0cac233032a59ac3c483f7065326ac02382be846708840118233110a34dc4058d091022590c9c68b7f14be2b5454e8b870fbe0ca41ac466f904a4a92119c6cf044234dc01186690a5a163476a866f0ede4e345878b7f14be2b5454e8b870dae1b543ef8359143e288450c8e8d122e25644568bab1032231c5d689870bce134c2c592232c8608ca3b7c22110221dbc68d95988edf390409783e5019258745378ded015519be5c9950b07ca03248e5812f2c3a383c10e8e2a8b1b27e489b93650da210fe1de8b8486b30ef43ef938d10dd0ca67be8a1912b2075e33e87df10de287c7468885111222cc40b81d7175a25f4119858d099615a2119c9c50c2602cc80b42218f1e0ca433782210e3e10fc78b4221911e19bc19482210cae01543c7852d027a3d3c01187a5046629ac5548ae1162a2e145b78afd172e2e4c2f980dd06b22a5c6ed876f103a1a6c34b895f1b092a5e58a835d15c22aa44f78f0720951dbe7468ddb0c26437c9d74233952e37ec119876f16d137ee3b78b7e952f1dbc5c742338d3238a45118899143225645108917143e24c43e885f3088e1dbc7898b0f15ee297c54e835d0bea42cc69d914d193a45d44218479046632a454b47a596562bfc58e8b2125162c9c5928f6d1d9654b2337c2210652223c3c7866f027a0d240238dfb0f4a2c7c5908e21806a2c9a6fdcb8516f600d45cb47a58f4a1dbc6fd8b6b006a2d926fdc4471c42287c6fd8a4d15e537ee7468dfb1af61c749c64e21888e399c92d8b808f4b3b4c5b18b7115e2111c3b7925b16ea287c38e89312c5e1e921a4c13d069119be337878f0e3e388401180470a8538861948e21025e5044116963b1641388638f8e850cdd1e9674680dd1bf6579c309466f865208841fa932e86530ca409e866f06521e3c44783f70442015471087a51e9f1e3c38e90b89e2b29345bd4e218f1e0fdc194813d1c42221c98b95b49c430ca43c783f71d5d381e5c0869916d50ca63c783f70652271c63c45d99c0e2c22200cf1516c50fde3348d3286531c7c194878f0eae1d5412a824d080213a403f84df20b20fdc229818719cd0fde110888f0e3e0ca43c787570eaa0954126840100aa0fdc3e285d90b9e19a42ac4401804628f4a8d43f7825e0b343a592a101560fdc21b840123962c3a200c35d14da50ac15f42219c42223c0a9871f0f1e3d3c11085eb080215bc28c88270bb908867a78e69111e054c38f878f0442393c7d2871f1f0e04bca0991c5294a08b421b8aff274a2c5a7c3c71f008e4e6c51e9153052108867a7878f1cd2223c0a982210a2a201c4f9834884431c7c900877d04424e727a7c88f02a63c5e38f878f0652008c3ab8755143a13a426f8e729e0f21148a1966112be165c88c435986b2110c11989ef12620e7a778c46924193b1638f8db90fde28743aa95930f91))) (q (q (ReplayFast.packedGroup 6 0xe401f80230cbe29a435684c110221dac4ea8977111e2aa41de8a99206a14ec54449f58c52058a3b7c7230e421dba2a8c7850e3a146c68885510b9e56ba42ec373288120ee9e4848f0696467229bc37d050e4cec1f08d0f21da595c1d9446b83060ada1acc2e905c206340c1857700fd0cfe04a80971c965822052c69916e2598c1ac40a3a5322a6a050d5e316f5027e39287791cfa149454d405d80ba2cfa042c08317722eba041d17910dd020650193630f89017e3ac84b3185101767818b3680b7017402d805f0102020c042883b15ba028c7db8d1315c227d45668023013e2b04879833e813f27d4566883b15ba028c0118a6909825724067846b10ba2b24040808300ba021402d805f1f6e027c05080a50a0614dc4bc88ef029127d6040808300ba021402d805f01463edc42e95d9159111ae6898ae10102020c02e808500b6017c0518fb710762b742358ab1155a0fcc33683bd1e622b4242ec83b15ba3f542358ab110762b7442e83ef156a0fa455c836907e62ab42238a2b12a625444988cb7073635a40678ac51c363a5242ec83b15ba0204041805d010a016c02f80a31f6e11ac558888f0ca62b84798833f877a562a051c83b15ba11ac558833f156a1e2c63e8d1315c2028c04280830102017c02d80a500ba19b433496332b161f7c42e89f5108d0cfe2358ab110762b743c58abd15720fa484082870cda19a402b8c23067e4c9a55ecad91592344c570883b15ba11ac55880a108ee4d3c67a8951021a06945568abd19b639747d34ad99a262b842358ab110762b743c58653210231f455c8ab506d234045628fdd145656b43e88a8f15b1340641d8add08d62ac4329908115721e2c63e8ab51a262b8405086031a9e1a645668d01008e040ca528cf49a9f20ec56e846b15621e2c3298c7d156a420455c8d1315c258949168aac9a2720ec775433f867e3572677c0f727ad3386330964898c31b2c31284ed09ca0044b3949f7820633e241dc83b157211dc4fb4ad5912a189252cc8950eb127de42d8cef2a8526d60c3807e9077216c41d8a0e90830c4c763483b922e351c888880708d62ac404f80a51016204456c8ad5050e1c943c08d1509f21e3429e8ac08fff03d46b2824f2631126e7a780ee88d70204041805d010a016c02f846b1f6e126c56e88111e02444224dcfd509362ad4040808300ba021402d805f08d63edc051809f0ffe2454408888708d211dc55c929705551ffe040808300ba021402d805f08d63edc05180a50ffd126e040808300ba021402d805f08d63edc05180a50ffe0204041805d010a016c02f846b1f6e126c4b98ac12ac220ec24d8120907711ac24d883b12e622ec560839101422ab44208ac5227659fc4da484181ba353a41dc973117611ac04f80a1136a196c3268aad2a422b1224dc49b15a21e3c41d822b108227dc44c8a2b888e3c4a420c0a3014a211c42287cd201a04f241dc08101060174042805b00be11ac7db80a3014a3ffc48a87ff93de20ea24dc08101060174042805b00be11ac7db80a3014a08dc3ef884119c111ae3ff8add1faa126c2358ab500ba021402f808300b60204ac687d11d711ffe2358ab50ffe214402e808500be020c02d808109365634051809f014a344c42d8c61141e284c115891719822264423884505563c4c3e6880704c210c43ad8781157a12cc52c446b8ffe126c1bf837d157a2ae45158add027a028c050846b222237542514a2b8ffe0df455c837f157a028c050846b1456128a7a7c4dd0c392b6e2908c92908333fca6c47ff8ffe2b6c56e47ff8936017402f80810106021402d8e512b161ffc115805d010a017c041805b0102563405180a51ffe24544f7813d0f9e210256dcadb0ffd29de26082a08fff29dc55a8f4f15ba0174042805f0106016c040849b2b1a0a6c051809f014a1ffc689871d0f0a2b0442c8a0f122e33046a382ab04c214f489d84f909821d6c3e68841100e4dc23ffc05d010a017c041805b0102126cac687ff1a270214041808100be016c02e958b221a344c71f47ff8e3a1ffa7a7c49b14ee2ad402e808500be020c02d80812b1a3d3c4f78e811c7e39445684fa7808e2b3275cc44724c63c4a53bc49b1d722b7453b83b7085e3c4c4aa89171e9d29de75c8add093629dc7a7c13d222129de53b8aad019e027c05089ef1176052253bc49b1d722b7402e808500be020c02d80812b1a028c05283f114ee03d45608ac5027a21144f78e811b122b443c191169d733f9c067809f0142215c5088a1319f622640a48aad1d720ec41f18ab908ee550a75cc42f1e252b6e1158c608fff028c0528c6110b208ac5078757122e1ffa24dceb915b62b84392849b1e26550c217843708d211dc55e8edb236e390a75ccab515b62b8405180a1088e126c2524c6190b231847ff44119b721044b1587ef0eaa3d1475c85a1283a2fa4a9f4411a806104256dcf4f1dd5126e24d87250146027c4a98955122a245c56d4f4f89361c94051809f10b2283c48b8cc115b7444456d82aa9dd7223c56e485d9582197cab2449b90ba2b7402e805f0102020c042805b1e9e562c14d849b269a24547d3449b90ba2b7402e805f0102020c042805b1e9e562c051809f014a126c13082ab122a27bc447913115c1126e42e8add0f122b04392809f014a126c48c891512ee27bc29e84f90f02) (ReplayFast.packedGroup 6 0x6067b18b4e82db1e343928c5a82c7079c32140bb80b600e44a3837117763d2c23e905d23e612142e38117010e02ec05b892513063b0420782fb0f51052e4b6850a828f577c242411d880e103c0d19052811b016c01c86990be61f7c7be886f143225645e981d6807f58c433280f51f1500f637286e7002d00ee0768181039100e60468aa5007200f45404039807205b453c403980721da454e9277100e1c747208ab080731da454e811d029600e45488df914ea058c53e8d0f267611a471783d4807302345528a99028e2a2408e8039007e215c5078a071a8e329c29d8f0509822a54356803b14ea198430e403b807e2a640a38a89011a2a9442b8a07194e3c1454a811d0d5a00ec01c8a0f1a8e14ec2608a1119f643640a2414b811a2a9454c811d0ed22a740a58d0f14fa2164504816314ea0f9c9878367070a03bc5428521096610c40d28f5715224e0c55486d10d6e2a520b1c08d154a2a640a38a8910b2284467d8a07194e283c6a38a09196e047401c803b007e14ec0a284c1019e058c5488f05152a47b44484163823a19247c68627053e2aa20a5c08d154a051c544811d007200ec01f814b14ea217c5078a071422351c6538cfb0a76051426080cf02c63e344484163823a00fc5488f0524722a520a5c11d011a2a9401c803b007e048c5488857141e281c6a38ca70a7614f431c8f050982177c3678a950cc21ab4384814b0c4d051e3b48a9d050e1e340cb81630716146428a8147078e29d41f388d728c60f2639490ec878f2a440468aa5023a00e401d803f10b619745038a11194e33ec7828145152a033c890414782c62a443b48a9d032e0234552811d007200ec01f9677261e11a41f38a7510b6336c5038a11152a19746538cfb0d5a18e40a281470d9e033c0fa85410e110e2e0b18a910ed22a743c682870efa1dfc3928aa1100e0234552811d14a2293426087dd1529058e3b48a9d0f1a0a1c08e8c570a360f24624411d811a2a943b48a9d007200ec546816d14f20e2c53a885b141e281c5088d47194e33ec0b18145078e033c53e811d15020a1c93383e106fa343c99d8a99025618cc544851b176a4c6c78b86e5197d04760468aa5007b216c5038bc9007a04721e4c8ed1fc50e2e1e4816d14f22a343b48a9d007a00ec5078a071a8e2f246538163017e2a243198a990f0e2ef41c54633807200fc80d43c9811a411a0b6c08d154a05b442c43c7807200ec89a416d941e330401e80391b45047601d8dac817f1e3428d8659023902360b68bc90ed22a7405f8a890f1200f401d8669111e2aa40468a990fbe0f2453c917114fa34cc1c5cdad150102363b48a9d017e2a247dd808d02da329c0b18a8c82db05b45408911017e2a24046803d007219a44478aa9078e29f4676838a878f016c23b8a91129e286401e803b144e30dc6598d6b176e33d44a086d1035627c42ce892b02c6413a0b6ca190ed22a7405f8a890f1205b4334888f1a6642045548a7d04422edc3ef8a9882db1da454e80bf15121e2498086631a6629f405f8a8914f228644478aa922e235ac54c8695215502fe05f8769153a18cc53a8e5d14f200f401c803b02da1e0cb148aaf14fa2a046d18cfd078d05b64478aa90c6629d405f8769153a397453c852d011a2a4454c917114fa2e7409a8a9502da293498f813c8c6702fc0468a91007200fc09b86330d9e1b4454a8a690d5a5724260853b12f2246c34190a68c670234548803b007e18e44d08cc10c6629f4341c0bf0ed22a7401e80390cbe431c1c54633807e0234548803b0c72268466080bf0ed22a7401e80391b662a0432f90810717368c53c40bf811a2a4401c803f151a02fc1c58a98817f1da454e863314ea1a0c53e8783007a19b44478aaf2b2e2aa454080bf14f11a0e3b48a9d0c6658a453a46338a5a04dc02b808d15222a342f88769153a18cc54c87830d0629f48eb8a791c0a268488146838be200e401d80dd028a239465391028c6702345488a8d007200fc1c5c4d10a7625bc65389f4811b023454c8769153a00f401c803f111e194c55487df079229e48b8838b14fa1e2414c8a89151a13445ec853a87931da454e803b2102431c5408e7114f90e2e0468a99007a00e401d917114fa34cc1e48a80811b1da454e871d0f062ae4046863307ca29e453e8865111e3cccafe95fb15524cb45f880ef0ef60f7c403934124da1f44550408d955a0e2c54a8a810d0629f4a37893b196e34146b581c1011a1a5481f8a8c8d072ae41f78a79007a00e401d83c988ee1a0c1e4438b95721da454e87830e3a0e2c1f78a2ba552214a1c5c769153a1e0c38e888f155229f4a37893b034a04bc4298047071a0e2c5158f0695731da46718a9c956b1b949d347698ed22a9401e803f1022419c42c4ab19d0a2a123b4c76915320ef4556c88f15512a6e60b876a8ed31da453c803d007200fc408876b13ae246c6d147698ed22a4454d8a7d0ca64d6254dc7691522223c554875f14562a340118a950d32223c554803b1cfe2a0432995ce9457223c554803b0c9a573c540946f06d239fc49d84470d2a341410a47698ed22a542fc803d007600fc368863b1342274c408876a8ed328ac552803b007e1da45448a9b1b422a323b4c03d007600fc42b8a0f140e274c6538769109238c254dca2b154a00f401f90f31d4e2a62515c75f007a)) (q (ReplayFast.packedGroup 6 0x1bf4660891512aa27bc8ba88ad108a430c3f28fad8cb21e8a37ecaf314662c2c02a8a890ab62d5c0258b7f1022223c44384691c8204bc54a8b8517ae368c115826101564fbc590886328ba49b49948b808ab708843c7866309d609cc2ad86fd20292a56ada946c951328cc585835d15e6223c5c28a570f062a545b2822116ae012c70288eb12aa288480e920b15122cd4ada8f2f06ae33a455ed661182d2a264478a9516ca2e143c18a3316162bcc1108b571c0a2884905804b11d640744d08a5715121f345db88711642112469986330ca62dc476996631b8259844494a89911e2a545b28b850f0628cc5858af304422d5c7028a2124161c7452b8c1f0eae13041158bd7123224544bb89ef21163f4c27c85e31f1e201c44390c315112a563c1871d1466223c5c2865f217a2a543ab9057234a08ac1fa8e8525292a5632f90bd0f061c7451987cd152a56d41fa8abd15bb57dcb264abd917a2e0254ac65f217a28cc585888f170a0f945908bb7144622648598e53025d28ce7d68abd26ee2a545908add00ae0cee129879107de0b1c165833b23ae28cc3ec92c295bb2a549bc8b20952b280455e8b651f5a2d5c3c8888f170a295c5798057212e26ec59a83e923aa2dc47698a9513f60d9c425812f052e3c8c9938b7f04c22044281919f2482221a55ed2c71f5a36d402b888f170a2af459083b52af52af65798b352b6a295c1b48abd16e219348628adc9f5b223c5c28a57276e3eb45908fb5166a26ec06790e1212d3ed61f4932e9f5b0fbc9974fa78a3a546a7c5cee9071935be452890b04ed171e2e38d6e9efb3774a7d4d279fca5682140d60f05020a146938017247e30b27bad5b115f927367a389cc9ec727bc6ed90a89e2f193469c95cf0b961c842728e570181172e077812902ad09ce27585570ab6172c139929e9e2753b4ad04f07886e29b2781ca4d163d3c0633383f11d113bee3b489e70fd900fe331803f2af134e677d84e51a713bee69c908f2d0d3bae07a8be910fe3b82650c46119413b861f693729d73595c3104eb1811e1882753c2611d3d39fe55688a698ab026404a8c549cfb21eca6e8a5490cb21943114e7983664c0402b4e3589ca0e32718c727244d386e32091a718b90f3618c83cc9bf30a047c843d381de0f4c06643b584a6431c1f78c830c320ed20b2c3a102c937c61f08e34945f2d845bd89b3054a28bc8454dd58eb643543ae4dc791264462672c3af0eb526069288b0c800b001417dc81126da2212002cbd319e6339463b81df111a260445388111eaa26e46b1887110de06c417d858f0cea1964002856699cb1c5440888bd21d60cbc67294ea9b672044507891727a903ae18e831f08c203ac272963123120eda075c6ad0c4a29a444a80eb1f4536b60c98dc69b4b201c7f88d0f827a343a6d0c0f718c13616403927728b535960f481b9082a043a6aec5991a25353e1828d138362230a374c887253a4eb4a8495be897b12f442946938dd21a4c9814d0f90162e52680c4e513e64e1267ece510a420e32445c88b07b133d617493e099cb3b844f64ce39f6a24ea633cefb16d1248e4918b7498b72b5c5c34c49917e18ca1dfc477077e336c5904a9194ae2a445be4c2b8b1a382a60bc8930c65302e5bd868925b130265298b7b13762c7a5f2d29d19b62dfa42ecb09161657645874735961e0ef458640398072217202dc05b0e6910f602d843c97c7016c01c8c08952f016c01c8a968957016c01c84aa936f00e402d89b697bb00e402d8be484d300e402d826897b300e402d8c0a821700e402d810a9783016c6334bbd8072016c91e495f8072016c4af41bb80b600e40dd48158072016c40a46a580b600e43524baf8072016c5e0455f80b600e42af4bad80b600e4b2e4ae18072016c7584add8072016c9b045bf8072016c2df4ad980b64f020a7c03900b6053a038c05b00e1132602d80390991253602d894c85fb00e402d82fc95a300e402d959a959b016c01c8df08fd300e402d87e8959300e402d90c88da7016c01c86d2934f016c01c89a6958b00e402d8e78958300e402d91ba937700e402d89ba86a300e402d8350957b016c01c94f0957300e402d94fc9563016ca444aad80724f4a554c05b007252d2552c05b00724c52550c039286d2a7602d93b49533016c7ef427180b609c2007c039001d2a5601c805b1855285601c805b142920be01c805b105d27ee01c805b13f52a4602d9396836b016c01c81b4951b016ca3448d180b600e44684a898072016caa4430380b600e41814a8580724772540c05b213529f602d803923fd29e601c805b1ee917fe01c85fe94eb00e47ed40778072016c03b426f8072016c13747a380721e8a513c03900b6452a4fac05b007245ca488c05b2015239601c8fbc91af016c85a48cb8072405a463c05b00723392461c05b209d131e01c805b098d045e01c805b022d230601c8da4913700e444d48bf80722f72453c03900b62eb2452c03900b6232a449c05b0072231a446c03900b6229a3d4c03900b62302043c03900b6021a3bec05b11491da602d88c280d7016c035468380b622fa32cc05b17c518ce02d8d848b8f016c7d645418072224a29ec50319550276356809c878f016c01c8a53163e2c245bd965316650e2e02d803916462cdc6138a5b161a492c5c6429fa56246a20ebc6cf1119) (ReplayFast.packedGroup 6 0xa5604e871d28f63a14344409d97260a543448467052a04b404e802318150276092871f025a13d404e95c9205e0c046508d2f075a214c123838d282513d609694e0852b228c27a88eb0cbe573c14a941291d7228ca3d812d16f6008c66d80a489eb228ca3d84f4914704b447580a1114523ae0118a69013a139466c908f1b59228e1c28b931dba31e45cb416b9f1e201c526412d825a2dbc1068b6114d604843298afd02d61e0c38e95fd185208ac4518b1500960d747028bd711d624fc4aa891912ee24a46998fcf167e1a2486880af04ca3cbc67484f92cc2229c29d84c3118124a657e820d16c2194c3c1871d2bfa30a411588a3162a012c85e8b6f165630841fa80dd1e66086c10b932d2691228eae7935920f105ae3298b9302d6573ca3c416b825a08345c98d0902422bf40b59479110e228c1f2846909f2383c055822b04c22a6cad848a38ca63424186d5c3110905ae684816b09f232e48fe416b825a2dbc106812115fa2cac06e8b1516c2012c4948103028a23ac4e98653004602942f9830d17263424451816a9253194c6848cb90c8105ae1068b93024204b466089d3275e05ac3ad854784563dd2295cc810c210c362608677020644fc320412d825a1e0ca85812d0f060834090908f1e2d04b6643908f190e0834090852b196a1934344828b185a4c0c096809703c62f546ad92cb25623e8c8b4830d0c36431c95492ce851732d402b86ef0dca1b9c52280170a8e24a4145935707ea4c447224c878a56193464386ef1d2a40c40628852990f14ac65a8c2d1a220fa41f28c87025134469818c2d0a5619343448bd52bfa48fca4293352352151c36188bd110e2e5c4038c9f0f8914ae65a820d0e3e1c7469c852a841b1e3c6a28657041a13ac94f862326aa1c843919485185908366a286570f1e378c3988a6b16de088414d8d7507d20fbc59f868916560da46a886fd1a9217cc34d86971a22253c4968bd12b0a1a0c481823d041a48ca6a8ce19004535263c78d451bc608841f48b3f07de2cac1b48b6f1aea2bf406e86570d121bf42f98d11131e24b43099585098208ac3ac870b2465344634488d528f2221c3858b93100e34426a2cd511a9235141108d751b7f2bf45b78b3f16f61a241da8b2b242e27940238d83886204ba6a8cfbb1a8935266a28fbb265e0fa41104d45aa164cbc1f4855ba60a156a693c5830f8d32461a0946a8527085c1494c89827a0aa25e7c721096a1d521c0c381179d3136230967c98934f8c38e87831cbd2ebe2688c891fdd247648f88a690ef486c510454d8372079a1dac2530f1631f48eb8d51076a15340af486781ae037c62447d7989a15e4345476386fe1e0c3c4878b008e214c698830b1a92219c31145d38d6e0adc0c591951cd6174a352d6351f1117de8108a4c87ef1b245f486b705be0fda2dac3e728c60f6a18ac23719210b265288b76858f0b1c18a82c88b1f11dc0528b8306ba216450988990946074c68d8819102e2342136c81104d9159e05288908957216c5039663141232dc2e085f118ea33c46c18303176e11e435240a9814a215c5c140a5815202940978b0b0dfa2df4a63888f170a0d4e21b822e815302a4590888f170a029458586fd22e22df2117c7df24c902a637e80a916fa223c5c283bd2b8e2dfa054c35316420dfc37e8b7d17021c3c44787d7170a0ffc0528b0b14ae04f41ae9009115a40444f789ed0892112c7408cb713b602a466e886f07ca08bc8bd8b351a2617dc255435397021bf45be888f170a0ffc0528b0b14ae202c71f88771382300467f89d9144227b46128c131c523bfca75912d0b1e113c1a985b50c6624744bd82d1001a159a37fc817114d09be79481b2814b223c5c286fd16fa1f7c69387631a8a2dfc3c58b650d461a8452b826f1642396c86386530cd22dc45ab80572cc6480c4178baf1802245c7f7883f0456201c40c914f014909be6a28b7f0f1636fc37e8b7d170a349c3b18bb91446226450f89311d1a111c1c887df1a8a2dfc5b286a315e6425c8a68d3b137e3274a5b826f166a1bfc663966108d22ef26a2cfa71709349e37e8b7d10062bcc72e8d44948b40546938e9492873ca473c4803826e1bf45be865f111e2e143ef83bd16fe431c8408b21166a56d47b88e71021259845de476392861bf47348b21148a2d945be8a570fbe3e9c5bf8e5d15e6200c51188990cbe420459a95b513761d8c7384fa78dfa39ee1de8b7c9cd30fbc5228b650dfa2df432f888f1cd129164478a4515e619b41f986fd16fa39a65c283bd1b562dfa72dc66d0dfa2df48638d45911e10fc5bf4a45928635145908e5b148a2d5a72dce5b0dfa2df43298ad716e1396e6a28b210dfa2df4863915916fd351673d8943911e2e12401c6fd1cb62df219dc4b91f4d057e3c8937707de094c9ac833b00ae057cb148d4526f60ee4b18938b0eb20c7c2718943100528ce38f8b808dfb28cc44786fd170a295c403813d10221c7c5bf87832c521dec5578b2104c22cd4ada8ae094671bf45198ddb1f6a2dfc54a8e6907d62d5c0908b710a061dac130888708d24fbca634fb58dfa1e0c55795b5110d28ce4478a3316160d7437e8b8512a627bca758b811f6a2dfc3c19629155e2c84ada905a9f6b1d7c54a8a899c822b8c09746fd94662c2c4478b8514ae2bcc1ae8a8916fe2044b308887110a)))) (q (q (q (ReplayFast.packedGroup 6 0x9841418d1d09f25792171c169042e02945b080ab16de2e4c0f7809d171a0f94adb85f30e1a14bc4ce826716f60df43298d33056234247324169842e02940558b6f172607bc04e8b8d07ca56dc2f9870d0a5e244c2a38e0e815b02b458a8b97013a02ac5b795b720122e320aacca7191a48dc0b48610815b07bc1718b51070a02741f480ad061a4204987939d02aa06ca186c1ef07d20b8c5a88385013a49ec10b80a516c202ac5b78b9327f239545bd830d0cb6048c7d886cf11150c365b0809d171a02b4595927b01562dbc10b80a50be62bf49ec8bf2815b07bc1718b51052e0fa404e927b172e02ac5b78217014a17ccadb8b8d061a2e4c9fc852f139e02b4130953127dd0c360f783e9050e1e2c1868057264d0c360f7866d21010b8e1ff954e842f02745c680ab03de0b6c58a821727be011c097830d16550b6e01182a3018d085e0f7837d0156008c023947b17ee14a20f7c1ef0cda02745c68b6105b62c540f78b3f01562dbcadb8afd0096194c5bd94532a8204345d984fb0cee036c10b80a5246e26744d08c7f1982362c34b80771ee9085e0558b6f15fa2cfc16d8b1503de194ca29809d16c22dec8cd8b93171a31ec10b8b2a85b70b6c17181ef167e0274055865308ce2e1406380470e4a04bc429837115fa2dec086945316de56dc82e85c5127625043678c7f1256535ca598d9309ee476cb18446796f61a2466d42db83de2cfc05580230ca60b6c5bd42e38cda07be0f7950b05c620c458a42e3967e02740558b6f171a29ac1718369046e119c02380a50d120d74659910f2ca2028436b86d50886111465288a719fe43ec32c446785c604bc04e8b8d046e02ac186cb6f2b6e10c47fe895321650b8ea8581ef167e02ac59583f110d20b8c5c28047248a0c340909452861b02ac023812f06e20fc414d8059026e02745b795b70e92096c5bd920306ba443c1868953094629c4b31827d84fa07ea186ce8d1bba18440b4905c85c719cc0f78121181507be0f7950a85b73fe405241ef967e2bf43448b6101562dbc04e95b7171a29ac3af81ef1656431c1718b150e4a085c05282951c562d4214ac5f300962fd41b88295221e0c3411282da861b1b547a542db8be6229c44988a500e225ac61787111196143c069852a852b1b442e2421795fa2d8458a804b167e027405582e316de56dc5c68a6b008e096c0978b7b28a6403c4d292032cc62ecc40c88cb114d07be59f8afd0d1202ac5b780dd03de19cc023812f08622794b308d9503ee2ef20f7c09d01562dbc59f8afd06d203741c886892b6e029490b85f323a61842096c0ab16de02745c68b9300461c3405285f3225502ae055809d042e04b432682950f164204afe825d03de39dc62b94851a810a5609682170156015414a82a99cee1bcc6f24295813a097213ec7a911f904b604e812d042e09f4202829484fb04b432f8b7b042e02ac04e82e30d120aa43c48cdb170a09f453f42a98156197c5bd886907ea09f63d0868919b62a7c96c8a930d9e572480092d7011d04b632f8b7b042e02ac57e809d0f16431c8408b2b167e1a241b48dc51276341466d92d915263d0410a812d1b05085e10b809d055214b413e42a985522c5404e8b8d1726085c0528d09061a347c16d8f14861b2e4c337835d1a12376c4f79143044a22b442288930fc2446216dc09d2c1a198c68484f9061901ae2f3806b13190aa65c982a9260251e2154c217013a09f612e94e0842f027410b960d1a1209f416d87fd1a5e542c1f282a885b7342404e82172c1a09f453484dd09821ab4ae491c3282633644e5427dab9202ac71e930120fa2cfc64d86cf2555085e04e8b8d17261c3468480ab15fa14b412e8a69136613045178b15189e29a432f87cd27b20b6c63e8a7e815702745c680ab1cba2e4c3868c951a124edc5b0812116f65384a1e8a692ade273a106c43910a502ae04e820d07d6119c0559413070a085c684827d0f9a34ba10bc467041a0fac33382171f622e8c0918fa10bae0f6c0f8c1f11a15085e0528c0f172502ae10683eb013a2e741be80f528722a0c10b8e2301562dec23492d888cf08341f58dd10cce1e2402c9425052b0274813931f19110836a858b3f06362cac1b48b15041a02745c693df0cce04dc34482e306ba504c39296510952111414a8913127625446ec84a304c2549c7c38b7b1f562aa214ac09d171a29ac67f8d0512ba37f41ce8849019e188431186950982225c7e687730f9a01c47c382db150a029405080b30cf9083659f8b150cce02745c6967b0d120fc459593df06d208345bd8295172632946828dfd14e61c2ca038b50852b0da414a420dacf60fc4106429599c62fea106c09d0d123c3c171950b25b204b63928a690d5a20949cf84a909661b7204ec20d025a02743c1871d052a119cb148aaf1b6a385c7d284e518aa2b7c4294467813a0a5432f871d0f0608345b08afd09ea2c54702895508ce34cc59590b31d0a2d42233c09d052a04b45bd878309ea197c85e871d0d120fd496c88bd08ce469227ac12d16f6027414a865f217a1c743c1824707d21a2466d8b85117a119e2308b96852b027438e8783052a119c02384f50a86228e09e888689eb13d457e8467008e04bc1068b61025a2dec04e8783167e36fca7d8e09162913d62338047013a58a433695972825119e14a812d23c1) (ReplayFast.packedGroup 6 0x29434c816b0ca6573c2338aff06ba14bc38f8e85025e54146f98471232d14be09e8b2710ee513a233c6532b9e2abc116812f070a31e409e8a0d20d505ae55783bb077e029405f816b08ce2c7caec86d1164a3d5c38e8c15070a04ba0b5c3bf014a1a642f980bf0a5628fc58d8aff163e2b9c02586d12cc62fd47ab816b01a605ec4c78a191b1621bc26084c30f9a307c3aa8b250e1640942e3417b8da2256463a81b30cfa23c40bd416b8da214f46558b2509f205aa295c0a5017e119e34c85f30382287c746899f044a35e434c85f315e22bb466d8dc1246e40ac23c8a9c88c31c743c18f96855f1c743c1936f1f1e0abc02f43bf8c06011c09780bf04d6065609e8e40817f180c33480bf14520884a998195014a008c6a883290e3a201c09e936f08c20abc9f9419590d619a405f8603032a0884a9993b70d3204cc76c83bf2a0a38a44f9953a877f21ac30180bf0cd20884a998195276e04cc1df846708ee19a405f860304424edc4359533032a04cc76c878f0d320efc50f893108ce52941c68a2113be3a342f98ae901ba34ec309822b09821d642a8875d0e3e1f3409e951d0dd1119e50f89311112221c3678811176a2ce457b8447137d0efe96f8889110e1b3c5da902085473a344a68ce92cc2089445341338ce604cc58f8ae7077e2c5a099c13315e23fe457441338d3203740e086fb143e517c59940bf854604bc295822d054614ac30184671aa202944358669032a37cc92d8a1f126204cc097836b0cd22ed405f90810d9e35a47ac452b8c06119c6a880a510d619a40ca82a31be6496c65b812f1d6e56448408471238a13d66528b1688cf21ac3018669032a0a8c0978df308ce56445918b1f0f1237242388e411eae287c403813d0da237741178725014a2bfc3bd82db04c23a7c58b446790d6180c3348195054637cc0979027188e06944a884670c3e2bd484087df08e22ba423f894b19d22ae49a7446786d627ec016919314a50a8e43586030cd213d40ca8047014a1a642338083143e3a34498852b188e0a8c052452b90d656448409616854721ac22382a313f22bc484089bf16650a8e34c86d11af60c34659861f05462ba2233c86b0c0619a40ca8047014a1a64296846710d6180c27a8669032a011c052808d09ef0e143018047014a1a642f9886b010628644ac838b0da2336c526830d0cf619f423488070e4a15740b787c3084e563ca43438b963e2dcc8b88b08811b1a642f98083143e3a341c9886b078e0e2c368808c89eb21ac301844d008e029434c866909ea13dcac88d6b088e287c49881328a530da49184133aa6655f4099959889ef1e5422686690a3602fc3218bb5210257f47ae86f30dca1b9c1c688531e3e005c62f8dff284513d6301925d10d6180c2268047014a1a642968467ab2235ac51089170e6a0d7444f85f5170e204423d8479115a450c44988450fca4462226c669032b33b40ca4393805a00a430942f3a6a20bca135c0230e3a011c1354387816606840bd430d827a2212135c461189a507460f421788fe2ef20f7d0e921862b220ebc9a3147102ae4478014813b2cec58b8b3715d22cbc598870f013902860eb91fc813b17cc5f94015802a028432b809d2a6602aa096c70d130623544e7892d1046345cb30822500ea35ba055c015014202743ca868928f22e4c28d8bb5025a075a04ec0a1002a02ac92e80ab002a0654595809d171a4f7c58a8b6f0142354405285f30a5a29ac5c98d0902d233fc8af9321247643ec265886705f905a638689cf13da208c13588850dae224c456835d130e4c32050c0ab0142011c5bd8015013a05a40f78195282507be0558047248a2cfc00a8669025e2dbc67693b7165610c48244169808e0b6c0ca9026814302845bd80a5002a02ac04e8cb31eae29344448b3f16a2201c684813d08d211341c293a30f121c940ca812d23de14540518d4d1bfe05560c68426825b201c683813c815b134c34b8d8a802b02ac5b7809d171a29ac5b095b703de0eec10b80a5002a04dc1f580ad06fa04b458a80590cda04845bd80a124060554b3881690d2e1a6c32c81b3844a22cc45341698be6362c4c78ca712b2089445992370cfa02dc54e40ad836605a4056821703de02741518c2b172506ce090801482d307bc0b48385282505a6595809d171a04b49ef809d171a2d8458a805903de00541f580ab16de085c05285f32b6e29ac336816926a22dec0aa90fb0e7e4724b38871310ce23320aac5f3138205544e44169802a027434381ee825b07bc00a80ad042e02945b080ab16de02745c6956d17261c346848e5502422dea00ac0ad01562dbc10b80a50be607bc04e95b716c22e3457e805702d22cac00a80dd0c22263c4ca8999186a300444c81b3172604b4ab9836704560e4c93e83e907ae0b042348bde85c709fc67a41b3aada0e1c0d9416996c202ac5b78afd015a085c05285f303de0274adb8b8d14d60df41f281692ada2c5402582e304563dd45fa891319fe31fc2978fef23921844389807101a622fa171c1ef06fa02b40b4956d162a02740558b61042e02941f28b6f15fa17ccadb87d9280a50341bc80cf038655ac1478cc50a5611a427c95e523c105a60f783e506fa2d840558b6f042e02942f9809d2b6e2e345c9870d28c214bc4ce89cf04ce2dec0b482e3288e50341bc81c32ad6)) (q (ReplayFast.packedGroup 6 0x10bc396872b0766033c07d94852b72263c46a8371025e339c2348cdb13f2194c9c3416b8c06017438e8023014a05ac50f925b085e0a8a0b5c86b0c0602fc009815f03de017438e8023014a1c843918e8d1bb60a8c217925b1442245c12d83e50d3217cc1c985cb02d62172151c05d0e421c8c38e885100264eac12d83e51036521451a425b80ba1c7407c41ef8c06017438e8023014a1c7c09e8a4c82d72dd45aa8af1102207ba046c699011a1f7c7b6408d943e3a349c08a4d1961017600980bf0c06023402e865302d602940118047218e04bc12d826f827a3cf499b416b802602fc02e81210ca6023443585f30d3205ac50f8a2114463a3448a89171132076c5ac8af50c1a56e403784c301a6036c11a90c7170e20448a182252cc2135cac5423596b21a642f98393161a46140258bd71b46081c56488c12c96135c92b8909103211dc7ce41db817e004c2f98699032a431c1c981db15da2c143ef835d115a2eac8ba8819102e264c26985e7130e2624449865908f6495a0edc6991d3106564358bfd2c1905ae34c8013011a38ac695405d82d6023400980bf10d6180c02e81370cda0fc40428023008e36ac09794a502f6065459b8a43165e46d458087df09a22b5c901847f0d461a840ed41958c06011c09794a502f6008c0098391017e21540ca91851e0e4ad416687cd1b4a0ca20edc889208a1b6c11a8c16832b1f7c1b885f1086e37247ab8e411296287c50c8a230db21b6c40c8ab91d0225141bb88991126101c6de84a11ff623fc17b823b1fdd05ee5b983531611021605f8603014a3b4c34c808516e62ccc5aa8a5308ee1f7c2688f6d110e32cc4e28a1f1032205c36b884b0e261c441518ddd114a226c309817381620f12042c0a50d3202fc0428cdb15ae11dc597405d811a02fc435860302e6029476986991bea3fe402e41738c06011c09781950c06011ca52812f017e02344358173166e290c5978b33236a372456b92032cc6288c35186a1113220bc24e41738c06011c0978371294a008c04680bf10d605cc40389e3127625446de88890d9e027c5728bff1611027e3c587d7013d05ce3018328811b004c05f816b01f21e0c301886b02be28ac05f816b01f21e0c009860310d6057c7e7920100be08acb14808d16662d545298af1161211dc5eb8e0506ba012c48c8995127e25544bb82651e5e0d5c1948cb32cc2417c56488d0811b02fc301808d014a011c1358348811b05ac05f801301f21e0c435860302be3f3c900808d0da20dfc7a8416b9cae004a099c01318fe32dc60d40f98c06008c052869910d6004c05f815f02a238b40979275086e390451188111132547a04ec09d018f1fc45ba409d8da2354a046c603002602fc7e7886b02be0ca4403813d1c9e0a441a3834101322a8c9fe812f294a307c66d87cd15a62cca042d13709e5020e37281da8027004c301886b010602140239026810b004c05f8083010a2d643ef8f98810b029434c85f3011a004c04286990be63a0c59140858c0602147418a1f15ea3a346bc4083817e023402b80830026180c43582db04de029430f95910be61a6406e8d232b7102360418013017e21ac301866d0242023416d9081014a58344fc86992bb2316a046c0bf01060484557801310d61e6c27b9026810702740418013017e21ac30180c70cda048407c8047014a02341f98dab0b1a354a07cc0bf0026020c04e80c7024219b44358603204e0fcc6d58f5100461632063c60301f2008c0238725025e4714a5281a5127604cc1e18bbb018e08b2099cb3715d21f7c19040f9817e21ac30180a5010a17cc34c8133196e194c294805c813b020c00980bf10d6180c5918b1b162e56443ef8725013a03e40b5812f008e0294b1e89fe82d7390450d80c7900e098406a409d80262c8c30187df162e4b7c05f8b1b147e04dc0908b1f2c2e2b5c90180470d461a840978df317f239047ab894b1446206436d8ab9113220bc2504083810602fc3018121027a0ca2041c0130c06020c099809c8107004c30180830d3202760528047018e04bc11684408107180c05f8083143e3a0404e812592fe2c9a04ec603010632dc09e80bf0ca63cf415f8047014a14a404e4013877e029434c816b02e60abc0098f6b19961b3c94e93ad23fa13e47004013855e05ac05f81730ca6048415c8791077e029434c871f024a05ec3ab812f2a0a4714a52822b002632dc27a42af82e6194c0b5860305723cc405f8121077e029415788071a362c5c5068ae8857302fc0b98653024205ac15c83f521790ae605f817310d6180c1df816b0242323c15c817b8e3e0494254833b192505ce0b583bf014a11840b9817a88c32804099417382d60efc05f860308c205ca0bdc0a50d3221ac1e34173814a57645f2416b877e02940b5878302e605ec0e0c5f7163d05ee0b5878302e61e441df80a50d32153c233852b0cda0fac22381c1143e28645118e8d113208942f9860f2056033c06f906d02f607d4a65452b95e2576457b4467877604dc295417382d60efc05280bf0242119c0e08a231132288448b8a1f1d1a111c3c88699017e14bc1c28c7902e6135c29e85f506ba49b423c847b29d6211425287e516ba2be42f181f92b1914f65068ae48a5f1a642f9812f1af242cc572446782d61e443c183bf014a1a6457f902106ba2a24297416b877e) (ReplayFast.packedGroup 6 0x1c7c3e680a51706009c58587871b9a2c8442c87eb1412283c8dc8d051a8e2e841948d3b073e13e45ab804d0c1614ea194c0a51706295cacf84ab16e109065b286a314ae1a843f3868312061f7c0528b83004e090421e823d06da452430391b283a320dc40a849d03a21292013c85906ba283c509891719822264013833b068e0cd424e9257094621b432c88ad175623ec4c485bb0652179a19ac35d10b2284c44c8347141e245c19d8cc1004e0cd48618f9b115a196443688fb094a07440fd888513121e8c2dc83331fb2179a1a3c44b29e50cd642c8a0f122e0cec1ae8cc1004e11ec19a433b8fca5782013c02700560ab219ac33710b2282465b8817112625943194329a4d621645078cc1141232dc1ae81fb061a0cd47ec43218cb23fca186c8350b7621c444984490c650b6e59a82b995e62d1ca7d847d06e2487c5de42af812602aa151c65d256240d2137d2e120e6599c6dc423593e23644561416b84a240ea064c9cf215102fe32f95cf0ab628b204ecb9f13e5024e049865f024e02745c38a5f017e2ce44dd80cf0fbe44847388cb302061b3c6169364817f049c04e8b870126197c05f9533113d02fe04e812702d6024c13780a5017e51fc66d825d16e902fe049812702d609bc052809d14be2e1c43583ff070a3d0c05f83e904ba2ee42c689f9143e286444485f9133e45944ac846908f24e8c44283d9015e205c0818a79036618ec25688c0817f049c04e889f170d027604e816b024e024c32f886b01920a8cacc80bf0d5a08d2151c09302d60274116812f070a3d0c43581270192197c1c8909105460abc36782b8855f024c32f8127013a08b4097816b01920e147a19091054621ac4fc82db193658343cd80a50b1a140c55782af0c3e217430e84c11e0a430484542a390d627e40c9858d05450b6e1c2839110d6326c1c4858d055e188407480ed223e122400b82030b6d0ae615786211752447a157d2b11752462a151c16f0326030c05286210bf21a54a9a8d6a819308b4097865f072209747a9909105460e1479980c9002e560c1c4907d18a10a8e435959906d211dc05f8ca50d2a35f204ec1270126197c435809d2a663964acc409d812605ac093886b04ba27e404e959904de5764052426f8d5a29a4ae48cd92929027612e865f046a1ab404e83bd14b508d6435858d196505ae093809310d608d47a08ccb20de11dc0b5858c846b08d40938391077a3b9a11ac127170e227c09380931e820294435813d149a346c4fc816bab324c0412e41278126197c09395cf03b604f40b581ef9a362ce20edc7910b7a1c7c123416b888e024c0938db50cbe573caaa8715027a1f447338d1b1c82287c5108a2314862ba4097893113be22648a68c9d02a23d547b59661100615942b186790cea229c8d8836d1181049e04984470722049c0b5822d025e054437e8ae3027a076c0f78b1106ba096c61c87e5044a450c5269661110a56345bb86cf033a3a547d98c5d185907be733945d143e376c52690a91611076e09e822d025e054437e865f0d2a4ac46b58887110a0bd450f8a21144611ec23c86cf0da21b5448a8ddb122e277c44c808d114e247c0ed8b09162218fc3e88715137213e48c1876c83b7111c64c835d28ba22b42528b770fca3ecc31981f915f105ae0938b0f032a04bc571816a832b0694776416b827a4da45c74127812608b40978151024e297c587929d167226ec2fa8be5019e1a548d48b7482a3197c3568a691a0240c49cd8192824f024c116812f0cbe0e4443586fd024e1a5435f86c32562354c36786d1078e18fc94c8e1102a1049e116812f20620e3405f8b0128ba31e459d40bf888e0da423b809d0056049c51d409d9376033c31040938026293c0118b690126027405f8b312a7a11dc57040bf813a02fa07ccc7916d502fe0098b0707225174a1d8ae316d502760098b651022346c59896272b9d024e009886b1a6d023611291431125021659380dd15f101762b78524802702fc301801300ba2144049866d07e20484434809d011a1cb4395872501ce008c3cd937b010a0ac42da409d812619b400983f110d2017405f860310d61c740af874501f1023609e801301260fc402e88510c06027404680231e8204ce394872701ce5162046c093017e048404680a4813b04f405f80930242180c720812f008e44dc1864093817e0174049809d014a180c023812f0e4a05ac7a0826e813b01740498725027a05ac79e8f6d149a288c44c8a21122e287c48a8e8d0d3217cc3948727015e004c05f860d013a2d6457a8d570986431c11a409d8be61a640b5805d01261c9479e8f6d143e3a34306813d149a288c44c8a21122e13446aa81da812705ac05f886b2c1a187c3018023014a024c09989cf0d3217cc02e870b013a287c74683932b720654037860d01b6034c5c384c304b6450c1128270813b180c01180a50266273c00983e50d3217cc05f886b2c1a0174428870b24b652e4217872d0e560ecc6969485170e31044088d8e8127180c01180a50d3205ac00982a324b652e40f7842f07de34ac049809c854705ac43595990c06008c05286990be602fcb06861f00ba1c2c50f8a191d1a23dc4ac83932b720654037860d06e20dd41b980db170e26dc12dc35b2c9507be0b580bf10d6180c01180a50be6004c34c805d0e165664428925b2972))) (q (q (ReplayFast.packedGroup 6 0xa6652b80a517062a0442d8a09196e33fc5a387df176e35fc590837f041631bc8bd420b94ae02945c1885b141232dc3ef8bb710e211246bf81b1141e245c5038bc9041647ec67f865912120a64618834904f20f0c2498475107e0c344234349814a2e0c42d8a0f122e1f7c4568bab0b760822105c0a51706216c5048cb719fe1f7c4258d7f10e21cf40d8820a841302945c1885b140e2f245078917141233fc52b83bb0fbe082422584492cc256d419283491096082c39e4349878612143f48329a3ee2292192c9b106e60f0a105c0a5170621645048cff060a1f7c52b884b04160dd46bf873b158245ec68942099ab228220e6c7931dc505f61c283bb16162d9484b80d707ce4b4c7958b7116fe20442a087670a0e05f206cc0cf01b2037c579957716c902ce1ff94c7016505f61038d6e816710c40528b830152284c44c849f06d62824682839b034e42c424e8bd11b1a251c52b84071b7608240e680b3064a30fc0be88f311ea240c3be87a9047a17844068fec863701940fd4301908a20fc18385970cb10bf60528b831ac6482a037c7df014a2e0c67f8cb70c0a31fc52b806f10e213448e38d77060a1834a1683970e260a660138ab0842b1da453e8905140a0852145ca07194e283c48b8cdf01c63ab48c34233886e02945c180271b01085608983c503be38720f1c85b140e31d46f58c1682a7471459e8b31162e2ba48348b2c82931c740cb8852826b1f243e284af0baa428a075c61d0c42139c076807e81931adc09a838d046503066308619112a1d6a04ec5e3105d020e71a8a6e807f02ac01f8083203100fe01f8b170106223c0498b3e807f020c0a9803f16662ce4aec80a50cbe572481781512bee22548d280eb264500fe0418153167219340a48811007e38cc71582be807f223c59f808302a600fc036809d148a1a543268b390182323c27289f316761c6c064414982a600fc0368cb507ea054c041803f00da02740a48f132b42357c5228ff709da2ce458081e304aa4b3c1db93d71dea10bc50b8b2c83c74ac40a94149996a19340608623075a296204ec0550f1e28b433184eb04e6155c1fa851326fa2254686408382a6020c3c1814904ba0852041c149042a020c04b803f05160bf404e8b310c9a2b6c37382992b6657dcb18871d234a356c0f1964d26464454965861b1f450bf68ea8214851701b401f821507ea4752041c06d007e02ac0098b310cbe052410a8adb04ba020c3c1871d217a005c1fa92a92bee4694b2692d1222a3d940474215829202ac0098b3100da2c0410a8783166e45c458b828b14d21ab4ae4876329290a2e1458b32842b00fc59980ab00262cc432f806d10d20fd410a828ba4fe2cd210ac03f00da02ac0098b310cbe21a41d283f4829302ac0098b31007e01b402a8789055229ec59983f5138e49fc29c80a4826b1adc2e9887d060101b6036803f15d202ac0098b310cbe431c58b8135166e2ee45118899193a08540a48f211cee315c3778eb8829301b405580131662197c8638b17007e2ba409a8b371772288c44c8c9d1666598490188a71666480c055806d00262cc432f90c7162e111c01f8ae9026a2cdc5dc8a1f1262453452188cb12fa258450c96611666288c44c8c9d042a14b44ac8a2113be267c74087df0536229445c8051029234949398741187a0db426084c91ef61f7403492571826269c59a4149815601b40098b310cbe431c58b8447007e2ba409a8b371772287c498914d1486232c59988bb1d021f7c11c8231118217ec47b8395029207e45d642158156111c01f8ae9166e2ee450f8931229a3a043ef80131662290c597825d1666289cb3082312406229c46088cb098a1cea09ac06d0156004c598865f218e1e2c01f93670e3a015c123813515b6020c14083cd25620a7cb02828b1c3504d6036878b0156004c598865f218e2c5c01f8ae90e3a091c3e68bb71446226464e8a1f12624d9c223829b166637e4b309203114e240409a86ad256226ac3f9813c826b1cc432f82152c0a18841b682f5019e52ba036c1530156197c435959926b2024c58b403f807e0bf458b403f82a63c04036831b026a00fcacc406d82a63c0459b80f500da218c3338dab16721c348f886230d2a3bac26089c5167d0bf6036886302a6199c17e8dab055d0bf6036886302a6199c17e90bd055d0bf65808b37111e45c459f406d82a6199c03688688523134c2658cff05fa48ec43341539662027600980aa80db0fcc58083f1162e223c59f806d22e22cdc0ca8151025d01b64478b3f0cce0fcc58083f1162e45c459b806d0652054c5d28c9e80db0fcc58083f1162e223c59f9171166e199c59a82af0e3a0654097809d206201b470b8b3318aa2f14148409d8cce21549588fa309d6186c036809d1a1e4b9a19ad0310c42187407480f309da1c8c8834329844234a4275876e862f1a745b64241942622645038bc908ea549c24f41d1814a2e0c0138b0b16ca1a8c3508a5710d61f3443687d10fce1f7c12083291c0e19645be92ed0e3e242442c8a09141e284c63f89d31132074419a8b2104a61d6c2608317166a2a041a3ce2d168d0c5e12983e124ce033c30888491da61d9c18b826128190cd642c8a131132283c4e98a091a0a1fac1cc916d06da11b413b8766865309045b286a314ae1a843f38659116e1f7c5be87d11c0e) (ReplayFast.packedGroup 6 0x145ab8b6514ae067407b8f8d16e205ac5a38f5106e2417431686310222260c9298711153105ae01d8b7d04162e145b28073164203dc7c68b71014a2e0c23b8859140e22f45c08a9300f654fc3e68bc9000a055c92a8af304563cb4425897480e702945c1847700762df442c8a07117a2e045b2820b170a2f245048d0519fe2a4c1dd8005074a295c059916f1b3a2d1c0818073056e055cadd86491cb246a43228b7f0a46469a0abc07b0cc203cc3138ea309e1026e5038bc91b3a0da450988991412341467f849f0736090409c80b103f62eb447d4073940e2f246ce8369142622645048d05085e4b8424f839b0482162409c81a7064100ee0528b8308ee2d9452b803b164202cc1b48859168e28246788d05060622f45c28a9317021c7c3f79073085e4b841cc84ed180d00ee0528b8308ee0eec5b28a5701362a0442c8b4718ee00ec507837f16fe10bc6608887100e25c40ab8c9f0fe603dc03941578e3a0dfc0028b57014a2d94a8b87c5161637dc170835d04564ac47b38208813702945c1847716ca2e1454995db10be281c45e8b810fde2b1c15c4073876e0ecc12994d2807711dc52b803b1412284c0398cb7113227c443840739412026c65b9419118500ee0528d811705001601d8b7f000a56d463b400580762dfc5b283bb000a2df4386815702d601cc36091cb014a2e0c5be8b810f9e0bec4048b47158e22045909345085e4b8442d80a7228e22146388db306da2dc436d8d6e80e701cc5c2416b96fa2dfc21f865d16fe2df40ab816b2562126c07588810e5a472c5a38ac725c211641748fbf09ce297409a85d50c4e08a44f488331c2a097c1ba929282d701f403c83bd170a2a4c15b953f08ae0dca0abcb7d02ae05ac3fb843e82d7055c5be843f25621f3432e87f514aa05ac075cf4f01d505ae0528b8302d6189c2608c1082d720b40e180f729620dca0abc65d0ffa1b0424d815719ee20020abc31f06264f4490a8424800b00ec5bf80a517062d940ab87cd02d61fec3f98b85000a2e020b5c2a316c9055e15184eb16fe1974052816b03ca07f43ad88510e461c846b3948507e6055a0fec65d014a2e0c1158255164243d4686885b170a033c504844711d107960b58b0b09d640ec8c78255170243d4590945d170905ae3c9816a80e702945c18859141232dc67f873114ae2e04a5c8cdd1b9645ec6a7402f814a2e0c5be8859141233fc65b802f16fa295c5c08f3d2972372c6ae8f4c807701cc5b2937f16fa19741d280a51706159c360849b00762c2c42c835d1412283c5098cff122e22640fe81e5040a0f1c3948285168e531c72084a3100e07d43c085450e110a161e387290042126c56387cd107e201c4b883bf0f0214644f4420596162df45908e3f17ee2e020fec0a517064dfc5be8859141e3304130828d1bb20f1c11b8b2083cb02945c18859141e245c1d281e5115a3e6c72087cd0f9e177c5a38b810e121c94018961f1cc500ee32e86c109361e34143803b168e02cc59083c726760f841e441e5900e40dc4b8403b850e1e3432e86c109360e9401d92e11dbe139c2f6961f1dca4cca01dc78d01020e9436081e5007622020f2c2870f1a197424d80970bd6502c38496010b6a4a34310403b850e1e3432e849b26fe0e9472583390626280c9c981e51dbe200403f816d1e860ba401d41e5ac3e3b44a118ace8103115429b407396ca4dfc5be875f166a01cc3c68b0b040a02045c2407396ca01cc0fe937f16fa2cd43af8205170a2a4c234865d074a122c45e8b81110200c4970849103ca3b7a0fec0a517064dfc5be8b3510b2281c5e4875f040a2e1423483a51cee2dc432e88bd17022954afb8e7d164237145794073966a2d949bf8b7d00e62c2c040820b170902060528b830cba21645078a13122e22641ae86c1074a56d47ca84a3085e07d444087090f9a5332039c0a517062cd49bf8b7d074a39dc3af820510b22e145038bc92b6a01cc081938f20ba36745a38cd7164101ce0528b8303fa56d49bf8b7d166a216445e8b810e4a1d7c1028b85142622645088cfb141e245c5048947152617b42f585df074a39dc32e870700e612741a783f5159e57fc1428829078e020416143f583e605bc7608b4725c211aa039c42f11021f34423849916e2441473e80cf00e62bca0fec0a5170619741d283f5170a2a4c38481f510b2284cada8899117a127c5c0842f056e07f40b643f5966a4dfc1058b7c87e703a404783fc83c702945c18b7114ae55142e081e2878f3d3c75843bf97da3c2c07543a5874a4a3c5bf43ad87c6335c07d9254874b1b3c7ab8bd3168e2e0498f8cb316690e5e75180e887272fdc5bf4375870a392c2a6842c86e72c840598b4686b317f44c14333a78639ca0dac33311a1029e5c080a517062df438787cf14a241344ba84c1036a4e0c5b24083889e21c405387cd0fbe2d945be808318f10d5e17382e106b2005c2b9906113690d4e4ab83d52bc90d2673b8c5723521b9c95c42b9968e2f2415c837123e50c3665e8eb080df13443ef806f0e850a6601e93a684170ef41024209a9ea2bca102c0a517061f7c42d8a0f122e0814104912d1afe16541054209814a2e0c42d8a071792282467f89b106e647aa102cb7f014a2e0c42d8a0919fe295c5408b470fbe08244068b810e4a0a6410287130e7a08c4590837f1c85)) (q (ReplayFast.packedGroup 6 0x98c1ae8b0b1f5622f44538b81022a41cc3f7871f0d4a2efa08aca5716fa1f845d640d9800a02945c18b7110b628246828a131132003c1b48bd1140e2f246e28d9f18fe484452b865911f607ec2518fab105d029e00780a5170600145b8885b1426226492b8a09196e598cb3081e2801f02944488005014a2e0c5b8885b141e274c5048c7f140e11a43018a572b6a11e423d94c7070a05f459080a7001e1a543638bbf10f61c0437c82a114163fd417a918b1e16130406780d9212e079c4b8816712c61bb4a9b8b0b098e43a45bf40a782fa2c8423d847908ee21ac00280a517062dc442d8a07194e28246828c7f19fe551452b8b7d014e45bc3f080d10cb22a3446f88a71af63fd408a400f82fa2c84a63847b08f256d423b886b000a02945c18b7110b628246828c7f19fe551452b819f085e21f422b92e10b12003c5be80a722de0344546816a801f2dc472987310b122c840528b8310b6284c44c8a0f13a6245c50483a516fe204428281d305360d748748f9b094a177c0fa8709001e14b444e879d1d8a2e02007cd0518fe001452b8b570cd62bcc663914d001d074e5908005014a2e0c42d8a091a0a180c585808316ae13a42f687932626425c335929a8107283c4e98082833f11ec00280a517062dc442d8a0f122e282463f8a0711021f340539073197625c40ce86ed1541029e0be8b21298e11ec23c95b5000a02945c18b7110b628246828c7f19fe11a4aa28a5716fa45bc14580a7114e483c2498659242631a20bed4c708f611e4ada8005014a2e0c5b8885b141e245c5048c7f08d2115466b817d11021f340cf8b7f26762c2c456880712e22fb43f782b72bde06dc92a419f8f9a21ac00280a517062dc442d8a0f122e282463f954510220a2c8c388931542484c4c3819d0bce32ec548417d8d2a2efc50580cf1f7105ae5058ff5152e2a92068d42d01be1ce456640a7814a2e0c0028b7110b6282467f8d0522de283c4e98c7f2a8a180c52b828b1566224c4528231046e05f4039409188f62342039ca0b09aa18442cc84cb0c66226c1b78ef880b327dc6ce404198f22df201dce5116fd00be27c9606800b02a45078cc100762cd4020875f01220d740028b57005e2df450988992cc2029ca63838500b231e44b84059800a2d5c01d809106ba01043af8cc114262264b3080a708f6245c0178b7d166a2d941d28f9b115a177c2f187cd114a242c7ce804b15e6198402c8b2100e62e1454988810e1210bca5d40a794e2222467484a303a6224c45288f91216421a020cb7f102202a4507888513a6221c5bf8811012202945c1800516ae43a423d847905361e745b2802f16fa00ec59a8a57122e351c7cd88ad0bc617943d187cd11a2258415285030a0a217c38588491096230426c8a090eae0104058908b1a0a08ac579839d00b22c82048c00516ae02945c18b65005e2df401d8b35161602445908df124ce0f843c380f716fe217c63b8a0f08f211eca6389d3010655745b88649264502460528b83005e2df401d8b35072202cc42c8b47141e274c0398b851ca62dfc63b847b2cc200145ab803b166a2d941d28811110a020c5b888d10c923ecc7c685b31c35020e40892030a060a943b587191add01ce0528b8310b228246828cb701662d1c52b844724423bfc6b58bb717021f9404188c280b319841f18e88805f00bc03983bd16fd00be02c8b4700e61cc4017803b263e2cd2039c059168e02945c1873100762cd45b28a9300e62c8442c8a0919fe34144ed916f012210bc0688b7f263e2e044b880a70f9e29444428c130e1e1eb4b30836d0b7d03465c28059168e024422c80a5170600145ab807310b2283c4e98b65152600ec59a83a50e1a204469082a509f22dc43248fb30f7a46a2048c0a5170621645048cff00b22d1c5b28b85152600ec59a838511021f340488a5122b60e4c5c04091814a2e0c02c8b47170a2d945498073164202440028b5710b22824507888113a6276c01d8b35070a130439b80d1056e3ce45fb864916fe11bc5b840d1970225c477888bc81232d9444087cd014a2e0c0028b5710b228246828cff22de1cc452b8ab3239225d43a1844510961c3c38984cf0d060e745c0889b056e03440ab8af280e701645a38b65170a2a4c01d8b35070a00145ab80a517061cc422a8ac710b239bc3e68a0f15e6245c660807316160d744568f6712e208ac15b87f519dd01ce22a80a517060f84a6d914104561fd40484059800a2d5c0528b8300762cd45b28a5701662c841be88591412283c5088a1319fe245c67d88991eae0164039842f086e10cc7378a9315e6067c0b588ff0c66133c03885e50e761d0c5d58b9a833f598c93581dd16e24d740a1416b88e233a423f889280e711c442c8ce91eae390450988991412251c67f849f093a074c53a832b11262ef44be898500e618cc6c889f105ee4bd439e407390b2283c6a38a09196e133c5288dc9107220dc92986a70b3e13ec2b6405980762cd40598b2106fa2d942388005086a127c0fa81f915e619841f187ff00b2383201dc0a517062d9452b847700762df442c820b1412281c5098b851526251c5e48899117a2e040398b2102d6295415b8ac72a7e10bc5a38589093e1274760837119d212140cf882e82d701cc59080a5170600ec5be8859140e2f245078d471412251c1058b850776) (q (ReplayFast.packedGroup 6 0x2e0c02f8b0b10b2283c50389d31792009c59a8077005e2dfcada826c80ef017c03b8b0a805f1034013c0a51706017c5858859141232dc0178b850466009c5a38e291702571c0528b83000a2c2c52b8b7f10b2283c48b8a09196e096c408920b0b82221c44296611f5a3e6a017c0a51706017c5858859141e274c48b807701522df406c8b7f102222b43e68ac70df200bc74240d9815239845be40a980be2c2c03b80a517062164507891701522dfcae38b8112e25452054c05f161601dc22a837d014a2e0c42c8a0f13a6245c00788111a4222b427c87cd0f9e03645638b811e4e0cfc36386f9003e502203bcb47014a2e0c42c8a1311320d740078629298e085c037d26b0945017e00780050c060e9402f807700de094c054837d07c2499c9d394db06f2070c22a83d920f64f244d440a980be2a52037c05f16fe2df49e8805f16fe1c3403b829b072202945c180050c060dfc22a80a91412283c5038a11142633fc48b89d3179233ec44c809d24aa2f1ca6d83b1019e2cd41f6827515e603ec0378cd708d208d406c8c3129320c949ee88a681b31f343e78ac71702029e1708bbe813b08ac127873d177e1f34563407780be2dfc5c28e7b014a2e0c5c28859141e274c5048cb700be2dfc007807716ae19443c9809d17f22d1c715802f801e0e9438f802f0c7d02763e687d1146645fa03bc253014a2e0c0028b8510b2282465b8c7f0c0601dc3e681d10fa2330c5c08b470e3e0dfc3ad84c10c2a53a46c04077814a2e0c5c28859141232dc02f8b7f17f201dc4048347170101de00280a517062e1442c8a09196e027402f8b7f141e245c03b8bf9168e0dfc17e8253142233ec52b883f105e21c421794db07620edc59a83ed019e01bc579409d8d46112c43c40778bc6204c41e406f83ee04240a1405f801e02945c180050c060e9452b8bb516ae215c5048a0f196e245c02f8b8505fa01bc5be82530e3a320c3c395170b5a13bc3e692ff24320d8c40381cb107e20f42e0809c80df02945c1800510ae282467f806e80bf02945c18005001e0e945da8b5710ae282467f805f16fa13446c48b810e4a01dc34a8bbf0d8a093c37c8d0326ea18fa03bc005014a2e0c42b8a0919fe36245c08947001e18a403b8ac711022d1ca63842f1eae390410b81d9100e41942054077800a02945c18857141233fc6c48b81140e2f2463f87cd14aa1fd443e8fef238e08ac067966128924bfc92a82da80bf001400783a5176a180c129871d19061e1c8aa87571b7258ac2d6805f0ef23acc4b892ff178e0afa007c0d91642029c5c280e116fa01dc2c48011001e02945c1800516e222f408a8b8081c3036459080a7170a01dc2c4801100d202945c1800516e255143f084d310ae0a845048a0f140e1a542ca8cff122e2f246538bab107a370c39d87431616337c5c0884b0e2608ac11d82b729b623fca248b351e7627d203bc0770f9a02945c1800516e2059c42b8a131132281c5e48a0f122e282463f8cff16fa029c06c8b21001e551452b9211051605f458580e102d61cf41158d91151a0854505949f166905ae0528b83000a2dc40b388572a8a01dc3e6828b142622640078a0918fe48445088b7d14ae212c38987112cc2598c3d488a5114e20bc47a88fd11362ab40b584a282fb02945c1800516e2059c42b954500ee1f341458a131132003c5048c7f2422283c48b8cff14222df452b835d115a2eac251806b10961c4c38888192cc61ea445288a711ea23f444d8aad02d707ec069810702fe2312035c73d1aee364403540e1814a2e0c0028b7102ce215caa280770f9a0a2c5098899001e282463f9211140e2f24507891719fe2df406c8b2114ae0a6c1f083ed166a2bcc5ff8215109636444104077814a2e0c0028b7102ce215c5098899140e329c5078cc1141231fc5be80d9014e2e140078a57242205f434a8bbf0542282c17a84cb0cb21a0c47d88db02d62c2c1ae84a301c2034c09f8077055905ae5048c7f000a2dc434a8a0b019e029c5c280d916422efc22d86c5140e2f240b5824f29b64f5c59a8f3b20ba2d1a0bec0a5170600145b88857142622640078a0918fe48440538b8501b22c8452b8ac7168e3eac23f96631cfd05ae34a8bbf1416116c0678ee082cf036459080a7170a003c0528b83000a2dc452b885b1412284c63f88991f5622f49088b812cc620bc24e842f022b41cc34a8bbf054213048e040d9814e2e1400780a5170600145b8954514ae216c5048a07142631fc6538899242203640b38b7d022a1b143fc8881085e3eac6e7849d105e1b6c0e7863482cf03640528b83000a003c5b8885b141231fc50988992422341467f80a72a8a295c8b78a8d22be06ea06cc0d9166a02945c18005001e2dc442d8a0918fe284c44c9211141e351c67f954514ae01a42c49213022a2df487d87e109a6457c585918717c653148ad80250e76201c5bf80d70e1634545ec878d16ad04560598b47014e2e1497080d9166a0e1400788bd170241cc3f7871f0d8e2efc19982e11c2215f472540d9814a2e0c002800f16e2216c5048c7f142622649088a071792283c48b8d9d1b3e371406c9213022a05d447c8fab11260d5440c8844822b02945c180b3168e029c5c280d90b124b840028b7110b628246828a131132003c1b48bd1140e2f246ce81111b3e31fc9088cff0946) (ReplayFast.packedGroup 6 0x214439580c3223d049e0f2812703d316bc2d187c6824f03240f28a41024d079631086250cc639d47124127824e12a495f889703a3197c3114127819201fc7dc88510e4a1c7c78581ba819300dc064841f084207a47a190910326030c0c38c79217e07440938a550d9241646934127806e416409341d18c4218943318e24824f00dc0648421083e3d0c84881930186061c0f490bf10a61c9463c8415024e1f1c964807f063a0edc0dd41278b0628f42d18624819300dc0e88f430e561074064848d217e1f2c25a84b9202a1bbc98140c9911e07447a1841d0e5611a4497801503a2049c0648469006e00fc25a865f0c3a188c34a80cf03a7001437d8cdb163d074644784a90e4a27cc09381bb80aa00520a8c64d2ba9049e1bf8f43006e42447158e2d238603340f68127217e054417084130c11054679387c72592114a093c7c11e4e114c2d185a10c49032601b8825092203241a18f2708a615e495640c9a122032400a86ad0d2216044f984a90e4a01560499590806f049c02a80370d5a336201bc055024e0e1444781bb07ca0fac0e88bef006e462c35c9570806f01544478385024e214c01b815103760fac1f281d117de16ac19883df0446064c25b886483a306ec1f2805507d6049c4128487002e074483e95c883a31ab47a4415180aa0544093403783764c141f583e500aa223c1c2812710a6198c85b80791bf600dc391871d1a1a1e3c0c98bef04e6121c349403780aa06ec09383e507d6198c85b8079006e3854ae4403783760f941f581270cc6015485b80791bf64c141c28853104a1cbc0c987892316121c1e88037019a3d2430d8f1c837701544478127037628b43318f3f10d106ee0938055070a214c32f8a691a6221a20afce5d1285015602a80aa827b177400b4055800a049c42a865f00aa07440e9813d07ca29ec12e81bb16e504f6840815f16462edc5108917263e2c341ae8b89027a53aa0e9c1270cbe1e0c699908118910746093865f000a024c0e895cf03a62c948108aff15c60d749458b27107e3d8c78141d3824e197cae783e51a661d1474241d1824e024c02a886b000a2c8c5c3881103a22c340e995d9115a27e47b194711711074ea388f3c83a32e1c980825d2bb227e20afd31f1e79015602a8731024e197c43583bd02be420415793652b22384c958906f070a3d0c758824505c5057e1de80550e6221ac002885503a22dd4157815f149907463988127080a001442a838b0377293498f8d0e80ab049c1c28e850e16197c799873110d621543ef825d15764c047a989ed2b0601541548735055e22b40afd59128e2343a093c12702be00540098385037607447168d3683a30e145fb812683772c745fb82ae824f049c0af801500262c1c1c281d103a608840dd8d3683c7024c58e41d380262d4c5b5876102421f441ae8aef115a49b476789ef163a10bc48a83e51dde0ec20e8c04702be0054009840117a62daa0e7c72b0f72061c2154127824e057e43580aa824f049c00a8013052e0fa469b90810f163c8c5579644824f0a5cae78015002619a4093815f1639049e3c895cf07d22abc334812700ae3c8a0ddc78905e61dc20d6c82f094a098c2218c16835704bc5a7419f97d203aa0c6c3970c4105fe77b87c90f8a58242ea8e4a82fb203c9ea4173846e3a8418a8399035a01c20b5c62518c213b43a9953e82cf1cb455f411592220dbc1ac410984ee083c0068d9a81c311146d4914d0231036609183851f62191c2908eb51f420f7c75f816107a606345f840b5816a05ca004cce906e202ec004811681671c4428740a58d9613b456a407786f236da032c50f0a69010639088aa805f0c1c5048d05140e3be43198efb0e1a08c447288d4804f0dbc44d401b8ece1dac38b8508801f1fbc1fb824d2a7e13b46cb4005800a006c5bf4005800a003c1d28bb48037003c0028651014a2e0c42c8a0f13a60e94408801b1dfa1d9200dc3a5001e006c59a8005004e212c0208c76804f1944320400580ca009c5908005014a2e0c52b8b57007600ba032c0a5170600140138b2110b2282465b86031ad607445db403b90b2284c44c8a091a0a01942228ef901be22a4426836d06de00946b684d1098606ac45f84a511fe0d7411e402f800a02945c18b57004e2c840598b4700362cd41c2800f10b2284467d8a0f13a6180c52b805f16fa00ec03b83d707be040c0918af307fa425c0a1804503ee2dfc0548041005d02a6408884b06da0dbcb308ad10ec901de52b80a5170600140138b2116ae017c5be803b001e006c59a80b3168e11a42448487117a2b3c5c0871f18ee0eac5bf405f90b2283c6a38a091a0a31fc67f916f00bd01060528b83000a009c5908859142233ec00786030206048c5799097092a43e201dc0a51706009c59080b3168e006c59a838510b2283c4e9826118f22e044b893bd007500be5ab80a51706009c59080b3168e006c59a8385000a21645098899141e351c5048d0518fe33fc52b88bd17a22e0402f8040803702945c18005004e2c8442c8a131132281c5e48a091a0a33c452b83bb04d20da461b847717a23be4130802f16162a540528b83000a009c5908859141e351c5048c7f19fe02cc5a3800f074a295c5da8b5700be2df467e801a80bf13445ee94c5004a264406b8bd9151900be00784770c52163c4444027814a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc2268b5302422bbc025822f06ba45f46698b67093a254c4a88955122a32dc48b8da319863bfc19d820716d608fc1358905000a1a7c3b4403f806e02ac0098b0700aa00fc1be80ab00260054097843708e208bc16780f916cd015601b80ab00260054097843708e201541178f8116ce58a45b4405586e20eec5b1843708e2293c35a8aef1276377465b894712a62fe4661906319d2598c07540378cbe005409780ab006e024c05f8df300aa573c3c88db5007e52948e280c52b5a329465b81a51ede0d3c050805701fa1c7456d824705020f3416292b11d2d03f601b8093017e02ac00a812f0cbe0154ae791c5294a00fc6da80c5194a06946f98cb710d6076c8fa40a190d607348fa4055806e024c05f801500aa057c72e878b007e5294062825d0a36334440380a0818b02ac00a8df310d604bc5298b1f15e230240d28a150272389a05fc65f015621ac8638e3d26b209744fc4093806e197c00a80931c7a4d6405f817a812700dc00a809300aa057ca5280fd1cba197c89086ad1e8241f453f949302d9024e01b865f002a573ca5280fd0cbe005489086ad14d23a5c6509188806f197c00a812f02a2024c1168037059e2c9c38f817b22421ab4650903110a6086c062417b802a04bc23880fc806f024c0a880370c52005432f817b2c721c7c56e417b8f0640bc42e4037802a04bc238865f006e34cc81780fd99b6001201bcf010c52005409780ab086e11c4398803f06e247344a98ddd1d4a53ec7e28cdb0f061c7401b800501fa4692049c17b02a2197c00a812f0156024c5848aff03760694294803e8377197c5848aff055e1e0c06ac71d2bfa54aa049c015025e02ac0498195163e005409782cf01aa2c9a0bdc15102f6197c00a812f007e0dc4055843708e2024c0dd8b0901aa32948658b108377197c00a812f007e57dc1b88151015610dc42a91cd1f0256b45ba87830e3a3904b268d0e82f7197c72441518126097400a812f015611c421b8151000a58ec584822f16e5054600a80930cbe02fe89086ad292a29a2049c0ab012602fc53d8015025e10dc2388735045e241a05fc015025e02ac21b80be81d716741a840bf802a02fc1f294a5007e0fc4049812f01560544075817a82a3005409780bf07ca00fc1b89041012602ac15495ad1b7a1cd2075c0eb15ca2c34a7d90cd1b9103ae1178dbd15ea3df44a940bf812602ac4358015204d0156055886b00a9024e32f80ab22d64dfc04980bf26610356329825d02421c7c06a95f726464b94b2691c10f062914431861681ab005409780ab045a37cc57f8b1b0dea012c1ae8471093a254c48a8da31c8209844038e4f2041032610c82ec808f2474168403797123c0457c4015806e00fc23b88a3006e00fc00a8047000a054406480d50f062a3c01b803f002a011c00284770156004c075415188ee02ac00981278ca603aa06ac0c91c5a0054055801303c503260558013111e005469b8037007e02ac0098015019211dc52787252b8e2c7457082611c5e0352075ccdb16c503260558013002a2d9c58380c916d245c4ae38b1c819302ac00980151799028e4298851039d00ce08888ca802b03248488033002a27cc25480c30e4a028c44792b11f7206ea051d0910066049c00ac0331e86108c39580150f9212d432f81c70c45005600a80a3100e00dc07595c9135503ae06480331e86108c0758a4106fe295400a80a3100e00dc01f80cf0c3629a40e240eb9e8603ac52a865f0c42033c1bf9091002a028c4038037007e30240de9209180503ae01984230192197c0754033814603240fa8f4306fe05443db8429063e00cc52481d109c2139440241d18c4a18740e1916682a3032405181f51e8605440e981d109c2079c03f41d38192028c0fa81c7819e3d0c1bf80150146201c01b803f111e3b540e2cc09037b293400241518192028c0fa872b002a201c01b81c70386071407981bd085204c417396110c32054400b8cb903e505462ed85cf0e11005605180c9006e424400a8151030e07d20a8c64d1e7201e403d84dd09ca12cca56837a802b005484880a30192074c03f815103ca07a40fac38d0f7e12a20f4c1d300fe1384958901483cb030c7a1872b0aee1e9a0e9c0152122193406482e103ca187474a81d303cf21441c684b528e90796064864d002a07948c58851071a51d425c86ef0c7d0796064864d002a058c22b845108323d0c63c88af0375058e1708425085221441c6947517b612e40b140158c9a028c0648037007e1ecc3db87b52236214c71584a9085203ac52a8c9f002a079c34a81e51f16188c29080cf0df656420f3c64d0c3a079626e825c81d701e45208ec68147028c075838d10a20b840f287c3174e15dcb08807e83cb03ac1c681e50966079c24041e581461eec075838d10a23de477484dd015621aca9740eb81922fb405182e11e86214c63c81e5084e079c32f8eb10c3a03ac317888f1bfd079e05182e12561079605182e1256203245f68f43024f030c83840a381922fb4051812710a24ec41c641279e86064c21640a381922fb409380a303a73d0c061842c8147028c09380c910a20dfc1c687cb096a187433389a320fa3dfa051c127019e032401b803f0d2a29040f4807f03ca0c7c52a8c9f084a10a400a885106fe079c83e80a31a9611dc0e941e597da34f43e2845325c2) (ReplayFast.packedGroup 6 0x18dc0ee91450172598454e420786a20ef40ca82070dca08747b0821717420fe407e42938ca20fc210bc195077a0d44103821d0dca3c6c0dd8195077a0d4419d815f040e087437286030fa61f340aa8d0f0526085c260941d05760aac09782bd0206048c093804b01ba19da15ec6e50c8d0aee2f982f28557343c15d421782aa06ec3e682170456191c0818123024e012c155812f05772b1c158ce4103550aae06e814511ce3414458429382aa06ec3728f61177e0a4c10b822b04aa04bc2318e850c8e049c0d58103009603741b5903885270abc2f986c5177e1a540aa86e51ec216cc3148603034a1304a0e84ef094e118c742863f024e3fdc0d586f70c1a17744ca89991056351c49b875f2116143c4b488d7025e0df412a92f284a31a548d682ae843b13e429185170a3a03f4a98815501fa380c4ea897701de16cc04c87cd043a06ec0908ab5024e422c26082170eaa0a4c1d0421d9c06275467d89cf1a0a18a41dd81a50532049c79b83e1025e59848ec847b112622941c988e101c1081e0ca87d30faa0d441de87cd05560fcc10e83fb1886081c4158527195a0484010875b057a0aec15882511d0a0f74178812b069a005a103c4f90e6201142908775037603bc1ef83d70f4a04a40de835d2046130410343fb82aa13e4a47871d008a14843ab8755037603bc11584c10f4a314c09343f7a99e0fda10ec1950a36194407e83f9043a266c32043f9a3b211c474281aa87e70ef468783f306a10fdeabf83d887e7390444281ab0d9e0f567b08e8485570ef40ca835108d232fc15583d507e50fd612983e128190f5638e878107aa255c84295e487e7476407e43f18f260cbc321821d1dae04a2155c46923b203f42909420840f06ec0aa81a5024e06f4025908b072225e4477891b203a3d9c1558683040e490a1f7d08f29450fae0c982ec87d306bc54642b98e4e148425f42a985520ae403f43e5858a1c221e9c2af158d0f3625c90a487931b3c17643bf917a06521dec195076b07a445e401381de004ca6443ab886206aa1d2c2871d250cbe3918e9c808f0cbc02343a1843a0f7a1cbc589072e3f5a1ccc42f088e22040af4397859a4b8421243938faa1f4c31940c99e4e508c064438b812a032419f437b88aa46bc66b80fb07660edc1f08aca86f306f41eb437581ba3be46f080750c661ce4472861086e70bcca45800486c73f2c745950d05d90d66394872701d10226097808902d90d5e3328cf682ef101c2078ad902ee229a1a8c1950f9e03aa1a7c2ef04510d1e5bb87cf16e5008e394872706fa0f8ca31930f00450cee3e881948673224c03843338eaa1d6c3c98a1c80471c74011432b90ae282463f85b9242634fc4684321907e165c422431f8ca200f493c8016850b080415c870880c7018c1424291805a0a42141c283105502f642680bc862f01f4948409382ce024a181c6e518d90c0603c8e10803b19cc00e42fd8ce6580a00fc673003d0666339819885ef19cc2c142f58ce6161a002c69100090bce345800485db1a340024193832600120c4c18900090b8e2bd80048317062c002419183220012170c6b700090b6e2ba8004858f1b8c00242c58dc20012161c6df00090ae63598004855f1ac400242a98d5e0012152c57f00090a8e2b88004852f1604002428d8af20012142c59917b10a0e39495f4850300ac180427d8906443a13acf83175909ce0168acc80c3202c9a2403b80c200ea0b5c65d1d95042e365816a805300a443340018002042a136c811151509ae0158ab084d300f4a0042638e3e104212fc727269509761c28e4a84b71c8c722424d8e4a0eaa123c723257909063928776847f1b248a342358e5253ba117cc9703490886029878d045d07c696981f1044108ce3478004845f0a1c0cb8c0d058e49a4761422382464e9c231803d05064a4c11083430696214407784b90f95088609183e707b5087639087230251004e00983f28437004c18b41538026054a10bc0131ba9085600994c28303004c0c0405b8026016a107c0132131082e00989d08413004caa642058026548a0fec01327cd07d6009954683d3004ca9241e7802650a20f2c013282d078e00993f683b7004ca4d41d380264f3a0e8c0132731073e00992ea839b004c74341c7802630720e2c01307f506f600983fc8377004c58941a58026299a0cac013172905ee00983f882db004c59e415f80262e620aac01316bd05460098b788273004c338413380262db2097c0131651049e0098afa8243004c3ce40fd80262e4207cc0130f2d03ae0098b8a818b004c3cf40bf80261e6205ec67b0cfe076405e405d80ba1de2055c4d1132102862f68554813f0e340aa40938f8a0d5c3e1406d8d9e4ea202ac0130c460ecc1db84b7043a093c1d0812907f500fe0098890806f0414460402390a204ca00ac95314e2128c674822504f9004e055801310d600540978855006e11c401f8055163a0fbc01183b5218e248432986691c8222244038d0f08021c9404f40238156004c0118005024e02ac009886b26b234da02ac03f0156004c01b8a4f055e015435e8aee80ab02ac00a812f034a254449d878b086e11c409b849d093e0d3c02a806d210259146114055a0ba04e44dd403f802a04bc0558013006e2c1c01f8195163900fe01b80ab00262c1c00a812f086e11c4527886b0722)) (q (ReplayFast.packedGroup 6 0x19741e380f702d60084b18807d04920b746d8833f2c120bf404c85852a5209ae17986cf1ed5025e3608096842b0edc12483b7049e085204bc09720e6220415b80f700f609ac1be83b707660f8422695ee84d7025c83988812bb60adc07b8f8d0f9a01e40ce807b001e0e4418686210c4a4acc38286f1087243940e482f31c5605bc260885f140e2f2450789171412257467f94a5033202541758e25100e52f4973883f107a1d0c1928f7305fe1cec14e826b1092162c2ca867e841b3d5c0f1410b8b4e588a04bc32306fa220404b820d22c5025e1918097001e217c5078917021607ae0f582cf96ee0b3c5a241eb99b600d4a1a410b9102042c5d887cd06fa0b840878a390c4a023c96b945b149a2ddc5ba952d1611043e0109181003e0254784833e812f22040858bb106fa0b8c0f58a390c4a4d541b9808f05da169408780970b0907ae25e82f3000a07ac6f342e39102042c5d882e1018a0b8c51c862526aa023c1798a61223a46bc47695a285c722040858bb10042460410b825d21e20c4c17986f11d8d085e1718216867b119c2304323867a003c440810b1762576c3e6885f1412281c67f8bc92bda118475786d90db61b3c23382f305da439453085a50c4a0c8ca5293cb012e161425388bd2cc211ac452432388c23abc36c86db06fe5824adf80990646161445284a7117a11ae59d80392545119e3688eae88c32ddc6d78b32821735cc085433d8c9e0cf432484538c3a2204227ca39096658fa19ecf8d01ee4ba2007c00f067a113c22a801110fe11440a895dd01fa57641468373084511461be89cd1f19113e007833d06fa1b0444082b720e61fdc3fa80f7076e0ecc1f08259089b0084959433d8d82576c0078127067a1154225c21d0355112616781aa814b004422a87f909da02946728624867b0cf468782b101d6343c0ca8bb105c206eca8a88bd080327b423489db0d7646ba170c37d07c243fca6d82450766100474d838b003e0b8219ecd0f002638e487a81bb02aa22b44f7891517ae08ac6d092e8801f576c1de86c1001e19741e3830d08b611740b5430d804258c415b80f7076e0ecc12281c4801f0ef40f486c1001e09fc07b82b708aa0044160815119b60a341b942c18c923d1c186427f8d823e340a88cdb0892441202ac64b00aa315a060c0c51f22096202ac30b00a9003e36583bd20e61fbc085800f08aa00441d780c1061907b613f8ab707b60b040f6833d091d0b8607b82e108aa55741e9840100fe1694270935505e511263128447a1ca1bc417942e58db20b9221fc70d074510f621792e1093a127c2c4843783f220ba214c42320fa001417685a126a9108e31086250de2168417944218eb608ac454441f9b4e2be220ec80108251056218904c882701fc5f4862103862202208ccbf2899103eab18409168910360028a61085106de17082b720e606dc205d0e50c49101615282f2880358c497b808e87fb0a343e443fb852e1cac3e143f98e3a38da1f9d4bf002e0b1c17943f1854a0c0413443dd90321bfa154c725104e0aa21d0c7c3051a01fa1b2c6ed1d76229a1a8c73b0e861c4c182826a85cb13fc31c4241802e0b94120433b8226044402d42bb86d2260c46a88d3222627b44e089df107e2f4c5dd873d0fb61eb460990eb046216fa072c18b2962072407282ab852e0012154c2a50f850a7e0c582ec84d30aa41528217858a0bca0e6d32301e60a7a0c7c18b0009057e01e85270bde404c00b40138f9a0ef41a8833b02be063c09986c111020734009821721ee19247c68f33211e40c413494a30132149a10bc0fd1a1e0654360815123b211c48378a4d03561b3c1c292e108b20bcc17682a305b60644878819304b6005a009c7cd077a0d4419d815f031e04cc0ca81cd0d8222042178d0f002605440dd835d01fa069487a81550242227467089d723b2049c44c847908f61294901889303f20e4a009c6c10c923e348479031002507363608881039a0c0c1038040839b4dfc38e875f042e06ec0e687870a220bc210bc8810536010638e936b1cc2423c7e48040840f49dc65f8044831f0ef40ca82170556063c0fa83a10355063e3e683bd06a20cec0af8195040e05442f88217055620ac07e88090e2a0eec15d82af11020e840d592e107a6115c097836502aa3cd490180b99c16273c8ec818f01721b6c63f847906da0dbc66384c300b50d9627485ed0b620b6c12383330e4654e41f54247870a10b40c88193002e091c144836506990e868d080fc857706541038151055603f44048a4c85571f341de83510676057c103821705760bc415583a1211e1c74730881e87431c74271952a85e31c745d0878727fa1d52155cd0f040e05443e683510676057c38e82ab0eaa1e1c52682af110254fc97081d28557081c3e683bd06a2085c15d871d27fa2e8415542bd855e099c002885311020b1c7c942bb8e3a54dc26f952a842f343c103821706a20cec0af821d0bd6054415d8a4d055d0aee0d587cd11024b842749507149a0a8a10ecd0f1c81085e3e683bd06a20cec0af820701320eec10b821d0e3a0aae7428e6103a5099e15782f2843b1c743c383a4842f05440aa85b3012e17c4301819501fa1c544048f350a062754726892b0d9e099c05c82af026e220409c93331c821c240d585e925c102e640487150a06393479a89d51256) (ReplayFast.packedGroup 6 0x441406780b707560e6a03ac0190cba003c36080751f1a033c83e80ed016e471415f8f510d9e39dc810904d0862377a076d0db21ae137411f8089294a026e757933919950226970838d083a46344404075803243d40078859140e02245098899179228246828cff00ea006432e86c101da4714a5282b5057e316414e8cdb163e2ccc5a2916f127a10c421d809a81db188405bd07d016e070c22b8e15033d02de15b94b100f2067a044c07500321974360800f0c3a441426e907d000a0bb415286cf058e005c7a88107071a508a03ac0190cba003c19e80378d821874882907d04910066360800f003207a401b8f8d0c92080c30e8075206213b40eb90730e3e1fbc05b841280eb1874067800f024e06942278881085e070c04489a3044a33a468284f112a210f47554037801e04bc0b68369024e055436081511b8a043449d893f1282377466d8d05128e351c495895305ca22f40ca803720e61c7c3f7842f020e24e40d54037801e04bc0b6836902aa06940758037085e127c1cd81f7027e133cb3a4037801e04bc36082b7011e09fc0d580cf0862022200cc6c10032057c01b8f8d0c92187403a90730e3e1fbc81884ed038601fc05bc3110f922fac17b40758c3a033c02b800f02f621645048d0508a610bc0e189a31c2a13c496a8eab115e03e49618441209a0e7c1b4948d184d00de0af80190d8200dc839842f0fde1c7c007885b1412251c03a91c5294a0afc66d880725f22d1203ac85b142233ec51b8a131132281c6538a0912ba01d201bc00f02be006401b842f10b6284467d8a37142622645038ca7179228244ae8075294a0ad466d82c1163e2ccc03480670fc2026a03ac42f25c229242c482c117864b742c483ff0f4217e452686d10116201c19b83dd2746354c4be8725134e59bc3e14037801e216c5088cfb146e281c6538bc9141225746828cff02be0064360886b056e22040ce87cd00ea52940ce8603006e01d43108705039205bc96e85f9149a1b44045867d07ba42344c286aa80eb0b6414e8cdb1112221c58f8b330dae0f748b78d9d020a09d201bc19d019e41f4a5880ed094e00dc23492df084e0d9c1cd839d060a4b742fc8a4d0da248dc8d9808b07ba13cc38988c10cb202dc846403785b20a7466d8889110e2c7c59986d707ba01d401b8d9c82bf006400786c1031e0cf47c686490c3a13b40af92e1294a075a0afc019031e0cf40078f8d20fa057ca52800f00320cf47c681d78c92332c75783030d9e386a0afc6c10c9218742769031126a0e3482c8e512846057a0c7c019001e1b0442c8a0919fe0cf47c68649019e18740c784c103a22204217904d06d2309c59d95011e99063e75e81d68033003c3608019031e41cc38f87ef020e3d4415f86cf100e0bb43e281b90622117a0c7c00f0d82063c0838f510d9e0bb4105c2f320fa102a0c7c0190d820adc0478f510d9e0bb40db82f2811f063c0c590e500ab4d541764019801e080c42d8a09128e281c3608019085e041ca52806d02de103ca52808e80330154007805702f61b04440842919761fec036907d03163b1c31294a50de213943a6875305e6161404c8019059622f4a72406d85da09249aa4055801e080c42c8a071792015408394a5117a01b45bb41078d8210a49704055801e080c360888100aa529445e810716ed080e3608f8d058605de83e82ec808f011c612405588c221645038bc900da10a440083131d7a1f3402a810708d24b7cadf840d06ce41f49c184470c41041e42c8a07011f2f2445e806d964e2be459d810d275a367202ac859141e245c45e84931c3e20fa007d5db00aa117422d816b00aa00442c48455001e01b40bb808f03d61e84101885f141225745038bc3020d080e578963b15d5041e653847b08f211c44538b4512fa48dc04bc107134d023e02a80110d92115404b828306e60b6c04792d7014b11c4105406d80aa004436480a500da117422a864908a2187479984c10b4e080c38486cf041905de02a80110b1210bc007885f1422284c67d8899146e05dc160c29d178607de24e81f7093d0a7666d8af083ef07dc21b417780221b2422a809705060dcc16d808f25ae332a036c05500da0a0c00886c90b12117422a800f0582529442f8a091422251c67d8a3719b631dc0bb872516e905de4438ce919b6201c40c8b452bbe29741668176850700443648455051a0dcc04b40f785c61882036c05508aa5294665805500da3e341d482d480db015400886c908aa5294217800f10be281c5098bc9113207ac04b82e306e60ebc1d4830b00da1bc416d93f105da023c7b993cb04c202541a740978d92108a036c0110d9211541d782e306e61bc416d82ed011e4f2c17f809505dd01563608055056e03dc036809681eb31ac3a14055812e015407a806c80ab025c02a806c849300147e582ec80db1b0432e862080ab03dc04b829d047e01fc32586c121ae0f1c26e82492c620ec414182e1061a0c8c7998f53002e0a2416b822900aa220418c834d07a201b43204323812e1b041a49512861b0b746d8833f05f90b8636090d7047e01fc32582c305c60b846d882f31eba2a1c745429d812e1b0432e829d03d60b8a17fc0212c620c2caf542e386e60d8c30e429d812e1b0432e83c7004258c407b829d02d60b8616e8db1067e097476882fd0bd60f9214ec6c1012e))) (q (q (ReplayFast.packedGroup 6 0x189483e806c80af000436080570137198404d405780320004729838507761b0400780f7021a1fbc839845725c21164276932300ae1892086c0ed28b641bc0478a4d0daa1b5c2348a5316ee2bc45ba885b2cc2257c38a8a09141e28443d48d0513b6245c67d88e3072e50fc070863281ef1b040839073110201b404ac18b1975001608f883a8003000433086c1001e55dc30e80f321ca00141b981eb14aa0adc755845f06220632002c6c10002198430e90e5098255dc00c80050086025473e8ea302190256a2d8a4d05922dca021c3591d09001636080010cc2187400c838521ca55dc0bd8005058e0b1400b8487003e4b8427080e9051253e200fc88110820972000c043003e003c3608055012a3aac0008625256604f443e8ba68003003c02180951d56033c0e189a309e2000204ac01f0086015436082b7110201ec03c80f7019e189431092b30e0a00840e48199012a0bac712813d900e04ee526811ba85e221a07bc01f008601540078857140e329c00c800121ca28e42598021019a03dc07cc6d127f50336ab180cc81ef2fdc1b380cd19b6293491b8469100e040c3758f5e819b2c7c20a8b448003003c3608043019a007c02a8857140e329c5048cdb1e0a0004a7b850328fd0336ab180cc8003329c00780190d822fdc392936b06ce129c06685f919b63c143688a4d246e31d44c1948109f247a445988070e260c54000943315c9033658f8b4508624e0a02ac6c1001e01540668eab08be2954188818d0c4a4d540bb40cd838606e431290e50009015636080a321ca06dc02a40a386e64c741794043801e007c03a83ff0f42215c5038ca7141e274c504895d1a0a33fc00c86c1263e2f9c0e080a3110210bc97084590b12023c02180cf20fa268c70a8389015e015c30e85a7019a4a3400b87090b661b3c459822503660e6c4be89a701ed03363d081cb0736213406680f796aa02a45ba40cd994e1b445268c7511660f744be89a680af1b0438287030de203da021c00f0032007c03a931f0d82028c44092e10b121164312926f21ca3efc0578857140e07045048cff17ce03e41c28a1119f6329c50789d31a0a023c2348057071203340818043246e005c5aa8b7315e22dd449185b3044a45bc6d480a91f5e09c202bd0e51f7e4b541c280570662106c71287c9100e1c2c7c28a4d22ee0f7c0de8b75056632ba07bc88108b24b8483e861918ba0e24a838573002e12240f940a3803e006400783850d821fdc52a8a490fea028c83e81830c4a4acc87284b301ee3b1c3db82e70e061bc409e40f79c4a04ec21240a3870a52c4051408f99b631dc5ba40758d82041c04782b6803f003c42b8a07194e2824360801f006e03b489e80f6803f007c0f5802d8d82003c378820b00d9007e0078857142622645038ca714120064360838500ea2204381810701da03dc01684c1003e189207bccff27421b4452692371e0a17e44598feb1c76337c27d915f0002107a00fc88125c2162422c842f001e41f430c89a31c2a541c17a80990b6611cc234801e81db388458f40759d7a0064360800f10fa007200fc1f7053900761c2801d00fa16b4312907d1c2a40ca00ec38500fe0c4c215825d067e41f4959801f042d006603a80190236007436090d321ae137407480f3047e01fc330819f14aa1cb416f87c90f8a2fac17b82c31cee0bb425793ca803b0064360811b21a601d486b84dd01d203cc11f8661031e03dc00e80ec831f01fc1c692e105ba0c3421282c320b21614179411b823601d400c86610d8255dc30e819f01e6137415b816b01d20c4439695bd257d046e1de80750032198400786c121ea046c0c7819f238a1b04abb80cf01e60adc217904c833f0d5c73e92e2831f006403a90f5023604dc00786c125be2c7c42c8a091426251c44c8fab2aee0d5c06780f3056e10bc970849f10e64714b308ab90811046e00c86610d82046c0afc1eb01ed046e03a80190cc21b04abb83570c3a03cc970841d09ba220418e8313071a03a419f9609061a0264a948e8b04d501d600c800f0d8201d40f483bf023606ac0af815121a63ea407982b714aa117c7558311031a1c7ca60415f80ea00640f483bf0236063c33086c102af55dc30e90e519b60dca08dc6610d823a8c08d815121a64244074411b8cc21b0404d86610d823a8c0ab82b714aa4b8466d813e80eb006433086c1001e01d48698fa901e6046c15b8a5502be3aac22f8311031a574438f87c917d60bdc2f782c30e12557c176418da1ca18bc3e4411b80321b040c694a5001e01d47d484c121a6033c0cf84ed0cc23d4466586cf060617bc08d8640833f47140e8841503c50636360801900ea3ea426090d30cc2026c75786cf031a332c9d6847714a22cda0c6c3590c7e12cca3940758d8200643308075031a026c0c7c00f0d8241cc75587ef0e3e57443309577082603a416f95bd0f89063642c8a071792282403a80190cc204dc360815f294a3d4444386cf02f6336c36b8b3300122d120bdd0e705e5057e36086612122063209fc28d084604367df80e880eb006433086c100ea026c19e80f68137187419a84ed0e9a4b8a03ac0190cc21b0419e861d21ca3c9417940198032197400786c100ea05b40f4810d02a23e3404d80b703563d447e086cf1cee03f2086c12f06d2049c32e86c11e5a24ec68288bd032a) (ReplayFast.packedGroup 6 0x34148378ccb2cc2480c3678477012a2204970858901162d745c7803b015202dc041408ba40614c4b3088a5114e50fc051865916b63be4282802680eb215c5038ca7141e245c5048d0518fe03b403a8c45067a2f0c0458b5516ee3b34051408b8be629343688cdb006a022c71d8d85066e437401d8ecd1622229401380b79f3e5632044c00110ae284c44c8a071792283c6a38a0918fe00ac0118089016e2c9c5ae8b772cc6598490187a911fa394cb31803b14c64eb459d83c11b3a37143188175221606b205bc023016e394c23040b7855e008c000885717a61b3c45e809511024b842c4842f03be202c01580890e3a283c48b822f0be2480c05b8b1b287e59844538659285a037c2608420816f000442b822f055e008c5e986cf012a220497085890056022450789171ca6480c45e80ada5be028e5e988bd03be202c0514095853e32ea044c7611a36394c598402b804600ac0a88d0f149a015c6f68cd68057008c015945b0002215c50789d32266245c5048c7f08aa332c837846903be11e46738057067a17cc6228a4d0daa38e45aa8b7716ea2c244538ecd287e380c7cd86590d364ada02bc09507a500ae011802b1ca60cf2021cbbf04a20954a0a402b80020dfc22a82af07a61fec65d818b1d36335c0649155070211a41d880f11112221c02181c50d9e201c8d389570ba208ca011c3ff000221ac04488571412283c67f8c7f13a600ac22a837f00463a4489993b3015a08ac1d89255019e09445638bb100ae0f8c03640ad8e7a270c4d7402b8112215c5048cff024a281c6828c7f016e00ac03a8c450be6026c4258fe9015a1b4437681b323f23be432c409b90ae283c48b8a0913b633fc04d91b3135e270c1ca93fe8057215c5048cff024a3414015884b0e1e31645ae8b6b0076017a05bc08910ae282467f8125140e283c48b8a5b17122d645b98b671fd64254b3186ed0147598401d943f182d00ae42b8a0f122e28244ed8d0519fe026c4d789ad1386134401583072742079c2f8859d01a22a3204dc73d047208c40238b5d1aee2daa023cbd3117a202c07181df008d02260758013032a05541078151026608146c48d0f240617c45e981e7139233fc45086db035e32344f68aa08047000442b8a0918fe008c5df82af00ea09440678fb908d201e666d8fd080eb2dac01a8b628047000402b802317621154440837f06f601b41d99255062e0f841e780c08047008c742406daad603ec8c0405788aa22043e6800110ae284c44c8a07141e245c5048c7f0722010402b884910963fa43878b5d275a2dac59d93ff17920f148fd921106ca2ffc08888d880af000442b804108aa22043e68a0919fe0dfc39e822b067a0ec492a80431e4a01565d884551102000402a815b0e1216a42f785c904cd015683d956b07d5010e0b0813880832e246d78b36806f28244a38b4b28fe36ec7ab816f0791009e1b68026805b1114038401d8fc2374a00cd15f0229002e00584ad14f1003e39585770f85000600c86c100023e343248f330c3a003c5d18ab5024612cc00b80ef01d20a24a7c8343003a43d40e69389049608a200ec0190002003c09186c10c9218745d184b301de3ccc55a80171f1a03a414494f9090e3ec40f88037195a03141ac8d60801f00047c686c10c92187400c8f33001e4a3400e90f52062042c077870918f200f4372802d0a4e0fba016c71d051e081c0de83db07ae18f4208401d80023e3400c86491e664a3400786c10c3a00740168f530936137400b80430d9e00dc62e812900f201049fd404394ca18fa020c51b046a1ca4ac38956806f315c61d8640805b003c00c80011f1a1924799928d003a1b0430e810b0e121b3c01e84c1041a22144038e2527f60d045fb825f01dd00767c6907d0d82192430e8f33070a0074742810b096e18bc384807b007a385462e87bd090e0e249c8872e803f0f9c11040018d820064000865d0936003c882861d09ba007400f81ab03a60544238802d01e603a402983e702d6090c0f6402da0fa336c1e48888803f003c00c8001003a1b0432e861d09ba441424d801f01e603a40b5802d17ee0adc52a872d05be0ebc09a8228805b0004360865d0032003c00e815e803f4414067800f003e07ac5fb80f90199007e882800f20fa1b0401b82ed17ee30ea00ec6c10cba187426e84e7220a43d424d92e1110200740cf80f301d2010c044841d003e0c3418e83190bd60b141798709079a056c0ac85591e3202fa00ec61d09ba139c05b907d01110006007800100321b0400e802d035611c40a88cdb035611c472088891a1e204436787ef20e603f420282f1008100b60d5847102a21b04016866102ad00b60d5847102a2336c0078055005a00da00ec1510d82007472980fd0136576407b401d82a2055436080eb003a1984abb861d01e6010c26080fd1022473c3e680132bb22204937813f25c100760a8801d2bb21b4407e931f17a6065200ec6c1020e01d44408ebd0039000600080190d82015c03686612ba255dc19a861d01de03a407987510e8e13b40e7932304520b5ca7c848f03fe3aa2036c05700da000436081eb02761fbc839871f100e1f0c3e2911d06221d2c2b093fb1106023a036c019000201b438f86c100ae028c14b936a821b39040418b4480db015c000801900da0294665406d8d82003c38e936b09ca)) (q (ReplayFast.packedGroup 6 0x226407c862902222d0c1b88d43090a13e41ee800924a603ca088c81116d218a467f872516ce2d4c5278819102e201caeb80e3177e2294449890b020e044408588490c0217fc00e8117064a07dc41b80710352128a088ca4f109600e4262924882170f0c4c18d192c320a6c0624107858603da07ccca7179220445b48a4f100e2d8c66d80f916860dc482e862d2cc6260c08888cb07b903e615787252bae03dc36782c7058a3bcc00b8aef05ce00c495f8a4901cb080407240f7855e099c146829725c201fc1f5818b296103a638f87ef07e20abc02a83f3051a4b82071c22500570b0c15780cd05da0a340c592e1056d008e0008023005606545ae8b4d16d650d442b8889142622644439661199633a407180e91b0a2c441ae8f95094629c4219926b2b1a1ea4266832b11fa318c0fd40e9832a215c5038ce92cc2221c50988991792283c6a38a0918fe22245318b3b20ba0dc424288a701e203a400484cd01e72b640fb40f1a42218c48858aac81c7065442b8a072cc2284c44c8bc9141e351c504894719fe298c5c484d101b6038c0788b1106ba01bc07440f1971213440ca8887100e298c14380e924d6128c41c8837250a35dc27c943081d333a4b308bbd114e17cc766942d1559038e0ca8ce9110e298c59d905d06e212140048bbd114e04142f988cb2365036e2688ce92cc217c4b31942d004a021c453889300e224947f78d7720a2028e42590ad11950156157888080570154011802b1016028c15840a58e3a1e1c93b804506960e92051d637000218a4405840310ae283c48b943f212a22f444282bf1c82598423481df148e0294b1c8f9b0bc61e8c46880a30cb217cc58c869b033635b406d8aea814b1b3c42b88bd03be11a450789d31016346c31493a7008a51fc38a83a3277a234413083f501d10156011880b00aa0ac204dc6cf04cd015600080230056202cb1b82bf0806202c42b88bd141e245c84a8471014a291c5a292030146398458c402b804600042248857141233fcb1b880b117a52046c4840280470004011802b0026065468780550136038c097819502aa06941da838501e227bc4f68ddb044a394407e80a9043503c66878155032a004c84a883d107e22b40dd81550bc6343c09985f302aa0694443822508d2124c41780450d36037c07e8c850c1e37a405440e388aa055400083b51c7206ec45689ef122a221c2348ce7033603ec0938eef24a901560158d0f000204cc0ca801300460ffc0fe80eb041e3d344e08cff13b227b4609943f0aba015409780cd0be63d3467f89ed13822764889836d008d0336161826680ab00ac0ca80eb1a1e004c000813303fa3d344e089d9184a0b3446491ae8057008c000802b14c62d745b588571412283c5098c7f122e226402a8b89013617cc76682252cc20334593803b17861ea4452882f2b1a23f422184a503f6531487c84c3004d0336000809b044a010c56394570f9a32eca2d906f033a20fc36a882e80ab00040158b6b16ba215c5048d0519fe298c4358055164e00ec8b7805f1d9a08945e18abc80ab00040158b6b16ba215c5048cff00aa17cc05593ff0d2a033c56392550f9a08ac7f740ad91022efc363830c81370b0c071402b901600ac04d8023000203340568d1b10b222145978a09141e1b3c1c289db122e274c45e96611ca611a40ef8b5b01c61c5441193bd011a17cc4c18397042235bc4c380ed8bce3e6a056c00117a61b3c07180ad0776394c074c857141231fc6228bd30daa17cc45e81df1016283c48b909513a650fcb3080a312be2c9431993bd1c06440434d82111ade4adc7cd40ad90ae282463f8c4517a61b5445e880b141e245c84a80ac81c70abc04a888105e60bb497084590832106ca0e819105460b6c728801707d61c8c12d81211b3103364058d1b166221644428a0f0d9e274c7298b691c0613e41ea402b81360ffc00080c1019a17cc0718b1b00562d62071c8571d9a28245078cff18fe245c0928c4517a61b5405140cd80020ffc04d80c11016008c43582c3055e0bcc2ae80cd030a2d62066c2c3101618a442b8a09141e284467f891719f604946c49095287e2f4c45e803b14b6010468d80a30c662a340ef93a7195223747fa8af5108a046406e8497028503064d68b67163a1c3c05cc85912ea282450782390462276c48b80468137008c02a809b08aa202c05c8d1b165e38e458280bf90b20d745e18885141e1b5c48b83211f3659846e340b98172202c42b8ecd1412283c63f8917188a010c5e98ac70dae1b543e68cbb107e067441740b9901611540008d1b166238e4583885906ba283c48b883f117a1f342348ac70336339c5df80fb1f71026e01180011016026c05c8b59135e346c0458b2e81730dfc0008857141233fc6c488bd008211a405bc19b06f5026e4058001135a2d9c68d8b3101171c3c1bf845512ea08ac1d888c9075901561bf84550046000416182af07a60bcc17685a500ae200418b831d01f60ec432a805480eb0f5c09181bc80571c3c04d402380ea06541da807502aa05440008133032a17c4901880b005604bc1dd802301fa1c5405c889c8047394c011408983d2221a03ac0010056008c42b8a0f122e274c03a82af011244cc9e2945b01162d545bb8b7514a6425438a83a30145022e42b8a0f13a644cc117945b0a62283c4e989171412) (ReplayFast.packedGroup 6 0x2dd45ad84d11aee17c4a16807080bf11a43d0811100be2d645aa8097816a2b1404b8fe080bf17cc1c28bed1d9a034c3e1855d223a1a0402f838727fd034e3d08a551492109c0b7818726561a0205dcb3716662cbc5218cc9016713449ff942d208601c407c40a396c62d0c5988b69070a1c940888f05246e13e408181c707b1000e01180010006221c38f87ef100e20443e187c5283a365c3aa822b061e08645df907300de027c5a5812110ae094c50492f12041027e72883f9074e095a037c42f158e105c7428e5116721fac81040658e3e1fbc1fd812503120bb2001c003110d00e61578725004a575c07b40259052209c00b819104660a343da92e28007008c000881100ca00940018b8710ae28245038947179200e411280e305860abc5a482ed1eae05bc0ee8dbb20ba2c8caee8b3680730f74000802300ca00940018b5910ae284c44c8811170e296c3148819102e201c01c805f0a42148c0378b49177a3b3456c898103ee088c57a406f94b6222436780d915ea10f412e82e705d2005c244809e80730f7442b8a131132281c5e48a0910222e1c3928a5b0c52206440b8807166e00e45a48bbd00123b34079403990ae284c44c8a091a0a296caeb81071d9a38ac5918c2700762f4432c40038c52204442b8039044a0b0c066829724d6000c9d380ef0146284c44c8a1119f6128c51b806e81472fdc5ad406f941e351c5048cff102e20440374003940e038c5e48f5103ba000c5a0905d165d000e503926b142622645088cfb1792283c6a38a0919fe18a440b88110006128c037c0a312d2259c03740a3907220dc94280b31aed000e3148003148640f405d8a4680df22d45098899141e351c5048c7f19fe01bc2688839106e0d7429f8d77238e013406988ca8073206440b83dd1022201c01c80f1112618a40518a4b1682047e5de810b8be621645098899141231fc05a8ad9155a127c34d81a71ad903c6446898d112618a442c80a31412283c5098a4b16b631fc48b88990e4a04442f988890d9e036457680b503ee03940d8966481cb01c405540b58be63dda055c5e7105e211a01cc8171032229448583dd1126204440380390c5221640518a09140e2d045ad8b2f17920dc45de85f3021500e640b8819114a242c44983dd0c52204440388591412281c5098cff179222640518a4b16b62cbc39295d7177e041c2f9810b109600e42659248814721645098899141231fc67f84d1177a17cc6228ecd285a19640388d911fdd0096000802300ca204440380b5004a2e1c5b9872519b604445a48f570d9e017c88e826680bf2e1c3d0907f0ac20a1c06240258046000403280b510ae28244a38811100e009402f9663168a2dd47ab81d91b76577458f405f844a04d4088872516b5009605a80011032205c40888070f4221ac1ee80e510ae284c44c8a0919fe03c448f889310ae284c44c8a071412251c63f8cff045e17c466d921100e2017c5a08377155a01a426982d3004a028c39d405f930a24045098899141e245c5048cff0156017c6bb8fef0d521c4c6c885e5022f2eac11d40e58002224c42b8a131132282463f8cff01ca03c608b8b5481cb08bc66d9211022201c438587251aee2d6a05ac857142622645038bc9141e351c5048c7f0002205c3d080e501b60f7405a8a5b16922d645b98b3706e23d5c078923481b7036cb318b3281b7044c0a340b590ae284c44c8a07179228244a38c7f19fe206440b83dd114a242c05a8b4116aa2cbc1b894fb1d3e4b6c9088aa92c3102d64498117045e02d406d8b2c81cb215c5038ca717922044403811f170e2dcc59b872519b6575c15780f7024a1b3c22c8ef301ca2bd208fc811100e047c09a8b5502262cba09ac2250396598c4358a5316ea1c94aeb80f7024a0b140ce84590316005c02f82e71e4e2c7a089c6db0226387208fc857142622645038bc9141231fc67f8819102e204440383dd023e2d545ad8cdb0e4a575c65180f6823f13444c2889310d6045c11785f124220a8466d80b527fe017c03886a9162e033c7f7858925f9045e268889314a62ef42f98ecd285a20bc32c8bc100e21274b388350816b08bc2f8921127fe01c405a80f9919635da032c81116a62d9c5b480f91662045c42b8a09141e284c67f89471a8e226408f8b4300ca3d5c0ec8dbb2bba2c72032c6291032205c40883dd114a25ac09a85e5003a133c3888064826b293c56c8f9503ee2c1c1118aee823f201c4088b690e4a2cc408895d7177e0ffc3148b53149e206440b87a110d6038c44483dd0f52229444986cf12fa238c485896b01b22bbc42b8a09141e28445098cff1a0a257448b8cc11a8e33ec44c811f10921c4c388827b0a1e494c0fb8569026a06c40d1867e826b261447886ab00e2196441792250cfe45bc747884703aa0d442998144823f293c00e81f7023e06742228a55158e2c7208fc0710cb236444ba411790222da43928b53149e205c40387a110d62d8c42b8a091426226466d82af02222d0cb3183dd022e04940ce8cff023e0074556412594aa0e8208fc98512fa251c4258711119615b408f80670bca1f8426786a7119d047e56c8aad02e2102208bc72500fa1fdc512953f223a50ec14385608223575c1c280f7058e0b1400b82e7090e2a8a07cc81116d21c945b38b53149e205c42d8a09141e281c5098d471792)))) (q (q (q (ReplayFast.packedGroup 6 0x10c41b587250be2265c06f805f000a03bc14b82bc808b011400081550266054401c81ab025e0dac15785f10f9a2954889819d0372017c00282ab01dd011600081550266054401c804500a900160d5812f08620dac0aa81510be2464c4cb812701be017c14383e7261e00141eb4045835604bc1b582af0be2069443587cd14aa444c3898711009a2ebc06b88c1008a221a026c5f1035604bc1b591130e221c4c2188239033a06ac097836b0be206948c981270402018c2f28997019e035c0e488c102de22dc0f2804d23be2522031c029151a401202fc7110e2606ac0978431240606940b689e500de48144e0898f12de22fc6c580631781010e0a8803903561c94021845d08b653fc0924043855e00040aa813303fa03ac0a8803910d6015415b87cd033a017caee81ab037611fc1ae85f1240606040b68e4122261c4c3888f4b06761b6c82e83dd127624fc4c28a31122e010c354405fabba0a6c2f89203035606040b691130e2601bc4e0894f1fde364402f406f8e221c4c0d58bc92cc65984452833b121658641e5405f85360e4411d890117760116b3183dc8073336c012c725055e00e401282c7058a575c092801708b2062c17394230f960a5c1c640438bca1674423403b855e0334146953e803b0b0c01c400380460004001846908f611c423c8477003a017c0218b43154e291c5a094a510ae28245078d05122e274c0378885008a1d7c090822315d6012c76686d5114e01dca3b803b015203744178281073901de1be83e104a601da025c0cd052e59e2022c857110a284c44c8a0f1982245c39887a110d62d2c02280cb16063b3436a88ad0f52229404388fd1216279c02583090fd901be38f87ef100e20443e187c5169650740228d97061e086473082568087008c00e871f0fde000c00080e900de3a1423b847908f600045988b2f1486215c5048c7f110a1b543d488a7112623f40518043158d028e42b8a131132283c48b8ecd25be00ec319882f0502110c051406f8e3e1fbc40388110f861f14aeb941d177e365c839822b00dd017e011801d0fde000c23b847908e211ec3d0800110d6215c5048a0f140e284c4ae89171982329c44c805f154e2d145a092030f52229404388fd1216279c0578a4d00aa10bc025875f021a0a6c090404b8e622d2c3c38b0306ba22b47ce8321094a1fb4025831a815f1c7c3f7880710221f0c3e28b4b283a44743c08d97061e1d2a02fc0010fde11dc23c847108f611a4074805f149a4b9c4428b5514a62d8c1c286d51d9a3c2c3d488a7177e23f48398ac7085e2c7c01d882f0502028e25295031151017e074871f0fde11a43d088071022205c1ee8bed0f86024caeb897d283a335c5df8d970eaa41cc12b92e10f0e16240078b75015e269a00ec00308f211c423d80230002017c31480a3003a2d0c5a48b41294a215c2688a09141e31fc48b89d301c603cc0658b4a803b11a423d847108f211dc02f801d0002215c5048a0f18fe341448b89d301a60e147858bbf0166041c44280e1188a1b545ac8b1b114a223444980f3016a263426580e5004e3be2071c4d1087e03cc468888481c300041c28f0b177e02cc42b8a0f13a6245c5048d0518fe041c07c8c451d9a038c5918885178602a401d86cf2b164e9c221928881a718a423b847908f62cdc59784d101e60b0c01c8885253a10fc468401d80020072041c829104e0fdc00b87a5037a04ac6c3401d9662215c5048cff1a0a2d9c1c28f0b177e02cc58e916f142233ec5a98a4f0c52041c5e188850f52224c36788e3274e020c577870d01c2007431940a38046000c02f847708f211c423d87a10002204440b888307ba224c478897d0106028c5a48a4716822d2ca52885709a2282467f895d019617cc76680d281970b0c15780cd05da424c5fb82970195028e0008023000611ec238847700be201c408881707ba020c44180e301462cbc98f8b5a81c72cdc98f8b868147215c504895d1a0a31fc67f897d11e211e423d889308e211a43d084d101460e1478581070be6311405a80d3a7fe50b41c380710d023f1c6bb40a388ee290c94e87252bae38ac08392df016a00ec8b7865881072d0c598931f16d1017e23b847908e211ec234800110ae28245078a0718fe245c4e98ca700be028c0418b49168a291c0718b408107281c6538a0f13a6245c5048c7f19fe0004069808314962d645aa8b2f0be22934157802516b61c346258505114a02cc58d802725b502ce1c2845506f6491c15b4083941233fc63f8a0f122e034c4e98d471a0a1e8443580f1070a3c2c5df811116e6480c526808713ce00945c391770106140c42588ad22161f343f68ac71f3e2c8a012c829104e02cc012411189a203cc44286cf00722f9c07188d1087e2dd2071c4d10be2038a069cbed01a62d545978a4d070a0444785872b01ee09a40c982c70712005a069c0f1070a3c2c07c8b7324062934449811101ee034c367826c81f313440798cb901ed03ce2f98c45016a2214a1686d5112620bc038883e81e32cdc5998a4319921344071d203285a224c05dc0711541028e0008b5316ce2d8c201943d149a028c5b480391052209c059c2c7002d017e42b8a07194e28244ae8c7f19fe11a44038811102e220c1ee889311e225f405180bb01a6017c5a48b45148e2d049dc80b281a71c2c3928be7170e) (ReplayFast.packedGroup 6 0x5f429888bd18e61d9c08a8493065901061ff8041032a343c075820f025e01840dd8151026617c40d282bb02da007c093966301ba35c4265875f0a5a22f4b30920308d22294b3b896b004e040c2859496808b28245078cff13b6457c48b87db008d01060208b7716e63fa405c8b1e808314b40218b8916ce3fac591885b141e281c50889170dda33ec2988041117a598445284691172506c296829b003e2bd4b3b805101ba420a021c045009a17c442b8a09141e31fc48b883f107a14c41aa9213008501360608b6a808b08bc3b0901f0073215c5048cff1a0a45bc63f85f11032205c7e1966307ba2294449807301be035c13a401d8002007401c8013032a343c075815101fa01740dd8045149a0f4a022cebd008a013202ec8bd080254b2026cebd009a0e3c8378a4d0135013622a837f063a017418b4039803a00e41e9800128b629345bb8347009901761d883ed00d900e600e80030002516c3e6852d00722ddc026cb731a36022c5994039a8b63af43e68e91009a11a423d8479235e0b34189807f0b1200e442b85f1141e245c41e80438516371a01cc45516d62d9c0028043184a536c01c89dc809b516ca2588571412283c63f8917107a20fc2988fab24260d546e340399d02027200ec45506fe000c00e8ac707a657c434a8bbf0df202b401c8195006a054201cc45506fe000401c807908d211dc8d78cd71f722b2c07d80c3076214541d6815d0aa6001453b8b32807300043c6824f0102495400280cf0f5d007622a837f000200741df846903d246bc99d837b15961b3200ec0010f9a11541bf8003003a00e42348477235e2b2c1d883ad275a2c044059108808b11541bf8bbf055e4b3c186810f01ce01b201cc7cd000614b4000801d1fa208bc01c804310ae28245078a1319fe31fc48b8899117a3eac5c48b111756484490993db00d5010e3b09109160d00e67e8822f10b600145048a0f142617c463f891711320a2c45e804124222cec58888ad02262eac40c92131126008e4c380e4803b3af422a837f00021e34040801d00da495410a80c9048a01fc1c7846108ce064c2d68e30803b1e341bf83ed27ea014c1d8920701920c74073882d0a2a136c05040058ec20e0a001c003003a03f440882b10006008c002801d01fa204438f88871d0a07a2018c37f08aa2b1c053817e803b008c0028001000600740188aa70f0e074c38f87ef007250743e18807056100e63f78d972046470404f8bbf20e500c600095c7007250740188e5303d100e638f87ef0f920c045df8e51082e41ca018c0e90e3e1fbc6cb875507f20d8450e8beb0f8a1dcc01886c50df23e1c17b40318fde365c1fc812f03760d741158399260e0d9c728401d804600140018001003a07a4238931f035500760a8871f0fde003c553878703a606ec1ae8cdb002b06ac15782a900aa54fc217845d08b60a341fe92a704820b341638a6d046605b48cc8d651d7d003e66d80e8800b0004001813302aa069401181fd01d6001400a846903d211ec238847903560e147858bbf020e02cc097800f01fa204400e88110be600c470587ab0daa1a6c19c40318e1a0db41b78ad11a3e273c67f8c7f008500763868c4f185e140427e836d06de016a00ac003002a31dc07e4015800a000c0758001026607f40aa80230ebe00740d58015025e0dac21880390062074a01cc43106d60abc16182ed02de36ec4a48947126229cc6b481bb024e1954111852902d900c609785f3008a088c8c88126802b0074002800301d6000409981fd02aa008c00a95dd006206ac39280010266060401c8881085e116cade87250f8a0b343a584070f0225244a384f912e6254429a849d1072221a01cc5f30d2a2efc30681e1131e1c4c3888959110e33a4b308225100e016c51281791a690056011800500620074000800302662954a41845d2bba17cc0d587250ebe03ac0fe8155034a06040b68039018a06ec1ae8e4104fa0a5400a88071bba3a9c3bd40398e4a2fdcb18852105721ed4af48781038e09841dc80cf0c2231fc49d91ea80630abc06682c300764b5c17682970312295200ec0230ebe001400180eb000204cc0fe8155003a571c022800f8e4a00041c2804d0072020c0188167012600f421380d925c21164080800f1999013624381f5104e148c1a9824c808b04bc2f981a502da0da402291131966213c49388f703c21f8c3f086d70daa24dc646869b06ea20bcb308014808b0da42f987130e2201145e4800719d259841128d9d119a02c402d40458e221c4c2f9898f129e24b430880b517a200a2003cbc919d259841128329186d001600180eb000204cc0fe8155004605442f8800508d207a423881ab070a3c2c5df80b3025e001c07e88110e1a50f44e78cff18fe260c021d1611865001e39280250072293440387c3223a001c02e40398e4a0e1452a8a491db6109c2128183030e1edc17380170a3e1de4003c1c71e560312002c001000604cc0aa81510be203ac0fe81a510d6001407e881119b650f48f189cf0fc61f8463f8d8b07d21842002c00302a2336c0018001004604cc0fe80eb02a200e40d58043025e074c00380450fc21f8c000813302a200e40d5812f08620dac2f881a510d6265c00280df151a0782022c0010266054401c81ab025e0dac2f89113000b011400081550266054401c81ab025e)) (q (ReplayFast.packedGroup 6 0x215c5048a0f140e245c4e9806b163e294c67f8885110e59847e1847b08ee01dc5ba892318e2208c6b782370522319203bccff1a0a45bc63f875f004a17cc5e188a7111a22944b6850d00e6212c4658ef92cbe035c32c87370d2e184a039c5f318fe33fc4c18027099612c439f86752c1501ae001852d000208bc526802500d501b614685b080d714c42f88c7f0dda221cb308477010e224c452890d130e02ec033942d0bce132c41e8f9b0e66260c03180271a2e2c92031c21104ed017e0148017803a000400b837f110e11a423b8f0b25ce2efc0594019805200740008a4f16ce2d8c02f8b1d10b2282450789d3149a14c40128c6716d200643b2402d90b228246828cff112605cc6b789b1005a0cb200cc8852cc218ac00c405f80022d8c014801d149a005a014c3ff003a000c29688071022205c40c802900be018c5b98b870be2009442d86d1141203fc4ae822519b6002e446800b0295018e40c88171022018c5ba8a5f204217c442b96630072282444980711a0a0342031c819102e204440383ff0f4214b439280250be608941ee808712fa24340308a53163e21645048a0719fe34148af8bc900c62c2411b965f11963014460406385362f2c13c8c3716650186112885719b61b445048a0708ee31fc4ae8ca7012d017e0008b6716c62c745b48725004a216436885f91412283c8af8cc1044a32cc0438b31121a09ec5e5804d960e49c46ec402990220074000801700522dcc5c386d10e4a00c443d888908d211dc0598b3680532044014801d002e0dfc001852d009a2b1c0188bbf0e4a3c2c9418b74809b1f3452a819d1032205c1128893008317cc42c8a09141e33fc63f89172bda008c269869701ea507c3094029803a005c0008b6316d21c94018887b0da2336c659846901662cc200bc45506fe0abc1e982b70fee062c07b94231e1a0b1400b401d8002000c00e80290082112a024c03d176901064fe852d183201245a694351eae010466540498f9e202c02440418d9e2ed2014c01d00060004020844b13fa00a45b58b77164e2d34a1a88570862222450486d11a0a251c4638e40808f31a45d5835b047500a629687cf0051010600e844b003a01041a38001135a08bc42b8a09140e284c63f86ed11325984b31889313fa1f3c03894352421010600e800300020e440208a6316d62e245bb8b4d286a215c2f88a09141e281c509888918fe245c376837711321b6c23f88a7008b24049088aad00d2134c909811701e901060209481117901062968028803f0afc720801f15d500a64058859110a29448c38a090b72164c2f389db130e304c0f5897b213d0076001801d0c5214b4000804100523a44a2d8045002626b43a788591412283c67f8c7f1a0a274c5f3804717122e3c6908e5909f22cec026846315f101363f087e3029e0dd44268dd6808f21645048cff17ce283c4e989170f9e346c442888700be59845c3847b05361d9c41188d1114a35bc2f99101001a009a022c0010006007402080291d220ffc2968047009a03ac09780010266065407e82fb034a0a6ca2d8629110e2f4cb3081e908f611dc36788d1114a4e9c2f98127008a03744e7812d04120db46b7404d808e0a6ca2d8e910c5201340308b89171e2c9c42d897518e22824507823119fe245c4e983270e763484a4c8e590996142413b890f12d90186a2d8e9100c22e1c42d9187110a31dc5048a0f1b661e8c4ed891713a6247c3d6943f23061d9a030d45b0093221cb30847b230e294465484d31b8d00a632883ff0a5a146c02e8047002626b43a7885b1412283c67f8d05122e330402f8b8916221f8c3f0835d046e37641568261009201844038f9b0bbe154c260873f23ca1c4c388802880c32e243bf94310f021cfc7ad808504e5017e40587cf0fa622f4b30918508f621146548dc6808f011c0ca80eb00c206ea023c85b009a28245078cff1a0a245c0238b89164e2c44a4e916f1d4208dc87d84cb10961c4c014839c808f276c40585cd107e0d6c8c28fc3008d017628d8651176a08d43c686e7007a57f4321924f071a538c0948345217e10b2020c003003a1944000837f08aa0104a2d805f0f9a2b1c1e980ad0dde017468d950080bf0004001801d0082516c02f8195117a0004234804303d1017e74886290a5a000402f8b6b17122e3c42b8a09141e33fc48b89d30e7620f4690949909a656542f3896b1315017e45e800108d246bc02182cd253a33cc4dc404188aa0dfc0208ebd00be49541d8806d029a400a02fc0411d7a11541bf80c9063a0e2c03f838f0bda16b40668f1f05fa1e3412c405d9d0a18fc25d872e80870dfc05b4041958e1bbc5da401d8006000400e8041068e0074000800300821d3c4d6852d0086004c42d8a07141e245c5048d0518fe2e247f587d50fa614c437696612b16229c449920f1df2037c4808987073e0db42f38f9b0479010e009885b141231fc6678d05140e17c43e787e30fc2034437696612cc65632020c3ff0a5a01047488043032a04cc0758151025e01840ca85f11a1e0aec07e82fb034a29342989661114e021c452897d121a01144e782091ade04248b289dc808b33fc4c18f4d0996009a021d45b00862ddc5b18b7316ea2c7c17d885b008a31dc4428db30be60242021d45b1d2208bc42b8a09141e341448b89d3107e010c5c48b871646) (ReplayFast.packedGroup 6 0x33fc32888071022205c0118b4b17ce4154a3f8019044a007a00ccb4b1eae1b3c15780cd006e190414b80192041008e3928022805321645038bc9294a3d4415f8c770d9e00a45a48b37170e27dc82e402998ee21645038ce92cc22f245048cff0c522ed45a58be720aa2ce41b884850089007e08583dc800f007400a802b0006000442c8a1119f6283c4e986290f4214b45e182252cc2229445c896b003e001c1c2802916ce2e1c4088c77003611a4130804307ae0f7c591810302462bd40de80dd0536479a014c3bb10b2282467f8be72cc22f0c1128893130e229448588a7141e274c48b86290a5a0104442888708d2010c01685f300721c340148d16807317cc367896b10b2282468286290a1a00e2016c859141233fc5f388a512d6242c50789d318ce2da458e87671a4200b4aca8def00c5010642c8a0919fe2f9c5e19661044a22944b588a712fa0ffc507891712ba31fc314852d1022415428685f30082013c033869b0cfa19ec0d08569008f132c30940418be621645048cff17ce3414367803300732c9403988cb2cbe4e9c39b94c515ed00ce0218489090e0c7a003c629000e2aac59b4007800221646a98a0919fe2f9cb308bc3044a224c4c388a51216283c4e98917000e221c23b929d16621c3468b85f30053005c01c8982800f21645048cff17ce2f0c5039661044a22944b588a7142622645e48d0510224154441850d167200a459283691f8601cc77c8d9d186e001c4658105155100a6441881110b2282467f8be72cc22f0c1128893142622641bf845500522c3c1ae8a7100e20102014c8111786598411288a511720a6c02883910be6229c4808859142233ec5078917141233fc014869b203a35b4a288af6803f007400a80030e4a571c00f83850046201c6f680828047146c8428048803f007400a95c7000621645038bc9003e13cc5918b370d9e11dc02c401f8006007400a805d2b8e146c0008859005659845e182251126261c45388f107fe283c66089171412257463f8cff0c5214b400f8807110a221c23b92df1662290c03b401f8e4a1e041308c910f8a4afc3e587cd033a1574af680ab009a17cc26986971c8d00667a38128802f224c04080690045005600c80170356390400c8151002e204440380eb003a005400e80fd0e4a000c5e595dd03a5005640c88172cc6224c0d5847119b60abc1ee881101fa1c944038001026617c40d280030a5a007c14d835d03a600cc00a819d0f9a011c4c789eb0046484c5d5404782da06040d58bc906ee235491a87110675007e0d584710be2069400f89c1131e253c48085f1242201c4556806909a61cec30887430e26232c06b823a803f05b40c0806f11a9006600b801d00060064ab387a10002007c08d852d000208bc2018e412cc6293444288872cc2480c2f88857169611dc453808711262824507870d00be2404486898719fe245c4e98767130600a401cc06300ce03b200fc11b0a5a100c7209663110a221c52386d908f2224c42b88b5130e28245078a1118fe245c67d80bb00ce179c7cd8b0300a2407400f4019802e0074001800100322d9c5b98811170e1c9440c88171692520440396631eae0f74043890d14b6215c5048a1318fe226401c9211155900e642b8a071792283c48b8a0918fe2e1c2f88079065631a45d5918517962cdc1b88e9f1306009610982788033005c001801925f6000482a822f0a5a598c9fd83dd12021b6440c88931106215c5098899141e245c5048c7f19fe484403880390051006600b801d00060004392801916c62d142388819102e294c4038859140e284c5e48899004a011608f83dc804b2d1423880db24d62f2c2ec4019acc61d7c00e87a1000614b400080190da23d5c4598b43102e0f744be8060803300041179663003a1c944038003102e20641ee8893004a0e4442c8a09140e341400c85f1007203440384019968650ec00c8bcb166100a6449898700e200a2019ca55024a01f4a9f4025803a00040128857142622645078917141231fc50385f12cc6206440b889307ba08bc0198b1908e20ddc022921100e100ce157801d000614b4aee8857142622645078917141231fc67f8819102e224c4c383dd1202000411794a51ea2484449e80298156134c19580f50e761c4c0234025acc60f740008b43163a08bc42c8a09140e0064aee8b3080332f241b8862d20ba00cc4c14017803205440148017025e000409980eb003a1e840d28a4d004a01ac07e4081914e224c32c807109a6456a035c70d0a6229342f896612406224c452805f139e27b4282802711aa263c4968ef90175017e453897d114a1c342f88cff22be260c08a8027099612c439d85910ad5005e00b80298032054400e8003100e204440b881901fa1c9401295d7177e00a2027c819102e0f7444988f10046134c34b908d070e184a014c6d101fa1c9400081330be203ac296822519b632cc0d98087112611a40f4890d116a0e140598bcb025e06ec1ae82370052244c7ce8dd9009e098409b83788053069467f8d0522be597c4658c0500b5006600e87a110d600a400c805f00d6296c5b98b23149a00940178b8680f3166c2ce8d8a805f216c50789d30a0a281c29889171412341463f85f10dda598445388a5004e46cc77c871915422304b2f902b0b3a00ba035c05f003200a400e80030a5a))) (q (q (ReplayFast.packedGroup 6 0x209c6dc95fd004613a417b8f448037000c003800500320054a8940198ca21e1428d871d2bf500560028007000600543f7871f003200c401084af00363a1485f401b802203a43f78651003641cc5df86c702c5006e38f92e108b213a440f82fd0d09005600f8007000a000c3288015002e0e14728802b070a18a4296945b0052216463b8a0f110a2f0c23481df13a6006c130807507bd006e00d896d08f22232015c01f000e00140018651002a005c1c28e510a5a1154000945b005231dc44284690d9e066c66b80fb0702395c4de8640805302fc587401f800e00140018651002a005c1c28e510a5a0004016801d001b0a6c1dd862928b6007c42c8c77141e2f0c23d847913a622344b6801b1ade003410985090ec9007e5b48b8f14be2c9457b85f310b603745078d6d122e1a6c34b8bd32cc2257c1c986330daa261c1ad90ce803b0e1496984870531005e1618464802b005400b80030a5a516c0f78859141e245c4e98f6b1cb22cec5808cd5103a22f47cd835d0b8611ec1908dc6802b005ca2d829b002a00143148001003a07bc42c8a0f13a63dac72c8a43167633545f088bd0b86598423d88d11ade17cc006801e804b2204b338756802f000c0028651000e1e142a895fd09d20e349708016802b000c0028629000e14b422a801506fe005ca2d81ef10b231dc5048a0f17864eb4adf847b08f2276c4e987151c060b3445287b1095a554200bc7850a361c7402e821f1cd9002e3c98860800b001400380030016005c0d5844b0066472c07e401780160544003801701d20064aec80fc802f002c0a88005000e000c6878e531056293401240118e3e1fbc3c98ec904dd002e0038003001600a40088017011e4fec368942e802f1c7c3f787852a6e36e427484df1e8a15bc17b40118052001c00587ef0f420014001886b055e015400b842f002200ac019885b141234144a393fb006a51dc7208a47168a00bc5a540359022220c81088c7169500ce3f7953709be4272015c001168650ec2388c7716d2065c5fb4029800e002c38f87ef000a000c296838501d200c40108807149a221c234802b1e161e4caa9807b04dd002e00581eb00160b3c0038005001600040018c190be2216c5048a0f140e276c48b89d30dda598cb308893114e261c48f897d0052516c6658e41286a51fc38a92ef0a0a1d9ca1f8d9b04220b42014ce61005253945a68d851c8100a6296880b029258e41ae8f9b001f0c842f3400b87fe001400380030a5a003c014800b16ee202c015829b101617cc29683ff00160eec1129661110a1b54452890b1ca6216c5ba8a09141e1c5488089d300c61d9a016c4551c7100ae05f8b088053000c00380051ca620ac012ce53055e41bc66586cf08d20254563805508ae4b842f684e90b620b6c15183eb048e089c199400f80022dac3b08b63001e2c747298b6b0ec2293c9dd8b6910b231dc4428a0f08f611e436c89d3114a1d9428280270c564bba007cb6308aa38e442d8b07141e0d7448b883f006a1f341e94005800a05440f4816d001e22f40ca8cdb000e1c7c3f78003055e015400b801103a61e4c88381b924120bb200bc5ed09d201b2007c1e9000e003c1de4005802e122ca528007000a1c7c3f78003057e3d4440386cf0f861f14012808f0f0a36e47888bcf1266026417b40258e3e1fbc3e287c3055e015414682a50622004403f8065066606fc0dc94a1043207cc6dc81310a92152c14240218e3e1fbcaeb87c5177e0ccc1af9072802f001400380e900320ffc001852d0002005c00580c68033001c38f87ef0062000c3c295371b7213a426f92e104de0e3450e817e801717cc42d86d11c16282450380ff12ba1bb4b3188892cc2002a00bc0e916c63fe45984005800e000c00b81eb057e0004a52800518ee516c4058817103200643c2871d14c62ddc59d8b4d2c5617c442d811306e2554c5048a0714260f7446a819d128e2f2444c88f1123e2ab482e8e9f023a01a410982d2802f001c000801700420cf400a4021a8b600740f78859141e274c23085311ed608bc2f885050db2007e63b9661275a4b7c452802725dd0076a2d8382802b0abc1bf845500ae0f4c2139423002a460200bc33d0006001c00e87850e3a005c157875f0002006468d8b3b17a61b3c04a401d80aa0d7ca9b40198ec2202c40b8819203e2ddc59d93ad27d20da442d81131412281c50988a51a0a2f2444c890b1df2371461b8aa90049005e157837f08aa58ac02b83d319ae3a6ca1180158ff233ac82c80210b0a08ca003c0070002000c00e80150032007c07e8811056203ac00f80fd0e1a04cc0d2852d005617cc019812f005223dc70588d513de1b5436b89c1125a598477c801680531c34408836d005205a41488237191500a61b7836d0be60eec0d281bb0446049c06e80291a2e273c6ed8cff18fe27bc11291432cc2005c02d869b008d00a61b68225228659846b74019800e000c00a816d003206ac0148fc101f900a628d816d0ca221d200cc00702da07a40758003003a00544438807102203f402e95c7003206ec097826106ba08dc1538c3680470b0c31f401f8046007c414803c8033146c2b04007800e000c00e8015000200a400c9481110e31dc4038023170d006642c8a0f13a6194400c8e41110a1b3c00f8efd2b55007e0118f6919f1006600088591412) (ReplayFast.packedGroup 4 0x22ec4ad89ed0282125c0fc8843017a1a5c2f3400b832a004c408800b037622b44f689db1372221c72082cd08d246bc0d5400d8012003407e88110111003600280070032000a004c005000e000c296801500120034012801b0e3e012c72b80211022216463b8bc3141e245ca3b822d160611e4046835d1f36261c0074021969608b4592401b8006001c0028009004a003400a86510046516ca72801b10b222140108a0e804b19443c280d480470014004801500061944003837d1ca2516c00d885918ee2214507943500431b3c4e98efd1c0500360048015000a001c00180010f26002c00687ef0e3e012c00fcdb9052600947a285130a2e3aac17b400d814a14b400d945b0c5231dc42c8885286a077c50786cf0e2a274c9d38767104600340da401ba8fe332a004c015000a001c00194a50036007c0048021266231dcb274021801200548e28003000e001400d801f0e3e1fbc32880010f260cbc0128db90eaa10bc755887f075e137c88381bf0042076c0a98fc116d22c9487c8af68043014c0b240098006001c00280150036007c3f794a50c520004131803b0f2621645048a07142631fc5e48899057e2f0c9fd8c772a3e206482a86d716722d2c52f8b0f086a10cc7db82650012417434b8105098d007e38f87ef0ca241dc3c2851b0aa2)) (q (ReplayFast.packedGroup 2 0xbec5e989ef13da1b5c6ed88f713b61b4c2b28f54801f0a6c0ca801310220eec09981a50c520ffc00b801d024e0efc23d8479002a11e423d8811228602343d488a5116a261c47a88e300a2003a00ac5f30e2a23dc42789dd126e26e47aa8ef91bc20be42af400f81ba0dbc01381190aca3d544ee89e113b6) (q (ReplayFast.packedGroup 1 0x395c0078e8503a5003e3f7871f1cae012c3c98011003d002e01280fd102204cc0d286510a5a004c0ca8715001604bc10e81ab002e003c2f981bb115a) (ReplayFast.packedGroup 0 0x7e00040018007000a0024006800b0e3e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223041 : (runProg 6 (evenMask 217) (s2223041,get4 s2223041 0) p2223041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h56 h58 h59 h61 h63 h105 h112 h122 h123 h125 h128 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223041 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2802 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z778 112),Z3840,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1430,(R u57 Z2083 57)⟩,⟨⟨(R u7 Z285 7),(R (R Z3209 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z928,Z3949,Z928,Z928⟩,(R u63 Z1550 63),(R Z2302 u61 61)⟩,⟨⟨Z473,Z3489,Z473,Z473⟩,⟨(R u6 Z1071 6),Z4033,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z607,Z3670,Z607,Z607⟩,⟨(R u121 Z1251 121),Z4135,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1895,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u63 Z2821 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z832 65),Z3877,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1468,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3325,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z957,Z3969,Z957,Z957⟩,(R (R u32 Z1611 32) u64 64),Z2346⟩,⟨⟨Z507,Z3521,Z507,Z507⟩,⟨Z1105,Z4054,Z1105,Z1105⟩,Z1786,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z638 6),Z3721,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1296,(R u70 Z1938 70),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 (R Z2882 u52 52) 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z871,Z3908,Z871,Z871⟩,Z1491,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z998,Z3991,Z998,Z998⟩,Z1693,(R u112 Z2367 112)⟩,⟨⟨(R Z548 u28 28),Z3578,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R u71 Z1148 71),Z4078,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3775,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1339,(R u7 Z1974 7),Z2745⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u128 Z3095 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z898,Z3928,Z898,Z898⟩,(R Z1529 u96 96),(R u112 Z2262 112)⟩,⟨⟨Z442,Z3425,Z442,Z442⟩,⟨Z1039,Z4011,Z1039,Z1039⟩,Z1724,(R u112 Z2410 112)⟩,⟨⟨Z569,Z3633,Z569,Z569⟩,⟨(R (R Z1213 u96 96) u120 120),Z4111,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,Z1863,Z2607⟩,⟨⟨(R u71 Z714 71),Z3808,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1403,(R u56 Z2014 56),(R u56 Z2765 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z2807 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z798 1),Z3859,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1451 u61 61),Z2126⟩,⟨⟨(R u71 Z301 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z935,Z3955,Z935,Z935⟩,Z1572,Z2317⟩,⟨⟨Z480,Z3500,Z480,Z480⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1768,(R u112 Z2483 112)⟩,⟨⟨Z613,Z3690,Z613,Z613⟩,⟨(R u121 Z1258 121),Z4148,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1905,Z2681⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2845,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z840,Z3896,Z840,Z840⟩,(R Z1478 u125 125),Z2170⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3331,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z3975,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u1 Z1644 1),(R Z2353 u48 48)⟩,⟨⟨Z516,Z3555,Z516,Z516⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1797,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z647 6),Z3735,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1301,(R u70 Z1947 70),Z2713⟩⟩,⟨⟨⟨Z141,(R u57 Z2926 57),Z141,Z141⟩,⟨Z876,Z3912,Z876,Z876⟩,(R u32 Z1496 32),(R u112 Z2250 112)⟩,⟨⟨(R u65 Z408 65),Z3384,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1002,Z3995,Z1002,Z1002⟩,Z1699,Z2372⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3593,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u71 Z1155 71),Z4083,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1837,Z2571⟩,⟨⟨Z682,Z3782,Z682,Z682⟩,(R (R Z1347 u28 28) u59 59),(R u71 Z1988 71),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3102 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z903,Z3934,Z903,Z903⟩,Z1534,(R u112 Z2266 112)⟩,⟨⟨Z451,Z3434,Z451,Z451⟩,⟨Z1048,Z4017,Z1048,Z1048⟩,Z1731,Z2419⟩,⟨⟨Z577,Z3644,Z577,Z577⟩,⟨(R u57 Z1220 57),Z4117,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1875 u5 5),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1410,(R u112 Z2039 112),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R u56 Z2811 56) 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z806 1),Z3863,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1455,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u71 Z309 71),(R u128 (R (R (R Z3312 u96 96) u120 120) u127 127) 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z945,Z3959,Z945,Z945⟩,(R (R Z1585 u96 96) u127 127),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z490,Z3508,Z490,Z490⟩,⟨(R u70 Z1091 70),Z4043,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,(R u57 Z2496 57)⟩,⟨⟨Z622,Z3708,Z622,Z622⟩,⟨Z1269,Z4155,Z1269,Z1269⟩,(R u6 Z1915 6),Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2856 u120 120) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z854,Z3900,Z854,Z854⟩,(R u32 Z1482 32),Z2188⟩,⟨⟨(R u1 Z370 1),Z3339,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z981,Z3981,Z981,Z981⟩,Z1661,(R u112 Z2358 112)⟩,⟨⟨Z524,Z3566,Z524,Z524⟩,⟨(R u7 Z1126 7),Z4066,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,Z2541⟩,⟨⟨(R u6 Z653 6),Z3745,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1317 u122 122),Z1952,(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z164,(R u121 Z2943 121),Z164,Z164⟩,⟨Z884,Z3918,Z884,Z884⟩,Z1512,(R u112 Z2254 112)⟩,⟨⟨Z424,Z3390,Z424,Z424⟩,⟨(R Z1025 u5 5),Z4001,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1707,(R u63 Z2394 63)⟩,⟨⟨Z559,Z3615,Z559,Z559⟩,⟨(R u32 Z1168 32),Z4088,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1846,Z2583⟩,⟨⟨(R u7 Z694 7),Z3787,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1354,(R u71 Z1997 71),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z911,Z3941,Z911,Z911⟩,(R u63 (R u32 Z1538 32) 63),Z2273⟩,⟨⟨Z459,Z3443,Z459,Z459⟩,⟨(R Z1055 u69 69),Z4022,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1742,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z586,Z3653,Z586,Z586⟩,⟨(R u57 Z1229 57),Z4123,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1880,Z2624⟩,⟨⟨(R u71 Z732 71),Z3829,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,(R u57 Z2067 57),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R u56 Z2815 56) 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z824 65),Z3873,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1460,Z2158⟩,⟨⟨(R u71 Z313 71),Z3320,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z950,Z3965,Z950,Z950⟩,(R u32 Z1601 32),Z2335⟩,⟨⟨Z500,Z3514,Z500,Z500⟩,⟨(R u70 Z1099 70),Z4049,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,(R u57 Z2503 57)⟩,⟨⟨(R Z631 u69 69),Z3715,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1291 u28 28) u58 58),Z4165,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u6 Z1923 6),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u56 Z2869 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z863,Z3904,Z863,Z863⟩,Z1486,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u1 Z382 1),Z3353,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z987,Z3985,Z987,Z987⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨Z528,Z3572,Z528,Z528⟩,⟨(R u71 Z1139 71),Z4071,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1822 u52 52),Z2560⟩,⟨⟨(R u70 Z667 70),Z3756,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1321 u122 122),(R u7 Z1967 7),Z2733⟩⟩,⟨⟨⟨Z190,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z190,Z190⟩,⟨Z894,Z3922,Z894,Z894⟩,Z1517,Z2258⟩,⟨⟨Z433,Z3413,Z433,Z433⟩,⟨Z1032,Z4005,Z1032,Z1032⟩,Z1718,(R u63 Z2399 63)⟩,⟨⟨Z564,Z3620,Z564,Z564⟩,⟨(R u56 Z1176 56),Z4106,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1850,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3801,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1371 u123 123),(R u71 Z2003 71),Z2759⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3184 u58 58) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z921,Z3945,Z921,Z921⟩,(R u63 (R u32 Z1543 32) 63),Z2287⟩,⟨⟨Z468,Z3469,Z468,Z468⟩,⟨(R u6 Z1063 6),Z4027,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z599,Z3660,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4129,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,(R Z2641 u123 123)⟩,⟨⟨(R u32 Z751 32),Z3833,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1424 u96 96),(R u57 Z2076 57),Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2803 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z786 u96 96),Z3841,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1439,Z2117⟩,⟨⟨(R u7 Z286 7),(R u63 Z3231 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z929,Z3950,Z929,Z929⟩,(R u63 Z1552 63),Z2304⟩,⟨⟨Z474,Z3491,Z474,Z474⟩,⟨(R u6 Z1073 6),Z4034,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1754,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z609,Z3672,Z609,Z609⟩,⟨(R u121 Z1252 121),Z4137,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1900 u69 69),Z2675⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z2823 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z834 65),Z3879,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1471,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3326,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z963,Z3970,Z963,Z963⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2348⟩,⟨⟨Z510,Z3522,Z510,Z510⟩,⟨Z1110,Z4056,Z1110,Z1110⟩,Z1789,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z641 6),Z3722,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1297,(R u70 Z1940 70),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u56 Z2883 56) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z872,Z3909,Z872,Z872⟩,(R u32 Z1492 32),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z999,Z3992,Z999,Z999⟩,Z1695,(R u112 Z2368 112)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3579,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u71 Z1150 71),Z4079,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1828,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z676 70),Z3776,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1344 u28 28) u59 59),(R u7 Z1976 7),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 Z3096 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z899,Z3929,Z899,Z899⟩,(R Z1530 u96 96),Z2263⟩,⟨⟨Z446,Z3427,Z446,Z446⟩,⟨Z1041,Z4012,Z1041,Z1041⟩,Z1725,(R u112 Z2412 112)⟩,⟨⟨Z574,Z3639,Z574,Z574⟩,⟨(R (R Z1214 u96 96) u120 120),Z4113,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,Z1866,Z2613⟩,⟨⟨(R u71 Z717 71),Z3809,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1404,(R u56 Z2017 56),(R u56 Z2766 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 (R u56 Z2808 56) 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z800 1),Z3860,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1452 u61 61),Z2135⟩,⟨⟨(R u71 Z302 71),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z937,Z3956,Z937,Z937⟩,(R (R Z1582 u96 96) u127 127),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z481,Z3501,Z481,Z481⟩,⟨Z1079,Z4039,Z1079,Z1079⟩,Z1769,Z2488⟩,⟨⟨Z616,Z3691,Z616,Z616⟩,⟨(R u121 Z1260 121),Z4150,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1909 6),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2853 u120 120) u127 127),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z845,Z3897,Z845,Z845⟩,(R Z1479 u125 125),Z2181⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3333,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z3976,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u1 Z1647 1),(R Z2355 u48 48)⟩,⟨⟨Z519,Z3559,Z519,Z519⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1798,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z648 6),Z3739,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1307,(R u70 Z1949 70),(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z161,(R u57 Z2927 57),Z161,Z161⟩,⟨Z878,Z3915,Z878,Z878⟩,(R u32 Z1497 32),Z2251⟩,⟨⟨(R u65 Z411 65),Z3385,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1003,Z3996,Z1003,Z1003⟩,Z1701,Z2374⟩,⟨⟨Z554,Z3596,Z554,Z554⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1839,Z2573⟩,⟨⟨Z686,Z3783,Z686,Z686⟩,(R Z1348 u59 59),(R u71 Z1991 71),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3158,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z905,Z3935,Z905,Z905⟩,(R u32 Z1535 32),(R u112 Z2267 112)⟩,⟨⟨Z453,Z3436,Z453,Z453⟩,⟨(R Z1051 u69 69),Z4018,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2421⟩,⟨⟨Z578,Z3645,Z578,Z578⟩,⟨(R u57 Z1223 57),Z4118,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1876 u5 5),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3826,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1411,(R u112 Z2042 112),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z2812 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z808 1),Z3864,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1456,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z310 71),Z3317,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z947,Z3960,Z947,Z947⟩,(R u32 Z1589 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z493,Z3509,Z493,Z493⟩,⟨(R u70 Z1093 70),Z4045,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1774,(R u57 Z2497 57)⟩,⟨⟨Z625,Z3710,Z625,Z625⟩,⟨Z1274,Z4156,Z1274,Z1274⟩,(R u6 Z1918 6),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2857 u120 120) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z856,Z3901,Z856,Z856⟩,(R u32 Z1483 32),(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3341,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z982,Z3982,Z982,Z982⟩,(R u65 Z1670 65),(R u112 Z2359 112)⟩,⟨⟨Z525,Z3568,Z525,Z525⟩,⟨(R u7 Z1127 7),Z4067,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1812,Z2547⟩,⟨⟨Z656,Z3746,Z656,Z656⟩,(R Z1318 u122 122),Z1958,Z2727⟩⟩,⟨⟨⟨Z187,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z187,Z187⟩,⟨Z886,Z3919,Z886,Z886⟩,Z1513,(R u112 Z2255 112)⟩,⟨⟨Z425,Z3408,Z425,Z425⟩,⟨(R Z1027 u5 5),Z4002,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1710,Z2395⟩,⟨⟨Z561,Z3616,Z561,Z561⟩,⟨(R u56 Z1170 56),Z4102,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1847,Z2586⟩,⟨⟨(R u7 Z695 7),Z3789,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1356,(R u71 Z1999 71),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z913,Z3942,Z913,Z913⟩,(R u32 Z1539 32),Z2276⟩,⟨⟨Z460,Z3445,Z460,Z460⟩,⟨(R Z1056 u69 69),Z4023,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1743,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z587,Z3654,Z587,Z587⟩,⟨(R u57 Z1231 57),Z4125,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1881,Z2627⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,Z1421,(R u57 Z2070 57),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2817 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z826 65),Z3874,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1462,Z2161⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3321,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z951,Z3966,Z951,Z951⟩,(R u32 (R Z1608 u28 28) 32),Z2336⟩,⟨⟨Z503,Z3515,Z503,Z503⟩,⟨(R u70 Z1100 70),Z4051,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,Z2511⟩,⟨⟨(R Z632 u69 69),Z3716,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1292 u28 28) u58 58),(R u6 Z1924 6),(R Z2696 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 Z2875 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z866,Z3905,Z866,Z866⟩,Z1487,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z383 1),Z3372,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z990,Z3986,Z990,Z990⟩,(R u65 Z1682 65),Z2363⟩,⟨⟨Z529,Z3574,Z529,Z529⟩,⟨(R u71 Z1142 71),Z4072,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z668 70),Z3757,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1322,(R u7 Z1968 7),Z2736⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z895,Z3925,Z895,Z895⟩,Z1525,Z2259⟩,⟨⟨Z434,Z3415,Z434,Z434⟩,⟨Z1034,Z4006,Z1034,Z1034⟩,Z1720,(R u63 Z2401 63)⟩,⟨⟨Z565,Z3623,Z565,Z565⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4107,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,Z1851,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3803,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1372 u123 123),(R u71 Z2004 71),Z2760⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3198 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z924,Z3946,Z924,Z924⟩,(R u63 (R u32 Z1544 32) 63),(R Z2297 u61 61)⟩,⟨⟨Z469,Z3470,Z469,Z469⟩,⟨(R u6 Z1065 6),Z4029,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1748,(R u112 Z2474 112)⟩,⟨⟨(R Z601 u5 5),Z3661,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1237,Z4130,Z1237,Z1237⟩,Z1889,(R Z2642 u123 123)⟩,⟨⟨(R Z761 u48 48),Z3835,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1426 u96 96),(R u57 Z2078 57),Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2805 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z792,Z3854,Z792,Z792⟩,Z1440,Z2122⟩,⟨⟨(R u7 Z287 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z931,Z3951,Z931,Z931⟩,(R u63 Z1553 63),Z2306⟩,⟨⟨Z477,Z3495,Z477,Z477⟩,⟨(R u6 Z1074 6),Z4036,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1760,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨Z610,Z3675,Z610,Z610⟩,⟨(R u121 Z1255 121),Z4138,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1901 u69 69),Z2676⟩⟩,⟨⟨⟨Z35,(R u63 Z2824 63),Z35,Z35⟩,⟨(R u65 Z835 65),Z3881,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1476 u125 125),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3327,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z972 u28 28),Z3973,(R Z972 u28 28),(R Z972 u28 28)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2351 u48 48)⟩,⟨⟨Z512,Z3524,Z512,Z512⟩,⟨(R u7 Z1113 7),Z4057,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1794,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z642 6),Z3724,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1298,(R u70 Z1941 70),Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,Z3910,Z873,Z873⟩,(R u32 Z1493 32),(R Z2221 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3380,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1000,Z3993,Z1000,Z1000⟩,Z1696,(R u112 Z2369 112)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3589,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u71 Z1152 71),Z4080,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1831,Z2568⟩,⟨⟨(R u70 Z677 70),Z3778,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1345 u28 28) u59 59),(R u7 Z1977 7),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3097 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z900,Z3930,Z900,Z900⟩,(R Z1531 u96 96),Z2264⟩,⟨⟨Z448,Z3432,Z448,Z448⟩,⟨Z1043,Z4015,Z1043,Z1043⟩,Z1727,(R u112 Z2413 112)⟩,⟨⟨Z575,Z3641,Z575,Z575⟩,⟨(R (R Z1215 u96 96) u120 120),Z4114,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,Z1869,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3811,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,(R u56 Z2023 56),(R u56 Z2767 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 Z2809 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z802 1),Z3861,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1453 u61 61),(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u71 Z303 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z939,Z3957,Z939,Z939⟩,(R (R Z1583 u96 96) u127 127),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z484,Z3505,Z484,Z484⟩,⟨(R u70 Z1086 70),Z4041,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1771,(R u57 Z2490 57)⟩,⟨⟨Z618,Z3696,Z618,Z618⟩,⟨(R u121 Z1261 121),Z4151,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1912 6),Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2854 u120 120) u127 127),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z847,Z3898,Z847,Z847⟩,(R Z1480 u125 125),Z2183⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3335,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z977 u28 28) u52 52),Z3979,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u1 Z1653 1),(R u112 Z2356 112)⟩,⟨⟨Z521,Z3563,Z521,Z521⟩,⟨(R u7 Z1122 7),Z4063,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z650 6),Z3742,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1309,(R u70 Z1950 70),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z162,(R u57 Z2928 57),Z162,Z162⟩,⟨Z880,Z3916,Z880,Z880⟩,Z1499,Z2252⟩,⟨⟨(R Z417 u105 105),Z3386,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1004,Z3997,Z1004,Z1004⟩,Z1704,Z2380⟩,⟨⟨Z556,Z3613,Z556,Z556⟩,⟨Z1158,Z4085,Z1158,Z1158⟩,Z1840,Z2579⟩,⟨⟨(R u7 Z688 7),Z3784,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1351,(R u71 Z1993 71),Z2753⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3178,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z907,Z3936,Z907,Z907⟩,(R u32 Z1536 32),(R u112 Z2268 112)⟩,⟨⟨Z454,Z3437,Z454,Z454⟩,⟨(R Z1053 u69 69),Z4020,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,(R Z2434 u127 127)⟩,⟨⟨Z579,Z3651,Z579,Z579⟩,⟨(R u57 Z1225 57),Z4120,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1878 u5 5),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3827,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,(R u112 Z2048 112),Z2778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z2813 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z811 1),Z3866,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1457,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3318,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z948,Z3961,Z948,Z948⟩,(R u32 Z1590 32),Z2329⟩,⟨⟨Z495,Z3510,Z495,Z495⟩,⟨(R u70 Z1095 70),Z4046,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,(R u57 Z2499 57)⟩,⟨⟨(R Z627 u69 69),Z3712,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1277,Z4159,Z1277,Z1277⟩,(R u6 Z1920 6),Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u56 Z2862 56),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z858,Z3902,Z858,Z858⟩,(R u32 Z1484 32),(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u1 Z376 1),Z3351,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z985,Z3983,Z985,Z985⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨Z526,Z3569,Z526,Z526⟩,⟨(R u7 Z1129 7),Z4068,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1820 u44 44) u52 52),Z2548⟩,⟨⟨(R u70 Z661 70),Z3749,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1319 u122 122),(R u7 Z1962 7),Z2729⟩⟩,⟨⟨⟨Z188,Z3052,Z188,Z188⟩,⟨Z889,Z3920,Z889,Z889⟩,Z1514,(R u112 Z2256 112)⟩,⟨⟨Z428,Z3410,Z428,Z428⟩,⟨(R Z1030 u5 5),Z4003,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1715,(R u63 Z2396 63)⟩,⟨⟨Z562,Z3617,Z562,Z562⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4103,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,Z1848,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3791,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1365,(R u71 Z2000 71),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3182 u61 61) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z916,Z3943,Z916,Z916⟩,(R u32 Z1540 32),Z2278⟩,⟨⟨Z463,Z3446,Z463,Z463⟩,⟨Z1057,Z4025,Z1057,Z1057⟩,Z1744,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z590,Z3656,Z590,Z590⟩,⟨(R u57 Z1232 57),Z4126,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1883,Z2630⟩,⟨⟨Z739,Z3831,Z739,Z739⟩,(R Z1422 u96 96),(R u57 Z2072 57),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2819,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z828 65),Z3875,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1465,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z315,Z3322,Z315,Z315⟩,⟨Z952,Z3967,Z952,Z952⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2337⟩,⟨⟨Z504,Z3517,Z504,Z504⟩,⟨(R u70 Z1102 70),Z4052,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,(R u121 Z2516 121)⟩,⟨⟨Z633,Z3718,Z633,Z633⟩,(R (R Z1293 u28 28) u58 58),(R u6 Z1925 6),(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z868,Z3906,Z868,Z868⟩,Z1488,Z2214⟩,⟨⟨(R u1 Z385 1),Z3373,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z992,Z3987,Z992,Z992⟩,(R u65 Z1685 65),Z2365⟩,⟨⟨Z532,Z3575,Z532,Z532⟩,⟨(R u71 Z1144 71),Z4074,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1333,(R u7 Z1971 7),Z2738⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z896,Z3926,Z896,Z896⟩,Z1526,(R u112 Z2260 112)⟩,⟨⟨Z437,Z3422,Z437,Z437⟩,⟨Z1035,Z4009,Z1035,Z1035⟩,Z1721,(R Z2404 u48 48)⟩,⟨⟨Z567,Z3629,Z567,Z567⟩,⟨(R u56 (R u32 Z1181 32) 56),Z4108,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,Z1852,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3805,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1373 u123 123),Z2005,Z2762⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3199 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z925,Z3947,Z925,Z925⟩,(R u63 Z1547 63),(R Z2299 u61 61)⟩,⟨⟨Z471,Z3472,Z471,Z471⟩,⟨(R u6 Z1067 6),Z4030,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1749,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R Z602 u5 5),Z3663,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1246 121),Z4133,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1890,(R Z2644 u123 123)⟩,⟨⟨(R u112 Z769 112),Z3837,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1427 u96 96),(R u57 Z2080 57),(R Z2800 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2806,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z795 1),Z3858,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1450 u61 61),Z2124⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z933,Z3952,Z933,Z933⟩,Z1571,Z2311⟩,⟨⟨Z478,Z3498,Z478,Z478⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1763,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z612,Z3689,Z612,Z612⟩,⟨(R u121 Z1257 121),Z4147,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1904 u69 69),Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2844,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z837 65),Z3895,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1477 u125 125),(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3328,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z973 u28 28) u52 52),Z3974,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1640,(R Z2352 u48 48)⟩,⟨⟨Z513,Z3534,Z513,Z513⟩,⟨(R u7 Z1116 7),Z4058,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1795,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z644 6),Z3733,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1300,(R u70 Z1944 70),Z2712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z875,Z3911,Z875,Z875⟩,(R u32 Z1494 32),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3382,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1001,Z3994,Z1001,Z1001⟩,Z1698,(R u112 Z2371 112)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3591,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u71 Z1153 71),Z4081,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1833,Z2570⟩,⟨⟨(R u70 Z679 70),Z3780,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1346 u28 28) u59 59),(R u7 Z1978 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3098,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z902,Z3933,Z902,Z902⟩,(R Z1533 u96 96),Z2265⟩,⟨⟨Z450,Z3433,Z450,Z450⟩,⟨Z1045,Z4016,Z1045,Z1045⟩,Z1730,(R u112 Z2415 112)⟩,⟨⟨Z576,Z3642,Z576,Z576⟩,⟨Z1216,Z4116,Z1216,Z1216⟩,(R Z1874 u5 5),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3816,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1409,(R Z2033 u48 48),(R u56 Z2768 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z2810 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z804 1),Z3862,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1454 u61 61),(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u71 Z308 71),(R u128 (R u112 Z3302 112) 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z942,Z3958,Z942,Z942⟩,(R (R Z1584 u96 96) u127 127),(R Z2326 u125 125)⟩,⟨⟨Z487,Z3506,Z487,Z487⟩,⟨(R u70 Z1089 70),Z4042,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1772,(R u57 Z2493 57)⟩,⟨⟨Z619,Z3707,Z619,Z619⟩,⟨Z1263,Z4153,Z1263,Z1263⟩,(R u6 Z1914 6),Z2687⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2855 u120 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z849,Z3899,Z849,Z849⟩,Z1481,Z2185⟩,⟨⟨Z368,Z3337,Z368,Z368⟩,⟨Z979,Z3980,Z979,Z979⟩,(R u1 Z1655 1),(R u112 Z2357 112)⟩,⟨⟨Z522,Z3564,Z522,Z522⟩,⟨(R u7 Z1124 7),Z4065,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1800,Z2537⟩,⟨⟨(R u6 Z651 6),Z3743,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1312,(R u70 Z1951 70),(R Z2725 u61 61)⟩⟩,⟨⟨⟨Z163,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z163,Z163⟩,⟨Z882,Z3917,Z882,Z882⟩,Z1500,Z2253⟩,⟨⟨Z421,Z3388,Z421,Z421⟩,⟨Z1022,Z3998,Z1022,Z1022⟩,Z1705,Z2382⟩,⟨⟨Z557,Z3614,Z557,Z557⟩,⟨Z1163,Z4087,Z1163,Z1163⟩,Z1841,Z2580⟩,⟨⟨(R u7 Z691 7),Z3786,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1353,(R u71 Z1994 71),(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z909,Z3940,Z909,Z909⟩,(R u32 Z1537 32),Z2269⟩,⟨⟨Z457,Z3439,Z457,Z457⟩,⟨(R Z1054 u69 69),Z4021,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z580,Z3652,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4121,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1879,Z2623⟩,⟨⟨(R u71 Z730 71),Z3828,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,(R Z2060 u120 120),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R u56 Z2814 56) 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1459,Z2154⟩,⟨⟨(R u71 Z312 71),Z3319,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z949,Z3962,Z949,Z949⟩,(R u32 Z1595 32),Z2334⟩,⟨⟨Z496,Z3512,Z496,Z496⟩,⟨(R u70 Z1097 70),Z4048,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3713,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1286,Z4160,Z1286,Z1286⟩,(R u6 Z1921 6),(R Z2694 u120 120)⟩⟩,⟨⟨⟨Z88,(R u56 Z2863 56),Z88,Z88⟩,⟨Z860,Z3903,Z860,Z860⟩,(R u32 Z1485 32),(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3352,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z986,Z3984,Z986,Z986⟩,(R u65 Z1676 65),Z2361⟩,⟨⟨Z527,Z3570,Z527,Z527⟩,⟨(R u7 Z1130 7),Z4070,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1821 u44 44),Z2551⟩,⟨⟨(R u70 Z664 70),Z3754,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1320 u122 122),(R u7 Z1965 7),Z2730⟩⟩,⟨⟨⟨Z189,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z189,Z189⟩,⟨Z892,Z3921,Z892,Z892⟩,Z1516,Z2257⟩,⟨⟨Z431,Z3412,Z431,Z431⟩,⟨Z1031,Z4004,Z1031,Z1031⟩,Z1716,(R u63 Z2398 63)⟩,⟨⟨Z563,Z3619,Z563,Z563⟩,⟨(R u32 Z1174 32),Z4104,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1849,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3792,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1370 u123 123),(R u71 Z2002 71),Z2758⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3183 u58 58) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z919,Z3944,Z919,Z919⟩,(R u63 (R u32 Z1541 32) 63),Z2280⟩,⟨⟨Z466,Z3458,Z466,Z466⟩,⟨(R u6 Z1060 6),Z4026,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1745,(R u112 Z2472 112)⟩,⟨⟨Z596,Z3658,Z596,Z596⟩,⟨(R u57 Z1234 57),Z4127,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,Z2632⟩,⟨⟨(R u32 Z745 32),Z3832,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1423 u96 96),(R u57 Z2074 57),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z2820 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z830 65),Z3876,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1466,(R Z2165 u105 105)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3323,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z954,Z3968,Z954,Z954⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2339⟩,⟨⟨Z506,Z3519,Z506,Z506⟩,⟨(R u70 Z1103 70),Z4053,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z635 6),Z3719,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1295 u28 28) u58 58),Z1926,(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z870,Z3907,Z870,Z870⟩,Z1490,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z391,Z3375,Z391,Z391⟩,⟨Z993,Z3988,Z993,Z993⟩,(R Z1687 u105 105),(R u112 Z2366 112)⟩,⟨⟨Z538,Z3577,Z538,Z538⟩,⟨(R u71 Z1146 71),Z4075,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z673 70),Z3769,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1334,(R u7 Z1973 7),Z2739⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z897,Z3927,Z897,Z897⟩,(R Z1528 u96 96),(R u112 Z2261 112)⟩,⟨⟨Z440,Z3424,Z440,Z440⟩,⟨Z1037,Z4010,Z1037,Z1037⟩,Z1722,(R u112 Z2409 112)⟩,⟨⟨Z568,Z3632,Z568,Z568⟩,⟨Z1190,Z4110,Z1190,Z1190⟩,Z1860,Z2594⟩,⟨⟨(R u7 Z706 7),Z3806,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1374 u123 123),Z2011,(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3200 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z926,Z3948,Z926,Z926⟩,(R u63 Z1549 63),(R Z2301 u61 61)⟩,⟨⟨Z472,Z3488,Z472,Z472⟩,⟨(R u6 Z1069 6),Z4032,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,(R u112 Z2476 112)⟩,⟨⟨(R Z604 u5 5),Z3668,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u121 Z1249 121),Z4134,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1892,(R Z2645 u123 123)⟩,⟨⟨(R u112 Z772 112),Z3839,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1428,(R u57 Z2081 57),(R Z2801 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223041 ok2223041)
