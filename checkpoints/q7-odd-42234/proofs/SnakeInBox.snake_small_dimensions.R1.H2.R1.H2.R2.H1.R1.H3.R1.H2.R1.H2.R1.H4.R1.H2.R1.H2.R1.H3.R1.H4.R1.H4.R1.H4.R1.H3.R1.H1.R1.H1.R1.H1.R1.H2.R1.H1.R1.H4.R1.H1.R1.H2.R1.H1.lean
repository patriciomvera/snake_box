import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2312926 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (lf 11611234469) (lf 53331750412361) (lf 136904835915977)) (node (node (lf 1252047977422446610) (lf 119860995244116) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 104465551376534) (lf 999917878962176150) (lf 140754200363192)) (node (lf 14832345243) (lf 17114325151) (lf 53332555767885) (lf 3293453)) (node (lf 11611185315) (lf 12101532530700077023240) (lf 140202699579551) (lf 3227973))) (node (node (node (lf 1679517) (lf 3408255) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 6107619411) (lf 15973834954)) (node (node (lf 10330428900450345582600) (lf 123159932829786) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1531963) (lf 123709622493337) (lf 141304224522429)) (node (lf 6375596055) (lf 14161584323) (lf 139103053766813) (lf 3227927)) (node (lf 15503515811) (lf 1663051) (lf 123710025179297) (lf 3375445))) (node (node (node (lf 1812127763) (lf 139648178307096) (lf 1812127763) (lf 1812127763)) (lf 11879678120) (lf 51132995624981) (lf 140203773485287)) (node (node (lf 7969822190145161576596) (lf 138553901154406) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1548349) (lf 51133398212635) (lf 140754603065566)) (node (lf 6509830175) (lf 14295867589) (lf 69825498701915) (lf 3227941)) (node (lf 6789194545579406164104) (lf 6241755205) (lf 13060772241828601151522) (lf 3342685))) (node (node (node (lf 46730922074131) (lf 126456320278586) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674337452068) (lf 990909030104334484) (lf 811059)) (node (lf 120409073868947) (lf 138551150198940) (lf 120410684874907) (lf 3219847)) (node (lf 3422871587) (lf 127008023060679) (lf 105785658223678075989245982) (lf 3424565)) (node (lf 129204361715875) (lf 7449731147) (lf 128108608413863) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (lf 846773498580123812) (lf 123709085573325) (lf 16712016041)) (node (node (lf 118208171548823) (lf 1736788) (lf 118208171548823) (lf 118208171548823)) (lf 991289) (lf 123709622509781) (lf 8523849851)) (node (lf 12684861589) (lf 4228325409) (lf 68725987057693) (lf 3244303)) (node (lf 56627600613411) (lf 114912455614601) (lf 9371954918371161129118) (lf 3211591))) (node (node (node (lf 647199) (lf 92369177608216) (lf 647199) (lf 647199)) (lf 16040452267) (lf 6107586579) (lf 8389484621)) (node (node (lf 101715631349911) (lf 136354072559706) (lf 101715631349911) (lf 101715631349911)) (lf 94905178124557991190806554) (lf 136904298930377) (lf 16980345020)) (node (lf 10805829783) (lf 945866985711370435) (lf 139103322218701) (lf 3424537)) (node (lf 26940786663461) (lf 12175328513094859710530) (lf 141302345474257) (lf 3539285))) (node (node (node (lf 10134659219) (lf 119858042454056) (lf 10134659219) (lf 10134659219)) (lf 417811) (lf 1531270608053633044) (lf 140203773485231)) (node (node (lf 1269787) (lf 138554169589866) (lf 1269787) (lf 1269787)) (lf 4094124061) (lf 104576584825608357357961242) (lf 140203706269886)) (node (lf 10625756950164884652056) (lf 56629748359235) (lf 53332690001951) (lf 3309863)) (node (lf 1400875) (lf 13758980293) (lf 15570862244) (lf 3375457))) (node (node (node (lf 5704458261) (lf 138550948364346) (lf 5704458261) (lf 5704458261)) (lf 1387141674337337364) (lf 1540282755446358086) (lf 1720498)) (node (lf 981886983952621714) (lf 4228341791) (lf 990912328639266970) (lf 3350935)) (node (lf 11476967587) (lf 127008023109831) (lf 123710025195679) (lf 3359035)) (node (lf 1053937981860438178) (lf 14027448523) (lf 127558852591782) (lf 3309933)))) (node (node (node (node (lf 145140367032329) (lf 3375485) (lf 145140367032329) (lf 145140367032329)) (lf 4228259887) (lf 123159329751244) (lf 1925227)) (node (node (lf 14429708439) (lf 119861129461846) (lf 14429708439) (lf 14429708439)) (lf 3825541145) (lf 123709622509769) (lf 8523833451)) (node (lf 1302559) (lf 1441184869865881632) (lf 123709890978005) (lf 3490067)) (node (lf 1324114368627269666) (lf 119311039013061) (lf 53332690051105) (lf 3457353))) (node (node (node (lf 1695903) (lf 117657945423896) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 14295916691) (lf 69826438324327)) (node (node (lf 119309428007063) (lf 128657893703776) (lf 119309428007063) (lf 119309428007063)) (lf 103916399583387) (lf 9150593986187843240136) (lf 1720444884832075870)) (node (lf 12819095707) (lf 46734412161093) (lf 9298167940976811344076) (lf 3195163)) (node (lf 57727112224777) (lf 129207314784459) (lf 9445746397716005126304) (lf 3473751))) (node (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (lf 1466531) (lf 121510330785941) (lf 1144045712696983726)) (node (node (lf 10404224882845128286226) (lf 2080894) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 499741) (lf 122610379350219) (lf 141304224751841)) (node (lf 88521290514584) (lf 56630687883331) (lf 69825364451415) (lf 3195179)) (node (lf 10994736874783114616866) (lf 14832738501) (lf 1892455) (lf 3514795))) (node (node (node (lf 117108525703317) (lf 119860189937736) (lf 117108525703317) (lf 117108525703317)) (lf 12819308695) (lf 12617996332616565440534) (lf 25233924152)) (node (lf 2214830101) (lf 69823216705583) (lf 53332555817037) (lf 3514795)) (node (lf 12013887651) (lf 1035945575865450695) (lf 140202833862863) (lf 3350935)) (node (lf 1417261) (lf 13893198023) (lf 66527500755017) (lf 3482023)))) (node (node (node (node (lf 13423149193) (lf 3506557) (lf 13423149193) (lf 13423149193)) (lf 7449468971) (lf 5839167571) (lf 7181459499)) (node (node (lf 13745439023113) (lf 1753174) (lf 13745439023113) (lf 13745439023113)) (lf 16711622825) (lf 119311441666201) (lf 8255266875)) (node (lf 2080595991) (lf 6644359235) (lf 121510733455565) (lf 3227925)) (node (lf 127005338443943) (lf 7969930299079227113608) (lf 1585320401323032608) (lf 3260747))) (node (node (node (lf 1543675923) (lf 128653061865496) (lf 1543675923) (lf 1543675923)) (lf 1369121227842879528) (lf 14698569923) (lf 69826438324271)) (node (node (lf 119307280490633) (lf 139653010145376) (lf 119307280490633) (lf 119307280490633)) (lf 855787295844221082) (lf 9150593986187708924056) (lf 141304358887647)) (node (lf 14966841503) (lf 13758931139) (lf 9298154428528259072156) (lf 3178785)) (node (lf 128104447402149) (lf 981897982156300482) (lf 6913024067) (lf 3391835))) (node (node (node (lf 14161240211) (lf 116560715481146) (lf 14161240211) (lf 14161240211)) (lf 4094058517) (lf 990910679573217476) (lf 1007715)) (node (lf 120407060603027) (lf 139100906021037) (lf 121510733373595) (lf 141304157634784)) (node (lf 2617548835) (lf 118210990497987) (lf 69825364418639) (lf 3178801)) (node (lf 102815948431523) (lf 5436465223) (lf 13208364209916567142438) (lf 3408231))) (node (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (lf 104465954128038) (lf 122609976631447) (lf 141303956185273)) (node (lf 6241361941) (lf 17114325179) (lf 68725718605909) (lf 3178765)) (node (lf 3020202019) (lf 57729796874311) (lf 122610245099679) (lf 3522881)) (node (lf 401453) (lf 16040714439) (lf 1621361843598065704) (lf 3473779))))) (node (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (lf 12684992683) (lf 53331750395977) (lf 136904835915945)) (node (node (lf 10268893331) (lf 123159530176596) (lf 10268893331) (lf 10268893331)) (lf 1515577) (lf 972895731106496662) (lf 140754200232120)) (node (lf 10805813397) (lf 1144019321196232862) (lf 68725987057749) (lf 3326221)) (node (lf 11611218085) (lf 114912455614661) (lf 9371954918371161194702) (lf 3293509))) (node (node (node (lf 1679533) (lf 3441023) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 5839151171) (lf 15973834922)) (node (node (lf 88520954929301) (lf 126458467762266) (lf 88520954929301) (lf 88520954929301)) (lf 94905178124558541550665770) (lf 136903762026697) (lf 17181941980)) (node (lf 6375858207) (lf 13624729795) (lf 123709890928845) (lf 3277079)) (node (lf 15503581351) (lf 58829979623499) (lf 141302345490641) (lf 3391829))) (node (node (node (lf 5570224147) (lf 109962437656616) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 46734814781461) (lf 131407411994831)) (node (node (lf 7969822186296669536392) (lf 139653412798566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 499771) (lf 52232909905947) (lf 140754603065534)) (node (lf 2214830105) (lf 954875284611965122) (lf 53332690034719) (lf 3309861)) (node (lf 8560081976655523119240) (lf 630853) (lf 15637979301) (lf 3162463))) (node (node (node (lf 5704425491) (lf 128655343566906) (lf 5704425491) (lf 5704425491)) (lf 1387141674337452052) (lf 990910679573102740) (lf 679987)) (node (lf 837756402579759250) (lf 138551150084252) (lf 999920078253867210) (lf 3227907)) (node (lf 6644129827) (lf 118211393151171) (lf 123710025195735) (lf 3473717)) (node (lf 129205167055019) (lf 6375989319) (lf 131407143297191) (lf 3309929)))) (node (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 123709085573321) (lf 15638012073)) (node (node (lf 14429659287) (lf 136353669906516) (lf 14429659287) (lf 14429659287)) (lf 3825541145) (lf 119311441764553) (lf 8389615723)) (node (lf 14832345237) (lf 4094107681) (lf 68725718556749) (lf 3260687)) (node (lf 56628003282983) (lf 128107668906183) (lf 9371954918370892693662) (lf 3342663))) (node (node (node (lf 647215) (lf 102264782405656) (lf 647215) (lf 647215)) (lf 12819226791) (lf 14430150867) (lf 8389484589)) (node (node (lf 119307817394327) (lf 138553095848026) (lf 119307817394327) (lf 119307817394327)) (lf 105016045559979) (lf 123709622395033) (lf 140754468700348)) (node (lf 12819112095) (lf 1613893) (lf 139103322218653) (lf 3490073)) (node (lf 57727649128487) (lf 120410416455883) (lf 9445746397716005191888) (lf 3359063))) (node (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 12544200348022960848916) (lf 140203773452495)) (node (node (lf 50031738724379) (lf 139653681234026) (lf 50031738724379) (lf 50031738724379)) (lf 8389107771) (lf 104576584816600607743361050) (lf 141304359002361)) (node (lf 88521357631641) (lf 47834058006599) (lf 69825498701903) (lf 3424553)) (node (lf 58827831877675) (lf 14832738507) (lf 15570862244) (lf 3408225))) (node (node (node (lf 5704491029) (lf 139650460008506) (lf 5704491029) (lf 5704491029)) (lf 12819308723) (lf 1540282755446358038) (lf 2039929)) (node (lf 2214830107) (lf 8523341883) (lf 999919527894007962) (lf 3416479)) (node (lf 12013838499) (lf 963883583378350274) (lf 123710025162959) (lf 3391803)) (node (lf 1053944579064430763) (lf 14027448519) (lf 1071984270166769830) (lf 3342701)))) (node (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 123159329751240) (lf 7449960523)) (node (node (lf 963857191877664914) (lf 123159664394326) (lf 963857191877664914) (lf 963857191877664914)) (lf 8120639529) (lf 136904298930391) (lf 8523833435)) (node (lf 2214846491) (lf 4765294659) (lf 123709890977997) (lf 3522835)) (node (lf 96218610196643) (lf 128107132035269) (lf 1585320401457348688) (lf 3162443))) (node (node (node (lf 1695919) (lf 119856968712216) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 14698602707) (lf 61030076833871)) (node (node (lf 88520954912905) (lf 1835104) (lf 88520954912905) (lf 88520954912905)) (lf 105015911276699) (lf 8265118743802991411352) (lf 1720444884832075838)) (node (lf 14966579355) (lf 1459208065542299714) (lf 8265136760400524181660) (lf 3244315)) (node (lf 89464347826474012186542088) (lf 120410416439491) (lf 9445746397715736690848) (lf 3490135))) (node (node (node (lf 12013723795) (lf 138549740404776) (lf 12013723795) (lf 12013723795)) (lf 1466515) (lf 121510599237829) (lf 1076488969238724782)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1024061) (lf 122610379350171) (lf 141304291885304)) (node (lf 123156108132508) (lf 56630687948871) (lf 52232909938719) (lf 3244331)) (node (lf 96218878664867) (lf 990906280989769924) (lf 13208364209916567371846) (lf 3260771))) (node (node (node (lf 85772108734610) (lf 123158724870216) (lf 85772108734610) (lf 85772108734610)) (lf 12416508055) (lf 119311441748119) (lf 206716307046456)) (node (lf 4093911069) (lf 69823216705567) (lf 68725987057755) (lf 3547567)) (node (lf 801734203301724323) (lf 1035945575865442498) (lf 140202833862815) (lf 3408193)) (node (lf 3020251173) (lf 14966972619) (lf 66527500754985) (lf 3359091)))) (node (node (node (node (lf 368669) (lf 3539325) (lf 368669) (lf 368669)) (lf 4228243495) (lf 6107603027) (lf 61030076801067)) (node (node (lf 10330428900450345598996) (lf 136353804124246) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622809) (lf 136903762043033) (lf 8255135803)) (node (lf 4228112411) (lf 6644392003) (lf 139103053766869) (lf 3277077)) (node (lf 15503532199) (lf 8560262138234951729288) (lf 123710025212121) (lf 3178833))) (node (node (node (lf 1812111379) (lf 1245208) (lf 1812111379) (lf 1812111379)) (lf 97318524526761) (lf 14698569875) (lf 69826438291535)) (node (node (lf 119309428007061) (lf 128658296356966) (lf 119309428007061) (lf 119309428007061)) (lf 855787295844155546) (lf 1794139) (lf 141304358887615)) (node (lf 8191210140627843104918) (lf 14295802051) (lf 9298167940976408625308) (lf 3277089)) (node (lf 128105521160359) (lf 1053955576194228418) (lf 6913024035) (lf 3178845))) (node (node (node (lf 7748434236364146507923) (lf 117660227125306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094107685) (lf 8117540287063797563540) (lf 1007699)) (node (lf 120409073885339) (lf 139100906021021) (lf 122610245066955) (lf 3162371)) (node (lf 2885984291) (lf 127007083520195) (lf 69825364418591) (lf 3309873)) (node (lf 129204227498147) (lf 6376005711) (lf 13208364209366475784230) (lf 3424615))) (node (node (node (lf 47830433718291) (lf 138551887888456) (lf 47830433718291) (lf 47830433718291)) (lf 104465954128022) (lf 118211661586583) (lf 141303956054201)) (node (lf 10805813403) (lf 140200551866543) (lf 51133398294557) (lf 3195149)) (node (lf 3020234789) (lf 12101532530700077023300) (lf 140202699612367) (lf 3547567)) (node (lf 368677) (lf 16040845519) (lf 16712016103) (lf 3506547))))) (node (node (node (node (node (lf 141841429446674) (lf 3449251) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 1513254010252525640) (lf 128108608430249)) (node (node (lf 118207768879251) (lf 126458065109076) (lf 118207768879251) (lf 118207768879251)) (lf 466985) (lf 999917878962077846) (lf 136904768684216)) (node (lf 12684894365) (lf 4228358201) (lf 53332555767837) (lf 3162383)) (node (lf 94569275629730) (lf 119310502125765) (lf 8265145767599913156766) (lf 3342661))) (node (node (node (lf 13691617436) (lf 3506559) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 5839151123) (lf 15772237994)) (node (node (lf 101715094462613) (lf 128657491050586) (lf 101715094462613) (lf 101715094462613)) (lf 94905178124558541550665754) (lf 119311307448473) (lf 17181941948)) (node (lf 86441664369572614550798358) (lf 14161600707) (lf 139103322218709) (lf 3326231)) (node (lf 1035923583082487970) (lf 58829979639883) (lf 141302345490593) (lf 3424597))) (node (node (node (lf 5570256915) (lf 116559507521576) (lf 5570256915) (lf 5570256915)) (lf 483379) (lf 1531274456545771588) (lf 131407411994799)) (node (node (lf 7969822190145161576584) (lf 1917034) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8389107771) (lf 104576584825608357357961290) (lf 140754602934462)) (node (lf 6509830173) (lf 1630279) (lf 53332690001999) (lf 3162407)) (node (lf 8560118005452542083208) (lf 761933) (lf 1900740) (lf 3318163))) (node (node (node (lf 1946361877) (lf 1523770) (lf 1946361877) (lf 1946361877)) (lf 1387139474911428628) (lf 1761367) (lf 1666398938913718322)) (node (lf 981871590655615122) (lf 1564735) (lf 999920078253867162) (lf 3260675)) (node (lf 87650737709102135901454371) (lf 127007486173379) (lf 123710025195727) (lf 3506485)) (node (lf 129205167022243) (lf 7449731143) (lf 130857454854342) (lf 3391851)))) (node (node (node (node (lf 13020446866) (lf 3187075) (lf 13020446866) (lf 13020446866)) (lf 3288719403) (lf 123709085556937) (lf 136904835670185)) (node (node (lf 10671546515) (lf 138552693194836) (lf 10671546515) (lf 10671546515)) (lf 8120639529) (lf 136903762043093) (lf 8389615707)) (node (lf 14832607389) (lf 1441185969646010416) (lf 68725718556701) (lf 3293455)) (node (lf 56628003266595) (lf 119310502125705) (lf 1843297) (lf 3408201))) (node (node (node (lf 148439304618014) (lf 109961363914776) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 14698586323) (lf 200118230417452)) (node (node (lf 101715094462601) (lf 139652607492186) (lf 101715094462601) (lf 101715094462601)) (lf 105016045559963) (lf 136904298930329) (lf 2089087)) (node (lf 14966595743) (lf 46734143692867) (lf 139103053717709) (lf 3522841)) (node (lf 26940786647049) (lf 129206509478091) (lf 8302034753247350751392) (lf 3408215))) (node (node (node (lf 12013707411) (lf 128654135607336) (lf 12013707411) (lf 12013707411)) (lf 3959840787) (lf 119311307530437) (lf 140203773452463)) (node (node (lf 50031738740763) (lf 2031736) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860077) (lf 104576584825607806998102042) (lf 141304359002337)) (node (lf 123705863954589) (lf 56630151028807) (lf 69825498701855) (lf 3457321)) (node (lf 58827831861283) (lf 14027432133) (lf 1605796) (lf 3440993))) (node (node (node (lf 10182981046451145187346) (lf 116561655005256) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12416606359) (lf 1540278906820018198) (lf 25233924200)) (node (lf 1946378261) (lf 8523341871) (lf 1810525) (lf 3449251)) (node (lf 11476983971) (lf 1035941177416278210) (lf 140202833862871) (lf 3440955)) (node (lf 1053944578930204834) (lf 14966989007) (lf 130857387475110) (lf 3285391)))) (node (node (node (node (lf 11275534473) (lf 3416479) (lf 11275534473) (lf 11275534473)) (lf 3154468903) (lf 123159329734856) (lf 7449960491)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 8120639513) (lf 123709622509721) (lf 8523833403)) (node (lf 4228128799) (lf 6644342851) (lf 139103322218715) (lf 3178773)) (node (lf 11342766243) (lf 128107668906181) (lf 1585320401457348640) (lf 3195211))) (node (node (node (lf 13825851550) (lf 123155503644696) (lf 13825851550) (lf 13825851550)) (lf 3288719401) (lf 14430134467) (lf 61030076833839)) (node (node (lf 101715631349909) (lf 136354475212896) (lf 101715631349909) (lf 101715631349909)) (lf 105015911211163) (lf 9150562459341049888920) (lf 1720444884831944766)) (node (lf 12819095703) (lf 117111478853827) (lf 9298167940976811344028) (lf 3277083)) (node (lf 89464347826477860678582280) (lf 129207314800843) (lf 9445746396616225063072) (lf 3539287))) (node (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (lf 12550824099) (lf 119311307415701) (lf 1144045712696787118)) (node (node (lf 10404369013426501156891) (lf 139654620758136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389107741) (lf 121510733439179) (lf 141304291885280)) (node (lf 123156108132504) (lf 12027736546106405347394) (lf 69825364451407) (lf 3260715)) (node (lf 102816082665643) (lf 1695823) (lf 13208364209916567371814) (lf 3309923))) (node (node (node (lf 116558434312338) (lf 128656283091016) (lf 116558434312338) (lf 116558434312338)) (lf 12819259543) (lf 122610110881943) (lf 206716307046456)) (node (lf 6241394717) (lf 12819325103) (lf 53332555816989) (lf 3383707)) (node (lf 1351717) (lf 1646665) (lf 122610245099727) (lf 3440961)) (node (lf 368683) (lf 16040714443) (lf 57731273269289) (lf 3391859)))) (node (node (node (node (lf 147339658756124) (lf 3359103) (lf 147339658756124) (lf 147339658756124)) (lf 7449600047) (lf 5704933443) (lf 109412288176132714901618730)) (node (node (lf 10330428896601853558792) (lf 138552827412566) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614182553) (lf 123709622493385) (lf 2072701)) (node (lf 6375596059) (lf 13356277955) (lf 121510733455517) (lf 3293461)) (node (lf 11745419427) (lf 8560262142083443769480) (lf 141302345490653) (lf 3211601))) (node (node (node (lf 3422724115) (lf 136349643374616) (lf 3422724115) (lf 3422724115)) (lf 11879694508) (lf 8043744303020015894674) (lf 69826438291503)) (node (node (lf 6789122479188201341064) (lf 1884262) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846779546229620890) (lf 52233044189211) (lf 141304358756543)) (node (lf 1318945) (lf 13758963909) (lf 1826911) (lf 3391779)) (node (lf 128104447402121) (lf 5436448843) (lf 7181459523) (lf 3195229))) (node (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 3825508373) (lf 990910679573217428) (lf 1007667)) (node (lf 120407194820755) (lf 103916332482716) (lf 122610245066907) (lf 3187075)) (node (lf 6644080675) (lf 118211393167559) (lf 105784551419033653416149022) (lf 3375413)) (node (lf 129205167038635) (lf 7449747535) (lf 131407277777095) (lf 3457383))) (node (node (node (lf 47830836387863) (lf 139651399532616) (lf 47830836387863) (lf 47830836387863)) (lf 101167016493206) (lf 122609976533143) (lf 136904835801273)) (node (lf 10537361557) (lf 140200551866527) (lf 68725718605901) (lf 3244301)) (node (lf 1315075283132653602) (lf 12101424440460528091144) (lf 140202699612319) (lf 3178821)) (node (lf 499757) (lf 8781650092566125297862) (lf 15638257865) (lf 3252619))))) (node (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 1513262256791076940) (lf 16712016073)) (node (node (lf 10671562903) (lf 128657088397396) (lf 10671562903) (lf 10671562903)) (lf 466969) (lf 999917328870719638) (lf 1153058409375531192)) (node (lf 14832378013) (lf 4228358177) (lf 68725987057741) (lf 3211535)) (node (lf 1368103) (lf 128106595147973) (lf 9371954918371161194654) (lf 3162439))) (node (node (node (lf 385055) (lf 3539327) (lf 385055) (lf 385055)) (lf 12819226795) (lf 6107586627) (lf 130857655943338)) (node (node (lf 119307280507029) (lf 1785946) (lf 119307280507029) (lf 119307280507029)) (lf 94905178115550791936065562) (lf 136903762026649) (lf 140754468700348)) (node (lf 10805829787) (lf 14161633475) (lf 123709890928797) (lf 3408153)) (node (lf 1384489) (lf 58829979607107) (lf 141302345474265) (lf 3490133))) (node (node (node (lf 82814444134824463330082835) (lf 117659019165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 417827) (lf 1531274456545771540) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 136355146301546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094124077) (lf 104575551798932480008470554) (lf 1153061708313116862)) (node (lf 6509830169) (lf 47833655337027) (lf 69825498701911) (lf 3227943)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 1900708) (lf 3342687))) (node (node (node (lf 46731190542357) (lf 136351925076026) (lf 46731190542357) (lf 46731190542357)) (lf 1387141673934684180) (lf 52232641372183) (lf 1728691)) (node (lf 981886983818403986) (lf 4228341807) (lf 999920078253801626) (lf 3326211)) (node (lf 11208532131) (lf 127008023044291) (lf 140202833862875) (lf 3522869)) (node (lf 837765199746654370) (lf 7449862223) (lf 130857454854310) (lf 3195245)))) (node (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 114912791199944) (lf 1117020816129196200)) (node (node (lf 14429642899) (lf 139652204838996) (lf 14429642899) (lf 14429642899)) (lf 8120639513) (lf 119311441764505) (lf 8389615675)) (node (lf 8117414157133615939732) (lf 1441185969646010400) (lf 105180088500219139439820828) (lf 3326223)) (node (lf 1324083581899038754) (lf 128106595147913) (lf 53332690051153) (lf 3424585))) (node (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 14295916739) (lf 1957999)) (node (node (lf 119307280507017) (lf 126458870415456) (lf 119307280507017) (lf 119307280507017)) (lf 103916399648923) (lf 136903761928345) (lf 69826438225983)) (node (lf 10671579287) (lf 46734412128323) (lf 139103053717661) (lf 3162395)) (node (lf 57727649128485) (lf 120410282221763) (lf 9445746397716005191840) (lf 3424599))) (node (node (node (lf 14161191059) (lf 1376296) (lf 14161191059) (lf 14161191059)) (lf 1532083) (lf 121510330785989) (lf 1144045712696983758)) (node (node (lf 50031738707987) (lf 2064508) (lf 50031738707987) (lf 50031738707987)) (lf 499757) (lf 122610379350227) (lf 141304358969569)) (node (lf 123705863954585) (lf 56630687899719) (lf 52232909938767) (lf 3162411)) (node (lf 10994520702001000833058) (lf 14832771277) (lf 15570862244) (lf 3490145))) (node (node (node (lf 117108257235091) (lf 117661166649416) (lf 117108257235091) (lf 117108257235091)) (lf 12819308711) (lf 1540282755446259734) (lf 206716307046456)) (node (lf 6241361947) (lf 8523341855) (lf 53332555817045) (lf 3482023)) (node (lf 12013854883) (lf 1035945575462789314) (lf 123710025162911) (lf 3522875)) (node (lf 1053944579064422562) (lf 16040730831) (lf 1908841) (lf 3342703)))) (node (node (node (node (lf 13423018121) (lf 3441021) (lf 13423018121) (lf 13423018121)) (lf 4228243499) (lf 1728595) (lf 7181459531)) (node (node (lf 18143619768341) (lf 128657222615126) (lf 18143619768341) (lf 18143619768341)) (lf 12416524441) (lf 136903762043081) (lf 8255266907)) (node (lf 6375612447) (lf 5033746499) (lf 123709890977949) (lf 3195157)) (node (lf 11745435815) (lf 128106595131529) (lf 1585320401457250336) (lf 3244363))) (node (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 3288703017) (lf 14430134419) (lf 69826438324303)) (node (node (lf 101715094446217) (lf 138553498501216) (lf 101715094446217) (lf 101715094446217)) (lf 855787295844221098) (lf 9150593986187843141784) (lf 1720444884026638398)) (node (lf 14966579351) (lf 13490495683) (lf 9298167940976811278492) (lf 3408159)) (node (lf 89464347826477860678565896) (lf 129207314768067) (lf 7181492323) (lf 3359067))) (node (node (node (lf 12013756563) (lf 109963645616186) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 121510330671253) (lf 1144045712428351662)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 8389107741) (lf 121510733439131) (lf 141304291852512)) (node (lf 1335331) (lf 113812943986883) (lf 69825364451359) (lf 3309867)) (node (lf 129204361732267) (lf 5436465227) (lf 13208337187768711561254) (lf 3359079))) (node (node (node (lf 116558702747794) (lf 1638472) (lf 116558702747794) (lf 116558702747794)) (lf 12819161239) (lf 122609976631495) (lf 141303956185305)) (node (lf 4093878293) (lf 12819325087) (lf 51133398294605) (lf 3178761)) (node (lf 2751766563) (lf 44535120453701) (lf 140202699612375) (lf 3506497)) (node (lf 3288703013) (lf 14966972615) (lf 66527500509225) (lf 3424627)))) (node (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 5704933395) (lf 131407411765419)) (node (node (lf 10330428900450345598984) (lf 139652339056726) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136351858360472) (lf 136904298930389) (lf 1711436586065559612)) (node (lf 4228112407) (lf 13624713411) (lf 139103053766861) (lf 3211543)) (node (lf 127005338427555) (lf 8560262142083443753096) (lf 141302345490649) (lf 3342673))) (node (node (node (lf 5570207763) (lf 138548666662936) (lf 5570207763) (lf 5570207763)) (lf 11879694504) (lf 1744981) (lf 13503516619794991923246)) (node (node (lf 7969714099905612644488) (lf 136354877866086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855786745484361882) (lf 51133398278171) (lf 140203773386943)) (node (lf 2214846489) (lf 14295834821) (lf 53332690034775) (lf 3178789)) (node (lf 128105521160357) (lf 5436448837) (lf 7181459491) (lf 3277149))) (node (node (node (lf 1677893651) (lf 123157785346106) (lf 1677893651) (lf 1677893651)) (lf 4093943829) (lf 972894631594852500) (lf 811091)) (node (lf 120409073901723) (lf 138551150198956) (lf 122610245001371) (lf 3195139)) (node (lf 2886000675) (lf 127007486189767) (lf 105785658228184424664121374) (lf 3391797)) (node (lf 102816082649251) (lf 6375989323) (lf 131407277777063) (lf 3506535))) (node (node (node (lf 1252017190694215698) (lf 117661971955796) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 104465954029718) (lf 999917878962176198) (lf 140754200363224)) (node (lf 12684861595) (lf 17114325167) (lf 68725718605853) (lf 3260685)) (node (lf 11342749859) (lf 12101532526851584983048) (lf 140202699579599) (lf 3195205)) (node (lf 11879686315) (lf 1712209) (lf 15638257833) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p2312926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a6609c8302952f0b144314a958fea1992549c3770b252a46215848d08b92a3e09a8486951b1394273832707751c16406870495170c7c1dd48038cca200c2344a898db21b02543c24504c12a1636586c094231a245084a8383ca18923d2c9fb0f4a201440b89f6950326d42224a7f900a1e9253ec3b70c4129ee13886828e532014394478f900a1e3a527c48b149d03ce079859494f31a443594a7784a6038a53ac65b13ed29ce1a78a7188d2174c3ee87b094df257c3584a6994d21ad2536c9e50d6129ae2fd85e68f5f20143d7846894d3257c3374a6786562982532c16b0b99298e365894e94c319b452fc9d7088929762fe88d892cb10ac23f47a78f4e25941314a5b85d61aca339c8010ce510f6003800b08792966122826294af17fc2e247098e1200b2409c8130cd9256e4ad866c930b26143364a55805a1c2c3f6872300fd294e2fd868094a3051c2cc49a39346165213ac2750cd11f3e3e887ce949f10ac4784a158012038450a4a4d882e19a2525c5fb0b8d29262178668948f1a3c4fb4a4585f21b0a521c2d31483274434f4a3f8fe21ac2375c5950dd61f2a51ec9830f9528ee14d80c4947309443344a2b8b6e174a4bdc08b12f50c1e1838594903b28ac40e4a37849e19a251ac3610c02125c1ce4a33892e1a12518c06904c9279641187db900a1f6a4b6c96d088d246e04580c490272004375c6eb102627da401c7ad102a1fd23d1c9e50f451bb614a81470ce2165437688028f57246c50d46f58f561bd43e48594945f01a450d87a30dd61f2c516c1470b2928ae37a8a298ffe236a513c9c70ffd2896222832b0b9902fe05f8271018d288e20c8444944314fc2c94a1f853227c250ec29904f9286e20c8446943306842f64a17834217a250ac3bb09d51de6413830f0de71bcc3bc4a138c62174a508c5470d61283e31885d4941b108c36e4a0b8a7a1652504c41d083e23da503c6cb0d45281628d86a28dbf203c36f46fb8df600b2501c06504c51bbe03486ee94030a2412282c304c11be637c801c930f0b4c144898693ff261433849fd883227ee034844691f70a3c33846dd8dba23ea4fcc34f08d127de169869e93eb01a4131498b8866262a3c9c1cb039a132426280cb019e0e9c1d188f685c320343c942df85c2007c16f49f3885a13924f8c19b038d27be4a183b893db0f441a149eb8516003c05049e9886613ac271848700a21484071490f8a42243a1afc35f0bc925ee247897a93cf05fc2e349e58dd61f2c2ca49e3832a09f23f8c823133219b23c8c7f10f2127862b5835d0909277e0d0827c93bb169406249db8a4a276619f846293af258c40049d5840e00924e9c29b0d0527464ae8810939f126c34249cd8a8e26ac4e5c94d08d1272640287ae9237246c23449c7903e1eaa4e2c34f0ba51f0e28d86a887bb0f6c1ee470f901a1f0a374c02d0dd21c3a4e1c2cb054927062168668933710cc4cd49bf8cc611224dec31d06d926ee31d86b093730cfc22c49b781c20afa3a5c8050e9523a64748760936b23a43d249b38c121a024d8c4a3135f181c34249ad8336179a495c24f125526ae2a386b4935315fc4d3c64b0d8126961b085e4934725743e449a1845600d2376c6ed0f99267e3af877287bb0f74358475f902a1d7a4cec5f10ce5266e2b184808e571f4439545db8c62176a4ccc6ed10051d663ac872f901a1cba4cbc803100a1dd24cac6b507ce1aca383c02d01a61c1c398c80f0e61264e23483e50d61264614c824f04f5263e16086a48e9b0d0401246ef883211220d9c76303661bbc3a6498d8d9a1a8a4c5c575076a13aa4c3c9870ce1262633989878d3e26164008983902a204a4c0c8010dd61d7c134497f891a1a124bec48d0d0525ee215848292f3150435a4977885612242b6848092eb15e42434971885a25c24b9c96f04c125c628884e48ecf1bcc3b3496d92da1e8a4b7c75f12db1bac4b5c8010ce125a63398801102a1d7c13246f18de21e9a4b3c7a712cb1f443b24963902a1e8a4b0c33f0b9d257e3ff895d903e20724adc5d30fae1ffa4acc577090d255e279869e92ab0d342e94953903a1bd43ff86708e8f1ff43a3495185461da637a8768929f17ec33f494d8f5e2014411494b8b6e19922a7c4210a9e0d4c234492d925a1d7a3aac7ed0ea9252612282cb04c11f5e40f87d6928f043429b83cb0c49251636784ad0d05250e1e586a2928310ac2468480927f0fe449d493d8c9a0fe401a493b845e00d249cc913126f077c15f493582d21732499c1d5057524c617e892f85f600d2496c81510011f763f887dc92570be415c492985fa1604364492781c2139248dc91b0f55249617c86c8924715f4490c57b0069247e37587a3088d2476031844692371bd43d049198b9a17143048184922f17bc2e249158dea1eac23449138876244621c800c921f147c012490d85b60b64012490b84aa242612b800c920f0fd431249058d961b12481c6490c4524061d8802491ff192447ec64700691bee38386e1803a1b8437d48fb8db6001247cc3b70c4923de002801d0db6203437c48f585b21aa2479c3b50af6138a478c36108fd0d5e1ab88ef87660ca2476c005005a1b7c407870691d71c1c01648e98dda205a473c31f0c412396045848291c7066c2f448e184c2237e0ba85cc91bb0cec2e648db851219c246cc33f0b89) (q (ReplayFast.packedGroup 6 0x1b8a534c2eb052629a25b0c01d0fd52d7e246867e85c30b844594b5d8856123c5adc08b09010b8617088d116b315044534b578b7a2d5621387b296a7062c0c488ec85c30b844684b518586098a5a7c98f04c52d360a28594964705d45004a6f94de19ba170c2e116452cce201859296472be459182eb0d6a208c3b0899911b60b0c428828516652d2e50081af06192cfe19585c496472be42f782eb0d6a2c5641189990cda2332355c6ab08b92c2e045827a836f0b1c0dac17b04c106460db81b502b20642170c785119e0b8446888a70a8222ca4f7c9ef15421a8a170c8d1048a123433f868315f22c3c4118821104a1d843bd87cf161613b455081f113de22cc4538283048a1d843ed85ef087e164c2ca8b3905c210a421388c5100a0b0c0a3814504c62a1c0368159162927be352820704061734311862506760fd44f742e18e2613142648b2b0b720ef41eb80cb07520b8437c4b0b891a1a0c1418a910d57017435582628f0b2be45758b0b0f0a223445588b7113a235c2778245160b2c3c581c4191046209453f89c916061c4a3c2caeb15f22cfc3c288d51172215444f888f160a22b23c2cb3f15d62be45918af915d62cfc3c28b46922b24543ff4785914e22cc12285ef161e1084411882514fe27244cc87130f9e11a4336888b09de1e125a4c6210d461a944a18b44967f234444c8aeb15f22cfc5a345cf8656173a5a3c6a30d4a17141e88b45821a14ca5a1c681053612ca5a0c1670b8d2cfe45384210c0e2ce459f8b3b08d12cfe39b8825161d2cf603484ef088d2cee1a78876967317ec45e4b3793562b8c59ac6f3104d2c2e58588d096672a1c598c1750b8d2c2e4598aeb1132091421f8af9161621241758285058626ac4118821104e1d843b586f3165f098c1528ae3061e03ac01d8113165b034c03687190e652c2e122842105d60b0c4d588231042209c4e487130ed61bcc234846b05460a94571831902c603340678b0a965716dc31887b310421ac2594c3f906d52c9e19f86070b892c962fd85e49647226c58d8846964317f42e24b1f885e0cec1944b1d95f22c3a58dc28d0ce21ffc4ae8b0e96330bcc17886fa962f0a343384097812e165258ac6e50e351aae16086aa9627129c4e94b11819e23da587c2eb0d692c361d0862496171b7c584c71f00fd2c1e300867e960b0a34122841909de19c440087ff1012258c3d989c716071f3c23487858f0e164a002c333000a1e123c3c31907b2111c222806306ee0efc3c34b01895e274a57fc2450f652bf657880d095f70a6c3404af98d2a1a6c456478786661df43c386dd0b760d5257bc25103492bd63d9882095e713b43514af18e6223aa577c42108d52bb634a869310b92bae5758aed114215444494aed8a82151c4484aeb9172227c29f88ac95d322d427988a895cf15fc561c58100690fb61f683f707392a56114822d02e5283e0cf85ec903f0794311481587e61882407c68f0d16218a209c3ed08252036346868b114920162db8a0e8ffb04cc07145838b060fec2c4802f026e195c2ee84828b0f00bc2c545838b0e00c42c147fb8d1e1a2443547f9826e024a3fbc45f021611623f9c08f04f51fb6346868f10b91f9e006816d04f1087e0b4821e8fab134431047d38c021a123e8c2510f8b094c00647bd885a0cec1db83288ee3051c1488310843f08040c241ff843e07fa00ec771003900163b880048e4b1dc4392402d8f8a00b238ec7c50e3917063f685c08dff1fb437f46e78fda1b9a372c7ed0dc91e663f687988dc71ff437147418ffa1d02390c7fd0e411c663fe87188f73203c3f347b7901e1ef23cac80f0f291d4640787508e2f203c38b474f901a1d3a3a2c80d0e891c4e40287128f67205454a4165902a05923bdc8150f711dae40a876a8e23207c388476f903e1eda023c77b008d1cf63bd876e8e5b1dec39647038fa21c0a39bc7d10f6519963fd86648e271fdc33247118fe61992386c7f90cc917063e985c08e171f542e041658e7a0592092c7370249011e38980468e071c44023402d8e1a00b237fc70b00590076381801c8dfb1bf400e46e78dfe0072002c6e700091b9637280048dc71b8c00247938d321e4a50ac43b1429176e2db85da954f09445534a8b853a2b0a519c60714651cfe1e48a8a8db716e42dd800502fa1b6c406873e83ff07fc11e4ae5849e2aa2571c147050e0c3a570c10d0a762b7e01182e292970da42f647f5902a1fd44a54add876a188256dc3b50c86188256cc3b507f91d86402876095af060c2e347e5902a1f9256ac62115a70f242e24ad183ba0ada382c70500592b3e1a78aac959b15b43624a2b869e28aa16bc50905ae1a7a565c0f904c51c0600e87c50e012b262a8842108d12b1e2798880958b260c3d646df8dbe00123c1c7c50f051e063fe87808b9f05d42e7477f901e1dfa0b7c16f02da0ada561c013095e03122e4c17f0b912b0631886b0957f079415b4abd858205d41304abb866e171255cc5770d912ade2198668955b2ab42e94ab58c121a12559c60d14652ac63068684955f10844404aad8cbe11b2555c33d0b891e1e40687869553066c13c4aa783420a02552c5f1069e19b4513846e81e7205c3e6850901e61a7a551c55b0d6925ce32e8972954314bc2968024953f14a42958024953b15142cb83d908d12a6e010802305b9) (ReplayFast.packedGroup 6 0x1a8c2e685ef09da299a042c08511a1022616180889637106444f4a258f4e286a12dc7d10cd10216042825b144a0a244284a25850a096a504c4330e16121c438c57500691c2e1b4803488870324272432f84321bea154c6711002258c197425f8ce21ffc4ae86b50a96153435988010ebe2cbc3b5896302ee0914154876b12c605ec0bb82450a0221c4504870111d61ecc31c863d04321c2c18a82a304be1122154c37d0552107422283150f650aa637286e30e6a1c24069821905510cbe382870911d61be4438832f0dc60df620f806312d90cbe20e832f0889096e161808504b62894543425b8976021412d8b1d0a9a152c2a382eb16361acc0ba853d0d4613b412282eb058602242218767101619c41be883c8887091417582c3011212ec597826300c60df441e867110021dac221437d86fa28963b3880b0ce223321bec2c305d6091425d8b2f04c6018c1be876d08870a9438382a286fb29fc3c789990ce2226c219808b090e12041a2849910f22894504844308060df40d8837a963b12ec58d8b0e87bb0f742c94b1b90461d840db8b2f048a209c37988210ed60bac161898f061a0a941518a8704c608d40ad8b48858f267c0e8425b848a12ec42882eb05860b1c33886b30d6a20042a6854b0ebe1dac5978263054a0a8c0318706810b096c1428b1d04b62c6c58782a10d4a1a8c54d852105ba1a94351852105821abc2a3853d0c5e0a845b4875f0ee62b8c0424b698d4a1a8c29082c10c5e0914150826300d2021641d808511312c6e5b482f316352da625d8b68963b296c12d8b1d0a96153417588230ec22cbc410876b048a12ec35282c104c60a9403180d30e62209c379830d046a23aa58ecb1d0976096c3588b69904620843b588270de62d3e3b08b2f048a0bac161830d150e098c15282a3046a08dc0bb8b4980c6034c3aac7330e6a1d540e886e3133f10741f2c5bd0e25096e12d8547108e0f94141868309361d4e143882887cb096c29e8547108e1a8c48785210a3e091415083e50c5e1abc1618085105202260348ae3133e098a042c4330936120423f8089010a038c27583f106460eec30bc00d03b6188a1f2c25b0d46243c0f8854d09760bac3a986b284b7091412d82eb05861ad44118821104e27243b586f3054a0a8c571821910520b1c1418b4f0d06126c42384190e2611a4235816307ca0c6430b42c7904e1bcc410876b10461d8416182eb09762a1c4c782c70ea5096e3588823139220843b5825b05e62d245a7c283048a0b0c14382a510520464341849b108e2d3620c846a9693096c58ec2f30d622c6e41386f3131f0b0c0a0830e84b7096c0f8890f0d450b1e163824503e60bac151475390461d8459788210ed6091417582c3054a0a8c543826300762c6a12dc6b1104a1f3c12d825d8a0a2d3212dc98f0d6212ec12d8283104a1f3c410876b10461d8412282eb05860a1c1528267105200ec06986830e6a12bc37387531085096e4c782830d6220843b58823139229fc122825d04b60bac14382a510521a0c24d88470832286c235887100822c224c7c6b110461d845978b1d131d2cbe12282c9165b01ac1314b1d90421dac4118761048a12ec17582c304c60a9415180631637056c069873315f31d040be4abd84c603b41524785813a1e1446747e1904e1bcc410876b10461d8412282eb05862cba3c2ca0511111c1e10c87068a6700ec59642e187e61cfa04ec2e1013a22dc4258533116a0a344b78af31142220c425828d08360914338880112c6111419586a5157a1732299c2e1013a220c450841b109622dc3c2853316ce20d403487e10eca1bc45798446914717ec2e247e1848a2d3a396c73d104d14ce141828b0d06126c41a409d85c21e1404e885511ae223c456841b09de14cc46a828d0ce220044b1875f088a263c19588de8a67223c277841b10aa09145b38841051601a43f0431b863a121a04ec24505c21e1457c884f013a0a3418d85410a9a152c44088ab0ce220043ff89630ebe257429988eb0e121cb43d9877f10e21114223831500c61b8c0ae8a0090e3141428086e08eff0a340dbc245036d1cb6440841d083e1b8c0bb8a0086372c6c427409d919e091457c831b163a15042a6854b110222a429988eb0e121c143bf872116ce20cc1458069013a1cb43f0c9fb0f521d9c5a8472d80d20a2c12285910a0a140437c82c702f609a43ae87650e221bc4395844913d60c54199409d8a9615342a0853d082e197c20e841f0dbe05dc1228465051601a4132872d0eca125c3958871001e0206040809c8a670bc4359862f0c7214ca396c67f090211fc2f786070bf601e41a288711146003c5a985d7013a1cb43f04a0982ee05ec504461791d6010436f45339692229218dc8210ef6208c12282a10636222c454841b09de150438984c50742185c4638b490d4a1a8c312810d040608a429981e707a224d218dcb590636229a599c41d083e1b723a9c50116650c6e5b488270de620843bd876b10461d8412282eb05860a1457182a5150e098c151830d0196033c0bb817b046a07443ab87530e3a1c0403684f108361314389831b0dc52da641386f310421dec3b588230fb61d8412282eb05860a1457182a3061a2a1c0d781a9100a2ce424d882f083613bc3c94b39967219fa4c7c98f150d2d9e24d89d296cb2d5c3d98b638852))) (q (ReplayFast.packedGroup 6 0xbac1618285061e0c341318a87054a0a8c0db8145046a00ec0bb806d0e2a1d3c36e8b5703a125be501869505d61ad429e854112dd280e5c0884385d61a545ac86b48ea710fc25d82eb0ea62db434a86b5135614f444e8b910d2a1ad42a689950d6612ec122828b05862dfc50187750ee61d843b5884304c62e141514b7b84a200323a9c2eb010a2e4c25d843f0d2a0a845b6851b085a1ad44d5853d16f6138c4f9845d08b22af4038806f063e0a6c071800d026204bc3a94b938a3612ec21f869516da280c35a80c90a7a27ca5c8cb5d107d2e3e25189b895f32be42714b8d8b9a2e2e10f8624971314140358a1a970f10ec5c1c2530cd1021636b80849703209c3798b7f85d62df61618ae296970b0c5a54b6d8d2a0a143f04b5194720032587c695161d2d3e007837e95f304cc274473b8dfe1cea565c1a30bd92b1e0ce8278957b03f40258072940709141618ae3054a1dac3b942c9848a0b224b7caeb16ba20ca383c24504c60a941518063023a1c1a428c33106a90b261648aca90970f1437047518ea20742424c2c30549211614788fb00d220043af8b50908709141648a028f830bac044c2450111172e14685ca859b0b340fa82a28f7f12944dc475384a209ea373c2c5028e0c3a08cc7bf100102164688119054202143fd86e70ea51efe4c18a468dcf0a14373479d8a062b1a373c119010a0a843fd86e70ea7212c42482eb0b811b9e4598119054202143fd82eb0b822dfc33888a90b821dfc373843f0ea62e0441947538b821d4c408895d13562d9c44847538b8210fc01446e7848a0b2c17585c11102140c52388110ed2257415186b30d6a265410c854d16d917062798541148e163e4e886b482330464468454b824615144754119823222ca197c2450596291c1e2895105ae03bc07c82a5062b098c3b0876c85af143c37387be808b25bc1314003878a0914165850f0f761f043df872f003a06dc0fa862b0eba1d9c153880b01a619bc0008003008a17cc2e0871082330c5425d8245010a0b2c15087fb05d60464422842d065e0a0c2a586b5104620843b089830ed6291c16b82a50546141c0fa86fd0e321d042c788510ea6129c341458f851e07d42c7806d169d163e000803b02fa099a2a5c2830a8e211c2a5897d10a1152e1478b7d10510cbe12282cb0efe0cbc35a882310421d844c1876b150e291c15181f302b6141c1bdcaf90df90cbe3bf8245059615342a5832f102e20443b0876912ba098c15282a30d6600ec383432f8a8e211c2a5854d0a7a1dfc12282cb148e13b4283858f065e19c4428848d15222d7c22c896500ba17bc1958345070e098c42187630f220dea197c24510021ffc3af876b12ba2a1c15186b303f60cba08cc2a10ff60a143bf8118805300a43bfc24505962af208cc4bb048a0b2c08c881710221d843b4895d04c60a9435a803b0a9a034c3998719170e01b208cc4bb005309141658a470a0e25445c186b51046208441287290ec21dac3e78263054a1b84373803b0efe1e7438d80290232044c0368597013e003c2024abd85ae205c40887610ed22af25c0cb81170f152c2a6824505962e0c40b88110ec21da44ae8263054a0a8c3598b8580be1c1a5c1c54b0a9a09141658a470a0e2544370870111d61fa45c186b3104620843b0876b0efe0a925c1c6390c592546122895097031f8435a4b7f848a0b2c40087ff13061d7c3b5895d148e0b5c15286b50a0e15343bf446f90321f3c2ca404388de11a4021807e96fb14f42a38b5d108d2dee24684a710612de630c81d096ef1c043f4862c96eb20bc533887e96e72a1c0db8b7182ee23da020c425008211aa5b5c33b08b11dfe12281b704c61b9c01d873501a5172e4b7877e862b02145b588b910aa0a142818a47102e26643b08a7f048a0b2c15087fb0ce22a1c59781b704c623540ba817700c601a44208b67113e1064511871306560c542e586dd0c0e1be4198887c96d7021415087fb05d62dac4594b6f848a205c40887610e261da415282a302c6186c0e8801b02f6034c031826696db091416586ff0e0a1cd45b68a470a16143437c8951836e07d44a8875c96db091440b88110ec21da44e582a496d7140c523881112ba1ad42a5854d0d660b2c12287690546086415288170ec229fc25d891d0dfe23ac39a80d300d6099c223815b16912da60358266969f099c0ad817c93970914597826300c6034a48ec41f12391c363ee870c932715644c947858ab2272c4dd455d851a091416588010ffe260c3af876b148e1dfc5438b2f04c60f140bb806308821be437e86e30e221cbc3a785bd01a6074415343dd8a960f7212fc067014103ae2a38b4c810b0214459409d850a0b0c1758695048a1d743b2875f0ed225743788773054a0a8c35986b5061e0c3408e821907ce03ac11b870511d61ba439c86f90e621f1c0a480d30aba01a42128a1b07821122042c245013a1e14042885311ae097c41f828b05d602225a4c41d083e1b7a12fc853050a1a5442984bb04be234c1758b67113a26ac4118821104e1dac379898f169d299e219849b16b5097e34a867110021d7c175825f140102163c2809d010a1a5434c88cb14ce23541508b490d4a181c35185c7040e243a5a4c43f0d4a2a6c351890f0406081c47c8b1d86861732533c69510aa196c146867110021d7c50081750b8e) (q (ReplayFast.packedGroup 6 0x2cb24cbc671132e0c3a1a5c559069611a25d9c6030d092ec616982c694eb0b4c034850304c61d943b086f1102e29d422347a780d21e9c4fe4baf8c6e1c12513c671144e11b25d6c51b175710b42304ba98a821a4c35a84c905ca032415c4951883601a44a84ba78e221ffa4c7c2e9131d2e9636686c09747159c3624ba183c6188a52dc69514b52e7e34489f68ec7051c1878775133223ea1ffc34f001e17bc03484190ec61d743b28791138e1bc4395838113f2111c4f583ff0a7a13b409e8b9d8b6219dc2d64b9b8a1623da5ccc60106d52e5e17f86c2972b1c444084b93827a16525c8c5b714e12e161f984e896cf04b40a94b4b89122d2a1b9c32507d60dca5b2c35106a623b24eac6a50d46171c08689d4967b106c59e4b19883201a43d38448962f0c741b94a698572080c15f4215842a057c0e749f585aa050c18849db825a05424cfc2f9056d108e370842292a30b2c27c87e984c6259c223476d8afe192c364442387c6048c475434788460d1c236475180be0924131474d88ba117c086874c8e7b170c1e946ab8aaa26ea30ac4230dbd172e24183f7137915761fc89bc87cb1554358432f8836132218ac04900e50bce001884e83e707cc15142c780d223ec10cc92d04c507ce0ad81f303a104760ae817c813b01e420c846b144e19c2001c09d0052047400141b781de0b5a08ec2f305d606dc256849f10762224145811c836f0c54142811d85961a54122832f102e20443b0876912ba252413181b705460a94359899502ee018c08e82190e1200b43718757058d0cbe1658695148e142c28689510e021fa43168695048a0bc43b0899f04c6018c5b942f18d2a1db441182f0862b0a1444482cb0d2a09142c68315102e20443b0876912ba252413181b705460a94359899502ee017401d811d04321c2401686e3170a1d5c45381d109860f9218ac88905961a54523832f0aa20c5444c42f385961a54122858d05d61ad4411882113061dac52382cd05460a9414280ef078a1c043f486fd0ec20b2c122894904c618b40bb803b0c321b8c5b2899f05ad000e04e802914d20b2c34a82450b1a23341468b170b9620043ff89830ebe1dac4ae8a4705920f1438087e90c5a000c178c2a30c2a1aca001c8011306291c34a83c50ebe0a34164876b05e60bc458c85550aba000a30dca470e7a206a04ec09d109d170614389f4813b170401489db013a233a0b1c3e9081d0276122858d0586058c256849f092620ec44488990efe154404e4163850a0b0c17586d10d2a09145bc88a70aaa155c2a888990d561d743af876912ba1dcc15182a50d660c342618219046e1c44475861b02c61d42355c6d1050a0b0c12286ab11121dfc5b3883a970b10b4288845c93b7170401489db119d1aae292842b0d55276e3688695048a0bac16182850d6a208c41387610fb61bcc5438263061a06bc0d489db095a127c5c249db93a619fc41d85fb00d222f44448805140a27bc46245c1909e17044ed4b85907601a44444b4b885611722e0c029119e1704534c8cd050a1a541758a690d6a208c413876116952de628a86a296df133426280cf019613dc47b49db93b60a1434a8245119a21dc17582c30bee19bc40087ff0ebe1dac4ae81b71402098c15282a3132a1acc0bb811d007603b410c802d0dfe23ac36f87570e6a07445ab80d293b71a5446688770bee29a22e0c695048a1634466828d05d60b0c4ed8b6f0cde20043ff880b0ebe1dac4ae86f304c60a9415189950d660c3c078811d043217025b7c8cd05d62dba4edc8cd051a0b0c1228b790cde20043af82630efe0174444849d13b52de64668b6f962e2334146880110161d7c5a5c6f316952da624e851116d12d2e5a588cc96db174c32f8468958f09445634b69885a26e20c4c5bb031217525a4c5bd0c5911be2378a46961b181c4b04029805223423f0c14700d91cee1a388f08e2b10b428d845c8b831cec0a44029805222ca2a6c16316f10c5612284ed097a2a44152805d062902163b082628053213c38a82cb010a1a54122802905d617042a68503148e20443b4895d054a1ad44ca86b3023a2d222a6cb0d0d2a170414287e10d6a26ac29e854c961b0b2c1228b0d05161a542e08b6c9693091440887690546086415288170ec200b437f88eb0eae1cd45b7841f1692034c0bb8b6896eb171c2e6860706852c36281877f11d323a4523477f851627d22a6cb75110114ce474826280531c541658695048a10fc58685410a9a0bac5c282850efe00a440b88110ec21da4131853305492e162a0843f0d2a0a2c5b6cb6d00512dfe215842d15d52db6145881b0de61b9a586c43f0d2a0bac2e08b6d0d6928f619f845e91e3108c2344843948e28f42c9475389e6291a044c28701111c5642780850e2a1d4a3c9c41908d11d5630089a48ea71d4c34a82451112229c4218541083613bc17582c310421dac3bd82a30f2613140e48b0d11891d4e25d875311e2208c41088270ed61bcc3aa47d3895e1f4a51dc08b093628ea533c4af0c02280e14d868493970a6c4b7c4af135d1d563b08695048a222417582c3050a263c1868263150e0a9415181b7046a00ec0bb8755139523c634a883b05d61ad44d5853d14ce22623a9c28b0ea51f0624b88f08ea71f0444447158ea610fc501896f1046208441387610de61dac34a8245114e) (ReplayFast.packedGroup 6 0x33be012834108b133b61f5836a9943068c17f8278975f192c4d5c64d0069268e5738435090d0c2e2b48ca0861318e45d74307833609f2182c5470d12140c184869f060a19c43ff880912ba1f3c18389aa860b151c182830b134626aa184c5030d12151c40b8811103226644ae87cf0ce226ac18485949203106c277896c8427084c272484b885a27cc109c4e301b624020fcc2d30d121dd440b8823176a0c3c4fb81f9042603d44254ceb88760032674c29b05320052673c48d12c92b4616c8ad099cb1b345664ce38c1a128c14c868493b716d44ed85aa99c31a6434b885c99bf0dcc0ca800c99bb0b04161892b10c1336e10181ea99b30bfc64d4a6d8c6229b44024cd79306255a66ac9a30d692ca62f38b290bd1334e1178cd18c96328a0f0c1e10069333e0b681eb00662a54666c5ed0bce17f41b54ccb8c9a1b0a664c1a1032a183a663c42b1131113e2e68341089e1bee48686a887470e8c37d4cc58d4a0b645504cc3857e04bc14046138c261332660c64b0d920fdc2f64cad81ca009409882d903b20ada4abc4bb0fda255a5d3c419174e19c248dc2971235147628e8519004925de215824f12ee15b4244808f01221b2423f83f9006a32b41148cbf857e32f607f80e499770a5c5854cb98afa00d265bc6c318be0a0265ac5af0b660f3c20747478e8e1c22630c27d0bd231842f34cb387ea32c621984eb0622138c657c10118f132b617d82b704521b22291c5230a4e0092655c913195332a446b868d115932a634486931155329e467868911a1079e31286210452079a652c64719470c0401a4ca18762009428b80d709c9327e0478280993b05fc54a4c9b8c9a1b2263cc12f18f132660818150992b04e464a4c978bfa179a64ac13109c9324e0ee862299230d7423f4c8f858a2f02646c61f09d5322e20785aa9913125c61b4c87892611fa642c1a30bcd320e10382b6990327445874c7f87960eea63ec4eb09c604040714c7b803e14ea63cc05101c531de44288af17b220da3cec79d110613e445043c787d20f1c20847a3828e1e8c4fd4c75832e09e25edc069050e2f6a639c15302aa040c00980c298e304241714c6f85320afc0b681a498db089c3114c6785fe319a635c57f18d3191c3604c678c921b0a632c22f0ca5318e11081c698c304d449f4c5f845a00d25b7c09109011fce53a88308f0f1a6c5b746518cbe1e1a001c1a700050b1e14782c685e71ab4179464f84a61fca29ac64f00661942298c531004214d25b7c41b16dd000e3568002859b1a3c1664b2b8d222caa4a8c24512a129d61438a74836b0a140da4b578d2e2d5a62ec3fb1029284e2db8a128d571a4c3554c5b8c8217b24cfc24f133d15360fa854c986f0fc461b4bf382d22fca1afc35f00692fae0288bea98af140c33a880112c6260c62b4c59830a173262bc69f0cb6111262ac6590d61314e2de8b7298a30cfc2304c4f8a06313659f8a2293d701744f54c4b864210ac1a14c4984aa19a2623c42b0cd1099602f8264988b093c17c82789887001c03941b3801e06cc5184c41853a1a124acc07917a50c46219895884230c3c188821104710a5614a806705aa196c4b64c3f801201ca61ec67b04f530ee0fc81fd06212f661438bd89873093c55b4c3786460db261ac49f18670a6455a4c31885a28da617c42b146d30b6210855113f130ae35a8c29823e11aa613c41914c10b5616a850d0d3d309628583310889308e2fd8a02984317fc2f44af784f62bdc13f4c1f8bfa179260ec4390cd1306e0fd8c1980d209a201ec3330dc600f42244993938e25744c949278876249a5d8c295176126d64da8bbe8f8f00743e34c17876e138a60ac5ff11c5304e190866898231ce40a44c0f88f219a24dfc28f058e01a44df4c0d850206ec13d4c0b827e0c3a08cc1190cd9302607082bc94e710645394c0781c213a2601c2b10d512f1e1ce8b17073d2db614c868096c71a2c4b1865b0a0611140358c0295fb09f45e3827a8faf1f5c4e38b6c884f109c5b149ff8d462a7c4cac2d90d49133626684c5023603bc57e459193fe1a7c2c8899684271acc4ca8115042623aa602c5e70bca0d6c0d0800c980707ec1e18b76970b10b45c289f28f330ea43cc8734980301543fc43738cce09e413e8135012501d61cf83730735013e027807497ff042403948f1872a27b2189c31311e12ff6086810105752fee34985510d612fe61e483b88ec70a543b14bf781fe038a5fac1ef04112fce10081e697e311b41f1846a97df12a458349d793ae1122474c8e912912fb63228ba097d704bc0494be98da212a433f4be7869e2f96210853f08d12f8e1b684869377024414045598ab226ea5eec42117b92f863188a7897bf0bd43644bdd8aa211aa5edc14701352f662818a750cc627ea5ebc2ef0df52f5634985510d692f4e210853f08d52f462818a22979f138c5e6c3fb0c412f2e323857b0d91045e1348247034e05f208ac115022e1ad25e4c08b092a266a5e3c22b03492f16345869e841f086c107415982c20564130420f841e0c3247bc32d11ed2f0e34587f4978313e4346869e977f106c27c8446836b0b3c0da41f7859e09840fb830c808f018c0234bbd8a06291a5ddc503173d2ee60f182be976f078c17d82be8b1f1a2427c85510b1e2e7a5bcc6d116f12ed6169830c96e305ec5b84b2d85a2)))) (q (q (ReplayFast.packedGroup 6 0x1c2c2f784b90bf618243038af51a6d365643482f311ad34de44488d11aea106469b4d7585e6216a238c899167611c257ac56319b512e64f2853d1ad61c2c181822b045e00cc6b882e50bde12e46c285ed1b1e34fc57a44b98e16279415a89131aea12e44674d75872a0e1c19b8d83090512e62b1853d1ad60c0c019873f122608841158d710b860b942f784b91b2a022c13e824309d203246ba4d95802e070401488670512365225cc56305ca17bc141827109720a5c4668d959b1619bc4cc81f889730a7c25c85ff137a120a6bcc34f169d27966b5870b060600cc39f82b51af121e646a88c710f2226c45f8be1069e27945094d9380ae0032385cd891ad615ec3854d6b80621cfc6b54849848a21226c8c7f11add2bd64458867118e226c45f8245083216dc57a8be09b1f223c43588cb113e230c46a8245051216dc5d34d8d85e621926c5c02910d521161228844976309145d84d89856a244c33484e509c6015c6c3c31f001936161c38d809b07023c0064d81863a0daa6bfc051012535f616f820885670acc3344d7b8af635e648984e29aef2fdc3544d719ae21a5434888629ae321ac34c88ca9adb31e407f86a89acb012c6b2480f901e21a434c88c89a6301440498d65018d0ad615a8d311ada00d411389a10b8635c26bac8cd0cda20043ff876b12ba1ad44e1886a9adb04e409889f29a630ad40058d310b8624c46b6803501be04e4273873f076207941a186230bfa195a6b6c255045635a60ef81729a930bf401a4a4d949a3522698c2b51ada0e4c1c38395065617bc2e185fd0c0e35a439f8c6d006a34c409c8c6d006a04c409a848509ca105c3338d170cae188c0b6813505ca09f436b82830d46350c6b98d6f1046266433a88cc9ae71fec34a88689adf34e435a4c6d845e31b26b4cd691ade04e401a89a1044e35c612881729adf139c06b80351342089c0b9866709c535266a488d69adb002c1a185c300420f246b4cd691ad704e409884e69ad3001c01a89a101c6089c274866702e5359607e80e2856b359415a4d678c12336a6b2c42d1471336e014886498ef09144e142b5856a00cc018800b0b8631dc1d583b507ea0fa41f98b7506860e541cb860b06060b9466d85ad131a358e09e8865119e0b146b149d793ae19b26b1c8cd109e0a4c4cb4cdb800e0b9454486a904a2336c0b9827704de35846adcd5b1111358606180c5020601da6afc867116a022441e4d5d8b6e17526adc8651166022441d4d599112106444c4d57910e16dc4424d5591121bbc41d4d53886611fa63bc2b5006600c463b83029aa335140148d4f90b6106442c41eb84a2002c1a18cc903d535361ca838708fd07ae0b9802303d531de2e182b5006600c4005800705ca17bc2bd8d4b09c6032407186670042007c07f80fb0d522dd41a18395072e0e1c1c985fd0b5a0ff4317864703d605cc0c3827704de031446788cd1a8e20043b5880f1002201c4b187dd18ee175433085b7152e0a944314d4b8af6139a6a4c6890d2223226a3c2890ce9350e46a88d7111e350c45c49c1918222bc45f8885060a225215ac25513820ad269cc8d11132151c45942b5856a0be400585ef0c0e17ec1a18d39079214f42ba8a831892105c69dc8991a6f234445e88c5167618c45c84b3b967622f2526c6890d16232a15ac2550b8629345c2833f056a33240b94a4d85f2095419585ef1a6e159469e8a4d1a8934de17c832b0bde34ec69c8395070e0e4c2fe8d411892105c69b8d45919e222446688b31a87140c5304d41950614d41fe4d399872170c17c825500160d0c69c83c91506139c29a82b50bbe05ca69bcd370b5534fe3f886b49a7b1b5c3514d3b9a760eac37d4d3b89ce0ab615686a89a73170c12a800b06860f241e684e707fa0ad41b785e102e534de1d58d358c0e1bec3694d3385b60092698c569025616b21c8c391079a0d0a697ccc7137134b609a812f057d34ae0638ab5003134a61698c56982f10e460b499d851e26720c5c18b1a4f18d42ea4d25885a2e1439f84e8808b118402e80449a4709343884d218c821b2268fc5ff13cd34762ff85e69623032c5884d1b95ce293a680c087053d33ee5c3800c86c70d8c2f1c5810afe178c35e86b9006a16042bf8d1b034634041288cfa9a03068c1408d0108fa283a68dc253006a068c64f49a3806a0bfc65b45e386c615fc2c085e312971b0c385c2ff0069178e1b1857f0b0226aa1b1c5e306c6346a2f1ccf90bc60bfc180870a8bc733e412986c90bc6327a1b1c3630d92326c6828aa71a0e268c006436385fe0c0435d894b0e1600341b182770bd9346e4d48d170d8932462458c909a33065c1404d1785fe328a68ac45f0fee01ca688c19704fd029e23080a708b118162cf8d1086b718141ad88e29a270a5c6854d118b3a1162687c5711749340e67c85811a050d8e01a8363134534361fb86c89a170c04684c08704fd341e1b3800c9a0b02445d74d0399f215fc01a4d019376327c5d78cfb99f600324ddc30113751e1e196878699ff0da467ec2f505ee00d267dc3670bd9097e2da856b081d050e0a1825e99f3023c21b848699ef1d0437e4cf58b020244180802f154e178c4d18487086e0032679c3b703cd252e0d080350c96252a678c10502a1335e36c86c48dcf13b4221423d858a1b9c66b8772838b071c0e282050479) (q (ReplayFast.packedGroup 6 0x170c05f8bcb0296188426d86c88297380c01a4111842e2634216843b0cce02fc2be8ccf001a1b246908df10866055c21684170d520b0405f832b0bde182c19e81db0c4a13844668111005e351c14487ff1012271c3e7861f010e04ec09e814b113200940f888b3153a21944448df905520b9c4cb461f9a8e2024395880112c60a7c57b80790c3e2d8443f8bdb10612d866a3880112c6355230fc88311261bbc41a42178b8602fc19585ef1bc200bc2be8ccf0c22096c20b8667085a10ec36286c9001a1b646fd83950726182c19e85ad047e076c0a6802503e2082416088cf119a2194336880113061a3c34f83c50c3d074615382a5042e074230fc8890c5a37e45b041db8c3e076c27380d7004937ee05f8df19a6e37c43124dd98d1e3762667c57d005e00c42e1873f09c6199c216843308761b2400686530bfa177c1a181730046333a6f0c0bf1c1610b46fd85671c1e3782708c03501b2379c0124e0f885a23cc3648e0d8c9200d26f0c5671bc137ee6fd80bf0db21b143618649124537ee705842d1a4a37ec3344e0b8b8602fc70585671c1a10ec3648e031c1e139c1fa80349c1f038c01080fb06860e541c985ac9c1b382c2b384e309ca34dc1ca83930b5a03ec57a4e0b817e096c219843b0bde335c29e857b119a3826006866d006a1ffc4e38417113211ac03c8e078cce38160ce82809c07199c54a89129c03224c281887e9bff34dc6fecdef006937ee02b8b7a9bf3275c07c8a609bef00d4507800c843308643374df58ad2378a6f9c503115d37c66e784e683c3038c0f083fb09cd37be31082290c4937b66b98a6e9bd7064c0b94dd1805e195c6e84de9805e195a6f3c64903ae188a6f2c0dd0019378e27385ad024e038a6bfc035032e09e414082971afd37863648ddb09c5377e2b189649bbb1b4c2d8812702a1376e1fa873e9b7f15a46df4dd985960a9a6ebc28304fd3756024800c9ba707843114dd181ae037430bc6170049373e09780dd050205b40064dcd89c6371c2744dcb84f200340ce80349b93349438a8dc7826635926e2c09304f5370e2ba85790c9e00d46e0cac7001936fe1ca83930b5536f6244899a9b770bac4314c57910e315c4584db9917a21dc44c8a2b11890ad645e8631118902fe05f8d9705690bc62b283fc856b0ad41e882f1017e170c6188b749b53355444c4da789d6040429d4b1583ba1892178c0bf1b2e0bc461880be95b315ec3238ad8932b15dc6a942f1856a02fc1e8832b0bde27b42fe82f1132a145c0128b151b1f31b40ee86230c4a35ae1da8656962b145427682e518722334144866f10021ffc4c1895d162a309c44f8b9f113926561958a37082e265262eca83001926566a2890f11e30b64438c6d70d491afe4ca890e85e30be405fc2b507a2170c05f8c6d0d7e35ac17846bf98ba09d2178c2f1017e0ad41e8832b0bde23c4438842d09aa133c4f68625070e182c48981db004a145c35f4871856a0bc405f8c6d1b4e14446c781390faa0fec438858a9b4f0ad447882f1017e31b4276832b0bde27b41c385fd0c1636946a98db29aeb35d444f4da589a218841fd865691e3114c4784d8f85e202fc15a8d8f08ae31b46d483029b3f284442d4d8f865617bc4f688f1070e182c35fc4ed1aa6363a178c0bf056a1afc1784d6b872e2dd235fc4d10d7e1882178c2b5017e0bc413ac43904e90bc605f8c6d056a096c26a8ca50c4109d600483b71b3d02fe15a84ed05ca0cac05f8da7063a0cec6d28d6b0bf6182413a8d670a2a0bc213ac4cf05ca158c13a849b1ab536de45c888f0f4621026b5cda51ae202fc29e82e50bde23346b5866c9b6b145c0124da59b4a02fa6d7c0330605369e15a80bf099e096a135c26b0cd126164c288cc817f0ad405f80090872369a178cd951b5a23446ba8a230f4229fc4ae8817148e0bc44314b15910e2c544474985930a353c5238dae9b671c2c46882f31a9d368e53f89991b4536c612282c69b5f2234613889c962b2f8444247639b56233205fc0bf072f10b412d40bf8b860ad41e882e50bde27b44788b75072e0e1c1c985fd0c1602fc3b185151aa62c526c7c70b0052353e42c8d4f14c12c566b88d8f162a35ba3b1cd5307a20cac6a885170ec600926d6c85905e6223a6d5c8cf0cda20044c18d5f948e21923b1c6d30b6604ac1818227044235f205fc3d116ea1d8c28a852109da0cac180815304b610ec03b82e5017e105c6b18d5f1115358e53088888ec70f445ba876304b613541728d1707fa1aec6b185b28ec70f44276832b0a76042c08388cd101e0b9405f87d10cd2105c530876310b20b144464da9947204d4098800d04a6016a6d3c31f1b3d1d8e336880113061a7c45b8763107d09d613a84829b4b15ec68b4da38cda222c511889a9b43223444e8c2711a5367e27581010262038a155c6a905b20b6c1558025079218926c4c33700190ad615a8c6d1b12317609c8c5d006912e669b83430046079a15ac2b51b3612e26cec03507e6301a6cdc24f122619a26cccc070019365e1278c1c980f10ec6034d7990ea213445d88971af220e2178cbe110c2091416582f09ad71ffc4ae86b511a134de1e4831f06852e0e336870b90ce0bcc46a44b99ad60ad438583030066244c39f84b90d5213a407f8af59706038a25cc2b5122612e419d89e59706003225cc9e50a7a) (ReplayFast.packedGroup 6 0xb0421d8343004201dc33380bf065617bc3078d3d055205540a982bf02e613740c381bb037a1b24063862f119a19b4400880712c61f744628d5d110a26fc41b4393885a00e419e86fb0b8600e405f85ef070e0e4c30589370876003421986670656136c33a89c107422a0c52688cd08aa19b429e874688ab139c6a080df1aa10e8619584330cea199c1d084e11ad20ae415f881f0582072452688cd056a19b440084550fca16dc30e44db8cce335c26d84dd15060ae40aa82be926f10ec006833d0cce170c01c80bf0bde35d469a85650ad2137449b80349a6b0e4c01c8d350b5535d633385670d9218bc6b48a8309ce036c01281d902e6061c46682890cde201c3ee88c51aba22f26b4c6671bb613846b1c1e5057d355601a81931aa50aa606f857d05511156463884d052611526a5c0df0ad2139a0aac2b103be0aa46a58cb8829710cc2e18d85029502362e186d30072301c04685ab02aa15946c2814b146d354e6b480348297052c6fb4d51806a077c0ce81729a9f18846f786569a9b12e404945878066161a6a1cdd515f92e8e4f6877f8042008c16e86a883c310b46e68d250e7e00c46b24039872e00e430385fb0b86320405f8b7513da07845d143ff87fe0b2c3bf4ba3879a181c69b89ed00422e8c3348ba30bf614d430384330876359c1b782f11a9a378c6fa8d429a9b19dc33e81551b95350e6e5861f05363002640cc8100721b2c50286a30d4a0f444878d29840e2dd2640c397065600e430389ed1a6e170c5ba8021174619a44328417190234a422288889a5329fc40b8a47119d3266700889c990300e405f8a5918af2224467850311652f3e6f988c09747199c2748af914ed29663678ba2807300e452c832b0bde233428d825b09da105c6b149ab8d8615f42bd89aa979b32045234b8390ce274652389d114b52d863fd869f058a2e7c43541198232353a52cc8cd007217bc2768daa941320044c181119abe233a01cc11100721aa4504839716c128fe219856309c5282630589d690ab215446a497584f20294140487985d6215a3a3c8010ffe258c4ae86b10e8e18c44608895110a2f4445747479192225c4588bd1110d115662b88c887fb1ad46dd86310c2d028e1fb836c811b1b4c2b184e70b5612546ee4039811a00e408880bf01460ff422a860f034e203c2f78879011e00340ab8251199209e414188d1056a23343368a6f100e1ffc3ee895d0d6636ec30b8123100a284c10d818f07c61d1a43cc7d11819115621980bf08aa023c5a8445592ea28221fec4330bde17f46a68dc3050614f446882b51bda2332051c111011a00e405f887914b217fc1fe83410145058e431880510c1028e46882b50bde2154216880f0cda1ffc4ae84550d6214f4051816309c50ff669b8343079a008446882b506de14d440785ef10aa28fc29e84e707fa31e42f78b1b09c614f401a8a6f032e375a58dc43b0c3d2a76028800c94b304444ebcd8d11a125d655381a3001a094c1404879822200e419585ef072a0e4c19f85fd0c16203c3698d510b5614f446882b50d62208c4cc8b8290ab219c17588788f8b10cc4ba467583d6350a30bc2eb10c1023601c80310e7e044405f808d085a2be225cc137097116860978486897304bc27341eb9636223a0aac56902aa139a046c0310e7e00bc2e1808d0c1607ac006843b15f102363e880310e7e00bc2e185ef097207ac00680dd011a139c13d853d0506233433a88d10ffe257426fcb0f10c912e6369832b0bde0e541c38dbf1aa215e46a9445594b621a46cf885e82ab049c2d840b581f629da051c6d3016a12842d5405b876a2f3a01cc05b007202fc1cb8adb1a6e12e46ff862504a22a9c6e7813709cd016e051803905be04442e180bf0bde183c0f0842d0682137c22a85a100b605540ebc3b5179905562c58035091e05540eb405b806200bc3e8812d026e04cc32b805b021e185a2d0c1e1085a27cc27183b5186e37442d084b7052e00d40cb827f00a200341288a951ba5168667c8b5089bf10b422e805d1b9a0ed461b84df13e614f42d084831b861c2e13686688b43233433687ff12ba16844348b0f11ad168614487fb0cda20043af85a11b2216d617588648b4321ac1628a5889bf37446b240a382221b4c01c80bf01460e5c56d8343097237fc1e68aa70ad204a42d840a382221b4c01c82df0b8602fc30781e1085a0d043e28a9d081e028c22a84a1016a168401a81d79bde137c087802503ae08ec10440b58da627cc2d880fb1bb9028e22e85b5193202d403780a304fe3324006403982220cac2f7839507260cfc2fe860b007200a46d68d950e160a24694885e80731b4c2d585690ac615946d68d950fa235d43858c270a160a2420c853d0cda20043ff875f138e2d3423489d71bf201e401c805d1aaa21ac16288549aab14f46f6862f0c42374c26d84df00b6003242ac86b118621541a88b72999f0b2416b41e19a6e0d0c25c86210c4a37bc010800703c200c432b4a9d8f8a15a46e884e48f8b0ed42b284e2842f1394274857b0e7d076e3348dd30f89046e15382a30236034a088c25b042e1a8c35480bf086610ec08881db17ee0aa429e857b0d7236146fb8a9c96c32a6c1a14a9d882e17bc7048867118e22fc34c85b7048a1ecc3d684170c3e01e423588988c3f00d4703800c85531b246ed84e683b7))) (q (ReplayFast.packedGroup 6 0x16c0eb84ed065617bc2f0805b070e00e418f81190a4210e404684eb18f20c6a08cc38700720c7418f81d7011a016c276811919620cac2f78984899f194c3644119870e00e418f8439011a13ac02d81d7066e0c74276832b0bde19d4473862f099e368408c8b8311a919d627584ed0656133c6d0811910a9133e0808c79090d0e1e2e181d7011a016c1e880bf0cea0e1c3038b7514b21b1469b84390d96369a1c3c0bf00b60e1c4878813011a0ff426c84ce9027199c26b8a68899f133c19b87fd811a13ac07087f1829619a2267c05b03ae0f446cb8342870f19d40eb808d00b60f4405f832b0bde1fc41ca8387066e265426787fd0a76036c0868bfd05721b243338c8c8ffb145c2588024899f13b426747f18cea075c046805b07a213b405f832b0bde34dc1a18439063a13ac08080250a762c543a384cf919a0a244668da10cde0b4c4008983178a133c44b4747959a169c4ca46758b86075c02d83d10cea365c5ba467580b619d4487851511e119d6046805b07a202fc33a802501b6043415c866704aa095c6c384ea8ceb02fc02d8747066e12c452681d709da0cac2f786748e8f075c02d84ed065617bc69b8b15149a19d661c88cd10263682267c8c7184e221a258cb1509b212c21fec4eb02c629a412b8d8683af10b40eb411184061892046c1110aee158c046805b099e1d1a088c08d00b614f405f811107fa243c28d86cb0d4a1b0c16c82030c5e320447c89ab0c0e17bc44c88c5117a356459d8b9087fb016c1e880bf011a044452c83fd0a76041c08584cf0656181c334824f14d9075e19d8a370071044602d81110a2a243c33a80090b0e146c290808d0a7a0cac2fd86090c0e369400c88d1056a075c6b886b110461e3c4e487db16ce01dc3f8829b017a01e454a47f18bde234415a8d5b1af2185c43c82eb1456216a0ebc05b0222075c487467580b6134c05f86748223023402d84cf02221d1e51b8d668ceb00e4258c163121229a2088c08d0bf6016c26884cf0a7a13b42b28d4f11a229341c98821130628dc088408d811a19d42bb80bf00b6134c258890f1382185428a853d1ae21d1c2ff8cda8e8f17bc466874711a119d602d83fd09da0cac2f785e1919a1784444461585b224ca258c3fd011a14f419585ef096218542bb85ef065618544688c390cea17fc6c6467591a229342f787f0896317bc195805b09da158c1fe8da1119a046402d83d10a2e00940ebc4d3017e075a0f3c4d30a3a075e1278a68811b0234005805b09a20f4419585ef11ce23e40eb8def0c5e26fc4e080350afa0ff425881e7003e080c438853a896315f429e84ed03ba243c33a8da10d121ac46d1882287fb0cec046416384aa076415f408d80b600e412784cf0cd1016e046800908720c7c0b1805b09c5058e35484e915f219a41578bf680b7023418f805b07fa02fc25881630872085c00487fd01f6296418f8dcd0aee0cac19b833b14db17bc2fd88cf0c120064536829b1a5602f433b80790d8618bc0f6881713921f6c43b8899159e22f254acd5908e129b646781ed102e29fc6d441ed98ae357a0b1c4b1011a0c7c02d83fd017e29b418f84390016002430485ef0bf62344407853d0726208c3ed853509d21ff400f81ed048208c40c382f302c529b64df8d66938315d42bc8034937f15942b4803487fb023418f843907fa138a49bc8c9116220e454b8dbb15c50ff6046831f0872002425883fd09d22be46bb47f1919a1d1e3f8839287fb02342f783fd0aee159c195833b0c290ff6046831f0962016c1fe85ff13ad0ff6407853d0bde234446687f107fa1ac230acd591a891786613889889b7068c11844b5883227e2258cd970119016e21c8af900b637f222ac255157d0e8612a8d6287270ad435843918d2229ba154c0df057d06fe12b8668837b23ac212861483770fdc1fd85ec82ab09546a9819f0069023601c808d146d052e12a800c811b10b4046843b0072181c69b8c5d011a10b42e18b75004210cc3038d370876199c05f814b0d4619dc33c86d100ee055425c827a82ab054c6958dc48297023421685c316ea0f340118021086617ec303836f1a6e00e405f85ef19d6052c29a8433082e055446281bb01be06f427341bb882e10cc45e88d1149a199c0dd81bd8a7a34ea0ddcd411aa6061c69c8a6c82ab199c6a582f11aa1052e2e18667029619e4171816f1889052e36286c30af62a5432940ab837e3112046c43b001a06ec1c98039085a02341ca8d37086612c46a583910b8610ec05f8a8302aa052c219842d0962159425a86d30b6202ac55341bb8876003401c85c3011a0e5421683911a6e10cc2588d4b085a34dc01c8a830379023621d800d03760e4c21685fd06860f340108d370b8600e405f832b15060554046842d082e0e820aac667055205540b78cc11aa50e4e21d800d00721aa421685fd06860f3469b85c30876199c05f8a8302aa34f46a5814b0aca139c15881730bc2177c17841558cce055415f817309ba177c36441bb8b8610ec1c981bb001a10b469b80391506352c1a183cd037b10cc1b785ef0c1e06f4178862f119a19b440387dd1b7106ee21681bb082e0cac1d0c5ef1a8906ee216839306860f34219836f1a6e170c21d8039037626346a5860f18ba14d4178800d037b199c6aa41bb887600341c985c3085a34dc01c8a830d52) (q (ReplayFast.packedGroup 6 0x12b450145b1858a22246ac8245117a234417982b50532296c3428823104212b43b08bc30b8220e207dc8470d9e0e1c340867f14b212b4141886511320c04360822f11fa0b1463283ef07ea222441d80fb09da2e4207dc5b101f6139a42dc87f10b6227c0428830971717142e38d37171502161758084908f233c432884711652c661438b3f1631211e444868f0a0627dc40b8a7f070e36fc6278da5082e10ec21c8db3001a171c142817f108d36fe347850313ee35144084db38d1e36ca6ddc5c70b8a34dc6dacdef17e6189262bcae318ad2a062e2832b1501315e1628c57117136ce47485cf15032a044fb4d879b0e17126d3c6691b4705ac2e3496f853a25ba042c2c5048a021262bc2eb010906de16681b7054922be4308885115e315c41b4085850e01a404281f89aa31064646cb0f15fe2082620c49b188131ae4208c57848a29d23f9c9f7102e1c4c20c87f2870f0e1c6a88da3140e35446d183870d961a9408c8c8c96fb1bcc5be46e7909e21941618285048a31aa047c08f15f90ffe36888b2870f22f44678d5102320ffc6d186070c120e5c4078865070e35441658245085a17bc44c884f10ee231414286e70cee116422f84ed00ba14ce29989f68dcf1b1436082e50c5e1b9c3ec8a2a87ff35443038da3070e182462b86cf1b2e0ffc4674c57919e35446d18607070e182462b4ca58d8a1b046338ca498af219444c88891ab2213c43b8c570586357c3478245050a205c3898a2514fe1d842dc806300d630945b94da59a56096a6d1cd510c12275a1ffc86511322224427887707fe20ea386c70d13890e1e21983871aa136860188de898d7226444487a7107529de2168511093e116249dc10114ed0e1e6be86770d8a35ec360838718d624ea6cfc28b163136762468d7c87ff09141ff4d97895a274a6c8c167001927361a789cc9afb10cc6be84809b0b10b4288849f007211626bec47f186e32ba6bdc6c10d8a32cc6324d519aa22332657c4e3195e13aa6bccc171bca13926bac1810b9935ae33687ff10ca351645e8d591a8a23126b4c3f507750b7635485cd040e0b726b3c51b0eb13596459888917b620ea1d9c2ff0d91038e01880090766038c2754d638d52139410380ff0049355628a898c9763024401a49c3976220ea373c24513061dac6af86e71385354e1fc83f5065200326a8c11910ca17bc2e68175125a19b26a5c031005e194a185c4d90616138a6a2c5b7071532ce1fc8cb29a83319466b4af589d6138c0808af49a6b00d4699c30119ad34ae60b80bf157d0e5e1cb8abf0b9a348e10088f8932b0d744ca4cf39ba638440064ceb8d8a08bc6514cdf8c8e2b72095c12b026a0312658c2fd179f003433ac43b0ce92a5e4428bcf152d323648782070b99320e1e584ea877f1a3c1df49f393e62eac0988d6497af31b43118bf30b9908fe12b823e87171a645eb423f89a608fa0dec009077505663af824505120b0c4c787b302b206f21c3c577026a04c41c384ea808b0b0c144824500890e1e1c58386918f207c0064759885a13946b284608473034c3ac823890af21ec46388568ef31de45f043c7878e10441f7862099030a3c4154aff8d2a2bfa63dc51f0d4530261618864852b143414a4bf7887210ec66f4bf5807e01b2599cb331a461b725ebc2450e212e4612287a69707075415b4ac18d222b0257bc24510b52b8e122885e959f10b422c4abf801633ca54bca4710c1215e5238856952b135458a467584ae19d24dfc689102e07e417689be94db061c13c484b8a3a212a4e0c9c115a234ca4e0c2b9056e036c0ee80248427243c10949bf85aa2f5a4d5c12701f703ec0a84985811e0d640064933917a2014462492d925a2802484c66f10021d7c5008864920b243c35448f1806215a454648e79ad6188a46fc08300191e7e2dc85d28717121c1c58480880f1d7c20343818dd21e7c1c0440791be25221dfc2cb048a0a8a1c0c37f07020efc20348d5856a1aca463c87b10da140c43948799b3a249a2f0c5e1057d21c60f78d7a90ab0ec46038c5c8963081c6c784b10d511afe35f86a28ffb095c604467581c2249c53482b909d6147426c810d079614ea2f0c0db01190d5e1ab800c80b7173410f805b030913662898db487fb320c0c24387986e121a11fca690a3907be1d9800c83af0ecc01a40bf804631ea046c20705c5016e10382ba807304642fd81d7011a02fc08c86c50072016c350851b121e34843648ddb0c96326c2e185fd0bfe27b411f800b04122fd201cc0bf023202340eb8d210d92376c32585dd1936016c276832b0bde07bc01c8cb1067626120f7c5fd041227b421681ee8637037c01a4209887207be01a80df09d5075e046805b017e075c216851d067600e40f784d907f907be0eb833b007210b43fe41d7823217fc2fe808d00b60f44276832b0bde34dc1a1800908720c7427581011b2e31e407187c51b65046604680bf02320c6c482805b063614540eb83870072023421c831d0232148418f84eb18f2121c304800901c600bc11f800b0062243c2e180bf0656353c0f78209058219a457b824305060a6c0148dad10b62c64415431b82320e1c01c831f0872075c046805b07a202fc18d8a591b4d0c6e02d83d1011a170c1c3803908720c7c08c860900160024275810101c60094018802f1a9e07bc11f8d7c8233) (ReplayFast.packedGroup 6 0x12d22fcc8b31392106446389c914fe1064335883b1b5234e44fe89f9062614042fc83330f061f8a501c5ef14052a2e00288890cd612d442b88cf116629fc5e8832b122d06264e58b18800b22cc4448a8b1392106446388890832272453f8a8b14e21f6c394883b1b52359469c884f13fa01ec4fc8313031214040024a8b8cd612d454587db1392093c17c89cb053609ec59d807915592a2e33584b5111222cc42b88cf14fe2f6441d4a718c1219ac25a8a0397c628da463cd3913f2230e4e58876915f15f417e86c4911f10ec51b485585ca093c56889c1183a243c42a48578d961afa3f9c2fd0e25189e313825701c22eda389c0df07421a1e017857d196208261db82088c4f19240f188c7076e189a332c24f04f631bc14046518d6218bc40f4617876e0794006460d8d1e1a5446b45a5921e139220ecdd3083912d606c88cc883b2e1c6f38abf001906de14b8d1081b322bc328841d10ca2de433086590ace15942b4858d0a7a12ec0db80d9006a230c460820b0c2e2f3435a850b0a1a20843b582cd077e1c043ab854c81b3159c2b285b701b2234417986090b8a34dc6a788c481b312ec29e858d0ace06dc16f8661096a2c3c17988230c1a1d8433285a50b3a036416185c1139620fa06cc2cb0b8a171c19e833702ea060c0bf8267004a003402e80d9021d199630684a905321a1a25ac89f0586181c4e58a02883b22bc32885670a7a1074442889510c23544461441d90ca19445bc841c883f1b44351441d915e19442b3853d048a163425d81b7096a227c44e8695179a0bac161850b0a1a2c3c41188210ec21c4c3b5841f083a110416682a304ce1bf40ad86e2896b1064122885705961a3c33287110f661cdc3ae8821096a1fcc64685c1139621023f9cb0f10f906de122888f111a0b0c34a8bcd05d62c3c1e288210ed606da328c8af0fe622f432888649007171c5f986228ca3194401485b70cbe200c3048dbb1189197e22188d08ca315f42bd865f0ca1210e63380348cbf1b2c2db803518ce2312328c8890a7a219444c88cf1166197c32c850313ee210c40b8a7f1392194423447f3917a219445788890a7a1fcc44c8419191a2342401c4af002618341f6858b026e04b454547f3915e22243f9853d16da226420c82451396233c3658afb0bde046459d8a71100618bc34c86c317ae23125b6c8af0fe6233c3658b6d18012bce57987a698032bcc3734bf9853a26ca5b6c299141a12cc3414a0d8c1a2db242bc89d1aa2235a3f9c8650a7a22243f988990d1e091434e84190e221ecc40887ad096a272c42b48b9806a094468b8e048fe71a3c122869d1172106464c87f3112522e6162868f048a1c4445c875d14192fde4108a5a972b0ba4424450580d614142234b4780d6111a4f7c6ad1add08f6150823c81cf001c073408f800e023a3c2c51b168d011e12480468e0f094c64f43e7940a27ba145c3e70e0d039e65680e683670a2c0d9435386a61e12047c253011d2e460978d30968f37244c5435792260d5a0f0c45703c12c6e21c8b1a831716dc0c549798d2625e2510c4ef144125de17c8976808f107c0234b2b93de2d1a463c649118d2c5e1228dd8959f12246ef427584ea305a512c68f18ed265e2158c909317146c56741278d5a35ca05ac127016911e623c8c00926f0c7c5fc48b9848a140c3478b95148d05061748141132d22be07d88cc8e5b01ac2828a248db715241e3c1410b290dce2a38ac084db2e9c40085b913061d7c4fb82d51402098c28581fb00c62dcc36d41ed8076074207dc38701f607b45bc83731b7610cc24b84810d0a09b455b437383da0dcc1c38dba86e703ec0f683871396171419e83c70b8a0cf44ea85c7066e2e1c6c88b7b0cd20dcc67482990cf6087c1ce862307f22c5a221c93710c907b61c38b9103da10cc24d848108fe22bc6be41ed917207b407d86d1070e234415a898b1ae21cb422188608e5b03ec0f686d111722cac468444380521cb45f184428e5b0bac52d872d10912f8e21d84390b8e05fc0064b2b90ca09146ac88c51a722caa5c8c98b01f62e4421984e509c635b42408c89090d2e4643281ed01f61b4445c898b070e2e1c014829917ee138c33482511b0d262e0f680fb121e1b4445c83870b8e060c66d4985892e12044c2847e926f0bac6ad48af86ba22ba0f6c1ed01f522e607d86cb03db0e1c0f6470b85860e2c3ae85c083db31ec4ea40fb81f60e1c0f684930d0a10cc3858480915f1bbc65748538bea214a0f6c1ed01f62f8c46788af0cf635f2457c8b901f60e1c33f849b17c607b41418433115e34ac33485c713162e4245cc0fb194a35ea457c8b9115e24dc42c8883105e221c16282eb028e1de25f1c0fb08660e1c24b848108fe0d6433485c700a62e460b5800c917322e44474b1990ee17d4427498b8866015c029898b17c524de457893710be315c41a49379172140c5b08817103629fc37989370c6227445ec882a9173235c4358c6b117107b646780fb070e2224342849b10ca0b140f68245102e2c643b08a0c96a32e1c5a84b19848a29d441d4a0d8b8220d242dc4251419211e1e885c48ddf1cfc2e240fb919e03ec43245b180d229fc3b086ef0b9e09a207dc2c501f60e1c42388fd10b616c45c388fd14060bcc14c8bf70d0a1a0433485a704a2305c0064a03848a223c58c884091fb))))) (q (q (q (ReplayFast.packedGroup 6 0x9540b381690bce1df415b408d879a001421982a9001608242f0836b05e212a40cb85c70b8a0604046838309b204142d643cd98920aa600285fb0412001448985e110fa0f32104c00505e208240cb8cfd0c2e0aa2104c0050bf60bc40cb80050cd6244c10481bf001919ae3d7866a90fb038443e892691e32b8454688ef80422b7a29dc0bf0a7607a408687fc85e30bc40028d9b0bf60014473cb4109ad231e46384e691af0fd41f88a18918f095428f890f121a230e0ec82bc90fb320c50a48578bf600123d7c357134224fc2f342f199fa0bc23bec22f0ca91cde1b288ee8ceb08a432a466b8c2e2fb401a45e18bd2179411686548553207c3228034833f179c0cf816d055200d21f4c5ed1bee05b4154439f85322b921abc5e918be1792178cc39000a17ec17886d50cea0fa426b839f16820d5a1f4c00505e21b541cf8b010cea17ec1f48c05005e185c32a439f800a17ec5a1894e81f70dac07d85c685e300142fd839f09ae196417885e08cb30fd41f885e48bc3249c27184391b22171a26bc5e707f217a21cfc005073e17ec26b890f0b8a204c19b85a9921619a22d1c4750d5115d639b84d78d52171423ac33d12190e7e00285fb073e0bc6178890e873f249c2e385c50efa360407dcd910bd103662738ad31519001600280d90ace0e7c07d42b3856613aa1cfc2f914b10bde1fa8c4909d603846a941b185321eba06cc00501b2158c23a40d98cd6036400281b10cb215d4254885509ae0bd417b82e50c0e168c52688d1002a23544118a7f006a102c1cf832b1b51168e1278c1d170e171c62e821f11cd15d625486d10a2a1a9c16d890d081a276a26bc005036212a430381970cb2215c00a867f09ae00cc5e385a90b46249c2f044d78cb200140d881970aea135c33a85650069135e0cb8575095228dc0498665163626ac26b84dd081616b22bac5690ae9215e00281b10952215235fc9e706af36241ab4659939606c22f0c65904aa077c2f082b68cbf095c4db46599b1217122f0c5c7043e17822fccbeb057d0fa633a8a3701262c6a0d8c66b01b20fa400281b10ad2159451b847919fa2c6a1f4c005036215a42b2829b006a28dc17a8ac7122506c61f482e5000a06c427681970bf2293432c88d511a11966410898313ee233a1f4c00503621364178c813146d06c62fc8a3703620014489843906de199c29a8cfd07d2036c27082f10812197c01243e989ce34dc1f483ab0cb2197e0c08b748cb300942e285cd173a05a408282bc836328dc2fc85350cb210e41b78927000a06c406d84e11222197c1788409004a0d0c6ba465f8cce372c30f829b17d506c63338927000a139c15f891303be05a40b680350cca171c0d883e9012602a45ce45f9800a065c2fc84d9152a2c546c78c49076e2f3a2fcc927182e197c2fc84e118b917e660b892709ce0ed42fc4115822a0c3a2fcccfd0bf1197e60b89270fe1196600281970ae9185e10480df0cea17e61d0800c841300bc01882088af30a7455a457581be00bc12782f70cca0afc53486750572021c26c8d4d0c2e23c401082e2832f1b4435f4005800a065c2bb8475987203ea221c08b053619645854411952e23021e6c71300190e6e1ce839b079a10421c7c6d50fc5065e2fc8005032e15d41c784431b150e3e24b843301160a6c4e78475071e120a2bac0050bf215d424d865e8aeb065c00c85f9000a197c23ac08b0536023e0478d60832f00140cb849710a9065e14c80050bf203ec2bc85751866126c23a80170c1200d40cb8c6304fd215614c8ab090a72c6445e47f383d20aea3f1c29913651f7e2758c7f09c91ebe12782f518e91eae35483d312191e7e3548783875e24323bec5c50d520ce4486473795ae243a389c31d0b891ade11181c68cbb022c4f14659934209f22fccc390009141620c87aa8963189c1b9c7f300690cce2be8cb083eb173401c85c68313189c0c482fd031b337c01a41898c4e2f2c3898034800b226445e88b30cd612d400281890c5e22240c688cf05a6140c20c89250a7a15ec2be8035145e189c41d88c513962f1459d87af102d06364448005031a234431d863d0a8e140c5cf8a2f102e206453f89c90f9e247407586db14a9063633584b5000a233c0c4c62f10ae234415a81890c42188c69b81dd03ca24620c4c8570c0e171c2e28337067a12c44868904800b0014459416594d207a2002c66b096a062442b8a71000a205c3e6888906660dd458c834f0832233c16985030d3e1b6c32c865d14e6271453a85450fb21f7c4b187370a0a30945e8891d143611b4196807f16c61c7c39186e10dbe1bfc0fa818d02c90cce0c48005102e222433584b506660b4c281869f0cba29d4461883a8667215c467418994e222240028823102e19ac25a818906e617e45088853066517e646b82d30a06093c5e2869f119619a46558a83076a138467e83a08313222400286b71046205c0c4877d11ae17e4420477d9422233a0c4c7e31422062235bc005104619ac25a837391a234e41b986b710aa23122fcc50314ea19744fb45f585ca2642199c54718aa29ca0d8c24f04f106264e5887a81430d443cf4005951600143c188b3111217e42fa8189139229fc14287610e5220ec6d48d651a7201a40a389fd00f60c4c280833301421df40d886dd048e28c23f1c9cb10f91e0e002866b1406) (q (ReplayFast.packedGroup 6 0x13945d6898b0eb203f40258073017600bc019892518be311205cc63302b1029e0c680a709da146c05c88cd1412236a05cc0a709a614742bd80b91262058a05cc05b0aee15ec1b880a709a22c7c2be823f0069029e216805b0ace02e40c680a702320cec69282750afa15ec36c81b684eb369c00641b780ae01444d140a78aee06342b3842d08b212dc053805b1246171430782ff036d02e60c685770ace02e43c284b704ea34942be8d77031a15dc2b380b90f0a12dc13a8d25085a015c3344275975601c416e40b980b602e408c82e106760d046928c0701b6009411dc00d038306042e340b984ea248c2168c49175615dc0c6856708b212dc03780b900e202ec02d857b06e215f417d800d06520ebc2e286d9004a183c36181830476317c0e042758ace104c2bb818d085a312413a82e10676366213ac42d1756116425b806f0f06003210bcd2118da328a02dc21700b609d42bb84530a2224ba229cd21085a23cc27289f3026200e43d742758c8215dc26c8add125200d202dc2170aee10b413a864b0c9a016c2d085a90dde17146578453090116a610b82750aee10b42ee8d05090d1686216866909c613946ed8a6500ae1d6468385a080b710b43348c4904ae003419d85c50bfe016a13ac2170b5215dc13a8911157210b42bb84e309ca24844f98131006a00e432c42758b5215dc0c68a890a3609d21cbc57700660da467c83968b5315dc2168dbd12e22b3c097836906ce24f44828931157109d6216857709ca138c26c892701be075c3f84217885a085c13a85110ace25c44798c171a4204c41b589a118b509d610b8713125e085c2d487131a4209d4320842d11e627cc1b580390bc91c4e10b842d0cd219042bd857d0faa1c4c53e836b1bee00e40268baa925f1904488c6c1031a244210bc42d0cd2085c3b1c5c506761f42377c6590ddd085e2d4818d0bde085c276851b0ec5085e01c842d0cd2085c2d4818d09ca015c4f987591756116436480d70bbe24bc2508072925f12dc05d8d0a924310b42718033005e1cfc3ac47ab8d9a281210bc2170e27171419d8712842f06342f7821709da146c2d48762842f15ec2be80350c9a15ec2be85a9085a19a43d5836b042e37da3d5c42d06762eac56583231b99085e0268057042d08fe17d823f001916a62d4818d085a1eac26c8c490bfe19a412b89210a361444544864b001a016e2168c49067600d417e80df00b52486216866904ae1364272887106351eae2bd857d006a10b43348257031a159c2be857b0552104c17d8ccb001a244419d86d90f071aa43c187aa9223146c36c45a9885a171419d85a88333066468e4905995e0eec3ef802118f11c4e2bd857d0e2522e633485fb1892095c45c48f1828a0c3a457c3230bc90636216818d147217ec478488f85fe332a1cbc39718f91a1e0cd81c4872f075c46b800c831b10b40c68577072e28e44c24397831a15dc2168a371b390636593818c84d72fac140418d84d61b2c467868704d610b45c38a390d96063445783968d0f10b451c826b0d9630c44078687111e19dc478cb8711731714457c33b0019223e169842d115e0b4c2168ab50d0a04644478829850e0a1441448af85060a64447832b03c211742768d5f102e1e3c429889910ee2cec41d8b4f109d223e22c845f09da0174299824510c91a1e135842d094e0a6c342811908b2117c0378a37070e15ec2be86bd09a20dc401a8b1f1b8106363138c490d0e06323fcc4a70af11ade0a98103020e1172343c0310d0d19f601a8c5f0d6d186e037845e856700e4342426b8566319c13588af05f22f2c01a426b885a0acc633826b0d8a2f2c65c426b98ce186c1c3826b0d01186e1808920856710b433e857b0d8a1b041fa82b30cfa15ec502842d0d820fd427184eb019213b436282e510ca233c30d8a248cfb19f43298cb90d8119f65cb822f0d8a15dc33e84a70ff201bc33f842d0cd22c042168371023211642688b1f14ca00323fcc67f085a00e422f467d885a00bc1178c5f170e1b142bb87f9117209fc006833b0b8a19f468a487d97fe0aea10bc42d042e2eaa3f9c57b134d1c4e1b583568cd7171c2e2818500460d0a2cdc19b05323184554453b8da219fa1e6c65906460d5a199c4eb09c60404071419f800a02340cf80310afa0bf406f88af1a422964365833304aa23c415c433381be0bf42be802f00620ccc21c84e511e202fc3f9419f800a17ec0cf42a9801600d41b5864d141d067e04683cd0af600140cf853b006a0bec154419f84aa00d4498864d033d14ee04683cd0af60014006871306ad0fa617d8cca879b0f34046800509b214ec2fd83e88a77001404684d9000e10ec0708927006a13ac32583b507562a1429d44d985f6326a1f4c00507d2239c01a43e9811a001400683650f5e326c01a43658c960d942f243cd811a0014367856714b2269c49742f18d12290435842a98552197a0cbc3f707f61792046c08d000a065c4478d9b001609543348ab709ba0bc40178139074219540cf8b9907d10e0e44c8d5908d10bc601a81df057e1ebc117860106d6283a15ec58b1a0e0d5a0b2c165057d0aa611282290bcd08262cd859d0cfd065e0468005037628dc0d0891282ab204c26c408d800a17ec6cd800511ce00142fd82a904aa0824002808d032e055401780df0caa0af40b685e6832f) (ReplayFast.packedGroup 6 0x351451440ad813a03f418d88bd008a222449282f90c5e0fe41f788db1002201c40489630fba1cac05685f30172050442740ad849e0be40228a2b1aba21dc0c38c45050201e40568d648637027405082f79946133a056c0ad01620e7401c8398840308040f441418bde028404e84cf0d920504276890f1446204c19582f68283249c35f40fd808a03f444488b31132233443288c51ab21a642e882c30512236c122872d028220043ff8ba7058e258c3af89c70b7a16fc41d82630616018c42786df16e61c7c3c4850100fe288c5f8885108d90c2e60a819b0552344c49e42a983363472126c24b166508ae3bf80ba81fb0274050892505f2093c325803501be24ac15f8165121a05a446383c90b99035649a82be8143028404e804519b20012050c09d03ae00cc017809d01aa028421982ff0766317c3838c7d0e7e093407e40a1814222620dfcc9b0c9a08ac0df8ccc81ab028461c8898814302740eb809d014209340198d4107650286232824d008a00bc019809d01420e1c25a82a9117a2194102866d0ce223ec05c85f3050620ec06a884e840b011410242a9805e00cc3248ad51ba6379c55f8cf31226169206ac0130cfa0eca050c8cd049a028445e80b90be60c2c42740a1813a2f7c31782a90c4e0a84126820b097619b440088071016258c3ee831b117a028445988c50a9215142db8d5d14562e2437f85d310ee1cd4233830b01aa011c5a9884e86370aa420c866d0ffe271c17d846b00f200bc0198b1b146d0c2e305857485530114444424d813a33620dfc0090bda10e41918c7c823717ec1ab409d9246027431386490afa15ec20e40f3858a20043ff89990ed6271c079862b0c521be408d87b308d2093412581be82371cbc331842510b6073408d405b90021ffc4c1841100b622c44318bbd1191016e40785b700b60aa428189f685530e2c42f42758d16261a0dfc3510db9027604e8045000a19342fd8c84813b01142bb809d04ea06fc25a42758aee02740228d59118a22f446d85b70ffe0e2c43281bf85f609d451b409d8c9a02740d18c96813b01142bb809d037e12d41568d6a840b35143ff41bf837e0aa448782050c9a3212102c64d007217fc2e68207043e081435286bd09b50abe43b8a93070506fe0df82a98db2223a11fcd810b8906fe04e857b0aee15f415489130c9a068c2f6836b064600246bb84e8813b15f42bd85770a7a011417d81bf18be22244668289049e0a0404e8898837f0bec13a81bf047d0ab605c88bc847f0bec36186d9055a09d411f42ad921e134c30a42758cce137449c423f8db208fc274866904aa1e7c006423f8db208ee33482af0d51079e37082e70a95058e0b184ea83b70bfc0ce82510501075e32483b2836f182c2e4418d85fe3462026c1090d51012e026800c808b01145b4804a8167102c1f885ad01660e62022c04b067e01140258c31164203f20b1c3f106461f7a0accd4b02b1029617d8b8280e717142e685ef02ea25a2022c073014a011428d84ed009623642f78daa814b011417c81e6808b012c19f842d008a248c0b1818d0db2012c19f82fb014a08a43614163885a012c19f8163008b011443241638afa15ec01a804b140a1af419f80a5044a2eac0b1825700920a020b1c42d009626e4252833f1756029e5ff86a8814b197c21684591756129455e887c80b723241c588688097012c05280a70a22305c4b8805b085a058c1c381b70616037411d41b7809610b4053851111e63834053842d014a14442718971009623cc1d88c1719e5058e05280a70096144421688f312e2189c18d415982621b22053c159014a012c02d8163070e06dc0538647006a02443e289bd0b8906de02d804b02c606dc1b8842d14721ef467d41b7814a012c02d842d11e60ed4199851906de105456c40a782c6029c0c680a51511029e02d80a5070e012c216851b014e28e46bc416380960294425816302b206dc3238372836f063402580a510962a240b1c51b11e905660c6805b014a012c31383870c9200bc54480a7885a146c6b383411ac6171a052c18d014a159c025857b0afa1b6442140a58a361a8c025857b0afa1ae431083b7085a076a025c0a700b610b4025851109c630dc56780a4817317c443b40a5831a233402587ab014a163402d843f0976231443b8865119e22f42f8866d100228243af86290c560a2466740a5885a0634053804b0a2225c427180df049e249417c83f51bb6317c13c8d7f05020a7c05284a108b5012e0258073831a2332025c04b0a3602e4232851d03e213b4053805b0d5a12ec0398d7d101e123c4c388c1116e21ec434883f0be20b0c1228289133a051c37682191012202c03287cf0de616644c783db08061f1c2b0414b85f21b1205cc04b0a3601cc02d84ed101e261c40788c1116e227443d88c910d216dc2f888db069e2004403880b0fba1bcc51585d70c6a02e2039c18d0096146c36c82f9014e1b12025c42d014e138c0c680730096376c544404b80b6029c02580fd870e1712025c073031a012c21680a709c6139406f803507ea2a22039c42d014e138c02d8073070e171418f825a8177009435482070b8d01ce053804b085a1394271892701be075c0a58c03055a0adc48683ab0069012e0c6804b0db210b405384e300661cfc017875905f61b12025c033085a029c271873f005e))) (q (ReplayFast.packedGroup 6 0x1eca098c963088a0f0c48e81310db909c600f853684db224c44e84f3112109960d08b2883d707ac01e80dd84ca037443f426581ba2aba126c831145a224a10bca6918e20ae2109c48d186508163488693114907c612a88c28147123421585cb12810126215845f1a2a012400489410146120a0f7c4a70862186a0f3c6d11b2d075e0458d60837f127c29d418986920d3447641638f3a22ac45b84ef1119055627787a282831b444ff413b89da13bc1ff86a28263091c31685bf0f65048630186808237180c2cd41178cb20eea082c13701e7161401e858a815b0374056844681bb106c20c889081b7229c4598bd3113102b63ce84ef11550276147824904c9016e1f783fb0b65011e2178431001901166918abe807b00f402d85670d9e1b0402280050fe633aa01ec03d19be011c02d8567007a1b0436286491945011e04e805b0d9a02b4022803d0ace085c02384b4815b12c401e409d807a016c2b3809d18d200f404e8c6701b5027601e8cdf008a016c366803d0ace062410b8047113221944678889117a0a2412282c50d1e09b4338404780b6159c0eb82171762016c2b3899b062212442d38c1706d900f6466805b0ace02740568047007a32cc3604047808e027406dc05b0ace0502056c09d00b6159c0a540a18c5218ac37e409d8142011c02d8567007a027406480dd015a218c06d8159006a32cc55c88db05ca20043b58a2481bb00f4050804701ba1a2c04e80c900b6159c079838702b200d46598ab917920b9408284910b4e005c51f83f1062209c413b81c510a619b4400876b10922192082c05b0ace26546be40f3813a036e02d85670276036c01a40dd807a011c056c09d01be037401a403d918a2264050803d008e0a2402d8045111221941628d590d3a203c2c686ad097619c440087ff0c5218ac4c1875f138e0b5437c870f015a0f5408b80f3117a16dc5e18351049903ce022888910ca192c15480f2815b0b140228d591112016c2b38ca30d92194c05680f3909e09141c5826300c6314a056c30b138500f646288990512041402d88bd0b6e01142c680a1015a0f5444484190d1600c402386ad097619c45d388010ffe258c4c189c705aa03cc43c887102ae09d4285862b0dfa1be43c0870f022e0d3c1a8803c822f0e0c51381210abd03ce27680f2820b02b4325805b0ace2492079c6711002260c1698bc4815b011c01a805b0ace0bf406f8a3702aa02b2050c0a1119d037602d856705f224941fa83f90e8e28fa06dc105025e03741888aa71a0d011e02d8567008e0bfc36240bf8c9a1b02050cd5500b5011e02388cc813b10cc02d856709ca058c2d3847e808f011c022805b0d9a2f2404e88cf1112270c432409d808e016c2b383b3045a08a45e480450d9a267c62282c10506233c44488c5107623ec40086290c56260c3af82950dfa1d0414f82c700d2045a023c045013a011c25a8865040a236a023c05b0ace0ecc116822905fe0274366824f133e311414082bf05820a0c03c80c901b60b8c0f888cd119e22640228889083219c45138801101622f40238351118a260c3458bc3178a0b541238b9a813b016c01780330ace13640df405b80b602740228005017e028456d80f2817f027402d8045000a067c2fd86ef023610cc33484e309d602fc49d411b808a016c00285fb0dde067c050813113962e1c602864b023602fc18086671226166c55384b909da1b9a08dc5fb06be24f408d413180b604c402280050bf60d9426b85c7170e3642098c04500b600142fd80a1006a02fc21c843b01f502fe022805b000a04c42fd86ef013a138c27580bf01ae211c0124131813a016c36586c5060204c4022805b000a027436589a7023504c6022805b013a1b2c3628005150a0c0449e40fd8ed6212206accf51375016e02d809d01aa03f40988cb3151104ee0188433072d04c661c805a81fb027402d80d5187210cc51c8031014203f44f48d0303dd03f604e805b01aa30e4219803107e22bd206ac0a1013a00d4699809d0142016c07e80d502620e1c0228dbb0b8a2adc19b87d08263027405080f301fb027402d80a1006a03f4082c433026a04c40b1831081fb028402d80351572194c6828cf506222a9c3838d0681ab10cc10981dd05b21ff447c8d4908aa003202dc04500b6035407e84b515b6016c06a809d008a03f425a80a101e503f602d8cdf013a028469a805b19be226402d809d01aa011405080f3070e03f42e38dbb170e17140ba8337067a275435d81e7020a17cc006817f109d041602280f3070e171c4448dbb0b8a0cf45c383371b220cac61384ed0d5202ec6b1803501ae04143338cfb027609e40bf8d0083cf2184144892d0ce103f604e80a101e60e1c40140f39946348206ac05b0142027406a82f91796185c01a40d580b6028404e82f9049e2f2c56889c1006a243c1d880df09cd02b627280d90cce00e406a816480b702b404e804500b6079c05c84b480b7011405680fd101e0c6c02d8c99130d016e46d80f3083203f40f380ad008a016a18dc8db015a011407981e7113a03f420c805a83cf02b418d40f3815a03f440780450976220c43f888d110e216418d88851aae261c283850905120b1433880f30c56079c2c8431b8142027436c89a70283328c36240fd815a027405cc2f919ad02b646688c5113203f402280ad10ca) (q (ReplayFast.packedGroup 6 0x17ec139405b80b60fbc0984273806209cc25881a1044210cc50b84d70bce11ec5538cff09a61df2139c667023500c601886d11076088413988ce8287050c27d891f0e4d09ce2158889086632a420b87a504bf13e445341519b2a36b40a8836d16c2205c53f89fa82a32104179882a8063124c3418299086a00c42428091084a097c083ccb5020e054212fc4930d060a0c110842b086610d433382730b5616bc20489ab19e20d0c35382b91b2a097c6d684f910660db627c88ad010a2172139c4930d060a0c110842b086610d433389ed04e605442d983cf027614e2139c4ed0a56040408682b904bf36542e6817511d22192018c36d07d600c40fe4221885610cc110827304be124c2b686c11a2e0fe4212425f886610ac110827304be0be428c442594f612121e5cb3d12ce170212fc4330856058c11082f904be205c18f88ce84e71b2c36786bb0d7a058c1398817119e249418fc7ed13ed0a3e34b88aa84e70be412fc76110ca0b0c44482450b8220ea110c437086a08842c0857f08f2187a110c42b0866199c36286c90d961b3c0b18221050226ec03c88cf11fe0a3a110c6c50856088421986cf0d96058c364866704be191c1fc827304f601e4467828f901a27dc40b87291ac909ce33d82730909097e21a866706da317c0488c3d090908862588667044210943b6825f193600d40d089ba84bf10dc21a84770b021ae46fb42218962088435d8d1706d22862110c9a91a2d084e12f85ae827710ac21a813b0da2107c35285291a522a7a09dc42b0866105c459883b114e2224468813b051d014e0e3816b0bf6014c00281110d9619dc3688221042612c421a8437063e34dc2e6821f096a188c1dc865700420f2c017822f01ca0e8416e431f886a12c45c68a831746312a110cc37171a1574310421388fe120c09b8583102a1622029c16b0bf612342158669009217ec19d80a300a62dea0b5c1c706e2171c1098b8b091a10ac334816b0096242c38a84d2842717142e3833b06720c7c28341c7842622241098411000a071c20d88a6838f18246208213082200140e3854b0442157c419454b838e18241b88c41106a08860348b3f0891071e30483711882071c21a87a90ece088441a8287166228c451b8ae28443084c2088005114e1824620883b0a961f8a0e3c1c7032a12c44f241c78c12310414c8ab3002e071c0e28221158e1c1c006455f967a20ea2a9c5411581152e20d84ef051e1b2c46844318d9610c2208cc15033618241b48a6b18820d8400b829908210e9642e8859167a20aa1d1c3a5074514663528a9b0a31152636181390d8105c60808bfd057205c40f4449799c2218c34d88a485fb125c30083610f820fec17e45458c06238a083ccb50042041c645453b9992171a298c5bb0f6605842eb452391a2219445388990aa22c3a26eca99060616b4018840e82231374088451d903e12c21b7c08306de003228cc6a3168a1a92288c4b1146d136e2b884da8a131b3c33f42078c821882088c6a50d460434012820702222dd2283c6251b6a087c48683510d5114063018c4089bb1a8c4a183d11719136e2b9803489b30a5c68444d38b8a171c6da821f09a324dc1fa8622899b001c50b8c0507f2195225cc4b10cd112d64838622896310dc21a800c891f0b4c60c446985ea2ee2229c0311b5d0d464598889033e14c43f186cb09da0d444688b5908a6106c24744539066114c0a3865b0b2a1f343e4872912ba2f6c35a80790be90d461a8829d09362ad21a8c19f0a621f8c35086cb09da2bac06e84691b6e12c4441888106a220ba258caeb1166123e3d1883a86a3051c2ca824f06a111a6127896f0c121714334832113d90f5e36d859301a20f5c3cc44678f4620c222dc255087a19a2229c8a10f4620ca218c9a9126210964d486c519962b0a193c327083b29341c94327849e10740028ca90d6a1ac432882e50c5e09ec041800d0cd20c9c310441d849e292420e8ca90d6a1944172800d010609ea20ecd8511f9018620d8bbf088a3094033806111ed104e2dc8b5488230714017867c881710c4217800d067e06da17ec48305fa11fa1ffc52319dd04a609485ac86af065c1ab43f189f222421edcd070bda0f6c4d043ed8bce135c32a43db82722a3a1e4c6950d36227c01e88908777229c44c883b1166233c29f814709e61a3437543b3893a26e2098c1310b550c6e250831a873b2f544a68bdc8027004c5ad808b123604b4639439b86ce1f4215ec4e315f2167c15e43998d62087435a43978c1623621c3c4210e190e0e01a857118d10dce35185c507a227521b8c4930a750dbe60985c486cb12341b08601149e0fb41cd43518f961f243bd895d17510c9659483250bd10d362a08b0e8667198412382490dc62d4c384863d0ba90ca634b87f4862f1eec1e286f91836143a092c4210aa213342348317075103f614481f8819f1acc59a8bb480f71a6c066813f05d2154c03e80fd0249017e1228421019e01ec02f87510e061d9218dc52508b90c4624e852513710c2e2508b6a85fb11f409b8356852b13bc147c5410f4509de1b08a350eaa0fbc2f04275982a0d9c0cd85ff09ae0aa4383800d04a22a9c64e8bb083fb16ac2d98131820e0542088c10d0b9a0f4418f8111004903de4c189630d1a106c5e0844503fa03dc1e186f9003a1fac12c81311692) (ReplayFast.packedGroup 6 0x3dc468811917f22c6442788891166226445384ef069e2f943d6896314460cc4196853f13921f343d887dd0a0a02b42c986db08020484088820482431dec20d832f098a14c401d86e316a61e5c38485d90c6a0ea208cc6cb015903de29f84ef08361a4c19784c504ba2b04587803b07ad031e61980f705360464468808d0106001445382210a82222427789cb10ee22f400c808f11320d3c6168505139201743e68b93018d046607b86cb13a503de08c80f70d9e274a07bc083139621dc0908899011a22f400288a7116603dc5f34121811a020c4e58c33011f022c14d8019011d0466468808d010600144538889119e13e420d89cb173e205c4e4829b02320b941758865049e09ec5858079113215442384119919e23440418889011a001445384f9173e20444ae80eb1396163c35a88990a7a04c45ad40eb919e1a3465380c3807a229a041c083094e030c44c842b0fee2c4c0908b5b05361a144e58b671476182400c40c381d623444e58877011a22f41a78465010607bc253829b0d0a17bc589811914ee229c2a8812b10461f6c50988c5018618246c6412b83ce234414d808d064e148a08cc8d1117a119443b88b30daa34e44c588a708421a4c5f389cd1a762724175882310ca28dc328842f001903ae589829b139621dc04688bd007a1b2c4a288a7119e22cc34680eb032d020e253829b0d0a2c4c4e58877011a22f409588990232229c0b588cf0d1a020c4a280eb1166065e4fb8ac517cd020e253829b0d0a02344e5812b1132046445384210c1217bc468855105e621941278083018634ea0b5c08d094e0a6c3428119114e170c45e89cb02562264589887704421b2c5f389c91046148c127844f0cd104ae04580a2824310ac3028b5a81ef02b43d640eb807a1b3c45384f31165031662282f90d9e1b1436185730ae2317a061c24f0536023452480c28107001c0418afc818700340f284b50c46195c67e8ac6811b031404680b5094e038c07b8d3902561e844e3895d11a22c3c432829b049e1f4c00c80c300f230c406d408d81c603dc0628d39116604ac4b187cb0f421dbc4e3895d11a2226404a88891ab203ac5338877161e0d2c432808d114e1a4c277832f07321b6c0208a54818b04ac53f81170da2233c0628889102e0b4c5e08121114d04ae07185fb018a048447e8899114e22242fd88b309de3132090c5fb022e03dc468808d1b1a0a7455a896f095a1b546dd8038818b129c61140c384f60314061812b00e2054a07bc0f7022f0a6c52940f79846045c33d8677024102b644488a7119e22cc279896301ee02b2090cc45049e0be40d1827b010e2ebc01a8d0d0bc9045e01e88a70d96233c36788b309e6038c44c853f10ca308c25784a71112291c40b881914fe27243e782af144503ee0b5803881c70a6c04580e30cce277c25840e38536126c5ad88e501f6193c07140fb893623941b48b5b0272110c49f825104a60f6a071cd0708fa2a9a053c361142e12c405340d79582284c29e834519cd02d6253829d1765029e17e89a480af12a400b40398072147c290890f014e001401e808d0bf617140e089130cd202d4489803d00ae0c7407185e080af244c08b800d00ae13aa05ac1970bc20c743e84039883e035c0538005007a03ec14d80b5147200e400c8b870242180c0cd8bb3001a151426b8323057902d605380d701f6078414d8005007a02343338439087600340d0827d04f2021c229836b0efa37da01cc0a7000a28e406b829b007a02345c380390d021a1405a84e3032e0af205ac77f037900e6053800514722e1c006866901ae03ec0f0829b007a023401c8737016a19dc35140b59ac2041427280b51721078614d8005093614040458019170e358207dc0a714ce001206cc2991765035e06b843b014e0014334805709d2139417088a281af029c002803d011a17ec11580a7000a17ec0f0825711ce029c00281e104ae17ec06b8da3156d035e05381e1000a095c2fd8d4d01f6036406b87af154d03ee0f080a7000a095c005828f0bf603ec01e858709990a3e00285fb147e1b445f780fa84af17ec006891309d22be427180ff06ae065c35283670da203ca0f0c03d014e00140f081bd0d52023454d41e1814e215a0dec1bd115e045a0dec3f50caa35a401783cc814f146c35481e11316129c12b8bad0a3610b46e68abd014e2a6c5c281bc83c3095c502851b03c2349438a867706821f0c07f80ba84af0a3c368851b056612342538343175a029c28d800704ad0d0e28d83428567146c21684590e2a349455e829b05650816102803d118a1a44468434386821bea12bc42d007a038412b8927170a161c2c58c9502c90a3e502819e840b0814147836d0685048614e8120817f1b144d380bf1a910db636585fb06e50a3e406828f11910d0e10284970d960142139ccc50d45014612782f902961b0c1fd8d4b0ca632dc114899f057e0b6c02880e4840b081446586971159075e0f284b4826304c425886670536075c32e80188443079c45941d7893610ac21b829b03ad04c62158221026210cc20b88d1114e20ec14a8888826304c445941938f3a26d44fb4151914e20ec4a8886482770afc65e82b6826300c42b5856f006a11e425886670262064c50e4131806215ac2b782210276088423c842b086610dc21a841702a233f430f40318062)))) (q (q (ReplayFast.packedGroup 6 0x13cc11e8299102e206440d88e90a660b9c427842b091a1e3c3e786f302ea05ec02e80650ee22c3422f81ad035e21dc1958a5106fe11bc2018422830b2194468829905e5012e246869d039612342158481039a0cfc19d83410146253c0c2845d009619a20c2c5fb041214dc36a801f15ce1ae42e3819903090736215848d090211643fb81cd041214dc0118918839b12342fd86070091072e21581cb08be1fdc61f8dd483970cec6c1400180da00040f641c18bda334414040978a7e025c5e941b380463162083c6c10d860bec57340c58052067c43240bf914e2cf40f7407d973e01ee12f888880c304c4334405f91fa124c2bc80190262365c33c808b13ba1202018c6cf1b2e1b3c0f080610ada017c28486070d9e00c41eb8c87020e0fac0fe4061817e226402f85090c0e21dc030807b118a08142c6803d0d9e017c4a785090c0e182403e803d114e233c12280c480fb09144538421178601f2062c05f0a1217bc36780670c5e0e1a05fc6cf00be2ce203dc6cf00be253c03d406180c2219203dc8bd0b6e2312033cd0f0a92252a030c6cf05f203140a586c3159a0a6c2b983e880bf017c05f86cf05fe0c0426d89a70069017e249805f095a20c424f887f007a2244254886f0382219405f82e50d5a07ac36781e1112e0f2457b8069058617043ae87650ed21dbc37888490546111c22484bd0982072c0e6878680bf1b3c3f180bf05fe136c36786c10c5e0c0401a83d503c208140e088650d5a124c24f81eb095212b401e88530496018402f882d10ea16dc122870a80bf20a420086610b6e16e44528839109a003c161807b00be367c03387a716a60f045b881b280c300f424f84a90382219436781e1040a02fc17f84db00c21b043178853049612b44148837048a0b0c5794401848a1c32125c88510da22046ab8245070d018636781e10382124c24f84a9095a16343f188650d5a07ac01e8889119e01f445e8877114e20ec03088c480fb214c45e88a7107621dc462807d109d070617c80bf892612b436781c1049602fc36186c51a960fa626d85710452093c2fc8cb684972194367824b055e22f2125c1c1118a16dc1f484a9007a229c24f86ad092607ac367824b048a0ca2125c8770ba21eb43ec89f90a7a1b1c3f1862f10a62712030c4f912c60ca4125862b00c10fa62498898855f332c15740bf8d9e02fc1f484da87b7180c4d6407d801e1f6403e43d78ade2dba08ac2ef02290f3e246829b00910f36338895f17f50f2e14b808b11c60e6c18343c78ab630aa097c3c7025e001a1e3ca9d025e002201fc03f0fc10f0e31d8954874b155c17786b487170b4c5e043838daa2c1a022cb51008a171a09ac1350125046e21580bd04b501be037811a8317173c074407d831601f2047c49b011d07860f081c08703360c05143778ec61714226866886db13cc1afc53f0dea2f9a03ec34f08421e343d6846d0a9e01f41c0435b9b6a07d21abc4ad18650d0e3038be886630d0c19882b38566125a1a1c869032e00f43f64331824e06f44354127824e2bb428a8695083e219c144851503ea1aa40ba82c112e50cb60c18a9e864f142c08cc3c302310af631e82bc85fb0bbc55142bd85da1aca159c03d1ae1004e14b8499002506f636681e103790abe26d86c4853b103c1f5856b12c90a3e24a8b5a85170ddc222425d8d961b0a0f3c1a102b3011c3344143965e0a2a047c0e3011d014601e805080cf019c0a14153808e079a09dc6ad083904ce099815881d30a1c24740e584a21972070c03d12ed03061278468817b10bc5b5406f86b61f42006c06f0019026e070800c80b30164006405580aa003201bc0370019002600480e4800f001c0724093800e024a044c9b5178101de1ae84990909016e258866700b609f40b6827b1a2e04ec25a8301086e00f417c80e905ca06540d0842b082e026c03b825d02a6022405e80c10932006212ec437086a364425880c70a75022601e849701120974454888b10ce22d441e82c3048a0f2a12ec829007a097433885b710021ffc388896315c60e2c1d24089910e22c441c808910c504ee333805b04f610dc17c827d0962076c5738d1705ca10d46c8842b00422c74063835d090a12646ad409b946604c202dc4b1086e199c01e809100b60be4622816d197e05ba02dc09b0856022c20b813b190220ac42c806912da10ac42c803d10ba022c23c809108e613e4277886910be016c68b8ce48277022c09d413d8652231209dc42b10762114444405b8d9a016c5d2409b88e610ac045828f08f2024403c8435086e199c20b883d111604ec04d8866827700f417c87e70275026e1438069007a22a4161824512a2098c46987650de21cac59e8447013622d4276813d0d9a16ba147c9af0261097645f8885106e33746d8886084af19bc2f9884e84a713bc1e34213883613dc1988a608207149c5a58103042508ae038852713b1088604183ba83df020c41d41e78cd60c842e241e198ce0c041c141c18d9e06f636286c30c92136a0cbc60d0ff621a20b5c17f1bd504ae20c89150ce1048620c89928233106452f867081ef00d4321835e818f12444f040ad88ca163429f80c31a7102361a0852d07a5020e0418889139621dc06384ad1166126c44c808d000a229c27788bd069e2f943d6896314460cc4196853f1392208c3e6877b0a0a) (q (ReplayFast.packedGroup 6 0x94409a4015867e26c45c7860700ea118c2058014830b061419d83ce830b10ac0c283ce846f15fc4cb4235804609c2111c2f904d624aa056c0ad1131088605b825a8413118c22f8aa11aea011a05bc047085606841924015816e00520c1c18312c1081631782a9056907f62058c5083eb18ac31486f883db0b4447841119656182408840d381a62fda09ac27d026a09e20e8c5f3117907360978482835317fc1e540e5852e03920cbc48b1479062e51b862f0a39060643f84ef112505ee1728d20829b00044b5412d8fa20cd40e6411d8856129c5ae8a3b025a1ada087cb270071041e2f8866c81df000414686728143005c34340018002009c468400193060b2c01e8001003b229c5e0888880031d7c4c1800101de0a2434782cb0d3e0b241e2894903f600743f5858d087e0b5c050862c81df034c46640a193061a3c165869f09fe02841e2876b0d1e0b2c12280ef023a1eca077c68f0b7e18ac0874001807a229c01e80d313061a3c165869f15d21a740b1828905960a844c189570d1e1a7c27f843f078a1dac3af82451292098c0ba81fb0e021bf43ab8719023a1ecc077815d080e171c195833f0bde21cc33788070f22043c00081d1001e041c588410f8ed62d5c30c810e823b12fc213815b162d041e18c8106821f2c4415340ef83f633dc08e40d3804e260c468803d006222cc3a988a6804f260c5cf876b05d6289407783c5077e0914166875f0d1e0b2c087803b0e021bf437c87430eae1c64397814d150e0a1c0368c8f0882034c013854d0f6505360ad800302f9043e1318267050a056c1bd41078bee0dfa07bc54304a501f612188e0809f002c0bd40459952067c0cb40398c0e00e402280a7000a07b2022c0c50072272c00a88d1040a07f400288cf1052213c41d8d8d1112229c46288bd019e01a420d84f905a601f42db8533102e09243b081a901d100e64e58829018a181c46880450072275c0cf88cf009e222408388a6809f037443f889110620b4c5e088170ec2062c10440459396031430381ed000a067c02282df03ea2c840278913043e06046da833d142e188c01284e109aa0e14322810f0706053407b41ed8c0e07b2104ca7f00d216c41f8844a83db171c0f685c483fb181c13b41ed843e0cf419b817a818b234406288890c0e0d0c0f08205007222cc0f680bf94fe02fa0f6c82316b21ac20f0c5c7043e17142688624818b2de4062409f828e0a4404f41bf8fa2311a0c8c047146d054651b824f1492011c0f2817b096a05420c2ca39070105ee311862507ea0ee20a8c8ef01b5041e16984f90aa20bc206dccfd056d02661ed89f104461a1a025c03902a218bc10281ef11a200f401888a71166012c46784f30132051c4fb8817103229fc3e78bd9111225fc0328a0b12490266317804b011300f4018822080971b2c33f825d05ca2a143408549006222cc01e88a703de020c025889901e60fdc17c826f053221942f588bd010a128c0f08876810b222427786e68097097417286cb0062020c0838b5f1ab500e601b88cf0072229c0f78151040a012c0df88b3028e1504044808505ca3352042c089006e233c0f78039114e054415a804b037e22cc04288650a82051c3178205185e16543e687cb13921dec127889901b61084564807909920d1455380c915960592044c1ef006e233c01c88a702a20ad402581bf1166021443282870a82051c46286370c72174410284ed09ea13c404481cb074a1ad43cd86f9005a0b941678749073e213c11b817b0ee21dd43bb874b0ec227243e7826900ba2a4444c8ac917ba165c04c840506f20642044c2b5011203644278083002a208c4e4872902a200dc467804b037e22cc27681ef028e061444c8365152227ac43b4185806e233c01c88a7056a18bc0fe40899046272401b88cf0072229c15a804b0c5e12340fe8898810b2e041a6404b806e233c01c88a71112106c0f7815100960dc40f6404b806e233c01c88a71112106c0f781511132154402581551165012e3688681053227fc6c64037806e22240f78069010a0b4c432819f0112229a01bc69d01061ab40a88037091a127c1dd86d5035a0614340403782a20ad43428185035a229c15081ef050e231431b8639010618bc1028b2514d60d140d085c500960c7444c80370842154456487ad13921dec30981f883fb2c941a28ac883db0a54459415182a217ec15a415191a20544317825d05f2219454286cb172e2b9c17280310072181c2fd81ef10ee22f445388b3113207865f38b7d0f6905462fd86070c5e233c15a88d103c200f403282b511a200c4459803d114e13cc0f78877117a051c1af88990c12213c02d8a39056a234401888b3007a229c27981ef10ee22f40a3835f11320a440418151009622220f0c08305f2249412786c30cf209ec23c8668839f18bc15441cd8cce1162067c285046a0bb431c80ce835305dc0bd828505421a7407581a909fa13fc5b886f9074e1d3c0e781cb1042209c3f286f30c3a0c241778c0a83970e94382830907c906a60bd8175050a0a84308869d01d627dc40b881110361f6c4cc895d0ede1bcc1d281cb13ea06a40d789330cde292c46641cb8746132c26280d10aaa2bc20d6cc31033d066655e8216830b061401e806583de21941228185006222cc53a8889028e0b4c34e80eb01060a0c45383bb12ae) (ReplayFast.packedGroup 6 0x20bc1618089140e2342025c0311112299c01880a3119e009c25d80dd002a219434d82450092012c36588d115d62c14233404b94ce00c45068015010a0122018c0310092009c00a8865010607bc16188990112234401e804b0775022634a82eb166d005e67180b5002e0a6430180988063016c0448b270061022602d85fb016e1b2c04440b786ee19fa051c027007200544328a4710321f3c024882f028e08242ca404b8d961f8a024c027116500c601388b3117a2264013887703de00f44538be70f621f740a3836d119e1b2c4298111118a012c515400f891a01240518079004e005443288b3109e07bc43b800f0e4e000446786cb0061015e0138019105100c60c2897c804f02dc0a08039017e03940138357105d009e0a0801510ca00c446880270ee6180c16282eb012a0a1c186823301b2015c50f40bf986a02de018805b91a200546c6405182d20802027c3fb07de16b201bc1dd056e0aec4858b1511f20c8c0e64015835a01440c8804f002a0be40188051049e039c11a805b006e028449581330202001a050c10d05c5016e22a81e5128d013e00a82f9140e016c027819100a1016e028824f02b2005417c824f006e016c14081db02de199407f8133000d016e00a8a0705f201441278053188a0a6c0cc805b1522024a02dcd4b026e2492029c16d035e05ba01bc01500620be4028824f154e06846238c451982041411c814b02d208f200ac051049e056401b88cf02820144127800b01ce016c334841716fe10ac0508015017e02dc0f284b500a6188a05fc2990ff201d205bc8531a75028652e822080c319441c9405b806e014412788cf0cd2059c22740378d3a01440a8803700b61a7446888a71166150409d84f30d26290a01bc03700b701442fd8a5d016e22e2029c0530cad01460288045808a233a028c051033e037434e8141114e22240f788b3015a0552029c2f50181014634e814100b6067c00c805103c2181c029405180c210c40284061821e018202dc05b038e016c34e814106a2067c3518c330cee093c06280a10cd2116c55d80548143016c34e814106a20284503819f017e1a8c61986770532093c09840c580b61a740a083510142281c0cf80bf0d4630cc33b81b10532093c25980c5026309ec15585c4818b093c05781c5032a0dba050c299033e229c127841103360e7c1838c4505ca01e4468839d018a21fa02dc8cf0072067c453868d03620a6412782d30142058c441869f102e272409888d105f2016c13d895910fd04c60d881310143028446741318d5a0e3a050c60918660a6447e84a9014200da05fc8a711a21a4c34e8141038e2bac1c98131111202fc41141318d3a050445940c58072233c21f80c4814f180405340c5849e17ec334859b018a04c422d815280a31b2c02840db8c4a188c1fa80da84bf069c2f9829f14da201212ec2490dc5039e29780e684a703fc00340cf819e0a3a0c1c60b0305092e006829e8473093c06d81af84960afa089c4db0db103061278229045a030415b824b050103c616182450512208c41088270ec226643b586f31402098c33782a310920c3c0fb830d035e03c41068113007608e208cc50b05120462081c4b1090d00860108489020504a609b8128832717c451540bb88ba11640388341017504fe1f8887e81cb00dc0a040d7921a034e354832d0b8d004e00980cf81ca12c202fc48b1a5d013e0f2845511de013a01bc045093e30cc02288bd0062234417988650d3a30c40a88037114e0b4c24f8689010620ec42788c51052033c02f80d70fb6034a06bc13f05de1de202fc689102e208c5cf805f09fe07d2069c7611392034c00a8899185a21da069c5b7109e10ac54889b900ba21dc429826314260f0c1a48332806f00c4468803705e6219461888a705a6127c2768527173e0bc440b88110a7a15443ed895d01062264462842b1282035c18a8a3d10a5017e1d286ab0e09011644480398072034c0f78095008900e606988a70072064c02f84f908360e2c40b8a7f13f620ea068c73101a1011645380390d3a10fc0c98031008a234427c841b0716205c4088a7f139225741d289fb09f2106c418882d0b1e0d2c5ee891d05da2952069c43f033e064c432803904a600c4468804b01a500e621f8193006212a442a8038839f192c3268d051a2e00d45538cf5096226ec1cd848683270b4c0c981cf041200f445388b30a062f0440c87cf145a07ba0e7c8b3032600f4453868d0836140c0e780610c0e2a02030c24f00c1016e14c805b146d073e4598193007a140c18f80bf102d064e459850311a2073c4538541179a106c34e843f008a064a0e7c8b311a2140c21f8005033e219401481cf13a1064e5cf82d310220bc44ae876f07320e9426284c907c223ac39880ed0325094e129800481db00ec07680d084a7067c1ad8d37114505060a088cf0062234443286d10fc60bca0a0c141119d09461d2839911d504e609c89a0802b128c00a409f82ce0692007c00f013d092e07f812e841302b445941f18412017422885cd0d5205d4160811d930219ba073c52d1542146c48680e703e1023e39087088033272c24d8c330032047404742218bf6088211ec6790b8d075e10f83fc821f071c08741358bf6166c4d68c150336093c1fc827f1b761df2088c3e7022103ce0eb84b0805f00cc01780f280eb))) (q (q (ReplayFast.packedGroup 6 0x3fc06f846082a7026406e80df0c0905462da88d0829724cc468414791a22f5444c414197f61ac42a0889281bf037c17080dc807b00f446840a599fa2a9a03dcaa100b201ec05281a4827f22642a884de827725e45ea8892827308dc052893115ce346c267401d803a1172091c12318510476349854114dd03262e285cd0bde05d408e403d92f2032401e413783c6240a087cdef150600d405180bf00a502c60588b151506043a09ac9e70145043e05980a3017b02c405e8052818b135c087409b867a10341e980c501ca093c15f80d5013600d40db819d048208c2099cd81067217843e885c30cd2028c0d08a190cea05ca087cc150bfe08fa028c1a10376002c3e888d7146e038c05a80510d520ac4486817308121cf205bc491016d040e5538102816f182c4f384b109062aec6c1402b805616dc1f183df1426176c30e821502be0b14175818f052206ac18640318cce12c40ef8e07158e022c0b58030816702cc05b8024808b1f440228d4280ef1264045810f00ee076c17b4131868a3052097c19b07d904a600f81258d461a94060890c822f17fc56b403d8d5a00f2089c0a1146d0156023844f0016059c0bf803100a9044606182f90cd2011c227805902ce05a43548281057e0b6c0438006821f12c45ad410580a6371c06f4101813228da03fc84f0bee21da03ac6cd055d015603a805504f901061ec842106aa1e243c587950e4a01fc02084c9098e1a5c1de83a881f716dc1078d2681cf16dc319895481cb17142e6860b043d020e1f98082800f12ec00340e3897610f2070c4bb0771037e27488a681bb1394453409b8136229a06cc521114d035606f88a68193146c45340c5875e229a060c51f114d02fe2b488a6817b159445340b98ac6229a05bc517114d02d628a88a68167144c45340b1876a229a057c3ab114d02ae1db88a6814f0ec445340a39226229a050c433114d026621688a681271a7407589f681231a4c092408f8d260942044c00b04c9021634881ca810712ac059407b849e088a039c29d082901be34983a480bf119402f4067894a08aa032c42f0615016e215819680b3095407340578d9a019a025ccbb0272012a029c4e3114d014627388a6808717c4083834f0ffe271c3eb80430c7618f4047404b81160a5c13e40498d2a1ad2002c00504bd0116002824a807b001469e4033800a3322017c0050da5007e00286d6803b001425b4019800a183a004c2f9049e007c140800902de267c495822500a219a42e6832100b1002612782f9003e0a04004816d044a0ac40b24009803e00bc004824f05f20a042ef81a300310026002801f049e0be40178c0d057e03fc160827b05060a04467803d0266183c0248009034a0164019822d196e249436c859d07660072017c24f05f20afc07f82c1003e09ec1418281119e00f4017818d0336065409982e30032002401a862f07f60fe402c8487008a060c00288cd0ce2201c3ee8877118a22f40c98898808b00f400e402f849e0be415f803d008a04cc024802e803b00740274045849e0be400f8aa7005f075c2e3401f85f2093c01e801f035e0ada00fc005049e00f417c8045003e08a45228225005e0ae41608c450506249429e81d500f2233c35680eb0db216742cf856d00960a5c10b88cd08f21d340f5867110021ffc4c189c70d3e11ac09f404b800a0a0c01e803111be02f4466801d8ce220044c1801c805f00f412782f9008a007c11489250096303c017404b808a00f40978101153a032412782f9003e0894622828304522914492853d119e229c35680eb0b3e15b405e81eb009e19c4400877b00f6132200fc16503d2007c097404585f2093c01e804b03be0112025cd2d0091011602584db124a0764127803d05f2014c6228057010e02a405880450069015e02584db03fe24940b481d9049e00f417c8053188a0a0c467805b1a96015c070809280b70014127803d05f2014c622829f00162ebc32580d5184217fc111836b038602841c4838d0251015e00280eb119a19c44008983007a01ec4fb404b800a233c02580b8809f0014466404b800a093c01e82f900a631141418079114e03ac29e8ae70096226c57489f7102e2724577404b807a229c07586710ffe271c577826d130d012615b8253057d011602780a102e2001c4954039811600c6002829e804f06e40554019800a1b0c08986c8802f1ba43f74015962a0092007c05d0d52115c0394005801e10fc0248031004e006402b8005114e13bc20d8015002e2192013c031001e00e40e388ce803300c407184111052003c05380490072233c00a88650bf603ec453841b09de005e0f782c300d209143f4400f801e005445e8889002e275c0188015007a178c0e78ce712822a141b483670122233c01a87d100ca3282007c5d1111200c42468027002a21946198019164e003c0144031810600c4013801510ca012c00288a70d360914024804511a22bac0448b0f09de20943e78b0304990116018804b00b61f8c365804480b7012400288a7002a0212025c031111200c4025806f0132016c1ed80d90336180c14d813509ae02bc043867c813300e446786cb022d01be0258031004e12cc06c8027096600e44678a6300b5012e02588a7007a01bc02d408990fe20bc1618088809712ec00a8865006201240138a67009613b427781630302) (ReplayFast.packedGroup 6 0x1401f800b0006182c00380310b8e02dc0698db506b20d7454d80e0800f0144468888902a20ad415986b31042231443288bd0b6e03c420d8afe800b00fc005800500ba01946d0800718da28dc0798656800f01240268491000e1aa422a8a9f0a5612c401b4007921a0b6c19e81b3000e0e82002c289002200fc005824f00a6234415a824f118a213c45e85f304ae201c3ff87dd12ba052c53c818705ca00ec0024011807e002c089824f00a60dd4001828911a2231445e89531112106c34981a708ca2b0415e808500de1aac29e86ff0dee033c3918011107619c4034880110120ca439582490101014e2fe8361142e12e201fc04f0512013c01f88d08093182c55580d6807f00fc024815100b1012601f81270006014c160888910ca054433880f11002012452d875f0ed6050a01fc03f00160134032862f079a226201fc05510ca19c43ff895d007e296a02ac00b118a226434886710ffe25744e380550aa22fec56483930c5e0d1460f4055918a1a4400580b500aa14d446a82e500a60b64486840d067a026c05783d280db000c44440659926188c54f85a301c9017600585fd1642171c19e8337121a035c485821f01b501664a9814680ab014c23a8b208077093c04580c719fa0a02005c00b009d00e652b81b28017002c4684031817202d4050803b01ba28e433480ab1b25002e0058003006221946dd85ef0cda20043ff875f12ba296c31786211a6e2c8c2e640318006002c02a82e5049e0a2433887ff12ba01640268bfb113228dc01c80f3096200c432b881e80b30b941278ad1153e2224317881f17421aa431082c1121a34dc0648ad503660eb42e68069037200d426c883a80ab002c1448671009a1ffc349895d0d66062c0a3404d816202d4029810f014e243200bc0170c7d002e005804c80a702d435440518bfe0aa413a822f025d00fe01f82b4809b013c0a888d10566013403f8205103a1aca026c15111a2013c159866d0ffe257435988d5007f18bc1548d8c8017002c0274039897209d40d08039154d00ee05c80b50142014a006c0190b89002e0058003001a003c03f82ad1a3e1442007c8d11112106c43b82890ce21ffc4ae806f100e1f7440088c50d22003c45e89330652284c15e816104920622007c24f0d2228dc25c8d1f0342003c2f6862f0d660e44172853d020600e601c8278801f0da423d80a4801b02e405a80a104760372005c04f11a2000c005807f055a003444c888905121544098812a801b002c03f85ef026a28da005c0030cda201c3ee800d00160ad46dc400d8cda1ffc400875f11120a244ae8693138e21dc44c814705fa084c0908bfb0aa20bb4102808f0e761c24427803d036a0032005c00b0d222312005c66d016a1ffc4e3895d000621dc44c888905120bf40908a370146002c0ab8089034201443548cfd199a0b044868aa70caa04cc03c820b01920d1c47580630dbd003659686e08007013c144800f00060cfc2e6891702ea2422001c05d001a000c007828910ca0914161867110021ffc3af876b138e09840ba85cd11ba0d0401d81bf009900ee061869b0c82081c31180e103920fcc0bd82a2801b0034001800f007622cc15980c3051210fc45e8865118a21dc2f88107048a0b0c2db82191002201c40584130f6601943af87dd0de610a417482e71402039c475802d0e2e1b7c3ad803f02f205dc108404d90ee01c444c403b800601740268669001e0a2433888010ebe096c19d8c0900f9003e001828904e6016419f8a5d001e04dc01d85cd072e039447f86bb013e093c661400f80b20cfc144800f0cce10ac48b81f1094a0152007c00300b20e5c52e8273051201b455086a1001e093c088807a801f016c09c8243001d01b652e833f0d5226e423082db094a01166218c3f008900ee40f8c93008e2a8401d405980da28dc023844f00b205fc3548019121a0d042e2407181862f9c45e406d80ba000c51b804d808e331c46d87ff138e013202ec00d116500f6123825c80771aa4160890d0682118402e80c880070034144843f11a2007c1f382730566219417582450586000c459803d10462084413876113321dac3798a0104c607dc47d8849054607b40ad817d00761d0c38e806c80cf1a6c0668b9480cb0b0c122869b0ebe1dac20987b31402098c42482a30852130c06584bf02b61bb4372871b17e900fe0a2803e809b002c3e880c317ca2f4c1a2807903b606840e0400d8a4a263400685250912046a019c5ef13ce01fa006c525001a12740968033008e0cfc2318d75009a019c16e8025089e10340b3808d12ea020c67e404d801a1274292833f08c600cc023804d188500ce188800d809e00343338099008e00cc03288d1027e208c4cc8071052e06540bf827d04f205cc0438453044e00d2032c033001a331c29280a900e21ffc4ae806511a102a6023817f089d01c603f8d4680cb02642a886930942011c005866700c22f545fd81e705ca18bc2f68aa704f2333467683f7015216b2019c00d013204143338054801b149451b80df0942019418d80bb08b21f4400680710b860d0401983ff02e6074c4ba8303029e137206fca3701be041646888db0ffe257409f40df81be149451b83e7020a02ac12d40df946e149412d833b05ba118406f8abd02a61a9a082c10500a6167c22e41098d360cc206fc0990212)) (q (ReplayFast.packedGroup 6 0x1c0008289000a174444c801710ed001e00980090001000e14488d1000600ca000c0c311a2000400582d30512222444c867102320c1401e88010ffe202c4cc850d0ebe257402086f303f2007c4df82ed000d0006005800514ba0004016807e8017028451b82890065000614481010cde20040008864800b013c013800b000a030c004c0091111002e01380050512000c432802500020e5c400800a8007093c00182f90186292451b8047103e11541d08647007603fc0708014800b0014027400b855a19ba002c8d1004e0a240068005001e163445e88891ab222640188671064e00f440087ff10162664286875f12ba1bcc4df8049009a001e61d81fb0e0a03a460840058ce20b4c0068889117a003c2c68801100e1ffc40589830ebe1f9400087dd12ba1bcc01b838b01262194026801f0016142c41d800701d20c5c01781fb0e8a1d3c382800516ed0036013843f001e16340068019051222f444c884f04ae00ac2f98631072215440084019801a0a2421f800f0b1a0e5c156866f1002201c3ee88bd1132006c43b863103250036144800f005210ac244801d001a00d415680210cde0ffc4008023130601cc00c401d8856003c244828900520e5c15680210cde0ffc40087ff0046260c4ae8073008600664ed84ed0125003e027828911a219c401388011306012c468803f004e0a2433887ff12ba226401c82e5001e0074459854709be014c01e824f008e075c02884ed0b8e118422e83950031007601f88d1004e003c4598899051219c43ff895d00720b942a384df00a600f4127804700a213b40fe801c807f01144688027051200fc33840458026009a01ac05f00b6042c0224013851205346178864801f2344009802700ae0254468800f051219c44008983116600d4049401380260a24468800d004e213c0e882890cde00fe400898300950036006803f004d00365ae897b07ee26f4006403f80be13b446c85ef05a600fa009c09511a2004c02a8397004e015e44c88b3060a222202ac8d1001f0ab445e820910ee003c44c40138512234400982ad0cde20043ff898312ba010c013804b91662eec444404396ba25ec29e83f709be093c025403589da13cc04c87be80670534432402d8bfe066c06240078c5e0ad440f8ba10146188c00381dd0165001e00380bd0069009645e8865109e17cc077400f801e010a00bc671007a1ffc27f8017004a07d2008c2d31002201c3ff880b13061d7c3ee895d0de6024c3158033009a01241e2802d05ae1d6c07c80f504c6084412382490be60042015c01b1001002627c803c800b0014015400380060022029c00500c101460018198809b001415e4049800a0bf2020c005024100fe0028988807b00144c3403b800623ba01cc00513dd00de00282d4806700142ac4031800a0d4a017c0050d6100a6001802e804f000c467401b800a260c04983c500021dec3af87ff101626644ae89c70de603f42ac82fd057a23ac38287950f6e1ee439c862d003630ec0fd850f029202740484017800a271c4ae84210aa22fec4c983c70732005a012c9c712ba1084012812317a900964ae802506122fea012c005138e25742108bd517f60f1c1a5821d002d007e00281148023284c4028be104362d92007c0050ab634fc08f8aa4801702e4050828e800b03ac001c04f000a0a24005867110021d7c4b1801f018601b420d8b3d09de1114195800f0c2217340ba8a010006093c432400f800a0a243388801018601b420d800f003e04f445e400f800a0a2400586711002258c00f80c30486198c122806d167a13bc222832b001e000e00280c300062194462883b05f219a42e681370b8a009c04f81d70502022c071400f800a002c0618289003e19c440088070fba20243e7806d1202096407b896309de2cf41238249048a198440586f3001e14f430888bd10ca20ec056892500ee18bc156887712b603ec0c4400b916600140de806d000a030c20d86cd13fe219412286a50582042400f82890ce20b1c40087ff12c61d7c3b587b3138e002c130826300ce0574031801105ca0b9c67286c50a7a009445d889716ca1e4a012c5b70b7a225436f8b091699007e002836301860a24338880112c601b420d88090f9e1ffc4e3877b0ba2007c07b80251131007e459801f000900463b582a5019a0a8c3af867110161bcc187830d0292083439c874f0dba2d5c008402589de1114223853f17ca2f4c510809706260a2c020401f80ae334c03a400f8ef61a5c20d84c5001e0e9c01e8732801f106c4b1877b088e03b41974005809e001400f800f004a18bc1b985ef051219bc3ff895d11a222cc08e8a5b0051009635186a5021a188c310820312860092014c12510c9003e02788db0ffe257400288d1001e0ad400f8a5b0052231445e88650aa60492014c0051165003e0078005003e2344459815110ca00c40148823133223ec338883b052606a4427402992f21a8c06080d9004a045c0144031801e001440e88d10412137a007c005003e000c01886a3024a1a9448683d100722c84019800e80630a84002801f11a201b4018869308361a8c27682890ce225b440087ff10121dec4ae87cf028204ec45986af06fa01ac17783dd011e03441974031800a04a2008c245058607cc500400b883613ec5a3400781aa02fc06e4005809e001c00289d6800f) (ReplayFast.packedGroup 0 0x27802700020024001800514ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312926 : (runProg 6 (evenMask 217) (s2312926,get4 s2312926 0) p2312926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h26 h32 h44 h54 h56 h58 h59 h64 h90 h91 h113 h114 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2312926 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),Z2016,Z2681⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z4114,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R (R u91 Z1374 91) u123 123),(R Z2219 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z668 70),(R u91 Z1579 91),Z2340,Z3378⟩,⟨(R u114 Z878 114),(R Z1824 u44 44),Z2427,Z3635⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3882,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u57 Z2076 57),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R Z553 u44 44),Z4132,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1428,Z2262,Z3200⟩,⟨(R u7 Z704 7),(R u65 Z1675 65),Z2365,Z3425⟩,⟨(R u91 Z939 91),Z1852,Z2468,Z3707⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4031,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),Z2124,Z2843⟩,⟨⟨Z576,Z4156,Z576,Z576⟩,Z1481,Z2285,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u32 Z749 32),(R u114 Z1736 114),Z2385,Z3491⟩,⟨Z998,(R u6 Z1923 6),(R Z2511 u50 50),Z3749⟩⟩,⟨⟨⟨Z425,Z4084,Z425,Z425⟩,(R (R u26 Z1291 26) u58 58),(R Z2168 u122 122),(R u57 Z2927 57)⟩,⟨Z625,(R (R Z1530 u90 90) u96 96),Z2320,Z3320⟩,⟨(R u1 Z806 1),Z1780,Z2408,Z3566⟩,⟨Z1043,(R u7 Z1974 7),Z2630,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1105 u118 118),Z2039,(R u114 Z2688 114)⟩,⟨⟨Z507,(R (R Z4119 u56 56) u120 120),Z507,Z507⟩,(R u32 (R u26 Z1388 26) 32),Z2250,(R u57 Z3106 57)⟩,⟨(R u70 Z676 70),(R u32 Z1593 32),Z2345,Z3385⟩,⟨Z902,Z1832,Z2432,Z3644⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4015,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1152 71),(R u57 Z2083 57),(R u54 Z2761 54)⟩,⟨⟨Z559,Z4137,Z559,Z559⟩,Z1454,Z2266,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨(R u71 Z717 71),(R Z1687 u113 113),Z2369,Z3434⟩,⟨Z952,(R Z1875 u5 5),Z2475,Z3715⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4039,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u26 Z1226 26) 57),(R (R Z2141 u44 44) u58 58),Z2847⟩,⟨⟨Z580,Z4160,Z580,Z580⟩,(R u26 Z1487 26),Z2299,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z761 u8 8),Z1749,Z2389,Z3505⟩,⟨Z1004,(R u70 Z1938 70),(R (R u114 (R Z2590 u113 113) 114) u118 118),Z3758⟩⟩,⟨⟨⟨(R u26 Z437 26),Z4088,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R u26 Z1295 26) u58 58),(R (R Z2191 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨(R Z632 u69 69),(R u32 Z1537 32),(R Z2327 u125 125),Z3328⟩,⟨(R u65 Z824 65),Z1789,Z2412,Z3589⟩,⟨(R Z1053 u69 69),(R u71 Z1988 71),(R (R Z2644 u113 113) u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3873,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1118 7),(R (R Z2061 u72 72) u120 120),Z2700⟩,⟨⟨(R u91 Z519 91),Z4123,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u32 Z1392 32),Z2254,(R u57 Z3116 57)⟩,⟨Z686,(R (R u32 Z1613 32) u64 64),Z2356,Z3408⟩,⟨(R (R Z924 u3 3) u27 27),Z1836,Z2439,Z3656⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4022,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u121 Z2100 121),Z2817⟩,⟨⟨Z563,Z4142,Z563,Z563⟩,Z1462,Z2270,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u71 Z726 71),Z1704,Z2376,Z3443⟩,⟨Z967,Z1886,Z2485,Z3721⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4045,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 (R u91 Z1257 91) 121),Z2150,(R Z2854 u120 120)⟩,⟨⟨(R Z601 u5 5),(R (R Z4164 u56 56) u120 120),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u26 Z1493 26) 32),Z2304,Z3302⟩,⟨(R (R Z786 u72 72) u96 96),Z1760,Z2394,Z3519⟩,⟨(R Z1027 u5 5),(R u70 Z1949 70),Z2594,Z3763⟩⟩,⟨⟨⟨Z460,Z4104,Z460,Z460⟩,(R u91 Z1354 91),(R Z2196 u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z644 6),Z1549,Z2331,Z3337⟩,⟨(R u65 Z835 65),(R Z1797 u67 67),Z2416,Z3613⟩,⟨Z1057,(R u71 Z1997 71),Z2655,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3878,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),(R u57 Z2067 57),(R u54 Z2707 54)⟩,⟨⟨Z529,(R (R Z4128 u56 56) u120 120),Z529,Z529⟩,(R u91 Z1410 91),Z2258,(R u57 Z3123 57)⟩,⟨(R u7 Z697 7),(R u1 Z1656 1),Z2360,Z3415⟩,⟨Z931,Z1847,(R (R Z2461 u44 44) u64 64),Z3666⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4027,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1186 u8 8) u56 56),(R u121 Z2107 121),Z2821⟩,⟨⟨Z568,Z4146,Z568,Z568⟩,(R Z1477 u125 125),Z2275,Z3245⟩,⟨(R u71 Z732 71),(R u114 Z1725 114),Z2380,Z3469⟩,⟨Z981,(R Z1900 u69 69),(R u57 Z2502 57),Z3735⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4079,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u26 Z1275 26),(R Z2164 u122 122),(R u57 Z2923 57)⟩,⟨Z613,Z1516,Z2311,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u1 Z795 1),Z1774,Z2399,Z3545⟩,⟨Z1035,(R u7 Z1965 7),(R Z2619 u59 59),Z3786⟩⟩,⟨⟨⟨Z474,Z4110,Z474,Z474⟩,(R (R u91 Z1370 91) u123 123),Z2209,Z3096⟩,⟨(R u6 Z651 6),(R u91 Z1573 91),Z2335,Z3372⟩,⟨(R u26 Z850 26),Z1805,Z2421,Z3619⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u71 Z2003 71),(R (R Z2673 u50 50) u56 56),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),Z2022,Z2682⟩,⟨⟨(R u91 Z503 91),Z4115,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1375,(R Z2220 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u70 Z670 70),(R Z1584 u96 96),Z2341,Z3380⟩,⟨(R u114 Z884 114),Z1826,Z2429,Z3639⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3883,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u57 Z2078 57),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,Z1450,Z2263,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨(R u7 Z706 7),(R u65 Z1679 65),Z2366,Z3427⟩,⟨(R u91 Z942 91),Z1860,Z2469,Z3708⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4036,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1216,Z2126,Z2844⟩,⟨⟨Z577,Z4157,Z577,Z577⟩,(R u32 (R u26 Z1482 26) 32),Z2289,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u32 Z751 32),(R Z1741 u66 66),Z2386,Z3495⟩,⟨Z1000,(R u54 (R u6 Z1924 6) 54),(R u114 Z2583 114),Z3750⟩⟩,⟨⟨⟨(R u26 Z431 26),Z4085,(R u26 Z431 26),(R u26 Z431 26)⟩,(R (R u26 Z1292 26) u58 58),(R Z2169 u122 122),(R u57 Z2928 57)⟩,⟨(R Z627 u69 69),(R (R Z1533 u90 90) u96 96),(R Z2323 u125 125),Z3321⟩,⟨(R u1 Z811 1),Z1783,Z2409,Z3568⟩,⟨Z1045,(R u7 Z1976 7),Z2639,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,Z2042,(R u114 Z2689 114)⟩,⟨⟨(R u91 Z510 91),Z4120,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u26 Z1389 26),Z2251,(R u57 Z3110 57)⟩,⟨(R u70 Z677 70),(R u32 Z1599 32),Z2346,Z3386⟩,⟨Z905,Z1833,Z2433,Z3651⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4018,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R u121 Z2093 121),(R u54 Z2762 54)⟩,⟨⟨Z560,Z4138,Z560,Z560⟩,Z1456,Z2267,(R (R Z3210 u118 118) u122 122)⟩,⟨(R u71 Z720 71),Z1693,Z2371,Z3437⟩,⟨Z958,Z1880,Z2482,Z3716⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4040,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1234 57),(R Z2142 u58 58),Z2849⟩,⟨⟨Z590,Z4161,Z590,Z590⟩,(R u26 Z1488 26),Z2301,Z3291⟩,⟨Z766,Z1751,Z2390,Z3510⟩,⟨Z1013,(R u70 Z1940 70),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3759⟩⟩,⟨⟨⟨(R u26 Z440 26),Z4089,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u91 Z1349 91),(R (R Z2193 u44 44) u59 59),Z3052⟩,⟨(R u6 Z635 6),(R u32 Z1538 32),(R Z2328 u125 125),Z3331⟩,⟨(R u65 Z826 65),(R Z1794 u67 67),Z2413,Z3591⟩,⟨(R Z1054 u69 69),(R u71 Z1991 71),(R Z2645 u123 123),Z3817⟩⟩⟩,⟨⟨⟨⟨Z187,Z3874,Z187,Z187⟩,(R u7 Z1120 7),(R (R Z2062 u72 72) u120 120),(R u54 Z2703 54)⟩,⟨⟨(R Z522 u67 67),Z4124,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u32 Z1393 32),Z2255,(R u57 Z3117 57)⟩,⟨(R u7 Z688 7),(R u1 Z1644 1),Z2357,Z3410⟩,⟨Z925,Z1837,(R (R Z2456 u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4023,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u121 Z2102 121),Z2818⟩,⟨⟨Z564,(R (R Z4143 u56 56) u120 120),Z564,Z564⟩,Z1466,Z2271,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z727 71),(R (R Z1716 u2 2) u50 50),Z2377,Z3445⟩,⟨Z975,Z1889,Z2486,Z3722⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4046,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 (R u91 Z1258 91) 121),Z2154,(R Z2855 u120 120)⟩,⟨⟨(R Z602 u5 5),Z4165,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u26 Z1494 26) 32),Z2306,(R (R Z3312 u96 96) u120 120)⟩,⟨(R (R Z789 u72 72) u96 96),Z1763,Z2395,Z3521⟩,⟨Z1031,(R Z1952 u118 118),(R Z2615 u59 59),Z3771⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4105,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u91 Z1356 91),Z2200,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u6 Z647 6),Z1550,Z2332,Z3339⟩,⟨(R Z840 u113 113),(R Z1798 u67 67),Z2418,Z3615⟩,⟨(R u6 Z1063 6),(R u71 Z1999 71),Z2656,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3879,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u57 Z2070 57),Z2713⟩,⟨⟨(R Z550 u44 44),Z4129,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1411 91),Z2259,(R u57 Z3124 57)⟩,⟨(R u7 Z700 7),(R u1 Z1659 1),Z2361,Z3417⟩,⟨(R u91 Z933 91),Z1849,Z2462,Z3689⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4028 u56 56) u120 120),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1190,(R u121 Z2109 121),Z2823⟩,⟨⟨Z569,Z4153,Z569,Z569⟩,(R Z1478 u125 125),Z2276,Z3246⟩,⟨Z735,(R u114 Z1727 114),Z2381,Z3472⟩,⟨Z986,(R Z1901 u69 69),(R u57 Z2503 57),Z3742⟩⟩,⟨⟨⟨Z417,Z4080,Z417,Z417⟩,(R u26 Z1280 26),Z2165,(R u57 Z2924 57)⟩,⟨Z616,Z1517,Z2313,Z3317⟩,⟨(R u1 Z798 1),Z1775,Z2401,Z3550⟩,⟨Z1037,(R u7 Z1967 7),(R Z2620 u59 59),Z3787⟩⟩,⟨⟨⟨Z478,Z4111,Z478,Z478⟩,(R (R u91 Z1371 91) u123 123),Z2211,Z3097⟩,⟨(R u70 Z661 70),Z1575,Z2336,Z3373⟩,⟨(R u26 Z856 26),(R Z1820 u44 44),Z2422,Z3620⟩,⟨(R u54 (R u6 Z1076 6) 54),(R u71 Z2004 71),(R u114 Z2675 114),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3861,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),(R (R Z2034 u8 8) u56 56),Z2683⟩,⟨⟨Z504,Z4117,Z504,Z504⟩,(R u32 (R u26 Z1386 26) 32),(R Z2221 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z673 70),(R u32 Z1588 32),Z2342,Z3382⟩,⟨(R (R Z892 u66 66) u90 90),Z1827,Z2430,Z3641⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3885,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),(R u57 Z2080 57),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z556,Z4135,Z556,Z556⟩,Z1451,Z2264,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨Z709,(R u65 Z1681 65),Z2367,Z3430⟩,⟨(R Z947 u67 67),Z1866,Z2471,Z3710⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4037,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 (R u26 Z1223 26) 57),(R (R Z2138 u44 44) u58 58),Z2845⟩,⟨⟨Z578,(R (R Z4158 u56 56) u120 120),Z578,Z578⟩,(R u32 Z1485 32),Z2297,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u32 Z755 32),Z1746,Z2387,Z3498⟩,⟨Z1001,(R u54 (R u6 Z1925 6) 54),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122),Z3756⟩⟩,⟨⟨⟨(R u26 Z433 26),(R (R Z4086 u56 56) u120 120),(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R u26 Z1293 26) u58 58),Z2170,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R Z628 u69 69),Z1534,(R Z2325 u125 125),Z3323⟩,⟨Z814,Z1784,Z2410,Z3569⟩,⟨Z1048,(R u7 Z1977 7),(R (R Z2641 u113 113) u123 123),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3866,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1113 7),Z2048,Z2693⟩,⟨⟨(R u91 Z512 91),Z4121,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u26 Z1390 26),Z2252,(R u57 Z3111 57)⟩,⟨(R u70 Z679 70),(R (R u32 Z1609 32) u64 64),Z2348,Z3388⟩,⟨Z911,Z1834,Z2435,Z3653⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4020,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),(R u121 Z2096 121),(R (R u54 (R Z2776 u50 50) 54) u56 56)⟩,⟨⟨Z561,Z4139,Z561,Z561⟩,Z1457,Z2268,Z3211⟩,⟨(R u71 Z721 71),Z1695,Z2372,Z3439⟩,⟨Z963,Z1881,Z2483,Z3718⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4043,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1235 57),Z2145,Z2850⟩,⟨⟨Z596,(R (R Z4162 u56 56) u120 120),Z596,Z596⟩,Z1490,Z2302,Z3293⟩,⟨Z769,Z1752,Z2392,Z3512⟩,⟨Z1022,(R u70 Z1944 70),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122),Z3760⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4102,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u91 Z1351 91),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z638 6),(R u32 Z1543 32),Z2329,Z3333⟩,⟨(R u65 Z830 65),(R Z1795 u67 67),Z2414,Z3593⟩,⟨(R Z1055 u69 69),(R u71 Z1993 71),(R (R Z2646 u113 113) u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3875,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R (R Z2063 u72 72) u120 120),(R u54 Z2704 54)⟩,⟨⟨Z527,Z4126,Z527,Z527⟩,(R u32 Z1394 32),Z2256,(R u57 Z3118 57)⟩,⟨(R u7 Z694 7),(R u1 Z1650 1),Z2358,Z3412⟩,⟨(R u91 Z926 91),Z1839,(R (R Z2458 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4024,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u32 Z1168 32),(R u121 Z2104 121),Z2819⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,Z1468,Z2273,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z729 71),Z1721,Z2378,Z3446⟩,⟨Z976,Z1892,Z2487,Z3724⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4047,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1260 121),Z2158,(R Z2856 u120 120)⟩,⟨⟨(R Z604 u5 5),Z4166,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1497 32),Z2307,(R (R Z3314 u96 96) u120 120)⟩,⟨(R (R Z790 u72 72) u96 96),(R Z1769 u3 3),Z2396,Z3522⟩,⟨Z1032,Z1958,(R Z2616 u59 59),Z3773⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z4108,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,(R u91 Z1360 91),Z2203,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨(R u6 Z648 6),(R u91 Z1571 91),Z2333,Z3341⟩,⟨Z845,Z1799,Z2419,Z3616⟩,⟨(R u54 (R u6 Z1067 6) 54),(R u71 Z2000 71),Z2657,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3880,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1130 7),(R u57 Z2072 57),Z2726⟩,⟨⟨(R Z551 u44 44),Z4130,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1421,Z2260,Z3158⟩,⟨(R u7 Z701 7),(R u65 Z1670 65),Z2362,Z3418⟩,⟨(R u91 Z935 91),Z1850,Z2464,Z3690⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4029,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),Z2112,Z2824⟩,⟨⟨Z574,(R (R Z4154 u56 56) u120 120),Z574,Z574⟩,(R Z1479 u125 125),Z2280,Z3247⟩,⟨Z739,(R u114 Z1731 114),Z2382,Z3479⟩,⟨Z987,(R u6 Z1909 6),(R u57 Z2505 57),Z3743⟩⟩,⟨⟨⟨Z421,Z4081,Z421,Z421⟩,(R u26 Z1283 26),(R Z2166 u122 122),(R u57 Z2925 57)⟩,⟨Z619,(R (R Z1528 u90 90) u96 96),Z2315,Z3318⟩,⟨(R u1 Z802 1),Z1777,Z2404,Z3563⟩,⟨Z1039,(R u7 Z1968 7),Z2626,Z3789⟩⟩,⟨⟨⟨Z481,Z4112,Z481,Z481⟩,(R (R u91 Z1372 91) u123 123),Z2214,Z3098⟩,⟨(R u70 Z664 70),Z1576,Z2337,Z3375⟩,⟨(R (R Z868 u2 2) u50 50),(R Z1821 u44 44),Z2424,Z3632⟩,⟨(R u54 (R u6 Z1077 6) 54),Z2005,(R u114 Z2676 114),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),(R (R Z2035 u8 8) u56 56),(R u114 Z2687 114)⟩,⟨⟨(R u91 Z506 91),Z4118,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u32 (R u26 Z1387 26) 32),(R Z2222 u123 123),(R Z3104 u122 122)⟩,⟨(R u70 Z674 70),(R u32 Z1590 32),Z2343,Z3384⟩,⟨Z898,Z1828,Z2431,Z3642⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3886,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R u57 Z2081 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z557,(R (R Z4136 u56 56) u120 120),Z557,Z557⟩,Z1453,Z2265,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z714 71),(R u65 Z1684 65),Z2368,Z3433⟩,⟨Z951,Z1869,Z2473,Z3713⟩⟩,⟨⟨⟨Z391,Z4038,Z391,Z391⟩,(R u57 (R u26 Z1225 26) 57),(R (R Z2140 u44 44) u58 58),Z2846⟩,⟨⟨Z579,Z4159,Z579,Z579⟩,(R u26 Z1486 26),Z2298,(R Z3262 u123 123)⟩,⟨(R u32 Z758 32),Z1748,Z2388,Z3501⟩,⟨Z1002,(R u70 Z1935 70),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122),Z3757⟩⟩,⟨⟨⟨Z434,Z4087,Z434,Z434⟩,(R (R u26 Z1294 26) u58 58),Z2188,(R u121 Z2944 121)⟩,⟨(R Z631 u69 69),(R u32 Z1536 32),(R Z2326 u125 125),Z3327⟩,⟨(R u65 Z821 65),Z1786,Z2411,Z3570⟩,⟨(R Z1051 u69 69),(R u7 Z1978 7),(R (R Z2642 u113 113) u123 123),Z3811⟩⟩⟩,⟨⟨⟨⟨Z161,Z3868,Z161,Z161⟩,(R u7 Z1116 7),(R (R Z2060 u72 72) u120 120),(R Z2698 u120 120)⟩,⟨⟨(R u91 Z516 91),Z4122,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u26 Z1391 26),Z2253,(R u57 Z3112 57)⟩,⟨Z682,(R (R u32 Z1610 32) u64 64),Z2351,Z3390⟩,⟨(R (R Z919 u3 3) u27 27),Z1835,Z2437,Z3654⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4021,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u121 Z2098 121),Z2806⟩,⟨⟨Z562,Z4141,Z562,Z562⟩,Z1460,Z2269,Z3231⟩,⟨(R u71 Z723 71),Z1698,Z2374,Z3441⟩,⟨Z964,Z1883,Z2484,Z3719⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z4044 u56 56) u120 120),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 (R u91 Z1255 91) 121),Z2148,(R Z2853 u120 120)⟩,⟨⟨Z599,(R (R Z4163 u56 56) u120 120),Z599,Z599⟩,(R u32 (R u26 Z1492 26) 32),Z2303,Z3296⟩,⟨Z772,Z1754,Z2393,Z3517⟩,⟨(R Z1025 u5 5),(R u70 Z1946 70),(R (R (R u114 Z2593 114) u118 118) u122 122),Z3762⟩⟩,⟨⟨⟨Z451,Z4103,Z451,Z451⟩,(R u91 Z1353 91),(R (R Z2195 u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u6 Z642 6),(R u32 Z1544 32),Z2330,Z3335⟩,⟨(R u65 Z832 65),(R Z1796 u67 67),Z2415,Z3596⟩,⟨(R Z1056 u69 69),(R u71 Z1994 71),Z2647,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3876,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),Z2064,(R u54 Z2706 54)⟩,⟨⟨Z528,Z4127,Z528,Z528⟩,(R u91 Z1409 91),Z2257,(R u57 Z3122 57)⟩,⟨(R u7 Z695 7),(R u1 Z1653 1),Z2359,Z3413⟩,⟨(R u91 Z929 91),Z1841,(R (R Z2460 u44 44) u64 64),Z3665⟩⟩,⟨⟨⟨Z368,Z4026,Z368,Z368⟩,(R u32 Z1174 32),(R u121 Z2106 121),Z2820⟩,⟨⟨Z567,Z4145,Z567,Z567⟩,(R Z1476 u125 125),Z2274,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z730 71),(R u114 Z1722 114),Z2379,Z3462⟩,⟨Z977,Z1895,(R u57 Z2499 57),Z3733⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4078,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),Z2161,(R Z2857 u120 120)⟩,⟨⟨Z610,Z4167,Z610,Z610⟩,(R u26 Z1500 26),Z2309,(R (R Z3315 u96 96) u120 120)⟩,⟨Z792,Z1773,Z2398,Z3524⟩,⟨Z1034,(R u7 Z1962 7),(R Z2618 u59 59),Z3784⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),(R (R Z4109 u56 56) u120 120),(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u91 Z1365 91),Z2207,Z3095⟩,⟨(R u6 Z650 6),(R u91 Z1572 91),Z2334,Z3351⟩,⟨(R u26 Z847 26),Z1800,Z2420,Z3618⟩,⟨(R u6 Z1069 6),(R u71 Z2002 71),Z2667,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3881,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),(R u57 Z2074 57),Z2742⟩,⟨⟨(R Z552 u44 44),Z4131,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1427 u90 90) u96 96),Z2261,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u7 Z703 7),(R u65 Z1673 65),Z2363,Z3424⟩,⟨Z937,Z1851,Z2467,Z3696⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4030,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),Z2117,(R Z2829 u56 56)⟩,⟨⟨Z575,Z4155,Z575,Z575⟩,(R Z1480 u125 125),Z2283,Z3257⟩,⟨(R u32 Z745 32),(R u114 Z1733 114),Z2383,Z3488⟩,⟨Z992,(R u6 Z1918 6),(R u57 Z2506 57),Z3746⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4082,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u26 Z1286 26),(R Z2167 u122 122),(R u57 Z2926 57)⟩,⟨Z622,(R (R Z1529 u90 90) u96 96),Z2317,Z3319⟩,⟨(R u1 Z804 1),Z1778,Z2406,Z3564⟩,⟨Z1041,(R u7 Z1973 7),Z2627,Z3791⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z4113,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R (R u91 Z1373 91) u123 123),(R Z2217 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u70 Z667 70),(R u91 Z1578 91),Z2339,Z3376⟩,⟨(R u114 Z875 114),(R Z1823 u44 44),Z2425,Z3633⟩,⟨(R u70 Z1086 70),Z2011,(R u114 Z2677 114),Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312926 ok2312926)
