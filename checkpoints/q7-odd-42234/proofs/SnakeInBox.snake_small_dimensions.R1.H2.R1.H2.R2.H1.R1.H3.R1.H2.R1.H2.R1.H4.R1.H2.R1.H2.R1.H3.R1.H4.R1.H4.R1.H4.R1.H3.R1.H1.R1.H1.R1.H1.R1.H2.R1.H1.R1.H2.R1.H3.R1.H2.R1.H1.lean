import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 774711505958748292) (lf 14228267092) (lf 774711505958748292) (lf 774711505958748292)) (lf 14161584323) (lf 16980353229)) (node (node (lf 1433745) (lf 3178801) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 117661166649416) (lf 11879686315) (lf 11879686315)) (lf 7969930299079227113608) (lf 811045)) (node (node (lf 10671562903) (lf 3178845) (lf 10671562903) (lf 10671562903)) (lf 93089501971846011145191444) (lf 16174948559) (lf 69826572574823)) (node (node (lf 14832345243) (lf 12482723845) (lf 14832345243) (lf 14832345243)) (lf 855787295844221098) (lf 14564384981) (lf 141303956054201))) (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 11745419427) (lf 17046839422) (lf 11745419427) (lf 11745419427)) (lf 97926090784102505085681668) (lf 17114587355)) (node (node (lf 1450129) (lf 3522875) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 119861129461846) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 1044962122311188646)) (node (node (lf 101715094462613) (lf 3506535) (lf 101715094462613) (lf 101715094462613)) (lf 12416606375) (lf 14430150867) (lf 140203907735783)) (node (node (lf 10805829787) (lf 2031621) (lf 10805829787) (lf 10805829787)) (lf 8389107757) (lf 14564270233) (lf 8255266875))) (node (node (node (lf 1630343) (lf 3473689) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 109962437656616) (lf 128104447402121) (lf 128104447402121)) (lf 56630687883331) (lf 14967087313)) (node (node (lf 12013756563) (lf 3342661) (lf 12013756563) (lf 12013756563)) (node (lf 3288703017) (lf 138553901154406) (lf 3288703017) (lf 3288703017)) (lf 14027432133) (lf 1117020816129196200)) (node (node (lf 50029859659795) (lf 3252619) (lf 50029859659795) (lf 50029859659795)) (lf 3825541145) (lf 1531270608053633044) (lf 9372026984762097385646)) (node (node (lf 10805829785) (lf 12483354682) (lf 10805829785) (lf 10805829785)) (lf 1564735) (lf 121510733439131) (lf 1720444884832075838))) (node (node (node (lf 1286289) (lf 3211559) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 128654940913716) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489704943750) (lf 1859683)) (node (node (lf 99516339658901) (lf 3244369) (lf 99516339658901) (lf 99516339658901)) (lf 11289668610479358230546) (lf 14966989007) (lf 925803)) (node (node (lf 981886983952629915) (lf 3506559) (lf 981886983952629915) (lf 981886983952629915)) (lf 67624059232283) (lf 52232641372183) (lf 1153054011731607728)) (node (node (lf 15235080355) (lf 2031751) (lf 15235080355) (lf 15235080355)) (lf 4228325425) (lf 68725718556749) (lf 141304358969585)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 15235342531) (lf 9298154428528259072156)) (node (node (lf 1695879) (lf 3277107) (lf 1695879) (lf 1695879)) (node (lf 12685025453) (lf 131954818023496) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 14429708439) (lf 3342687) (lf 14429708439) (lf 14429708439)) (lf 11363464594523139899412) (lf 16174948553) (lf 69826572574767)) (node (node (lf 12684861589) (lf 14227767301) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 16711885015) (lf 140754200232120))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 109961363914776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111747322053) (lf 14967038111)) (node (node (lf 5570207763) (lf 3408193) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 16644751446) (lf 12819243183) (lf 12819243183)) (lf 1053962173398221003) (lf 132506789404873)) (node (node (lf 119307280507017) (lf 3342703) (lf 119307280507017) (lf 119307280507017)) (lf 12416508055) (lf 14698602707) (lf 140203907735727)) (node (node (lf 10671579287) (lf 17046683653) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 1794139) (lf 1711436586065559612))) (node (node (node (lf 110512261243017) (lf 3195163) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 126455112319016) (lf 128105521225897) (lf 128105521225897)) (lf 118210990497987) (lf 17248805073)) (node (node (lf 29138736029715) (lf 3375433) (lf 29138736029715) (lf 29138736029715)) (node (lf 97318524526761) (lf 138554169589866) (lf 97318524526761) (lf 97318524526761)) (lf 1695823) (lf 7181459531)) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622837) (lf 121510330785941) (lf 7584210993)) (node (node (lf 2617548835) (lf 14228185172) (lf 2617548835) (lf 2617548835)) (lf 8523341855) (lf 120410684874907) (lf 14093884496544365527102))) (node (node (node (lf 1417349) (lf 3375401) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 139650057355316) (lf 102816082649251) (lf 102816082649251)) (lf 1477224663142154248) (lf 811043)) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 16040714443) (lf 876589)) (node (node (lf 4093878299) (lf 1089543) (lf 4093878299) (lf 4093878299)) (lf 94905178124558541550665754) (lf 1540282755446259734) (lf 1007699)) (node (node (lf 29139809902627) (lf 17046757502) (lf 29139809902627) (lf 29139809902627)) (lf 1441185969646010416) (lf 14832853205) (lf 17249050873)))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 10846892702916925472774) (lf 15704662122) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1613893) (lf 52232909938719)) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 117661971955796) (lf 3288719399) (lf 3288719399)) (lf 12175328519692063703115) (lf 128108608643271)) (node (node (lf 31337759301653) (lf 3424613) (lf 31337759301653) (lf 31337759301653)) (lf 103916265447573) (lf 6107603027) (lf 69826438324271)) (node (node (lf 2214846487) (lf 14630469637) (lf 2214846487) (lf 2214846487)) (lf 33539064504365) (lf 136903762043033) (lf 8523849851))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 126454038577176) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 954875284611965060) (lf 140202699612375)) (node (node (lf 82814444134824463330082835) (lf 3522881) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 128108608430249)) (node (node (lf 7969714099905612644488) (lf 3457393) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954128022) (lf 14698569875) (lf 140203773485263)) (node (node (lf 14966579351) (lf 1187975) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 52232909905947) (lf 140754468700348))) (node (node (node (lf 237585) (lf 3490079) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 138549740404776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023060679) (lf 17248788689)) (node (node (lf 46731190542357) (lf 3490121) (lf 46731190542357) (lf 46731190542357)) (node (lf 797232803100295312) (lf 139654083887216) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449747535) (lf 131407411962059)) (node (node (lf 120407060603027) (lf 3473789) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 121510330671253) (lf 132507192074449)) (node (node (lf 3422871587) (lf 14630838362) (lf 3422871587) (lf 3422871587)) (lf 17114325179) (lf 990912328639266970) (lf 140754603065566))) (node (node (node (lf 918828892453732484) (lf 3506473) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107132035271) (lf 7181459523)) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 8781650092566125297862) (lf 925741)) (node (node (lf 6241394717) (lf 1089553) (lf 6241394717) (lf 6241394717)) (lf 105016045559987) (lf 122609976631447) (lf 679987)) (node (node (lf 3020234789) (lf 11275477032) (lf 3020234789) (lf 3020234789)) (lf 1441184869865881632) (lf 121510733455565) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 2031761) (lf 127004935774371) (lf 127004935774371)) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 401425) (lf 3359035) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 131955623329876) (lf 4228243499) (lf 4228243499)) (lf 129206375243971) (lf 128108608413863)) (node (node (lf 10330428896601853558792) (lf 3359079) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 828761849185206420) (lf 5839151171) (lf 132507192090855)) (node (node (lf 4228112411) (lf 15704342533) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 136903762026697) (lf 8523833451))) (node (node (node (lf 581639) (lf 3277079) (lf 581639) (lf 581639)) (node (lf 10920724719606218129416) (lf 138548666662936) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 47834058006599) (lf 140202699579599)) (node (node (lf 14161191059) (lf 3424579) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 761933) (lf 136904835670185)) (node (node (lf 7969822190145161560200) (lf 3424627) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 46734814781461) (lf 9372026984762366017742)) (node (node (lf 2214846489) (lf 11275395112) (lf 2214846489) (lf 2214846489)) (lf 1135011022429913260) (lf 104576584825607806998102042) (lf 2089087))) (node (node (node (lf 368645) (lf 3178789) (lf 368645) (lf 368645)) (node (lf 58827831894059) (lf 116560312827956) (lf 58827831894059) (lf 58827831894059)) (lf 7896134315035445444742) (lf 1153043565163249824)) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 6375989319) (lf 130857656139946)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424494424216) (lf 990909030104334484) (lf 141303419314353)) (node (node (lf 11476967587) (lf 15704580202) (lf 11476967587) (lf 11476967587)) (lf 17114325151) (lf 68725718605909) (lf 140203706269886))) (node (node (node (lf 385055) (lf 3244331) (lf 385055) (lf 385055)) (node (lf 368683) (lf 16644522042) (lf 368683) (lf 368683)) (lf 128107132035269) (lf 15504007331)) (node (node (lf 10256524826167014998022) (lf 3490135) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339638579221) (lf 12396716465226540220432) (lf 1024045)) (node (node (lf 85837127663781805736280084) (lf 11274616837) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399648923) (lf 999917878962176150) (lf 1728691)) (node (node (lf 95119098552483) (lf 12483436602) (lf 95119098552483) (lf 95119098552483)) (lf 5570617411) (lf 139103053766813) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 810740302977712260) (lf 14362001425) (lf 810740302977712260) (lf 810740302977712260)) (lf 15235326147) (lf 16980353181)) (node (node (lf 1695889) (lf 3211569) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (lf 8560226109437932765320) (lf 565285)) (node (node (lf 14429659287) (lf 3277149) (lf 14429659287) (lf 14429659287)) (lf 11363464596172608782372) (lf 14027432137) (lf 62129856897103)) (node (node (lf 10805813397) (lf 12483338298) (lf 10805813397) (lf 10805813397)) (lf 855787295844221082) (lf 119311441764553) (lf 136904835801273))) (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 92369177608216) (lf 127005338427555) (lf 127005338427555)) (lf 112713432342723) (lf 14967070879)) (node (node (lf 1712273) (lf 3178813) (lf 1712273) (lf 1712273)) (node (lf 91277957943850287122169894) (lf 126458199326806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 119307280507029) (lf 3539303) (lf 119307280507029) (lf 119307280507029)) (lf 12416606359) (lf 14698586323) (lf 132507192058063)) (node (node (lf 10805829783) (lf 2031749) (lf 10805829783) (lf 10805829783)) (lf 8389107741) (lf 16711884953) (lf 8255135803))) (node (node (node (lf 1122313) (lf 3490073) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 116559507521576) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 17248805085)) (node (node (lf 14161240211) (lf 3211591) (lf 14161240211) (lf 14161240211)) (node (lf 7583703085) (lf 139653412798566) (lf 7583703085) (lf 7583703085)) (lf 14832771277) (lf 1117024664621220008)) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (lf 1405154423310975000) (lf 12544200348022960848916) (lf 9372022478413690945710)) (node (node (lf 10805813401) (lf 13422362631) (lf 10805813401) (lf 10805813401)) (lf 4228341791) (lf 121510733373595) (lf 1720444884831944766))) (node (node (node (lf 1417361) (lf 3227943) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 131953475846196) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 843875)) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (lf 1482931) (lf 16040730831) (lf 8389533803)) (node (node (lf 1286173) (lf 3539327) (lf 1286173) (lf 1286173)) (lf 32439015923739) (lf 1540282755446358086) (lf 9445818464106941382832)) (node (node (lf 15235113123) (lf 16912449543) (lf 15235113123) (lf 15235113123)) (lf 4228259873) (lf 68725718556701) (lf 17249067257)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 15435874321) (lf 56627600613411) (lf 56627600613411)) (lf 14161633475) (lf 1826911)) (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 16644636744) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 1612349146651181126)) (node (node (lf 7895918115861830975622) (lf 3514795) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608667668) (lf 8855378520966094717072) (lf 69826438324327)) (node (node (lf 14832345237) (lf 14228168788) (lf 14832345237) (lf 14832345237)) (lf 4094124085) (lf 14564384921) (lf 136904768684216))) (node (node (node (lf 1220741) (lf 3490067) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (lf 918844288368394372) (lf 17114587343)) (node (node (lf 1812127763) (lf 3440961) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 1679437) (lf 132506789404841)) (node (node (lf 101715631349909) (lf 3375473) (lf 101715631349909) (lf 101715631349909)) (lf 12819259543) (lf 14430134467) (lf 140203773485287)) (node (node (lf 12819095707) (lf 17046741118) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 52233044189211) (lf 141304224522429))) (node (node (node (lf 6198790635083801870468) (lf 3277083) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007083520195) (lf 17248805025)) (node (node (lf 46730922074131) (lf 3408201) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030849709) (lf 139653681234026) (lf 132503030849709) (lf 132503030849709)) (lf 5436465227) (lf 7181459499)) (node (node (lf 102815008792731) (lf 3391869) (lf 102815008792731) (lf 102815008792731)) (lf 12416524441) (lf 117112149942421) (lf 7583965233)) (node (node (lf 2885984291) (lf 14362001415) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 999920078253867210) (lf 141304358887647))) (node (node (node (lf 1417373) (lf 3408169) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 109963645616186) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142137864) (lf 7181492323)) (node (node (lf 7822122132367603810436) (lf 3473749) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1532083) (lf 14966972615) (lf 8389484589)) (node (node (lf 6241361947) (lf 1106053) (lf 6241361947) (lf 6241361947)) (lf 94905178124558541550600218) (lf 12617996332616565440534) (lf 1007667)) (node (node (lf 2751766563) (lf 10200743953) (lf 2751766563) (lf 2751766563)) (lf 1441185969646010400) (lf 14832853197) (lf 17249050865)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 16107044881) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 46734143692867) (lf 69825364451407)) (node (node (lf 1187857) (lf 3506485) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 119860995244116) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 128108608643239)) (node (node (lf 18143619768329) (lf 3457381) (lf 18143619768329) (lf 18143619768329)) (lf 103915996881045) (lf 5704933443) (lf 69826438291535)) (node (node (lf 4228128799) (lf 14630821978) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 14564368585) (lf 8389615723))) (node (node (node (lf 73735) (lf 3162391) (lf 73735) (lf 73735)) (node (lf 10920688686960707141640) (lf 128653061865496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1630279) (lf 122610245099679)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 663629) (lf 136905372803273)) (node (node (lf 7969822190145161576596) (lf 3482023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167016493206) (lf 8043744303020015894674) (lf 140203773485231)) (node (node (lf 14966841503) (lf 10200743943) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 104576584825608357357961290) (lf 140754468700348))) (node (node (node (lf 368657) (lf 3522847) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 139649252048936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118211393151171) (lf 17248788641)) (node (node (lf 46732801155093) (lf 3539273) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026328720) (lf 16913465468) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5302214727) (lf 131407411765419)) (node (node (lf 120409073885339) (lf 3506557) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 990910679573217476) (lf 132507192074417)) (node (node (lf 3422904355) (lf 15435874311) (lf 3422904355) (lf 3422904355)) (lf 140200551866543) (lf 999919527894007962) (lf 140754603065534))) (node (node (node (lf 253969) (lf 3522857) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 126456320278586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614601) (lf 7181459491)) (node (node (lf 47830433718291) (lf 3408215) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 1712209) (lf 8389533773)) (node (node (lf 4093878293) (lf 1187973) (lf 4093878293) (lf 4093878293)) (lf 105016045559979) (lf 118211661586583) (lf 1666398938913718322)) (node (node (lf 3557105701) (lf 12080021521) (lf 3557105701) (lf 3557105701)) (lf 4765294659) (lf 139103053766869) (lf 3195139)))) (node (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 16912449553) (lf 11745435815) (lf 11745435815)) (lf 5167980613) (lf 12913148743045081579550)) (node (node (lf 663569) (lf 3391803) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 16644735060) (lf 7449468971) (lf 7449468971)) (lf 129207314784459) (lf 131407143526599)) (node (node (lf 10330428900450345582600) (lf 3408231) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846776247694688404) (lf 5839151123) (lf 140203907735787)) (node (node (lf 6375596059) (lf 15704563818) (lf 6375596059) (lf 6375596059)) (lf 4094074925) (lf 119311307448473) (lf 8523833435))) (node (node (node (lf 1122439) (lf 3375385) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 139648178307096) (lf 128104447402149) (lf 128104447402149)) (lf 56630151028807) (lf 140202699579551)) (node (node (lf 10403111059) (lf 3457347) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (lf 14027432139) (lf 1117024664621465800)) (node (node (lf 1269787) (lf 3473779) (lf 1269787) (lf 1269787)) (lf 3825639465) (lf 51132995510293) (lf 9372026984762366017710)) (node (node (lf 2214830105) (lf 12080021511) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913244) (lf 122610379350219) (lf 69827243532351))) (node (node (node (lf 630789) (lf 3227941) (lf 630789) (lf 630789)) (node (lf 58827831861283) (lf 117659824472116) (lf 58827831861283) (lf 58827831861283)) (lf 8486430125394151096454) (lf 1153043565163184288)) (node (node (lf 117108257235091) (lf 3342667) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 7449731143) (lf 130857655943338)) (node (node (lf 120409073868947) (lf 3408255) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 990910679573102740) (lf 1153054011731804368)) (node (node (lf 15235063971) (lf 16107044871) (lf 15235063971) (lf 15235063971)) (lf 1144019321196232862) (lf 51133398294557) (lf 141304359002361))) (node (node (node (lf 647215) (lf 3260715) (lf 647215) (lf 647215)) (node (lf 401453) (lf 138550948364346) (lf 401453) (lf 401453)) (lf 128107668906181) (lf 15772442819)) (node (node (lf 10256777027746147745798) (lf 3359067) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 33538661834789) (lf 114912858317001) (lf 1957999)) (node (node (lf 10805813403) (lf 11275378728) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 972895731106496662) (lf 15168323762)) (node (node (lf 99517145063587) (lf 13422362641) (lf 99517145063587) (lf 99517145063587)) (lf 97322144410151951708749891) (lf 14832804045) (lf 3260675))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 14362484822) (lf 810742502000967812) (lf 810742502000967812)) (lf 13624729795) (lf 139103053717709)) (node (node (lf 1302663) (lf 3309873) (lf 1302663) (lf 1302663)) (node (lf 12684992683) (lf 126457259802696) (lf 12684992683) (lf 12684992683)) (lf 8560262138234951729288) (lf 195719646969892)) (node (node (lf 10671546515) (lf 3342685) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608782356) (lf 132505178579145) (lf 62129856897071)) (node (node (lf 12684894365) (lf 13422362629) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 136903762043093) (lf 140754200363224))) (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 15503515811) (lf 98966247473176) (lf 15503515811) (lf 15503515811)) (lf 117111478853827) (lf 14967038159)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 981897982156300482) (lf 1071983720075411622)) (node (node (lf 101715631349911) (lf 3285391) (lf 101715631349911) (lf 101715631349911)) (lf 12819308711) (lf 14295916739) (lf 132507192058031)) (node (node (lf 12819112095) (lf 16912449541) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 136903761928345) (lf 2072701))) (node (node (node (lf 40134926082057) (lf 3522841) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 117659019165736) (lf 128105521160357) (lf 128105521160357)) (lf 98530627489893313900199942) (lf 14967054545)) (node (node (lf 7748434236364146507923) (lf 3227975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703081) (lf 131957099724906) (lf 7583703081) (lf 7583703081)) (lf 14832738501) (lf 1925227)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (lf 12416622761) (lf 1531274456545656852) (lf 1974385)) (node (node (lf 725166411895472272) (lf 13422878792) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341883) (lf 122610245066907) (lf 14093884496544365527102))) (node (node (node (lf 1679505) (lf 3260711) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 16644472884) (lf 129204227498147) (lf 129204227498147)) (lf 1477224663142154308) (lf 876643)) (node (node (lf 117110136316053) (lf 3375445) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 13893198023) (lf 1024107)) (node (node (lf 2214830107) (lf 57349) (lf 2214830107) (lf 2214830107)) (lf 67623924883483) (lf 1540282755446358038) (lf 1153054011328954544)) (node (node (lf 8338730055520019054755) (lf 16912539772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094042145) (lf 12839352759550854397980) (lf 17249067249)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 15436226662) (lf 56628003282983) (lf 56628003282983)) (lf 15235375299) (lf 52232909938767)) (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (node (lf 846773498580123812) (lf 138551887888456) (lf 846773498580123812) (lf 846773498580123812)) (lf 50033081278531) (lf 1612349146651181094)) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (lf 103916265447603) (lf 1728595) (lf 61030076833871)) (node (node (lf 14832607389) (lf 14362001413) (lf 14832607389) (lf 14832607389)) (lf 4094124061) (lf 136903762043081) (lf 1153058409375531192))) (node (node (node (lf 1351813) (lf 3178773) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 117657945423896) (lf 26940786647049) (lf 26940786647049)) (lf 954873085387358340) (lf 17114587295)) (node (node (lf 3422773267) (lf 3473729) (lf 3422773267) (lf 3422773267)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 6241755211) (lf 136904835915977)) (node (node (lf 119309428007061) (lf 3408241) (lf 119309428007061) (lf 119309428007061)) (lf 12819161239) (lf 14430134419) (lf 131407411994831)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 51133398278171) (lf 17181941980))) (node (node (node (lf 7379382255801213173892) (lf 3522845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 131952670539816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118211393167559) (lf 14832836817)) (node (node (lf 46732801122323) (lf 3424585) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849705) (lf 16644964464) (lf 132503030849705) (lf 132503030849705)) (lf 5436465223) (lf 61030076801099)) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (lf 16711622825) (lf 121510599237781) (lf 1657386792661942320)) (node (node (lf 3422855203) (lf 14362402902) (lf 3422855203) (lf 3422855203)) (lf 12819325103) (lf 999920078253867162) (lf 141304358756543))) (node (node (node (lf 1679517) (lf 3424553) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 116560715481146) (lf 129205167055019) (lf 129205167055019)) (lf 114912455614661) (lf 6913024067)) (node (node (lf 7822230220957683957892) (lf 3490133) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1466531) (lf 16040714439) (lf 1024113)) (node (node (lf 2214830101) (lf 139269) (lf 2214830101) (lf 2214830101)) (lf 94905178115550791936065562) (lf 119311441748167) (lf 811091)) (node (node (lf 3557072931) (lf 10201735192) (lf 3557072931) (lf 3557072931)) (lf 1441185969645944864) (lf 16980353243) (lf 17249018097)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 16107315312) (lf 96218610196643) (lf 96218610196643)) (lf 4899512387) (lf 69825364451359)) (node (node (lf 139273) (lf 3522869) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 126458065109076) (lf 7449485359) (lf 7449485359)) (lf 129206509478091) (lf 131407277777095)) (node (node (lf 31338296188951) (lf 3506533) (lf 31338296188951) (lf 31338296188951)) (lf 846777897163571364) (lf 5704933395) (lf 69826438291503)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 68723570860085) (lf 16711885013) (lf 8389615707))) (node (node (node (lf 188423) (lf 3211543) (lf 188423) (lf 188423)) (node (lf 10920724715757726105608) (lf 131951596797976) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 47833655337027) (lf 140202699612367)) (node (node (lf 10403094675) (lf 3359043) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 16644784218) (lf 16040452263) (lf 16040452263)) (lf 6241755205) (lf 136905372803241)) (node (node (lf 7969822186296669536392) (lf 3359091) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954029718) (lf 1744981) (lf 140203773452495)) (node (node (lf 8191210140627843104918) (lf 10201653272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 104576584825608357357961242) (lf 16980345020))) (node (node (node (lf 630801) (lf 3178785) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (lf 127008023044291) (lf 1153043565163249872)) (node (node (lf 46732801187861) (lf 3162443) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 17047683198) (lf 1466419) (lf 1466419)) (lf 6375989323) (lf 129207851638955)) (node (node (lf 102815008776339) (lf 3539325) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 990910679573217428) (lf 141303419363537)) (node (node (lf 6644129827) (lf 15436144742) (lf 6644129827) (lf 6644129827)) (lf 140200551866527) (lf 1810525) (lf 140754602934462))) (node (node (node (lf 385041) (lf 3162411) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 128107668906183) (lf 15772475619)) (node (node (lf 47830836387863) (lf 3424599) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 62127843418185) (lf 8389533741)) (node (node (lf 6241361941) (lf 10200743941) (lf 6241361941) (lf 6241361941)) (lf 105016045559963) (lf 122609976533143) (lf 1859795)) (node (node (lf 3557138469) (lf 12080783412) (lf 3557138469) (lf 3557138469)) (lf 5033730115) (lf 121510733455517) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 16912621692) (lf 127005338443943) (lf 127005338443943)) (lf 5704851525) (lf 14967070935)) (node (node (lf 1187977) (lf 3440955) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 138552693194836) (lf 4228243495) (lf 4228243495)) (lf 120410416439491) (lf 1071984270166999238)) (node (node (lf 88520954929301) (lf 3424615) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163456660) (lf 6107586627) (lf 132507192090831)) (node (node (lf 4228112407) (lf 16107044869) (lf 4228112407) (lf 4228112407)) (lf 4094074909) (lf 136903762026649) (lf 8523833403))) (node (node (node (lf 1237127) (lf 3408153) (lf 1237127) (lf 1237127)) (node (lf 128104984289447) (lf 98967321215016) (lf 128104984289447) (lf 128104984289447)) (lf 56630687899719) (lf 9371950412022486253726)) (node (node (lf 12013723795) (lf 3490115) (lf 12013723795) (lf 12013723795)) (node (lf 3288719401) (lf 131956831289446) (lf 3288719401) (lf 3288719401)) (lf 13758980293) (lf 1117024664621465768)) (node (node (lf 50029859676187) (lf 3506547) (lf 50029859676187) (lf 50029859676187)) (lf 3825639449) (lf 1531274456545771588) (lf 8855513644349823500462)) (node (node (lf 10625473221738958618640) (lf 12080701492) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1135011022429847708) (lf 122610379350171) (lf 69826438225983))) (node (node (node (lf 630813) (lf 3309861) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 119858847760436) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486466154191170060422) (lf 1153043564894748832)) (node (node (lf 117108525670547) (lf 3178833) (lf 117108525670547) (lf 117108525670547)) (lf 3959840803) (lf 7449862223) (lf 129207784521898)) (node (node (lf 837756402579759250) (lf 3441023) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638710399003) (lf 1761367) (lf 1153054011731804336)) (node (node (lf 11476983971) (lf 16107233392) (lf 11476983971) (lf 11476983971)) (lf 4228358201) (lf 68725718605901) (lf 141304359002353))) (node (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 368677) (lf 139650460008506) (lf 368677) (lf 368677)) (lf 128106595131529) (lf 15772442787)) (node (node (lf 10256777031044682629126) (lf 3391835) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 29140480991253) (lf 14027448521) (lf 62129856929895)) (node (node (lf 10537361557) (lf 12080021509) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 999917878962077846) (lf 141303956185305)) (node (node (lf 99517413499043) (lf 13422960712) (lf 99517413499043) (lf 99517413499043)) (lf 13356277955) (lf 16980353237) (lf 3285391))))) (node (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 810742502202318980) (lf 14630469649) (lf 810742502202318980) (lf 810742502202318980)) (lf 14161600707) (lf 139103053717661)) (node (node (lf 1433735) (lf 3227955) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 128656283091016) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 14429642899) (lf 3318163) (lf 14429642899) (lf 14429642899)) (lf 11363446580124630417428) (lf 16174948557) (lf 69826572574799)) (node (node (lf 14832378013) (lf 13422862408) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 14564384969) (lf 140754200363192))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 15503581351) (lf 102264782405656) (lf 15503581351) (lf 15503581351)) (lf 117111747289283) (lf 17114587351)) (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 101715094462601) (lf 3309935) (lf 101715094462601) (lf 101715094462601)) (lf 12819308695) (lf 14295916691) (lf 140203907735759)) (node (node (lf 14966595743) (lf 16912523388) (lf 14966595743) (lf 14966595743)) (lf 95509714816837451367415836) (lf 9150562459341049888920) (lf 8389369917))) (node (node (node (lf 79791760533807327459983364) (lf 3162395) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 119858042454056) (lf 101716705222793) (lf 101716705222793)) (lf 98531217785703672605851654) (lf 17248805081)) (node (node (lf 1220629) (lf 3342663) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 16644915306) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 990906280989769924) (lf 7449960491)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416622745) (lf 121510330785989) (lf 7584211025)) (node (node (lf 1335331) (lf 14227767303) (lf 1335331) (lf 1335331)) (lf 8523341871) (lf 122610245001371) (lf 1720444884026638398))) (node (node (node (lf 1286277) (lf 3309863) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 138550545711156) (lf 129205167038635) (lf 129205167038635)) (lf 1477220814650114056) (lf 811075)) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (lf 12148170915) (lf 14966972619) (lf 876621)) (node (node (lf 1946378261) (lf 1105925) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665770) (lf 1540278906820018198) (lf 1007715)) (node (node (lf 1351717) (lf 17046683655) (lf 1351717) (lf 1351717)) (lf 11806195463340117327904) (lf 12839492372788972978204) (lf 141304224751857)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 15704342545) (lf 56628003266595) (lf 56628003266595)) (lf 8338874188302428700867) (lf 69825364451415)) (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 139651399532616) (lf 1433647) (lf 1433647)) (lf 12175328513094859710530) (lf 1612345298024710182)) (node (node (lf 18143619768341) (lf 3391845) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447589) (lf 5839167571) (lf 61030076833839)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 8389107771) (lf 119311441666201) (lf 1153058409375531192))) (node (node (node (lf 1613957) (lf 3227925) (lf 1613957) (lf 1613957)) (node (lf 89462576903014139050622984) (lf 119856968712216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 954875284410613892) (lf 122610245099727)) (node (node (lf 5570256915) (lf 3506497) (lf 5570256915) (lf 5570256915)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 630859) (lf 136904835915945)) (node (node (lf 101715631349897) (lf 3441009) (lf 101715631349897) (lf 101715631349897)) (lf 104465954128038) (lf 14698569923) (lf 131407411994799)) (node (node (lf 12819095703) (lf 1105937) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 51133398212635) (lf 17181941948))) (node (node (node (lf 7379454313395251101828) (lf 3408159) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 16644374568) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486189767) (lf 17248788697)) (node (node (lf 29139004497941) (lf 3457353) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833321) (lf 138554572243056) (lf 132503030833321) (lf 132503030833321)) (lf 6376005711) (lf 61030076801067)) (node (node (lf 102814874558611) (lf 3441021) (lf 102814874558611) (lf 102814874558611)) (lf 16711622809) (lf 119311307415701) (lf 141303419363561)) (node (node (lf 2886000675) (lf 14630469639) (lf 2886000675) (lf 2886000675)) (lf 12819325087) (lf 999920078253801626) (lf 140203773386943))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 117660227125306) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147973) (lf 6913024035)) (node (node (lf 7822230220957885309060) (lf 3539285) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1466515) (lf 16040845519) (lf 925773)) (node (node (lf 4093911069) (lf 1187845) (lf 4093911069) (lf 4093911069)) (lf 94905178124557991190806554) (lf 122609976631495) (lf 811059)) (node (node (lf 29140078370853) (lf 11274616849) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969377509408) (lf 14832853149) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 2031633) (lf 11342766243) (lf 11342766243)) (lf 5704818755) (lf 69825364418639)) (node (node (lf 270353) (lf 3178809) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 128657088397396) (lf 3154468903) (lf 3154468903)) (lf 120410282221763) (lf 131407277777063)) (node (node (lf 84626873552489231146975240) (lf 3539301) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 846777897163571348) (lf 6107619411) (lf 110620845065368920025317422)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 14564368537) (lf 8389615675))) (node (node (node (lf 319495) (lf 3227927) (lf 319495) (lf 319495)) (node (lf 10920724719606218145800) (lf 16644243480) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 56629748359235) (lf 140202699612319)) (node (node (lf 12013707411) (lf 3391811) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 630853) (lf 132506789159081)) (node (node (lf 7969822190145161576584) (lf 3391859) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465551376534) (lf 51132995624981) (lf 140203773452463)) (node (node (lf 1318945) (lf 11274616839) (lf 1318945) (lf 1318945)) (lf 851282596235411612) (lf 104576584816600607743361050) (lf 140754468700348))) (node (node (node (lf 237573) (lf 3211553) (lf 237573) (lf 237573)) (node (lf 58827831877675) (lf 109963242962996) (lf 58827831877675) (lf 58827831877675)) (lf 127008023109831) (lf 999920078052524192)) (node (node (lf 83418980732527781374738436) (lf 3195211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (lf 7449731147) (lf 130857656139978)) (node (node (lf 120407194820755) (lf 3359103) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 972894631594852500) (lf 141303419314385)) (node (node (lf 11208532131) (lf 15704342535) (lf 11208532131) (lf 11208532131)) (lf 17114325167) (lf 51133398294605) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 3195179) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 131953878499386) (lf 3020251173) (lf 3020251173)) (lf 128106595147913) (lf 15504007363)) (node (node (lf 47830836371475) (lf 3473751) (lf 47830836371475) (lf 47830836371475)) (lf 31339638579237) (lf 12396576851988690042896) (lf 1024077)) (node (node (lf 6241624093) (lf 10201636888) (lf 6241624093) (lf 6241624093)) (lf 103916399648939) (lf 999917878962176198) (lf 1859763)) (node (node (lf 88253503491431971867082756) (lf 12482723857) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5033746499) (lf 139103053766861) (lf 3227907)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 17046683665) (lf 15503532199) (lf 15503532199)) (lf 5704884293) (lf 14967070927)) (node (node (lf 1319057) (lf 3506491) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 139652204838996) (lf 7449468967) (lf 7449468967)) (lf 129206509461699) (lf 1071984270166999206)) (node (node (lf 84122774184073) (lf 3457383) (lf 84122774184073) (lf 84122774184073)) (lf 12819308723) (lf 6107586579) (lf 132507192090799)) (node (node (lf 86441664369572614550798358) (lf 16107217008) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107765) (lf 16711885001) (lf 8255266907))) (node (node (node (lf 1368199) (lf 3424537) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 102265856147496) (lf 128105521160359) (lf 128105521160359)) (lf 56630151012419) (lf 14967087321)) (node (node (lf 14161207443) (lf 3178821) (lf 14161207443) (lf 14161207443)) (node (lf 7583703087) (lf 16644882534) (lf 7583703087) (lf 7583703087)) (lf 14832738507) (lf 1080992019110232232)) (node (node (lf 50031738724379) (lf 3539315) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 1531274456545771540) (lf 9372026984762365821102)) (node (node (lf 10805829789) (lf 12482723847) (lf 10805829789) (lf 10805829789)) (lf 1135011022027194524) (lf 121510733439179) (lf 1720444884832075870))) (node (node (node (lf 9887797121271134814212) (lf 3162407) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 126455917625396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486466157489772093574) (lf 1153042465383121056)) (node (node (lf 117110136283283) (lf 3211601) (lf 117110136283283) (lf 117110136283283)) (lf 3959840787) (lf 14027448519) (lf 1071985919098699946)) (node (node (lf 981871590655615122) (lf 3473791) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064422427) (lf 52232641470487) (lf 1085498367650955440)) (node (node (lf 12013854883) (lf 2031623) (lf 12013854883) (lf 12013854883)) (lf 4228358177) (lf 68725718605853) (lf 17249067261))) (node (node (node (lf 1302673) (lf 3457327) (lf 1302673) (lf 1302673)) (node (lf 499757) (lf 116561655005256) (lf 499757) (lf 499757)) (lf 8560262142083443769540) (lf 1053968771877191842)) (node (node (lf 10268893331) (lf 3490139) (lf 10268893331) (lf 10268893331)) (lf 31339638464533) (lf 132505178595529) (lf 69826572574827)) (node (node (lf 12684861595) (lf 12080685108) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 999917328870719638) (lf 141303956185273)) (node (node (lf 99517413531813) (lf 14227767313) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 14832803997) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bfc253494b929a252a3a3c74708d5218e4c689a1000604540cb80f100ae00044b280fd106a1fd4424814710c625e4593899506b606dc4b78025004600845868b6d12fa0b5c183888d100621ac5a7822e96db16244b3801f05c62d441a48331044e08945cc4b2792f21a1c5b68b2713512e862c28788964f009401180210b122c9c4be82d7060e2e7e446880310d608d2593c02500420d243c48b9d046a2c9c4ab4b6d836e259c5aac5890fc6189c32e85790afa14ac26f878508e2116a431c34d10c6265410f86af06662db422a8adc918b009c0118b5490c71a1c43189a9069a0d6c01280230b122e6c4be88c5111620344ab8789173b1fb43e0870113392e6e2c4834d12ce007c1718b510662086c10b8b9987b62b84314857890c706dc4b38862961b16243f186270cba15f432c84df08a2130c3c286a70a1522662c285210af5218e2c487e30c4e19742bc857d09be14ac3c286b908b50c06290858104bb189c2bc4003822a065c078825d00060c023fcc5231731000e4bc8209027625bc4b38025004626841a68b5106660cd44be82d50ef20bac5b683c113020e2c185888d1006232c3fc899500061e743d087a3135226644c883d7161a128c2e947f996da009c01086af15ba10cc22584671309000e02b896d004a008c001800112ca0c2c445880d113223c41b382970422218443187f50ff221244118149168e01f25ccc5e90b992256405889490cb16245a447fd8c761ca4048430184ba25e41048115032e03c402b80030002259407e883510721fd43fe884910ca051c0a482110f460a7414b8b9712fa0b5c5ae888b101a22641804b9785c60d141994b958a822e4e40488ec9723200c4878684971f1a145c6c541122624cc4754b8b91da2e264858892970f232c5c2c94d11cd2e0e3e08b7b11912e061a9878a96ff0c1c3428b7d963222425bdc95912ad2de6376899c96ef10ec3454b758cc61a125b9c7e30fd226a43c889a496e326043cb89a496df1fa43d74b6d92ce007c17782ed00392dae4b6800312ca01f4109882316bf2504431430187160d9a12ec25d041204540cb80f100ae25b40128023004200044b28b5f13422d444be8301047221a4435880d1006255c4468b591302051c1758b6310920cdc26487f507820f4441089a900fa0a7c3e0876b060d2d665a88b5d12f9231616b83068603082402b896d000600044b2829106022d6410988c500fa20843fa884916d3051c3d18148860308241f1829116a225f402b896d000600044b28b590426231403e88210fea21240a382d707ca0c045b3c36716cb203444c48c596a225f426483e516c6260416b88c506021d9c3b4880d11e224641b24b6385d62d8419b4b5980ae000443087f51092051c0a487a316b12d864b78967079e0f340484b5f84ba082408a819701e2015c01280210002259407e88350fea21240a381490f4626845a8897d16ba2234401886b16b208e25aec2d716b70094011830696b30824462cb5112fa0b5c1f28301101a0f8c44c83e506cd21ee233883790122342386c5fd0f590d96221856309ba1a2a1b1c8f5128625721afc941118909760cb829704ba0d941af836304120454078805900ae25b4001800112ca21ec0a4870d131a145c41b8301101a23c449a8b4700fa20843fa887704be2d4e3358772968f145c30684430ac50c06012802311160c045a948378a2e0a5c104896d004a008c0018965132a084c43187f9104601f430689a116a225f4180888b111a203440188f1126a232c5ac86ad0ac610cc35086610ee51c3614b820901e201644b680250046000c00089650aba03f441a883710721fd43fc87fd10ee208c432825f00fa084c335870d13422d444be830111162234449880d1006202448c88cb11da2d1c5accb4513092d1e2c68b4708661a2a5abc5d50b652d1e0138023168e15ec4c4850d0a812d562888540968f14842c1857a968b009c0108b4690f70a5c10480f100b225b400189651092212c3fa87fd104220d4430887b00fa097c5a28b5392fa26845a8c2e306920cca5a7c2c5133a2d362c48b4b8d4e2d263f68784968b045401280230602222c406891916892d1e23384cd08d52d16001800112ca03f410984430cd61c34345425d80b2015c0018001028e0974425892510f52d0e16b839506052d064ac8918967f10743424b3d8fc62cee2d18788967312fc3d64b378a4216142bc4b2f89da2cba59ac26f0dbd2cce10c86af0d412cc638c86de965f0adc0484b2d8fc21f42595c67900392ca648c8b2792b221a2592c77906f21732591c3d507a60242590c7270fba1f4248fc933123d2c7e1e883829627204c5894b1d870606cc2e64b1b82b6173258cc80712252c5e20e853c962b2c144784b138de2017a588c3d10fb12c3e1758382961b18dc31a8090961719d43bd4b099006239c29f4b07819a14fa582c80d11c92bc600481f515e12c0e2fb807096030bac1c04aff8e661cc40484afd9042205602f87f510292bee37e868c8fdf1fbc0044af98cf6128c36e4af78cf619f400e4af581aa2bce0048af180be1fbc4a2881295df0ebc3da4aed894218d42e54add8eee2b72575c4510aed2ba6004807d0fe6251c4104ae7904201f2572c805129d2b8e20183ff0dad2b86295852d00392b7e081857a95bb087c3504adb83f60c6256cc0e50aad) (ReplayFast.packedGroup 6 0xc540eb8ae086bb2b943d440fd8b6a264202cc957101a2434342400381e2065c001835d01fa268448088470fe2228c02c833d17d625f45cf836113520f443ed8b7086c31e445ed405982761dac02c8057004a008c010811b107a20fc4018805111a22ac183897d173e0f041f5838906c226041d38b1f0f2226a2587cb8d167d0d761ae89a09043009c0128b7486bb000c078882107822e7c1ae897c95cb2b94447435d878204ec19e8b9b07120d745878980904303f4001819701e220845c189a90fc62fae19c802700420cf41a0897d12f22d4410f8787132a1ae44c2887b97d610f443d892097732b944744b8381e2065c00180fd10422ee45c14bef8e022fb6331868a97d7082410f86b9132a261421e8be98cc61a3a5c1c339004e008419e834112fa25e45a8821f0f0e265435c86b5130a267421e87011706119a5bccb7913492ee6410833d068225f44bc8b51043e26545ce897d12ae2034472820917722e045f2c595174b2edc4c4483b8cc61c0434648218046008408d883b107e21044068805100e255c455886f119e2e945d5897d173620845f289a897cf087c34f4bab804e00940108b51069208243c38bbb046a2eac4c24be582760e2458f898107162eb44be4b1f85d62c7a410c0210046046c41d880d12ae20fc40288ab10412eb65a882091759208641083ee974b04ec1f583ef104226a43ed89a5174a0e3c1e889809043015c4b6800112ca1f0c3e086170c1e0a544104be1804e009401087890f0a0d3435986ad12f226744ca82c50cc608e43428b5d979621aa424c7350fa120d6228869c8feb087c5cb40fd80ae065c000896501fa20d43fa8849028e000c07889a116ba0f041ae8b9f12fa0cf45cdc0250046008408d830b17a220f23fec7d30ffa1f525aec9a100ae065c000896501fa20d43fa8849028e263400180f116ba2e6c5f04be3856602425f0c33d17be25f25cdcb5d06b60cf41a0897d12f22e6c5eec7e313512e6e3dc8b9a960b2c144ab4b5d8046008408d883d107e200c402888d11562d744be8bdd17bf16245eb4bdd87d60e3c5edc7e913492f66353878497af0d243c44bd597a222a25e9c20916a1134626887be9777009401086b917752f464a6888c918b1504462850d13222f3e30e8578979b232c5e5c94d121d210e485884297931f0c4c2887b12c12f1e38087c0978b1acc3c24bc388a215f25e0c4290aa52efe4a28846977b1ae45c04ba98f8613743e04ba587120e7c1c7897d13022da61728382904301f40a4882116b3251c424490180ae00045b4405b80b6222a1f1c6a7045106d62b184db0f7d045638387be80b720344ab87c2800706d40018115036e04ec078805b13422d645d2890107c626a25acc76b004a008c5ac8b9f135225f43c88307175226925d2c9a50f2e1e444c083d113510f8e3ce879b0f3226044c8899916c217b430f84a10b9d016e0da8003022a03c402d83e307be2e925dac3ad07052e961e08025004600844d08b9f12fa0c2c4468ba510061f8c43589a9045e0f144bc8981069a2ebe175833080b7016c0da8003022a065c0788025004626845d789a5176a2eb44be8ba5073e0c2a5ddc23512f12ed63f687e3133a26a45d98bb512f92ece0128023073e0c2c4458bb311192ed63f189a90fda267409d805712da00044b282e316a20d245da8389071e0f944c0814716c20e1442484c904aa1fd4410807d0e121f04151895f126621fa5dac7e313521fb44ce802500422ed45db89890b2a1e2c5dc8979046a0b1443783e9100e22b25dcc7e31352087c35c8995130a2e7421e866312be247c3474bb7804e008c5d34bb591ca239c5d9c80d1006255c45487c10e931d241f44baf81e2009401187e917522ebc4be830b17630e243d74baf8fd22eb60138025004600845a883490f1216542cf8989130a143c2a088e7100621ac46582351757119c4bc843d043e2652480c7e912de259c013802307ae0f64048862b0fa21cd439884e3132a266432e865b0cd616542cf85d5131226142a2843d11da1a3c404892090c714043b0455f8fd61eb202dc1b501e204ec08a800310c626a40cb805b00ae25b40138025004625944d08b9f12fa2eac4d2839f0616222c446888f1126203440188051012255c454894f11da1f043e183e90f52157c30b860f052a150403e85e5103e25144804bab81e22e7c4be802500462ea4185830707120e2c16a838313012ea63f48ba5804e008c449880911da2e944bc834d0f1216544c48ba78a1e15025d2c88d100621ac012802104692e7e171834906612d8e1c787a896b31f8c4b78967004a00843ea87d30c5618b404882b5066a2d8c1a6898112f22e7c5ac4ba3900e21ba57fc7df0f59218e4d087e312de259c3ea87d30c4218ac316899101222bfc28b8737056a26644ca833716c619ac16a898116b21dcc4458959126906d643181b703692e6631784a10ba506d64c68197027603c402b800112ca2e644d481b501fa0f4441a89810fea1e8c424814897331e443cd89a5132214a42f6861d0b9906d60da862713221f543ca87df13492c36213855290c7218c4d0898d036e03c44b78967173226a45868b549733065c02b800112ca0f140a380fd1092251c41a4b6d8e421f4a5a7c4550afd2c9e30287ac836b25bc4b385290c6217342e9857f036a1f6420284bf09ca)) (q (ReplayFast.packedGroup 6 0x14643f74bf985c60c525eec5130a2a2bca4d6c0c7112d024e5ee89f103e627d40f581f1126e239c0f38a110d0625bc4d68a050b2216144f68a010dca1b9c3708a1d142a2fe42ea85450a7a144c04949ad942226b45008a110cca1b943708a1d142a2fe42f9854d14120c6428b8bf6935b19942878bf70a82031c18c496f94221e043c18bf0812726b44b78093019603445794bf98fce1eb25fbc2d505ca1dcc3d089f897eb020403f83ad07b61f6c3d64bf38be61eb25f8cbcf17752fae37d875e97cb002443087f3928e1fca57ecafd00f92f765088bbb03ce2f745f2878114312f96050809d04a61df450c4be18dca28725eec0a301421d9435a8a18974f034c5d34bdb977628425e9c21f066d204e409805e979f028c050876497771b8450a4bb78dca28425d9c50f0fe3034c29f47ef8fe21fba5d7c43d0ac5254e4a98b930a7d2eb61cf87a89757034c1824b998a522e62493c07d0e2e209c483892696e31dec2058b710b7e1eb246ac94511a90eee1ff84bd085d0ee61dd806b07712e9629185cc973b087c1284b9b8a5214843044b7f8e4a088c34f4b738c021eb25b8cb3909492dae2cf858915012d76262842e968b027c0518a050b121972581c33f008a046a2fcc5f916052cee2d0865c92db113c34e49658baa1ec2487c76505561d6a47ac2170665233e49988ce912f0b8c18c487b8c4a11342be486d85ca2c2a325c2250665015e325813680071b944cc4001800625d44d0805706722cec4d08b730001015e4d0800312ea015c5944833869e1e220c8c3550f11015e000876b0ece009c012802300ae2dfc4be4057934200043b3805710661dfc3be8769000625d4078896f12ce009c011801f032215044c480e5026a013c1208b509067009c012834391d6201c489868480af015c1a189a0904319d434e405791ea2682000c9a100ae000400189750b4623121b0c2090665000602b89a100020d8419d89790d6a26743768bda86c30ce41a1c00312da25d2119cb7b129103ee2c8878a800325f402b89a100020ce45a2877d000625d4078896f12ce0094010801f16a208243f6899d01f625e4162823310d6200c473890f1042013c09a80e5174903ee3be887a800326344d08057067225f45a2877d000625d4078896f12ce0094010801f0002259407d8b9f16a20b8c41983c104121fc444b834304561fb44ce82c5046621ac4368803100a243c4558821009e04dc0db83ed0c960d82410c6ad1041015e4d08057000625d4594c34f1675261638d8b2c80af268402b897d01e223d43f487ed0fc626944ce89a917660f045cd48f580060d3c4ba486f86c6158a2b0c94311e90f7e3478b2904690e9e4ac88f080af015c001897506aa03c41d387890b3a26245db88eb100e21ba1d3c00312ea0d541d38b3d13510e9e02b8b4501e2009401083df0fda0e9c4ce8979058a08e44348561101a26144ab86ad173a26525a2c00312ea0d544b6c5a30f1506465e9819080af2634001897506aa16443c4805717b92406162823880af2634001897506aa16443c4878b01e200044b280fb173e2d4441983c104121fc442a805690832d0448641918d5a21045dd40578006015c4b6802500420e9c4bc823510d621b44018805121e22ac468899d058a0fbc0c881bc91a31a9c410c821132921064808994874f1abc4ca8821074e2e72001c003134120a61d987ae901319ac268c43d0d15133e26784d0900324241f2c07d100220a2001c0f1000603d442088d112fa0cf4468897d16e61dac0128023060e0f94449880911da2f92468cb7317d62eb2437c86f119e2eaa420c00301e221044688bea960b0e541b448d1968a23445cf8b5107820d044bc821f132a1f8c2ca89a913122e745828bb691a323445a2c33d12f9234619c878b16a221ec1a0897890f7009c0108bbd0d5e261443d8994911b24644ac88c8908303c400180f516ba0f9401280230b2a26245d6897d176e23b4404889306160e241cf87af13490f9642081b717ae25f40138025004600843c4878517c20d344c2897907ca08e443588711006202444688e711a20c2c235839f09e6269432f85d50bfa15144c443e5804a008c1f282c50616267444886a7100e265448988208ac3009c010886910e22034404895711a21f0c2b0846690830084011811b1082201c467886f004e00943c48be1069a26144bc8b4508ce08d411c82bd087a2daa180c7770db1000e078898d00062dcc2c4830113521e6c4c880fd8a522f3a001c98d01e203f400148c586721e221efc3c1173d03f62c4896f12ce007c19e834112fa25e45cf8b510436085c570857b0af213ac0d98090800726342c480f1000626345ae80fc860325bc4b386270afa1e143ea87d1165e1a540d28b5481fb0c044c48be1130a2314013802300422394473880d100623ec41e88cb0236119c23581b7086613cc2be857b0cbe182c30e850d0baa03f2180c025004600842908b370af6182c3c48bf1100e2104448811b060226a45d783df06162dc25f8c5210af610cc0138021119e119c5f08984975f10cc5d74bc987fa116a5d7c02700422f845e44b9b878a2ebc4c04b838e261efa5bcc3490f152316013802311892dc61a4897c96bb1fa43f68b78963f0eb43da490196ba2082451c15b070d21ce4058872908f250c43643a796f624321b0c3890af2) (q (ReplayFast.packedGroup 6 0xbc2ac4c2f80c22862612c2d706052f6e1a1853c93e30f4419b40638fb61f42030cc6500c217a403149198fc21e123b1c5d516c5018e50e88f100c6283436680a3013e1754500850f189619742d1859f13da27f421e876291cf0f0419a476381460284331841d0a7a23944738959129a2464465868b08ce1bb437d8045142a27c435a876294230bac19b49b184de1b72032c7190ebd018e5088061014602744b980650bd2018c4fe859f090e1224225842e80c723c403180610bda2874508855d1362020c2318bdb0e3230c2474c94311d12f6e33a869d08b22f3e25186d697771f8c62c4a118d4e317450a40639422018c3538bba80c7018c3c287ed14223194612406391e2018c3278bdb14222f3c612ca150dc62872488c94312212f6e478806317b61f9c5e74b45864e1e22478c0610bda23c241fc943107d2bde631895e91e3281450c80610a521b342ea85e90b122d1450085790aee30bc3f18107184a27b45108a1d12e626c463489f506920b8c18c877b11e22bdc20481db0cfd31a63c8839f01a60cf45d6894f128623a444783050ee214fa466c943119930ae2c18c2a981f10cc6074c678e9e1b5a5dbc0a301421d8438c8bb698cb17b40304c63923e1a2a630c7990f81317e36a838698bb01842f6891c98b70bbc0ae4c598e561f42627c2eb0ef5303e60786d6907310742a240618d9a028c04f806100ca20e46278609188a2862627c5fd189d315e21e8c558ac61a2c629c91f11ed31465b887be989f1b340518839013e1974626ca1d1432312e3f68c309893011411a4c478866158a498c933126131163f4865c97e30b943bd4be1894a1b725c4c5210aed20e6366864f10722d1450c48ed91da2e241824957878a1f0241cc64f14121b342ea8517143216542cf8a0113fa107429e88e512b223ec48c8957107228843cd860f0b662c542458a0d17e2309c5f048398fa21bec41c8a0d188710f45f64c418e0210f461fc86f0f7d30f600b801b0a6530ee16b8304987325344738b1690731c843958bda9047208c03e40f980fa2094492883901f130ae2908aea95f700640ad8afa8d9b30ac50e86cd18612d8e3cb8b628d9b190c3664c158f2e2eb2366cc2b0d9a287460a871b176d20361e887d28d9b2034366808300fe17a431e4c378f7e1bec3b04c3581ca04e2406c80d143130ce11987a8923b1bb450e480d8d9a161440686430f1120363668627144230ac50e87910a42182c2ea834913ea0e7c3d48949101a255c3df87c30df60f144fc82eb123a28543f68c14923b24743808a1116162832618c6ed142930be04f809d020630b61a78136985717f43664c238dfa19ac3454c1797620c0a60ac0a301421d82401cc1d0ef51b3640186270d99302e2c8819097e31bec3df491d8f32302a489c4510d5a163424348078b1a1e2a402c0d3060d1b365108c231006280430585d50c7e190c30e8a090a221e6c50c87890f0a1b345eb89f5100a0d344f84805941a198c0f98805142a1acc4fe841d167e244c40388eb0a86034c5f848058456283433187450d7e1c04051809d069e27b406987bf12ae2574406880511ca24742a18c170d152dc64ae8ae192862472366c785010626c44b986a7142a1b8450886750d9a0b543bd8b7115c21b7413789f905ae3052366c5110f121e1435689fd0d5e27c43d7838906721b3460a8c2983e60c0c5be8b3e8d9b1e2419c86810f5e0e245eb89f50606222c406879b11f624d44ab85b30ee61efc24586610d9a1bec36b8a10984f19d436b4c2580c225cc081810701d5308e401806500c218743044c1d802e006433f4b2b91e6253449b4b158a1e10f420e8563162a14f2478c9b112e619dc59548038c7e28643218789140a280430585d50c862fc45eb89f50672143c0698bff11ca239c475880d1006201c478886b12260d344f88785183a158a610c1f30615307660e8a0d0d5a1a9c4fe8a15183f01140f98900983b10cc051809d087a27f42408411183707cc5ba4c19858a08da60bc4110866120260acbd713e92fc61a789ec97c3284403186e117e1018e508806317c1301e310865a80c7018c5088665182a1b8450a86b313fa2cfc6034c159226201c475877d0f5a17542cf859513fa280420e8c138a1e14f2608c1db0ef5303e37d868a981b0d345ce4c0b8dfe1efa604c53102b9301e2ca8a0097e32fc450a4c05869a0cca5f8c6e517e21f9c50e4c0386a61e1a5ffc50f0a7d2fde11286a497eb08943504afb894e174a4b7c7dd0f5d22c63f5876090171f743d643e38cfe1dea116c80b1161048e21e80938e161a2a031ca110cca079c0498803107a21ac454891b143225bc57d89f103e627d403182e5062a0eb45f040638cca079c57d89f103e627d405180a100c6018460280c70b12281411689ed0b3a16940918a0113fa143c20e854111ca203449a8bf7062a1b845a88331077a2fd450a82090f561d843c386fb0d2e2ffa116c9f1180a031c0f3808100fe26c4031806112e604341a08c0305c603c418a8389077a2d44198820907820f6c3ed8787045a044c11b8595058a03ac50a801707c508b61a0811b045a0f9a602c1e7112d25be4b78a1898070464022859f13f92bee050809d0496094c10486b50d5e285457d8a0c97f30d245fc4c018e161a32049c09314312ffe3468a0c97fb105421a846697f7) (ReplayFast.packedGroup 6 0x792672c2230d49338e3728ac699c309bc36c4cdf89ce1b5a66ec6a90d39336e3cb879314e93366020803d0af5334e275846099631e543c98ab0980319ac6004c85835a057263fc6e5159527a637689e58dca2b124f0c02d00560c624eec67d05ce1dea4ecc7970f2229f24eac52513a319ec3bd49cd8362042a04ec4250901013e04e804e939319ec33e801c8317155c0c58552938b041c19849c18f2a1e5c53849bd85021b624cdc01705d2266a4dcc69f0d4a11d436149b580da05724d7c041007e1a924d3c1f31685266e06f899386320c5c4b9c28b040125ae29184a3093616ec215855292cf16644acc6ad0f15253616b833b128f07cc18149458946103a00ec99f003924fe4c7893e927b262c49e493b934e24ea49cc9a3127124d64d589349267266c4994925930e2492485c97f1215241e4bb890691ff265c47f48fd92f623f247dc98311f523e64c988f8812325cc04848d792e2235a01dc029007500c64b48030914b007c4524943805a32c24a0c2a519a5013e014804e809700a4025404d80520132023c0950066011a048c96b0121005600a80908027004c04840118022024200ec9dd003924fe4e6801c927b272400e493b93ca007249cc9e1003924d64f4801c9267276400e4925938a0072485c9bd0039241e4da801c91ff275400e48fd9372007247dc9c1003923e64e8801c91af26bc00e4087810e0072042c08500390106020801c807f00fc00e403b80760072018c031003922964b3801c8113022400e403d807a007202fc8a500bd01f6483807c8013241c0044811920e204240cc92510311ffe49287fe8ff724943fd48279282209a3fbc9410fed216e4a0885a905f250441748bd928e235a43bc94710ed21d64a2887490bf251442f48879286221a427c943109d22ee4a68c7e90a3253442848b9929a23f244dc94d113521fe4ac887e9057256441548b392b223ea0cfc8b3033d05e64598178914322cc450484591662112426c90b1099209648588248163242c05848b7921623fa45ac90b11f10fee49983fa854724cc1514773927e1dca444c93d0ee5221e49c877290ff24d43b9485392761dca1fdc8bb07f5214645b83fa909f22e41fd484d917a0fea415c8b507f50b8644482e0904f221c17042a390fe0a8a0cfc853033d2096428819e903b213c0cf4179909a05e2058c82b016101f6413807c9033209403e405f903a017a40bc81700bd1ffe40c805e80131ffc00447fb8ff600223fbc7f700112cd633e8b348187010464240c18182030a57dc53115f5335e37e8808990701046414c8d85da32325dac2e517692dfe33c8b7e966319d459842c781320b1a0dec0970379035e01180d683ef00940fb4211806e0842109c0370425111601c8444888f00e42234421804e108227bc09b09ed2cce33c8b32808f008402344f9813613e2658c2831961334e0508cd2979301045e44b5d805e2d72230c04108c11166020845888bb010422e445f8082117a22dc04108b510b6017842c809f00ec027450b8146142a074c02b01d103ae01580ea81db00ac07642d181420b420e2c09f0389012e01d804a809b00ec0264b2f80822cba085c03d021503be01580ee85a702841694207805a081a114c03f045110be017842e885700bc2154431805e10c2102c02d040908060168200840700b41014c59897a31621ddc02f077533562c4878899a70a041694cd185d6323a667c06f077d2d4e22b86a4926f253449b8b52999b128436b4ccb894219d439686d6999301242434cc7894213c2662c303111f250c4474cc38c1e2a4a660c1ad070532fe1338380903f207c03e4cbd892a1b5a65dc6270fa932e60ba83049037017c483881a996f183c28b8562996b1de41c147f38fe60022180c301070132ce13683809963076410241df83be07741c04caf85060e02656c6fb0fb132ae156838699531b9454b478d8d7216343c64ca78e161efa652c26f0701328e2088684994311242bb4c9f8a521dea64dc433193532763708a96993713cc24048078d72201a64cc6b90f15325e54c86ed1539325628b8a92992713cc2434803855a1b62061c0c3100532463768a98991f087c1974c8d844a0cda645c1af03662cda644c6190f852fd633c8bf4990f1dac3b78af70f81321622c84df09da1d7a641c3cf165d181e303860500e13206300860300e131f6036806f076d31be0d983da92df0c6418a818901d522661c78a748ffb22643fe803d007e2d444de480b8d6a300a3fec96f10161f843fe8c7d0e5231ba63fc9370ee531f6405896f18f92e1e5c38466979b2f342334c7d87b202425f1c03f17c528461e88a1098f71ca41e987d292df18e459048998fc22c8c44c896e98e700ac017855696ab144458b4b238b1a2f1244ccc730fc2202c63787270e522c8c38d872107122d544ea89d90cd622625aac0910c761f540d281af16a9226601e8041138a22644dc4c7983e631de20e8bda98eb0f643ea4c738fc21ad4638c5890f092c8e16a82d7164531be3f086270fa1226619d8c2911322722636c2a90ec123c629085850aa9202e2ae88f110152c8e6378b23007a00fc4f84b2381222c8c6364c6f938202441ec8c6d8c761f52635c9e1012131a60d7857e98c717342e7840b094d317633186651575207e4a2881e98b30ffc2534b2b8ee62cac2b14c318056)))) (q (q (ReplayFast.packedGroup 6 0x2a9a000c023004200045ad8d8912e934c63ce83c50f86257419d8d829a2b1b3c0ea48c58c2e2aa2367c6ed159913860a2813f01ad075669886cf14a229343f484e103aa1624522860f1c0e291a43bc54107972e4c44441d58c161fa44db89ef0f3a0b5c70383c50716231452386130c2a183c5228d151486144469f888b17a22d945bd887f11520d9c1e587c103aa0fa457386ff058621da69fca4507160b5c69f83049a870afc1f444e18f3a0b5c1e2838b0f86257444784e10b4616545118a4317570cf45d544e18fd223142704d3f81a6350a270c38b078a1e7416b87c312c608b44ae888f0fd20c141f580c7036e138452180d31a7d13863f485fd0ab6197c32c84e109821e1423c850a8d9f34c43ce82d700b61b3c4f18a1b159e0f141c5833b1bb11b3e367833b129a2f444548dfa9a2b1fa42fe8e0b166e345408e86589a2b1fa42fe8e0b166e1964059818301d11b3e16b89db133a284c1c586cf0b4616542c48a3515322a9c6e8860f02c91b3e19d838b078a284c4ed87e90f3a0b5c7038ab30c2618543078aa71a2a222c5e88b6516f622a41b383690f820fa42d8829b058221fc57386cf03aa21da68ac7e906760e2c16b8d15153237446a08a349c4b23c42ab85fb1b71388e1fe842a9c43148c2f485549c3f1b84552480181a635ba30dc8010c35387620284e508b137e619d8df89a2b17f42908d149c370cfc4024e1997161502698cd31149d385e46e84f69c2b18a43128d509c27031c2a04dd99bb237da708cb1910a5383e04d80990e990f2e3ce83cb0e121f02702c1f31ad91b363668e049c1b00ac017898b0bfa156a366c09f01461b3432f4e0b8bfa382629085549a6325341e28d309c0f17b43d64e05813e028c32e4e03807200d42b34e018bda187432c4dff80be238a6fec5b90b66051409f85d715e537ee1e28df69bf31e741e28df71a421f0a698cbd1115234c26ecc8ab1152229c447889b16f60e4461283691bb20d9a6fbc38b1a5d2bae2c38aea9a630e2c6984df58d161db42b14df38d4e1e2a6d2c2ed1b4937c63768a629bdf19bc105868c9bdb154c6f5c3ff1bd312f42154de78dda2b426f2c43d08c9378e288853c9b9b10d46e64de18dc22b2a6efc5210b06154a6eec5230be615526c6c1d51b19365e16b85d50b5623c41b480c71b2d376e44783049bb32ea43e081e903360a6c57386ff10ed375e25e85d09bab1bb45264ae595ca30526e9c6b30f15374619f8baa9b9f2b941824af78e2610ec57b8b829b9b14642b14dcb8ac215aa6e4c3a71191371e37689da9b8b03c46ab4dc38a1e158a4acc5a512b130b60818591185937062d286ad1b7f0d3c3c54dbd8b1a2baa68fc3c50716347a6ddcc850ba136e61fe846f085536a66d485ca9b6f14c4177877a80b71e7402d4db58cca2b1a6d9c6e1158d36c61768daf8cfa1dea679c79d19e512b62da84ad0b7136b602284669b5706b40624da9835a17426d3c2270d493696110832e9b3f05f405a80e887270b5c1c94cb98df6367a1c9c3931971368e25c881490ef21dc12f4da187160da26cfc2550db136761cb827906cd366e4fa8011002a004c4854d9985ae0e5460a84b916ce36540b5817506d2365e182888f113936562f287ff1205364e00988fc9b23004c49c4b6785ae2d9a6c7c0a50a3615926c6c6cb04bd362e08181349b13224c42181189b0f19d434f4d85909605226c1c88f134d2d9e1c8827916ce222a583c515160d360648f88529aff198c61441b58c2e06d26bec61710de2e0a6bdc6ed14692d66531870114bd242653086ff14c5046e068811a90ab1074233458f8b1e34da25ac6690cce1fca0b2c33b07160f143ce82d71116224c5e88b6516f62e4c454836906ce1f043e183eb07d2066c14d84dd02ca0b0440f8ae707ca21544098b59121206f40a4861b01a6146c5ff84b50a8135e60ee82709aef14a42c88d369aeb143c5564d7385da0bbc49a4d71844a115c6a84d6f883a15026b6c095013208e26b5c41d0a7a1db459f4d69852a0a7c1184d679aba097a6b2c0cd0a81358e2c68d0c9ac316444bb4d5f8b4a34326aec5130ce319c44434d5b8cfa356613286d89aaf143c2b24d558a1e221a6a9c0d50609354600a8011007d353e022846a9a9b1b845664d4b89ce316267bc5d719ed352638c869c914322844b1439185ae0e4229cc3070eda14e43424d4796fa0c1a6a2c5130a2a1fba6a1ca231a831644419451f8a3e1fda69fc833144534f63708a4c9a7716143c24d399416274c57e4d37820615e269ac20d04162ba2699c4f30ec134c65278d1f159934be16283e89a2b34542aa4d2d82060cc21c8c3911a5707bc1814d29847208dc0e482129a4f181c3d64d25858a1d3268ac0c71a2a0c12691c3630f7d348611689629a3f0b1419d83e89a3b22ec4ad87be9a3713b422c4d1989e61bec3ad4d178eee0cc268ac3890f6d344e2ce88329a2305145794d0f8b32343635687849413282400a8011002623e2685c88b129934262d288329a0f0b5c45d4d058dc22b3a67accf5028d340e3ce87a315713406176822899ff22ec4ad4cfd85ae33ee3b98895129933e62ea87ac99ef107c29e405b878a016c4a64cf596b22b9a679c3c50f8525361c5894c99e31e743cd8a7099df098436d4ced89c213ac2434ceb99b210242bd4ce98dca24ca673c2b1056a) (ReplayFast.packedGroup 6 0x34005893d0b2a3832716c6e3003905de28880d31c5905be1f7816f07d105ce3ef87d082db05cc1f5817102da2ffa0b9c17702e62ffa2d8c6170b613a0631087d49cf309b436c49578f3a255a72ec791175938663158b209ac318b4048430d801e0034005830d1271306e394872701210c361868e7890b3351442c81f6915f20dc45749478cce19a43f7430d80160034007894712761fa4186425380d200a4016824f04a60a9c1694c1783e6107459f83070eda38621b8c00f001a002c35386b511fe306c47e430d861a0dc419c833d1ac21e22186c30d130e0dc472e898b083a002c006800f128e24ec16a8c171d02241c06987ad0f5e17541c48e8591da1512740c5911cd70d5c3c44c17861a261c1b88e5d1316002c006800f128e24ec16a88fd03e639ac48b8895182d39ae0f9841d05aa2cfc3b687ad0f5e17541c48e6a861b002c006800f128e24ec1b8858d0f120c343d74e77858a08c26c5c00f001a002c3a54947873e0dc472e898b1b16251c16a800f001a002c6bfcd7f1cc5362e73b833906e20cf44bb802b0052362a73bc94706e2003c006800b0b22241c19f8e6d12f5251e1b8800f001a002c4a383390f161644732c33d120d251e1b8802f0052251c2c684890f0a1e2c1b88779064619242bc494786e2251c448889316322e4c7328e7712f60d342c4878a9cef0dc472e898b130e10740f986850eda1502732c987128e223c4a783711cba262c16a897112d2003c006801f0016034c06680d512ee16443c2878b06ae23f41cf8e65185217845ddc6f91607199c3348af2928f0dc472e898b05aa003c006800b1606034c4bb85910f160d5c47e839f128d2c0e16a839f06090dc616a800f001a002c4c78371127639dc740898b05c6242c5dd89071d0a267c3f68b030f0a167c4c3841d073e3922581c0d3001e003400586a70d661ad447f898711fa07cc183843d008a034c28788911116224c46783a71726210c2348baf0a7e2c0c279860b0baa06dc743c65b0efa195a742c00d0016003c1b88e838dda24ea6c4cd89060d2eee1a785a3001a002c0078371177624ea740c7791cf716546394e779cf20ce4005800d001e0dc449d833d12ee168c5ddc7890e971fb473143718fd20dc43d6430d861a01a403382eb076d0dc63f4898f001e003400585d50bfa17b44c588f906e21d2c492859f1a1a23fc331800f001a002c175834f1306241c3d18e7a8e9717f44c5898f0fd2002c007800d0bda23e41b8850f0baa107429e88e5074e1d2c3c2863f1cee183c4d5831f0fa91d2e4c785fd13160dc42ea8bbb0c161d2a5ddc3710baa263c2fe898b0a1e1fa4005800f001a17b447c841d1d02265c35788fd1d0619944998bbb1356183c3a5c74b069e25da741cbdb03e61ebc186897e9d03143c20e853d11ca2d04331843d162a1a2c30786fb0fa226aa1b8c98f0bfa262c005800f001a17b447c85d50fd21e242d1859f0c7e241c4c3878705aa003c006800b083a1d2c30789ab06e2260c171890b067a0e2c724474b8a1e107429e88eb119e2e8c007800d00162c544cb86af0d4e0b8c47e801d121601146a7833f03e61d2c11c4e7f8dc2007273ec3210d3d39de5d78563132e10cc73b4e7b8a1e0b544448b93176639e6171897e9cef1ddc19087830d4139d634f86a50d5a11621b8c7db0faa0dc43d74e738d1e03d469a4e718e5239be1eb87d29cdb1ad47314e6b86062e2c29e4d7f801e003400586a70d6a1acc47f88fd1afe261a734c0d51ccf107c20b8af29ccb003c006800b16c623ec172890b175a1e444d587e11cc71bb400e4e618cd6315272fc4e70ba139763bc858518e538262c08e089cb70d5472cc0e5062d395e1c4831a9cab159c629cc530d1d394e21e80450d1e22342344e518d661222727c44108862ba2726c3b3076a01c2693c3af1a4d392e5d88e498a1e034c723c8ed0a81391628484869c870ff42304e4187060a141c34e3f8342195a71ec76f060525ae2918e210bd2367c2e6896b0ba138ee0d381c49c730d245a8832f01660f3c0854e3787a20e0271ac66905b2221a578c39f067a0c2c6ec81ed15e138ce2ae868f04120cbc19983d90215352633a8d489c6319a416c88ba9c5f0d241974e2d872a1764715c3051c532e2c29f4e278cee19e44994dfb8a3210d42b34ddf843e0d341274dd981920b6c1824dd5873e0cf4447891106160c0c06780c90ede0b6434286f70df210545794d998852377a6cbc013002a00f26c1c6131705359e38c869e9a7f00ac017855a9a6315ec5e4c4eb179134561838b7d16e930fe04d809508d627ea5b3c5110b692d6e05980e892eb1fac38646718fd6381a0eac1d50536375213bc1cb04ee097a2d8c707087230fa14dc1d51a2a1bb414d439182d6365214dcd3113b6267450983c50722168c2ca8a3515320cfc14d4391942626744ed85b106760a6e1ca879d05ae19c44a78949111e2d945bd8b43060a0e441b383690f822ea40f480cd03360a6c411807d0fee21f46b34671872a1e7416b8c150bc2178c5b38815134e222c5b28b7b06ce0da43e08ba903360a6c57345b186762a64509899d13b60e543ce82d712ea253c4a4888f16ca2dec5a1830507220d9c1b487c1175207a406380a703360a6c411807d0fee388443e8ab304be16c433849759532284c4ce83950f3a30546cc860f1b2e)) (q (ReplayFast.packedGroup 6 0x1a240f9897e8d13003c005800d1316241c048898f0a2e23f4331868706e200ac4b88969003e2dd459f8417124a268c1a4859f1216019c06984f30a1209fc00e88f3123624b41628365195608c43a68d350d1203cc2b34cab81ea32aa0cfc1430786067a655c6111aad262e007800d001630c41b84165801e0034005837102ca262c4d58c31869e24e24d5c00f001a002c1b88cab13550b0616081f1046126ae007800b001a241c048898f11fa0dc4015890b06b2034c13f88cb183e24942cf89aa983f10f420e8dac935700ac007800d001623f4485890701a609fc49688cb06e20d64048898f0d0e307c00e82c500ce13cc3a686fb0e021bb44d5893b0c42018a033c067005e00a4007848909021dfc2308cd3011a3aea60fc02f0052307c7284c1b8a1239420b2c5e918610246007800d00160dc401580910a5205944d5861d1d7a32ac007800b001a241c47e890b06b231cc2c4898b0af215dc06980f1086609fc41e891b02322fbc022899f1d1e24924c1cbcb167d09fe0f98bcb17a22dd4185830704fe0e74763416581220594007800d00161a1c1e886311d321f543ec8c1b003a003c006800b0fbe3a0a0b2c091001e003400588fd06e205944bfccab12fd05964c1802b129a268c007800b001a0b5c3318d8b18e6262c61489250b1a0dc4448891f0b5225c44b4801f195a05944d54cad8a52198c31885770af210cc1938cad0d15362e1c58e568123003c006800b11fa23e40488d8a8e9701143a54d8b9306198c6c58ea512fd362e3d1800f001a002c4a682d7111621fc4d185111d150c360dd80d102f10246005800f001a23e4034830d07820f4404883cd13560b44752800d0016003c485879b11fa0dc40158ecd069e31cc483898b01a6362c4ad87c10df61c044cf87ed10c5362e28881f30cc625c400f8bcb170a2f4445d8b750a7e0c2c25b84170bb60e6c6c5430d8016019c3438e9902be003c00688f906e23a94485830d11262e4c4d1834f18e6241c4c580d30a223a9c29f8ecb12753a96005800f001a0dc4655c34912710c36007800d001623f41b8802b061a0bd40f98cab069e31cc483898b01a63a941854ec792e2007c759c4b7082e362e6c5881299571a1c186800d1d6632ac1144e99861a003404581091d693a4e372893a819f0e94067830a9d13185c5c1480384520ad44014af18a2e2bc2719c1f3182e1dbc59f4c618e1631826f2c4150cce1a126c5c969003e0b6c16c87ee9aff0aec1f44091879e0f34048436181e20d826b0c209049d307e2798509130e10746f24af18c1e15924f0c5010eb5133e26784f886e3003c006800b06e224e23a5c43708cd0dc66c5898b00560c34007800d00162784485874b12761fa43c487870b46167c2c48907130e263c069841d0a1e150447288eb16822c645d18371003a307c4bd8ec711fe198c21e8e3317de26aa3a5c00d0016003c3a5800f001a002c57889250b3e3a4c3c74af18056362c4c58d6113560034005800f13c2242c1cf897112d2007c20e87891d12168c2c48771120e263c069854111ca23ac47788e9074e233c44a894f1d32397437686f90bc2178c02f8af111c610d427c84649ac30034005800f13c2242c1cf87e31ac2260c16b8e891afe1e3a6b0c30d07a21f4c19787d5056a35826c5cecd1daa0034005800f0a6a38346c5893a9dab16543c44ed38b2a3b463f187889d9b0034005800f127139961e48afc84a71e6c30787c2805b1f743ea402b801e0034005802d127a24e419c800f001a002c4f0890b1cca00ac0148d130b3a04e43298d3e805b0ce4007800d001627844858e651d9a26ac129891b11e6268c768800d0016003c19c89e1121600ac014833b005a25ea768c00d0016003c19c89e112160c34198832f01e2040c104898f067625ec76388ff1da620ec35a899e9d9b0034005800f0672268c4f0890b06760cf44bd89771d8e23fc7668ed11daa1ae44924ecd805600a4016cecd00d200a4016824b049e1ad47604ed58cc60c34198832f01e2040c104898f0a1e10f472a4ecd865a168c09a4253801a002c007833913c2242c129833b11f9094e4d183391d9a094c19c8ece9da7143c0178029001e00340058567086610f4492859f09093b4619c87870fc2094a4f0c30d13c13b3e3f687869d9b003c005800d1d8e23fc3318b8517960ce418686b50d7200744c386ed083a2cfc49d89e112160bfc2a28ecb8baa3b263f487ac9d8f00a40168ddf8d5e377a762c50f0acd3b0e2e584ef0dad065639886350fb1064e0c981950f853b0615482d29d7f1f643a787d49d7b040c2c580fc9d77071432e4eb9856608a275bc94b11513ad611483369d670c34197833702060d62758c86104210a4614e829107d13abe26684f89caf25fc186802b005a395a756c41315e53aae3c989369ac318ac6b04ea98bb21e543d44ea78a22176429f4d2b873634aa752c38907053a8e136838689b313643454ea184da0f4c1c34e9f8fd2381a74ec39f07d1354e1ce8d529d371f943e84e998c2e10e42b14e978d5e1e2a74ac4170fed23b606988ed17651ece007800d00160e241cf893b0fd21eca747c6b31d1d3a4e007800d00163a463598e629d1f00bc01485090b0e1222746c5230ab13a2e49e8c738b0a14846394e89801e003400585890b46167c4c78907130e10747244e0d801e) (q (ReplayFast.packedGroup 6 0x1840098011002a23fa77dcd05159125b64b68ef880cf02ec0334d4d9a9a2b1a77cc0610022005400989ae97c701845f14c178026305a77bc84511dd3bd619783c10f813bce1a483169de30bc43bd4eef86060c2c16d80d69ddb15b43c24ed5808a0d0411c4e4385d60f441974df385c6040c1a383329a03005c0744c6585c625bc77080171ce531360728c3986a20c6261bc59d185f0d5c3c54be583b208025dbc59b0aa92886063831c943b085c1974a19802e03b2149c3eb07e20a4c1634a15802e075c4b74a0d97ca0842502c01901d1280661987c093fb16746f949f99ca2390c24349f58cc61a324d5c2e31c5d24760eb82008d9b0bac64f4565880a116a030cc4d00c1106628b860f175d0b0e3a086d8833b005c0ae406180c2280436685951431028e3e1819d0ac902861d1809f8bc61ea2041c5e1083214f2040c2bf058501fe1988d010669018650c80a1144231343668a050a1e319450e80a3013e020403f808300c2167c32d89ab13fa182c76a8a090f2a2474479856501e227d44a788e9162d27d65d68b6313ea27e41e88b9e923b143c61c40a1989a319450e80a30142027c3c8891d142a30bc32d860b186e2814051809f189a30bc32d860b123a28546328a1d0d9a143c4ae85611432167c4fe8baf176e2832775c52f0ef531366328c4c9dd3034c1854c4b81ea18642b241b5874e2dec0da4b1b8a622c6a480c0450682240248ecc65123928165028c4b143133fe5dc8ea69897319450e8c4b19fd3b9e3c887be9dcb1de429680eb0635319663287e914313b8e25185ca98cb31943d6423f8d4a1a7411f86c29dc30c64059896e9dbf102422d4edd8812118276dc337047e0cc276cc1b907d53b5e0ad83849dab020403f80830bb218845044ecd8c163b2e2878c569d6f3adc1f54ec7880610ba75ec15b0ba13aee5b887c09d67154c752c403085533fe2c486cc8ff7145c67f825285c31fec1704e9981ca1552747c4871c861222745c6b51d070d343c34e7b875a0b941c04de995c637a2739c3331d720cc272fc01901d5395e17283151c9b0ea41d580709beb0f4c39987d88ac71abc5c0451996820e9c6fa85630ad21c4c3b685190a3639ca6facb41074e37d271ec35306aa012a70ac8b712c1383629085850aa5147e28e851e9b2f22e43cd85b316ce1f0c26b8199014e059c150881910462b9c42587f7096a051c16e88ba9b171eb44f88d87875e1eba67ac5b90b6606640b58cf49ae324444478e3d0d0935a628485930ca9355e3558d51843a1a7a69fc7c11752064c14a8ae69a4f148c72f8ba499d702fc4e649ed93da004c00a8011120d33663bc832f066606bc0854cd3863202e44b742c385862bf2005c00b1a4d32b60058e4c9903002c70a4c738016365a618c00b1ae1305e0058d50810f002c04340858016021201ec00b007902260058088807f002c01f4c0780163362020c00b008126be00589ae95cb002c67546078016181a4f8c00b190125be005896e8bf3002c2fc4071801601c24d5c0a3013e301a4d1c79b0c1e1efa4cfc5fd133d265e0058779132d267e3d687e91271265e2c28cd8931f05fc0ae498b850609c24c3c00b0df61c044d788fe92ff19d4352497b8c320f243e34977841a35a434641f183e207ac5794971801600fc01e82d505ae27c447d46898d661eca299c59f1a190dc6287827f81a625a2118c1090661007e1a686b50f1d003e3b88c28801b2b945a1400b801e00340058371003e30c44bb41658cea1cbc73c401f86e2003c006800b003e25fa061c72b0fa501a63ee87d28053237c0228d4f1d5e119a00fc00b001e003400f893d021a00a449d8e0d1345019e0d4810a805f06a40af402985ea019c4cb8371001e003400586ed0dca267c49987190cea00a4015c6ab17cd00a633a871900d2003c1ac8c730d4e352434f822705a21d7c28480c2803f034c17a810d00ce265c1b8802b005e00a4007800d0016007c048889112622e8c0b288fd06b21a244b489250b3e1ab424484f30a1208c400e401f81a600ac4b8801f04fe07cc29988eb11de2c6444a830706161dbc1ce8eb30d0914ce0158067132e034c13f837105ea043411583590d1214cc2a04969883a2e34719468983e6003c006800b0ee2143c183893f112225a458c8c17130d14ce13f837105ea04341158359001e0034005841d124a167c069802b04fe07cc033899706e20bd4086822b06b2003c005800d083a24943568689125a21ac0178029091213cc299823183e6019c4cb802b001e003400582c50dc21d3411889330df608246c349698d5a00bc01484510b1a12123d9c59f0f091a264b8801f170a2f44183830b0ee20e74759854084ff25ec0b2c00f001a002c0b2837080cf0dc4007800d0016019c0b2c34d127102461cd81f50615019e343837112e225a4007800d003e002c47e809102ca3b341a4834f1216241c0f9827f127a148c47c85951c1a34fc49d85d50f2a2eb44a78dd5124a1bb403385338a12267a13fc00f00160dc4766834f02ca024429a89ab0a650596007800d0016059447c827f127a39ec49c427f8122263c007800d001623f41b8802b04fe1a2448a8917172622544d18349069e242c48381f301a62ecc18585d50f6509fe1b8802b001e0034005886b13460d241a7890b120e034c13f4689801e003400588fd06e2) (ReplayFast.packedGroup 6 0x19e43bd44938c3e124a81bc7b52061124e81b903b09263e8281dc5cf06ea1ed281cc69903c940de1dd9035936240c2819c5cb0a4610bc21684c108de13c2818c9e91df540be56686ed15a5261e4c387010dfe389c47f502d81123642815c07109361b5a814c1af03520e1a813c43d0a1e119441b8888846b07cc19d82349dc714bc771470f841a1c3c3464fed80263fb2812c4c1098a197a611c66b18453c8e59f8b070a8a3c8c29e50238a46349c62c85d0a0431c7438f8f24a03f304c29e851115413d0e0fd8f42a03b099436e4b3b8a122cea80dc72b0fb140663bb8318863b07fc18e4d11827e344280bc0ff06b140561ec862d0fb1404e0d682eb070e33041428272a0231b8c53b40698e5201a27acc5831eb1403e10d833683170f5c1ec801481d3155c0c580e8a01b086c19a50098c8e4022805c6b108962b72804c6430aa5401e3158172a00b32a454e500382020cd27cdcf9b154d400622a80409fff39fc4994dfd882637f27fec39f07d504c61a5804f02613abe22b8c83079a0f3c7574fef9fd63fba7fdc6790d4a1c8c39280129ff31bb456b4ff788aa1a92699c2bb1a6611a27fac1071fa137866f08ad09fe7191c32287609fe318fc3d64fef836613bc15b8fed8022005449a4feb89de06cc15b8012823706ec08d4fe9820e14b42bf4fe7819607c27f2c72f0e5a3c927f1c7230e4a3c9242dc85b102d3f862518f6c9fbf0b8c1a28c8e9c5b38b44994fdd88aa115c00880409fb706140e24fd9802a0044009893e9d5f3e2477c86910eea15fa235c4671d5e11aa7ebc6ed15810b4e128824f050e0b4a7eac2e3068a3c827e9c3bd00da06140c6850b0cad3f4633c867700793f3e4b780eb1f9b01ac1004fcb8dca2a1a7e4c4df08b13f1e2cb8f770aa93d8e3118f629f8b1c7c166875e9f87143c5954fc198f61f4c3938f249f7f087c1994da38eb20a3213dc27b0b9934fe2918ba504f7172c0a9849b00e105c61cf87911156253c4ae8e9d07d62eb413d8d3f02e2368a5eac3e917aa0c0a7dec34f069a012a7ddc585171132fe1d78cbe9f731f7c65d4fb78d7216641a6878a9c77197c71d86549f6b1e843cf8a709f67336410b803e9f63166435989189f5f1ebc3d6860519590e5e1b7836b05ba0b7c1cc839715e530063858c5118013eb60fd83149a371a7c68d86a09f57177c57e4fa9836206cc6464fa784d6004a7d2c7370fa51d5e3ab86589f470f340094fa18f6a3e7e1d88f9d875e01c27cdc6ed15553e663ba86d89f2f1b945524f958fd6362a7c9c7750e6a1f6427586a49f23183c62b4f8f84c60e0271ec71d0e3e00425dbc0db176d01860308e3c9caf018472b4d8b80c2362a005c061001532b60308cac990301846404c7380c231ca618c0611861004e030801280230184008401580c20052303c0610c0d320e0308c8293e301844f845f980c217e2025c06100950136030804c965f0184597407180c201c27c6c6a90e46113c3514f8b956e094c56b4f8980c2305c00880150026010435145f580c217d42f880709f0f03940c281871cb21de42aa4f85869634b26c8c061002a3642635c0610c6a18dc6354d2b8fe6205416c8d2a9f071f4c78383368987196432e84c30a153e063f68b229c9b01847264f7f85163df60c683bc9b27018400a8d929e17018419986a11e161a7a7bdc1811e5133060d98cc084bb162412e4f798aaa15642c9842a9eef01842fd85ff00e13dd62f885d09ee73dc456b879515713dc63c8879b156d3dbe567879115a13db636e86d7056209c27b5c0610026004400a88fa9ed31b5c36d867d1ecf0abc1384dab8eee1dd40d88daa9ecb139420284a4893f006c24f82729ec7018424d80710bde05342e64f618d5e1a7a7afc4590032042a794c1a91e513d760c181c49eb7099c36c4f59889a15da79ecf3d14c53d5e3858a609ea33d445314f5587b20f5c6cd4f538e4e1f427a8c6e114c13d3e16587609e9b18943148d9a9e97253c4748c1293f327e4123c061048e012a7a4c50b0ca93d1e14082d09e8b02b40a34b87808a2e1a7a1c219049d3d062c485769e7f089c34f4f3d8dda299a79dc4eb17c53ce60e9825e924f08cc67944d796f622cc3e187bf0b660a8426b89269e6f128425184589e6b1acc2cf847e9e671b945304f31897e129a797c1f3147d3cb62e985cb03020572795c6ed14ed3ca605d815c9e4f01843ea8f0b0fa13c96030801118e53c8e28981ed15e9308e6c08c229e43086c1974f1f83120efa78ec34d070e07741144f1b855e1b626fbc94d17aa37da78bc3d71e2d3c6639887d09e2f1ccc3e94f15856e1cf2789c6e115913c460308013002a004449d4f0f890a121c260842e9e1b1b5c4f44f0b835e2cba784c6ed154d3c1e15a8c169e0b04242bc4c1780c2305a781c03f007a0cda6fec7a31bf90a6e115829a9dcb148477249c585de271239dc06102fa01c239cc739011e1cea6fec5111bf907c601281f09c9f00e472741d585ea07526cec7971b3934d601b8d3482ef0b5c0bb4e3985d638e269cc9951a7134ae19d8d2a99bf13bc66f40938cd6024a572c77515c9355e3928d569b071e6c6c14ce58cf233924d8c67d136138de395897e9c1716047054d8d85d638da13cc2791b1935e61568d788acb13942b2498b83b2262a713c6751c4d3c0624284df09113bfe3768abc9dfb))))) (q (q (q (ReplayFast.packedGroup 6 0x40c2571cb5d0a5e00643e7c5d3030206ac0ae437d9c9a0c6a091cbb70f9e148c09187b5075e0ec41ba8dd700e1048e57187cf20ee2edc83590bf216a0df40918fef084a24ec748902c9fdf41dc85a860b0a460f046f590bb0ba21bec2778fef06fe005478887910dba249484c86610cea3bf43e4895d15c2134484f8fd8a17f0f345db506b8f9e41dc2918bb706fa048c7718b1b174a172c043808906ea37ac3da8f110dda00743598d9095c70f445db47cf976e0df409183bb20d63af48548ae321761f3c2778015085a022449c86b30d5a1d0285dc6d70db61dd41bf85d095c70adc5718086a153172c2e7877506fe1b7284cc0111271418e29490989ed306ac04285310b992ede5db812306fa3da483b83db02460df47b490770c4237a629185cb0b9a37ac8409062976f048c1be8f6920ee148c15b82af05523c6c85c8ae31bd21ddc24d808708f611e45db85552102037c06e8ba50c160f5c85d86b9040638ec3f490a8a177148c2aa80b301be031c15990bb0f6a0e2419990bd867229e456a8a6519e60b5c6ed895ca17702cc06f82a9055e0acc19990a9048a0d627b4c3bb20d642e485d908b0b96337c2778ec700de3da285dc3bb136a00542e8842f0eea01bc7b650b9856e33bc7b450b796e2318284ecb1b213a172a85ac01109ce3af2859c2eb1dd53af62988ebca1432a1c5258abb154a428451950a3a1462b4a858c73f1df124264848a68a15f29cc3808a76a15b29e456a81d514c942ae53c8a6505ae0da2854c0df01ba0ee41468070a14f29ec56b81d514cd429653781d514b5428e3718acca14310f46d6507f85c63b8419948af915e119a6d0ce2d12751f3616b8da086fb0df429187cd0246408c0ad909d0b960dd43da9077079a187c00a907ea13f1614603509d98b20ffc04447cd86fa41dc29187cd20461eb48408ddd08f637ac32385ca9e5f3cbc52a509b8b02114a7abcf5714bd426631780150022301a229c57917123c94083845300811f363e69030a12f0d343c447cd86fa41dc3e683db056e0aa484b8ff320464204710509786fa148c047908f98b2172a837c3fd08b140ee05d810a91632b243858ac08f9b18841be90230356420429185cb097a0ffc837437d8f9a0eec1be88b10246425c81d906b0c3e423a84bc55f06fb0df4818509580220072849c5312123398c49d437d8f9a41341dd86b3085a14bc20185d106fa1dea847c01500223ffa844cce9127522c63e683bb024641f42e8815b06fa021c201877a8f9b0eec8358123116242243e683daa11b29d43708a768f9b0eec835908d136a1f342e75089877641ac1ed83bb211a26d4844508d8c6a172c845c52f0a620222844c493002a004483fcce91e2126d600a8011136a10ba458c3bb024641f42e8907f011641ec45886ad0182421e4c787b4916341fc15482b720e622c46a6508582fe3ca2841d0830f3a1e6453a508394fa1e8456547cd8f9a1eb283fc3bb024641f42e8907f2061420605a906699b7336c53d87a1159141fe045907b0d66413283ec52f0a62021a83dc42d086200644da507388f213042184dbb80da01bc1de446f88de0ff42164123a0e6048c6dd90771f4541e60fe828ca0e7048c6dd907720e6004a83bc1b303562e9283ac6e5157541ce839867d1e3541ce0458dbb0a46006c00b902302ba419c036906fa0c610aa832c26903c941461e983d5002536ee6dd8123077641440d98fa2a0a3173c0ac8fa2a06f40dc55e47938f2641426ddc01b002e41943ba842f077601b46dd85caa0db27643ce8a7a9e370adc78d5065824641b423c846f08f6006c208842f077641ac036906503ce01bc00b801302ba0adc2e786d70c1641bc67290750d721acc1038bd70fd241cc62e83c120e201643e15075a09a1ed43d687eb0d7a07ec63e507393b241468288ad6a0e3379c56b506f802e05742e7801305520adc3e687610f5a40c2836c01b08594196832906b836606ac2e75065802e004c5f1815d055e17443bc81e4a0670f641eb80128247048c819906508f6023429180171a4e419c2aa50698dca29d2833c17d02b9419604681232066006c00b842b00da0574693506388f61552830c2d71609417e18a831b068e3d7282ec6e315a503b609a8137030603b282dca990a1e2a9a82cca970cd62a52827c5290aed412e537850f14d9411e23d846f0aed40ce091808f011a006c00b842f077601b40ae83db092718d42e74123a066349c1ba87b50a46124c00d83c10822413c35986a7085601bc25e84c11362411c2e5860b0246079c824905120b2317482541238a46172c31784ef0c1626c469383750f6a0bc4091505992ba1f0a82bc91120a9048e3538c5d0d6a1acc04783c105a21d843bf8315209241443e1895d12222b8482a8a8d15562b240918ac0a0ab3174829c6850dca29840f98a4aa09f40cc69383750f6a413c27389b1209941463c887991591413e8198d2706ea1ed429185cb0942413656386e515a540ce30f801b09260eec21784c1085a11ec819874f0ca9412e4888684a09331fc56b50478c6a1c9c81950458c3e172a821c31506360d1c0754fad86a63eb2820c353062939865538ad1157a2b1481f870b1cc140fe55e843d151130063cc8c00a06f1b8455d47938f221e4c56544938926349c1ba903f094240da81fc4931a4e0dd43da9034a07b) (ReplayFast.packedGroup 6 0x48c62c80dd0306197c32b877f0c3e188c7f78da5010d31661308c5b0b2a388486b8c59228e098435c915318b610a423c85951c42435c2918123217a41147f78595229e35cc6d287771bba39ca8a9c26118b6165471080df0a46435c2149147206242f482289dd22a3021c7f74c5b84c210b423d842f00da0eec8398b5d0246453c62d833122423ca42e785d10c3e14c487d4c598a4644348118c59011a42028a7c77f069e38ea8a6c6d10ef5452e524894d14bd45261718349112e1dec0ed8992a28f048c7408260a28b0c6c18a835501d5316e3bc85d11b52316a740c7e31d01249e4938b62a28727643d4423396c608cc4ab51418e02255a89fc9d90f520e3c53e8e5d14a944f63d4838f175a295289dc38f073e29527a5cf4b16c544e6294861d0b9504861978121066d44de2cb8e98a26b1f0c898d13121bd44ce60b8f25066944c63859122a25f13ac22d512d8a6237a2895ca7703aa298a894ca7503aa2982893c0bb007944961108c16a2470f145395121836206a42e74d759aea2a7a88bc623174a405c0d091098e9e1d4432d4ec389423b0a87ccfa71c7d439e7b58cf31fd9417e171905ea1cb05fc62d4d739ae61dea85ed0450c46445c2e6509f8c3a413a6b9cd7305da0bbc47d81d51215411625090449c7f1b64783909f0e8137a63bc8337182e37a401f436d8fb2439c2e7429986da0da414c825e9a5734ac5734de98ef2088419b42718ef2339c83e4261a246436c13085230a6210bc2169073077601b423d90f904e1216e42d81f684e3448c13085230776436c298842f00da05742e7846f0f6a1de413881230c3e31f46f486bd068a43ea6f4c5290a621dd44da8f0721f926d677c8ce5135d098689190db04c236a46f5847b08f2188c71f85cc84c3448c86d8271024626d489091090f6a1eb46f483890c8e182c30f8e21018e44340c4849b1bd601c4656847d05120a2c14282610d7a439478390bd0495098689190db221226d46f487ad0c8e3884886849b0c3e09848835109936a448c86d8271024610bc1dd910900da172c2e886bd18b631ce30f861d18e5439671e86d90eee3b6c6eec0b3007926d689190db04e2048c872861f18b217446ee842f136a4494036806f0d7a3ca43da83b7068a40326eecddd0c8e1eb2892c42f00da316c79490eea1f3188c87c512384e240ba889c6d705621b72130c6750e5e38f436c826122261552890d0d70c42438c2e585cd08f611e41dd8657034237a288fc21b057144763998e3d010d446e5558a9d14ce2e9c51c511983f2079288bc08b0e82405a88ac08b0e8144460ab80849997004c73140c3a03619d466580c30c6e1f2c71b86d9055a3be2884c67519962d7421783bb00de1b746d48fa71ed944160d0815c98e731cc10d832f066e0d2c81d50f783fe0c5287ac2e72079435686a902321e61552873c4e918b109c687a90f704e21dd42918b5d085e10b41dd806f0dae1b746338f6d0e3a439c7d3501d8af602cc6034e3d8cfa32167d386d884e3435c138473b8cfa4072138d0f70e76432c35b806d00de12f421690e30ba244346d48c85002e38f436d82710aaa0b347f951039b52126c80b86231749405e0a68157220a01c26d1c337065e405c01e473ba1ee442c23d8123221210a42aa8da30e761d3c873c62321cd44065b889568e77188c39d4da3a1ee442c23d86a92206048c8848555221a12842148479222e444488a83b90cfa1b54880820300e2368c146865f1c760b2c08e812b00fd445e38f8e3d1b21445636c8fa722260984883511380e209c406e8086a223039c06f80711ab624e2887c57b0ef6041c33e803ca21b172c87985d0a21737ac3608719184d442621783bb00da01bc2e585d1035a321462d8f291c7a1b6c6bc8336a20f00446c8473b8b9a37a439d80b5220b356c042510385da0bbc49c510180da10bc2aa80e301ce03741ac90faa1ff2aac5608baf151943f63bc8337065e0d1c67550fb86620cbc01e82211e4943e62e78e3f02b943de82690f5a1b6157a6eed0231bba43ce0d69080a1e343bc3608345217608ec19a50ef8ef61a4c19b50ed96e21f22639c01118e6305c19b50eb9f2e2aaa874c6e51581439e23d84790ca943962e590d50775438e6f5842b098a172a870c3c514f5437e1e28a74a1bb07cc53350db8be62d7286cc01102b9435e2f48b5ca1ab172c6f4808d18b122663d486e51131434e86987010dfe2aea869cabd0e162b12868c61f09e1433617290cca19f1acc2154ae384ce1b72091cae3024642ce20190b2a1971adc2154123824617a486550cd85e2080a816c7770cfa40b2663c6350e62331a1bec2e506f9432e5ae8122a1931b6436e84a10e810dfe1bf85d2a18f06bc7924d879b0e17e2852d0a51559431653c8c1514c91f3e297801909461f3a861c5ef00e1430654e850f155542fe17382e9180d404653a901114f542ee1a2889699af2b245468aab1582335c567509f83ca021a84cca6d153e075452c4dd7868e225a66fc6e312652b8e6eb812315c616ec85c81b30bd213145ae8ec719be0052571c1230bd22b8a83bcf2b14f541ae0d781ab010a0bbc0624fef80263fba816c0c501093fbe78880111cc5375e09185e91bad31b615b8c6c99d300446744dd7824617b46eb4e91811e0f6a6ebc123098a10c45db904c95c70eec5714bb78d66)) (q (ReplayFast.packedGroup 6 0x88c87c437b897a433c84842c384e23b24091812b1cda0dec1b68df5024604ac7368377024604ac73682710186139c62f8deb0d5a0b0c3bd437b86da09c4061812b0d6637ac21685d106f61b6c3a78bf312150db6061812b02461ed41b6827b04ce2c021b6cda3024604ac65283770b8e0db26d1c123025632943da890b84e204ac3598deb1d7a1ad447e86a711fe10440ec890b03e62dd44868b7b12760224043803d007e030c871860b1b52433c037806d0246368a6facdf521210dde75e909086db0e0c179909084e30ddc091812b06da09c473680c31c7d39b64d885c7043138fe71f877718be3af47814c5f8eee171c62f4e3f9c7e0eec71f85c705d60e1c13686d31272440c85a437786da04ac0918ca506ed368e6d18777066d368e8a3902b1fda1bec7734ca585e232921bbc2710256048c6d185c707060bcc49c42c385e60ddc04382c29c7f17441bd86dc84330bc410c4df58c6e0bcc0ad8ea1216909c61b68271018604ac0918b1b0b96173413d87cb097a12840ac82671cda432c6fa838105e245426fac26702b22c6c592828b1bea38fc33e90909beb05646fa8fee9cdb0db409580c304f6099c2e681590b96128413881230d7a39b41c08301219a1d4c1464e6d96362c9414589390cfa3384673801286db0db40958f95209931ce34b868486db04ac061812304e239b41b68d4b0ba236a435e82f118e53bc686987be86db0bc41b68cae9cdb030c095909d1a96368e75e8938998f0bc48a74caf8b96173425e815300e1316e35486ab22151f2e061812b15de09ea39cc2f30ef509c606182710256153e33a8c4e84e3030c09582710d5237ac75e837d1271124e00587b684e3030c09582712046056c1be8ffe88df13ac27786a486fb19e4778436d84c60e041d7903084e3030c09581d9085e10b41dd806f0d623af46d485cb040e3ffc30f82f1044719e483282230025030e09581230ef2148c29883bb04e2030c764852301862edc216427193623c0a061c12b04e23e5409582710f6a1eb40618523077614c43ba836d0dae1b7486d87cb195d0db606186bd0256148c23783bb20e614c40ec81231ffe0db439c915321a20df40098943048608ec15c436d8ef214c4061812b04e23ffc35e87b50a460eec3ba812309260db40f282451c850db610b86bc84e3048c09582710a4610bc03781d9085a1adc103847b00da11bc1dd90730a9e0db234bd0dd14a1153e1df854e86db14c449c42718186148c23783bb20e614c43ba812b04e2436c81842718a460eec2988775206226c48898cc718b5030e291842f00de11bc1dd9073085a14c43bc812b03b2048c35486b1040e3e4c3da80c304e226c46d14271a2a614c43ba8e6d04e2187c34b40c38a4610bc03781d9085a1ac410386a908de0eec298812b0246030c1b68ffe9f27148c21686a9077614c481a812a9cdb021c044808521611a5e34b87790eea173c278837b20711a5e3bc87750d2e13bc0f28caf86f6173a1b6c7790eea0db465781df1f2641926d1c03f1b4532be3bc877509260e1c0f285c50d2e1f622a7d1530ef21dd41c181df0b8a419432a874f21a10df63bc877520850866137838683b304ac09182e503b2086426285510bea3934657837c84330764291812b05ca2c7c10c908908f6153c3c18deb08560c643bd8ebd00de076c1008e6d127542260ec85230aaa037c0958219163e0b9409190891bd6438c878862f224143c610c812b03b22c7c2918e99024615548448deb01be44345cf508981be039c84450ef9cfe389a844c2e508521acc844421983b2148c10c847b0256153c6f58ebd05ca048c89b8581221a43c210cc1d90a46155406f8e9902562c7c172812321fa08643548deb227244348774219824604ac0ec8b1f21fa148c2aa80df224a37ac36190e31b52187c49c82e50cf207ec10c9064a24b148c2aa80df01ce0b942148e4d00e20e0413382631ffd43f6291855501be3a6487e91251bd61b0402690e31b52187c8aa8087068a44ca8aac2e503f6004c1348215059a0e04188824aa24b148c2aa80df01ce0b942148e4d00e20e041318938a1fb037c07382e50d7610a4844ce4d00e20e04131909083b32d740ec847b0859410e009821520c9076609583bb1d7a2c7c21681d90d6640d21b6c1590c6e0db20ecc42d02560eec75e8b1f03b21aa481a430f854e1d820ecc42f00de04ac216812307763af4172913922a6455435b915703b2410c3ba867f0b96078430f90fb066e0d1c88641d985ca080448e81d907020c3c19750438256048c1dd8b1f1d7a10bc8aa907322ae01b423791531d7a0b9482185cb0c3e453c84450439d7a0b948218f0322720b9487e91530b9e19541bd874f03ca43448925157936224e28aac12b07762c7c75e9035a06a42428a9c1590c46173a249c37b04d20db42499152a2432e7c1a4912121f543f62e2838703ba43f2832d065002509c64da82712161454e31b8012a29f004c134822103c9451e38d902aa1b726c404482618dae444c3a0412b84c204ac86d8ec8a21b448408550bd8a4635ce886855498b702147f7412b84c2316c29190d70b2a388409586ad18b111e6113832e8257098462d85951c42435c23c90cf0fda01b4260865f0f1204ac71d447984c2316c2ca8e2121ae148c23c8c599bd6443223cc26108f2316c2ca8e2121ae) (q (ReplayFast.packedGroup 6 0xdfc36d4af581862f92427c84f157e1b046958af49733056c179903517320e1c319826d0021338633e8ce095eb293c53281f315a62afc3608fff06761be47738a9b15a6285c4ef89a11552143c37b87910cc62bd44ae8b83209d2bd64478d711c6a221c185841705b62bd283cc2f3206934ae5278a9b14ca2b4c50b89df13423ffc19d8ee71552185c30c850f0dee1be40f987910cc6413c4478ae11ae2221c1859147082e0b6c06a8d2aa09f1e444a7817120430f1c7324af9911e05c2427c0c30d822f9442748c58e26110c345484f957e1b0454d86c515a61e443318a4f142e277c4d085a90df2231457c8a7919e6249c37b895d12b6178c570805f102e236c7738aa9109e124426987130d153b9e30e8ee6909f198c28788bb05be0b743fb84170882213a6c8c3cf079a441a57cc509204239348278af90c46187c883907b04da19f433d8ed7127123168a78ad31536182c37c86c50f22285c4ef89a115f229e41e2838f1b22178c2f0881520f225744ad8ae1228e3ce477388c4a0f30f143058791142e277c5d487c10e2a2b9c30c8ee715513ce644d86f91036205443e8ae703360dac79c83689b2329e41c7860b0d8a1e443318a1713be26842d491430466253c4a484dd0e2a1bdc7738aa90c32143c573887f117a0b7c16e84910fe6393c20b884e95f3393482782e515f22c6c77190a91272128433e826f1cf20e140ac8d9095f33b1c1338af91dae0e1449c85c3136134fe2fa8d3ea0cf099483c504f85ca393482745058936141421485f1098d405e04b809907dd2e965d28ee321a23a3480b9066a29f14148104d938022364a89accad0f69413e1c1838102a644d2810c0c322493b9e2c380fd0212408477349458cf62512773c529209e15e42268449020e38f47735147841a1c544fa513584ce01c2892c49b224317ac263511f807200dc347510b878e1f0271fc49b098d027e1d2809e97cb148c2c98e3e85070a0c5f24e6581423992865c1232195440e0d090fd82f6071287cc5e91ad143c62c08552a1bb041c2248040a1ab29cc3858a74a1a3037c7464c63811a188c63150cb8b362b62864c0ff007919b6336868a95b3148c56c48039006432c11090c888eb15fc23a8578a0cb148c0739064a19f05442e650cd87ca238c2584cb9913a25741b38cb90f81432e0ee8802a1870e5416b83668963119c23484b109f142d60dd8afca167434c3e050b18bea2e9284ec6351ea54226546843d1555361e6c387ac9f470f3c7d14ed785e63b5a843c2eb070941ee78d81b3220d41962fa8558a08714bc2e685cb02a6125c038503582b62c6c7208ec69cf31c7c73c4cb39e3632ca763c5eb218539b6250871d0dad38fe2f485529a9b39042fa4c678e16315244cc7c11eae22646308a0b13a626540b88ac09133283c4eb899902e22b22061c1231132030c26285e91cd9316e297801502b2174a44cc0c30bda048c061889918b640ba44cc4c50bd210c43548d4c88f73a946274123818617b409141e3867a3922091c8991c7e030c262843118ce1ae4217852f0036006423d90730776078c09185d30bde3ca40ae808b034208a432e877f0669226671f80c3098a319c6fa8ec7077617bc44c807098cf38fc06184c5085e14bc00c843108f641cc1dd81e30ba617bc633903502ba068432e90398fca40ba633c0c3098a38fc217852f03c617bc1dd85d3003210c423d90731d8e40d40ae808d034219748268c6704c140d671f80c3098a3b1c1dd85ef00e22b8c8264fff873e29927cec1a309850db61b682289f272b541198a789f1f1de42e08e409e0714048684ee7808200f42be4e6d8d5a10c26fac6b30861263e14286dc801b29345678a7714c628d40f9833f00192266571903083c7030c2f681e3018616ec86b84031216444c81841e383c6030c26286b30bd210c21b6c2ad06d919061718c9e83c7030c2f6902f018613142f780710c82190c0f1890b131e175416587610df637d431087930c162b4c82487bf12b6252c44c4df5818613142f780710b7a048c6fa4e3f8bd2030a6fac2eb1c81263e0f18403018616ec889890a83c7435c061c0c3003214bc1ff8403131e078c2e54da38b2a1d5a4c7c7b50ba236a43bd8379131d242e30f86230029078e06183ff03c6100c0ec903086e32a1c5258aa514c22a5c1b88a3283c7030c1ff84030c46187c00a91131216078c6d14dd195922a345608aab21c21c2c87688089b470ffc29786230d66368c83d85d09b47165486a4da1911e37423abc7570cad242e06183ff0a5e00640f1890b0ba236a48434caf9536143c55447d996f60e9c3ec8a8f155a2b0c6ba8bae96030b3488f490b81860ffc20181d920991f6689a87be8f971cdc6d345c794b207cc521442d8f6a109c7ce437b96be08421b6c2a7051909c62878bae84473ccc53341e3a166030a0ecc52f1b523b0c095d1130029030e13880c30256088c0f181d90b9632bc25e83af219e40c20ecc2711d920762161c7e118f507661119031044604ac0ec80c304e2078c6a585d102a6333c86741e3844609c4061812b02461ed40f1909d195e0bc47c741e38586078c6a58ebd1b410b0e16181e385e20e040f18c4e85871a9c33f8c4e844709c4061812b02460db41618b1b0b96173413d87cb164a05641458223229a1f62111c4bd219e1284095837b0cfa) (ReplayFast.packedGroup 6 0xf5483c808499df06848404cb982fe0ef2404c3d907ae2022635c4bf0ba5202684e87d11fb2004477e8013002a1bec49988091249239e3cb90c28fbb016447387dd1d7e01a463547dd80b2239c3ee8ca691cf01643f2862115a6239c6714ca787b20f5c84e91068bcb1e842f24c0985d63022650ca0b181f09d44fd4c0987a23f047c14be58b7a35325eeca7f1502295c28785e4974b29cc5378a6b20962eba5ccca951522310c53f4b05a13a1f4475f8729141b0f64788494599c2021a482c5230b9a42042ac48e78e361f420ecc67b0946076235dc6d90eee0e1a0e7c52f1289016656a8059159a073c6d944758a520bbc08384750b7a03120e7c8e70bda2afc02c8acd160a1af411586bb018624143da83891f3e073a1fcc15b01110a5e3ce8d06839f1c043318a6513be268453c879d078a0b5c4ab895d12b62b84443889b10762fbc1fc90ab06ce02bc0e78297141917de7cf85f70f592e5e145828904952c963ce83c507160b5c65c4b0580b21aec56688e71b6617b406187b50bda32b4482c5031c7d179e02f89050bcd287629785311f6524e613781e4920719f40f248e780b240ba442cfd715792176567914114f5213e65090be80b3016456a482b85e20e123b1c2af0705179616b887e8a7323945d944b18b9a438c25844d58b9630242e744b19b3e3a321cbc71f19dd0e4e5e58bd10a7222ea1bfc01701d50a4e60e873884931e646534243910e32e202cc67100b1054653782d714b5016602c904c82270bb450e4059909e1adc545815115a61e4455f8663142e268402c85350b5205a41cb8aa9087a044c53c8cf312ba256c447856115c2252c44d81230dee2fa426882090df61be44158baf0ad22994862877101e236541c9816b0672239c5824113909e1adc5458abf00b20e5c554843d0bd2148c822816902a2198c0918243022625742b08ae117d2134426a82090df615a40788d9119c2361419a893904923fcc83c411394ca10f42f48ad30f22198c57b8a1713be08ac3a287bf0f861bec38a8d850b2e28dc7ff833d079220641f2807d1206238c442837f1152232c47984b10ad2044c37c829286ff2b4c3c885350b52252c37b8bad0bca058c1bf876300e121666798a54905717a429185531d1a039c0388ba50ec70b3c7f943978bd244e46f5839689ab148c60743978bd2148c878427581360254501843d08d1090e57a80710246419202cc6c502a2213c35b85a91342277c50b8abf15162b4c54d86630f222bdc02c8a65048623cc4ad87bf0f861bec13a8cf314f109d61e08a9b04ea2a2a121c41d0cc62f2c4a58b3f0dee1be404f81ed1026205c46a8d45092222ec16d87f7086e214202ccad31536090c53c8059037f256c67940599536198c53c86b71516252c679895d0ac209c4554861d00b206fa121cad30f221adc545824311e6256c3df87c30df60f0413acbe504e22e64554424395ea1adc54587910cc62bdc5e5894b167e1bdc13e824312ba15841388aa90c3a2c92121c791142e277c4d087bf0f861c5473241f785fa15020b4c0c3172d05465698ce30c1605a429181f7048617d48588ee30b96126c038814d02a239b449c42438c1640d20fbc60b06fd05a65698abf109e1adc5458a9b048605a453286f91342277c50b8a7905ae1e4433181f7129e244447488870dee2cfc28a851303da1fdc40b85e301aa20e20fbca7905ae0e5420e8663228617840fb8685121a245c43f88950a6e0c220fbca17013e26844098875177e0b5c1ca841d0d8a198c4ef85a909aa07b44728d45110e227414c819b1aca05220b4c84f0486182c0b481bf9fc2030c76381be82d3090c569827505ea29e442786b715162a6c20e8791157e198c50b89df1342182c11585a900b2253c4a4891111d22b845b286f7167e05a429e88870bc60b7442d41698f22216428981c9039627d43de84dd072e066c0b4405984ea0bd453c86b715162a6c20e8791142e268411587631dc639e405089390dee206c0e38d5b10ba1bec0fb805912ad090e54d8ad30c16090c4158b24853b27d414e87c0964b34ac0618b971d8e01c413d8b1b02a61dd449c821904de39b40d291090db120ae6958a65109e1adc545841d0f222afc3318a1713be268413a82cf10562c945d6894f122223a437b8f228a8b151429e80d517b92c9669585d516362c9449c8d5b1cda1d3c3a881590cb606947204243909e182c121482b84ce3b5c7738938837f2e5c03881bf215224e226ac41d0cc6027c0f688131a8a235443f82db0fde10dc41584d509213616291855298730ea40ff82e5062906fe35b81fb05ce39b40df814d0eae17342948c3882d31dc428a88590392072c4fa87bd0e2a0dbc1b3881902d23612736c67d1cda41ee83d80129443079c5104fe1803619ec7f050a98a62433a61cc5a701c230e283dc71f1c79303e33d84a3181e103a81ac52300de17a43fc8ee3222e42047bc4ee783f209941464e7983fe14c42e680b52175395e24d89b09a5719ec2518e6d1cf2316a121c0c304862e5e283912484872e5c12182491cad2bd61d482cf15e92e5e1728e4d15ea01c476381531dc62c6c1c2826f007a00fc5cb4af584ce07fc146484f8ce22b4c67186c115ea213a1bfc2eb0a460dfc83c8be50e3a1c7c88381591c8242c25f2cce1127219ec5e7437f879e0f3488384a10e3a)))) (q (q (ReplayFast.packedGroup 6 0x90e77180590d72090c0f185a904ca1f3c2df84758dda3cac4ec8aa715a226745098a9920b62a245318663083a0f1416b829708ea409c4ad86f90966178c6ff84ce8f9f3b8c29485cb0ef6159433e857f1fd200f239dc1e30486194632886d58dda429a328d12b15a101fe0f1807f206111864d28a1b159e2a345558af906db2b3c3808ad68593023488a42b9934a286c5678a9d151a2be4555407f80b201fc35c85d50486078c2d4834d1d8e3dec2f782031c7e09943bd86610cfa42441b680ef08c212842e186d10daa03140828fef04360b2415c83c108ea16fe4d28a1b159e2a745468ad715561c0457c447593b23cac89f894f12922dec6f882d7110e416c5e38d7488c3308c2e983310666055c10d83da86db0d3407f8b290b460ccc3298241026d099617682ef2121080e3ba87790a6214bc848821704ca446203fc05900fe1e0c3bf81e30d7e17541218fbd069e3b1c2f783b9001a03bc23085bf0cc21ddc33d867d0406424423a909906da128436a8edd051a120415d84f3214e2764795913f214a253c4a8850f110e24c416b874d16b229a21b6c2030772308c2e9815721fa197427e801106da42e419b45bf83c61dec17682ef2122073c25184710ba6441432e407f83c61afc02c859f1d8e1e24328807f08c314c429785bf0e76424203fc07f0eee19ec33e8e73212203fc611804b09421204083846080ff1dec17682ef21221f3c2518c230dae0cd415a807e9c7f073c0ae845e8dfb434c37e8aca84870164582824298ff148c2f485950aa52ffe01e8b508487090c0f1903118fe078c5ff90309c5f37744c94cef883a2a3a63fc0590a52277435c81e305c61dec33d90911fd2041c2b2845b16a2174c046823b210242ea5ffc5291dce01624d6c28705120c6a121c1e300b216a412189a514362b3c54e8aab135a1f8c3e886fb15f2287454649ad83c62b3c50d89a500b216a456b870115f22a3435c89ad20612be6287841d1886246c37886ef18fd090e0f18243206128762cf8bd6848701641218e810fc61f44399873107b23c1c7928b5084871bb40f18f2b13b2016457c83530d72198c5538ad11532416c544903f14420e3c1e28cef143a168c71789c90486321c37d8bfe9c5f0b8c1a980ff01b22d4411d831897ff1b6466682851fa5287617189d906a6013450e89dd0ef619ec717906b1ed2031c2ea8bff17723532717c353143a0f6c10d8b51172e40ec7324cef973e03c47d944d580da01bc24d85eb1c7e135257cc1e300b21afc2cf89ad0fc62f5a4d6c05903c63b9c3ba82e310062d4471781af1e360f6a44cc1e71359078e02c8cef03c62b0402c8899130a3f5c02c8ac30d6a297c50589d3132a2924539912322960cec57c4d0b867e3922121c79d0485078e02c8cef00b222644c281e30cc62b5c4ec8a7d0d662a3c35a8a53153e1fb47bd8d7511a240d453441e380b233bc0f18a9d00b2198c3598a8d14f622644c2906d0d6a1fb47bd8aab0a1e2344533869705ae3fca0f1c05919de016435988991ef6261483686b50cc63f5c0f1898113ee29bc51f8a6d209626fc5358a551e5e10f420e86f906760e7c5ed8d7d1ae2178482741e38cc61ad435981e314822f746858a5683c71ad482a838f0cc6078c3d3ca4514b60cec16b8c2883c710741c786630fda1b1435a843d0a1e35f459490450f4e28f416b81e2a0ab26244ff89c7148629644a6833b078a2be27ebc89900b21acc7bd87ed0d6a2342709cb851c2523465eb83491dce168c298852f1fae31923d3c50f083a198c60f88cb11922f2c5c2829716820e9c46886f7182626ec4f98c43228e2ebc2f187a70f7a3ce2822ca25144640d616b81f31fe721fc7f0c90d167d288620e8b0f05aa21fc48688e5167e28842a04b0f883a0c5c18a80c703ce2c3a7ebccd91ec7075c01f4f23887a35f41e2838f0cc6246c490894b117622d437b80a1190e2ebc38a8f389dcf0d244ee82e322921dec739867b1bb9226644c87ed00b1226602c8899160b148c2f485950186154a44ccf2300b22c1462e86b50d6616a44c185890a523d045eb843320921e2419c9005113229ec5468a5114ce336e16b838b1851226662e88991b463f2a44cccdb121a24445bd8b41113244c4345498398ba40144c18aab15ae2b244d28a1b151a143c21e88b1083a1a2c37386e9123631fe5c28ee71825260e7e5900518ba336c20e86e5159626644eb8a0f14962a9486f86f90a1e10f463f8d7d0dee3d8c1a48bd70b46319485081e71306232a7b1d0571ec60cec8274da3883a4152677c5230bd21fe42ca8da319de15527e0c0f1173e299a7d9ce550ace0824479832f05aa22ea773cee70a813dee2c4852901fa15dc2b28c2298ff3174268891f12be1f0463f4f639eae29a2385ca870e162a3a674ca970e162a7a582c0590fc21f44394909d0faa2c141ec9033031633a2791d0e915753b9e0ba85e69847172c7bd85d28fbb0b5c61140598fba3b5c02c47dd8fba40ba6aacd551551127627484a682bb023400c849d02ba174a76bc5ed15fd3a360848f249cf3198c52f4e6d811a022c39e4e659d8e173271fcec71ec6172a6d9c1c30cad36463ea82b71b2136166c28a0d8faa0adc5064d9187b2332a6c2c7312061359636c82850779356e0d281af026d35363d4838f1e55332e00a8011199534ae1ec91069a0f) (q (ReplayFast.packedGroup 6 0x282c77e8ac315820a3c89189270f8617842f1895b11363674473881b10fa09e265cc36304e1104e1a6878e849319c4310860b04922a545518a7319722b0a124c6710c42187c311860b1eb229bc8258f6b14fa29b42d48e9f051e27dc4c089bf14f631c47d98a6b087a09c47e18d7d11e6158416c82db170a257404187c304920f241f28ae711b61fcc248841310a13ece53d890f1e553d6674f86710c42187c311860b05ae16a41c88f5914062ab44c689cb15561e7449383c5071617842f18cf312ba256c44788871136145428985371b3a0d9c184881703961fda7acc50f05ae3d643cb8889117622d44ad827121ce3ecc4878bc71bcd243e3f686b30a12243a7d9ccf3151d3bfe1668efe87230b5c4ff8989153e2a741c5879d124e0f1467984b912b6226c1c84fad87ae3eb27b4c011002a3da27d6c7e10e521f4a7bdc011002a004c4924f7599f223b27b4c01312793a0e35c8e829ec733e458a4f59955632e456b4f558fce3a2a3d3ca8107161e9a79cc38b05ae2eac4a68a229e6b1f847454f2385121d8277fc6b50eb919c60008abf0cc63bfc2f6800114f22aa454d850f157e19c45668aff15aa0a5c380895b12ad3bfe77f80010cc62afa664c5a10a123322653cca70fa93bfe0008ad30dda000453c879715362aa428782d710fe25245b184b90142221c4ae8abf159a1e5c4ef8a1713421b9437c8ac7102a3bfc56a895719e61c5430c8d7d15cd3bfe38d87e5194e1f5a6cbc5111b2d1f6684187d88ff71e6c3fd4ef98fd21c324b7c52912dd01fe00b807e9dbb18cc831466f836619ba6dfc67b1b7d1bf63a286fc9d9f1fac414c8291d5727c43d64e958e561f8c3e886750c561f4c0d98f1b1df1365e0118d9689af1e6c26b4e658f2240826bec4431af922863ce88a080ff0bbc03f44538a42114a71fc5212135381e00a8fee8cdf022c809429b85ea0a6a107c66f041d376e0d98f689b7f1dd4816470f8a5e44b2099c66b0e1d04c60988132909f1de442749458e66251237ec6870df936463cb90609a330b9c7d64bf78cf22fda685c5211eb133ae2918f7499b3142479a4c31844e30c224fc08f093d0de61bc90e498e31ee483645718ae233aa382c81510262b9c10787ee87e3025c04c83f0841f1c14107868c983f1c14148868c97f70f1c38a87c6943b029c14c400180021fa450e48a1878a255c45087cc97bb01bc89a4b6b8b1a15e486e8576893b0b5c24e4a1d9c0e00024fcc7e71c0d221628d8bfa90bb1fb460d44618b461182328c5a31b7d11d632d90fd0b9d11861ab878e84070f145ee412fa226262c36e4001800204bc10185291e8210cc2c48ac114f601645a4824395ae2b3c1b6910117dd04be0008a9d1556143c560866314f601642d4824315ae41b4097885d12b6118414b859f16f2299a097caab15821fb40978a8d08ea0b5c60d8a6688eb143c3318884825f1fb42cf878f025e27e2121c00115822a7450d89a500b216a43f187d10df61e142cf8a8d15f22b3c84e8a0c840714a42c485791e821f8c793400184061624000805916d6080c2c480590f09080e0008eff0486000402c82030fc6194423a878b0c9e168c50e42038002016460d847500b2306c2d482030fa1306e1a48786848700041218efe97bb0e3c16b8d188487167c000805904862dae3f186510f15090e00080590f1e2f5c1a682429677360453549839546297c5248a311b0a2a12000c7ed00b231c4000480983460712000cbdd1b2201641a4834d069e00048258a55147e289c6c08b3a80032f747de834f069a0d246c8838f00022a8c52f8a491462143c16b8d811a162a14208859f183500063f680590f0a198c5ee8349071e0d346c880010f4e2daa000cbdd069a167c1a4838f0f2e0d3c6c883390fda01642d4850f101200044c1897d137627cc5128a5714d228f4362843d078a35f460f8f2319b2232c46491470bc6178479c851890131fb47408985213a0f5c1ec903310120dc40c58f550022246c4b88eaa967729ac2cf89f8825f1fb42848b3b0caa04bc728848707fa435a4fcc7ed0a12197432a8187038a02344fc87649b2329b41a4834d20aa2a7c3728985152d36162878d81867e09fa341c68306112f7602c8ece910b3604442400185ae0e3c000866305ae1e5c6c280d3060a2244445888f123e21fc5ee88851aea280c4e583c502e1361616b8797147626cc4f58a29145a0f146c24d6183ce35826c2c17115c222121c8cd9d07220da2328c349069a194268cc33d01a633f66ed817099b3143c3318b630466249c4a787130e2a18644748887104614f416e82df1d2932e62878bc799e60a5c4ad4a1d92de0b8c2e6877b01d6406418b914903fe32e24b7c2e30a6214bc66c8f6312dd2216331841d1886346481340eb816a05f407547cf8b2230ba39dc663093b10741e540c181820064298849d0ba516fe1a48c6480ff041c739405980b23a7c03f43cb879614f226ac66319f9133e5348a8f14a635d463c42b98fd228720f1c2c517a901fe0f1807f110909966c084d080ff016403f8123824631fa03fc07f00b2078c3f187d11b0a27a478c8d9084871bb43318a7720b62934531879719f9080e37d82b90df61bb43318a77154e416c5448a630f2e310c16b8d8080ff078c818873b03c6090c03f82031d8d01fe02c873b0d72090c26a843100fd) (ReplayFast.packedGroup 6 0x5a415882b7056a133a0b4c0c1079a05a20c2c7ed0eb905a60c280c1011e117c1bb87ed061e13cc322878502d2317430580c10116023c47f83770fda0bac59487890b7a0ce414989cd066e082423a8ac3155a2a3c5298e53147511d61b88c0113062a52187c1850182023c22f83770fda1d6c0b4808b011e1fb41758b290b7a0a4c4e6830f066d05a613681691bea1aec0ad8474899f0bac594833708bb019c1c3418581820f3422e80c1011e117c1bb9079030a41cc23a83771f2a1e4c83c80c10116023c47f87ed05d62ca46c2810b0e1e0cdc62782ad044219fc20683810b960e242ea8fcb0f52253c57084cf152a33a45cc44cf9222368a0c2c08b0fda06147a78ec688bb030422e837688eb33840e7808688bb022c3f682eb16520f3483c810b066e0a9c3ae40c191fe0ddc3f680c1051b0b9459488d1069225bc6328c4f03b63072060c3771f2a23fc5058c8708ba1d4c3a886fb120e0f043f682eb165221646c28cb509d21c7423a8c5d0baa17ac2f78ec701820714085865d0f060ccc73981d703ba0a341c48a01099e2a7a22ec3771f2a23fc5058c871f2a1fb41758b2910b232d4280876105a20a240358281038a0e1474385c30b823c0c627840908b9241e1bb8f9511fe282c64387ed20f236843a88907030a3b1c7c782eb1652313c085833703c208a26d0c3771f2a23fc5058da0830b06142d186549b433e543f682eb1652216450888631969282e305861f0c46242c0088f1100263f647bd8f691dfa3fb43c886f9114a00c446b8663162a09c457b85e111e615844a5895d1415321e1bb87ed18360ddc7ca88ff190e36143f688590f0e0ce465a85010eb61c7437283709b0b2aac54e8a8d14ce29446c28a38996b27b46c98fd91ef63da46c28d9a990f0ddc5b0c7ed165128063c88a0094230b4414082890701241e04690270e8523fe1bb87d98fda3a2a32dcec72085061632d9103038a17340c28cb48b7b15c4387437786ee092612487d886ef241c30f83770b7a17b476382eb1fc239022fbc5a31cd61afc3c2437786ee17dc818442185d60d342108be306610dde17589070c3e374c6c38fe111fe317c33e83768bef1fa42fb87b091ff241c311861f05d6313c6db8dd30b8a23fa13dcec704f524fe5718ec6920f361c81882eb1b0e374c49a87750a62241c7f084a121b5241e29890910eea241c10c493585d6374c6d7909102b641e42e984a11fc124963bc90fb1bd20d3c03349078b92436a0c9c19307d523fe3bc902d07823e8c1e68b611422249400e8031127a23fc49f893b11ae24d47d989871b3610f419c834d069e0e7c0b88c871b263684483502d843200f46f4502798c6056483c82190109318e045808d18b521660ac808b05d60f3c77f83871c8241e41c181011d8e410c886808510b2077463189ab00da0efa6c3c7e91b0d30764c9877b183a3f3a57ec99913ae283c57e4fbd82060d3c7de8d2ca0430f6c8995019859a086c12850139582198c59f500d8d6a1f3a3b1c763070940163b2875b05560b427f9cdd502e136be1788dae9fdf1b9451940fb86aa03ea798cb5117c62e7a64cc34d19313c3e2e98f310b9931861e08c608b7f079c2df4485890a100c7874edd8c5e18cc0098edc9e430bac1e68f209fd342dc0494fe1879a0f3c7034fd78516081a7e9c26f100626c436c88c109420adc3a048f5820623d2659c28b19653f0e2c686b90f093ef65f183329f6700f401f83329aef16442948d7702061b343178edf0af5373e6e787a89d43198c5874bff8942422c2e84a119b6e374c01f8bfe92ef305c7928a1084e7390413948c185d60cba336c4410cd907be4078813008e07bc11c48bf8c6e0f543ea442185d630121f9c7010de21bbc162833b0cc624444238ae10d0a25dc5f788c51bde0fcc21088bf1182207c3f7805f07920b6c1ce8bd49a0f3c441ea8d06928b2514179815b1d41341e0ac8219011618dc62d8d06985f169435c8c2e98b7128c62d49458e6609b44a2867b09461b7a7acc7e71b0d3c761798cc11c823c7c0624eff85d60cc478e83369dd71efc37d8ce09ba719ec7754dd1869e2aee2d28dd290b3128c13780848fb31f6452a80010c4229b430f860b1d3e29cc3318a7d13ee260453789bf14f631c4795885914d609c458a88f30ac2178457b894b12ba1be4505ce650f85216635987ed0b3e14243c780611d1d1f6642c87d914163a7c5604a0b8002188c30f8efd0dda1b9455e8eff15751f6642c8e9f0002187c31187d915563f647cd86e50fda282c55247d9800218844e886630fb127463cb879d15ad1f667ac850f0002188430f86230c161f646e88cf312ba257c2b08887126209c416f82dd13a226944f18a8d159e0db4121859f088611045de87f314a2237c1628dc58e9a1bbc27b49d199e625742b083491c0e27a44e882b31b8a2d426e8c0010c4241c23eccf590002188430587ed0692306c5948e8b0d66234463281e7209237443ec8fe11f953d6674f80010c46187c7b49005192e3bfe3f68a0b8e3e3bfc468485994b600043108a6914b2188c30f8d9b14be182c42c8e9f14cd21663768a6310b2243c4ae8a570ac209c24e8cfd505c60cc46d28e2f20fa27423b3c8e90a7d19c63768a7a87230d2c80642498ce209241c8866314e50e4674f876f0ece188430f86230c1616a41c88663132a))) (q (ReplayFast.packedGroup 6 0x2fca0aec2cf0ebd02f605e81950d5a148c4b3815d0cea1cac73e8b0a82bb02f40ca85990d5a1e143ed8fb1206102f60ca852302ba18c459b8fbb08ae11541be873f0e562c2c80d80bd132e322c71e473f9846129c787806d1e510df60ca86311f76115422b85850a460df439f8753180d1cfe0ca852316161cac33a8daf128a0bcc1fc89af117e316a31ac21d0d4517c63908b2c82bb3b4c0ca852318fe37ac505815d0c6a18dc837873f00da17c467590bd21b21e044e6473f88563a943e588be82bb37ac39f90e30cee05740c5877b0faa0c843bf86a0941737ac29181951306313c33b8ea521c617c431a86371d7a021c4bb49cd87ae3e924c1c2ed207906563f18194801b0034376896f94a229ec6fb8a66926b0b5c5ea490b8676288a45fc6350c6e005239fc3fd21c50fe629186350e62128466685d30cf60fe2337c0db0aad19262ce835515b2030c3c5431f8b322ef20cac6491e2e0c7c45f83d1032a25da18fc5230c923c5c3378bf3063e1f540ca86371c0d0c7e78b83d90e7e1f4402c87310f0e004418f914d1e591cfe1ec86351e22004400a90331cc519be324862113091926337909d0c911c3e1a98c388d9b452c539466f8a4617a463f8621211d19265f990308c8b18d442443d38d4e0f4a2e2c72f1aa116f610f834d1e16323a24bc7e90f0912167e7899283031cbc36f415d8ba6172c0c0815c80c300fc03083d51d01018601f800100c21a9c3f082c3213a0f4e3908f88851b0d544ac427b87a63e92030c03f00023a543f186211d0221246c383d320a23c4400a85bc807f000413d803f0cee19e433a806102b206cc15340618002125c353803f0cee09ec30e861f0fda19441878c1b00c20a3422c8725044e1a8a093c77508a21634242857b0f16049c025449784f6187c000803f0eee125c0ad80110ec6000401f867520621fa42f68f9f16723af2030c00104f600fc31f84750c3e19d433c86770eee167c3c2878b0fd2171434d80411f12056c75e87631a96129c244806111451716243847f00760eec75e42a781160214179827285272dfc00942698f2230cc3df41859aea1aea01fc27b000209a4353846f007e2dfc7d48012807f000413d82690d4e11bc7ac870f17e2061438c8d491eb640ac0a982930d9a2f3c01f42938e1619247c44185800209ec134866f0d4e11bc3858185007e00442e08292830b1a9c23780150e4a0a9c0c2446f89d613bc34e42699b0e11bc13d80010c8a1de429785290b8a242c134808b03660e1c10c81dd0e7e39d2134c01304d20e1c38582b70d5a1164672490b8c8a11bc13d907d12151916000837d00022fc4237827b0c8a40c40b28e0702b21b3404284a30dae030c34a81ce9217188c70346cd836206cc78e427384e60e1a322c00108de09ec31184610e16191481886498e5e09b436f829309460102322c6231216004401f42a785560a9c34f463f8c8a19243c245c1855a0ac434f44758c7e190c3c2446f84f600042378c4f044a422a13dc00104f611d46c386750cf219dc3ba89350ea61b3223ac00104f619d423a427b800209ec2e089358d4e1fb439189e0924b249453145c1800209ec2e08474924b2a6482d8907946a29346c08a88899f133c54c48ff88ae3d022e0c72d199909ee00085c10d4e1fb413d88ff00362dfc00981591e1e14a43c2859f08b22fd247fc0010b821a9c3878c4e8cb719343c2427b8fda1a9c38c8d491eb609ec32d85290f0a167c22c45c18b8211d239cca890dfe2a1a2e0c0010e723e8c2e048d188da195a2e0d0270b811ce66c387390a5e424a39cc0011b0e1ce4468816500212346468872f1c0d23465e789ae8e73318c39c80848ea7056c3a98b1a914701b4667485989d213945fb480384c60e123a9cc6b15f51c3e2978531007d1c2e2308be3165e1a7a366ce931c4d00fe01f80410d411aee54f8a8f14d2294c6c08a3a8b8333843978012899f1bfc54b44978cf219dc87744618d423c1c34e442389d2139434e442186aa2cf2000c0c10c4200041e88e80861f077c18743778e162a12187cf25084109263f686b508c1077e1a68f208183030430e800103be18742948f411f0215942e987ed0b121b346bb8edf2206140432e41df818218740008d87206214a449a40c18182092208ecd7b14710306060859f023a1fb45e24169834a197208ec30f03be030415c8377023a3f8481882e51dce374c2e0411d8182167c1a4878b05ca0cbc19881691c9a0ea42f58503123a3b8418c80ff023a3a1c30f90fb0846125c89044759b0e40c20efc1df01820f3c1e68475099e381c30f9031079e0f3470382eb1ba624d42e0c4a10eea14c486d45bd802238b223ac0c10b3e32640ef83cd079e2ca41a787e91c0e187c81889350eea3f4c84541df8182077c23a84cf2062022c04782eb04da374c1c3815b124a36bc04344cf8b3e1fa42f687b107623e7c2818e3a88eb0bac594834f0fd20cc46d280ff2122374c81841df8b3e326417584751b0e0ddc703861f09fa41e40858eff066e054c881822903be0efc32b81e11f1e313a23ac59f19320bac594834f0fd20cbc11481e1100640c222fc4fd0cad0dde3118858861f030415ac59f19310a4e17988a281830304124428d8c3e188c65a40c186ee1fb447f828d018105a61728b690702054c0ad82832289030606083770fda) (q (ReplayFast.packedGroup 6 0x1eb44f887af050a17b438d8e1915fe1b6436d86010cf6129247cc7c711f21f0a47ec70107a523ee295857891f31e6c3808ab291af0eb45b748a58112021c0428010903b346c20386a08f63011486640418ede0b6416d87f71a6a208c38a868c8077164c72240318f3e24da00ac011220d004e28486b7090d0046792881d114a01047f6803b0fd23c440098011002a00c400e8f25182e364c0ea82c5067623ec3c882eb066e261c1e087c11a423a7201dc03b1fb201047f6801300220054018801d1e4a305c4528d931c0a261c1a789ed0f62255c47d82eb066e0f0412987c111f21e446c3893a8f630cec00e82c512ba258c474822d1a3e23ec175833707823a741f4893b07121ec477c85d5176624f2452c041069a3812020c03b1fb200540098011017a1f8c50480410b2a168c2cf893d13da22944b8833d0c4224ec0098015002224f47bd803b1fb2107472548a59e4a20767988d9a80831f8c00a80130022010484b88fc808300ec7ec80bd1412145c0098011002a3c9460b80411dfa25dc5a888fb1b361e8c26a47c58f46050c0dc83c30c2203d4505881c81630b5c28b814501e603246ec80b111250f4e578860f1a4505de28b879b0c1e3102020c0150026004402083d280771624009801500220104792857d0c4e00540088013180e14a45048fed0f3600c400e898700823c942be860b0ef21434572893d182e2d446f483331f7a366c1e08339069a27b43e28d9301a625744b1803b058a23a4116877f07d23a7429f838912ca24ea01dc0150022004c0188497212100c67928c1716a2366c00980150022010446b803b114a00c471389ed067a05dc5728fd90fda37d42ca8e8b1ef62f646c98efd03e6198c5918fed133e0bac7ca83371e220f047f9499f9fda0054009801111ae229401888fb078a2534447899f02e23c42591c0150026004405e8c0912e2282447d85170f4633ea572c5851bed05de3f68013002a004449e81771c0a0d347928c1716a2366c71389ed01a60cf465a8fd915ca00045918013002a004449e8a090a22364c7928c1716a2366c4b48f7a95cb004c00a801100823c9460b86a70b122b9265ac013002a004449e81771c0a0d347138f25182e2d44020803b0aba32d46fac59f1be905de7928c1716a2366c71389ed067a00540098011017a1f846048971141223ec0bb838b12761ff47ba8fd89c4f0d3c59e8e05802a004c0088fb305d640826fbc521180d37d63598e449b6f17f42aa4da38bfa1ed2572cae50d412f0e26288f09287161c5e14941928625041254da18aea06c42304d978f36365c3df4d858d5e0b8c3fa8ff50b7935de3768ab69aeb3a3c0468ced1aa3195432e8d3f830e07124c7c4ed090d0ffe0c6867b098a0ffc4c780709a7b13142aa4d318b2a3882695cf650dad341e7c68f2499fb2e7c0eb80b3932602cc2424cef9aea02f464a4ceb8bb2339242ec6a710b9325664a8b2d1521339655b86e51561337e7538541199f10745464ccd8a0e401264acb2d1929332e31485890af1329e35a8b809917390478f8382892717f424947998f321e6c558480385e2200a643c5850a4234c459b40e98a42155c07480b300322cdc897857a8cdf1674293866e96271bbc5894c758fd22ca2076c10301d931ae21b843b15d111de23b804e98c71fa46c54c5b97a222ec718830b05b61fbc1ce881298730e7c67e4c338d5e1e1a611cc3d0ef530760638992980319d45eac6af0b79226644c8540979f0fa41f582bd21692dfe36d903096d32adc59cc6ed15652cb6288850f154128360fd8217049d22fe27184ef0cb920a607383550b3a3e1c09c473185a20a9415483808c8b144455c46378fd220a2310c33d073e176447645f199de2a7a0c5c905153502f639886210fc61f4405e80010c8a2bec2f88e951d3e3a0431b8a0d117e062a398c621165a2da43988ed715a62ce43e84b6996d2188459687d10faa1ccc6954b698fbe40e259cc7e50d9d26f64de875c965b188459c8b2d194e2b32596cb2d158d2ce656387e50fbe428a596ced720b92bee39b87d08c6f18dc63a4aef8d5e300a576c40508b12b6645a85669417226c3e649cd82b23c3a4d7cd3d149522fe00a88be932f19e44c94945953200b459083d91ed1062e1ec903303164252499c039006a3b144e54905883a2a2a1e9cc171c6e24cc1e98e7e917f00440098cde81f300d407c45c58cea1abc2e247a788e61d7a31ac7a714b506563588634817b02f40ca86210fca43e2140c2810db516ee2fa85bb072d221610b833687f306ac1fc85d286fb27cc70289ee832b188405e87f90b26065405a8e20832b0df431081950a4617a45768ee3110a381c04285231b620df2442c08b223912c60248e8e89072fb456043f989ca101478741a18cca2b220abc6bd0096120a05ec621017a055c38d8e9a82af148c05e85e90c423b8c3fc83f902ae02144ee86210a4602f42f48aed0b96126c28587f907f2068432b85971dc612c23c0c88514d50fe631085230bd20fe43c080bc87f302f42f4852315da251466583f88f033b8c871890487f3188405e8d3f128a0fe43c08d0687f31cc42508b3507f122166218a6e8f97221445d47818be62bba3a9c20917d102f63108195017a2b1c56986e3159a1f94653473f87a21f52165c07105961d7a318c7e520610df681881958fbe) (ReplayFast.packedGroup 6 0x29746c08b29145d016e7ca879b0c021a9c03f86b50fce3c3c3078f6314be016c524407f8c021a9c4fc893d0d6a325428687e71a82147470c834905c6319403f8c11090914764fc893d0fce32546a08b270c021acc7a486b51e721dc43b6833f03e6147459f8b7d1009147630086b513f224f479c87e7192a3504593833f0d4e3d343fe86450ee21db43b4898913fe271c549851d1f2a162453687890f020f1431a889111162a5c674891f16ca1ba43738def1a221f327a6caaf0a222a527a4ca830a2229fa79cca470a22290a593ca2b0a2228ba49ec93d0b0a14343f386010d4e1acc6898bd701d22c9c3c48f2d990e0c8c3d7877b18fa3a9249ec7e71f5e16543f387710a1a27e430086a70d6a1e2419c8f2d0a2e291c52e893d155d3cb63b8850d148a2a8c49e8a5a9e4b317432688ba80b7016c5394f1f916a2eba78eca930f463bfa78cc6010d4e3d5c73c86349e2329a453e8a531586340c26a4f0f94de296c52284d515453c0e52b8a6b148213545424eff94da290c54a84d514b13bf65f98000964f1f9c59387ae9c3329742888a5884ff29545368a3f04fe29aa016ce19005a39c43c14dbd947e0b5c51e40c5878a29c2034c0c5010900b603488b7005904163e981b30fa100f6082803c8c9b3ed453a87a3156119163228a9e8c031f9c3d687af031a1e143008071051219343b24cd38b1a1ab42288dbd09de334a778d0251b711a563f186270fa21a542be4ee9898601b40c38f489daf1b945254ed390fe24344728b3f05fe150244fcad114ee2acc553860f19e50dbe1b7889f0b6d3b164f88b1e9d7b162474d42e985ce0ba40424ead8baa16d2755ca9f0e023b3c54c4ea381c20d1c18b48b78c5622da4a2c7451c3239c400a862d12893a6e3f187848f9f1abc3e74ad98036102c7b648b78c5a005244fc8b7113d0bce1798084859b2b64444415d843e1aac6478fbf035e3c2c7f18fd10cf21a8c08380ff059a3f24026815d040a093a166c21f0d561a8c7c68015059a1e9c80c4e9395aa305c7aa90489d230d2c8014d1b803619e468d4e818b2a2d2238ec71d0e3e0052060c53517b62b540608ab90bb231d456b4c5b867607cc3318bcb17a21a140488307096e105c3b5877118b5068e0d281a3066d280650085d9167139fe2c68e530af139f617283849ceb1dd436c84e90db92d4e3968b529cc70b9473186750ef61484729882b01d63bca731c2e506920c5418b8283070a03ac2908ee69ca714b429580849c970e7c7744e458eea39341888555098a155a71bc3cd1d452c9e7cf87e7164d38b62ce835501ca04d2713c08d1d2138163f48e8295bb2b747df48d98cc6105c20f802715c214443cd883b0e022fbc443911f0f7e07444ad88b916ce16cc05684d30fee2364370848e983f074433185d70bb61bc440b8e6716be1a1442d82fb03a2216c17b8c1f04212dce2ca85a30efa0d4c1718b731c0a3b825b9c77d05c60d4c199823b20822dcc6564e0583fe3aaa6fbca890dda2a326dfc91111d2221c59f82fd0a8536ae5aa8a889b430d8c20c4d9b8e02268a25fc4bf1ec9364e61e903c9acf0d3461940dd81ba021258dcee31636021269fc6ed207e2fa2017c06d114600bc1c14d238fda348c69ac7931de1348e1758d2300023dcc3e187bf1dd60f0437d833101fe021433d877b08161b5a691c2eb13aa348c7b987c31dd60f047d980ff0661348e58286509a430b8c6eb8317132607f41de40838a223a9c29e808301a2032c756482b84de20aa23fc44b084a11fa68acf9315a533ee33b84550aee1894669c57b1b4215da65ac1a30cad039e07385ff0aa931a67dc903088c311bc2304c678ef2334a437c72f002914c680086a510de2f8a297c5310a5e0212437c1b318d1022637f8acc810f145c4374085810a0224043801489771c643af84bb184d05360a685d0988b1c643ae4c17843e1aac5cc4c098b462d2a391c7250e460052603cc810afd2f863078ab6973319d46b34b3b8f3a1e8c55680bd15412c8e569826915a904a6094804c95cb0d1c69640138b4201240094a0b9a7e1952504c5971b6d27b6129836315e121be307886f04a5267e4598948930f1efc15087c292ef1a9c35781d492e3145c1324965802a18ac78c493d83e617f46db8553018e104468a493b8c1e3b2a49bc60f18cd23ee1a68a4a914b162424b478387b200523c0c2f507160c0c79c85c68cb7253452346358fd21eb430089f10bda1ebc1448285081a1c7c38e8015114a1e0432d8ecf126e29a43f48d8b14aa1eb42f68a5d0bfa296430086030f5e27c41448285081a1c6452f871d0e3e17543b287830d661ad452b88fb0c6a183c58a48fb802a3d3462281c12206068c0778dbf11f62f82452c5ed0bfa143464a85890c52332c32d81a318891e063f487ad0c0217b43d789f105120a1420685fd1b161e0416b834f069a29b45138a3f0cb61d943598b3a8f031fa43d686010bda1ebc4f88289050a103438e871f002a1c6437d89370bfa3b3c6c5865b0eca1e0c35986b5114a1b74252840b0ef60d3c19186bb199633c445d87731236225436687811e722e62452c7e90f5a180430185ed0f5e27c41448285081a1c7438f865b002a17f476788a5165203ba452c67b0cfa22946d58c450382440c0d18dbe8cb71fa43a8865a881b1b6c36c8761081a140425249378fd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1400049f9843a16544b789b58d6a2d224acc725107a166402685850d5e282a49ec6af069a27e23e7c251049e346c16782048e4b16741fcc3571d2d0876000893d06ae256449e835700021abc05e803f0e4a08741fc8be707b61ddc647421d8d5e023c10e8f610d4619dc3e784588e4b24f400080bd007e25bc392872307f30d5c35780bd043e04740808e9115ba31bc1fc483599a620d249ec001127a26d42948a858d5e0d344038983009a27e66ef89f9173926d649e80010d5e26d40268a0b869a087c6ef8b9d1a3627e61438204936b25bc000899f8b3e2d2a4b7ce9f206124f60008e9f12172174818483d869a3a5a3fec21f0d451fc633b867901091f9e1a98ada8f4706241458313076d02ee05d80bd0f26361c84146f391f630ca05dc64d0de61cf43ed80bb0f321e8c7d288b68f4719341e886f28f331f544248afb07ab0f5400a473d996224f456440bb8de6193402d87db05d60f4439f87d309de39b439e8f83056236341c383b10176057a379c79915961e7c55c452d84de39d2076c02f1ca61de41a780ed11ea013a076c5910a4214b41a780ec8c6b33fc5d64573975a15c60698cfe8adf29b45138a6b1b0228fa242c99f0b6911862428a94842b1cbc81842078de628e2017c5890fce1484294852d0a56394c2868775005e15bc2b886290c4a085443288a508c21e2c1a68206842b00bc3128629002a15c472987790ae608546024573805e189431480150ae2182c3f385210a5214b42958e530a1a0ddc2b9805b0d4e3dcc35d8de91f460adc4008c5d0c6a1e8c3fe8f03166609fc59389268ae71afc01786250c5215c42b7852d0a56394c3ba89b51fd63232103c2071f4637a20c3c96f159d00be2c487e71ca61dd40178225030e1a9c2b987f11f46115c5a989f90fd240c22b9c6a71ca608942c48779191a0cbc2b981090efe2fdc59084e3917e138c50547f18d4e394c11285890ef2389c371877f066615cc0848bf7056e0052371cb210c1306942614187805e047472982250fce1484294850d0eea21944528bf50d3e15cc37d8c8d1d5e0f0485386bb192237c41cf8a00823b1de43ba8bd4805f162402685211ca61de42868775030e1fb43f4802f069a085c4a081e5192e3cf40f3811d01a618245468ccf171a404a304cf3d192e04740698df7073e0cf41858893172635ba017c5290fce148428682070c1228d451c86e3005e28ca304c5290fce143429082070c121bce54e8b331519046e08d85db161220f2017c5290a5a14ac72987790eea00ba304c5291ca61484296852b0ef21dd43048a990dc600bc54b46098a52148472981c71ee61824296852b0ef214343ba86f30bb22acc3718ab1005f09bc4d886d91cea15942528741056e00bc2be46f381a6254c5d6460993e626ec4be8a5f14c6297452c8a5714d22d642ec86f5010623944748b7b129e360c3e086f31cc9081e8539099040e2c9c89f894f129223a45bd87f114d229545ac895686ef0ddc4858a2486ef0cf41a08a3c840f289451d81d5144d061e2c4852b0f120d34542857d0212061c590805b0a1a1f9c29085890f120d343c2852b150a15f4084818716421aec00a83390a52394c3bc87751ee61824035820719ce331c4008c5d0c6a1e8c78187fd04fe2ccc593837704652cce5338d8114a11ff628687fd144d18260e287570cba141c3044b2189863ba40e241878b121e140c38b210ca92c9e2ec8991139e281c52e8ab9040629c20c3c5890f0a061c0e28b26830f061c593c65d1643140435f4a8588b6137c0468d508fcf394c3f387e30b12189c3e8903309da27e65a2857c8c6b2a5431a8a84928b270489e493d8f3e2ada400ce531f4e3e623f3c52d0a56180431d86390ae237a2300c7e30fa9147672986af1dda2cca03fc675055e369c576818080b71f9c28e8bdf1f2a1f9c28e8d4100b601fc4fc86010d661a9c35a87a30b0a14843c48f2d01d11e8e78e8a6c8a3b3e5402d807f13f2180435386b50fce14743d18a3f14e229cc5368a6f0cc6344c51388011e5e24f40168f10927b011421e8981137e27dc3078c570a321bec43488c91a663b52400c7e700b63ebc53647a38a3a016c03f89f90c021a9c35a87e710022a4c54a86630f463bfc54889451d563e4454f484385ae2222400c7e70e191ff651184d514491d2e21e8c53175d12764008a22890b1214542437798ba0ddc7ab849d21a9016e02d86010fce39c43a58ebf16421e0a3a5c05b0fce39c445b463594be2924539833b19b5147630086a70d6627e4541807f0d6a29ac3d1851c80b7180435a86b300b627e45418a8f0f361a9c03f8f950a3b3b3c781405b9d9e016a060c5a30321016e3f3805b1a8201fc4fc86010d4e1ad424280c1148e29746c08a2e890b297c5248d811461030630086b300fe1ad429a87e700b6350435d879b083a198c0608a3d1446034c2a088e510fe3e546de40c18c021acc03f86b50a6a1f9c02d8d410d76030451287e700fe1e6c24281eb12fa26ec4f986631f2a162452a8789078a18d478c8a610dce147449089611112451c34587c905be1854635451d8682011420e8b93108620dc2a0811b0e963f9a242c663083a33e45ed40c1883a07cc5ba89150f5a2e4c2ea8b5480b714d403f89f90c021acc35386b50fce121402d8a6914a62b0c35d85f103e6198c0604485948e) (ReplayFast.packedGroup 6 0x194c05e89c0980b30143f88a7c980b33c42f68ec914f1137626e8295103d2f567298df31692086c640463b94da1764288894f11d2158429e8411083a29ac31d8f8119b2311c537463b8d663e042cf8a6f1232183c53e46398c7218ec7b54bcf879232225e3c70922152e361ec87271ed52df605e9082860f0b6c066830687271da43b6877107251fc63ef887b0fe12dae45b87d496b3016c53b4b558cee19e46ee46918d223b7a285c88f1755137e28584df0c4a2e225a4c58b1a6d2d163ed87d28d271a4c1128b3d82be1dea599c6630e951c1688f87048273008c09c47dd86822f3a08dc0d102351e863d087dc964f1ee469a4b2581be443a590ce53180d2c261748e2e95f70cf472548f585da23d2153c155054d2b96729901c95bb0b8c751452b8a5633ea56dce5316d52b2e1758e368a4f0b8c57245258e56309a177d00b01bd057e29282ee81bf0bb40af408581be02120a7c14f010905560aa8084820f041c04240db81b6021206cc0d90109056e0ad8084816f02dc04240b981720212177c527010902d605a808482bf0bbc04240bf817e021200cc01902bd005e00b815e8217005c0854a0b959e29444808a8c93a328ac5178ea91471272652385d9148505ce3ef84e302e5200671383db056e20024e2cacf15ae2b0455b8a8d02ee2aaa4b2c7bf19e642ba49bc01d1469227e06380f1026921ee78b83d912c9215e3f187f18faa1f4c39988b68fcf271408980848ca727444ec8a7a8b7308647f58b3485e70bc417944ad8b0e21ea07fc5b9095a123a00ecc75007e00740008ab315322b3c2ec86530a2203fc5448abd1b56198c20e88e917b6253c0f38ea9175a0e245fc8a628e83183c65c82528cdf19ac49b4653959e1e547b780bd1565024e4148070803b0074689859d0126194c553409390ae2b4407f8a89007e2af421e855d003a344c63a8c7f1566183c3a0895d15c2024c3378ac48e8331d4568834f007e348c44f436181ca375a00ecc75069e2cf481880ff007e16741a7878b0d7e00745688acf1bd61d0455387e7189e0d823a0c103190d0d861b0860b0c1e1d023f3c9c91d4a036c69e436195122af421e8a77078a249c1b085d51ae62aca1b0c5170cc6094c3fd895d05aa1584570856b06c234fa00ecad1159e0d3c01f8abd0cc603fc544850d0ef2148429385230a4a152c5538ab3085600743f3843d0c1e01b44518113042e298c1e08c05178e3fa40808f2b158a057c415466f81fe00fc32886bf069e17dc3f18ad1159e16745448abd18fe19bc55989c90ca62a9c21e860f0a2e1fc43bc8525003a044c10b83c1180a094c0788dcb12b91fc62a985d5124e313c79546538a42402469b44778b3a1e2a0c8cae30be9047e2888a9881ff169464c8477149a194c01f834f05d603fc08f8a630ca20d3c210803f1416064455944219c860f443f187d50fa618b43158f0683231e540f9833b073e1e9450989db133a1be44f48191192e144475485d9129e0d744478e351ae20b6c1fcce6906150646175834f007e0fe209cc5b50b66059c1fa8af2823f00fc32987a508ee266c553834f0b4a2de43f88ab30a2e0644565810101e20bac07f842115a2183c691895d0ac21b942b58ac508663b9c09c8993003a038408f840102be120471b84fd1c0d04e600d86e502722b12565c2eb069e0ccc73981d703c2375c07280011845266e175834f0b4a040c5728e7310f63e8a23bc47715a2215e1a78b3c88ef29dc0ea8a630b4a00fc5bc847715661fc6865800088ef194c3d285a514ee07545318b7908ee2a9c1aa860f124e17542ec8a9901ca34842ad847d105111de53b81d514c60d543dc85a5007e03ec08182e31be60cc443d8e73044231bc798857d08ee356a3a0c0591565194e56787e91a110fe64ea8138837b0f045bd88f881ff005c07f8e7282730bac4e480850ef609bc73a86d90e823e8c6d2403f827223a44728b7b16522b2c5688531154e1a1c0868a1313b6168c3f48acf1ede0fe454c905b036a194c2b18a4d037a00fc55986e50c1e176412983c909ad06f6474894f0df20284477822d11ca2dec50989db133a29dc6a683c5071e33cc2f086191026205440f8857057a06f41f646539532253c5658ad114c60e7c7548ab3007e29dc4f4867516490fe659487e9159e168c1fc8add14c50fe6392813911ca0e9c5658ad10a622a9c14683550c9203940278ab315b604d209ccb2915962b442988aa707f2298c14683550b461fa474b8acf1ede013c09c864901ca266c7168c3515661fc4078865307a6156c37d8deb1e1904e61fc8a63051a0d542d18e97009e2ca43f48acf15122b2c2988aa71532416c20e8c130a8217640638ab3027200fc0e18d2095b703c457843f996520fe454c8adb15bb1c945658ad105ea44ac1a782eb13d219d44ea8c4f0a4e0214112826f065e39d47d143f987f210746e08a8887f314c4553850f165214f41fc8adb8fd22b3a1fcc53505ea2b2c56885d91566168c01f83f922552b2e5658c75159d2b2e3d28e95206120d63298c3486bb0d74181464b82e20e7c6624531869e040c29887790c96394a298c34f0b2234dc56f8457106a06cc29887771f7920d64e288348a63164456f84571a6e06cc7de8b2f05da0bbc2984835a00215d4646470b83661c2a093c6ad08a2049c5fa8e5310692a5e0f38dde9417)) (q (ReplayFast.packedGroup 6 0x1c4c5bb42018c2a0f243e1400f8a9641dc165800f01fb1fa4299400f94d6152c53b820114da0b2c07e8589107a28fc2988a270c760d043768a7b0fd21ebc5eb838914aa003c2b744f59b0a2a1207ec20114da29ac825863b0a9629dc07e82cb0c9a13d4594841d0dc20f2c5ed8a7505aa079c33a85bd0ef615bc1a48c6689eb152c27a463b8a9629dc165863b0d5a167c24b86708c770b2c330866514ea16f43b6854b0ade3cac31b8a7a8adf152c1008a550c7615ba2dec6af0b7a07c432882ed05c6013449e454b8a962d2c165454b8b3e168c02d8a7b040229b407e82cb144e013442e858914aa29bc8258bb311de22544e0856e8a9316545a5420184020d3410082cb0b2a3a5a100c2011e5e152451f8a55144e0cf4165898113ee26fc2a5820912de21cc3498e7714f624644a789731a1e375453549738fda29da4b7c2cb044a057c4aa891900b629dc370859514ea19d43bd832109ea1e222a5c54b12aa3be448cc20114aa03f41658a7b0ce2397453b8a7d0d4e165448c454b85961a4c53d867114ee1a9c2a5469390e6152451382cb00b629dc4808a6b0d5a166424b454b973241a22a4c2cb069e344c4fe84f484030b2c2a482010a962512100c2cb0692259c2a6804d0a9221741718317112e0a2c100858510f625cc3578fdf1d822e72100c349112e0b8c18b828b12ce158c100801b10f62f0c215454d8692259c17187251a260d8472d804f051620a403887e91b7515261a4854d0b3a344c072855b0a92155a2a6c2cb0d2616142a6887b02be25142ac487b86920b8c112887a8a9b0b2c1a4885d05c6153418b88970516181c83b469385960d245eb86930a92155c4a2c2e311ff260c3bd867701091526171815f0a920c5c44b87ab03fa3df2349cb7906920b8c706855302be1a4c43dc32f16a209fe0d7810a81fb0b2c07e8a6d0b2a2d2c13f46f598620cda295c9dd010907c61778c0081fb0b2c07e81f105d31ab42cf8b7883e30b2c07e81f10b1217542958ec914f6176453885290c3a23fc2bb84550d220ba464f452b859603f42c4885d14ee22942958a7b05d21b842ec8a7514e219d464f41f1859603f442e85d503e2158c1a986af15de168c32387e9009a29ec7a185d914e225bc29786751dc60ba43bd41f194d60b2c07e885d03e213d63f4907683e3107416580fd10ba29dc51f82c50a6a412c0608a27008a0d040f880f106920b8c5a88209044a08dc4c98e1310d507c607e894514de14d4825841d059603045138045068221ec42e8a77130227dc4df86f502ea13d447b81f1120221ac5e586f116061a120f8ca6f13ee26fc6fd81f0928b17542f087ad14f513d60228ba3119e24045fe8d4f09ea07c243dc0f301961bd62a08ef7023103f616580fd0d4e09fe53b85d50dda3b2453d40fd8596251413f8a6f0b12229429580ed14f61764538861d01fa23fc1658107021219e411282930d3e3f94808427f8dea168c51389450a1e193429a887b14f61fa43c3834d14aa0cf413f487b944e295419e804d14d6143c4c089f7137e17642f08a71017a29f443d894f02e21be473281b511ca10745d3487b94aa0b2c447887b13832a5c57d46f5928a29ac24b8a7b0bb2178453880bd14fa194424b8a7b0a1e2954326898113ee26fc513833d0f161e141a687ed10f629dc4a781710b621bd473249458596167c24b8a7b0bb229c405e8a7d0c7229bc2f08a550c9a26044fb89bf0ca2289c19e853319321fb453b887b129e25740b886f51cca045630b811490f729544478f2f15f518e6228909e8c671fb4344462f826611b22ddc0df0ef515c6078856a8a0b21ec42b42cb85961f8c31c8fad116e1f545c687d0872f2f2c37b8de5072d11b621e8517119623cc2b38b4701ea43321cbcbd10df2033c6ec8af2859715c42ca82cb14de29f431c8a730ae21fb402d89c114f626044fb89bf17ae344c745878514aa3cbc51383770d661be453586f70dca375453a894f12ba05c45d68e89179e0f1c57388150bbe25ac53842cb8c72016c4e08a7b14e629f42b8898113ee26fc2c282cb14e21fb47c08bd71a263a2c5358a551e5e289c1bb8dd50df2253c4ae81710dee2eb46c183c9078e3eaa165c63900b629ec83485710b0a18e4165867b094642f42fa86d7072e1c7476e8109166d0b2e2b885211b62161431c8b25020e2cdc31786331dba116c38e85050b761acc70688f108da037416546399e5629ec77c8571928a000431c8a7d19e229cc5388a6d0cc615c45358b5914de16245be8f2b14f61fa424b8789174b0d3435f4b7d883a144402d87ed14f62f5c2ec913f14aa36fc4a74571944e14442cf8b7d00b61fb453d8bd70bb244fc2b88a5496fb167c5138f2b14f632643f482b906ee3cbc52a87af01a60e243d6830b0baa38a24a2c9450b2231d453d8f2b10671fb441949458c7229f4539800114da29c45378b5914d60d3c55d863b9e5631d453d46398c7218ec2cf8ed08c772df41a48a7b000229c453685d9128a18ec83b4b7d8fe22df231cc63914ee3cac53d86e10fe229d24c2c7e30bed18e60008a7114da016c53d85d913821f84535841d0a2214f437288e514ea0e9c45989850e36182c3e985b3174a122c85c863896b3183c3318b151d9617643808b5914f50e4e0f683931c612df6846802d8fbe00b2326c9c1180a2df432649c194f6) (q (ReplayFast.packedGroup 6 0x33bc01883c104f6003c132859f150202f45508a910b4628b42828aa50c6e2cec4e5898d1406296c0a880d307162eac445889316ca22cc5c987cd06ce14fc2a085ab0b5e095c12d8dfc84cb09ec00780310f7216242ca8cef0b3e168c3f180bd0a0a0f5c05d88b70562016c3e886fb0c6e1eb422e85d50a723d4462e82d704ca40da29cca2914ae0b5c1c5833d11d9117654a8a7f1526416452c82d712e10ac601883d707b2005445b87e30a0a09ec2c485950b3e168c1588f53001e1ee4677802b15822a3451c8ac9159e335c528843d0f42248c1628a6710e616fc76a42b19e6a40c213dc3d1006316242d187e310ae00c413d87d305861f547368083916e18ac15882eb08ba3e0a018c8570056020c3a2800f131e215c3dc85890b2a33bc2cf80bd06ca14e43178cd715922adc546891b124200c421e88b505ae3f042b3462f8fc6243a29cc3650fc6243c56043658fc61e62041c7e301060d943cc8abc86cb167c54485951532215c562898f0fc619ac8188b450faa1bec76641338c6e298a041c85700b6020c0158ac88107020c099805b1582215c4c141338fc62db2041c05b001e263c42b80bb0f7216242ca8cef0b3e168c05e86870cd614e44e483390692020c16b85e50716222c46483050c5e1a1c650813306ca2a32317ca2f01a62a4a1b2c13314fe188451441338cd6214c48f8133111222d41b28e03117610f45d7862f059a184405280f8810726ec4be89f314ba299c52c8a2514ae17643178b8500620b74375808293931a1c33585890b2a168c2cf88570a7208ac02d87b919de283401582068a73016c007898f0b461ee42c4859519de02f44fe8f3500b629445218a231392289c2f28538944f28f4506cc6513560b8c67e49fd86920d3451e8a511b7a291c52186211445263e42b85890b3e2a04001898e85871f8c1618b6a931f16243f18aab121f3fc43ea47999f4a2daa13dc7e30f3209ec45b47cf8b3e1ae474d46d5a2561ee436a47658d5e2f9a3a1c67505d6313c0b2815f136209bc42c8fa3002a40a4646463590ba0d3410f87ce87ab0f543ea462f808a246c31745738fda16543c7402b8f4a27a431a8fcb209a00ac6e88fee805727a43d2904d005632a43f682478f4a41344f486351f9616645e2402b821a18d47e589e90f4a4134359802b0ae627f42c687ed0a12243c3c787650eb6091c4c7874293fb1e9482689e90fda1e94826802b021a18d47e589e90fc31acc284859f0eca1e3c1238d748ae71e94826802b0a6a000467285d9017615cc3d2904d13d21f8431a8fcb0d66306c79949e18092283428485a1199212241fe80d9219204d24b9c6251a1524663148f0490671a3c14f868a83270f240c946358f4a000c8264431868e3962106ceb70f51000e0018f9708c600ac31a8919041a03b42188d3717922b7a218c6351232000c7cb846301da083401589e90fda141c7528431190e1e24191c3230ef5141e0368507098a38ea31ac0030b123e5a106c9e91066246479987a5041a33940018f970176118c0158fef01d232a406985d90c6924664f4860d8fda2f5a106c0031f2e00ac4f4820d00010f7e2c2834f069203a2106cb0510c9000e0018f330692260c21e855d0056317437b89e90f4a1fb40608e8b17ae3fbc76b89190b2a01146548001192a319467281e702362784306861112e608341ef49e18bb22c544c1400380061f644f4400393061e9476b891913c200dc10589fd1fde01141cf8983087a00ac62e800313d21b940f98a0f072e21ac465891b047211a426882bb09e61bec3f6876093fb15744f4898100563b5c62e87a51952000464a8ceb18f1278601582f5130610f462e868f12362f2c4f089fd1fde344c654841d20a527f60158ed7130610f462e868f124621cc022823493c31fb44f449bf81b604d24c1c02b20e910be3f28c7b116e1f42015c7a5209a00ac51f8f97144e10bc23189e910ba1a9c79989e1130619dc79f80150a9232a428789be93071a9c22c8bf70d3a1a8c4c18227001e27f400a49e193d21a9c51387ed13c100ae51389e900561ddc33b8ce310ba0d340ae4a6b97ee041c19686770d4929563128629002928fe4f487a5169a41323fec6ab0ff9289e3d2904d13d21c8c5138f97021210bc231853110ba00bc6654a2793d2338c42e8f330e4610bc3f685491952143c6b389bf88c6013c4df81010b460d3c0e08136937f32a476b8d811fdd1e9e3d289e90fda4132217c7a5209a27a42178fcb089e1e9c4df442f9f961e9c4f4842f0896338c4dfcdf5137e012a4fec3cf054d27063918be30d4510be7e587a513d210bc82689bf8fda357a217cfcb0f4e012c4f487a50a1226fc826890f0b3e1fb42a480151ca2069c812842e937f27a43d3804b0f4a4134284859f0fda15247288b5d0ca91e9e3d289e9032a0d348264195843e3e3417786a9191e3efc0d780150e460aa480c87a70329260e76b805b123219843f6885d0a921a247998ca91f960b5c1ca8c2892e71b9437c8afc814718640514919923240c44b98a51067641344b78a6692e73b5c48c833b209a25cc79949818fda344a4b9d03112df1fb4060491992323b5c1a08fee923329441a08a388edb22dc3eb46938d2606a400b4693a24e06a400c46718b02115c2bb463b898a10aa26ccb830e2613622b7cf0b065d14ce2c58ade8597) (ReplayFast.packedGroup 6 0xdc448488d7001e0b743b790d30d5a1ce420e86af0d0e3a7c05d86ff0e2226745098937156629340228349144232b42558341023615d443588cb08d62374471805f10be084c160457597962e1444c86848a73138c3dc90d30d5a2a1c20e86af14962b143b7903101763604022890911ae0d24510838921be0d0416283e9115623343a343cb89c6133c3dc90d30d5a40c474f80bb06e2242428283cb158a275c4cc8a0f15622a1c519841d0a722e1445d86f10a82199c33480cb0fee14f406885d7102d14e627190d30d5e292c3568a870a0a28cc022841d158a232c3a343cb89c6133c86986ad0d5e40c474f80bb0dfe19944ce8a13126e2acc5268a891176011420e88cb0dd21b9c1e5846b0bb637fa282d0310fd203021b8c4e321a61abc35684cf0a0a1bfc5258a871b0228cc29883708a0b0074483437185ea138c86986ad0d5e0dc400e892486e30bd427190d30d5a1abc81886ff14960cec63a837089c7000c6f0419f81ea067a261c6fd158511862ca8b050f1511764a2914884b7148c6d8845d05d60f646e985f30bea056c5678267070a096c1d48f3c88bb17a422e43d985d6374c1ec445d98fe34c42ca85231b6202f456890bd094637ac0428fb72255109e1b68ac08843038c2ad43d98a46313c6d88b1b02b62b2c2e88d27002a376c62f43d5957a326452482c518ea1fa415c8a5f06ee07cc3d78d8b0712003c891893486cb19d432043238e321b62187c4170d090ac615887630b9a174427380148563056458e42658ef2154a12ec6b11739096e1cf82f5003a018412d888f0b2a31fc2f48d3104ba367c52690231f6e25aa12ec061126e0cf469880c71841096e03080bd15a224dc19e82f5142626744ed801d0f4a05c41e082eb1a6208566cf8c8a840b035c0028a1c830f366c5b8883a82e71ac45f340fb8b823d1c3af40b785c63bca035c8b707a9003629080570b1203ec006806b0c8617ec2ff8b371f762d6c711855680d703ec00687e90a42015c7068e0900d60ff4215806d1a0237746438ccb1fba02dc2e29030816f383403583fd1c12015c07d842b00da34046ee8c870a42332c7ee800d016e37ac1bb852119961fa4618833707820f3459782af030e1b6c3d3406b80ae03ec7048e0d1bd600343f485210b123d042bd82410c4a18a4036806b002a10ac752801b040a05cc191878a82e701343bf81730436092c4a082ab16fd05ce10a86be801b14840068f410c52189400a85891a761e2407d8057069a1afc0b985fb0bfe17f412085571d4a085610a8da6848328146808ae482e7015c2c48e0d1c123d7432f902509bd00362c48789067234ec07d852100ae05a41a689190d7e3d7422b84550d32130c00a80df0aea0cdc1e083cd001a3bc4706400d8baa17f400641698a4216247124125801e049483840fb8b122f5c2c4852101ce015c02680fb1e8215ec31286290c86402400a8e0906920b8c5bc81690d7e089c23c8b55048e1a920b4c21b1faa0aa412581ff03f601c4213810681f716245bc85890a42015c026877f01f640242ab85531eee24640b489450d7d05a617190f7172e086c10b8e3e81f7015c6dc85fb098203ec31286290aea3cc207dc5890a42039c59b88091d0d015e298805701f60d5435f808391ea2f5202bcc75010603b402b858912322d24312830e80af000c32880830d5e03b400780571582090c219853280af194404186af06ae162473580ed1232040c2998b4900ae159431282410d220cd45978f0c824b075479e40838ca214c435f405780ae15e2001c1250106000c3f181690e421cdc39a8365116e0054046860882d3020c00187e31d3605cc3ea82b704b61c9c3a881690029096e3f18003024a020c4c286e3011a138a0b9c125010622dc39487e300061e245d28e9a824b020c0b988b70e661ca4092825b1ea1049605e812504ba32543f1808302e622dc39987290e1a40c212ec25d0fc6000c3c483390f9e020c0b988b70e661cdc05d872904ca003c16b82e720621eb42fe8b2903e60bd462e887f0dc23bfc4458805146509763e7808302e622dc3998729135d05ce041860100061f8c3448d0d04ba141400187e31e2a39b4594817284cb318c12ec7e30d1214148184247856e431a092c08300061f8c313878904ba091c04684fd095a22fc0928d50848f097431387e3048e39fc81987d4848f097475e86ad0fc6000c041824704ca005415b873318d1099673681af10ad09763f1800301063af4123862704ba1cdc39a86951f3a005212ec7e30006020c75e82470f12189c35f835301da09747938f40848f189c39487270ea2005432e81a51975020e00187e317ae020a082c8df09f1020e04182650fc6203400180bd0a0a041474d878916520d3415883d70fae182c3138bb7048d0b9e52684d51579091e1a690eb19ca145c62e80bb05ce11841238ac085cf222478f8f02856322dc3b683d9002a354428084fd0d7d020e3f181050fc61414041800f05ae088a13dc7d11cde22da132c7e304ca041680381051cde0052132ce9500062d2c81840838fc60f44210873f0fa632ec1a7862d0105096e3f1800317ad02e63bd899318ce02e47e68e5e80630b9c6c94003800600c43f1825787ae0f6445b884900290546331841d172a210a001c58904ca167c54087e30a0a05440018aaa82a31f8c2c485950f72)))) (q (q (ReplayFast.packedGroup 6 0x1e40cc865a840b041c03440a997a20b5c1ca830912961e5c3d48175004630941028537015209e419e80d684f3252c3cb83950f5212e401f88310df21ffa102cbd105ae0e54184894b0f2e1ea40ba84b9004616f401f88bb040a03244ef8bba840b0b5c01586c517a20e54184894b0f2e0e543d481750972008c01f889b05ae1be471887ff1036212c418887d040a0a642ec894b0f2e027c1ca87a911360b5c29b80cd117605240cc88e71b2216ec13c465b84ee239a321c6430b7a1b3a321c02b04f71f9438d827a8c83277c4d08ae88b7b000c2de462d830a1bb43178ad08c57139c36d45bd87aa379c3ec818488df11bc38545bb80f205221eac89b12961e5c16b83c51cba239c6c882550b7a00ac315862d0b762a54000866307aa2a4a2ddc2d71296397444d83c511ce09542de802b0c562f444a68d9102d612e46ce803f0b7616a432089791b2916ee4a58e5d11360f1447382550b7a00ac3168d910c822f443cb82d705ea0d6c32d85bb0d9919062de862f8d6a3a02315cbd112960e5416b853517563aa431580010c5b19d4191462b97a2252c1ca87a50cb609244e845bd85ae2f441ca85bd0dda189e54c8bab126d16f64a58e5d0972226c1e28d9102d60b5c6ce803f072a1e5c5e888e70b7a008c40b882f1026029c06385d50a6a23c406b833d1686072c34086ed13b61f2c55345bd860a0cf43768936807f285c2b9803f06e115ce0018a1e807f00fc4ff8a170132025c5e8894b072a0b5c1e28e5d07da17544538b7b129a27bc35a85bd018e0c1419c85728b7b23c450182531a62281a2ddc66307ab16b445d43718dda284a01fc94b182a14d45e885d9140e285c000837101a627ac5e8803f129a27ba01fc2490dda00fa1b8c53500020e5416b830903e627bc4fc82e98cea16f2134c2e31be63ae4696424393aa02120c6c66905ba21fa0a6c52f031a06240a684a300d108ce0818337191a089c00a858b1ca624620edc6750b121fa43c4877b0b760c8422a897e827b006c33e83d4816f0ba43008463030a000464b81db016e08cc3df895d12b6257c57088b912621bb44d289e31436294455b8ac109060b142d7874d0dde1bc426684f711ba237c40f88150bb604f45b342338dda109a05bcc97030a0004300801d15662b3c2ec80b70df60dc41a48c651dce0a0c7cc40b7959e0614493800f157a00743df82690dca25741c48ac515c202dc73189f5041238e20edcc97030a00042cf86010c16076c4ed899d1426293449b8ab3159e2af437c83410c1e185430985d91f36213c37b85af103e204c12187bd046516be8a38715078e3aea121c1bb074608320edc60b030a00042d786ed03b508ce119800f00020d2456d899b142a26ac1e08a010712398c81841db8b3e213c560834915b6090c007899b18ca285414181db13563e8c77d8e7517e1090e1a4835b04863bec21985770afa040c0848a15100226aa2d7c5af1f3518863078b688c033dcc03086528b83176430789268987330c548447b8a5e1dea236c3cf00290fe60f9833b073e2eb41ae894f0df20b6c16c888f07f235c21cbc2f30ef503ee07d86d8867f130c4ec41858c022b443f681850b2a2f5c2e08a8f14a6180456881850fda29a423d833f165228ea19fcad10a922b0c556843d0cc607cc02d8ad7143e26a44f38045067e0e7c2a5841118fe2ae4304830305b20e5c48d846c8c1310f44488bd1123e11b6419846c8a972f345ba447b94a629a43008ad1030a07cc02d8ad70a922b0c2ca87ed0b8214843c483390c1203a42088b75122e22544d3850708f6152a304c60116c22b420c2c60115a21fb40c28bd90c120004322860115a21fb42e08b290d7518263008ad10c1a061654f860115a2016c56b85c1151e294c2c485a3155a33bc51d81851586000455c85d90c1229a41a48c650be2079c3318bda8c132b4402d8ad70bb210f40228a1f13ce2ecc4728b850c422d04236876f106506162e085a30b121804568885d03090b9e62782eb13aa057c13783d51cea0b9a300c5c1151e294c3768ad718c618dc0078a6903e625344488ba3120231d451d40b986920b8c43d80b88b8317043f68ad10b8b1fa47fc45c18f661acc56885c114d218dc7fc45c18b8a1ecc359907118c63bf417a8ef90b8117164cf8ad10b3e1ab424b8ff887ab1b6436e84e909490b9e45185aa823f18cc3d986ad001e000c681811f0672167c2e283d4823f2acc531811f05cd17163808bb1078a255c0ea8963147a08b469745c18c8a3c422dfc5d90c1e09a22d7c60f1aed16ae1c08505879e0f3400a44c380c23dca160c0f501e62ba2031c6fb0582130c282903100c62d143ed83d703661e1c00a832509d61a8a29ccddf0eca087c1a68b9d0eee0cbc1438ec08a0b0dc46f044c386e2141400184c28a0b0dc40018ad086e30b041b889e9159e14143f48c1a8a0b0dc44f48acf05821fa43c3834d1b1644aa271cbcf06c6312a267c3c903723ff21b8c6ff06e21bb456444ab869e11da1e5c433196d0dc63f486ff05821e1c1b8822b11f50dc61a48d8b22510b061b882c11df240c21b8d0311d3e138c1b890d30d5a144428b84cf0796003455243cb89c640c474f83710a22133c28b90d30d5a1bfc0068aa686e32acc37f8ab08583138c26787b907960dc44848505058214e451942c189c6133c1e590310f72) (ReplayFast.packedGroup 6 0x9d63728a9d0342333c34242358ec231b41684123866609fc19741198aa6141c215403996a226ac594827e806f2d4c43740359566176454c403393be00cc4e1812313a618cc07e8318806700cc4f186ed06e100ce0198c75136500ce00189e704ea08d44e58033006a00e401b860f139e31fc6988411018e119c469884502320ce42304037846a272c01a80390ad223dc5d183f513760dc413a812313a600dc01985950ac626dc1a08c1887eb00e411a89cb006a15a447b8ba306e209d409189d3006e00cc2ca883d067a30644db437184ea048c4e9854913b509d611a89cb138e00cc01c841d08ce23241d38274846b048c4e98037006600e41b88d63138608d44d983f5136e0d0421789c7083a119c469887318322d344ed442f8246274c1b88d630b0a2f6400643f5846a048c4e983710a3a13d21eec0d31c6508d6091853113a5048e33180370066447c491887307ea08d488f8921106e277c1ee812313960d343c689c30246272c4ef83dd006600e421743f5a23e248441b81231396277c1ee8033007226ec1fa8fc306a6270c217cba110aa271a1fac9df1376447c48d8bcb07ba048c4e5868706922f5c1fa8ba10b1a079c4e38b3f13850fd66058349174231921f8c62516910fb61a588f487bb277c1b8c7ed13b61bb43f489e28633371c4f142ab8db209bc6b2412382460aac4e7412393be048c343837113b60c641bec7e91df90dc6740800086331bb44f141238d0e00dc01c89df17d2248445a8275138e0aac09189ce8557277c01c803717d2248445a80350a2e15ac3078003015d09d62ae8932846b08d44db426585c6026a11bc3f5117a052e372848e812b02cc739407f9c4e0f6c15b807e80ef09bc1338155029612640384075811a16aa039cab300b62ad202acbe11555014e36b84bb1ec901460288a1b06e2285c04a87d913dd014650b8051140e09d43f48bf280a3285c2b98275142e016c5098265140601cc03a805300ee014402a82371a7202544f781771f6e27ea13aca17046e0004503826500b6284c501807300ea014c03b805100aa34e404a89ef00061fa450f81771d0627ea132ca17012a27bc1a68265142e1fa43f683711435099666a8a16846f02544f78a170d5e0d3441e821f1866168c2cf87ed009a303416982ab0a7108be3ba881c80d71f942178c7b0e4e01aa0a7c14f00e1047e2268ee10aee07ec729409b8136045e62681fb02bd026e0728c4d03fe3f1a04cc0df084a099204aca170ae601cc03a805300ee014402a809b1a72025450d805b14261c04707892b16f624bc5708847045620ec104809913e60cec1be409991ae26ac4fb83c10f3a1f0204bcc631df2047a04ac37100e601d4029807700a2015404d8d390132025c11789f3012a0ce41a089eb157627ec4c089ff0002281c08b8ea9129e2554466822d07da0f042938274822f0d044f5833900e601d4029807700a2015404d8d3904560e241ee838f17f227dc08b83d1143e1d04501826903ae37ca04ac22f13e6026c115809507e2405c1c4838f078227dc08bc2e517f226ac0eb8229011e0ab42d54095845e22ac4668847107e27cc039807500a601dc0288055013634e404c8095012e35b411b81e704120b8c1a48b51063203c4063811713d62aec6f98c0e845f08ac17a833b073e0fc4455884706f9026e03b807500e60154028805301362bf41178a16897f10942a9422f845e286c02d86e1142508be04d805300ee015403a805100e61b9457e409b942e12fc04d8a1b10ba0dc204dc4bf14360dc44f984bf1436026c5cc8209045e0e7c5d188ad06760fc2117c1f30132025419d822e897f026c50b84bf0672066225fca170c6e026c2d68a130cea08ac4f9837d10d62e8c4238bd1115a24bc4a683f11c1e27dc1c486fb1eb61ed434e86d70bf212fa2d6c05b142d0a9636c875d137a0a94168409b8456026c2d68a170fd218dc59483768b5b286c50b86a706e1136e14289f08137285c3538a130456026c4f9837d10d62f443768a1b129a318c4fb409b942e1ab44fd86a71426026404a809b041208dc4388837187e10744ff84db0fd23eba04dca170d5a27ec3538a130cea025404d85ad10e2211c41b892f08d210cc35286fb1c1d16b650b8d6d0d5a27ec0f38099012a025c04d82e317f226ac1a48b5107120f040d78395086611a4469822d07cd14de0848fe489b71bb450d43958cea1a947f2833284f32adc65b8aaa84172b5c458848283b337bc1058be909b611120e5c67b094624fc0ec4185830a177c2ee881a830b1ea41d186f7103505260388f77178102be05781851c0a2b5c2cf81491bcd02be0c2834d030a02bc35781991ff23a4c56841998fd21e1a057c0af155a16240a48ad10b8a0662057c1cb0002191455c8ac30cc62a3c2f88a9f030a10f413c805b0fda092435a880b15ae28ec0268a690bb202bc5d38bdb11ca079c5a08753049d09e65618a8f03962a7c000864515a217143768ad718c618dc2fb8a7d14d228ec681815181a605420e5c1cb0fd218b456b41cb8b2a06660578788829326d40c240af869a0612054c5870c7100fe32185bd15aa252c3cb83950f5202a444d82d7078a239c6c881cb02d61a0445d85ad007d01e62cb858b195d00fe054894b04fa1e5c1ca87a9097200fc012881b10fa1ffc425889b05ae1b9414c80af0292)) (q (ReplayFast.packedGroup 6 0x3bea241c00315ae1b543a18efa889f15cc37e443b970e1502054c0a90001104e48d84828453075c11443bf8a622aaa1dcc17f0d250e5e06680d50e350d4e36d815b09420c4e5658014855708240788e54850f1dd42aa425186964324199424f889e13fc24341a980920d2c0d480711e02109411a8217219226fa11ac24f050e09420d4c42909f612220ccc6b713c105f61ba86be818b19f415540738006006600c800f015e06645238991035201cc55b80c502fa29740f982d70676192a0bec1a9156605f423b8a9282fb06a4559885d155e1fb43198a8302fa14d45eb82e30692162464a8ea0835305f43768b6f156d05f61c4817d003202bc062800f0332291c0398c75058a28bc1a083e91156223c4a6863714b905f600c819907720b8c1a4817d0f460a2c4c9891d16d21fb45eb8589007105f655b8199167204f61a487ed10ba11dc0608c64803306646318ab7082605f43768ab30fda00641e783cd0e3a00542808f23046900666318ab7003206643768ab30fda0bac0be88a3082606a4189835300e2099c720840d027a1a4c38f8eb486a7318c55b80af082606645238353003229743768ab30fda05f40d48313155e16bc37b86f90c662a0c19d81f31322058c0bf83f504322b2c11488c1069e28bc02285f91156253c2678e5d0ad2171421d841d0a9506a6175828914220efc0bf8aca82fb05f43f68199148e006452e81f30826318c55b89910c660cec1cf8a8303520f041e783cd0e3a0054280876105760fa44558b290bf228ba0d4c2eb0fda32941c0838304ce09b4398831304520cdc0d4871d10c60052189c6a7188905f66318b6880330d246318ab7003216540be40198332104c1728c63156e00644c989dd187a16240bec7390f1100660cc841300320eac631831302fa397c63383970cea31920becab70e72030200cc2e5062e0c541418e7d00ea03ac0be801700320362209cc6319c90d4e0578f7318c633c219fc51d0df906661a986af067e0d340cc4353867e01cc3d2873715262abc2098003092e167c2c480af06a62a0a209c413067e1fa484b44138efa1cfa1a9caa10e02197219fcab716720cfc55786af04920d4c2c4859f009a18d21a9c33f107a2aba19fcab70dda2acc35a87ed067e2a842c48412867f2adc3768ab30fda0924343855d067e1f84541433f8e6e2a4c2878353000602bc55b86ed1566092451787ed0d6a300c52e833f0bc2264420e8ba71afa1be4474833d0cb51cfe1a985d51d162acc37687ad156d0d4e1a98a930e6f1cdc2ca90968e6f1fb455987e91aed0d4e1a98a2f0b461cdc3f48e6a8e6f0d4c517824916d10d4e39b8a5d06a61cfc55b87e903322dcc3c4473f8e6e29743768ab30fda202a39cc7ed16711cde0698739150620e44778895067a1cdc55b8c6316de003c1c48c3a8e731ce47028ab68e73034c39b8bb30a7e2a843b48771100e0ce41cf8dce8e6f23a44a78b391cba3cd405742a399c2057a0e9c1d103a60a8a1bdc37b0a7119be21e866e894f20d474c447d941628e2121c9dd048511de2ca860c82470bb4091435585ca09bc59e409386aa11dc214847d012510c60fd90ba86a30b8c218431d86a20c7222ec0850aa90dd622e887b02bd0ca61b382550db9045e3bc8116845f057c2908225045d0a9e06f832900d109ce1eb878284172a34555908909a222346d641dd8b36156a044c063011106760d5817f06ea06720c8cac12112082a0a6c1dd029a148c251867b032236a20eec14d0036056404582eb079e09ca0a6c159029a42c417983cf1c8105360ee82f30a4606cc0d88be5029a36a20eec52305e602344e681b317ca36a4253806d02b20e1c15381dd1982148c0ac90230ab206c40d9873706220cd239bc52302b2408c2a98559036206cc680812d066902260448ac6829b05641c18e41093608640a680708c830ccc19882090c811cce13789028e5314bc0ad85d08e4f0a0c36c449989321b5a390ca5b0a2e2972320c3c10c811c6e2b983708e231bdc1b8427d967e09f4340465d93221972386cf730c423102385ca5b14ba106452b4705948a291c5248a4d02ee2902320d0ed13e918863108f9a830b3dcc5608055084e4224628848280a301440c2460980a21902019c05100661822160c03300a20b021fcc05100660fe226ec0510066137209cc03300a204e2325c0510066192a37fc03300a2307a37ec05116251bae019805118b51b8e019805118d51b3e01980511b2d0106028803300811aee01980511ccd1a8e019805118711a5601980510fb91a4601980510f611a06028885a81f3014407c466b80a21c120f7c05103dd0fce028803307e5020601980510101080e0198051040519760288af88bcf01442f3465b80660144827461b80a200cc30d464580660144732454580a200cc2a2464380660144688417180a200cc0b846398066251a26bc03300a2135a316c03300a233d228fc0330a3d146602880330a3117e601980511ba917de0288e4e8be300cc6a244b5806612d22e2c0511b29002601980088b7700cc3f945ad80661fda2b9c0330fdd15a6019805115cd14e60198051104514760288033103d0f96019805107c912ee0198051103101f6019805100f9119e02887fe80bf014402f442f80a2205a1fac05110290dc6028881286331c7436b42e189de18f213fc03305c1) (q (ReplayFast.packedGroup 6 0xb5416c82db03ce07d417d82f70252082441d8be90d1a10dc38a85bb0dc6220c0dc83c9058e0f9a094c34d065e092c1e08d7e8197085c39940bb98020bb449e4083951a024c54e8a390062000c06180190a22333c4d282e30692020c42e8c01159e294402280bb03ce11f41a0811b10d62f2c5c285751bca150433486fd019615ca05dc2e30062020c6008a510006024c54680c300320d2454e8a390a22333c5fc889720fe3b84063818906fe089c5cf854108760f04472843316f62c847c58aaa81070d241718a8d01262a7400180c3003214446678ad71582198c750857511e6246c20c8aab010602ec85d907f1dc206241bf820904362fa42198b208177020c00180c300322b5c5468093153a2b041a48ccf0a22198c2ba88f308322aac4ad82e30c0216245bc8ca70476109c77a40838006030c00c8ad7151a024c54e8ac10692333c28886630aea23cc20c8aab10d631940f3858917ae1fb423e403181262a7400180c3003214446678a8d15ae2b240d0803114f60bac0418129158204d410383490aea3a84632895b0752247405d413581262a740d0800301860064546808302522b0456b88b112762aac027803114f60bac1a78591020634b46168e73066604d41e6818304523bec09e8a188253020c0498a9d0006030c00c85111216081c1df8093153a0d3c041804f1592000c06180190a22333c56b869704ea243448a85a3023b0e9c5c98af1113e1502041c03114f60bac1a68083029a20f408e8fbf207a04a449e414d81060d340188a7b05d6068400180c300322a340498601153a2b5c56088b112762aac076814d0b22040c69b860b0c8105365468ac100062b5c458808314ce0d340498a9d018600642888ccf1472013406985412062239447586b516822c644fa8d612025020e0188a7b03be0d340d08ac901262a7400180c3003214446678ad701062b0445885751236256c4fa8209017731844604083869a217410f86af01760134169403183422b240618093153a2a340018ad701062aac02a8031029a2174682414d958222c4765403181262a74041800315ae030c02a803114a2068456480190a22333c53382970bca23cc47290ff223602ee2d1883c810700c4528835b01262a7400180c30032144456b808314ce03b416b80bb0a62164456f88b11e4a10cc20940bb81262a746678a3909ea034c04e4083806229441a68003018606840498a9d003214446678ad71b0a2b044588083017615d40fd891b12b6394c5f684330b123d04653860b164d02ee171834d21762fe40c48c6706fe397c1f14083869a020a018c22b00621a5c05d814d155502ee5648093153a000c06180190a222a3456b866f12162b02018c22b0006030c5648093153a00642888ccf04ea243448a8b41172602ec16a82d714ce0d240a68191006230742a0414d8b122f5c3f68efa8177024c54e80030186006428886010175030e00180930c022a740008061001e030c53382d7020a294434b814d159209d448b8895043a14c470d8a38843b430405d414d8006024c0828a5101861a5c030800f14ce0b5c0008a9d199e180456b867521c20cec1c58d71113a22ac1b38d1f04aa0c8c5674105820a0002061c0930002030c082c2e90439030e049800110ba2b3c06183651e25030e049800110ba2b3c17180c310f61b84564867508f5030e001804f06920b8c049800110ba01842d18efb0cea11ec112832f1ab601fa05dcac90342384413a409d8006024c3008a9d1582000433180190a2221da049c0c31582198c001809d0e8a024c51c8ad7134a02ec3f684770d123a2c5338697151a2944022814d155642242a58411082a106c63f801900aa145c28c8b2b18ae232416c82db0e2611a42dd8104829b02743f68e8b14a2030c34484770d2e299c2ca80931582148407484110a0e2dd47528917112a25346278a7a817702ec6388f7105d60f640a685231ba617d438e8db104ce0d4a105c4a10029030e2a4809d813a030c2c2883d01860274049804b001a061661589130d5a18fa061c0c3013a024c1ba84828187165441e809d8186000c04e8463030902761058a5100062b5c56080c31ee616bc00c8663084e024c51c89a508c22fb46f7809d1556231433682c107a5118656b8ac11ee616bc56782c5084e247c570895f125e360c100874d0a3a1bbc70b409d8a42000c56b8df70b32024c1058a51159e0b1402580c31ee6109c2198b890c161efc4af89310e9a40c4279809d16490fce0b7835789ee017c471420b9f6e030c0018185801a2712061cefb0006030c6fb8fb718fe10942f48d310a4614ac1ec90a681872b043318003084e024c51c8463001a31fc208820b14a231fc2ca903101862e044b540938006024c3928c370d6a0d5c6178ad700ae11840c24093869e344c049848705d611841f9448780061fb485343f381261a5c53384871a260d3c255859d0a6a0fcc2908d3715be040c69684eb0666129e0d98be287e7000c00c8ac114a22aac1f987ed0d7d0fce0018ad7134a118c3598acf1b360fcc4ae4093890e2b04001834f0b3a2b5c32482e301ca0d8400c899303fa075c6f98b5113562aac02a80f10782145c7c5895d0ac215ac84480931eee156a243cd13069e12ac2ce86ad0d4e013c241864905c6153407283611c5a20a4253899305061a4c1c38fa31cea) (ReplayFast.packedGroup 6 0x2bc28786ed003a28d454484e3083a02cc0398035203e183c472802b162a1b1426b40b380aa00bc29a800100c20414015804f0692000c05980b90b46024a059c2e300fe11ec11289aa81571dd42bd85790c4a3b7a01cc0ab00aa1fb4060880b10ba14d405b8589027a0b8c1a4822916a200e4059406f80de333205bc60d00a902ae02a87ed17be022c04780550fda0304405853505c60d24798810b016502a636c8f470ec1024e0e08101026d015605b80ab00e6176428880930fda3a2c02a802f01fa253c48888e9111e02a40f9811115f628a2088c1f31ad503f603985d90006397405740b7815601cc2ec851101261fb4745874500aa00bc4be8a57144a28f420e80450a7a23ac47488cf129e353c75484b30df211ac46f83a307e902ae04987ed005e14d40554093800602bc29a87a5016e024c03086d4812701cc28880b700aa00bc0498df0816f00bc02a8003015e14d43d2810500e635ec79e85110bb2034c05b8cde80ab2ca43f68054815700040308b4b0d4e162401586750e322e646a489bd1af23cdc598402f8c66000c017800f015e02ac15a81d4815714d43d280030b3e02ac79e402f8f4a14d4001859f005e18cc055806100e617643768003015e2a9c531801d146a2ecc05bcbb91cb902ae5de80b6805f3e042cf8c990f4a14d4055806100e6176400180af1e7a39744a7888f0dda007451a802f149902ae2cf8003177a3e0405b40a781d620aa04bc8b316cd024e376890680c719d4015405b86ca00aa02ac6ed003900de0538167028d00be0f98afa803300c402a809300c6025c77c80190c6e295a00cc003015e003c1e2879d18ea1fa431b897d144a29640178a5b0a1e138c2d88e9f0032183c0bb8253013a1b8452f895d12c62984474822d0f5e0ba4055838906ee02041f4402f8fd216243c4834d0fd216243c48c75005e229402d86bf12321b845308b0b0cea076c1908036812f018c018805b0265018e049803100aa025c77c800f000602bc02d80fd00c63a7c00c811118ba0b5c3ce895712ba221c2888c9c8223000c74f8019015e0b5c1e287e900b604443fd81d5053619943794111800602bc70f8977114903f600180af001e016c07e8111023a0ba40ea411d87160b5c00180af078a1e7463a837d00322cb408e8a81145a0544551411d8ff6094c331895d0a1628c2088c0fd000602bc02d8a7f152207541748003015e0df454a8177003103f600180af07160b5c17a83c50fd216243c4833901fa0d342e381e3148503f63f485890f120ce463a82d701fa0d343c040fd8fd216243c4833918ea000c057838b078a224c5e88b931152347c1f581b71c020064288834d0153127452040978126003c1c582d7006201543f4805b126e2a2419e8ef91532189c20e88911c922c6455383dd0b12425c526409398c600c202ac59f00620ae424b86b90fd21e2407e837d0006025c0574031806218cc01880550b1a326402a80310126049c0498031000602dc5338697159e294454e80550152006428884630c022b5c4d28ac1084e030c5e58e3116ea03b637886ef082e0e5c37540c38cc6246c496895b09b2451c3df86150a3a0b1446e8dc480ab024c02a800315ae00c40308105016e1b52041c8f30ac22e144ae8c130a7e105c367405580062b5c02a8aab0106000c00c8ad70062024c3008cf313461f0c53d86fb084e018c1e081f105d63bac3568675016e030c79f844b1a5625b445181550705020e5558acf00062b5c4ae895f0ac224c413c80830e0e110c2668ac11df603b46928a5081db07c4018408381262a7455580030032257447480ab0c02430456b8055013a2b3c4d280830de20fd2061c6fb1042018a041c093153a2aac001801912ba23a4055860121822b5c02a809d159e1bc404140ab883e175c609409d92b622e44ae88e90bb614fc0b385b48107230c555800300322b5c4ae856115e203c413c8963045a257c02a809321822b3c3008a9d134a02740418a38813b0dc447484e301e602042b486390e120f1c44381d30d761504088810f07dd020e48880030126430401884630c022a741a785a501062b04223883d051a105c3338c7281072b5c331836d110e0b5432040318006024c3008a9d15ae26945468ccf018600642888083021a0d3c018809d159e015c55580550b621bc405585d70bb60fd41b880bb12ba256c47485610aea15046c78638817708044c385688157144460988e516f60e9c4598201130e2bc42da80ab01f10276018896f010500c605d809d151a024c54e80ed155602ec0188003018600642888ad7159e0ba43868ac081db02ec041900d00ad02ee05d82eb14ce020c0278697025204742438d408177299c041834f0176013c34b8129023a03b42c881031a5a2b7c69b83331ab63cea08ecaab151a024c54e8083069e000c0618019199e2b5c2d187ed023a1e3c353901282532a34528804f01060d3c0498a9d0006030c00c8511199e2b5c4d28acf0b4604a42988aab023a1bbc3428de50de219a41cb833b12d10476288890d023a2452094c0830d7e194205dc0830062000c0618019151a024c54e8ad718022b04331809d084e24ec02b8aaa813b0924041c03101262a7400180c3003214446678a8d15ae269451c804d0106299c1038d8101a6150447288eb11de2d0458c822d01762b0404e90130cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x7c79e4031801a004400780190f2e000c05785890a9221947c087ed0c5e007c5d0804107be35045eb80730a0e36e45128a5f1cf244ec51e897d14ae2e2437c83c50c161f0c4938af712c617741168ed90d290046018801101d217a41ec40e980223a7c12440118006004400c409580c23f5c3da40618cfa0462029c52105d627546d78106802300440188743005500463d280110dda014c05780730f36018c0308f3d14be28f43908a5b1cf21fb431985af0c1e2ca452b8a250e1610f457b88f709c6233c348406180221e943768053006211dc00e89e5069200c4773877502be0d54082812280a700c42ca80af00e63edc41e89b500c618847cd8f3d0a2e1c3c7308f7705d6275406081fb0195004601887a50a42313c02986ed0021014e2ca84770a921fb43198b2901d2141c7524011806216542908919003a00347db8973009600440c283cd00c63cf44d58f31055a0542018c207006200bc029806103be2962030c0530512018413a828d047607c417583490129077e00f803080a7081c030827503e219d40ef87191eb61a9c79f869d05a2014a144c207006200bc1448c0919210a261a78289040e00c40308275051a08ec0178a9103e201cc1758e7301e20404864867b0ef6102c18c8031005e2a54057879511fa2a62146c207006200bc2c48279192d0a261038031005e32441e882c284f300bc3f68b4b17ae007c52c4275840e09260158030847730f46d8421d880e1a6405f8336841732f403841f183e2081e3d2801883e31f640ef41e39b0602ea0efc031005e32420edc00f14f107560578ad483a7181c06e41c58dba1b6427485aa837b0b8c1998a151ce5053e2fb82db029d04b6081812d1ca632347578bf6825b040c1758d370afe11547578d2d066e323409682a702aa30c20d9c2251326394c5a780d883630b6c2d641a18cf61b5a03bc0770dad0646171867510da394c112826f16a616aa0b4c26713e103760af84bf01b9059e0af84bf0181054617585ab07720e1a0a7c51b1175053615b813d836613bc00a407784da099c03b8015092a127c0a741358dee0fd2099cbf714d62c82094c15f161a0302093c5bb1d6101ce0398ab4823b2204163411985e224e2088c32d1e15041636e86d9059213a478340fd836232d206ec15f0aa6155421480dd00e103060af845c8173198c5f4883306f502de16d80f301923622021c6630e0225744af8911108e2b84498868504722fbc3a684110086326a05ac2e31615008601080250471018e00f801880b7082c36d401f80b6007c37686331579007e02d89950056000c057801f0b2a0bd4020807300c6003c89185bd12b6094c551800d0fda3a2c3c486cd067202ce447817080c7007c015804100b60bd43d286ed016e2af202dc02b003e165400180af05ea1e9402d80630fda18cc3c48339008202cc05a800f016f02dc3ba82e6816f0bac4ea80410fda2ca42ca8c4f023217ec7bb8ea504ce155c6cf8387070a0f3c144871d081902d603983c50b7a0b5c4ad8253148a26340f9864a8167018c3f6801f165216543c28633000602bc17a852101d2141c7528db9189e2e24007860b0b7a06fa031c02b000602bc02d81d5001e007c17a87a500c61dd429182e680c7007c0158003015e016c0ea800f05d627543d280631f36165417a8daf189e02cc05c860b016e02d46fb80410aaa10f40398c8b078223e41b18cb68173000c00f8595015e016c0ea800f0056018c17589d51b5e313c05987a51f3602e43fc8df70d7e01cc310843d0ca202d46bd87050aa6104465b8dc91b5902ce05787a51f36056c31080b281730bac17a87a50ff22b2c31080b50aaa036c06e8c8b079e00540e2845e816f313c6d782eb13aa000c057859505ea1e9430580b3159602d42aa855307b203746458429079e01c400a82e104ce18aa05ac5d51eee17a472e8e41037a2522059c7910276056c05a8073050e145c2ea84851cb9018e00180af03aa003c2ca82f5001a14844b98daf05d6246456d89d5002a3ef45928acb1b3e38240b4847480b7007c2ca8c99003e16544da8003015e00ac3d28df7001a3e6c21e834d0f16010403986210a2e016c175806304a60f0476d832f0cc60aaa031cda100e5016e3c8800f12ca16f44ad40418bd231fc698852307b2316200fc003015e00bc54a80010f221e9464b8041049228ac11587ed0cc6000c057801f0b3e162453f8a91192a130c2718d7d087a2ccc62b8b2b053e07441bd4041805e1e940018c9700022a4c02085dd0bbe02bc54a839f13121e4417a8a430b8e18cc19d85af0df229fc23383711062015c4ae888f0bf23bba02bc2011b061472020c003015e00bc54a800115260e7c4c4879105ea1e9472e894f129224442b08ae116f608046c18c970fda18cc53f8057003e290c2e3833b06ba37940204057800602bc2c48419152101562118aec806b19e433b80d9132d00be01a8063005d00e6376903e805f00e40178535000201cc2ec851100aa253c47480b280ab14d4000807300aa0d242888039005e1e946fb80350eee19847548389161d00d602a8535006a015c039805b0001015e02b894f11d200bc01c85110bb202ce3d28b171bed015e2ec8055005e00e401a80570f4a14d400186011d5200ac6a6838917e2398c68c8e52806b00e47848039005e1e9429a80030c02) (ReplayFast.packedGroup 6 0xbe33a872b0db214941719015116e00bc00a8b1109ca21647b3898b0d4a0a141928314841f111446188c70b76083c1f2419584461fc40ca4223832a09ec79e4195844600b47a841118d520b8c1968333065e044433b819516110cb633c82250add0cae259874c823f161c52a811f00290ace6f982b30a4d0016347883306f6001407c429b97de2dc46cd40ed8b420124240850309fa25047cf829a8107183c0414027804e03b202dc77100b5067e0dc819e806333840184111864e0442146c62505190c8e2d4863c802f16a400b43218b5230f218fc5a909510c662d484a482c316a40b040738ba201ca17dc5cd00e50bc6888807282b7056c039415382a601ca0acc15900e50bb62f9807285d3188c03942e78c3e01ca170c61d00e50b562f7807285a717b403942c98bd601ca163c5e900e50b0e25080728583128c03942bd893601ca15cc52f00e50ade2948072856b148c03941ef8f4a00743d440838a2e020a010c02103dd076600381d880b71dac02d40bb8f3602ea08dc5110235078e3cd81e2813b144404e40578f36015a0d4c59b0351067e308819e85630cf426741498b260522088c32b0221008e011839684a3037c1284237896e08da134c34704d108063cd820083330d1c0cc42af8eea2b62156c79b07a50aae01386ba804b009434042a794aa38fa065c2f10195093e354824e853f19dc7fb429b85d616aa146c5210ce10a261f68bd484f319d45a941818cea06020a6c34b029909d63028d9884b701242d08093043e012412d414d82060fb4729814c846b01243588234844f3e14253822684bf172c039425d8b9e01ca12dc2ef0d623efc11a90191a0d053610f8fbf066a1ddc06f84551fee05342bf4249842e0cd211ac21f05de097411a8ec1191d08fe08183ed1ca62d242998a5504360e4411382af056e1ddc06f84050dbd057635587fd17ce10243bb815c844f040c1a5833284331ddc33c82270cee086211dc79d0f8508660838336800300043044079800201e2103c0011b6907c60008d1483d30004591418b8002062a0f0c0011209055e000815683bf00046aa41cf80023ffa0e5c001205d06fe00090aa837b0004856419b800208fa0c2c001137105f6000835882a30004527413d80022682095c001158d04960008acc82330004545410f80022aa2074c0010b4d03260008a9a8183000453240bd800228da057c001157d01de00086c280d7000435e406380021b0202dc5b30b6e066c7a2405982be0214060863b0aad015602a869c80a31adc25840418d6e01242d08e8e807b01ac81840398002413200ec01d0e7a02f43c9403580022b4a018c0770db10076000801d00e61e54569402f916e406a00fc3e51251007605e8653005e007c0ad826f0cfa1b6401780bd0ca6007c0ad82f302b2054c00e89b10b9219f472b8ec300e200546598ce6805f007c05e865305e600bc1c28267105614bc76382b0805f00c405e8653005e0ea472683ab0936031401a402f806202f432982f3159600e4297802f00d2322c1b983cf00b500be05e8653006200e4565803d002a00bc5ff4039966a08642508fa2806302f432982f30062128436886d3070e3c6c2364031817a194c01885d3136214ba018c0bd0ca60bcc01885b9006b3b1c394403184ce390415b86dd0eea04f42e9401d817a194c2e1803102b619ec36b80bd0ca600c40ad867b0b86056409580bd0ca600c40ad867b0b86054c276801c8063170c05e89b10ca500be00f80bd0ca600bc0ad85c3166900be05e865319c214bc01784a10c3e174a017c0bd0626194a00fc0bd0396194a00ec1cf098a2b8c038401984da0f34580401191d21ed42ea8c12801f148462782eb001e01a40aa8015079a0cc419b900f055a16ac00085811c8a0d62007c2eb03c23e8c19b400d807e06fa001c7770069000600c802f001a32443ec8011001e000c0578019005e0034521800114b2018c1ea88a91a3e2a6400e8c091455007600c802f001a00440078a430002296400180af07aa22a468f8a990c6629fc1e2838f06760fa415e83eb12b623cc16b806313121e5c2678b4d15222ea432586a30a7207a4064810f1bf616b2000c00d003200bc648800d003200042c4827880030064017800d000221746484001801a0064017801d06922a440018011001e02bc1e28001037a01cc07889ec803b00640178b290fda3242006c00d08ee00440078003015e00640068549003e0f1452f87ed0d12295c2ca878906721e140158b05006201cc52d843d010d003600e8039008200643d2831f001a3e6a01cc01d0b2a004402c831f00a200440078019000602bc2ca801d00b2158c18f8073078a00e40434059803a01064ac8040803b016400e40518a4638842f48c5918fd0076028800d0b2a000c0578011003a44ac0be8b7880b31bb400c405180320144376893706822932028c0e90b2a004400780190f2e1e9400180af0232259c3c583c500a21f0485987c30df6182c02c86210a423d0459b904708922c24706867d1ab23dda028c019000602bc08c89670022003c3768a4d157a1be43cb85af0cc6267449b838f078a1654074895d12b6258c570894b113608b437289e91a9a0fac12d8073097217540dc805102ce1a5443e81c70e26097c345836b087e190a08cc34901d300643d2800300220492020c0190f4a)) (q (ReplayFast.packedGroup 6 0x61e2888cf682ff18645e78cf30c9905de0b686fc820b0b4c0bb82bd05823e7c038810502a620aa0bbcb3504e5058616980890241007e00f8716828b0b4c3da412185c20b4c15b825e802f1ed44f88603002d03ae29380ea8227312c05e410585720d2205fc2d90361026621f848d1099025613d802c81130af47d040758cf61262036c36d02b21c72005c5fd15fe25d4005806d0bfa1604290855315be0ff406f891907e2005470580db044204841e68d37044e04140de406d8016382c2c0852112323d7408285fd0aa6031c036808900ea23442bb4089820a002c70585810a4224647ae806d0bfa154c06381610cae01d630581d5024a030405e81db067a0b5c1c583c5060a222c5e88b7b11521d243e3406d9c16367c2fe85810a42154c48c82eb017e313c0b084031d4a195c0368a551a022d6c12083cd15961bd433f400b8132057c15a850d001604140ea81250182043c3cd860f00ea02240ed81bd05ae038c1b180ae8113041409285fd01122574488802d022602bc14d81870cc610cc104809500c20d2c07680b183ce328a03ac10f01320ad40ea860f0f3604140608125027a057c0e380bd067a01d40ed82d707160f1467980b10ff625744ad89630cca199c447889b045a16b4181836707d221e415f827680eb04142fe800b0b26074c03a855a82270414112809501c70d2c11a40998bfa002c2c98099020a36dc2a98425017e076c0de81d50182043c16b879d07160f140a280e301b601241a5814903f2044a0a2c0c1018e02f46cf833d060a222c5bd825306361f0a05fc5fd0b26154c03ac4291f41002e0828535027a075409280c1021e002c3ba8779056a057c3cd860f00ea076c16b838b078a33cc6fc895d12b60544447889b042e06fc1b3814504aa07940f387fb184a0c2431c833d105a138203ac2b5021e049408c8075017e05dc05740bf856a057c044895d0ac2183c3bc850d024a08bc1128077069633447df83cf01e215ac219839506ed0226307879b13463bac044407582be006c08782b50ef2049408c8177015e08bc1128077017e0914065802c801704140ea800b03b60f1408280c107161e7416b810f0bfa01d42cb8a090aa637ac12b82530ff6256c330820711360ca203ac10503b60f14060838b0f3a0b5c0878125023202f419e80750a2e021c12987fb0f8a02c42d8843512c619a4000822d1a8501d6082817f063e01d2005c10f024a075408c85fd0016165c504855301c6088c24980af087a00b414d87b5085a0cdc7cf400b821e04940ea8119001605dc05781898a9e00b203fc10100fd05fe2fe810505da05fc63e83b7050a1eb41be855920120c420bfc18902fe15646f58072801717f400587b4863f17f408287ad0c8e0ccc18f437d9bd63a9436e437585c20ad46f6825e866f0af41be89b101b5074e3da8189075e34040e940758bfa0ad42a98db71b3e01d2199c25f1b3e0dd218fc2b505f601d4804400b8bfa3e7c1c2800a8623367c17d426387d20fac0dc838680eb01cc6a582fa802f098c4018075002d09d63b587710b6d090e19b8455063e139c5c441618982137a082c02d1f5e368c1d68cad0f5605843f88cad1f5e1eac0ee827508520eb41da83b305c625d42c9814902ce156c3ba82af062202fc6bc82250209077607281dc82c31fc40ed8faf03aa0f144ba8161021e049408c8243056a27b40bb80f1015e1fd41994243816a02bc0bb82bd04ae0df20b0c2e30a42090c705400f85c6160c4ea852b164a041c226800f00d205842bc4129825201c2199c077045d0aa61e289ec83bb10a40ee41238a42057c08b82170245044e10b81130666092c0d782a907b50ee63da82bd19590e5e331870316ed0e1e0dd8080870b0ad41be8d9f00e60bec25e900886fb0ad42aa85590c8e12f412f437987e2141411943778dc204aa1bacdeb0ab10dce161825e849b092c12686b700990dbe15e86dc86db0684670815a83430b040d043558cea1cb41aa43658dae0af403842ed85da1ed20c0c0151f4e06021b1c6630e0234721acc2c305ce097a1aac2c30dad00b6016821c86a711042b9434f85a609cc039877b0f6a0ba41bc434d8b5a238204bc5db027e025c29e427385a609ca198c4791d1a0cc21a4c15b05f500e65a489191fb61962016c02d00710cd6314856d0cad0a7e00a87231b4d00b6016855e82eb05d42f342718c1e09c212ccdcd023100b619a80c90baa04ac09e8039005a1fac16986e70dd207543cf8f951d9e1ebc0ed80c107120f1416b829f04b10cde00d867708aa394c20742d58afa101c22d42c985920b5403843358bfa00e2192c2d3163d0c6e30582fa853f14446ae88870ce61b2c364864306dd096644e895d06d20d9c0a1813f0d8e09641b887c90c261472139c2b904bd00f601e81da812f025c47240eb875a39ec5da80eb062e0c6c1a2828284d705f419742479fbe1fd4355821f1c4e04241238293053e041a0d9c2e3068e149c1598df3020631bc0d94161835a058212bc25f21e601ca111cc4f0cf219dc06d415d81820ce419d815d02a1065619c83e8805f00bc0ca82730e6a401a0cac195005d087609586e1024906563ef8798805f00bc0ca825716da40c205fc123017e0cca001c6790cee0b8c1a390c91f7e000a0cac631005f065417186750e561b640178f3f07ae369c135821d1615) (q (ReplayFast.packedGroup 6 0x1bc408a407392be24c44ae88e9030e0274040405d8182002c064850f024a04f40168011134602240578663017e0ce419e833b017a05442d08049012601742648617118a110c282801512420e4445a857080bb004401689a306721684024809300fa0cec04482d312f6118c005805d12362fb441d843304120dec07681c707760ae4139807305ce056c33d826080bb25ec4d186c517a204143b5805c80fb0b4c1478bfb002a182c16183730a5a09ca02ec33900fa147419f886711ba01741ce80d509ee0c240f381ed0196084415c883b15c224bc3a682bb07c2092c3e3821b0c160dcc00a4105978e03fa05fc9a3011202bc331850f017e185c2218c54817f1b1409e89a3011202bc05f876b08c61e9409988a9123624b441d82eb020a0f1c15f829102de0e6c08a41058ed625ec4d1851d029e1f1c1e08cbf02c6245c44a810482c7147446e866305a6118c19f805d02c613dc038874d0a060af426382c508220dec0e48684829f14743b587bb0dfa354c5c5816c8267198c4bd89a3170a2f443788d53067e0afc08a892f15c219b437785e7160e19aa08ac32b037d02fe331897b1346143c5e381150a3a14e407f891b0cda02fc43f888b020b354c37e40ff8ad222f429c86630a1e38c445d814f017e105c42884af092101d6010800b019204941ad802d075a0c94082895d12b62b8445c8075015e20ec087860f0f36143c1b181d10cda0bd409e827f015a3ab43da40bb8bee15a405688bd01fd0086005810f024a00b400886fb0e021c1c38480af0cea02247ad89f1017604cc0608021024f0cec0b9815080430324087850f12ba1e6c0608e3512c608b42b08847024a1c0405787090df6118c09383c9195605cc0a882c503e61bbc0b78e770042217c1094127821e183c3cd8125019204f404e812682a7038c0a84133805a04943808075015d049e3848707067d02ee307879b015e19d400580c90a1e0494231820104a602ec03e851d0782219c40782eb163e05cc0608151058a07cc19d812710d634a473b8047041204341354127827a2f2c5e88e31060e12d41878000820b0c943cd82e50f820f0465f8ec481df1d3419583f280eb19d403a40eb85ba0b7c09340a585b20dea03fc2e501d501de5d5810480eb0b941d68b1f02d2071200bc2d306aa051489a83b507660af47b6818105d20974794819d1919004600580c9024a075408c813d043a0784008801707820f241e283c703b60bac65f89f103ca2c7c0608075015e1c04288879b00ee0d8c39d86130bb60cfa03bc66305b20b6c3718bed12362f2c5c2807e802f004400580c903c204940ea8119027a087403b80af0e02005c06080a505a60adc17082fb027622840b081da814b198c380879b0a221f044ae8963122223a45708887045a2cfc4fa82db05fa07cc37f8542802f01dc0578663024a075438080110016032408c813d043a005c0d881db0f8225744b1891115c208b459f86ef13ea2fbc1cb86f103ce0724104843703f2144444382df1be641fc2d680bd067210bc1c68262802f0b941d68d8b064a2c7c00b89f10c9e099c73e81c50cf6449c05540778022002c06481e103aa087405281b103b601dc06082d7071604cc07781bc82670e2c16b82d3056e0b8417d813b0f9a2274447894d175604b60a88105847e02f2077c0c10a2208fc05e80d3067a391a03bc011001603240f081250232087405a8e53044a37cc05e80ef07120ed41bf843100ee05445fa82c50682011421988af07d103be72987b513e2180c0fe8ee4814b0874008819100eb19d400582eb00aa074c0b28ce1006229547298383025a3e7c1d880ef00ea081202ac3cd0a0a1cb422b813304f1004600580c903c204940ea8119027a0874087850f00220f041e483c5078e076c1758cbf13e22c7c0608055015e1c043318c431d96246c3dd809797962e1445d807f83ee2cfa02ac50f0cea02243cd860f0b62147404b89a30df61b5c70e807f00a9025e04e86fc80ff066c66880768023002c0648119021e143c0f0812503aa04f43d28011015e1c043a08c4312361bc43778b85182605d42a040118016032408c810f0a1e078409281d5027a087400881b103b601fc12982a90c1e021c4ae8097086a23a42a080a5020a030471a844e820b076c08780c90552143c129895d11d215040638c130baa258c11680f10f6a0e2405a87f505c60c840a88993058a065203fc00b043a04640ea81250192078408780110cea041406081bd02a6081c03f4153801604640ea80c9021e004433a8153040f1de406f8db105820d3a03fc339067a3efc647807f0179054e0ed80c107160b5c0878e49017a087c1a58fbf00fe0cba082c2d30016046409280c903c2043c00881db036219d40a28389195a0ed41d98355057a0dbc1b2911304aa1bec00a895705d2256c12e889b02760daa008c50f027a004406080890f36094c307808712ba027421a88e90ac238d42a08d8f089d022633a82d3020a022417482e71eb60d9400a83b102a609b43b186df05820bca008c3ad064a094c008895c83f30b4c1dc812083230eb40c841e593e20b8415b812105f60af40a9807083a71cbc3968331002a08cc0be810917a50226397872d01120ba400a408181021bc40dfc3570e990416169867501123d6c08240898e5e1cb400a8159011209720d8c79d0c99) (ReplayFast.packedGroup 6 0x1fe06480c1005a020438c8c1702a2002400e8035027a0fe42ec807e81030024016810f03aa032401a8081013a1764041409d8e3219d404083cb19b9024e17082b71691024638c808100ff0d540d0845901be2fdc03f40818e3219d43548cdd1732112c11280df00ff0ae4585407785c20adc2bc40758696096a01cc0950071010e00e88768073002409e80350182032405e81d5073e080c19e80d303b600b460b87190a9e05446708c210572224c5c98ea6803b002400e40378b261222013c2b70b1d005e15982291be5004629088fe801300243f8802c801714445c288b90a7e00dc5b34009801600243f581d5019200b476780c1004e02bc331801103b606c416b838b002e00e428884d50ee6054444a807680730b4c01c812105c20adc3db85870aca0bec842857e802f3b3c06081db05ae0f140d880af0cc61fac08781df0a1e257414b84d511e60544021801680df0bac1bc403985a60adc17080390f6d01ae16d82ab03ee1a1202ec06300dd010e3cd860f04e21f2408c86fb0a121adc3ad40278e3219d436c87eb0f5a136c3d7402182b20ba417d401785a6157a008cf9500130044231800b005a00242ae813d03aa04940648017004202bc3808663008e03040fc80430f3614440ed895712ba2b84443883b04121bc46f9805d004d011e19e833b0259005e00580c9024a075409e8011005a00242c3855d08c6008405787010cc6005c0d881db12ae25744ad895f15c224c45f7883b0866082437880730a220a5c44380c11be6009c11582c500d6012c649874c804f0b7c288870112ae2574570883b17de258c116895f1262256c45c89110dfe01d200bc021015e198c0648125027a118c0b0879b0a22010c0608017110e0d8c43f895d0c2618544458bc71aa60cfa00bc79b0cc61c0416c80170186009c0f98b90802f0b6c16c85110f3604f40a8823f017a034c00b883b1236247c5c2895f0402360c5e3833f0002176c023401785b60b64288870100fe25744ad895f12c624444748ae1117224c411686f117de1bfc03d8543002e0dec30a88d880ff1e6c1008d83178e0dea021c2eb0042161c1d6807f008614146418625095a15dc08183271ca6029c18b407580f601d430a814316cd01ee3cd861309a616ca03ac2df05ba0dec10782bf07ee045409f827480e70adc170857680c338f40834021804201843978a5480c3008429b8942804319d4010404380fe010c1e68a54808f105c2a1404385d601fc1e783cd002a12b427e844d02060c9c278811f0776055a010c45117ee369c7298a5515d5002600481d4802f0afc148839d02290026016801108c6002c01081b1027a0494064810f03b6143c021895712ba256c4af8ae11262011c19c8009037a054416283410e9a0cac05e8017015e198c3368def118a22ec27b82df0699005e1718675016a005c190899301b20abc20583b3025e0c52004c12512ae257c498895d15c2256c09e8463045601840578663107619b446288bb05ba0b7c2b9800911ba219c10882bf1b89018633a86b1043e0bbc2b74047824a00840ed804312ae258c116895f1262043c00580c90a1e04f40d8802d0022118c030804700f60202030c12503b6255c4b1822d12be24c44ad88b9078a04f40d88151058a1d341f4816f0de20e2408a81450f6a185c2658b56808f04944ab8963045a2574570895b021e0324287813d0456011c0578663107619b407588ba808f158447483c5021e0324092813d0cea1ac410f80e30d4201f42198dc30c2e14740bb4043821e0494010802d0022002c37d87010e0e1c240578675008625744b1822d008e049c0608173016a05441a080bd0db21b5c00b828308160c8406c8dd6808f158433a81db078a002c092813d02e606f40a882e3058a0fa40b78389067e01f41a387270629010e01681250e0202bc33a86fb03b60f14008825305a6011c09380c100860ed40b98add02a201761a080bc808f0494384870702fe14e45af81db19e6182c1e282530e021bec169802d015e19d4092801102e606f40a880b505c6010c16282b9076a071c5fb822504261a7c0c284710cae06dc0d1905f07de079c45588471ced010e5ee8364804300b40088463001604f409280c9021e143c0108075018201744ae895b12be258c4888ae1126208b402380af0cc62fb441d866d118a10cc1048061010201cc3cd8e3103be024416d85a10b76218410882c503e6010a030c0c100160ce419e833b017a054402480ed128210441dd868503ce018436e80898cf60942039c13d021e2b8405780c10cc62314092883b04122fb421989110de21584447800b01921b14231808100e61dac6a9833f022a0aec162815100fa0d2c02480ed0162092a03ec0c9021e143c0894073827a2b8408780af0cc62314040866d10761bc42878e3101fe077c1e482db0b76218410882c501dd011e087802100ea0174060800b005a004404480c9021e143c4ad879b1c6201f4048810d0d0e2574423812508c601cc03d80e302a20b140f98e770472084c023881110cd0246087860f0f3625742b0888f11d2032405e8af1013a034c5d380f301220aaa03ec33d0676054c05e407392c608b44af893112ba158408780c9024a04f42318073079232ac05e80e302a20b1403e407388c604f4092810f0c1e1e6c03980c881030f1c15f807d82de)))) (q (q (ReplayFast.packedGroup 6 0x240a881f302861be437b80630bbe01fc21781e3105e25744b1888f15c2034c1168c21118a0b6c06b82b10ad100260878023027a00d406081cf0e8a009c0ed802d00a6145c30780af0cc608ac05b800880a3076c0ea80350baa3ddc0f7812104ce253c4a486fb0e261c5436d80d316f622cc24582db01da0272004c22b021e008c09e80350182073c3a2802703b600b402985170c1e02bc3318051017a002408c843d01b6315c066874b02720292004c50900a60bac02e808d079e03f4004855b084a10a418c89b102be0554034405d8d6e142438e8ce10ebe0b3c06e4051804604f401a80c1039e1d1401381db005a012400cc34b05d6008c00c83cf0202070468b8131022a06b401887550cad006638e801919c2005402e86d700a237ac210405d8cf601aa028cf5b0415012628486b7009201440d48ced1b6500ce021810f004604f401a80c103aa073c3a2802703b600b402985170c1e02bc331801302a207cc37c86f700c6175402e85970b2600ca031c1ef0266253c4a482d905b6223c6b888b3025a0c2a02ec0c1006a008c09e81d5039e1d1401381db015e198c021802d00260544029805d006614246b48e3b0cbe05ec0d3818315961c7414380a880bb008c029808900ba018c055871d19c20a940af8eb2811314246b4865f03821c741918761011e139c14082d08027043c029851703aa183c0578035039e03041158089002602de2cb859301c602f408c8139087a315c3a580cd014b1c5405240898baa3ddc2fd8121059e099c37d87610db61b64280867b0631004e115810f00a6145c30780af0182004c05e8089023210f406d8c5702721d2c066808705420292044c5090d6e35a432f81a70e3a1d6a009c0130156006404440ab85d60f3c08081c1026219640d6811481131c7400a8ce10a021d8432a875b047a139c04486d6802714240098d6909d60142029c2b5058e0086010806d06b20c4a021c13d006a03040ea81cf0e8a009c0ed80230a4216040168043189e014c05540838b02148448c871d0032295422980151712139459a402785ae00fc1e288a912b608ec74e80bf0c96009c26e829503e607d408e4033821e046421e85170c1e07cc3318035027a02f40228c570a32033401980b70e26232416c80cf0df21bdc041401d982e00b2005c01d001502ee00e80ba8013002410a40c5801203120a6c01d0319051600e820c828700742d74139803a138a09ac0091efd04ce00e835c825f00745e7412d803a04e2093c00903e1049600e82cc824300240f441158012322a089c01d0e75041600e8eea81ff00740ef40fb8012359207cc009039503ce00e829881df00246dd40ed803a18b2050c01d014103ae00e8b6681c700746be40db803a2bda06ac01d10a5034e00e8886819b007459540c380122e6a05fc01d0f8102c600e85b4814700742d9409f803a0da204ec01d0f8500d60048034812f00241de407f8df204d203cc2b5058e097a035c0db050d006638e8018808700242c082eb123225cc38e8015079a09b41c0805313aa228c03b83190db5007e00e83a716f6145c30789a3036a028c4c3801e806f1aa42848036807b036c2ad40398e3219d428486a901f5008e00480230395009e00e8192804700e405786630192030401181190316009c04a803d008614342878511021e0b845a480a680870074769403d801202bc3318035027a1d140ea803d008601ac0f6807903ea025a03cc3a50bc63a12035cd47167d010e0048745027a00d40ea803d0a22143c08782e10a1a034c05e80791a6d00f600e866300fe1cec04e887f0086232c48d85e1121a1be406682cb167e07b404140278cc60324035803d03aa09ec013406b8ee20bdc17c8b8e807b002433180c90ee201fc48d82cb119600d409e8745007a150437c806a807b002416d82d90ee2198c0648035027a035417e8c770bc21be40414023812a008a013c00905ae00f2011c039015e032406081d50046009c04f850d0a1e1444087858705c234dc053c33d0179027e004801d006a0324331887f1116252448680c1013e010c0e78682813f0024331803505fe1a1429d8e5c804f02bc00482f905ee0b6c16c87710cc6032401a8b8f004e002400e877105f2027c01a40238072008c064406b91d2253c32d85e11cb9008e0ea80af004601aa04bc5f10e2101ae00480350df2002400e80350cc61bdc060806b027a073c04b85150a2610bc2d6839303da246c4ad830309b2223c32d4097803a198c45d887f110e246c4ad894902e2136437b864480d700741d285e301aa373a013c6f90555008e00480350df2002400e80af0cc600d4060877100d6256c0ea891b09b20b6c16c8097027a009c20b841f0556008c32d85e30ecd009e00480c105b200d409e80270dee39745dc8544804f17542ec82e1004e020204fc09f0bc6254a04ec3a50bc60354715409780120074087850f03aa02bc3318035027a35f403588f31236256c05180970a3a02740ef894f0df2027c388409d8a1e198c09e82d905b617dc00085670172105c07c81f306862e9a04bc01d0e2a0a72035c01d17962e144a5839311761be404f806a8107017c1b888e30ae613e420a843708c9020615b82e10b0e142432b910305f501fe00e80968073025406480c1007201fc004801d0b1600d409e814d0206054403b85d907f1) (q (ReplayFast.packedGroup 6 0xd41a081430df20f141c786630baa177c2ee855306e210bc208805712ba256c4b089631222226c1168b7500a607ac34a851f0132003200ac035000a05440ed81d500ba0054087806101921704000c035027a043c28780af0cc6075437b814303b600b43628019024e249c5b187130c32253c4a8894907ca03fc0a688db05be17dc0008491082e0fea00cc035027a02bc0ea86f7021e050c37c85e307ea00c430c86170ad1005602e80328027051438981b90c35001601a80af0032001405e80130192076c016807500de009c08780310c16018c0c5804d01d200542ea8f4a802b01d41ac825f05f60b0488180670eae00f480c801480c7142435b80630baa0b2409382cf17d5018e35b850900ea01bc1ac825f05f60b04033803d1f8a005201ec075035609241784031806a04f408780af0cc60754679892712ba1be437b85e30ac203fc1b88dc305be0b741a9402780ea001400c80af017a004c01681d50aba008c026802700621754164812701260b3c37d87130e2a092c0d0861b04361f9c0c783da804f00d40578019000a02f400981db005a008c0ea8027124d004e01a813d019207540ed838f0bb23aa4093892712aa1c4c38a861500c60082002c019019207540ed80af017e043c01a850f021a08ac0478119087a1bdc07180890c32001416e80b9002600f448d40058cc603540028124802704f43318013108202e2044ccb919e5006609e803503b600b436281d5078a0e3c0578663013e0064087860f0ff6094c49382dd12ba256c37c85d500ea158444d808904b20032053c1bb0289006603a8018813f076c01680a703aa02bc163805100ea0222028c059021e14d408c809f0c16014204fc035027a0f141c78cf3124e25744ad84b90df217142b0889b02d62ebc3b8809e80b30b1c2c08058814f029c061809b0b2e02ac7e380df0aae0ffc06640858192044c08c4081802e00b2036c085002900460088e0880b302041ba402180fe15a200bc06d00420b2404b8267210d003e04e8db1001e275402c4009802e0022008c0110011003e007800881af06cc00440cf8566002202cc0590011033618e80088027004c13e409b81360022065c01304fd031e13480088187045c00440c186a2002205fc289001102de2938008816b039c004402580260092059caf5001102ae89b80088153004c41340a781ca0022052c315001102761728008812f0ea4004409383fe002203ac345001101761a38008808700241a382e51be634b4081804300b900ee004836106a20a2c1d5803a807300e4015402180ea0ae4010408f8332002203ac00900da01d2045c00903f6032a03ac26f105619f41b78e4c80e30024171807080d70994004400380120b8c355806b043e3f7c3fa8e271e1606bc4e080031ebd01c669682b31be6389c63782251ca6040c5a7807480d3091c004406180120b8c072835106c2165c4c980ef051604d40eb8fc700e2018415a81c30a120cbc32b806918dd00ce00482e3002e0acc29381030b16375c18a8a5507b606946ad85790afa0384077803308e6030c19a4005923e0012044c00902460b8c04d859302ce039c10b81fb02920b3c12640198012048c171809b0b0224640738019062a025c167824d042e086c15340858012047c256403d929600f2024c0090a4243d42c0855300b217ec121400d8bbe17741b88049001901e600485210e3219d42c0828d12320a7c22a8c8500b101de15a807280eb00242938df3044a2f8c06c906a80e702d4004402f802600ba037c009057207ec6334069811e022c191403b80123ddc0ee8070806f002403582e30a121aa42c98069009600dc01d824f00de3ddc2a38551135a1dec34d875e80df00242c982e30a121aa401f8679044a0a4c0d180fd0cae11bc646406b8012087c1a2811080cb002428486a90b2611fc1718b99044a00fc0428f77135a0192034c00905c61aa403a80e5068e0cb44c94063827e176c1c6830c80c300242cb80e506a244dc2ad80ef080210aa02ec4ad17c5014e1e18ed880a3002415a82c700f20b0415e852b1ef1012616f8572808f002489b803f0a12164c0a4867d20ce38ec747874f01f500fe004859302cd00f62f1839903dd00c604980810039008e15b8587123201cc03b871d089a11240304019801207fc0fd8f770251004e17a8008801b17742ef83710c8621d4079400981f20024006815d0e3200b2006c095018200240538035005602bc023810f0012030419d8151004600c408c843d0cc6165c01a81cf03aa00340ed801300a6145c3078051003100363318597078a0b5c01f800d0ff6246c30586190c2e0b1c03c80b91bd60b040e3803c8063165c01886b7035217fc024404780120304023802c80870f3c118404185d6246408483cf110a394a019c08d0c52246408482d48063142402040278baa007615b82e106b2097c2b282c10afe042483d81068013025407c80090d0e04f401a80c103aa073c3a2802703b6008c1758033021e00740a881f3005a1b9433a871900a61b5c7ad8031007238746f58f77023225fc10480430ab6165c00f80bd10d23122021c0c7022a30841e080b2803b0074004403385d614842c0828d00de24642828331002a08646ab817c8013075409e80350182073c3a28027005a010c08780af0cc6076c011853500a6183c28b803300a2) (ReplayFast.packedGroup 5 0x4f42ec810f0c1e145c057812f04a6078c29c8645117a253c4a480ff116603ac05180ad091e001c054400b806a04f40068009021e0754002860f019217640578b15023200041ad8663001616fc4d183a1074625744ad86f708ce158407f88b9109603ac0568147011e01f2005c0350012043c0ea80050c1e003406485d90a2e00041ad80af0e261c5400780bd027212ec425800b0dee256c12986f90025003e01a8009021e0754002860f015e003406485d9162a023c08c400d8012001400080af005a04f408781d50c1e145c1ad86630d8a003c0a88143001a268c4ae895b12c22b8406988b909a237bc336868b118a046406580bb0076050407b83c9017a06e4412400d821e075430785170df6005400685d51eee025c1339087060204ec1e080b11c2a094a00ac0151eee025c0604015854602aa007c10f013a0754059809b1eee00344d1895d15c2310c08c808b007d003601a800f021e145c3898715002a07bc1d1800c802b00d408785170bbe0032007c10f0c1e253c4a4856116f6041401f84190231003601a813d017a043c03f81390ad10026000835b015e07542ae8009017a00140068151001e032409e80350cc614442ec80190dee0d040a186f9003a00541fa8371085e15a45df88d500ae18544ae895b01a622e4075805b015a02a4003814a803b04f401a86f90cc60f2432285690a72253c4aa83f506be23a457080d3074606ec0688179107202b40ec80a88033360c389895d12b62b8445c807b0d15004e09e80350792176428886450ad2253c4a4807f11d222cc0688543046e028a007c005001200042c08521016a00b4290800e801b00140048001015e0034041802c801b08ac009800c802b00d41d180a68027161c04e807500823c84036400d806a03242ec85110cc604640c580851bc631dc37c86f711d207344a780a10049002600081d5017e162c04e80af008601740678103016e031c004804f14aa04dc2be83c1190602940e18433018a3fa409540058102000601a813d015e198c0ea81db078a00140a886f90286005405e800d021e00043078253124e25744b186f70bbe2b840cf83f5118a15a2000c00d000a0054025815103b600b40ea80af0002032415a82c700a20d6428485931d1e02d471d8759008d003601a813d002a02f40ea80af000a054437c81db005a0f141c7800d01921bdc00985d91d52049c49389550e2618541168694802700d405781db005a00140a880150aba02f41a081d502860f141c78023003a17540938013124d003601a813d017a0d040ea81430d8a076c1e2838f0b02148402c800d024e249c0a287130c2a06ec010400d827a))) (q (ReplayFast.packedGroup 3 0x4001815f0311001e00580010012000c04e8079000d002e01a800100ca00aa004c0350006005c01540078a420124008877b0bf63a92001c035027a07540ed83c5071e000c0a88005017a00043438745006e0464003810f005a1b1403b801f0552183c04388a701ea249c21c86f90bba1a52003c001006e01e40164003800201d40348002800b0254016800500021c6400a400580d6000402e80d700c1000604a8035027a0754057866300020d6c004810f000a145c307800d0192176401686c50016054437c81430dee0064003895d12b615844a588b9014203ac051807f00be15a446d8197091e11042b54007806a) (q (ReplayFast.packedGroup 2 0x1bdc06480050bb21d1405e8341008a378c08d88eb00fe233c014400980ba02dc02a8070800f043c609801f11c90016016800501220002002c2b7005a01cc0004003812a002400181d5000a00040058007021e003400d800f191a03c408582ad011a1bec22c8bf6801f000411283c1079e021c2198ffa801b) (ReplayFast.packedGroup 1 0x1f200d400180c9000a176400086870e8a00b4372802f182e07540a880390232062c0058009000d002e01a813d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h54 h58 h59 h64 h91 h112 h114 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z894 u114 114),Z3994,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u65 Z1675 65),(R u112 Z2369 112)⟩,⟨⟨(R u71 Z302 71),Z3545,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1086 70),Z4103,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1847,(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u91 Z506 91),Z3742,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1290,(R u112 Z2045 112),Z2811⟩,⟨⟨(R u70 Z668 70),Z3911,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1476 u125 125),(R u112 Z2250 112),Z3097⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z935 91),Z4014,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1715,(R u112 Z2411 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3596,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4123,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,(R Z2644 u123 123)⟩,⟨⟨Z556,Z3791,Z556,Z556⟩,(R u91 Z1350 91),(R u121 Z2093 121),Z2837⟩,⟨⟨(R u71 Z714 71),(R Z3933 u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1496 32),(R u112 Z2267 112),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3436,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z987,Z4036,Z987,Z987⟩,Z1760,(R u112 Z2463 112)⟩,⟨⟨(R u65 Z411 65),Z3641,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u32 Z1174 32),Z4156,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1944 70),(R Z2697 u114 114)⟩,⟨⟨Z593,Z3854,Z593,Z593⟩,(R u32 Z1392 32),(R (R Z2141 u44 44) u58 58),Z2857⟩,⟨⟨(R u112 Z772 112),Z3952,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1534,Z2309,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3500,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z4058,Z1034,Z1034⟩,Z1798,Z2488⟩,⟨⟨Z459,Z3691,Z459,Z459⟩,(R Z1237 u27 27),(R u71 Z1993 71),(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨(R Z630 u69 69),Z3885,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1438,Z2188,(R Z2909 u118 118)⟩,⟨⟨(R u65 Z834 65),(R Z3974 u60 60),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1592 32),Z2346,Z3295⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3998,Z898,Z898⟩,(R u65 Z1682 65),Z2380⟩,⟨⟨(R u71 Z310 71),Z3559,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1097 70),Z4109,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1851,Z2613⟩,⟨⟨(R u91 Z519 91),Z3757,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1294 u58 58),(R u112 Z2054 112),Z2815⟩,⟨⟨(R u70 Z676 70),Z3917,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R u112 Z2255 112),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3390,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z4020,Z947,Z947⟩,Z1730,(R u112 Z2415 112)⟩,⟨⟨(R u1 Z377 1),Z3615,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),(R Z4129 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1902 u69 69),Z2679⟩,⟨⟨Z562,Z3825,Z562,Z562⟩,(R u91 Z1356 91),(R u121 Z2102 121),Z2841⟩,⟨⟨(R u71 Z723 71),Z3937,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2276,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z187,Z3443,Z187,Z187⟩,⟨Z995,Z4042,Z995,Z995⟩,Z1774,(R u112 Z2469 112)⟩,⟨⟨Z424,Z3652,Z424,Z424⟩,⟨Z1190,Z4160,Z1190,Z1190⟩,Z1958,(R u54 Z2706 54)⟩,⟨⟨(R Z602 u5 5),Z3873,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1405 91),Z2150,(R u54 Z2863 54)⟩,⟨⟨(R u1 Z795 1),Z3958,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1544 32),Z2320,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3508,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4062,Z1041,Z1041⟩,(R (R Z1824 u44 44) u52 52),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z468,Z3710,Z468,Z468⟩,(R u121 Z1252 121),(R u71 Z2000 71),(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨(R u6 Z641 6),Z3897,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1451,(R (R Z2195 u44 44) u59 59),(R u57 Z2924 57)⟩,⟨⟨Z847,Z3978,Z847,Z847⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2356 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z919 u27 27),Z4006,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1693,Z2395⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3568,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4113,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1876 u5 5),Z2623⟩,⟨⟨Z530,Z3778,Z530,Z530⟩,Z1307,(R u57 Z2070 57),Z2821⟩,⟨⟨(R u7 Z691 7),Z3921,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1486,Z2259,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨(R Z973 u52 52),Z4026,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1745 u114 114),Z2420⟩,⟨⟨Z391,Z3619,Z391,Z391⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2683⟩,⟨⟨Z575,Z3829,Z575,Z575⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2109 121),Z2846⟩,⟨⟨(R u71 Z730 71),Z3942,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2289,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3465,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z4046,Z1002,Z1002⟩,Z1780,(R u112 Z2475 112)⟩,⟨⟨Z434,Z3658,Z434,Z434⟩,⟨(R Z1210 u96 96),Z4164,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1968 7),Z2738⟩,⟨⟨Z613,Z3877,Z613,Z613⟩,Z1415,Z2161,Z2891⟩,⟨⟨(R u1 Z806 1),Z3962,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1573 91),(R Z2327 u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3514,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1831,(R u57 Z2505 57)⟩,⟨⟨Z474,Z3716,Z474,Z474⟩,(R u121 Z1260 121),Z2005,(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨(R u6 Z648 6),Z3901,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1455,Z2209,(R u57 Z2928 57)⟩,⟨⟨(R u50 Z858 50),Z3982,(R u50 Z858 50),(R u50 Z858 50)⟩,(R (R u32 Z1613 32) u64 64),Z2360,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,(R Z4010 u60 60),Z928,Z928⟩,Z1704,Z2401⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3589,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),Z4119,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1884,Z2630⟩,⟨⟨(R Z551 u44 44),Z3784,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1319 u122 122),(R u57 Z2078 57),Z2833⟩,⟨⟨(R u7 Z700 7),Z3929,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,Z2263,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3427,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z977 u52 52),Z4030,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1751,Z2425⟩,⟨⟨(R u65 Z403 65),Z3625,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1158,Z4139,Z1158,Z1158⟩,(R u54 (R u6 Z1925 6) 54),Z2693⟩,⟨⟨Z579,Z3837,Z579,Z579⟩,Z1375,Z2126,Z2853⟩,⟨⟨(R u32 Z745 32),Z3946,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1529 u96 96),Z2302,Z3211⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3488,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1019,Z4052,Z1019,Z1019⟩,Z1794,(R u112 Z2484 112)⟩,⟨⟨Z450,Z3665,Z450,Z450⟩,(R u57 Z1225 57),(R u7 Z1976 7),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z622,Z3881,Z622,Z622⟩,(R Z1427 u96 96),(R Z2168 u122 122),Z2903⟩,⟨⟨(R u65 Z824 65),Z3970,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1579 91),Z2335,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3521,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z4087 u60 60),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1837,(R u121 Z2529 121)⟩,⟨⟨(R Z495 u27 27),Z3722,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1272,(R Z2035 u48 48),(R u54 (R u50 Z2771 50) 54)⟩,⟨⟨Z656,Z3905,Z656,Z656⟩,Z1460,(R Z2219 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z872,Z3988,Z872,Z872⟩,(R u1 Z1655 1),Z2365,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z895 u114 114),Z3995,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u65 Z1676 65),(R u112 Z2371 112)⟩,⟨⟨(R u71 Z303 71),Z3546,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z4104,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1848,(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u91 Z510 91),Z3746,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1291 u58 58),(R u112 Z2048 112),Z2812⟩,⟨⟨(R u70 Z670 70),Z3912,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1477 u125 125),Z2251,Z3098⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4015,Z937,Z937⟩,Z1720,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3598,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1132,Z4126,Z1132,Z1132⟩,Z1895,(R Z2645 u123 123)⟩,⟨⟨Z557,Z3792,Z557,Z557⟩,(R u91 Z1351 91),(R u121 Z2096 121),Z2838⟩,⟨⟨(R u71 Z717 71),(R Z3934 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1497 32),(R u112 Z2268 112),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z141,Z3437,Z141,Z141⟩,⟨Z990,Z4037,Z990,Z990⟩,Z1763,(R u112 Z2464 112)⟩,⟨⟨(R u65 Z412 65),Z3644,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u32 Z1178 32),Z4157,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1946 70),(R Z2699 u114 114)⟩,⟨⟨Z596,Z3861,Z596,Z596⟩,(R (R Z1399 u27 27) u60 60),(R Z2142 u58 58),Z2858⟩,⟨⟨(R u112 Z778 112),Z3955,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1537 32),Z2311,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3501,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4059,Z1035,Z1035⟩,Z1799,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z460,Z3696,Z460,Z460⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z1994 71),(R u54 Z2755 54)⟩,⟨⟨Z633,Z3886,Z633,Z633⟩,Z1445,(R (R Z2191 u44 44) u59 59),Z2910⟩,⟨⟨(R u65 Z837 65),Z3975,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1595 32),Z2348,(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z4003,Z902,Z902⟩,(R u65 Z1684 65),Z2382⟩,⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),(R Z4110 u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z522,Z3763,Z522,Z522⟩,(R Z1295 u58 58),Z2060,Z2817⟩,⟨⟨(R u70 Z677 70),Z3918,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1482 32),(R u112 Z2256 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3408,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z4021,Z951,Z951⟩,(R Z1742 u114 114),(R u112 Z2416 112)⟩,⟨⟨(R u1 Z379 1),Z3616,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1905,Z2680⟩,⟨⟨Z565,Z3826,Z565,Z565⟩,(R u91 Z1360 91),(R u121 Z2104 121),Z2843⟩,⟨⟨(R u71 Z726 71),Z3938,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2280,Z3200⟩⟩,⟨⟨⟨Z188,Z3446,Z188,Z188⟩,⟨Z998,Z4043,Z998,Z998⟩,Z1775,(R u112 Z2471 112)⟩,⟨⟨Z425,Z3653,Z425,Z425⟩,⟨Z1193,Z4161,Z1193,Z1193⟩,(R u7 Z1962 7),(R u54 Z2707 54)⟩,⟨⟨Z609,Z3874,Z609,Z609⟩,(R u91 Z1409 91),Z2152,(R u54 Z2875 54)⟩,⟨⟨(R u1 Z798 1),Z3959,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,(R Z2323 u125 125),Z3245⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3509,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4078,Z1043,Z1043⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2499 57)⟩,⟨⟨Z469,Z3712,Z469,Z469⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2002 71),(R u54 Z2762 54)⟩,⟨⟨(R u6 Z642 6),Z3898,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1452,(R Z2196 u59 59),(R u57 Z2925 57)⟩,⟨⟨(R u50 Z849 50),Z3979,(R u50 Z849 50),(R u50 Z849 50)⟩,(R (R u32 Z1610 32) u64 64),(R u112 Z2357 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z924 u27 27),Z4007,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1695,Z2396⟩,⟨⟨Z315,Z3569,Z315,Z315⟩,⟨(R u7 Z1118 7),Z4114,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,Z2624⟩,⟨⟨Z532,Z3780,Z532,Z532⟩,Z1312,(R u57 Z2072 57),Z2823⟩,⟨⟨(R u7 Z694 7),Z3922,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1487,(R u112 Z2260 112),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3422,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z974 u52 52),Z4027,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1746,Z2421⟩,⟨⟨(R u65 Z396 65),Z3620,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u54 (R u6 Z1921 6) 54),Z2690⟩,⟨⟨Z576,Z3830,Z576,Z576⟩,(R (R u91 Z1372 91) u123 123),Z2112,Z2847⟩,⟨⟨(R u71 Z732 71),Z3943,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,Z2297,(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3467,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z4047,Z1003,Z1003⟩,Z1783,(R u112 Z2477 112)⟩,⟨⟨Z437,Z3660,Z437,Z437⟩,⟨(R Z1213 u96 96),(R Z4165 u60 60),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1971 7),Z2742⟩,⟨⟨Z616,Z3878,Z616,Z616⟩,Z1416,(R Z2164 u122 122),Z2892⟩,⟨⟨(R u1 Z809 1),Z3967,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1575,(R Z2328 u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3515,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4084,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1832,(R u57 Z2506 57)⟩,⟨⟨Z478,Z3718,Z478,Z478⟩,(R u121 Z1261 121),Z2011,(R u54 Z2767 54)⟩,⟨⟨(R u6 Z650 6),Z3902,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1456,Z2211,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u50 Z860 50),Z3983,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u1 Z1644 1),Z2361,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z929 91),Z4011,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u50 Z1705 50),(R Z2404 u48 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3591,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),(R Z4120 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1886,Z2632⟩,⟨⟨(R Z553 u44 44),Z3786,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1320 u122 122),(R u57 Z2080 57),Z2834⟩,⟨⟨(R u7 Z701 7),Z3930,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1492 32),Z2264,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3432,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,Z4031,Z981,Z981⟩,Z1752,Z2427⟩,⟨⟨(R u65 Z405 65),Z3627,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,Z4153,Z1163,Z1163⟩,(R u70 Z1935 70),(R Z2694 u114 114)⟩,⟨⟨Z580,Z3839,Z580,Z580⟩,(R u32 Z1386 32),Z2135,Z2854⟩,⟨⟨(R u32 Z751 32),Z3947,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1530 u96 96),Z2304,Z3227⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3491,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1022,Z4053,Z1022,Z1022⟩,Z1795,(R u112 Z2485 112)⟩,⟨⟨Z451,Z3670,Z451,Z451⟩,(R u57 Z1226 57),(R u7 Z1977 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z625,Z3882,Z625,Z625⟩,Z1428,(R Z2169 u122 122),(R Z2906 u118 118)⟩,⟨⟨(R u65 Z828 65),Z3971,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1584 u96 96),Z2336,Z3291⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3522,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4088,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1839,(R u121 Z2531 121)⟩,⟨⟨(R Z498 u27 27),Z3733,(R Z498 u27 27),(R Z498 u27 27)⟩,Z1274,Z2038,Z2806⟩,⟨⟨(R u70 Z661 70),Z3906,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,(R Z2220 u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z873,Z3991,Z873,Z873⟩,Z1661,(R u112 Z2366 112),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z896 u114 114),Z3996,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u65 Z1679 65),Z2372⟩,⟨⟨(R u71 Z308 71),Z3550,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1091 70),Z4107,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1849,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u91 Z512 91),Z3749,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1292 u58 58),Z2049,Z2813⟩,⟨⟨(R u70 Z673 70),Z3915,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),Z2252,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3386,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z939 91),Z4016,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1721,(R u112 Z2413 112)⟩,⟨⟨(R u1 Z370 1),Z3613,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1900 u69 69),(R Z2646 u123 123)⟩,⟨⟨Z559,Z3823,Z559,Z559⟩,(R u91 Z1353 91),(R u121 Z2098 121),Z2839⟩,⟨⟨(R u71 Z720 71),Z3935,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,Z2269,Z3158⟩⟩,⟨⟨⟨Z161,Z3439,Z161,Z161⟩,⟨Z992,Z4038,Z992,Z992⟩,Z1768,(R u112 Z2466 112)⟩,⟨⟨Z417,Z3645,Z417,Z417⟩,⟨(R u32 Z1181 32),Z4158,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1949 70),Z2700⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,(R u91 Z1403 91),(R (R Z2143 u44 44) u58 58),Z2859⟩,⟨⟨(R Z786 u96 96),Z3956,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1538 32),Z2315,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3503,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,(R Z4060 u60 60),Z1037,Z1037⟩,(R (R Z1820 u44 44) u52 52),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z463,Z3707,Z463,Z463⟩,(R u121 Z1249 121),(R u71 Z1997 71),(R u54 (R u50 Z2758 50) 54)⟩,⟨⟨(R u6 Z635 6),Z3895,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1448,(R (R Z2193 u44 44) u59 59),(R Z2911 u118 118)⟩,⟨⟨Z840,Z3976,Z840,Z840⟩,(R u32 Z1601 32),(R Z2351 u48 48),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4004,Z905,Z905⟩,(R u65 Z1685 65),Z2393⟩,⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1105 u118 118),Z4111,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1863,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z527,Z3775,Z527,Z527⟩,Z1296,Z2064,Z2818⟩,⟨⟨(R u70 Z679 70),Z3919,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1484 32),Z2257,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3412,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z963,Z4022,Z963,Z963⟩,(R Z1743 u114 114),(R u112 Z2418 112)⟩,⟨⟨(R u1 Z385 1),Z3617,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1148 71),Z4131,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1914 6),Z2681⟩,⟨⟨Z569,Z3827,Z569,Z569⟩,(R u91 Z1365 91),(R u121 Z2106 121),Z2844⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2283,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨Z189,Z3458,Z189,Z189⟩,⟨Z999,Z4044,Z999,Z999⟩,Z1777,(R u112 Z2472 112)⟩,⟨⟨Z431,Z3654,Z431,Z431⟩,⟨Z1196,(R Z4162 u60 60),Z1196,Z1196⟩,(R u7 Z1965 7),Z2712⟩,⟨⟨Z610,Z3875,Z610,Z610⟩,(R u91 Z1410 91),Z2156,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3960,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u91 Z1571 91),(R Z2325 u125 125),Z3247⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3510,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4079,Z1045,Z1045⟩,Z1826,(R u57 Z2502 57)⟩,⟨⟨Z472,Z3713,Z472,Z472⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z2003 71),(R u54 (R u50 Z2764 50) 54)⟩,⟨⟨(R u6 Z644 6),Z3899,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1453,Z2198,(R u57 Z2926 57)⟩,⟨⟨(R u50 Z854 50),Z3980,(R u50 Z854 50),(R u50 Z854 50)⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2358 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z4008,Z925,Z925⟩,(R u50 Z1696 50),Z2398⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3570,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z4117,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1881,Z2626⟩,⟨⟨Z533,Z3782,Z533,Z533⟩,(R Z1317 u122 122),(R u57 Z2074 57),Z2824⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1488,(R u112 Z2261 112),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3424,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z975 u52 52),Z4028,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1748,Z2422⟩,⟨⟨(R u65 Z399 65),Z3621,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),(R Z4137 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1923 6),Z2691⟩,⟨⟨Z577,Z3833,Z577,Z577⟩,(R (R u91 Z1373 91) u123 123),Z2117,Z2849⟩,⟨⟨Z735,Z3944,Z735,Z735⟩,Z1526,Z2299,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3469,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4049,Z1004,Z1004⟩,Z1786,(R u112 Z2482 112)⟩,⟨⟨Z440,Z3661,Z440,Z440⟩,⟨Z1216,(R Z4166 u60 60),Z1216,Z1216⟩,(R u7 Z1973 7),Z2745⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,Z1417,(R Z2166 u122 122),Z2893⟩,⟨⟨(R u1 Z811 1),Z3968,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1576,Z2329,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3517,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,Z1833,(R u121 Z2525 121)⟩,⟨⟨Z481,Z3719,Z481,Z481⟩,Z1269,Z2023,(R u54 Z2768 54)⟩,⟨⟨(R u6 Z651 6),Z3903,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1457,Z2214,(R u121 Z2942 121)⟩,⟨⟨(R u50 Z863 50),Z3984,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u1 Z1647 1),Z2362,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z4012,Z931,Z931⟩,(R u50 Z1707 50),(R u112 Z2409 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3593,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4121,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1889,(R Z2641 u123 123)⟩,⟨⟨Z554,Z3787,Z554,Z554⟩,(R Z1321 u122 122),(R u57 Z2081 57),Z2835⟩,⟨⟨(R u7 Z703 7),Z3931,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1493 32),Z2265,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3433,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z984,Z4032,Z984,Z984⟩,Z1754,Z2434⟩,⟨⟨(R u65 Z408 65),Z3629,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u32 Z1168 32),Z4154,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1938 70),(R Z2695 u114 114)⟩,⟨⟨Z584,Z3840,Z584,Z584⟩,(R u32 Z1387 32),(R (R Z2138 u44 44) u58 58),Z2855⟩,⟨⟨(R Z761 u48 48),Z3948,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1531 u96 96),Z2306,Z3231⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3495,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4054,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1796,(R u112 Z2486 112)⟩,⟨⟨Z454,Z3689,Z454,Z454⟩,(R u57 Z1234 57),(R u7 Z1978 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3883,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1431,Z2170,(R Z2907 u118 118)⟩,⟨⟨(R u65 Z830 65),Z3972,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1588 32),Z2337,Z3292⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4089,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1841,(R u121 Z2532 121)⟩,⟨⟨(R Z500 u27 27),Z3735,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1277,(R u112 Z2042 112),Z2807⟩,⟨⟨(R u70 Z664 70),Z3907,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,(R Z2221 u123 123),Z3095⟩,⟨⟨Z876,Z3992,Z876,Z876⟩,(R u65 Z1670 65),(R u112 Z2367 112),Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3335,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z897 u114 114),Z3997,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u65 Z1681 65),Z2374⟩,⟨⟨(R u71 Z309 71),Z3557,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1095 70),Z4108,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1850,Z2594⟩,⟨⟨(R u91 Z516 91),Z3756,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1293 u58 58),(R u112 Z2051 112),Z2814⟩,⟨⟨(R u70 Z674 70),Z3916,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),(R u112 Z2254 112),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z942 91),Z4018,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1724,(R u112 Z2414 112)⟩,⟨⟨(R u1 Z373 1),Z3614,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4128,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z561,Z3824,Z561,Z561⟩,(R u91 Z1354 91),(R u121 Z2100 121),Z2840⟩,⟨⟨(R u71 Z721 71),Z3936,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1506,Z2273,(R u54 Z3178 54)⟩⟩,⟨⟨⟨Z163,Z3441,Z163,Z163⟩,⟨Z994,Z4039,Z994,Z994⟩,Z1769,(R u112 Z2467 112)⟩,⟨⟨Z421,Z3651,Z421,Z421⟩,⟨Z1186,(R Z4159 u60 60),Z1186,Z1186⟩,(R Z1952 u118 118),(R u54 Z2704 54)⟩,⟨⟨(R Z601 u5 5),Z3868,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1404 91),Z2148,(R u54 Z2862 54)⟩,⟨⟨Z792,Z3957,Z792,Z792⟩,(R u32 Z1543 32),Z2317,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3505,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z4061,Z1039,Z1039⟩,(R (R Z1823 u44 44) u52 52),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,(R u121 Z1251 121),(R u71 Z1999 71),(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨(R u6 Z638 6),Z3896,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1450,(R (R Z2194 u44 44) u59 59),(R u57 Z2923 57)⟩,⟨⟨Z845,Z3977,Z845,Z845⟩,(R u32 Z1608 32),(R Z2353 u48 48),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z4005,Z911,Z911⟩,Z1687,Z2394⟩,⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z4112,Z1110,Z1110⟩,(R Z1875 u5 5),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z528,Z3776,Z528,Z528⟩,Z1306,(R u57 Z2067 57),Z2819⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,(R u32 Z1485 32),Z2258,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3415,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z972,Z4023,Z972,Z972⟩,(R Z1744 u114 114),Z2419⟩,⟨⟨(R u1 Z386 1),Z3618,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u54 (R u6 Z1915 6) 54),Z2682⟩,⟨⟨Z570,Z3828,Z570,Z570⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2107 121),Z2845⟩,⟨⟨(R u71 Z729 71),Z3941,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2285,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨Z190,Z3462,Z190,Z190⟩,⟨Z1001,(R Z4045 u60 60),Z1001,Z1001⟩,Z1778,(R u112 Z2473 112)⟩,⟨⟨Z433,Z3656,Z433,Z433⟩,⟨Z1202,Z4163,Z1202,Z1202⟩,(R u7 Z1967 7),Z2713⟩,⟨⟨Z612,Z3876,Z612,Z612⟩,(R u91 Z1411 91),Z2158,Z2890⟩,⟨⟨(R u1 Z804 1),Z3961,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1572 91),(R Z2326 u125 125),Z3257⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4080,Z1048,Z1048⟩,Z1828,(R u57 Z2503 57)⟩,⟨⟨Z473,Z3715,Z473,Z473⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z2004 71),(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨(R u6 Z647 6),Z3900,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1454,Z2207,(R u57 Z2927 57)⟩,⟨⟨Z856,Z3981,Z856,Z856⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2359 112),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z926 91),(R Z4009 u60 60),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u50 Z1701 50),Z2399⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3581,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),Z4118,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1883,Z2627⟩,⟨⟨Z548,Z3783,Z548,Z548⟩,(R Z1318 u122 122),(R u57 Z2076 57),Z2829⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,(R u112 Z2262 112),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3425,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z976 u52 52),(R Z4029 u60 60),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1749,Z2424⟩,⟨⟨(R u65 Z402 65),Z3623,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u54 (R u6 Z1924 6) 54),Z2692⟩,⟨⟨Z578,Z3835,Z578,Z578⟩,(R (R u91 Z1374 91) u123 123),Z2124,Z2850⟩,⟨⟨Z739,Z3945,Z739,Z739⟩,(R Z1528 u96 96),Z2301,(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3470,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1013,Z4051,Z1013,Z1013⟩,Z1789,(R u112 Z2483 112)⟩,⟨⟨Z443,Z3663,Z443,Z443⟩,⟨(R u57 Z1223 57),Z4167,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1974 7),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,Z1421,(R Z2167 u122 122),Z2902⟩,⟨⟨(R u65 Z821 65),Z3969,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1578 91),Z2334,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3519,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4086,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1835,(R u121 Z2528 121)⟩,⟨⟨Z487,Z3721,Z487,Z487⟩,Z1271,(R Z2033 u48 48),(R u54 (R u50 Z2770 50) 54)⟩,⟨⟨(R u6 Z653 6),Z3904,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1459,(R Z2217 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z866,Z3987,Z866,Z866⟩,(R u1 Z1653 1),Z2363,Z3321⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨(R u91 Z933 91),Z4013,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u50 Z1710 50),(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3595,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4122,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1890,(R Z2642 u123 123)⟩,⟨⟨Z555,Z3789,Z555,Z555⟩,(R u91 Z1349 91),(R u57 Z2083 57),Z2836⟩,⟨⟨Z709,Z3932,Z709,Z709⟩,(R u32 Z1494 32),(R u112 Z2266 112),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3434,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z4034,Z986,Z986⟩,Z1758,(R u112 Z2462 112)⟩,⟨⟨(R u65 Z409 65),Z3632,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u32 Z1172 32),(R Z4155 u60 60),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1940 70),(R Z2696 u114 114)⟩,⟨⟨Z590,Z3841,Z590,Z590⟩,Z1389,(R (R Z2140 u44 44) u58 58),Z2856⟩,⟨⟨(R u112 Z769 112),Z3951,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1533 u96 96),Z2307,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3498,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4057,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1797,(R u112 Z2487 112)⟩,⟨⟨Z457,Z3690,Z457,Z457⟩,(R u57 Z1235 57),(R u71 Z1991 71),(R Z2752 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3884,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1436,Z2183,(R Z2908 u118 118)⟩,⟨⟨(R u65 Z832 65),(R Z3973 u60 60),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1590 32),Z2339,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3540,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4102,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1846,(R Z2537 u114 114)⟩,⟨⟨(R u91 Z503 91),Z3739,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1283,Z2043,Z2808⟩,⟨⟨(R u70 Z667 70),Z3908,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,(R Z2222 u123 123),Z3096⟩,⟨⟨Z882,Z3993,Z882,Z882⟩,(R u65 Z1673 65),(R u112 Z2368 112),Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
