import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2465066 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473779) (lf 155653) (lf 155653)) (lf 1333091880732491784) (lf 1044949476249747592) (lf 132507057823949)) (node (node (lf 1695919) (lf 11274616839) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 16174948557) (lf 3080313)) (node (node (lf 963853893275631750) (lf 116559507521576) (lf 963853893275631750) (lf 963853893275631750)) (lf 103916399583387) (lf 122610245001371) (lf 3326223)) (node (node (lf 106113677893785) (lf 15705342052) (lf 106113677893785) (lf 106113677893785)) (lf 14161633475) (lf 130307766132933) (lf 3342661))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 1053955576194228418) (lf 909391)) (node (node (lf 5570224147) (lf 15301640199) (lf 5570224147) (lf 5570224147)) (lf 417827) (lf 14295916691) (lf 141304224653501)) (node (node (lf 720660063086346376) (lf 131953475846196) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916399665325) (lf 1826911) (lf 3244315)) (node (lf 12013854883) (lf 125907571876035) (lf 1612349146315407398) (lf 3342673))) (node (node (node (lf 1368199) (lf 10201636888) (lf 1368199) (lf 1368199)) (lf 1053944578930204834) (lf 1062963875027697860) (lf 141303419347177)) (node (node (lf 29139004497941) (lf 1572881) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 14295908548) (lf 141303956250817)) (node (node (lf 120409073868947) (lf 14631305306) (lf 120409073868947) (lf 120409073868947)) (lf 9298010295745849426076) (lf 17248805025) (lf 3506473)) (node (lf 95119098552483) (lf 47834058006599) (lf 131407546245323) (lf 3490139))) (node (node (node (lf 630829) (lf 14630821978) (lf 630829) (lf 630829)) (lf 15906218149) (lf 16040714443) (lf 679987)) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (lf 106115288703129) (lf 1108007568553951430) (lf 3547567)) (node (node (lf 12684861589) (lf 125358553464916) (lf 12684861589) (lf 12684861589)) (lf 4765294659) (lf 15369789603) (lf 3408183)) (node (lf 2751782947) (lf 40136939708425) (lf 68727060930637) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (lf 101716705222821) (lf 1486237360290627659) (lf 139104127590605)) (node (node (lf 401425) (lf 1523719) (lf 401425) (lf 401425)) (lf 106114751766697) (lf 5839167571) (lf 141303956185273)) (node (node (lf 13745439023113) (lf 15704850472) (lf 13745439023113) (lf 13745439023113)) (lf 103366643761306) (lf 122060489179290) (lf 3227925)) (node (node (lf 7084274890716363292816) (lf 16108044400) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 55530236715075) (lf 1062977070778040516) (lf 3375433))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (lf 96218878664867) (lf 5436448837) (lf 131957436268718)) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 14698569923) (lf 140754468831420)) (node (node (lf 828750302635262088) (lf 13423296584) (lf 828750302635262088) (lf 828750302635262088)) (lf 139100906021021) (lf 6376054863) (lf 3244321)) (node (lf 1351717) (lf 117111747322053) (lf 136904835899593) (lf 3473749))) (node (node (node (lf 79790579942186610048679940) (lf 12080685108) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315267629) (lf 7449747535) (lf 132507057660081)) (node (node (lf 83417800140907063963435012) (lf 14228267092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996881045) (lf 117112082825364) (lf 3162371)) (node (node (lf 1946378261) (lf 16644571256) (lf 1946378261) (lf 1946378261)) (lf 106115557105825) (lf 17181687968) (lf 3309867)) (node (lf 125905692565667) (lf 5839118407) (lf 131407411962027) (lf 3342685))) (node (node (node (lf 1679493) (lf 1917061) (lf 1679493) (lf 1679493)) (lf 11879702695) (lf 8781650092566125297862) (lf 2023603)) (node (node (lf 7822230220957683957892) (lf 116558433779736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614280857) (lf 1108007568553853078) (lf 3227913)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 5033746499) (lf 1876069) (lf 3522871)) (node (lf 92370185240710) (lf 12101424440460528091144) (lf 13429734148748914294828) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (lf 128104447385737) (lf 120410282221763) (lf 8855504637150434525356)) (node (node (lf 1450129) (lf 13422362631) (lf 1450129) (lf 1450129)) (lf 7084346957107568115856) (lf 6107619411) (lf 136905708339384)) (node (node (lf 1261025489527685128) (lf 12483723316) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723570810925) (lf 68725718605909) (lf 3277079)) (node (node (lf 6644080675) (lf 138554572243056) (lf 6644080675) (lf 6644080675)) (lf 46734412161093) (lf 1062977070777794724) (lf 3539273))) (node (node (node (lf 1613957) (lf 57349) (lf 1613957) (lf 1613957)) (lf 129204227498147) (lf 7315497029) (lf 1657386792662171728)) (node (node (lf 12013723795) (lf 16912449543) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 51132995624981) (lf 25636487262)) (node (node (lf 102815008792731) (lf 15302344804) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472877) (lf 14967070879) (lf 3178789)) (node (lf 55528894275619) (lf 7822338331541218279556) (lf 136905372803241) (lf 3408215))) (node (node (node (lf 6198790635083801870468) (lf 1572997) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686315) (lf 7449731143) (lf 9445818464107210014928)) (node (node (lf 99516071190675) (lf 15301640209) (lf 99516071190675) (lf 99516071190675)) (lf 846776247694688404) (lf 47834326425623) (lf 3227907)) (node (node (lf 4093878293) (lf 119860189937736) (lf 4093878293) (lf 4093878293)) (lf 141300197695665) (lf 1859683) (lf 3309873)) (node (lf 125906229469349) (lf 118211393167559) (lf 1071986469458690218) (lf 3375461))) (node (node (node (lf 918828892453732484) (lf 16644087928) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 12396576851988690042896) (lf 135255098540210)) (node (node (lf 47830433718291) (lf 15704719384) (lf 47830433718291) (lf 47830433718291)) (lf 136901614182553) (lf 52233044189211) (lf 3260685)) (node (node (lf 999887088878043286) (lf 131955757547606) (lf 999887088878043286) (lf 999887088878043286)) (lf 97322144410151951708749891) (lf 59930162274341) (lf 3309885)) (node (lf 26940786663461) (lf 128106595147973) (lf 132507057873101) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 129206509461699) (lf 1957999)) (node (node (lf 1812111379) (lf 14362001415) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 6107586579) (lf 68726792364093)) (node (node (lf 88520954912905) (lf 117659824472116) (lf 88520954912905) (lf 88520954912905)) (lf 106115557187765) (lf 68725718556749) (lf 3490073)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 196819964149830) (lf 3342667))) (node (node (node (lf 319495) (lf 139269) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 15906480331) (lf 141303419363561)) (node (node (lf 1220629) (lf 11274616849) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 1531274456545771540) (lf 17249050865)) (node (node (lf 120409073885339) (lf 16912957564) (lf 120409073885339) (lf 120409073885339)) (lf 7084401006900703232156) (lf 122610245099679) (lf 3375401)) (node (lf 55528894341157) (lf 8412670172896167501956) (lf 1117024664621449384) (lf 3539287))) (node (node (node (lf 368657) (lf 14228168788) (lf 368657) (lf 368657)) (lf 11879686309) (lf 14966989007) (lf 9445818464106941382832)) (node (node (lf 117110136283283) (lf 16643981329) (lf 117110136283283) (lf 117110136283283)) (lf 3422871575) (lf 1540278906820018198) (lf 3416479)) (node (node (lf 10537361557) (lf 136352864600136) (lf 10537361557) (lf 10537361557)) (lf 1153027620096901280) (lf 811075) (lf 3473717)) (node (lf 8412526037914533249156) (lf 963883583378350214) (lf 1941613) (lf 3539301))) (node (node (node (lf 1433735) (lf 1105937) (lf 1433735) (lf 1433735)) (lf 1369121227708629008) (lf 132505178595529) (lf 3080313)) (node (node (lf 118207768879251) (lf 98967321215016) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424494424216) (lf 12765561280206010400794) (lf 3211535)) (node (node (lf 10805829789) (lf 15705260122) (lf 10805829789) (lf 10805829789)) (lf 15235326147) (lf 1603340847750348836) (lf 3490115)) (node (lf 1333091880732508196) (lf 1044949476249747652) (lf 130307900350637) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (lf 128104447402149) (lf 1044949476249731208) (lf 132507057823917)) (node (node (lf 927837191354318982) (lf 11275395112) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 16174948553) (lf 141303956300009)) (node (node (lf 963857191877664902) (lf 117659019165736) (lf 963857191877664902) (lf 963857191877664902)) (lf 102816351084699) (lf 120410684874907) (lf 3358995)) (node (node (lf 10805813401) (lf 131956697071716) (lf 10805813401) (lf 10805813401)) (lf 8338874188302428700867) (lf 130307766132901) (lf 3211591))) (node (node (node (lf 73733) (lf 3473789) (lf 73733) (lf 73733)) (lf 8560118009301034107016) (lf 1679437) (lf 132507192090831)) (node (node (lf 3422773267) (lf 15301927012) (lf 3422773267) (lf 3422773267)) (lf 417811) (lf 14698602707) (lf 17181941996)) (node (node (lf 828750302635278484) (lf 136351522422836) (lf 828750302635278484) (lf 828750302635278484)) (lf 103916399665309) (lf 52232909938767) (lf 3277083)) (node (lf 15235080355) (lf 117111747289283) (lf 136905372803301) (lf 3375445))) (node (node (node (lf 1630343) (lf 11274616837) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 1695823) (lf 132507057856721)) (node (node (lf 46731190542357) (lf 1573009) (lf 46731190542357) (lf 46731190542357)) (lf 99517816152213) (lf 117112082825364) (lf 17249018049)) (node (node (lf 837756402579759250) (lf 15302393956) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298023808193998979228) (lf 17248690337) (lf 3522857)) (node (lf 99517145063587) (lf 5302198343) (lf 131407546245291) (lf 3178845))) (node (node (node (lf 9887797121271134814212) (lf 15301640197) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 14966972615) (lf 203416228479026)) (node (node (lf 6641530511650192507012) (lf 12483493912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184565) (lf 999917328870719638) (lf 3383707)) (node (node (lf 846764701413228692) (lf 15705210964) (lf 846764701413228692) (lf 846764701413228692)) (lf 5033730115) (lf 15772442819) (lf 3424567)) (node (lf 335911) (lf 44535120437257) (lf 68727060930605) (lf 3506535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 113813212455107) (lf 139104127590573)) (node (node (lf 663569) (lf 1523847) (lf 663569) (lf 663569)) (lf 132503030833321) (lf 6107603027) (lf 140754200477928)) (node (node (lf 10330320810210796666888) (lf 131952670539816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846779546229620890) (lf 120410617757850) (lf 3277077)) (node (node (lf 1335331) (lf 16644915320) (lf 1335331) (lf 1335331)) (lf 46734412128323) (lf 1062977070778040484) (lf 3408201))) (node (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (lf 102816082665643) (lf 6241787981) (lf 131957436039342)) (node (node (lf 12013707411) (lf 16107233392) (lf 12013707411) (lf 12013707411)) (lf 12550824099) (lf 14698569875) (lf 16980476092)) (node (node (lf 1269787) (lf 14228602964) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 1576312102422495310) (lf 3277089)) (node (lf 24741763391523) (lf 125907840344261) (lf 136904835899561) (lf 3490133))) (node (node (node (lf 79791760533807327459983364) (lf 1523717) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 6375989323) (lf 141303419314385)) (node (node (lf 83418980732527781374738436) (lf 14362001425) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163571364) (lf 14295793812) (lf 3187075)) (node (node (lf 4093878299) (lf 16913006716) (lf 4093878299) (lf 4093878299)) (lf 141300197728433) (lf 140752388227232) (lf 3178801)) (node (lf 125906229436579) (lf 98530627489893313900199942) (lf 131407411765419) (lf 3318163))) (node (node (node (lf 1417373) (lf 16107044869) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 1712209) (lf 1859795)) (node (node (lf 7822230220957885309060) (lf 117657945423896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115288604825) (lf 9076798001593970114710) (lf 3178765)) (node (node (lf 10671579287) (lf 119861129461846) (lf 10671579287) (lf 10671579287)) (lf 5570617411) (lf 59930162520133) (lf 3178813)) (node (lf 95668787273862) (lf 1477220814650114056) (lf 13429788193594314162220) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 101716705222793) (lf 129206375243971) (lf 9298240007368015970476)) (node (node (lf 1712273) (lf 13422878792) (lf 1712273) (lf 1712273)) (lf 8855234388183685070992) (lf 5839151171) (lf 1153058410315186360)) (node (node (lf 1261025489527668744) (lf 12886376500) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570810909) (lf 51133398294557) (lf 3375385)) (node (node (lf 3422871587) (lf 138555109113976) (lf 3422871587) (lf 3422871587)) (lf 55530505183301) (lf 7449894983) (lf 3162443))) (node (node (node (lf 1105927) (lf 1105925) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 7315628109) (lf 1657386792662171696)) (node (node (lf 14161207443) (lf 16912539772) (lf 14161207443) (lf 14161207443)) (lf 33538661834789) (lf 46734814781461) (lf 141304224751857)) (node (node (lf 120407194837147) (lf 1917114) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472861) (lf 14967038159) (lf 3195173)) (node (lf 29140078370853) (lf 8412634141899923931268) (lf 132506789159081) (lf 3424599))) (node (node (node (lf 7379382255801213173892) (lf 13422362629) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611234469) (lf 7449862223) (lf 9445818464107210014896)) (node (node (lf 117108257235091) (lf 1916945) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163456660) (lf 52232641372183) (lf 3260675)) (node (node (lf 6241361941) (lf 125357748158536) (lf 6241361941) (lf 6241361941)) (lf 141300197630113) (lf 827491) (lf 3375413)) (node (lf 125906229502117) (lf 118211393151171) (lf 1071986469458493610) (lf 3391845))) (node (node (node (lf 647185) (lf 16912449541) (lf 647185) (lf 647185)) (lf 1071953480082866342) (lf 12396716465226540220432) (lf 16712130775)) (node (node (lf 5838675991) (lf 131951596797976) (lf 5838675991) (lf 5838675991)) (lf 864792845361676440) (lf 12765570287955625001034) (lf 3293453)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 13356277955) (lf 1603340847750594628) (lf 3350935)) (node (lf 22542605918217) (lf 128107132035269) (lf 132507057873069) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 129207314800843) (lf 925807)) (node (node (lf 3422724115) (lf 14362402902) (lf 3422724115) (lf 3422724115)) (lf 434227) (lf 14430150867) (lf 208915598770268)) (node (node (lf 101715631349909) (lf 119858847760436) (lf 101715631349909) (lf 101715631349909)) (lf 106115557187757) (lf 68725718556701) (lf 3522841)) (node (lf 12013838499) (lf 97926681079912863791333380) (lf 196819964149798) (lf 3178833))) (node (node (node (lf 581639) (lf 1089553) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 14027432133) (lf 132507192074449)) (node (node (lf 29138736029715) (lf 12080021521) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125476) (lf 1531270608053633044) (lf 141304224686273)) (node (node (lf 102815008776339) (lf 13423345736) (lf 102815008776339) (lf 102815008776339)) (lf 9298023808194401697964) (lf 1004422578034032798) (lf 3408169)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 1080992018976014504) (lf 3359067))) (node (node (node (lf 630801) (lf 14362001413) (lf 630801) (lf 630801)) (lf 12685025453) (lf 16040730831) (lf 9445818463007429755056)) (node (node (lf 99516339658901) (lf 16644186232) (lf 99516339658901) (lf 99516339658901)) (lf 319511) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 12684861595) (lf 138551887888456) (lf 12684861595) (lf 12684861595)) (lf 1153027620096835744) (lf 811043) (lf 3506485)) (node (lf 8412526040113556504708) (lf 963883583311200390) (lf 68727060930661) (lf 3359079))) (node (node (node (lf 1695879) (lf 1187975) (lf 1695879) (lf 1695879)) (lf 1369155862660481040) (lf 16174948559) (lf 3080313)) (node (node (lf 118208171548823) (lf 12483625000) (lf 118208171548823) (lf 118208171548823)) (lf 1116998273120665752) (lf 12765570287405265141786) (lf 3244303)) (node (node (lf 106113677910169) (lf 131956025983066) (lf 106113677910169) (lf 106113677910169)) (lf 13624729795) (lf 130307766132963) (lf 3195205)) (node (lf 10920688686960707141640) (lf 936859236700815496) (lf 139104127639757) (lf 3359091))))) (node (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (lf 128104984289447) (lf 1663051) (lf 139104396091597)) (node (node (lf 139273) (lf 12080021511) (lf 139273) (lf 139273)) (lf 132503030849705) (lf 8855378520966094717072) (lf 141303956299961)) (node (node (lf 963857191810515078) (lf 119858042454056) (lf 963857191810515078) (lf 963857191810515078)) (lf 103366643826858) (lf 122060489244874) (lf 3391763)) (node (node (lf 12953329821) (lf 136354743648356) (lf 12953329821) (lf 12953329821)) (lf 1613893) (lf 128108474179749) (lf 3227975))) (node (node (node (lf 172037) (lf 3506557) (lf 172037) (lf 172037)) (lf 1400875) (lf 5167996997) (lf 132507192090799)) (node (node (lf 82814444134824463330082835) (lf 1916935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 14430134467) (lf 140754468831420)) (node (node (lf 828746454143238280) (lf 138550545711156) (lf 828746454143238280) (lf 828746454143238280)) (lf 139100906021045) (lf 6376087639) (lf 3178785)) (node (lf 15235113123) (lf 125907840311491) (lf 132506789388489) (lf 3391829))) (node (node (node (lf 1122313) (lf 11275378728) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 5436465223) (lf 132507057856689)) (node (node (lf 46732801155093) (lf 13422362641) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 14295908500) (lf 17248952513)) (node (node (lf 981871590655615122) (lf 1917120) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557171361) (lf 17181688016) (lf 3162411)) (node (lf 125905424130211) (lf 5839069255) (lf 130307900137643) (lf 3195229))) (node (node (node (lf 1286277) (lf 15301910628) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 16040714439) (lf 2023651)) (node (node (lf 7822122132367603810436) (lf 12886147096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973658265) (lf 1108007568553951382) (lf 3178761)) (node (node (lf 10805829787) (lf 131955623329876) (lf 10805829787) (lf 10805829787)) (lf 5570601027) (lf 15772442787) (lf 3473719)) (node (lf 319523) (lf 1477224663142154308) (lf 68726792429645) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 120410416455883) (lf 9298240007368016167116)) (node (node (lf 1187977) (lf 1572871) (lf 1187977) (lf 1187977)) (lf 132504104607917) (lf 5704933443) (lf 1153058410315186360)) (node (node (lf 1261025489527685140) (lf 136350717116456) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 102816283967642) (lf 999919527894007962) (lf 3211543)) (node (node (lf 2617548835) (lf 16913350780) (lf 2617548835) (lf 2617548835)) (lf 55530505150531) (lf 1044961022799544484) (lf 3457353))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (lf 129204361732267) (lf 7315529805) (lf 131407344681134)) (node (node (lf 14161191059) (lf 16643981319) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 1744981) (lf 140754468831420)) (node (node (lf 155033018785810) (lf 14362820694) (lf 155033018785810) (lf 155033018785810)) (lf 106115557138589) (lf 14967070935) (lf 3359011)) (node (lf 29139809902627) (lf 125908377215173) (lf 128108474212521) (lf 3539285))) (node (node (node (lf 79791760605864921497911300) (lf 1523845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234853) (lf 7449731147) (lf 141303419314353)) (node (node (lf 83418980840616371454885892) (lf 14630469649) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 846777897163571348) (lf 1761367) (lf 3195139)) (node (node (lf 6241361947) (lf 116561655005256) (lf 6241361947) (lf 6241361947)) (lf 141300197728417) (lf 140752388227232) (lf 3211569)) (node (lf 99517413531813) (lf 113812943986883) (lf 129207851638955) (lf 3342687))) (node (node (node (lf 1679517) (lf 16107217008) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 62127843434569) (lf 1859763)) (node (node (lf 1237015) (lf 119856968712216) (lf 1237015) (lf 1237015)) (lf 136902151184553) (lf 1794139) (lf 3195149)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 5570650179) (lf 59930162520101) (lf 3195197)) (node (lf 95668720124038) (lf 1477224663142154248) (lf 132507057873125) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 128105521225897) (lf 129207314784459) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 14227767303) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 5839151123) (lf 140754200363192)) (node (node (lf 88520954929301) (lf 109963242962996) (lf 88520954929301) (lf 88520954929301)) (lf 1423171020843745308) (lf 68725718605901) (lf 3424537)) (node (lf 87650737709102135901454371) (lf 55531042054213) (lf 6644359207) (lf 3195211))) (node (node (node (lf 73735) (lf 1089543) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 14027432139) (lf 1657386792661942320)) (node (node (lf 12013756563) (lf 10200743953) (lf 12013756563) (lf 12013756563)) (lf 33538661834773) (lf 51132995510293) (lf 17249050873)) (node (node (lf 102814874558611) (lf 16107651184) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971885) (lf 14967038111) (lf 3227941)) (node (lf 55528357437477) (lf 8412670170696942895236) (lf 136904835670185) (lf 3473751))) (node (node (node (lf 7379454313395251101828) (lf 13422862408) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992683) (lf 14027448523) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 16107044881) (lf 99516339626131) (lf 99516339626131)) (lf 417831) (lf 1540282755446358086) (lf 3326211)) (node (node (lf 6241624093) (lf 15705112648) (lf 6241624093) (lf 6241624093)) (lf 869298094524989600) (lf 6778806339) (lf 3391797)) (node (lf 6641602578041397330052) (lf 927851487757353094) (lf 1062978719843958954) (lf 3424613))) (node (node (node (lf 148439304372230) (lf 16912523388) (lf 148439304372230) (lf 148439304372230)) (lf 1450033) (lf 114912858317001) (lf 16645021910)) (node (node (lf 5838659603) (lf 136349643374616) (lf 5838659603) (lf 5838659603)) (lf 1116998273120764072) (lf 12765570287955625000986) (lf 3326221)) (node (node (lf 158331889221648) (lf 138552827412566) (lf 158331889221648) (lf 158331889221648)) (lf 13624713411) (lf 1603340847750594596) (lf 3547567)) (node (lf 26940786647049) (lf 128106595131529) (lf 139104127639781) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 129207314768067) (lf 7584211023)) (node (node (lf 5570207763) (lf 14630469639) (lf 5570207763) (lf 5570207763)) (lf 3557187619) (lf 14698586323) (lf 208915598770236)) (node (node (lf 101715094446217) (lf 125356405981236) (lf 101715094446217) (lf 101715094446217)) (lf 106115557187741) (lf 12839352759550854397980) (lf 3162395)) (node (lf 15235063971) (lf 112713432342723) (lf 196819158614054) (lf 3211601))) (node (node (node (lf 1122439) (lf 1187973) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 15906513101) (lf 132507192074417)) (node (node (lf 46730922074131) (lf 12080783412) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125460) (lf 12544200348022960848916) (lf 17249050817)) (node (node (lf 120407194820755) (lf 14228652116) (lf 120407194820755) (lf 120407194820755)) (lf 9298023808194401697948) (lf 17248805073) (lf 3424553)) (node (lf 88255274378863047984037892) (lf 47833655337027) (lf 1117020815994978472) (lf 3391835))) (node (node (node (lf 237573) (lf 14362386518) (lf 237573) (lf 237573)) (lf 15906250925) (lf 13893198023) (lf 811091)) (node (node (lf 117108525703317) (lf 16912449553) (lf 117108525703317) (lf 117108525703317)) (lf 170427658059798) (lf 12617996332616565440534) (lf 3482023)) (node (node (lf 10805813397) (lf 117661971955796) (lf 10805813397) (lf 10805813397)) (lf 1153027619828400288) (lf 15772459235) (lf 3522869)) (node (lf 8412526040113757855876) (lf 1646665) (lf 62129722662989) (lf 3408231))) (node (node (node (lf 1433759) (lf 10200743943) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 14027432137) (lf 3080313)) (node (node (lf 118208171532435) (lf 12886278184) (lf 118208171532435) (lf 118208171532435)) (lf 103916399648939) (lf 122610245066955) (lf 3260687)) (node (node (lf 10805829785) (lf 136354072559706) (lf 10805829785) (lf 10805829785)) (lf 14161600707) (lf 128108474425541) (lf 3227973)) (node (lf 1333088032240467976) (lf 8560226109437932765320) (lf 139104127639725) (lf 3391859))))) (node (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (lf 128105521160359) (lf 1486230763086635074) (lf 139104396091565)) (node (node (lf 270353) (lf 12080701492) (lf 270353) (lf 270353)) (lf 132504104607919) (lf 1728595) (lf 136905775456441)) (node (node (lf 1253401) (lf 125355600674856) (lf 1253401) (lf 1253401)) (lf 103366643826842) (lf 122060489244826) (lf 3522835)) (node (node (lf 12953329817) (lf 138553766936676) (lf 12953329817) (lf 12953329817)) (lf 46734143692867) (lf 130307497435301) (lf 3342663))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (lf 19998801963) (lf 7315497035) (lf 131957436268750)) (node (node (lf 10134659219) (lf 1917063) (lf 10134659219) (lf 10134659219)) (lf 12148170915) (lf 14430134419) (lf 17181941948)) (node (node (lf 828750302635278472) (lf 1573050) (lf 828750302635278472) (lf 828750302635278472)) (lf 139100906021037) (lf 6376087631) (lf 3211553)) (node (lf 8338730055520019054755) (lf 125908377182403) (lf 132506789388457) (lf 3424597))) (node (node (node (lf 40134926082057) (lf 12080021509) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 6376005711) (lf 141303419347153)) (node (node (lf 46732801187861) (lf 14227767313) (lf 46732801187861) (lf 46732801187861)) (lf 101716973625493) (lf 117112082825364) (lf 1157563659344281792)) (node (node (lf 1286173) (lf 16107700336) (lf 1286173) (lf 1286173)) (lf 141300197728441) (lf 14899871904) (lf 3195179)) (node (lf 99517413499043) (lf 5839052867) (lf 131407411962059) (lf 3277149))) (node (node (node (lf 1417349) (lf 1916933) (lf 1417349) (lf 1417349)) (lf 11879702699) (lf 16040845519) (lf 2023635)) (node (node (lf 7822230218758660702340) (lf 109961363914776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136901614280873) (lf 1108003719927611542) (lf 3211529)) (node (node (lf 10805829783) (lf 136353669906516) (lf 10805829783) (lf 10805829783)) (lf 6644342851) (lf 1053967672365564066) (lf 3506487)) (node (lf 96218610196643) (lf 12101424440460528091144) (lf 68726792429613) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 128105521160357) (lf 129206509478091) (lf 9298240007368016167084)) (node (node (lf 1319057) (lf 1572999) (lf 1319057) (lf 1319057)) (lf 132504104607913) (lf 5704933395) (lf 140754200477880)) (node (node (lf 1261021641035644936) (lf 138549740404776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1548349) (lf 51133398294605) (lf 3227927)) (node (node (lf 3422855203) (lf 136355548954736) (lf 3422855203) (lf 3422855203)) (lf 55531042021443) (lf 1062975421309026468) (lf 3490121))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (lf 102815948431523) (lf 6241755205) (lf 1974385)) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (lf 837768498751226002) (lf 51132995625029) (lf 909407)) (node (node (lf 155037179543579) (lf 14631256154) (lf 155037179543579) (lf 155037179543579)) (lf 139101174472885) (lf 14967070927) (lf 3391779)) (node (lf 55528088969251) (lf 125908377247941) (lf 136905372803273) (lf 3359063))) (node (node (node (lf 110512261243017) (lf 1572869) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 6375989319) (lf 132506789224625)) (node (node (lf 86321931657363) (lf 14630920282) (lf 86321931657363) (lf 86321931657363)) (lf 828761849185206420) (lf 52232641470535) (lf 3219847)) (node (node (lf 4093911069) (lf 117661166649416) (lf 4093911069) (lf 4093911069)) (lf 106115288670369) (lf 17181573280) (lf 3244337)) (node (lf 125905692598437) (lf 118210990497987) (lf 1071986469458690250) (lf 3514795))) (node (node (node (lf 1679533) (lf 16643981317) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 62127843418185) (lf 1728691)) (node (node (lf 1677910035) (lf 125354526933016) (lf 1677910035) (lf 1677910035)) (lf 136902151184537) (lf 52233044189267) (lf 3244301)) (node (node (lf 14966579351) (lf 15705227350) (lf 14966579351) (lf 14966579351)) (lf 6644392003) (lf 55531981545509) (lf 3277117)) (node (lf 1384489) (lf 1477224663142137864) (lf 139104396091627) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 128104984289417) (lf 120410416439491) (lf 9298240007367613317292)) (node (node (lf 1543675923) (lf 14228185172) (lf 1543675923) (lf 1543675923)) (lf 8855301943827363070096) (lf 6107586627) (lf 2072701)) (node (node (lf 101715631349911) (lf 116560312827956) (lf 101715631349911) (lf 101715631349911)) (lf 1423205656064000028) (lf 68725718605853) (lf 3473689)) (node (lf 11208532131) (lf 55531042086981) (lf 7449665575) (lf 3244363))) (node (node (node (lf 188423) (lf 1106053) (lf 188423) (lf 188423)) (lf 129204361715875) (lf 13758980293) (lf 1657386792527724592)) (node (node (lf 7748434236364146507923) (lf 10201735192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 29140480991253) (lf 1531274456545771588) (lf 141304224751809)) (node (node (lf 120407060603027) (lf 16644522104) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971869) (lf 122610245099727) (lf 3309861)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 1117024664621449416) (lf 3490135))) (node (node (node (lf 237585) (lf 14227767301) (lf 237585) (lf 237585)) (lf 15906218155) (lf 14027448519) (lf 9445818464107209818288)) (node (node (lf 117108525670547) (lf 16107315312) (lf 117108525670547) (lf 117108525670547)) (lf 417815) (lf 1540282755446358038) (lf 3350935)) (node (node (lf 10805813403) (lf 131954818023496) (lf 10805813403) (lf 10805813403)) (lf 1153027620096901296) (lf 6778806307) (lf 3424565)) (node (lf 8412490009117514285188) (lf 963880284776317062) (lf 1071985919098699946) (lf 3457381))) (node (node (node (lf 1302663) (lf 139271) (lf 1302663) (lf 1302663)) (lf 62125695672361) (lf 14027448521) (lf 2039929)) (node (node (lf 10256777027746147745798) (lf 138548666662936) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1116998273120764056) (lf 12765570287955624935450) (lf 3162383)) (node (node (lf 106113677910173) (lf 125358956118106) (lf 106113677910173) (lf 106113677910173)) (lf 14161584323) (lf 1603336999258325028) (lf 3391811)) (node (lf 10920688686960707141640) (lf 128107132035209) (lf 130307900350669) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 981897982156300482) (lf 7584211023)) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 14295916739) (lf 208915598639164)) (node (node (lf 101715631349897) (lf 15704948788) (lf 101715631349897) (lf 101715631349897)) (lf 139101174472891) (lf 12839492372788972978204) (lf 3195163)) (node (lf 11476983971) (lf 117111478853827) (lf 196819963920422) (lf 3244369))) (node (node (node (lf 1237127) (lf 10200743941) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 15906480325) (lf 132507191877809)) (node (node (lf 46732801122323) (lf 1523729) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 1531274456545656852) (lf 17249018097)) (node (node (lf 120409073901723) (lf 14362869846) (lf 120409073901723) (lf 120409073901723)) (lf 9298023808194401632412) (lf 14966988961) (lf 3457321)) (node (lf 88255274414894044026257412) (lf 4899528771) (lf 1117024664621220008) (lf 3440987))) (node (node (node (lf 630813) (lf 14630469637) (lf 630813) (lf 630813)) (lf 12684992677) (lf 14966972619) (lf 811059)) (node (node (lf 117110136316053) (lf 92369177608216) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703145) (lf 135804653068439) (lf 3514795)) (node (node (lf 12684894365) (lf 119860995244116) (lf 12684894365) (lf 12684894365)) (lf 9445602263833815416992) (lf 15369789635) (lf 3359031)) (node (lf 1368103) (lf 44535120453701) (lf 62129722662957) (lf 3424615))) (node (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (lf 106114751783085) (lf 132505178579145) (lf 3080313)) (node (node (lf 711652314142883974) (lf 109962437656616) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916399648923) (lf 122610245066907) (lf 3293455)) (node (node (lf 12953329823) (lf 138553095848026) (lf 12953329823) (lf 12953329823)) (lf 15235342531) (lf 125909316706469) (lf 3293509)) (node (lf 1333091880732508168) (lf 1044945627757707400) (lf 139104396091621) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p2465066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe542b946cb8d9626e2595c30f06b52ca61e284d4964f19e40628b259026292c25c4b23818a0af2590c3950ae61f5c25b4a8189462a0258fc8170f250cf61ba8437076d0cee19e806b0675181e35d8606959b120456640b1816203fa198c33306612c7621e843b0b112c6e58d86090d452c6e53e86a2963306142a4460b8d4618243058b188c0f1a8c3038605163301c458bc3330d4d2c56023811296270bac588c187024d2c3e06f8124961b03742654b0b8a661512584c0df02452c1e0c38122960b0e842c64b038cb62c06135865095f72bec42b4aff83ce087a57ec6db0cf11e363fc878c95f71e945454af98a82049a57bc6d910c61f4c5684af5875a132a579c2e90d1d2bc651f84be95df09b40f64aed946a206a575c6e30fb61672574ca0d09a91ece40787b295a7272c26a4ac190521eba530c0df13f1296e4fd87d0949b168c558405d81e601723b6c8190ed91d061e285988e7f1574338405d80ba1d0443786dd804e009414d8a4c889307442d3855d0bda162a0fbc447089101763a0886f108e01740128023157a044c0b9874110de213c33e88110dba1cfc0fb4a2d85be296a0fbc02700460b6c425831906b60d6413a82df03ed017602e885a90630a9418c82ca80bb1d04437884f108e017433482db14c2212c421831905be0b2c0e88a2d10c5017601180250e8221bc33e88130dbe1c6408988090dc6209c42780ed00ba20e441881750d8a1c9443586cb0dee2b043588ad300e92b0641c883115812b9e16f828f06a91c063e686d780ea1b5c380474181e61d02572c7db10521e22570c66d0ba12a9e2518aa695632b444314aa98cc212ea3a0cae110b619cc0768027004a213c559884705360b6c3a0885715520afa3a0c6730052009c011849b1562139c347885307760bb4421874103f92aa63ad86df0f562aa2571c37307a92b86361884e955300a40128aa895bf0c943554add82820c3256dc60100e11d0e19786a68dc31b843a14ad98c421ac239ec80f0e792b4e290852715a6139256bc753057d2b5652389f695a7128c42f4ad18052009c5104acf875a1622566c6010cb52a863028aa0933f267c3ab4acb933e1e9a564c61b158f154c2cc4ac58aa61672561c5530c36166a560c61f00e9271e4e38826957f0eec2cc4abd8e322aee36f8ab9902619f2224c4490d612ade176868e956b1dac18b4ab385c61a3a558c673004e0094501868b0d1e0eec2da85a905c6210c43188470aa627f2557c81f0ea92ab62908aab946e1ac2554c4bb140a121c42f8aa78a5a1392552c6730d1d2a8e40f87d29543181c0384a9f90262a763e7871893e319cc4f84a9b8b5e1a2a54cc3a909811b6e36d880c8e3b205c38e4a978b6a28ea54ac30f0d4d2a4e15283068e3f206438f4a9189aa11443584a8f8c3e1ac2546c28f06b907de0fb8842951700a40128a86951320444ec859a950f122425d4a858dba1cfa541c6630ea620a43fd4a818a6e106c2864a7f8746130253ec60b00e129ee176868c94f31d5436c873b03f929de29086b094eb19fc34f8a73901629c640f881c94df19cc536c6c30d15281601480251409297e3af86e314bd29ae171868c94d326c43a94a678c361f4c2cd8a658db21f72531c52109c9298601380231427284c0fe4a5f8e7207f252eca1b0ebd296e147835e94b312742834a5793ba0aea3aec6e10eb92956176828f0441294e25d87a58f4a294636c8a4f901619f2198c33100e128de51b867c949b19fc405881f0eaa0afa525c6df0f55292635b868e948f12ec3ebc7d70ff21ea2522c7ab14871f3c3ad4a418f1628fe40f87a4947b19cc3484a3b85ce1a4251cc9cf0eb128de4048a359052209a516c553145928ce2ed886294631664517c9fb101128b60148027145715dc514c9df0cfd289e31a8a25901a203c3fa4a2387861662510c5530aed287e3c687f91021287603a84430105286e3718a19901219fa50bc027004a0afa509ca130e7d1d061f587410f1f1b7c3c74a158f1a284e36e88110cfd28462fa86a4941f0f2426a84530b3128363d9880f1059282e17186c10d19282629a854c940f1bec3c2c8070f09148e248852307921352502c48b0975280e24d84e693bb19fc4ee875494031afc34549ff8ab2124c33149fd8536078c15f859d0ea627ee41487da93f3199c26249f7872a15da4fac5530ae927ce2f085e300c527c624d84e493df16342c5843f0c0601c24f6c58d0b1610fc1d849eb8476175a4f4c1a905a1279e09c8141027e279c00f822f046a01c4206808293cf04e409f8411082e01c4115808293cb08d418649e388721a8a4f0c66f05fe141a4efc7d313bb207c40549db81ea269a4ecc7f90fc1275e15d89d58352163a4e9c0b9057d27460a08506939f1b743eb49cd872a12da4e5c9c70f5d272605f84b8938f1b8c3d149c58b1e16242d581d49367002c0dc89b293870ca44d649c185560ab400f49bf8ba2175c131843900e126f637c89bb80c61b3e36786ec93731b2400549b78ac610742ea49b5801626ce03186c9102e1baa4d8c8290ebd26be37b88170f3526b62fe85fb00e126ae1528319060d26a61e684170705269e0f289a5801601d436688190df1268e37c807493431a6c4cfc6db10412676331867b0ff620a4404499b86f20dd42e74999894a129c00f499783860b3a4cac0df098d) (ReplayFast.packedGroup 6 0x154c2d989650c362b0c56483bb1889312e3378999189308ec1824c4592ce19ec406880f105a202c40f87fd1889311e35e8968938319a44e04c458d620b542908c2b187f199c27149c18cde270461dc3cf09cd30d615283049807186c2a983dd03de202c4088c23103e1fe42ee85df0fa61fdc3f08ac31592077c1dd8219035215dc1c2836107320fec3be846b100e18d43a7827889bf25740f78897118e215c44a88c910b203b426f85690b5a30a448b829b147a259c61d867b101620444068809103e1fe440788290eaa1fdc416875f05ba077c0f28c0311d230d44b48c3f04ea310c14789649887186c31986350bc607dc03a86f910323106376873313e606f406082be987f0d5c10d8c3d861e06a415d4c038b5a03ec02780f90442087c14181c50106007c1e88c02987716b451e89671852245c14d80ed187623a433d880b10222024409881f0ff220a43e787550fee1d7c38c82dd03be30b461e8965051e08841aa804502e6044261ec89710b2186c4f38bbf06aa03fc13a816b0c660c1c2ec866d187130ee61489170b5a013c51e89d392ce19ec14d880b1012207c41487550ebe0b740ef8221043e0d4c0d489d3025130e64e083a10b1130b6187834b185930a60e8883089bf225c4b08c1f12ce137c614867b1016204440f87f9103a1fdc61a8969186e259414785b306ae0c3c34e85d90906196a61bc61b186530d618f8359177e059c07f4c338bb618cc34e827518630c3c1ab4c2989be258460f896712ba216407d804f186225a46148965051e16cc1ab822304420c6418d819703b530c602788971192216418f835706b20a0c1448181010601c41e8847507f610fc3544c298bb630a226fc961183e257426f8c2f8d8a2592616c2bb0352086a4f3c167069a2f0226fc9670cf62034407882d10221fe43f0880b103e1ff440e8553112e232442c861b15862b2416a83bb0d7a25a42ed8b310d3a30ac33186b109de0c3c333866909be257c182830713ce14125dfc2ad177d30ae33186b1090e14842704c298c363092613c3cf09c1309633c8c238aa6202c408881f0ff21f4c3fb87e10aea18cc2cd81a904ea30860ef8218983f25743398c10982f0eec60b4c1d875601c260dc17f027e05c260cc04f1621302e6058598982f11ac1fd4c158b561a32609c5db0d3930462da8690981f0c6418e80e8981b12444af4c0b8cba1362604c6c509061962603c80d101e301641686b098070e841ff4c018c661a7453887f297ff0eac2c44bfd861a0c140ad89be95b71f6c3af859b0b3e197c26982dc8c1f180c56d460d8c1a01bc3074bfb8aea15e42aa83988c2301b4035861097f312743538a5917ef1414131815b13c601c25fac3c50cf22d6c26d4a2f8cf628bc2ce4bf3859e0b2c0b080e493db27b45f8c0310b192c862a98b2097df16c45a64bed8ffa198a5f5c1c50b152fa63398a9a97cf168c2c84be5893613125f0c1b717c22dda1c0c5070a120e042104a65878a198c532859897c7205c37b4be194720aea5efc3750841296e2cc8a5b0ae52d863318b6109a92f76016803109912f6e25b87d70aed2f665dd84d4972f154c5cb482583c6167a36fc0c50dbe20925ebc8290f5e13624d0c5db13411e9e40787a693430e5425b89a10f4d1b6631886d90fe51f5640787d48e2b203c38a4bcf979e20ba5eac1b713f92f4e3608ab297a3173428647df8bb61f7a3b4c7750ed12f3e4ec8598979b17341864bcb83a208625e4c0b502852f1e06284be978b154c2ed89b897870e5425f4bc181fe02c45dfc0af060d2ef61e284d50b322eee4ec87b49437286c3ed4bb996d21ac2413c81b1052209c5c747df8d36208440787df15912ede152873e976b12445944bb3957613525d8c7f90fed2ebe35a868a975b0aa43384acf8b4a2b3a521c49b09c11eae3d58a4305792eae1ca8ba98f4a12da5d3c7a310521ebc2928b56974b0f145634ba38c360f145d0cae90d612e7e2d2865a973b0b6c2cf46fb8df601d25cdc3c509b128c651886788f27018c37588170f26101a5ccc61915552e5e2ed8572972b12445ab4b938bb2162a5c8c1e305b91b6636c881d0d352e3e30d86b0966319ec2ed8b3094a3294440e4b8d96d2167a5c5c82710521fc25c4c62b0b9d2e1e06f8128970b2bb434f4b838d362bb43584b81966219ea5bfc61b155527ae2b289ea96fb17643524b5387762d4a5a1c0b916852dee06c82d096f30bd406f82fa96ef06dc4fa4b758b920c325b9c6190d6107c60f8863296e317642b94a078796281c03a4b6f818a0afa5b6c1e30b352dae0f186630b36299653287fc8ec7203c3b14b69905a2d9e40787de964b2c9433f4b658f6e1f3c3b34b638032006c2b34b618f62207c3fe49cb89120f141ca84d5139612da36fc6df0f562d2a569cad316952d7e0db8a2096bb122455d84d696b72b044044b5989122d5e07984d695772aec3db46e38f4603cc37187af09ad2d465a882bc96ab122425b4b538c3216625a8cac10ea52d3e2558142969b0b9c3464b4b891212e25a4ca290ae92d1e1c98572968b1ae43514b43870a13225a0c1e30b392cfe246848f13692cf60888b3b8ebe20a438943e189b20f8408746cd90321b324dec9bd00e92ce607984d8966f03cc16e4a87818a2a1a59ac6eb00c52cce290854a966326844064b2f89122cb606284b89373)) (q (ReplayFast.packedGroup 6 0x11e6463885718c627d42b981b90c6618c413c84290ea20e643e5877e868f137c17682eb11d20b7c48b8351068e28744b085ad08f207bc61783dd0d7a11fa3afc55d0bea30e439f447f92ce19ec40887f90fc23184406880f105a1fdc405881f0eaa207414d88c710ae22544b48c430ebe178c23f827910321d323afc9690c62274c34d4655901220a43af88110ff21f8416e859f01da0eec274447f8bc6310223cc61b12ca186444b88c910b2258c2ae85ed0ba208cc32a823908fe11e40388083026230e41834ae184f21b3e03186cf0e99287650e8c2e94d32b84182477d900e1df250ec4df05da259c33d880d101e20b440887f90fee0f7430d86bd12ce25a42ed86311662274e2158c5a8d270eec61544df919221644e986930b5a30a448b829b14d20a2450e86650d2a259c33f880b103e1d5426f830f063a0aec03881a90756163226fc4df181e23a407986931852245c14d89d30b5a29a41448a1d0d2a259c33f880910521d7c16e81df0cd2199414188c910b20d64183830502e6055c6018071043e0eac0e285890bee08fa50ec6931852245c14d85ad13a6137c60a89670cfe202c40f881d0eaa2874601817318be0d6250ec3dd03de231c44a8857181e23a426f869313a630544b38c29122e19fc40987cf0e3203cc14d880b103e1d542d6880910521d7c16e81df043e06a415d830f06b205cc088804d0dca205c37b8a690506225c464817f143929a63498c29122e303c47484df01e616b44e9835706ba0c3c0b98a6918061a544b34c038cfe2a7c6014c3d861e0c1260ec357187a088a349c69309be319460e477b90321dea632c9d31831318e2ec85db18431aa44b44c198b6a1a52349c96113a6306414789650d263082354c31f0d51308662889668d27274c3494c1989be303c47480f313a60d5c1ae830f063205cc48b829b0d26259c33f880b1012204c40f88290f9e1d543af871905760b7460181a91841303e60c89d3009e21640c38129181e0d625c9cb930c653166054815901d130b60cc81da93a7137c36189d3183b133433a49d393a607bc4638857112a307413a828f12ca30b44b08c29122e1b0c4b38c1911d21af4621896898ab06840cf8304985b3074147896504ea0f7446388950d86259c33c8811101a1fe440787f7105a1af44b485db166218dc2158c589847013c0934c1d89be30742d68c29122e0a6c611830f0d8630b2534c29b044608840d481df057629a416e4c23983a30a448b829b0b5a274c26f835502e61b0c4b386791012204c41487cf0ebe1c64601822103be0b740798c1911d1307626f8961183a308c1878319122e0a6c3488c2d92ce19e44058809103e20a43aa875f057630b40d481df04460b740278c4f81e623a2611c961183a137c1aa81730d86259c33c88130f9e1c646018221185e077c33c88110ff21f845614c1f941a2d5a60ec5b50b66259c4b286791016207c40e8c1d061e0c7c6098968983b137c2da89670cf2204c3e787190b6625941aa8173183a300e022804f11d22efe079811093a7137c26688971806274c3348c2306962efc60f4c238cca16b444b88c910b2313c18e831b00e20eac2c485f712c5274e6018c29122e16b407684df099a225c611834b177e040402789d29847300c6148917053616b407684df099a225c34889670cf6202c404881f10521d543af82dd03be0884616804f06aa059c0814c0389be133444b8c2306962efc082816b180619a41834c0398460d2c44b84df099a2efc082816b1356245c080804f12c2300c07689d38d22274a607c0a7181d313e1aa8bbf02ce0412612c29b05b9308e61789610aa6300c26f84cd112e186c36189670d7a25a42ed8c230202040c00c807d0cf207b440889cf189d308e0278c24980716d42d989651806085c60e4c1f820a05ac1834c1d92ce186c33c86bd1846176c4b44c038b6a259c2d9896509be133444b861b0d7a25a460185db020605bc0b3867918460fdc2a34c038b6a259c2d98965118e215c0278c030cf5137e4ae81ef118e215c44a88c910b2137c60f85690b5a30a451e891712ce0a6c62a867b1016204440f87f9103a1d543fb8c5f06ae0d6413a828f0512259430d86330c6a17642358c1d11d2310c3528968988719ec40887f90fc2186c630880d101e20b43fb880b103e1d5414d8c4298c307942ad859a983b16b40278181183a100a62fc8c910b20c3c18f831d06360aec4b4807103520eac34e8c5d8bb2164262ac5ad147a259c1ee867b102220343fc880f0fee20b462a8275051e259430d86330c6a10b462dc8c7112a31660fb89af935e11c262ac5ad147a259c33d880d101e20b4617861b11922164358852118aa0c741a6831b00e2315e23e854698ab0d540bf81851383216444b89c111920c141838c450cce138c1e880830472258a622caa709ca129c0a24c1f92ba232442c8961183e31144b38c510cf62594405828f0b66207c1ab881d18a70c3c18f831d063625a4038847f0d3a176432d4c518c3619ec4058811103e1fe440e87f7186625a418f835716fb09d45be8632988b19cc349c5b50d25307e26f895d183e259c6228c4d185d26be4d78074989b19ec40887f90fc21fdc405881f0fa625842a9861b1586077c6278275189a18ca627c961043606a42ba8c4d8bb6311a622c9670cf620443fc87e112c2) (q (ReplayFast.packedGroup 6 0x18c23f0c04f02511d5e2e2850a8eab203c3ab46f98a4a257a379c22b04e513be1d0838289bf17dc2e784370b110d1e0b6830684171bcc1a3896509be259c277867d101a203c416820b1192216435885210df20c741a2831b00e212042a546f989de0d1c4b2828f0416225c464885906b606140bf87550df21a4c4b14755912e23244b186250c46020a37cc6570ca6120423d820f00e2020c11582648de7082c379847912d11bce30c834712ca0a3c26f89670cfa202c40f881d0416232442c86f3061e0c7418d869d00e2176424086568de718641a38965051e082c464885906b606144b186930cae29a4240823300e11a4e2f885f300e10d1e26f8967068e253427782eb11d20b7c48b867d10221fe43fb820b03de231c42b88951192216430d869312d20c7c4b186f3030a2df41ad46f3935a1a92376c23306091a4e33e88110ff21fdc405881f0eaa207414d869289df082c26f8967068e225c464885909de2594147835706ba0c3c18c831f063a0c6c0c3891712d201c4029829b0cf612044058811103e1fe440e87550fc21a7415d8c1d0bb206a42d386570432258430c81df0ada166a277c4df12ce082c1a3894d118e215c44a8999122e19ec4058811103e1fe440e87550fee186c37982750c6a18cc23685d918420a6c03a86f910321bb427789f29383054c34f46f38c36137c4b38999122e19ec40887f90fc21fdc405881f0eaa207414d820b03de231c42b8357061e0c7c4b48c330d3a3184379499989be259c1058c2918a225823fecbe300e91f6e12b823e8f5f0f14605420b841630ba37bc24d05751bae189869e8417137c4b38347129a082c17588e905be245c33e88110ff21fdc405881f0eaa207414d81ef118e215c44a86bd12d2186c349c6930bc61b3c4f986eb0dda205c40c86f70e9a01d413c846d0c691b3e06083130579082e26f896703de231c42b88950416257433c880b1022203440f87f9101e20743aa87f7105a186c35e89690d6214a403a86f90dee206440b86ed0e962e4c2ed89f312c230a448b829b09df0c4c34f835382a60af2105cc470d9e137c4b381ef118e215c44a88590c361f6c332866909de09d41a9834b060e274c31985d90bb62584614858b122e31641058c43025223a2277c6cf09be186c4b381ef0f5e0c3c18c8917053619ec406880b101e207c410882d0eaa1ff434e84ef0d611ebe3ed866909be1b3c4b38347112e232442c8355060a061c0298223044231340e28aee89df14842ed89610bb2225c463885711922164187831d06361a7c37982bb00e2062c0c881a91332198c2c884ef086e14144af46cf988e137c3d786750f5e19a433386650c5e137c4b38347129a07bc44b88c710ae23242db861b0ad230a448b829b0cf6202c408880d103e1fe4407881d0eaa1fdc3f0882d18c21ac429086930bb2258c379830f13821b3a379c5e30d3e0aec15e81bd02a61cdc37989f28d9f0d54182818702fe08e44f3808309c6119422e85ce8d271a74318869306260c4423786ce93ff018c379c7cb0de51ebe26f8967068e25340f788c710ae22543ed895d0cf2202c408880d1012207c3fc880f105220743fe87f70fc220b43d7861b0d6214a403a86f7102e1d2c5c985db12c230a448b829b078a27fc56d89db18152e4e34e8633048e09e257ec65d0ae529461878a1d94a21a723edc61b0fb6270613a83531381274e57e87f49383137c4b3867b102220343fc880f0fee20b431a86b10fe311ac29085468fb7137c30d896703de225c46388570fb60c3c18c8917053619ec4058811103e1fe440e87550fc21a7434f82bb057a176c2f1815313e61bbc4038c610e6a06f23edc3550a8206140c3817f13ce139462287d38cde0c1a38cc653087a196226fc2ed0d86137c34a46938c661a74188827889bf0bb4361847912d2137c4ae8347129a16ac2d8896112ca0f1456487dd0fb6207c414881d0fe230da32ac29b01e60b745b284da89bf1b0c1768aa488f30c7c353434789be0bb44b382eb11d20b7c48b81ef07ba0d1c079867f112a215c46388130f9e1c6423c89d3155511e629480750dfa1bdc3f788170e561b94026810f022203040ba434792ba137c1768967068e1954334847912ca0a3c2d9867b1016207c40e8a1d060a120c604865b0b86258a23cc9d303de0f7426f82ed12ce0bac16f8917068e0a6c33d880b1022203440f87f9101e1f4c40e87550fee1f844168c0308f225842d689c10d260d6a4e0c66504ea08245c94693912e05fc0c286b10a422f044e044798aa62b24631857306c211e232ac95d13a6137c176896705be245c1a3869312ca0a3c2d9829b0906195432d4a1d91922164629475f830a0d6a32ac5d90cf619544058811101a207c3fc880f103a1ff43f0882d0ebe0c3c18f869d12d11d7e464885906b628740c285990c1e1b362a989608d2725744e981ef07ba137c176896705d623a416f8917068e0a6c44b88c710ae225442c867b101620444068813103e1fe440787cf103a1d543fe87e1105a1c646308c030caa2874349859912c215642d6896305b6312c3af86cd12d205cc621827506b5300e187831f12d21a742ed89610b5a317a50ec3bb0b2a30aa349c5530d262b2232ac80d101e20b453b865493a7186430d89650eff0a3c2d98c088d9b0444086804d01761b9c23fc6cd0015) (ReplayFast.packedGroup 6 0x26d2667c3a70981272624789c8999b27643824a918a522a42665c45109a92ba62948ae915b10e2e3fe838b1345332630d8920998f154c4fb438b966a0e2c23f4cc58f2a268a661c5570aaa11fa660c48d091e11fa65fc7070fa215d265ec395097532ee1ca84b70cba27da1b3c3670f7532e633e880b147e2c9425f8c81072e2cd265bc48f017e2c921c5c48d071612da65ac3950af132ce0628bc2996316a43454caf8b1e32b62ae8868995721746538840995323bc4b68ca785de2a92652c8650bea21a2651c56504621742650c48909ad327e244872c8083005c0098040993b011c0ff4c9b8aba17e42c74c99808e0fba63ec1b70aa631f45bb4c97836e15e264ac61b13212fde35386a317ee141a649c45f15dd2fe635386a304c612745ee8bf91922058403889e30a1602a46014c91893a1312647c559191b156c4d24c8b8a1e3162644c2750c69321e15f8c858cba12cc2bb4c8394720afa640c48d091e1b2a63fc4990da131f62bb89a3086226ea63dc6730d1531e60db8b4395462abc2bb8b43057d31de24b87ba98eb07844d24c738b1a162413081d498e317d43514a0d941a1ac2637c5a30b1531b6177869498d720ac3584c698cfa25f2633c49f074e0e0a632c7090ddd233e4678017002600543e54c638736002c3c04c5f85de1a3a38fc71f0259316e35186a7066626b262cc397096d314e2a98b6a8e3f1c7c4d14c518f2a101a626c22d0ba5312e22c84630801311e610837f09cd310e11d8bfc9883038419682cc89b703cc26d4c39808e080261bc60f00e230ce1d7858e985f09bc13881a6985b08ec34985d098571a4c2e74c2988c6117c1c14c21808600fc2734c1d82de040a60ac46307b5303e03f846301fe139a601c16d028522ae455898897e300bc5f84bed8aca2f8e1538670978318e432085ce9637127c2b1867091670ea41fd48af873e0fea046c16f0209015604680549157176c4c048a781e623b2451c2a9094219c244fc09104ba09442e8489b86ea0e8c447488380320aa44414897933e1a72449c06d028513462a981e30f76167426882dc911f173c430861691171744443c58f107b066441e488381b221fe16782cd04be075a43dc49d083a10541d984c090f310741c148758b521a42430c5cf04ae175a41ec25303a920de0da89f490671af458d401f90da007a40fc85d103d206642c8818902f214440b480f90ea203a403c871100d20164348804900721544014801909220023ffc8410ffd1fee43287fa8fdf21143f747cf909a1f3a3e5c8610f95020e41e80828f8b20f43e247c190761f0201ec02b007900ce41a80328ee700843b94829805e2f0202ac02b00a90146015805080a700ac029404b810a012a024c08500910136042804c809700d40254049806a0122026c0350099020e41b8082802f005c0414015802a020a009c0130105007e455801e903f226c00f4819912e007a40bc88f003d203e459801e900f22bc00f4805914e007a401c893003d2006443801e8fff21fc00f47fb9146007a3f7c883003d1f3e445801e8f97227c00f47c590f6007a3e0c879003d01e603c801e80ef01dc00f40438086007a020c041003d00f601e801e806700cc00f47739066007a03dc07b003d00fe01f801e80c71dcc031400b8ee6002a03ac7cb00e91bc63f786f08dab1fbc36a46d38fde1b4a368c8070da11cd640387348e1f201c3874709900e1c22374c8070dd11ef640c87c48f2b20643ca474790321d1a399c8190e651d1640b87448e5b203c39647bb903e2fb21b8c81f06e1065640f8194814b207c05247b7903e1ef2383c8290e0d1bfe41486fe8deb20a437a477590521eea37ec7750df91c6e3ba871a8e071f3c38147798f9e1f023bbc7cf0f6d198e40286628e5f200c331472d8ffe198a383c7fb0cc51c16400866286e31ddc1b847038ef20dc20cac72f03291bfe3968194814b1c1405246fd8e0e029237ac703014901d637f80748de31bf403a40638dea018a377c6ef00c51b56378806280171b5400546d38da6002a368c6d10015296e2a98a5a93b700dc4ed49a78072269a364c0270d9128be2a98a2e89bf157426f4bdf85e2306253dc5ab14f503de01b80f684f7022413d4175810e05d2065c0250195033601280cc84f3022413c41bf804e06fa0ddc027037506f601381bc879700ec1e5439b80520e6a1ccc029073111c604584708097008c025404980460122239c08b08e50136011804c819300940644bc184a630b25c9c2e310612b8e16f8c28890b010c57140b1807e02c21edc04307b50f5e02183d687b3010c1ec43d580860f521dac0310769015601e80548527024c24240e3805a038a073c02d01cd039601680e481d300b4074409181220a4a148c09105210a5e04882968313023c0c44051807a0142029c03d00a503fe01f80fe820700fc0814101807e04020f5c04103d5041601f8104876300c41d840eb805a03aa14ac0910529077601781dc83d301040f441ed808207b21dbc031076d0ece01883b2877300c41dc41db805e076a0ebc02f03ad076601781d883ab00bc0ea4b7d805a3162577c43717bd0cf6018833c95b716ac34846c98aa615642ad800b037a1b2440b873093e701bc1a149e7883614124ccc6c10b621a52464c4570a8920762f786a4901b194c22d865a8ff30f7c31847f78856)))) (q (q (ReplayFast.packedGroup 6 0x375654a82ba99570e5464b8b778bb21a8a3acc00d001e0044607880f0b5216d443287ef036e1d643ec8b770bb2375435247598eb2370442c84cd05321d7415f80c5195621426ebc1e303f1303e008800f001a375c60788030b5216bc6f18864981f0f746f288510eb219a43378011194e303c27284e1016201fc1ea4c0f8cd219bc008800d181e14d41ea80b109cd379636188509bc707c400f4ddf8cba12ea6ebc7590022003c0068a6f102d1d6633482990022003c006885d1b8221646ed88011bbe1ffc6f188651bae21b435f868b018a0044007800d0b5e16c442a87ef036e1d6415f4de3801e00340088ddb1002370442c8ddf0ffe031442e84890cda00c4017858d0b5216ac42a87ef008e0f140798b391aba043a3acc3c5008e031424487590ea61d6c3c68ac1153a0fb45948b1508d614840b98546912f225c15e4de190421a726ebc00d0022003c6eb81f1101d377e6ef82ef10a1377e006802d005604a46eec12502fa04126edc2a5109937660f8886496a312240628b5116ad375e35a86a71bab370c4284dd3982a0fea6e8c8650ad232946884dcf98ea16726e6c3971b970e3c4da4dc98bb2176c2c788649b8f1c1c40d4dc588be142a6e1c00f001a0cbc18f82ae9b8319bc5ee4dbf8bf217dc0384dbd83c6156416e80f50da136ee06f82cc9b7301b403586149b6f13646dacbbb0b3936ce2d7840286fb0df422b83da9b630f1c1e489a49b5f0cd419b807097f32fe43538dad8d460c9c194843f00e1367e12f8d9e9b5704e42854da9891203143d584ba9b4f120c2004da586e60f6a6d1c4830a9d36863ea85729b3f056c1a14d9d8cd20c1c18682550685366e18382550619299e2a98b7703c6299a6ccc9d30c61365e0b285469b2b07442c54bfb88e22fec3ce4d938faa1d542ba8d918cbe0aea43dc49d192233e443d850a9aa31a8c35382631aa201c421e85450a9e0d146c6c169031135460af81611aa135161ca848b0f2735142b9436f8f6e1eec27a84f906de149c21387929367155c14e872c8ff306c44d947df8622179c34e43618aae0a743dd41f18bb6154c30d81f10b32296c3ef87dd16ce00a42178aa314e21fd44fa869d1a8218cc0aa824b13fe1d443b8827916ee0c520f8c61b03e21ac42a985db00761fe42278d8d0fea1fcc3ea8b6714e227d42b98ad115861a6c1b08d930f060f2c2678d909b2710bc0c6877b08fe0e642478d9185aa1cb26c7c03b1b21363630d81f10d62113c3fc803b0aa6176c6a086310ffa1e6c6c68573139e208c34d842b08e13636227842908e107c630d85530bb620b4415882f0faa2d9c5388bb113ea15cc56881f10d361a746a08633049610bc0aa8ae09ac31d3413c47f98c36154c2ed8d610d6220b441787d517621fe42b94d61878a186c6c785210c36176c6c986311b1a11ac56889cf102219e44378d61109d364e01d85530bb61fd43f987d514e227d42b98ad10d361a74125839302aa36464dd8d849b1f154c2ed8d4111961fd43ea8573178a0e1468a88c69b1b00ec30d85530bb618c4319846f07be15cc4e788230d361a746c28155048e26ea6c5c2bd148a12e26c4c2e11061361e0b580fe9b0b113c4d14d8381760a7c15e4d818b0616142204d7f802a005c01f4d7d830e04a26bdc52715b135e60168031099535de23d8b0a9aeb139c6b9c463090935c61c284c099ab022c0428cd49adf14944b64ad78e0e2b5a6b6c4810a9d35ae2ff8b449ad3122c27a4d67851a195a6b2c18706b12e860628ce08783187c1e08ba09ac706440de4d618d8615126afc6c318bd357638d87b89ab7176c3184d0793fe341a6acc81b0eea13ca6abc4bb1aab292c3974d53830e15226a8c6b5099613142a785490cce116421d868b07e60a4a6a7c263067135366a689a2997b031465e47018e0214aa6a6ccc30e0d351e3618d469a9715242a78459052534be5b387b31a5d352652284ba8c171b0c69d85a90d1619945f8860a9a8f235c4368c5b131135164e787049a8706dc0fe4d418116022431a4a7d8c1229f2199c33310d2182a69fc39107c90cce199855d0bea00bc018858e9a7b00b401884cb10b134ee04780930a9d34e601d803709b134de3fe86e5009528462968548906711c403187a08667284419988329a6b05fc1ad4d3383ee113c1f64d31893a334a697c3c51a5b166432e84d49a57178c694c2770c6d349e2f1869c83e32b0c2ed81f113e93496126869c9a4707fc0fe824504f534862ad81e10b35347e2608d1d86ea346e21b83b297f71dec4dd81b517f5346667c84c89a1b122c25b43bd877a343268bc0b90991345624d84c09a27025c07b4d118b16163c2d483b09a1f267c15e4bcf8c420f0c5e78ad89a1b124c26a4d0b84ee178c3194d098f661372683c7eb0bd1341624484d499f733ec2824d038bda1622680c83d0ba933fe2b2867099fb011c1f54cfb82da142a67cc1590152038a67bc159099133d62fa86aa99e706b415f4cf18bea163a677c9d90b3d33b62f38836917b22f40098017002a2002675c4650c5533a624d84c699cf186c4b24877880e1e640318877001533961e288248f8f147436a87c699c7054c670c9dd0579337e00a87ee99bb069c03e81ea99b700544034cd98cfa22b2632cc650195335e2ae858e80470094011805d021d33561f788c499a70eb42604cd1835a) (q (ReplayFast.packedGroup 6 0xa6c33d880b155e0aec189830f14e21f7c5518065107620d4016802b0022003c010800d0d32325c21788051376268c1828307088608e40c3808302d6048215cc29b106a00843dd83610aaa1b2c07780bb0df9019e15c8df1109a1d1442a829b0022003c0068dc10ffe19f44058aa3147e29c455786cf10b221b4147806710ca1f7c6e1883b106a008428c80c516ee0e5459a81b1190212ea033c06500ce00ac007802f0b4e37d42f6821d0bb22874187830504da08fa42cc29b0cfa202c55786cf10222ec4538883b106a00846938d7910b214645d089bb0d3201a462e4d278622349a62ec83b106a0084318846d08de26f23a2c011001e00343a2801f18ba16b46ec4c5d806200ac017840308d607c430d886518ba366254ac67d16b613623a2c5b3006200ac2418402857337c40158011001e00340178745051e1b1415c88030b660874604827103d91d160188011001e0034017801f1662219433d880b14e21a6c40285d919ad0ae615c88651bde37d215cc29b1076008433d880b102220245518a71155e1e344ec8a350d3e1a6c3ef83130bb2179459a89bb152a195c23585530f760ae415f857107ca20ec41a83c313450ae62a98745053620d4010809d057215dc1c486cb03ca089c37f4df5806200bc2d385909be32134006800f0022203c18f8df09be712742644df1801a003c0088cb9101d1dbe18b86d50edd37061758dc09bd7154c5b04ddb85de37026e4c5190d35370e6bc88189b8300b40158d7c988b1da416e4bdd8daa1dbc18a4a8983c62a2433d486986320c12259c42908562d521a8c15502a22d2a032c011001e003440b80651b8632e2032c00d0022003c40787cf054a20046e088590966007c6f58809146a202c5388bdd107620d4010869b0d3a055428c8311137621a403285210d6201a630f89a280cb0034008800f0f9e2f746f5880b14e2370442c869b0a221f2c33785070a0a04fc20d8083001e00440068069100e12cc00f8bdd0f9e37ac4058a71102e01940c38dc90d36370442c85110f9619bc2838303101226c414c802d005604a4090854706a203b423582dd1b32077c30c8272878314a41e04065801a004400787cf054a20046e0885917ba37ac4058a710d3614443e5866f0a0e04fc34e831102aa14644048ac10cd201943ff8d87188a20ec010848901e62d5c6c784d89b930034008800f0f9e0a944008dc110b22f74259801f1bd6202c538869b0a221f2c3378507027e1a74187881710262a744088bb10cd201946a987ff1b0e03146e48173021a03cc622cc45103d37261ad854b04ea11ac31b4cb98d7a1a9a5eec011001e0034259801f0cda00c40178dc8896712cc3628850952b20ec01086190d62363c56346e784721742259c8510dce0044007800d00d2201c14c866f0cda20ec41a8031004200bc5ee8859152a203c33e880b101228fc5388aaf1bea163c43284b3108a0b7c17588010ffe1f7c06286cf057e37cc0d88519197112ce4328011001e003403488070cfa20244058aaf147e2a8c14c84b30e0e2cfc6f8851b0a32155c2aa8299107620d401086990bce15b42b58b35057612ec3658849017a0b844204b3f94e22fc434d44b38022003c0068069100e19f44058aaf14e228fc55182991bee1a6c34f85e70bca2cfc2b884b3057e376a59fc65d107620d401084bf0aee054459f4df78cba20ec41a80210a32146c25785730aee179c59fc1af167d37d66fa8def10c937d6008800f001a01a4403880f0bb2287433e880b14e21a6c0aa851910122abc51f8aa3053237cc6f887ee9be720ec41a8011001e008400682df05d620043ff87df018a2cd415f81b119021c1c2b784ba9be30a646f88ddb9bb621226f8cc97036e32ae25a82be97e328fc3dd856b096d2a5654a8caa8dcf0044007800d0cde1b9c5ee88188dcf003c006801110a237ac40889d910162a8c336802b005e2fc437385a7051e16cc432821910aa077c1ca85530b3615cc40286190bb2174413681ec8dcf003c00680111bb620046f5880b155e0a643368031005e1fbc373830f057606dc432858f1bdf17b443446e7801e00340088ddb100221446f5880b10222a145f887ef0dce204c54e8aaf05320d7c0b98def0ffe031458a82bf100606dc2d288649bdf2144007800d0022376c4008deb101620445428bf10fde37b4373caaf14e228fc5518011001e003414c866d107620d40188021005e09d4322858f10ca06dc15d82bf04020c3c06280bf018e3214352880f0fbe1eec1b0855519861b2c3738b350096146465d4bf1801e00340088ddb100221446f5880b155e0a64336802d00562fc44328de70fde06dc15f80c51afa21026f6c18706bd379e015802f1bcd37ae008800f001a01a433c88069bd306dc5a44de7851e088a034c069109219a4008800f001a205c6e8c6c31565303e6408731037501a6008800f001a303c40786b500d135262aa85570d9501a633480690d151d660db8b7680d300340078011181e203c6e0866d00d200bc3ac8dd09957370c3524b77872a27dc15f865d1a912a562f788688eb31d6442a8dc110b20e54006800f0022303c4078cab0aa6379c3ff80c5152a2ddc2b947ab8f5612fa54ac2990fb21d7454a82bc9bcf19a46f2c2f10d1d32ae3ac88551b822164006800f0022303c40782990fde06dc65587d90eba) (ReplayFast.packedGroup 6 0x274625589d09c6f072c1684e358c3629da565cacb0ca938ce2888b809c6303941684447888e114c3184e2f883a1412026c04d022538b61ca8a2a95532e840628aa89c570dfc1ea4e2986fe0f6a5a2c5ef1689389e0a0830a93832abc538831313820b02712c52116fd208e2ed88229c47144434d4bbd89122ef2710c1410a15387e1ca88238ae6273c411869a9c3b0de41d94cf3853a33ca70dc49f199d38661c285889c2f049c09480a70209385606f84c49c2715dc32f82be9c2310046d284029c1f17dc1d285cf08ca0e0a706c28f0ca5346e4cd8d1a9c1708ec2ea4e03859e0b2c0b08e029c130a941658e0786420c8c0384e05854e158416782cb0b1616340b0843f1c07098c0384e018aca17045fe4dff84720c126fec30b0a0217526e7c9fb158234b426a86210cba124c24a8dce9a5b27ec5608d2c9bf70b9c17480509bf30c7409c81629bef15842c74c7f892e31fa6fac15702891c7e3db84f31ad2113404c81490e3d053627d84f3029a1c7a550c6a70d460ca45504a0f941e26b26f8c4830a892d1e2f28b469bdf19cc6e84deb89061b142a74de78052009c2bc4ddf902a0a843684ddb8ada36426e2c49d1b8a296245bc8b7002a005c00987fe9bb30a6c6f5437d88060df41ff4bf982c2038a056c2cf015a2fca006c00d17f136b60068dac9b5f00346d74d7f801a35fa53ec00d14f936fe0068dbe9aa300346a84bf7801a2fda020c00d008130de0068c3698b7003462d4c2d801a30b2621c00d188501e60068078985700346154077801a01da01fc00d007d01ee006807a984300346104043801a010a623c00d188d183e006860e97fb00345fe4693801a1a4a5f9c00d17e52a860068aa0866300341984607801a181a4f7c00d13dd271600689c480e3003403849bf801a26fa4d6c00d1359270e00689c29b8710fc1d94dc181722dda6bcc5250d6134f62a9857299e310dc20f4cd184b60a52657c15b028532b6129823c994b05741ad4c978536295a5e5c2df1795321622389a298bb20143e2c7c5102d283e19b86a68f8b1f144dac00d18b91fe61cb838f0ff11c0e50783c708121c0a41bc9f5106e26d238ac4d70e2a043262ec6bd18b52fc60da89b5835e26d25d3c1b1053a0afa5bbc0f30219232606288c8967716c45004771808e1dc464c4a4782d60512464c395148e1d6242ac04710a9030618980c1058121c62948ad890cb12444324759836e1d6432f89f690db0e242aa857690cb149426b485d83ee11ca42cc6e5009121561df83ea90a3122426c484d8a0a212623385ce908b0a7c3dd484182fe151a41dc193031a0aea41ac55d19e12056151848f0f751dc61f5844508e51d6e1c389b48e8b0e546ef89b88e2b05cc59946fd871e12da352c5110d3d195624585110971165e2cb84d487c302fc37e42b98e6a06f2041c44f0b3100360068850806306cc668402b88fe3612010c0c5091236a415e87530eb62b0454e83e0802316c4179400f8d1e1a2c2d582f2801b0044007800d109a0084438802b101e00be18f86b70d4d00b62458ba7165d00ae007800d0022370c007800d002200bc426802110e22e4c400829b0056219401687ff018a1b0c04188550062148415c85ab0fde011c0f1836f01da03cc40f8673002213a41ccc8c907a90dbe0878b3b05b90ae63618083095a00440178cad13d900c6361808310aa0044007800d006229ec3f782b914de217418bc1e3078a195215cc011001e00340188a7b0fde011c14d85a3003e186c0f186b1105a1c5439e8755162a07fc15e817304ea2caa018c0310022003c006802f0cca19cc2c6885d0b560f143f781e30ca9020e018802f0b521634332868a805b00846ed88708057003c0068011005e213401088711726200414d802b0fb21d7401687ef036e0afc0628082805b0044007800d05da00b46f1402b804221c401580839bb62102033c6c10b5e1a52015c00f001a0044017884d004221c45c9802b100101963618694805707c4436802b108a0bb4016c5b11bcd00ae0f8886d0aa60314018802b0022003c00681b713fa27dc1dd88030b5e0ffa010c84d00ca00b4017802110920c641684021909a0044007800d00ce1fbc04188650572203c33d8809146a20444ec880b14e220ec0188011001e0084006802f03c620142ae858f0bb217b434d869d003e0c4c188861b1b321ac42cf842b1b1d0ae6008800f001a1fbc0418865194a00c40178cae81070044007800d0106203c18f82b90f361dac006800f0022203c0db829b0cf6202c408880915462abc5d88a85146a0afc15d8151062e0184123824f0402325c4028011001e003435e881d003e18dc0fb83e308e10ae60db829b106a008433d880b155e0afc15d82b91bd2155c2aa86cb017e34f215cc151001a003c008880f107600842ec824f062e1dc44ff85dd10da1aec3524083836e0a6c41d80210cf6202c4088815154629c45578a850fbe0afc15d8313019626ec59a86ef0e9a1c743be8083018a02ec09682b90cba37a42bb85db06ca0e6413d8c388197179464b809d885e1a6a041c1b7053619ec4058aaf05760c4c15f871d0106027404c812c813b19ec4058a710fbe008414d8aaf05760c4c41d869b0bca1bbc38482bf154602746428bf0813b20ec018802d0022003c010800d1032032c04e836f1be61f2a041c841036e))) (q (ReplayFast.packedGroup 6 0x35b27a7c43b0a9d371624e8dc515de142a7a6c4c9017233827a5c6230c4a35fa68dc66518561a4c68d4f4996aa12dc245896a9e8f01c47858c3e9e8b120c2a64f438b4e3b327a0c0b902513cfe33682ce9e7b07144f64f3b839a0b4a79cc0df19d13cde14182189e6b10742e74897818a225a799c017100939ce1c28e729e630cc43564f2f8cb2194412e82909e5b1cd43774f2b883a3b12794c25905953c9e00b8013002a207a792c05108013c8e60984c4852b088410f825905293c8603883af09813c7e149854697e72fcc072806b03ad2a7e0238681153e043a78ec04714253c6e12c80909e33072c1674d81859e0b3443f8d811e153c5e0e98e030b1d3c561e884e89d7714c475d4f1385d62c1a0d0c1a103360872788c48916c134fe2598d3e952b122454a4c3f81b60b32274cc3f09d13c3e28884f89e1b193432082649e170cb419580709e132f9468a8161087e01c2782cf050a0d3c1e24e8a591e0b141409c841500e13c0e3608be89e0319cc5214eff864e1bb26c6c54f1b1a151277ec1c50b193bee32185449df3070c16546058d4e1a8c3028dae9def1b0c3474ef58396163a609c49b182624b2779c517137930ce02883fa846f08dc00a43359de60cd419b8c329de73bcc53e86aa8c97151c32585489de719bc07082d09de30c7418d80709ddf1aac776c3291dd70c9c0384ee78d4e1a8c1948a7c9827126c609896e986719ac0388a7d1865304e24d849d182625b4250849f0cde19ac40f823b060a0c34187815b028a36fc03f8d3b19e2163c0d481cb192e2462609c67d101629c424d8ee71dd625c4776830f127e0c7c60989749ddb19bc1824eeb893612744b58ee70cfa202451a880b14e219bc3358ee912ea30f4465889910b61a7434f896f0bb2179c2f285170ba22cd430c86b10a4e1ff2773c49b0942127c773881e96f30b2c5bc82d09dd31ae45504ee7847625ba772c3c50a4a2542771c22f06093b8631186250025380670085630aca1fba700c5cf0baa09bc3118cde811f023c7004dfb811e37ea701c08f1c0538260478e089543023c5504e05811e38124dac08f13690036047800c9b5b023c6d64daf811e36ba53ec08f14f936fe0478dbe9aa3023c6a84bf7811e2fda61bc08f186d316e0478c5a985b023c6164c43811e310a615c08f1855005604780148027023c0094017811e005a307c08f0c1d2ff60478bfc8d27023c3494333811e0cca198c08f0661181e047860693df023c4f74051811e0142029c08f00a501c60478070937f023c4df49ad811e26b24e1c08f13853b7e1278bdc9dbb12244ce4edb891a123c4d34ed9837227d476bc24f05753b5616781c3007d3b4e06f815f1b7619bc2624ed182b60512767c55f0ac2201a66dc08f002e336a766c08f03a236542c6843f1c053b2e4fd89b11682197c16e4ec98cce334a763c6bf17d1381e0478e0699bf023c00b8cde956b029c07f445183c6154c0db85770fa21f644fd86e10eba391c2ce81f905760afc228824702a21ff455a4ec58baa173c137823c9d87023c00a8013002e1f3a507c08f141e1a8a760c08f0d6e316a75fc08f05da266449086c30d2a16ac48e81f1124a26d448f499985da266275ec01d083208fa75dc08f082a01c409985069d730ab415588009d2705ac74946478a92191c2a34eb78aa626e275ac15d03113ace09c830a9d6308cc2e84e1f8b66387a757c28f18113ab60c3854c9d5716cc32d4ea981fa01da753c17f11793a9614985449d4707c44904ea184a20a4274fc08f0a7e061434986568147028c0964e9d872a296a588c2ef16213a6e1e28a5a9b8f371c34d4e99926a24c453388fa9d2f24c40db88fa9d2b24d42ed89309d2702bc0a14bc59242245c5e289149aff023c0098d7e9d2305841a14e8f811e005400b8013101d387e02782209c1f09c4020c08f0081102e2b1840a96a30a6c5a84c478cca311a314c08f02b201c2313c627010218a25fdc08b17f5377e32f8dde9c17154c70f4bf1804e2fc23fcc0270ff136c601d8db098eb00e463a440b8816383a44dc3791135311e3358c46990b022c6424d858076361269dc5651c15319e2af8c6688bb117469d4cad833232b26c3c0af1b0d3a3604780150026005c40b4041802a0102745c1d50b1d1eb638d87ac9d130c3c67a4e878032072c5f94e85855619c2741ca3f16a93a0605d82be9cff06a464b4e7d8032038a53cc04714f22dba73dc65d097139e61878c969cef168c5054e7593763212739c1a90b1939c606f8e6f85ca0b3a736c2df059539ae62287e49cd31b046364e67891226820faccb503ea0fba732c19903ad2afe55f83fa9cc706a425f8e6181720b4a72fc23b0ba1397606f82d095fb28fc5518afc9cb700640744a678bb6299a72cc2ab0609395e0d48b489cab202c2a98e53954615ca52fca5f05b9394662f8ab301c5393e1d98e4d8036038a725cca701fd2bf657e84b69c9312243834e478aa6166a71ac5df166934ee1bd83d491b717bc35148d78d6234bc41648c3854a19c2049c4910a4a2ca2047cd3b11861b0c46d86c511ae024c0478679101228d471a854691370e9c44d4e458c561742721c51b0d3d390628c8391096d1e963d28b549c7f16242c7820f0b7d2cfe59f839a9c7b0f146e787889c7712a43384e39818a0b02665c45319952a465608a351521) (q (ReplayFast.packedGroup 6 0x19c4290884d0286420e5f687cea10312747ee507f81561312839c0dd098941be3638544a0af1274838484d883621327d6c22d055f09fc13240b5924e0fcc837907f20ae02d20a1cfad055e20247d09042816b3ddc44983ad0afa141c83981430cea02d4338507f924e0fcc8378893075a16142be866f095641fc83e841b0a5e050c284507f89561f3a839c3ab20e6128c1f885850afa141c7ce84e90cd202bc01f907d846e4012424c41b109141ee30d8946a09b41347d4507997321742830cfed07623fdc2e785d520ba01b400c906100fe18aa83bc07120eb03842625073894601fc82685390a0d41c67bb8531209a141a7bbc41b1eed40162e88e0f200a18aa837c5311081092631a82490c6141b650b8846a0d70f145a04143828601b40ab83b107e6151a652c161194908f6035813700f208f26cbc0c514a5224e449849d09560edc7e0833d00da418c6cb41bb9e5a06ea834ca5302a62ea26cbc893093a0edc037806d067a12ac33589330b9e17548308ec49127365c449505981ea36c2449c89320b23fe482bc52120ae24da82cd059076e0ed419e806d07ea141428590351d26148429686a30a8204847f1c93714322b047f15067814e00fa832cb5111e9416649990590cd6127425583b71f820cf4036806f0b9e1754762906120c714c48175061828608dc2338508a0b341646cbc5311fbe141c1f98d96a0b3224c82c8fc520bf148482b5037a0ba105482185d1045a40da82ec5cf04de175282dd037098941662828ff90679415e33c9055980e3a3e30d89349bc7004c74780151bc5414e116905300f12e5e5148b96a0a7079c0d34b9780263a3c00a87fb172e007a828c97512d2249454388f6a09f07040d3504d80fa18ac819504b80fa18aa824c13d00ed411e0e682caa08b14b4521503f83e2251a816c52d0ce940968128dc5205a1312815c52f0029236e335849d11b60cf45e048939266224c335849d076e0ed419e806f0b9e17545e08ec50c4608dc2988f729127249c4498cfb1a3a3ede0bf8dea912740fc4998fb70c3218947708623002a201c4498aad1ff13ede49985bd07e6249c81583a90d8a37ac6b38fb6a087159411b85d0a0570edc19e806f0b9e174c2b2902b047941062b282310ba940fe80b85b3086e0ed481ed035098940ee67d8415206640e62988a58a06704cc09e903300e1277e4ef8a20a06f01c411e80d700f140d6282902d0a1540ce6518076a0630a6c488502f8a12365c0a1502d82da3ea2815c2871f55408e30c8f799ef21ac27d0ca3516e537764c58fa114a5220e09488831bb93ad670a850520463ad2814c1b71249409e0098142a04b14147fc902380fe2bba810c2e30599407e2978468a03b0ab415588049ee33dfc7b85013854a404a80dc5a30b5e0eca80cc2330ba9405e2d385b3076540566c384e8a0270aac0ec4f4b9afe3d2c20d85d2a0233ecc33d880b1ca626027fdc2a51ff5403e1178804a01b106c315500b92d212244ba50098cd20a9c1548c20a00f24b407988e2a00b069c03c50039e160b32800c0171f9700547e54fff92c21e944c24f719ee220827fec80b14e21a6c4c64ffb9c0e0b424f3c4ab13ce004a7fbcfed1fee0ec27fcc49d1fba141a7e2c9851f8a264a449c33d1126005c28583b70cd63fde0378ec49feb27447f085049fe7004c22f8e209fe32014710c4ab1c413fbe30d898896f70aa45bd483f92aa24244b7883f11e13fb621b837507613fae14d891e9fd33c2c168483f878a33f2011c023107d3f9e2548fe5895620127f1cf9f125a2d5c4714fe195de0dd403d4fdb893a3f6a74bce9712213f7e68e85049fbb3ea42624fdb898a3ea46e24fd985ca0b327ebc52f002d3f56009801e9fa7378c4074fd1895220127e7c6830ce13f3625484ab00f5224e00b801311260eda7e5c01310093ea60548fa89f9312a425580789f8f22ac34e4fc583e2263a7ccc98b0cf6202c5518f989f870ed41dc801b11253f061f9843b07713efe21d8656867f01b4037833e9f7b0fc41b983b49f77071c1324fb98b5e195c21d83b2862f242c4ab88f3062e25c27dbc18500e13ed611a81a69f6722ac4c64fb183e226227d7c93712562e844714fad8cfa24da7d5c6c50cad3ea60ac81429f4f0494093815d01d13e964b2848912e13e8e4b184bb1f4312244b74f9f925a12244954f9d87e213827cdc7d51f3326047cbcf7f1f2b15dc48f8f93836e24227c8c2e11b753e3e0408f7c9f1b06dc5154f8b8b563df27c4c2e71df13e1e17382ca9f0b261c45888dd121e2494228c29b08a13e0e1e289569f0314bc7bd4f7f8aa626027b8c7d51ee13df60f581a69ef734ec31384689ef320b436d867913153dde29785049eeb0b2c16882e501c93dce1f985449ee315cc4c04f6f893a0edc2d48eef0d8d3db619480709ed7304c6694f6988561f1a7b3c13902c20c2a75acdf109061b146488eb50a8d323e64787069ecb078c59b4f63846608e411d8665094601b420a8f631ec2173c2fb89ad0a1604fc0a080171d1e378e6f187fa9ec708cc25185371e093d86038841518553ace7038eb29ebf05ac1864f5d82d602bc0824f5b878a12241f2878f0e5d0d06036806f06813d660948adb00a93ab63628eac9eaf286c7234f55855a0c32717c4a91c5d3d4e0e882df05a53d4633584e709ca118c7154d6d8d8a) (ReplayFast.packedGroup 6 0x6741c289e5076201b40748e3d1ede201c01e8819100200fc40f867f101628fc54387ff0242061c40b4f6f816a12747f69057076210ec037806d09460f5c337866b033a3dbc7c0cf8106861b142a2852f20c53e0682b866f0cd60c1c62a84ff1f6a151431c901e9edf12747f680b520ae0ec421d84a307ae16fc7c087029c7b12744f283b10876128c1eb8fed0b0a12ac33580b51dd2415c2df903d0c4e407c600c8050e0719bc335870293cb12742558487070a27946008807209a2062600c5ad07ea12ac243819d070a27944038819100200fc52980c50ffe04840c382f51f4d27962d283ab0cde02d4600852f0a6213fc4f2801498030fcc33780b50a8e15147b7834d030a422241fc23b06190b164b788d3114a255443389091c7a20fa0cec19d1fc2324406c80e1093a385405a90a115be41c468e83b31fbe33ec037843b0a5e0b147e985b10d7e075c5c98d8c858b014c56f82a51a76005411a8305061e0c6416482c51b1a1afc7e785bb131a3ecc0d18219131209d47f78c00a0e30a941d485af20e14286152857d0b0a0ebc33886871c11427e15283191f2142764c58b9904e5426e290909aa1330ebc7fd50899dc601c27f0c19d016a2b7c6eec49d098a3f8406c8e152112377468e85bd00a63f7c67d908b0a4214bc84c909b900e200c3ff881f01e62fd284cc2a50386005411a81e7050a0c1416282189bbb127426280d901c20a941d48ddca1133f8406c80e1054a16dc1d490719c0e01c4182822f1fa53f8606c80e1054a0ebc6eece0700e23f841824703802a079c7da419d816a06746ee83b7076a3f047de806f0e0616bc2da8e2115be0a9482b8fd31a763dfc313901f1bc608d4182830f06320a5c7f7827303be166c4a587dd14e23f1a831c0151f6a30bc1348656a0c3201c03c807b00ee2e5a381c385016a067456f8e211bba0edc211908b20ae41841da85b30e06422c4c0896312de12247bf898b12c625bc33c880b101228ac8348aa315822a444c680270ae634e446985e713791c0e2768d3b1c02201c40c87fb00661dcc3e0880f103e154c3d28679091228ac28d880b1022202440981b50dde018c3dd89d915821e643818ddea0c302d40ce90571bba0edc0368adf1f7a3f0471082a50b723f4c69d81c31f66189c80f8de3046a079c18282731c620c3c13a8fef131a30044a35057827e415a826c0b914a5377605a819d0afa16146ee85a31726388481e8944a01f3f2411f4fb59f6a00526eec0b5033a37742c285a5076201b421d806f0afa403c7108e311289403e7108f611782417430c86230a8a050c5568cda9c630a9418c8d891c61377605a8adf0b0a15f40ce8e21054a0e1480785bf07622b8c036843b1bb940f669d807b205d377636390890a8a36342978e6f01723774817c5cf20ba18aa807c585054a0eac7038ffb060a2a4c3148fe18466403a0cec2a5086e0cf47038585060a2a4c7fd81410c5208cc1178fe0816b02d4822819c9e53222445f893108a223ea6c0c49d207934be0f88930833b02d40ce8c911a5e12746c085af1d3136060ce8c911a5e12746c08e999a3a40d26c0c0b51a5e16d4413819d075202d464880e100e236041718f0b0d8637441ab86691e51360605a819d19220364070849d1a5e38541d483f31b1a1a0c84190711eee2fb403c8de2833b067405a8d2f076a16d42d788279d3224e219fc98d1312209c7e3419d816a34bc1da85b50b5e0edc037806d067a3f046c0833f205e42640ce81d69b0316d417186c31ba23dcc3338669206a142c6c08019180540be19e83b700de01b419f82972132075c0cc819700321754831902f0c4e14bc1398de2a08b1ad43514fdb8c36167a697d061075e127405a85a90b4616142be8fdb124e409424e84c5093a21341ea90451a5d40de5b688f89a5f1274426904d14b2148405c82930d8641c42a78185030e01c40718013206e3eb430c830f206224b4358882d0eaa0af46978914a107127481a8dc515de01fc7d450458ce641127edd061075e02d42c28fdb05c63c2c16586691ba13f6e830849d016a168c2be90831712127467d8fda971341744268b88a10702d42be85a30b5241841d7849d21062bbc03f845f08aa131470a80e10312151a841c49d08360a4c8418683098a38540708d8ca107228c8415061816a16a42d1857d20c224ca84ccbc9212e0b4425590349d333a644884317862e248284bc2d105960ba40724bc98cde142c67d8bc8a12b19bc804509387aa13a2848c2a9100d423e63a859ca11b193c1ae40b5816a24ca50fc679143e3262845c4a30a5a1412844c6c7210f14b42a24e6d9e1639b2842c0b905a1420625183f307e214b42a384e9030a3a4c2834ddd9bba258a83fcfef1555416e057803ea0af14c42844ff78cce33ea449c16f02d6142211ece8f0d6102d644985850afa02d47fb849d075e213483f905721021744821823d14b21b1482d50818c4a3b0a82bd07f112615f47fb9057016941fe4498ff7075e40cc05a505ba0b6359c12a828d0a7e0d6a82bc49d109a415c26290371d1908f611e8c37045a409a82bc6251d1940ce2988a592066059431c863b0a953fde44980b50b4a15f47f683b11fee173c2ea8bc10876188c11b81438a6214240b2854a816b224c2be80b520c20ebc24e90572102296429686750ce241fc24e852d0cea))))) (q (q (q (ReplayFast.packedGroup 6 0x31244ef8b971b5338847e94b978a020c1c1568fd293bf18f405a8c49042a08342be85ab0b5221345c48fed086e14041838309055a08cc11c807700e202447468c910d86329231ec0b51892172610a85a3016a16bc68e8e210ff616c43f78385033a20040db8a210fb21b843e88a3500f601e41068fdf0a4233ec35886191d1a078c36081f904ea3ee210ac215041a02d431e8bcd0b92277c6d48a671c42142c03c807b060218ac2e949df972e172405a82150c7a2f341c289df14ce1aac710906093bf172410a820d1f25172605a82150c7a2f34290820d0b92277c80b84371c42142c40383011732174a4efc5c9016a085431e8bcd172e08340ce89de979b34ec280883e93bf0c3c4ef8a671c42201c4008f6f0fdd299e33685011799277e1c28ff1067a3fc4280852120f20c3411c85cb13be40ec7f945c98c7a148410a80b51892299c80b806d00de10dc21d8e21100e19ec4048a3516e619b418285c9102e0a3c7d54b7396e63d82624c2ab1891299e5cb863d042a02d40ce838514ce15443368305060e0d1c2e681411c02201c4008f8d0ff5299e5cb863d042a02d40ce8521070a299c2808307055a277a5cbc63d042a083405a857d0b0a21345cb85a720ca36a67f8843713cb3fc4280883f109a148417e830d046608e403881611b5227947f942fd855a0bf4722c0791c8941968508f7b8a4240bc2808f7b060d2e5e2c2857d0c7a085410680b5172e41942d2909b21430aac11d8c55034d426e2908a67086e14047f6830706120ab411980710a5a41cc84d5065842a2e5c106857d1f27213431e8521016a40bc2808307107e19a47c94b978afa18f410a820d016a2e5c2d28ff1086e14047f6883f0a42419483cc2ad05fa41e440350659fe214041868233209b01c4802c16109893fc628583010ba92e5e2be863d042a083405a85bf07e60eac776884d205e14045cb883f855620fa5cbc5211f2619a4186823300e20c740af86c70a9d27960b780b68c7b085410680b5070a274428285071e0a3ef421b841b027e08cc4f2863d202e3fc418282ab100e01e45cb4ff1846604fc4e889e104be40142b28fd28c7b27940ce8215016a083478282330a0e04fc282841b070a16e47f8830514d2404c31e82649fe327444f0825f13be15946218c2f0029277e40388010ff61fbc33d81b713bd279605a8215041a3c14119857d0ba21614282841b13ca099431e826b0c55279610a80b5041a141420d8507027e3c14119857d0ba2383c2c289d113c20c6c2288816842b085405a8ee913c93e661de89da93cb083405a8f99192633ec7f882ab205608544f29017087601bc0ce80b5041a3e64649850b027214841a1828f13163e3e5cc8faa93cb3e3c0ce80b5041a3e646498cfb1fe20aac4f2830518aa20f40d290a29f3308547c7820d033a0e147ef822f8b663e6210acf8f016a3fc4106822f192633ec83286ab016a08340ce8f8f1fe208bc649850b027216dc67d9065064e01c41d4831f06020c3c1fa86270b720e1400c80e90a4214bc296801503ce3d7413982151f4e062482650658a420aac4c690651f8e0c3c815c305046a40aa832c81b146a40467f786b0845f0aac7bf8385211208bc182832720223f12826cf5d123e0484826896720ca25ca826c67b101628fc4b18aa911e13e3e2be85851fe241342d380b5041a0aac3388f8f192641c684586749f1f0aac282908915de08bc7c7504d816a08342be8ff1055619c482686ab064e40b4844504d8afa0aac3388585209a41c48448c9319f64284851c52f1f6942860f386750a6e0102844c5050a0e10dc09c8070a0e30aac117830506362512826c5bf075641347bcc5211fde3de2826c5bf0556141c09c8071045e0c1418d86c71ee53fc610680b51fea3f966498ff09f7b083405a8f05064e1aaa7c9cda91f030ab43384f7b855a36a64038b7f003d299e71085cf1732201a4f2c30f0e05236e02380f314bd114611781a6841b02d40ce8385093a12ac10688db076a0cf42d785b513ca34ec40087fb00661f0400f87ef14ce11424f2c8db093a067410683b50b6a0e144f286971302247c46988a508a224224f2c4ab11b6127410683b50b5e3f4c31383b700de06742da81dd00da3ef419e8fc10cde02d482b901f13ca378c1a182350d860c3427f8f7291b7127410684ab0cd602d42d185a91fda40f410690450cd6083424e85851a2210ec037806d094616a41eb8fed0b4602d40ce83851fca189c46d49e58cde19ac1838c5509fe3dec7da48db89461274337866b20ae407c00a8fb5046a3154186830f068613fc361854b030e247c4b1896f1b5223c2106c49d033a27941da8f810d560c3c10688db0b661c0e4c5891f13023e4c64b420d816a12744f2833d095619ac81e89e50b7202d424e8fbd067a3f04255819d100a189c82b901f0e060054414820d1fc3080c1394da9853636a27c0c49d13ca0cf47e084ab0cd602d47f08f811a76173c5e088070c322ab42a24f81816a27947f0849d076e01bc0ce83b50b6607740368fbd067a3f047bf904d20ae3e02814d029121d3e06337866b1f01413624e83b50b6612ac1c2880710021fec7c687ee9fc312744f28fbd067a3f04255866b016a16e47e9903d0c4e415c80f8de30e0608d40f3820d04e53dbe3fd81b7192d38f6362854493cb161425584a3093a) (ReplayFast.packedGroup 6 0x20927ebc81113b220f44db85d10baa18647f28fd7027e3fc6337830c9faf20f47eb8fe5802a004c79387ef19ca200a373c6250dcd3d2e2d285a7016a3d2a7f0c41b0c46173a7a5c4a30aba163c41e85d10baa189422e8f4b1faf04fc7c78eba9e9720f47a584e89c9339242d285a71fc2262c2908679102220244ec8a3515822b64469886712aa25bc48483bd078a3f5c5944fe18a5a39227ebc65d092a423a7e7c1d31ff509ee3fe874b04f539267248fc3893a02d426046ff835a0a740f086fe9f7f105c00b4fbd8abe15844024e4993a2169c4a28e3d090211ec1c0813900e239240e98e309f730a6c0f18a789f3b359c0384f9b907a0c147cac25f06853e4e0a089aa9f1f097c1844f8d8abe158401f4f8b85c621fa7bec4a9002e04fc2864b5f921a26145af89229ee319cc7ce4f6f82ce1522786c6830a913bae33984e09dc7078c4804e498d8a0a34778835b06ae061c17c4caf93161e944b14c0388f6407a17ecffb054a094c17e484d808600fc2744585851a3bc413242418b4616bc1dc420d83c62422101cef1061107661ad868906a902d605a801b09520dd41bc8203041a0764282420d8d561a8c2858cfb1f9e0bfc65741d983b2083405a837506f206741018e4906ea12a400d82411f82142c7718584848338041ba84a9003a006c1d083a501020a4c2d58eeb0c4e142c601806b04820a5c4264eeb8a163b8e3618c0302ae153a728c5370a72005a724c4a9204938062978531002d30c60f88980980b0a9418c82e30429076605a84a906ea33ec297801706f20674101850b027208340ec89448b0b260419fd03f1295076629086c30b0a0764176828318620cfa0eccc0503b10856182826706ad07662c2801d0036076415283191c620c1412981d683b31614290801d03b208526d4c98112aa24244b7891f12c623c46c0c489119108562c285bb067e0e7418782148b0b16141d28c939de2085610a8070980b1b0c00d83a3098a324c11580708de70a1c1ad420d84061afc35180b5040608341ba84a90a6216bc2d18d811f86142a106c0b50a6214bc00b82030d7e0dd4254850b027208341bc905d0b463dfc29685b10b5e148400e83850de614fc6d483b900de075c60281891c020a94174887f0172258c4b7848909761e8c560870705ae3282700c343060a3dfc14c89811f2a258c4b78e490fa1301635f82871726195c30c8c049b531afc00d83850746131403882810456195c30c8c9303123854602cf9b1809324e7788e51172f19a418246f386ea12a428581390a6214bc00b86bf0b461bcc7e0854e8de71afc2d8801d0746153c03881e90c9e18ec3794203816a0dd425482030a092cde55782ba95df40442bec82d0f6615f24efcb3711d1080e05a837504060de40ce8932909b07a4139464d922e06dc480463d8d560e8c7754203816a0dd41018379033a18f418f89448afb15f44aa463d8d56080a17ece0706090abe10a9013060909f618d821584560aba101c203016a0dd41bc819d0a42085483f8fc4842b02d41ba8379033a080c31384a90a1604e467d83a1074a16fc2978071002e09f417e82ff20e2277a101c0b506ea0de40ce84a919f6142c10a82028b9324fc49e8b5911c9085609c8215128a3bc41ce863c842b08544c582a5060a1484326839d074614b42e4464d80e208ac7eb42158c9a18e410a85b30a5e005c17e80710c7b0e8c290852d131617264aa8abb0afb258c4b7845989122ca217ec22b1fc2099210ac2fd003a16f40ec839d04290bf62c283a5042b14bc038801704563c32106c26705f9080e05a83750952142c67d8379033a083409c8203054a08541ce80711c0e0c141158251045e005a10ac2a50a4216f42978017050a0bf418282151c0d08be22c84670cad080e05a83750952142c67d8379033a083429083850a5e005c11780b506ea0de40ce84a90a1604e42de828504060bf4182898b128a3e3c21d8ef085fb08ac1378fbf00e1080e2de828505fe0c0c101826500e2085621d90230cad080e101909c841b04e42548585074a01c4297801704560a0413282ff205a277a0cec4a919f6213482e8016816b085410680b5033a0e1417e85c9061e18f428285071fea42244f0843715de0c04193825f203602042be8fdf1f6616d47c28f711f8d15f62be8f8a8c7b0854822863c94cf2db448349df8afa19c231ec0b5041a08542e482fd1926142c17f819d061e3f9418085210c7a0cfc290830f0afa16142d58fcf0ce2069c7be86730d0e09a448f89451de20d741d7818712c625bc5a888f08c7b0bf405a819d041a08542e48fe51926142c18082ff027233ec7108521070a168c2d785b120360ed4037843b06860774360863d010214dc7be866518be0b1231ec6c120c6199462f80e381c613122e4c2fd041a02d42e48ff521120aac77145c9992633ec7f282ab20550bf610a820d016a18f417e89d10a0a141c7828fbd13c204fc180825f086e406c20d85c90aca41f22e4c4372036106c03c862b0ba215f47e942fd842a411405a8bcd0b9218f405a8bcd13be36a44ef80b5179a08340ce843708be1404533833d1de2131417e81611b3a19c24efc0b5179a0854106819d0afa16a44268ff11fda0bf421b85010e7e3bc48028d9c8c7b083405a8c490c7a1aac4ef89d11e0a01e403d82330c5629a24efc63d016a)) (q (ReplayFast.packedGroup 6 0x23ec30d8a890cf6197c2694995893a2652092c12504ba222c60084ed0b7e0744499855d0b1e176444488bf125224d430d8679102220245d889d9146a2b0431886b108da2e743804a07848e363a092c25d111604941ee85ad126a40c433e84d3902220244ec8a351362222445f88fb0c362a240f186b10ab20b742cf84d3089e281a092c25d2062222c49489350c3619ec408880913b22b045ce812512592e761e28b9d0f5d0496445825d122219ec4058aaf126a186c55585211ef2157460084a3024a24ac68b858f193617dc52c86290991345e0d48d17057d0496266825d111624d430d89110cf620445d88aab117e22247bc84ed024a17642238700824b222c33d880b155e16fc2ae825d1802335c71f858f0352071410882bf16de1f3c05c88e301f20492445c25d111624da7fec04714bd222e600888b1ef217b42ae858f03a609740e585a50b4e3b1420a8071083a06a47fe5017826e141a7fec92911f61f3c25582a9026e03540f1867b0ce202dc4088675150a03e40fe804711c5222e12e888b126d36f636b87a11ff9222e12e8f790bda169c600888a93ab156c6de488ba06219f44058aaf20da20244d8881113b2157444488bf11f624440f182dd13aa186444549d59556166c690859f1b0a156423f809713aa0afa7fec3eb07da10a42394fe7893a38527bcc25d126530062c080b484bb065c12e8dbf027217e42fb8fe7180204e433e8809146a080c09c86c70af6148457d8e3182be1522600c94904073bc460085c5040530063e9850a95f73c14284866f0b8a0c2a556c15f0a9515ee83d86b084bb09747f381970b061604556857b13152ab6556861300da10e471090051c612ab61528f328af715ec309843d1fde2ab4837457b854a0c8457d425d832e160460089450af63f9c2d6825c9e670c6c57dc2570609097631385d904ba184c2118439200a2bec7bc850495f72634251898b1fde19f4405881110123ff453889d913621a744b7815515f6247c18888d3114a24243778c6115120a6c6de425d80de0c6c12e8257060a080c155813f1e6530067f38f791fce16fc31381970b06405c3098439087a38842848505027e12a425183d708d2300280bc98b032e1604802898d032e25147f385d90b7e082c12181ef0cf2247c14d8fef101620445388aaf17621a7434d898902aa14646a0863320da2b827f3c1970bda169c300860f0c82191409c894513563bc41ab835b03020be27bdc4211c413d8609c83429cf30e0c03c4e278536245483588f8847f005411f49e592b60f144ba4197816a065c4f2855d0b1e2b7c3518e2719ae39e467a832900e21054710903c9cf3097c67a4e278aba169c31c883d0ba127960cb86a30d7a2512424c2ab061a09cc09f801486470ab47134197816a0c8c0cb855d1cf221244f24cd789523d824f2c9e519ad39e62ae82ab1a761fbc20a81c900e204e441f4cd799ae12a4255880699af3d844e888069093065c2ae8323016a335c2c781d31ef63c14424902f082a140473c4f7b895212ac81e84150a0639e67038a9299af065c2ae832319ae2796424902f083a140427e8415107e27947bd4cd7832e157419180b519ae3f9c25484ab207a140c41f84a9095640f4281866f0352200473c83069fcf02d4191819719ae15744e88fe703923c127f3c0b51ec201ec03c862b0ba208cc7824f61883a0e0c2e78465205d1fbe69d823b034e106c2e882710c55065e1918f6106463de40cb80b50b1e072c7f381cb13a2074c3f785069f1f0f3c1c141978646065c7b0cf7913a23ef21a5c55f1009065e1918f79032e02d41a5858f039e19bc28382ad055619bc3f7c13900e21fbc4024ecf89522176283850502721044038434b9316065c1a58f610352071442e830d060a050409c830f00e23b3c25487ee9d9f325c400485d847e3f244e88507047e3f2409c8071047e01e43f7c4110a090d2e0cb80b5039e163a0cbc3231fde065c1a58f7913a10d2e76785610abe154454487ee832f0c8c7bc80b5032e04fc2c7883d110e0aac18641979ec202d419185bf1f1e0754155883d060a0c340ad8f9500e207540cb883d0b7e189c42e801504e60d2c1a48548a00b1274260485d816a21727c7c83d0c4e096412f81c91e670c1433782ad03d209cc79989a9935201ea7b0c0b50b1d392618d8c5508a12dce2a2834d0a8d217623a840d08810c8e724855d0dce3f842d380b510ba336c09f883f16e60a945498d9b06452dce2c78887907a3e3c0ea485d90ba39242ae85a7016a221c2c781d316e50c8e1918e071ec2105431d844096e714842ae8679101228d45b9813906462a4a7a3c2e11e8d221e2ae88870ba23fce30c8aac90bb39242ae86e71fc2169c05a885d19b604fc80282a50b1e074c0e58ff309463aec28650058aba3f843738cdb0b1e04fc41e89b7200a20fc0ea500584be07241858f4b855a201a66dc01319b52176724855d0b4a169c05a8f4b0b1e074c0e582a5200a21747f9cff3095212ac03b4ff38cea1cfa42ec55d0dce3f84317801700263c9c3e087ef100600cc1e28679101620444048a3f0f1a28d44388f05093a3fcc40c86191a7e173c7b086d70a060c8c3d0885d07da011c45b818301b6058a802c4a31e093f5e2448b9a9e9739242ae86e71fc216942d380b51e96157433c8fd70b1d3fce4088fe593b2) (q (ReplayFast.packedGroup 6 0x6c44058811091e12343688c81147e2bf43c687e90dca12fc2f580c519bd37b61758dec9ad7213480480d11cdd2bee362817f1459038e2908125001216cc07185d90be61a4c78381390cf2202c5518a71155a20044c34aad8bb21a741878afa9003256c75b8968841f04e45568afa81c704940718521016a083a2c2c4151a75083e63e8783041e01c44e88139107e1fea107cc7d04663acc4e885071eee1fec09f8d6a81c70024400849d0a4231f452c8f7713a23c1409c813f1ad6205c24e8203051608cc05a87830d8a0c6c2c2820f06be061c0714eb38cde19ac2ea85030619372e42284150ba931f62b1841d1fc21b9c7be4c4382721432422c2a51d6601c2400c0b50f06148400485b30aa6211462180711c5e27447828139090e128c33c880b102220245518a3f14e227645688703107e20043e0880f1032207c3ef809d152231f2621c5530f061484119828b136e310c4e888170aca07041558ca3034e18640ef8f569ad71594373801498873bc4621820a99bf012421683ee9887099419181a9038238b44014845816a426c3c1c4811089080e190828b046607341324009801224dc004898b00121e0c34985f1040625223c1c00913162d14004898b1f861e0a5e6c29b0e592d7e4d988070ac63cd2540c141055a2744540830d0a7208e400949b38aca0aac621478399be04942de80091e8a3eec4b38993130a154c4868d6b12e612243c1882d0faa33b465789b28f071e0c49b49b3924626142a988d9115a21bc416882b0faa26cc3968a7116be0a7c4128dca8f07120c3c18ef10d6218647d59071179a42241438e011e953eee00489489f1f34ec62484151de13d1629084830f06252436290710c46189466d817f1e893db631083c90b31337e00481250b7a24dc2418783213518161188fba8b2f158c20e8f8e8013181400485970c82190c66f8692840704e41014eff893a41d266fc54f02ba32422cbcfc3001318145a280088b27004c66f44d5a1123bfc7b644539b5e1aaa004c453024a18142de800912c228644a184830f0628d456086b10c3241c4296896d09121aa42c984d48013114c09286050b7a0024480855311fa120c3c1867b1556202430c8ac120e214b435489028013181409285bd09061e0c2a9845307ba19ec405881110122a8c4ec8a3515a21c0c84e852d0a6214bc2cb8aab15b2002430c8969127a027467686c52146051c4de50a38d263e72850c625050e3a7c1ad40098cf620444ec85530e0620245608a3515562b6430c86a9127e3c9c36282871d3e0d6c4ba80091e1624622cbc67b10122b044088a85010a022446388cb03fe12242cb8aaaa13b049433d8811150a18142de84830f06114c83e909d127a2e64838509d8cf6154c4048ac109061e0c555861920e2252c84e86a9127d42764048a3515b2154c40889d90e06120c3c183dd099a002449389132137381c1529089860e0c1409c906488a718145a284528f0717c405a884488a7114c09286050b7a1e0c4878901090622e42a9852109da19ec4058aa316e2211447e86c520de090c35c48798ac621e23c1c6790f06114a843c61916d941fe2198572a0fb0224042907983c607fa838c4830d8a41bc2f98d66a0df2c640385065846601c2422c5f11ffd1e0e2a9881113b240b204eca711546179404e8d3c8e0700ec01c859c8013154c4058aa3195e33b4568881113b229c40db88250aee26ec59a86ef071e1e0c0048c81108a1b4235cc55310162a8c657881113b22b445388a3f0d5e391c2cc8039089e31f43804453824a18142de8907168a19e44c3880b10222764381855b0ab21974276906508a61ae2832c48312c2228446888630a420f7438086fb16961df436880610736294c05e88ef1d5a250a381c4ed07ba218c46888a10e0625827ffc41508812d2e5388a3f12c22284468886318fa14647ff877b88621a6a381c81113b2202c51f86af1a4216642278d850e021dec6608db1078e1eec04d8b4b0e06294a721c71d0d9604bc1f048258626390a35cc44f1049181609285bd1efe260430286b920c719ec75ac80b154639968028b71870a2dc405a4ddd893a13041cf8ddc8d733dfc35c425384a6399235cc67912c6202456089451ad625bc354cca105ae3b72302c12513021aa47bf85bd0c0a19e4405898d12121ae4290849d1d6941861dd903b81da13a2816c6af16d91ae640889d909da1ae263ec9a3205626ea35cc963154633b45388a3f114a234c35786b918fa40ae28d83510d3d002600481e1204b0f2c2ce4caf872e17942b946b992c6219c45288d30d5e166463e8d8f072e146465746058d721812811c43f01693ad675a84c0a0371b140c38f448e0714641cd46a9824a3dfc3818981123e24246f485d9128a1aec35489329ef31ae43564f1782ca055c0c44703931a04943814d6b8d8a120c8434c7d8cf620444ec8aab0b32113c38047039212247c33d881113b2202c55189811efe37a42f38867114a234c381831316da138e3108c7c89a703b4088419780de3c5a092c12509a6065c4da892689a7065c499438180fe14c41c04197824a065c53e83290272134c2fa898b146e138c808488b96da2422271c5210fa6141a269cd6b02490976251852d09c50496092825d126d049612e888b024a0f742d684d29c7f160c2fb8e029a2f15642cc44d3926a) (ReplayFast.packedGroup 6 0x111c4b085d914b202d468c485d8c360a6c6308b6f0e0206f422387370bc227fa35cc91d099a228446884ed05d6061c0278129024e02e407d829b19c20c3c380835508860a0c6bf46a98a5a1ae4354893105be14b4251831910ba2a4c4e88dab05a51aa616f84cd114223442768187009e049c49880fb06321c0435484431afd22c623586308d73218435c442b82aa18cc3188247085639d2354c283030e0d52204c009024a3f1435484090cf2264430d8c06881300240928fc5081200240928fc5116219e2736c1e71e6d22c60048c4d0d52264446e88730aa6202c40889d915922b0c22788b11cd91f26031851f8f92147a458c8dd116213b426687009cdb30cc1e38815134d2a0616f8187009e04a41fd80db08d611f431a807104ea1902354c009024a3f1420486a890c30ea480246b9893a309c736900510ba4202354c009024a3f142db86b90cf2154c4058809154628d45608b710d6240444308c4d0aa61aa461948618c32128c2cb8e8f13662a047e946b9801204947e28679001231340f888d5024a3f14276880b14e2154c43086b89ca308ec0d3433f824a250c004833e9c0305740af82cc984f19a461390089ad707342518597201235ac70180190aca41046519053201936ae09c80e490bb07340e1885d190f27447e94c7d88fa1512626c96503e225a2619c97103e225d2228c2ab08a12fd6155830a979f0a1c3128e9e969f14145a7850896c708ac1824b5f830e30ca5a3ce011f952d16349862518992bf6778835a95e32a8c5578c870f752ab600c80e4900319f40628af11015190616f81cd0431038e5b18f808013038c4998ee9001108b615b8a5281c72d14004c22d1316049400485b301c608b432089811efe25545e7896f078a2fd433c880b10222024551878d13b22b0456887eb1f322b12320c22d01c600242d981250c82049440048618bce2d24403c24b0d3919064c0898d146e3dfc27686b115b2186446988a510ce25544b1867910162a8c1b889b9123e422c2ec8945051e1e0c21a8faa845b08b43208936845b049440380e3001216cc116895311a2218c400896d078a2fd433c88111012276451a8ac115b22ca41de865d13b61672403c409045920068458d1d200919061168125001216cc24e864120091fae045808511960f141f647e7878a136a320c0b51a3a36ac34944098aa6418a145cef1211108b60718125001216cc276864110de22b446c898512b2264c4b38553179e08b449183710f6220ac3588619126e259c4ac845912e62a04296828b16bd0dc61ca8553154629c44fb8caf0fbe20940d88b350dde2c7c64084090f760a7c36883bf06e108b64b389370b66256411687b110561ac430c909b0be22d7c22c8a8112e508b610185b312b2154c1ca8aa30ae617643f3882d0f6611644b9852d04591f9e358861916be3e4c4a4464181c6049400485b30c821f9c4988939125224ac2a983951c5a19e4013880b102220245518a3f14e202743c689d91372335438185e715fa24423f4cb470cba39023f3c5b30fce254c4c389610cf2202c4048a71146a2b043588619136611644b68a810ff6158c20e88611856173c2eb81390472394455647e78b6607bc3178553100e21cc45888dd12b625a44008925072a38b40dc81b10fd210cc2f587e70fd6320474948078aa616cc0e0867910162044404878d13b228d456c86b1100e1c0c30c8c7d041624f263ecaa315a202745388a3f0aa60e5471689b919aa09342ec8afd12260a3c77886c51f5629a41ad847b04723a9a57ec82503622cd4640870713c30adc25d4807929a2454462889110a629c404e87df104a26f2320c641001207044938783851e0b7c3628f0b06ad190684d81c18be202d43c140e381c6262c071893701c614840e0828b8c823bea0e0c1c1045b31f405a878300e2274409c883f100d070663e80090516070463e89d113c2201c759813f1b35080e2f98202838308cc19181c1100d038e09280e3130208b4071812515fa19e266fc321039a0a941654afd9efe3ad24f3c74112dd08b60718125045a2602400ca29100108b607181251efe00242d98679131a258c4058aa309da234c4aa8e2d045a26e219dc9b912a904f603d842081c7038c32186410a421512071c33b01c604f466f8521024a02d43c1807113ce2bf43fd433b827a02d407185211d6e0cec49c4eb7893a296428284150c5237ca19dc67901c60cec0044eb38aca3f84275c4eb00293a4e83489fe9cc306a47304cdf803a158c795433b8b660cea57ec4ab202d279e4f3863915f718ec2a249e78aca3f8482181790c9513ae31290428677202c55184ed125224ac45f83950aa628ac69e822d849a1ae209ec0e3024a24c40718521027a12740378a591c5e40cc7ee413d81c6002433c89e700d614842d98809027a1484717828b045a1b143e7856519463f8431d86250a9605fc00a422d8676070440b413d8956141c2828f771d2604f422e80131dc208b42e890310aa2199438384eb1f3d07060e0823104c9279e29089e715fa19e24f3c1cd051601ac03782df0d8a3c2c57d8ded1f5a0b4c4f380e495fb20444ec85211c5e2bf440b856504620a9c651904f0c32077c7234afd839a0a2c25585071eee02a409e80131dc208b42e88f3f040e09ca3f4c8731162256c4b489250aa60e5471686791752)))) (q (q (ReplayFast.packedGroup 6 0x2f447d880fd8b76128c004867309c20f3c1e88c2709ca3dc45f686710a0a03f40f490670b8e17347c58273052e301e12c825b05a12f46603896912ea261c1b8899111ba21cc00484ed0c36283c4ad85b517a1283e2448395174a3a6c3ee85df0bba283a5e8c371001216ec5e8894a980f0dc45b84bd18d860b8c6e88c7d0cd241bc78582cb04b20d5a261c01309852f260a3807096e334bc49a46a99f6226021b8c9390d520dc2441c0df05d2220a5a1cb430fb90dc600485a3126224cc4938553001216bc55481c10b6213b442588bf125a23ec4958f9f111224a41e28ae916e224441b887dd16812dc61718f0b16e1236e4808ee30c9a236c4744b8f8d7e0bbc0c3908d0a992dc61ca8ad505321c1c3e887a313ee398425d4ad5872a0b3416580b903522b52507ca3f141e2d525a5c3951f2d2afe00d80fe8d53127452c864b0d521312507ca0f09752aa63398a818946138422e85049423096412f835a941f054c3e449e9999a2d024efc1cf04c9270e5b3859e935f327c4b94597927a244c5b788e481fb13942cb80fd1afd165e2cb803f09c921e6217907e90c3154c48e485d8ab20e6a057c0af0a0d16e62ae85b890773a5434d483385be400a3e2c28906a91d5e0368b4e8deb15747f046b98a9605940ab90268d5305947d446a19dc6277a2dcc5d1195a163a28fc40d0a0913563498fe089a31fac46244c3802a005c3fd42d98b3a0b643834445830a152a0cec563083a0672214c66b02822f4419143f58ba219b418643f1895221e2103c66109a1081607c803e824b127435386a3064a36bc21f8439005740d46f940098056049400485b7040a26044a186bd040e09b449842078d7a02d41f88f30805700ac103898a84db270c3534207840a00ac4da89488057049400485b707ba081c01585d907ea247c4c486791fde154c408826d1762276402b805f0c621c0c5648445135d102667c8dc487eb002409285b7040a081c01585d9135a051c1fa83dd081219e4136c61b101620445518bb113b22b444fa8d3d1a8218c456481b9085209b2204c5530d2e13b446a886b115219ec4058aa3147e2dc44fa8d3d200a06e44b283970ff2018c28f89c887eb2484664884711760f742618917200a0fd420444c38aa619e45a4880b10222a8c5d889d91a7a18cc3188ac9072e0914136c445106500ae2618207040a049400480b504da3dfc802891f0d560c3c33d89891fde202c4088809154628fc5578bb113b228d45688d410e062b2456188f11076360c4b18aa9071e00ac5c7426d824a00242db8205040e130c05a83f1200a1aac1878eed12220a6c7d7419f84da067c0f644c3824a00242dc85b7040a130c175804f0d7a061c2a48a110a62385a261c94512921a842618125001216dc26a8205016a0fc477689268d4300244a345fb8aa62d2226ac2050012251c35584c38bb2049400485b70b72013c204c4090cf110ae06e8c908813186c405881115462ec44ec863108d6154c30d8b71157d0cf62a9861b13ea1f4455189fb0fe6166460b8630866f26b43554207840a049400485b9040e10244c582df065e0cf40e18337095212ac62e4337865e1aac2fe89ad0bf60cdc49b44099292081e1028207065e32e219ec2cb0cde0cbc16582d3054e0cbc35585fb135a17f419b80d5206a107462e433782721d5c4224207840a049400485b7040e324480280e108123dfc5148b70840f081409280090b72081c19b832512650cde7bf86ab0bb218445a481a912660a947ba81411525081e092833d001216e42db8205085619e44058aa3081201b422985d90986081c0d489f4840f3f8c2908e2f040e0aa415387c4840f38bc0368453066e0b2c168820701aa05643e285090aca17140d344c380da0a9426a442b85ca10ac2048f7f098636bc8118daf08fa0c94215804f07f60f6c22085d90d42395c63e8c1509522f2481a8e6e87b7103420883da89871aac2ec8e5705960a944994409935a02d420486aa88570b9406d81830fc110265078daf0d420fc623e8ffe867b081409280090b6e16e4251908b0a5a141c1f8833d0812130c7bf43f19fce40141f88d8704b91026251852d184e141c845833d081210ac33d8d87102209744ec83bb1591130e251852d184e141c8458597082a36bc22985fd135a18a409b82d103862132215c989082a36bc22985d90bfa2d2431489e88813251417284a30a5a309c283908b082a36bc6b586291fb10cfe15b8576840b00240928fc50812260c30d8aab0812049400485b90b6e3f1419f86a912da261c4c1861b114223444318521040a247437a867b101620445388bb10d7212742838cf9098602d42ec869b08561a7235cc6b90cf51bd64c3896d0cf20bac02781870252049c29086f5093a218406e807105120d542838ef102d63ea237ac91d0d73202c5388d270a522d2a102c409024a00242dc85b71f8a0cfc354896d1306186c10286b91bba24c235cc9831f8a25b44778679101220444ec89610912186c4688863126203cc630831915262a546d8812b054602f437a420585be3f9c0c3804f12c204a40938679091202e4076881114a62a545d8838507760fec540847d040a3c2c1aa46a99306186c555852d094613344c389831142234443181ef09da1aa448e86b911de19ec405881114e22abc5d889d91a4e0a6c367870110ba) (q (ReplayFast.packedGroup 6 0x219c45288d313793f8e43188a111a226f2106c20d0b393f86492829b124a2dbc47b4fdf83c623f2663ccc7130d28f62d88a3c9fbb04e41834e858ac23a127c6c4e509c203e41e78f8d1d0a30827ecc65b0ca209ac1484c3b984203fc61d47578eae250a67fc2ab19fd3f362518fcd09c928f61788a3c9fab16ac1738d029f9b361c28340eb82c203aa7e5cb850af53eee131834284db09b43514fb58aba2e247d8850a9f03199c3464d0f9a1e1a7a6aacd5516592b562a98ad48b0b16147c04fb1827236fa7c0c55d0bee10547c08fcd205d3ebe17788748b0b17dc2c24fad85461b42214c1410cd610a47d6850c95a712245694fad882a381a7ccc60117fd3e5e036806b0c253e4e2ae82a5039639427c5c06b03a627ba7c4c2e91ef93e062ae85f7082a2e22766c5ab05ce3b327bec2a51c0e382416681d301b601c27bac58f016a162a68bc3c71a2d3dc62d18bcc9ecb04e418649e38b6a278a7acc41d1ef93d2e35886191365310e2b18e3a89ab106c62184d49e8b0a6c6e34f37883a08ec03b4f358b521a52798cc3312d93cae1438625179e0d7c78581c10e313c962d78dfa9b2b16ac6ca4dfb8d7e120c34a8dfb1c213c6681f89429d3f07442d6858d1a323b341d090909a07074468c821f8446087c13481ec979b157468146f59d3e14841588bcd0cbe24b44958553126224cc49386c30dea24d430d86b1105a1d8c3d98459125216a460c8c6d11f63d9447146f58b461bd2784c5530cba3c244b64c1985da3062787c1871c2d3c264c18ba312a53c1e22c895a84131afc2d7869509062c0c32d858b002a096410481d49dc316c46d54bcd9d3e14bc2988521124e24ac49682b1179a24a41e290311e212f367cf8ee1126a186c3588bcd10593bee17986949dc33ae42d78ecb8906266475ec0511c213ae6636818705de3adc2d880551c2d2c0e35f85af09062c0a753c2851d4d3ade17780669d67004c00b8eb29d6b004c00b801510053ace00a88189d4f16c43294b6189260f1c5b04e9f81fa24da74ec0c709711c7e245871e9aa31ad46a8408f8556023a749c48b1e1d0f8614f83e0906f379c41b4bfb9bce2fea713c65f1c4d083e035820e95d315a47cb43c987922ba25afc53f16bd2e3e5c78c6c84f7022413d4c0f804e303a724c2ab1c91378e00b8de29d1f150474f4e878d8237c273ac1e31d95023e11d808e979f15045e749a99f9a26a217ec06f05f939861558fb487c3123c1f04c278cde309a5a2c06b1689395e24d8e148c830a2432046ff8ab61bfa721c2a71f1138fe1318f089c0b19947a843338d7a0cca616c5651859380e1538f189beb020475e4cf1854a3ae25fbc1651be92f6e1ba8cf081fb03f45ed86b517ee199c3454ccd999a162a627cc4f12b92f6e07e8bdb14de249a5edc0fd124e2f6c032c2e300c934660e58e0497b7249c5ed8939125a346407e8c6d0d8624ac244884b117e244449a88e30c3603cc34a82ed11f6078c61287610eca1d9c51f8a7113b21ddc5978d27104a302c5ab85191b1d0086079861b09120f140108a6516720c4418985590ab61ec43dc8e43147e390459a4d1981fa24cc37acc6d0aba17b468c86f50b12120c6d289991e49346668c8ddc9be70ba434a4ddd8aba17b4680c5890b163fb46804dab85e21a526b5c60f0b123fb42824d2f8cce141a68cc55d0bda16242c58fed039e07147624cd7839627b2666cfed195b417465685d497b72f6c49c4c6d8d8631b25edcb7101fa1afc5ed892b124e37c417182ed05de29bc4988f9f122223ec47188c9125132ce35f8df0989b196c32c85f30c592f6e35f80fd0d292f162a987610eca1eec4ec8493092a3db44d38ac4969f31344b04b1784be01c2072c0a902b203924f1c2f10d211d5e49d8cb311c90ce62a983951759050e06288f081fb002407e87570d6a1a9c3518263028638c419c41438d4e2c5c19889e3087a050c5a74bad9aaa12da554c39517b51d5e07e80090d6a1a9c3518daf087210f40a1875686e31adc3a140fd86e2002407e85a915510dc607e8c01200a002407e85ab0b520dc45d683f3124d2eb649a89290c362eb21f9c6c31aa503f607e8bc5200a0fcc2a38a5902ca3fe25e2c0fd093a40147fc8d1d19f503f600480fd0b6a2f1264fcc3303e231344ab8f831d392f161b8800909da2aa45b88bc4941f21cc46e8991130e256c4ba8c95141d317630d8982982f01fc8254bc590e623744c8898712d2256c4ba861b141d2dee5e2891c904f09fc13940fd86e203f4413433d930e40a419e40fd81fa2dec5f1cc0120092f462b08be296f72dec07e80090b6a12747ef900496f703f41b88b7b0c1a3f0a5bdc3710b7612740049005016a0ea41cf861704c609845bd8fd3054e2fb43438e02977700547ea40fd81fa24ca2dcc505032f151422a8435052503f600480fd0b522aa41b880fd001216a40cb8c010b7236fc49a89290c3616a414b85ab175b24b47cf88fb11c60f140f18b391776167a2e3c2a71d0d0a5e17480db03063d620cbc0090aba16ac2d480551802199c33486871c5e065c71f858f03963b1420d8415052e01c403e80791c02035409b8e17020602da2dcc55d0b1e335c0e981cb1d8a106c14b8fc9175a01e214bc62b0b7103f649c8bd1052e002407e85b5155103f61b880fd13010a5e00482970b6a2aa45e8429786e2) (ReplayFast.packedGroup 6 0x193c2408fc107e225544b1898116961f444b789fb1efe02043ff827303d200742108505090e389c3834643850a0624010881f09023ba435f87ff102e04e403882810ca609cc7dd8c5503d10fc64d983f100f10a1601086bf0d520a1457d802110061aa4142881f090211ec32188270026005c00a909b1009209e09f89d120ae0e042838f370cd61742401c021001e200c413846b08f6130c7938eb51d6622f42a9839505363d6a413c6a9103f1afc2a243d787ae300a107c20f0d25200e0c480211dd21aa44e882850d7e04fc40182f3020205c40bc8d9d0d1d200e0be864a8d5314bc2988e8c852322dc2c984c31e4e3ad47598d8111790a160c480210d7e1a2c33482850522094412d8304850b274414285b91d1a11ec2a245b980fe3d6431642859e5e194c23d8d2f027e04e400b80150d2620120c4c0210d7e16c41bc80210d7e16c46d581890a5e14c47468053001e16c477486bf050a1a2a2bec26103b50a1614285b10cd215f475387190b7219a46ce830d047236e20c4c0210d7e16c46d5805303120a1440182e70442088c0f381cd13a21aa2401c02103121afc2d88dab00a63ba4401868a902f1ffc7f8850690070a142d886690afa3a9c38c8d2f0b7304e40388fbb16c515f603e808104de383c1868305043a04e47ca437985ce1a520c4c0210d7e16c46d583791d1a11ec0c44379827e34bc59d8020801f008435f85a30afa14bc298800f06f23a342dc88030272039430782fd00e212045808acc90070a94549830d1c0e099c5664379801e15f4298852f0042168c35f8df30d16377480086690cca3ba41bc81391f3627ba1bcc6690cce199418682350a163fb4639400f8afa14c429780210b461afc6d580531d1a0a1456683790272003c18783070fa719a4345400f80423ba42be85210d7e168c6d580531faa14c42978e8d0fa60a1456683790272003c2ec8feb131a24f44018919112e23aa401c8e516a2244a007c6bf0b4636ac753826f001e19a418647d38bda157437341898a963c5c0c4850702be1f4a2bec57d00411ffe4e8823504561aa676780788b73168c35f8efa8afb168c35f868b0cca199c69781391ad50de614285a30c1e01c475381cf1c1e087209ec3790761008633b80210dea249c488813d06e213fe498893503e224e209ec6770dea249c48882e30d8603f4298852f0a4213fc02985c71faa2bbc2ae813d0afa15741ac8357030a09ac1338dbf0ba115f6315889f06ad04f62ae8f0b065610542fb8ec4811f09fc57e4021811e14bc298813d0d860f6429084ed08f200846f18b4f180a283c79884890afa1fbc5ab87b1154628fc5578b7b150e0a6c0628b51070a1eec15f830f0ade260411c83f118920c8c3fd457d8d8631b417781871c2e16ec10b835c804304f43618479011e14c427680210afa301427f88268afb14c42978b4689ff31b417781871c2e16ac02a44fd85de3c3a010c13d0d8616147788021054a2e4c1718ae3180a074c78d82cd00e205741af4021827a00842c286690515008609e86c308f21614778855d011e14842768a7b076a0c5c27f84fd083a19c47428299055a33c43ff8803103e1dcc01987c1101e008440c44ff8b0a3bc42ae852f1c423ed481780e709fe36fc0c28162876b1b0c1778d64827b04f44a242119bca16ec345413d827a023c298852f0a4213b42808de3169e08e4507857b1e6215f44168489054a1ecc5ab87ef05d2084433283b51c0e211470482611bf90ed6152806f1b96176461e85b88423023c290813d0a0213b45a78a0f0afa3cc4244857b105a1ecc5ab87ef05d20a942988c43076a2bcc29e85410d22385c2dd82111f0e38241878fff0bb216e22becb4f0af63cc441684890faa2dec14d8f090e59140635a826c827b023c290813d0afa15ea09ec13d0cd2199c04785851f6a3fb428090268b7315ec416882b0f6629c434e89751e0e25a209ec08f0a4204f457743f38d6a3b9a09ec13d0e7e33fc7da82ad083a205a09ec4a9095613fc41f8816811f13b480486a9011e2d3c7d98a0f1fde327c4c0408f811e1b0c09e86670b710d2e1778b06827b274404786c314f61aa4313900907e63a141a5813c87e727441f98101183613b43378fd11bee039441382e31c05209e4c6891f12c6262414d896f10ce22944698955004223c209ec9d11d0a19c428385051fea07a4152813f02720c0c5b98071027a209c7df4b7380de10e44e246a9a0121aa404789d11c5e3f4c155828b1f1e312421e8b7296470a6c59147ef91e607c447746a9811e1b0c2c2850308363a92281ce2f13a2157481e8fb10a11023e80484ed202e140c8198b4f141e1aa433486670cca27442828f771e0a391400a808f1bfe097c3f75033a012140c3328669128a16144e89089213638bc40b883f027236fc7ca8d108a0740242768503169e3c645074e459c5e3f4a281c503128937de2848d9b061a3fb411a8199002a37dc20686128a0715744e88e2f1c8a40cc09c85031b7e40f2819ce450cde161471783b10a12409e2ae883f2136366c18685c51389391671789d10aba3ddc2838f051d0a1cfc18185f91c89408e2c682610b11405e4a28f599eb204fc4e8883f00ed3d6603e807f1eb1224e0be813f02e2224c2a38435070140361788adaa0131ad435386a31dda10f42a25003924a3a8e751891c9ff3))) (q (ReplayFast.packedGroup 6 0x3bc408086650cd234bc182813f027220a40388e4904fa3f4c0818de28203008400786c318fa3bc460c802f13a20704046860d0d1e41bc17781011836151423b8de30ffe0aba046c021005e07048018b4f011a05e4290852f1bc608e41eb81d9020a19a4182830d061e2df41a58f3116a208263f788f683b30084361800f183200bc0e0808d02f214bc6f18239047e17641eb85210412400c5a7868f05de014410982410cda19bc1558fd3083a142c2eb82ff04d607640b9826d07762d7c1c28f850fde3cc424486e3150d09b6801826d0fde3cc407980c5091213746ae8b7684db261c7c2890f2052154c25a89fc84830a2c621847d087e374a11fc3d71f1e26dc7e94179801e0084361802f0382274463e8ef102f1084e5a7805104263cc43f786df0d35084e4c88f85070a0cf2104c6c3183231b434580510cce19a4145847d1eee38420e0c0210d86003c60c85a918da1a2c02886690382082429785311c2211f429f8ef106b60c141338251047d082636185a90d1619a43328c1918fa3bc46978241060a04e41d0883d00e23ccc68841c18b0a0a2a010c00f004216bc0e08dfb0a5e32ca0e0c1c1001e00842d786bf0d1619a433286951dd2120c1048cb30a5e14c4708826d0b5e084c74686590cb609bc6dc8fbb0609082635f8cb30a5e14c4104860f0272368c0af83068383003c01085af0d7e1a54241808d196614bc70881c104db3bec08f8da2838316bc1098e8d0c4a19620b8c6b5064a1a9a010c171004207041dc832501d5079e81f8980838300844a28585213505c601082a502e2003a0c4c47d082211020b8ca970cca3b342da82e70d2a1ad45a78f190b6a0b9c34a86b5131a16d417386950d6a25d42448a970cce426c046806f1e0a3ddc29081710af6307c47b4021804204f40754179989239120b8c5b5009e36ac1788e110a86385a09ec6b504da2512081c477079a3efc80f40eb9e32252a010c00f0b520fcc01080eb00a23bec081808100fa0c04708853d13a204f2081c0eb00420fcc00785a9038207ac0b88e8d0a5e27440c440eb8042003c2d4817900fa040c0f384ab055a050405b80eb060d079e0f3855f0ac201e20f3c07d01020c8c03c81e7038a3982191c3a120463b3c29082818af620b43d985c882f3003c01083f30b5207040b88e8d0a5e27441918179050207147cb820f0b1a31541d5845100e10c8e2af856100f50a065f58178841f3e5c7dd417993520e8403d417187e616a4298813f13a204040b881791b3a1a2c2a1838120ae0eac1ed83f883830234746852f038102362988f5880430fcc00785a9004202341078081060204f400d82ad02820c1c6cd830d068601b42108280827b3ef41da82ab046a0c14186813d02723eec2c543018102157411c830104e20c8c1da83d7855a2b72191c32318910ed663983a100f10c0611c855d17fa0ab41804323855604f47304301847215744d985d718e60dd403c420f8b520fcc04681eb041e3a34658852f0cce27440c48f771d19083e0f585a90d6a0234746852f13a206240e0c41b0a0506267de81c1041e09041d083ab0b0e062403d42418b1a31cc41e8e58841f16242c583a1107a407418241c1838216342c48f971f2907061d083ab203a01ec09e858b03131144309413d907a3d947ca408d8a623d6444940218b52013c6d582f1004201f470b854113a204147d34021852a07b40e28c5519a2088a007c67700421afc00786f501fa249c488852f0a620b8c7618f2b1265003e010800f011a0a9418c82e3059a1afc171831913560d640c380e4811b0084007813d00fa3ae404689990382083c30c86251efe25540c48b4b0fa227ec4f3420f8042003c09e808d1332020403e8eb907b2083c1208da8831325b4244896d03122472140c2350602403c285420f850e1afc38c86591de22bf429f868b0ffe2e5a046c2870d7e168c0468acd04de3bc43e983048383245c14d828083130a6c532413d8042062400781c113320154107813d0b720a443118da883831afc2d189991bba18b423d852f08c20704566880d058b3bc4142c75f0c1d070635f854b0a0a0d3c7c041898042003c046899900aa06240e0820f1b510a064ae894d11b62582107cb8f0a6213f20e0c99903823bc414583b50cda19bc09e84d51eb20a420c4c08d13323ba435f8c6d027a27440c4810118360a4423d86590ca20a3430a8ecf081a0f5a0c4c13d1eb20a4423d820f0ca104f629785310521023635f85a3133202342408ef10312194c09e828d107a39640ea418989023bc43078649030a04e46528162827b168c5f3813d0b150236328860f030a153a007c021050a0a04010800f03120234142808107b20c8c1dc8e0709021afc6f982c487730a945498305027205041299096858b02041ec86bf103e1964328852104ce0ee44aa896313020e54162408d850a008404682818c4a2512046c643050a02041ec818900aa008400786bf050214fc240832301023bec345866907e2023400d8f7a811b02340908b7d01d2058418343f18cd2199411c8bfc85030a1404083d900423ba400786bf05020c8e4a28241847207041dc824107ea05041f842818cb219441338281077236e430a8fbb087210fc18283230cda19bc1558e78877317c434983b902723d541f846438c860a1404083d90312008400789d1103e) (q (ReplayFast.packedGroup 6 0x1ddc04987cb011a3f9c45b82150cc22ce211fc041002e0054009803d0426070445e82e30d821a52109c5b114a907061588015002e08fc13e8b7b0382130c2d190010aba084a0e0c015002e004c158803d0ad207025bdc27d1d6a005400b8013047e206404688cf0916164c158803d1afe2dec3fd88c9116e0bbc7d34b7b8b4629ba13ec015002e004c021803d16bd08fe2c98015002e004c021803d047e199c3398f2703c609f475a85af1d6e0ffc76488b7070a1fec5bbc1b70212288213ec6c1078a090445b82ef0d2a09f42d184c28483078c14d80f304822d965b28c24847f164c14d86c1002e00540098b6118be3c9c45b87e11d6a1a2c2d1823e96e719cc5b0c49b184121d6764887496bf16bc6d34b5781ba060c0904b4b88fa22ca5a3cc6d0d8633e417186949687005400b80131afe3c9c6098f23188e21342608c210a420ebc33487cf20023a347788aab16fe186432181890c520c1a40ecd310f951aee35d881c967f19942fc8eb09627203c583c9b52001056618c83050cca005c00986190c36190c80081591ec642220acc9ab063205145fb806d02b22b9c20f8ffb04a617b42e749db81ea276c646859c8e3f1c7c3584b018ce62bca577c5ed12f1100e028840295bb198415e470b98da061c78646d59c22312c2a245e98d86306223ac49f074e132215ac2df19bd026e5388a3f09161a9434d84b7049e05442188b350daa018c38587810fda17a404d80c9056a11d43dd409b800e026c59f45e9947e122c25b8431072a17a2225c00701323a4c6b4844b080d2b1e21f8330950305bc0934a0f9b26378243fce830f61029e43f80a703cd27f62928d0493530c144934805935220144ae48a7914e25aa4f9c6550976279e4ad8395130d26a64028c0c91b7252c44fc5111279225e29a84e491271eb40894851904e121403f8ab48787078c1e1861d0b3d21266cd8e91060d211634d869f084e052c76f48178936139c270816f102d207e68a881f104d20a68238070904f126c3398d7513e1207e24d881700fe05bc2428f00902f2ad4262426d894209b2401c5dd1c691fe60f18c248fb30efc1e189a482130a6c3e887d913621b843ae8c2503fa042415f47e18d822a6a320c5331e2911d66a485e8873b1b141af403f807e013c589417b92ee03e60f8897a807f05ec07d80f905d6013c1ce803f079e0fec23e82eb08ea1f840c087f888eb0bac06d8115100500fe84a803f038639b46bf83d107f611d478582ca873b05ec07d80f905d6013c40b8115030219046bf87f9073a00fc0e18e6c8c83020440f801d073a07b43208070903f425476a481782f603ec175804f0fc2036c401839d20ce070c7368d7f0a66315a0bdc2eb009e3c3c175817b0fc2036c401816f18ad2016245848912d5200e78587c500e11ffe14183548ff33c2c79d80708fa7006c082475f853e3a0238cc6a3087a153a37ac45b08ce1532371c0e105d23b4c09446df8ff212ea354c66f199d19664c689450d7a11e449945038a06259a324c1d30b15190e00b8bba896712cc6cc843108661e92313c8e31646244230ac5e11b9118463bb84d88b73074417282ca8b0b0a6c76e4543807600dc42888988a830e54529450392b20e544c244d58bda157470c445193de073c03844299cce24ea210c489101620243dd8ac10ab6341482c8ca086031a9c18086a288030a6c67043f586b6046c1ab43f18ec230921edcac7130d0f5e2d68efc879b0bac61143b984a20d521dac92912622e94496438183a6326a1bfc55916c10dc62b081c90b150d2e53e80710d56097c2c543439caa19e219ecd3d13010c8e4b7895520d62422180c6111a9d0bfe6d686a6855f261c4928de9121d09fe18d827f06a90a46778830484fb154c14d8b41036e2d0a136c0d3098d00360069004824b127409286a7001a2fe4264426b8172043a120c215078a197459c423f8ff6154c10ac3c503c603cc7358b40842727b463981d500de0ec20f3cbf310fd07665c286b0838313f414841a58d36176c4a141a398da1b0c2008c1900a1062611985f30ba1050e03689f28207050c48f41018536247207ec3ab1dd9038e1e28dd8815f1afc770408d801e19cc296808d0d86329c7e6408d801e14b407e867309461394775900901c60234152867106fe02bc4a581e7054a19c45f684291fa502be338873f015e3ef2071c6730a5a3b1c540408d801e14b407e90090ce6128c7758101011a0f441e781030c4e038c02182ab0ce206940d182ab10920c14186825b1ec1040e2518cff190d0236046800e8203128c2968673011a3e347e6408d8ce600862968a80801f19dc00780210dea03f449389110a5e1b0c17183711e4a3cd427f4021801e00840468eb70b5e3b2c2978e86811b0084361800f183202341528b9306320b8c6028f1b1e6a0d7c1668253030e0394185408f8a5e11dc2a2408d80421b0c0078c19005e0704046860d020214bc2988de3020619a40478179016a1a1c10a8ef10882153c1ed8b5e82f31b0c60c8c6d1d79023e23e853f1de2023c7ee807082070704080853100421b0c0078c19005e14bc6f1808d0c1a1a2c34780b505de014408182ab055a404c0738fd30312324c0c28df8820714bc0818c151c5238ea081cb5f07f611f47788afd04ce0c12080c0210d86003c01781c1011a183431389d118fa) (ReplayFast.packedGroup 6 0x3c842628ccf01af035c03b48b79c5e274403b484d80da050c523830690832df442448299596388a3adc48b0caa12dc72080c3017a1d6a40cc80b14e2027434e869f0bce3bca407c23b17e9111636284448f9f156463b43d78942127c03b866b075a0f5a3e6c53510811f2e2c5858903a61f061d780708ee7176c71140ad8cde02b203cc811176201e23b7c6c314d51d666f388628e1f19a4165464392fe14944ba44a9895612a403b40798c6624d203bc07700f101ee16f8c411e1620a203cc07b00f2004a2c9c5f109021942295c0c5036e0a6c5b78a390eb1130e47c81e3145d10864758903129e2574464896c878f07644c9425184a20242002c1b1000a2e9c15d815118c902c6172804f0b5a340a019c6690b562b6c173900d0162249c3348baf1296244c47282990cda0ab415583c7006625043548373127a16242c685d90352388c4cf8b6e816319a480688e5016241ec49f80f3124e0f1c11f8940816319a43378eeb09ce14d405843c785560ab401986a90119097601b8039184908961758a8c8357255c4798bdf1215053621f84c0824b0e5447340a192be2594627861b047d010e33984a509c901062c384ca807b1304262843f0c5100ce03d807900ee049200bc2bf05760544127876e802b011c6de40139d1a400400a8017002600cc4da880e8067005c00a80130f9e049466d8679044a005400b8013007a20643e0877300662d7416b84208067049466d80410b2619e44048a35044a2b643588017002a004c3e080331346078c8008b7f0c86186405087850e1e00f440c89b110222764542880b147e1dcc79383c70b3a205402186611982123416e83cb01ee011c78e81ff035609ea021c12519b601042c986791016005400b8013103220540f1881113b216744048a3515b21edc02187c10ee600cc6bf87bb1bbe0da40a6825d0f950f1e40c87730066154432f855b0ab2062416e86d1012e19543e584a30a5a3c12112c0a1002a005c009803d1032049466d80410b2619e440489b1146a20444ec880b147e1f043b980330d5e34840f18b6d103a0dac32f85590dae0b7436887cd012e1954295415983c60daa050c12519b619e44048a35102227640208593002e005400987c10066078c1b586fa807b049466d80410b2619e44048a351022276400b801500261f043b9803303c60dac01e82a30542269400b8013002a00f43e7829b117a049466d80410b26078c33c881113b2197c2ce8b6d0532010c6bf83c71e4e0564501403d824a336c02085930cf2202451a803d1362202c00b801500261f043b980330f76154c26180a104490dae56c8621089e167a112c1251686336a050c9d510e21bea01ec12519b601042c98679101226c440889d90cba028401e836b1681028633080410b2602845c8403d807a19a4332812519b601042c98679101228d48008017002a004c3e08773006621343588ad90c3219d437d87cf0da22ff40ac82250dfe22f2426c12519b601042c9867910222764249c65d205900f632e812519b601042c98679101228d440889d9002e005400987c10ee621347938871092a124c01e84cf211d00f60928013002a005c4268f2709221f2c0048493092a336c02085930cf2202451a88711022276432e80430f8200f43b98b7f0c8622dc6d38eb4916f0f14847484d802a005c0098b60903b20244d881e3102227642cd865f05ba167c69090588ff713e4213869a8083010474647c38f8610cc59a851d049a38e21ffc6190ba5010600a801700260104793884d024a336c1ff86430d8a0a3c00b80150026148433c8809146a1ac430c90010f9e3a3c3cec35b1ada3bc21ffc0411e4e049466d8017002a004c5bf8521109909f62918491078a276c5cd41db85362672020c017002a004c58983ff002a005c00980410d2e09f401e8fd3051e1b1424185b30442087462682df03b509f60928cdb0cf2202451a900110e20ffc2d6812519b619e44048a3504fa233c29286b116fe1864757864284fb16b40928cdb0cf220445d8880b155e29c41ee8017002a004c3e087731a62206413e8275051e0a2400f862b0c36185431a84df0c6611c403885e30f3a051c4dd43ff9d6a049466d83ff119e1ebe55d809287ff3ad41e2812519b6005c00a8013007a01040048679102220244ec8a3515820ffc321828f04420bac45b84db01e61abc3d743ff90e20f143e087730066186c3d78d1713b509f600b8015002600f40208221043a0b7c17581a9117a22dc0f3c29b16dd04960928e8c83832f642cf41258d86079c79380150026005c0e0801f008600f40928c6d0d2a22dc17682e30b2622f4079824103c63ad461283ff0ec21d943b38385147e27643bb8a871586219440c881d098508fe4328525141904960f386c3002a004c00b81c1007a13f40928eb50b522c1c6f1412583ce3c9c00a8013002e070400f823f04261f2c0928be31fa5084e2488212847f079c79380150026005c0e0801f1032023424488cf042714945d141e7802e19cc00980151842128c46780431afe13a42908b731032070400f861b1d1a1b0c6538def116e22f406286b10f9e20b43d3865508f2203a0e0ce8d0082005c00a8013007a084c2c986c1038222f4171823f0b5e168c75a87fb04fa3c9c3398b0116c23b0c67881e684fb154c0f18017002a004c1e28ac50fc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274c6a04079932e1704495892d0bb217b42e084ab00f224d449b867d10121224548880b147e2b0440889d9176200e430d8d41096618c43fe879b173a11c203cc5ed0b8224d42e0892b0bb217b42fa8dbf028e1704255884b117e24dc49c867b0c36202c4088aab00f229c44ec869d0c2a281c2cf49d1932e12ac33a4997895617046df85ed0bb2128c296850702ae14b42a3846b126e24d430d8d988057127420e83a7005522de2448bb2895717e445b8019095622f404648b79b7e22dc77f808c916f22dc24e808c916f36fc046842b192236fc0ae8f770b8217dc2f680e719a60a4c2a7870b8d86249a2e0c70b0a6214bc6df8139002622dc20e82ad047215742e08bfc916f20fc7e4850a8e1736fc09c88b7101e17d42f68a59011a17dc77886c71c6118362448a90855b0aac15644af830e151a1ccc65d0d3612bc2b942a9874201da0d5c811101220744ec89b115822d0432e865f13aa332c37d401f85521ad400f808d12f60aa40d58957073219cc4b880930a4a26243d9882d18b615ea1ccc2a9035637941cc42a9928e007c046897b12ca26440d58957020e0aa411a89708553144446a88a910d60f1429289fd15a6026c3d8401f928e357c636867312e2351c15483850356255c00f897b016a30042ec89830c1a30ec30c8e9a803f19cc4b8801f1242351c154829b035612443858553130616ac441c0550dc719cc17786e28e17255c3398971078a199453287bb0c323fbc3ee8a39168216ac48546e3830e13f4540870a85530aa44a38c5f0d07199c26042a985521a0c6af894685531304333869105de251a00fc1ab01be09b415486e3098e19bc24f8997003d1b8e0d5826d05521b8c3378e148dc7037c7388997039a01dc1bb83a320e601c2154c4a11c2909b606f82e900aa1b8c5c389d102ce09b472b810511060aa41d78dbb162e0b3a136c9d105d22e1c0b3826d1e720412621cd09105928e668e8a38987702d444d8dc29473226c6e185ce8357251c0d5897b011a0bbc43a89831fce248424e8a39187630f614d855318f128e60d5897b011a3f9c490894705de06ac4bd808d10ea260c1ee810711aa22a451c8c3b8bd2242a51cc82b0fba1cec0f18b4506d634da0d5c94705de0f7408388a914720a6c61d81ab1e6a329c4c189710aa606dc24886630f7628f43ae8ed717ed30ee361894697ef078c39d87dd105607e41b5827a968b078c6a14a39928e28e42d48c6c9473251c490803f13123b044c88b71054a28e46c48934947b0a6c0db8cbe881332442049004932f0b9c4cb44a78d6a0036006808c8667077411a81dd0666129c51e894687330e644c444a78666251c3398a010b4623f424d8487127a24ec489894305360e542a981b70e0e1f44510433383ba19cc19984a70d6a3792253c3330c5e19cc35a894507331a2c63885ba86672834252849b0c5e19ac4938945107e31240ad81431f2a3eec68880ea846b1b0c653420f8b5630820eec4a3094e1294506866f0ce6083c53786c30d1e0bb419985a31aee0f541cc8535002608d45fb81dd00de107c5a2893297ef004c506866f0cd630bc11b893287331b0c53784a709d2392c0b3864a8667083c33986c30d1e0bb45378399066616ea1ccc20f0d8629ac339868f05da0e645374a6b82fe213629a85488733129c25280ff109a0e64274484d8b76128c24d84a7141a19bc243866b0a4214cc0098235126608dc30c8c2f0352308c49c892b0a2221342c184f3080a32b2426c7b718d508d611a830d1da20c1222bc6bf0021083e1078535124e251425184a7141a20fc7688c48841f126c25184a7094a2834337866b0ce630ec61e82f30d1e1afc35a85bb124e2134274845d07aa115c040846503d627ac10781a714d60c12107c83d041e0c1c5fb8546841f050c107484d81fe361c7af8307107e213441e820f841e344261ecc3b094e12942d585b101d61ad41cc84e91ede03fa61dc49b094a28343398a01175e1a441798c2101d529ae6cf830c80231a2c008868e846f283411b8a6a984723b44af895112363ee448244e1894a007400d8673079e1384273816f187530862b08f3c983f04c41834c1b8c0e35443474c0d878a36d45944c038a4a24125fcc9b512651ace65e88de8c0f181c3594bf58cc219742488951120a085447646b38d66249a071c49101c52fce03f807d0c5902de05b80768c4f189c4954be785ce0b325eccd6f12ed09a613882690ca50e760c3839c977716947cc4ba7830e153a0c9c55b0f76064c2ce4125824a23a25b9c2a716e52e4600e856119ad2e3e2c483a500e12d362d58b4c970b0a9c154807681ab035403b4b7b8ce628344614b73854a0aa4762837500ed1cbe2ae85ed18dd0ab615680768c2318443974b61847615742c48abb17b634ea5a1c15b107d18e62ae8cff0e7e31cc15683a700ed03360888113012e03320b4c63b0c72153c0b485449627188c3128012961f3aec67d4b079ab21a6a1c6c47f071a26ea580c2a506152aee3358aa18ba211842ea4a8d854a37fa535c66b094a128c2e885d70872107a52ac673054a0c14129823b05a22834338856300ee02a41834a47972628e618c82530609283625384a500ed280e67c83068d671acc55049d185d22c3a4cfc95712b607c44a942b78faa1e9c39689f7056e12f2467c61b1af117be2f78978917b) (ReplayFast.packedGroup 6 0x9b62d18a00835b249c0d6870b11f609b449a81e303460b8c1f58875125201946f78be3125a186c4978bf5078a14940e041ad8e1623ec13689351222249c1f588e30c3640c40f181a3109622fc44486c30e8624a41208047125a31ec68a8a6b17c60e9c41380ff125e03b404a8c2514be1d843b28763035a1f3c4ec882d08fe167c6c2823c87d71c2c0d182ef10ea01543718d5e84db1d4c48886bf0346168c38588fb03c631ec3a1892d125209b41e288e3200e011c73a89270e721e2450581fd07d6199473947538346168c38588fb124e1b0463d892d1cd2238c12089290e873b24658470b8e160bb4493470b8e16068c2d586948dbf157c03b46b793323adc4418c5e87c3199c61e41a38d6e068c4cc8926834723ec0d1893107c21b7c496855312520f145a087e30eee024c497849d19223a6480241a38d6e1b7c49889270b5e120c0f1892d109622fc75b81a300ca401c1dd891120622f1461246df8d6e1d0c36f88fa8e8719cc59d46df83c60f8424d86730d6e24c436f80ed09ce0eec56287dd187a24445e989268dbf1adc0f186df0b5e24a40f78673124e1b046538ab311c640c474b8ffc8dbf19cc34586c1124d1ade5b8893907c2249c35a84f11abe306a278c6b50cce13043538ac70d450f86046892f0d6e24c449588e307c213c4569892689e32dc449c86b50e86249a1f0c48b0aa622fc444891120622ecc062872d0e0e198c2888513105a1e8c3a9893903ce181c36f823d01de13c41f04ad39bde0b8c496806715a624a25d9c9112062355235bc92b011a1adc4934b8d8d7e1a5235bc92f091624c417786b712522b4c4968673149224e45b886c10d1d1ade49885531d6e24d45b8861b12721adc3a18bdf20622dac47d4ad38a4a154c4e58bbd0a22186c56989388b2b197c2ca82dc95b706c456d8360970705844d64b43970a0b422efc5df036a32d258bcf7112652c3624584f5089604b219ac3350396036257fc51b0f4b030c592477b8cfa202c53885190ef61e924dec09d137906561138194813728fc04d865495eb0a7c05f82be95b719743308af095a7181c49a438d998615d42b981b107192aee6df87ca9503131470d80d294cb036433849d58aa63032449c893097122f632f89d48943036445e420f803a083a09bc01d1841039e153813681b3127c073407781b201da09ac13500ed04ee09d8076819f033c03b40d381a601da068c0d100ed05060a08076815702ac03b40e7894201da054c0a900ed02ce0598076812b025403b401b8036039a074c01b01d1051600d8144803300640a240ff803203fa082c019020929664828511120127f646d894093a336fc55d46278bea189c4a547f18916143c1c88ba88c4f17d401589930bda17d464a8dbf030a26442ec8aab0fe23662020c1ab0cfd00ce06e8af4805700ac6df85f70bea17b42ec80410332066c019862712fe25a44ba8c950a4a35e441687b308b2256c451c5e91295189e2d58627003e31b430d8941127e236c2928b828c4f189c2f48913127a23944a0893f11b600b2313c8050142189c36189fc814302844ae46278c4e25ac4758829018a2462313c80511460bb40c28359061e3bc434e88210eaa189a019c1990b5636fc53780330cde2834493823b13a128e6156873e806706642d585ed14de19cc019873e940f3f844b4419b940e06640af85f91b7e17dc2f6819b117a131401e8161101e249a503c1990cce2b6c176900d0936121c0af802b0bda27f649f88a39146274e2928940914715ec1ebc82d0f66069a0afc3d719a5055e0af8157101d1b6673984bc86fb007c47942a9817219520ccc6d9033216a463685a906fa0664020802b0bea228c33982a91256270e49c88e3125a244449789978a2200b2154c6691b7e17dc2ae8ef118920c1c63981350551228e2d48a6c86fb066436c85a91d920eb46698faf093601441be46d9833236fc2fb85ed03371b0c0c28d4a833317d42ec85ed005601040cc8097124e251c4a0861b11fa24ec0f1819b127e0f7e6bc83c51719066e2fc8e3f0936312445e4097928e025c4a589410c3624f447e893b11b6388c0f186d910420f7c4e141998bda17d4020802b1b7e17644cb8199070a251c04bc94b1226186c4a0893d111a213c47e88a311b6388c14d81e31706371c36c88210ab6156464287a70ec611fc25e8097184906660208dbf124e16a42ae8c730b1a066c0cc89d1968626a24cbc3ad10ea2c3417948a39282122c49e4273847209ca26bc45f17b50a065948950834f135c59480f311cd04de0e581a680f3228c58d8076808304dc2ae80790bee3e24703802b1b7e17b46248b7b0082250414085c18a4a24fa020c0e100823fea09bc079054a17dc7038dbf05c6380409b407980f2249a2c1c2e715b501e62fb8f0b05c601e46df876f0b060b4c0ae8136834326444ba897f0426256a03ccdbf0bee01e43348e01124e3c2c09bc6c306b101e6171892680571704255893700f217b46df85c1005624d40d08077026e389452c41a18bf201e424e8f77161e004c4e985ed1b7e17042558d31132e10ac49a800913a2066c0d049d180f212742ae89d10ce1068602989fd15fe0bdc14181a093fb0a644968679101620445578bb10c3641b46a0881d11f5274e2e08079005612744cb84ab0aba274c03b867517a1274e33a88a28967)) (q (ReplayFast.packedGroup 6 0x1a3c17f86a70e32306a4cac95712f625c42488c0c894b12943398eeb09ce14d455f48c9827e0c1a44bc3111a4a364223ac2e116110b3e23a82ce90eb18dc1228ae090a3233c5b48ac28dbf3d2c4a246898c3e149c555447588ea2e1231cc5610dbd18261d3858e890b2774160429780de18247454235958208460798864828b1afc2dd40978936008433980971dd6139c29a8ab517c9025e0108096822f381c52a40979a2a21445f24021804219cc11a8097052e068c4a282a50ce6157439f8a0d039608ec4d98c2f13a218aa04bc0210ce62bcc35a8096804319cc01081170d6a084208bc021012f08d407540218ce6403408b8673175e29bc19981a30042051404b85d9128a157468041458c72251208bc673201a015419981170d861a240a280ed066619cc4a2873f053241ec47e81e305ba22cc3b2852113b221d4775414595f2139208bc673201a0ccc3478ca7022e2a9c272889709ce3814299848507aa0074464854f0306046c0a28ce9132a163c4e2883d04be0c240d149958bb229f404b48c9852610f403789c4822f19cc3478117119214842a448c9994e244c6538673201a03b414d88b38af620b43b18fdf05b910ee038854508761302455c30f104f0c140d1475b82fe004a38cceed0996046c38c462d8a221d6a1f0c8ed018a257a16ccb8b1af1026e288809a84d319e41e288111012276456082d9173508364a288b312aa083448f8269131618b445586c11efe219c5aa85d9133224240f1829b07c225bc63d8ca711e2345402380b5104e25e40768c2514be1d840db8aaf0f761f3c45088d10d9e126401843e184d2262c31688ab0d82266448488b312aa083448f8f7f078a09045a088f10fba317c1f089809167083448f8269131618b445586c11d6e1f845f488f10cce26644b7890901e6078c6128761187a2602106c269131622ac171820d00ce2552106c8ab04d2262c17186c111661ed44ec8695115609a44c588c912de0f147bf85b1041922ce4558269131618b4464896f1166176459489b9092223c44bc8e69016a26524dcc8ab04d2262c464896f078a22cc26d48c98ce62f4a316c269131618b41718963011a25e428888b3115626046f7806712de272c4aa462d923e09a44c588ab1192266431648c984d2262c4c08963011a25e428888ab0d823adc4dc89548c5b2424134898b1302258c0468979091622ac36085d911e2014446489550b5e120c5818e870ca2312c31648b3915609a44c586c10a4222cc4b1808d12f21494288848b12de26047438def12aa247c4cc89b91212232447848b3915609a44c586c11efe18bc4c085e70d6e266445288f11212078c4e7844d853606dc5fb87bb090e30f21b6c2d50f7509a62ec88ab0d8a271c24188190cf6202451a844d00a209a429086770d6218647d586511ace0a1c004897906da258c2a78fb7030a004c03884631165271e4558955138e0a3c13485210cf2202451a86b10c3222ac36285d91f5614fc50c835a90331b14147881884d322ac13489c712aa1b146f849c78cf620445428909089a23c433b83dd008e16f44e3827520f1271e33d881113b23dfc45586c50bb2421c329481989063aaa134ca6b02fe22ac22686c51efe219c5748481090611ec3c180530026247c340880b102220244ec8a350e06020c469898104d20c4c4e34269902227647bf8809146a020c381867710ce22ac1348009103225e2134c28f0bb209a473f821c8dd7145c3754ae99c7a22aa535c8ab051e1b141ad854b143322ac2408ef11265113645586c51aa6176445586c5030e148422689630cee286455586190a9e1b14240848308f616f402a8653051a0a1c038801302de2d5a50cc22511551136574852116e225e450c836d891614445aa8a350eea1ac4279844d06da29aa5b8c52111561b1433b85d9001214c42978013050e19e43298fa110112ba60c388ab151f1b142a449cf923e0b8c6f78067151e25ba4dcc3951d6e0bbc24580af00aa35f405c84bd0f52273c4dc8ae88c7f05fc362863f09022bf21b6c0570a2e29d40a584f709ea0db42268407114a33125aac5e513012cee299853500252c5e0be812695a708fc4bc4ac78ca620343164a8f81e6255410a83c50cc236da539cf0b06b129ae4c085e71ff1271e2f388d3137926e63718af282d726e40b580189373416c0b5814487df2cd440181b90af1020e56c8621010501261ca865d145626e40db81b9036232043728b35086610b425f83ef018a012237bc3110dee1a724e1c67914e62092444c62114450d4e14d831306a629d2112c1870d8a0892441c56f19551d4e2c581d303961282305cbed00ed0fae2948a8e8347068c49341ad965e271c46741a38ea6068c1f585a9035a0234495860b14de01944e148758776167a3a9c1a307d616a4636892687d7249c49481ad12560234497848b03460fac49a86070b4624e42888a6f18da24b480383c509b21ec451f8b55070a2c5a1f5c1a30d860fac63682ef0b56220c34743eb92520fac49683c5035a24ac046892f0916068c471805316721d4c3d885ab041e0bb47ea8aaf043e24440d481e68ea724a447188fb125a0f140f1870b96721ed430d8cee87d724a40d6892b034619cc3618def14f6329c488833311f6238c0629031008e078c53c836f035203b44998e0509ce13940cc8d730b1d) (q (ReplayFast.packedGroup 6 0x77c7ab86190aa6067c25988d50cf6202c5388aa306120c14534866d0cde0a6415685d90be217cc2eb87bb06ea18a41cc84c9118d0226089828311aa0224469855d0cf620445d88d410c32067c2e840898bb20a0c46a808901162892141c8c100ca22e42d386c5051e2b3414188dd06621764307818516562872269c80b14e22cac34e43318d8a019445c828f02263834406865b1c1e18fc45f42838bfe0cc47bc4113850612cc46a88c109a61a04408878d19aa0e140428813153a019445c8087044a0a3c45a80530226088405c82df1176031426588c6850712cc46a84d3118a022c042868110221e341f683bb19aa204c54e877911960a0c03288b9010e1fac27380ed0222230411288b48fd70e1403288b90112022c335849b141a231c1ca88d10b4e071446a8c470b1d1de626988c5099a28543f5451f89920ebc1d38daf1685134e46080890116134c2b888d489a719f403288b90ef222d404280871012204c51a8a9d107222ec269806511721de4141806511721dfc30c88b5010a021c28f8113119603144638c1314c61ac23bcc28f0ef120e64058aa300ca22e414785b3117e01cc02d805700b22b8c16f8fe3043606a44fa85d910311e3e2d681d1059619b45828b8485070a0c45f477985d6387a2b8c61b144e19ea141cabd05062ae22b6c307026b04d4038451f810a021c5df428391821e3c03288b900e6016c02b805915d6237433e880b14e22abc141830f06321a7445d85d905360aec0d4851f1fc6176c2b888d51032335228fc66500ca22e42c5858f0b5a3132141c8c118b61b1446a806511722bac46e856d11a22b8c45d8669060e04ac3338b3d05d6061c1aa87c5050631944638b7d0ef223346fc88c900e2004c297851e8ef30a6c33e880b0ef2292c039805b1072015c02c85111d26122c25b8cb706c621dc2ad87ba98cb199c26280dd1e41316e334830711822bac46e80651172316c46a856d11a22b8c59e82eb1ac92cf645d8085010e22d467c8111167a044a62dc06511720214043828f044a0d5c45a82df0222044c45d8cf9167b03cc06288cb17ca231a575c6bd08f11e263c48e148967186c25947ad8b4e2b323c4ce7103860362268c5212035019603288d90cf22044542907c80cb230402c807300ae016c03284d111b90b6630d808901160b62268c9b51ff1019603288d50112022c62d87f50c3618d20fdc0c51629019646086c1010e019445d81fb118a1e2466a84d1070a329c68a88b5118e023406288cd162a1eb432a47898f221b8483e41fb810a021c75b8f03116a232c07981e3167901964608065118a078c3c48089010a39dc33987eb0f22234c370872f035207ea032c5af00c91e2602c807300ae016c7f1855303c623044628def11961fac1e28aeb0f11316e39e907c98ab0e7c2604a11942207522b6c089011615b2626c38519a9311e2ec8a2498770e7c2634c2f8d62308461789a3119a35e44654c2f913a35e444c4c218a52149c4b54c1ba09214c428346498aba19221cec2e10739173620d85cd0dce004a418c2df106117362b18565028219b42e684151de20c2a606c667153112862c581c5039e1282600d0730c1d2ff62ae8f7497bf25942ed8960934b22b443789a497b3169c7064bd1849a3cb41b349f993f209b22b6c5db14490d9e2b68d6286cb0d941b34b3d967a30925e2cb1b00ed0a2e82e84150515289633c8a250c6d275e336829913ad2ef609f90389767053c0a881129717034c2634b73803a159453e49d384be058403845c9927e274c2e44b718b821ac25b4cbd911de2d644b64b2986822b4c075434195a61b0c1a081a296072f6429280f981f225fa411c69b160e206c3ba84f50bb61a6c40d8a3510421e9c358861f13461e544118425071e101a411c823097a02646614ad3811a2b4a574cd7912dd2b4e59486c315d21a0c5818fef11e225bc0798ad296130df44b2897b132e25c2574c08d16522c242ae85a905c634640cc858b0b12074c1d583a116e63c2c5748070961316a45844aed95da388a594cb290b5202344a28b09805615745844b29965225125aac52512dd17062e089408df31be44ae4b298aba06642d4858b0b12074c0e583ab00e20e840d18e07026a2a4a584c58b0b1220f41d583a114f92c0e2d48c7a95f30ab4338463d893e131426080dd135a18f2520ca4119312ba606a9020956730f43ee4aa781a6131210ac6610429291e0bf8afc86832acc3348a4684b731b4177818706ba0d641a0825b00e205842a78d7d07ee015253ec5d10baa118420f4a19985e18aa19ec20d06791b560f8890685b30b6431a425784ae098c18246178c2e095c13189a8876f312c08fc68b0ce6384208ec5af0d7e120c50c811d00de10fc7ec411d9432047436a85af0d7e1a542418da30a8a047c0be818318962d7c00983731606183c1db4a198d7e120c2d786950daa36cc08f854e823b1b542d786bf0d2a120c54d86671432131c08e8db294331afc54d86670b5e31ec36a8695090628645af811d098929ae040807d0a7528666d2808108ca3cba36ac4830d7e16bc0288c7b0da91a0e2d48c6d12890c063618a7a85ff1ad4278868305fe0c024e8c6b50d061a9c822843f1b5d273e07889a490ff21fc68249a1929e25d44ae89a112d9271e03b82cc938b1e8c5608864937312444b747198d6a) (ReplayFast.packedGroup 6 0x3d9c0ae825087d319a412f83048773199c3328a7d0ba22c4c60d8371161d049e0938b12865f168c30787ca865b02bc75b811c85af119c29d42518dea14ec2a4412780aa1afc339860702fa049c128854884cf154c4898bd511f9094633a80550dc605f4334816f02da04844248926824f05f435f82e91be6049c31d816f0a99010602b8035078a010201cc2df0f1d0026004803700720c64152818704a211f42a3867b101228d41334251806e00e40c382a506320b8412883b90609099e29085350a6640446ff80128073002419682671e160cbc01c82d709fd00e629e803885af309c16b432f8cf6415429084ae84cf061c23e905f0a8d042e5c2810a82d705ac2734251987e01c2091c0d1040a048a085c0d1059902ce13382508123015c34f861517b9002601f818700120cb4085806f08fa0fa436284af14d6024405982e10cfa0cbc18c835488eb25ec288896486a3015c545835087d30cb4085847d174d0cb635e832c82173c2c1b18009030e00fc1ee8deb05c219f44058a71065e3df4085895d12d625c44ba877312d9042e01a80570cfa20244088bb1101629c451f8805169e2a2c306810b120a25fc4bd89770ef640ac2ed87fd0f362cd42388d28821700d45458ac10a4a219408580ed130e0aa4091432f9012202c51f892d065e03b409180b9125624bc32a8938865f2b04432892e8013061c00483e907ba00fc7f38c5720363c2c65c832f002611dc2a3432f9e160cbc15288c8865f00d402b867d101220445d8880b14e228fc49c892d109623ec49589350c1a1dec36b89a30f4211c4815832e87d3061c0048c571e1632e4170807d1c2e01140c38c5720363f9c01f83dd05c23c2c1f383e900ae00d433e880910222ec449c892d125624d4306877b0dae1e8423886af19120d52004c52f0a62004c0048659136a24e418c8a8c80130b842978531002600dc0c38e17008a14847f3803f0cee19f4405880914e228d4358861907d20c3c78583190d3a3a54499800909bd0fa633e8811150a0f9c1aa892d11f624ac13a8b5d05b607fa1f3cc3504ce0d521a8c3511dbd0d8e01d8f90865f34ac4dd432d865e0b846b242d7830e0b8416581d318ae3d1a12ec057006a144424585db104502ce0c38e5701be11d40b787d3098a0414059422387ee153201dcb850cde037c61d4039830e0b845d3847d14e500de0c38dea806b0b5c44c80370ce600e401d80350aa62284196859f0c360fa201ac03504461c0a01ac2d7113200dc1b18885006a0b9c5524035910a1c0c3f28881006e1b8401c803504b90cb63f286e105ae226401b867306c600e401a8223110a2d34440825d83fa06a40d18b931119088e3f2876904b900de456803707ce22a201bc037065a220201bc03b007228bc450803714ba30941118884865b0d8c01c8035007619fc4088a850f1a27640ff84b3158a167c13a88a9114a228430c85ed0ca6195c2d2889108d60fb2111c88d0233074416f828f0b4e088c1968f530f1e014c08c8ae6865b0b7c2d381d1051e088c68c8f0b065a18044f785910abe3cfc1d580d100a50d8e01c803700760d8c408880913b226c416e865f0b3912ce01c803b1fb50d8e1b18cd887d309b445443638d862232198c6bf0aba00ac7b8865108f62f6c2e742d786c622742488331007200d401b803b05ae22b429284dd0f6a1e344ec8ac50b3a167c45085510c3222940158589070a186c45486bf0ca211ac24183e9112110a662188ce85af0b5c1b1c363115a00dc01d84b3112210a454a8894896700e401b803b0cf2204440489d91582167432e8b9a88530d8c4568039007634c451788a087cf00e401d861b1436167a1b1c33106c631b44464363811a324405c8039006a00dc01d887d06de043c3308bd70e25023e35f808d1922120c6d1808f02ba05e46c64331807200ec19888a10aa62b143ee87e315461ddc1b1889507ce399444e43e7807600e419888a1158a1f8c3bb803707cd0cc619888ad0b4622a401c80370076186c2cf87e30eee0d8c44a8be3113a0f9e248852509b90d8e2668542866319dc00482d7913a124416b42d98cd615842af8b8a85af19fc5ad8d3885070a847d6411386c63142085c0571582328407a860d05ae3532045c5530b09022611d8233027604c42098070810f272407a89c4810b252c039c429128501964fe81a480b702345b840598a32316202bc05900ae016c039808911b20cc446e82d9119a023404288c51a620194141408585b2233404488d9011a40141c28c91017212cc08988cb010a021c04583c507ce1e4438d80f30215019604488d900ca173445c42d98112236403288b905b223542e6c999118112ce45a808911b2019445c82f10662237402c807300ae016c25986951dc216ac14144b38112236436188c08663022446c8331094e2332198c08911b2181c46a82d982260b6446541139182022446c867300b201cc02b805b00ca22e408988dd06022664141cfe303e22352089c0651172022446c82ed0ce62922044c05900b601cc02b8ff9117e230425988d50226022446e4113863e1aea044c05900b601cc02b80891fc6044c0ef8f570c3226cc0f6807d010223040cf84b311aa19ec4058a7105060c3c778831d063226fc2f888bb0cd6174c2e6829b17b623347a686a5118d0a0e02c805b00e6015c0448fe30226)))) (q (q (ReplayFast.packedGroup 6 0x124435f82231332014416b884710c2238447c80f303c60bfc3b482dd06fb0a8415186291b6d0bfe3dc87e50cc6137471383bb16bd0b5e248829b00a20b5c07988df11de06dc2a98ad685af0a6c14187b90cc613742a983bb078a2d7c4a94283853619a43ae82bd061e0c1c0d1426b842e1afc00786730cce25dc4a0891b0d6e2664453890503c60a0a111c5210a4a37c42a485451282061c0c284811c9d085e10b822304d603aa0a6c667029a01c2135c2230cce131435a89d10d461a9c5c182fe8447085c33282230b56128401589448447085c339893f1d92085c007867305ae13c448982231d92003c33983e906fa09aa278c66720ea3c8403781d31c12068a16bcec9042e003c33986670cca1a1434382d720ea37cc55d83e91fde0fc41bec1e30c210b5e3438685001e19cc4898efb04470a6c00f861b16e220b43aa8b67142e345c2e0893b11fa22cc1e283c30f85085e27882170d0e0b8c17682ef044619cc0078ec907d20b5c30d8cc912e20df4120895689af25d44ad88f70482249216bc673001e3b241f481e30cd20fc4308894f11d624b448c804705360b5c0d4883d03fa22ac59b873a85af19a4332858d0b160ebc0158f330c25088e10b82ed09e2088c483890b03e2243a111c21709e20b8c80186731e620bbc10480f30536003c33381e305ba1d843b18c3d105a25dc4678982842f19cc00784f105ae0d7c1118f7f1fde40444168b67042e17a44c6898916da1b5210bc2d709e21b0c34a800f0ce60d7c2dd81ef042d0b5e3618695001e19cc76485ab05ae0fa647f890b1206084c48242d78ce6003c36186951d9216ac11180550dc6078c135861112dd088e1f481ef0d861a54278800f0ce6199436585bb181a088c447800f03de16ec36184d68447078c1af81ef0b763cc43618619182e1ac416b882d0ec62d9c723859b0b3e261c38587ef030e088c27e470b81e6165226bc6670982135c7b946cb87d207bc3618ec9005601543718ec903de003c339866503c609ac308885b12e2253c475861b008e1c2c365859b18c2197c3e481a301de165452f876503522a142c781ff075e09d477883568d971994365470b83c619942cf86cb8fca1b840d181fd03fe06a413a858f06ae0ebc778461197ea1494772897b0e1623b2135cec90ce6199c1f8861b10d625c41be89571f0603cc02386cb098a1c4c13543f183c61ac441687630f662d9c2cd8c610b3e19740d3885b129e23ac2ca80ef0f910fa6278800f0ce60fa4485890f1206241460181f1119e241c4168ec90f66015447f87e70dc6237a1f4c6c30d2a003c27886730b56085c1afcb031e61085e3618c1909e21a542d5899f0ce63cc41e2800f042e186c62e897b06fa154c24880f3132a0b5430842178d86306427886950b56267c3398f31078a003c1f886690d6220b441587550f662d9c1f48a710e821e2400f81870dc61974430821709ba349c1af80f5061e049c6c843f18c8632544f28bb907b50a0e61e83f084cf0f141334035806a0a0a02bc057134920de02b8bd09047015c6834049806a015c024481d80ae3da204dc03500ae026a406c03500ae273a401c05710e90fbe02b83ee889b00d42264069806a015c034438d80ae00d41c647fd806a2fda3f5c057006a26f20d5c03500ae06aa3ecc0571005001602b80048063015c01a80308f9300d402b87d88c5b00d402b862c8f8f015c40e427d80ae00d413e471f806a015c38f47c380ae00d44ed4791806a015c6e6478f80ae1f0a3bcc0571089005e02b8016802b00d402b80148377015c0dd4773806a318a3a9c05715c11c6e02b87c88e1f015c5ee427b806a09ea381c035181d1c0602b80350e011bee02b80351b791bc601a8d488ddf00d402b8c8e8daf015c76f46d380ae3b6a368c03518fd1b2e02b80351b9d1b2601a805717e11aee01a8c848d03015c01a88368cdf00d445e462b80ae3612314c0571b61185e02b8d8e8bff00d466045cd806a3202271c057006a138a2a1c0570f8d0e2e01a80570715002e01a800a8a7b00d4369447f806a11fa26fc0350da112ce01a86ca895f00d402b89a2895700d402b86fa894f015c01a87fc887f00d402b86d6885700d402b86f080eb00d402b80748773015c4ff406380ae018a145c0570ddd098602b89ba84af015c59a419d80ae31d2093c0350d91023e02b89a6801f19cc00786690cce3244802808f1b8a420c09382570079049e339800f200a023c6e28c911f862d1c4a2408f824e023c33986671eee003c8028c91094e19a4332828b20ea09840ce8b8900ee105403881c71432328a130c669087e01c413182610e1e0b8c30b428b8ce6199c7bb800f200a324433481a3177a004c11c8f67051610fc038826321110a2e33986671eee003c5de80130472023c64884a70cd219940ce8b891bfe0a2c2e884151092274c50c80a8824f023c33986671eee003c8028c910cd219942558be3075e12845fe8753107a274c2e8862b1bfe068a047c673001e4014332808f09562f8c70d83af0e5e12843a9883d0771023e339800f024e02bc2d88b8d011e0b9c43d41278ce6003c80284af08560cb40938d1a895f19cc00790050cce3ddc6d2866500a22d7c43d8d1d20ea3fdc5898c2a87d32d9c3d987e7174a23ba128c6650b120ebc1d383b90b161afc33986690cce2fcc1f48f21098a) (q (ReplayFast.packedGroup 6 0x23b410f8b3903521ec455781e6810f246c4bb899903e22c22005c11d020a1b0c10b800f0ce6002c2f488f91206243c52c802d11be0bbc75b8f350daa2c22005c11d020a002c75f88f88017041410b8673001625d448182ed010e083c2d58c6d00a623ac10f80c50352195452281e6810f2664798400b820a002c4ad88ff0a2200b44738c6d015e16ac4cf400b8a4a0a6c08e800f020a19cc10b88050cca0f1422c8dd91e220dfc3d8855b155e002c4c3898d121e00ac2d5858b18da06a4503400b947e2a2c3db85250a2219547208087018e002c29e87990e462c3208ec217020a047414a805505e209ac3008673001e20142e081a70f6228fc1bc84f111fe243c52c8909139612dc1be890689e3085c082811d052a0154178826b0c0219cc00788050b82069c3d88a3f15161ee43b4837905ba23b447388f711e2144427884b706fb0e147b842dd83c603cc16e865f06f918061bc8217020a047414a805505e209ac0078673100a25ac4a788eb12ea240c288804703c625bc30881a903fa1cec5518a3f096e32ec1c286008b830de410b8105023a0a5402a82f104d6003c33988050c861704341c52518062544331c46511d91706339800f1842015417885c1120518460828673172624b22e0c1e30ce6253c4758047001e25ac42d862f020a0b8c10b85c10c3225bc30888210e7a185e0fe81ff0c27091413d46118ce6003c4b58511129e201433486650d361a7c2ec830f0b9e2b547f686019ee225b22e0c511020a085c33484fd10421a7c18781a3204203944d544fd83c6011c3d3873d16ce07f40ff8c61048a18b21bcc217020a047414a805505e209ac158800f0ce620141f483790c86078c308885b12d6253c4b888eb0a22186c02380910f4e1cf45b386551c8207fc2cf80c304ee185a048c7f51042342c34f809109eb053c061889286f319cc0078295042e041408e805505e20fa41bc83f192e20ec630d83f086f319cc0078295042e041408e805505e21b0c40281a70f6620b4171823d17260c646028f1b06ad0bc6371810485af1efc41084f50ef213ca14ac6650cd23b341358217020a0474171800f0ce620144cc8f31133e0d7c22c87b1154628fc0d18b93063206a466386650cd23b340078be715aa02e432a897684d7085c082811d027a097e10581a2827b085c0828673001e201402a86e304b1047617185e900ce2ca2082c217127a003c4a08105042e003c33986690b82249c49f813d129627f408e8913005a239419680eb1f9616a45698683061e22ac02782f11bfe067c14a411d820a085c3348665023a03ac7668b28823b1afc2d78379023905be2598256820b05bc47e893b0ce6085c0078805020a24fc23288e484b32404474895d08ca25320b7c1050ce6003c10b81ef05ae05bc12c4251872a27dc128857284b320142e4884f128224ec49e89430f621ed429283c5072a154c4ea8aa3147e1e344e58dd90ae615dc0f28d3f0a26094612681ba82df0b5c082800f042e19a43328ecd1282239449e89130a4a00b45a889fd1d122512082c105015e007c007867302dd041610b800f0ce6041417482230d7e1a542d18607001e19cc2e0893f127624f44fe89cb128508be25382568447007c30d8805127e250447e893b0a4a078c1e281c0820b003c3398105003e05be4a08121927e084c49d41058ce6003c10b8805020a244c49f894311fa24ec14d826a820b015410b86650b4604144f689ef0e5e162c49381830c0e085c334816f108204820b7c01d0ce619a43e9807d0fb63d7a082c2170cd220f40b78601020a274c5be830b124d05be2d186bf042e19942c4822304b23f640ea8481003a0ec2082c6bf00aa19cc307860303060754090810502de1522111c6bf0b462b3441e82170cd219942c483b1003a075412f89a8842f199c33282170446168c1178c0118ca16241b883a7154d08be128822f042e088c2d186bf001e19cc33486670cca3bec250860f098a05840ae854f0c8e11ec29d834703450bfe26b890e84a319cc00782231d9208bc10b86bf0d6e26640d1825105fe1ee427e89550b1b0a0c4b744fd9232246c049891485ff085c4cc81a304a208bc48f87690dc2085c4cc86bf0d6e088c764867305fe253c47388ff065f03cc3fc42ff842e26640d182510d7e1adc11185a30ce6199414188eb1206011c0f181fd03fe06a413a89f9194a27ba141c909048223c2128c22f042e088c2d1800f06620664397883d04a108be11182170cce199483a832e8447085c11182ff0cd20a0c171822f0596094c3348826845f199c83a82170d7e003c3398f0b065635b421d814d02fe0d24117853a89e3078c0078bf508ca23b4477852513a911961e281e301e62ce46db87b90cbe311217fc5b105ce2e32141c8fd1286085c08e822314c2003c16b828312750b5e339893e8507154c5fa83c516821f8c3bb8b3911c9099e14d826711ce23bc46f826b878a154c4f44267853603cc13385530cc61eec3b487b105ba1f9c0f188fe84cf241c1208952823f1afc2d7848316be3024232811e8447085c35f86730cce13041c2822312da24fc48c86b7133223ac48181e316ed088e10b8667098a02e435f8223015e1adc196894304ce24ea111c667098a02e4135849119f2088c48989430536154c14186628447199c2628cf9001e085c26080b904d6) (ReplayFast.packedGroup 6 0x79a179c00b152e3b1c59442ef8aba2dec11d8f930ba209c40f542ed8052009425e42e996c2283212dc2ff0735085e70c84b6829302640a4812c842b031404d41dd8aa60c4447e8171853606dc3dd87fc828b23c44aa84fd1211003e35988fe801b025c00781a30a0205c47f583f300161c6428081450d6a003407c90450bb2077410a895483bb1ad41f9800b12862adc0ee42159efe35120a2c1451279077630383f3001616ec5d74145936a258a007c0970d6a181c0058baf0d1e16a42da800f15e60bbc00f8943122623f435a81b703c60a6c56187dd155e3752007c097001e1ad4005868f175e16d417981710345025e0a281e1028a228c04b8969028a023407c848b03ba261c4878b29124a0a6c64a8c5283431ec43d98a3f105a1c7c25c413b82760c1a0a2c145121e08544a54145812e25a40ee81a113ce07bc7c281dd00160ba457981450d21068647b894b03420856176800b1ded06864ad81dd130e025c4b4800b121e14ac6e88924812f068404b81e18b5e096a0d0c95b03420d7440f41a183ba261c2a9835d11ee25d40d0890f042a11920d0c097016b16c412d409793220d7447b81dd130e21cc64a8553016a03e404b890f042e25d44678851105a07845b381a0842f07744a58097121e261c64a800b0936374410b41a19eda345c406823e812f252c05a82ed09ae025c0d044d78016304210bc9250aa62acc5b640b5931a077405a899f114640141cf838519221274005860b1f0902d60ee89870aa632541ae88f707ba025c80289e5070a085c4878a5b200a002c2ec8fb3016a28ec43d435d8016357c4a541dd929607742c5864306ba002c180890f09ae168c6af8dd1015d135e0058301121e07741ae876f18da135a2c5c08d00162f8c53641dd801609b400581dd0602252a0eec00b03ba37444a541dd86ba008447b895b121e011c64a858b12d224940ee80c50b1a03b40878713146a17041dd8a771dd517062c5896906ba008447b8925018a243c4ad80470b1a03b408785c10e2d1636005835d0042077464a84e509ce14841dd858d0b83243c64a8fe48b1b20bc358458b812e0d762d4835d1295160e2d4835c854f0a9c71b453d89661cc20b7c0bf018e05ba278c7c70cfd137626580b90cd6163c35581a9061e121216cc3ad05b22b3a1fbc66b09890ec606c84c4857707b40cf86250ba1066663480f981f2068a0bdc00b1abd03e60bd830f01f224140cc897707ee246c0db83b112fe0aec4bd85db141d0aee0bd830f07ee246c1d8897f01f224140cc89770c5e07e60db829b05762f8455785e70ff905ee4a0817b0d7e25e426e8693030a07e226ec97909e2137411c8a6889e325040bd86bf12f22c4c0bf81f983f20d6a26ec17b12821afc21081f984ea0fdc48d80f9120a0a6c0cc8977036e154c0f181f90e762a8c57887bb1442257c2438d7088433eac23d8481148e004a0bdc3b112fe06640bd43f792820f4e0058dd0876314044bc40f9833225dc1d886bf0d6a03e21d8c00b0d1e0bb44a0437f936a25e21bec37b06f906660cc86c312810de6005858283332504005819912f62a6c005819912f6168c34682ef11da282c48d8a7b120a25441208c7b12d506660058dd1001629ec317837918be06640d143798e862b4a0ccc91b001629ec48288ed0cee25440cc824112d634540ee83a706f106664a8897d001629ec1b7819905c6171c1bf8a0d034625f400582a50e7e25e21bfc8ed120a2014232896a86df002c62f4199923625444be800b14f624144768199048225aa0ccc92f12fa07744a888ed001629ec482804712360f8461181e3053606a41b780ed09ce11744bc800b0aba06643978a3906fb0f4c8174379947225e21aec00b14d90cc6152886885ff018c3c042f18aba2aea167c07709890a5606f8e151c060362141d073135909ae1d382ac84cf037c17281d1059d097e005826c84b7002c500421792b625d44f2874115ca33f2107c66b1dea03620e5c0dd02c507062b285d48367157c2b080d0834f06cc1888c9682f3070c418413d9c0e0c1a08fc1550a850476106869a820b12741d38a391b89021e0e58d8880cf20244d8866f095500be29e872280170414005800f805e068a005c673001e085c402811d001607bc043806700aa0bc417f813d053605e408f85110cc625aa0bcc94f12a2265c473413d9232245423288e0823f19cc007811d0016019c0f7805505e2085c04382ff016602bc0f18805023e23ac4738267078a0a0c2d181c10c320cc208fc1e303de19cc0078805023e253c2108a7903521cbc2c6411f805a11944a840b383c607bc4028c210d06216c4b5894f123223ac288829b018a011c1b784b901de1bbc3d140af83de0ec418b4067820a1b0c0338c6d015e0fdc5d340af820a019c75b818705de002c0f7811d0d86085c3348d7d16fa096c1ae80b30619019e043800b03c607bc08e8105042e003c339805100ce2b4c1af90031e6208240798b6516b1019e36185af0906019c5af811f02f2118c1a7854c810f002c0f7811d001e04143618673042e20144ae86f9122e04f414d8087189e014435087610ece1eec3bb855309ba25841dd8b5f15a5021e1778eb71e6a2d3a005c105042e002c12f8900801704740828673001e085c402800b12d625fc482891b05da17a44a883c5010e083c2d58c6d00a6))) (q (ReplayFast.packedGroup 6 0x33d2042cde9121101fe1478dec80fb1b142d3828f050a383202dc495011d010e010805b11fa010c317825f1286154c0fc83110899010e01082b100161a5c07581a3008625140cd855d00e6036453286a9147101ce11d8c4902862dca02dc0210d2e02d407589450b56066c2ae84a08087002c802849d020a386c74281408043003c49e401f82061952007c1a5095a002c007804300b6374400f802100e6002c0078dd100f9016e256808d01f2144405e8043001e069404286a5023a01fc18782e305ce20ec52a805a810b010c05e84ad011a03e4288848b034a20843d380850122250a03fc4ad011a03e4007807f0cda1a9418782cd01ca2a4c0d140bd817a01fc2ae800f00fa37bc4b740bd895a01fc04680f90916010c2ae8fef034a14941eb8d7880ff01fc048c3d3001d01fe25681eb00fa01fc41087a712860694021848b0a22021634b89cd133d01fe288800f008601fc03e800b0d4a047441d830f118629547218a0c80e7023449f80f90a220694039407f80fe01f40d28697095a0ba407c88050a2202144d0407f8086251a03ec00f034a12b40218379011a01f4010822280fb12b404680f90a22122c00781a500860de415888fd11ca24ec427907b128e011c27e809080cb00ac177405b8242251a021c00b04da002c00786bf15e6069402d866b017a3d4402180ff00fe14d47158eea8087003c35f80bd00ca016c336800b15e606946c3804300fa2afc2b3892701d308e418640438d7e010c23d8e2b0026129475440bd824a0196007800b17a5016e007800b17a6069400786bf00162fbc02d8481024a01943ea80bd0346045c7bf833b130102f6007800b0d7e2fbc10681170345019600784ad011a03e4288800b0d7e2fbc41086a5023a0c3c52a81a280b7077402d800f0d7e002c256808d01f214442458af317de069402180e9035a1764032405b801e1afc005868b095a023407c8af317de069430c863b0086016c0d680bd1059010e102807f0a6a15340b3804321250816585801283bb1afc00584ad011a03e4288807d03ba1864589811d103628d4358852115f628020eec00f00162f4c007800b0d7e2bcc0d2812503ba2834007800b1186249a0eec07d0102007407f83d509ce08dc4a24125801e069435f800b095a023407c851115e6250c49d83951e921e8c56085c8817b03e4288848b034a12b43ea87a70f66293425c84b716d204942b585e7017a030c39682a10f2106b6288848b095a388c41488210faa1e9c3d984b716d204941c78397072a02f4061868111fd03a6106895516422602032c5d11d42195a016c01308f614cc756401181d20812007c00b00221b0c62f80110d86002c55b800f002200b40d284ad1d46023412e85bb14dd003e17480f90a22122c0d2802d0022266400788210faa1e9c0d680650aa62cb447740658a22122c176891d122a238447c855700ca32ea0d6c51109161e9c17687d50e5a040414d82a1122a238447c89f700cb06d4316400f805a00440d2899905d203e4288848b0c5e388c352824f00ca003c423891d122a238447c85e5008e13d4387400f904a06b414d87070e0a1f443d189d9001e2b442718b6c835b218c080882308622eb2032c2e901f2388c352824f005a00440d289990c5e218441285530ab6218c4a988ef120e208c3168431085a2902008c00b00ca1afc00880650d7e18bc489802d034a12b4770808d128603e42a9848b0a22077434f893b10420e5415b4065922600b40d28697095a251c0d68021011a019440d8a3506be15ea0d6c4ad128e02340d28697095a03e4032851110421e9c3ab41458016115a016c00b028a0c044a281a5005a002c1368021028a0c0419980b3124d05160d2802d001609b4010833305d203e428881a301663fbc0d68527028a2084352869b123e093c18989890c2a3fe20a2c1a5005a0ccc00582e901f209b401081a301663fbc288848b028908fe2f08988835b14442459011105a05163d382ed028902ce005826d0aba00ac57c837d094900b6005826d05d203e401681ad016500b60058301201a00b20d6c2e9035902ce0d2800b120624fc3618c5f095a02cc1f841ad81f2069429281ad003e0c5a0d6c1a500aa03e428882ff0c3606b4109823f05e624ec0768b1085ff084c48a42f391d6084c47342e9895a02320d2c4ad034a07ae04680f8834b1a5c0d28583001609b425682f315a6278c2d484ed0a2200b427081eb124e1a6c2ec894505d228e20f5c00b0d2e12b40d285a904da2b4c2c182f30a22278c489848b1042206c3d3875505361c1c47285970aa2031436c402d92262394288802d127d07862d786bf09060cb42f48e8700a20eda0d2c1a3095a1a5c04681eb03c20bcc0d285e905fe400c12ec0f90a2212b4584825d10421a6c2ed896d005a23ba12ec51109161e9c3aa87b305da2da412e852511d6240c0db81e685ff05ec0d2c4ad03d6078404680f9128e144424581a510421e9c176893f1286149412e42f380162a5c59441eb9d8e1a5c17985e901d507a60f481eb04e226ca179c697095a0bcc04680f90a22122c17f820d20063dfc7a242ff8d2e12b41799003011a03e424582ff0daa0a6c25684cd011a03e4288848b001607c430d89430d8632a465380c51a1e0c3c6248a0d16d615442708af885ff0a6c00f88f31306242c0db85531506) (q (ReplayFast.packedGroup 6 0xd6c1478905036e032c65a811e833b059c09a897b022225fc36280a51236120c3bf8905036e06644058811154629c45578a8512f2032c3ef819d035a0d6c13a8dd6835b04444bf80a51236217c0c3817f11da004c0608443045d067636282870de60a147d54167826a25ec0b384811de224ba0b3c30f033a1764088816712fd0676187813512f604444bf86c501f225f4052891b10be194432b828f06920a1c482867b14ea202c4088809125e29c455789d9146a2b042a58ef10d3a148459d842312d606744bb81b70fbe376c24289c1145612d42a1419d90be16944a88281077a2b641e2865d092a06742ce4111856604d44bd86c5022104d64bc8135136a25fa09ac0a5123625e40cc880b14e22abc49789b3035a349c09a41ad828e0c4c34f869d104a054c2ec85db12be0b044bb80d9035a06a42ae873f0b1e2cfc3e0413592f207040cc880b102220245d88a35125e0adc2ec85db12ee15742e882390571022611c82330112004c2078df502690ae642f85e104c212bc221861f00261f3461742b794e21a6c30d820781f225f442f86b10fee098435d8d988383029448d81c1040e25fa018c0310091081e07c897d033211ac0f8861b12ee36642ec89790aba173c22a8435083e386c087895e8383070410382b3863e24ba103c6bd040e0d6c0c280710d5a17f44bc41c18c5e11ac0e0426d935a25e2103c43d0d59070613a80f912fa15c44bd41118bde1ab2052c0f912fa28dc136897b0d8a029430c892f0d621484088817f026318fc2a5412f851e0b7c1ab4111962625e2052c26d12f61b140e080f912fa0ac442f867b101620444098a710f1a2a740988207073a23b449780a508d6120c4a88125120a011c50f83ed077604bc2ec84210de605cc29f811101da13a4453412f8cf62044542880b14e22e0434e842f02aa1c3c12582b2814b03e44be81c10cf609b44bd880b14e2081c1ce892f054a23b47d585d917021a740528aef12ed02960aa8aa30562217c4fa81a904961c3c18a88790ed6197432f85570aaa1c74259812f01de421405242b3848e30e2103c30f1e161a7424085d91f5504c607c897d0cf620245608811150a09b44bd885f04ea0a3c482820712a204c4159896b056e23b41708237100a0a0477281aa856f03e44be8c3901e624bc0d48a9f054a0c64842413184da25ec143828d08f612040098f0b00e224bc0988a92856709b44bd82871676081c4a8828f120a09d407c897d0cf620445428ead11da078c64e42ab8bca0982103c26d12f60a1c14686c50906081c59d854d030a05fc038801312f2103c1e88468840f03e44be867b101209b44bd800911da120c1478905136220444ec880b0d8a217c4b582ab0ca216944bb820705b90aae136897b05561a4c4bc42ab830a37aa142c1850d2509b607c897d0382186c555867b101228d440889d903e225dc42f892f15c62414278826b83c609761b5870083830dfc4bf414d80de199c0a684c1086e070212dc0d914fe077211bc1871ada2e1c7858ae706c60152113c0f50c51088e0a8870e831b156c26f410f90162abc538829b0dee03e44be880b14e2209451f84ad10be089c0f2810f095e063465b838a821f2504113885f01f225f41118905101228d44058a71104a20444ec8bb10c42020c0fb865d05b6043c476822512f618543a98634844f217c07c897d101228d44d8880b14e2209440889d9147e30941b584ad094e12bc2158257031a1c443bd869b196e10c45e380f68447202451a880b14e2209440889d9147e12b40d381e306d612bc3a3818d044e32dc37f838a83e70e3c2b780350e0d045e33e880915221dec117410f8cfa204c54e880b155e0a6c06281e7164a043c0f98116840b0aac72841eb81b2130426283a901ae01c20eec0d9059d06ce5c28078835b09ac4eb41918a2a06420d2c3890ae5066e70d84c50982034c06e83af0ac20d2a000c0070002096a0c8c7bf10421fea0c6c18d0a2a144442b8260831b217c4af851904c1059e07c8a1d12f9045e28d8519155e28fc25d82bf057a220c0c88311017b0ae4145404992be2abc0f380f912fa257c0628a3f10be12ec05e80c5147e12e428d851914e22abc693828b0efa1cd4130872704ae012415e8d83031e12ca024c67d10262a740628aaf147e12e428d851909760acc3dd888303220e6c0de8175162900c6557885f12be03e44be80c5009225dc330848d091e1b3c15f816712f6045c1c8818d0062169c4824117947e03e44be81170cf906360d4838515de16420b3caaf12be031407c897d0cc20afc56e83110d9e123c246865d14e2217c33c86151022098414589d909be0634034859a822f2abc4af80c50d2e217c25d84bf0cc212342478add0a32146c15f830f0d320c444fe8031120a045c23a895f0a32146c42f825710222ec4401846d094d045e55780c501f225f415f81a910be01244bb83dd020e014c362828f0b4e2b3410e811708f60d6c03e817f1c1d01261ca867f101628fc02484ba824b12043c140499786146c33f880b10222a8c3c68048822f0a3c062892f155e28fc55186c5022e04944bb83950e8a12ec34c8adc824b0a3c36285a7058a196a090c18515f9045e0628a3f178625dc2d38aef0cb504160d98f3e81ff0a3457e407580ea1d4205ec29b06c902d62d283ad0906057c20140919dda) (ReplayFast.packedGroup 6 0xb6e284803083af143401840d593222dfc0a1405780e203547f4883303ad002e00580568587002c1e342c18016140a15cc00b1d3d098e00589ae84bf002c7e2425980162de20fcc00b05f5078600586c683bb002c48641a3801621ba0bdc00b129105a600582f682cb002c17a415b80160be20a2c00b131d050e00589928277002c4ac4135801625ca084c00b12cd038e00589228167002c47a40af801619d2054c00b0b7d028e00585b68143002c4c24097801616f2046c0a309f1022620384f880e716cc0278e1080cb002c4b989591246038c4c24043870a394a01ec2ad027500ae2e880890b9d00860ef8204801f002c4c5400d85862f12005c1a30056002c00680430d862adc032802b056200840078409006200f401089b9001600340158043053600f401080731efe1cb4382882d13b202343f08322811b1a5c1af901080e700c4005800d0056010c0078a6d00ca1b0c158803d0042168c3a183e916aa02ba032c02b001a05ec021402b804200ac1e9891e807b00844a28073007a1b040324073804200f430382b880cb00f45f48ca7103d00f601e8697001900f601e8021012e30c40108988807b003c01e849b199d00f624d800b1d0a126c01e9067098900f624d800b13e2139c2318cd307a900ae0108944801f00ac007800c8057258c010c073001a003c01e800b005600845db8065090e24f4006800f001605ec73b834104b10086015803d001a003c039808d0042097c569817b01420ccc059402b80e600ac2ae800d001e00f41058d95058101ce006800f007a01cc105802080e70034007803d127a00340078501007a2d3c35f896103e22404771885707a6078448b836f0c9a25340fc88e906260c440238109168a1ce44fd84e31c8d00f601e80d9107e1274624815b0032059409a800b0e32151c2a486c300e6381c21e84351a7501ce41f8c4902b601ca01ec00b19fe050c01e80a915f100f60a1800b1636158c181803d0baa0dd467b814300162c6c1818563007a17541ba82a505c6131a01ec00b16360a9401e84c502d2393201ec03d0287002c0a182db028a170c184826309820e8c82641458016050c16d8b1b028a0b9c26383a303ba01c2173c00b02860b6c0a28b1b054a0b8e726800b163605a60058d5f001a0a940218912828b002c0a182db16360a942b184c502c203740ae83090472172c16e8013205e002c0b48a6d02890b76233845b0a8d0b6e1568b7515f1077633682ad06ea40620b5c233060a0c2433682ad203226dc1bd816a807b01ac01e414382860ab44d980d903ba0b3e4cd84c083bb0b6c005871905ba17140ee8143054a025c167802b1e310b3e3368c2b01ba05120eec143055a0a944d980d91d82002c53686c31abe13042628e4d1136266c3228ca48287002c4d982dd0466036458d8a650e7e0b8c18381dd098203e470e82cf02860b9c3618f4e85cf002c1a2834d0d1d0b8e00589b314ca2c6c054c0a907ed0b764d9800b05b60b7458d80a906190b764d980d90cda0ab42eb837509810b6e4d983b0859f002c38c40739f7601ca162c0d9154d08162b282048583010c48b42b9812e003c4b142b7804a009c16042b3834624da03ec07d1e450a66264851f075e161c22942858aca397a052c629053e0292140c6390afe4262136c65d0ade294a103c55f0c1107ae4ce81c18b2a13620dbc29f09bd06b62cd859f0ab20f2a0cec65f0b2a066607786ee82cf0c6415282d1059a0b7c0eb4135989220fc0b6815b003100c60188940821f129c42c86fa80db01b406e84cb0c7a0eca07cc0d918aa07aa065c0d918aa077203ec63d01a500c607c897d00fa3fcc01840a5892a1eea024c5e1088d00c6065819d12fe25ec09a85e30bc200c4065897b01f225f403e8619014a246c42f867b155629d4408880906262ec44ec8a3504c2095c3a686bb094e18d41b581e304f100c60b3819d12fe04d40188187019625ec2ed897712f2157449785e10bc6217c02484ad0a86151c70d8147021e01bc21a8f211a760362087d06514f901264af819d033225fc052810f123500c607c897d014a246c065897b12f2176c4bb855d125e17842f1885f11da00c41878ef1035a06dc4af867d1742202c3308048836f12b41d785430b1e06a44ee80c0835b03e453a897c806303e44be80a51236032c4bd89790bb625dc49785e10bc6217c47681ad12be0f8433e880b147e29c45578049006220942468add00c61a643c0839b097d06b607c897d014a246c4ee855d189203640d681b7074e29f415682330ad906de2c784c9035202e467c82bf05320c1a0d6c0d900da0ebc2648e4d19f202ae0558306833b1af4351816781f225f433c85d9026a25fc0b3818504d9059e2ec813512fe1af4065897b00fa18644088bb11162152a09ac0cb12f601f430c80a5123603e44be8b810cf6202c408880914e22ec451a8d270d3a0c4c10340cb819625e2098c28f0f59032e362807d0c3203e44be8b1302fe2aac2908131125d01f6052813512f6059c065807d12f217b42ae892f189229a42e7883d01120c1c156899b0b1d044624185a50ca1032e4bc80a5123604d44bd8977033224bc4088a8502ce1b140658a690472108413a828f120a06dc6eb40cb814a246c09a897b022225fc0ce89510332202c53881670fbe2a8c362885f0bb21a4c34e869b030a))))) (q (q (q (ReplayFast.packedGroup 6 0x2441628cf50aba3bb419483ab052e006441f40918aba17d42d68bff0121070623e83ab066d03f62ae85f50ba20dec07e8cf481170a6c2c287cf0ab6137c07a81c0803b05ec4a1801d127a2514045867b102227644058947124e0a64245855306da2b0a045c92702f6251400e893d128624fc33c8809146a41ec6bc83250116244a19bc31f088105862678160864b0c94152833702720c1a122c24502f50e7e5518a3f0f7627844fb436188de10cc31b4245924e251449d8245058a007449e8679101228d41b086b10a4e122c2fa881113b2202c557884f09560fcc1cf838514a602fc56f8912873f15742fa801d127a20d42c481a90152074457a891286c300741b042459286007449e8947072a19e44048a35102227645d8880b147e2a8c427907b0d622e941cf835d0916149c83484a704ae1f64319824519690e7e214870086c315742fa86190b9e3fb441a8cf503520d821b9c341061a09541af831f027201c21b0c30f15be325c664435d8916322a193c23b00790b162ae85f507a61aac1f4831f1dd90a661a0830d04aa0d7c18f81391dda0cda128c65f05360a8443c82508507144c3d2425586820c34171421f862e0e9a05dc0bb01de04320dbc96f176a25520cdc29d036d05861b080a4829b158c20985ce81f30c7c018803b882204fc589401d82f600ec00e8945124e03e416780d91826149451b8f4a81f32a641418eee807700ec0bd407d9a3a38742ea406d868201f201dc01d128a01b449385f519ea00ec0b08eed075e03e2036c67b101228d44a2801d00da249a03ec2cf1a3e0b8a036c06d0c7a0cdc4d68eed033601f42928f4b058901f619b8eed182601f411d814d19fd066e18f841f1a76034a0b0c4c103360ebc2c08eee803b00740bd40f989ba244a00ec03b0cf6202410f8a35128a007449380f9098a3c8c06c85251e9503e667c825502c20c9c73e80f884ab0cdc407806b01f1087e00e803b059e1304262839f19f2249c14c8169855a0c1a00ec01d01473ba4493401d82f60d744a2842309362f94260801d19ea15742fa8e1b075e058403882550baa2a841b1401d817200ec33d8809146a007418784011225007601d849b09820e1402981690d2e0cdc3558dc3003a0dcc2be88170cd2028c10f89130af6148479484e9183e2ad2211c35d0cfa202451a83b3927e14942bd435d807625141ae83b319e90d7601d835d07670a64493435d928a0cdc49382cf1a3e0eca14cc4231dd907e60c781ba807700ec192892680770d740fc803b01be0b440d4829902f61aac26585d9070a0ec61d8894283f307e44a243b1945215e21aec94519ea1aac21b81f9866e03840fc83b085bb0d7416e443781be385421b84ca887b096c038443786ee370a0fcc01d170a0cdc07082d1059a070c0fc442f9636182c168442d830e35b2214c5530c3a288a211c2cf083e33e401884370981107e16784c484370cec171415788f630b44f5815708be152a10cc219043616cc029441d970a3be403b441b8cda15942b189c6882f0c7c2ea4415805626aa208c139081a30b40a0440d8646158c2e744098dea1082201c31f205d0fde3d3872d10ba12f21f9cc6107e6156426f43f398c21f242cc43f18d761ac2144c289063608cc4ef43ed8aba061c1e983ed06361f121f6c18707d20c7c77880cf00e10fa682e8d3b00260c5c1a482e287a70cec69d83d287c341842cf43d79de200f21e6c5cf03120c7c038401187ae0042123c5730af2155c12581ba819f04e44078163062e033c07dc3230061013e123869c8023013c1e680fb0252004c00881610ffd04ce099835e81f703ec1e643d7809e16b423b8c4b0a8d04de09b831685b7084c1a2833b05b50f562928491078a10a216dc2db02720aca1e9c31707a30cec16ec34505c50a4e2a3829308aa0b742e940dd9e4203745f243c786360c7479043bd80ea09e21dbc31f05c5004672d8010876704e40184229859e334a073c07720ea039c1148f208753137c3cf43a782820d7a1cec6c508f611842228f9c82631b14098439782b60d621c6c483173d09c62d386c5051e05fc5668afc843b1b1403f85a7051e2f640298ac704e20872184c2cd05a207440fc426f8b4e196c563865304de0c2418281390cda2c7417d438b8ac22faa1bfc55f074e16221becaad054d0d2e2af867086670d2c199801285b3318438140b5816a00cc30782d886f716242c785ad10790de6319842d0c690dd60c1854686df24fc76e893c834314940d04003853a000a046c66101190d9e32f888283570f140d54335891627ca015c28500550a6619a829886cb13b429d401989da00621b1c4ed083d00c6285803086bf141c0184141828200c21aec417006104ce0998030827304e4018413f827e00c21a6c41100610d2e29c8030869314c401843458a5e00c21a0c52d00610cee20d8030866714dc018432d881a00c2191c41d00610c7e20a8030862f12a4018430d894600c2167c49d0061068624881a0856f0adc3c74005893e0b3a001c00300090c0e6f3838c860314442254057970a015a17fc4c301c50abe157814285f7169c228416f804a05ba089c4310225017602e880c85f300a43c841bb804e06ea17bc0290ee50bd62668f6a846f0b8411b42f3804e20da177c24d06cd0ba62fc864881cf158407342e78dba068a171c5050061) (q (ReplayFast.packedGroup 6 0xbfc81b83bb0c32164c7788181148619940c48b1908750ade33d8913101623e442382b70356245215bc911108e0adc24887bb05fe0a8c1508628856f1b14167801d1be237ac1a28bcf00250abe36282c4810b005c48f820d0109005e00c85530cf60abc4058aa3155e00644929029144210c44398016853f0fc431a42778bc214545c042638da21eea00bc29b002d080600c894a822b045432541db807a004a0c0c6c521422cea099c349026501a60c2818080c30554034876d0f7a1474030831480bb011c02e418d9662176c33d880b14e21a740aa86890a2a1c3c33d8811150a2ec44058aa3049609dc2bc863704020f8c5fd414982aa15d443c824b0a850336143801280bb204c54e826105161c9c38481750199009e01380a1021201740a281490fe620ac00c81430bb6038c0d1829b086601a40c688210faa1e9c0ed82610606123c02c41db862206e46c9418d8fbe18541304069895e01a40fb8d5a8293006401380a1028601740a2810901c6068c53886150bb61a6c4128aa307322abc51f829f06ce0b9a07ec48b031903de10a880a804f076c00c805d01ee19ec013880b102220244318987130629c45d889d9146a2094693861518ba0984358862b0d76167c31a81e31ac1009e01380190cf6202c5518ab1101228d440889d9192a3d5c1ed86b10aa6113c14c40f78032017480140c78362002a013c67d101628fc5578a710fbe031c551802701f9031e32f865d0aae155402c814880bb0174050810901c6098c09d82c1053600642a98143034618bc15b848f091a031c07b81b109be0cfc0dc82f90a320a2a19fc3130a361eaa07bcc8313ed031e00c862f0346050c15b8489091a123c2588e0b018a031c2f385e504c205bc3868adb03ca1d8407b8c24856f154c1cf8339067e1c1c3c98d570f161f7428c87d10bce02fc44489f703620ada131c05d0212038c050826306860f2217cc48f0b9a0be412b84bf0fae32ba1e4c01901c6050c1e480190286038c21983ef02f510ce189851b018e343a1f7c6c507de122c214c3411be10fbe00c85530286068c3dd87070fba20ac3e88083195e08ba1e4c5e707370c440dc8a0e86870a6c071433f8626146c0638d8a84c7006409a84890aa6050c0d183c9094e0a6c131870710421f443ef8825195e095a14fcaa3147e29c456d87bb0fbe209414f82f9067e12ea15bc06304ae1e84259847307120efc1f2405d80ba076e48b86cd03b62582116ca710fbe089637587ea83b700644b48857031719e44058811101229c44ec8a350fbe020c0ed86610fd6030e1898ce314e9017600c862f018608b44318987068601740c588ef08020d0416b8942831700644c389530cf2202c4988aaf147e270c43180c5066a0d04186829d031608947bf835f007704e4349803a83170064062898710c62b7418882570b9a062c1f78980853b14641c88800844b19e44058aaf147e270c7208b271b2e26741c3829d053e066c259828b06220adc50e405d92a625b44a18489079219e4405881113b20f140c9805d11de089443186790356241a02ec679091220245608fd71b2e0e1c02e4343818608b41a1896d0032261c431862f0736041c20083412036250a1cdc019130e19e44058a3f11de031432a830d0682120c6f8854706be1b1478b434380320f744c38863091219e44e1880b147e29c455785850ab2156c3bd889700c605bc3c0839b097508b6061822d0685108e30c8faa868700642a988730cf6202c408880915b6276451a808305361eec2ff84ae81fb19fc4058adb01f908b633d880b15462ac411642c5890637c42a78bcf167508b633c880b15b6154c07ec679101629c43ef8aa3138632bc12b85cd133a0a7c17c822d1455030e00c862f124a211c48e82c501fa19e440580c3020e026c1a0891305af1b146a940c38032245443089250cf220444ec8889101628fc48e8395068638b4126884711c21fac28d80c31785094633c880b15462eac3dd8aff04a103f600c891d058a249433d86db01fa108c288848b0032211c492891309a20b5a211c3412036244a07ec019124a19ec48e82c5123e03f448981778d8a2064147877f0bb21a4c589817709a503f633d881113b2202c551848310c22474489805105fe40dc36283bb0c320fec1c28d3d0bb2195c14380fc8803100433c41f9945634f412681f8858b0064492884712320b1433c83c9101628fc538902b0fd6179c40385fa883f1dec306822e882319f414b84018136202a1f7c2e30646087a0c0c31d06b504a6009817f06b102f6245867f164e202c289850f155e079c591824b017902167bf808481b70b840c080db02510e9e1868333027d086e30d8a66827f086c1af813f00250db618682e306be117480a4337983a02da194c2ad14050c9625584af09be098428789c885cf12ec1f780bf0de10b1648b84891231006600c86bd08f22fe2017ca3f058a2724017426d88fe12ba0cac1e5032906363e7818d0f7505260b7826d057d02262458a3f096e0e3c25c8a0506ba1edc3dd82e70e421e5c0a4808885cf198437e8034858b122c51f87b7097205246b442998da60db2013c029004a009c7098846852f0b9c42342459516216a051c48b0a263a7200cc0a3003103f659d8df0812318640888954803b04fc1a4835e8033249c00e8245128a17d456f80fd182e) (ReplayFast.packedGroup 6 0xf1c1ab42fb859e11ec1a2844505c6183c196839c85771b1405a82cf0c5e03ec2f683d10576354c70d84c5069213ac06942bb8cfa2044404878d146a24a449688fb11c621c41e280148267000c099893304df0a3c09886c51de209bc034860e8267169c09882cf0aba09cc09982fa84e717b406640f78a22122c33e80f7164901b6186803b04e60c7477883cd063e18940364273861a09cc0b482870665026e288848b164e026a139c30d007605a4407833305761894139433b8cfa202c5388825155e161444b811683b728fc2888b2f0135072e01d883f0ba2173c1e6840d04720cec18e81da82d300ec0eb832302d1047e2f6855d023e1ac20d8c0af01a905c60d58928823f3d2c30c8189005607541038c37055a0c7418340b786ce02da06ac5a70bda03541bf82ac81ab169c2f6873f07160362001c017000605ea063c187085a3bc40388b571eba072a032c4831bd63edc01b8df1030a01441b284630d2622bc08f40278102188c2104003802e003c00b800304be005c09a80a10286009c2a980c7056603ec292849100ca145434d8b07104210946d04065802e04d401380a101c6031c15980fb0922154c0328a3d03b9019600b8135004e028407180c7056603ec29281430736068c0328693028e0352063c0170142154c317813501c6050c2ec85e7018e1494248806502e20772032c0171032019208fc6c51be2120c6f58fb7006e30540c28b1300a22d2c7ce40c7802e009c07d82b28007005c12f8003002e038c04680a102860e6c2a9829b023e1a6c6e388211036126424b87d516ce28d42ba8083018d047e0a181a30a2a145c06a40c18d8a10b46a98ef10301000e0138017028602842ed8145011a17942f380e3034612b42a9829b023e208440d875516ce1cb451a80830932125c253800b04ae06c40608002823f02840a181a30dd6035612b829b0aa60f8c08f87dd01a90f8e38287bb13b203564158083094d006600c80d487b7006427f43c980323252104c01904110e7e00c8a0681d7006407542c380320b0a1c9c019133d0e2600c88da866b006419a4367803221221a1c01913cd0cfe00c900a8607006479842ff8032331a17cc019169d0bbe00c8c3284bf006412f42e78032414215bc01910e5078600c81e0828700640a142ab80322492148c01911ed09a600c896884c700644c842258032256a0c8c01912e9062e00c898682ef00644874101803224e204cc5e70555005e00b891d0132009c4a1898318ba19ec4048a350d6214844c08931020225b446782cf00b5040600c898318ba261c33d8809146a1ac42908981101624c45388d270936016c13b86eb0d123f8a02dc09f00b604fa04fc2cf05c5026600b8943002e260433d880b0032005c4c3818b013225b4248852510c619ec55588090c422b04049895302ee241c080806780ce1eea04cc017130200640c586c5002e261c48e88630cf6202c40888090db629c455789d9146a26c437589311af60b144a98225020212bc2558733045a12643dd88971fc614540c8869b0132027c15f85951cea0bba116c6af07e5089636282c512a6069433d8811150a2aac30c819504ea0a1c1478b3b120e354c0f18c9d11dd0656362822c8317005c0138931130203ee16780fa811b1b1404640fb81f200ec778830701f60ab208fc29b0aa60a2c1dc86d10e9206c40ca40f98be203e2086c03b060d01b619981d6802f00640368017056e400a02dc23906460c7c1568290802f01b401380170cf6202c5518ab100b60b3c493894501d3007401d835f00620d141918013055a03a202dc67b101228d440889d90aa6020c4058aa314e206e41128912802f047c00b86c500da009c33d880b15462ac4086808d0316154c33d880b101228d440889d901061e3404e81770c5e245448c83c5145e129c3cd847307ca0e2402d8268821b154c33d880b154629c40dc8809146a20444ec8083044a0432116cfab0842120411c8ef114d1043633d8809146a154c40889d90106204c54e8ac102ee202c48a89110126058448c8c1311c204343f541b98bce1a741258574821b069436281470a2e29d41878151029e060408680ed09ca13a4332845d203210ea0d2c693030a0c740c0864682c31b1403f842d1de1047e036820d1efe009c2568b810cf6202c4088809154629c44ec8a35156227d443c869d0496047c041822d123d02361a08d531be20db2036c019124a005c013894b0032154c33d8809146a20444ec86590106202c4398161099a01b464a8aab0956098c380406d80320abc4ad806d0c5e154c33d8809146a20444ec808310162abc551808d13ea15dc4368431003221cc21f84ab0fda066c17f408d803218bc3db8aa30aa621cc0d8842b0956069439186d100be0e4c43c87bb011a109c2b941a5803206e40d88aa30aa621cc21f84ab0fda1b442f587bb034a066a0b0c0190aa619ec40889d90cb2202c439897505ce264464a8ac902c22aaa173c01912ea154c33d8809146a20444ec80830f1a07bc31782e713ca256c1ed82f9021d0bfe76c85ea85f32b0435784da85cf1dfc7db8b1284c70a6c6308262810b025c0664017802e0adc04240cd8d8a2c4c328865308f6033215bc67b10162a8c558818b8aa6062a042c019010a009c80188610cf6244415b89191826244c013881113b2218436282c5012e))) (q (ReplayFast.packedGroup 6 0x9c40ea402d89161b140d1855d0bda01a4589844302ae173c20c809505361bba015c00f057a15742f686e70059001600180f7003e0af4002800e803f01b400f802b007a24fc3d7893a807b007c03680031226080431780b5007900ae00f89130056007c03682010c5e00f633d880b109e01ca015c01f12260204047801f00da18bc015820102ca19ec4048a351af619ec40489b110222a1402a893b11fa069c0f1827b184a32740768b1711c900ae047801f01ee01b4001803d00560802047c01f1226000c05a84830102007c0368535071224f42458b2711ca05f42a34081803e244c00f80f700da000c100862f011e19ec4058813153a0204011809b127902064a28005893617b45898081050a2f94790800501ad023e3178107011e24f44278400811f126c06e894501031574589818880e7065449e402b8936000c2d3884f11ca24ec33e829b10162044404881301861f3c4ec8a3513622a746bd84ab08561cac0ba80bb07e6023c1168619184a251436f80ed0aba17b406a802b06fe19a405b403d8936057200fc0f700da000c00f82ab00e624643d7803d122901ce15e82ab0006023448a867b101629c442380730222245c470848b0d4a388c3f88aff0dad007e07b806d0c5e0244040815b003e19f440588091582031c07f809310a6076c4a640ff90b606544ae40c7800609c433e8809158228d402a8025036209c40bf86c5023e0454599402582fe1b1421680ff018d007e03680910102056c07b8131003e041c0ad867d004a18bc208829712ba25340d58900826301b4048808101ee000c09080030cfa202451a8ac1026206c64b78525036d04c62ae85ed1626047c03485cf0a42103c1ce41218d8a04c40d8828f1de20484098860f00e2073c10e41fb8d8a05840c3842d00aa3bc406386f30c060a34204801281030af404041d5822a152a0caca3f042a195208ac17f0d8a120477883968103024407b806d000615a40ca82b7044a0754134848b0cfe202c4098a3f155e2a740518081052203146cb8387022a05dc0fd8cf302ea09bc0cd8728822b169c08a4081805a1964040806883ab133460983c703aa19620cac09101ee01b40398111003f19f44098a9d00462044542880b00060094362862f003e01a42f68027013609d44a689011dc63274474406996261b14009828700d2183c0ca401f8cfa202c51f801f12c504463628187005a0a1c3ce40258c5e082c288848b0cfa2c944058025042901ce0018111099a304c1e386c51aee3c8c009828707ea01ca0eac6c50aba17b40c0827316261b9c2a2864f084104462668c13078e058470d83291e450246362806d0006120c2d280b5012202340c885250cb217b408886190cfe202c4048a3f1a5a0eec1fc8385006e0b9a048c00301ee01b401ec0910206000c138817f0b4a1b1417b867d101629c43528e23061e17641ad8111051a2fcc624803d03aa0e842c842f7816a1b144ae89630a4a17b45cc8110812302342d28273016a0f7436289630cfa202c4048a71146a388c2ec809115d103de07b82b2857b14d40bf8a8e81ef249c07b8910820705fc3628483141103de08180f700d909be33f8813153a202c55780c51b2e2dbc15e8391049609841dc87270e6e05d40fd81bc81ef18bc08080f702fe1b1400180b5109a04da081c1030565072e139800e822b09cc32c410380da040c08a813682b706443d78224826f24b43d78928822b249c488810100da18bc08a80f7909603dc49541158d8a000c24d84c11c3635dc1d783631266004c2ae85ed20b9040e49380030b4a09cc499408d89061b146f58545030a2cec3078287071901fe36281311de201fa039c15b06ad01b6036817b00da04540018133001d01b608a800300da244c099891e80db01b44a28003022a01b4078808d040224f403981030bda0f4c2ae86e700260d2401d85a7026e0d7a039c93d00e6040e33e880b14e2209451f8245101224fc47e81a7083d01ce2d285ed07a601cc33e880b147e24fc47284d5150d01ce241807281e300ec1a0830d06bd01b60018115026609bc046806d01e2258c33e880b147e09144848955035625ba078c115000604cc32c8003022a04cc137803700a2023403685a509060f744b186c50ad2293c51f8aaf0cfa20444048813020627645608a9d121233cc4b788f109121dec54383850e2a0ff407883bb05ee22dc68b85210122111430741338aba17b401d81cb107e2c4c18b801c80db0454046800301f604cc03682d704de196433e880b102629c45578a9d104a008c081829b057a0c44484895511e20a740fd82610e4e05d216bc34105ad04ce4b1806d8aba17b403641158566023408a81010266244215dc6c50b4a120c139817f0692152a099cf9f109624b419d892a822b249c499808d000603ec36281150b4e17b42ae830d06820f44171835f1fda163c41e85d10c4a18ec35c41158bda15746668bcc81f71b14214408d811a000c15d894501f60b3c00e855d0bda2c4c057840d15f103ee05a82cf17ca0d0417d80fb05c604cc06e845d06e2045427442fb86820db20aecc0102ba2a0215dc08d124d05762d3838a8267183c0ae864681f70d041678a8106d9023600180fb011a0aca07dc0fb04de0bea046c08d000604cc17d82bb12650bee362808d059e007417d8013050e02bc7428a8102b6) (q (ReplayFast.packedGroup 6 0x5c027800300020f2403481911556149402d40698002000c1e48017009e098c15582b70cf60a6c4058811147e2abc4ec8c6100da09a402d87cf0d12028c1368325017e2bd41258ce080b701fc32c404f8002040201ac24904f218d2000c001000601a4423867b1992202c4088a710f6e2ec44ec803504ee1a2463084af09561b443ca8041000e09845b685170ab229d4203814b09f1001e33d8809146a129c3cd874b095e1e54255881113b2318436882771762202c3db806b04f2145c31a8a7508e2052c1f984f9000e101a020c5e3009e18ca01ac0690002000c6648aab0cf6202456089b110222764423804100b614a468b8c61095e12ac23f8035092a03d40f5405b955619ec4048a351022276402d826b11f1016e33d880b14e2247c555852112320c3402d89170c2a202451a881113b22ec4423801703de01fc470870103ee020c124865d15fe0092047c32318cd01a60348001011e19ec4058a710dd609dc6938809146a233c344885b045d023e04780010cf6202451a881113b2202c5578a7100d2010400b85690c361ac4290829b142e026c04a87c70122257204dc2cf00b6334c00f40959a4e24044218903104a185468b8094811f023c000409587720a2c39b819b1dba156c0b781bd057d023e0f7867b101629c46938809146a20445d88aaf0c360a6c1a98a17004a178430a8b81103a18c2034c0690002022e33d880b14e21bac6938aaf04ee1a2414d8a17045d020633d880b14e2349c4048a3510222ec4557808080d3010400b800100d219ec4048a3510222764266861b15560244047808b00cd024630d8aab0cf6202c5388d27101228d440889d917622abc30a88250536285c380815900d5023e771825c81170d04186805b01ba222c54081c90aa23922034c0010082005c0f7867b101629c46938809146a20445d88aaf00d2019c1058615104a020614d8a1700d501a60f78d2705d601fc034886712c60d4c30a806a8093349c30a882504c1010648880010092010433d884b11f624b430d87c68083012400b8001008219ec13b880b102220248188a7113b226c456087cf0186349c425892d04fa0a2c24889290116057c495404183de0004818867b0082030c4058811101229c45d88a351a4e212c438806b0c360ef41bc40498002012433d880b101229c451a8d2710960204375827704c235ec25740818cf623ec4048a3510222764266861b04d62aaa024c00103de0124818867b04ee030c4058811101229c45d88a351a4e212c035c61b004901260f784cd0002010681880030cf6030c4058811101229c45d88a351a4e212c11e861b0e020124012400180062484000867b121620244d8804111e601ac197897080e700741e8801280d7000c02088f31242000433d8809136228d440889d910162abc485886b00d625940628cf30536078c612836b095e03bc2ff86ee80d71334001804111e62484000867b101226c451a881113b22a14485880b002e21ac033829b03c6069c3e78c2501de35ec37784ab04f619743c28c9d2049019e24d8cd305f501060018921000224d4435804112e2019c4b28fa50675019e0018971124219ec4048ac11016005c485886b009a148c248829b00cd01361678a81015e3a12020c10700062484000867b101226c451a881113b2202c557890b002e24d443584cd03c6069c1a98c2501da01044b28195068213a41b583bb085612bc2ce871104c2197468985191649010624d80dd078e262401ec06b046617e45cb816a800307bc001893500e602041058003124221ac33e880b14e220944798809146a20444ec8aaf002e15a414d803d00020a74020822e800319f44058aaf03ce202451a829b14e220940628813153a20444ec804d15b2188422780010cba123c24685a103ca14f40de40018cfa202c5388825018a28fc59384bb0f7614640008126808318840418c610cba15640208519164d013621584ab0e561ba40ba804c8103000c03988f30cfa20245608017010225c41088003126a0b3c66989571312016c29087e68103000c03988f3124219f44058813153a202451a881113b21edc5578a71002e21ac0af829b12ae1b3c01e82fb1af610ac25584af0e461cac13081750a2a02ec5c0822d025a109c27b40738006248433e880b126a005c4358073041606544c4807f85d6061c1f68dbf063a033a008c2eb030e0042039c107000619f449a8809146a20443c6801703de057c4ab806d12e221c47c1810e80db0bac0c3849b01ba0f1c3e24069861a0d040c380dd003a151c171827f08aa004a020c3b905161cdc0de875f09bd00f6188869d049a295a017c30d076d00b63c281ac804b09843a9829e803f219c4b7895500822422002c3cf09dd000e00f817b003e038c0d1814301ee01b40018005026a1494248802502121444016813b078a116443f87b10f6a0e1c4ec8193005d00b60a181090a2204d429286c501c6169401680b3165e003c3d185ed04e61dd440c817f1ad204ac01e402d8d8a406c0c3807f005a05b4007803d8b4a17b441f8a110b220eac1d083d6805b16940e5402b95da1ac2012c06d003e001407b8003016a04ec09a802501661244090846503b9009605a816103f6015401240058d8a007c071814301ee01b40018005021200ac05980c50caa1e8c007855d0bda1b9c0168b3b02fe) (ReplayFast.packedGroup 6 0x24d430d8b9c802b00043178119002a23ea008c84b0cf6202c51f8a71009e24ac00885110d4a388c245824f009a10c45d440118002005c33d8809146a20444ec878d1762133403a89350c361ac4499801112521c040fb836b078634cc31a81df11f6011413a8bca8023000426680111e1600e4380815911f501d6000867b101228d440889d9150a18bc08c80fb11f624a416b88e300db011c0f18d2306d601d2027c0010cf6202451a884b002e126c83a8f21048601b46bd804f00fe24d430d8007126607bc05482f080ff0004037832b03a6183c1468933040e18145c280771fd1013e027800080db019c00082e10529016e30d8040809f0eb41c08932802f249c0808931009e005c2a9867b10162a8c51f8a71156206e44968f9f00b624aa027c001002e013c33d880915820f6c49682370a4a2e54471404f859e19ec40888091026276454e80011c2a005c1ed892d11c6013c6f584c502e63702027c92d158224a41da86af0fcd00f60658000802f0404493893103e219ec4058811013a1e344ec80031546154c53881b9156228fc00b83db12562054026803d17021a7428d870e809b000c35282230ca900f600080030bb2154c01e8929072a38b416b88e3009223ec128828f024a108c16c4049835e21541d48770807b0abc10640338bb208345898656802f040449380170cf6000401e8809146a2044542880b15460f6c47d8931006618bc11b8d7b03c633b408188e304f63274494403d8002202c551849b099a0d0479184c1070a0cf404f802f1a3a0d7c83b80cb184e3ea40e382310aca3372019c001093641d41ed86c512661a4c06682c5012d005e00b8100804300040e681c30879005e24d800107b624c449382370982000433d880b15460a3c16f8553070a34f42bb85d9041a06a440c82191a3a077c0cf83ff1ead000e1588001800205ec0008003006600f400b8021109e41ec49e80490cf60a6c3e3877b08660202024c001127a013c0484017800200f40198017000607844a3907b1556022c2908229032e027a01ec001040100ce000891280430004001894680370c6c376400b81b22a02000c0030002051407181a30286097c30d80210212002c09a84890036233c29285111056003c01582c30f6e15742ec85e10bc60c4c2798257080a2c7c817829b08861f3c203401b8002038c001802100160acc12f801b001e04d409d8145021212241e083c50c36068c0a1803303ba078c2cf84af0fba29c4024403382760514084813509122e8c290809b006601c40c282db1e3d00ce2ae85f7063e0f4c1f4401b8002003c00080e300060514010810900160acc09a84890c36097c0d181430036077414d81e316d6156c0198821105a01241f584ae80671d8c5b38c25044e167a00dc07f013600447788071030a04e40b1880f003602aa008c5f70381002e00080210212000c0a2825f01c6020c00881dd007a04ec01981430916186c0d1829b08662dac2ac855b009a149c257800b009202fc565404d8286144430d81a30d620b0c015882d062217845b382570786129a01ec0030002051400881dd01061334010810904be15a407183dd0066122c30d81a302860a6c0f1843316d615642ad803d0a4e10fc257878700da012201ec1430a22122c30d81a30d620b0c015882d062217840b7828b0efa0fda019c001001e00961868373063600f2008c08300020084001814504be038c008800f021202cc06281ef0c36068c0a1809b06e6122c28884b910521e8c3d487a70bc228d45d88821104a0092008c1ef0106000401081090006051412f80e300220a6c09d803300fe003a019c1430346144401985270c3612ac257804910421e9c5b389c907e500ce0a18511091610cc30d81a30d620b0c015882d10560c442f087550e5a0a2c1798af501f90086000800304be025409a82b30042077401980010166038c02682410275013600080b30006097c0a280e30452233c4168763065d00ce0018001028a077409a804d119e1244292882b0f6e028c09d8033001d028e467882d16ce186c67240338aba00cc1d68dbf06f617542c7840509f604ac41f88868043000409a82b30006097c0a2861b02be04ec0108213059e235c290835f027233e4264800f075e026c0384021826a003c1e2861b00fe233c1ea882d01da386c5b38f1301a6167c0e28020812b0004001825f0936020c1e380a3012a003a051c0030002126c12f8083078e037401e800e813717e4144409589362f9470d8cf9055a203c18580d704663c82041c001056501b64108b67035901a64b8821111e5016e8158116804b0104012404f8a22122c33d8689101628fc53882ed009212ba01ac68904ee08ba000c001006a05dc00182ab009e0a4433d88091022276415b83c9155626c451a829b03c6124c1b58199184900d6000804f052200d40c88003055619ec4048ac1136220444ec880b056e0f240798c6118161654052403583de000c00082ab009e0a4433d8813153a202451a881113b22ec44058aaf002e0adc26683c90536318401a80671af61f3c25784a708fe1c9405d8d83029e05d201ac2ab05222aac00b85690006098c15b8269073e2c8c05e824b0e0206f40fb87350e9e00d2027c00300020aac027867b101226c440889d902ee0adc1e48aab0a42016c3e3819080b7078c1f08c24809f)))) (q (q (ReplayFast.packedGroup 6 0x182c000413d82ce000209bcbb7000104c60bc8000825b099c0004087810e0002095cf7d0001042e0858000824f20c4000412586620002091c2e90001048631c800080ef01dc00040d181a2000208fd075000104663e58000822b2e4400041139602000203dc07b0001044615a8000814f029c000410f800606ea086cc070001040615c800081ff000c38740fd8406000207bc2fd000103d6737800081e73fa400040ed84b20002073c0030dad038e703800081c3310400040df95c6000206eca930001036e516800081b3038400040d781be000206ac9ab0001034e1658000819f000c0df40cb85a20002064c2cd0001031e1528000818b000c06440bd8642000205bc3190001028e1648000813f0b1c000409d83a60002035c1d10001018616f800080bf0b94000404b85c2000201fc03f0012080201fc00100d6012c00882a5007e018402f807f015e007c03cc001054a15740f48f9300f1017e004805e80ff000406f8f39093603741d78fce80d700040258011054a00fc030806b015e007c000802f062e2eda035c009002203c44a2406180020b940e8810500fd012e004803f0096023c02fc93d0cf60024001880b14e2388c352824f0916144451f82ed101228d43db809d1af6017c257876d0629012e000803f0162023c00880090cf6027c035893f1012183447e8811150a0f743178107094e1b943a5804b1a460b54030855106dd027e004893c80d7000424185a506820c341ba8f8d0cca2eec7c5807080c300042d28bbb1f16381c0388139152500fe004820100c218bc03580910012041c01f893c812300241c4406180c2000406f80090022385426580d91a3a0ddc6e18d3b128901860308091001219ec1c4880b10122e045518a351562250c0048a750f6e28fc2f2809d8006093c49e870f091635ec0a8814b097a13e408984ae81230004004806101be19ec4048a35002200f479185250dbd0186030806b8cfa202c538801100d600c408e406b8cfa202c5518ab1101229c40088031130208347bf8963073221e45a485730372146c0f9828a80c300041678e14807f122c05b403180020a9401d802f062e00c418f813c805f000401d823b101e159470385f1082d002600082e100220a9418c80090b7200bc05e8187007e1962017c00105c20044152831900120b3405c85b9213e02f401781870cf2202c51f865512c600fe000801106320a941658dff1e360d52017c00105c20044152831900120b3404380d1062e061c00e82dd07ce004a004c0010022427c170803f00c2062c134802f0916061c0048055044a3d042a0402f8002004484f80bd007e0184134818b02ee0b8418c8187001219e432c82250686202c4088aa3147e2ec43c6802f1cc632ea017c22504c609a42ef82b7002201ac38d815320d21d14243833f0bb201cc1a0802f04720a4a035c5dd08de07d41b04061800202f401f8011213e041c0048061010602740018857120206344b040618006000401f8011017a427c0308679101620445518a3f14e22764048806b1306185404f8a750d361b5c0a88e7b0435027e00180010022427c05e803f00c2146c03580090cf2260c4058a710c2a241c4a98aa3012220444ec8bb1013e287402d870e813f178c1e18fe280d7000405e803f0022002484f80610cf2202c551809100d60e4a048c09f10d501ae051851b000628fc55187e9072a01ac2ed8a1d196a0244123406b947e2a8c3f4890b072a2a8c0f18553144228bc40a83bf0d9101864b089650cf62cc42ed880b102220245388bb1146a1a740018060807f0004008909f041600fc0358225017a0b8418c8679101620445518a3f13b21964062833501720b4c0d482fe818b000401f822503160f2405f8ba505dd030e51f8a71009901ae00080bd007e004484f820b020e01ac041809d8a22122c33c8b311752202c4318953072228fc538804d0bc6388a035c001017a00fc008909f041607bc33c880b154628fc538806b023a3f1c28d809c80d7000401f80bd0022427c33c8809146a20443c68bb1101629c451f8aa3041607bc0838393156202fc1818489152240ac72083c5021e016c03540bf80020a9400d8372814729d45c0824f0bca0e5405140bd800200441708319030e1b141ac40bb80020c64152810c816f2ea40148400815b00040c382e91a32157406d81231b7e2e3a055c49b1e41024e049894c8017000406f82a700150296000820f0981022e2ec808a8147000c33d880b147e29d411184be813b000c106898112c625543f4809c813f28cc3ac409d872a091a04dc37d000102560008317038602b2048c1b50e1d023e00083ad01be132a045c48b042d020e435840112c9020630a804c80ff3d0c0004075880223a2027c23700010046493801102010116000849b20ea0bc417a80a88073091442b401780020b3c2ae8bed07a206cc1ec808e802b000424d90751e4201bc19581d30d8a183c146820704ca2e140cf8fe901ce18e459d89ef1aee1d6c32540118006005c33d8011101624b451f8a71002a24ac3bd80391c660d443524039925a19ec00a8f9f1256202c5388a3f205620445d8884b007224d402d811680730004496884b023223ec49982bb02e100564968809146a21c4560881113b21e3400a88cf026e02d449a4015800224b41678229125238541e288e3002a) (q (ReplayFast.packedGroup 6 0xa44018867f10162044404878d146a2b0410880030321004e3628053016e018401340038002003400886c504d200c4245818b0aa61eec1508009052228fc1ae881515460adc6bd84af011211fc289838f058a000c42a8224801b000410080010316154c0068011079200845448176801b000432c800104020004006801100120074148867b10122b0410880570321003600880fd003e0032000c001130219fc4058aa3156229c47bf820d170228740dc887902aa03fa000c0130076000401482f8800300ec0048013041219ec4048ac1000208441814001802600ec00080090cf6202c5518ab1093613344048a35102227645428bb10f6e29c41048d7b094e10fc3988787007a241c4c18c5d03c6016c69081ad019e3c7201ec43f0f0e12bc2a981f1008606e4485827b0132078c28b8a2f193a29d41e5814b092e0da427c403b802603ac0088053016e01cc62483168067031c05e402f817e0042009c02f00260074004867900522024474823512b9004e017801300d603c400840138cf2202c57b8011016e000401780bb03021b1401d80530012031c4058809102629c451a8a9d0d361a7c127803d0206120c5898013006615340ab8641069e029a01ec001005e18bc004802900ea2584480894d1af6011c5d987ea8077004405d80090a22145428b885711d2258448086c50cf60b14405894d15460172017c011000200bc01e803f018e0b3c07c803b01c60164089403d80220004063849b023e1a4c0f48be5098200f4102823b01460c1202cc25301d9015e0d2805e805f000402c801100a6031c0578b1b00c6004c589802f0d8a019404b80cd02ae164c2f9805680c702dc1938124805f00440638b1b016e0024167803b005e05a40a7833680bb33b402e405f857a0abc04240598936133400884c11e460364349803d0476049201ec153007a01c4119807c800301dc7bf820d00c600040f7867b1702202c5518a3f14e21a744c0893d02aa0e6402c81b91692017c4ce407780c603ac0318001003a01ae014893c80c70004008820b00d63dfc1068679143a202c5518a711562047428d851900c501ae00880530012000410580610052025403940298cf2202c538851100521a6a031c0ff03722602013c0db051e04a40c28693004d014e11c81248053122c288867914ea2ea4405824f005210c4061400180c600040f780531efe12b433d8b81101620245518a7115621a740aa898110f206e42ba810f031e1c1c4dc814880a7018c000800900a60824181867b143a20241878ac10422004406382cf015e2c6c67f8141060d014e0298063007e0072031c49b000201ac0088021128600045c0867b101629c434e81551546126c0f780770a2a018a03bca710d3a0c3c00880c71bfe0e9a035cf7f1302010e33d880b00861302031cd7102d9014e0088021818e008200fc011018e01ec2f88052800300042ed88630bc618bc10685d903de004462e8943003e1a2400340018002004406389470043018409380e1004100fe33c8809158201aa000c03f0cf62024560800100c601ae00488e5042224fa031c20d002203f4006c131024e04f4057800c800319ec4058aa31562083401f85d900a6004410680fd0022083424d867b101228d440889d91016176406389431af6179c2a987eb028e145c0388a75061e2f9401080d30022031c04f80010cca0c1411d80770746104c0a68b530705014e24d801101fa002406380b700c20a3c098807b027a059c0b286e70746104c1c181ed079e014c0978bc1044100fe10685d9002200744a3801f859e031c05b8061026201ec088813d02ce05942018dff027e0e8c614401d80620042005c2cf01d100260048201007e002c00480630cfa01ac47e88111762007483d8d0a8017004406b801f0016132c1d780e2803f035c00f80090022031c33d84cb10160e14538869d061e057c0d483b080c7018c00880c7003e020a02fc18f021d007e00f800900be19f403585e311fa007600e880b147e00e45388009007e01fc49f902b0912045a03fc80b147e00e44ae8ce70f8d01ae01f8009128d007e02f8063003a00fc008808f0152007c03c812318c9017e03185d9003a0044063805f025a01ac058812b020a03d42c780b9070a0e947f6867901a2202c69d8a3f1f45018e004803f1e310076008803f02a2018c03f8009170219ec4058a710d3a0c3c44f80c706820c3400e825506be07842a48439027204ac038811b013a032a041ca5102b1018e0838011001200fc0a885d9003a01fc04185e10cf6202c3db8a3f012229d4127893d09160bb4031401d83c20c341a080c704aa0d7c00e85490a8a04e421a845501c604ac038801302360274115810d04c905460b7815102c202445c0416f82c2054401f8bdf0a22122c08380830bb617842f188630cfa29d440587b700c5054601f800903c20c341a08011018e095400e85490a8a060c21a845501c601c45b18012817b0dcc11980bd0609031606382cf0ce1018e0838b2502a2018c14587990e120c040624003800607e202ec00300b905b60018246800310bc000416b882a00020b3c41b0001059620e800082c70c2400041619cae000202bc0570001057e72e8000801b0034000415d889200020adc281000105662dc8000820b0414000415384b60002097c12f000102c60588000829f) (ReplayFast.packedGroup 5 0xc148867f10122b044088a850002004405b80df02ee19640f1862700a604cc10886c5032202341128c9d04ea108469a8b12800719ec4048a350002002400880c70016001c8088003128a1484057896f016e149406a8139004e026c18b834b0281000e003800b0cf6202c5388a3f0002251400e800d003e258c288848b0d4a388c00182ed047e039a00fc0010022002c003867b128a037c00e8813153a202c5388009018e126c010811f048601bc04e82f501e602a40908119004617645c0869d0a2e145407f401d8022002405b80d50272019c072809b01ee0504038834d04a9001e005867b101228d40008011018e001c057873f002a0ecc0088001018e001c057873f002a002c33d8809158200240348277101629c451f80df003a00a401c86a51c46093c0264015818e0c5c11d803b01c60c12003c00b002a007c00389470cf620445d8880b14e2002449e907b11ca213c02080030069001e00a800b003e251c33d8809146a15ec29388111762202c538800120f6213c020800703de011200fc015001619ec4058a71147e000400880df005e00a4288848b0d4a388c176824f0102007a014c96510ae339c3448029095500be000801101be002c0224015801619ec4048a3500020044186802f0af6148400a855d063e17dc2018d3b03ae102c0a0403b8aba17dc20b402992020024474867b101226c440889d91dc62a24630859f0ab2137c0778594802b038c06380dd060a04e4832400b8016005433d8001128a202c5388a3f0012004406380310d4a0c3c1548162804f0b3c0628e850abe087a005c00b002a2512010c49b023e02aa005c0010aba17b40ae80150c5e19ec4048a3510222a14004801111fa239449e8acf001624ec6bd804703c607fc3098a12802b19ec000801101be0054010800910262a740068023004e2024560890912de2d6435787c6804f004431780150002037c010800d003e03ec4aa867b101228d440889d9150a01b44844021802a004431780010266007e004867b10262a74011880b14e228fc288848b0d4a10045c08d0d15fe10c407340158002004433d801f12c6005401080b510122b040d84021859e02bc062815b0242132200ac001003e00544b1401f8cf6000400888091582007c010802712ba04cc17b8092804f000400880df120218bc33d8809146a204454280bb1af602344a680471dc6185a010c001002a007600880df0039007e00880df001223a400a801d815e01e2006c00911e1000e2458282800300041008001001a000c32c400d8002062c2a9800d04d20adc1318019079219e4518880b1022113c4ec82991585000e00880010012))) (q (ReplayFast.packedGroup 4 0xac410852716ce00b42554005800e0044000800d04be157400e80150c3617642f185e10016014c59d800500a2006c4168009075611f40b58ceb07f5006e00081dd03c61d8c5b38b6d0b3e0eec81d8594801300240638d7b095e006c5e48260800b02dc2ae804b010e04ac0858a0d0826001200ec00100c2040200cc3ad014a36fc06c84ca802b0004007800d0002097c00c80af0016005409b40198002003c00080330565004e0048d69029603fa008c00d00020512006c00102f60004007800b016e031c00686c500222c4c0bf863f068e1532008c5ed0aba05aa006c00102f6003400f80110002001c09a85250212144405089cb027600dc05981a116b10046000800d003e002c0098023001e00040038009058204ec084848b0a2202840ee85530c5e0304059801100322aa468685e5054600743d4402380020abc007401f80020034005801303ba013c059801f026a1244232813b001e1b14032401f8002015c00740138002004c007401180020044084401d8f1a012200cc00102120ce409d4011964204ea006c001001600c4007400b80020aca004c0010345001e000814280071444045869a800300240018291056e0004008867f102220244ec8a351362001c1e480190402037c0bb81e309262a241b5819d0b3d001e00182010012) (q (ReplayFast.packedGroup 3 0x3c00680110002004c002813b0c36097c00481dd03c6000c1ef813480070034000825f000a004c00480a9024607740f180550042002c06380b701aa157400180c9015a0392001c001000e042409d804b0166039402380cb035207f439d8a3f14e2000a004c0010011004e000800f001a0004002825f002602a400a80af002e0454005831700a601ca00ac001001a097c012800a80270034000825f0013037c15940058002003c0068001000e004400a861b04be00640848511000a04d42928d790056076441585e30bc21edc009400580220034000800704be157400e81dd03c6005400c810907ba186c26680051c46) (ReplayFast.packedGroup 0 0x817b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465066 : (runProg 6 (evenMask 217) (s2465066,get4 s2465066 0) p2465066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h31 h44 h51 h52 h53 h58 h59 h61 h63 h64 h91 h108 h110 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u32 := (R u63 (R u31 (R u27 Z1541 27) 31) 63)
  have u29 := (R u63 (R u31 (R u27 Z1547 27) 31) 63)
  have u23 := (R u63 (R u31 (R u27 Z1552 27) 31) 63)
  have u15 := (R u63 (R u31 (R u27 Z1553 27) 31) 63)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465066 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z977 u28 28) u52 52),(R Z1850 u108 108),Z2791⟩,⟨⟨(R u71 Z313 71),Z3945,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1193,(R u112 Z2051 112),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z524 u91 91),Z4037,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1462,Z2317,Z3390⟩,⟨⟨Z777,(R Z4148 u53 53),Z777,Z777⟩,(R u65 Z1684 65),Z2579,Z3641⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,Z1002,(R Z1901 u69 69),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨(R u1 Z383 1),Z3965,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u27 Z1231 27) 57),(R u121 Z2100 121),Z3199⟩,⟨⟨(R Z575 u108 108),Z4059,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1512,Z2382,Z3445⟩,⟨(R u65 Z832 65),Z1722,(R (R u51 Z2620 51) u59 59),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1055 u69 69),(R Z1952 u110 110),Z2896⟩,⟨⟨Z433,(R Z3989 u32 32),Z433,Z433⟩,(R (R Z1295 u28 28) u58 58),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3308⟩,⟨⟨Z625,(R Z4093 u32 32),Z625,Z625⟩,Z1532,(R u112 Z2471 112),Z3514⟩,⟨Z872,Z1751,Z2729,Z3739⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3922,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),(R u71 Z2000 71),(R u57 Z2928 57)⟩,⟨⟨Z466,Z4016,Z466,Z466⟩,Z1413,(R Z2217 u108 108),Z3339⟩,⟨⟨(R u70 Z676 70),Z4116,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1644 1),(R u121 Z2523 121),Z3574⟩,⟨(R u51 Z902 51),Z1803,Z2767,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,Z988,(R (R Z1876 u5 5) u53 53),Z2796⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3951 u29 29),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1200,(R u57 Z2067 57),Z3096⟩,⟨⟨Z529,(R Z4043 u53 53),Z529,Z529⟩,(R (R Z1478 u95 95) u125 125),(R (R Z2326 u110 110) u125 125),Z3415⟩,⟨⟨Z786,(R Z4158 u53 53),Z786,Z786⟩,Z1696,(R Z2588 u122 122),Z3652⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3881,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1031,(R u6 Z1918 6),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u65 Z399 65),Z3971,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1252 121),(R u121 Z2107 121),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R Z579 u108 108),(R Z4078 u29 29),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1517,(R u63 Z2399 63),Z3471⟩,⟨Z845,Z1730,Z2687,Z3712⟩⟩,⟨⟨⟨Z162,Z3908,Z162,Z162⟩,(R u6 Z1073 6),(R u7 Z1968 7),Z2901⟩,⟨⟨Z442,Z3994,Z442,Z442⟩,Z1312,(R (R Z2168 u110 110) u122 122),Z3317⟩,⟨⟨(R u6 Z638 6),(R Z4099 u32 32),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1627,(R u112 (R (R Z2484 u108 108) u110 110) 112),Z3524⟩,⟨Z878,(R u51 Z1763 51),Z2739,Z3749⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3930 u53 53),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1142 71),Z2005,(R u121 Z2938 121)⟩,⟨⟨Z472,Z4021,Z472,Z472⟩,Z1417,(R Z2221 u108 108),Z3353⟩,⟨⟨(R u71 Z721 71),Z4121,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1653 1),Z2541,Z3579⟩,⟨(R (R Z948 u91 91) u115 115),(R Z1822 u52 52),(R Z2776 u53 53),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,Z993,Z1883,Z2802⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3955,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1210,(R u57 Z2076 57),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z4049 u29 29),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1499,Z2335,Z3427⟩,⟨⟨(R u1 Z802 1),Z4163,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1704,(R Z2593 u122 122),Z3660⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3895,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1037,(R u6 Z1924 6),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z408 65),Z3975,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,Z2124,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z609,(R Z4083 u29 29),Z609,Z609⟩,Z1522,(R u112 Z2412 112),Z3488⟩,⟨Z854,Z1741,Z2691,Z3718⟩⟩,⟨⟨⟨Z188,(R Z3914 u32 32),Z188,Z188⟩,(R u70 Z1086 70),(R u7 Z1977 7),Z2906⟩,⟨⟨Z450,Z4001,Z450,Z450⟩,(R Z1320 u122 122),Z2185,Z3321⟩,⟨⟨(R u6 Z650 6),Z4104,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1631,Z2488,Z3550⟩,⟨Z886,Z1777,(R Z2748 u125 125),Z3775⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3934,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R Z2033 u48 48),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z478,(R Z4027 u53 53),Z478,Z478⟩,Z1421,Z2280,Z3376⟩,⟨⟨(R Z735 u95 95),Z4128,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1661,Z2560,Z3603⟩,⟨Z952,Z1828,Z2782,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z998,Z1890,Z2806⟩,⟨⟨(R u1 Z373 1),Z3959,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1216,(R u57 Z2083 57),Z3178⟩,⟨⟨Z564,Z4053,Z564,Z564⟩,Z1508,Z2346,Z3437⟩,⟨(R u65 Z824 65),Z1715,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1045,(R u70 Z1941 70),Z2890⟩,⟨⟨Z421,Z3981,Z421,Z421⟩,Z1286,(R (R Z2140 u44 44) u58 58),(R u112 Z3304 112)⟩,⟨⟨Z616,(R Z4088 u29 29),Z616,Z616⟩,Z1528,Z2421,Z3508⟩,⟨Z863,Z1745,(R Z2695 u115 115),Z3724⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3918,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u71 Z1993 71),Z2910⟩,⟨⟨Z457,Z4009,Z457,Z457⟩,(R u27 Z1336 27),(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨⟨(R u70 Z664 70),Z4110,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1636 u95 95),(R u57 (R u51 Z2502 51) 57),Z3568⟩,⟨Z895,(R Z1797 u115 115),Z2753,Z3783⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3941,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1184 u23 23) u32 32),Z2043,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z504,Z4032,Z504,Z504⟩,(R Z1425 u91 91),(R Z2301 u61 61),Z3384⟩,⟨⟨(R u112 Z769 112),(R Z4135 u53 53),(R u112 Z769 112),(R u112 Z769 112)⟩,(R u65 Z1676 65),(R (R Z2567 u52 52) u58 58),Z3629⟩,⟨(R (R Z973 u28 28) u52 52),(R Z1846 u108 108),Z2786,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,Z981,(R Z1851 u108 108),Z2792⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3946,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1194,(R u112 Z2054 112),Z3083⟩,⟨⟨(R Z525 u91 91),Z4038,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1471,Z2320,Z3401⟩,⟨⟨(R u112 Z778 112),Z4149,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1687,Z2580,Z3644⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3877,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1003,Z1905,Z2835⟩,⟨⟨(R u1 Z385 1),Z3966,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u27 Z1232 27) 57),(R u121 Z2102 121),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z576 u108 108),Z4060,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1513,Z2393,Z3446⟩,⟨(R u65 Z834 65),Z1724,Z2684,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,Z1958,Z2897⟩,⟨⟨Z434,(R Z3990 u32 32),Z434,Z434⟩,Z1303,(R (R Z2165 u108 108) u110 110),(R u112 Z3309 112)⟩,⟨⟨(R Z627 u69 69),(R Z4095 u32 32),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1533,(R u112 Z2481 112),Z3515⟩,⟨Z873,(R u51 Z1752 51),Z2730,Z3742⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3925,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R u71 Z2002 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z468,(R Z4018 u29 29),Z468,Z468⟩,Z1414,(R Z2218 u108 108),Z3341⟩,⟨⟨(R Z682 u110 110),(R Z4118 u53 53),(R Z682 u110 110),(R Z682 u110 110)⟩,(R u1 Z1647 1),(R u121 Z2531 121),Z3575⟩,⟨(R u51 (R u27 Z907 27) 51),Z1812,Z2768,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1879,Z2797⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3952 u29 29),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1202,(R u57 Z2070 57),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R Z549 u44 44),Z4044,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1479 u125 125),(R (R Z2327 u110 110) u125 125),Z3417⟩,⟨⟨Z792,(R Z4159 u53 53),Z792,Z792⟩,Z1698,(R Z2589 u122 122),Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3882,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1032,(R u6 Z1920 6),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u65 Z402 65),Z3972,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1260 121),(R u121 Z2109 121),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z580,(R Z4079 u29 29),Z580,Z580⟩,Z1518,(R (R Z2404 u15 15) u48 48),Z3472⟩,⟨Z846,Z1731,Z2688,Z3713⟩⟩,⟨⟨⟨Z163,(R Z3911 u29 29),Z163,Z163⟩,(R u6 Z1074 6),(R u7 Z1973 7),Z2902⟩,⟨⟨Z443,Z3995,Z443,Z443⟩,(R Z1317 u122 122),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3318⟩,⟨⟨(R u6 Z641 6),(R Z4100 u32 32),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1628,(R u112 (R Z2485 u110 110) 112),Z3545⟩,⟨Z880,Z1768,Z2742,Z3756⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3931,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z473,Z4022,Z473,Z473⟩,Z1418,Z2222,Z3372⟩,⟨⟨(R u71 Z723 71),Z4123,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1655 1),Z2547,Z3598⟩,⟨(R (R Z949 u91 91) u115 115),(R (R Z1823 u44 44) u52 52),(R Z2777 u53 53),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,Z994,Z1884,Z2803⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3956,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1212,(R u57 Z2078 57),(R Z3103 u108 108)⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z4050 u32 32),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1500,Z2336,Z3432⟩,⟨⟨(R u1 Z806 1),Z4165,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1705,(R u51 Z2606 51),Z3661⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z1039,(R u6 Z1925 6),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z409 65),Z3976,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1274,Z2126,Z3301⟩,⟨⟨Z610,(R (R Z4085 u29 29) u53 53),Z610,Z610⟩,Z1523,(R u112 Z2413 112),Z3489⟩,⟨Z856,Z1742,Z2692,Z3719⟩⟩,⟨⟨⟨Z189,Z3915,Z189,Z189⟩,(R u70 Z1089 70),(R u7 Z1978 7),Z2907⟩,⟨⟨Z451,(R Z4005 u53 53),Z451,Z451⟩,(R Z1321 u122 122),Z2188,Z3323⟩,⟨⟨(R u6 Z651 6),Z4106,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1633,(R u57 (R u51 Z2490 51) 57),Z3563⟩,⟨Z889,Z1783,(R Z2750 u125 125),Z3776⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3935,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1158 u95 95),(R Z2035 u48 48),(R u121 Z3028 121)⟩,⟨⟨(R u27 Z484 27),Z4028,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1422 u91 91),(R Z2297 u61 61),Z3378⟩,⟨⟨Z739,Z4129,Z739,Z739⟩,(R u65 Z1670 65),(R (R Z2562 u52 52) u58 58),Z3613⟩,⟨Z954,Z1837,Z2783,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,Z1892,(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u1 Z376 1),Z3960,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 (R u27 Z1220 27) 57),(R u121 Z2093 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z565,Z4054,Z565,Z565⟩,Z1509,Z2348,Z3439⟩,⟨(R u65 Z826 65),Z1716,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1048,(R u70 Z1944 70),Z2891⟩,⟨⟨Z424,Z3983,Z424,Z424⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z3305⟩,⟨⟨Z618,(R Z4090 u32 32),Z618,Z618⟩,Z1529,(R Z2434 u127 127),Z3509⟩,⟨Z866,Z1746,(R Z2696 u115 115),Z3733⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3919,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R u71 Z1994 71),Z2911⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,(R u31 (R u27 Z1339 27) 31),(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨(R u70 Z667 70),Z4111,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1637 u95 95),(R u57 (R u51 Z2503 51) 57),Z3569⟩,⟨Z896,(R Z1798 u115 115),Z2764,Z3784⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3942,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1187 u23 23) u32 32),(R u112 Z2045 112),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z507,(R Z4034 u29 29),Z507,Z507⟩,(R Z1426 u91 91),(R Z2302 u61 61),Z3385⟩,⟨⟨Z771,Z4136,Z771,Z771⟩,(R u65 Z1679 65),Z2568,Z3633⟩,⟨(R Z974 u52 52),(R Z1847 u108 108),Z2787,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,Z984,Z1852,Z2793⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3947,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1196,Z2060,Z3085⟩,⟨⟨(R Z526 u91 91),Z4039,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1476 u95 95) u125 125),(R (R Z2323 u110 110) u125 125),Z3403⟩,⟨⟨(R u112 Z781 112),Z4150,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1693,Z2583,Z3645⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3878,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1004,(R u6 Z1912 6),Z2836⟩,⟨⟨Z391,(R Z3969 u53 53),Z391,Z391⟩,(R u121 Z1249 121),(R u121 Z2104 121),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z577 u108 108),Z4061,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1514,(R u63 Z2394 63),Z3469⟩,⟨(R u65 Z837 65),Z1725,Z2685,Z3708⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R u6 Z1069 6),(R u7 Z1965 7),Z2898⟩,⟨⟨Z437,Z3991,Z437,Z437⟩,Z1307,(R (R (R Z2166 u108 108) u110 110) u122 122),(R u112 Z3310 112)⟩,⟨⟨(R Z628 u69 69),(R (R Z4097 u32 32) u53 53),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1625,(R u112 (R (R Z2482 u108 108) u110 110) 112),Z3517⟩,⟨Z875,(R u51 Z1754 51),Z2736,Z3743⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3926,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,(R u71 Z2003 71),(R u121 Z2936 121)⟩,⟨⟨Z469,(R Z4019 u32 32),Z469,Z469⟩,Z1415,(R Z2219 u108 108),Z3351⟩,⟨⟨(R u71 Z714 71),Z4119,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1649 1),(R u121 Z2532 121),Z3577⟩,⟨(R u51 (R u27 Z913 27) 51),(R (R Z1820 u44 44) u52 52),Z2770,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,Z1880,Z2800⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3953 u32 32),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1204,(R u57 Z2072 57),(R Z3100 u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4045,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1480 u95 95) u125 125),(R Z2328 u125 125),Z3424⟩,⟨⟨(R u1 Z795 1),(R Z4160 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1699,(R Z2591 u122 122),Z3656⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3883,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1034,(R u6 Z1921 6),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u65 Z403 65),Z3973,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1261 121),Z2117,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R (R (R Z601 u5 5) u15 15) u29 29),(R Z4080 u29 29),(R (R (R Z601 u5 5) u15 15) u29 29),(R (R (R Z601 u5 5) u15 15) u29 29)⟩,Z1519,(R u112 Z2409 112),Z3477⟩,⟨Z847,Z1733,Z2689,Z3715⟩⟩,⟨⟨⟨Z164,(R Z3912 u29 29),Z164,Z164⟩,(R u6 Z1076 6),(R u7 Z1974 7),Z2903⟩,⟨⟨Z446,Z3997,Z446,Z446⟩,(R Z1318 u122 122),Z2170,Z3319⟩,⟨⟨(R u6 Z642 6),Z4102,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1629,(R u112 (R Z2486 u108 108) 112),Z3546⟩,⟨Z882,Z1773,Z2745,Z3757⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3932,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),Z2017,(R u121 Z2943 121)⟩,⟨⟨Z474,Z4023,Z474,Z474⟩,Z1419,Z2276,Z3373⟩,⟨⟨(R u71 Z727 71),Z4125,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1658 1),Z2548,Z3599⟩,⟨(R (R Z950 u91 91) u115 115),(R (R Z1824 u44 44) u52 52),Z2780,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,Z995,Z1886,Z2804⟩,⟨⟨Z368,Z3957,Z368,Z368⟩,Z1213,(R u57 Z2080 57),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z554,Z4051,Z554,Z554⟩,(R (R Z1502 u29 29) u32 32),Z2337,Z3434⟩,⟨Z814,Z1707,(R u51 Z2610 51),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1041,(R u70 Z1935 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z411 65),Z3979,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1275,Z2135,(R u112 Z3302 112)⟩,⟨⟨Z612,(R Z4086 u29 29),Z612,Z612⟩,Z1525,(R u112 Z2415 112),Z3491⟩,⟨Z858,Z1743,Z2693,Z3721⟩⟩,⟨⟨⟨Z190,Z3916,Z190,Z190⟩,(R u70 Z1091 70),(R u71 Z1988 71),Z2908⟩,⟨⟨Z453,Z4007,Z453,Z453⟩,(R u31 (R u27 Z1333 27) 31),(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨⟨(R u6 Z653 6),(R Z4108 u53 53),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1634 u95 95),(R u57 Z2496 57),Z3564⟩,⟨Z892,(R Z1795 u115 115),(R Z2751 u125 125),Z3778⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z3936,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23)⟩,Z1163,Z2038,(R (R (R Z3050 u91 91) u115 115) u127 127)⟩,⟨⟨(R u27 Z490 27),Z4029,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1423 u91 91),(R Z2299 u61 61),Z3380⟩,⟨⟨(R (R (R Z763 u15 15) u32 32) u48 48),Z4130,(R (R (R Z763 u15 15) u32 32) u48 48),(R (R (R Z763 u15 15) u32 32) u48 48)⟩,(R u65 Z1673 65),(R (R Z2563 u52 52) u58 58),Z3620⟩,⟨Z963,Z1841,Z2784,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,Z1895,(R u51 Z2812 51)⟩,⟨⟨(R u1 Z377 1),Z3961,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1225 57),(R u121 Z2096 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z567,Z4056,Z567,Z567⟩,Z1510,(R Z2351 u48 48),Z3441⟩,⟨(R u65 Z828 65),Z1720,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1051 u69 69),(R u70 Z1947 70),Z2892⟩,⟨⟨Z425,Z3984,Z425,Z425⟩,(R (R Z1292 u28 28) u58 58),(R Z2142 u58 58),(R u112 Z3306 112)⟩,⟨⟨Z619,(R Z4091 u32 32),Z619,Z619⟩,Z1530,(R u112 Z2469 112),Z3510⟩,⟨Z868,Z1748,(R Z2697 u115 115),Z3735⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3920,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1099 70),(R u71 Z1997 71),(R u57 Z2926 57)⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2196 u59 59),Z3335⟩,⟨⟨(R u70 Z670 70),Z4113,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1638 u95 95),(R u121 Z2519 121),Z3570⟩,⟨Z897,Z1799,Z2765,Z3786⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3943,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1190,(R u112 Z2048 112),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z513,(R Z4035 u32 32),Z513,Z513⟩,Z1459,Z2313,Z3386⟩,⟨⟨(R u112 Z772 112),Z4137,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u65 Z1681 65),Z2570,Z3635⟩,⟨(R (R Z975 u28 28) u52 52),Z1848,Z2788,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,Z986,(R (R Z1875 u5 5) u53 53),Z2794⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3948,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1198,Z2064,Z3087⟩,⟨⟨Z527,Z4041,Z527,Z527⟩,(R (R Z1477 u95 95) u125 125),(R (R Z2325 u110 110) u125 125),Z3410⟩,⟨⟨(R u112 Z784 112),Z4151,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1695,Z2586,Z3651⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3880,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R (R (R Z1028 u5 5) u23 23) u29 29) u53 53),(R u6 Z1915 6),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u65 Z396 65),(R Z3970 u53 53),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1251 121),(R u121 Z2106 121),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z578 u108 108),(R (R Z4077 u29 29) u32 32),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1516,(R u63 Z2396 63),Z3470⟩,⟨Z840,Z1727,Z2686,Z3710⟩⟩,⟨⟨⟨Z161,Z3907,Z161,Z161⟩,(R u6 Z1071 6),(R u7 Z1967 7),Z2899⟩,⟨⟨Z440,Z3993,Z440,Z440⟩,Z1309,(R (R Z2167 u108 108) u122 122),(R Z3312 u127 127)⟩,⟨⟨Z633,(R Z4098 u32 32),Z633,Z633⟩,Z1626,(R u112 (R (R Z2483 u108 108) u110 110) 112),Z3519⟩,⟨Z876,(R u51 Z1760 51),Z2738,Z3746⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3929 u53 53),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1139 71),(R u71 Z2004 71),(R u121 Z2937 121)⟩,⟨⟨Z471,Z4020,Z471,Z471⟩,Z1416,(R Z2220 u108 108),Z3352⟩,⟨⟨(R u71 Z717 71),Z4120,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1650 1),(R Z2537 u115 115),Z3578⟩,⟨Z925,(R Z1821 u44 44),Z2771,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,Z1881,Z2801⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3954 u32 32),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1207,(R u57 Z2074 57),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4046,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1481,Z2334,Z3425⟩,⟨⟨(R u1 Z800 1),Z4162,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1701,(R Z2592 u122 122),Z3658⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3884,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1035,(R u6 Z1923 6),Z2859⟩,⟨⟨(R u65 Z405 65),Z3974,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1263 u91 91),Z2122,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R (R (R Z604 u5 5) u15 15) u29 29),(R Z4081 u29 29),(R (R (R Z604 u5 5) u15 15) u29 29),(R (R (R Z604 u5 5) u15 15) u29 29)⟩,Z1520,(R u112 Z2410 112),Z3479⟩,⟨Z849,Z1736,Z2690,Z3716⟩⟩,⟨⟨⟨Z187,(R Z3913 u32 32),Z187,Z187⟩,(R u6 Z1077 6),(R u7 Z1976 7),Z2904⟩,⟨⟨Z448,Z3998,Z448,Z448⟩,(R Z1319 u122 122),Z2181,Z3320⟩,⟨⟨(R u6 Z647 6),Z4103,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1630,(R u112 (R (R Z2487 u108 108) u110 110) 112),Z3547⟩,⟨Z884,Z1774,(R Z2747 u125 125),Z3763⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3933,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z2023,(R u121 Z2944 121)⟩,⟨⟨(R u27 Z477 27),Z4025,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1420,Z2277,Z3375⟩,⟨⟨(R u71 Z730 71),(R Z4127 u53 53),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1659 1),Z2551,Z3602⟩,⟨Z951,(R (R Z1825 u44 44) u52 52),Z2781,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,Z996,Z1889,Z2805⟩,⟨⟨(R u1 Z370 1),Z3958,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1215,(R u57 Z2081 57),Z3158⟩,⟨⟨Z559,Z4052,Z559,Z559⟩,(R (R Z1505 u29 29) u32 32),Z2339,Z3436⟩,⟨(R u65 Z821 65),Z1710,(R u51 Z2613 51),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3898,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1043,(R u70 Z1938 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z417,Z3980,Z417,Z417⟩,Z1277,(R (R Z2138 u44 44) u58 58),Z3303⟩,⟨⟨Z613,(R Z4087 u29 29),Z613,Z613⟩,Z1526,Z2419,Z3495⟩,⟨Z860,Z1744,(R Z2694 u115 115),Z3722⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3917,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u71 Z1991 71),Z2909⟩,⟨⟨Z454,Z4008,Z454,Z454⟩,(R u31 (R u27 Z1334 27) 31),(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨⟨(R u70 Z661 70),Z4109,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1635 u95 95),(R u57 Z2497 57),Z3566⟩,⟨Z894,(R Z1796 u115 115),(R Z2752 u125 125),Z3780⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3939,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1176,(R u112 Z2042 112),Z3052⟩,⟨⟨(R Z496 u15 15),Z4030,(R Z496 u15 15),(R Z496 u15 15)⟩,(R Z1424 u91 91),(R Z2300 u61 61),Z3382⟩,⟨⟨Z768,Z4133,Z768,Z768⟩,(R u65 Z1675 65),(R (R Z2565 u52 52) u58 58),Z3623⟩,⟨(R Z972 u28 28),Z1844,Z2785,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,(R Z1900 u69 69),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z379 1),Z3962,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),(R u121 Z2098 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z570,(R Z4058 u53 53),Z570,Z570⟩,Z1511,(R Z2353 u48 48),Z3443⟩,⟨(R u65 Z830 65),Z1721,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3903,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1053 u69 69),(R u70 Z1950 70),Z2895⟩,⟨⟨Z431,(R Z3987 u29 29),Z431,Z431⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),(R u112 Z3307 112)⟩,⟨⟨Z622,(R Z4092 u32 32),Z622,Z622⟩,Z1531,(R u112 Z2470 112),Z3512⟩,⟨Z870,(R u51 Z1749 51),(R Z2698 u115 115),Z3737⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3921,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),(R u71 Z1999 71),(R u57 Z2927 57)⟩,⟨⟨Z463,Z4015,Z463,Z463⟩,Z1412,Z2215,Z3337⟩,⟨⟨(R u70 Z673 70),Z4114,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1639,(R u121 Z2522 121),Z3572⟩,⟨Z898,Z1800,Z2766,Z3787⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3944,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1191,Z2049,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z521 u91 91),Z4036,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1460,Z2315,Z3388⟩,⟨⟨(R u112 Z775 112),Z4138,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u65 Z1682 65),Z2577,Z3639⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1849 u108 108),Z2790,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465066 ok2465066)
