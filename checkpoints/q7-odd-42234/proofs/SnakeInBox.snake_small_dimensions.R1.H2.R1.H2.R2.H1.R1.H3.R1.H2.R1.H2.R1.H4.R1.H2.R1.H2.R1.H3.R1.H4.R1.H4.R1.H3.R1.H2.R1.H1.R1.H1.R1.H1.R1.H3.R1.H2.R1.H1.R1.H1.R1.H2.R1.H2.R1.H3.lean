import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (lf 1368103) (lf 8486430125394151096454) (lf 1630363545496281130)) (node (node (lf 1433735) (lf 1187845) (lf 1433735) (lf 1433735)) (lf 11142328850567594852390) (lf 7449862223) (lf 202317522370640)) (node (node (lf 118209782161559) (lf 10201735192) (lf 118209782161559) (lf 118209782161559)) (lf 33539064487979) (lf 136903762043081) (lf 3293453)) (node (node (lf 846764701413228692) (lf 116560715481146) (lf 846764701413228692) (lf 846764701413228692)) (lf 860289795624386718) (lf 1144036915530088606) (lf 3359035))) (node (node (node (lf 73733) (lf 3441003) (lf 73733) (lf 73733)) (lf 2617548809) (lf 128107668906181) (lf 7315742797)) (node (node (lf 1812111379) (lf 14362386518) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 114912858317001) (lf 16711884985)) (node (node (lf 1261025489527668744) (lf 15302008932) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1548349) (lf 6107586635) (lf 3211543)) (node (node (lf 10671579287) (lf 138551887888456) (lf 10671579287) (lf 10671579287)) (lf 5033746499) (lf 1925283) (lf 3473729))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 129206509478091) (lf 139104127590573)) (node (node (lf 83417800140907063963435012) (lf 1187847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996881045) (lf 5704933397) (lf 17114718431)) (node (node (lf 50031738724379) (lf 117657945423896) (lf 50031738724379) (lf 50031738724379)) (lf 103916399665325) (lf 1024085) (lf 3391779)) (node (node (lf 88521290481808) (lf 139652339056726) (lf 88521290481808) (lf 88521290481808)) (lf 117111478853827) (lf 130307766132901) (lf 3424585))) (node (node (node (lf 1679493) (lf 3441021) (lf 1679493) (lf 1679493)) (lf 11611234469) (lf 893005) (lf 69826438324327)) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (lf 104465954168998) (lf 1540282755446358086) (lf 3260675)) (node (node (lf 981871590655615122) (lf 128654940913716) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341883) (lf 8523603999) (lf 3391789)) (node (node (lf 3557072931) (lf 136355146301546) (lf 3557072931) (lf 3557072931)) (lf 56630151028807) (lf 16040911015) (lf 3359063)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 44535120453701) (lf 131407546245323)) (node (node (lf 1695919) (lf 10201636888) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 13893198023) (lf 24696963152)) (node (node (lf 118209782210711) (lf 12215001142) (lf 118209782210711) (lf 118209782210711)) (lf 11584834534455804051482) (lf 119311307448473) (lf 3244303)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (lf 1144019320927797406) (lf 778273) (lf 3178813))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (lf 19864535048) (lf 8560226109437932765320) (lf 59930565189677)) (node (node (lf 5570224147) (lf 15301910628) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 5839167571) (lf 8389500989)) (node (node (lf 119307817394327) (lf 15704662122) (lf 119307817394327) (lf 119307817394327)) (lf 8389107771) (lf 14899962058) (lf 3408153)) (node (node (lf 14966579351) (lf 125358553464916) (lf 14966579351) (lf 14966579351)) (lf 1614019) (lf 195720318328900) (lf 3424579))) (node (node (node (lf 684626317392527492) (lf 3375481) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167055019) (lf 129207314800843) (lf 1135037413930401964)) (node (node (lf 117108257235091) (lf 10201653272) (lf 117108257235091) (lf 117108257235091)) (lf 103366241058964) (lf 119311307415701) (lf 140203706269886)) (node (node (lf 10404224882845128286226) (lf 128653061865496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021021) (lf 8389304397) (lf 3227943)) (node (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (lf 117111747322053) (lf 1892455) (lf 3162443))) (node (node (node (lf 918828892453732484) (lf 3359103) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685025453) (lf 14027432133) (lf 110621361574202983892762670)) (node (node (lf 47832447000599) (lf 15301927012) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 237595) (lf 102266795671606) (lf 237595) (lf 237595)) (lf 8523341871) (lf 69825364418639) (lf 3375413)) (node (node (lf 55528894275619) (lf 139654620758136) (lf 55528894275619) (lf 55528894275619)) (lf 56630687883331) (lf 136904835916005) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 1477220814650114056) (lf 16040943819)) (node (node (lf 270353) (lf 12214902838) (lf 270353) (lf 270353)) (lf 16040583343) (lf 16040714439) (lf 2039929)) (node (node (lf 7896026205551422750854) (lf 13422960712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105016045559963) (lf 977398781112287384) (lf 3424531)) (node (node (lf 4228112407) (lf 139650460008506) (lf 4228112407) (lf 4228112407)) (lf 175926021685280) (lf 1892581) (lf 3162431))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (lf 58826892337187) (lf 1663051) (lf 8389500973)) (node (node (lf 10403111059) (lf 15704563818) (lf 10403111059) (lf 10403111059)) (lf 29140480991253) (lf 6107619411) (lf 2089087)) (node (node (lf 119309428007061) (lf 16912621692) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860077) (lf 122060489179290) (lf 3522841)) (node (node (lf 2214846489) (lf 138552693194836) (lf 2214846489) (lf 2214846489)) (lf 1613893) (lf 1603340847750348836) (lf 3227973))) (node (node (node (lf 368657) (lf 3473785) (lf 368657) (lf 368657)) (lf 1053944578930204834) (lf 1679437) (lf 8523735147)) (node (node (lf 99516339658901) (lf 12214919222) (lf 99516339658901) (lf 99516339658901)) (lf 34638307581975) (lf 118761551593620) (lf 2081016)) (node (node (lf 102814874558611) (lf 100067638165556) (lf 102814874558611) (lf 102814874558611)) (lf 1135011022429913260) (lf 6376087639) (lf 3457321)) (node (node (lf 10699336765825203077155) (lf 128658162139236) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 8412634141899923931268) (lf 1612349146650951718) (lf 3195219))) (node (node (node (lf 385055) (lf 3473791) (lf 385055) (lf 385055)) (lf 15906349229) (lf 1695823) (lf 140203773452495)) (node (node (lf 47832447049751) (lf 15704580202) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280857) (lf 122060287959238) (lf 3383707)) (node (node (lf 237589) (lf 119858981978166) (lf 237589) (lf 237589)) (lf 96114251522628260181950494) (lf 140202699612375) (lf 3506485)) (node (lf 55528894341157) (lf 118210990497987) (lf 136355080093924) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 128106595147973) (lf 1071986469458493610)) (node (node (lf 1450129) (lf 13422862408) (lf 1450129) (lf 1450129)) (lf 3691421747) (lf 5436465225) (lf 3080313)) (node (node (lf 18143619768329) (lf 14362484822) (lf 18143619768329) (lf 18143619768329)) (lf 104466222637210) (lf 1794139) (lf 3227925)) (node (node (lf 10805829787) (lf 125357748158536) (lf 10805829787) (lf 10805829787)) (lf 1597507) (lf 1925351) (lf 3350935))) (node (node (node (lf 581639) (lf 3539313) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 12175256455500821782594) (lf 139104127639781)) (node (node (lf 46732801122323) (lf 16912523388) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 6107586579) (lf 210015244501054)) (node (node (lf 7969822190145161576584) (lf 100065759117336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8389107757) (lf 745501) (lf 3277083)) (node (node (lf 2214830105) (lf 126458199326806) (lf 2214830105) (lf 2214830105)) (lf 55531042054213) (lf 15906676933) (lf 3227975))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (lf 4094009381) (lf 663629) (lf 7449927759)) (node (node (lf 6641530511650192507012) (lf 13422878792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036613654) (lf 52232641470535) (lf 3195139)) (node (node (lf 120407194820755) (lf 117659824472116) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 6376054863) (lf 3195179)) (node (node (lf 11476983971) (lf 128658296356966) (lf 11476983971) (lf 11476983971)) (lf 1630279) (lf 15638257831) (lf 3424597))) (node (node (node (lf 1302673) (lf 1105925) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 6375989323) (lf 1076488969238724782)) (node (node (lf 100615582834835) (lf 16912539772) (lf 100615582834835) (lf 100615582834835)) (lf 136351858458776) (lf 122060220711062) (lf 3178765)) (node (node (lf 12684861595) (lf 136351656640566) (lf 12684861595) (lf 12684861595)) (lf 140200551866543) (lf 140202699579599) (lf 3424567)) (node (lf 125906229502117) (lf 127008023060679) (lf 1925227) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (lf 3691307043) (lf 8486466154191170060422) (lf 13355938164705535279146)) (node (node (lf 1695879) (lf 1089553) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 14027448523) (lf 24696963180)) (node (node (lf 100615985488019) (lf 12080021521) (lf 100615985488019) (lf 100615985488019)) (lf 34638576115755) (lf 119311441666201) (lf 3326221)) (node (node (lf 1302559) (lf 117660227125306) (lf 1302559) (lf 1302559)) (lf 1144019321196298414) (lf 1144036915530023070) (lf 3391803))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (lf 162730271342600) (lf 128106595131529) (lf 7315742765)) (node (node (lf 5570207763) (lf 14630469637) (lf 5570207763) (lf 5570207763)) (lf 3691405347) (lf 114912791199888) (lf 136904835801273)) (node (node (lf 84122774184073) (lf 15435874321) (lf 84122774184073) (lf 84122774184073)) (lf 4094124085) (lf 6107586587) (lf 3227927)) (node (node (lf 12819095707) (lf 139651399532616) (lf 12819095707) (lf 12819095707)) (lf 11880072519325024026691) (lf 1053968771944300706) (lf 3506497))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 120410282221763) (lf 1135037413930598604)) (node (node (lf 83418980732527781374738436) (lf 1105937) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366442524836) (lf 46734814781461) (lf 17114718399)) (node (node (lf 32437673615379) (lf 119856968712216) (lf 32437673615379) (lf 32437673615379)) (lf 103916399665309) (lf 696349) (lf 3457315)) (node (node (lf 88521156264080) (lf 125358956118106) (lf 88521156264080) (lf 88521156264080)) (lf 125907571876035) (lf 128108474179749) (lf 3457353))) (node (node (node (lf 1417373) (lf 3473789) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 14027432139) (lf 61030076833839)) (node (node (lf 47830433718291) (lf 14630469639) (lf 47830433718291) (lf 47830433718291)) (lf 104465954168982) (lf 12617996332616565440534) (lf 3326211)) (node (node (lf 981886983952629915) (lf 136351522422836) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228309039) (lf 52232909938767) (lf 3457325)) (node (node (lf 6778298403) (lf 138554169589866) (lf 6778298403) (lf 6778298403)) (lf 56630687899719) (lf 15503777959) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 6912663591) (lf 40136939708425) (lf 15906726091)) (node (node (lf 927837191354318982) (lf 12080021509) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 14966972619) (lf 24696946768)) (node (node (lf 6715326495144419672198) (lf 12482723857) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11584825526706189451290) (lf 136903762026649) (lf 3260687)) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (lf 4228358177) (lf 6376005665) (lf 3195197))) (node (node (node (lf 1220741) (lf 3342703) (lf 1220741) (lf 1220741)) (lf 19864518664) (lf 8560262138234951729288) (lf 8389501029)) (node (node (lf 82814444134824463330082835) (lf 15435874309) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 92484965266054652776169490) (lf 6107603027) (lf 208915598770236)) (node (node (lf 101715094462601) (lf 16643981329) (lf 101715094462601) (lf 101715094462601)) (lf 33539064504365) (lf 14899962010) (lf 3424537)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (lf 13624729795) (lf 195720318328868) (lf 3490115))) (node (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167022243) (lf 129207314768067) (lf 1135037413527748780)) (node (node (lf 99516339626131) (lf 12080021511) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 14497259716) (lf 17114833145)) (node (node (lf 10404368998033204142098) (lf 136349643374616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971885) (lf 8389304349) (lf 3375401)) (node (node (lf 3422855203) (lf 138553095848026) (lf 3422855203) (lf 3422855203)) (lf 125907840344261) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (lf 15906250925) (lf 15906513101) (lf 140203773485287)) (node (node (lf 30238650327059) (lf 15435874311) (lf 30238650327059) (lf 30238650327059)) (lf 101717107974297) (lf 122610110881991) (lf 3482023)) (node (node (lf 2214830101) (lf 109963377180726) (lf 2214830101) (lf 2214830101)) (lf 8523341855) (lf 69825364418591) (lf 3391797)) (node (node (lf 3557138469) (lf 139654889193596) (lf 3557138469) (lf 3557138469)) (lf 56630687948871) (lf 136904835915977) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (lf 88859811120685952352403462) (lf 1477224663142154248) (lf 16040943787)) (node (node (lf 663569) (lf 12482723845) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 16040845519) (lf 3080313)) (node (node (lf 1253401) (lf 14227767313) (lf 1253401) (lf 1253401)) (lf 103916399583387) (lf 1117012018962530456) (lf 3522835)) (node (node (lf 6375596055) (lf 116561655005256) (lf 6375596055) (lf 6375596055)) (lf 175926021685280) (lf 1925349) (lf 3277119))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 58829979623499) (lf 68726792429645)) (node (node (lf 84672462880915) (lf 16643981317) (lf 84672462880915) (lf 84672462880915)) (lf 33538661720085) (lf 5839151171) (lf 69826438225983)) (node (node (lf 6789122479188201341064) (lf 17046683665) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094074925) (lf 745557) (lf 3162395)) (node (node (lf 2214846489) (lf 139652204838996) (lf 2214846489) (lf 2214846489)) (lf 55530236715075) (lf 15906709733) (lf 3342661))) (node (node (node (lf 630801) (lf 3506553) (lf 630801) (lf 630801)) (lf 1053944579064422562) (lf 5167996997) (lf 7449960527)) (node (node (lf 117108525703317) (lf 12482723847) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973036711974) (lf 14295793812) (lf 2064632)) (node (node (lf 120407060603027) (lf 102266661453876) (lf 120407060603027) (lf 120407060603027)) (lf 1135011022429913244) (lf 6376087631) (lf 3506473)) (node (node (lf 11208532131) (lf 136354743648356) (lf 11208532131) (lf 11208532131)) (lf 8412670170696942895236) (lf 196819494158374) (lf 3342675))) (node (node (node (lf 647199) (lf 3506559) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 5436465223) (lf 140203773452463)) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717040857240) (lf 122060287959190) (lf 3178761)) (node (node (lf 499741) (lf 125356540198966) (lf 499741) (lf 499741)) (lf 105015911309487) (lf 122610245099679) (lf 3522869)) (node (lf 88255274414894044026257412) (lf 127007083520195) (lf 128108541542600) (lf 3211615)))) (node (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (lf 819750800901554310) (lf 128107668906183) (lf 1941613)) (node (node (lf 1712273) (lf 14227767301) (lf 1712273) (lf 1712273)) (lf 3959857203) (lf 663631) (lf 3080313)) (node (node (lf 1261025489527685140) (lf 14630469649) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 855787295844155546) (lf 6376087635) (lf 3277077)) (node (node (lf 10805829783) (lf 126457259802696) (lf 10805829783) (lf 10805829783)) (lf 4765294659) (lf 1892547) (lf 3375425))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 12175328513094859710530) (lf 139104127639757)) (node (node (lf 29139004497941) (lf 17046683653) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 102157552558725185994768402) (lf 1720444884026638398)) (node (node (lf 7969822190145161560200) (lf 102264782405656) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8389107741) (lf 8389353557) (lf 3359007)) (node (node (lf 270365) (lf 128657222615126) (lf 270365) (lf 270365)) (lf 55531042086981) (lf 15906676901) (lf 3342663))) (node (node (node (lf 1679505) (lf 3375485) (lf 1679505) (lf 1679505)) (lf 7315234853) (lf 7315529805) (lf 7449927727)) (node (node (lf 7822122132367603810436) (lf 14227767303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015777091751) (lf 52232641470487) (lf 3219847)) (node (node (lf 120409073901723) (lf 119858847760436) (lf 120409073901723) (lf 120409073901723)) (lf 4228341815) (lf 8523604055) (lf 3244331)) (node (node (lf 1368227) (lf 136354877866086) (lf 1368227) (lf 1368227)) (lf 47833655337027) (lf 131407277777063) (lf 3473749))) (node (node (node (lf 1433745) (lf 1089543) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 7449731147) (lf 1144045712696787118)) (node (node (lf 118207768879251) (lf 17046683655) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 119311441764553) (lf 3195149)) (node (node (lf 10805813397) (lf 138550679928886) (lf 10805813397) (lf 10805813397)) (lf 140200551866527) (lf 140202699579551) (lf 3473719)) (node (lf 810742502000967812) (lf 127008023044291) (lf 61030211084363) (lf 3440993))))) (node (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (lf 6912532515) (lf 8486466157489704943750) (lf 1630362445917274154)) (node (node (lf 1433759) (lf 1187973) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 14027448519) (lf 202317522370640)) (node (node (lf 118208171532435) (lf 12080783412) (lf 118208171532435) (lf 118208171532435)) (lf 94902964506261946789871642) (lf 136903762043033) (lf 3162383)) (node (node (lf 2214846487) (lf 119859250413626) (lf 2214846487) (lf 2214846487)) (lf 1144019321196298398) (lf 1144036915261587614) (lf 3440955))) (node (node (node (lf 303109) (lf 3309933) (lf 303109) (lf 303109)) (lf 19864535076) (lf 8560262142083443769540) (lf 68726792478821)) (node (node (lf 1812127763) (lf 14630821978) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 114912791167120) (lf 136904768684216)) (node (node (lf 101715094462613) (lf 15436226662) (lf 101715094462613) (lf 101715094462613)) (lf 4094124077) (lf 12765570287405265141786) (lf 3277079)) (node (node (lf 14966579355) (lf 117661971955796) (lf 14966579355) (lf 14966579355)) (lf 13356277955) (lf 1876069) (lf 3522881))) (node (node (node (lf 4899151881) (lf 3539315) (lf 4899151881) (lf 4899151881)) (lf 129205167038635) (lf 129207314784459) (lf 1135037413930598572)) (node (node (lf 83418980840616371454885892) (lf 1187975) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366442524820) (lf 5704818709) (lf 17114587327)) (node (node (lf 50031738740763) (lf 125354526933016) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021045) (lf 1024077) (lf 3522851)) (node (node (lf 1335331) (lf 126458467762266) (lf 1335331) (lf 1335331)) (lf 117111747289283) (lf 130307497435301) (lf 3490121))) (node (node (node (lf 1679517) (lf 3506557) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 13758980293) (lf 69826438291535)) (node (node (lf 30238650343447) (lf 14630838362) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 1540282755446358038) (lf 3350935)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 4228309023) (lf 69825364451415) (lf 3440943)) (node (node (lf 29140078338083) (lf 139653681234026) (lf 29140078338083) (lf 29140078338083)) (lf 47834057990211) (lf 131407143297191) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (lf 56628003266595) (lf 44535120437257) (lf 15906726059)) (node (node (lf 1187857) (lf 12080685108) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 16040714443) (lf 679987)) (node (node (lf 7895918115861830975622) (lf 12483436602) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11584834533905444192282) (lf 136903761928345) (lf 3293455)) (node (node (lf 4228112411) (lf 136351925076026) (lf 4228112411) (lf 4228112411)) (lf 175926021685280) (lf 663585) (lf 3277117))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 8560262142083443769480) (lf 7315693645)) (node (node (lf 10134659219) (lf 15436128358) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 5704933443) (lf 16980484285)) (node (node (lf 119309428007063) (lf 16644186232) (lf 119309428007063) (lf 119309428007063)) (lf 33539064504349) (lf 122060489179290) (lf 3473689)) (node (node (lf 8191210140627843104918) (lf 128657088397396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630403) (lf 195719848296484) (lf 3178821))) (node (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (lf 837765199746654370) (lf 981897982156300482) (lf 1957999)) (node (node (lf 117108525670547) (lf 12080701492) (lf 117108525670547) (lf 117108525670547)) (lf 34638307680295) (lf 118761551593620) (lf 17047716088)) (node (node (lf 10404369013426501156891) (lf 138548666662936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100905971869) (lf 12839492371139302883356) (lf 3408169)) (node (node (lf 2886000675) (lf 139652607492186) (lf 2886000675) (lf 2886000675)) (lf 125908377215173) (lf 196819964190790) (lf 3244363))) (node (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (lf 12684992677) (lf 15906480325) (lf 140203773485263)) (node (node (lf 47830836371475) (lf 15436144742) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297269) (lf 122610110881943) (lf 3514795)) (node (node (lf 270365) (lf 116560447045686) (lf 270365) (lf 270365)) (lf 69823216705591) (lf 105785658223678075989245982) (lf 3424565)) (node (lf 6778363941) (lf 98530627489893313900199942) (lf 136904835899593) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (lf 100617059360931) (lf 1477224663142137864) (lf 131407411765419)) (node (node (lf 1187977) (lf 12483338298) (lf 1187977) (lf 1187977)) (lf 11879694480) (lf 8781650092566125297862) (lf 3080313)) (node (node (lf 18143619768341) (lf 14228267092) (lf 18143619768341) (lf 18143619768341)) (lf 105015911211163) (lf 1117012018962432152) (lf 3178773)) (node (node (lf 6375858207) (lf 117661166649416) (lf 6375858207) (lf 6375858207)) (lf 21475344416) (lf 1876163) (lf 3309887))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 58829979639883) (lf 68726792429613)) (node (node (lf 1220629) (lf 16644087928) (lf 1220629) (lf 1220629)) (lf 1387141674136125476) (lf 5839151123) (lf 210015244632158)) (node (node (lf 7969714099905612644488) (lf 17046839422) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094074909) (lf 745549) (lf 3195163)) (node (node (lf 270367) (lf 119861129461846) (lf 270367) (lf 270367)) (lf 55531042021443) (lf 15638241477) (lf 3162439))) (node (node (node (lf 9887797121271134814212) (lf 3539321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1417261) (lf 7315497035) (lf 7449960495)) (node (node (lf 117110136316053) (lf 12483354682) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973036711958) (lf 118761551593620) (lf 3162371)) (node (node (lf 120409073885339) (lf 109963242962996) (lf 120409073885339) (lf 120409073885339)) (lf 1135011022429847708) (lf 8523604059) (lf 3522857)) (node (node (lf 11476967587) (lf 138553766936676) (lf 11476967587) (lf 11476967587)) (lf 8412670172895966150788) (lf 1612349146650951718) (lf 3375445))) (node (node (node (lf 647215) (lf 3539327) (lf 647215) (lf 647215)) (lf 1433647) (lf 7449747535) (lf 1144045712696983758)) (node (node (lf 84023517438318590189256710) (lf 16644104312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136351858475188) (lf 118761685827734) (lf 3211529)) (node (node (lf 10805813403) (lf 126456051843126) (lf 10805813403) (lf 10805813403)) (lf 105015911309471) (lf 140202699612367) (lf 3359031)) (node (lf 99517413499043) (lf 118211393167559) (lf 136355080093896) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3359083) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035923583015338118) (lf 128106595147913) (lf 7315742821)) (node (node (lf 1204243) (lf 14228168788) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 663629) (lf 16712016089)) (node (node (lf 1261021641035644936) (lf 14630920282) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103366643761306) (lf 6376087627) (lf 3326229)) (node (node (lf 12819112095) (lf 128656283091016) (lf 12819112095) (lf 12819112095)) (lf 5033730115) (lf 1892515) (lf 3408193))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (lf 10994736881380318609451) (lf 12175328519692063703115) (lf 139104127639725)) (node (node (lf 46732801155093) (lf 17046741118) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447589) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (lf 68723570810925) (lf 8389353549) (lf 3440927)) (node (node (lf 270361) (lf 136353804124246) (lf 270361) (lf 270361)) (lf 97926090784102505085681668) (lf 15369543845) (lf 3375433))) (node (node (node (lf 1286277) (lf 3391869) (lf 1286277) (lf 1286277)) (lf 7315365933) (lf 630853) (lf 8523735119)) (node (node (lf 7822230220957683957892) (lf 14228185172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015777091735) (lf 47834326425623) (lf 3227907)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (lf 4228341807) (lf 6376054815) (lf 3260715)) (node (node (lf 1400995) (lf 138553901154406) (lf 1400995) (lf 1400995)) (lf 56629748359235) (lf 128108608413863) (lf 3490133))) (node (node (node (lf 1695889) (lf 1106053) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 6375989319) (lf 1144045712428351662)) (node (node (lf 100615985504407) (lf 17046757502) (lf 100615985504407) (lf 100615985504407)) (lf 34638710399027) (lf 136903762043093) (lf 3244301)) (node (node (lf 12684894365) (lf 139650191573046) (lf 12684894365) (lf 12684894365)) (lf 140200551833775) (lf 1144036915530088654) (lf 3506487)) (node (lf 1026915284114751620) (lf 127008023109831) (lf 61030211084331) (lf 3473761))))) (node (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (lf 3691372583) (lf 1646665) (lf 1630363545428901930)) (node (node (lf 1695903) (lf 10200743941) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 14966989007) (lf 202317522370640)) (node (node (lf 118209782145171) (lf 12214255633) (lf 118209782145171) (lf 118209782145171)) (lf 11584834534455804051498) (lf 136903762026697) (lf 3211535)) (node (node (lf 4228128799) (lf 125356808634426) (lf 4228128799) (lf 4228128799)) (lf 1144019321196232862) (lf 778321) (lf 3522875))) (node (node (node (lf 565253) (lf 3342701) (lf 565253) (lf 565253)) (lf 162730271342600) (lf 7969930299079227113608) (lf 59930565189709)) (node (node (lf 3422740499) (lf 15301640197) (lf 3422740499) (lf 3422740499)) (lf 3959840803) (lf 114912656949392) (lf 2072701)) (node (node (lf 119307280507029) (lf 15704342545) (lf 119307280507029) (lf 119307280507029)) (lf 4094124061) (lf 122610245001371) (lf 3375385)) (node (node (lf 12819095703) (lf 119860995244116) (lf 12819095703) (lf 12819095703)) (lf 13624713411) (lf 59930162274341) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082649251) (lf 120410416439491) (lf 1067481769849749676)) (node (node (lf 99516071190675) (lf 10200743943) (lf 99516071190675) (lf 99516071190675)) (lf 101167217803412) (lf 1531270608053633044) (lf 140203773386943)) (node (node (lf 50031738707987) (lf 126454038577176) (lf 50031738707987) (lf 50031738707987)) (lf 139100906021037) (lf 1024029) (lf 3178789)) (node (node (lf 2617548835) (lf 128657491050586) (lf 2617548835) (lf 2617548835)) (lf 125908377182403) (lf 1062977070777794724) (lf 3539273))) (node (node (node (lf 1679533) (lf 3539325) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 15906480331) (lf 69826438291503)) (node (node (lf 47830836387863) (lf 15301640199) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 1540278906820018198) (lf 3416479)) (node (node (lf 1946378261) (lf 139650057355316) (lf 1946378261) (lf 1946378261)) (lf 8523341879) (lf 52232909938719) (lf 3162419)) (node (node (lf 55528357404707) (lf 138555109113976) (lf 55528357404707) (lf 55528357404707)) (lf 56630151012419) (lf 1071984270166769830) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 1477224663142154308) (lf 130307900137643)) (node (node (lf 139273) (lf 12214255621) (lf 139273) (lf 139273)) (lf 16040452263) (lf 14966972615) (lf 24830951474)) (node (node (lf 7896026205551489900678) (lf 13422362641) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105016045559979) (lf 1117012018962530504) (lf 3326223)) (node (node (lf 6375596059) (lf 138550948364346) (lf 6375596059) (lf 6375596059)) (lf 21475344444) (lf 193520355377184) (lf 3309885))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (lf 32438613270563) (lf 8560262142083443753096) (lf 7315693613)) (node (node (lf 10403094675) (lf 15704342533) (lf 10403094675) (lf 10403094675)) (lf 33538661834789) (lf 5704933395) (lf 16980476092)) (node (node (lf 101715094446217) (lf 16912449553) (lf 101715094446217) (lf 101715094446217)) (lf 68723570860085) (lf 14698496154) (lf 3490073)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (lf 1663171) (lf 1603340847750348836) (lf 3195205))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (lf 1053937981860438178) (lf 1053955576194228418) (lf 7449960551)) (node (node (lf 117110136283283) (lf 12214255623) (lf 117110136283283) (lf 117110136283283)) (lf 30239992635415) (lf 14497259668) (lf 2081020)) (node (node (lf 120407194837147) (lf 139648178307096) (lf 120407194837147) (lf 120407194837147)) (lf 851282596235411612) (lf 1826911) (lf 3424553)) (node (node (lf 3422871587) (lf 126459138850916) (lf 3422871587) (lf 3422871587)) (lf 125908377247941) (lf 196819964190758) (lf 3342667))) (node (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (lf 15906218149) (lf 1062963875027697860) (lf 140203773485231)) (node (node (lf 47832446984211) (lf 15704342535) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297241) (lf 122609976533143) (lf 3547567)) (node (node (lf 4093878293) (lf 117659958689846) (lf 4093878293) (lf 4093878293)) (lf 69823216672799) (lf 122610245099727) (lf 3473717)) (node (lf 6778429477) (lf 98531217785703672605851654) (lf 1117020816129425608) (lf 3178845)))) (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 119310502125765) (lf 15772246187)) (node (node (lf 1319057) (lf 13422362629) (lf 1319057) (lf 1319057)) (lf 11879678096) (lf 1712209) (lf 3080313)) (node (node (lf 13745439023113) (lf 14362001425) (lf 13745439023113) (lf 13745439023113)) (lf 104466222637226) (lf 1117012018828214424) (lf 3195157)) (node (node (lf 86441664369572614550798358) (lf 119860189937736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 21475328032) (lf 1876131) (lf 3326271))) (node (node (node (lf 319495) (lf 3506545) (lf 319495) (lf 319495)) (lf 58827831861283) (lf 58829979607107) (lf 110016824868412175078228012)) (node (node (lf 29138736029715) (lf 16912449541) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125460) (lf 6107586627) (lf 210015244632126)) (node (node (lf 7969822186296669536392) (lf 98966247473176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107765) (lf 1024091) (lf 3244315)) (node (node (lf 2214830105) (lf 125358687682646) (lf 2214830105) (lf 2214830105)) (lf 55530505183301) (lf 15638241445) (lf 3211591))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (lf 3020251173) (lf 5436448837) (lf 8523735143)) (node (node (lf 117110136348821) (lf 13422362631) (lf 117110136348821) (lf 117110136348821)) (lf 1396146124410372118) (lf 1761367) (lf 3187075)) (node (node (lf 102815008776339) (lf 116560312827956) (lf 102815008776339) (lf 102815008776339)) (lf 1135011022027194524) (lf 6376087583) (lf 3162411)) (node (node (lf 1351843) (lf 139653278580836) (lf 1351843) (lf 1351843)) (lf 8412670172896167501956) (lf 15638257863) (lf 3391829))) (node (node (node (lf 9961593105864873607174) (lf 57349) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 5302214727) (lf 1144045712696983726)) (node (node (lf 84023517546408279781031942) (lf 16912449543) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136351858475160) (lf 999917878962077846) (lf 3227913)) (node (node (lf 10537361557) (lf 128655075131446) (lf 10537361557) (lf 10537361557)) (lf 140200551866551) (lf 140202699612319) (lf 3408183)) (node (lf 125906229436579) (lf 127007486189767) (lf 136355080077512) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (lf 1035927981061849222) (lf 128107132035269) (lf 8389501035)) (node (node (lf 1543675923) (lf 14362001413) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 663625) (lf 16712016057)) (node (node (lf 1261025489527685128) (lf 15301640209) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 104466155389082) (lf 6376087579) (lf 3162391)) (node (node (lf 14966595743) (lf 136352864600136) (lf 14966595743) (lf 14966595743)) (lf 5570601027) (lf 1925315) (lf 3440961))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 120410416455883) (lf 139104127590605)) (node (node (lf 46732801187861) (lf 139271) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447573) (lf 5704933445) (lf 1720444884026638398)) (node (node (lf 32437673631771) (lf 116558433779736) (lf 32437673631771) (lf 32437673631771)) (lf 95509714816837451367415836) (lf 696397) (lf 3522847)) (node (node (lf 88521290514576) (lf 138552827412566) (lf 88521290514576) (lf 88521290514576)) (lf 97926681079912863791333380) (lf 130307766132933) (lf 3408201))) (node (node (node (lf 1417349) (lf 3416479) (lf 1417349) (lf 1417349)) (lf 11068532865973856059428) (lf 7315497029) (lf 8523735087)) (node (node (lf 7822230220957885309060) (lf 14362001415) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101717107859607) (lf 52232641372183) (lf 3252619)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228341791) (lf 8523604047) (lf 3309867)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 47834058006599) (lf 16040911047) (lf 3539285))) (node (node (node (lf 1302663) (lf 139269) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 7449731143) (lf 7449976913)) (node (node (lf 118208171548823) (lf 10200743953) (lf 118208171548823) (lf 118208171548823)) (lf 34638710399019) (lf 119311441764505) (lf 3260685)) (node (node (lf 12684861589) (lf 109963645616186) (lf 12684861589) (lf 12684861589)) (lf 140200551833759) (lf 1004422578034032798) (lf 3522871)) (node (lf 1026919682161262724) (lf 7896134315035445444742) (lf 1630363545496281162) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94011876b0fae2caa539c027004a008c0108a4d09ea1a941ec848f15be225c20887bf0dce1dac15c8a730532223a56fcaf504022b7c172888e94e729c44498a7305c52cf654782ba8dbf000444385050bba222c070802500460bbc447829905721da4378886909e6153c56b88bb0d9615c436f88b695af0d9c35c4a9387c6156c581887f94c613823f2c84f0fc91d3e43587e08bbb1774000888705e203844408879003e21fc34e874f11762a4c4478ac714b20dfc1008af5009a04e409b817b037d2a4e000888705e203844408879004a008400f822b0e9a1b9c3eb8acd1136035409b804d0bd62b5c57a474f8bba21fc070874f0d3a000444382f101c2220443c801f160621a437887d5159a226c06a813709aa108c026487f8002221c1788a9311761b2c45b86a50a1621fa549c001110e0bc4070874f0d4a2876285889b159a2874581474f86b20d9c563888e8bbb227c00088870bba22ec3658b3d10fe22da2eec89f0002221c17885050d4a03843a7888f158e29641ac820115ea225c54985dc8e9f0094010836704561d2c3a786f10dd221a43cf86b90b120e5258dca5310092bd62f68b1b15e92cf62828b3b81aa133a59cc6b10d9d2c6e58d88a6966f2c3445347938e1620a43c9478b90b21e2a59ac3e30b992cce0678b3182ba02ca591c337116d2bae012802305322a82000c00115d622ca387c02700422c8a372c0770dca1c3a597c32f06112bf624f858e94ef2c5435a4751902221ac3de4001800203a407380e10ea11f1601380210e961d4c37886ed10d21f1435c84df08211d460de80210046048439686eb0ea21cac37487fb0e4e1bc4434888f004a2cbc4458afd066e22dc36588bb0ab61ae42c786b506d2126c32b8a7704452cbe012802114b208041134af195e21052549c0270042127c5494b2b85722c4e34684c690ef0e942004001913e0384595800109fa1a8444d83590a8222dc36588bb06ce0b8c4474001913e038400088bb0d9622dc43b8a4d10ff150444d48778ae21b7e29b88a280032cac0c88359113e038443f800110ee0d9c1b4888f01ee1c8c17486df04021c2458980770de22ab44348b2d1156178c27a4b2d8cca1ad2595c023004206f40908b298e561ba4593c79f07292c9644b8b23893e1052590c54f0b1d2c7e17686a4963b06f40904b1b96022c3258cc15d063d1d563778754962f213c3a74b1595162012589c02500421d2c1114b1183562c3e14683868bbb22ac2ee84f495b32b643a74b0d804e00942d64b0b93e21db2584c6570b992c1e32b85ce960b0ddc18c4b038ab61ae2580caef0e992bae0de802300422baa57fca8b0fed2bf601280230042048415d8afb95e61ca257cc28d0115287650e886895ef2bcc3ce4af5804a00841134af390be1daa578c7bf15df217c4034aed941a1d2a575c69702422ba64298ae790021cba572c3c909952b8e3ba8ae190d61e6a56fc75d15ad2b76374884c8e67215c3994adb909a2b66427879e95af082c4554ad58d72120435b473590b21cd2569c62b0b552a3634b8a8d0d712b4637888690d712b3e1a28318959b009c0118ac89597214440b85ce959312a42634ac785da0b8a562c6eb0ea12b0e347876910d620ea560c56f157f11242984abd878a132a55dc64100d12ae637888690d692ade4258ab590be2172559c4fd0d4928d651a886895631b9c4094aaf8aaa1ae2556c54f09e529e653c8750955715cc27c47738dde1dca554c7d7154f1b9c552c84b0d2d2a8e546869695431a644258a9f90be1dac15c4a9d8dda1f7254dc3d909e92a662638a97901620d43ed4a9590be1f5a549c657082a1adc54587bc952316b4547ca230edd2a364248a8b90d621a2544ca5310912a1e2d68a8594621a62541c84d1503213c4184a7f8ae213e253ec3e10b9929ee3e18a79906a214253bc87f000621dc53ac07704261c243a4c8470e911e06378878094e7220443c837506e6022a538c29b14df009401182b894db0fe452d4a6b8456299e533875094d31bb43e24a678dd6214434d4a6587d6138424085cc94c71f94427886e8f73211c3dc4a6187c610422b1c4b10ac6297e1f584e094bb0f642e64a5b89f613d2517c699145e1daa52cc2ed05c91d761fc850109e91ce639c88290eb9295e14d832f0569295614c820b0572174c3b48a5390d62042528c3b90b59293e06784ce949b13f42794115853221a443786f10dd21da43cd8779056e0e4408a82d4949719cc248808a949318743004a4783be0b22522c6250bfd290e42d881d90d62072520c59d003928fe233826500d128f6123831e9477119c2974a39844a28de4088a3590d61d2a519c23f063528c64038a2f90be212a516c0f101de27e2515c77b102f20d440b4a2986f615ec3644a27863206ac2954a2582ba14aa511c6eb1015288607482d4943f082c1694a1d8de21f52508c00903e2284250dc349140d1c1e28184f48df71c1c36dc0550db61bea50cc64f0b9d285e36b80b9142b1b540044a138012284602a86d510ae1be2507c69905a62124506c86b0ee9282e3f086f110921a4a504c8110b99281e31e863b00d128162248a038aea14a2500c36d0d6d27fe31589fd866e1aaa4fdc3f909e127e6107821113ef002403b86d910b21c1a4fac70700ed27ce05a80b293e31ba443049ef820213d24f6c0d509a1) (q (ReplayFast.packedGroup 6 0x4644948b910de321a43788baf900a16aa5c9c6610b992e463658935171b19443ea4b87823224a44988625175a2184553c6e9101216aa3eac55b0d6904660ef81190dce1ca43ce8767125a2a9c0f789050faa0b1c16180b506420d145d5893112322e1c4808ba701c203a448482e306b20e360de838c970f142c5d447d583be07bc482805900ae24345c880b5175624645c389010a1614340938915122212a41dc84c70faa1bc441d8b9312120b0c1718b8d06a92e1e5c880b5175624640ef807b00f2016402b8ba701c203a4161890906aa2e1c1714bab8a0214144888901037a2d0a5c8c1df058d2a9e3b386a1125927c64f88808909b0bb416147d7893e1a023c4c49f0d151d9e55381188df30f8c2e941b98cc2173a08cc92910ba06e449687d702321be45cd89008e5f1e7c5bf46f986421a6442686e90f3e07bc4828baf05d624241908345121a1b561ad838e82331b540f7890503be046448086ed81aa0b2208cc1ef120a077c16481b9125a1a6442986ed0e5e02d408c8b1c85570edc2d4411983de2e4449481b9125a1a6442986ed0e5e02d45d380e901c62134374879f03c607b441e88070b4a2304440808d02322e641ca82ab173e24c45d5868f0df21b5e2598a14855724a4440808d05fa0aac3b386d70df21e245d58173067d2eae312833b0b52117402a4ba7837a046a3ebc1ef120a077c3eb82c2972b03a45bcc35b05a91f5e0ef81ef120a1b543eb890103722e6c49647d781aa0b1a36ac1b9172207bc48281e303da20f440387d712522454313891509ae077c28984a91182220404685410a8624c402a86f90dae1b545ca8b7905860ed41a28009121a0aa43474b9582620bac1648b9512112e46403892912322e4430e8ba6972324645c881b903de077c5d58915176a2ede2a08930976b077c40381ef03da078c0dc891917222eac48a89051252015c4428bb5057e036c04e8627118222040468bb7076a2eee00486d50dae2ee637c854300a92ede5d885a8976b06e449681df03de24044828b9b05912eae4808919125a12f427d89110d2e213442986e90dda1e7c3978bab05ed2ece1d884d29763186c3574baf92622eb631286aa9757011448288c111020b2c0de8121023e02d404f82c906420e440c880f70e3e1b5c38a817101892e8610585d2972307bc482885d03be24a45d089310c4a2e425d4c54112292e9e28184ff12222d4c48a4ba183de24140f181ed100e1f5c0ef8929118222040468ba11202140c27f8911122a0ee431382c7016a131c5d2c543174712b42578a12974306e449685a517362e7e02d8059173b191c3574b9b86422e62313c627077616a25ccc1bd172f1a6c42686e917131e7c1cb41b9900e24a40dc8b828eeb1dd4435872696f312a426383b3816a0b1a0dcc1ef120a078c0f6883d03be2304440808d00ae22145c2891903722444283850d122a0eec1da84a90a86015437c86d70daa002404e80db058e0bb448482a50d1d06e61dc89150a16240402283b3076e2e1448c85a703de24140f181ed10ba20f40ef849f03722de44848b8917220b0c4988b95868a24345c9c2a10d1d2e260de8b8897231aac5c7c32105852de62858079118a0bb416382c3019e0c840868ac716f22e3603d807917192e1e36583868373142c48089191182220404684b500121b5436b86f900aa06e45c489011232077c03d8079118a2e1c48482c70586033c190810d0d562b1c4988b8d8d960d141c34b8b90621a2a5c4c2ed12122e1e074811f0d162a06540872a970b140427e8911077224525c1c61d0b512e061ac82e88db3216436c4b7f837a0e5a5bec1bb0df71bec03b4b7b84b20e3a5bcc6ab12612dde1ec84e696eb03a42734b7384b20e5a5b8c0e905ad2dbe3a8840e96db0f8c24f8681105a28264358a0896d70a6416a4b698c0e180422a843896cf06d41b2839496cb12a448c4b6381760ada564c0bd15912d860de858e96bf0c8c1c84b5d81c213e25adc1bd023d2d6614d832305692d5e37c805496ab07bc5284b4f8a9e15545a74ab7956e1a5a5a9c3b90b512d4654285a8969f14a448e4b4d853e28525a5c6e710ba27f25a4ca990b51285636b8a14968f0f8c2704b45817a0ada35dc3610d751f2642b87c886a70e9c23283d486a30d4c0318350968701140904b41938213f44d94b2396461daa59fc4ff09e92cae56e86928f8720d43e14aa995522b32592c20105a52986013802114c12bd654a884a943b28741114adf86ce1ada535c3cd09a12876012802114d51f7610082e48f8b141435246df8bda2cda2eec61b0d0d088e45986df0bba222c0008887004a008c111850b0a1a226c44b8acd165615043ee86e7116e1bb43fc86cb0ee222ec15d849f143a156c1c5858e84472b7c111888f15ea226c2a088b70d961f143524af58446223c56f85dd11161a9459286cb0f8b22ec070802500420b8c172835904022bd444b87c5044d2c960128023116e0cdc15d876d0dd221844ff84cb0b6a229a111c5dd1116009401182229647217c3a64adf8bba222c0008887004a008c177888f04470a6415c87690ed61bc4373883b10d21d343ce822311762b5c26d868e84470094010822305a21b2c591838e94e7156c56b46df916617744458001110e038444f85050dbe29cc44d8b2b0dce1efc01380210d4a2b7c5924b2b804e) (ReplayFast.packedGroup 6 0x27e601b89f89807193c59a4a4b8082292a07ac03501e9030e01180c2818b008c06241f3804a07ca07bc03501ed03ce01a80f2842700dc10943ed80720fb21f7c03907dd0efe01383be877b009c1de40478042011a060c023018121de2f68be6894f141460144a5808221da251c09b09491016020840487ff01041ff44038082100a200c04108010f4e01783d2809b00ec02642978136129a14ac09b0945036601580d881b700ac06d40dd8056037204cc0990529070604c8296812f025c0e04049807601220e1c0970385012e01d804a821700f4085410d807a0432087c03d021d086e01f821a822300f408840df8056037a0dfc097037d087e01f821e843b00fc10e43d5805e0f521e8c02f07a10f5e01783d683fb00b40fe41ff805a07fa0fdc02d03f531962328c6486a700bc1a94b7785b20b54100868d16ee179a673c06706ad3396224852899c721a435b440988121a02670c2d319bf2f7c35b4cdd88921252411c8351045183e307852e8edb213c3b64cdb8c3e217240fc85f103d33661e585c690bb1a5c42e884a99af069418c4cd5848a0c5a382c70500ed334e132824e99a3125c2c74ccf84fe09f4169436f86de158435c4ccd82e20ada380c0550fea1c02665cb2b1061332630f86aa998f14dc4d34cc5853203a416b8bd509d1326664c86808f271e4c03b46d98db200223d8c8470f61330e124831699831a345cf47af90b21eba65fc61d135932f624b83d9085932ee0ec83169973164c2cb8cb7849e0c5a65ac8690d0532ce074893e9963298c5cf485d90be21743554caf8c9a1b22656c20f0b9d32ae2aa8ca98cc21ad2653c24b062d32961d885ac9947187c4d64ca18ae21b2264fc3d918112a2654486929813125c21348119812204264ec4b1134d326e3418c998d56325e55a882e8c8b01dc38286f28c87190c03386448f6b215c3da4815909e20542e74c95842e0ba2649c06500c6191a1c2c1a7035629321c1c385010a0e0a570c1bd173e0e443f0cae10fc132461f18693178a13a2647cc0b1401323662086b69887310c40a4c8b8516093a644c5590b1e11cc2704c8780ca019c1a74c8185de04046408c858272320e20e84f4990305ec0df819f09e531fe0d5838698fb127c327861f0d0131ee34a8a890ba531e616382c302fe036a63bc329131531d61508c7386b60b4a41ec83d0d1d314e1058c530b992be601f8af898e300ac01784d095f72bec15b4c6f85360a644b44c6d89fa133a633c1ef18ce2fc2635c8f5011531a60d384f88e0b215c3824c67951e0ad2632c3a7089d318e4e48507132d2c6e2e68b1b0b512f463478bd109c13186015802f09a5317e0f58333053a0ad262ec07701e61c2c414872498b70d643644c5985360ad262bc37705d13156365893498a728ac1694c518532288260bc09b012a0f641f18c16989f18ac2d44c4d808a104a3ecc84f0fb120264278808989721bc395c84f0e55310662088709893185c29847c1909e1f02623c4fb13f531163308be28eff1e9c3bf4c43909e21bc35b4c41902e173261fc617063d30f632b8651124a16644944a7b94f6103a61dc62b16a530e61ac86b6986f02c418c4c3587c630ce27085cd1863205c3f34c2f90661e82616cb0917ba1ae2615c6570dd22c22614c61d0f11309e4388c258d1220ce41a883298470f8c610c49f081d307e1b086b6983b195c1f1887f0d69306e0748b9f06ce2f5416a4767925218743b385aa98330b5451682d28e131c2403b47ff90021ffa60bc427122130561d885a89487290c3004c1385ee0b1230ac615089d304605a82b6981f1d3c3fb4c0d80fa01e42c24c0b8d0221a64348c0990d620b2603c0d50275301655a87f89807025c04a810118030bbc09c4bff8c9e17325fec0e115352fee14c82b497e702d45f94bf9819e0b225fbc101167d2fd617a80d505ed2fce1d884d097e307bc2d54bef8c260c7a5f6caa30d691ba640a86e917d721bc35a4be98c3616a25f3c5010d492f9605e82b897c7082c2e74ab184161a3c2e78ab110792f861b38ad705a62f7e4378779909e1de25eec86f17b7213c40a4bd983de0ad45478a5097af0c8c1844bd58fd220043be4bd3802e00642d14bd18fc6217c41e4bcf8136025403e88c500b6221420283d50851290646288850b3629025e6c1ef0b592f2e1058228979312a450584e4978b1d3c4244b9f81d21392405c935125204644054b918d9624c253bc6510d69202e2ad861d0ca229dc2d5476b9252046430e86f1125218745c88bc48dd7046449480b5173e24043b58915100e14142868919122212a41dc84c70fb61bac40585af8c3a16ba5e3ca8514a1201e496892902321b9e349884b0dce201c5dac61d0b551dae05a8bb51262142c06a892d120a1a4c42586e70ed6201c2d5861b05762f0619086ae976b18942a089150a162ed25cfc11917822e7c5de892d178b046449885ab100e1b9c4178541122a141c3c48910978706f457e4bb5977a24b25cfcbb50b4a2e7a5e0cbb51252186c31286af12612abe1b08aae976b24a430e8bb4977f0d841c64bb5976a24b408c8bbd950a16aa5dac113016a046403e805b00ae22145da891909fa2e1448a80db003202bc2278bbd0b5e202c37587db098e12ac297891c977b18744944bb592522e1e30e8b868f4b21d41c886ef8dde1e925c3c321170e))) (q (q (ReplayFast.packedGroup 6 0x10ee21d87cf00aa22fc0044de3832a15644fa4a2f945e0ada6f0c01310792bae575888e9bbf34e40614ddd89d2138405480f29bb727c43554dd9813e12d4272402380460084000811c9baf040409b4dd5879a132a6e9c3c7099530465798c11099d37462828d669b9f205c3a0487f88fe13822b4c56910fe2cb26e6c65712bd372e32889609b9306f449b4dc787b2103a07bc55b1b45029605280f69b8b1dc4573876f0f8602f402283b91686163420a4aad8eee21b416a86b901c22ab26e1c74d0449089e05f80b916ae1bf450a86f7040a011c1134dc1864636926dfc4a9138136f61ad897c975f1d0c5d74dbb8a060fe427a4db9811e08aa6dbc13d0a5536d613e82249b670c8409e83089b6335fc4fa4d2d85aa333c69680f49b5f02e426344a79212240425389189b5b0ee42d8473982961ce411d4dab8ca227426d4c501085d369e25687449b4b02f41c68af7056d368e25484e49b430c8c6cfc1b50721367625487449b370a6c1968d99817e0ada6cbc015002200fa6cac60108aa181a39ac7350eb208ec18580a10295364e02284149b2318b424e86809b1f07bc5178c589b1b07bc2d84d8b80aa36263f8854c9b0f030c38c87089b0b122c6324d8384162f826c0c76510e935fe2a1853f0db50cae14d832a9afb0ae4261c4c30b5935ee25684af142935e62a780e1149935de25c86dc9aeb127c32886809ae7248c47586fa9ae307bc6b54d6f808a2d6a6b6cb7f0daa253c177897c9ad72bbc57985ad17e60ae26b4c4ff1acf04042794d65896e1e9a6b1c209040a27da6b0c7050f59357e27f84ca9abb0404171432b8656356e0f582b49ab31ed43d64d57893e26726a6c49f1a9935562548c1c9aa7298c35a4d5196060e346a7c6ef10e935362f485ed1335352e1b682d49a9319843d38d4790da1ad26a2c7150185350e3c489a29a83188c5ab4d3f8c461b6a69ec0c30dc21c6a12fc1ed064a08cc12f4d3b828e284a69cc7190df934de24f84129a6b024c048858e923b247400a801100261f42699c3bf1a6300243d94d2f85361e9a68ecd1d0291097e314825e9a5b1c8c3844d2b99d234a63d3886c9a4f00e423b83ef00121eea692c53f16ad348e36e87cc9a43256c2a889589a3f269c2a889a49a3b1cd44fa4d1b8962139243cc32310f1346668c85550ab626d268cc9c10aa2273268bc2a105a5090612086189a2b15e42bd80149a27121c247842c9a23340c1d684f49a1f127424d86fa9a1b262c685c35b0611342607484e89a0f25dc31289729a0b14dc4e64d03808200f427a4d018352043a251c487094533fe247840499fb14dc4e34ced99da33ee1b086b899e733cc67cc9e50c4a275a67bc64f0bfd33d60d2815e99e716a44eb4cf18dd62482677c6250b5133b656b896899d716a43f44ce986da1ae2626c49f18992c2e04285848b0300b401582c68afb1604043857c94af020c03f858491fb06a408648f997aa0b5a47ac3c1084d23c60eb82c291db025402648e98c3e18ac4e848e58a6e270a470c94301d225c246ec10705c5236629b87d09187005c46148c9865e18ac46488d596161aaa468c06502bd21660ea8858919b24dc1778950919307bc52b48c592e60bbc4a248c3819e22e616382c504da07f2452c44b088a0f4426548858a0e21f62f586a490f30a6c0f782b490d7141c42fc5ed0d49216613081fa90af0a841ad820b05a6213e571838e908f082c1148b9f008d21160f685aa803b228400e4843913a210a420c891108120fe45c883e907b22d441e483b917a20ea41ac8b1106920a644c88289003223440047f591121fd23f6c8ad0fd91fa645487e88fa722543e947d1914a1f42045c88501151f2e44287ca8f57220c3d5403b805200ea018c87b00611e6600f8798809b00a4026404980520122025c0290095011e0478033008d022e43e808a802b005404540138026022a008c01101150076470801c9087237400e484191a2007241fc8f9003920f647a801c907723f400e483591e20072414c8d900392006466801c8feb232400e47ed91da00723f4c8e900391f4e46a801c8fa3239400e47cb918a00723d5c8c300390206040801c80ff01fc00e40418082007201fc03f003900ee01d801c806300c400e479990f20072041c083003900f601e801c80ab1e6402a40098f3200223cbc7990f2d1c763cc871c80ef1fd403b46ff90521bfa371c8290dc51b8641486e08dbb211c36e4723908e1c8a38cc8470e311bde42386f68977216425d47a990b21f2a3acc8590eb11c5e42c87168f23215c3c8475790ae1d5a38fc8570e3d1d1642787448747213c1d140ab909e02aa3d3c85f10791cee42f873a8e27217c389478790be1fb23c1c85f0f051d0e43587428e1b21ac38647118f4e1c420cbc7a7032d1c0e3d387028ecb1e9c3c347318f4e1cc239ec8010e791d8e40087e884bf20d412f41d1906a0742347c8450d1d1d86421868e8e8b20fc347474390761a3a3a0c8410d1d12ee3e884ba8e7f1f4c25d43a38f520e8a39ec7ab07450a063b2828084bf1d8c12f473b8ec2097a0e8c74303a11c4e3a081d08e231d140e841978e7e065a386c73b032d1c2e39e819681571c4405547038e2602aa03bc70d00ed1bfe385807680ab1c0c02a46fd8dfa0152371c6ff00a9002637180088dc31b8400446dd8dba0022516c0351459) (ReplayFast.packedGroup 6 0x3bae1dd8ee9876a284a773c83f1dcb3184771c54111393b8629987d09dbf04cc35081349dbb06842954edb837e066476a852a9db3122c2974ed789fa31c276ac19f037d3b4e2ad8cec9da307c42d54ecf85e23b3606a82c49d970c841644ec989ce3b1e61885d28ea31d442094b7584160f8c0228b750fce2b141144ec587d20fac4fb4ec386960d340344ec18efe1a3a75fc3a508093af618c8263063d3aee14c8eb9866e319a75bc32910ad3ad666586809d6709dc0e682389d630c6418e828919a53abe0f78aa69d5b38842d44eab8d063aa6577882e9ccb399473541b7867606dc1cb4ea785aa3a141b287049d4b32d435d4ea385da296417080ad06ea0432750c377062d3a7e22983bc9d3b39942d44e9b853a1d12508c1e914213a561bf810c867b0cf431a86aa9d230a743d344098c56195c2048e8f0b99391e41886828813195c72386b71d220d6435a862b0072102423e8e95106220bc4048bdb15ba2ad42d585a9161a2c1c355839b040211740b982591d263a743db83ed09b23a6a74ec45d0402071c56e83590f5e1b641de84af1d371a4c3a2892b059a0abc48389031d330bb41704e9380723a4a74ac6571c8e1ad431585870d01391e32b88711066391a204c6570c563a5435a886f10e2202441984090b513a561f183d90cae153c74a8e63122e20c44048add1876244c349892b1d2f13f42784e958cae18ac34180390cae18ac418882f105a202455a8a8b0b5616a458686ab0d6e09641db81731d223a4e36d8e869d23195c315827b160e3a3e40886829d1b15e433886c89d1706840854e898b36167441a4e8788fa06544fa4e8585aa09ec16b4e83816e0a7c15b4e81879238ca73fc013002a00f273ec4b30db139ee27a848f094939e6049808f082a243a71ac3b11c6939de05680d89ceb02f45174e738e621faa079c4a9017203ca3b2c76510cd39c634a8a790451051e0a38141018539be20c83a507a139b65ed8b349cd707bc5da4e698d6a29dc32b89d89ccf2e0c58a8a769ccb288c3a04e6381261a2255dc63f157539866dc81ef123d397e01c803509cd39763828e5b8de6011a72cc3bb0c5a36326cfcd9f13e939561988e538a8e15145ab4331866218c43554e478c561a0a026c04d12ce1b441b08e530a9e156c4ac8e5512aa127c7238e57984e1ada723ce4712cd395628084f107b20fe44af8657191903ce07984e49ca70d8435c88711066394c24f8e470d11394e1b086b910ea1bbc1ca81b5071e0c941938e51126e21c4419886f162e240c465888b12aa391c344849d1a1e1b6c37a80470452081c10488cd10fa257a728c1bd0729393e1058d169c9b18bc3414e4b840a173a723c6510cae25842cc895e9c770e9c23283d09c5f14ac70dcdf109a5378e35386ce9adb141c535404d831e24cc47d88bb0da20c8c0268e2f13ae07bc43c876f15e620cc562879d0456089436a8b7f072e35b41c7804304f625f44a781af0376162c70d868b138218b431786db1bc538be02683231c5e2bcc3ce8e469c5f0c8c14d82b7016a013471789b31c8e38ec3cd4e4987c6103a723c589072d0136191804d13ae07bc43c876f0ed22bcc5118ac50e9e1e7411582250daa2dfc1cb8d6d071e010c100897d129e06bc1ac8e1b05ce27040708da31366142c722c5ad1c430ec4265404d864638844d9804d0ed22bcc3a7879d0daa2dfc1cb8d6d12fa253c0d78e2b11da268c70d89c1095213841f1871f8b22277a026ce2113660c8c14d82b709820c8c62c81e105360adc05c80b5168a253c6cd832b126623ec45d853f1c762d5c3cd86d5072e01343d381b50a1a14143f189a30e3e2702721c35d06be27da026c93516fe0e5c6b6894f035e04ec715804c9c8306f40614e21864639043b48af30e9e1e7436a8b7f072e35b44be894f035e142c71586a511da268c2f4813913be03840808e2113813906191829b056e02d47174e3f9c3a103a717c4d3099e142c4a78b7f0f3e1f047174e3d893a117c3404e3b89821d0a71cc0b5099d377605a8a2e87b70f6c711471f8e3e28541ed8ddc9c6f0f347194e35816a134a719c4fb099538c604f80f49c5f0ec41e68e13134538b627f84ce9c57143442f4e2988c21a02713c4650a5d38963778de4988319941f08c411659388e25984e09c430f8c2744e1f8126343a70ec74f0f7938662f486a48e730bbc3e24735895213820c7c29b0e720d84191838f0f3e1e743cd876d0f062a2c15b8c5906560c2435c86b715aa059c0f0818f0aaa197c32888e312361cd44fa47399c321ce270dc1010a0a04e243ec50d10f93006080850518011ce628c829b19f615841b083230d6e0e3c32f86510f3e1e743b6878306560adc62c8309060e02840b381e10e7127ee28089fa9c3321d43778e1786c23856191838e8367163c29a81b30df5384e24f8d929c2333d42974e0f8a0e37526fccdf90a51383635386cc9c171c640614e098eae08ea703c3611c0b0c8c1c64e03891e160a700c49f1bff05b42c74dfd86422ec26fdc045082137e60d2852e9bef11642c74df58762364a6f9c21505c137c60bb80af01b137be3c1879c9a6f00e40198d3711ad37ae14d8dea9bdb18e43574deb865a33326f4c6ef07292d8e14d832d16c5379e1b08dc1853637026a5c2a11a953796194838c998f241400880150026200245fc541198d)) (q (ReplayFast.packedGroup 6 0x3c0068f2b0fa60ab40d08ee09ef30ab4005800f001a3cac3e98f751eda0dbc30a8889005600a47bbc1111dbd3696156800b001e003479587d31eea3db430a8889005600a476f8f7506de2284156805f00ba3da46d24f6d80be01740df819d03323db27b5c8910c2a222414c805d005600a416a80e11ed604d27adc0e11eb53dd6448836f1142003c006800b107a1a5c42987ff10921d3c506861511120a641568c61113a0bd47ba8f7706c6081c1694f7791220a641b788a10d2e212c5798d5b109228347ae888310f6007c6d84f75895200ac014855919123c2c6d14d5b8666356a7b9c379062d3dbe199838e8e0702e43814ccd866a33327b5c1af037e06740cc8b289eb30cd40dd8f069e57224430a8889001e0034005835b06463cac4218f590a1620f477ecefd0d2d3d66005800f001a3cac63888429e573cac34b88b5001e003400586cb1e013cae44883231e3f0d6c77ec85514ab1bbc1c7436f8c2a2224448800f001a002c77e8505107a1a5c42a86ef06de22541ad832316be06bc7b7436f94aa0dbc0cc861511123bf42828a5501fe0ab401580291eb10dbe30a888914aa3c7444e800f001a002c77e8505107a1a5c78f837b06de22f278fc89106320c8479583671e3e22f2795c6151112224414c800f001a002c77e8505107a1a5c42a86ef1092283459482d5035e3daa78fc6151112295407f800f001a002c77e8505107a1a5c42a86ef0af606b40d783969dfb18544448a5501fe01740158029026a3b542794ee180be0174007800d00160c641ab86cb1e212ca6448800f001a002c1c88b5f06422ca2696c4ff09a1295630a8889001e00340058a551e3d0dbe4248a8b11220d9c26b836f0d6e2b544488849141a0a64667884b15e60d9c30a888310f6007c69689f5017235fc19982b694ab224477088bd06ce18544448299110621ec007800d003e002c52a8505107a1a5c424885515162834377836f0d721adc56a8589199e0e444fa83331afd29564488ee1117a0d9c02e81bf0c2a222414c802b005204d407082d50eee1de443786b90d6e153c57788bd11220a64007800d001613c41ec87a70ca220d42c9859911521fb40f784c314a93b8630a88891dfa002c007800d11220a64770850509fe20f444e86971e563d02770c02f00561344770889c9edb0c647b4c6cb06ad3b86005800f001a3bf42b88ee09eaf092418f4efd9ed201740df8efd06423d5c7b686910c2a22244488299055a00ac01486971092283416a80e11eb30bd40994efd9ed201740df861511120ab4007800d00163dbc1ac8f590d9220f43268f7305ea3bf27b9c69510a220cc28188991ee3127c3444f6f91220a644278f6b05a93db636588b49ed7185444482ad005600a407081350266141417a4f6980ba06fc30a8889055a017c007800d001620fc1ab8f571ed213fc7714f698c2a22240158029026a038419b88910532213c16a4f238ce23c8a7abc89100be003c006800b06b20d6c3e983171eae1b227b3c29107113d961248379063d3d8e1b388750dde3d8619b838e9ebf093c18e4f5d85320d9407882d49b330cd46cc4f5b835e04d25afc35b16bd3d5e145808b0cda093a742c6510d6d369644884d70532003c006800b01c204440d082d5034e0d6c594c3190fa5066e0cd81108c2b003c006800b165220f40de869710aa1bbc1ca800b001a003c448835b0fa60d9c45e836506c60d64594883d0532220c43d801f00c2318444e8e851cea14cc29f8543003a0c8419987d10db615c418b89f50a521b2423886149a1f15445cf4b29801600340078ee70016003c0068f57003a343c28088991eb23b5c44e80bd037a2ca45a14d0f9122002c007800d1eae007476b889d1eb20a646d2833506661b2c45e81bd1eb60384072888310f6003c006801f001614cc6bf87d109ea13cc247854f0ae6022c13a8d0f13ea163c57f8ad49eb33d644484f5b8016003c0068f57003a3b5c44e80bd037a224414c811b0e4e283416a8f5986ce3bba7abc00f001a002c78a8e85912203a40de82991106007c05e84a902361ca43938af3141a1d3c15b82d51d0a368c273853f0a860ccc7494dc5817a37127aac11d0eea0b5a662c3e319893d4e3d686f3008e02f41de4f51850e093a5e2c3b708b2103a3c6c697178a139a371c6e30f193d3e23d8f4d873a10e27a5c77f05ad3d2607884e49e8f283416b4f4589f213ec2004f438d2a3d063a188489e57003c006800b095612a47954f3f84162b2e56586949e7b220c43d801f037606d46874f3b8912022a79cc54f0d9136861af8da09e6f05cc79ac16d07213cce28184f29bfb37f41c74f318c361a0a797cc2510a13cb62c683969e5700742b887d09e53333c3414f27801e003400585331e293c9619486aa9e4719cc0454f21865e217278fc8431e3b13fc6384f1b8db6064c4fa4f1983e20ccc15a4f1784fa096c37d4f1598c2210a789c36705a53c4634b883c9e1f0fe44564f0d83de2ef2785c0e1035e04ca784c1bd1e0f0e44782cb2b0f3d3c0e53487a29e03150441f4eff8f82105277ec05d005600a409d813701fe06fa6e2c1ef1b8a0ae275cc62b1d71375e01580291bad3bee19b82b69df320cc3c448d591aa0ada77bc8610d553bd60f78aa70f3e0e3a779c13b026e066c0df4ef18d9620fa777c6cb11793bb62e980e71ac5) (ReplayFast.packedGroup 6 0x340058129107a30ac34d88511066205c7cc83d90b022c24787801c9f331854454802f0052003c006800b0852125c34586890c3a195c41a8f978b3222b22c0cc61113a12a4007800d001604a441e869b10a2205c424874f03320f6458484e7115a03841fb82e31ea616027cac4970851160644a800d0016003c2c08801064604a441e86151b1e22a2788cf1103313d4e0cc837506e6022a6ebc00f001a002c094883d18c2227434d884b15de375a3eec19909ce31ec07087dc9e7715942724ef38332003c006800b01c204047c587f4985700ac0168c2b1f053b9630a88a9076a0eec0f78f530455381e30a88a903de220c43d801f0572356c05e82269baf18545aa88a89857003c006800b025220f434d884b15de185445485f1100739ac2cc8834825304a445e800d0016003c7724129801600340078581100218544548c61113a00ac0148c2b1142200c4448ef30a1a04a444c813301c203dc3f18aef16a9200e61588a10ab6318444e84a9001e00340058581100202f40de88030b1e375c08d8e7301ed375e007800b001a127c41484970ab60664017802901c20b8c1728359040239443cf87e517b6138458383d9115a17ac214480398c22274006800b001e160440081bd017a200c0cc4c2b801e0034005858110020664630889d1bae1fd405e81bd1856200e3fd88030e561bbc08d80e105c60d641ca4c2b801e002c0068dd70fea06f401780291c0e163c24b849f1052140421784270bd60f6461587ec9c0f0664005800d001e318444e85330fa2375c3fa81bd0b02200405e854f0b0e14ac2948f950e5a1e8408d8e0701c21f4c17184f902b60dcc79d4f95801e002c0068dd70fea185445487c3102e3e5428088990772364a7cac00f001a002c35284f107b2175c58487ec9dcb3b947784f9386d20dac37d4f918aca1ae27c3c4b10aa21392094c19900ba04a40df819d05c53bce02e802b00523bca6ebc1990a0a375a791c00d1e463e1a7c7c4a90f4d3e3625484e69f070b1c4464f818cda15d43644f2b81fa0be2788c37d06fe022a30ac02d005e3c442e3861b0b2622c4007800b001a16443f6864f0c2a1a0a788c00d1e2222d42c885ed1132003c005859311621fb4327849f0d121856006800b001e3c4445a8f831002164430a83590b2622c43f6864f033220b441c8a8b0dde38543e983771e553bbe146821c8c2b18542c988b11e2222d4017800f001a002c01687ed0c9e3e042e3861b1f1a0804007800b001a1fb4327868310622f6c0dc8eee9f1b0034005800f1f0620040cc82e105d20bbc07087f50d0620c43958f8f18e23e327c7c00f001a002c5ad80451052141c7c6c89d1f1706f405e811a9f0318542c988b1001e002c00687ed1e2222d42f6889903323e04100864f0d9622f424f81b90c9320443444615801e002c0068f11116a19242f487ed107e18547c188010b2622c47c4c64f1f093e1e147821c9f0b0cdc64d4f83833200ac01682ed058d3e0634f82e08c93017c0178061005a171c2c986489eff2ad43ce4f7d8d363dee4288f7990661a0a788cf110b2222b27bbc61b1ed71a6c77c88509e7b08041744f11801e00340058691033200bc0158029005a172434a885110aa20cc40b86ef1e22186c2e385930bea22c432786230d1217342e7849707b2080410484271e7a0c8416488011ed60b84174812d05f13cf679e83969e231a54428859310663c427bac21d05d13db608082f89ed721543778849151606641ac86b7117a0ddc70a88949e571adc45e4f1191623b8e32786829dc309ec1c741cf839e071c15a4edf854a12bc3d3436f911a00ac0168eca8333003c006800b06de20f40cc869710aa1bbc76f889186420e3a0ccc00b001e0034448835b0fa60664770888c8c2b003c006800b0c290dbe1b78199111a00ac01686a1058d2dde3bc87e516ed3b866d28ee686df002c006800f03322234448836f05421f4c6d2883f18e23b8a76fc199111a00ac01682c89b4b00ac0168b29868a0b221b7c199111a2244015800f001a002c016836f06b61f4c16483451dcd185630f862b106a164c454436f83322234015800f001a002c016836f0ef21dfc3cf88550d2e18521b7c00f001a002c1b7879f15ba3c441b7889105a60b540708199111a00ac007800d001600b416382f10fea082c07488ad003a1d746388899113a01143cf87c10e5606f4090849f098a364a30ac8b5058e0b241788321071a1fd21b7c89105aa03840cc888d005600a4007800d001600b41648321072206bc09a81bd0fe906664488da5117a0d9c0cc836f1eea21d43778f6a86df0dbc4508da5117a3db4448419986de22846d288bd0ab622441b38615111200ac0148edf1e561a5c45a850b113a06643be87790ec61e7c6d180e1026606bc1ca419991220a6430a88891dbe369445e8ee106ce0174015802905aa038409981af037e06647ba88750dde2ca27bac89106de22846d28a7311793cae4488da5117a0dbc79588a09edb1de44378a729e5721245458a729dc33cac0ce8615111200a401581a71dc13cae1b78615111201740158029001606fc0888ee1826a04cc76fc6a11ee936961b7861511120ab40158029001e00340058f2b0fa63dd47b68da506f63dda6d2c2ad0016003c0068f2b0fa63dd47b68615111200ac0148edf1ef236943bf88550016)))) (q (q (ReplayFast.packedGroup 6 0x2c27e8d02911b05e40af4883954620f2401c803107a1a5442a86ef100620f430d888d1082220c7be488d801600fc01e82e905ca0d6417588899ca21fd2441c00b100620f431c87e90f96281c30d869510aa1bbc4298ae710962bbc1a680310f561e642cc87ed0b5619640ef82c9016a034406b87f5108606f45b9865b023603946d848038d96200a43dc1fd0591200e005803d007e296442087cb140e0d3431d863d0c72186c41d8367100607f4161480380160d34020803b01060bc43fa81fd0592035c1ea86a1052a109c72888291df21e823efc56b06d61af23edc3bb076a284231aca6507d210f439e41998b5621140cc4615841236d42e744c381ce13940c4811a86df07b40ccc1e31425018625484c703de00b41da82b905760a7c0b985ab0dba097437e405f801600fc01e82990536210462b87d2805b07a414e82b8805703a408d401f95ea131a007c4a9001b02f4030400b8c2a22a40cc800f001a002c016801f11120bbc175883d100207bc34d884b005622c478686291e2a2bbc30a88a90b5a227426180bf1bae1e9a015c02b1f2d007e0de802d0332007c446805f1b4a22541b7800f001a002c1768b971079017e007800d00163b9a017c63506721aaa014c1a10219007e005800f001a007c421802d00be044c15682f90059007e05e86151152007c19987f915e61e745bf401f817a18544548883003e07bc01487db0fbe288c3b982b905760cd443d86150b5a22a2014c02b115a02f401682ad02260be4014802f098d01861dc8a9916a900a630a88a903de003c006800b0d1a12a415c801d0ede00a45118b55113100be05e8615115207bc1dd83b500c20ae43b78a230c2a22a401588ad001e00340058802805317ac017802907f2140421540619106007c0308bb8913b18544548883003e2a5457982b905761a3419a84c710f70eec63047f9866607c415d46a387c617ee258855109c104d620084f880bf1a84638405d81c20ba2015c02b1142003c006800b0c2a22a4017802910f612f425485fb00be20f4349884b10a221244298aef0f861d3c3ff805d0fea144c0de808b105204d42708c9f0b1d04d6007800b001a1854454802b114221ec02f883d0d2621443e185fb10962bbc02e87f5011620a425e85130b9200bc0148551026a0f642f8842a80bf00ac450887b0952003c006800b005a066417682ef10021fd405e81bd17b21ca43f187f9168620a435185410ab6017a351c02d005e00a4270858f07b2125c21386a3085121ee005800f001a3c523c9c79306e117ee0168199001e0034005874d158a214434d88b505da0bbc40087f5017a2f620cbc14506be065a02ec6151152003c006800b005a066417782eb107a20043498f0d03de212c2d68a5115e6017222ac1ed044904d601588a109521854454869310a2205c424874f14ca212c5778853110621ec00f84e718f6173407380e30412358c4fa83b50e7a1ea42d484550bf610f2045c3e3077237ea02fcef1117900ae02f88bd0cae00aa02ecbd908be0ed477280611c0d00ae02f88bd005a0664007800d0016022c2a7802b05da2fb441e402b97323c9c045856f1ea6017476a86151152003c006800b005a0664015802910023b5c0f782ef02023c7409a883d113a140c349889910962bbc528408b80be22f40cc802d01160d6416e84f907b23232045c05f117a2e640cc86151152003c006800b0b9200b4441887b003e022c044821d05d204043fa8ed705da369441e883f0d2621444248855102e2a2c37785cf0b9a1adc35a82091d0d022e2e48c2b00be22f45cc81990c2a22a4007800d001600b4441887b003e022c13a8ef30fea3b5c1768da5107a20fc34988511092215440b8a8b0dde173435b86b51d0f3a1c78786350c6606dc36d4ef38332003c0808d6709f2140c2004ed7801a002c007880103321fd417c8ed7113a02f45ec872910263bcc791cf3d0b9d2f6630a88a903de2bbc5798bf10b5a0aec15c825d066a375a02fcf2717320664007800d0016172402f83770ae230ac364864d1e460ba408087f517b22dfc1908ea10516022c7c0824e97b31854454800f001a002c3cf87a115ba20cc34d8683116a18ac7784b999e4e0664007800d001600b444a836f17b2223417682eb107a2e643fa4f3b8dde2dfa5ecc8950c2a22a443c8af310961a6c45a800f0016003414d836f1dae22745ec88290a02066401682ef0fea1e743b788171e762efc45e4f3b833215c427884f307b20b7465785cc86df0c8c1b74f27801e00340058f270fa13c46191829b18cd3c3e30a88a90d26212c5778883003e217442285a90676117436d4dd78c2a22a4441801f08be31861da806116ad30ae0cc800d010a04247ba47dd82120ba22c0c7e501ed121e2588f3a8253198435b406190f6007c14f829d142900b6015802d00c222646eb8f8280c3003c006800b025220f4615869b10a220cc42a86ef10921d3c630889d0332160445e8f0f114212a403083d909ce1f7407088ad05c60fdc7884061801e00340058615115200bc01480610852125c34586890c3618743268835052a066402f800d0112121c24186c90c320ddc1264f0f801e0034005802f0052018478784290856125c2818689052a1fd43268e51090e316a787c199001e003400583d907ea0fe478887ed05c2080463d4581801e) (q (ReplayFast.packedGroup 6 0x16a42d0859f17321f2c22e8407011a01ec03c888100fa15042a38915077a134c06787b3198e0cf402a4bab9c662ea25a7c07b00f201f45a78b918ae22d925a7cb4f1242129c49683b1170f18ac5a84b4f875201f42c9859718ca1dae3e5809d0b2624a42c88925123201e403e857f1f4e129c49688c1011a2204327861f0d26212c4248ab5103e282472a860107d208dc50a44a7894e1dac4908b4f1222383c2808915170e2edc6064b878ed624842c98b4f1222165403e8e0f122a016c227807b00f23e5a5c2c53312392d9629b891c969f2d3c49a876b1242164449285931252129c5c88c7d10622f6c6018b64969f127c3b589210b2224942c989290c9e016c03e8595089e2d3c61386b496cb246427e8ba8901712a461a476b8b4a129c02d876b120a202c5b28b871f422e1448a84d319e2033c5cec5a10b3e1f2a5c2c80b16ca2e14498862b124a2e1c62a8910970f1694253809b012a016c2838faf170e2f3c1d68428970f1a742534b85901624645b289250b4a129c04d809500b61a743658935187a156c7d5886f17b62c2459a83d91222141c7d7842896cb202c48c876b120a169425380590b3216744948cf1170e21ea405c76b120a169425380590a0213f44888915101624942cc859d125233c45b2861d10f6288c7d1832110c630f45d68b911269202e2538501122213f448a876b120a202c4028a8b18aa186c31589310d5e1b2c1a28935121a30f460f480b894e13f448a850112222e143b589050b5216b461d861b03be24c435786a10d960d141638935121a02d461e8c1f18962eaa3b5c4a70ed62d942cc880b170a2f325b2c92902322ed2405c919124a1dac2cf880b12220f8c5b289310c562fc25b2c6cb126a30f4584855b0dd1202e2d284a70a0e384a3b5c5a5094e016c5b28b9d1016244428089190ed616642cf8e138d3a2f3a405c05b094e16945b28b9d122a203453483b91c2624042828919093e1504207893107c624942cc86cb1015384e02d84a70b4a2d945ce8915077220345348e12973b141c7d084d296cb20345348a9d055a1694253805719e216644928b9d12222d9427e850b123224047d4c3e318992d9602b82ad173a244405a891501be0ee42828b65098d2e76286850701bd129e03d807900fa129c48a84cf016a3eb44908fa90b32290449480cf198e2e7473581ef16793ea6253891509960ea47d68921099e0ec403d807900fa3ec42d087cb019e331c7da89351f523eac4378fb790122f327dac6cb126218ac2d48a2310c627fa7d8cfad12422494253891509960ec4494861d0c9e3ec449a86cb12623aac6774fb3905e1a0a7d8c64f1f5a248430e8fa9196a29da7d6c4a7122a132c1d484cf00f601e403e805b0b22164c2cb8e0f124a1004494844f0f96244432780af015a14bc27a891d123212c42a88c34982f160c27944a7894e248460b8fad12223e8c61e8fb098ab15047d189310cae31527d6c05b097a129c7d78fad1f6324d45dbc6cb176d3eb67d48fad102e21c47d54faf87520f527d6c09b012a10bc21385d707b22c244924fab987a1ad27d4c07b00f201f402d854f0ab6246427884f30aaa2d3c1d6891d089e14ac2d080b10f95305e2538921097a01ec03c807d00b6186c315861d126224a436586af0b3216842cf8935064224943e583d5187a305c584881710e2307c48686b50a9e1554512891c982f0f6460b891909e213d42a7810701f624244808367037a1e9435e4fa7921a3e960ae852e894f2edc7d285931252164449285950136025403e86cb126a3e9c488842f085a16e41ec84050d5e2e4c26b832110361bbc1c78b7f06ce129a7d3c49f0b2224942c989290c9e165c2ca87cb013a230404688810d1220c44168bdb15162e4c2e78a7707ba0f842b08d629f4b164449285931252193c2d985ed12223e9449886af0642127c344883110722f6c37785cf18062dfc10584a69f4b16dc34f8591124a164c494864f0c3e3e1464d8b8f12093e8e24f83b90d023aa42d44fa187520f427cfc3a911612e7602c85910b320c8402d8337173a24c27cec4b11a523e427cdc0b509993e6609d8139015a04427cbc5330a5224727c1c345062d3d4e30e85fe9e4f0b9477782e29e1f0b1c161817f1e1d3c761618f1586820d0c0344f0f84e201a2779c6e510553bb6529874f141213842748665096612d47764ee785e20122772c511009210a276cc61d16a53b5e2c985991d8725cc20489749d0f15cc73fc1590a5535de27e84ca9a3b12dc6bb418d8a4a06340b48d1c9c9f20242d64e239212004c00880151081381e2ca8597108131ce4c78c7312f5375e01380250b61369676f82a30db9365e06780d702c1344676c852a9a072404009801500221fd2646c29905a531e60d3810c98e305fc06c4c618c9e2582615cbd905a60b5410580e9128d2fb64af895110ae254a5ecc9b91c9e260a5dccbc107212e661cd8e22972f186c5b7c6af15eb0c841cb400b80163b0a55dc00b1cfd2a8e0058aba9533002c6cb40818016020252bc00b14ad01fe005807e807b002c01e40838016020a01fc00b007d28fe0058d028083002c0204a1b80163442508c00b18f1281e0058a3e80d3002c03448bd8016281a45ac00b143522c623683d0915b2a145c148a98c9e30d2450c3e316de2ffa44ec5650d69226628480d8912b) (ReplayFast.packedGroup 6 0x244402b89250b3224a430e8a8516a5016e03c8057124a016c2a486eb1f5e026c04a842f0bae109a03cc057124a16642a48921094e201a02bc0571262129c496869310aa1bbc046861b0d5e0c845c8853d094e24b42a489210dd62454349884b15de15b449a87670b42167c3e589190b9201ec03c807d19e20cf2046c5491242129c49686eb122a14f4349884b15de230404688810b5216ac1dd83b5023216842cf87cb013a1fce2a181988adb129c496869310922a2c2b68faa8a7b1fcc48c85491242129c49685c90dd6245402b893100f601e403e8693109621245778a0d187a24446068a5116a60ee427a861b01c21abc4808101121214f402b8931068a2434482c2a116f1240619084a7125a1bac48a869310aa1bbc4258a951232015c498807b00f201f44808c4b120a0d144868bbf126a33c629985711239315616380ad1421312e73a80bd16251fce48c84f109e60eb43f986eb122a01ec03c807d00b61f2c2d0844f1f2d1fce375891500f601e403e80b10a562e122b6c54f1232152449084a7125a1724375891500fa1a4c4258aef0ada24445288c0d0fe613c2606c3ad08011fce48c85c90dd6152449084a700fa046428b85a10b3e0cf43e5456d8a922484253892d0dd62454349884b15de30342b685a9076a30f40f187f2987b1bac2a484a70b92016c7d7809b012a17c421747f390a2205c20387f309022154377854f1232135c2a489211182023403d8079110201f408c85a10b3e1f2c04e86d90dba1edc1f685d304fa1c242ab8c3d123a2f1630585288fe7153c48c84d70a92248446088810b9a173c1ec847d07da071c27887b702321b642d0859f013a1f2a2b6cc0d0a922484253892d0dd6245434988550dde214440b854f1232230404688810c36096c2b685cd0b9e0f6423e84f909e204642d0859f187a1f2c0838909042236c22b6c4810c36129c49686eb122a1a4c42a86ef1232135c460808d178a1fcc61e89f50cce14cc2b64c0d880e152449084a7125a1bac48a869310a2205c48c84d7150e2ef41da8c0d0ba611f41f68bc50f6d30362a484a7125a24845de861b0dd6245454383b5080e1a4c42a86ef10a2205c48c84d71182023460685cd08fa0fb43dc8c3d04121c2261ec05712621abc190819503120e42606c27d181a06540c48057126230ee30d8bb8981b1204460808d13ea2f1637589150a9224840468881175318bc6bf49198a922484253892d0dd62454460808d110224642548693109621444248aef152a1f0c40b874f14ca2ea44888a5116a60ee41f18b4704b6131c2e685d309ce2f140b8827d1e352ea603e85c9176e1524375805b1f5e026c04a8ba908512f3e058852a976f0eb42024bb585ca0b8c0ed8eee9753152425385c90be12e7644886ae8dd7129c4968549124201ec03c807d0dd60ec41d48b9d099e2ea42d087cb019e331c34a884b15de2f325d5c64f0c3a2c6a5d4c929094e24b42a486eb076222b44904b9d80ae24c42a48921094e24b437583b10d26212c57785a90c361abc19088550dde016c7d0850917232dfc48046eb8a92248404d809500fa134c26586eb0b32167c5c88b9d085238cc2024b9d8a92134c49084cb0dd616842cf87cb01922404253892d00fa1a4c42987ff015a244428a8bb50a9e2f0a5c8c54909a6248426586eb0b32152425385f08ed72a246014549975620c42c889250b2624a402b89310c9e15242a5cf310d5d15262c889250b2624a43278bab10621e7c1908f2d0d11089e54485cc80b3057418e4057894e24b454280570a822454265876b00b224841d483b1044e01ec03c807d0b5a16a431289290b421f2c067853d83de331a02cc4cb0752129c496807d0b22375420084f10d262464428881700b114ee31285aa844f015c2678ba880b31644492859312520f34601891080af01e403d807d0ed6016c02b85930b2a113c2948b6480af1dac253892d00f601e403e8921172216642d0859f124a1f2c349809d10962bcc02b8cc700b224542a4822712320cf448080bd0a762474512890d05360cbc15b433d8a0603ec09a4227894e24b4349884b156a0cf45798a950a7a02f4253892d0d26212c54a8af3156a0cf429e80bf10a22b14460808d1102152c1dc83b50fb6089a2a5caef189d14f625488c1011a220401684c70a961524774405980fa01ec03c8057198e2e442d08059094e24b44908599124a1a4c4258ab5067a21243a78851102e2bcc2cf87cb013a1dac26980b5015e02b4016852b123a2ed448c84b10f4e0a6c486853d17392ed62cf85991e892e7625887a7053224245ce85d309c208042b282e906ee24d25cec8c1011a22041f48a150a8e2d5a02cc921094e24b4349884b15de0ec45e640579242129c4968b910d26212c577859f0b421f2c5da805709a60ec462740578b3e16843e58bb50ed61a9c03d807900b2015c03e891503fa0b241aa8a2517392ed63b5807b00f201f405780cf0a5624545cec53b12392e4649084a7125a24a408c8b4f8c4a2ef23b5c4a70ed63832520c4d3019214523b5cb4f0ed6132c5d4476b8ed62e442538911175620c4287851509a60324520892518fa2e744944b9180f601e403e8b909757129c595892c8ed701f402d8bab176a24842c985950b2e113c3b54bb5894e24b45d589190a9e18ac349884b10922bbc55a874f0ece))) (q (q (ReplayFast.packedGroup 6 0x42be1fd8040a10f042484350ada13a15e400850ab85d2409484647dd86fe1f72852c3370721428685090a4a15335ac42550a793ae153c49988bb129e1a444d180450d362144429885504be2b9c3ff86ef0b06145c0de8de50a3212f40908df702e2362a852c1ab09260a44851c011002a20ea850c49303560a44009509f96f608aa84ec10709f1426e2bd81090bca13e2809d013062d42661fd83fd0022010284bc0150022004c00e5095a0be175c27c5093864e387a782cf051ca142467fc837d1fc61b22847c66d0d9142362ce859b00792846508908b81b6018c0fe41f783ee0b1a844c21906fa0b82843c6710ce63fe20bac13302ea06fa842c3770d911e36254878ca1070224043806902c2112404c864304e54206295852902aa1114034507f871e2bdc15a507d85de012283dc34719a91ba65b38e1e8373198437481b8a0f3012421350778646363a83ac31d03460582839c6af20e30d24837c34700d141b621986fa81d703ac7534bf585862fd4164506b9b2e0b22834c25d071d419e12183169dcf0324774405780ae3b9a787c0571e1d3c7602b8f1c9dcb015c772400b80ae002a55dc05715752a8e02b8aa28027015c009401180ae004200ac0570029320602b8c809497015c5254a0780ae281a024c0570091012e02b804a80d3015c03448bd80ae22f245ac057116941962548f42941f082c507506383e216ac12e82b4a0c30fdc2f3505f80ae2a640088015002601042f3505d85363d0a09fc6fd027e1c2282dc59d0b3620f282cc5950b2e20f282bc26f0591378602b80151bc131ae02b85750aee31aa62fc6d918be1b6a82acfe305d1414e23684d2a0a313bc680504f94a62e82826c36705a93c5602b8f14a097015c2f58429084a1434024416986b605a2824c4f109f2140c085504780ae0d241a3831100d211142965045891a14a2821c69312f14106279903f815a042a81ec379062e0a2c3644cd78356335a81dc3e10932104a81cc20b03de33c42d650379ca22534178838f06423cdc49788f7116e082c76682c31362077c112874d0e962bbc5298a0d0b5616b42e982d30c5a18bc1cd8da50df940d632b892992522c1a819c3670d7940c602b8011002a200a817c0570026004400a87d2849b093430c502d86b63062126c5a105120932815c81710e2195c3ea50298ab63072618c3e3180630c427450278b8e07ee2cb81faa04b041c174502380320432810c6730d9140060d09000a03f06ac80ec1a30a5538260aa831c9a470fd4278433189361a02183c2371a4505a642a86ef109228344258783156a0ca41508f250662345c184830708c205a430f8b571dc20734704501b820a01fa80cc04d12a5405e25484ab12b215c44ad5015836a387a809c22d0c0140462808766a01f1984440500d99f6254a805c95305422542804c9871fbe25a2803c1ef130d40164a9832917d9400e3158986a00302c40af4fff92a224dc4a98ffd86b637927fdc99b18430ee46104ff980ae004455d4ff78a8226aa630cc6112bd3fd612383169fe714a4231c48308c60a527f8c3530a51373e6e78bfe9fdf05fc1ab4fed863e076410e4feb89522f4434783eb07d21dfc60c4e3f89520f8c1dc849f1c7e2d1a7f4c2910cf12b0e56188789fcf015c0098015002220fa7f2c42b085a11a41ea4eb99d7226da7f1c28f15313f8608484f29533015c54c4d1580ae15ec68a80130022388c01f803d05d13f7e3158eba9fbb18a4768467780ae05dc03446758cea022433b40f3817a03ca1b7c6b100990096012836e8fb700943ed4ec580723b126b1c0371ac535ce4558d729a4f0e846934e9f873a3a7a052c18b01491d9e24487669f3f16e47cf4e8b81623a2a744c5991d113f6e02b8013002200543f64029816200a261bc31905d2068461b810c95f3015c57c4a9980262a627ecc5870d113f5e1b183949fab0bbc71546eb81d206f437580f69fa70cdc5fd4fd187c6103c50487bc96fb06d45be4fcf8a0a3f3617886a49f97127c6018bdb17153f261f1849f0cae3f1e504882d0d113f1632686889f870ddc1704fc182020bac1724fbf802e03627dec65b1b6131565088c55002e3c9a7ddc8310f113ee619788d49f6b0ca436a4fb18abe2cb27d6c32f0d553eae1b38c8c9f4f09641124f97816a2b9c0904f4b9e96206a7bcc20b008a2c5c1144df58f8237d46bb4b4b893e1a2c5a5882e9e8b20cc3454f3183aa07f278dc58d0d153bde1a286ae8dc71b8c19f4ef387ce1732776ce1f0d153ba628484ce9cab038453f4e13866e3abc77b4e0d8dde39426f4c32116fd33c640787550449338e5428e6a98970a6416b4c3d838e16aa5c8cef30cd124d630e8f7892631874341492d80320362494cbdd0d79249602281bd093e163c3fd87fd162e1f04419822b1b26169c3c4492186d62c0a48cc25d072d24562b0836b0d71244637a8046921b155435a49098c4a2eb42d583211203077c16141d383a607f2460c62f16ad22061b3887f8416310c2e748078ca2338c34147cb8aaa2b5a3b3c3ab08011bae1b38de90fd515b614c82b68ad709f44fa45498322139229ec2ef0d49129e1f18eed0f790cf652c83888233039c2b584e48137120443f409583ee0b22046c045045501f60ef85aa80f70d9c5104079889614a202dc3451761015e253892d0dd624542a4892100b6) (ReplayFast.packedGroup 6 0x1abc86e8321223a133c210869d1c7614a42a786c5070e02242c284ff214e1ae4437887515ba1bbc34d838d1295429e4c889e5214e27a2803d00712a545c6296911d099d45ae2b7910b802a004451f4a3194621ae4437880915ba442a8a5c0cf01011b361eb901f22960e1c8b580890b0a1b34636911d21b945ae0448c6522d614b28b7c3a507fd45b64068a2314d2214434c899f137a39244ed516b87ae021488e84cf22961a74366514b8d8a452a8b4c99912e627444e789b7186225128acc98b130e22b44c6514b87ae43740d1911d0a5211941d3913507a10f5e1eb8353229645628b3c1ff04e54596297815d22c328fc52b5159a2c20f5c679915907520f4c2f585a2a2b345941a9835907624564294516586a644f41d883771406388c00a80111fce0f4c41a87e90c4a33ac4028a2314a621443498de10bd63f6c8b1c20b143145861eb835319e614bc0ae9141875202021ebc353227a0f5c1c38353227a280c8a088d1802a004446883d4a2bb01344c051598a9e28c435c886f15ba1a4c8ab4cf98a82279a1ebc08506a614bc8ac85290d8a0f5c210808919f245728afc179200145762c284f52002456e0bc86aea23b02bc88e515986a614a436286cea2af43f44f3515391d21aaa8a1c9b3210715044f543d787a60f5c00c88d09c230194033835499f310641d283d299e7165c2d08e112106407c009837921ba0c443578c650a52153c1b98359076233cc2ce910519f13aee19b895c99f3444c67c86b9188a21bc404911499f3275c4b3897d19f23aea882c69f11e133ce70890dd06221abc8418c650a52153c80f801306f20d641d8859d220a33cc54689ea99e71a548a1884915a233ca708d083203e004c2cb8e10a2a326844f189dd137e2534618897aa24f25a44bb8329224d30c60748c309c231684708808522a2108400b9152a2ab218c7925153899e447486e5151810a006c00b83d100ca057c86e514d91d245344ea4af1808a2bc28a7c6ab130e0cbc4ae4e118b2e38428a4c37906f6004a708ce1121060d641d883530b4214a40d5801306f20dcc2ce914b0a9e452462286b910de20242d488e9229b18744f1514b8d5e0c442974c45939e27444b9812917ba31128a4c9eb13be27944be8cf3041620145298a18a28f26b44b6900f1355384600d80170b6a0f541a980651c2214a28a2c6b90d6e195c8875105a20a27a28a1c80514462a2c42886b90d2a27a28a0c6c50a5944fe7288938a27b06ac0d1852ca2770dfc1be8012a273021c0448386a26344c40268991130e10244c4511d82ee057a841c0872106022488e8386a26f257c4ac8967205644aa898c04d131d1be64e089df0df2268a88ed11d2106021c00b85750a52344421f815f02ee44c489ac421099d44ce89989d4965f0a6c59751339706278a898c01b0b2e0f42450c49f114144be601912d902231f2895c95f12b225846018954a23b165c88e5129931238544af51278c9e187c64d401f803e1a4a892c137027205ec06e51239312257c7028946a243260c2548980a23b420c04480870036005c1ea835300ca057c88e8386a23f15044d4511d8aea14b2827c9a313ca27ac4eb89c113be25f41f18cef209e201288dc9d1136e273c4cc83e3172544562d68cef03de2582885c69313c2274c67789e6a20b27844e989db13ce04a458a8cee946327a44f58693146233ca87fc69313a5420e2cb90ff0b3a344418886af02aa0c5484183b1222a153c2b785a1220a0f248855117841606e2882d117220a268288bc8e9222e39a4437880917b644662d489d1136e273c6018998a22f268c4f289df19e63aa463e51159a220c440aa83150a5210fc885c06903ae442a889c9d513ba25ec81c8964a223156c4db510f8ab626e2886c9d712ce3f7c4be510b8112026413950ff8b2e43fa454c8a9138144264ef89b913b2251c5c691079a9e3942882c9eb137e278c4ee9103a056300a454c9a313ca22a44ef50ffa1060d4c87f510193a206e44e750ff8a5e0c4435786cea1fb15044d750fb8ab626f287bc9b7170626ea841c5970aea43dc00b8d11062a0c440aa8529087e075c84150f98a82269287bd0f7087e41ca87bc52d06221aba87ac96b12ee31f44ba50f38eee212c3498979129631444de50f192c62584456895ca1df0d2403450ed8cae194474487eca1d727e416950e988121fa2704cf151c11439e30e8e9ca1cb207c40950e38b2213d4279848f1819438610486630b9d428e00990a2a1bf18ac5de50dd9a22319429750db9bba134a55bcab713fd43661548742a1af19ac36450d5820a13e2869c4ff167543463ca8370a19f035469650cda02a0e52865c5e7219316442fb4d3b828234ea863c353085129b66238a6d0af615e47fc50c58b3a166c42050c3a11a29fa855c0fb0165426607c82f89d5739ac30e8eaa9e5f265424f8f2f0d35421e0d2831f19ae098c1274c4d989a25322f2c5e50af21b1468a8abb843242aa2f2cabb002e42742f2837d06fe42622f2d09d0d9217948124abb95761b248438c95215e13e2860c03f05d12aee1be837f0d86167455d90958b36020a55dcabb212942fe43189fca17b0cbc7d687658eca0c2285dc335072d42e61978cc89a4713ec69150b786fa0dfc00a50b589a6049c26550b383ba334a856d09d0af642b2830c67120c142c61bf80fd05cd)) (q (ReplayFast.packedGroup 6 0x25ec904921f86b640de3bc879f206d107e8ce84cf0b42033c41f44198762106420f4eb79d6e25ca90ec2ed24370b1c90cc1d71171107e4c38989200616a4577882f0d06193c4c5869f0b42230c3e94419883e1064210919d099e33742d080cf0bde020403f87ed158e3adc7114c3192fe26244c1893b12d230c44c5521586b625d2909c3b10b6a0f541a990a7242648544d489b1242f23244ab52158a822a464ea896503de2a4443c52139c22019c8d982c903ae21ea908c329242143e687c89bea423215c4b6520f8a822772906c2c905860bc406d520b8cae307a904c20b18e9481e8c28ca109221002902c9dd137e308c4d0520385c204941744ff79fee2772900d19b13c50b9e54c8ff905cd47fe27991fd891e10020c7c98b031e25828fdc0b1007947e653488369b7b36f44c850a7a14e263a8fac1a923e947de3e18d92a1f743ec4f451f5834214b26dfcdbf136533a667486b4a3e7034c26751f18ab6260a128c5b504a147be295852f0aea31921eeca2f081e0b4c04f83e107ba27e28f6c9b9173e251a8f5c9bb173e25228f4cb7f127d08ee185830904f208ea8f3cc650a5147964b5897512ee1dac4b74a7b87c629ea8f1ca6f111539264b5896f093e39228f0c3e31741477e4c1896f06b62f62724c96b1c9225d28eec9ab134a2d1c4c951db86b625b28ecc171003d475e1508978a3530a843d3425184a237e40438c650b3217c28b9c21101de3b12468c5a10bdd220e8b9896884a309442f845ef815a00f2128c599235209442f78421236a0f541a9888284a31b448d483d70aea319429791b304a2133c21085f684a30f5446880670ce607042ce8250a1d3261c500897299d3195c4c48ce912e9313e0088fe71fb6004c87490a2950b31ac5428c4ea3ab19bc1204c4f80223f9c0098c4f0fd1474e4df89b112ca2b244a65135a26a133a33ec0850cf947462d489f11f59453e8a6869310962bbc55a91330b52453a8e7c6c9239a14a28ced1b5233947362468c64a3970d9c4b451c989ea02b451f51c79102388a84cc2e905c2426401e51c589ea470e08391c18b4200f28d9c529236614ba8dfc35b12f144d62959135015e46f62d0807ea3774474164500b937e27745a389a098df31bc80551a19376468458151b985c60b8401e82151ff146de1b6896ca36b437426791b3834a44728d8c3e909c146be10c82e8a35b15bc2b984f511ba3fe46f98a3e833704ec461819b026d46ae26d87a69a0f25cc68385a8a35314a48ce8352a34f0d844c351a586c226228d1ce3b0a5146861b0898aa33f07bc4b2519d8a5244d40438c64910714bc0328882a33715044d6425184a217641494e579cae466632b865113b1465e43088631012208c2d489d119ee273a142c289050a09ca7afc3731ebd46561bc85750029464e2ad89ba951b16845465191802645aa66ec5750cda33728c2c57109e1450630f8976998b25a44c8895312fe26244c1893b0416156c662510d95c63942802d00512c9428616482c305d6036a7d7cc9718f93d8e4f189a1137e300c4ee4ed785d60b1a713c98f12ca33ce1918888951b02cc03f4889931e25ec42b89dc91072f4c0af46c7854241921ebc5b507ad1afe78a82c887af3ebc1eb86af068e0d241888e2700d10f5e7b186c7203e3ebc4448ed723060f5c67983590d7e0f043f48083107620fc44185eb2309220e41d80830a9e2a3235fd01f2306153c1ac8e3b2322193424990a1002a20a444185991fb61afc4378bdb166a225484b4f638d8a222276bc8890a9e1b1c7d783d719e60d641d8829106f20a241b98599228246440ae84451c760c7421083211e2a133c0668069068e444c88686b910da2ad4355862b1dae3d8c4ae48898d8e407c7d783d719e601e4512852b0a5202043f48083062238ec3578fe7111220ec2cc918588123f6a444ccf307ae3ebc51280790102020c80f852b06221abc7f38041007a108427b908100c600ec1ac8377227a203c51186ef10a21a5c41e869f037e3e64444513d8c563ab2363cfaf07ae33cc1ac8353227a3e94294914123221b1c24980150a9e0f4c04191850bd619f28c8c619062a14ba7d7c5b51f5d220e0088882a31f1504421518d99ca00427d7d18d203e3ebc1c34a8d951a37827d7c3d71f5e407c36291358a5214ac71d911d2269463667983d71f5e407c044918b075238ec04084210832133c88e80ad0a56296c36285849f5f0d4c89e918b231a14a42498faf00ce09328c6c35311a214ba8c5c29104820932441c83b0a9e220a8c4cbdd0251461e8b1864f0c3e3a3a8c2c83d151a20ea441c8830d71460e008848b1f49460651283a70a5142e64c689e113ce42e44b14dfb933a27644dd8dfb129145fe2a08cc9135942f614d90bca2fb13e427885051d15372e6e58966a2f7195c4c44bd997b225ba1ebc5b507ad45e64c6896305360c226fdc3e31bf5008e0118886a2ef31344d051758c3e27928b9d12113062e7c49d4bd785362f5a853c541130129c60268990946329c444946cd81120e021ebc3d70d9a33cc86e815d074e14a418886af203e0ec451890a722820e22853c52906b20de450180151fce20d43f486250b52203c51186ef10a2218c4fe8cc70d2631ac7678e511a0528c61bb8a310752225452b4a318a9e0d641d88a30874f31941d380828d9b0f5c80f83590d9a) (ReplayFast.packedGroup 6 0x16542cb803ca3f347e46c9524f985e1a2a926c0152497056c29852499ee2268a5e6c9d3179a258a141c2830439491e1b08dbca48b26e45f1896ea487127c4c9523f9e2a4832903c20b12d90f5e35f826107ad480e020803d09ed465e4ef89e512fa26448b18a2b241145964d689a91d56255a612cc250ff9454e492894ca23748e4538511592fe266c904896a85070a1c1415109836a27d2519c347146542fe7578860a0df090c18f40dd8752037276aced512c9419e3268682a07315bc2b980149feb124c33d4ed5934226c44ea8dc51299003e4ce89bb12c226b400789489bb70be41714b7192da2dc449f4d7586b6261a66ac61d0ca23e8a5d5c1ef12ad16d635783c520dd0f561ea899c88333e2c4a34283850609ca1ebcf15062d044653b811087ab26b44ec89bb04a312a45a3411195ae25da06ec25108320f5c1d88cd51aea0c8406e8a250a52460491e84310b3a0d1c2da91a306a6453421084cf18e2076c9019197222503766ba8cd52212094420c83d70a9e36147d2852f1bf2055418983d5068e1b2c34e869f0b6a3b548b0859d03b619d417080dd0ade004c0e0829281bb0d1c03483b102222eac1e980dd084604dc8149039233231148a3900f09521ad443788090fca2f6c3a285a91b46173c1678d078c3a25da5d5c3b1099e0f246388f99008627c45d589df133639bc24f8ad10f7a10525d5cd07134627044eb83e31755341e8cc86b510de20245ed8b83223527c64ec89e5133a26ec8cc902b16690f561288d7519aa3614297831302aa37e47d28321221210641eb89f10b3a376c2ba80130b6a076c6838ce707a9341e19083b11fea10841e484cf00d231c413492030526444c326915310c220245ed911517c6341a7facce707a1376e12891091aea335420c832113e216742a783b10b6a48fc8cc86b510de21b44048ab522a644ca4f8cd851f4a0ec441a8801107e376c8a9861f13e233aa6baccd52212094420c83d70d5e35d48c09067247935d61d88d851f4a37e46ba8575217e3fd400950bf906a200441f861f1bb633ac51190be9bb720d430f85e91f121fb26bacddb1b0a3e941d88835107e20ec30f85b5246633ac2f58aef105220bc6ba4ddb83ba0c5a66ac25107ae33545128529240e376c30886c89bb716842da924499ab335488482510b42376c1a4834700d21b2c34e846522c9376e12885a119aa0c841d89243248220fc2da87e90c56376c2d4524384a216842da924707ae30fc1284cd584a20f5c357924319aa4202921c3d704a2329c20c92432482200401f803d107e16d43f482e91fbe2102921c3d704a2329c2da9243248f3e94922c5992465490e2938318987f149c61f52418aee05747b29182a47f275c4f291b913d544564ee9115139d44262da91090be1465e8cb9152a47b14a4295846502aa01a291bc36712ed44262cc9108a40f0944840913d868e1aba73ec9f5096a39f2884c5b504a243740ae9108a26b29dc3288cb4a2130ec42ce9134a073275c4b3903912f940a64ef8e6f22113326814899c9487187c5218cc8a26b20f43f488ad1069445e41a864d1d55413e14c8e6495532aa444d4e6f86ce25d26fdc3371991129e125831e883344d434e8251083244d42da8ef70762133c59d80cf094e17ac2ce88290fd220fc3fa862b093e2bc467544a78832133c0678b3b04a244d42da83d7247a38ec8d1852f227a37ec2538a569bf715bc2008e6f1d1613d2253d1350762094420c8ef70b6a2cec1eb84cf247a468c2a78e3b227a16840679237158e413c0ee83170642311480784a72372277488b897a894f249c477899d13b222bc4a484a71bf531164b98367188944f62a784cf019e2cec77b92070aea39bc91f88290fd220fc3f687f5003a21041f18d090fc62bbc89e523f9dee16840ee831722a2453419091691d5a288c4319152a47b035c2da83c91e2a01a418b8243048a168a90dc3cf0d7d47d6164813105853c063b58834883309441eb84191f4a3bdc1d885b507aa0f4c03291350bd63c042d091f5064245348d685a914462bbc431882f22a6277477189e2a3eb0c5c0ea920ca37333bc4f88baca35b447c4ea4f019e02210a89ac2511dee1b4a807c9b91376403c4b74e6f958e0bb48fa91b88b87193c64d441fa3ca25e220cc46506a63c542e1831706321afc0ae8677048a090c1d3425187ae0ec412884190b6a107c357869d0d3e0c8490d8c871cde0f541e884cf233a17ac8d99135091646b45f6804d2477261c4c4903912d146b68d685850b4206a4793521b883e16d412886af0016119434f91b3243548e6026818f130e254c3288eaaa46f47d40864b0b81122c2a91ad1b3099d48ce040808300fe313a918c9dd12f648be32b8880a45b10244c3522b84320b82914c5ef1e4d489e43a92258dde3852911c99113be215c4be521397c625428e8d1b321ba3194043911c952325dc42b89d8883f1b3c20cc251152210642f485eb1c76107c1e94a918d96094220cc251242616d420c8a90a01340244a94a919c76107e8d9869d099d10662da83d704a2484c20c83b1083e2a444c7441f84a20f5c90985b5083d2cf64e7887912bd107e21084190762467426780b5083e261c803895315a60cdc59e441f883e273c464895e883f107c8028eb70c56474220fc5a10bde1a7c79344198be6108420c841ea443))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5a5cec5c10bea17c4368935d131a27842df8c5b24c226f49b39365173a4c242958529135e44742418489095241e42db936b1dae258a9b5c29b1c2a1bbc347536793b625e4993934f9456458a73fc0791cfd4d16529879aa5df207441651bb8f0a0c225ced36526d237823b2c2a106523c941ad8764952336744de45c18da61b449ae85f10b7e2e74326934d261217d429585290d8612347f1934f0b822a44357861b1ef92a462948431064205e480082e9268a46ec34d91db10962144548881f102e181c922830320c9170629592ef0b814d3e9ae8b9d269a1b44294848d1fc61b4c2f886c30bea16fc984864d0d2e2144419936b269e4d9a9b5d34d0c9a4bbc2a55367a68a1a54637884b10a221245798817141a478c922938126d6283496390650966476c9b3537b96b225822e0c6af154617049bd538193b248244bb51bba3764dfe1908efc973b1b4c36885f10d920d6434d88550dde2e729bec065089d2e762d98b9ca6f705dc1645379837a2522595c693165621449a58785102e2f5c89552618a5614a493093778162494273ecee11cf94dd63738986a6e726dc7a993718c9e26e29b6c96913064c3c49d536193524d844d55367935626949b3936ca6df324c357536d9356236c48989a5183225b2366c0870d994dae4ab906512b14da61be86c8a6cf0fac5ff536586fe1b229b1c95d18c224c29b0c64f1ea5372670a8dc907294d7e136817900d14d762c985f0a6b31114294410588364d640828ff8a6b7173c4e753598b3e00f420d52a388ba4a8a9abc35b1c454d564c0906513054aee1da92baa6a70bac08653519c22113a9a7c5950b2e426263bcc7715214d3604380850cf14d2e4c4897f13061dac4c553499fee4804294861f269141e628990789cff39fc03f5349886233da9a3c3f523094d1694189890c9e262a9a1d26b21f23fdc6019200a6830fa4516502d854240b299fc19d034e04e299ec62b1e494cee00880130c561fa299cc6790d914c9e99389daa66f0f8c904933594562e82999ca2500fd4cc64c092071a2e25b2997c20b12bd4cb61958da11b6146ee2db91bb0a5536de3c18db7165d4cae29584d303464472984d3090a55009e5778ab5103e009a994c43f0a514c9e9048978a64b4a44040527586b249d295dc2a725993d3e49192bb121d33be00980150fd1009e6778bad0c4a14ec013845d064205cc12c831716ae08b43e486011e9e1812128c25113314c8e4fc85d2a6430064227531f944a412298ec3f526372f4c8245319936e25cc9878944a6234c444dd4251939e26a412889b6a62f12a496353159356269459a89929cfb2bcc14d83231b421e9c0e78e7ca62748244b95311929225dc987c1bd0055466e853911f1e4a18948cd530d86460a6c86d526188364982985c5a101014c2688e84d2989305746248058a60f463c7f353058aee14aa981c37b229200540088842a60303ec01e52ff81a63ba297ec83325f7196c34152f98c5a4be45ab46358c6a285297cc02d057235ec2d384c6a5ef02e43ed47a58f4a04a297ac5ab0fb616a26a3c4a91a8d4bc626792f109954bce6f884cea5e337c486e52ef8a56106c058888ca5db091402c4d479a5e351a975c15d01054ba628484caa5cf0da470f52e5903e2922971c55b20654b862229070a5bf307c56f8968a5bb22f43574e09876216c2307c1550c1e382296dc43f0886101296cc0d111794b5e6b38fc11aba15bc2b98af8a157057485552d5973e25f2969cedf13f14b460bd817d0589102620489b09ac335841de52cf8a122cea966cb5721b335ec86c8a14974b2e942d652cb8b5a2a3c5fd52c985120c62963c29b0e854b1611f8316a58712a44b64d7d95de2bcc6be87a6a583005c06d4ba5853607a45d287a6a57f260c14d8958a57b156c4ca52bb8126023c48b83e3082542ae06490aaa573020c2274e099c1201a295bc15b0a554ad60ae8a2515820c7c959c57304920042958c665255f0fac2e64d4f9a9e33ea956c2a91d894aae0488394a54301344c3447388e61732877d2a120f643ba950c319062e055495052a980161aba953c0e102354a9610486670b9d4a8e23085a8a5430914034529f807200dc2e9529d86d21ada94dc44508dd2fa61d88be901b9367e36d86e31b3d3cc61308f308c670eec31985a888f311e47a6490995de2ad448452998a82275205fc0bf066a0aea94bc4cb09a614246f84a45903e498c522529581c2047a949c10707e20102948c0cf09a54a3e4118870a51b1d9c294528b8c9e4a1a944c0e31d894a1e1948c9a93db14244f6528581f200f2941c9891e7e25a220dc4f9083613ca940c0d709a549fe0a9852a8313064c0c4527d866e28ba93dc04d131149e61198b568313062408f52778b2a165c2db9229058d16fe2df80dca4eb04f48bc52738d721ad432b8e6ea4e3466435b526f902e2862935d26b134149b62278fa4a4d715044c95183a306289292dd25b140549a64d083e3137d464e1ba837300252b465458ad1221e04a48c95267863e0a4c0ad8012a4cb14ac2948155088601a2931c4310a5122662698899099537860088de0a4c31d9c27c4135802a3fe409a525f86e6004292ec4cb09a6035428a5255a13a495292dc447010549662238014a4af16542cb80811971495692884f8a4a70c6418e8289049d0a0e65d8282a4a3) (q (ReplayFast.packedGroup 6 0xdb419086af0c362d263418ea917e10db62ad86570a8614fc1b68c6720fe18bc7c9436d853e0a7435a86dd10de1bf43178aa6833303dc2c780b500863c2a082cb49033226244d589df139e25d4150836d2002041440389d8a003277c4dc9145095234a25a4c199139e277c2e0898916924e1c88789d9233218747524fad8ab638fa5ddd29b255106662e083030be63eb40cc8bbb0836140429484f107561224788c44f00ca400429541999f5a170418181991693170417685f32442106c29481d7075e099a0ccd39b05da469c896938f117623ec49989d71b7e26cc4f2918f0c3a077c3418f11058620c405a800b10121d145a484510552150c1da8198a71f17cc28682ed183e21bc43688710fca2f6c40f88330b9a173c1ec820114b203849c780e10d061a2430d849701ba109c09182c5001611bc218936101ee4dca9c7c9ad01ee26ea896d1a718aa077c89651a7930626444c3898b0ab6187489a512da25a275c8d38945220e307a896d12d231d201e30e8806a31f279430e868322633aa42d5512d86c2307c438887510661bbc3418e510c3a25227d6c5c1060604149c38bbb97762644917896897772eec89686571f5a22044b7512d917623ec4be922324120c94193877b0ef220cc97e879f21631ba43454fad8cae156c7524bbb99462eec4e0922f12dd328e4eb911112e60a846c14bbb8c3618bc3168bbb1782215a5ddc97d12da223c48388cf0cae0d8460f855b095224a4619886f040a0fa43f2874501ee029c5dd4303a1620c0c2df8ca286070c0c4ee8989139e18ac898895f225a3eb2898c30313ba42c43678989139e18ac2f992871e4a193443386c90dde0d6472892cf128d44b6430876d167942c61818ff69e230bb476b8c549e072554895912d12c1397628584ca865f20c43444303865e16fc1818ca3a72e17025ecd24514562f62462cca3250d213e4278c8c86070c0c2e0832f0bda4e4c72e898f136226844df8965053612a41f188c51b9f373c4f14c4d929a31347818b7e9cbb170419785ed27264e3c462c593065d0e0e008918e865f17041819131065e263c4ea8965233e33cc14d89d510f23c44191907f0ede2bcc8a68359158a1e747c086c9044a2dfc34f866f040225348588fe6865f0c0c2e085f307064e944ae8eb7130e0cbc14d85070596397443088670eda1bbc15b839716fe02d40d78945118a1344211813aa74b0c0c1c185f30c564e947098952a74b170431585071e4a21844048be997d2132a72ec9871f5a186c9c6438386060e0c8028cf31cba3ada679ccf3131d397680288c920110e0e1c183031cba18ca561c29b15853ae600887e89cbb17049c9841b0a02041c08484f107ea0fc47fc92030d3e0df46f946338be6101c319898f11ee24bc4ea89b1137e25948cf84a9053621e4191876f0ed22bcc83f8ac5102e1d3c3ce835f06ba08ac5328b7f1cb918ce88f9217214e18ac792886110122b4c2d48633076a4e944ac829b1d714e965ed929f09521d14154829b12064e8e2a18024a42f485c4c053a187723a729ccc65713d54d4632b89d68cfb021c33e4383a2620c0e2e0830327320e0a5cecbdb173a49127a3c81f19ed0e0e9a883030b8217cc28383831e8e4e7e321938c9e8f16849ce83b101ba0f241e084230c36192c138826f03362fe400e87e90fea1f4c42085a901d20a841058f4710094e7628384ca9d6f3adc4c350e9a1d2275a9cdd1990c9e27929a8c3030b824d449ccc5bf272f1a7426553518b820bb418186cf07064e1c5e98fe90b46076c0eb8a591d320b1c1bf80d502193fa61d785288607170418185ed26a226c44d08593272626fc7b184a907c620643b184e701c23fa49cac2ed0b2e3c9a9c9d1050b8144be4d6912f13254d469a885412721192624f86490ba94e469088980a71f4804327861f271e4a1c4bf538f8a8244be89789a4a70b31dc4c553518b820c0c945c2ed24ed1d463a885cca45b2f6c59a89a4a4430bb49c2430387060c0a882c69d27050e0e2e085f30a02106c278852907ea0fc434f82670b424d4488242678bde22e210fc3b9134504162f985c10a0213c41f883f508364e1c2d08529020a087c2f786110c2e0e0c14981c104ce09a416446dfa45a2642181c6df131e26c44df84a92442278c327914d13aa24bc47b88b70d0620c4417883910121d1440f86ef2266189c1548601076a06641818f369f7b26fc49788f7116e26841dc8e3f240a15642ae87bf0f7a2bbc5298a510b522cd412d8fbca4431b7c4ea898f0b824e1c91046dfa14e1b7c8a6854119df4a2c4d647f3802233ba36fd0a70b821b7c9c38eb68dbf17cc2e0938f242218ac792886110121de436f863323be20242d483b517b64a7c254874505420aa448387f2a71f4e1c2e043b383be0eca9c6c0dd09954e2e571920883370354178850b03354e2627e9382a51b4e1c8bed28d22f94e1e1769386a2fb45f429553878b424874793859f0bdd4e166e88c54a36f46dc4c05383a51a13c2330c9c10cc226ea9aec99d0cc2268a99bc9ad0cc226ca5cec77917b62e727f4c98f13424cdc4bd4b9d966a44522e0c5c10be24d747f48b9ca6d72dfc57b8b449fd34d344c689e126ce41147f48fe320b22f3c1745261937a12a44ed864f125623cc459829b26d6373c548874306be0fac41887690e0a1a0c6cd832b0c42) (ReplayFast.packedGroup 6 0xa9c76286dd25fa1bf412e83929e2f106c2c98e0506da2d12528ce05083627044d989df117623ec499859313ae3fac4d185430a7e0f8c71f83b9184215642ae87bf0f7a2bbc5298a510b521be478b8b349fd70c0c20d8c1d0b263f34702894f083630744e09387199326446de93b312f930767028a70883738141818c1d083614143e284f305e2384488d441b983a3814181841b05de1a942868feb233247c46649249939e26ac808c9d9206e266a664ccc9202147c62cb8f27220703e49284cc9a3324d2466489bb136e40dc4ca4cc9a692466460f886f17b60d842548cc91806201c4cc50119306262c881897e9b030d8460f8d8117ad3fae4e089df13ca268c3278c0317b620c4924441b9c0a465c8cc841b131222ac4758923135626e48d2910f13b225d460f84a9054221bc43687e50f0603dc270853f0a8603c4077852b027a0c241868325046a08dc37e8d7307ca1b7220dc3031c0a30747f5919705e2106a7f5ce0518de3fac9d38e0506de3fae63789c11366277c4c888bb11f624cc6df8dbd12fa259c7f592c70f3616245af4c1da3e23074295852926ee3e56279901109f130768f88b4506064e549d492db276226244c08983224224ec4c589530ab62e340de80bd183a21bc439897f0fb21cac3f287ff15920484270858f0762010c1ec8f94a5b70bb4352852b0a5244b423182c7058a16f400592db1dc94ec6702804ca7534e5470291f127520bb42cb852b0b2a20ec0588f26a72b38149ca93d113214e5670292472762451443a86ef272a4f167288940a72b381492393b1228a21bc3bc93c910ea1bbc254913f05422e549ca894699b31ab466c800aa7634f144e051f1a7624f1c295912d243a47c29e5c3af0b4547c68f8917ca78f4ec49e382ed0a5614a489683af0b46075c16353c79c0a4f1c8cc93d1183e21bc3bc93c9279625cc4a28b95136d4f2e60f886f10e2403c3f284a927954f464c19121127625a44c5855b19622e329e5d3cb221e4f3e8f68974a79720cc73193caa79b2efc4a053cb97b62c2401c8809161a1f9425483eb07d21d1415082a7055224e44bb86d90232187497e89f4a793269449f8b9512d94f1e4e08991278b253c6df897d05423b045ca53a79312260c89093a6a7874af43578179069d4af6233864688374af420d53c193124efe4408968a77b39444a353bb928e24e49dcd3410b9d4a4e28084f3252613c29d4c9b3275226429dbc9b9174a26da9d8ce0522354ea64a7915d12cd1e961b087a4a69326ac4d993371e15379e6f389d6a06f18747d14e058d962d126e7ce0515c631420a5c733029532ce65989a4968b2d146e790370d424e0a8d3c9b1234e259281bcdcf206e14042798e11979e49425a2cb451b9e0c0c35285051c213ebe4d68faf22fd2d169a48dcf206e0c0c352850510ee4ea44c78965129a2684191829b017a06f45a2877115ce2d0a9d7c40114fd4d264d8934913011b5e25a86d6a45b195c9165395a72a25229d3c98b272b156c6a44dcfa06e4ea49d793a713ba373c4bd85950b2e14ac41f80b12729373e4d089bf07c626c4254898f0542373a9d3c9bf131e4e9c4bd93b1276b0d6c9d9d10d17294ec69d5894ca75f4ea44c78965053626c44df84a913ba40dc18191a70d4a45744a6850d13420f8c6e7c5931b9d4eb63bc92089f9b14347e653ab85e238aa9d4d349214d4e9e1768e2b1c214d269a49036a74b255c194917f258e216a9a4c593065245fc431882326914e5e216842f1d7e12449c9c6cd0d913846708852aa7234074364538f86b624e29c5d1db134a25b449f8de5223f2b8c5cac2a1172940de88f898f13ba26c481b91a712ca0bb4178897b129a0d6c9b5d38b1ca1469e4c7832322ba25341778888a2bb0c8c14d936aa06f447c4ea89b1131e0c0c3528fbd129a4e3c8d3903722ba25ea8d3d11f06061a944d889d51f7a25348d3938ea06f0d6c15089dd137e40dc5104fbd93ba14142868fbca71f263c4b2832305364dac4d8535f837a0adc579879d072d4c5643386ef1ff9447e98a911f05da15049c889aaa23f447c9af8541262a0c0c352850d0a0a26ac897938727214d7e2a08981065218ac3558fd19fa2219a98ac541242f485c4d452bd8a1a1a92204c409135147c62808e8b09e534be67d8d2f10d9384689682c5058e38449af51a786061a94282850122fa4576295921d225b02bc0bb80da8b833b1427043038b820c0c082869d099e14ac265817701ba22f48e8512987c6127c0228750820b170418186cb020944168948af7167940ae4db89591d5626ea800c95d0c3a25826a6c2ed18a904162e081050bda44146a64fd18dde47a27e3c1071e4d35362f68d4d24f629c432b804d130625fc72bc3e3093e3f1a6a6c5ed2516164c8cb841b1cde353472b441ba3322e744378111183e47c2082c41b020a29c47c9c04d12d248bc93d4de792ce268c6e2894e9a8f261c4ae89d71352379c4a241998fb21f043f287ff098e066420a4ba58cae3c2c8008f931a8e18bc31683b9093e3f444c1889f122e237c60f886f10da20245d2500192b23eb44aa4f939e163e8c6a3c97f132a4af46a34f0b934a40ac98a441b820a170418185f306da106c28081070a5213c41d5848900821684788436da54249ec8ae9019009a29c4449890b1306448446990070cae156c61983e907d6))) (q (q (ReplayFast.packedGroup 6 0x295a5d1cba31992253a806d1972066201c44089769a5312a42a7896718de34a480646458d9619128bfc945108e25ca7e8c61d0c9e12a4619868307d220c440487450c4e16ac15493a297ab28b450c4847973e2f545ca4645833215dc2ba854f0c8a15044df89651fce12a41be8e99158e080407084e50fce205c50c8feb13c519162a089bf125e23dc7f3897b095209d4904877b0efa1de456288170ec61e7c532884716ce19121d1c1990316255c1d18b0b18fe26cc1b0854f206a3f441008e989fa326cc1b0854f19df481c81a43a38746485a5d2c68310222f8a1d1c3a31352164c194912f22fe498c7e843a38b4a18ac677938724210db67a986270871062e1b6898d03160e8c1568ba518d6489c930c59313c1489e4d7898d04ea49820c5c36d135e26341d182ad174a153c635827513a62634191829b137a12a44ed88f3125622cc1568a910ec21d0c5e887850ec620141f58da3247227d41af818b22f134c60a981809a5f0efc0718d3086db0e8c1b689b9135612a44c4854f240a34bc4ef52059356150436589dc9f5f4b544a74f47802200547d7463388623d1a1b6c3a30c660db2432c6cb131d0db64c0854f1306150c432898f1216224c89088d3055a14fc36589910cae30cc1f4836d0b264e9c4c5829d053e44d436e86230df918ce156804d0746489c432854f24ea18cc8d3c6cb137d222632790368c6718cc3658888a017215c4b54889864612a414d82ad234e38ac80587e30fce2bcc3e182b7098a4812319c2ad11121b2c3194fbd8022005400988288c670bbc4ea86331f7a1a92444c3230d96222293ac3a310ca489c365915d1299489e2a7927513660d849138cfaa4eb219490bc6cb13613ebe00988429a7b2fec15b81e91a79301632789ac95ef0c8c8f48af710f1219635390a70a82153c15688650b26485a5b1c46b0529290e2c78c051e49219646d889b134a0ab419493a522fe44bc7d789ad10c2218c43288670c3e193c404876d10461ffc3778cf7148608dc11a82330dae1eb474f8b630b5226a4931cfd524212d8e46d889b127e06f45b18da11c3e163a923c4b307d22f42920c35f17ad48e66bf8ed18c5e3b421d1c199131a0ab41d151f18d6248e2848c10921213f1e00b8fc6a2d715cc8b54abb86fa2aea843c1ab210d2a362cf8a8c8e070a7c38150eb85aa03c407790eaa3db18bc97c4d9fa556367a030cacd00c1169e04885a6908f2d1c4234d0b8d1a342a0bad11d02e946768ce84ca8c1f183c0344c818a1a3202781c5c91e0515a61f58568a36b164493b5195a36a132a627c015189d421e04290869a2b15e468a515f802a4cea1ebc06707ad40c60099030a21f15c42944fb985363ee25bcc29916f11c0e25787029da70bec769506385d64b5a819c5c927353f369208a249f5b06ac8ca447985f6491a229c45308f13d362298f4c9f2b1b6c5ab89f5041a285271ece3d077d3c1e2c583949de7096c5b9858b0d1539f66d8870903ce1b72702c35f036a3c1a6aad06325ea07a43168db116ae19647798a148ee302441cb47698b8e2a8c2ca859724fe20d22e0c69710aa1bbc428881710960c8c46d8913113626ac4d68bff14320fac73e43a3833226bc4b18d550a860e8a2d3c1b50b161702106c65b041a173a1d1c5f90a32164c191829b135e26f425489db125623cc45989d3074602e415b876f0ed21dc45798a23102e1d3c54e879d14ca131c6d085a70b5618bc6cd8db08b4f07c42d392fd1b610e8e19184a907461dbc3b48af31446205c3a7879d25ea299429f8da10c5e2d5c3828d9b8cb63b842e743a386460a6c25482b718b207c40f492f70a7e0c8c5ab86db0f9228541f483a30f3e368421e88190ba61734770873d8cb227d221ec7630e7a13842ac843c87470fa43f28bdb0746299421e4d55833226bc4de84a912c60a6c4f089db258e1da44028a9110421e141918ba5056e366c62c80b903be32c46aa861b24c633da6aac1990606171c2959275239d32c649588f313a6187497a4635817212a429f906303d24bdc02a8b570f9e18d260ec3690cce1af25d2c9af137a258c4f490fb095234ba331c663168b08442e74a518ab632a220dc0a104750dbe2a0896483330c0c20d819906de164c94685010d4a14a402b846306a610ba1b7c303168a106c0cc8e0506de4e0c2c985051a8e30749d88989130225fc32b8fa30c3614a429586af22be3e521b7c50109e61a9429484630b260d4c6d4907d02560bca0ccc41b14a232c42c9836f174a26244d589b9234a443c4cd89cf1aaa127c254914507720bc4437819910e52e9620d8e0514a232c42c9836f270e2e9432b8c1f10de1f045ed8fad245a328c1dc8be31c913eb632b8f17910225aa6aac41b1c0a2944658859306de1a448f891ec974b26044c1897f1f5a261a1b7cba506de26225d2d3b7174a26a48888d55133132c61818f171f9a106c78b859314a2381434891f123da26244c19121127625a432b855b196240ca8f6d247174645144d589b9221e25d443784a90fca47b28f8c41b1fd7164c9c34ba38cae307c923886f10e221d43bc8bdb10661bbc9e48feb113e245c46f896f136e4f341508cad1b220c941938ba30e893fae32b8c1f10ea1bbc43987ff10de21c43f284a91cbe2f6c32b855b01ee14fc2a18d3509c2088c1f583e9277606f408c80e30e8a) (ReplayFast.packedGroup 6 0x156c2548c3307d20fac40487e517b63b4472c92390a8603dc9528e4b0dfa27d4261c0ed0db902fe75c8e0d098626e44e08657017e127c37c832e817f130c4dc8e0d1382195c75c836f0d22022c05f879f106221bc81586890b3e24441ac8f070d792446877856b888a16847d2801c817f26e44e0865711be245c44f8809162e1db45ed8ed103de396472585ad04560ed405f86db16ae1bd450a8047053e2f92261ceb91c1a15ac45588eb13be156c2a184c30df21fec41889110a7e1e2432f865d15211be61dc8fb6898707bc4ef855b0a86248c47588ab09521be43cf87fb0a7e244432f865d152216ac402880d101e1d3c57387550ee608ac54b8047017a130c3fc8db0952f248c47588ab0de61bd438286db036a0ccc1cb4a918c5e19fc6b981b50b1d244643788310ab61f7c35e86890d060da43178e1e8df307bc25488090fb22c5c3b687e51cb2018411584e1017202f402386f518be0e6c2d6456b9d7212a4706836f152224442b5855b0cae150c71f86f90c2b1fec69a84908ad715ac203861492232b3454b8b0c8df3202458b8b0d1cc21be230ac4a9152222ec49986f90f3e20c430a85590aba244432d89f517522d362c3868a92232d24344861b0b162dba30ac6f90ff607bc2548a910a86185432d865912222fc472c8ed10cfe1b6c884858e92232014407874f0eaa13842e582248c2b150c37c883103de12a45488b491b221a24619862f09360fa436d8b570dea24443a687e3102618541158da313ea039c02349118f4e3a445a646f983de12a454888090fb22c5c3b68e5900c248e411580bd122115ae2548a91117624cc4d18e3f1fda15642ae87bf0f7a2bbc52992390df215ac59a4fed87c630827d7caef24713c2e7c58e731b453ae670689a51356226c48988db135226cc2ad86571e16101c5d58b490c5e391c3cf883110de1a243ef8c1d1c3e06ec85d4e478cae2d24317862d10122c5c5ed85ad0c2a2c249588e4b07360ef43d687b30e0a285402a836b053e0cd483f4e0d8d960dba548c039006a00dc764436f86de1b3c348808b1522277473e89e3229a38343278e469cfb28143ba8fe71c9b0dec6954e0d9012275473589e299b3336469587f30eeb1dd40ae8f649a57056c2538ca299b30de48a4837b002a3ae2548c5411521328e0428577266631fe225924c952318cc4d447758b3e4c2a385c379260518ce3158e12892312a461983eb106221bc29f8c1d0fbe1c147268b5688132f6c3bc82991eba1d1425984b51d8a1b742e686590e110e8e7f682e886df0dbc4ab42bd8ef21f947ae8c8d05aa45cc270418b881226ca082c2a11a55022e1d186d10746062c4b1898d13b623cc49588b3137a26bc28c808b092204142a78c6b0d8a09d415e82eb12964984254864f0e1630cc07380e307d60fa44fa8ec50f5208dc72590e516d10af6479892b11660b8c07085930e162782082c3a30316258c63f89e713b6022c24889bd020a164c4f0864f0eea0bac4a582bd2252267a15ec2eb13c2276c31982bd0b761aba319c64f19b21abc164861b225a1a0c2968633105d1dd62cb8f27220600a4295470b8c9e12a461984e507d21f9c3f28833102e1a0c34490e11c96150c22d862316ae387c50a81b506be050c3854491931a164c9b389e084ef06f45ca87750055022e1d1818b12c626bc4c68c7f13ce274c4ed89bd0922153c6518a9105d6252c289804904ee161c03c8e0d133e0f8c1dc808b008a45b43e387510b521bbc3268c5b1bf938360828fe5080a3326244852895230e8c0c589630a9e263413b8a911a5244742954a918b4222e213bc9d3135e278430e89db0c9e26f42ae855911e624ac45985870d0220c4417880917b62a4440f85a90b5628641548a49076a09dc73e4ca3895226344bc82a10d1e1dfc99344918746062c4b189af131a274c4ed88f3125622cc4de8e3f133e328c4bc8cc909221b142ba8c6b0be2099c1758513009237ce2cf8bb71fc9099e1718df30b3e099a248c18b0746276c4c68963135e31fc4f389bd116624ac47989d3194625e46648e3f133e12a40828faf05d6252c289804900f23f941ec840509c212443f58c5b1c193ebe7d786af058618f47e8c5a103f93ebe9ac800a9a53168473f4cc9935e26f449588f313a63f444f04ca389520a843b08741248e2f443b18a23102e0fac29f8da30a8603c40778a2d1f2a173c317865b0b56079c7624c7f874643f247cc97d129e3ebc10580e911f12e8e2a086cb12c919164bb884712910e8e0cc854f03160e8c4d589b91312257c25492051616277c63f8cfb10de21b43f280f701c22b1c8d48974874706642a7818b0746260c4a9898117461914585899118fe195c56380e11aa603da5d1c9831302242c44991210332153c4b486451322195c1b386bd10de1f945ed80f709c20fac9dc4a578c3a2e92322c6cb214d0e8e0c583a314ae06643228b0b18fe013474c81db04392a4e07085818b0221ba52bc18b074619140cc854f14ae27044b79273275a21ba52bc18b03320e8c3228d29095211e42a7851914ae164c8cb903324e62a4c2b4886f10da21cc43a87790fca207c3ff86ef222a4e0407b8e5f09c234d429f822307d22e8c9d590eb227d2e8e15482a70dba28543e6854324f22da252bc18b03320e8c3228d2908f2328c8068ba305e216842cf88b9018e)) (q (ReplayFast.packedGroup 6 0x12462228f1488d728ec32543cb8aee4cca094c691011602fc07985930faa16542cb8129079617b43438b6108d62d8416380c7144a153c2a0915082531f54348808b017e164c0798129135626b44b684910a23193c2af43cb8b2e1654348808b017e03cc5b083cb08d70bc42b580671f4a2894245844e87971654348808b058e3c7435280c70a2228941e58cff0b8e11ac77241298b2e1f54348808b017e04a42c980f315222d862cb85951c0e20d441f91870fd92a460fc86910116057451292530a9e15dc16080b301c2043c6d193ab0fce205c9a149118a8225ea3eac691011602fc094859305da0ddc7e18ac70b2a165c92885ef02ba0f5c7a8831e8d0f26ac89789b08ad728940ae8d0124a60afc059455f9d1e458a094c0bf0d22022c36780f381e60d142cb8ef71546055475840f38c723bda05fc0f3017e045e36590f8817f03cc87c80f3138202fc4d289591372237c48b889f0d22022c17d87d5022e0d9c14c855f137604a4437886d10ea1db43bc8da7103e3b7c3778d99191a3dbc108820f0dba1d6c37e82391b29157e6f6859f0ad641c208bc0f3017e26e43ea8959138226e44d288df122e164c4dd81170ac2157c2c38589122227d41b4812910e221d441986ef18761a1a488c5890b0e245c44f8d7f0666188c5488686822f227c48b88df134a25bc654811716c221c443a891110661bbc5d14b6186d606d465488750dde21cc3ff858f093e26547ea93c4922327d46bf86232269045e65488730ffe126c62089951faa2d844a040f3817e244408b895f240a03ca5d4c5590aba1b943e78f4d0bfd2b263ba8f811a563f6a079c9df01e6164c8cc40f39fee277c07992e306ce23e6438887510661bbc2ee40f38ab612a44ba859313b22e34437887110e621d43ec87e510661ffc37780f709c214fc47c8ac901e62e8e1b485dd871e0e54190858d0bba1aba564c1b501ce163c4a3849f1faa266a47cc3df1912266c0de8fd5128d03ce25484e10a86248c4758d730e12188c39187b90d0e03cc24f84c717320fba08bc0bf022e1f54488854111f1294654c8ff918ae388a47cc64f0b26278a3efc3331c3d1f56365859320651bce19a86da85073af41274117822e20c47b887d50d96045c48882830a8222dc47b88310f3e1a0c5b386890a86163448c8fd71c3d0a0e05f87d5022e20c43cf89110d22022c2a086cb12f61bcc4a683770d062dfc30d8321160a3a840ae802910b20ba414192568fab045c4378ac9022e20c47b88911022e1f7c43787d521051f7e08b8911017e1a4404587df10de4b8c4d18299059620c4254868914a2161c47c4a5190621a2424b86830c3617b42868a51079641ca528d0270b8e10bc13682610b2e165402c803a942f186c3cf858d16dd1f7e43788310f3e285c3ef8a510ab62d0c4a74a5190621e7c5288b43837a2e5c3414a5190de20c44a7868314a21af4197861b12920d6424b90ef07964a6a3efc89711ae268c49e86830ab61f7c60e81bd0d12150c48c8e1e95931f544b34a178faa285a379c97b1faa268208bc911017e2e8c379896709521f942ad8b4712aa222c465890317b6169408b89371faa484a08bcbdb1c961f94254855b09c20fa41f58b4701ee2c5c3ec81bd01c604646128d631a6608a408b84c6942f268c7ea897c8de72f6c4888ba3017e1a4404582fb0a322cd42d28ac91c7e12a43f28e5f0fb22b342a18bdb1a921f0458b8b431752392c29f8d2f03d6285c26341eb8de62d5c02381eb045534be5ed876d0b4a35241df8e0d0f660a7c6ad805497533d3c7ea8906968712a43f28e5f0fb22b342a187790b4a0a647ae853f1a5e131c05c8ba904163c4c4994ac989521f9472f87d9159a2f6c39580bd037a3e2c564853f01c635245a18d8a9c7f1f642a084a90fca397c566894f11fe156c2d34d2f97b632b42548d49098a0efc69987ad01de02ac399814c974724445d180bf0d96244471f892f116e1de42d28d2f1cb225ec5d4820b01de312a72ccbdb1faa2cd44d04d2f97b6392c47b88b70e561f644a691d3017a06f47c5853f1a922d0c6974e3f8a822442706c5a51b17392c6994d4987d217325d4cbdb1c961de41058f5d0baa32341b18ec4922302fc4d5895712221e7c418886f1752195c4d986cb1a9226c419b8f2d0d152ea6341868924862ea47ea896d1a924b8c4d94d498d9612425d4c689093a255c28c91e906660cd419b8ba8922302fc48889ab0c9e0dba5f2c36b25cd244605f89ab0eda24444d9922d13261b3c3538bdb0ef2255c28c8e4b18be3f545f24c5f92da481c7d54be58ab6244c44d893f037a2f941998c25066a2ea2612c49d184a37da5f2ce83072e1e6c5458a090fbe30747624ba99226226c6c549119222255a54bc683152330bc1cb49118d9612447c289b0892326c430f836f8b2626b205fce0d017e240c465888b12be25644ab895d12ce12a46e6855b18660dbc2a1849086df0fa41f584a91116240c3f28bdb01ee2c1c0708201145a254417288cd254a392c08c9288817f38341b786a70d22022c75c80bf13ae273c45388e7123e26dc88893510b4e21bc5c686bd13a20d64877859f088a16847d287e88b4f150c254876d0fca2f6c2708e4b07d21ad4438887510661bbc34486830a7e244483489191ab60da414f85a692231c045ab8825142a18dc14f8d488df3) (ReplayFast.packedGroup 6 0x26cc4a789a312ce40cc02281bd017a3dc4612c8390e62048257bd1991cd221c4419804d12533dc44bf47d9a0c604041778fc722491ce657c8ac685bf03cc2c9938714e2317c34f80f3017e1ce428081990b264e1c5fe87d91a8e0b7c4ab8af713010b7e05f87390a0203cc0cc8bfd0fb2164c9c38d4700920b7c32b8c25125200647f283d90b9a2f6c50b832e98bf02fc7e38928984b195c5a490188fb3140408082ef09ea0b947e383f1042a00fa39cc0f30332153c05f8593270e17cc39c8d47009a1d464bf892512750b7e8d2894712be37044c440f381e61b3a0c5c9e31d562592079c18b017e03cc5e982df0a021f648cc92490ea2220452f4751831603cc05f8bd305be14043ec91992492141462f87510a9e15bc2768ac11a0e06e410082e923260dcc81c85a28ea302fc8cc9249184a1d4262fcba322ca0d641a2921d225a0c62612d199017e309430e8889126220c4755880912aa16ac0ef9220984b26744a48d57077247e47b84751928a266402281bd093e3dc43a8883107b21cac94a84f8983b4de46ab858e958327444a28999037a127c56047d98fb226ca52fcaff12d90b7e0c580f3017e297c16f86750a9e15cc08584f507b228ec62f8a91a3322a44437887117b620cc2e68a1b9262276233ac4f31d1614aa16fca5f01e6062c33a80bf184a2ff41b98a1b09de0b7c4ef89d713ca40cc755918f12ce077c6a642df817e2ff42a7804905be307434f8d329437286c6c5c1db05d134ce21583a91fc930761b982e104020a1c7c18317064244048cc8c1d03723aac4af4c1da33227649bc85cf268a0e5a16fd199017e2ff41b9856f0a9e17cc60686a509ea0b7c66f8d070d6a21b440f8d330d5e0d1c0e0829303ba3072699c61b0d5a404a683c99d124a252266fc9d1133229dc61dc8691ee1309627883ad147e076c0ee938307ea464c933831704d207025fec56f0ae646425c9d1891725297e0c580bf17fa26cc52f914697fb062c07980bf14be28ec5fe8c3b184a317e4ef897d13ca40cc52b4c258a9e297c6838cdf068a317c61282c29a0f0bc466fca3b233231245488c4f126b24d44384c4f9102276261dc4f107e228fc6278c3b18bf0d144784c4f85e230ee61d896713be27948198eaa9877466461d8c4992a23aac4bb4bfd947617cc3ec86a523320bc457f83671876153c548886f0ef22f6c80892130b9a2ff45b54c3b86ce13cc0708c3b16d64cbc16c4c3ba332337a57fcaff12ed2c4e357846f20e12bfe4b98975111225aa42fcd0712e51f664ef89d7134622244f240f3831602fc07985950b2e2bfc51f885f1356255c4d993370fb2153c2b785730d6a3d1c43787791626317a57fc5970b2a03cc0c580bf0a0a140457f815d144a3e942b784ed089e02cc03280de95ff20d441d87ed0106020403f87f5105204d40de849f0a9e2b062c78aff1951217e2cb859501e6062c05f8a3f0fb2153c2b7857300222c4c61d82f310be1a9487185b301c21abc1908ac112ce277c4be89a3129e0a641058045017a3d52560ca9110de21d439587790dde2b041b3839105aa06f414c8936987716542cb8a3f02ba1f642b780fb21c602cc43b85ed025e3e9463284631b512c4e0ae8a5f020e0dcc059831902fe037a560c9511f1624e2548c7d51cde1f5465492368fb32f3c2794687888641c22afc3ab0a5111ae7458530831702fc0c585a10b26167c19e9233256a05742488ac10ae61f640088f670492016478a8341088a11ac30c418b817e164c2af868703151f661b98375189d157e6f1855e84e309c41ab455f8b2602fc34389d513ba259445b892f11ee157c9cc8a5f129a02f43ec89a10b3e16842809233252645ac1b992b494bf374408082ef1aba15bc8c98f268d0f24a40ae868715820c749598c48925316842cf8a3f007e20ec3f68083007a020403f90ed0d420b948e347d98772127c7d18543065e1f643b68b1323d91a1e83884451f49198657c82e48c9700f401f82e488a73cc418b412986b224a205fc129022e04a487c81291372192c4dd866113821a4404580bf01e626dc807861d068a0bb416181df0b56201440e8a9114920d641168f82870710e42298a5e825304a41c186910116146434386cb229a30ec4d58913135226b44d8864f174a1a0c4b6882f06ee009a697c9e30a2225ea622cf7f16fd31069bc83968b87273c4ea85c313a130ee61d838302521a1c365914d241e2444288920098771a4404580bf0d0e0bb47e181db017e1a44045868706ee2b1c07082ed1f8608041c186cb043a0a3c842854f241e12a427287e724de480260ec313279614ba343c6cf07061a4404580bf18763bdc343861b0de3277c4be903317491a1e0948687017e1a44045834518760e0c51d80171dee186c649920d03be07547c183590de2307261dc687017e1a44045834505da23c2343c6cf070604a4348808b017e0d145e9868702aa4834612c1fd04de3bda60ec55b0fa92e8e4d489b3100e26b2548ca8b24e128ee62289d68fab466435e4687a4a60c7403380631e6248fa248c15d1892124429843838d22022c32587750b3e1b2c73e8a050d0e328c1c146878eea004c8a48d2a8c971a4404580bf0b3e168419e86ce8c1f3cc40fe826d00b10cf61a2860f25da41ec01f808100fe00f419e460f9dee18ec307418b831626aa2afd23113d5)))) (q (q (ReplayFast.packedGroup 6 0x337c2cd80830d964c1a699d0371069337e1bc9020989b31344d040df817e3fc42ce859901be056c0d5908a89d7339c936412b8b220fe42808d3309ea1a94095804881bf02fc2c88ff101be17ac2ec8fa309d6337c2b7925f2049337e05f859101be17ac7d18ff11616460a57cc93d19aa2522275c0bf01be17ac2c88fa302ba16642ce8ff115f22c2c6ca8321017e17ac2c88fa30bae16647f8854f09d60d147bf835917461a7427a80e101f639bc5d18cdf2022379c6e5501199be312435e8d0710de4044827c77916d53dfe05f85eb0b223e8c58c822d0bae16647f8854f1f4a10c434e84f501f63dfc4d98e6f9cde259a7bfccdf1efe372c7db8de79a0e379c14c904a9eff312468383670d6e4a3c3034cdfa0a2337a57cc389050513ae8a68f7e81bf02fc2c885990b3a166c7f8854f15f20f642ef848f0082417c2c2815d07f213bc2758d9501661a9419082bf02fe037c7d286610862413c1168b1906b242ec4b389e513ae439630e8ef4a177044443790e51b9642ec82850e5822221bc3e08f9310da207c2ff8cdf21764002827d04f1b96414485d883110de04444f28c29134542ee40487c11cd63e4a827d165209e27944d1903713ad413e088886f10da1f0440f86071f252be605f85990b3a166c7f88af90112460c0414af9a1762be482785e6a17742ec82f85e7010243061438b18a1773fd41458b190101422e0428282801b36fc0065083889637e26d4c96f1b5213827c9cf9313593dfe7bf90830d550a0e141831ea107218442d8809151604444d989e520c7275c76c89a298a326dc4b98c511289062e0c589d496e32dc44d24f7f93d63dfc4bd50519b56275a7bfc3671efd0f961f28a1499cf0194673504f852219ea825c65118913e4e7c989d0a07327544bd904f12c93fc605f85911fe1409e00a80131c1940662cd859d1c19404e044808724b214a2808c95712aa372c81b500d92ba0a644b9400d9366268c4b3894f001a275a7fbceab13ad3fc605f85990b3a166c512852923023e8c020846320953ede32889ac9bcf19446f34fab8c7a1aba7d1c59d0b363a2441d88430fd233544144f939842267278bc53102ba3c5a7bfc9eb13aa201c4f14f55888611ba670c20b19c13d462ca859701013cb64af8dfb13b13c5e2ca859701053b96105865719c13b564db8999139e47844b9400f801e274275cc2e900520c7a747ca4510253a0e5128247047e499404040f398fe16540ae8fa5089e3af40794da9a58625ba63fc5970b2a49448604adfa3322b7a1abc19902b62894253807e833302140438c7e81e701941ab40bf817e03cc2b881991d0614048c284f307b20fd41f886cb1fe634ac7fc83790eea3284512864d1fc638342cb903d1fe245341908da90b863a3c4ee89d90d0629144174e8f8b9a204c6978a452401170e8a685c29b5319847e180490d3e36a2741c0bf01e615c4741917c9a57021c514837b1a564d32741c0bf01e615c40cc9085256e41142b890851fc630347e186a1230939be4be82991bcd396645788ef124e1bea71fc8a711ce247c37d4e0d808200f427c466182020bbc3308d5c9b832f7c67645738b4201040ae84910ae6414400880b3057e36526d3c44f0a513656964831c97fb2ff42794d4b93364d7478b4c858a8231564d8894d1daa25944ea89a1185b1a340064b9381f613d23d2c321259511ae4a68f8b12c90b7e27884f30ece11aa079c0f305be1e945c989911b7a277c4be936b129d2e4e16f8b930f4a012405f80f3033215cc2b7854f19d23e4c437887110ea1de441986ef190a195c9df8361185a0f647b891150a0213d46a6810b207e005c34f88b897270b7c0798b930b26465a5c9c7a500920b7c05f80f3033215cc2b7854f19d221bc43888750ef220cc3778c8518aa14042f685931a960d849c08d4d07b22e4a6a6c42d085611a414a4d4b8cae260481782751a99315607987a50332153c16f8ce910ea1bbc62a8c85a34a4ef262ac0f305be06642a78ce910de1de44388833222a195c7b847a585be03cc05f85050f4a264453889df12fa488c8cb920904160c842d0877b158a205c2e982250b3e0f640ef91c905911e9662a80bf0a0a0b7c07981990a9e36547c982f10d4a33a443a86ef10de2f6c3bc8c850cae4efc1b093130f4a201c9c047a58b421e92677d1b719dd32168d289751312352c1ca80e1035e32123d2c7a51611365607981990a9e0b7c674886f17b631549d58593009a063c93d916312d1315605f850505be03cc62a8a71232e0bc43528c5f8b2617ca62ac2df01e606642a780bf18be17cc7e78ce910de1de488a880918aa4a841dc804d200e16b262fc2df01e606642a78ce910de1de488a88711066164c8cc8f7098ab26ac8db933097fb03ec9284af78b5616b430d83b117751f665b589568f4b0f6427a80fb0b3e00f216fc6cf01e606642a780bf05be2bdc2808bfd04ea1f643d282ed18aa317c7e3921d03ae422a3d2ca711b2a26ac4d6893f12ae26040de83230f4936568cc8e6910e221d441986ef009a353644988d312761a0c72881bd0a861a2448c8c8386d6387a3ecc50102020bbc3e28c830fb12bde16f80bf01e606642b9856f0a9e353428284ed15ee1ce639c8a589a9b23b416f80f30332153c05f87d915ee0bb462f8d478be61a9262fc2ed25161a9257bcaf713be) (q (ReplayFast.packedGroup 6 0x167c2488cd914a23f6c008915f212e340c3d5879901d2082c5d28b6d05b2196c16b83650d1a0a8c1528c7c838b45340e2877d0b862b244ff895e95932b2446a45c39d76170a564c5111fbe258246ac9731892193c4bb41c5a29a141c0e288ab11d6251c4ba89cf037a23543ce882f072e3f5c5b381b70d160ce470f41c58a0e2b240e2851113a1071628381c51947168c1d484ca838b07141058ba50cb6193c4578927129226ec0748b6d05ae0b6434682a506ca31f67628ec896db23543bb4ac992e625dc3278fb311ab2bbc75644498aea1124298859f25d5012e36580b700961df446a85a114860cdc6088b6d139e2b2431583591de92db614c833716da18ac6334b6d99b23e041058359109d290e2cf8a4295c7004400a803a82f706fc0bd84ce957f021c65148d58efa142c8a68f03066e2afc4ec897511aa273a55fc77d1e060a5c14c8337229a319c2e148d5853246e45f988d494871dd41e58801198e057455f464999462942204c82f0f110a5e4b5840912dd012e05b804b0c92304414b89471372257c56481bd01d20a641ac8ae2852f2db48408067052e290a63bc359195d290e2d087750b3e0f2c2018cdd148530464b5895112e6127c5c5c62b1d5e2e2a5b6c7750aea15dc5288a43a12e340c5ba8fbc93ff42fc796404b809602dc32487750b42167c1e5849113fe3f6a248c5750922020a4ffca51212e42947de46498d9645345e98649128e26e44cd8975037a011407487891502047a324d14d10ae193c3248b6c90af25244bb89bb16ea2672324d14d0a9e1b1425191691a0e193c7a58de7045a31f49778600816f1b2c05b830313fe142c3be86a5200a33cc3248a4d2712049469683cd148519264ff80b70d961df48028cf31486383c19b8857130626244b4897f07c6082c42783590d921934324485793fe142c365877d200a33cc19b8a431c1e31bc26583b110ae266c4ba8fb5093e0d6c83f884f0f3e088477f4857866e215c19b8c6f1c9230443df49ff816e27fc27e867493ff1b2c4ff8b3b931e25ec4a693b5137d27fe59d89fe98634d5c8174b9da5e614aa59dc507016e0c0c0248ff3272d27fe63b8593230a4e143278b9d1d1d02de3658571016e27fc3be8e2693ff1df44ff90051c1e290e804832914860d6c42b9104948723244b949ff93fe164c285871c93ff1df4637850b1e060cdc9c2861f1c7223523bec50b16751c764529234881345047e58976816f15c4365854f0aea15dc6188593097a146405b898f12f625344df835b037a2e548b9884704ee1df415684b50ffe37dc0b8854d018a1c743f840b794861024684889311a6242c4c1893b130e40bc0de8eb712a615144ff886110ce3bec88488090fca1bbc05d80b716e607a42d48b9914253ade28385a12295342628383291a12251c42b89389a13460c4b98f2510c220247564a43a00618ac4a289b7223e25ca204ceb71a12290c79289471272250447f8887118e340c4a2893710c209d455381e908113ade2d08eb71a13260c4c4896912fe342449d4eb7948624e46818765027a45ac71d852e9487460c0de896b093e290a63bd1851d6e18ac7478f250652218c77c900a986315c42a786cb18621b2c2b891269863383c6189151206e31dc3279184a24f45348939187a29a34bc4ee5127a70a449c8c2c947137226244ba911fa23e3ed2893c64f174a449a8c1d3151e4934260de83e3093e34248becc0f0b1d4426637886110ce1db437791091ffd45ce4c7897b129a25946e789be9df731bc43088670eda1bbc77d8ffea297132c26783a9229545b671d8f9f0c3145ae2cf9324a14b164c0cd8b751a053a3e4c1896912fe2dd449d4b6d9d1e2db46f34e8fa48a26dc74789ba9bcf2e944b5481190223dc2571c2d515c642925bacde70d1a2dd28a9c94512e6261c13b89b6a28f134c8d980d9075e4df259ecb3d131144be7cf80dca2130cdc15a50f598e20c6a7a5c54f206e45445b08317063e190c7a5916906423c54293846f076246e468350bba3de134a781cf0312bd40de6189151173b0ca463b861f173a251c0de8a96973b31dc5ce883118fa402a7bfc64301b92afe2ba8abe9e9745448b4914d1e963c0c7bf8bf11d5243d27a5cf4b13353dfe5f18f0310262bbc5f84f4b93b2257c24f8e6b1d521a026f3c3e3041603a47a58ba09423284445c467b808200fc04085e70b3219ea275c0df09d615ae0ad930489d7037c05f856b05960ddc2ce8de70032057451283190aea294436590890eea0bb42754de781be15ac16580bf206e379c2ba8a510d3e42222b5c0df017e3dfc2a785750ad617a42f5859d221200640ae80110c1e36541bc877506422c64365869f045a13ac16380c7225e453494c913f2176341a89fd1531341442606f8f7f017e15ac2f585e90aea3e8c884512f932626a4492893ea25307bc4aa5109802a3d1c3f98fbd093e166441a90fd8c3a3b64754868a8ad7037c7bf85750ae2153c05f859d206e00640ae80111b2a19cc1bc877506422c6475e86cb045a0a1c27585e70b220f641ff91030ad643f44d689b1135247a4484879ca2070bc443e50fda29a4a6490090bb137e25ec4a68b7f0fc2342285dcbad10c6208c30284311f4940de06f8f7f0aea02fc808cfa31fe31b0482f4fa38b3602027bfc0bf0b3a379a737d2d1037d379e05f8a2501be) (ReplayFast.packedGroup 6 0x153c25e85190ce602042f3809d0192080410c84d307620f4445884510d5e0c848ac81d1133e27844e98979093e18743458c2f0da907468ac869b10962144424885310aa2bbc3a787ff0dde43dc3e18e79106634dc520849f0e1e0f6c700854d0fde1fc43458a1500aa0a9c117825b03a1290636a896a907f012c2ba85770b3a1324520902f18d60f2c00888350b2244bc3f9925d09a6187440080b52366017c86d8fb9089e0c8441f84670d5d291630e8eb494831674264804b0b361644897919d14820202264c5990991290e067811c89931644264468795461abc3438b128993132402585f693fb1e244aa44c993fa16448d189fd0aea36142ce84c8947f289452149fd8b2227f466f804b0a5614a4512925d02b6496451f8a438b3a496a51fc59d20be1fcc88b8cc693fb27f426549ff80961b4a4fec04b0a2a15d42bb859d09a6032480845c38c36170c42bc9d31ed626622e1c0f310621e244cf8f0d12a903ce4048add0b561a540f789628097012c2cc80f2868325ec4df898f2766253210dd38f127503ce079821b0a0e170c9ce42e790f22a3c735421b81e6141c02585eb0b3a0b9c66f83410ce24184842821a8683289426583c1007601046a642e785ce012c2ce80f30a0e17ac2ba85770d82417c7d1815d21ba132a079c04b01e615c45268e9707fa0fec1a085990ea33c442944341809615c474b83fb09fa16745128a3e81e7012c2cc80f285cf166402540f38096164407983410ea238ec17347518682468c07983410d3e012c2ce8e3b0aea13268b78fa50d82166c01f85e684ef388c84b8d0304ee40ba1a0c25301e5047635f834104c20c72079c04b0b22047402580f31c7627f428584c921ba04f442b85290b3a153c365914d13fe22e460887650ea2261a42bc11d009627f4285859d10ae46024fec6a50d963dfa42bc04b0b3a38ec7d28856823b012c2c8811c8e3b06f44a2411d8e3a397408e80f309a614a499580b508621b24365864d229a27f44bd89bf131e09dc4a649fda2a627f44bb89bb131609dc4a449fd948a3d4c394882322aa4db2461c67127251c760258e5d0b3a04744fe88c30e3a02042cd804a93ff44fc4ea49fd8a9e03cc36584d3016a45348a9913f1a0e3bec7928dfb12a5047602585911cba0474025859d13fa230c42b49fd81e634042bb857513fa057400880b31b2a0de40668ebd1ed127f6025859d10af3e8c38ec5770aea153c3f982979a0624947de411d81e63974025859d1c5e230c2cd8e89218a134c414801d0fea1fa405a849f008a03a430e868b15020472079c04b0b32012c2c880f304a638ec14b82e78d4248d214bce3b00961674165859b234615d42bb8fa501022942147c37d235d094e35084ca81e7012c2c880f304a638ec86e852900521b141714253809603cc12985750aee1b1491582e684a7012c2ce8e2f11863fa432540f38096142c70c80f2838b094c8b340b7816e14a2079c50b0d4a1b2c9cf40b7a4b2167495c404b809602dc2b88dd109fa29340798d23252644ec8488e99173903ce14b80b7809602dc2838e0f051e03cc34f907d038a2814318467593aa263c4b2864983de0c8c14d907e8c633afc6a640f3809602dc707828f01e6141c35284cb01ba182c91a449196fe2512147c04b016e141c14782ef038a0f042e183770b4607740ed8eb886ab00a4174428f8d96190c05b8507271a1a920e2d39d016f07142c980b70d96071473e898f137e26844ee83e300960a3c9c38c4d064625920e2c6cb038a02de05b8593009602dc07983550d421c721aac0b7051e012c2d080f3270e0d5471d852f00523c9a1aac59f06aa3c9c05684d286ab1fa440088c90fa50a3e147804a81e70b2c1bb87750b423e0432440b780961b2c05b80f30b2e124417685950c96033c16382c503f216f494083548923012c05b8631092203cc33a86a10aea15dc36282e70b2e3d447938029015a42ea248c0b70c6238bc05b863101e60ec48e7852906b210c478184910c3e27644c589bb133a355c6db83e30f7e103a248c9fd10c6219c55a88230dde12442ff8cf70c9a316c89146758996170e8e884ce81e7012c36583770b8605745128b050aea03cc86e92908c63012c28582ef0d4a16fe2df84ca8b870ddc63f40b7809602dc147c50b05de351a05bc6cb016e0a3c781449188122672147d14d1c26170a05bc04b05da2f4c05b81db051d0f2e2ba857700290a3e10e828f1dde3c9c47e86c8816f0bb452c8e9505c1012e36580b7009639f41e5857109fa19d45fe918687971b2c05b804b1cfa0f2c2838dd5230d0f2e365804b038b26844ee8f6313c62f6c32788311ee1012e05b86cb009615c427e8a4d1d2e34ac0e283cb0cea348c1f8877d21563fe49018379048e0c5c6738da68797012c14bc571271107163ba85a108923fe2025c04b1c1e012c2c9804b038a0a5c4ec899b1e5a187c24f8f4510c50a5e02581c51e060a5c19b88ed0796142c248861f0c6222bc47789270416213c1b1836510ae173c32c87051ca5215e14c881310362bcc3bf86ef056e0b5c1cb80b51eb512467c48b4b13390f2e1e5861f10ad0f2e7c48856838b02dc2cb86cb0efa16541e58b61021e2cca025c04b016e1b2c0e287750b422afc2488a43066e112466c8a5122be0a6463344918d9602dc02581c50b422afc3ba85070efa))) (q (q (ReplayFast.packedGroup 6 0xa1c17486951096214c5778ae726224c647358959126e4c3c4a848a586f215c40e8804b0c36190c64988a5259e3e0c1a28acf005208fc143806905d2414c05a869b10a62b9c98c8a61977a077c5fa48d5a61e25d2452c5770aea074441588a5089e41c47d28269010122961e48467252e14ba415c019078222623f8c5a11079098e1318e4d1bc111d60d186c88893056429842638b4211220e8c7f103a2098c69484748fe3098c0e8908113fe19a631e913c88eb4c242c991a287bb1b1417441d1809615c40e8854f04c60f7445988f31256267c63589db137a09d41f1849f0cd2103c1d884748cd3127c1f187bd0f86294c3a78a090ffa2d1c1ed84e90cb2163c25a8185037a174c5168c5c88eb134c265859f0a2a032498543dd80961b4c35384a3009615c40e885770aea153c13185f9097a1ac428c86c5107e0f7492e83b10b2638ec33491b3246a1454349884b10922bbc506847513322bdc0ef8ed7222911d634988510f863d3c42987ff10962bbc23a889f11be425c4db8275093e16a457b92a3081e163c12d83e116f911d634988510f863d3c5308c9108ea038472487ed85d60b8a334c8eb1246266c4dc8fdb04ea127c349885110a620cc3e187ff081e38042c783df036a1b943f8882b0a9a19a471443dd84c620fc36285770aea15c42a781d100960f743f685150b2622923f6c263009607442a785710aea15dc362883f07ba112c3f685931c751fb626980c90b421fb21eed2350a2a12f48d984d30762044c46a83dd11ae243c4ca895512fe3ef43498323053609d44248e05145e1d3c0b88dd901861c54382865907d628221eec4bd2366134c1d8811311aa1a9c28c86931096214442a8af30f861bbc7a783dd14de237c84b898312b209d424f840f1bd636841f086e50fe215342308f6a94df1a4c428881707c63244520c0e11e7a174a1eec69310a21f0c7a788550dde2124506884b15e631bc8f18e4908ea260c4ac8b79093e36841ad832307b911d634988490e9e214440b87c307c632441ed8b47081e282405480f108ea4c8a46ac8eb1246266c4dc895f13123f6c24f83230d2e0a6c13a8e05145e214442481710f861d3c2078dd907be361a41fc6c10d8a43bc61f863b0c3214bc18986ae8ecf0d944fc45c3a2f237bc1c6426393fe170c13181d1009614ac2948767107e4e0c27c84ff1d16068405888a1261238ec2cb83a6914314a42958155140e42141bb8f83239a386a41fc99f13b6278432789bd1022300a2e1c8d503a2098c29487670a56170c9c184f909fe02c40d08ff91d16496c24690850b2e38ec98445c380961b4c02582630a5604f429481d10b8620fc45091cd08ca1b241ac8f9f25522caa41fce3b1481170e131804b11aa14ac29481d1144a05540ad8a07157e0c441bb86af1f3e186c551925d0d26107c4288833102e20fc2e1864f14dd2afe92c831720e210fc7ed90971f7a004c7804a078626281c3574a8986f21b2246ac04b0da60224131852918ca021429581d10096134c265930902ee02bc1bc8e831f06036427f81311ea20de404280890d262144419881714de1b243268fe31f86235441f8ed50c3a170a53dc69310a220cc537c99b13b230a44e748a1a4ba134c2658515019216542cb87ed8fa64c3440046878aea05540bf852f1b2a0f2c22745c393b226ec8f0899c84d3004c1239149062d098e4ff86870b86012c2b881d1232a145455f83b104c6267c4de89e11142276a131c04b0ae2170c34391950a2a2afc86e83cf078e0ec40e882630b2e4aa43f681531545098e02585710b861a1c8ca8515157e0f1c1d881d104c6165c3f64263809615c42e18687232a145455f90dd027a0f3c1d881130d821b142bb857503a212f404e815300222a8c03486af0642098c1348293269629bc4ec89bb133a355c53d869294df2a24100912b05361a5c4258af30f061e9c15b8a6f061608dc50c88eb137205c436b8d44957f497426991b301a6032455185950b2e1abc64392b88d0f27fc2e184a30ae2074402586c50b2e1a1c1d88d85078e3e943f6c835003a20a445087ec8d0f134c265851501a6032455186871626020429382828b87170c2bb857103a2012c56483b121ba2afc5a5cbd3111a4dbc67a4ac98b8615c40e8804b1483497459986932696214440b930d2255170e02581d115922d2c2e183a90b46091c0ed8fa100ce15d436081c124cd170e0e8804b159215c492e84d3099602d428a90b502620b8c2e1914d1482107c3498851102e3d8c895829924f9170e2658515216a0b8c2e18b32969715dc2ba83cb0026168a599c9e113a6187452045c3a4ba1a4c8f2884b10a22bcc40b912b05320adc19085c30d5d2b262bb85750ae23eb41bc914918d63f6c84b80111e023ef255fd14d14821a4c425885115de205c88c4a41933e26f44f08fcb13b507462c881d0816f15c404483fd1186427405b41d1948207442b885291c764c247439018948307442b88a25203128fe51f905e83a316642c881d08993166c364838111860a341ff85e683a313240e8804b0a5238ec92e8a410da52a062cd859d00fd29062948e3b0a564c249e1808700ce166c227483f9ef61a5c4f089d30e1f3aac4b1422f93c63d4c4ea41d18b2220fc025822f03a21b4a117c5770aea3fc20e8c04b0992465428a86a70aea166c1ff883f0b3a) (ReplayFast.packedGroup 6 0x20fc2e188fd007e0f043f8403f8b421f4c01f883d0fea2004174832306b23c223f8c8230fe123568798aef0b51208e63786931092283498590971a0630c45108e228b87074401383c10b3215d42b8850925fe22f406e86310b4200ea210c5cd13b908fe11f802703a2281403c852b08424b3c94092911c66134c05a85c3104646f498448238096056c5198de08b8702143ba815e8843074411f8822848715dc2ba8c6b1fce40bc663915f1e4108fe4ff8571004e074402584cb09a6142441f91b30b32164c11f4027804e090c2e1804b03a20f341e48420804f170c12180270a564c2423a929115024c222e1c04b048627b44c6896311aa474401381d10a5614a4774813d239a252c1918c5b0b8527b646a802703a2090c8e88ee9079a0ec402591cf06b21a5c8ac88550dde372223ad34d08e923560e8802710452286032844300fe057a411d2e91c5d090e411824303a20f3494089ff11332a8c77b482393fe090c0e8882307923c54013804b1dee4b3c91e826f11422fd2446c3792589208e41189fe90573a0c7b948238096009c12181d113da0d1477b88a10a524af41378bf48d0f193c97e82390c05090e0e8802704860f344114243804e012c12186870da5208e2958a2502aa2262343c04b13a6258c4f0861d125622cc0e8852b252e14a45128a6f02aa0ec48c08c65239a281c83884711a46421418b89bd0b3a25e41ac89db053216a43278805163628341f490ea8487009c02586d30a520744512852b02aa22648e6918118ca16748428d2308e248f412183b114de41c418b86af0d2a0d6430d884b10a221245778817141a16a487b89d1114e247c4738307a01a25cc4e78c190c9e3522013c02710560c1c0e883cd00964a4482c430790560c1c013804b13c207441e6857509a646cc21886870032113c446859113ce42e44ed861f10c6208c67b468783a20f346ea85090aea451a183c04b105631ac0e88027079a0c1c9488f50860f012c4158c6b06f2074401383cd1baa134c1838509016a37c4143894b0d0e02b46ca8321009615c44de81bd05d225e4015872b17111a1e0e883cd0d0d20ae013882b11aa27fa519d0971a0629440de869715d200aa46ac57103a2375428483cd252223f494084d3016a15dc2ba8aa30d8a165c2ca8f511dee00fc1748276905727fc01381d1079a134c6ea85091be214bc2ba882b111a1654227488d8c7e2d82415c0270d8a07441e684d31baa14246f885970506074401386c5079a0c1c26980b51baa14242b882871056252434b937910a62b9c08d805d262120ae0e880270d8a0f341838287045a15c42698dd50a1237c42978591086202d446a80ad05d21a54425885110a6207c40b8ae71056223430348d5804e15c40e88dd50a120f342698df10a5e10c42c886c5060e08b405a8c710d5e2c1430d869b10962144429881f102e2b9c4158603111b4dc432788d49057251c8b18938860f2c644464027804e36140e883c907820ec4183804b1056278457d8421a3a21b4c20bd2a9048f2ff43234027860e07444f6882b009615c494884d320b6009c8d9823f88c62db2013c04b13c2276c32784d3016a15c40e889ed252223f44a5928113a61874635892b0a320de420b89e70c86009c4178681092e08fc18f83170a4e11bc78a423f847e091c0348f551079105e0258c6b06f215c44de8f83045a0a1c17481bd12f200ac394881f0c010c1e5198d8503a20f241e083b1009620ac4e9896313c218742b889bd11e622cc28c8afb131a0a6c20b89db0b523a743278b1b100a2bbc25a84b307d620744178cf70c0236441838438882f012c41589e114660ec40e883c10792361457d804b18d619cc4c691d121ba04f44b181d1232a3ba420b84211296179c19185c3043246fa57dc9d30aee15d47d2883d04d20c8483891b913cd28ce025882b12c628cc57d4c1186fa0ba257dc04b131a0a6c0e8919509a6142405a894b06464d7a519c82b13fe012c635837912c615c44de81d10996134c94b8509016a14bc519894b257a06f4357832118e22c64056828705d225e414c8afb00552df623b8f4c911b132c26985091be243d2415c5770aea15c42a781d1080e12f4415888d079600440099097205e1fcc41a879900621874349884b10922bbc40f874f0b520ec45cc845d077a1eb43da84d3236610c430285ff19ee08dc32986d707de1382446c1d1009622345be9291019e0f2486e815300d21b4c5fed2a90016415a5bec04b0da620ac2bb81d116fa0f0486e80810b3a2d2a5bec04b03a22234415857109a646cc9678463114a2db659583ab19fd223641581d1111a3b9c5b683b121ba453c2b8802900962df41be8dda96fb1a54878884b109245645778a0d16f216a430d86af0642363a5bcc9731aea31425b6c04b003215d426991b3089e119c3698b61990e1aba446c82b0aee2d841d890dd19ea223464986af229d2d860e8804b09a622640bf8c930d5e1b4a595c5f1159301242144a6f80ca0f2444c482b8aee15d42b881d110560f2c0088013212e1fcc52888350c3a1a4c425885315de2b9c67583b114de4b3c2698d03157f02d49874a6f876215dc2ba801103a21a1e269889900ca1a1a452c59b0b3a0202266c509099920ae02586d3114a0de42b881d11dee1abc83883490792226441584d3002e3b9c58c80b50bde)) (q (ReplayFast.packedGroup 6 0x214441986350c9e0fa43f8c7f10feb0a7c14e8683142a18846a047f19ea205746ca80b30642377231ac6930a9e214c3ff8d35080e1a4c42588490e9e368c42a86ef10a220cc54a86350c13126c304463581c21cd42548e5f159a09d42cb863507de0e645cc86698102131c0ae89f28c6b1edc3dd86e50322170e7b78d7e8a1f009c2a7869310a61ffc69a88490e9e214440b884b156a0de42b8889b11b626944d58dfb0c9e28645ff83eb1362352410084c109ca038451682e912d9130634988511066212c579868d09820cd40b88a2e8983193c341861b0c42188c3578b570642073c36b43e587ca1a4c428883309821a4c42987ff1a6a21243a78851102e212c5798aef0a1e26b445788ef137627444ec898b26f6150c191829b0c6a28ba287c6931092212c577850f19c626dc98b898687cb09d41bc869310a220cc1f284c1a6c625821f2c69310a61ffc69a88490e9e212c57783e5135a22bc47789bb13a227642a184a90e6a368c76883eb0a7e0fa45ab8e5901da3a4450a43e58d26214c3ff8d3510921d3c428881710962bbc28783e5114e26dc4e787351b4628641f583e901c228b410082e912e50f963498851102e212c577861d17063f743138dd7076a0cac4dc937117fe29142a1849b16ae1ed41f6432b8dce07a4349884b15de18746eb86271fba2e0c17d88490e9e207c2548e5f0e6a368c2a187db16ae03b43ab87c91b6208e4329868685eb009c2b882f5065627844b1898d135e0a6c1f2859113a50f964de84a91cc90cae17a80270ae216442a7869310a61ffc69a88490e9e212c2e1832b12b2405c6d187a701c20a3c637432b8d26215437788490e9e212c5798275065622bc47789bb13a2262c9bd85430e6a0c8c14d81e903e214fc5ab86db1b4228bc4fa80b907c90cae349827510aa1bbc428883310962bcc26088a711ce261c2a18da106564cb470f86098ca61a22260c84b15de39aa17ac0270ae2153c1bc859105ea27844b189bd13a626bc73581ef100a203c3a787550ee608941008da301c22294174815d12f236541908bfa85eb009c2a785710d26214c3ff8d3510962bcc54a8aef0b8614fc17a88ef137625844e881ef00c2131454342f5804e153c2b885c30a861a4c424874f10962bbc1bc867305ea16747d1809d16320a1c2f383d909821cd487b44c1897e138426042f5804e153c2b885c305ea1a4c424874f10962a5457790f70952368c26380e1016a2cc445242f5804e170c34988511066212c5778379098a0bd44528017003205742ec90991b2a0c8430490010d1518265178e6b20190bd6349884b103e0de417a88a48b871a4c4258aef135a255c287ce6b1351130646f8959136e1f6c37342f596323e94116843105e90ffe1da802485eb181433f8606801f009c2b8854f0c12003c045934b0d26214442488170e9e44ac1ea8323053619a40beca2f09824172007c6d3219216442b885750aee19cc30480270a9e23b4287859b07fe179c100821918de0bd40be8f99001e170c3f8877f0c3a215487f417d837e05f49b745c398de003c2e1861d0fe1182636086088d0f180c5be85a88c130de42ba86090fea1a1c00c815d16323e9422791ef08ce2f4c42c85c68d0f15c43fa857506f21b4c25180270aee153c28c8f5116661a4c425885110922bbc40f87c3102e1d3c7a7912b07aa094453d86690a861a1c83886ad10022c4c7aa8527147a0202400c3a907a51a1e5868fdd0c4e2d5c3e48757102e4a7c17d86af04d2186c04085a90b562d4c97a839903d2265425783830d0d1fd630483790aea15c4452801916320ffc14385e68fe31fc44cf89d3124a252a3f8c693109621245778a0d16e2215c76c91290dcd18263698379094615c42ba860901ba41cc2378f550a4e0ffc18f8287219617d2334c9a51326300c4d546098c1216cc6494609954617da121c049085d08fe1bd86c883a30de4837415f86fa0854149404b86fa0854174403f9cc2240a013c1d1047e0f2401f815f004e012c4ff80171cfe18220afc23f007e009c0e883c10792057c4ff404b807e074411f83c9004e012c2bb82430da6182606781d12552002c77380971a6222f2121c5770aea00fc0e8823f07920f041e683b1004e012c0af8a85004e074411f83c12615057e95485a1100500fe4ff8243007e005c0e8823f079a0ec4013804b0a5639fc7e68ee7015e46342cc84cf0cde13ec9b4815e8487012c36980270aea00fc2bb80110eea15c411f81d100963b9c2cc8243079a0ec40af42438096009c11f803f0aea15dc00881d1079a1dd41d8824312c626344e98bcd151e21e2121c03f0aea15dc008837d009615c4013823f03a20f3477383b10d26215437782f905c600a4297860b0d5e0c84248869310962bbc2d681ef10aa1bbc5bf893682bf057c4b1898d137a252c4bc835b1b9d057e334861b0d5e0c845f6815f247500fe4ff81d1047e0f0401391bd007d057e349884b10922bcc5068c5903de170a01fc2430a5214ac11f81d107920f041e683b1004e012c0af815525fe05e45ce86af0c36182427d810d007e19a44b189d318b62352334c693109621245778a0d0b52170e5bc895c82bf01a4334815e8487012c013823f076207441e683c10b861fc498582428fe315dc2ba877519b231ac5c38fe68b87012c2b881d1004e08fc1e085770aea) (ReplayFast.packedGroup 6 0x39c112853f19120e5c12c8d72883f15c405c86870952153c34988490e9e139442987ff1a6a1cd44258a95159a214440b883304a2169400782ad04ea107c203860912ea150c38a896906f21ed238ac3e90c9e12a434988490e9e397c4258a95159a214441987a705520a9c50a8ec50e2a1eb407380c11c7a007a3dace070ecf057456786d28c131a4c424874f0e6a12a4272884b152a2b3442888170ece101c349885110660ab42a186090e2712a434988490e9e139407780f1173e397c39a89f50e121c5c3dc80c107de2e6400f441f89521cd4272841f01e21c4c3b3ca6526822862389c543133614fc1ef87890c4635ca343c2510ae202e400780270aea153c4d5864f044e0f641f183eb07d2264c34985b79226226c428884910aa205c506874f0dde286410085b709ca03845168c1112d916de10089131136180c4b6837d05c20ba492882eb015a144c02491e91a9a0c842db82c88c0712d4346876721d509462b880b90d262144419825113764dc41ffc931136d0946013854f017215c434988530ffe34d4424874f10a2205c4258a95001e09d42ba8251051e12a456687351b46397c1ec80e107fe27644e8854314ca14fc0f3897706fa0b8c17585f10a2601246a641e787d203c40778f951d8a18bc0f38bbc81b7077c06d43ff8172009c34988490e9e153c1478da301c21cd44258a95159a12a442987ff1a6a214440b83ff139e29941f48a19145a0804608897287ff02e401385710d2621243a7854f001e0a3c6d180e10e6a0f644258a95159a12a412888530ffe34d4428881715de1464313861d0dce2e0c0ef83b1076a0ffc1c1837d05c60bac2f88513009210aa1c1ce5f103e0f543d382a905420a9c00489750f9e0e0c67b43d593120f544b443ff8172003c06d86d287ab29945ea40db86f215d40138345159e2ca45e982c30d5e055406d8131025e2d8c213428f8d26214441989ad135605a44d442518d2621243a788511066094453d83d502d3187477140b98b22009c0b48571001e02e44c689e113a618744d789bd095224ac479854f082e25e414788a501c2027427287e315de189c2d585a90a860ffa20bc4a9125623cc15087610e863a743b1880508ba0ed46d185430b5603bc01244099db20bd6577840882d3003c05c80270ae2153c349884910a621543a787ff0dde0bd469a89ad115e26ec4c584a91b4603842ce828f12ee05a48f589e3114a1644063841700ce07f476586d485eb003c05c85710a9e1a4c42987ff1a6a0bd430185430b22237c349884b15de26dc87b86e70c4e0ed4452809d004918d676f80248c07003c05c82f50d26153c42987ff1a6a1644287c69310921d3c6d180e1051e12a472f884b152a2b34428883315de150c23b850f0d8e25ca287c69310962bbc3738b830c4e1e9c1da82a9004911de13a898726ea18745c18627076a009434581ed01da387a17ac0270a9e15c44d2898105ea16444d442f591b6226c34988490e9e2834428883310962bbc2e4861d170611745cc8789077a1eb43d9847703ca0bd41be896c88ef1ed4424874f1096207c27284e90dae0fbc11b865308ee180a17ac8db113603840f291af12d90796150835b01de0b4c61e800881730de43698acf02ba2292007c0270ae2003c17a80b913c2258c045837905f6276c3278027135e153c2b889bd0a8612a449588f31166101c13a851918660fa43348a950a1e16940f28f0b09ca252c3f387eb1066205c3bf8a190fea08c44bc863501f23d42118c3e907d612a4753820f1eba1eb47628e3d1b5d079632784a918660fa41f5892b11e622cc13a80e10c6a25e414c8a2d01e203bc50c8ec513ea206c3bf823103c919a632784a918660fa41f5892b11661f8c4098da3143203841008a2d05d225e2287c9d30c3a276c327892b11662bbc40f8cb11fba189c00280550e021f3c3af82390d0d08c61188d7e83cb0fac7ae80ef1d8a27d438981e51afd02e6013857105ea143c2e080b9130625640bec29b064605f205cc50f05ea009c2b885c10952153c349884b10a221244298a95102e1d3c3ff8acd0e6a368c72f8d3501c202e4630895f1a92173c1f58201145a30444a840b98a9e1d3c6d18a0d04ea19a44ec898b06460fac1f4829b22ba3814517902d01723172334c54f0e9e368c07084a90cd228641f583e9258e08045168c1112d119a625492c7131117064d289570b822602287c379004e15c417a854f0d2621444248853102e1d3c3ff8d350a1e255c4458c6112be25646a48a090b9e0fac6d18201145a038417489508a1f009c2a785710d2621243a7884b0a32003c20382f507ca143c4d689bb1b4603842b889bb004e26b41bc8f8f053225dc31acf5121820ba2287c0270a9e15c434988530ffe34d45738851102e20cc4258af3156a2b7428c800f080e0bd41f282750a1e18d44dc889f11be4dc450c8bff0a8637ec4df859710061fc47c589410cd2208c41f46698d26214440b884b152a0e64334808101f2491241fc3ed0f761b940da858f142e1a0a3f8c69310962bcc42888330a86200c2cb8a9501c219a43f8482389361a22334c399073619a23f8c0e10fe1200e341861b0c42188c3578b570642073c6bd4635804e15c417a85190a9e003c20383e50a1e1a4c4258a950a8621243a7854f1b46038439a84a91cbe2b3442987ff1a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc2ba80110026009c7a3869310a2205c3d587990ae2425c2a788490e9e368c077873507d60fa407889f9143220d4018854303ce164c3f941e781de0fac1f480f113f21a4c42888170a7e079c32d85ce860b003c6358305079615dc2ba801100262a642cc88350596294481780271e8e15c484b87ab0f3200c47fc859105d21fcc34983590dce22b442a906507760ed437782a9054e150c5bd8a12860b31ac2bb85750ae2425c0138f470a9e1a5c424874f0a86212c57783cb0022004c2cc88350f5600c47118da301de16443f986e70c4e2e0c5cc8024812f00d462e400f801e025c01382678b3202fa128c69310921d3c39a83e90952214440b8a651b46079c1df41e189523d0204bc0970da506064d287671301025e00780270ae209440f085930b42167c040830506fa153c3ba808b0d26214c3ff8d3510aa1bbc57388490e9e214440b884b15e62bbc04e82750aea149c01c80971372227c4c189b70a8606044ac82670be20bac2898941009224946f9899483030a6c5ac8da11aa9025e00780270ae209440f085930b42167c040877501161a4c428881710921d3c4298ae7060a0df4293854f0ffe34d4562809d0aea15dc6d180e105c60ba42f882010a86182c3fa82eb0a26025c0248df3094620045dd88bd0d5a054c06581808c1700e44c4898707d214fc01282248a4f164c2b8854f004e1cd44dc85d304020ba407080f9016225042978f8b06a6118c3058bbb12b10c160138571001e1dd4045869310921d3c42987ff10aa1bbc506884b0f062bcc54a87b923be00e4013854f0ae209d40078775011634d43da809d0cde12a45668da301c220fc18283eb07d240b440543058a9e25d49e7835b0542031c059813d0a4e054c45e86af0c320c841168304907f00e440187f187d60fa481687f0900725d44af835b1c291fd601c869310a61ffc69a88550dde21243a7884b152a2b346d180e100961fd41f58803059609d4405c80b13ea31740de8d7f064a0e5a405c1b506be0e52401c09d0b3e02023fac69310921d3c6d18039059621543778851106609d44af8323053645746d08a2f1bb2317423fc49b08fe1a223f8cda318de25441918e75056e36846ec8c5c8f73009c2a7857104ea003c3ba808b0d2621243a788530ffe34d43da8a0d0e6a36a490489b88f6b44844498989130625a427084e501de03c476282a320c9078600787750ae2009c128808b04ea15d42a789a5135626043b3837d0b26167c5db869310962144424885515e6205c3a786ef0f6a0f8c0f0899304ce17c4175851300923f923daca4109d10786489889b12ae0c8c14d8b59056e36846ec81e11d891d9e46d8913113625b48ed82a10d362124506874f1a2e0b5410780ef01e23b1450484e10cb212cc8164645864a387a128c599001d0796424874f09c212cc2748a0d10a220cc4258aef0b52079422e87b30f120ef208bc9ad13561dac4c940db93024e2c4d840b9937a41dc4ac400f801e1d9c05c8027001e13ac05f85710a9e036c4dd89d1131612a43da811704a2440c32241179316045c4b047b593a215c44dd802709d6262c49388ef115e02fc13a854f133a045c4b0825112ee0d6c15087b90f1211ae365914c822f232436589e281b7003c01380bf0ae213ac05c846b04a20ab42a780db22061ed408b84a922fe09d43f886cb12211fc630e84a906b60a844238d9d0e82221c463879f1062097c5b38f371dd91ed6449890b130e220c49d861d0fc61fac3f281bd0a822bbc37787fb072e37dc2a185ab0813096437140db84a209d43da8409136e036c4ca47b9906220e43bc87e50dde0b5416983db0e6a2d9c077820307be27da204c409133225cc1ad82a11b3a1e7c4188fb50f1237f44ea44098c3a1ee4204896a8f73187425482a10f721a3c3a28741112e235c377883104be2d9c2a18eec8f6b1ed44bf446b8ce6153c3f885eb0fea200c10c837d0bce1b2c1ec914d21120ba417780e1107e11ac405483f92b226dc46489be901712a4271446b8fc61fac55a87311e4a11aa401cc6f10160d6c4018959136e0c8c87248038952200a405c97305ce2542401c35b17a21a3c1ec877f164a179a3fac54110c91fc6365926b229a0bd476c91ac8f7312a430e93a08f6b261c06dc49f21f902e6013800f09d602fc2b8854f135a260405c80db0ecf009c25ac591017d036e12889a90c3a036a128c2ed2111036e4b680db1326440c9c5921681b70a844d289a911b6244c24f868b106220dc3f287ff07b6380440487450b5616a425a845d004902e62c8895705ce26a2007c0b90ae2009c128808b06f2003c06d86878ece416206dc54f13b6009c2b889bd135e12a44f0864f18660f6404583790cd22bbc405899f13a618742a085a90b56279c1d880da84a315c405c802704a226ec9b8869310a22b7441990f9083f1a0c50b868884a3003c12885a501720ab401382750a9e107c4d68693115e23bc49389d909522144424885310aa2b1440b874f0ffe1bbc2728735168e150c07083eb07d20efc4bb837d05c60ba47a882eb04020274620894926f23e9c0738df71f290efe34988490e9e2e7c07880ef13ea1c5c3d780c1003e11741df441f8172003c2a78687083e1826254869310921d3c27280e110aa1bbc42987ff10a2205c562827506fa0b8c17482eb040228644a38543037a) (q (ReplayFast.packedGroup 6 0x10a44ce44778112003c8f38768883f12a434988490e9e214440b88330c9e1dac82e8bff1cc63f6427285430e290f5601384d703ce045c254808b0d2621243a7884b152a2b3442888171066242c4c5864f143235241008fd909ca038460883d4865f262425484d7010a02243498849065e0f944ba936906fa149a1f2d1a910950cbe963895e84a3009c26b81e703d6022c00782510cde4da434988550dde2144419832f0126241c485868b06b637f2197c51904ea009c26b81e7022e07ac007808b04a219bc9b485f9065e0f94254869310921d3c72f884b152a21543778853083e15742ac86e50e121f3c21e853f0d920d641c143bf86b60efa21eca95159a12a426b898712d214fc9aa8edf0546369476283b50879107e13a802709ae079c08b808b001e19bc9b484a90d2621243a78e5f10962a5456688530ffe283457784e509c2150c3da83e907d640b44b9853f083e27d436d862f1089107e0da80ed0b1e125c0128af687cb12a434988490e9e397c42a86ef141a2144419884b152a248c4c489750a7e0d6c15082d501e20efc270847f07072b341e589f4865f1a4c4258a95159a215437788530ffe21243a78a0d15e60cbc1c183e50122240c4838b5f12150f962ac855d18de12a434988490e9e397c4258a95159a135c4fa935507ca107c4a843e58d26215437788511066212c5798b591de636c21c1c4a91cbe135c69a84e10fe21ed2197c803131109460f3802709ae045c25481eb01161a4c424874f1cbe214440b87c304ea0214044800f0a320cbc5328383124e262c4e8853f1fda0f94128855d13ea11dc9b48bd31fc60df4260c2e126a60ba223bc84b152a2b344bb841f86b611da128c2ad124e12a4424874f1cbe212c54a8acd04ea021404484e50a860944070897726d20df482a43e58952135c3498851102e21243a78a651cbe212c54a8acd15de09d42ba83e48707045c254802709ae079c0f5808b0d26214440b88490e9e1464007832f14ca397c4258a95159a20cc13a864f1cc6107c1c1855d0dca1f3c26089870c0718747be43838d262144419864f1cc6205c5ff83e91432212c54a8acd10921d3c5068aef09521394304841710be25cc2d486270705107e26b869310a220cc3278e63102e300c25488490e9e299472f884b152a2b3413a83e50aba1b944fa87cf0982261c7d78952865f12a434988490e9e397c425881f15de09d449189d91312273c5c192c70c3a1e9c4af82a112ea4da4304864d175107ae08b81e7010a0224007841f15123f8c14585c113b61dd44f0864f125623cc17d82750d62180c2ae855900ee1c143ca81eb0f3a204c41791630d120dc478341eb92c6193c49588f311660bec3588af30a860cbc4bc83711f863a8417c832120e2044c1c784510f3e2c5c5ed8b3503d50cbe327829922c6356c5ed8e1f065d180e1bc85c112c61dd44f0864f125623cc45982fb095209d43588c330cd20fac579860300ee27d43ca87b912f20dc475082e906420384305838e8f730a646ad8d7e8c0706d430189791d420ba419080e1072e182e3f08da28c074d3c7ae45c1868a20aa2dbc5430aef1a0c34486231c3d107e3498851001e2a24326883315ba107a2bac92713a225842ae923913e915c640b91628303248c4ec89cf0c4e0602147c00f0d9106064ec89cf12be15742ac8fdd0a861bea08bc027030226040f381170ab226ac46d8913113626bc1478593135a15c4327837d09b225b22b8c027135e260400789ab11b6244c44d84d7010a02244d685c10c9e13644b693690a4f3f8c287c2e905c20bac5e7810c89b31a6c4288849102e28346a4902c8983193c349884b10a2207c40b8bff1a9213645b487a7046e4ab2147c027135e079c0c08981001e26ac3498305109219bc506936923b64cc2113c463218d060613a802711b6244c08b85590aba01dc3ca81e7135626bc00780270eea26b432782fb04ea1ac4349885110aa205c37785cf15120a2c90391631d420dc444841178982079c01389ab135e135c13a8089001e06049b4864d0cde26b408b85c1044e0f641f583e90d2616dc4d584d704ea06049b4866f051d13060f38027135626bc3ba89ad0c9e089c08b830507d20fac1ec837911b6244c44d89af09ae02243498851109216dc40b8a0d0e9e255c50c8201082e25b417480e10982139220bc3e907d6180c51684e4860b0a3c4d741e7801e408466f81e709520df41ac8275060a15742ac850f116623cc495898d12f227d415087430f36105a287c59106b209d41df447790aa1bbc20bc53f07973cdc1ee43bf8ab2157425486971096212442a8a950e9e1bbc5668e5f1e6e4aac4fa8705077e0f2c69243dda5561b6c1e5c325071d0efe34b88550dde214441989870a7e1b6c779862f17790c160f3800f20420df466f8591060a26344bc89d30b32278430e8416860b0c1448385990a1e25da182c6971096214c54a87ff159a34d42cc869710921d3c6d185430952397c428883310962bbc36384771315079e007902106fa0d6466f8027135e26044b682a10b2226a434b81e71096212450691ab05a9079e15088db11361a544258849141a0b540f381e509ba1e9a0f3c61d0b3226b2007c0270aea15dc00783cb0022004c98386cb001e31ac18285750aee3f6c2ba857703ce3fe454c83dc83cf15d42bb8e230796) (ReplayFast.packedGroup 6 0xdec8a48011002a331c735883487ab0bec35389af1136244c4d689a90c3a1b9c34a885110aa20cc3778b7b17560ab41c7868b1e6e1274371434182ea0dec06d80270682193433883ab802203aa0bec59b144a05f21a0c5f701b6003c0ba837b147d09d6809817d8b3a020a0bac591001e1b2451280db256e19c43268de1002a004c3f986031069045e4d789ad248629144d440eb9e8e00540098fbd1a661fca06dc02701d602fc2cc80eb001e036c01380bf13f6021427590210b361b2c1be835901121d442958a7f09e604f488e83d90a0a1a842c8859d117231548cd886110b6219c3e087810dde09d45978ffe81b7009c07580bf0b32022401380eb017e003c81084eb0b361644365914d06fa0d643a8852b027a036c85381170682466c3b288671c4a24e208bd1030cea42f43b2895081b7021488e867320421644365837d0b3a1324476869f02ea22e464280da81d703ac013915701d611fc0078117137a009c042808907aa4da41be866f0ce63f8c18190250a5205f42318c650756157a1eac3d50b26045c07589bd07aa003c01385990a1e144429484f108c60d4c2818b2a8a2303ac23f898d07aa16641ec89db12f24cd4993450f81d6003c08b89bd07aa1664013807901124e0c200851714fe03ec8e043d581d611fc4c6897906b60a840078117137a021404489e10a1e16444ed864f0a220f543a88a7f07b2314a288c0890b2a1d449d7450f93c225e44e9861d0a1e14444ed43d580320f52287c9e1004e26bc044850f133e166c76c8751101a29fc53483d91841143e04483f914fe166c3a8447f81d6003c2e08963144a11fc2cb8575107911fe66f89db0eea278432783279d56274a0bec0890ea2012c04040eb8bfa003c04480eb02fa19bc9b483270b2611fc650835900f2009c2d0850f178a462c23183530c16003c1818693109228342bb869310a62b9c4248a0d241218d42818f05127118d6279842f01c203ec0218b5b1271182e0138c0d2706145c07d8a7e8aef25d415082d501c229fc2bb84f28bfb003c075817d0cde4da4193859308fe3284013869310a2205c2d0850f178a462c23183530c1629fc27880fb0bf9182e4b4898907b22e8223fc00f01d605f408b866f064e260c9b4896f08fe26e2287c07901010c9e2cc817c84eb26044c38c2112fd05f60448085001e05f4193837d26d23f8c812852918ca118c13a869310a2143c40b8f5113b24da432680270b9a0f64304ca7f09e204042fecb2b0a2d143e0448085001e03ac0be832706fa4da47f190250a52319423184310c9a09d418180271096214440b850f0b9a0f642afca7f09e2040456485168a1f207c7a98f51139d0c9e0758275064e262c4ec897708ff0a8423bc35b141d0c9e34b80eb02fa09d44288817001e0c9c23b850f08fe2124506808912ea0a8416a80e114fe13cc2af85778802140c78289468a1f214440b847f131111de428881706b21b2423b921508ff2ffc1ec8e1114fd11de3269282864f2124506884b103e003c19384770a1e193c23f450f909625d44e782a1115a12fc3d3447f8a5210c47a9931288ef214440b884b15de02144c4841917fe0f6453f8bcf20910c9e01389ab1302476c4b682a10d3621444248817141a2ffc16a83d91ca909d60be80eb0112003c013902106b20df42cd87510a5629fc1ec83f90b2209d434988510f863e4c349884b15de106442887c3106604f469b832708ee3dc2193c78315de25ac4cc82a10dce189c1848327121e22b41da863488ef212c57784190f0604f476c897305420c342fe8856883325fc76c898684eb04f44c089ad12da490c150869b109621443c18833061a1a242fe868a82fb03ac08b8085001e009c4d289bb130609d44dc869310a2205c50c820108320df40be850f12b110664dd832f8d26214440b841884eb260c4dd8027134a237c48b889f20420d641be896f0542164434b89b71096212442a861d0dce22b45778783141a1bbc5bd83bb076a345c2958c3d027a4364184832716ad03ae3698379001e1dd408b80850112170407590850c9a3f8c4158fc305d20c8434b885110aa20cc3778f6d04ea227c46f89bb072e06ec0da857681d703ac197800f0d2e214440b8477144a11fc2cb80810aeb4994033864120e5149e7b8896a88ff0de4650864d001e1dd45128cdf010a17341ec904917c62bfa23bc00f022e337c34b8851102e1dd44dd8419a6e24912075c32f001e170466f83790eea045c04280891372257c65086970c9a3f8c42588511092214c5778af31066283457380eb05d20384080841881d728944ec8275010a25d414c8d9901d6165c04083d5082f3dc44cd43d587e24122075c29911d6248c45589cf0dce2e0c7ee8a451b221f6c5ab849b01d6387a197c027001e170466f83790eea045c0428089134a26ac4d68ca10d2e193c5128fe310a2205c2e683d914fe0cbc08082f91f850cbe327869710a2205c2e683d9106602148248f7113250946349884b152a2b340b98b5704ba09645de41eb9fb2105a0f3c55d1e91045e08b86d2830312a434988490e9e397c4258a95159a2bbc49189d9139e257c0c0832a822f09442c9802709ae079c08b81eb011609442d2800f060609d4044832f0d2621444248833158a28341ea841f08ee077c9c0936906fa08ac294864d239e3dc40218bb708c6))) (q (q (ReplayFast.packedGroup 6 0x3c06d80ab0d2e212c54a88511066205c4248a0d0e9e02e42d281430bfa05a42388acd10aa1bbc326864f0caa318449189751eba27d436483590b8505a656684a90cf208fc7118013002200547ed8cc70f56017c3b5864f17fe352450c8a65042205a20a1c02701e726ac8b1896c8173009c0558305004e1a5c424874f0bfa14645548a0d10a2205c419884b152a1a9c06d800f017211c407981431cc6180c4e78973201a25743b58bff1a9228641b18169945a08c20a1c27f0c9e0602079c69710aa1bbc4248a0d10a2205c95583070d2e215437792ab10963cdc57782fb0dce189c2af8b7b00e215741958d9e817319e411f87f302d23f6a055c1e501e602e44de89e10b22009c4d7898d125623cc459800f01b6274c1ff896302863784238867118b602ac1e5c61d0caa08d434192ef149102ae30e80ab0a7e27d41e587a104be35fa0a1c61d06fe1b243268683105e20e440f86ef1492182c4a58e5105fe2dfa055c4a9036a0e543cf88090c4e16a42d58543076a131401282a9028603b405543ff85ce26320bec6550d1102e62c8802703ca03cc00780db0d2e212c4288af3106602e40be818306fe1b24326858b0b820ffc2bb89d110f2258478289490c1703f43f645778d2e214441988230aed0ffe34b88490e9e17f41bf86c90c9a060c42a86ef10a220cc1ae83ff115e27443448f7d0c5e387c2dbc1bb02e60e5a1ffc69710921d3c2fe86c90c9a214441983ff0d2e2144419835d10962a5456685b68bfb00e401a8f8d11bd170634b88511066212c40f891311b626b44d485c1115a0d747a98a451b220e7424d849f1ac1162e4c58931130d02e6013869710aa1bbc4288ac510660794079800f0b9211c433886c906b24aac2c585c101720f542bb88af071e3c1479b853f072a0c8419289490dfa2d5c0da82eb0dee1c1416181df045636d47b880468aef0f5434b88550dde4aac4258aef109221442fe889f136e43dc3738627076a097c0f185768bfb1a5c42a86ef10a220cc79b85fd071e0e5419281b50a7e177432a8e3e8bfb1a5c4258a9510aa1bbc79b8acd25562bbc42486e7115a189c8328b7b257502e634b88550dde02e470a8960817317f405c89b68bfb1a5c42a86ef10921d3c2548e5f1c2a25742af85f7836a0e522e0c69710aa1bbc42888331136236c4d689a90c3a1b9c5bd8f7d0d160e5479b86552029162e34b88550dde4aac424874f10962bbc4c0889311a6260c4c5898722b24dd429f8f370abe3b641da8b7b00aa15743dd83ef0e6905f634b88550dde21243a7884b152a21447a390971532004400a8013205e1fcc0be84a9159a397c3d588350dce22b4260853f04be078c1da83590aef3cdc966457595461aba11bc6230d0507962c8802701e6003c46185c901b6079445988f3125637844d789bd13c225e44e9898d030612a4150861d0e82288c29f8ed9054212a43a288210ec21d8c54e868f0dde1dfc1ad82d5013603bc30085ff046a08dc693838309bb156439a41e5804e03cc00788c301b6079426e81830aea23bc49389bb131625dc1ad82a10d2e212c428884910aa2a544198a0d0e9e1bbc29f82d31e6e026c1ad88ef115e1a241c782070c89026e150835b0952333c04d83828aeb1a5c2bb864d0c0626dc4c3857512e515de06d800f11864e4426e457589520f922afc69710aa1bbc3738b7b10962bbc30e8dd70c4e4aac424874f10a220cc2548f3712621b6c32a809b13e9137671190970d8e40ba0f2c89b11b626944c089ad23b625b44d482a10d2a18744248743141a0b5426d84dd03c910664c5835b12ed0f5601c80350f1a237a1a0cd7512e505f684b902f262e331a0bac419131504c64aa90f107722572079c00f01b603cc165908506ee19c4528815b159e0c7c14181d9192a3cac7e140f38b2203cc0ba8341004e036c1ac83d505f61a9c0be82ad0262274c48f89d1114e1a4c428885510661bbc288cf3708ff1a0c1c784098c42188c3714131855a0d6417d86a7026222cc49589e10c3a1a0c418883910121bbc31385ab1e6e2dec23f4131855a0d6417d86a70d26212c428885515de20cc3778e6308120fdc09888af1b223cdc7be862f08fd04c61a286e7148a2e0c0ef849707622ca41619079025e04c4213417d82ea03cc1ac902b02fa274c4738973114e40344ae86931eb2212c428884915e620cc5068d5b0d1232347ae851082fb03cc0be870f13c105f6007817501b605f2288c2071c3d11fe371838e81e705d41ac847f13c2274c32a861d01e60d1482d859d0c1e2ca416180c705ed132679b8d9e81e725e447988b312c603cc77a879f10620ccc19a90b088ff05d41bd8341004e036c1ac83d5080e0bec2e486a70d262144424885510661d3c377847f055a13243f989b7123e239c4b989d108e212a40f38655071e3cdc1ca871300ee162c3c7868b0c460cfa264c47f055a05d401380db06b20f5434988550dde212c57782fb0d4e102426488af124e3cdc1c7853f0dc618bc287cb7b0b5513261a286e703be2ca416182f7018e1322204c37b06b20bec8a48011002a1e6479b87ab106a0e3c29f84090dcd11fe007817506f6009c06d835907aa1a4c4248a0d10a22b144258af3007e05f43f989b711ce25cc4e888a7201a25742388f5d0caa356c6d8417d8d26212c577817d08fd13262ce909488ff) (ReplayFast.packedGroup 6 0x1a4c424874f10a2205c32685f90a32026c4ba8e230172173c104869310962a544b9853f0306241c56683d510aa1bbc4fa870504a23df41cb862f03761b6a04dc69310962a5456681eb095221243a781e710aa1bbc506885110660d6c9558231013507ae254869310921d3c0f38a0d10a2205c429884b1216262405c8d490b9e07ac4fc82a51831098e013869310a2205c335864d1136244c46d898112da26ac2e683eb09b108fe14781e501b6407c1c042318d2621243a780b910962a545668a0d10a607ac68b84d90422172c1df873483d70d6c1b189f50e121ea421e409b924626244ba9215152a14fc04d85dc83cb007c06d81e504c506665028de103320dec118823e83cb1b4c00f80db001e07ac50281e5212e0dec7c086c9212e0664118c15b094e01fc3098b1883d70b2c1bb8f8121de2944222924a83cb007c0f5866d0c9a079406d85990d26212c4288849102e1d3c118837b060a3f6a118c00f01b616641188357060b352454a8acd0952388c0088015002602e40f387ab25a6173a118c3571fb507ae007823f003e079434988490d92281400790470952036c71187430532331c81886ae83cb036c007802703ca19b438583571e8d079600780db004e08fc5028f4682d325dc150898a81574adc6f0405d8b3a22e200fc6d300ba009c06d801f0156022c0079085269a0ddc0b48963028612343268f17064e278203ac6792109017600f80ab01b6003c02e889f11be26ec9b889b90d26214442a8833102e1bbc11b8075208a1b241ac832a83033cdc86640758cf24d9484b405d804e02ac00f818103ca003c06d830303d611c4197869310aa1bbc428883307aa0174493898b208a1b241ac85dd0cb61a4c42a86ef10a220cc1188dfd093a1a2a02ec51908e21a4c4258a95159a21543778851102e20cc40f884907aa12a400786a70c9e398c11b8d4900ea017415690450d921a0c1ac90e10c42132202ec51908e212a41ea86931092212c40f88550dde2a54566864f10a2205c4198e631a9201d402e895280eb1d0c15482a71c860c1a02ec69310a2193c41988550dde0c14254905d0d26214440b8a190402193c4258a95159a21243a784710a32017417480e100e901762ae805d1b450cbe01380ab003e06040f2800f01b60c0c0f589ad208a1b241ac864f004e236c44d869b10a2215441988170dde08dc195c5f70d12438479b8e1e860f0aa415380090f9e2da412ec301071d07ae33c86c906fe44ec85b902f1e8e00445718041106a12a43b5905d1052331c6a6864b05d6144a0f2c00f01b607942388027135627644c488eb12461a4c428885510661bbc0f5825d208a1b24182c3590bb9097632686550d920d64118c8550dde212c54a83ff070507ae24e86210d15079633c93651fb506060558181003d01d63498851102e4a7c41982371a92398c42a85430d0618847ca8b570e6601d20c0c0db001e421433c848d140505a61a28f83159e05540ae84c1214207640a6c261049d007e00780db0156007c013808b0286276c4bc89e1029a204c8b1414d88e2009c04589db137a05340b485710fcd05a601389af0952276c0f3864f004e26bc49588f3116605a43bd8833102e08dc3318db082d3258c17d8027135e24ac47988b30d4e05a44e9868706b2150c3278181054a0c1c40d8bdb0dde20c423f41818c9e43ac1698d49042236c45ed8831046d05a63278a56829b009c4de89af05323e3a0a1c679047e378203ac543029a1c0a00fc0ab004e01d44d689bb12ee276434b88490e9e007c05cc3eb09b9007e01389ad0d2e214440b89d9003e32b46a48b45095221243a781e71096249c47788af13ea3b7c36c401f804e26b4254869710921d3c0f3884b13b2249c47788af001e193432d89f50e121c5c05c86c906b2007c2e584e7059e1e9a05cc29920c901d605580270a3202e403a898312de4dc41ad8bd880eb01d4254869307aa212c428884915de2a5440f88170e9e2b340a1864f1a9229940b489690f4e0aa415386dd0f9a0db45b48235083d05a634988511066193c73184a910921d3c40b8a651a9228644258a95159a28b47ec8da282871a4c254898907ca25d203ac89b1226236c4d5898112da193c26c80750ab21d9a05cc0ab01720cba079d30f128d02e605c80ab004e1a6c428881701e60f540138aa90d36214440b88490e9e03cc25488550dde283441982ad05f61a9c35881430c9e29947318169060a3cdc0c08d9b08121a0a0c0c69b10aa1bbc79b88511066398c1ca81b503c9050e0138aa90d36212c428881710921d3c07988550dde20cc54a82ad05f61a9c06d800f124625d40a18471030214442db8230830312a434d88490e9e079c49188550dde214456282ad05f61a9c007864d0caa27d4384878b0dee1b241ac8f37071e3c1419f825d213e3dac023401f8d36212c42a86ef1e6e12a4424874f141a214441982d305b20a946d280e90182007c5cc8dfd169905a63278e6303d5050e33c823f1fb502e6055800f0d2e214440b8849141a02e40a1874f0bfa212c54a85a510660bec06d86b102d211c40c0832b098907ae5ff81eb1431131634b88550dde214441985dc87ff215437785f686570c142a18230860f35244fc8a18860b398c4ba8a1904f63f646d181910f2508c67318acd0952079c1b181e593ea1a0c3108d3e8303)) (q (ReplayFast.packedGroup 6 0x134c2848277052a10a42d986af255231c213bc0b5007a01fc041808100ca18fc06c86af1dee0afc79382768bcb005400980110d722c0c2a785df9c1a425a2e1cb671fae1f7c1cb45c18352293c08645b7945a174a2c5cc73131e0a844bd457f8c461a2a2bbc3b9093e2bc476c457185e230046ae819d1cdd15ae24f89251b261f1c3e086ef106239443598f708abf3c5435f8677063a365430690b28abb0a842ae8d83137115761508c1b1b06251a2acc91b001e24ca289c55b0aa225f400789708a2325d44be86571219140e1c08fa887670ecc09044e78b36167454088a50106417a26ecba71285136645c80ad142100764df8537136a4994512801c80f7156c03d8a72899329cc5ef8b94898b1cc408f407b90de1de43f2807a874f0e9c8b0807f230245c203dccc100f51306423896d108e12362998970888f36fc0078251888e09444d244799b7a11e48e544839386272c31289c688ff23844da446386ce25c2227c9bf089314dc4da444784a2327221fc4791a2d10f675e8fef0631109678a83c9219d107e56b8367209e21ba20ec55512e110263cd8a8b0f3e1de46768d7920990efe27a84f103520efa1e1c3c3207d0ffe584898887e70ec46bb43e58aaa27121eac4fd1cf629321e1c0870352129474b43bfa07e133a1d5c62d11810e0e4eb880916aa26ca1c0c7bd0e9e1a8a1b6c84712f90d5e0ef82ba86a722fc11f4351883a23b219fcaf30f4e3a4415d829f142a0cd45ab432f9d9e035400583c909a90cae79882c2864f0ee45778a951b5a0ecc263430790d2307a182c9b3236e2e8a181d05121d10b7e0d48252851f26cc6df84c684eb0fcc1e18428847f08fc4d842538afe003c2c24251895612a44da423f8a66272a118c35d1ca1087e06b84ce838b16f42694199841628e45f14159895627320a1c68d054a0a8c27381e71d89045e4be894f01d2050c08b93b31321045e4a781bd068a037c357811702a61a842678e51016a1e7c395811a82a70b1478e80d704de01a208bc0df068a1abc4a784d708ce11b431d85290996134c2a78507022e22a20a1c3591b7a3e0c567834501be055444c86af117a09943238f3108da094c161413189d604b64d9811d8a66273208bc0b5022e046c7398f86822f273406f80cf0b3a166c41d410b8962343a06dc187030a0b5205bca8b0221026e4d9821f13ad022e337936880eb20bc34540279066125c345401f802a00440098834801f009c00f80bf0b32007c01380bf0b22003a02cc8c51361003e00f8059004e02fc007852b02b22a0202cc027003e13ac06d80750702016405f800f0b361674321802709d614ac294911d0116020c21f815300d248741a880990389022e00888a1089d01d600f8027017e036c00786c90c9a19c452583ab00262b8c2f582270a510166365801f803e281404d401f822e0164013801f01b6003c0458131016e0c0c6648a7f0a5242b40808447107a08c42cb8049044d016608b801f01b6003c02c9085033241148428de100ea02ae84d87dc80b3045c01389af19f2045c4bc8027135e007c06d800f033227840558597021604b42c88a7f13b603843278143087e111c2469071257217bc650805902ba03ec1ac824f023a252a0a1c59113b604b404389790a620574824899f024f20445f1410b801e036c08b81990b22050a055c19913c2274c01389af015629fc95b810b13b6222498d899e8217042c6f0411d823a258c14c8f8b0e4e283416a40ab8332278401389af0156276c0a1888907ea267a055c3fd0155045e369809b001e3394007801f0136045c093859701b608fc29490ad087e111c95c423f801e332404d40b7810e4ca405b41278136007c0078127026341143668ca0824f045c04d801f001e021c096931f003e003c04d8117025a29fc2cb8591024e03ec92d412d89123c5a08bc09b140a009c04d801f001e094408b85290912120c1a98608822f026c00f800f010e036c08b90450702328208bc2510136021c00f800f022e4c74093c0270a2e0b7a08bc09b003e045c2819346822f003c00f8251004e297c349885110921f0c40b8a0d022e09d41ac823f14fe13c4070812d024e2dac0988345058908fe01383d91f262ffc11f42758136007c00790451941045e4d689ab0c9e045a128c09b003e036c1fe8251215a430a128c01f001e026c1fe8a7f0217021c4618251144a042a131c7d912d909461fe8a7f01f609d2118c0270a2e4e0a04dc00f01b6007c04d901f046108fe7fd89ce8463022c007801f1942036c04d910f0896168430884491c1907ae07f8f3283cb0b2c2f2408b803e003c06d809b203a036c00f8ca1001e19e404581e50ea2177c53f41e581b6007c650800f0cf2026c1fd8edd1555026e00890268117007c06d800f144a15ac813401f803e0794013809b0b32022a07ecaf310f102e632d8b4481371b4c00f8a05003e164c013809b003e003c06d80b90b3226e43498851102e425c1bf86c90c9a079418185cf0b9a08041ec82e901fa14a4289846306a6109479740b98136007c0f28693109228342cc91de8137007c0f2809b01721b0c00f800f013634a406d8ff915320ba205cc00f01b6166418180270d9201e489d837f080a3f6c34988510f8614a42c980111e8e2b8c3f482271fda3ef204dc01f0b26007c11f866b01b6009c0f2826307aa) (ReplayFast.packedGroup 6 0x28ec8cb8a91197a17246749199181503ae034832b0d5d02c61e084ca80bf0d14365805f002e006407585c909be0f5c09a80cf01620b1443d82ed00ae1a7c350806709a2290c1e881570c62066e0448388826b137c1eb835901d6172419e805f002e1b2c09a834508fa44b40568d9503360b3c1a18389010e335c86a855f89e614046064343826a017c07584df08fa005c896819b0b924e1a167c5c906864e1c16744df80be005c2c9819b02a222620cdc345063a137c92940eb867a03ac0cd859109ef26ac13bc533138903ae075805f002e04d41a280b108fa44b4065831d09be09dc92944df84ca3bda23ec05f002e0d1443d838580ce2ff2058c3d700be0cf43658345019e2fe427e8385243a3cc41c4831d011202c460b40eb8d9603ac4e089b90b220f5c4db83590b3211b640389ba868726d40fcc533134903ae075819b80be0d141a140eb868a04d402f80eb002e066c16182c503f244b42c99252833704d436580eb05da16440cd40eb8d960cf402f8135068a0f5c1ac80eb139a0d0c29989b2867b017c00c80170d96037c5128fa525220cf46c243d780be005c1a28acf015e0f5c43d40eb81d60d0e06782c50d42133a075c3431286269c375897105da03aa1a1cf9110ea1bbc2998e51127d03ae16182c5225a03aa167c19b1a3204b416789a712da32cc32b80ba859f12343758943206a3e7432b82cf0175066e4a3834313bd017e0cd805f1dee0d1414b920d00ca018c2af4343937226ac3758974852f09bc0ebc1d703f9066e0cd8ef70c8218e41a2805f026a44b42cb925283373bdc2dd8b2880bf3bdc1a2805f154618fc06b815316521a842e284d480bf017c0cd82971dee087c323832b88da132a10fc21f11790a5e1a286a10655066e02f8ef70c361b2c09a83451f060c741ac81a303360b140a98d970c76119c23685291aee132c2a78b0b0a0e0e24478864b1d46166c100829713ca277c4e08fcb13450a5e8cc87d515a221bc3fb8bdb0b9e09864a38bc31335066e18e86a10996133c236867680bf3bdc30d86cb026a0d1403380630c7a099432081531f060c7402f804905da1a7c350815b1d16132c1c48fa1011222943188d4d147629341ec854f15221bc209ac34505e20b140688ecd09d6031c02f82c303aa09843658135033602141278277917a3bda0cdc1611b2a0e2418c41938106020403f803a80bf0d1402f4135868a0bc416280d105863b3427580c7032604d47984193868a3e0c18e837502c104d61a282f1058a034444c40eb9e620c7202fd0751f05010627e83f90bd6311c018cd131a99007e7e785050ae204041a884f6802b266430e899c802732fc4d4401180823f6c00885910fe500460098015002201047ed8599003e187401d8de10d32212c57785ab03da39ac42a86ef10a220cc3cc80310d061a2c32a818100823f6c54c80eb214616640078ff906b20ba40cd8c308083005400980111ff22a6402f8841170200ec6f0804121461a6c4248a8b0bc9017e01d8de10082428c34d88550dde21245068a8b10a2205c009801500221eac018820b06ce0b6478982a515ae017c35b85d309be064c33386ff0e4a394407a405f965a199423e85d480833fe4007891d0076378400a8013002209dc3f486991096017c25890970956210c0208a5b0b9204d42a78b3f052d017e1a18015002600442b28cc700be1e9a2b2c03b1bc21a4c42888330aca186c8188ee3003d159601d8de10d26212450685c90aca004400a80131c46482477b87d28acb00ec6f08ff900262a641748f2706b20bac7828d0284ef004c00a801104ee17f4421427784ee0d0e7f3800f16c909de01d8de10d3609dc428881722c6164c00f42778076378434d88490e9e0054009801104ee3ef4007891d0b923fe454c884105d21b143518135212d066e0098011198e0a0c0b08063068632da075c03b1bc21a5c4248a8b01d6005400980111ff22a6456b86b917022102075c015002600442a7855b0bbd02ee24385651aa500ee301819b1f7a004c0088015214602ec7ed86570022004c00a819b1f7a02ec01d8fda817717ac33d403b81d6425c851855b03363ef435a886f101200ec5ed80ba807703ac84b8013002a0044020803b095212c442187d10a0e35342f68be90fd102ee07590971a9217242ad819b1f7a004c00880150f561e640188ff915321ad42b4886f10da21c440487e5106613942e78a2d1082296466385b30fd236447488ed10f4e029c1728a1505de2d5c0f7833f0176340a2d9c013002a0044020803b0bda353428385b31085066e075909703363f6c3018fc92145180e0098011002a003c46c8ef08337004c00880150b221fa407590970336180c851800f123a18262a889248337004c00a80110c12210c681819b0c06428a0cdc013002a00442c8819b198e1fa42cc860f003e294417387d28c0703ac84b855b0c05183e14c80eb212e005400980110b221fa40078599123a007c2588e64833703ac00a8013002200ec7fc87390335180e00980150022180a304c0130022005407590970a661f4400790a30ab6180e87685e798761ad2075c6030d3a004c00a8011112a210c2d986030a0200440098015112a010454c867b0b22179c335864d01d5180e009910a8bfb003c5c245b3817e2e12214c779164d09de2c883cd1c660104041803b1baa)))) (q (q (ReplayFast.packedGroup 6 0xb064d982c113c90e9e00b800f01be0bb426c800f158e29641a7d01f161d0cf600780cd01be446c18dc0cd09690b064a789a30aee275a137c9b3248625b47db8c8e84db262c4c0893b130e15dc4bf424f819a1bdc05f415580ca324c9544135894614a206cc9bb12921bac4bb40cd801e12f406c8135099635dc269850b0d3a141c8d9843102aa1abc30d824f1546035c0668e2f0a9e2c2c7fa84e704da27945a089a31f96277a136d1991cd221b4439881f0ffe17fc60e424f81b204d426991b302aa1abc23384cb0a1609b46f8824f074d09b609a84cb01b2055435784d32366119c323826f0d423c3a0aac1350996142c28380d909a646cc34e8d77001e1ab40aa85c704da4a44954844300fe076c2ce864b232e40a46a58fc9201d09b68d98df1074e321c127cd11264105560bf826d05820d3a09ac0d9001e474486e84cf18da04f428586a10a0e00a409a83cf0b22093c00591370b2e3c9c0aa424f9f3e1aba0aad197198a46646c0413581b24744267850721ba38ec6fc8529169603648e884cf0a0e38ec2948c6d1bf2094c249800f2272153c86e850b00521a8434e813d076212f47cf8fa105c61abc1908c87058e077c09a89e5131626ec4a484c912ed04d60078479026a26445a0836d129e25f468580e916ee1e1209ac11110da1e0c0aa8135130e342c4b9415590de20242d740d9867a003c06c896113ca055428584cb099e437405a80d302b606fc38189d1049e07bc18d8977246e0a6454f8aac86370404211424f867a03640aa850b0996133c069870313a203241d8800f13ca26ec2ad824f1cd227644378fc9101216a44ce861b14de41ca127c1550a16133c06480d91d11055606c800f067a4bc427e85070de23a244f841258996133c069870281b30cf4007812509fa142c0aa84d31c5e37c45858d110b0a407c37880d918e20e9c031831b0b2e093a378c0170de10e9e06c8c7126dd055609285070a161bfc1d890dd02aa05743818e3b0a52153c37b8e6910e61ffc1d346f78b3a1bda1d3c2611cce2b02092c6ff067a003c26584cf076243740aa815b1be206fc38183a7024a108c51d861d20960d9c2d48b1524e1108e17786a50272108c8974125801e0bec19e86ff099643740ad84cf1be205540df8703074e1c2c328812502463aac51d8c010d4a444438780dc8e17194438543a7899643740aa815d0dfe003c2ce9181074e153c2da870f8c3644d2385c66312b91bfe19e800f12ce1bfc26590dd02aa057438189d705ea3aac4d190330782277c2ce807e8dff003c25e84fd0a16141c5a0894f134606f438589df0b3a1bfa385c00f093e0cf47e58c030c36187440c86af13ae1ffc838858f079e153c7174703879e2a8c83946ff8de21bde2cd807e8de3003c0ae8a251a222c2c2c2901f05051b362c78c0f173d0bd630e82f51cd51b1e2e489671b9a2202359c29906ce41fa336c66d0cde0042347c6cb13c91a1e29989c68cf710d4836467987c63b1c5a3417786b605da0dcc9b9037226ea33bc96f096225c2335c9c1096227321b6c99106da253a334c9b7026a12c44e1410386c22612059c0b300fd00f6081803c82b305644d9466592ee1f2c4e346638c3a1a0c417881f149208b44188add0d2620e4377882d15163aac4b18953100e0d641b38951062e0c845c68b7f12b224dc4668d5c8c973a6463c8a588c8b0d741af83252125190e1b09107155d19064a285eb12e61bac4db86138a020fe4024855e8b032564690855b001e259a2b9c581171915be07480ba8abf00c4278447381a20bac16240cb819601fa22fc3f90bf626921c4c6cb06a50de60de851d0b1d0c1e1838f7086e7164c4eb433f823e048404f80c4852307bc5778af317e216b43fc82b908be0ed4346833e803f0bbc6ae8fc11622007a125c65908e61a020cdc087033509065158be282ef0a847608d16810705dc2cc808282ef02241248d95062e0dcc1488e8b02ee0b2416285a1049607f42b2859f09fa019c12084eb0899092e04485a109ea07f42b2859f0ae6019c226824082ef3654124831706e63a2c1bc80af225a13f42cf8a4d0b424582041c08305860b147988317063a068c0bb801081070bb43098f3104960b242cf807f0bde02bc18c8389002206ac2af80828713021c2b783888c270c5c18e861303463a2c008856f8af21a842794177815e05dc896816109fa15bc9c390408c6b33c45694631840208a2313c2bf099d18961b98f568c270c7418b81a30711184632b889c8c1f1ddc3f191b121d5180e1bd8379002115ee2bd80108bfb033403f407980f2289403f45e593be25f490489908bbf0bb47938085034e087474c40ad8b2e0b1c2c88f27015a49422ddc24b063916ce9a5898c8ad3253c32889488acb09bc0fe44df929e250c05d8940890f375c4534083835631a2040c9c30dce271a03fc07f01060204008414f829e14ba23ec951085b082c63d43d78d4a41f4689424d849a1b221e8c2eb1ab90d0e7c88a63090d0cae0f48005005a0ad40b78dde859f25f444e896e83270dfc0084135936e45fc4c340eb8d96017c26780eb010e447409a40eb8b92133c06b80eb00ce033c7678295059e064c02483ad11e90b3e767801b03ea101402482c30d3e10b209ac4cf01ae03ac0678ecf00be02c40c9804903ea0b0c2e486af1a221a7c30d863d1a32) (q (ReplayFast.packedGroup 6 0x1d764f5863313ad1d4656f872510d91b1e4af86c712a11cf632d873c848325ec4ee824124111ce63a28e9d10620ec46048684817b250c05e89a68e6b003c397c53712e11c9657783f30b511c564cc8e1312a9159e258856701ce13920f5c57b1a4607ac00847138ba609f42e6470f85d63b322bdc5790af51c2e1fe8b5c8e0716742cd81068dff13ac026c04d02711bde15187a6803300640d08016803347ec0d080188dd72d5c1d581f10b611b7e0518e408c970bbc43e45778bd2141c1e6842b085e0fdc0fd440b8b3a166c03f426d8b4201fa121c4d30996142c49641398486192c4c8840b0272151429a826c8817090c2a3853904db263c2eb898482731ac436f8981027225fc367840b1276090c442889311a6012402089830ab601ec4b482ed12a615342bb849704da1a222bbc243110a0bb428385eb085e0f342cc91f08a9b06f441b88390ffe1bbc2c78b7f1ca20ccc5f2440b84861b7c4c088850d62440c177895318de25a423c840b0a9a126c32e8c2715a9153636f86a71126242c469854d072a0e3c2c483330db627d41038be08a9b1e7c3cd877915163c4c3e582070a99102e1218b670f3e1de48268f5d01c21d744c141398272090c203892904db19442cc898a835f01140de87310eaa1bbc090808d16fe246415986a90dc504e636f8981093e20c441b883910122c5c3e087e50ffe1bbc09c893b037a163c2a7855b130635dc74b83b11b8d04e620386df1302090c28588ed04da0bbc0ba85771c32260c2c78987035e301c09c900701c208ac2d6840b09d109b636f89810a161ac423c877d12a609b41c78f61064247cc96e898e8dbf12f429990a7130a090c2ebc5990199090e12186f6867b141419e42438c96090a1e0c1af1801090e2eb83c11322090c36745c7820e0f520fdc3cd16c60a542e3806703f5175e1e089890bae383c4b4820b12fe1df449d804516ea06f411489830ea63e5c63645d7931225a44a9864b132216be32b86ea8987165403f43c18c960f020a1c14305ad0ffe3b68e4f17e60aea1e0c9910dee26244c386df0cae263c2618985019a4f041e0898309fa35dc2eb92350762401c22585ad238a20141ec8a5307fd0f064c4865727821bdc06685a1097a261c449890b11a63f244bf85070996133c2eb83c10bfa254c80380c925ba391c49d83210e5d130e4c885551312261c26185af1275130e4c389891322155432b86b510de2f6c43888330a720ffc1ec8d910fca1bdc449890b11a64efc34192a51c962fdc31786891306387c37e8f871a92130a37bc0bf130214cc4c246e98a161a92121c6f1130a262432b86e910e220cc3448929092e17b47ea8507079a090a378c59301991bae14c836719c11ba62aa84428ad707a42b58e908a9b1c143f7854c826b4aa45dd844502691a7631781ed1b5919862558f428c971b2c4c7800f0a6e26120dbc68b036e1ba2320c501009217ac1fc855e8baf4e1c06645af8cae224c46986b510de21c443a8bdb10661bbc95286830d1214e4728862f1905161632f929c8aef153c2ad8d69130515ae3468d7c8a2718bc3168b671e6e1bea273cb671e6e060438283ab0d15136694f8f9488130b2c204433d82ea0cf2264c6a7233511d603d8d04887f0b2c21f4161834a11d2067c157211501fe067807e82a3054403f415782ae01fa083c10700fd0326064807e818f031c03f415d82ba01fa057c0af00fd027604e807e803300640b04017802e0582086c0170219128e4a3808d133501664d58981180a0162045c089010a094c0454493939615444df44678aa2127c2c785370845110e35a8cfb22f5109677289c4827f04fc4a84423837a25321d3c537132d0d5e4c489c50c86251a1a8c6af0b8e0c841ab434f897e16a219ec10105de23b47e3857122490c6e06a8ed6860b04041ea4303853235c2137c4251d99093e08082ef13de04dc1a887c4837f356c5918454826f0b8c09c8137267e034c0df41e3853207bc5d740fb9b7603ec846418f8dee175c5c9417585de14146b389ef07fa05d40d5866082eb237485784ef192905a63d9853900a904fe1b38966827724dc03d8958822f144c4b740f9819a037e00786ce81b326544db8cd51375033608b80d9019a02fc00780df05de003c37b80f905c60d3c1724117819a02fc2c8800f019a037c06c818f022e04fc09d801304de260209fc479100a2bbc545882f060618747428d42827711e40ba906308461944183411781b2063c066811711da003c06f84790a0a27944c589d112ee26b44ce8169060e0ee4556911b0cba197c5778a950f060bc40aa813f098e02d476d813a827f262c457892711de12b425785a90b5a186c317862d03c61abc36e8321027e34320b4c169049e0a844c0898719aa25fa127c97312da33544b54117801e03640c780cd017e037c1278591022d09b64c5897f0ca230ec742411788f2045c211887110ea20cc3778dfd0f11093e00780d9031e033406f89e51322111c4be82a1096a275c04d90e6831f033405f800f01be440c43e82ef08f2093c538818f022e194447c424f819a02fc095c5eb0255045e74291a081b30334127831b067a0e9c00780cd01be11e405f826d0bd604ac18280d91382111c08b40d98c82201c06c426d84da0b0423c8423060a110c828830688872be4218c3b90ad5108e4cc88071339) (ReplayFast.packedGroup 6 0x113c36589e30d960d4c442850705da41f44b281fb13aa39ac0f782e7101e04e43aa908506ee08941eb820105be0ba2227c18f074e078c096818f0986047c325894f00922794017888505da372c0fd90511cd607bc173880f02721d54377822516fe3944100832106b230da1d3c00f019a27aa0f1c02f031e078c33584b1054b1b2c4e541e3854a1b2c1d3811f005e130c0c789e512fa3464828861d03c6259c881805f06d90e9e08f818f1c1e184a152c11f054a383c1a942a593c6194c32a802f0926272c09b84c3023e45341a9897b054a221428384bd13aa24bc47b88b712ca440c02b894d0846042c36687e30fd614e429a849715de1cc43bf86ef018a10bc1cb82591c110a961569038823f00bc08f86cb001e113c34781370986047c23386cb001e0a941d389e308d6164481c446b85e21ba41a943a7823e003c36582a50a6e15a41a942a58d1e047c0078467005e1b2c1d382a506a50e9e4d0897b09262534211876a854b047c00783a70a6e11aa062c0e90dfa2d5c38c87051d4e06c415280c500551a3e017811f0d96003c0c78447089e12c44cb89cb0ad211ae23589428ad3271c30f8997093e1df44ad868b192e15a2233c11f0d96119c160811e88cf047c00786cb08ce265c29b89a088cf04dc08f86cb0cca003c017849f08d625244a08943129a119c30f86879e8a1ff2235c49f09861644304883708d61a2a304c045037a127c5738a69024238d46c9411f805e130c0c7813713462704343811f0cca253c36780cd139a182432f466585de1ba208fc18f13461a1c4f284c312fa047c4a7877d0cca372a08fc02f031e270424f81bd008a03a4347811f019a1cb44f5883322ea1e22347c9c10cd634643664687831e1b3c066812c8bb316742cd807f00b900be0c78137005e2acc2ec80cd0c271b2c09645d9805e04dc55986cf0583003c1a940fb801e0e22017c4c30b2203ec1608613001e00bc8a685d9098604dc024878507f2140401889fa805f130c2c88613001e0b0407d85d90caa130c320802e8c7f1cbc4bd46138d9e0b0607d85d90986063c09b86130c7e0bb4365859120a21e04160463f8d9604dc0c784c301f6184c2ec89670b22414417a89a281f71764261818f01f60bc431f86cb12ce268c332c2f50cbf16444eb463f8d9e130c07d82f10bb218fc4d0896505ea16444ea463f8bb2187c00782f1098603ec2c887148bb3063c4f2800f0ec2063c34744c3831e1dd42ec86cb098517660c7863e8ad337ec67e433f956613f431384fd038a13442de82c8823324845318118831f2ce409b8651019a063c8cc86b10bb215a433282cb26f21e4c2aa8927115e23bc32e865f0b92012419f80410a0e26ec58f8dcb0aee4144343879f0ff621bc5bf858f0a7224843ef468783de12c458b87e51d3608942b38a74867f19448cc8d07067d19963329237220d176606686b1233204dc0c7865d0cbe194437482ef05e2372c359833f8b2236aa0c7c0cd0f2614cc7db41378f1619443c5865d0cbe4664343833f019a1e4c2f586b10bd24144476878f0efa142c6e5818f13761acc17785d9026e0b84070835906851ace0f78927115e23bc3328977246e21c443a86b310661bbc19984e6831f142c0c74795901232923c9c651138d1e3e4e385551a0d1a1e3c58fb7067e033432886868f171e2c365833e8f1b273c32789d08f1727943ba85e920a218742f589a3067e03344e6849f0a6626cc3c5894f0c1227046a18df510611e2e3be878a8f03268c30e87810f170bd44b3478189fa268c24f877d129e0efc02283d908261f044188d42867f03e419f41b38aa238040d9433f867e1d8667e89e2867f1e042f4914d0ec20cfc3c2c7850e2b1c5429b89c305ea256a3c2c9d513420bd44b2433f8f0217a43b08655005f453401788b7125e272c4ea89a10a66127c34589b1106220e43be8b170f821bbc89f894d011a39440f685390a6a3a4c8bb402f855a22fc29b85470a8a15043be891b1146265c4e18943093e1a2c0de8045106220bc3958ab5005e34e419f4781a332130c31fc775001e18fc3278cfc8eeb40cc4ef476782d635ca3b2c99b0c9e26723b0c5eb098646643b089e5001e33f23b0c5eb0986466432789df001e18fe29b89c48987277432789e2890b102c90e40798b3e168403c815d0c4a14bc6888011203e30fa23ec101176910ae2158d950a5614bc24580108857056c513441b94162d1a061cdf108790016061800508350b663088bdd160d07ee1e685ed0a0e10bc215848503f507162cb84c2835f3bdc551863f01ae071435f413f827e256c3b089630eca257c024893712a20b6429989570d3221444248855106628343a792090216256463081af0b2613ec2f8855f07b211f216ccf3f12a104fe3b2895f0ec2258c0078967027e254410589370d2a214442488171516283456b85d305b2153c1ec80e101d213e44ac47658eca1d8c35387650ec2258c49b89511206222c4658f050d2e0d941b1835b10a2215441986ef16fe1d9c29c86e31c3e1184345476784b216644b085910dce25720d7c9371206222c4aa89fd08c214e40d747658ec2258c4ad800f027e3c1449b47618ece1d944b387610b32372a3b5c49f0d991da629989568ecf25444af922f12ce1d9600786cb12b61d8e29b89648ec324dc358813f220e1ada363c6b10d8d))) (q (q (ReplayFast.packedGroup 6 0x3f54203807d12ae25b42d785911355044643b85010bda164c0c7804905e6164409689ad135604445ed8130825b17b42c9818f0a0221dc024859105e604b45ed8277026317341ec803124a904b643782770d6a15544e3811190de20c43cf8fb1195632a4731823711c6228c4ad89430ac23b8c2c28b7f13ea1a2422d86f281d70034017808d0b26063c68c80eb0d4e169408885331236238c4da88a3138e256c5c6886f0b4e04662c889c4822309444d6889b11b6255c4d2893f134e29dc0de81190a7221cc43a854d0ffe1bbc2c78b7f0bba0ccc97340eb811a3464006802f0b26063c2038fd5022221c443a88330dde03ac4b683670bb903ae299807d12b5023637f802f8de2003402f93ab0bda164c0c785910b2a165c0178b1f05da3c9c28080e10bde346426f82c508860c8479d8874805f00340c78139009211e496f835710de2f6c017850114ba157a017c2511a322f642ae84c112710036046800d025a141c4eb80eb12ce07bc017880f1c8900be4eb80eb12ce04b4006802f0eba07bc3b988790272141c098832120e20aec1e48f9a8263167c96e85a10bfa133a096c0eb026229c2075c41113be003409a897d041603ac096894f0286179423c910c8287017c367412d8a0204b4367832f00be05640a140eb826a25f44ef820b001a03ac096866b0d9e017c0a1c177027104b696780be81d7270409a897d13be275c49988bb11f6253c0a180bf01d627ac074820b0c5604b431a8ba5105a1e6c0f6865b036d03ae0068507026a277c02f80eb0642488a0a1c94f138225f468c866b08ea0db402f89ea826b4e1c017412d94a628343a780b902850036046800c81370714269400d801a27ac04d894f13ae450c3158326801b00344b3809b129e268c0c4802f011a275c4928d1904ce268c4eb89250a9e0c9c294861b1c7604d2046c593005d003604d8189055a0234006812d0de2450a046c09b129e268c0228373070606f43e387310eaa1bbc090808d05662dfa1c1c09b129e268c0c489c11f521c7a1b9c09b129e268c4eb81ef051d0c9e4d181371a850a3e04681b38c121d4a04dc1b312fa026c3be89670a160dca069c4cf0996034c45e85b4813726cc0c481b312fa044c4d189c1126622ec01786cf0b26275c04d8533139a13ac09c847914e20ab429f8543064e2bbc54a869d051e1bf438c80c1013e24143bd877910661e7c6fe8d42864f268c49988bb11f61ddc3ce87bf105e10fc6108d43040e0f7c28941b3934606cc24f802f0312111c1778de313d6164c09684eb064e186c2cf83d307ed0c9e4eb89b30d1620c44178383064e259a1fbc13514e106ce332802f0822317a0c4c1890a0a0fdc4d9842502ea06ca212c97d03120fdc4d9877d12ce14141b9c02f0822277c1b9820b03de0c0c6e144118b3200ba1fbc4bd005e099e133812c87af30b46e2418987ae253c4d989a3008a24cc45d88fb005e127c2c989d7013624946c987bf0f8e1f0457787310eaa1bbc418869d031208a47288f7104f612046d843d79346253c02284fd07ae13d474b80e10a9e06f45ad872b0ff62bf21ebc94f134601141ec89a3129e35dc63683b1016a10443e3873116390dfe06484ce83c71684313807f0591047e3158f8480fb03340178533132e3f544b88463053216442124057809207ea017c02f0d9e26cc02b807d13ca277c066802703c627043358d19023e30d44d1411f93ca009c08f837f13ae21ac0978d6c86ff142c1bf41e38a16078c08f830513ae0dfe30e8b49065e259a182c5ed079a2acc0978d2c823f1df408f41e393be142c4d1812712fa06ce18284ca80fb26cc013894f06fe26cc02b89df004e27944a781b31682012403e811f823e259a03ec9e5004e017c8cb81bd163e17b44eb861d0d062a5c4188321101201f442641b3819a253c02489cd0a06154425889a30a0e06cc4b3805f0272009c4a789e518660f641b681bd163e17b44eb861d0d062a5c39c882f06024b920d9c9e5004e0ab408fc1fb1fed015e02b89b2823b039c07189f680af015c2f589a3093e17a44eb88ed019a273449988bb11f627940138f7105ea20bc41b8967103e1ffc02f877d14923d4c09c894f046608d421a83d70366270202bc0cd13ca009c08f866b1566047402b411f823e0476332894f03c6268c2838dd5163e04744eb43d780820dfe4d181e39ee204de3048836823f047c5598057826e017c7e7805708f2253c0208e51134618243d1411f9382346408f813792ce3aac32f411f80be1df41b6411d9d56259a017c4bd023a03348a14027805e063c01389c1234e009c017818f1382003c224402786fe003c01383d703c6047c2618e0f22062394319853712b5009e013837f001e078c353811f005e130c0c7813707ae12f444282f3055a383c8a6864d19fa195432985370a8e15142ac88a311c625c44a1847f07ee1aac19c8b570e0a0d945b38b770f3d0fde43088670e561de437780c506722dfa1ebc37f03c6003c45f43a7811202141298cde86ff378c0f1402783c61a9c06f81e30d4e1b3c0f186a7023e130c09b864d0c9601241d3837706fa0dfc008859107ee41848a682db110a132411386c510c6009c24a43a78986047c32681370c96012401786c9074e0b7c1eb8507117e078a1d3c2e905c6178c350803083c7047c01784c3031e04dc32683a703c6) (ReplayFast.packedGroup 6 0x6da019c03f006604c208ec033007e047223fc03f0dd5031601f8033018911d6019803f0e7905a601f816888d700fc019867a88cf00fc01984e688b700cc32243ab807e0eaa195c03f0655113e01f860e852300cc01f8290889700fc0198b90889300cc2e1443f807e16da21ac033007e3baa216c03f1f5d06060198180812f00fc04b442b80661b5a15ec03f057910960198d3c883f00fc26c441380661852208c03f0066391a1fbc033007e1be21e9c03321b10e7e01f803325e90e0e019803f26590e06019803f1a750dce01f86e2831b00cc01f818c86e300cc68e4061806600fc0304025806600fc012436d807e00cc7534369807e3b121a1c0331af50cbe0198e1e801300cc004432d80661b82193c0330db10ace01986dc850300cc50a4277806600fc4fa421f806600fc3844205807e00cc38241f3806600fc3724077806600fc03b419f807e1c0202ac03f00a905de01f86fc822300fc36d4093807e2d5a048c03f1ac5023e01f89f880f7087c954403980f624f201bc3e3085900d68eb898c806700d4479869510a22b1401b8033045100d601a874f012200e446f40358e4e044446b809111be024c4758037006a067c46781f3118e440c465829905ae1de4437808f14e623ea01cc035007213a47c3855b02ed07ce019803516b5067e393809311d6044446b8033006a07cc4659103033d07ce0f988db0e4e044446b809311d600d47c5864b118d07ce393809311d6044446b85eb006600d4332819f96b6231a088c11111f6024446f855b0072024446f803509d21f9c3e184071a6d0446203809111be00d401c800f11c612c42a884e302221f9a0bbc27711f5024604988eb012205dc2eb88e282ef024c475817711ae19040bb88d701221b2c47d8555012623ac01a81752206067c467417781221b2c47d809311d600dc0198177118e05d446787cb146a08a20bbc0910d9623ec2aa8177124a239a048c8f701221b3a0cfc41f119505de049859111d504463e18d368127024c479869510a2205c94f4093812623ec047c00f0d96023c4714093806e00cc01c86570baa28dc1144091801e14dc471408f8a6e23da037c5970b2a0442036c37b0632329c2cf8156804300fc01080330df501ae1b3834280a7193c75a40518b3a0442027c4d3079e002c164403f811e01ac036805100de013c02982b31ae600fc49586571996398a047c03f1256067c497808f12060dcc0bb891f0b26249a047c2ad007e24ac0cf892f00d601b4028806f009e014c1598d73011e02440498695064e214442a8833158a1bbc34582290ee20e54315820504160ca40f983710f221d1a0cfc6a700d601b4028806f009e014c1598d73011e067c196822905020e7a196c03f14ce24aa140c9031b72077c01f892b011e024434a828110a60c8457382c9058602d4175832e833f00fc495806b00da0144037804f00a60acc6b9809101261a5c4288855064e20cc56286ef03de1a24345832d0ee20e5432783230c6e0dc43cb8826807f0f4c497836d056600fc05f891b00d601b4028806f009e014c6b986571cc620b4545890c807f0f4c497819f12361564066803f0b26247a0cfc3f7121e01ac036805100de013c02982b31ae60f4c4978093033e1df447f8503122e182441b87a318da1a241b480d725ba009a0cfc90307020e0a0bdc50b1ad230040cf817a87030fdc487806b00da0144037804f00a60acc6b98411122e0e047a7441187ee243c035806d00a201bc0278053056635cc1e9892f011e024c208841307b22fdc48385af06d9104604880930f8e1f0c3aa87fd065a163c483854f1ad10e0e1fb890f00d601b4028806f009e014c1598d73011e024447f8503122e13f4265838307aa1f1c07084c487ef0f4c497836d0d6200fc48f83ef9c1e01f201fc06b00da0144037804f00a60acc6b986571cc620b4545883117b62c5c2d28b0717c60804483803f18723a621e9c6a70a6e037c48d439f8416241a1c1ce211cf10dce0498b8a865b01ac036805100de013c02982b31ae6023c5e540ad85da02b2159c2b3065a24aa159c59900a2014c035806d00de013c2c88e3f0566077c028806f00a601b4027806b1cb2024c6dc8b171062009c30e8684865b0cb4159c2b312060144037805300da013c03585991cb21644037806d00d6014c02780511c7e39845808e6a86db1b2c49942cd8d9601f2159c599056624ac16682c906421dc43d0883306d90b36159892b0b320b341b6c0271cc50b3616688ff016a023c0488c24859b1664159892b00a201bc029806d009e01ac72c809305e221f406a890f1226009c344883110123b642c8891e82ef024c30f817685670acc05a808f01221a4c428885310aa2b1457386ef0452048447f80d512260da416182eb120e4aac16683670cc215621b4c3210ee10cbe09088fe865b077c193c69514f236e2159c2c906420a0634a8adb0ee109de00788e284cf0e7c3d3423b9f823bbc6ae41b78a72038c26c418f865a08ea0c4c3c921b505de3498a830d1505661f78d590779053e15387428287126c3298a44826b21543778add1dc20d7432a8235050104c638086fd0ebe1b741ce8f530c0a195411c412d82fe053c22580b28223032426840eb82ba14bc970842a811b4a943338369188501f6367802f801a00bc046859301d604447ea85910d8e)) (q (ReplayFast.packedGroup 6 0x35dc74b85a1074a171a1c4c3892299104e1c4802687ef124c2ea89be87e726840bd83ef13aa253424f800f00ae0fcc4f18027229a1a044178837103e1ffc1bc8f5287e716644ee417b801e0d4c1fb89dd001e015c209802702f6124c4df9269096230ca0bdc3f713ba104c01389a1093e0fcc0bd812712f50fce013914d0d0220c440483f32265104e2098c6d0863167c2d080c88827142c4d083f713ba003c02b89bf0d461f9c3e18e2118450fde4d082c10b2227543be896505ea16644f143ef929a108c2c889a1093e003c02b89dd0a060d4c4df85b51aee1cb41d891f683f70f3443581fb0a0e012409784d487cb094c36443d7810a0dec14143b9877214dc02b43d582f200621dcc6a701bd0cf64dc83398ab61544006800f00ad03b6349885116a24bf422e83bd01da1eb2152c32103d20ad2147c65707c9078e94282e482d342a434a411f83de2a82081c0090f6502f63278cf71b2205a474f408d8672246442e406188ea1a2202bc061054a1a9c1a98057138618cc4ad877d097a015c4e1863312b60184046862b0d22228c4a180bd0c9a040c3458789093a126c63181e306420ca419c833b0272020c08f89b5100a20344078a0d15ce1bbc728835904fe1b2406285c1158e25c20f1cc450d55047e2cf83210b56077c0f182c2820718ac4178839156a1bbc99e86ab1ca204e419083590b420c5c2cf807f048a092423540bda50e1a0c64d813910720c84377859f1ca20d6418c8317194e02bc122887a811b015c4e1862b138e009c046895b0d06326c418882f0642202439589090a7622fc17882ed03be1c944a1897105922afc4da408d804e015c08f89c280c31b3c006805700c2269c4e18691017a25c404682fb00be256c0f7810312860a3c4cb8c63067a0f542cc83b887ab015c4e189c7004e198a1dcc0571386017c4ad81ef001a271432b86b510de1e54265433d80ae270c2a78d19252616844e3824f804e3aaa081c00d00c2269c02b89c30a161994177824f136a346408189970be60bd41e1410380ae270c0f789a71146101c44289c50cae10445f5408d801a040c09c80bd12e2015c4e188a3067a271432b808d183e21c443a88330dde1a0c344862f03010cf600681030272015c4e1833d0c92256a19ec061134e1df41768943110a177472840bd801a0b2c1f7805713860d9c2d74061801a018405e4291840a0eac34540bd80ae270c1f784630b5d018625e835300c2003405e805f003e017c09c894300ae270c1b08e510f362a2c21889970c82482c4e240bd801a015c03089c3097a228c4ad833d132e0ee44a180bd052204ac4e242918cae0a445a487290f3a204c417862f1f162dfc72892a50d12064419a832e877305d4177847c867b12f402b89c3080e0f5c19e894280c3015c4e1800d136a3464030899707723f2473383c3138904a63458ea91b19018668c89b5097a00340308353138a195c02b89c311460f544ad805f05da110c549812887ab195c2a183f70825018600689b5097a015c4e1864b0ae60bb44ad83d5017a07bc29f80e10bc60d641748201044a1d345778a9515e601822f1c057138616be40383c28ae7192c4a1800d1a3212f402b89c307aa03841a9857300be256c17282e303de08041ac822515b239422b9c1390206441c67d43d5801a26d42b983c38b32271a1c4cd7718da0f541d488d0867f35dc1e18c6c83671b2c68c40ad89860cba02bc0ad132e383c02b40ad8b2227142d7895b00ae1df44a180ad0d3e06cc8da89708367011410581b3045102b62d7895b00ae1df44a18591138a02b44b88b75067e26d2056c0ad03be0a3a02bc057071200322f0c64d1e7117763d18609132d05ee7ea88ed02f60cf22d7c5af134e1a442ee85e1132e318c6ea45e180ae003424f86cb13960cdc64c861f0b26271a2d7c057001a1b2c2a089ca87df271432b897108c621fa02bcb3900ae017c09c86b107de265c2ee830680af1ac44ad8057060a165c2c889c50b5e25c42efc5950b86041c35090e2860b0c1403e45dd8b26009a02bc1190d6226d44ad86570b5e395c4b8899700fa3f5402b45d5a2fa2d1a235ccb910f5094e044808504a508d611a823308d514b62a7852d1a310f0e1e183d48b87041c79345b780fe177c81145b598da35dc05a92a707a9169e3e48092833f067c41286368b0b159c01f430583f60c14024456f8ade0f1c6bb456f9aee165c2e34379893e0de22b4c5791a450d561bb83551609158603f84ce8abb47cc45e446d88da26da2acc94117862652298c9731272045c492896a850b0a14962413b82762542182c30503f514a62a785550a5227220c9c37d032514ae0de8395094f116c1cb40ed840a03b414044458d920ba42f0821c8357256c7c1898482b7009c222412d810a056c096801b094e0a0c0d583af0a61129e841812d82b614ac25381ab035204b46fc44a7a56e06ac0ad831f03ba033a222c65113c104b60ad83191d7a1114253812d00d115361cc807e82530b941718201025114be0ae852e8a270bac282d2851e4d139e4de90fb0aa2003c4e444e38a4a0dc429c817689b34c04279414b837606d40a5809289930acc10f44c5801a3464939886f04a21d1201cc0391329130e19a8f348263195c09844c18502024a240c205012506de4dc89c50ade251a098c20b0d6a2054437403f807e) (ReplayFast.packedGroup 6 0x36c1c8421388ea061e1c78187072d05f63be80bf09ed027e14c884b15e60adc42a86ef109228347b78b6b071a05dc04f8e0a82db38d42d64129939e04a40b6817d13b63c340f784590d2a212c57988550dde2bbc7688851158a08941098633058105f62c3858d047e277c0be861b0c5619fc4ee86af06420e5c55c879a82fb16340f788ab02fa05cc1998eaf0f3e20c41ca868304fe0dac197417d872e2a9c3cf416d939e07bc0be825d0ede2bcc4198ac510961a2434586951b6a186c31584610c5e276c4ee86af1bfa1b2c19089df072e19741b5816d1ae509760be8129139e07bc12e91310d1509760f7861b0c56118431789dd04ba20c458b82250d5e0c84109cee1042509760f786890d16186c230862f04ba276c34a8851158a08946da8bc1042722ac1cb82bb039e05ac109874902ed097630d86af1bfa1b2c190827f13be0e5c15d865d06d61d9a0bec9cf03de1e7c3d0879b162e1db456e88331516089411586950d121a2c13e89db0c3618ac230862f13ba1abc365832113be0aec32e8171122a0082094c9cf03de09c4094879f0f421db44198bfb1fa60b04345412982fa273c1388b6702521dbc419868b0c5627746fe86cb06ce277a094c17d139e09c414c81ef1ab62fec7e9832102e62774357861b0d961a2c09489df105a11741b3825d15162b546b9417d9156276c34a884b10a2215457988330dde05f44e781ef0c662fec4ee832104de0b1e5d8868a82fb276c2c982990d2a212c5798d5b10aa1bbc4288833156a27646fd89dd058e1a24345817d2332194c23089df001e27146fe853906ca35ca163c69510aa1bbc455826e84e322ac13787a110661e7c3b681ef04e22fec7e9868305830c845d889dc84e319fc757426f8b1a0e5c0b9844884bb07bc1038363044a2bb464642418cde15ea11fc00f138a1b2c29b89dc8467134c05a8350845f41a45bd8bbc83f7030c26741bf98da35a473b8a4c83330acc3e6405d8b3a166c063805c83172aec2bd416787fa1c0c27c40a18142059c0a4417b903a1d0c2ff8601054e10dc2198233098103161de85ac810739b4437402b8d9e05ec0158e0f058100ae0c5802b13ba03140bd8407001e08bc32686590cb6020c165819917ce140483e82ed0712263c1bb85a1210a3454689803104923d941f88ea102a2339c138844d0c3106660bd80c50056020c12e89dd045e196c32c864d0316101c1608507163e01241c4898f210a167c68984050061020e0bd800f03f600ac06286a5033225344ee897b13aa062c0bd800f00ae012416382f30416157c0df83d90106174c1908f3b1035066601580c5033205ea117c02b018a05ec117823f129a066628686a505e2066211fc22f047e044c0c5802b048108fe4bd802b13ba003c02b89bf02161f9c40b8be2845f00ac4ee818b018a05ec007822f047e124c4df825d06a6141c6198b1f00920f646a68031211e0d641bb867484bb143429e423f818a00ac4ea89dd031605ec0078be705da467c1a98be720fa14042b485a10326353494983d909de0ba41008225146e1742117c9d5005603140bd800f00ae1a3425884ab137e26c45f385010ad241f41768d4d12ca467c1ec8d6b102610820c5c17b001e062c0fdc50706a5062e01580c5229a009c4ee818b163e34ba015c599058205ec015910303f608ba015c0c502f6003c02b894d084608fc3208493137e0b04258850700922c7c4bd8b3b02161b343f584970e621bbc217802b1ca22dfc1e483cd016a0d6419084530d7d08fe2cc817b001e0d4c44282f302f6221483e8577045d03160bd85ed018a45342f589dd04ba34ba062c17b0bd6277412e897b041617b44ea800f00ae22dc1378493137e12c411f894d0846042c07486cd0a6614e422c87e70fd6126c56288170e621dfc22a80b91896031211fc17b0bd617b412e800f03321a7c2d088b901aa08fa137c69f02f609742f589dd0bda27540078303033206fc1378352837f25ec1058139243e162a0ccc97b13ba082c4ea88b712ca467c14c8199044a06fc32c874d0e962b148898aef15e6294c50687a117e22fec15c85d318962d9c31683350736027c20f430382f6140434f825d12f617ac4ee820b0bda2754007805708460904326841307ee25948cf82250a661d3418189b0882725ec09c858b06b610a21fbc08314520c841cb85a10f3e22e45ed903f1536174a120c94d12f627744ea8be30482066440d898f233e1bbc6f48082858f26fc258849312f6082c45b894d05e6108c08582ad0d9a14cc29c84590fce1fac24d8ac5102e1cc43bf84550172031212ec17b0bd627742f6800f00ae1a7c16389bf09620fdc4f18027229a08bc7718831105e20b441c8bdb103e1bbc50c860104023a647e1874306b2097409c43f782f617ac16389bf001e015c258869f0bda27549c3896507ee2b0c09c43f781163f0c1f9c5a104390b1e1f9869f02f617ac4ee85ed13aa278c8a6822f1dc620c441c88090dde16ac0ef884d058e0c845bf8c8112990fce34f817b0bd60fbe2d0859f0b850e264b289d5233e0bec19188790cea1dbc579835f158a1e74102822b16fe396a117c027031505ee1f989a102f6127c0078057084608bc4df84b107ed08be007817b07de0d4c21183f30b9226844a6849f00ae104c1c48681105e20dc40f87ff0b1e0de42a7822f067e))))) (q (q (q (ReplayFast.packedGroup 6 0x78602b89c9000a261418b82490d2a1b242bd81e113690d0e1a1874284eb09d416fc3210c361abc4e5427585be118413a42df80ae272434b88550dde06ec1cb427580ae272400288a305be1a5c42a86ef10a220cc4258af3093e09d41eb819e85bf015c4e4869710aa1bbc428883310962bcc00288a3093e0b7c1ebd06904b61a240c38bfb0cb6196403b42df80aa3622160c2c1138e015c4e48593156e270a16dc29f05650b0619b805719b6272213ac1ef178d078e28480b083633a8484282490af5033e0d880cf12b6272c2c889c303de0b02067c1b106a60f0c0f1898500ae272406781b113961a5c4258ab50b22270c5d68b4f0642077c66b906b1609078e0d8805713921a5c13a884a8363033c0c582530362078c16f898505d216642ce82da85bf078c0d880571392033c0c589b50a9e1724002895b05760b8417485910b32212c424885305d6038416f89c3138e2bbc3a78ae712862f2427284e91ade11c445692a3096605620f1c0571392033c2a788a303c60f5c1758943037a0ffc15d8f0510a621543ff86ef094e163a1ffc1e307ae0bac4a181bd055a080435380cf0a9e228c15d885110a6215456287ff0dde08946fb839716e605cc1b943d792b6015c4e485910b32270c0f7808083c7085c0d880cf0316094c0f1895b000a2614171859905b7166c8fd828283c706c402b89c9019e062c4da854f05c603845e489a70b2217620d8c6c5019d06862cd81e2819f06c410080cf130a00144ad82bb10a221540d08ac50dde1b24112835905b6077c5c7838e84eb2ad44e58f250b32187c4e341b18576166c0678985000a256c42a86ef03421b241ac8e5112860bac172859d2509068642a86ef10a220cc02b89c9000a256c451864d0ce219cc0c980110c16250c3448f0501d7116c5bf40cf99be0ddc84290d70ce2004406782e9034216741eb40cf80ae27248428cdf0ce200441bb90d7138e193410082170bb6033c34d885110662b1434180eb0c3a270a075c68904523dc424b804304ea265a072c1b101ca046a058c0b101d50ff6064807f05f10fde058856087b71d3c1ed83e3141213a432c843e87ab0bac567912d1651034e06980c887130f5418f43838b4e10e21a8c3b111590c0e55e856085e703bc1b442d386ca09da167cc3d05460b4a0b5c317063e0d2400c40058576212c17982cf06ba0d7c579829b06460adc42a86ef10a220cc3c188a3072e05ac0de8d5b065e1a2408c829b1ab60c8c15b864f0426196438b875907060012179c05713920c8c6c789c2816f05c405b42cf8576489442a42c180ae437c4e442bb80ae1a5c4e4427193be003c4e240c1898e476406040eb8996133c1e485fd00d101f62cf80ea80f701f406e850909f6093c424807a849f045c0adc00f0cee25bc4b8815b127201044bc800f12e21d3c2b3881d12ee1ac44478695037a214c42a87ff0dde32242c7852b072a0e5c19086af0c3601dc32a82790c0101de03b90d082f71e9c154817a826f195413b40dd92d601044bc8137127206f434d885110a6215441987ff0dde2bf42a780dd1ee104de03e897709fe045c4b7807b001e25c429a88490e9e3e1c4b5800f12e221243a785fb07be214c3ff8851106625ac4478527093e380457e86550afe061424040dd98ee0e5203ec07d0b2625ca05bc32f0b1d01f60078971008225e444782710d2a212c428884910a6215457788330e9e1ffc377807d0a1213ec49c82f712de045c5bf81bd1ca2159c29c83210b1e116c96e89690d5e019430d81530d06254413f8ed1065d01f602089790d2a21243a78853001e25c44b5859912ea1a8c4b7860909fe24e203dd043008301041dc897a80830aec02082c112f61ac403d89710a2221d43778871106625d432b807d168624e203dc04112ea0b044bd8657026e25cc05b807d019a093c28384cb079201ec4a882f316921a9430d80dc849f04dc05b804100fa0cfc12742c1826e010476142718e6a25ea127c07d0a61010603e804912720ee44bd824f12da09c402088850d9625bc179897d00be25a423c91071da509c6127896d026e01f449c896b04e2166442f424f8772093c4bd42bb8d9625f2127c599019a123209bc3b912f6164c0668137091a25b209bc593004e383c03e893912d604dc293407d849e01f44a8424f8efa02da0adc53712f501f603e869f016e142c0ad886b1c3225d412786cb12fa195c293882d151614442df8056849f25ec39a86ce82b701f44b9815b0c6625ea03ec0b70a1601f4352415b92e6056c12785990be5093e34f897303de1b2c4be80b70a1621f44ba86571692186c1278511271a015a127c65710de21c44048b1717b620cc2d6822b16121a241d88043193d056e1278976816f25b405b896d091a25b42a085d712f502de05f848c80fb0d4431f830300fa1a4417889510d9625f44b9815b016e195c2cc8974816f142c34882f112a21b2c4be897302b602dc4b881ef0d5e0c8415d82cf07fe21ba15dc32105e225440f786cb12fa38b46bb80b507620aec727876f10de288c160415b92ee056c75540b78a16157203ec50b0d9601f4365897d083a1a442c9815b0a4e02dc4164351801e1b3c181c50b099e10c4066407d80fa0f3403742c192e21ac42888e6b0b3225da138c49f0c1220dc345425d84220d8c16940db90aa1bbc4248a0d06ca) (q (ReplayFast.packedGroup 6 0x214c573884b15de06f4002895b0102077c16480b5023616a41dd83b5097e1e9c05385430049020602b8bbd1391002602b89c9000e269c002800901021a4c2a0884b10a221544e588330dde030445186830d160e3c1cb818704fe0d640dd81ab065e08b40f6873a81b70bac1bb8473160a006417140c19146015c4e48007134e0024040869310962bbc42a86ef0daa25c44e680cf138a16a41da885110664bec40b824b01820a9c1548327030e09da060c9cd019e00144ad82eb000e269c02b89c920ca11f44da40818c5a273400389a70012015c4e4869310962154377808104a2150c25684a9095e1a344248a0d0f06044c002895b114603041c89069036a052c0bb83090e46261407a82d512e20ddc1e840c19092283408988a306b20f444b880db0c5e05dc39182b301ea080c16b4081800e015c4e489a70d26215437788490e9e212c54a8009022600144ad89cd114614fc3d3808112e23b7c151862f0a8605dc21a8719018102061758081136a06241e84081819e271402b89c9071e0d6417182e101c208046d185e1159500260028007117e272c4ad832100ae27242d286af02d60c9412c800925b202020b5c0571392272c00283210d5e186c00389a70a7e150c34b884b15de21244518373012605ac1a7814e82d7015c4e486971092212c57788a30b520ed41e9400992b6261412a85a503ae2ca2003c057139200144ad869510962bbc00480d5000e0c84164812183be016e5d985ac800f015c4e4800713961a544258ab50c561aaa004c05713921a5442a86ef12862dfc00389cb00ae272434a88550dde06f404688530ffe2b9c4258aef001200144ad84bd11460c8419d85450d5205dc5de85a90f62077c02d82c90a9a0ef202dc057080e0ec4269925d016a035402d807f128603841d681bd024213e42068b208013169400385a10906271c002895b1396015c4e682bb1096214c5778ab512122b9c2d48f250762261426980d500b6038417b83771b15001e02b89c90b4a2734002895b0d2a214442a88330dde001c4b88009130a015c4e488a301ca250c18d80d505d64862072cf0516fe0c8422d82c681533c1417e8b7e8013033c1a28ea1160a3cc45948d9700da0582003c005000e0a84004898480b702d406a84dc8013256c1a282cb00ae272402d8a60800f015c4e4800512b6228c003861b0c3a271c2d080091dee2612004c61b0d2a212c3d388550dde2124506878315de0d6c63a8905015200242d68267177218b431781bb02960eac18681cd0501002634a8849141a241405480e118ea0d6c42a86ef10a61ffc4258783097a077c0e3816b07320a0400483ab01ca06ec7eb416b80fe0b246d980b28013002439f40e5815212cc21580f109b60c9c1d58277093637fa003c057139200144ad869510961e9c4248a0d10a220cc57784bd11463ca45de85a903be099c003898506b6241416780a905021eb47b580c988ba0ef2003c05713921a544298ae710a2205c41984bd165202d406a8943037a0394987811b015212ec205827704962712002c005138a001c06480571e1a2722064c61d0785028e357832121b5001e00289c50b22270a002c2c11396015c4e48005130a273406485f9000e1a5430e88511386205c50c82010146458c4b840a386ee0ba42cb816b0b2a47ec0838ebd0506322c1299368800f015c4e488a3000e0a7c0b8400780ae272445186951e86193c02981711096214424e849b000e028c40f8833145e33dc11b8335070505c634a864f00a6212c428849d0936207c40b8cf70c022ffc50c83a1087207340cc40c980ae27240028985139a228c4e381710d2a212c4248855141a1bbc064835906ee130c4b8829916d63dbc0cf81e10b26270a0f0caef0b52099c0f0419f8d2a212405487428193273402b89c9000a261416089cb138e05c434a884b15de228c0648ca7033e0ccc19a8bc10c72270c2d485ab055e099c0f0859f013907862d581e90b520a0422e8092833f067c02b89c9000a261434a885110664bec42a86ef10921d3c45181e10d1a0a7414f829912e242140d8854f07ad07860cf805713921a544258aef042607844d3421380ae27246f690db182a270a0cfc05713921a54428883320cd03264e3817100ae272400285a106421a54428883325f62154377885315ce205c4258aef0b26167c4e1809d0b5216ac12583b1033e269c86d84d305320ac40648943037a0e3408d819100ed067e2a1839e82e30b044e68275132e015c4e4869510aa1bbc16f817103130d641c7417185be015c4e4869510aa1bbc4288817138e272c4518bb102e21934336818303120a7414f82991b36173c2e6897104020da43ee89b48313015c4e48005130a272c838845110962bcc45182b5033e06244d3419f84b6212c57988491b32024c0cf81e9068505c64e589c705be2ec42d082130d920b7c02b89c90d2a212c57982b504b628bc0028985139641c422888490e9e271c451854f07fe26d49238dd902e205dc0cf81e905650ffe002898520e2186c451857b0492186474083af0b26269c04e87431386150c25683ab0ad60a02109c057139200144c290710d2a215437788490e9e214440b88331096228c346829d053e0a646cd8971210a153c1ff8e810b26269c4e1842d072e084c202c58d0d110ffe45183d7936a13841cb81b506d1) (ReplayFast.packedGroup 6 0x12c03c8245061e21ea03cc31d0c32414c78a404b8cda3d9a01ec617063a3c5423284d2805f168403e80de8033006403c80f9003100a61dc802a803300a42d0802f003200a42cf86cb06ee06fc2cc8593270e030c0fd8c6d09a6141c0458fa1043a339c1aa402980320ddc017803d009600a408383a91aed00a608c91fb00520ea485a4119863e3af41418c8b07c9012e00c802f0d960ddc56382e305de1a840fd403d80320ddc2ce803d05d2012c65d83a302f2058400b403d80321b2c1bb802f007a3f0c74c82ef01860464636810c82334d340d49084807b07641c48cba80330014017800d025600ac02f801902e200f42cc859b004e05ac81581bf017603840e68df102321abc18e831904ca3d7a08cc171025600ac02f802f007a0064094859b000a1664013800d02d640ac0df889d10ea1bbc2be8321068e310424880b10c3a0462094c12b00560064017803d0b3605c402f80050b32009c006816b205606fc05d80e105f604a42be85070d4200bc2cc800d05c60d6408c861b0d5e0c846a841cd805e133c26980b30a0e3e7c35086af06220b8a0dfc50b06fd05ae0178019007a166c2cc84fd020e293427a90871c0504a64a48663128902663998092807b00bc095802b003205c40b5859f013200f496e86af0bfa020e7cf84d2807b00bc09484fd025600ac00c8171013205ac2cf84030d42142c2be8d19001a41c479380e1005200f42f780830c4a0044269864d088211a424a416b805e017c2d1816b06924dba094c12b005600640b88099005e00140e681bf0afa04a20e6cca3005d0266017805f0a0e07fc0588063013205ac2d14099868e18f41228273050a02620b8c02f1c1e00bc2c8856f025616442c98027001a3464734886f10e22f6c41981cd040205c20c4cf71132905c60158027001a39a44378bdb10ea1bbc4388833039a105c0b882ef1ee20824170899d112e1a241ac8237030105c6341861b1ee21abc6f4893c8033167400680050aaa076c095802b001a075c0b88019031105c643888330b4205c200cc3490622006417441d78b4239a20c4c5a1025600ac0068e6910e221d441986ef02e20c840ee8189063d06e600680271cd244040dc887105b220cc50d41cd8b9e105a0e2c59f2385054e78a8152825714dc0024083800a137c05d89b7124a2652017c4eb06a604ac0e2802700be071c8b286cb134a13ac68f800d0b2200bc35a89ab0106264a0e3c4eb03550716275812b00be00142c98599038e1b2c00684070a66226c4d589a5038a21bc30841c789d607341bb81c703ae00320e6c4eb0d9600340e681d78cae13da0e6c00503f202ec07082e904020b6427b41c789d60944002835906ee003468c86bd10de1f9429991dc838b255c4d489a503de1042095c6cb0256017c2c883050b2e177a095c05f09d600140e681c50a0204ac27585a10b3e4a4c08391c507ea071c042837502ae0e8a0e3c6cb0b0505462cf860d02a20c720e2c1c703890736013853322c90716013805f09d607120e3c599037e1a841f741c5835645920dfc5a10b3e041c8ff91c4835714cc002419f8e8a46ea0ccc1b506d60e420b8c0270a9505ae1d48242825305c434886cb019e146402f859902d6346409486b510de2f6c29c85e71332225c4aa899513360eac2588d490e8a3a6c14f828082e31b2c34880cf0a32017c08c859902d634640b781298cae04a46e6416f996a1ad20b5c59f1aee16842e3411980be0464357834902de06fc0b5416f804e32d208cc02700be046465a816b804e1a44067889d205504666bb8fa1078a22c207ac3971fae0ccc24040d38272263201bc1c5006d033e00689e881831624292409b81a6133a046c6550d0501866fb8ccd0125015e0f78f0d023e0ad40b783aa800f37fc003404f9b360e5c0c381bb065e018201bc4d3009e0f3c2e292a8801319641984007a546024a002c0050d62015c3684005800a256c00389c300120d4c0e280091396015c4e4800512b6001c4e189cd006e033c4e282bb01360d4c2a2854710aa1bbc42887c31146134c1e683c7132e02344a182eb03ee1412046c1bd1bca08c4022808d06be40ec240409b80120d4c4c2800512b6001c4e180c1013500de00489cb000e270c002895b06a616444e282bb10aa1bbc42888170b2a165c4b881c5006e250c7fe898509a603060e285bd243500de02b89c90416174c1ec8081136a00dc4cb850914d502069808b3e8013001c4e1800512b6015c4e48009130a020419080c1000a256c00389c30b2a015c4e48119128606f407a869682970f3c04d41198b2e164428940f590aa1bbc002895b000e270c004898515ea0202060c9711e3e1a5a040c05713921a6c4e680811286212450680c112e2482408c40c188e615d2040c05713921a6c42a86ef10a61ffc4288833037a015c4e488a31e0a2dfc1ac845b0b1e17843444009800a256c00389c3139a015c4e48345035e00241bb8b0501b644b43498095165221440ef8ac5044a0804012c2e90b2a47ea004c00512b6001c4e18057139225c434b8851158a00244a18025068a0b240688574804b077c112820b0231002602b89c9000e270c002895b068a06bc34b88550dde044c0de839506b20c648968c12800f002400383528013015c4e4800912861a6442a86ef1bd22ec400389a700ae272400489430d32))) (q (q (ReplayFast.packedGroup 6 0x1fe01d8fea807300e428380798b420fda01cc0390b4231b42cf807e8073006409c80290d960034057803b1fd6010402f803900f20cf202fc00d003211e46e0805e815f1df407d80af007600343be93ab003204e406389ab0cae0362063c0af0efa12d40d540af80764e1c00c803b018e00343be80bf000a346405740c78032003401d801f0efa02fc0028555015f14cc67789aa807702bc2c8803a8187001400c810f0271012e29a84e2807700ec01480190272030c02581750d9601040068a0110e220cc3418599018d043e29980d9860e264a063c0cd0356004a025c03b005219042cc80cd000a006409c86cb00960032061c599003204e401486cb001a00ec3be8641019a0014025c555009620b454586ba80971a0c7b88014807700a4348803b009502ee30082350bfd00ee01d8029003204e43588361017625042eb8e511a321e6c54580af0d7502ee358803b0052006409c80bb105a2a2c0618593019a009c68c86ba818700ec881877d134a166406c40bba2060624057c599004d00ee01d80af06a600ec05d80af000a006409c80c3127e1b2c321800c818702bc0d540bb8076135c05782510672006409c86cb001a02ec082804081771b2c2cc800d22060bc400c80af000a009c05d80e114b22b1c10b8219070e23b40ce81330b36031a01dc03b015f166407c403b8b321df406180af000a0ce426b8019008203a44a485910cd2006409c82a10c3a009c341803b106102be05780c38b221212057c0051f0e1fac3bf801902722414020404d917216dc79340458032013201ec8ed0ae2011400c81390d22007449e8079019e1b2c0158691003204e403c803d019d01e632b8306803b006409c86911ca22dfc1b083290039011647680190272266c24f8079015e030c4af8571008a251c3fd88311ca206f45bf82310d160d7c1b0891908c209840b982710aa635ca061c01902720c8c5bf83970782251a057c0190f3e1e843b68833082e009c02285931679011658b872b00f2266c476857105da251c25181bd008a0eca03cc69100f208fc06740798082006409c921500f2385c728895f02fa251a03cc01902720a843cd8409151602fc3e5800480bf006409c8041054230aa017c1d502990076025802a8033007401380af0186169400c802f008201e48a680cd00be0014815900109620a6455840af818602bc00e89d9004e04641388eab12be14dc0874119815e030c00e89d9003201041b3880681871a4406180cf022b1b2c03540c3815e0064017801d0d620ee401580cd018613141dc802b00be02bc00c804105321b1a061c02f015e007400c804106ce45144378bdb004e491400c8041005e02bc1b3914510e220cc061801d004e02bc4e78e0f082d030e1dc802b00be02bc00c86c7003a033400284b1005e02bc00c804106ce451443787790d6234643488299191a2dac1078223057900be061801d004e045401580cd000a02bc00c8041005e003462789350f9500be08a802e8187030c00e8115005602bc00c86cb1475045601e801d018623a408a80af0032010400687511475045600e8027018602bc00c8041038e26ac0098ba4821f017c01540c3818613ac1a980c3059a02bc00e802709d6001400c80410a6626ac0938992818713f46e9859709fa030c2f784ce818713f40578a4d09ea123c7078400815f164405780790c36007447486af005502be00e80790b2223a4015801900821b2c0068027019a00142aa86b510ea1bbc1908367071d01f614c842480f3007403c80f9000901e606f800d003a009c2aa816e80d7003c03c403b89621d12017c6cb00550076061803b09ae00bc02f801d09d6001400c80410d5e0c8483886cb08a200341b3806b0d721adc2cc828e80d721d4377886f0ef21db41b385390a66226c4ab826305323dbc08a82b7033204443908e30807700bc00c804100761abc19086cb001a0d9c56b8a5510e9012e36580ce8077007427581b2805f168445a8151117900762d0859f037e00bc01d815d003a055c3368d19001a00642cc864d008204c40db403d801e04aa017c01d005e2fba01dc5a1003a00bc6368bef0b3e02ba00ec02f0b4200f4122859f0b2601f418c801d0ac2132c0588fa119ce00bc2d085990032167c0df803d048a0074058833f0806133c2f785fd0b26132c7d0846900fa185c02582490d9615f40e18495035a00ea00ec5a10b3e06fc03e803d0032166430b804b000a010427e8507003a017c365800d0a5a49cc363886f10e60a643a287ff0962156200ec02f0b42167c03e801d023202ca00ec4fd005e168401e804b000a00642cf81bf048a038408781a90d92003400c804100d6007208cc26d087901f601e83130c1a1abc014404b8492091409690810022122c2cf852e807b00bc2d0803d0b3e02bc18f403d899e134c283859322d900be00c802f062a068c2cf85a1015e164c02584cf09a6141c8b6402f8b42167c01e8359005e185c18e807d01860c842cc801900821b2c838800d08ca06fc8a284d310de02d409d876d0ad901f60178617063a030c83884651aed00be017800500fa037e3658537005501f603e80190336030c06f8011034e2a342fe88bd25ba0c3c30c40df8512365445a8618818700bc03c407d8b320064025837b0cf901e6095802a807b167c00c85a10b2609b405981a7007a) (ReplayFast.packedGroup 6 0x214441986a70aa205d49bc8949188237dc48c816a82eb1a9c30e86230c422514248816b8a7203941b941638a6600a20acc9bb0c3a26da02ec2eb00b9055e2cc8591229902ae0c58e8d0d9240840558010827f187c07c40458a720442021c045015e00a40ac804312b204ae2588f428087010c0ab895507f216742cd812b027d05660578aa50086011401487a7096207944ac4157815e3ddc0ab8961015e222c014869b10a2214c56e88330ffe056457e81b51f7604dc3298f7082b302bc7b585530aae02bc34d88550dde2144419853712ca222c5b781378c4618840dd8f71022204da0abc5990085053634d88530ffe2bf40da802910aa1bbc424874f10a220cc35885fb07be1e247b8844b04fe37f2022c043029a212c2cc8045008617240148591103e2bbc4b080af111625748008695115a16ac428884910a621541d888330e9e1ffc377808d0a6a14e4299895702ae181428e809112aa04cc71985fb12b1055e0e582570222024c13b875704720c040c34045808601142c8895c808b126c057869510a220cc34585a5008616648004043808a010c4ae80af0d2a215437788511066212c57781570d4e222c0148163177a16a434584570b1a0e541cb8b7302b1058e021895d015e1a54428883312be222c316862f02c606ec08881b508ea10120b1c04312ba18bc3168045015e1a5442a86ef02ae1a9c4458029072a0e5c0acc2fd0a720dca048c49f15fa37fc0da816a800f196c32c8475040a1ebc06485a90c5e19fc0034045815e1a5442987ff1092283442888171066212c4af888b00521e9c6b284ab096212e44ab8959008a02441ec816302b205d40b98659104505ce0b983ec82eb12c44ac8f7102de172c0de82d7126e04044a841738f6e1eec193820d03e5056601484b112b2055c255895702b202bc34a88530ffe21540da855702de065c4aa895302e33a0427d8174812300a4258895902ae12ac4ab84b902b2010c4ae80af0d2a214c3ff8851102e20cc42a895f11161734389865902e2255474084fb02e602442ab819712a605d62d090711f5602c2048c95f015e1a5442888170b9a19642e9888b012105ce2e686590ba606d4048417182de06d40dd816b840a0eac3c44097805215a474084fb032602c4364863d0af647542cf8138808b00a4057869510961e9c25889590956255c25c895f1aca214c3ff8851102e222c070816307b217342e987130cb2080404b816b12a201144aa816f8a362bf20b5c2d1141d025e0da81bd011e025a0b1c4f914b62cfc2a78955178624da0aec5390755056602180af18c240047be41578ec600a20a8c84b02f62122071c4b10835010e0218955015e1a6c4288833093e055a021c0af12be222c01481510086038c4ac869b10a2212442a8833158a1d3c3778229045617ec7c382090b961a24341825b030214e40c8832e81c7054405780e30092010c4af8e710402082c4a88101008a13d20a8c15101c702bc34d88550dde214c3ff88490e9e2144562895f111600a40ac89590b0217ec7c3856307d21da42848937037a3c145bf85670a72038c2c78df708b6024429b8fa706e5056601484fb0ed1054601480af02a21a544af88511066205c0ab8497084e0f645ff859312c1055e344859318c105461e68768829b1a5c057405d8b22017209dcfc1051a0f42001c29d000501462cd8050802f146400b41398a321132078c51902c5000e001832a81b703c4179400f801e036a099c39b02b10476175823a8003000408e413195d603ea096c5950b2e041a095d3010e0d003600683fc825300342734127801a14a201ac00d0069046600685b2822b003492e410f801a4562086c00d05ed041600682f881f7003445940f9801a278207bc00d12f1037e00689e681b300344cf40cd801a1452063c00d1379030e0068516817f00344d740af801a258a04cc00d1295025600685f480ff00344ed406b801a274a02fc00d0be101662cc8c0c809b02640a4404587ea064c17440418af61b14661403d90960a643d3403b960a44b404a4005801e3e1c00240398b42167c0ab8bee805700343694027801a2fd200fc00d0da100761c0804a801b0454006401992b226544dd82f5136d0036022801d0efa007401d803d05e238ac01c8019027202fc00280270a8212ac01586cb001a15540828041003e06e4734820110de296474c87e501c20d6407b846c804f00ec05f8005003a0bc401e8e2b0072009c00c813900b2004c365800d0aaa3a9201ec039004e00ec00c8139007a02fc002853306a61b2c06c800c807b1df400e4029801e001200ec01d0d9e01ac00ec6cb003a00e40668005005200ec013800d0aaa030c19f805e803b00e4066803b00321b2c00683570072033400286cb001a1554014803b004e006409c8cfb10de21c443a87e510661bbc01e81890d46007449e4029809a00a470782cc809b00ec02689470076273c01d8039015e2762026c07f000a14cc026407f807203e2026c07f018e037c01c802705da146401d8019001a1554221886f17b6173c2e6820107b2296474c9139034e160c74b810d0099031e01c89ad127e26a4057c0270c3a1a0c617801c80ff010400c813906b6006409c8041054200e450f877b102e009c5f140398076006409c80af007201fc06389ab127e476c8869330818f00ec01c80bf0355)) (q (ReplayFast.packedGroup 6 0x1ac42fc806b01ee1abc30d801b0a121bb426a81df076216c44078aef0eaa1bbc417822516ce1a2c34182070416126c225401b8d5e4b7403180d50dda07f400d88b109a500d6034801f005203dc0a980d3006a055427d807882ab026406384b10252211a01ac02901a603dc1ad8035013206f406c849f01060c841c8879d0f461e0c3ff818081074b7435780d70105054e77b863b021a054a0a0c569111a180c2bd8a6d267101a60af80cf006e00fc07c8155032e03540a08195070a01a20a0c02921a6031c258806b01ee03ec06c849f1f9601fc0ce86550ca6068c1908345001600d4069845106b6067c0a2814104ee493c1ee41a383361aba0d0c0d5008e0e142ce81fc833b12c407d87d7106220bc29c88090fca207c0f380bb01a616ac0ef8046832f057c067802901ee02640cb80c70252042c25887eb108e1cc4069930f068a02d40be4197813206f40af80cf0052065c0ce8321068a002c1c8803501a63a043ce87a301b21e0c3ff849f030106760af80cf00521abc0cc80ff03373e7c20584d2833313ec1fb810d11e1065e0af80cf006e055401480f706b20d6c06983451dee0c5c13280691d02414c20580fe832b0f24266419183a60b920bac0ff0051055e32c8a7c824706542a441098aae09da04fc36305a5008e42a86ef0986027a010c0290d36212c5778021133200542d440218042276445689ce80431a6c42887c3093e103c20a885315ce008c42a86ef0ffe20cc7b883e10f1a196c0488a870b52155c23085391de6008207fc0f9007e01fc04c80d90c9e1f5c4178837103e1ffc1bc8cf680bf1a6c428883300be1e347b8899880bf1a6c4258aef10a61ffc15085a91e86055c0b780148093191c0ba401789f613cc27883f10bde311c7408569002e01ac07c803f00fe193c3418b49174a20bc41c80af01ee207c37780d500160424524809904d239445bf82ff01a5005e623805f09f613cc27883f10bde0f647408569052a005c15680d5001607d44788049004e0b7421780310d920ec432686951096214457788170b5217344e74017988e017c27d84f309e20fc42f78063016a00a40218e77032203fc09181eb002e10bc0e883b1021d064614d8323145d062617380f882eb01a4267817f0d5d05ae2bd84fb23aa1684058413f88ba04ca05fc0bf177a26a209dc281075504ae34986e716a2212c42881f1103e20cc05e40df81a604ac4c1406f850204ea01fc0f90c3600fc035815f019e00a40ba813f01be188c0b5818901b20f340c580f7032214240374191813206f407d86af1c6e0c84063812909621b34570853906ca0d8c197418b879a16542cb84d3001b00349144189827e037c01f806b02be033c0b580f902ea01fc3278029080e0624418882f106e20e43f2881f0ffe1bbc35180c7031606442ca817a8323127c310862301f6186c04c81bd06f2163c29c86070aae154c35780930642081413c8392831705d403f80f9031220c45ed864f17c603da0c4c0f900fe061e3278f708303163c28f830882fb0434162417b97ee47f46b4416b82be05ac067412d825a0ba20bcc321066e1abc06f40eb835e0d1416282c3225a03aa0b5c02902cf14cc05f415f8d62007a09dc6230c42024a08ec5330052007a075c31d1b2a00ba061c3451f062b3c8968f310591029e0d280f0811314245724085837606d42404047868a1bb201fc5a502d500760238031008600a40b581590962007404288511092214c40b874f15ce1ffc7c385fb0046022430e862f0c5a030c0ab89d91292064464483e9007d02262fd8f870f1a27444e789451a92188c31083eb0b09021634d816a803b05ac17586930052212c4288849102e1d3c7c380e1143a0b94171820103260ddc238801d0f1a4d6a00ec74f0bf63e1c3c3855109621874317862d0f4e27644c580a707d2053c29c843b003900c6023861b008604741be813b00560194018864d05163e0c0b58085114e25144c3869b1e0a214442a88330dde03ac344408582ae18740618695115e262c428885510661bbc1cb806788b61a22018c61b0056019409d837d0092017c01486c9010a0ba427684ef0062059c26583a91f42168c03381dd0382057a042c54f027608542d183af075205ac30d869b10a621543ff86ef0d5e186c190800b092211bc0ab8cd080cb0df40428089005219bc2d0859f020e170c17482871f06186409c806501e21abc15f80b2823b011c021802b0c3602ac0b5811d02f21abc190869b10aa1bbc620861d092105e636183d0823b186c055857b005204746b481678a66004a08ec57b0c3602ac08e41578c3a4de208ec6c903260d640b5861b00be012408e8d2307ea089c24a84a12551047600a869b10a220cc061878d1ee1030e30e8f05129102ae2bd80290156167c2d0826d020e02cc22284f90346064c1bb86c3091203c4031824c815702ac33683f30fb902ae2bd86c9032616842cf810709f213cc1fa811d0185011e05580430b32055c0bc8591115e05d40b383590b9200a44e8862f0c5a0564349855110a22b1429c81110dea1674782814d1292011c17586310341059e0c9818b02cd05e630e80430b3202ac0ba83590b223c1402e894482eb03e430e859100d502ae2cc8591015605ae07c861d00d502ae0ab80430b321644055802900ba056434d885315ce008c42a86ef0ffe) (ReplayFast.packedGroup 6 0x2144419884b137605647a186e71aca3ca425c81e90991006600f8005008600a400c80fb01b201ac0638129010e020c03f40878962127c35183e30baa1f8c619853515de196c32c8ed10109020e035859900d30bd407c40478c5a0aaa00cc01f008e0064453899900b226da00cc005003e1a54425804710a61ffc428881710662bbc021802900322cdc0348995137214d457e8ed102ae3dc432d808480d31a54424874f109600a425e84b10bf63e1c29c8e910f4e0a7c02c899b00c7158c1f4813b01d90166014869510a61ffc424874f1f0e17ec428883301c6016200cc005003e1a5442588490e9e011c42987ff10a220cc3c38043005217241d380630b320ddc2ce859b013a0a0c09e8019096217ec7c38e910a4a287402c8d2680c7007c00286951096011c42987ff10a220cc3c38af315de0bec0218029097a04c40348063132a15644b78535093e2bf4768811305320d941b180030a720e2c048809302ee28bc344847b0e660dc4050852480c7172434a88530ffe21243a788511066018a034c1310d2a214c3ff88490e9e21444198029097a01a44ca896f0a6a008c1908f770d5d01a62e4806380523e1c2fd84b1026201644b5805d85323d0a02ccafd029a0f7c3c48185026d011e002801f0d2a2144419884b15de215417d80430052153c2a885570aa6227c4ca89b71da2011c4dc8f710c9a11d49b8865b210a1d6410f8117047a0a646b287a709720dc404781e90e21011e0148551132a127c4db854f00b6045c023835921ae016436440478d2a215437784c3008d016e2cc908500b326ec3268a44808f1a544258aef136e3b4417d8029053216644db889f0d2a2124506884b103e2bbc4dd90f702b23d0c1db82cf097200ca01bc10505c5009e10f81e906e1008627884f307f61674980401b8b72134a00bc0890aba41ca005cdf1001605fc1a38fbf0161002e96e85bb00c602c2002c01b002e0d2c034802101aa434c00f869b10962bbc005831b05d6077c0c880e1000a016c4db40058d3621243a780048017006c00b800b00d20084073801f21a61a6c428881710920d1419080270bf2011c01b896f06b6260a01bc74f0052154401b835b12d61a8c0a6404780364dfc00b403780521544449896912fe0f6c0a6402781ce434c34d884b15de3bf41a08419008e2e0a010c017001601a400d82ad004e007c01480591d0200c401b81e50d2e2144429883315ce00841d884d3016a0afc5da80e1174e020a02cc017001601641e481210036005c013801f00d21a6c4288833055a007478d801b002e1a6c42a86ef15e9016600b8027003e002c03483210036033434d830310aa1bbc24885a1055a007402e40558932154c2c74037869a0d142d0859f04da041c02c80b2804f005c1a2801b06423bf45cd821a802f021c00b801b0d5e4b746f6861b01ae007c01382c903be3cc434d8ea11096214442a8aef10661bbc2438bbd128a03944c34035931203944a34027806a005e0138037002e035407382470d5d005e01b801705920a5c3574017803e00dc01386af00aa005c0cc40558d5e186c01b801b08161a6c428883300aa1e3434140558c36006c00f8037015601e4205869b10962bbc5de88511066121c42a86ef10921d3c0138407019e07b402a40cf929203944c5405595de16a4243881f005212f429a853900aa1ecc74f83bd26e60e6c2fd40ab8c3602d401b801b021a1a6c4298ae7263224045de40a792924c3c4dd4087a59e009a02cc0a701e213e4043805881071a2c24f893c80bf023c63d40278106007c357861b004e02ac00d869b10a2079441986831ed61d92013c01f0d5e00dc014801b004e033c8698127076222c408783a5077e03740cd805e824f186c34d8849141a214441984d308161e2488a411593321c7457e40cf8d5e02ae7cf811480bb2d44023c3b10229009e01b86af008e434c086802711e21592023c6af0c3600dc00d869b10a2205c02e80470342077c5de8ed480bb1a6c4298ae710962bbc30d805d016a4c6460a811480bb0334267401b803601740558321068a002c03486ad019e0f24090c59f04da134a073c0d50329033e03580fb01b2033c014849f01ce031c09484b10b3201fc1f186a30cf2175429c8c330fce09f40da865910660a42073c59900c9033e06980cf06c2039c0638b0310ea1bbc5df809906360354581886f1012048403540e7819e434c2cf826d09a6026471d8bbf024e353a055c05d006e039a032c0650155039e35792dd0c7a035c7e882c880d3052c005405d807e03e400d806901aa1c3c716800b018e065406c8fcb00ba01fa034c03f01f203ec04c81bd00d2054c19083450016034c0af8e81019e031c0948029006e01ac29c83cb16fe05543d0879b02ea097c197814501ce1c320a9c069013206f401f80f9003603ec00f8029006e1abc0358017018e04a403c80d30a720f2c0a980b502aa05d4728879f0f421cac12f811b01ce0cba0bac35f08b60cbc5bf825f0f410556343858e82a71abc1c286470792134a03cc3551d420ddc65d828719a5005e740856909f6191c0c984cf07ee0994135801703b61b04149857a80d3036404c801b003e00dc035817503ca04a44924035a5ba035c0be401b80d200dc00f803501aa38b4063801b0016065406c802909a616641d8807f0d463874611401b81aa)))) (q (q (ReplayFast.packedGroup 6 0x1fc06c849f01f600140218029013200dc0de80f7005a2014406880f14a61ffc37781570a72163c29a855701e900b607b806b00fe011c7688bf10c3600b47bc87fa805b06f424f80fb0a720154088801902f2027c108884e8043002c06c801f00d600140348042803314e42c781110211002e00f8001001600560b88e8120e213ec0a080488017005400f80050d2a002c42a86ef10a61ffc42888330002010c01489991ee21e340168019006e25ca00ac00b000a000400f8043005200840168015002f05ec1d68bf6802b1a544258aef166e12f400b8014805b13fc2d0809a802f1a544258aef166e215437788530ffe214440b883315ba3b44023802d1ee2055c32d864f012202144bb8557002d00b601689d88043007c002869510962bbc0058b370002010c01484bd004200dc00a801f000a00040108033006f0ddc01b40338d2a214c3ff885110662b7424f80330a9e3f148424037838a00da010c01f000a1a544258aef00162cdc42a86ef10a61ffc00084d7008600a4010896b127a266c02885570aa6017a010c69510962bbc59b885300520084304893880431a544258aef1da2214c3ff8851102e0a6401081570172011c042816f1e85008634a88550dde214c3ff8261128e155c2a981bd1fae14d429c8d72802b267400a812b1335002e002801f0d2a215437788530ffe212450688510f86212c5798001008600a40f2800b12e640344cc849f003213fc010854f15fa133c26580b507620ae451784150716088464640199332229c38e811500aa155c29a80178a7203d2005c01f000207942cc8005003e010c34a8add000212f40058017053238b405a811e802f25ac42f8fba801704c434a884b05f600a40058019133a005c456401980520bec098800b0d2a214c3ff8849141a21444198add0066006449c8f43037a05ba019cc1d005b18747dd4019893e153c00c8fc50d9100661ac86030e162daa005c6951096207c5778299053a0a7c4b5897710be011c7688033115900060058129003e031c0358019000a010c014803900fe00f4000802d0fc6346c070804501ee0ddc04585a11ee9011625887e309c20fa42b18d1b0eee03ec20384bd089e097408580db013e02640f487af0a12157406487a50d5d00b6002801f00860064203800b018e00e401e806b00fe04a407d802915de2bcc02280f706ee16842cf907b013a078c04c804d005a07a40b64045800a010c5778ed1000200a425880fb00ee17ec61987eb0cb619643bf8f5d04ee14d40224077800a010c5778ed101f600a41f58077013214246b8407789622e7c07485350a721fac049877f06d9000601484b101f6101c14c829d053e03dc1bb85a120f6078c04c81bd009a20144078aef0e9e1bbc41784e11a36158c5cb83e925f60002026c1bd097a01341f485fb0fd61bbc5cb8bf0809b0a04193804d0ff61f945ed8d1b0ace038423a8f22809b1eb406485391bee11fa01ec06b01f201fc3278eaa807301ac0028043074e166407c80390052031c2588e65008500e607c829901ee16742cd8377050647ec174820103de33c4735400b8032101c00f82fb000a010c01484bd0d2e212c01c800b136e013401e4051837a09bc2c7404d8d2e212c5778ed1113e101c01484bd00a225bc1bb85a120f6078c4a085390a6a05dc39187b100ee1e9c6b2804d06e101de0de869710a62b9c4258787097a1a3402d83b11d3e134c29280b5014a046a02dc69710aa1bbc54382af072d014634b884b15de3b443c382990f4e359429a85390a42148c0bb804b0f6201360f480c9150d00f64db8aef1da2227c40f89bb21ee0564373845d007a07a414f80338a7200ca01ec9b7113e2bbc4dd90f7002f1e9c3738d65019212e40f48102800f1a5c424874f09c20fa442a86ef10a61ffc4258aef000e048c2fb400b800a007c0218019007200a434b88490e9e3e1c07084b109c2214440b884b00a2002c4e7856307d2005c01e837705d2168483d820103c61e9c2e78945053a196c000403d896200f44b94017939e1e343d385cf201a080462b400b803e0144002869710962bbc59b8043003200e401488490e9e3e1c25884e10f0e101c17d84bd1d22016c00583770b42167c83d809d03c6005c2b183e901da0a040ae40178962138469389470a723b4429285670a6a0132005c02909621e9c021829900f6133c00b800a80b7007c01484b1000a010c34b884b1d222bbc59b88490e9e3e1c07084bd0f4e0a6414f805b06ee0ba40ed85a307320a043d680c902ba16a202dc97710be04ac4ba4051800a1a5c424874f003e00a4258803909c2010c00c8f8701c228344258787080e0bec2e483a70b322874028853900ee3a4402d407789621e1c4b9900d1eba03bc37b8d651a4e0acc292873702910146014869710921d3c7c38a1d01c212c4270884b0f0e101c748805100b717240148377192a166c141809d027a349c2924051805212c47a1869710920a640ad897700f60d440284039800a006400f80430052153c2a885570aa6227c2038029097a016c4dc805f12de0ddc8428077007219b203bc9b7113e26ec0ac812a80bf1a5c428881710960a646b28f43097205cc02f405b936e1a5c4258aef1da2227c42a86ef10a220cc17d80290d6216644dd8159010602344b78077015a016a041c299136e227c34b8849141a) (q (ReplayFast.packedGroup 6 0x1bbc42580290022002c4c08539003a166403286ad117a1e9c23980a9127d0076008800b0002260400f80050d262124014814f0e9e214440b884b113626942a885fb1f0e16644d5841b14ca0fa43d380ed055204ea00dc32501250046008801f000a00a4000853312da260415084770b3226aa008c01f00520004006811d000225b4000801f000a1a4c424874f0d620044223801a80230d140028001003e1a4c42a86ef10a2205c419889b00da19b4020903d0d9200441ac84710b3226ac05c822f08cd006e77b861b068a4b74000801f005226942a88b9f127e034459481df017d001600f8001000a002c014800d055a058c00e80290d6226b44c086931096207c00d844703ca14849b0401b8d26212c5778b8302861a4c424874f10a220cc44d80290a7214d40a8864f135607944d285fb0f1204ca005c01f00020d141bb800f0185001600f80290002003400f80290a66000434988550dde21243a78851102e20cc4258aef113626b4009896d0dce2e0c0a1808d03be00144c0835b0016119a002cef7068a0b0c59483b10002004c4d6801f0052324c00291f5025e458c3458f6b1356125c24e92430266117c21340178002059a006c5331351002e314850e801304c44454005a58244b475840018016000400285930b2201fc01f80f91dc620c45ed9163031603da002c0010b26002c06c801f00520014057803f01f20034069802100fe193c3eb882f0f06207c02485390011003600f8029001603e401f80d90002008403f8fcb01fe031c27f8124801700042c98001001638dc0008005003e00a4021800d001616441e686971096214442a8af31066205c3778a31002e0a6c19182b7016a13442848c411aca00d43278a191e8608dc0e784b90071005e4c4898b1306037c32785391dc60a7414f8d4900dd002e0008593001a001400f80430052000425e80210d2a212c42888330016008c14d8323145e02d400d801712d60d6c01b401b8052165c00d8595020e02cc0b0915b01e1005e191829b145e1a54425878300922bcc51888550dde214441980171ee2193c23a8b7f12ee343438b8146802f005c4ba4023931225fc0c3898a80171a544258af3146200a408c829b001612c43d3400b932a26e434a88511066002c7b8864f1375005e1ad8022801b00042c9803d002e00042c883cd000a007c02186af0146375426983490532142403d8fbf125a003201ec001003e005c3568e370d2e21444248853102e2b9c2c883cd1baa134c28480b500f2093c053916301e626e200bc0010b260004002801f0086008400b869710962bcc3579071079e0254119401785f63ddc30d88971336267434b876500a6212c428849d103e20cc40b8237002e2862010c5910001005e30d8aa30c02059475987570125005614e82da801303ec01f80f90c9e02ea000c009008a0084002801f00860004069832300d600a4023803d002a1e7402780170099013e2d084fb012e09047f0866c809b2dfc04c4049828a490201ec07f06460a6c07d80c709621e9c3a0879d1026288c6d0803d0a723b4419780490c5a0eac088820508ea4aba024c7a700e9011e004806b000a007c02180010312034a022c009000a007c021800101a616640c4806a807b0d741c740218012001400f80430002034c00a879d06461b5407b4015800a007c02180090002034c07e806a80130004002801f008600a400a8021130e273c14d86951096214442a8af30f06359441988170dde2d646d083230536229c82e8d9b097200f41b88039043e096c004403d8392148c1854039864e013a01bc29b0f061e9c2918bd680670a6c1b883810eb6063c0bb4021800a007c34a884b15de2cdc0108005003e00a40218001002a00e434a884b15de2cdc42987ff10921d3c42888171066262476880330d2a212c5778ed113122cdc42987ff10a2205c3d384b1130600f40f4820d02d213ec01b403d8d2a212c3d384b91aca2bbc5798b370502015a019c029097a0a7414f859f007a00cc4bf802d9ee2196c016403d930617ec7c385390d46018a01cc0430d2a212c5798a31007200860218323053600a425e8af30f4e3c645ac82b7097212dc0f48371065a1c6c01086950646214c42a87ff0dde36841c8835d043e154c05b4039805212f44c589890d2a212c4288aef103e20cc7ee898b021e187432787d7017900de016897e806700a474084fb0ad2168409c80b10c7a05ac8ea84f320360042016c49f008e055c016402183761b7a00ac5990029006624f81bd1fae015400c4015800a000400f8043002a0794010898706820c8c77e402386461a5c29a80228043010c01484bd0d2e31bc7a184b70972212c5798a3110aa1bbc42987ff10a220cc013898b12ee10641918020804f12dc25c86e7028622b430e81e9011a0dc4140821f0f5a155c04880c88043130c1c6807c802b0004002801f008600a400a8697109226dc4c384b1258d00560028001003e010c01480150d2e212c5798a3110aa1bbc4c192bf13762d646d083230f4e04d40a18026802b0014000801f00861a5c424874f005217ec2a8884b15e628c42e484bd00b2005443c898a802b22b40a1813e801700a42a880588003007c0008015003e000401085a10b32002c27f8d5f006612941d2857909b100ce1d48080805b021400c400b803e000401085990016) (ReplayFast.packedGroup 4 0x16c6fb81b101260c841408391073a063200ac84b1d2214d442a86ef10a2205c425878701260444399828108ea05242e785cd07ce0e8410280c104f60e52003caef13523b444d5889b005215442fd8539000e0fa46c88177002a1e9a009c9a9113626b4009812a8013047400089a9000200142cc89ad17561b9a001c005003e000434b88550dde214c3ff884b0f0e2bcc5778009008600a400d84ab12da26a429c8017096e12ac28d85230a424a8c0258177000607a43d880190189006e014853312da0174021401783e20ccc5fd4011a0ba2602002c005001f007c006c0170051001600285930d26007c014853310aa1bbc42888171066003400d8005001e0044000889b135a26ac4c08c05143208047e0893f23d2019c782401b803e00a42998697003e00140008029134a1544006800f130200444d589ad11361ac4223884b10a2212442987a7102e1d3c3ff853905520a9c2fd83e9050243841b481b51c0a37dc00d400f803e00041a28377001e3a84582803b01d60f540178287004900462c88004801b00142c9801f005214cc0028001135a25b434b8851102e1644005d1631355001600f80290002003400f80290a660014008801f055a1ac4000800b088e16642d0803100ca167c5de86ad117a032c523400b8002007c002869310aa))) (q (q (ReplayFast.packedGroup 3 0x20cc425878315e6000c00f804300521ac444d89a91356001c3468447097212dc78c8027135a005429c8012802b226c01481830aae06d4024866d00c226040d882a50501004e000801f0052226c00280430d62111c01389ad15e61a3478c84b70f06004c4c08b5903d214d401940138002007c44d8005002a04440094007803e00a429c8001003e001402180030012001c34b401588a23644838864d0361004e1bb84750b9e08047e182e900230404082400790962144419881710921d3c42987ff135200a4577889b13563b440168007134a004c42a86ef0f0e3a4400887a720ba0a7c00a818300e201cc2ab81b50cda) (ReplayFast.packedGroup 2 0xc8c0e78038801b007c00183770259002e00380010d2e214440b800312da002c1b74009803e1a5c424874f10a2205c00380290a66000c00089ab06de007c0028043053200044b6829b13020ddc0148a1904023f0c17480e11f0e00444d240078b22000e00f800d023a000400280090d2e214c3ff8851102e)) (q (ReplayFast.packedGroup 1 0x1a5c425800910aa1bbc42888171066001c001800b0b2600044d5800515e6007c02191e300521ac460289ad0b9e08dc3d38d650402111c25c800d1302) (ReplayFast.packedGroup 0 0x56003c00f80290a66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h105 h113 h120 h122 h123 h125 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,Z898,Z1795,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z309 71),Z3900,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1132 u24 24),(R u7 Z1978 7),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z510,Z3980,Z510,Z510⟩,Z1433,Z2257,Z3378⟩,⟨⟨(R Z682 u110 110),Z4079,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1581 u96 96),(R Z2431 u112 112),Z3589⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3805,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u20 Z954 20),Z1839,(R u56 Z2756 56)⟩,⟨⟨(R u1 Z373 1),Z3920,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),Z2038,(R u128 Z3097 128)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4002,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1481,(R u46 Z2281 46),Z3424⟩,⟨⟨(R u71 Z723 71),Z4111,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1653 1),(R u121 (R u113 Z2532 113) 121),Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,Z1881,Z2797⟩,⟨⟨Z442,Z3940,Z442,Z442⟩,Z1312,(R u46 Z2124 46),(R u128 Z3245 128)⟩,⟨⟨Z590,Z4022,Z590,Z590⟩,Z1512,(R u48 (R u46 Z2341 46) 48),Z3479⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4131,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1721,Z2580,Z3654⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3876,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1089 70),(R u46 (R u6 Z1925 6) 46),Z2817⟩,⟨⟨Z474,Z3960,Z474,Z474⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨⟨(R Z628 u69 69),Z4058,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1538 32),(R u48 Z2392 48),Z3528⟩,⟨⟨(R u20 Z847 20),Z4159,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1752,(R u113 Z2633 113),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z905 20),Z1800,Z2729⟩,⟨⟨(R u71 Z313 71),Z3904,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u71 Z1997 71),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z519,Z3986,Z519,Z519⟩,(R Z1451 u61 61),Z2264,Z3385⟩,⟨⟨(R u7 Z695 7),Z4084,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1585 u96 96),(R u48 (R u46 Z2439 46) 48),Z3598⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3823,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R (R (R u20 Z976 20) u24 24) u28 28) u52 52),Z1848,Z2760⟩,⟨⟨(R u1 Z383 1),Z3926,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1235 57),(R u57 Z2067 57),(R u46 Z3178 46)⟩,⟨⟨Z560,Z4006,Z560,Z560⟩,(R u32 Z1485 32),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3433⟩,⟨⟨(R u71 Z730 71),Z4116,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u113 (R u65 Z1676 65) 113),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3625⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3858,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1045,Z1892,(R Z2803 u120 120)⟩,⟨⟨Z451,Z3944,Z451,Z451⟩,(R (R Z1320 u89 89) u122 122),Z2158,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z601 u5 5),Z4027,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1517,(R u46 Z2346 46),Z3501⟩,⟨⟨(R u1 Z798 1),Z4137,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1730,Z2594,Z3661⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3880,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2832⟩,⟨⟨Z484,Z3966,Z484,Z484⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4063,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u32 Z1543 32),Z2399,Z3563⟩,⟨⟨Z854,Z4166,Z854,Z854⟩,Z1760,Z2675,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,Z916,(R (R Z1823 u44 44) u52 52),(R u113 Z2738 113)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3910,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z3052⟩,⟨⟨Z526,Z3992,Z526,Z526⟩,Z1457,(R Z2271 u112 112),Z3405⟩,⟨⟨(R u7 Z703 7),Z4089,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u121 (R u113 Z2516 113) 121),Z3606⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,Z1011,Z1852,(R u56 Z2768 56)⟩,⟨⟨(R u65 Z405 65),Z3930,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1277,(R u57 Z2076 57),Z3211⟩,⟨⟨Z569,Z4012,Z569,Z569⟩,Z1490,(R (R Z2328 u105 105) u125 125),Z3439⟩,⟨⟨(R u32 Z745 32),Z4121,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1693,(R (R Z2567 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3862,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1055 u69 69),Z1905,(R u56 Z2808 56)⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,Z1339,(R (R Z2167 u105 105) u122 122),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z612,Z4048,Z612,Z612⟩,(R Z1529 u96 96),(R u48 Z2383 48),Z3512⟩,⟨⟨(R Z814 u49 49),Z4148,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1742,(R (R Z2617 u49 49) u52 52),Z3699⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3884,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),Z1958,Z2849⟩,⟨⟨Z493,Z3970,Z493,Z493⟩,Z1417,(R (R Z2217 u105 105) u123 123),Z3341⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4068,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1560,Z2420,Z3569⟩,⟨Z863,Z1774,(R (R Z2695 u84 84) u120 120),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,Z942,Z1828,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3916,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1220 57),(R u48 Z2016 48),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z532,Z3996,Z532,Z532⟩,(R (R Z1477 u89 89) u125 125),Z2276,Z3415⟩,⟨⟨(R u71 Z714 71),Z4106,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1640,(R u121 (R u113 Z2525 113) 121),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3832,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),(R Z1874 u5 5),Z2784⟩,⟨⟨Z431,Z3936,Z431,Z431⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2083 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z578,Z4017,Z578,Z578⟩,(R u32 Z1496 32),(R u48 (R u46 Z2333 46) 48),Z3446⟩,⟨⟨(R u48 Z752 48),Z4126,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1707,(R u113 Z2573 113),Z3645⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3868,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1074 6),(R u46 (R u6 Z1920 6) 46),(R u56 Z2812 56)⟩,⟨⟨Z468,Z3956,Z468,Z468⟩,(R (R Z1347 u28 28) u59 59),Z2181,Z3319⟩,⟨⟨Z619,Z4053,Z619,Z619⟩,Z1534,(R u48 Z2387 48),Z3519⟩,⟨⟨(R u65 Z830 65),Z4153,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1746,(R u113 Z2624 113),Z3710⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3896,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1124 7),(R u7 Z1973 7),(R Z2855 u120 120)⟩,⟨⟨Z503,Z3976,Z503,Z503⟩,(R (R Z1427 u84 84) u96 96),(R (R Z2222 u105 105) u123 123),Z3372⟩,⟨⟨(R u70 Z667 70),Z4074,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1575,Z2425,Z3575⟩,⟨Z889,Z1780,Z2700,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z900 20),Z1796,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3901,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),(R u71 Z1988 71),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z512,Z3983,Z512,Z512⟩,Z1439,Z2258,Z3380⟩,⟨⟨Z686,Z4080,Z686,Z686⟩,(R Z1582 u96 96),(R Z2432 u112 112),Z3591⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3806,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R u20 Z972 20) u24 24) u28 28),Z1841,(R u56 Z2757 56)⟩,⟨⟨(R u1 Z377 1),Z3921,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1231 57),(R (R Z2061 u112 112) u120 120),Z3098⟩,⟨⟨Z555,Z4003,Z555,Z555⟩,(R u32 Z1482 32),(R u46 Z2283 46),Z3425⟩,⟨⟨(R u71 Z726 71),Z4112,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1661 u49 49),(R u113 Z2537 113),Z3618⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,Z1035,Z1883,(R Z2800 u120 120)⟩,⟨⟨Z443,Z3941,Z443,Z443⟩,(R (R Z1317 u89 89) u122 122),Z2126,(R u128 Z3246 128)⟩,⟨⟨Z592,Z4023,Z592,Z592⟩,Z1513,(R u48 (R u46 Z2342 46) 48),Z3483⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4133,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1722,Z2583,Z3656⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3877,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),(R u70 Z1935 70),Z2819⟩,⟨⟨Z478,Z3961,Z478,Z478⟩,(R (R Z1371 u89 89) u123 123),(R Z2192 u44 44),Z3327⟩,⟨⟨(R Z630 u69 69),Z4060,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1539 32),Z2393,Z3531⟩,⟨⟨(R u20 Z849 20),Z4160,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1754,(R u113 Z2636 113),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z907 20),Z1803,(R u113 Z2732 113)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3907,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R u71 Z1999 71),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z521,Z3987,Z521,Z521⟩,(R Z1453 u61 61),Z2265,Z3386⟩,⟨⟨(R u7 Z697 7),Z4085,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1590 32),(R u48 Z2444 48),Z3599⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3825,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52),Z1849,(R u56 Z2764 56)⟩,⟨⟨Z391,Z3927,Z391,Z391⟩,Z1237,(R u57 Z2070 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z561,Z4009,Z561,Z561⟩,Z1486,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3434⟩,⟨⟨(R u71 Z732 71),Z4117,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1679 65),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3629⟩⟩,⟨⟨⟨Z189,Z3859,Z189,Z189⟩,Z1048,Z1895,(R Z2805 u120 120)⟩,⟨⟨Z453,Z3947,Z453,Z453⟩,Z1322,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u128 Z3291 128)⟩,⟨⟨(R Z602 u5 5),Z4029,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1525,(R u46 Z2348 46),Z3508⟩,⟨⟨(R u1 Z800 1),Z4138,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1731,Z2613,Z3663⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3881,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1099 70),(R u70 Z1947 70),Z2843⟩,⟨⟨Z486,Z3967,Z486,Z486⟩,Z1404,Z2201,Z3335⟩,⟨⟨(R u6 Z644 6),Z4065,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1544 32),Z2401,Z3564⟩,⟨⟨(R u20 Z856 20),Z4167,(R u20 Z856 20),(R u20 Z856 20)⟩,Z1763,Z2681,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R (R Z1824 u44 44) u52 52),(R u113 Z2739 113)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3911,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u71 Z2004 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z527,Z3993,Z527,Z527⟩,Z1462,(R Z2272 u112 112),Z3410⟩,⟨⟨(R u7 Z704 7),Z4102,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R u32 (R Z1611 u24 24) 32) u64 64),(R u121 (R u113 Z2519 113) 121),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1013,Z1860,Z2770⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3933,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1286,(R u57 Z2078 57),Z3231⟩,⟨⟨Z574,Z4013,Z574,Z574⟩,(R u32 Z1492 32),(R u48 (R u46 Z2330 46) 48),Z3441⟩,⟨⟨(R u48 Z746 48),Z4122,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1696,(R u113 Z2568 113),Z3641⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3863,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1056 u69 69),(R u6 Z1912 6),(R u56 Z2809 56)⟩,⟨⟨Z460,Z3951,Z460,Z460⟩,(R (R Z1344 u28 28) u59 59),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z613,Z4049,Z613,Z613⟩,(R Z1530 u96 96),(R u48 Z2384 48),Z3514⟩,⟨⟨(R u65 Z821 65),Z4150,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1743,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3706⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3885,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1105,(R u7 Z1965 7),Z2850⟩,⟨⟨Z495,Z3973,Z495,Z495⟩,(R (R Z1422 u84 84) u96 96),(R (R Z2219 u105 105) u123 123),Z3351⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4070,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1571,Z2421,Z3570⟩,⟨Z870,Z1775,(R (R Z2696 u84 84) u120 120),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z945 u84 84),Z1833,Z2753⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3917,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1223 57),(R u56 (R u48 Z2019 48) 56),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3997,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1478 u125 125),(R u46 Z2277 46),Z3417⟩,⟨⟨(R u71 Z717 71),Z4107,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1644 1),(R u121 (R u113 Z2528 113) 121),Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),(R Z1875 u5 5),Z2787⟩,⟨⟨Z433,Z3937,Z433,Z433⟩,(R (R Z1295 u28 28) u58 58),Z2086,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,(R u32 Z1497 32),(R u46 Z2335 46),Z3460⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4127,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1710,(R u113 Z2574 113),Z3651⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3873,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1076 6),(R u6 Z1921 6),(R u56 Z2813 56)⟩,⟨⟨Z469,Z3957,Z469,Z469⟩,Z1353,Z2183,Z3320⟩,⟨⟨Z622,Z4054,Z622,Z622⟩,(R u32 Z1535 32),(R u48 Z2388 48),Z3521⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4155,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1748,Z2627,Z3712⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3897,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1127 7),(R u7 Z1974 7),(R Z2856 u120 120)⟩,⟨⟨Z504,Z3977,Z504,Z504⟩,Z1428,Z2251,Z3373⟩,⟨⟨(R u70 Z670 70),Z4075,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1576,Z2427,Z3577⟩,⟨(R Z892 u84 84),Z1786,Z2703,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u20 Z902 20),Z1798,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u71 Z311 71),Z3902,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R u71 Z1991 71),(R u56 (R (R Z2882 u24 24) u52 52) 56)⟩,⟨⟨Z513,Z3984,Z513,Z513⟩,Z1449,Z2259,Z3382⟩,⟨⟨(R u7 Z691 7),Z4081,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1583 u96 96),(R Z2433 u112 112),Z3593⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3816,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R (R (R u20 Z973 20) u24 24) u28 28) u52 52),Z1846,Z2758⟩,⟨⟨(R u1 Z379 1),Z3922,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1232 57),(R (R Z2062 u112 112) u120 120),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z556,Z4004,Z556,Z556⟩,(R u32 Z1483 32),(R Z2302 u61 61),Z3427⟩,⟨⟨(R u71 Z727 71),Z4113,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1670 65),Z2541,Z3619⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3841,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1039,Z1886,(R Z2801 u120 120)⟩,⟨⟨Z446,Z3942,Z446,Z446⟩,(R (R Z1318 u89 89) u122 122),(R u46 Z2135 46),(R u128 Z3247 128)⟩,⟨⟨Z596,Z4025,Z596,Z596⟩,Z1514,(R u48 (R u46 Z2343 46) 48),Z3486⟩,⟨⟨Z792,Z4134,Z792,Z792⟩,Z1724,Z2586,Z3658⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3878,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),(R u70 Z1938 70),Z2823⟩,⟨⟨Z480,Z3962,Z480,Z480⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨⟨Z633,Z4061,Z633,Z633⟩,(R u32 Z1540 32),Z2394,Z3539⟩,⟨⟨Z850,Z4161,Z850,Z850⟩,Z1757,Z2639,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,Z911,Z1812,(R u113 Z2733 113)⟩,⟨⟨Z315,Z3908,Z315,Z315⟩,(R u71 Z1153 71),(R u71 Z2000 71),(R u57 Z2928 57)⟩,⟨⟨Z522,Z3988,Z522,Z522⟩,(R Z1454 u61 61),Z2269,Z3388⟩,⟨⟨(R u7 Z700 7),Z4087,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 (R (R Z1608 u24 24) u28 28) 32),(R u48 (R u46 Z2450 46) 48),Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3826,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,Z1850,(R u56 Z2765 56)⟩,⟨⟨(R u65 Z396 65),Z3928,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1269,(R u57 Z2072 57),(R u128 Z3199 128)⟩,⟨⟨Z563,Z4010,Z563,Z563⟩,Z1487,(R (R Z2326 u110 110) u125 125),Z3436⟩,⟨⟨Z735,Z4118,Z735,Z735⟩,(R u113 (R u65 Z1682 65) 113),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3860,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1051 u69 69),(R Z1900 u69 69),Z2806⟩,⟨⟨Z454,Z3948,Z454,Z454⟩,Z1333,(R (R Z2165 u105 105) u110 110),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R Z604 u5 5),Z4030,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1526,(R u46 Z2354 46),Z3509⟩,⟨⟨(R u1 Z804 1),Z4139,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1733,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3882,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1100 70),(R u70 Z1950 70),Z2846⟩,⟨⟨Z487,Z3968,Z487,Z487⟩,Z1405,Z2203,Z3337⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4066,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1547,Z2408,Z3566⟩,⟨(R u20 Z858 20),Z1768,Z2687,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,Z935,(R (R Z1825 u44 44) u52 52),Z2742⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3912,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),Z2005,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z528,Z3994,Z528,Z528⟩,Z1468,(R Z2274 u112 112),Z3412⟩,⟨⟨(R u7 Z706 7),Z4103,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R u32 (R (R Z1612 u24 24) u28 28) 32) u64 64),(R u121 (R u113 Z2522 113) 121),Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,Z1866,Z2771⟩,⟨⟨Z421,Z3934,Z421,Z421⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z575,Z4014,Z575,Z575⟩,(R u32 Z1493 32),(R u48 (R u46 Z2331 46) 48),Z3443⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4123,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1701,(R u113 Z2570 113),Z3642⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3864,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1057,(R u6 Z1915 6),(R u56 Z2810 56)⟩,⟨⟨Z463,Z3952,Z463,Z463⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2169 u110 110) u122 122),Z3317⟩,⟨⟨Z616,Z4051,Z616,Z616⟩,(R Z1531 u96 96),(R u48 Z2385 48),Z3515⟩,⟨⟨(R u65 Z824 65),Z4151,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1744,(R (R Z2619 u52 52) u59 59),Z3707⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3886,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1110,(R u7 Z1968 7),(R Z2853 u120 120)⟩,⟨⟨Z496,Z3974,Z496,Z496⟩,(R (R Z1423 u84 84) u96 96),(R (R Z2220 u105 105) u123 123),Z3352⟩,⟨⟨(R u70 Z661 70),Z4071,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1572,Z2422,Z3572⟩,⟨Z876,Z1777,(R (R Z2698 u84 84) u120 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z947 u84 84),Z1835,(R u56 Z2754 56)⟩,⟨⟨Z368,Z3918,Z368,Z368⟩,(R u57 Z1225 57),(R u56 (R u48 Z2025 48) 56),(R u128 Z3095 128)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3998,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1479 u89 89) u125 125),(R u46 Z2278 46),Z3420⟩,⟨⟨(R u71 Z720 71),Z4108,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u1 Z1647 1),(R u121 (R u113 Z2529 113) 121),Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1028 u5 5),(R Z1876 u5 5),Z2788⟩,⟨⟨Z437,Z3938,Z437,Z437⟩,Z1306,Z2117,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z580,Z4020,Z580,Z580⟩,Z1499,(R u46 Z2337 46),Z3463⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4129,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1715,(R u113 Z2577 113),Z3652⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3874,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1077 6),(R u46 (R u6 Z1923 6) 46),(R u56 Z2814 56)⟩,⟨⟨Z472,Z3958,Z472,Z472⟩,Z1354,Z2185,Z3321⟩,⟨⟨Z625,Z4056,Z625,Z625⟩,(R u32 Z1536 32),(R u48 Z2389 48),Z3522⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4156,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1749,Z2630,Z3713⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3898,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1129 7),(R u7 Z1976 7),(R Z2857 u120 120)⟩,⟨⟨Z506,Z3978,Z506,Z506⟩,Z1429,Z2252,Z3375⟩,⟨⟨(R u70 Z673 70),Z4076,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1578,(R Z2429 u112 112),Z3578⟩,⟨(R Z894 u84 84),Z1789,Z2704,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z903 20),Z1799,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 Z312 71),Z3903,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u71 Z1993 71),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,⟨⟨Z516,Z3985,Z516,Z516⟩,(R Z1450 u61 61),Z2263,Z3384⟩,⟨⟨(R u7 Z694 7),Z4083,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1584 u96 96),(R u48 (R u46 Z2437 46) 48),Z3596⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R (R u20 Z975 20) u28 28) u52 52),Z1847,Z2759⟩,⟨⟨(R u1 Z382 1),Z3925,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1234 57),(R (R Z2063 u112 112) u120 120),Z3158⟩,⟨⟨Z557,Z4005,Z557,Z557⟩,(R u32 Z1484 32),Z2317,Z3432⟩,⟨⟨(R u71 Z729 71),Z4114,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1673 65),Z2560,Z3620⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,Z1041,Z1889,(R Z2802 u120 120)⟩,⟨⟨Z450,Z3943,Z450,Z450⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2141 u44 44) u58 58),Z3257⟩,⟨⟨Z599,Z4026,Z599,Z599⟩,Z1516,(R u48 (R u46 Z2345 46) 48),Z3488⟩,⟨⟨(R u1 Z795 1),Z4135,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1727,(R Z2593 u122 122),Z3660⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3879,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),(R u70 Z1941 70),Z2824⟩,⟨⟨Z481,Z3965,Z481,Z481⟩,(R Z1373 u123 123),(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨⟨(R u6 Z638 6),Z4062,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1541 32),Z2395,Z3553⟩,⟨⟨Z852,Z4165,Z852,Z852⟩,Z1758,(R Z2645 u123 123),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,Z913,(R (R Z1820 u44 44) u52 52),Z2736⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3909,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1155 71),(R u71 Z2002 71),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z525,Z3991,Z525,Z525⟩,Z1456,(R Z2270 u112 112),Z3390⟩,⟨⟨(R u7 Z701 7),Z4088,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R u32 (R (R Z1609 u24 24) u28 28) 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3603⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3827,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1009,Z1851,(R u56 Z2766 56)⟩,⟨⟨(R u65 Z399 65),Z3929,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1274,(R u57 Z2074 57),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z567,Z4011,Z567,Z567⟩,Z1488,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3437⟩,⟨⟨Z739,Z4120,Z739,Z739⟩,(R u113 (R u65 Z1685 65) 113),(R (R Z2566 u49 49) u58 58),Z3633⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3861,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1053 u69 69),(R Z1901 u69 69),(R u56 Z2807 56)⟩,⟨⟨Z457,Z3949,Z457,Z457⟩,Z1336,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z610,Z4031,Z610,Z610⟩,(R Z1528 u96 96),Z2382,Z3510⟩,⟨⟨(R u1 Z806 1),Z4147,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1736,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3883,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1102 70),(R Z1952 u110 110),Z2847⟩,⟨⟨Z490,Z3969,Z490,Z490⟩,Z1411,Z2214,Z3339⟩,⟨⟨(R u6 Z650 6),Z4067,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1553,Z2419,Z3568⟩,⟨(R u20 Z860 20),Z1769,(R Z2694 u120 120),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,Z939,Z1827,(R u113 Z2745 113)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3915,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),Z2011,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z529,Z3995,Z529,Z529⟩,(R (R Z1476 u89 89) u125 125),(R Z2275 u112 112),Z3413⟩,⟨⟨Z709,Z4104,Z709,Z709⟩,(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64),(R u121 (R u113 Z2523 113) 121),Z3612⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3831,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,Z1869,Z2778⟩,⟨⟨Z424,Z3935,Z424,Z424⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2081 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z577,Z4016,Z577,Z577⟩,(R u32 Z1494 32),(R u48 (R u46 Z2332 46) 48),Z3445⟩,⟨⟨(R u32 Z751 32),Z4125,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1705,(R u113 Z2571 113),Z3644⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3866,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1063 6),(R u6 Z1918 6),(R u56 Z2811 56)⟩,⟨⟨Z466,Z3955,Z466,Z466⟩,(R (R Z1346 u28 28) u59 59),Z2170,Z3318⟩,⟨⟨Z618,Z4052,Z618,Z618⟩,(R Z1533 u96 96),(R u48 Z2386 48),Z3517⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4152,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1745,(R u113 Z2623 113),Z3708⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3895,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1122 7),(R u7 Z1971 7),(R Z2854 u120 120)⟩,⟨⟨Z500,Z3975,Z500,Z500⟩,(R (R Z1426 u84 84) u96 96),(R Z2221 u123 123),Z3353⟩,⟨⟨(R u70 Z664 70),Z4072,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1573,Z2424,Z3574⟩,⟨Z880,Z1778,(R (R Z2699 u84 84) u120 120),Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3803,Z35,Z35⟩,(R Z948 u84 84),Z1837,(R u56 Z2755 56)⟩,⟨⟨(R u1 Z370 1),Z3919,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),(R u56 (R u48 Z2028 48) 56),(R u128 Z3096 128)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4001,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1480 u89 89) u125 125),(R u46 Z2280 46),Z3422⟩,⟨⟨(R u71 Z721 71),Z4110,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1649 1),(R u121 (R u113 Z2531 113) 121),Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,Z1880,Z2796⟩,⟨⟨Z440,Z3939,Z440,Z440⟩,Z1307,(R u46 Z2122 46),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z583,Z4021,Z583,Z583⟩,Z1506,(R u48 (R u46 Z2340 46) 48),Z3467⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4130,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1716,Z2579,Z3653⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3875,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1079 u24 24),(R u6 Z1924 6),(R u56 Z2815 56)⟩,⟨⟨Z473,Z3959,Z473,Z473⟩,Z1356,Z2188,Z3322⟩,⟨⟨(R Z627 u69 69),Z4057,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1537 32),(R u48 Z2390 48),Z3524⟩,⟨⟨Z845,Z4157,Z845,Z845⟩,Z1751,(R u113 Z2632 113),Z3715⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3899,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),(R u7 Z1977 7),(R u56 Z2862 56)⟩,⟨⟨Z507,Z3979,Z507,Z507⟩,Z1430,Z2253,Z3376⟩,⟨⟨(R u70 Z676 70),Z4078,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1579,(R Z2430 u112 112),Z3579⟩,⟨(R Z895 u84 84),Z1794,(R (R Z2721 u49 49) u61 61),Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
