import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2472338 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224653501) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 14227767301) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 123709890978005)) (node (node (lf 253969) (lf 3408153) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 15033573472) (lf 1400875) (lf 1400875)) (lf 116561454579844) (lf 6913040483)) (node (node (lf 7822230220957885309060) (lf 3359043) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688745) (lf 15704342600) (lf 62125695688745) (lf 62125695688745)) (lf 1695823) (lf 13355929156955920744490)) (node (node (lf 6241394717) (lf 3539303) (lf 6241394717) (lf 6241394717)) (lf 104465551376534) (lf 990910679573102740) (lf 132507192090831))) (node (node (node (lf 1335443) (lf 141304224751841) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 4228341807) (lf 9298167940976811344076)) (node (node (lf 1187857) (lf 3326241) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 10201137176) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120437257) (lf 59930162520133)) (node (node (lf 31338296188949) (lf 3162443) (lf 31338296188949) (lf 31338296188949)) (node (lf 3959840803) (lf 131956025983066) (lf 3959840803) (lf 3959840803)) (lf 16040714443) (lf 1941613)) (node (node (lf 1302559) (lf 3408241) (lf 1302559) (lf 1302559)) (lf 12416524441) (lf 136904298930389) (lf 1657386792662171696))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 11745435815) (lf 14228185172) (lf 11745435815) (lf 11745435815)) (lf 1441185969377509408) (lf 123710025195679)) (node (node (lf 5570256915) (lf 3244331) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 11275108392) (lf 15906218155) (lf 15906218155)) (lf 120410282221763) (lf 128108608643239)) (node (node (lf 7969822190145161576584) (lf 3359067) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834773) (lf 136354877866086) (lf 33538661834773) (lf 33538661834773)) (lf 132505178595533) (lf 68726792429613)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 12765570287405265141786) (lf 9445818464107209818288))) (node (node (node (lf 368645) (lf 3162383) (lf 368645) (lf 368645)) (node (lf 10920724719606218145800) (lf 16912539772) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1613893) (lf 123710025212121)) (node (node (lf 46732801155093) (lf 3359035) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 138550545711156) (lf 4228243495) (lf 4228243495)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 3473761) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 46734814781461) (lf 62129856929895)) (node (node (lf 725166411895472272) (lf 1089543) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107771) (lf 51133398294605) (lf 141303956185273)))) (node (node (node (node (lf 286727) (lf 140754468831420) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 15033171973) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 121510733455565)) (node (node (lf 647199) (lf 3522841) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 15436226662) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 7181492323)) (node (node (lf 1252017190627065862) (lf 3227973) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 7583703085) (lf 119860995244116) (lf 7583703085) (lf 7583703085)) (lf 5302214727) (lf 130307900334283)) (node (node (lf 85837127663781805736280084) (lf 3457387) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8120639541) (lf 14966907031) (lf 131407411994831))) (node (node (node (lf 1089541) (lf 141304157634784) (lf 1089541) (lf 1089541)) (node (lf 810740302977712260) (lf 1187975) (lf 810740302977712260) (lf 810740302977712260)) (lf 105015844126878) (lf 9298154428528259072156)) (node (node (lf 663569) (lf 3309861) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 10201366552) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154248) (lf 1603340847750594628)) (node (node (lf 10330428900450345598984) (lf 3178833) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550840499) (lf 126458870415456) (lf 12550840499) (lf 12550840499)) (lf 8781650092566125297862) (lf 62129722712109)) (node (node (lf 6375612447) (lf 3506545) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 1117015867454554264) (lf 141303419363561))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 15033491552) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 14967070879)) (node (node (lf 12013707411) (lf 3211569) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 136350717116456) (lf 12684992677) (lf 12684992677)) (lf 129206509461699) (lf 131407143526599)) (node (node (lf 50029725442067) (lf 3539291) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363464596172608782372) (lf 138554169589866) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1080978823360118928) (lf 132507057873101)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 122610245001371) (lf 811059))) (node (node (node (lf 630829) (lf 3293455) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 11275477032) (lf 101716705222823) (lf 101716705222823)) (lf 46734412128323) (lf 141302345490593)) (node (node (lf 83418980840616371454885892) (lf 3506491) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (lf 7315628109) (lf 136355080093864)) (node (node (lf 120409073868947) (lf 3309923) (lf 120409073868947) (lf 120409073868947)) (lf 12416606359) (lf 1531270608053633044) (lf 62129856897103)) (node (node (lf 2617548835) (lf 1089553) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 68725718605853) (lf 140754200363192)))) (node (node (node (node (lf 548899) (lf 7449862207) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 15435874309) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 139103053766813)) (node (node (lf 1695889) (lf 3277083) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 16107315312) (lf 129204361732267) (lf 129204361732267)) (lf 13893165251) (lf 7181459491)) (node (node (lf 10671562903) (lf 3227975) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849705) (lf 128657088397396) (lf 132503030849705) (lf 132503030849705)) (lf 7449731143) (lf 131407411962027)) (node (node (lf 14832345243) (lf 3244397) (lf 14832345243) (lf 14832345243)) (lf 3825541145) (lf 122060287819926) (lf 1080995317913600174))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 11275395112) (lf 56627600613411) (lf 56627600613411)) (lf 4228325425) (lf 53332690034719)) (node (node (lf 1712273) (lf 3309863) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 136349643374616) (lf 4094042157) (lf 4094042157)) (lf 50033081278531) (lf 1603340847750348836)) (node (node (lf 119307280507029) (lf 3227987) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466531) (lf 138553498501216) (lf 1466531) (lf 1466531)) (lf 62128917192783) (lf 68726792478797)) (node (node (lf 4228112407) (lf 3424627) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 51133398278219) (lf 132507057856721))) (node (node (node (lf 79791760533807327459983364) (lf 3211529) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (lf 97322144410151951708749891) (lf 53332690051105)) (node (node (lf 1220629) (lf 3309875) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 1053955576194228418) (lf 1071984270166999238)) (node (node (lf 10404224882845128286226) (lf 3342685) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 5704933443) (lf 139104396091597)) (node (node (lf 53328528793625) (lf 3416479) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844221082) (lf 999920078253801626) (lf 1851570))) (node (node (node (lf 1679505) (lf 3195157) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 12483436602) (lf 128105521160357) (lf 128105521160357)) (lf 55530505183301) (lf 141302345441489)) (node (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (lf 15906480331) (lf 61030211084331)) (node (node (lf 981886983818403986) (lf 3457381) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819259559) (lf 121510599237781) (lf 7449960551)) (node (node (lf 2886000675) (lf 11274616837) (lf 2886000675) (lf 2886000675)) (lf 8389107765) (lf 68725987057741) (lf 2072701)))) (node (node (node (node (lf 1597573) (lf 7382745150) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 16107044869) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 139103322218701)) (node (node (lf 1433759) (lf 3522845) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 16912621692) (lf 102816082649251) (lf 102816082649251)) (lf 1035941177349128326) (lf 15504007331)) (node (node (lf 1302679) (lf 3424585) (lf 1302679) (lf 1302679)) (node (lf 1466419) (lf 123159932829786) (lf 1466419) (lf 1466419)) (lf 14966989007) (lf 1071986469458690218)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (lf 11511308765289616048152) (lf 14564368537) (lf 62129856946257))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 10847144907794593103878) (lf 12483354682) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 11806195463340117327904) (lf 6376087583)) (node (node (lf 3422724115) (lf 3506473) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 11274879016) (lf 7315365933) (lf 7315365933)) (lf 12175328513094859710530) (lf 1612345298024710182)) (node (node (lf 6789122479188201341064) (lf 3424597) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 16643981412) (lf 1482805) (lf 1482805)) (lf 62128917192777) (lf 62129722662957)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 141303419117745))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 16107233392) (lf 26940786647049) (lf 26940786647049)) (lf 13624729795) (lf 1585320401457348640)) (node (node (lf 46731190509587) (lf 3473717) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (lf 5167996997) (lf 1071983720075411622)) (node (node (lf 102815008792731) (lf 3342687) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 12470404363979179180050) (lf 1080994218401956012)) (node (node (lf 6509830173) (lf 3539325) (lf 6509830173) (lf 6509830173)) (lf 1548349) (lf 53332555817045) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3211543) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 14228267092) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926681079912863791333380) (lf 9445746397716005126304)) (node (node (lf 117110136348821) (lf 3473729) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 14630469704) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 61030076801067)) (node (node (lf 4093878299) (lf 3408231) (lf 4093878299) (lf 4093878299)) (lf 104465954128038) (lf 990910679573102740) (lf 7449927759)) (node (node (lf 87650737709102135901454371) (lf 12482723845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 105180088500219139439820828) (lf 208915598639164))))) (node (node (node (node (node (lf 286725) (lf 141304224522429) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 14228168788) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 123709890977997)) (node (node (lf 385041) (lf 3424537) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 819217) (lf 58827831877675) (lf 58827831877675)) (lf 954875284410613892) (lf 7181475939)) (node (node (lf 1237015) (lf 3490115) (lf 1237015) (lf 1237015)) (node (lf 7583703087) (lf 16107044936) (lf 7583703087) (lf 7583703087)) (lf 5436465223) (lf 13355938164155175485482)) (node (node (lf 4093878293) (lf 3359083) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 14967054535) (lf 132507192090799))) (node (node (node (lf 1597587) (lf 141304224686305) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 16912523388) (lf 99517413499043) (lf 99517413499043)) (lf 4228341791) (lf 8265136760400524181660)) (node (node (lf 139273) (lf 3359011) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 116558433779736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154308) (lf 59930162520101)) (node (node (lf 84626873552489231146975240) (lf 3195211) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959840787) (lf 136354072559706) (lf 3959840787) (lf 3959840787)) (lf 14966972615) (lf 62129722712165)) (node (node (lf 2214846491) (lf 3441009) (lf 2214846491) (lf 2214846491)) (lf 16711622825) (lf 123709622493337) (lf 13577312605488510795824))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 14630469639) (lf 127005338443943) (lf 127005338443943)) (lf 1441184869865881632) (lf 15101321423)) (node (node (lf 82814444134824463330082835) (lf 3260715) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 126455112319016) (lf 11879686309) (lf 11879686309)) (lf 129206375243971) (lf 131407277777095)) (node (node (lf 7969822190145161560200) (lf 3391835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 138553901154406) (lf 29140480991253) (lf 29140480991253)) (lf 132506252353743) (lf 110016382146554406048989228)) (node (node (lf 14966579355) (lf 3473785) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 122610379350219) (lf 9445818464106941382832))) (node (node (node (lf 630789) (lf 3211535) (lf 630789) (lf 630789)) (node (lf 10920724719606218129416) (lf 10200743953) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 42336097181763) (lf 141302345490653)) (node (node (lf 46732801187861) (lf 3391803) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 12482838586) (lf 7449468967) (lf 7449468967)) (lf 7315529805) (lf 136355549880550)) (node (node (lf 102815008776339) (lf 3490145) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 51132995510293) (lf 7584211051)) (node (node (lf 1008894837821505680) (lf 1106053) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 33539064504365) (lf 68725718605909) (lf 141303956054201)))) (node (node (node (node (lf 548871) (lf 140754468700348) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 15033475168) (lf 1351717) (lf 1351717)) (lf 851282596235411612) (lf 139103053766869)) (node (node (lf 9961593105864873607174) (lf 3162395) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 15704342545) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630151028807) (lf 6913024067)) (node (node (lf 10268893331) (lf 3342661) (lf 10268893331) (lf 10268893331)) (node (lf 7583703081) (lf 123159530176596) (lf 7583703081) (lf 7583703081)) (lf 6375989323) (lf 130307900334251)) (node (node (lf 10805813403) (lf 3539307) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 14899937478) (lf 131407411994799))) (node (node (node (lf 73733) (lf 141304157569248) (lf 73733) (lf 73733)) (node (lf 810742502000967812) (lf 10200743943) (lf 810742502000967812) (lf 810742502000967812)) (lf 4228358201) (lf 9298167940976408625308)) (node (node (lf 1187977) (lf 3162407) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 126454038577176) (lf 4094009387) (lf 4094009387)) (lf 1477224663142137864) (lf 1603340847750594596)) (node (node (lf 10330428900450345582600) (lf 3211601) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12148170915) (lf 128657893703776) (lf 12148170915) (lf 12148170915)) (lf 1712209) (lf 68726792478821)) (node (node (lf 2080595991) (lf 3539313) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 1794139) (lf 132507192074449))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 819207) (lf 15503515811) (lf 15503515811)) (lf 6644342851) (lf 1008928926708908190)) (node (node (lf 10403111059) (lf 3309873) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 138549740404776) (lf 15906218149) (lf 15906218149)) (lf 129207314800843) (lf 131407143526567)) (node (node (lf 50031738724379) (lf 3178845) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 136355548954736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1080987069898670224) (lf 132507057873069)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 122060556427466) (lf 679987))) (node (node (node (lf 9887797121271134814212) (lf 3326223) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 12080021521) (lf 128105521160359) (lf 128105521160359)) (lf 55530505150531) (lf 123709890961617)) (node (node (lf 99516071190675) (lf 3522875) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 12483067962) (lf 12819243183) (lf 12819243183)) (lf 14027432139) (lf 136355549880488)) (node (node (lf 837756402579759250) (lf 3375461) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819308711) (lf 12544200348022960848916) (lf 62129856897071)) (node (node (lf 2885984291) (lf 1187973) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 53332555767885) (lf 140754200232120)))) (node (node (node (node (lf 9518817198302440767492) (lf 901214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 15436128358) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 123709890928845)) (node (node (lf 1302663) (lf 3391773) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 16643981329) (lf 102815948431523) (lf 102815948431523)) (lf 127007486173379) (lf 106993846205060452603936802)) (node (node (lf 1253527) (lf 3342663) (lf 1253527) (lf 1253527)) (node (lf 132503030833321) (lf 131955623329876) (lf 132503030833321) (lf 132503030833321)) (lf 7449862223) (lf 131407411765419)) (node (node (lf 10805813397) (lf 3309933) (lf 10805813397) (lf 10805813397)) (lf 8120639529) (lf 14899789974) (lf 1080995317645164718))) (node (node (node (lf 1122437) (lf 3195139) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 12080021511) (lf 56628003282983) (lf 56628003282983)) (lf 4228325409) (lf 6510338127)) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 138548666662936) (lf 7315267629) (lf 7315267629)) (lf 58829979639883) (lf 1892455)) (node (node (lf 119307280507017) (lf 3277139) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466515) (lf 15435874404) (lf 1466515) (lf 1466515)) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 6375596055) (lf 3473779) (lf 6375596055) (lf 6375596055)) (lf 34638710399019) (lf 51133398278171) (lf 141303419347121))) (node (node (node (lf 79791760605864921497911300) (lf 3227913) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 15704342535) (lf 26940786663461) (lf 26940786663461)) (lf 13356277955) (lf 53332689952801)) (node (node (lf 15944596496403) (lf 3375413) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288719403) (lf 119858847760436) (lf 3288719403) (lf 3288719403)) (lf 1053962173398221003) (lf 1071984270166999206)) (node (node (lf 10404368998033204142098) (lf 3244383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447603) (lf 5704933395) (lf 139104396091565)) (node (node (lf 6509830175) (lf 3441021) (lf 6509830175) (lf 6509830175)) (lf 855787295844155546) (lf 120960977551514) (lf 2039929))) (node (node (node (lf 1286277) (lf 3227925) (lf 1286277) (lf 1286277)) (node (lf 128104447385737) (lf 589841) (lf 128104447385737) (lf 128104447385737)) (lf 55531042054213) (lf 9445746397716005191888)) (node (node (lf 99516339658901) (lf 3375425) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 14027432133) (lf 59930565173323)) (node (node (lf 1286173) (lf 3506533) (lf 1286173) (lf 1286173)) (lf 12819259543) (lf 119311307415701) (lf 61030076833871)) (node (node (lf 3422871587) (lf 11275378728) (lf 3422871587) (lf 3422871587)) (lf 8389107757) (lf 68725987057693) (lf 68726792364093)))) (node (node (node (node (lf 1204359) (lf 7382745150) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 16107217008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 516155) (lf 139103322218653)) (node (node (lf 1695903) (lf 3178785) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 92369177608216) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453701) (lf 15772442819)) (node (node (lf 1253401) (lf 3457353) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 14630551642) (lf 3959857203) (lf 3959857203)) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 3309935) (lf 14832345237) (lf 14832345237)) (lf 12416622761) (lf 16711950553) (lf 62129856946225))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 589831) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010416) (lf 12913153249393756454942)) (node (node (lf 5570207763) (lf 3522857) (lf 5570207763) (lf 5570207763)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (lf 12175328519692063703115) (lf 1612349146650951718)) (node (node (lf 7969714099905612644488) (lf 3473749) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638579237) (lf 16912449636) (lf 31339638579237) (lf 31339638579237)) (lf 101553310987325458780586000) (lf 68727060930637)) (node (node (lf 12819112095) (lf 3375481) (lf 12819112095) (lf 12819112095)) (lf 11584834534455803985946) (lf 12765570287955625000986) (lf 9445818464107210014928))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 10920724719606218145828) (lf 16643981319) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 15235342531) (lf 12986944728738600452128)) (node (node (lf 46732801122323) (lf 3506485) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 128654940913716) (lf 3154468903) (lf 3154468903)) (lf 6241755211) (lf 136905372803303)) (node (node (lf 120407194837147) (lf 3375457) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 1744981) (lf 1135037413930401964)) (node (node (lf 6509830169) (lf 3383707) (lf 6509830169) (lf 6509830169)) (lf 4094124085) (lf 53332555817037) (lf 25233924152))) (node (node (node (lf 1679517) (lf 3227927) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 14630469649) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926681115943859833552900) (lf 9445746397715736690848)) (node (node (lf 6641530511650192507012) (lf 3506497) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 15033172040) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 6241361947) (lf 3424615) (lf 6241361947) (lf 6241361947)) (lf 104465954128022) (lf 120960776315028) (lf 7449927727)) (node (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (lf 95509714816837451367415836) (lf 105181121531399715726917660) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548869) (lf 139104127525053) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 14630469637) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 139103322218715)) (node (node (lf 647185) (lf 3473689) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 1187940) (lf 58827831894059) (lf 58827831894059)) (lf 116561924366468) (lf 6778806339)) (node (node (lf 1252013892092182534) (lf 3178821) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 3288703017) (lf 16643981384) (lf 3288703017) (lf 3288703017)) (lf 6376005711) (lf 131407546245323)) (node (node (lf 6241361941) (lf 3391851) (lf 6241361941) (lf 6241361941)) (lf 3825639465) (lf 14967054487) (lf 132507192058063))) (node (node (node (lf 1597603) (lf 141303956250849) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 1187847) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 9298167940976811344028)) (node (node (lf 270353) (lf 3178789) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 119856968712216) (lf 1417261) (lf 1417261)) (lf 12101424440460528091144) (lf 55531981545509)) (node (node (lf 10330428900450345598996) (lf 3293515) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11289668610479358230546) (lf 138553095848026) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 16040714439) (lf 68727060930667)) (node (node (lf 2214846487) (lf 3457393) (lf 2214846487) (lf 2214846487)) (lf 16711622809) (lf 136903762026649) (lf 1657386792661942320))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 15503532199) (lf 14630838362) (lf 15503532199) (lf 15503532199)) (lf 1597507) (lf 15101321375)) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 128654135607336) (lf 12685025453) (lf 12685025453)) (lf 129207314784459) (lf 131407277777063)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 131957099724906) (lf 31339638464533) (lf 31339638464533)) (lf 132506252353741) (lf 110016824881924623630434348)) (node (node (lf 12819095703) (lf 3506553) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 122610379350171) (lf 9445818463007429755056))) (node (node (node (lf 368669) (lf 3244303) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 10201735192) (lf 97318121824421) (lf 97318121824421)) (lf 46734143692867) (lf 123710025179345)) (node (node (lf 83417800140907063963435012) (lf 3440955) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (lf 6241755205) (lf 1117024664621465768)) (node (node (lf 120407194820755) (lf 3514795) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 1531274456545771588) (lf 62129856929871)) (node (node (lf 1008894837821472912) (lf 139269) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 33539064504349) (lf 51133398294557) (lf 136904835801273)))) (node (node (node (node (lf 286739) (lf 139104060407996) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 819205) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913260) (lf 121510733455517)) (node (node (lf 1302673) (lf 3195163) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 15704662122) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12027628456416746422278) (lf 6913024035)) (node (node (lf 10268893331) (lf 3162439) (lf 10268893331) (lf 10268893331)) (node (lf 91882494582086001678942224) (lf 14227898452) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7449731147) (lf 130307900137643)) (node (node (lf 10537361557) (lf 3178861) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 14899937430) (lf 1080995317913796814))) (node (node (node (lf 172037) (lf 141303889133792) (lf 172037) (lf 172037)) (node (lf 810742502202318980) (lf 10201653272) (lf 810742502202318980) (lf 810742502202318980)) (lf 4228358193) (lf 1826911)) (node (node (lf 1319057) (lf 3211559) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 128653061865496) (lf 7315234859) (lf 7315234859)) (lf 1663051) (lf 1603336999258325028)) (node (node (lf 88520954929301) (lf 3342673) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170899) (lf 131956428636256) (lf 12148170899) (lf 12148170899)) (lf 53331750412361) (lf 59930565189709)) (node (node (lf 4228112411) (lf 3359091) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 52233044189259) (lf 141303419363505))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503581351) (lf 1106020) (lf 15503581351) (lf 15503581351)) (lf 5033746499) (lf 1843297)) (node (node (lf 12013756563) (lf 3195187) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 129207314768067) (lf 127008828350631)) (node (node (lf 50031738740763) (lf 3195229) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 138554572243056) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1080987069898653840) (lf 139104127639757)) (node (node (lf 1318945) (lf 3375485) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 999920078253801626) (lf 203416228479026))) (node (node (node (lf 1286289) (lf 3522835) (lf 1286289) (lf 1286289)) (node (lf 128104447402121) (lf 12080783412) (lf 128104447402121) (lf 128104447402121)) (lf 55531042021443) (lf 141302345474265)) (node (node (lf 117108257235091) (lf 3178813) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 13758980293) (lf 1925227)) (node (node (lf 981871590655615122) (lf 3391845) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819308695) (lf 1531274456545656852) (lf 7584211023)) (node (node (lf 3422855203) (lf 10200743941) (lf 3422855203) (lf 3422855203)) (lf 4094074925) (lf 68725987057749) (lf 136904768684216)))) (node (node (node (node (lf 1204357) (lf 901182) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 15704342533) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 139103322218709)) (node (node (lf 1433735) (lf 3440925) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 16644186232) (lf 129204227498147) (lf 129204227498147)) (lf 15503777987) (lf 15772475619)) (node (node (lf 10671546515) (lf 3375433) (lf 10671546515) (lf 10671546515)) (node (lf 797232803100295312) (lf 136353669906516) (lf 797232803100295312) (lf 797232803100295312)) (lf 14027448523) (lf 129207851638955)) (node (node (lf 12684894365) (lf 3342701) (lf 12684894365) (lf 12684894365)) (lf 8120639513) (lf 15101272277) (lf 1076488969238724782))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 12080701492) (lf 56628003266595) (lf 56628003266595)) (lf 4228259873) (lf 6510338079)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 98967321215016) (lf 4094009381) (lf 4094009381)) (lf 58829979607107) (lf 1612349146651181126)) (node (node (lf 101715631349909) (lf 3375445) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824099) (lf 15704342628) (lf 12550824099) (lf 12550824099)) (lf 62127843418185) (lf 68727060930661)) (node (node (lf 6375858207) (lf 3506547) (lf 6375858207) (lf 6375858207)) (lf 34638576115755) (lf 52232909905995) (lf 141303419314385))) (node (node (node (lf 684626317392527492) (lf 3178765) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339370061863) (lf 15704580202) (lf 31339370061863) (lf 31339370061863)) (lf 13624713411) (lf 53332555735073)) (node (node (lf 29138736029715) (lf 3391797) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 123157382692916) (lf 3288719399) (lf 3288719399)) (lf 1679437) (lf 1044962122311188646)) (node (node (lf 10404369013426501156891) (lf 3277151) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103915996995749) (lf 6107586627) (lf 1135039063399416012)) (node (node (lf 2214830105) (lf 3473789) (lf 2214830105) (lf 2214830105)) (lf 846779546229620890) (lf 122060489179290) (lf 3080313))) (node (node (node (lf 1417349) (lf 3277077) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 1187912) (lf 128105521225897) (lf 128105521225897)) (lf 55531042086981) (lf 8302034753247350751392)) (node (node (lf 117108525703317) (lf 3408193) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 14832771277) (lf 59930565173291)) (node (node (lf 2214830107) (lf 3539301) (lf 2214830107) (lf 2214830107)) (lf 12013854871) (lf 121510330671253) (lf 7449960527)) (node (node (lf 3422904355) (lf 12080021509) (lf 3422904355) (lf 3422904355)) (lf 8389107741) (lf 68725718556749) (lf 208915598770268)))) (node (node (node (node (lf 1335431) (lf 7382745150) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 16643981317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 516143) (lf 139103053717709)) (node (node (lf 1695919) (lf 3211553) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 98966247473176) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 15772442787)) (node (node (lf 31338296188951) (lf 3490121) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187619) (lf 126458467762266) (lf 3557187619) (lf 3557187619)) (lf 13893198023) (lf 1062978719843958954)) (node (node (lf 14832607389) (lf 3342703) (lf 14832607389) (lf 14832607389)) (lf 12416622745) (lf 15101272217) (lf 62129856716849))) (node (node (node (lf 73735) (lf 3293443) (lf 73735) (lf 73735)) (node (lf 11342766243) (lf 1105992) (lf 11342766243) (lf 11342766243)) (lf 1441185969646010400) (lf 15101321435)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 119858042454056) (lf 11611234469) (lf 11611234469)) (lf 120410416455883) (lf 13208364209366475784230)) (node (node (lf 7969822190145161576596) (lf 3490133) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638579221) (lf 128658296356966) (lf 31339638579221) (lf 31339638579221)) (lf 101553901283135817486237712) (lf 68727060930605)) (node (node (lf 14966595743) (lf 3408249) (lf 14966595743) (lf 14966595743)) (lf 11584825526706189451290) (lf 12765570287955624935450) (lf 9445818464107210014896))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 10920688686960707141640) (lf 16644104312) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15235375299) (lf 1585320401457250336)) (node (node (lf 29139004497941) (lf 3522869) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 131953475846196) (lf 4228243499) (lf 4228243499)) (lf 7315497035) (lf 132506789404841)) (node (node (lf 102814874558611) (lf 3408225) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 51132995625029) (lf 1135039063399170220)) (node (node (lf 87046200935750735069642768) (lf 57349) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094124077) (lf 68725987057755) (lf 25233924152))) (node (node (node (lf 1679533) (lf 3277079) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 14630920282) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747289283) (lf 9445746396616225063072)) (node (node (lf 7822122132367603810436) (lf 3522881) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 819272) (lf 1450033) (lf 1450033)) (lf 15906611405) (lf 13355938164705535475754)) (node (node (lf 2214830101) (lf 3457383) (lf 2214830101) (lf 2214830101)) (lf 101167016493206) (lf 118761551593620) (lf 110620845065368920025317422)) (node (node (lf 11476967587) (lf 589829) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 105181121517887267174711324) (lf 1711436585126035516))))) (node (node (node (node (node (lf 155655) (lf 140754468831452) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 14630821978) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 123709890977949)) (node (node (lf 385055) (lf 3490073) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 15435874321) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 6778806307)) (node (node (lf 1252017190694215686) (lf 3195205) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 62125695672361) (lf 16912449608) (lf 62125695672361) (lf 62125695672361)) (lf 7449747535) (lf 131407546245291)) (node (node (lf 6241624093) (lf 3441003) (lf 6241624093) (lf 6241624093)) (lf 3825639449) (lf 14564253847) (lf 132507192058031))) (node (node (node (lf 873787397950718084) (lf 141304157634800) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 774711505958748292) (lf 1105937) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819325087) (lf 9298167940976811278492)) (node (node (lf 401425) (lf 3227941) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 123155503644696) (lf 3288703019) (lf 3288703019)) (lf 1477220814650114056) (lf 59930162274341)) (node (node (lf 10330428896601853558792) (lf 3342667) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482931) (lf 15033204832) (lf 1482931) (lf 1482931)) (lf 16040845519) (lf 62129722712141)) (node (node (lf 4228128799) (lf 3482023) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 136904298930329) (lf 1657386792527724592))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 15033171975) (lf 11745419427) (lf 11745419427)) (lf 4765294659) (lf 14967070927)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 131952670539816) (lf 15906250925) (lf 15906250925)) (lf 120410416439491) (lf 128108608413863)) (node (node (lf 32437539397651) (lf 3490139) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661720085) (lf 136355146301546) (lf 33538661720085) (lf 33538661720085)) (lf 1008921229322190992) (lf 139104396091627)) (node (node (lf 14966579351) (lf 3539321) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 121510733373595) (lf 811091))) (node (node (node (lf 630813) (lf 3260687) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 11274616849) (lf 128104447402149) (lf 128104447402149)) (lf 55530236715075) (lf 141302345490649)) (node (node (lf 83418980732527781374738436) (lf 3473723) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (lf 7315497029) (lf 131957033582760)) (node (node (lf 120409073901723) (lf 3539297) (lf 120409073901723) (lf 120409073901723)) (lf 12416606375) (lf 1531274456545771540) (lf 7584211047)) (node (node (lf 1335331) (lf 1187845) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 68725718605901) (lf 140754200363224)))) (node (node (node (node (lf 548883) (lf 1153060608667254972) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 1089636) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913244) (lf 139103053766861)) (node (node (lf 1433745) (lf 3244315) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 16107044881) (lf 102816082665643) (lf 102816082665643)) (lf 12027736546106338197510) (lf 7181459523)) (node (node (lf 10671562903) (lf 3211591) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 126458065109076) (lf 132503030849709) (lf 132503030849709)) (lf 6375989319) (lf 131407411962059)) (node (node (lf 12684861595) (lf 3195245) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 14497136790) (lf 1080995317913796782))) (node (node (node (lf 303109) (lf 3162371) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 11274616839) (lf 1368103) (lf 1368103)) (lf 4228358177) (lf 6510338139)) (node (node (lf 1450129) (lf 3227943) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 131951596797976) (lf 3288703013) (lf 3288703013)) (lf 58829979623499) (lf 13134568224772871192612)) (node (node (lf 101715094462613) (lf 3195219) (lf 101715094462613) (lf 101715094462613)) (node (lf 1532083) (lf 136354475212896) (lf 1532083) (lf 1532083)) (lf 62127843434569) (lf 59930565189677)) (node (node (lf 6375596059) (lf 3391859) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 52233044189211) (lf 141303419347177))) (node (node (node (lf 79790579942186610048679940) (lf 3178761) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 15435874311) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570617411) (lf 53332690051153)) (node (node (lf 801725406134829203) (lf 3227955) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8707709976289488486564) (lf 12080185396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 3277149) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 138555109113976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6107603027) (lf 139104127639725)) (node (node (lf 2214846489) (lf 3391869) (lf 2214846489) (lf 2214846489)) (lf 855787295844221098) (lf 122060556427418) (lf 1859763))) (node (node (node (lf 1417361) (lf 3178773) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 12482723857) (lf 128104984289445) (lf 128104984289445)) (lf 46734412161093) (lf 141302345474209)) (node (node (lf 99516339626131) (lf 3277117) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 14832738507) (lf 61030211084363)) (node (node (lf 981886983952629915) (lf 3424613) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416508055) (lf 121510599237829) (lf 7584210991)) (node (node (lf 6644080675) (lf 10201636888) (lf 6644080675) (lf 6644080675)) (lf 4094074909) (lf 53332555767837) (lf 1153058409375531192)))) (node (node (node (node (lf 1335429) (lf 770110) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 15704563818) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 123709890928797)) (node (node (lf 1695879) (lf 3490077) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 16912449553) (lf 129205167038635) (lf 129205167038635)) (lf 15503843527) (lf 15504007363)) (node (node (lf 1237139) (lf 3408201) (lf 1237139) (lf 1237139)) (node (lf 1080961229026328720) (lf 138552693194836) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14027448519) (lf 1071986469458690250)) (node (node (lf 14832378013) (lf 3162479) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 16711885013) (lf 1974385))) (node (node (node (lf 1351813) (lf 3227907) (lf 1351813) (lf 1351813)) (node (lf 10846892702916925472774) (lf 12482723847) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4094042145) (lf 6376087631)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 102265856147496) (lf 7315234853) (lf 7315234853)) (lf 12175256455500821782594) (lf 1612349146651181094)) (node (node (lf 119309428007061) (lf 3391829) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824083) (lf 16107044964) (lf 12550824083) (lf 12550824083)) (lf 62128917192781) (lf 62129722662989)) (node (node (lf 10805829787) (lf 3539315) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051498) (lf 52232909905947) (lf 141303419314353))) (node (node (node (lf 756683911430455428) (lf 3195149) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 16107044871) (lf 26940786663433) (lf 26940786663433)) (lf 15235326147) (lf 1585320401457348688)) (node (node (lf 46730922074131) (lf 3424565) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 12080414772) (lf 4228259887) (lf 4228259887)) (lf 5436448843) (lf 1071984270166769830)) (node (node (lf 10404369013426501148690) (lf 3318163) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996995733) (lf 6107586579) (lf 1135039063399415980)) (node (node (lf 53328528777241) (lf 3506557) (lf 53328528777241) (lf 53328528777241)) (lf 855786745484361882) (lf 1810525) (lf 25233924152))) (node (node (node (lf 1679493) (lf 3162391) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 14227767313) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926090784102505085681668) (lf 9445746397716005191840)) (node (node (lf 117110136316053) (lf 3440961) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 14227767368) (lf 16040452263) (lf 16040452263)) (lf 15906513101) (lf 61030076801099)) (node (node (lf 1946378261) (lf 3359079) (lf 1946378261) (lf 1946378261)) (lf 12819161239) (lf 120960776315076) (lf 7449960495)) (node (node (lf 6644129827) (lf 12080685108) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 68725718556701) (lf 208915598770236)))) (node (node (node (node (lf 1597575) (lf 141304224751857) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 516127) (lf 139103053717661)) (node (node (lf 927837191354318982) (lf 3277089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 102264782405656) (lf 129205167022243) (lf 129205167022243)) (lf 44535120453641) (lf 1053968771877191842)) (node (node (lf 18143619751945) (lf 3539273) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 128657491050586) (lf 3557187603) (lf 3557187603)) (lf 14966972619) (lf 1071985919098699946)) (node (node (lf 8117414157133615939732) (lf 3375473) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622837) (lf 16711884953) (lf 1657386792662171728))) (node (node (node (lf 188423) (lf 3326211) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 14227767303) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969645944864) (lf 123710025195727)) (node (node (lf 3422773267) (lf 3195179) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 123156577386536) (lf 12684992683) (lf 12684992683)) (lf 129206509478091) (lf 128108608643271)) (node (node (lf 7969822186296669536392) (lf 3539285) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834789) (lf 131956831289446) (lf 33538661834789) (lf 33538661834789)) (lf 101553901350691461298487312) (lf 68726792429645)) (node (node (lf 10671579287) (lf 3424633) (lf 10671579287) (lf 10671579287)) (lf 11584834533905444192282) (lf 12765561280206010400794) (lf 8892402629997261095088))) (node (node (node (lf 237573) (lf 3326221) (lf 237573) (lf 237573)) (node (lf 10920724715757726105608) (lf 16912449543) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1017924579749298371) (lf 1585320401323032608)) (node (node (lf 46731190542357) (lf 3178809) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 136351522422836) (lf 7449468971) (lf 7449468971)) (lf 5436448837) (lf 136904835915945)) (node (node (lf 120407060603027) (lf 3440993) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 51132995624981) (lf 1957999)) (node (node (lf 123705863938201) (lf 1105925) (lf 123705863938201) (lf 123705863938201)) (lf 4094124061) (lf 53332555816989) (lf 141303956185305))) (node (node (node (lf 918828892453732484) (lf 3375385) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 15033171985) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112163408068740) (lf 1859683)) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 15435874376) (lf 3288719401) (lf 3288719401)) (lf 8707854109071898132676) (lf 13355938164705535279146)) (node (node (lf 4093911069) (lf 3506535) (lf 4093911069) (lf 4093911069)) (lf 104465954029718) (lf 120960574849172) (lf 132507192090855)) (node (node (lf 15235063971) (lf 1089608) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 105181121531399715324264476) (lf 141304224653533))))))
set_option maxRecDepth 524288 in
private def p2472338 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27c45fd87e914221b8450c8a0d0a72334464b84aa988b0e0c3f54265870e09944fa841518ed0996622859b1412165c50087df07060e1c1c889f513e22f5c1938bfb04ca2842658ccb10ad9339649b89d112b90996018802d1826286440f8a210bda15b449b8939108621144ae89d3102a197c3fc87f50ebe14ac1ec87210f7e09941ae4c4593ce277c1c3839113ea27c463b8bd70482163c2c685230392027a5f1c103188a2f8c2cd8597141228046728415006200bc016802b03b604ac4408c77108627d467cc8d5126e0d3467bc7cb0ad133962cd8a090b2e33dc5004be3820631145f181b1082a279400089dd083a106c4fc810910f620e4432808b18a2339419783810b1e1b1c3f34be397c628044fe8cf71412326c018802b126e210c48b84a7090e163a67bc031005a00ac0ed812b1102220c4218845126e23dc2b6843d0bae17b41ec880b144133a6510893d07e2212446d835097c700bc016802b178618b43f58be3108e221446c812b102e10bc1a88ce897c7163c243803100562f8a63ec453093131160818c4519ee1f8c20a841b18fa27e267bcc450362105408189e50002277420d841d13f20424197887b070220e4432808b18a2338c508858f19eb1b343e84c45820600c4016802b188a166c2cb8a09140227f40ed812b1102220c4428843108a211c49b895f123615b42f68a21103e286429c865d094a33ce3168cf1890e164a677c9fd19db14e42554c4582063112675c39f0fd933a61cf89f499cf05a41eb48bb909622ea672ca1119c71de44094c5593ce277c1268c5499c3270445a4c5598aa027a66fc2f5085133765088cdb8d8e163a66cc35119af33343fc4cd598562f22669c63310353346018802f1805333e117825e99271d446494ccd96be235a665cb5f127133263b38cc78d021ad2662c6810d71330e34087670d6d330612286d2997f32544594cbd8ef6205265dc62f19731d9c4094cb7805e00b4015812b06a232d664e888099670bd404f4cb19272197c657c84512bd32b636d87e699570e7c3f54ca9993a23d2653c22f17ad3296319865d1947141c4094ca18256327e4438849138a1f6264ec9d111a9326e5ef8a05193318f42c64c97922e32564e8896c99271d4c03f4c91938a323e4b28886991b1f5c645c845137d222e4e4888a991326fc4e088f6990f205c2898814990b022c0a98863111b272c4464c838e6a2f1a640c415102d31fe20083d098fb0cbc1bd4c7b8ede205263cc5430f8131de193839f06f531d61f087f8916f211c45b4c738f9a234c4ed89ac98e3191c26585d498df11f42bb4c6d8bda15b2635c77918d318cc4094c678c5a204a632c4950b25318e3fc8c61937a317e4e889ce98bb210c4e787f898b7165c3f64bfb87462fea62cc5970fd52fee12286df06fa2fec24a8b5698af1dec40e4bdf806200b45ef4c558c8a1632629c62f102d311e0ed8c4714113146316858c989f27c4017802b189b2f7412f4bff97fe22da625c6490b2530ee4f289dd102e20542898c3a989300c401689bd108624dc2b48a01188f1654622c58d188718b440b4c418ebe1b4a61fc4cd0ba92f862438be0987b18042e74c3b8ef6022a46ec84b11b930e62cd8bd0986f24dc4218c35937a1f62619c7db137a274446a834c98630c9c1cd837c985f212449e4c2d8d5a30ae2b48c2992e2269c49d4c27869a309649e8c2392ca236a610c917183f274449b4c1d87521fb260dc34d0d5a30665ca88d8982b209460a4c178d121dc435a4c159432304e3b3881498171a046054c118e6a2832607c6b5181b2f2c4dd4c0b806200bc3568c0997461f6a603c9bf1382268a602c48b0d69300e34086ac9803246c5ffc9a713852ff620d843a97f7277c0148bf986660cc40134bf7937222ba5fac3b711c321344704bf393ce277c2138425013d2fc618d8bef805e00b41a64bdd97ba22da5f6c8b917d7212448e4be98ebe2052488c9b912212f9e34487cc97cb121c35a4be392362f8625389fc97bf153c2b44bdd908e270c3ed4bdb93761f6a5ecc7db17432e8446a4bd7864e0e7c1be4bd58b362f4e36d8bd1904a1f9a5e7c891118726644614bcd86360f9c1a44bcb93b625da5e4c4730d592f1e34086aa978b153c3e64ba989de2ea25e1c5970b192f061698288977f24844e48904976314945d84bbd853e1c7a5ddc6830e461bf25dcc6830e561bea5dbc6830e562da437d8bb5939a2ece4ed898297630be404f4baf8d32009a5d6c4cd053e009a5d5c6830e052ea62788806974f0f142e74ba5851e0f4a5d1c96d174327444de4b9f954e038456a4b9d934e25f25b2cb6500252e6e0688566973306741e84b9782d2173a5cac84712e12e4e38587d097231a543e84b8f908624dc2b34b71802608645b84b8d8c1e01fa5c5c40516d92e2619a8337004d2e1e38c871f059a13c403f4b8585ea08225c1c863170301ac41a885696ff1d8435b4b7d9062036c5bdc82f00252de634d84cd0e392dde34d869d004d2dd60718b7380262dc6035882f139221525b7c861139224a25b6c74f0e9a01fa5abc7cf16ad2dae39a8b6987e21fda5b3c47315f52d9604588331396218a5b1c86301152d863fa8b5f908a274a5aec9ad13b626ea5adc45708aa1c5a5acc1130b1d2d5e12286d496ab1b341c04b5381ee15f25a8c035018e06340b5808d00fd) (ReplayFast.packedGroup 6 0x360634187230d5135ce34186dd0d521c8c5484765906a2a244b6820b151a1a0c05780ab08c21a9c6b98a91048a09dc1c1839b074229d43ee8a6d1a8e119c4df89c5042229e4422884912be268c44387649aff075406e81249afb10541c0476594ca28944f380a100da27ac2ca8a810a72076c3d3879f0cbe197418187650bae15fc06880fb024a02cc0d98b649067272c4194d7b8a721d8c3cf4d7983b6110a6bbc1d917072e0c0454d758c5a19626b9c20b106a2a2405780ab0dba35c612282789adb1d6c3df48af856a0abc2214835951a1a0c4578a910e461d844b6820b015e02ac3548d61152a1f544dd89bf109a21144bb89a30d6e1e8411781e9055e09dc41a839b14d9358653a84731a57165c53c483584a224dc46a8a2513ce02bc05580a10faa26ec4df884d108a25dc4d186b70d6a1e7c3d0822f088e137c24d8277070634ac41a883310ae241c009806b08ee0c7c06c85530696061c2b34d2b85aa28944568236915f082c54686831a5635843f18a950faa26ec42689771ada29b4108877104a2289405086b70d6a29d42458813102a0b840da808b10ca20e445782369adf1c0c37e84dd096d35b6546839b1ac31a0c05780ab04ee09fc11787df152a1f544dd884d12ee359a695c6b3016202bc048808f1ac21c846954d6581ba0d2a6b0c96d04162a3434180af01561aa46b08a951aca0e0c13b822f1ad21adc6b5c977109a26ec3ea4d698ee22a326b3c7710d6d35965468683041629d42398a791ac22a543ed89c51092221c4df884512be26ec42689770ee21ad4243849b093a16542cc8a8114ca076c32e81290c5a358e08185929ac302bc05586e1074609fa6afc22f0d6d35761c48d5b86360f6c1a44d5994ea355e3918d469aab09141c04d5390aa01aa6a8c2171791353e20a88149a8318b43178d409a9b0fc41c48d4b9a661fe25b0cb61137d352607085669a8f11cc3544d4588e633b43544d43871e1f626a0c5cb14f934fe16f82889a7b10541e74d3b98561aa25bdc83116f534e65b089389a6b34d44e24d378f8a2a4269acc2f0acd34ce64689d29a631fd4697cce9139d34b61f887f89a571e543e04d298636349e070834a9a4b11cc691c6a91a432d844b74d1f88e634763548d1b9852159268cc08b0efa21a44ab899a9a2f30643554d1588362062490c9c91241103e22a84ed0905103620780790819344e0fd836f06c1344640588090c3e324a687c24504f934363c382490da5312624b8c489a1713f403f861b0eb534262cd8b269a0f166c57d4d0589f2120a681c0ad01622a042cd867a9a030e2c67fc04d025533f62ea85cb0b26032c308816a971b18445c649838ff627344268983135a1bec2da87cc99f716642c74cf98c5a33d63af881299df0e243ec4ced97461f52674c84319bb26f43ea4cd9847a0df2651cc8b0fa9326e4d3891a98db0c9c1b04c5593861f52624c7850da130ee125837c8cd319a40a04c15942a1cac50649dd99ea164a48ec2d90881237e60f89bc91370eac3f543998d2a1b42000ca1d113600041cc4431983e15b21ccc11d13da167c6224105845e0df2000c89b143a0004082838513e21b7c3708a0d142227f450c8cd112da25bc42188451342274c5b58a21104228243b385390f4a10c461d410587063052000ca1d11360e0c4fa8c150fbe04744f6810313ce277c017802b005200044ee810518ee2f5c43b822f1062237c1cc825118922864185825d1172212448e89fd00ae050462a8a090cd2163262acc6d143131263ef811d13da040c4f389df0052209402b8141027e064c0dd81e2982b04744f68bf38b3e1fb244dca1d113604744f6859f182a1faa44dca1d113627d408e89ed020600bc016859f182a2fcc5008c49141220846748c9a98932fcc5008c551892288262acbf3140231544218917006200ac40f8cef14313156018802f005a33e2624c3f10bda31225f9c03100562f0c2c784870a4627f4253891710862354017802d069a2fc418c89f917e60dea624c02f005a336260ac11d074a27b245ac30b04c5226e08e89ed0756167c3f587ed020600044ee810518ee2f5c43b8415045e20c444d88b5103e28646098cdc93cb2f2c4b548b5823a017c4f2802f005630544f8825f116622d4421884512da23dc6238a1910560c2c3268441034a0772623c6db17c32f845084c3b8dbe304c5084c158dbe1b845088c1510552f866688a0c894b1bc41dd411d8206047450e84a5071e00bc016802b0fb226f44e28843109223544438351069a04ac21787cb03b6312450444a597c2047450e839513ea0c9c0818031005a00ac00089dd0fb226f44e189c51086211c42489371236221c09581cd034a076c0848a0910f620e44328c3b1422311c500856d17be175c50289fd0c7a12925f0c11d143a0e544fa8327020600b4015800113ba1f644de89c3138a210c4238849126e246c443812b034a076c0848a0910f620e44328c3b1422311c5008c9b0cce2f842c94c4f8a0a328a623c1db1412311c2ca84150b1a0e043218c5498770c9c61d841507020dec117839b189d12962c98679090e14ac2524c6d806200ac6764be1806200ac5f0486b806200b46364841811621044354bfb87ce0ee25f1c5390cb924564bb89db122909963e78718823b040c5f1811d04ca31144fe859b14120e0c018802b0722)) (q (ReplayFast.packedGroup 6 0xf4440287c11522384e3b3876315122a34708c6950e2d368e31e8a7d14f2198470485d71b45382e20d88169b4718b42a780ad0156382c42689bb1b4636fc707ca6502260502705c9410b76205c0a284151c15383603689eb0226045c07e4e0b864e205c20d8c7f14e13826038806d0c5618f43144e07864e0f42702c02100461a7a5d7ca2913d61a5c5d74e03815a02ac1c1839502822992700c3951bff076c3ec8659195f32bc4df4dfd87b21fe26fdc3a514c937e610b83509bef0c2c1304df5872e1f6a69bc7231a6e2a426f9c30b0f4137c623985648eb7204c3ad8def8ebe1efa6f6c75f0d6937ae1d18d0e9bd3182c2e54de587460df269bc72b1a6e207c54c4d2b9a5629942cf8a95151a0d4c6958a650b3229e43418a751b8733b45e44d8587b22032695c3531b8636146f28d2b1529379e1d487e89a572a3434183530b362a0454c86ab12de21144e987f50bda34aa6f2ca8d1bc71a0c6f0cced0d552d763e68b5d0fb5373e3ea8a949b83092c36c4d85951a1a0c1a98d851b863704068880b0bae15c453c8dcf152a35843578ddf985215b26eec6051015376e3b18dd9883620526ebca911ba71d8c4094dd183b62f8a6e0cdc31b0a0d4c546807100de01b46e88dd31b821d6440685710c453706341881f1b822a526eac7d9137a210c4b686aa9ba701c4037866d10461d644064dd1951a361408d8091011e01c4037806d13d6373c54a881f15221d643b1880d0ae2040407e802100460cb406382a309a20f542ea8a710c5a34526e7cced1b860d4c5468dcd8d061aaa6e5c4d10b95370e6c2811b151a0244038806d13d61c84395872315322a446e1881f10462a54540839503b61f644df884512be20342eb85710c46196407e862d0046031c6e4c4d10ba9371e20d8c529b8736143908a8d0e56202454c4d85951a0f646c28a951b861c84395872315322a446e3840114e236fc4df884511ee0e5405880af0836205421e875f03b61f044118a809b8f361454a83d901a20d4c6e34dc39b0a2a541a98dc29b8f29b41c78dc597b20d426e1ca8d0d063706355896d108626f46dfc3950fb536f66a384731855361608d80d106a62a34341809100e201b44f585971ac229e407e8023018e13446c286af12e2211c49d85690ada153c2eb85d314f936166c28a8c9b771a7c3e8484b909623f26dcc7950f8536b64e98d8f908a25bc3554353951a0d4c421888112f233a454a8dad0d06082c6c78a69042e29b46d980d10b36167c5408a7514ca36de0ed804d1b6b0e440954db3841631b26d6cce9152a36b46d8c39f14d936be5af8d829b5b085c6ccc3a314d1364e3b18d4e9b1f02bc055827704fe08bc37086df15222dfc5444b5f96be25ba6c6c39f1b25361e29c879e9aeb14e43d34ce999d20d4a6acc5d70afd20e6396876588e21aa21a9c76514d2085c5368d59073a35646c3876514d2085c4b6820b151a1a0c41c8a7906a62a643958d98905f17b43fa4353841625b43b28a69042e08541078d871ab220e453c8a65152a29b449b8a8d0d060244038806d13d60d4c068835901fa008c05980c709a220bc5408a751a8e11cc39087231b1a2a442eb88499046203a417cd97144a279c0508da3137e21144af884908da004c417883110aa01ac2f781d70ace153c53e8d750ba9212634186a91b1a1c842eb880c86a725b46c3876514d2082c10b8215041e356441c8a7914da24dc1a9884915010d4e5328a8d0d0602c405780ad011e023453a8d4708e61c843918d8d1522175c41186791b5634dc3e0858506a6100437484290d8a0e02424ca8d12da361c54a876514d2082c10b82151ab220e453c8d9714ca0e0c5368a2513ce02846d189bf138a211442488f7110e36ac1ec8d8f0802035c06f8a7103b601ac21e844310aa106412c8831025221dc0844dab864e0d8a41cca6514d22a542ad859514ea2a046d189bf138a211442488f712be221c41c4da98bae369e230857e9b4b1c844064839809a0e0c5368a2513ce028419381db025604a406880b506c60f6421e844303620bfc084887710f620c441c886f10ca03a404581850a5a197a6d1c3830fb536860ed8d9f883610f26acc76514d2085c53689cf04162a346ac8a990e561fdc1ec8d929b33351c53a4d598eca29a4107821512da24dc5468a2513ce02846ac8a650b32167453a8a79150211cc6cb8d9901a215b42b48d9d8bde366e2a8855316e5366605680ab022604e26acc76514d2361c54a821714da25b449b820b151a35642ca8a811b26363c6cac0d118d9364e193835c9b1f0f646c94d598236085c536820f042a082c3418a791b1e0f646cb8d991b2a35645484d99945227ac0688d7306c21114195832d004d365e341872d08ea1aa26cac0b1015a364c540882314ea11cc2b685690bae153c33c863d14f9364e1cb81db0fba26fc4e28845109223dc44384431b2309640954d8f80da27ac1ae8365065a03f26c6c6830d5215b42b2872d1b15361e4b68a8d0d0635846c34d8b8aa235ca6c4c6db103e1fa243fc9db10fd361e3548d858e421cac3918a99106a2a4269bc0b1015e1c843918d369b071cac3fb4d73944a279c05080d701be2dca41ac0b1015e0244047881f0f8a1f0436d87948ecb082c05780ab106a2a243b28a950dbe35c23b2c835151225b41058a8d015e02ac3b28d731ae1) (ReplayFast.packedGroup 6 0x383c536832711f9399639a87f491fb1f544de89d1139e394447e8a8c9c1f163408b8a9913d628a470787d7137a27444e78e511c8a2a345388b771cab0cbc3e84e498ebe1e7a70fc4730ad9246e33086290c0a2a043058a790faa270c4d3891b0b16121c53a8539094611cc5424e138fa2038470f4c2381960f425c4c7d106c6116c0ff802690ab076c32f46298cc202c4056806d00e2308c42a86230c5219ec41188030ffe2a447328815012201c43b38b891cce2a2247ecb770fa1215647e8a9510aa18545408c2314fa1984317858d0faa26fc4e08e551ad3044c532497b816202bc3af87710f821d1c54648fd90aa18545408a7d0c5e25ec61185d711fa2a444098b93816202bc3af87c11c421d1c6b48a8891fb29f43178b9307b21fac1c183a50746299453481db0616110c47e88ff12ce19625c9c79714fa18bc037807110121d6440b8415083629c41978b93079d25ee42a86151502308c330880312f52e263af8e1292f739946298a7c90ab2a146118661016202b403680710bae2a64313867b10aa0e0c5c48a910e6a1fd44e989c112f639cc54a858b0fda121c6648a890dbe29a41c8838514ca39245364e73950a308c03680710c4e198405880ad0cf621545c48a911532175c738c7351a612e264128e291529215633080b1184602b403680710c4e19ec54c8a8513d628a42eb8855152a20945e18a910b161cd424387f513a6273c4e089d112f623d46648a89092a2e2423f8a710afa106c1f080c5102a10ec5d780270ebe0c2c53486df1cdf08fc3694e418ece1ad25c4c9eb145201c424a847f171215f40628baf0fa121563308c23150a2a642eb8a7d144a02844f387d7137a27444e78d2d0fea1fe463a8a6d0e821cfc39583d907ea29c40358a8d065221544e48e6510c2205440b85130c72022c3bd8e409cdb1f5c4de8e6b93a2273c6964c6387b2318a734c41506f1389e20a841b1c4d399620a8e649ccf133c24a858a9ccb0234036841b14e20cbc1e8816d01961632731c9a713493986410867a9cbf14e42514e5786521f42681c7d511be159261bc62f1025308e53e86610bae395c326866d1a0616542ce8a9514f229d4532854f072a30dc542493d927a308c1a54e5d8116218c4e5830910ae01aa61bc473186e159272dc7231b99396618d834a99d32a343918ce91b992196432808a981f303c3ea4e5794fa01b403886230b32395c2cb8a949caf2994540862f194639562eb895f17b5394e3b8881292c725944b14e518e4a1fd2725c02302d23722388ca2913d61c4438387d11c962e22727c7230d552ed65da86fc9c9b31843fe4e4b899a2de41e685d49c9302b405583ab0b4a210a723c36304161aaa722c3e70ff138d63eb873516c1267e4ed899e908b1e4c38b484381ee050a330c845152a1f543308a911c6a2a64422862d0bae02c405789bd1086273c40987f50ebe1c843e086631051390e5b087d68cc338d454c8845152a19842eb8e43139e210c4de8e290fad390e3fa87351509211671a8a990cc218b42eb85971c72299472187ed0fd6198c540882b0dc229a453a804d0722076c32c895d12be210c42289cf1106205c3fc8129082a0fc40818c7714d9390e33085971c6a2a6431685d701220234037806d073e0e8c2098a6d14d20fc43fc89d3108a25bc40988170ebe105420d8a71065e390c5488e45104a192c2e283d09c8b02c405787e70db61f04544872110622a12721cdd30ece2a34720cb91151138fe32c87f91c7b317c4ae4e3b90561f9a71cc0ad0156044c71bc3a5028138d63308091011a182c30a864a9c671d8434486b49c630cbc1e74ded890e37b2717c0d11c1138a605680ab07060e5453281130b32050270ec11319f53826230857c9063085c5e346619c1229e4316807100da198454086230b86171470e8a911c5220c2716c59f14c938a63a380b1015e38a467a87c09c57167c44d4e299c521d1c047806f10061ea438d8717040e1f3c1508c8107a138a667a8e229c4f29c4712c32f07a120c654685d7144a279c0508813102e1d7c17287750ee22a247108a950faa26f44df8843108a24dc4b6895f0cb2069c0458861106221545428a750d06365c2398bc91a8e15b415b817d00d5388e05880af0f861ffc3df4e21816202bc40f86db0f85387e1938a6c9c3b01c403686610c46170c5408a790c5a175c53a86f712ba210c49b896d1c3a374c5464e1d950a11cc2b287c710261aa43af87670e421c5c34a8a889c371c843544dfb8dee366665787d497b7076c32c484781c20d3237bc5390cad19867048a790c5a175c33086630c7a29f42a78bdb152a1fac37b8cab14da36645448a850d02085c53a8473179225c4423893b0ad603846fd4e198f2e1b9a6d1c9c112f51bde3f3854f0db61b7c53a8a9114d22a146d18723151a1a5437b83190fa11bde2a787eb0fce29d436f8a69150a368c390880907b20e0c37b8e19109b085c1a48c1917911bde39087eb07061a8c40483d9195629b41a488d3109a1bda6d1cda3042e38666558a6c9b4711cc68d86b097b7368c5ed8a6c9c2f038470acd350fb5383e05680ab07060e3c70746f7928226b42dc87cd102612b433f86f70ebe1c5c5464bdb8c7a29f453c854f0cc6382431685d7016202bc1c48bdb109a25042dd85b91026205c0a284ad0ebe105420d8a71065e))) (q (q (ReplayFast.packedGroup 6 0x273c3fb4ec7857a0f3a762c62f1ca53b0e29e8b6f96de022a760c29f079d3afe3928b1098470cdc6114ebd8c5a162a6b5cd6b0d713aee1408bba9d731cd43fb499f8e6a3ad24bbc99f12ed3ade264845e9d6b1e84759c7f71d63317c4d0475787ae0f3c0c78b868eab1d5403e8756921b27244864eaf8d561ac434284769d5b09141bc4eab84960e02754c07b00f21d62753c60b10163a962e785cb059a063c5d4807e9d4707140e48bc29c47274c4af85f31c461fe2750cabf165a2ba474fc30b17f93a76093812503b62afc0268afa9d37109c5d84e998c3e187403f4e978c32186c03f4e958bb23a4e3178e009d2301ec03e840a9d1f07242144e8d8a721d84392879e9d171f5c60686b89d130d841ae819901f93a1e1f08aee9d0b13dc2a34d1f8d02347a741c6e11bcd34762a78d1c9d0326bc3e64e7d88e62be2610cc21094d325e64b84a6996701246594e79806a00e42be4e778a9e37c273ac2c5081539ce65a834a9ccf165c2bd4bc588e62f143548b951365390610b8dad106138a60e285929c1b1a043418b3c9bbf063c2e94cbf997e097a430c9c910c136b660c83489b1711542684cfd8d6a27943544bf9806a06646494b89806a00e42bf49979392265a4b8c31b069125be2b28c290d5924e639587f4926f0c2c3d348fd8e6a23f248cc9c112710f361e687d091fb11cc69c856491ab36b43fa487f938225ba388c6290cc202344f58a290e222a5446a89190b2623f43e883751cea21fc54486d50db639ca43fc62911aa182c53c8711152a21fc2cf8a6511fa1f445148661123202341938a6d01c227ac73a8a8d0bae1a2454283531ac2377c35648fd8cc21c4454a86291232164c43f859f14ca23543058a79011a01b44f5809100e2175c33f87cf171223f44b880fd08ba24da5c4c6611232164c5bbc9eb1452045c5bb49718b261f3c33f859f14ca29e4046806d13d6024403888fd09a203f449bccfd150a35841a986ad12e2269c49d856d01c229b41cf840106bd24663888a9510fe29d431488d50c0a2a045148091090e246433f845b09322e2434a8a91151a2a1429c8d610e46128c64b86a8923318a433089370fa121fe31486610e222a542c584870b1a040c46a860b14f2181454089eb145238e408b8a65126e1f4433f8b77151a2ebc48c8a890fd632ac3b8838314da1ad4070897703b621fc09249198cc21c4454a86290b1a045c46a858b126e1f44401881f1522246420a8e769107270444149379cfa362c5fc4919811a01b44f58a29012201c43e7893712320f3c0b54d8b88b2175248cc9190fa12eb638a85d491ab1c4454a86290cc2175c46a86010b3629e42c6858b1c72045c7068a65153227ac514897d14da0e7c19383610fa22ebc5bb845b03fe1a7a4bec3f101c20e1c69689d3138224e446b834b12db1f2c2b348d58e222a54330806d00e218ac2cb8bc30b16045c46a491996ee116c6e448d58b2e38e403689eb14520244720849918fa116c2be8e0f01f5221e4e9879593822462388c8870faa1c4454c88d5152202c4057806d00e2175c4de89d1139e1fd43fc87211c5218ac3ca87c10ebe10ac40a47118fb22a6438887d30f2a20a249bc08f00de27ac514896c8f2b175c4de89d1139e1fd43fc82b90e42270c4d3897d126e18a433089eb145218043368a790b1a162c08b811318ea34b45328a7114da1e5424a802714ea2a140f384730e7e340c6c5856c8f2b121c5448e6713d628a43ca86b50ee22a345bb8717175a1c62733c67f1c1d1e5604789eb145202443ca8b771c1d1c4654c88d5152218a433080b1015e023c04885d70fb226f44e889cf0fea1fe43908e6707b21f043ca875f102a105463a8e2714e239f438883ce9ccf02c405787210f821dfc546872b1509388e0bf865892f703c41af488791aa2a4433088870b2625ec5c4c49517f21f4435f86c91c4525ee31486611452024424c845b1ccd221e31486051502182c53c88d5152227ac5148103022e38340898a651cf2121c720897b100636fc1ca81db138a2594443812501c229b41938b8892f72a244bd83950fb2270c4d3897d0d6a1a045424e41975e12547204e79822618a430586050fa619846b1c5a90b1526fe2438d6291fb008c0658dc891ab18a446a8601150223f453a85390b3229942eb87d5137e27044af88549cef277440a4ce98e2a0f5a4eec7670ec62a2434a8a8c92db081c5bb82a291ab18a447e8661145202444ee87d5137a270c4e889a712da25f467488d50932399e22c85d51cfa1f4246ac6610c5223f453c8e6713ba2a243ea89bd13a225b44e189a712fa33a44c288d5011a164c0898a651cee2a3434487610fa20c64197832714e233f453684ad071e03843818c1307660d2a73bc08d13d628a473b4e4197f21f42674c9eb145239042c9811716ee33a45424e418cfe2a242438e4093bb18a453c8661012201c473c811314ea164c24a8bf913ba1f442ea869509a12fe64f58a2917f127760898e7d0fa2277433f8baf06fa05a45428383073a0e845388a6d14d239fe18d83db109939f6046806d065e39ee199816a9cf318a447e87d31cce18142d44e778fa239d62c98117065e0cc467e84cd004d39ce04780910fa20dd43c886d89ccf175c54c8e711509383e19387d092371a0439a8d4691fb19844f58a290bae246c54c858d022e) (ReplayFast.packedGroup 6 0x9827a5c331049d3d2639088069e8f0c6c60f8c9d125e0d344b886850d0e038c06d83e316f6354c7a2c5eb1e8711d42b24f41911a2d8a79fc659194a17ac5c14f3d87260e2455a49e387b6278a79dc2910e353ce62be84530b1d3cde59785dd16453cd6791845b0b1d3cce14f87569e6314dc2988b829e5f0e5c02682629e5b0244046864a9e57092436c4f29853e3bec38c4f279df61c5a792c71f13a20a82791c04b008e163a790c1db0cb5359e3448d669e3f1d8437d4f1d838605aa78dce0d0e561aa278cc9b112ca3c5e34186a894ab29545a2872b166d1b0e293864b0132071c3c986c30b1d3c5601b803506c13c3e34e832b0fa13a0634d87d094c31a5c3684a5d86561f440ff835c94b30d7c1b2832b044d015e055805694ab1c9439a8b3494a315f40cd8576949b0cb43e84a49822e0dea522c9470bba26d2516c45508fa28b2511c021065a288a520ce450fea1cd456b4a3d87ce1cd451cca27146b33343fb4a318096012436c4a2d8e2e27443ae4a29874a2a72513c2171799288e0788a0786c20d7c164822693d711fc2bb49e386360e144efc2170691276e266845e93a31c5c160871e9397076c1c88442939308545e340279436009a4dcca03137126de51189b6936b282c4da49b3943e26ca4d8ca17136126b64ff89ac933327dc4cc498f93de263a4b4ca1312d12596507896492af27cc4ab494d93f625324a3ca07128d027e4f5809e928727ac4a1494193d22502022c033008900ee4f0803a91e300a447849c185ce3c3a02bc03300ad0156019805480a3028c028404f8146013a029c0a300a5014601e8050809f00f40274053807a014a04fc9e3013d007e00f809e803b007404f401b8036027a013ca59004d26e65208026936f298401349b59492009a4d9ca5d004d26c652a8026935b28f40134999946a009a4c7ca2d004d25a6528802692cb293401349579462009a4a6ca39004d251e5228026928728a40134941944e009a04ac095004d024e04980268097012c01340498092009a022c045004d00ee01d802691e3277c0134097812e009a023c047004d01ae478806a802723c400948a191e22282045c957011520f64ab883c924b255c492485b9332216a41fc999107d20ee4cc883a912f26e444b48939372224a41bc9b9106d229e4dc88a690f726e443d4873937221ca429c9b910a522664e58898864b272c19249339396263a498c9cb1299248e4e58922917f272c45f4871939621c245ec9c9117922ae4e488aa90ef272443b48cf9382233a497c9d11d0106264e88188920727444a148e393a2238a466c9db119922564ed889483f3276c0fc48ff93b62502434c8ff10d1030e47f80c291d723fc475488991fe2222228c96508a1219e4b28866920325944a347cd936e1f32468c9b50f99233e4d887cc919b26b43e648a393661f32349c9690d2515664998558913324bc2ac489792621562228c90308a122564808450864b23341924893919e0c92436c8d1064907e645181f88313224c0c4486991320622433c8970311217e44a8188818721b4061408b90d2022a42dc867011501ae42f806a90b32164035483f90b601aa009c83f002520f641e8012907720ec0094837906e004a5dec69d17793c4e3418bc491ab1cd446a4cfd8d0233f270bc38f1c2d3c463408e8a9aff0e1c6bf4d138662344a74dc04b1d353aae1988eaa98ff0ca463f4d0d8d323432186c0a70619077605281dc81cf00b407340e9805a03a210dc02f04350876017821c821300fc0844107807e041a11bc041046d08e60208238891b010c246448f8086123a23cc03108f111de018847688f700c423d453b815214ea028c02b00a1013e015804e8a7f02a429f453d815214f2029c02b00a5039601680e49e1f02bc7874e8581623a1271cc59f1c7131f60258c7c9a0b00e4682454b8162152a24cc04b0931120601c848080af011402b454d816215322a3c0b10a8d1526058854881f700d407d40fd806a03f207fc03501fd0c56057831483c302b40f041e5815a079202ac04500a92f061538bc09763012c5d84101806a040218bc0af062d08b601b822c83c702b40f1424f8092093a241c039090511fe01c847e890b00e4242422b806e08aa113c037044d08a601b82289d9b00d47664d8b89da362a207c039081d3c3e15d83169e1b0cbc7564f0b83b60e1c21e4f09833a18ac783c07d08253c165888f038ec620525f3c4970db126be4e889af17cd146e3de851b0f89269e26586950f121c5a4c4c9a71311273e4e787d89e0308bc24386d48e1b1c342e94eed8692235e4e088d6930b26f4431c9d11309215e77887750116218c4e588571dda1ccc398806a9dff0a3c17d49cf939e26f277ec1c307a13bee3a4874b00fd3be65b688089def0a5c1e7486190c2022a77ac2c105453bce25484ab088e11ea778c5f31ddf0fe43fc4eed8fee1fd41fc83f70be201aa775c635102d3ba606e83f906953b9e0c2834a90bb01ac4ab885c9dcb1f1c3544ee39946268a770c7250fed3b7e2ee8b08934b26944d389609dbb166c3f54edb890e162a759ceb30f3d3b662f887f49daf319c2c54ed58d022c32419c8330025099613283ce921326e44844ed3853a0f3a768c3d901a20d2a483c9cb120d3b3e3918b109d9b031c0c680fe9d97080c10083ce9d9317743fa49cf93a2)) (q (ReplayFast.packedGroup 6 0x27bc509859f195941261d890410ebe0c6c404880707b23a4430889710816234c64e82c511c223d41dc8145208a1d7c81450478d2a1c62814cf0b08760c2c81450458f82151c28a85d4a08711cc3584d5b91ae356a81fc2170762382c3169041207a40fa820c06d00de1c44205880aa07b283c7528611192640f281fc3b11012201c74886110816202440386110e220f64408862d042e1d7c1d89041193a23d4785903ea083202440386110e220f6410b875f06360ec41a580e1207d2f3e0a98bcf051540a603a9029155d40fe03a9029155140f65b6903b966e1d8c59a503981c2387a81bcd01135940d62cf89eea06708bc6b350318aa240be34788cea05b40b41c187eb0b3e0e1c54d502d94d227cc705862d1d4a2e34308860f06360ec46ec875f10220f6c8148a9b205703847858ca9069540a62cf858d0b160444086816b0baa147422c84d11e46409e5b690258d3a0a5438c502387b6074c21e502186360f947b6c0e306953a9e60d8f6d1d4e403a80fc01f0036012280ec34b02ee0ee280dc04d04c1406637e84dd0e05403e5a7900f1595405e44688bf05160ef405b8152a02b01342555011892a1b62807c38d152e297c8074ea79d4e404458a50138e6e14dc3cf4fc9842e1a04418877b1f913dae34187771ed5404655d838d147e29dc807ce0b0c6a18cc803c7d71fff26f44e38c9d11c6212c18d841b07b63ffa753d007070a401c305880b100e0f645c48e0b0c5a3a9c54a8a85201b085c5ec8970a017374c5a55009842e1ac2803c60b171229a475290058c5a382a7b6cc1b1eda2c5c565859716761fac20d89e307b6327447a8f0b074a2aca7fbcb4d0ece2d0a7b6cff715763ff47b68b0ca00705dc800c2df19093ffe1a583b908763c2c21e80b702ea0bfc073887310c93ff61c1838b0fd6167c5514f6d94f2280c705862d1d4a2e34308860f1ffa23dc4d18f6d0e422db46498b1116261d8c6f94f6d90120f64162841b08763c2c40a830b15461d7c589859f0f823db42c54ea590163a944034ffd842e280c53c887f11ae25c41ec880910161c843088b6d1b9a2c427b8c0b71ee13fde1d8860b10163fdc4034ffb8a3e362a7fcc60b1016201c1668b891d4e3fe40cc807f1752174c0638f1c9ff30b343058b890afe13ec23f807f08aa377a7fbc2cd1cce06642054c1b98363f3e7e78ad49f0f1a1425c4f5588e62b3a60dcf5518363e1c5978b1916162afc7facb27071a153c53f8a09148e0c6c10b87d7137a307c64e892f1fc20d34342868701c6036c5bd8d531fe717847a14ff18efe1b427c3cf5518362c2c58c854f16623e1c5934fef9afa20527f6c3db06953fae3bb88149f0f2afc7f4831b0762278c46988db193a233461788f50d021a0c5948b2b1fd6175c6a48aa70b3e32b47c34feb9016201c1ec87471d413fa61c1838b0fd6167c5534fe796521d9c5964f5389be197a60dcf551f76306c705862f16123d4c58d4fe58bde17ac5c04fe1871a0f8e18d83e29ea70e343ec89bd193a32543e9831b042e3d4c7edc34d0ac31f1c2b086ac9837382c3178b091646306c58d4fd7841a084c6cd4f479936221260dc62f0636085c60d8f471fae3f927a3cc1b0c5e19447f2821714f6290c502838b01c23d1c4408fda983718bc18d8c1b1fc23f965528fe38b3e3d7a7f0c217071603841a688db185e3f7673e856c98371f1c10b86510abe15747ee8aa50b3e1fac1c18c1a9fbf30641a64fdd842e0e2c1a688db191e3f6e6808af89fb324642b24fd78716309e0708c271a913f562a8855316f53f4e2f58f9e9fa31bdc5574fc18a9e17646f84f559f822cc455f8b19164e2b547aa8fcb165d3d5618d8abf0762165c3f58fb707063d54595841b13c60f6c70588d3193a238447a83b9076e205475085b705021d7c3a388cd0cfe1c627aac3830b2e0c6c55f82170d0638bc47a83b108360f6c40a8ea10ee23d527e0cfc11f9f371c5694fcd8aae20da7e1cacf0a722b727e0cfbb1f823f0c7e5c38d0fae26f464e89e29f931ab45b184e717013f1e432887b02113f163a2806b13293f067e08fc39b8e2c6a7e0ce0b0c5e2c8c2cb87eb0836278c1ed8c9d11ea3c2c1d28aa49f7f013443284a9095624447dec447091d3eee6e38abc9f73371c5924fb78b2e1f9a7daca87149e2e0a7d9c04d03b604a2717cc95193a1ab4717834c9f6316647d7c1130b193eb63478555125d3eae119823116c93ea62cc85769f4f394c5944fa59aa63e8e2ed8f9e9f43044c07d4f9f8a66195a7cecac91ee62d2a7cdc30b08753e6629181bd0c953e5e089837a87c70f8c7cac21306913e4e131826103d208e27c8c30b13953e3e5968f8b16513e3658e8f8b8ece37627c4c5570aaa05345b24f8787b63a827c2cb450a722c027c1cb0f1ca62c427c0c19d0c453dfe65c8b1c9efb2cb47bdccb916513de607085d90acd3dde65c8b029eeb2d3465c8b429ee70c2c1c2843a9ee3054c0738873111d3dbe4978cdc9edb145c2a3430186021e927b5c6ab16c61cb45c04f69884610845c14f678f9e0dea7b2c38d0fb13d8e36d87e89ec316947afc3a50fd53d760a78b729eb721cc42c4f598a7212a27abc0a9014a19727aac6db165129f653e801f003600744a34f53940a290c53d8abd1646085c1c687d91e8e26f27a8c31b125d3d067a081509e9f0e943f44f4d845e) (q (ReplayFast.packedGroup 6 0x42c6089813ea15f313c32d50ad86360f9c5498a77014602a43ec89bd1386327464d834b01a215fc23090ab895629ca854c8db191e049a853c04d160942964b883e3214708345b9509386360f8c1a5883f016e416e4488152a0b3003400885589fd32f647f04f6382ea106c82d8abf20b23d8c7f4881706360f9c0d783b911ca235c1a580e11fc62a9a7b1d059157e424c8518383102a1dbc3bd8b2d1ec62ca2851c81521430c6c1f382df076e239446b909f944e2c9a849d059157e29fc5048a470b563fa4849509d8636274c4e688d7119e23841dc83b703ee1be414580650426054c06d834ea127321c842c31b07ce216c4308891210a39143fb85f50bee354c5fac3e3055a2fd446950858636274c4e688d711c2426c1dc5059957e0f9c597838d20b1416e18d83e70bda39144e688e107720edc40a881705be416c2f68e45139a205c3198635102a0f9c18d88e1076e0b7c1dc89d712c6274c46b89190b5621ac84a908514ce28bc42d8b631122054c071834f0ace07ac83250859232425440b86330c6a18b440a82df11ae16ac18d9085071641745318a2b21254266071834ea127216c5b188912131421648c9095102e18d4316881505be235c18d897120420f8c1a5820d01c24174842505b8c6618d42f68e4513a6322c8498ac920b61f62849c5ab2125426e18d90210696036c0a950938bda39144e988d712320c6c1f3886b21260e3452d8a9316c6223484a909982a6038c1a78567212f083483250958aa6036c2b350938bda39144e9891910d6275c4b18c8b11ae0c6c1f387d912e240841f1834b14b62a4c10680db20994246340884ca10b298c515904ca1070e3418d83e7137a26ec62f8c9d11c639143fb8fe112e240841a584e9041a036c2af8d5310b220dc466888b117a1a3c0a9907385160ef2826cc1b1f8718cc8264c1b90c241cc5b141758762306c0ba8a6d15c23f0c7fc8ad09f872b8456a8ab521062b7c20d90851f86205a846c68315b53f0e53689f70c5a3a942eb8b8d1fc62a740ed88150ebe423440483d9058a10f447d89630cbe14ac3e08fc2a11f2b743b38ad8a11b1d3c3a9908b95b61d8c56e508995ba3c0c56d508781be04aa827c5d7209d42161c88fe31539146e28d8546a10729ac51989f515aa2ad420d8ad70faa26f44e189c7183e22dc64d884b102a205c289862d0c6a3cf4829820f042a036417f84410ca641fc840c1db153941fe0898acf0b2611cc83ec487094503664308b631fca419470a856508ea11b46a980d91065414e5358a3313ea3f5c5b1808b1336414c567507b88e6129a83cd0651a0541de3408bc8a0eb21845b18fe520ea419470a507581be035c839cd5308d220ca838c6870d0a20ca0bacc1b02ea2afc53f8a470b5641be83589e3164d41b65948771165541ae1ed841b0636234c47083b9076e205440b81af05be144c834c84112b218ea82cd00d164d3a9e5968763165505d618d8c1b1d4e05d4565905915660e2c20d8d5aa0cf3f946a490658aa2154c41940bd817a0422831c8db191e30bc46c8c9b172a038402684732082340432a84aaa0c30804150505995960e1456585ab20b23f8c5a7505f8c5a41762cf8fae98a3040c6285059952e297c3ec89bd193a106c225c44b1ab905d67538175183540ae07180db1aa621645bd88530462014412f4d5b87b640aa0bacd5b02ea416479e8ac8a0b72b041c78a9b0c5a044c2c98487157211cc3ea89bd1386325460f8c9b0946193c2b2856d0f8e0d145e45059870a05d282bd0550496164c323901ea0ab092c24b901ea0a711cc64a8c1f1792410435886830d023f9439c877ca0a311cc2b450458146029c131504188e615943e38bc89faf0b64171825a9ceb0b7c5c146938fb226f460f8e7488971f6440b86330c6a20544de8c9d2042238c60f820d005e0c6c82088e3183e084c1068217005e0c6c2f58fe51fae21745b1892f0eee1dec16f869308960edc1a38568a083372482085510aca112c4975041907620dc448886502a60b7c1df503d8fb226f460f8e150ada3f5423a8d52a05b21845b18d531fca11d42b64e7590c221945b18d531fca11a441b8dc98aa6036c70a44698aa211a42b241759ab640b4705862d0636106c1ed8815205605d43908e75201a278c7208ab111a632745a0811311c223d42c983b91f3a125424b81450e8e1d446e44e758762410481e41758636106c1ed8d5b205a20543af8e0b0c6618d43168e7512e2234c46e8c9d11c2271c47a83b9076e10f421d814502ea0b7c05282fd06160c143ec8b4b143a296c3e088611aa6175426a90529ceb356c8168e0b0c6a18cc20d88150c5a0ec440488071d22184473a875f07b6106c18d905111a6237464e88e1138e23d41dc87d9028a41147ce50538a2a151a828c21707b6106c18d85ab20420d2c06d905111ca23dc1dc83b7087a054c16f80a51122292c42d5051842e322c3ec8b38a09f0f64405504d989e195a824d031051540b618d85ab14ce28bc564841b07b61f6440a8817137a18d43198c9d11c640841a583b9076e036c8004d5ba05a0e146ad503f81b615a2814ce3914c9356e8168dd9207e0c6c1d890411c1618b440890491ab6239447b902910160f641dc904b828a173a814d03d0e421d7c18d83b10c1e18441ed8f0b08763904185904b143640a45c6504b9926) (ReplayFast.packedGroup 6 0x106c40a90eb11ca322c876cf3d0fb143ae1df83b905560b7c7f28b62a1cf13a45c050e196c6429e45f828aa0eb194431685d720e9426e2439097895229ca83ac31b0b9e051420d83db07722384479838508793fa61ed83b888970e347b289bd193a112a5f8cfe917e2382a7f6c20d06992fc618d8bf115922aec1c78d4301c226f464e8fec97e318cc31a838b17e229dc51f8b151ffe350a6b2c31b07ca35925f8c38b01c2401c5f88d5b8636356a803c0a9014a028c32f812b1106257a5f8c42101c20e2c319863506362fc450e8a5b1f76401c48c88d71a92425c1a650078c6618d42108bf114b6219443d80e10716401c1f281d72042217c46d80bd191e0492803c62d0c6a18cc2108bf1143a296c4af80e10716401c44080e10716046c8268103214e049a826c5a90b19401e18d8c1f193a42541f1834d041a41325f8c0e107160c6c6a18175137a271460f8c9d191e2fc41a6820d20ea00fc01e81269fd33fa45648abb1c1628bc4f88a67063618d4319841b102a3cf41ed8dc90fb226f460f8c9d11c6357481083b703d60aa416f8c1a9fd3382c31a86331fd229dc51f8b15071a401a7f4c00b083620547f480a9014a2a4c32f8caf1ec93fa67f48c8b1eca235c4f18b389fd31d7c316831b11ca3fa41f28fcf076e0ee45a78ab10502051408985cf0baa164c3ff860f08b2147424c904709a13fa647b88e50c6618d42d5831b07b60e1421d843d07720bfc3298fe914b62d8c44681532136309484a4fe98b5637247b281531386224464d885b008600f42548a3a9f9f0e343ec8ba1204105d61c68fe88017002c0ba8fcea1730fa43fb82ad076d0c063b783009f77108c2108b6282eb002c0ba8fbb15a242e456a90e11c16175c31686510c9e165c5e18e670b161fac2bb810301a2121c1c1812f08c22a7456781251e8e128a870cfbb15a22b548708a9d18ea276442590e6a1d31d044e450e78b2e1fac1c190e388364372870cfbb1ec22b4285cc00b15be05d456a90b91c162ad41cb87d9138622dc4de88e318be16ac5358a3313ea18d431990e10be217cc871881521be2d8c4468b8107d21fdc15690e5876e0eec1918152a1bf0e5c86f50e394d628cc4fa842116c62e041f487f705660adc7978acea1c32ad41cb909ea1bf0b641718261009a2b3a85cca9d1f762b4485e8e0a9f773f3c55a8fbb072242e454e8adf20bf106c82f8816a1733eec1c98ab49f772b5485c8adf08363eec4ec884b102e18b482e8a9d21bb0f840ed843c9f77106c7dd8816a1af29b400d801f003a26627ddcad521722b7c2f687f907d60fa43fa841b102a2b5431986350e4229ac51989f51f762d8c5c0873f15ad3eee3af877b0eee1dbc56c8adb15ba1a5436d8fbaa1732b542f6909f8fb226f462f8c749f771c5c3dd8c492171002e005909f1f75432662f8e44a13f0e1484f4edf8bda3b7a84fc00b213e3eee7dd8abea13f002c18d817507ce432458c841b213e234c46e88e113b20ee440b85af1c89432600581750836314c5028a7b21921f645918c5314f6290c50288c31fc6435c55250db961e1d9c589509389ae195a0d8c1b1034e04a27b1c1ad2125002e7b185ab02ea002c55f841b070a321653f8a09148e0c6c1f390d913a6273446b88e106960ee440a8817190e05dc05b90a1035e321286cc31b07ce39143fb84e917ea40740bd81850772433e1a590cb91ae239280ec5f9107e253a5eccbd9069539d627485f912a23fa4035400b9ec616ac0ba841b00162aec73a901d102d42b600e8956a03b0e0c80e8c59159140761c78ffda17a2a6a73ac817118628bc533831b07ce18d43198e7513a6273446b88e106960ee41db8815016e400273ac6330c6a18b44618a2f13e2299c18d83e71c8a1fdc2eb85f10c9e39d43ec8ac90b2e399c2bb858b01a21184243834b1572236464d84a29ceb0c6c4de8c9d11c625c41db8815056e39d2005c385001539ce05b80e6996f00744d94897a17a2ac2005cffd0b560c6c1f388c3112e002c003c8171c8a194431685d706360f9c65b800701463ec47338bc314c603440818e730251001e72286510c6a18b41f387f717ea17c4461831b219e20fc003803f007a22447d8815314560ee4094888311c9230e18d83e72039225e2d5831b07ce42b4005c9d3139a220c46b88e117de25c41f1834b07720edc40a8817041a02dc16f863502a6223c448887310f6230c073810905161be446788970016434c05280a3025142b62d58e450bae42b440b8e4507ce18b432890cb196f32dc7d889eca197432486787d914b53ff68658ffd21b1407677889d3139a235c470901ca1b328fc53b8a010b560c6c86690d521af434c40b50d59de2333477450d38c6618d418d83e7219e274c4e688d711c20d2c1dc83b7102a434606a9000a19f18cc31a83e71c8a1fdc2f88bf5170221745b18993102a0c6c1f3877705be1dbc1db874311ca235c5134bf586362fd27adcf5b01cd433662190b4a19729dc50085ab162a0e343ec90c986360f9c4de8c5f193a238c7228ef10772205c2f886352125431e4eb89630cb13e7e2f88f9ea17f166485f50c596be1fda861c77116814306296865ca17f044c1bd8cfb06fe0cc4199857708a6012285ec62d1f6142ee37a828a823b00b4015811d024d42e62628546a16f13ac2a350b5a0ba2a8a859c7d91525))))) (q (q (q (ReplayFast.packedGroup 6 0x382c64388150c6a44b454e862d0226164c2438ad708e6414c83f84a70ca60964220512d8836076c6d0844107be0f7417f8b631fca2e04299865ea2571a3411886b6a1bf001c56f8f3d000e2b7c55a911915aa1f544e3884b138a323c4e188b70836382c64388150c5a18bc31a8ad30c16172c86f8a9d0b3244a62bb912788aa4496276847ea1bf156c5358a33009a076c6d090df025604a41ef8b63016a21c40745119800e2b3a87cc9071702085475750dda01e15fa86ace3d0cb5433e71e865ea19b214c42c50c983b6039a85dc84b12cd428632b81a90cbd41be2a785649d4307640c28658990b16642bd444b8c1615ea003c31b0016112c0038a47141229fc55f8ea116620f9c20d8385190a2c2c40b8c87102a428485d906f13a627344ec88d711c2212c81083b9087a06bc87c81dca0df29fc5238e450bc641ba642c38508360f9c18d855b1c1618b464285970b16417c2438e4513a6276446b879510960d2c5e6843b01a209642be8461094e2bea85dc3e706360e2c89188d311ba23844ec83b91c8a06bc2f19084a13b07dc85d505f8636175c2d78e6707720344867500791ae0d2a461c85d118a0f9c18d88c29ffb1cec3cf4ea1957e29fc523831b0762207c596841b07b60e1475088f711ea235c47183e312e20ee41db88171ec7321c40a820d035e0b7c5a8cb630ec6429a003c44b000e2d4455d841b20bd2d460038b510896106c6298abd102e18b47fe811b070e437488888f50bae4322003cb510896001c20d8c5307ce3d8c40b862d0c6a18cc86685ed1c8a205488c90070636273447083b705be0ee44e988d7223a022c42d8b63118a224484e855320ca054c1069098a19b3d8c86650b58c5a42d27b1c3e70636205c7b185ed2246434e6668e449ec70e2c7b1831b21aa314c5008a3f21a5448e1c58d26a23341745155007a0ba298a7b8d05d155d3d8e53b85ed01c2401a461cbcd1ec64462003cb5107ce112c18d855b1c1618bc31a841b22460e14461800713a6273446b88e106963dc41dc51238c5e0e2c003838b2243276442590dca23f0c1c39e87a0a23b00b4017834ea237029c3d2504785021d7c3b7828b118a21745459047150d3cc60548f30a2330ef4106828a9fff1cfc3a08b8096a3112c5a8841b1ffe2aec82fce0b0c5a356c82e8a9a9ab70e1c6ad4fff88962d4456583b11c1618b43178abd0c16165c5e185cf0af606fc065900f01ea05aa5a8c44b00162d447ff8b1708360e146ad905f1565409e1d28bf2a02f08bc6614fb9809a3ee27ffc31b103e3ffc813841b07b60e14185843b11ee23d446b88e3069625c41f183b9102e20546438177041a06bc317876f0ec6290c53d901716c53ffe7ff91189c6f044c2cf8e36a23316ac18d91191c1618d420d83db070a0c2c40a843b0ede1d8c47b88f511ae238c1f1834b12e20ee41db80b702ee08345e75119a0be2aba7ffc38b08363ffc46b8d5b222f278c5864fff91ee440a7dcd015095211942474b5196a23ffc7dc511591fe256a889c38b1aca0f8c5c050d188363dce1ed8f729fff3ffc20d88170c5a18bc83a50279b8e2c827ffc00b1ffe112a800c1d117053ffe1c5881f08360c6c40b8815190e18bc31a8a4314f62c841ed91031ffe1dbc47b885b11ae22446b2834b01aa054a5a8c41b16a2205c3169001102e18d46438815152e297c2d5831b07160f6c8818fff11ee23d446b88e31aca0d2c86883b696a3106c40a844b07621d7c3058b89102e18b42cb85cb0b9e15ec2bb84ed08aa403c07a80ed16a205ac037809b0126409c6c551119cce403c2e750fba1f6172a225c00b08961fc4414510f8a6e195a886c3330fa1442e2438e1ca2132d1c3418b38a207106c7fac3db1e153696291864a8897112c7fa8b31157e382c3168da51f622a9a880c5350e4e1e7a6d2c62d1b4a2c6431c8637165e44048818b28a20f0cc4882c69d0fa1440e1c687d7137a32746b28fe1192a29fc5048a47083620547e48b26a2032cbc1c68a7f1412291c6a18175137a325464e8d6522022cac20d88151f9e2c9a880ca810d2a1f441998331136a12542c9811906ea1b643c4878b003d369608d8b2f0c16173c807857f08c2350c4de8c95164e0e34806900907b236927dec4a91f7a405287fc04d094d3f3e3ba8fcea1fb403c2e950fb8386174a87cc85b113d43de32e84e10cb143d612686d89feb3fd470550f3895a1c5a878c24706f143ae59983991669403e0c680c701f53fd6225862d0c5e3fd45a78b230c16173c0a2841b112e3ffe18d83db1e160ee447188f49feb112c2ad900f1fea0e3c3ec89bd11c618bc316844b06363ffc55e860b0b9e051420d8fe89fff3fd41c787d9137a18cc31a862f0896156c20d90eb148629ec7ff50ef809a12a47de84aaa1d7238c316831b0c16173c0a28fe89eb3010c01e8f5914753fd6225862d1ffa3fd47d88a629dcf0c6c77350759f622a92800cfb115653fd63168ff51f6228aa7fac38d1eca18cc31a855b1ffd3f3e10b8f6a8897112c5978e0b16162afc7e78ff516313f3e55f838d161629fc52385ab1f9e3d944de8c9d11c6106c40a8c8707b62fc618d834b07720edc06d81af2001112e5f88e0b0c5e290c53d8abd16122c8c20d844a97e32fc483a8e0a9dcf0f9477350758bae0c6c316907515922aec2e78145145e27c453386330c6a) (ReplayFast.packedGroup 6 0x5dc479c38701cd230e0f582a90515118e1f387f70e6a2b021f1cd2f0fed07be0f7821c82eb04b400581751c160f8c20d8385147a230c2318b5117ea23cc89f4bf59c8a17dc89885f510ba23141f387f70e4a178c18d88e1208e0edc8a880090515118e5a88a3d08c52d4618d917717dd28f651e8a8288c7193423188c3a2822762231c3e71c8a4364842905f147d0f8e7058a5714322a3c20d84630b4e16845578b1307160f8a231ca8f1432295c231838507c70f9c18d88c313a6273446b88e1179a0d2c1f183b707722054643820d01b606bc16f8865011620dc462904891870f9c18d8e450fee17d42fb8bf510ba2e044c988c30e86289c46988e1076e0ee440a8c87035e0b7c5b148c38636221c46b90310696036c852488791ca420a231c38516262a3c50c8a5707ce0c6c326846313a6273446b88e1179a0d2c1f183b707722054643820d01a202dc0d782df10ca022c41b916b118a2c8414585b7205d118e5898a8f14320f9c722905f21b10006016802b00022fbc85489ec84b31cd43d34175825a002c7058175118609645a8888708c52d464618a9314b628741f3831b16a24212231c8c308362a4c52d8a1d07ce0c6c85389d3139a235c4709047179a0d2c1dc9151190e2c5410681af08c62d8a853c8c308362a4c52d8a1d07ce0c6c32690d9208e234c8534b5193a6235c2ca911284b30e1420d817511862a4c52d8a1d07ce0c6c12c86370c7242144e989cd11ae23845e683e3076e454440a820d16a1421631c86371c8a44c42f385e920e72e048af425982ea230c5498a5b143a0f9c18d8b2304b2274c4e688d7208e0d2c58a80d122d509660ba88c31526296c50e864d21b2411c4798258a08f0f9c18d88e10772454464381af210939d639a879e91870f9c18d838d0fae26f44e18c5f193a238c7318e450fee44c488e834922a23b9c390873b0e4a083446183b7102a1d9c82348c39dce0c6c1f3911d1022446c6a988c3117a16bc839417587ce0c6c3268b4b14ae2864547838d201a3d940ba89bd18be32744718e450fee3b9c274885d13261d0c73a9083876e1bc440a4e75937a317c72283e70fee13a464e838d1dce108c2108f690c6e420c73a48878716221a231c46310c9444e58a90a7a246221e2ce8ab088c72a4c52d8a1d07ce168c5828ab101aa444c41b873b0a6a118c3fb888720293e764e688ff0b713d8e47589d8825b002c7ce8f6315962b1c705859b025931162b481f7985e2342096c62d104228bc533831b076245cc20d83db188a2af431b8639025a2aec2a7917911a6327447088cd11ea0edc8a8881503ee10ec5b187630612429a8bcc3db06360d2c0708fe31535349e1c38d26a2eb208430a8581222f19f433b851909e615227b1cf9d0636002c705911714be2a5c5a6841b07b60e147b151178b3645d41c2911722ef327447a913e825b208430a9149178645dc0968676a2ef208430a9149178619dc062819301f5445e410831b22ee445c1ed89e322463f8c554517786360f6c1a580d1229145d62cd838507b6106c5478a57104218b418d83b122e62c8431b863922ea234c64e88e111ea0edc1dc8815087616dc16f8305119a2d8c37c81f7214d45d64f18b36a2e7181433b8807101606548b8c2cd081545be733857d0c2645b6229847ea2d718042bd505181c241428b4c7711029459e0ca86770cfa14642a44e5b842e396a8b2c38b108d458e6128568a1c3204c6e9876716793e767ce8a67145e2b245638f3d0836205c8a88815190e1d8c56083db06361f5c4de8c9d11c635741db83b9042208640d790e0a2c3036c838507f8c8a190c80f4f9d870a0c6c83f4f639ec63e728afcb631f7631ea451cb9511454576731879ea2b7045c07d5159807a0104525821704bd455e0708d00a2ab16542bd511b8152446a8a9c595229545462108c7aa29f11cc6c0514da08a085c5415147832619f2330c661228d452e01a8039140618542c04661815a02c4330867ca29318542bd5147815a02c433d51438c0a18f433b511980d624b284cc31b07ca42625becb7d1aa541fe70591192286296c549841b20fd451642d8b6312aa18ec2a78b8108de17842b251438fae271c8a0c84b227f106c7ce5119870a0c6c5a58a5714322a3c20d83db0fae26f464e88e307c635741a583b9076e321c40a820d035e02dc0bb82df0116216c5b18833118a22441458fad02a541fe12c83db1ec723dc47a88d711c60f8c4b883b91ec60eda7cec3db1f3517364f18b1a84b30f6c7ce400b8762001c55a8ad504b244640058e0b0c5a18bc56985cd18ea2764425913b20fd17362eb85ed15a2165c7338bc30aee162c0629111022203d4097816b227a173428e8c7ca27b1b6c3f6513b8722438a89cc5f3226f0fac3fc50f1866243c2800c5390dee3e7c32e85f32001242623d890910b1002e12c800b226b1fc4415513392be388c7cf8d52a2630fa4897c73d0fed44b632b8e3d0fe9446612c87f11052002a86fc46710653ef616c82e304c109660038ad500162b8412c841b1c1618b431a8633159e205440f8add0a722ad41858a6b14661dbc3b3884112263ef483fd05d15393ef6829804d11ee1e547de4d858bae3612829c39103b6110212cc00715c229ac51989f515aa2ad456f90df15a244643ea89bd138627144e388b71936258c4258f3d0836)) (q (ReplayFast.packedGroup 6 0x5400b801913be26dc612881f10420e1c07089ff141631443f187df22c6255c831c21720c60d328b1c075006600dc13d827f05d20c5a628d1c51406005400b801913be26dc6128821141603840ed881f004e0e1c4ff853918a223ec88191e298a3323c4b1812518a21972612c015002e00644ef89b7238a280c61287e70fd2283c2cf838313fe263c23980e123de458c1d189f2a2c727fc18c9035842e40d2612cc25141d40d62398bc9069a1f1c8b14c25a38a280c00a801700320c6481a8c251436477c1ed91e2a06b0e0c1c390350fd530964ff91c5140611cc00a80170032277c4db8319184a1b7c4b4868123da263c07091ef0d521c8440388090bae0f6449ec93d0ad947be18c897312ea30bc46e834b209e15b28f6c59f23d30eb43f54c2593fe47145018473002a005c00c89df136e0c644ab8217061630944b98975192a30bc46e89a106920f6440588090bae1c846ba8a0b0c0a41bc4a34c25842e11cc18c900917921c843e388071012175c1ec8c25069136b6185825a93bf006400b8015135a47bc8f489df238a280c18c8073006a00cc5078dad0fc247cc50585ed23da03848ee89eea3e7006400b8015104a009c216873516d2284c4e986df2123467c4ab4dada3de1fac1f891c51406283c23991e913be0c6400c8017002a4244013873523e61b7c4ab82171b5a40228f9c9df07461b9a8f8c7671d6947be8f489df238a280c18c8019002e00542cf859b13fe263c50580e10bda283c8f6c019002e0054239856d127624fc5ca88dd069a085c4f986e10dbe009c48d8968a3d347b48f489fea3db0e0c1c389ef23d700d401990b0a3d3277c8e28a030032005c00a859f0b36263c505838b0bda27cc19786e10dbe27ec507802712d20f9c48d8b5f0ff1277e00c8017002a277c1c187ed0b3e472e1c3898e93bf283c8e28a0313fe11cc4ef88d911b62e5461791cb23d227cc1d187ed0b3615b42f68a0aa3d3283c8e28a0313fe11cc10b86ad23cf1f1c2b451cb93fe277c46b89d311b22e5450791c5140611cc18c89e913c2006400b8029002a038406d80e313de167c3f683ad12ae0fc48e59009109a17d43a086850d0e2dca4efca0f238a280c18c8019002e00548f380e113de167c3f683ad12ae0fc44ef51e786320fc41a551e59cc635d28f1c32f1299478633c87df0ce928d651a834aa3bf424450751dd828604fc0dc81e2a3b7339432c51d9864e27da8ebc473042e25ba8eac3710db1474e2168026a3a311cc4d64c25984a1592848c019002e005436d86e112d2255c84889fea39f038c8e6c47508da2dca8e5c019002e005463a894d065234b44cc51c9919a27328e3c51f0ba547162cb8e78a38706f40f151c18e820fcc3fe4dcd843237328dfc3ab237b03dc1af51bb87b20d8a48ac915095146e6203840900fd46de20184051d3201fc27d8806a36b3fe4305880b100e100c20284fb00fd46ce2a78f78a36305842e951af93a61fda8d6c93d0ad146ae0c883d4a3530f4415f83d6a34f1e7c8d2cc070fad0b6e16d81f10511468e70383d505e23bd28d0c30b0f49467e1f88385233b085c8c9519b8d061d8c35491999be6465e64a89a0a1f314ec87c892aa32b0fd40ea8442a32721fc46b91918d56463e3e48348a2eb1854403880b059a45d403f84f7231b19cc33e81bd03c145d60ca819922e9462e26c8476a313228c35451879502007400d89b496e308445b85183902a39a61178e689fe31a547f8497787ee241e3a087f689371a1c18e892e885b1cd43408767102a126c35a89791b46317c4d187f7085a1e8224dc767102a25dc40986810e6a010c24d850f2306268c4d0887f1b46317c5e386a919a2330c3fa87f7088e13940c382b522fa241c487848c920f139411781e919161054483883308ee154c3ea88cf15260c6419f8a6b230b0e7c1bc517d808645f28c1c7671026143c24d8043102a25dc0da86810e6a446c3cf8861108224a448991830d522e544ea87f509c2193c29d51838a1e4606223848c89371d9c40984870ece18b424d911b134621fc645891b14ee1f54549917f8b2e162a24dc7670e6a45fc3d0849b19a22e544ea8815085a1fda8bfc0430ece1a0439a89a3134221fc62f8bc70d5233443fa87f7102a0ad4238818712ee45f65c0915ea2f716542bb449b80861d9c34087350f3e1e8429a849b0d522e544ea88150fea1fdc4bb915f22f3061c1588b8092ef1d9c39a82e105ae330c4bb87a0a2ef0f9c2f19173869630942b3516b8d2e1a644d8515f8a1e45060da8b62a27f09141d1827aa247035418f834aa23b0fc41c388d710fe0d441a480dd01aa1f2418e86ab0d5a1cfc3a0846716e52dfe3448b7e9e4b1f3c7925113803a007c02350d98c6e338a855c38d201942a63bf86d2a14f00d401c8580a10b163c841c52318f9417e2538a3aa09302a405190aaa08f18dc4094f65937a3d92817c54f0b752fd60688bd89743208c40544638c2a1804592412d825a05d4563841b08c528f646183b688c728bc4f88a6707ce0c6c51e881722a22054643876308c6274c4e688d711c20edc1dc81af10b6022c5b18891118a230c1a7909901b6054c2a788cf20e22b025a8c0e11a862e841a54a3d945e299c1f3831b102e454440a8c870ec6118c4e989cd11ae23841db83b9035e216c0458875118a230c5e6834f016e) (ReplayFast.packedGroup 6 0x39b600b801500323c544cc8b891406277c8a589b71cda1fa48f5898f1e920dec1be8415045e26b400a8019002e283c0ed80e108e6408c68089f3259a1b844b480270a72330c65889810bae212c40583d91e15408e07088811106307c47b8e1f209e3c2a7a4c1db01c2283c8e589df020604944408c95183e27fc3e884731c3e19fc2eb8f490d5139b600c8017002a452c4db881f004e3c544cc8b891406472c50789df23d6263c07081db1cda257c4b388831b46212c092810306f60df420a822f0882330c1858a13259a27ca736c019002a005c8f5898f03b6452c4db881f004e482c73689df002a005c00c914b136e2e2450185d9128e1f442eb91eb131e076c78a899901c2207c8e5862d0c9e173c2e59163110a23e40929103020625341bd859302ce109481151638032005400b91eb131e009c5078c9b173a48443ef89ff22c611cc80a8956a423283c00c8017002a1fb42c584870d7e33244b4514b802e005400c8f1513322e2450191cb0bda34b44e9891923d6263c853d2530f9635225c4d1c5171139b6908865c9713005c00a80191e2a26648e589b3171215e42eb86151cda26da6ffc41f17052e2600c8015002e26cc853898f141637fc00b801500323c544cc91cb13be2e241bd4dff9416006400a8017214e263c78a89992396452c5c4c415171226dc1f88f0b191b323447b4b89a396006400b8015246e2e244a385d70c5e37fa8a5c0150032005c78a90a7141604644c781db244627144b1914b136e48dc5c489470bae4b3e3178658a29726f462f8017002a00644cc807500e61fc4209914b148a34b2911d1cb0fb9452e1f88a0b141e277c00c8017002a26f44e38c5f1096360c78589b1083625341e7829d013e132c32392231a59429e00b801500323c544cc855b00e600d401987d5137a317c2cc8143027e429c0dc85d703c6452c963cd2d136d472e1c18019002e005478a899923964b1c50f838323d7167c8f54f1593be3c52966c033006e44fe36f913ea58f0e0c4ef8035006e4b1a965c9df1f2d47d601a8033082a0ddc8fa843ea593091475692bf04ed4b1e1c492c586c227da75cc3d91d714b0e2e585270e2d4b060d381a9102d4afe1758316a57b044c2ce8c98a577212c49f52b985ea093a95bc1db01c2049295ac2f7049d4ace18583f11d694ac621d92af8fee4ab662f88f4a2a7454c4dc52ab845e0e02954c24f07014a9e4ef837907024a9608983aea547175c3fa52a198be2da294fc2e110290b5617082d4a53b07cc0f4834885ab0b5421d529b8a0614fa94cc9f713be00d401b91baa52f197c282853ca44b48941b1529588ca2dca949c47323ce351a948c9df006a00dc947c40106c54a362368564a51727a44f080290d721adc2888b63170211d460186a9041e13a48328564a513178c3fc52878a9e178c2b3528586164a0e29c87a49f2b0fb47ca528187da0d2493fc2af0875030e06d80c2a4fb17b4722527b8b3215f293cc5ed1a5949de14e83d6a4eb433402752738b3239e2938c8a7043949be28786b49cd739ac47a526d853a1c7a935c5d70ced49a61f8843aa4cf0a8c1ea50a38426428a7b6c3ef1ed949963ec8c890879498e36f87eca4c3175c5c44579807200d42ca8578a4bf18f42c9848720f627fa92ec9e913c2496e40b8c8720d14966419915ea4af0fc45a852558c0215fa929c3f101c217b492752518032005c00a83d907e226dc410880aa49f0d2c46b924d93a634b2831c0e120c5492e0138cb912d149268328b62a48f1d8c5dd52458eea2182028c905109e01440708476a48713943fa5241816e054291fc3f7225d48f623884e1094548ee1a38560a47304ac250853ca46f00e401a860b0afd48d63179233902e16ec20a814507a123be41f88eea463307c2a785690d4a24ba8a5c0150032005c4dc85a3229548be8e289b8a45b006400b8015137216848a5522b8bea1fd2914c449096d45de2a79176a44f12642c9517781c245da912c3d9139d488e00c8017002a175c2e58a44a4430e0c13b50238a3a027a20cc41920453bae2118eeaa43f0e3c5a8521d8032005c00a85d70c0a251c90dc54f0acd334e3b68cd2a43301344ff5217888205fc21d5215938a258c4e18e630f4a10d432f52138eda31a2908c5391359483e1089064a41b0f9c4e7520b93fe14e432f52098dee26b28fbc019002e00548e849df93be280c00a801700320c9c197899913f60f6c8fb51d984320fb41a449df93be47628f1c41b23c5481e14e8718a40b006400b80150bae17b45c489b88d43317c35087f4a407158c1a646a1983e24bc3508564a403075c32f51f38fb226ca4efc019002e00548f18019002e00544ef89b3007200d42bf85d707120f6c20d87d9137a317c3fc881723e626da8ffc38d042e1a0c6ea51fd9a8e26b28fdc2171ba947e60e481c307a547de20d8019002e00544ef89b307120c644f489e100521f644de89c7183e3274471884b06960d2481083b70772205440b8c870876036c0f582af05be06bc5f885af183547d60e68138a3e700e401a8019002e00542bf860b0c2a251c3178a0a93bf277c8ec4c519faa229410d4c25809a26b24efc019002e00544ef89b7184a208462889ef0b3e47d43f091f2a3eb01cc01a803323b947ce628902713dd47be1d287eca3bf1a143438b7a98a3283c18c91c51406))) (q (q (ReplayFast.packedGroup 6 0x472c3e987d523f60ebc4de89c324e6325460f8c9d116e280c6018b7d201a139c23680511e2a413a12bc469141e27a44f08019002e00a400a839f073a4a444d9898f136e1f540ed89bd138a317c4b192051c02197c3fa91c10ff218d427183f51705027e6338d4f093a283c00c8017002a255c34086b308d2472c4ef89e913c200a404f809d049e0e040818113131e40ac0ed839f252226cc4db87d5138627144e38b9d191e212c35b86b5102a204c094823322be095c52291951ffd027e35992d5093a283c00c8017002a255c34084692396277c4f489e10052027c16891eb131e40ac0ed839f252226cc4db87d5138627144e38b9d191e212c35b86b5102a204c117915f0702291408187410e7e04a45c08257232947ae00c906b8226489a815c017002a00644cc8a0f12ae1a044ef898f075e471450180e1201a22044bc91eb25561ada806ca0f042e325464e883118060d441a682b907de4b6224ec0730b56006400b801512ae11a48e589fb093a27dc1cf839d1366263c3ea89c7109639e420d8dd91b4210f43bd81cf24b912764fd91cb141e278c64e89bd0fba287c00c8015002e39e423483a5131e23d42d589e913c23684835407380e627ec24e8e7987b64a6224ec019002e00544ab894700e627ec8158a0f0d0211a48e5900d13ee0e7c24e89b305661f544e3884b17f9127600c8017002a255c4a38073093a27ec8158a0f08d2472c4f489e100520e7c1ce89b3131e1f544de89c3138e325460f8c9b1096300c1078e791406153c2b48d0301be035c2748d5316f626b48a5c04d229539e673c89fa893b27ec8158a0f0d0211a48e58019002e0054353900d13ee0e7c90e89b304621f544e188b7093940365078019002e00544f1831b201a234c4668a1f0a9e48ba90ec9fb141e1a0423491cb0032005c00a839f073a26cc4c787d51376271c425921d137239e673c85951b42282a90eca0f13d22784014854f08ea11b44668323106e21642f2814b03aa037c434502b941e006400b801508d2472c5c489f7073e26cc3ea89bd192a27245e389c71096270c5ce8c1f073a263c34089df13d2278401a80370836382c609862f0c6e18e450d8a0b1bb21dc43bd89b116c629144db88230e8e0d8c40383d90c2a10ec21e8a0304a607549454b8987b60c6c7204073802a006400b8947141e255c3408469239601d40398415171210942808315244a266410b902b178e47ec4b98975172a287c61788dd13aa0e948e2881716d2263c501862f136e03845058351243a4942815c7212056205c40a862f0ebe1d9c5058a1b104a31e2815c017002a00644cc895708d2472c4d983af0faa26f464a8c1f193a205c3168fb12056280a912c469141e27a44f08019002e00a400a839f252226cc4db87d5137a317c40b88150c721dec5b18861148a1d0439f8d5307ea17a43fc4a45941e1f544de8c5f192a1a048e589e90052273c4e486a90fea0fd42728b8080e7005400c80170d6611a48e589df00e600d401b92d502da291495389f7073e4a444d99225136d4a9e00c8017002a255c50792a7183220c2522c01500e61acc96a816d0032005c4a3846923961c845228999254e236c64e8c2f137a1f7450f83a5238a263c50180e10a9e4a1c2b389b70bae176440388211415291600a8019002e251c23489df073e4a444d989b70faa26f462f8a4507a14a9e00c8017002a255c23491cb141e277c19c8217254e0e948e2898f140603841a883d907a14b6650789e90052139c96bc46d1e2a354a953c6b313be005c953824f05de0f5a522c3d90ff2175c52285e30af226e296ac9df002e026408c92a8a5a718e440b52d1883645a224ec49d135935666ac87f8a597145c24c52c5842e40d43e48bc8a56f10548b4449d9e22127412f52118a560bf43df51f588ce1a143564f1593c200a418f831d16f511a600b801500323c542344e6d85fa10ea234c99908d226b25c4c427084a027a234c4690032005c00a8e6d13662e2450191cb141e00cc01b84730fba26f44e38c95183e32744258b7d13e609ec122827f12d20bf43408d471792084410c90a701c20d1c4f791f5259504160818104a41708bc13d51eb8032005c00a810302264adc4c7516383b60492372cc4f0a7d11a64ef8035006e4b148e58019002e005473689b30fba270c64d89bd193a307c64a8a0f1712280c4f080290dca286c81589f30dba27fc4b484730d021aa45e482b70422429c06d80e101c6458c27184e908d212ac5bd884f009d458e4f489e100522e046a9885116f6013c8a5c489094d429e64e8c1f13d2278401485690ada1f2c7ea84e91eda354a815c019002e00545be89ac80a3283c2368475042e27a44f0802901c2014481582b304c5413e507821713d22784014834d1f2a03848154b7d941e085c4f489e1005211cc5e4904120121f1c3e486870d0a13a42b48f6d1f2a2df2372d1cb0032005c00a8e6d13661f744e188b7137a327464a8a0f13be1e5c82789570dca085c1858e5b13c6096c4d8894d045e1a541bc8427084a027c5f3c78917cd413e3cb8e6d0dc6277c03a8033006e4b22736c019002e00547368a0b209e26dc848c8211db9413e7368a0b002e005400c8f1513324244412904f004d42467368edd1415413e5078019002e0054216873516d6284c4e99023a59a42427a4c5ed214d) (ReplayFast.packedGroup 6 0x34f401387cf100e3a4c4a38bfd104226d450791e30c5e20625fec80d1a7a009c4d98fff0faa27144b1915517fa26d2806c2c5062d3ffe1ab8fff133232744de8cee9d2700544068d3d004e1f3c0498e930c5a283c8f1881a9fff0f6418c80d106ae266478ac389069537462cb8f229a7b0054023804b1a7a26d46e88807101a207c1ec89b323c633ec4c78ed1872a076c9324e938b9e2e9c73cc18f02d5374600a860b1a7a024c023804b012e192c2c94d9f8ebe1b6269ec615184b208c4034bfd802a011c025859319f618b44c78dd11359283e00a8a0e97a311cc6814b71832205b250fc5052281286e1c1837e942f1a5436c4a0f8ebe1d9c518896894170d7c1b183a9044d27ee00a804700922f5a4fbd1e511f127be1cd82268ffb0fc43fe49e988ea11b45b849e18c162034768857e93bf1dec35b48df842a083c5b9457984220c741a6446991be15a203bc0e1185500e608c837a806f0e8c37087ee80531f2c42640198dc22f4200bd0d3179900565078019002e00548e58469005227bc1d2839d074226cc4cc8957042e1f744de8077142e1a0c8fd872f006e49cc4dc4037992a283c3568c250ac2038c96c892e806b1a543c59206806708bc04f402988d200cc4fb803703aa073c01a929113f639e42bc91cb0032005c00a839f1366283c1cd89570fba271c42589bd192a00e44f489e10052106c643881508760b64420830b16c626743be8b811b2e00dc0ed8a0b006a006400b801522a501d630a9154806f11a401989f7006a4a444fd8e792396006400b8015073e26cc3ee89c71096367a01ac03313ee277c01a8037237601d2509c92b13ff013480a929b094d01d601c8a130032005c00a89b708d200cc4fb91cb073e26cc50787dd137a317c6c18075136115e68e58019002e0054234803313ee0e7c4d98a0f0fba26f462f8579136e27ce3a083f30fed15e600c8017002a11a401989f70736255c18291cb073e26cc3ee89c710964a444fd8e7917f900ce00a8019002e15e48e58033191647cc00a8019002e48ba019c03300ef00e4509807593be2e42019c0150032005c2bc89b913fe0f641ed894d238a005400b8019023615e44dc89f3136e274c47b833908d201d403b83af1436282c0ed80330eb220b440440338072284c12291cb13be01d40198017006e1b7413c82fd062211041518d3c943701d403b8a1f101a202c411875893ff283c50b89d311ee005400c80170af226e408d89f3136e0ce401c8a1308d2472c01a8e93004e3c544d983af0fae26f44e28c95191e360450d8039142609144af88f7002a006400b85791372472c4ef81db1e1610541c08103025227fc25092610cbd3c5600c8017002a4b3491689571f22282a749c0150032005c2bc89b9238a274c47b80150032005c2bc89b902360ce401c8a1308d2472c01a8033006e0ebc12286dd04f20bf422181db1437282c50f915493e70ce401c8a1308d227cc50d89d316d1286e234803914260ce44f991cb0032005c00a8c8b23e6283c00c8017002a408a4f9ca0f0032005c00a87350e56286c4d8877f0d2a27cc501c6dd198127ce8e283ae8af3038450791cb0032005c00a857916fa32744de8a0312ae3c5461589ac8af3038450791cb13d200a42bc82171d2624ec49f8b9511ba0d341a887c907de27cc3568a0e9d27472c07085791e2a3a4c2b44c2b88e630ac9624f15941e085c3e5834d11b22e5481a89fe9d2747dc5074c25941e27a40148c1f193a0d341a887cb07de15a44f9c47525ad15e68e589f3140626f44e28c8f0af1280e00c8017002a11a41d19223136515e60708a0f0032005c00a8c1f193a30941a6821123a2307c64a8a0f0032005c00a8569214e1f1c8fe403988d2472c5078019002e005401c825107460e841cd89b3131e26643ea89bd138a307c64e8c8f0af2280c0708b7d184a0d3400a8019002e11a401c839b13320e8c4d983a1131e15e45018a0f239609443ea89bd183e27146478c9d01c22df46128f6d24ae325434089e913c200a4108903d1d26429c3544e93941e27a4014847508e62e0441f8851129e014c09581db246217ea612c0e1141e27a401487cb0ad211d4239846d1e2a213c6a9805303aa04aa5bec3ed04320d422bcc0150032005c5be894708d200e41d0898f0af2282c1d189b324c23a4a5bec5791416006400b801508d200e41d189b30faa26f462f839b133248dc4db92051a592916324858c8af3006400b801508d200e41d189b30faa26f462f839b133215e450fc019002e00542eb8615258d1276081838084af175c696409f860a085412d407388e643fa028c7670f4900e601c80350032005c00a807300a2282c04f92551371027e5078019002e005423491cb00e60144505863d257a027c1cf89b30faa270c64d898f12ae095c90c925e84af283c00c8017002a11a48e5807300a2282c31e92bd013e0e7c4d987d5138a323c4e18c9b137a325424e9291136e10b44c789570d0227a4014810313fe11cc5e4804d1a8e405415b81270e7e1b9406f9118813f006400a8017131e255c4cc83af238a166c501858d01c2040c8068881184a049a028c49d0032005c00a895708d2472c04f877b0ef2095c4cc8051143e0e948e2898f1406076c070900d110240da028ca0f0032005c00a8957093a027c3bd877904ae266410b868108d2)) (q (ReplayFast.packedGroup 6 0x1a5c36d891b09a21d7c6b0c59b150227766a08812923702c4057806f00e238846b642798eb619fc2cb859b14ea29e4540827915121a54546872325bd09e63ad8a750b362a042cb8a7904f229b433f92d90e221c8439a8a99101a100453889dd1bb109e63ad87110cfe02bc055806f067209e46b886950d3a2a2411585971ac229d453c86a90d5a246c3908217153229a440387e30fbe09fa6b8ca8d06a6393a13cca750eb638b403887110eb64b849718a7908e625d446e897317d630bc4b58bcb067203842b4856d0f96166c54085390bda405454c8a6904f21a546b88353069d09e63cb871100de01c45448279151a1d6439192db100d09e6544875b00de1a74115901704f14b8e94c857ea5c31d6c2cb806d0672167c080475b8e2201c43ad8a79253215da966c0c50b1d27ae956843c8eb727ac388867f01222a149668a91103e209454c8a8114ea17b496a875b1a4a1cac54692dd8d3a1a6c4a18499022e163a3adc0b1015e01bc03886950db61d6a966ca850cfe4b3453a92dd15024b7e4ee8db0a5bb1c4405880ad0cea18b496b52dba5b62a04410842d15314b6e33f92d98ece36c296bc9dd10254b5605880ad011e023404880710c5a19d4540858b0b1a18bc6a0845b14fa13442e7869d0196250a966ca8513d61c44047808d01221cd43918a99151a208434e869b1502250c4ee8dd914e2204c316862f172e29f2963c62d1ba5355e0b485d297273a342f689a118be39424f5c71100de01c45c98d571532201c3ac869b258e27ac53c52c7950a2e4c54887111aae2a64403872113ba1984540867f14ea36c629c84730f3e465c3544d5797262a444ee8a850cc22a04388867f00e21cd42168a890d2a1a5c546847f14ea15dc29c8a790f3e465c6ab4b93950a198454087e70fd61c4433f80b1015e01c465686e1151229a453a92990aee29e42398b9315324a9c39087410e7e1f043af92c70d5a085c6d852c78bda29d43708a6912d625cc5e58c2f22561ad42b69029091235ca5c9ccad15121c444038b930e4233f476bc4871dad4a9e2f68d24a533115c23f529188ae408a945c59b0cc135c60378699067208ac34a8711150a19fc1ec80af015601c41f88a99101620343908759103e1ebc54a838923f635c45345273815a02ac1ce81409fdb0c747f652658ebe3302930c53d0cb9497e07b857aa4bb1ab43e4834ca4af116438b4d17842e345c4f152558dc20e8c3f4525188020ca41e752378e461bea918c84b087548be1be92b906f548b601180fca44b0a7c38e521986c20d740cc9218a4470ca41ae921d87fa0ffc03f5219859a01fa5c2c69d0e0a0b2c5c2875698f70b5c63d52098dbe3072902c7f50ff21cec1f58d52a3fb11942b1835106960adc0f6831f16e547de2cb8576a3e713f40ce807e9f9b15547e651eb865246f28f2c7850c8614a28f1c9030b7240bc40b850d035a02dc0bb82e510b621945b18891106e41c40a88321125d3b0e31787d5137a271461b8d031206258c23a8473205e205c7e18657035a0b9476151d1a396186c7448c93080620227a0c5c10b7206b40bd8f40a397202c40384051925471e2a78b5ca38b2db4204880aa37721fc46b918f0d5946e636e91b784861b4a296c73f0ec905fe7cf86570cb214b40bf8b82a36b1a0c39782830e020eec475898aa2eb34cc3fc915d8ca249928a9c815190e4b0416c8b62a28300c401786b0a22701ac4ca8742a1a71a8c8c750bf8fae2e8c6c050a781e203e40b6507fa38e173a833ca65003a007c00d898ea0af076482ac5ef0cb1413e0cc80fa84f302bc05582790fca09da00ac015236940f600a91b6a06f00548dc5035802a41fa815c01522253be600a8ef8a03f00548ba4ea5802a3a927ffc015217d3cd600a90549e67005480f4f29802a415a793c0151e513bee00a8f32812b005404a4e99802a3c9a049c0150125011e00a8046812f005404b4049802a0122025c015009528c600a8a309d2f005479a4e93802a3a62744c0151d2d1d5e00a87569c93005477d4d3d802a3a22688c0151a21342e00a8d0a992700546494b8d802a2e3203fc01500fd2e1e00a8b8696db00545b64b8b802a2e2a4a3c0e103b615e45be812b20ce21440294805833a06441e947b39ffe00544028e491016251c811857f0092012c3e78d3d0daa25a44b28721012a01143ea89bd192a2f1c1058e9300f203e44cc883112ae09e43d983169d270054024804b0f9e34f436a896920562014724880b0faa270c73189ad128e1c844a18c9316da009c4d88dfb0ec2199c749879e9c9300544028947204615fc025804703320d5c67d80fa9a7b40ac40289471c9216943ef90231a7a202a724c8051c92202c81589470e42250c81b9035136a168c8118d3d8afe066469e50378ea22fe46e85035802a26b44d987cf0092012c01386e30a721b643ea875f22ba270a724c015136640ac4a387210f9e012402587af0faa009c4e18dfb1cc6199c4da89ad0dc614e472486d8a05720144a38577204713ec23f4fff97fa26ca791c0151e453a4e29c89b49bf70054023804b0b25374623f857e9a7b0d5c07d4805935a00544a389430ffe201468880270c2a26d42eb8015008e012c2c98bfd0c5a37ec4d94947802a011c0258d3d004e251c2eb8615136a2ff44d987d5138a258c2c9862d24112ff600a8dd0928f) (q (ReplayFast.packedGroup 6 0x2dde3a388068c531dbc3d2406f80de29e45bb8a710c5202c40568595200a19d2972c18108793b3667f830c9c4f1e4c38c46e5845e0914534804d1bed18a60378a790c0218a2037c6e50b3a01ba701c3f5153317dc3fc46618bea11bc2b2406fa5ca2a543308a990dca156c05880ad0156023c046806f00da02443888e030cea29f431685e30a9e4b9c40b8113073a04ec2098ecd1c4d4b9e13c80ad0156050c0688e14a5cb38e43724e5d86063972971c73d06121e827a5c37b1e960dfa96fc41517d14b6e0708350a5171cf43fb82b10f4147f651280a1083a107c5b1491b883a32f245ac04d072222d2372c661153202c4056808f011a024438886e5152a166c33a863d14fa178c2a7891b1509478e2f180e11ae734b44a1cccb250d246e3308a992516209454888fd14e91b965328a85072a198454c8a250142023c04689e701221b94316863d14fa178c2a787d91c2a26f460f8565102611b48f146e58cc22a64047808d012229d423987dd137a270c64a8c1f18be326c96d873f0e8247f46b98dc30dca29f43adc5e320dd1b963308a990e2229d42398c1f0e7e1d046b9872b151a1cd44718a250142279c2e785cb028a13343728e1f0ad217dc3f987cb0aa2154c42c883703ce07ac4a183bd0eb51b9662f86611532193405089e701be01ac42e892d11521b9480a821b03ce07b44a1892f02d2157c48d4d738f8e1a143438d730ad14b6e2398d4725261fdc3fa86b10d0a1a1c2fa82b51ae547f63ec89bd193a317c60f8a250142279c1f88b511a5a2da423785f723f9393e1f087f69baf0fcc21d4dab86520d8a6b4c5050a261e7a330ca850cc2208c5488821152a02b46eb80b11ad218b433a859d14ca36fc4e3884b137a307c64a8a750b2a29e41ca864d144a02844f384731b564b6c1ec8b5114da1004538841b22a2321c21e843b0352075418491449b5711cc532872110024a4c35880d101c2082c6d58a6c9c2713342e546618cc24a2c54a8e13072a393a709d28b152a4b7c390866100e22a142ce859514ca29e453a87db137a325460f8e1325254b861858442a5bf375c40352dd8db21b4413586eaa5b7375c40652d98d0e086a96bc4ad0b95393e2ce8a649c0702c4056863d0ce9375e30286289ad32ebc40b4d61842e435a5d7c41b14e22dde1978b6180e21f4213cce03072a35a2038cb6115322ddc5448695151a358472780710cc2208c6eb407180e229e45428a7508e6393c13c8a9516ee2a2434a8a8d0cfe289405089e715022ebc3ee89bd138a32544b18d970d521cbc82b92d5902e204c6a9841d083e49125d7cd6116ee2a245d78279152a380c1ca810b14c9393e7278d6196ee2a2434a8a8506a601c46b08a789b9f1c8c6f04b7784f22a540388a790faa2ddc96b8dcf150227144b1905714ea373c5408a8504f22a540388a7925aa1f544e28963137a32545bb8b610cfe02844f38bc91a8e3f4c1a982b70dda3f126e7ca8504f22a540388a790faa26f464a8b7716c22a64388867f14ea351c3908dcf100d4b565bb8b6115324b5454086611b9f208c6e752d5950a09e454a86b300e229e45b08a990e2219fc04887d5137a325453a8f2d1792351c239858f04161c84406811307b209e454a807114f21f544e3884b137a307c5b08a990f9e29945a88a6d0802405c53883831b41405e1b080c51a792d461c78b5101c233da0e8c1d10cb12dde3168a8504f22a54359807114f219fc04887d5137a325453a8bc91e5a164c2c58b7706a53cb622d84989c9f1c4496a4e2d8c6a2192710c2b308752786390879b101a0f6421d407180e24a644f04d37870209ac1bd4d2b8faa2e8c35649e193c21c448bd49e181221c442bf8a850aee34ac34e869b1286031469b8f2d16c22a64388857f150a15dc695869d0d36250c0768a6504f22a54048808f011a03c486b838f0faa271c42589bd193a031c3e785cf0ba61c2438a89e1100e203418d866707b229c454083d7082a3c2a6e7d2d715212d863888b609a4705a41ea4b619a462d826dcc72b0d55303660687d89ae31cfc3fa4d6d8bce1fd269bc69b0d2a489a691cd231a6d358613c8a950faa26f464a867f179229d2691c6950d361a746918943012212646a0c1170b2534de5428279152a19fc69b4d2384f22a5433f8b61150a348c34a8d37951a0d4c3958de09a4709e454a8b61150a18b43f880b1015e2a2421687d5152226f464a8c5f1026205c671875f0ee22a3469187c10cce20a2691c4150f9e19fc51280a113ce1c8438587f50fee1aa435583d9030e0ad427283cf1ed229c25b0ca750cfe02445b089bd192a348c2bb8a79150a351c3958a8d0d2a4b72691c07125312d8613c8dce93bb17b45b0491b98ea29c241ac7351a451d6e0b48a7084f309e4542470f8bc61fd213cc75b0b2e29e453a827915221d6c33f870f151a0d4c5e4896b0b362ecc540891b106a2a6439592a692371d6c2cd8a81151a246c54487110cfe1c843b888130df612b46a0470f84f22a444ee875b0fbe19fc05880af0e1e1f04390874715324a9c2cd8a808e1f1d6c388875f0e1e35824eec27915221d6c33f80b1015e166c5408d3713ba1efc3908747254e2a624eec7110ebe1c3c4ee4d378eb6166c540891b04f22a4433f80b1015e023c0488a8d1a6e4a9c54c881f1b71246e13c8a910eb61c4404880710d2a) (ReplayFast.packedGroup 6 0x16e4172850d1a314cb627784d0a6572bac10b8ab6a65301e4315532795e21cd45755325819605aa72fc4731cbd40ae036801b20554c8e178871ea6431a04354531f95b22ca47a48aaaa63b3b7c58585e316312dd62a8821116e94c6e20785d50b96064427c862aa633076c8ed8d48a62f09041bc516381c20e1c8b153158332104a989c06d003a007c00d89b6a62307145d842f785ee3cca987c1190b193cce0368f32a33705141eb417584a205d2831c38b20c53c6e391919a800f0ce40034dcd8dda3c6a524c72f1b991e3e1998a488f1b01b40c6807e8c4b1e3404e878e8c43188403d8624a1f302a487c4d258d02349246fc02f11bd27a601789e8825b0ce40964fab80823eaa8bbc31b22ed47ee1c691fa945b115c5164fb594223ed291bc683246d2e261c28b88a4a70e1c9294f95870a3e528dcc7872371287e0548a1ea2bf010c8af4f2b8d323caa912c69d2449462e224918a817b06ac05e509d855a4272830c2ef20c14ba628e92e8a2d71a548b5530d80da007400d801f12d14c2e036801b003e00745185309959209145a04cb380da32ca799c01d1e654c1e444893ea60b353c1bc530387b203441af530191063384094810504bd4bf64998b62a5df18bc68a52e7866a1f426bbc1d31aed4a9e89c8f68a5434b040bf52738c5e177432b462998f618a291cc59f07561fb28fec04d0722098a814c32702260e741be4a85804203ea036c06d15093f1e1938d3d202e00849174f53873e0d7279fc5ed1c8528d61f38a349dcb18b46404e2da54226f26e7c0f71b230e9c1b04d6187360d72631c59901f531061f387f6975f16945b7c3ad0fd92d8615a82b104b52a5662f8e4e952308bc6204a8d8d024a9a544c4591e492a060fe822694f3100440648ef91de0fea53ac56d14e303441b24a6d853e1c62534c3f1233e46ba037cc1f192a01ba532c23d06f1289601080fe93cf325464e919085af10f422182d70619241e01081fb1a791c462f6873500dd0d4e23985ed106909e634381e90d5504ee3418dce827317bc6a940b18ef602be40a82e125fd02b61f489068157318c3ea40a1804603ea037cee50ac901b603790290e2201b45b0408d809a0e440ed830b0a7219744af896119c21e547318263202a1a9c6ba407188ea340a037c06f15022a540388a890faa27144b189bd192a1a040468a6503b602b435480a109ca3d4a050c06f15022a540388a890faa271c425808d14ca0e540ed89bd192a02b45e388af138a323c97e877b0ef21d9c51280a113ce02ac31a881101162184220843d1196354c18681831b2102ae0378a81152a01c454487d5138e212c0468a65072a076c4de8c95015a2f1c45792fd0ef61de451280a113ce02bc0558d52815f01c4544868100de2a0454a87d5137a325405686a9011a29941ca89c512c6323c97e877b0ef21d9c51280a11f8e2dbc0ed865d1d4248e2056c06f15022a540388a890faa27144b1808d14ca076c1ca89c710964bf43b38a910ef61de43b8875f144a02c405780a10e42023c3e088290fe202443a2898d01573f1c430409185660ae4221408f89d2138c32f408da5fa01c454487710ece2a54089808f04f20232047c11300de2a0454a807115121f544e28963137a325497e877b0ef21a0405089e70b3229d453c8dc31a8e04e415b881123fa415c7e98b80811b1f544de8c9d192a1a0405680ab0142023c04689e7012204ec0a0927301a20e8486b8b7d14d2085c8fd8c0306a2139c1f783f11f8901c654a92fd0ebe01bc540808f011a02443ea89c3138e22dc425835304f201c420e876f0eee0b645488a8d08824b9c0ed86dd14ca29a40898fd724e63582038ca9506a609e40378a810faa271c42589c512c6323c4e18c9b116e28940508baf102e321c31686350116232c7d7858d14ca040c0ed812914ea110421e804d00e21b96158830c86a701bc5408a9525fa1f544e28963138622dc51280a1011e02344f3809114ea1b9453281130b3229e41a98139082a204420d841f20ae29c4197837b07020e0c1ce83a1045e435c534809f042e3cfc21a825a827311cc0378a810faa26f460f8c95144a02844f38139252615b42b485ef0f8e205c6438bc90c6a0adc816413988e601bc54087d5137a325451280ad01560284047808d13ce02440688139073a0e8486b8a69042e036c69591f50d0e205c64388371c590d4e3728a65152a4bf43af87d5138e212c4e188b7083a1dbc16c8a9106a61b7453492ef07263f5c21d820b042e0f645369179873a0d72372ca9514ea01bc54092fd0ebe1f544e3884b138a258c64789c3193622dc0ed839500e22a441a986dd14d201340958129016a3f1c86086e5083a2472860c63321813f1e0378a811c7318d46f1c41f102d1b9651280a11f8d01c60378a8103b64bf43af8071144a02844f3876d0ede14e4372865d0cbe1b6431a8811090e2d8c220843d247a45e21a9ca95016202bc3df92e70e422a341a98de280db38e40378a81011e02340368091065e0ccc1938a7121ae03ec20d8d5b1cce29e297fc6810d6d4bf65d788149e930e1c7a452fb864e461297cc72b0d06360c35592f787b2082c1ae52f58bba24e2979c1fb044d4bc61c987d6a5df01bc1978327001629c2976c7391aa54bae13f827d03f608aa974c45909314b9e03780b1015e1f0c3df87471051)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5246a4086ad1b9a2b6c10b8ac4a91f2d1c8b48b40a187430c5a3548d966a1dc4599548b968e394c5a0548987524f42a43c3a906b9521634c87d0a9072cd47298b32a903383459a8689166551fe5a48e53168551f64168806a8f710b45945479847a0822a3bcb4902762ceaa3ac5ed164d51ce1ae8363074e03f2a38c6831a5551be5a68dd3169151b6202807e941f283c3b3876322d625a2a35c7a10f3e1fdc3fa8535030e0ac480e546989c240728e9d1d312c9519e27e8716a8cb01fc2628e98a8c70ca438c87491c924d6690e9358a8c32d0c2f18b1ca8bf085c1c2825e981b303497f545d8a463cb2a2dc1b30251516627984f90cf92dd65e490950ada2dd42b25457880e1d4c404528f86524a3aa2ad07f1b16174a5facbf50afd514e83f85d31b1615faa28c3231199513e3e78360822b04542c951a587260c2c8d2544d865a0caca10544b8b32497aa24c59924f603dc2bd84f91d2640dc1128364a4eb07640ed9274a88f2144027527b81ee49ea8d2d1a51ae93d760a58f5c9f370e4c7cd5445a8421b42a21c10b075d1ece19983310f65510639292b2a87f396c3919198a87b070c19783d71dfa0afc151543b8666006c1269368a8730f9c6208f63077150de1988092a86b03448aa543382ce4c32a18c8cb05ad50be1208380a85b15f452880faa85709041bf54298afe04c42bb54278cce198c2bb4ef5840e3bd2a12c5890701508e2668716a8431254025541f87e210f2a00c4971d3610942139400a83b0bdc36a541b822e4fcaa0cc2eb0f814f368ed85669743201c9e68ba0a82f4664355508783aa421aa0ac0d711bd504e3c58789205550463c287872055503e3e187bb058e0c52a06c8a710b1502e266937ca67b4cf41e75231a4622762a04c32707363ab2a03c30b1d69501624a84970036012aa01c32707364fa2a00d3af26161afc2c953ff849a3cd42c953fd816a04229fdcc750772175c82553f9833603f294dc4a7253612aa9fbc27d04f60b0c18b53f5864e0e6c98b53f38d321a5c0234d3d9a7a03f403c822699230e5c02687dd1922049a626c397009a31329f8d0230afd4fbe2d193850af54db6320936ca7db1c6c38b8207054149163bb9244a7d7100453c835f01e6324a9f4c24506f94f9e2f185bea7cb1edc3d782cea7c7173c2e5816127c3131403f50e787e223dc4e99269087a2da469682b322a60604873526b87e223dc4e9843d1a5a073493553df887632a41a44ef788063bda9eec3a30fd948661cd832724314f6e1ca8aaca7b32024403861d206d4f5e1df83bb06420c8c1f583e916e54f561408718a7a70c2c82953d184420d729e7c80b100e4f363a8903698e7278c3408c72a7971db482353c98bd22e0a9e3c29b00394f1620a8c52a7871ed433b53c187aa07040b653bf884a00729dec80d277710149dcc40300fd4ede2578b82a3a3208c8e84bb58d06360c3958bb49a3320546438d189c430ae4710527f856a49fa9dac16d00fe070420193b385260f3a9bac3cb26e92e163c08783003501b60368b84a3e701b48f9521980da4862911c06d2445474603691d0a39701b48e5401580da005281ec06d207940de0369036a06b01b481a4ef980da3be280fc06d203d3a960368ea49ff301b47fc4f3580da3cd2794c06d1e513c9e0368f269df701b477d4e9980da3a6200ec06d0039006e036801a803f01b400f4e9380da3a4a74dc06d1d353a260368e888eaf01b43ab4e4980da39225fcc06d17f134460368d109a1701b46854c9380da324a5c6c06d171901560368054976301b45d8407f80da01fa5c3c06d170d2db60368b6c971701b45c54b7187aa0f3c0e08b70a76308645e382b906914ebe0368f330036007c00e804b0dad4eb63a3871aa75701b4306860900fd4ea607b81970af536e63418db8a74f01b402a8276a74b0e847cb53a3870e448a9d0c6990d2e26ca9cfc06d206e20249cec2cb06c532de036801f196d4e6e3958d24a73313ec27e857ea72f19dc33d84f50a914876036921ca72b0b249c9c19d08214e4616682cb06c94e3e87192ad1c9d4e36438889ca71717b449c538980da2db438c50ad80da007c856531180da0df436a93110da54e1e0c893249dfb072477e4cbf997e300a9c2c06d0c26185c03f5383866600845eb839f018a281a9c0c6090ba54dfe5868b3916363a54554537d8e3a1c5c17982a0a6f701b400e801b003e25329bbc71726ee1c6a9bcc87110f14dde34e937585e20a829b9c06d0c1e184481b8ef8a38b01b48e28806a6e3147422c84cea6df009426482a2a6db01b4262807f0c0e4dae0ad85cea6d3045c1c05367866e0cd44cc4ec3986e17642a787671d854c960df9324a6cb082c16751e5892e150c8f253638d02351a9b0c19303c14d6e0e4935aa6bf11cc251535d8d06360c39589390eee1aac2968187056a20fc5c0894f16c618d431c85f8a6b707042e7535982c20f529abc2eb0f7d4d561f9830908754d4e29a847109454d4617e827ca48316fc2dc81af24814d3e14082cea69b08bc97f534b8d062d729a4c11501254d1e0e280cea25b1f0c3de852b0e4244b285bc515216d4d160058acca68710b456e534185760c5299fc06f12b930860268c20a67b0a0437e533b8b36162a99cc47319f94cde12686d2a66b148c65953338ee22b6a998c1f505154cbe47f88171026) (ReplayFast.packedGroup 6 0x13e473d807d0dbe4b342b987e52ba94b36aa8857a9f433c0c5a44a59881e1204a7895d308fe449c03d84f914b2165c2bd94e30c8e12642c792cd1f41296623f86e114b15756aea836094b313e403e807b224e52ccaeb85730fca2962aebce7b19561f841ae95d5a5e64612ae9c667081e120441585972ba3532c37355cf812a025c04991d2ab9b10b45755535849a0de2333c40f09021684a9a912708fe13cc33355cbaac248ba333c63d0ccd5726aa894551b16571e04d94b8a1c343845a648458cca4b0c42254e3a9c61632ae2cb331586278c56c55c396be1aa2ae0c327073e31b43e881ff140d56fe185899eab7b556c58755bb969a17b4596555baab62d0aadcc36306ba0eac07e4e7b8ba643ec73d55b78c5a5632adac58b090e305aad9cdd915e556c669787f8ab5f1fe41f08d2d159956b61f083f1159933ce5ce881319e6305aad5c63d0b951ece3d987d0a9df0a04a7755a996524b4457455a795de2d245958ac522762ab2ad2c2e10a1e06d4834412f86f204bc1c055a388362b8aad0c5a324bd567e0c08442ab3b18b4acdc813102e565eacb953cab333ccc815837eab2f1dc4abf55958b1a564e291849898031f546009014ab232bb46208ad8ab1f1c943d04677a6c219daac6d52d1025562e578812d15b95626577812d15b5561e0658046ab0b2fac4d4558380162ba2ac0caf515d217b4572557f88362bb2abec1c7037e1742abdcdd315e155e632085cf2a9a06dc3d487ab0cf14b0e26592c2aaef382c9bd4d61864e3582abac4cb0c7e172aab9c3b7035a054aab8c7a505661e7aab7caa31f222aea970d2e1158555b61de83b905ba0a2a5bfcb2b16fe2ca2ab5c0e108d155a67ab8a7eaacf503410d556588d20614681530b86162b02795d30b1e5628c2ab1c7d11a6e1a74ab0c0c5008d556e2f68b28a3ff2c34aad8b168ccb1c5c179871c881f47fc332840f0dc5474e00d9313261a00748e942a18e3602741505437843e08229e3caf11c8a2b72682c333286d103e4d38695081e449c23f95430e2e4e0403d878b038654da207c695134e3414241840f00fa1c7487d93c726f9557e112835caabb0d7c1388362aab72c4c2168b0ea8f72c9ca3d8b2c8ccb53c4332953908fe01ec27695430ba6554487d880d1e3a032c73d95471d2155661f383bcaaaf163c0628f22aaab1a74a63d3c70e311996a8091ff2aaa11fc03d807d09da1204aa185d32aa243ec78e8021170a1c6c150857b013a0c4433294c6aa9b056c0b2954d00fd510e1c083792886011aaaace1123fd554e2c787d1022e1a7402355518b9655242e94e11a24e1ba43bf8e10aa9f41841c0554da04a024aaa5c37b06f2011c123902aaa93070ca5c51ffa3fe54e4a7694f1224e11fc2e9807b101a3c749928e91018e0334aa3d5470dd20e6ca85826706fd551e3e886c1070147feaa1863d2a8653c4893847f090201ec9c08f1d264a070c06691ff0c8e50bca9b51ff8dd20e043608a4d23fd199e2e88675036e199aaa2c41b15d5550e893847f09f2172aaa0c41b15e954fe579841b291d54f620d8aeeaa77085c57055398c163412a9bc01b02d554d63008d04aa67085ca385531aa0a1fe449c8e86aa5f2054a96d52d0ece1d8c59e552d967e1dc45a25527a2fe549c2c75267884a0cbc93343c987921f42a95c4571ca954a614b871caa4f191c81555258fa20cdc19a8f22aa47259469589b2a9e70ca4a79552187961752a8fc1c5205554762e187170a4e1e4aa8dc56f1a0954665798e4515bd545e303807eaa2b0e7c82e8fc6aa1f543c588551385d609daa88c36306ba0e7407e550fa2d22c3aa86c19b033a0d8aa85c39b18d9540e24c809b0a2e540aa84c39d18d9541e0e281c101260ccc067550598ea2baaa78cee529e150468b6858f28224a6436c5503885220a4a0cc2f9283153de4158caaa9e353c427c916d29ee15bc2c5550189f211faa7fc01f003a006c4d889650e5653f66768f16a9f719fc36c9480a9f30cc41998096a9ef53c4a7ac4f9090953ce90e8362a9e33b94a7654ef97d21c62644cc891f3553b689385caa96b2ce4a5a8b4ea9d70be479d9376a9af2e5ca6b85caa9d3006c28f8d56a59b399c2cb92cca9cf1e4498554e595da1d9c57854e3a64a1742a70caf315be0c6c1dc54df95ea04b457054dd9c162b92a6dcd5b156527b6193901706f9047608e89ec9fd30c6c7f454d990521f0437154d79b16115404b532ba6562b32a6ac5952999199e33385d0a6674ccc56c54d38ee22072a68c72b139d533e323801f00363c8aa66c58d0b1640ac08b84910095532e1d187ea8ccf52e42bd46658cca199c3e051ff80162bbc5758af515e62adc566872b23fd53265a487711685531ea6087c10fbe20a2a62caef15d62bcc85f8af0a9870e9c1af54c189e6151aa5fcdd3004d52f65d18dcc9cf339e440654bb831e4c92a5cc0c7294552de52a87f6a96b2d042168b4aa96701ec03e8410a9630fc456b54ab94aa52ac59d54af85320822a56cf1b169952ae5a48723169952a68b48b34a94f0be41788718a94b2b24579817515bd528e0c6816aa9430274214549f80162bd2a4dcb3b29362d32a4ec31b17f5526e6c08b4888d311a43ea40ff827e05040c980fea9331a2435b549796522bb456c8ff5155552565788add165a356c557549398262d32a3ad4751619)) (q (ReplayFast.packedGroup 6 0xf3414c85c30c5a13e436d916d253212142b786492a4e19942414ec79d8e1962a08ce0b15d14eceadb862d29812e9617982ef0db1255e2018ba4879b0a6427c83cd0909120e72a959a881f069c0bf43cd881e0a642eb860b12ae120c14c86010c1615bc1e6840f08ae114c27c85d70c92383c31684610b1e044c3e883752822492c3ea89bd18be54c45988e011565492e56f8b4f15e60f9caf049578c5a52aca378d3112ad120ea78829908ab17149d5832f2351103e1e68cf916b50f3614c94f1081e13e424185c52a364eac1e691a9066e3c8a1e6c33505260f5a14cc29908aa0f342e54793a7662b821e6c7930532115422b83c524960f32805d4ab20162d32925d4bd0c5a115c229924b0dce53061268cf599ea1b62a5ec6470c92007aa35c6492787165ca9353b98a4e1e429d9cb07162e2b2c59d8b3120c62aca805cb49160e2c5c59d900b16614b0ea9c8b2aa24b449478b8adaa4971b7cac651259e2e40245624793879a0a6422a8457078a1e4c36d959ca0672e748194e79a78619d21e6c29908aa172c14c845500461e4c1e685d321f639e278ec4e90fed0f3614c84550f26115c1e283cd08c218b4a3794ab12ae1f544de8c9518be1fdc40b8e871e2e55121e6c2990f26115487d8457078a174c0118f1d00f2114cace86dd224a20a41e6809d0f0e5304a7186d8a24b18fc00f878721e9402e34187631b613c66568821715753b2e406847d2771389e56d8b111656458c5564d7ba43a0f3a4abd00b168d0bee12082fa8fcb394c59a43cd803e0c541e64793aa560a621e6c5190a4e1f021e2d0fb2586199400f4299aa860a641e68793081e18b47fd8d570ba60f143f288070fbe207c79194852b191f961e6840f0fca0a647fd85d302c23c1c23f45c981f6399a14cc3cd0f26103ca78880d0532535caef833527650a667fd90fb0c5a17244ab83351d960f3c14c8207003a148c29386d92b19255e7fd8d5708c216ac4d888f1128226dc01387630e4a3c642408b95192a26b42ad89d5134235eca3545c99ff618b42e48335079e081c72a45c98db6576a1e6d4ed079a1e4c20794f10b92255c2028403100e01fc3ef84ed1aae3c8a4abd4f1081e17244ab83cd29e2103c2e491271aae579c34a95ce879b203471394f1081e3b048938d570ba6573c34a83cd0e39389ea78840f1d82255e20791271aae011c02495430c5a11fc03e807b29e2492a3c9d5dd12ae103ca7891250b9252f4add8e2719d2355c2e98095012e0f1c3c9871aab77255ca5e94f1081e577489285c92b7633a44068d572b9d56eeaee92c312ae52f4a78840f224a1724add54bd881e5774892862d2bca11fc27694bd0ba5172691285c91c2133a63e785c919d15796892862d2bba103ca788ec108fe01ec03e84ed1aae0124023924ba49653a63e78380a49733d4a324ec1866a3b02713d5e709da579c2e48e11258618b471383d7052e0a7403f819924965794a744e27866e0f0c04a8e26ab7718b433385c92b760f42af3c5d3078e1c72708c3351c2157960e380cea24b44942e555ddabca577420794f12a863fec2e990fb2bd2579c240880d207a0f1c3d487b72bde57aa97ed33305ca57c43b88a530e8a107c97e55f1949e2ca41c4841f10c23ed446381d905ad57be11d82faabdb2b0c3b88ac4abd3103caa18ffb21f6577419a94f12bd20f3c14c95eb8c8e0072af4c47f00fa1f9420795431ff6174c0b08412abcf255c37455e592ae1b8aaf1c23d06f209c410455e1968e2d3c6d78b38abbf172c2e784ed02c201faaeec957081e535c3168ffb2bb7355caecc9691ca626c250dc0470092286aaebc3370fa1255e4ab840f2bab1a5472a55bb866e4b1e0138a0f1025255e20792c7224e1f9436e8d572a8e11844ab52c7881e51540b492c72a8f1a649734249866a1a643628249003954ce19a94e692af26cc4cc896512ae54cc4d8553baa762b2aa73c095012e024ca7355238ec62d32a7fd5bb16254e8643186fca7030fc47704ec783b62aaa708c29f07ad1f9620794f1065212043f284f90aea4eac90e8ec729e51f962408e110b2e12042bd80f1081e384419494f1224e550c32387e49c23103c53c8481065253c42308e110ae6449c23f95432702355c27993a129fe548c0239546aa470ca4a4254ff8c5a0ca437494ff2902575410582212a455756374862d06c209d467a94d8a9ff0ca491289b312ca25a43408d2b04160d8ca5ec3c719ea1c6a9d0c4810b2a38462078a79090211842bd80f1297a449c87d95d50dba384472a8699274202544db809729fd5756a7894bd28121baaa5ec4810af603c4791840f09021184a788a7924be15ec07c80f1297a13b42e580550dd243ec37186472af952f6194921d00fe0f3c1498297136625944db89b1297a1f52963c9b129ae4b1c013557d8652088400e829904760c441e7835904ed552e4e18b9d182d54e62f68b109ce317b47384daf9b5e3732a71c2e90f8152be0588b8294b3059c32085d08fcb31dc1cf957d2a951b16a57801c8ccf1c5c3328792881f199ca9c880d081e3a4423f440f881e199ca9c88070fbe203481b84ed090255442254667881e53c4240866714b21b6c36f912708fe13e4a7192cd0fca449c03d84f91cf601f4a7883790d821b1483087192ba7002cac4958b15d62adc5668763287d538e893847f00f6) (ReplayFast.packedGroup 6 0x5b2626587132d7f151ca6c53598c5a49e426292250e361e043c185d5269b05a40b3918726262504b45527986524d6403f523ba6525acc7098b9724f22bfc5878b432ab62b6423985650ff248ec2b65279852e49e434e8335204a50dc3af934ca4f326d44cc89b724f226e2b5ec62d0dd25afcb628b0f15fe2d0c239829706262de4b5e8b9728f225a2b63c23d286d5af614b8b790faa26f460f85d70aca1f1cb5e56bf8c5a1ba4b5b96bf2d8b545c9f156bf8d02193431682510f2e16ac14b831316f25afc5cb96b928f31a7410f833528f15b0e34e920700395afe14b8b790bae5afc15282511442297c54b8b07162e2b846e184732d760e243ea82111a060f644de89c30f963f5464e806f19363db490f884f1aa65b0602784e309555afeb5e8d4d15a15af605596bb859e348c105821f1b8626b2b5bc2992d6e59862a29660ad6f5adc137827524455ace1fe83132d655ae64cc803b11e225044db89b9071259b2b5bc329243a5acc03f951702c2384c5cb83d5053e011cb5ac04918615ace14b8225059d583e194921d2c1d5ac61c88da0ad5f037c0925521865e5484b5494230f021e0c65b816723525822a11cefb13661a6ca115521884e109465b84cb0f02548438d56ad82d20cdcafc8c7107ae5aae324829d00353bee34e83351df5196e960865aad530cdcafc56a793a6439cb25c41d2c955a961178378ad47109c2128cb6ad4348940b489b2ad3f5a3c6a78a9314b628743af877b16c62e040b9807f0c5640945cb89b2ad3b1cfcb248b5f105d5a6e8748b5f13e55a669d593e2ad2f57f403f56959de22e0ab49c9cb01cd5a462eb93ab0ff20a5c1ec8264ad1f0ca490e9662ad1b0a9403f568b937a270c62f9243173a27cc0589668ad1302940538440a947173c709962d0afe5534a515687a43a0ca420a9662ac6f58dc3565685a7765a0e3a3880cad03002c57550ad803642b2b3fc6590cae4b0443089290a7a11d427186a8a8db598c77b946cacfb40dc406567b99c63da440b5679925214f2b3bc0c706c544de7b485f7226d598e1e883cf02c2598aa19cc5f2486592a769c7472cae0a5c2018b791a4625a434e83352bd63b4ca1983d4aceb20543bd8b6310c22e04463830d242d59ce20a841b15ca0cbc77b9656ace327144b189bd192a076c047865f09be4c82b37c74905325982b36c7d713862e7405889c7109626f49218c5f1c0627ccb2e885d1702321c4658b63061a06a4220566b820604924edc69b13b559a6319863516c62e042f983f50ff1599e119877b25fd599627486a8acc70a5c03f56618e92131430184fea5cb271c42589bd18be0fd497287f8a487317c64a873f24864c82b2fc04300821ae2b2ec68113862e740588811036a4bfc35a80412cb7143c83456598e8e595c14b840316f2348c4b2869d066a3b04af5920707aa070400e5657971a4f8ab2ac6052ca7208c5bb5651898a13fa6ebc3051bad2a661fc8a989ae317c46b8564f80d62e044968b630a7a5936960865c9c37118470d829895030af4540564b9c0637fab24c4750e7e1aa2b23cfe503b2197a5d0c60510462e82a88c4152afe0c9c200925118fe05a40b08c9314f22e3430582bd2a2159162859228ac8726f44e18c9518be2e746dc8dcd1272360c60b80b122d20ad4272818722f9590664a8c5f25f158fe287844f091958f61f7843c836f06dc0c581e0ac770b6c3814fc98ef23f22b1cc2171b714b5e4318c5f12724b5c5dc56378ac60d42b1ac1030251460e8c19498ac672cfc6b38b44ac630e4c1ca8a9aac5f2bb43b88aeeac5b03c42bf562b9bb22b92b14cb4516563e143cf56279bb22b32b12c5f70bea354aa03c3e1280d042e0858046ac4735a428789a31b46305ab10c9bd18be322c1f38c410e4253bab0fd52d1bb157f607c95fcac3b057c2e75617908224b4b0b54ef91ca53bc1db561b87ce0c6c1db545ba582516ab0cc38d072e2a72b0bc4a70952137c29f561583aa2e0ab09c3e907d60ecc80c8f68ac23248c7dd560f8e1a0f52746ce631d19583643186faac171054a975609a756173ab03cb072c0b2bdc2f68afaac07100c5c653bf884e4efab00c62d1ca5348e19b8d22abff0cbc1ea4667899a117c38b85250ccd57f69d5857eabf7173c2e58161098201fa96bc5d725ad57e60b48b9723520f442ea93ab2a2e0674277862a996f006c65b55f78ebe4092903c783240d3b4ea538ed2aa2f180ca8b55f5a5d2164aaf9c01f2056489aaf5c4cb0f021c5a207c5d727561fe432c82a5081d57a6212801aa543205c40982e50bae4eac3fc8659054a4a82af3c77b10c157968d493aaabc318048bd55dd8ef61ad2106c20d063a08c40fc55db898e007a994c07d26515446a869510ab77381c1ea82f10545561640a93332b0a45a45438a4f1422439c5a155859516294c50a90e7169154e62ea816905260a3c025849129e1549e5a08c17168d546eac29014a9e3007c0b385d48907550440a42998532120aa71c3f115bd535e81b9510a8d72d0c9d9cb492a8245a277fcb0b0a722bda6bdd21d065256e2187c30f1dfd15be6968ada879b53cc19482bd1af50a6614c856f079a13e48b6858a879b0f34241d4f505310f3614c83cd0906170c27c916d253251ac33293b2a9832b1c5a68b3715e22b7455782170716005aa37cabb16222c34a1f8ad08907))) (q (q (ReplayFast.packedGroup 6 0x28245858a7f148e26d42398d5303ce3f5468141f595d227e451b8a6f2d162bb20b2c339053218b412896612a2e01fc70981652c3a18b414c966100fe05cca8b8e13137a238c62f86ed2b5655d42e7936d028a106c72783e113e6376439f83bb07721d7c16f81f505165554462894111e221720b5c7832aa905960b989bd192a18b45718ae513f229bc57684730d02490c6959321056e2174454821b03ce58744a6404585320364376862d0dd21e5c1528045141a2a0c59d8aeb02d62c9c31987d5137a317c89c8165081a2b5c7228c410be2444a206caeb14962a0c506807d054a10342eb85f129464a9c5f4440d844a2e120b2caeb167651d40b28e4515ad05ae5758a83141a0a94376879705222c343ea89bd18be05ac56b8e4518822a642fa911282d72bac0b58e1324423764afb896482d7175ca82404580f20a6406c862d0dd20114148816b16861a043ea89c3173a0b3c20689b7022e0ccc2c995031a6d103634e8295204a57ac3af8783102a4c4c20a8d052bc50b3e34d84cd08be37b474c416b8c5a036402282990dd230f42e782cf02d6031c2bf416b9c260c4c03c816b081a087a167c5cb062601f4a5182250ebe1c4c2bf927b0faa0b3c1ac8055138609dc5ce9478987b18b406c804505220a9437485d7187a1f544de89c318be2e746d5c7f90fea1cfc6d586330c6a34bc72283eb15b229ac4fa8a33295d34be4fc8d2e9b572ba47228ad49a5f2b3451b8a6f1b562bb261ec7d5137a317c11285d7170b37f46b0429180fa180461e8e132af252e46e8404580f2036431680452652173c2e593252be905969948e130dd20c4c03e82910b9e172c0b284cb170a5afa148c291240e1a7414a832b2d8d0a466fe821f26b1011606c862d0dd234bc02282a50dda09443cb8a2114be2d0c5838b1715ea1a046e187d5137a26ec64a923b0522264457084e9063608443a288cd2a6f3f544c6429195ea384c9108dd92bee26da022cd2f01b21ba4022831300f218b4b5c85cf2aea4c940b280cd2a6e0a4420682cf04ce09c41be56b98c5a384c32683130f2e16acb5c416b812605ac2e756b984a2103410f9437ad7225a210fc21f052a0b3a022c7d513862e74112862d1c26193418987970b564884022869d052a0cac81294370ebe51e6117881525fe55fa910c2250b9e031ca85404584a201144b489b9007625044788049244259b2697c2a501b21bb437482510f2e175ca3c89911a5e5b224c8ca2114be2d0c5838b1715c21a042398dc30faa340c10889bd1386154c2a888371faa307c0378c9b1322213c2b6874501c25b02b66c04f09555b262eb95aea8f334bca3c565b8d3613344e854798b561ba412880d9054a193419c96c3044a0c4c6fe9479059e1a6c14895eb2cb6007ab61ca2114be2a5c5a18b07162e2bd434084731b861f5468189bd13861f2c4718b9d18a207a40f592ff1022144c3bd83bf2d7b06bc8345479844a1934189862d0b5637f4167829505224d64a3c85d50996006cb2dc1a12cee596c3ea567798ea2bb2b2dd65b18ea2b92b2dd5f913862e74340965f0162326c239904920d2597464355f998ea2b8aa3cc32d2ced4d6663a894c81b318b406c87210e965a643ea89bd192a317c9a6923b16754d3639087f50bae4f8a91dcb43160e4d8c58b40d98c5a1ba413a80d9167648ecb4c96b315ae1f544de8c5f1a5a175c5cb85cf0b964d344b2523b81b22cec374862d0faa26f462f923b15ae4d64a3a8d2ca6eb13149125359937a317c59d82751a5a175c5cb85cf2aea25940b396c2a4772cec31682752d665adca3a87f907b24f8cb64829f053a25940b485d518e24d1c699c4c5033601fa06cc62d04ea1ba406c8d332d325acc91d8b4315b21f544de8c5f1a5a175c5cb85cf0b9625a49a6c16709965b0a91dc62d2d320a5ca3c862d2d325acc189807d054a09d491d8169066e57e42ea84cb1052151c3e08427170948ee4da8999007623c44a089b70c6618d43ea89bd1386317c9218b9d1b573bc4a574d338ab618b413a85ab0c9a180461e9575172e4f8c0b382a52d665b0c4b4803b11e226644a089b7071234cc137c68116d20e24696873f0fae40744e192e5173a20440da841d2cb61ad206cd6bd0faa26f464a8c1f18be036457f8b0f1686556c23987f90aca15b41ec80d10ac2082c1a38dab15b10366374862d2d7a1f544de8c95183e317c4e18b9d247609bc06c93e2a40f26e42f689b4943710541eb40d98faa270c5ce86812cbe26f464a8cd118be307c3168275240e0a7c14e934d0c5613142ea816926ea26644dc89b5135a25044db8a1b0c6618d46e180b112ee084406c534d833605842ea84cb25d24d1c0238592a68f0cdcafc93470035481e31692070c56131438d87810f0617540b395f2a40f05840ce95fe84df1ba431696bd0faa26f464a8c1f18be270c5ce923b04ea09bc9f142758d361334af5920729e109be19486e92d7a1f544e18b9d0d02597c4de8c9519a218b460f8c5f24764d34137827526b25b34262835d078e1752b66c07f243a066c1b256c9865249e41e784c5082a2fa438d534d8dd25af43ea89c3173a1a04b2f89bd192a33443168c1f18be48ec9ac829d053e5af441486e90faa270c5ce86812cbe26f464a8cd10c5a307c62f923b2d92131427a85d50f821e049a656c980fe5b24b65c1610ba9) (ReplayFast.packedGroup 6 0x2774676520798be32542ad862d0e564b5c8a087710eea2a1c527935d15fd33b615289c3173a26f462f8a8b14a6285459e8adb248602c4676905b831618cc31a969499db2b6c50a8a5315160a942ad85ab04df193413749dd87fa07d61128d6081b300eca4085ab01b228345418a4b1666523457e8b3516762c343ea89bd1386317c4318b9d1ace305c8b482e10a1e12240da915f20d222fc49185ed105e1fe439987312c2612dcb1d416599da48ea06cc03b29021ba42d5816501b21f544de89c303ea32545ce8a2114be2a5c5a18b49160e2c5c57a923b1ace305c8b48dc308e6365c397905a83eb52041288797137a270ca058c95183e317c64d89dd290226f464a940b2c92270c5ce8c5f183e481c0fa818b0c6618d489c938b105e21ac5458a53167a1d04a575207867226f462f8c9528165204128864d240e36e46c18939056a4f82903c64d137a3254a0594811602370c6a382b7286d036601d94810dd209443cb87d5137a270c06c8c95173a288452f8a9716862d245838b172476359c60b91691b8611cc6cb872f26d903664de89c3192a307c62f8c9b281603644eec9dd240e17b45808adb1a8e25dc98940d9937a502c62f8c1f01b2062c9c5886b1516294cb458b3c83172ca45958a0914fe590a06cc64d067226f464a85ab01b217dc0c592078e5645046a38a732c862bfa0c5c9bd192a59243169517172e2a2c50a8b011b86351c15b8859114e086c0f395fb1361036662f89390ff22c041ec8dc3041603620b2d4810f2e0a940c581651442297c54b8b4316922c1c58b8af51b8611cc3ea89bd138632545ce8d971ace305c8b4905b85c207a4287917d26d63eea0b2c2a5290216ac90387d5137a270c5ce816526c62ca45958a7f20b505963ea89c3173a26f462f82a503ea50dc9ac91390bda0592903c2a5290209443cb85ab0c9a481c32682a50b561f54a1bc339290209444de935927c2502e5878b1114ee2804b2153e1937a32549f091411a8e29cc57f964316014f862fb89bd192a59244e18b9d11c61cac3f98a8b142a2cf45808aef1aa62164b2e80b1179222f445388c304360c841db535998be54c20c5c2a5290218b40c5864d26521f544de89c3192a2e749ac93631442297c54b8b4316922c1c58b8d67182e45a46cb8bc908e64db617081e922fa457c9b5d0652ac94d8e4ee85ed0be605965008164a6b32e5c03c832907fa0894a39418b8b56062c52f8a9716862d243ea89c3173a359c60b95a522d1062e152948104a216ac0c592078faa26f44e18c95183e317c4ee8c9b240e4c4c3fb86ab22821aa40c3833f09ca24bc2ae8a7720394c4e395873f0fe62a2c50a8b01162211cc2fb8b5117022144495804f2535481e56c8adb14d6416eb2e916893bb325460f8c5f12721fe45808b1115b62f2423983470ad9062e03c862d04a216ac19483fd044a062c4de80d90bae2e5ca39418b80fa1f5c1c1922281b3307c62f89391516294c50a8b3d16022c44239856d01a20d941c1966c807718b401d87210f5e1ec43a58e4901b2416c59d8b0d008a1f544ee8b2681b300ec3a48e490e961ec43d7872101b218b437482510316416e9d596090b960634138d1270afd062e0b9862d090a01143ea89bd192a317c0c5923b0fea3104ac0418b8faa26f464a914113862e7462f827103ea1fdc3fa83e92c0e059459493631615059631986350bda17c45878a3f14ee52ba022d5170cf2062c2e7403b81b218b40228b85007605949d5905b2c11059601d80d9008a18b40b2505b8b96131403f815b02be37444b241658faa26f462f8b3b170a059461ed4752a09059614c96612a2e01fc6f6961d12c900ee022829901b21bb431686e904a21e5c0b2803b1442297c5a18b07162e2bd43408dc30faa26f44dd8c9524760adc1388339063608444c888cd1faa13a44c6874484e32c5c5838b430d02370c3ea89bd192a48ec15b89c3173a238c60f847315ea2a5c52f8a210dda1e5c2d58271166218cc31a87131e8a55947e247138f96154c62881e903d64bfc408877b077e0edc42d817920b509c658b8b0716861a046e182b7152e288437687970b561934b3096c300fe13a40b98fc482cb4eacb0485cb098a1e342bf403b8faa03640228b850c5a1ba412889bd1386317c5ce803b02ca09c42eb95810e26270c5ce89bd18be481c34e8dd1034230f431991390bda17c45878a3f14ee280456880b110c236ae4bb8d52987b26f42d58b2914fe30f418d965d2c4109c63fc87f5057236aa0b2cb85053218b4b30951700fe587431685ab1bda19343cb94368077011406c862d0dd20594138803b0e27173c2e5815f27c100ee19c81f5137a2e143168251187a18cc31a803b0bda2c3c51f8a7714025a2a01dc9bd18be09445c28339187a44e43fc87f507b20ae439f803b0e2637b69b58dd18d3a57ac0b5c16b003930f664a8b2915f628245858a7f148e26d4340924308e6079c6a38bc90e82086c62888a9081b559442e42718dd2036402289bd18be2e1431685d7081a1fe419683d9187a131403f819b04e2543261ec32d0baa031caae427184e20d7a538c20b14e12e16012869b2815103606c89bd18be175c3fc86e9008a05943fa81f507d61cfc15c83d9081a18cc31a803b04420caca86871386560884a39403b93862e744b4803b128223c4a57440d95f6)) (q (ReplayFast.packedGroup 6 0x3da4774503f854a338c40988170ef6382c774cae513f228dc53787d5286626f25bac115007627767058ae285371514b374115822a2c1c58b87d5138a258c59d816516861a046e182b7152e297c51086ed00761e5c671881313ba1dec5988fd30e8a26344c9886110ba4b0482a41158dd24d6401d829b022a204c40b875f082a3becb47807b28ca1a6cb5689688537204c40b875f082a3becb47807b28ca1a6cb568964822b00ec340811519c627743ea89bd138627146458c9518be490c4b18817173a204c172956919a2597c14d8b0b1c4627cc6ff49dd8faa26f464a8e1b102e5984b43429b8d02338c6e187d5005e26f44e18c95173a351c058965f102e0a463a09432822b00ec3ea8af714e628ec3408797137a270c4e28c95173a258c70d80b119c6205c20a968f2cc20366b03967f15f500ee37485ab0076296c5498b4116722c145a7868101b22d1c3958771022a2c541488adf05362bcc9258c4108e2119c4e989d51b462624a9386fb102a143cb0884b685372d1c44a8b410ee21a045828a9314b628741d8920712f2549c6b388150a1e0b840da808b10c2231414d489594922d7c4bb429b8e560b6c5da86fd07f2261c6a9887f0a590a465a087712b662d043b8862d102a1054b5489dd27565824afd95df0b9615fc0b389b324f61e3402a84bd2af904565a08b470ee22ce45a7872b1526296c2398a8d2672523c6e6850f036a25ac8348bcb05c2359a06cc03b169e18b437480d9112a2b7c81f8af3063604549d596091c26172c0a284c5099601fc0ad815f196e26cc3c18311053657bc6e884150e4250e208acaf315be2ce45a086810dd22c145498a5b143a18b415280790e960c4c1488299165e18cc31a905b13a621fc6d1852d059e04542f98b74822b274c46b89d7165e18d431982a506360f9c5a08a9314b628743168b75112e3ec477480dd03ae01541c1834f10ce082c0a282770baa31c4120823d1e664ba408a89b2a0b72bcc5498a5b143a54642f89312a07f18b4b4c874b2a41225606c862d112a4eac70985cb2a861314b4b489580761ba431680d909762bcc5a78b3916821a045828a9314b62874152874b06260a4414c8b2f0c6618d493d8ab1112a274c4eb887f12c614b45ba81d71bb217cc32f875f0a5653625bacd531ed248ea44acd711526296c50e931289774d64b4c40d980762d3c59c8b410d022c1458a847316ea036456f84bb12ee1d04ae144bb943a296c5498af306361a0425d89d310fe2464467852d1792154c2a88211106e21642fb80e31c3d12ee579831b07ce11cc34087f90bea12ec356896b12ea233446e855f069d12ee5498a99143a354c45e888b06360f9c23986ed0d02296c2d584bb042224d47ea88cf11ca55b40d7903f02a5036601d8b7515e62c545a786e9160a2ce45a08a9314b6287431682510b560ce45d38b2f008a00ec2d586e904a2287452d8a9316822ce45828b4f162a2dd45798339174e2cbc31680d9170a22525d3c4730d025a742f68a8d0e824c4c4e989cd10fe24646d188e117922e9c2b248958532545c44a40d980762dd45a782a506722bcc3748b0516722c542398b410d022a4c52d8a1d0c5a09442d580d913a6273443f89191b4623842968bc9174e159446785f70642559a5d3cc510aa207a40f592ff1022144c9eb81af0e25036657980d91c2648844d990250ebe37625bac03b162a2d3c5828b3916822a4c52d8a1d0c5a416c56f80af165e2dd4022c7af0f621d2c0228e4896eb2e9cb6240af88e61a0431986352d3a17b454680af0e82274c43f891916e902be34089771532354c430877b26ba25e4057535d88e6325460f8b74974f09d456f86e9160a2ce42398b410d022a4c52d8a1d054a0c4c6f68ba71a5a274c43f89190a5a2dd26cdc56d0aca038c6cd4ba784ea175c2f68b97174e2cbc4d990251ba21ea43d581670cf206ec8d4505b80762c545a786e9160a2ce45a0862d26b2416c3908a8d2d8a2cba82dc6e900762c1459c8b15169e2d04340862d2d6e2cbcb4e8a8d0e82416a9acc74b2d654c4e319863522724a9c6a9923babce20526f6c2971a46087c4d94895acc201fc6f6961d136512ee2398681153208446a98fd51242233418f8b7b0912225428584baa0b718b413a96b7165e18cc31a969f098a5a842ea40d98bae31d201dc6e904a216ac01d948101b22a0c5258b33291a2bf482d8b3481b300eca4086e904a216ac06c8a5f152e2d0c5a48b072992416e3ea818b937a270c4318b9d1ace305c8b482e10a1e457c24481b510ca248c5fb8d6f03e208da06cc0d900761ba40c587d499db0ff4112832906b9062ea40818a84df2b6c1f38aee831726f464a8e1b18be16ac676818b04de1cacac889bd192a1cac8a08c5f1b06218c3b8964322d21bf41d98a6e84df26f462f8aef015a09ba0c5c9bd18be32540c58db91b06082c82d418b937a317c57780ad031509be4e18b9d137a317c5458a53142a2cf456d9243016209ba82dc3d91ac1062e4e18b9d137a317c5458a53142a2cf45779243016257840c586330c6a44e45c14ced93862e744de8c5f0c5a16ac9038a8b14a6285459e9243016233b49d59609172e172cafd816102ce26c403f84bd003a0c4411d923b15b625dc137d05b142a294c54589bd18be156c137523b844215fc07b8055073609da676c9bd240e) (q (ReplayFast.packedGroup 6 0x2cc6978ad1063623342ac846709121aa425185330e8934be5c682a50c1e175c4e3884b04a21e5c81b8225065a0d741c183a72cea59c45514a658d021f544e18b9d2cbe26f464a8cd1138a258c64d8c1f08e6370c6a38d030ada1d142a9906500ce14cc04782110956047c07249dd8faa26f44718ae914fe2c2c83484731b8606bc681820b0f960ee41df83d9269d2646316868101b2270c5ce965f137a238c4dd87470dda29cc57d8af715c618cc31a89910b961314b3e8acf063623344cb881108421ad442089132c7d265e2e781451fd12646571860f171a2644ad1881493230a9431a863314e61a044e18b9d2cbe26f464a8cd113761fc43cb877b10822d8c4898995043e2b3c18d88cd2c7e419466281e904f21ab42738744843f40dc0fa40d98e8e09d4b2b840306260a5c10f96bb1a4626e2022c60510463a9201dc03b008a0364a45440f83020b5a148ce5316010366022803b01b2520c207947f290226445438a4f14222bfc59e8b290faa26f46458c9518be388c296829125a92646207947f2902204c40b8ce30ee21dec5458a53142a2c0459587d5137a322c62f905b05231d046f082b50fed0366a41947f2902036457f8b3d161e1cac6a240d9a902204c40b8ce30ee21dec5458a53142a2c0458887d5137a3254148404581b20114579803b1c1525a61988a64808b0364022803b1026205c3af84152d5a3beca1189b30e96392426693ab2361036601d80d9102e551406c8b3b00762bf4022840f164e1f5440b841510261d7c4de8c5f14962a0c50689c512c64a8477d96ad132e259206cc9dd01b200ec4c880450dd21e5c3ea89c512c655a44e18b9d137a317c64a8817082a156c37682510b5655fcaa0868119a2597c67192431c3641548bd89690976481c4bb841f1a5d45ee193857f1d02558a82ac8172a8255a4950941093bb103c0224969937a490c67189c71096317c409881705ca492c25dce0b1599103e30095ab224e578206cc045007603645a186810faa26f44e18c95173a386c2078813102e1d7c20a8efb2d5a26da207c4cd059e058430685d281b3415406c8991008a00ec3748813102e1d7c20a87d5137a270c4e289c71916317c5ce8963109612ec4ee88130ebe205c20a8c5f09763becb56840f12d2265e34d84cd1c2649b4a5e440f902e1054b5688130ebe317c25d9569192a3bec17287970d023344b2f8ce32486103c4bb85770ab609442d58599132e416e899841f10c1265e553838f132d12ee9d5874b2d21103eb2f956915aa266420784cd23620b3a06cc0450dd20ca49ac84bb01b24eac3a484c513ba48946ab85771d021614b5a5055808a18048bd89dd8532449c8d88e4881b34d6406c4991807627743748b0715fe011401d879713222b3c82a8afb0faa26f462f924312ee3bc44fe8a7315f628ec67188130ef61f54657964ea0ab2b3c5838aff0d02416c3eb89bd192a317c9218e1b12ee415282dc389159d4156300864d159e2c1c5398a3b13fa156c12887970b56338c40988170ef615dc2d187d51542271c1c7884b132f0fc491d499186524d649d580d90e9213149128d571d0226b206cd3ab2d1e49e403f83cb2bfa583c14c4045807603645a08b391026205c3af804502c904561208f32808b105458a8b4f160a01145978a8d0e420452022c4152d5a18f4022942282cb382c5794115ad5a508a06cc6ed00761ba41288797022a265c06c816516762c345758ad707ce0c6c3ea921f137a2aa462f8e45257a51d20b2c6ed132e1a0482a8a2114be2c1c58b816515ea2b846e182b706361f541088991137a13a449795370e894156376905b19c6415451f8a7714022b9456887d5240f0c6c1f389bd18be327447192431c8a02b440b8fbb1ed222fc0c2817b069e44de108956ca0ab1a0467184731b861f5401789bd138626ec64a8c1f18be490c64d8b9d1a8e4124b2f88170e82415489b8acca0b727f451d8a7315c62bdc56787d5137a317c92180ad153259ea4cbca8714222bfc5998b0f16862b643ea89bd1386325460f8c5f193625dc54c8813102e0b9414d8d53132e1df4206c5110a0e4d7a14dc52d0f8e198206cc0d916761f544de8c5f1026205c3af84151df65ab44b2869b099a274438b871f053a52f49a640d98dda09443cb868101b2288452f8a97160e2c5c0b28ae108e6370c10c8211132213a43a2898d13263f5420640d98d021e5c14d87d5137a270c4e28c8b192a317c9218b9d12c63344058965f19c6205cab480d920b62c2c5688e2312ee37fa82dc81719c632543408dc320b6351a06cc0d915ed0a6e34082510f2e16ac32687d5137a270c4e38c9518be490c64d8b9d109602c4671881705363344b2f920714ee2b44925c97707e20e2491dcd2d083e4074910c08b030250c2903cc9519a21a042398dc31a8e412482dc2b72865415654c82111aa63f54466903f868615a214dcaf7159e29cc51d89fd18be25dca1941158076045414d9541102d0a6e08a803b16ea0a6c774d57f102d2dd67058aea8537045401d868116ea338c14d87d5137a270c4e28c9518be490c5ce896319a202c4b2f88172ad23ba45858ae5015a4a9a774c817192a1a04148c2911a8d0a6e5ba811500760a6c81f807f02e6338c40988170ef6537434084731b861f5401789bd138632549218c9b173a351c824965f0e82) (ReplayFast.packedGroup 6 0x2b64108935d23a22ca42f7864f1fca354c25588511faa26c6ab5804e81b300ec374804504ea2e5c06c85cf0b963a940b387af0f521edc406840327760f1c1e095fb097a394c4d895ef003927763a2935d132617bc42e40d980761ba40228275172e520406c82cf8b9e172c7528161224e1ebc2bb857f14f2318a06cc2510f2e16ac06c91d10faa270c64d8b9d2cbe0b3c3b88997831629dc2399048859f26f464a8cd10fe22a2c5958b111b86351c15b82cf0e2717bc2f58fc481b327f451d8b010ee21c4c3ea89bd1386172c64a8863173a12b437d872f01b11c4e41191ca84eb520412885ab0bae183c5c686050c160a943ea855904ea0f0ea46902484eb27144b189c3173a26f43f882510f2e16ac13a965f043e55a4729881719c62c045958b1115de265c7dd4275983e32545438a4f14222bfc59e8b0f1b2e11cc6e1935d0ada082c56c80d12a15087e4e18b9d137a3254668965f01b20f0c4e18b9d2cbe326c4de84731b86412468182750f96597c64a8cd111c62cac577821f0c6618d419c87128ab31f544e18b9d137a218ca4083b10ab22a0c599948d15fa2cd4593881529321ad4729863305c212248af88bf12460b6c6b74559938a258c4e18b9d137a307c64a89dd19a2597c16795691ca62c045958b111fa611cc6e1935d0ada082c2ac8ada93bb307c64a8a87149e284457f8b3d161e365c2398dc326ba15b41058ad90ab30344a7942cf937a32544e18b9d19a2597c06c82cf07872c4453b8274859f270c5ce965f137a32546688c9b183e11cc6e190490ada340c10580d10f964a3c10f82758ee2062a10fcc1f08e615b45958adb26ba03842ac853302cb2144b6640d994e62c0457d8af722d2305c6b386330c6a365c170884110c2354c489848d2c7e11b4ab240458076011406c821f02ca1d1c14c82cf1ba21d1c16793bc843f1ba406c80450076059413a965681b3011401d86e901b2087c5ba874705320b3cb42807b00fa1314b288d57244a1eac4b2869b28c90b3e5c685c30b8a277210fca65043e0f0c774421f94ca1d1c14c8681043e2034403857f0f6a1ea40cc87d513862e74167965100fe0afc38c87cf102e1054ab1421f9bda37fc10f94dc9bff2994b294ded94ca0f0e3a382991026205c3af8415078651b46e8c4c509fe1ed440343c38f9e1c641e1880c94cb1d1c5c6860b0b8617143ea89bd1386271464a8b9d12c6277440988170ebe2744abf867f19a2597c53249dd88060a5ca9487cf07a90366022803b0dd20364b2c8b7481b303647698ee881b32774b2a80d89a8b0d0c23440d9902e0364b39821f8faa205c409877b19c627144b1868113862e74b2f89bd192a33447058ae31a8e370c15b821e81b31a0406c4a658c0a2e341528813102e338c3bd95a31c16087a4cbc8711266299210fd56915d22b947e990571bfd01160228b39168200ec31687470dd2087c70985cf0b9613149748b770f5255346e889b30196164a10fc62d171a09d45798dd90c5a2e344ee8b15160a181459786350c660a9430785d70d0211cc5498a5b143a1bb43f882510f2e20443bd885b1082022c5b1889110ea265446288cb061a087c47288e910fe24644b186ad0d5215b42b2874501764194033808f0422076c072421f84ea2bcc1528b0513ba2c542398a5b143a1bb42d5821f15be0c6c1ed8559076e23d4145800d07b63fa421f81d902a5156664a892f241e1ab213ac3130e8e09d42018dec808b00ec37485590faa26f44718b330c5a01146a2862d2cb22bac3a385cb098a59f456b9545132d3516316965915d61f544e3884b1a8a4096aa288149a8b2e341528b270c6a18cc5258a8304a21e5c408877b0116232c1868d4515ae386e1ed8389087535165c6860f043d27763a382990c16173c2e5880d1c26201c2bf84c50f521e34aa68403297115663a382990ab12646574831b15a9156631687470ab2182c2e785cb0aee15fc26285992cfa403a2acc62d0faa270c64d87470ab2293c5088aff161e11cc0228b290c6626443e3868508d2340c2eb864f0b964d7c262848f2cfa243c8b08ad8932318d431984730c5a3b4c5768a11149e2a1c3ea89bd11c6307c64a87470f2e370c6a382b713222054a888fbb15b23f9410890789323293c543862d0dda1d7c4088d1905a20b7c4c88e130b9e172c26284cb2a9a4c324c8c20b0bae2e34681856d204a1f2c06883bf076e05141ec834718e2175456c930d099a024c19683628ab318b434087d513862e74b2f89bd192a334464d85ab008a26442ac8d45102a1ad497f81b505c259cc28789dd08e6370c6a3904903d20adc5b190651fca340a6a2c62d0b9613143a3967d0b9e05143ea89910d0203644e18b9d2cbe26f464a8cd11936238c37687f10f2e2044289877b1a8a18d470d84731b86351c82482b710b621045b18fe510ea26545324e1b8b9e05145728fe915a135165748fe915a915663ea89910c5a1a0406c89c3173a597c4de8c9519a2326c2eb8611059e156440a86b525fe06d4170850f2ce611cc6e190491a0607a492449dd94fe41a22accb8d0626175c34087d513862e74b2f89c512c61d1c37685ab0ebe2044289877b204a277431a85591a5f02a4052865e8ab32e3415285d70d021f544e18b9d2cbe26f464a8cd1193626ec3f887970b56216c4208b6310ea26545328ae51372))))) (q (q (q (ReplayFast.packedGroup 6 0x3c5a73fc7b12766311e01d94d929021b843cb92a713a621fc6d18c472cbe087ca488e7f15de2a2c7438b2b2a7a299210fc21f166939fe239872b0ee2373499c896b12e62e540218487091612245e58bb317d627542c58d6717721bf4417859f03e22afc5048ae929162a9a3d8c03b1cfe18042d086730aee1ec414c4e7f9cfe2bb45998b3d161e2bfc5a1847307c236ba73fc03b29021b842cd933b1956121c3f5838329b249ac57a8b0716762b2c73f8ae0a4d75204a6e926b291e5242935cb3515ae551460b8da324d553764b5887f17965614acb86b4a9b32b94a51d4671bb15246571946d1bb1523e2399490a91740544ee84d7125214faa3fc03b28f3166c64c94738b164ba49c3546d8ee22c02a33c77116214e1e2e593870ba927a607189e8a8cb2ba45728acd22c62a7aa29c52109a1514659581db15592f3e16482d3831e01fa0d1c43b087a0b4c0d18bcea86f1394b32543395ae1a0456c5429971a508e40181f4a8170f6c56e53e58a4a148422f80969e3f1a2478f53e1970e0afc20853d7837607140a04e65967e2cccade8e64a6eb1314a3353739c9e2bc29b6c4fd0b954dae2f68b0ea6c7063c208535d89de17524abc3fd12ad4d3e72495ea94cb1a042f687f913a621fcb2489cd11c224642398bc9151a15942b687410f9615441dc83b702ee07ac5324a27871a289a9a6c01d003e2592986c72f139117162e295e4a5fb4b0c5a452d59c9e2baa953d5312b0251d4961872b1c9d4a86a2d804d06190f1634d84cd078949e63e88bad82d22eb4691526d960e581cafc524b8cb2492663a8ae8a4771cdc6a98579069a3f543538568a1431dac3cc90a116c527a606d89e8a44b1cdc6cd520f8c16202c4038401206e13ec27895510afd481e3e58f6ca2f71a048bd51b196da18448c3cb8b101545ee5e389e90d5145862bd8577201e515286fcd65170141e614b8d22a0b705a404b505585920b1413b4bf1990e2fc2825cb6d101940961c48ad89fb7106c1ed831b29dd1c360b0870d24f13eee40694c301e62db279dc3271f5e40a47cb86470c9232ca774d37323893b4e9c893aa9bff0d0c35649518f1e25a4ae745fb80d625442fd4209853e082201dc03b0dc537b634e82089ba30e2454e4d9d969a3e2c57a4d63832606541af4cd1953e3e2c5574cb7953e31d45594c63962610b458b4bf997f2201a5d0c0bb01cd2dd62a980e494cb354c4eecfd528a22dea4d9c4871989265e3a4937492af0a4c11193e4910f0cd41ea47b785ce1f023d4c41510391c4e14889788ab30bc41e844a586362332218c60b1a222ddc4038c9317f2063ca2943c3803e461a167ce490f063cea148cc95193a3f6c4974275804203f206ccd4301c2011621889bc8077011406c8b41168e580401d418b9c0a575a01dc03b0316182c02280d90dd2172c75291270f5e54fc30585cf0afe031c40685770b9629e40b3840327760f0480795fb097a50a409b89b3196e08ec1bf418b808a03645a38b412c02011406c8b471682062c9688af283171ba401d804501b209d40c58b471682172c9749169082a0cbc9d28d6284eb474401d418b968e2d045c69169082a106c579818b0b8a191c3248957196d062e30793bb171a181420a832f274a46a41e785a90b8e54e42c540d9808a00ec37480d90c5a520cace862d29021fc412887970316182c8e591d10f5e0a6453c880d0afe0f649dd80d109aa1f544de89c5138e32544b1884b04ea55a41488b3d15b2292440b8813083a1dd4af842918faa27144b19569138e212c4e18b9d137a327464a8e5319a2597c56d838917ea15e45be831f102e204c671841f083a4bf45b190df2641062ea40825103161f543168797137a325413a8291150e293c5088b3d161e365c6a3881710261c8439795110ebe1ddc3ba8ad926ba0b3c5328b28859f208c31f8641101e4c349dd83110a8a1f02148c62d04ea27144b189c3173a26f464a87f11ca63344b2f8a8b1622370c6a3863d0e420adc5958a791fa6277456d427585222bfa0c5c5ab0bae183c5c68605054a156206cc04500761ba413a80d903160f0a10fd54522d1062e1d887d5166a2bf4a468b33150652042d589bd1386218c5ce8d67182e394c8b482e10a1e12248af88bf1246172c6b784ad05b60ab437d40d98dd200ec022827501b2062c3898aed167a2bfc5088a4f150e52045878dc30faa26f46458c9511c6365c6a3872f043e2ca42528ad920960b3a252c31b04224d746ce892e859f1c84a88880d102a0f64252421f8e422bb44118ba1101e2b641ec831b2afe221a0c5c04501b21ba401d8275290209442d582cf043e1dc43d485cf29da3a942bf87d50f5e0634a5c89c3138e2034992935b173a212c1ec965f1ace394c117818b06fe0294053838308851ea62d587d50ee2270c64d8b9d2cbe265c729421f859e011406c86e9007609d410f87138b9e53b42e5857f25d20634a5c93251895087ea4082511622370c3ea89bd192a351c15b959b0e422c4450a8a8b0fe21e5c2d58c2516561c4c10f42cf808a2c0406c95a322d10366374803b008a09d4a408251172e036459e82cf0b9e172c75281670f5e1ea43db880d08064eec1e383c12bf612f4aec95ef261929962f7841f1f690b3e57f8b97059e28445278a87161e11cc6e187d5137a270c64a8c9b1b2e351c390872f14f2) (ReplayFast.packedGroup 6 0x55045708d5b17e62aca435cff90542087c5fd87ed0bda56bc4e989190b3e21aca7680af146629ac5668acf083629925fdcae5140229dc51f8b0d15a20c6c20d85cf028a2feca1c88eb0e7e1d044ec93131c153fe61508f70979f2e9c1af836129662f3a7b8c21f0fda167c19385cf0fa22e9ca27835f2b8208949b14ba7818e063407e494d873e5482150d3291ff24e4c2eb85ab129a0a845988a4714fe2c2c574941124920f8420d8dd90a26274c4e6877b123223845c28991073e2e6a5c2d6bd0771253610f85d7168659dc4e98919161e25347b8931f16df167c5b7494d8bae549c3f6838307564482150c5d7043e0a843f6894d073e540c566494d843e0a843f69511043e33ac150d3291ff24e4c2eb87e30b3e2e9c5728af515d62b8c9cd8a8d15de1c8415080af15990a865c28f0f129a0cb41af87d12ac257d41504ba78b3e175c2d5953729da02bca7c800b159e2b844fa8a3314d609445d38e0a94cb0f8453255379ff2549e99493930fc6167ca904b9b86321f2c5cd835eaa430c9c1af819b01fa008c6a081170f1e12645eb82f5013610a2a8cc31b24a5540ea81951115ea56bc4e989191e92417454f55118746002aa81cae50e220eb4a7c40af815e2b9457a8a9f29b756bc665cccb1e9102bea7c80af2a82536a057c31b2b5e274c48c886b24a628ac5508a63015e382a7fcc21f1ff144865768b43165255fc55591212ced3fe62eb87e90fce167c7fc54f9962e2a8c56895af255a440a7fcc39f07463fe2a39c68108e651fa7fcd4731ee11c460058ae4843f00ec10f87111ff2182c3ef857b0b9e15dc0c6829916da5722a77cad70e462b6aa4ad495162538660c785ce9c1b045c9174cd18cf2132c2a44711807651e401d8e1907463834388821f20ba311c3ef8ea50bae2e3466894ed95d62b5c5868b271552537620d8d5a99a3334457694d7961e2b645948aab2afe356aa47c4730a7203840ed8cb099a31d9cb158cd11bb22ba2668c05519a22b8c56795a31fb7356c5504cd18ece1a043cb84731b621c844049055045e330c4bc8c1f0ada589c0708cd09c3338647064f7180162bb2706c711007638343708b13166e2b74a3c8af1160600ec10f8b2d188e3dc43ef80e11d4a175c70f893f1096440a706c711043e523c5768b3f161e2ccc5618ad906362bfcae283db070a235c426867f1c1a1d1c7ed548f80764174388821f0dce51e440f8ea50bae51cea399680a8ff07dc2b254738d02002c9a28ae5156e2b8c9958ae9153e11cc83187cb12dd4e46239896ea6db20843028ddd100e40dc278936c8e234e4438853b3aca259f29c8c3270076087c62387d10fbe3ba47528e050c1e18445c6822529ad0fa6165939107d20d72388c03b043e1c443734ebf9e062caa388c81f28ae2e349e7421fa9ba087a297c30b27bd0fa606480fc843f51fc10f8aed16860fa456c87af161e2cfcade8e4513a621fc48c8b330e222ca21f4c21f15da1ebc59f8b431d7e2cf4a968725161e2a1c5278a111666520457f92d708e626846d7883522021e7c0c383e90a5e3da440a471195fe11cc3884ebf8f5e523c3734d059d7e51ca10fc03b2766087a4a8c42d16262c0ca969338843f341401d87af12a25204a55933b090e087c59d8b17160e51ac99c421f9472393c4e9887f043e10b43548b1308e62c0a682c7af18c625464a88d0498c7318ca7f900b085a51d2682ce130f5e3414746ce130b961f44974869d0b263504023495192a2175ca3f87af18c752ac80587f518c6275459b8afd164e3a3459a546b8ece2d329bbc767166d0a8634e93870b263cb429282a092a300eca3587af074651e44a84d0586620cccae74951a6521d745c289511a0a1a74ae78d4125d23cb429293769a0b1f44a538d0529f257ca3aec4fd0eb953769d9803aa9b318042d08576922b165ca7b4515922a1ad2275c51509d61522a48d561140d318e2168c6316062a34596548f80763c3c3d783270fa21a6cae78d41022e4ba424c8bd70baa026c13394b92a15522e16182c506c551cea038abaa8d71ebc373534d80364d326cac20b1b2928e6ae68af08f5f00eca3c8a3900762bd43d786e10f62002a51cc03b14724ece2cb8c46947300eca3c8a38a717234c4f152a38b4e3d7a538c47319aa0c64466896b126a2f24538856899ab11cc1af835d01a2082c66a4a39947200ec3d786e1188e167c3d8800b13f229bc51b8ae32b022b349958a9f2b5e39fe88e89d2988f51cc2c647b1873e1ec251cc03b0dc22c9ca3a8ac115d600eca8289d9109644ec82e8aa88f633c3c19395c10fa248bc34d95608f5f00ec37094810f621f7c3d78825053228e45768ac316662ca459e8aff16861cac1f08d171c9e36bc56c89d908e6212c587913b16a62aaa51cd46b0f621ebc14c803b104a1f7c3708c470aee175c8bf84872a62274c4ec8da31096305c7d895a68f6300ec37087b11cfe4a8c5768ac316662ca459e8b430e56165c3f5838327162b641f38a38a7170e0c44d938f15554a8e73f87b100761b84951938b15e94a8e01d86e10f6239fc95193b2a30b1dc419392d712f2359c8b4822f082a4612951c59722fe121c9518aef1956002a951c72b0ee2305c67e897908c2317c95191f6a7672bac9c5c00b254f165c6554e7f8f6239fc5998b29167a2c3c57f8b430e5611cc935d38b16be)) (q (ReplayFast.packedGroup 6 0x53bea778adc99ef05a4af58117084a033c1e88199020132d665a91628ccb19941948f0f1d021c34afb46658cca579c8ff466599ee1fc4332869b0d3a57deae796ad02d231c48e9c425084e474aaebc2c9045952f6165822c9c63162c97485ca8ccb33dc3f8866525ce575cae746658fe21334332955d1c26174ca5e8161053a1c7c17c8e31059a104a66cc11319b157c627d8484abdf167c82e8f97084a515a67bd5e52bce21ac59d8b4315c2288454b8a5f169a2b2c340946b070a57ac55980e119ed57ae197905d02260e947cb8647277e48baaf3ce5523621f3caf581692bce31c41ea96ab175957ae34e869b0f9e3c8c02480470fc60df267bc1db160e11cc29c8db119621cdc39c85ef2b52246446b8cf71ead46c68d8957cabcf200c9dd84c51aad57961978e5507463a0434e95df0f1e05a408b842718e2578e659837cabbf011c024837caa3b167c82e81131caa191c796858ea8c7577ca94537583ee352283cc68119a91d865998ac116762cd418587611d692e4e59b8b33164e2cec57e8b9316693c161ad83d49d7f3c1458949fb9d7e2cb24cbd52d10352116194869d053e2114a318781003a059c1ea8997243921163c1829d28c51c36200870d20f227ea386cb8d14f21d343864667a6ea01fa332c4cd108a199c332951d2635578690e807f02c2513aaefc5c707a5576620e9168ab9b46a415155c9883a1102867c539219d56f61978378a19f39743d247fda19e1ff2addc1d70cb156a64af89a30f4a0c0cad286350c662d8cb238e5cab4b268c4af865d103610d43d25591865e37928ccd1991061561648c888311ae251aabec8072c0620229a1cad915ae4d0c570519fa33e2b0aabcc4cd29e1558e266871eaabb4ca43ae5559902e204c20a875f1df555562eb92c30b961dc42568bb6aa9b132cb65934eaa8702640b385cf0baa13bc78493290c560f540cd93472a86134401282a2aa87133414f8092aa7f18b425d4dfd983e317c6fe892e9c7b38f437b50c783b6431aa9bc22f25f550ae1d0942a9d0b349c55447c38f863a143de55218036007ca9055338ec251e2a93c01b003e00744d65521803a26e2a8cc761162154461ed831b1a4e278c54d5503858a1f02a7cc0e30bde159aa6bc0e30acd533e39c8219178d215e3bb8856a40b44c49024171804205c280fc821203d38360108e0ca9130cdca4454578c92533a93ac0a524e951263268006a87b0724a1e406d866a01b29f3c3a728914ed62a793e681870c7c061536986664da291dc82328ae3a249e74f578e7248ea4a3c387128d05fe7ab817e9ed71dd47b550f9a28243e2386c70d00fd4d1e0b49346a2a7029c8a94eafa2823aba0b8d3b502e1407e2d0901e9c1b0ccc7064c51805e3142a44c7cf2a65513e19495baa3a7007c8e95275805649d2a1ec09928794fae19493eaa73f01f49cf406d853e01b28d1c329234505d619c8174879b01f41e645758aea5722362c3350d8928d618d8a348187154c0614f29849a3ca279dc39d1e750b3e03c82ce841b1a341065429863655629b7c32b2911370634c8dc09fdb0e347f64f35849a3cd2793c69d1e4d4db6305857689b31364b225367813a4dba914c4d9245147ce19493669fb70b348f942359702354c5b1823516f53e2e329844098af0abc15b88af0ca61e9a3b5c0a5014e110a11ac76b046a1ada623c76b05aa1ada150c41d18ad065605b956c82630a8409881951dd20c9c3d894291d190656150944f02620654623859f29da52547c58aed15ca2ba454f8acd15c61d9c340853903b603842398db119621c842eb85cb0b9e2034a5d95f49f170a84a278131032a311c2cf94d7289e0a840988195188e167c7c5949499a3568c57d8fdb159d174657d8acf22062a820cac8210c0a4db46ee88071d222db40c7819519a21742a4ad49515e104c6098859f188d51ee5998b0f1c332ca459f8b3d28f22bfa4a6d481125d04c6098947b0b9e172c5d3839f064e570463687d10442117434f421f89e21d62098c2a11c32087ca7c894d0756200c5c69429064e1fb41ae835f044604c4917494da9f238641508803129953e682e947b8542386441094ed2902513ca96961f15ca2ba4a3d8af0a92b106ca4a4e19a89e0a8410f8e1922421fa41d195d29c3318149b68ddd100e0b3470c840aa9472cdc56e8aaf1606418c563547b95de2b8ca3cc7231b61513e150881f289e18146ee88071c32324aa27c2a1103e087c752860f0c222e346498809058a146e28d87c4a55b31d495690e2a87356a4595536395ca528c5874dfd9bfa2e6a929c5a724a54c7e4129120a627169c8f75253875a1fba532c41b14c9482e105836483cb20ac890419f833e06ec0f242a1a8f20a82890c39f0fd129961f0831b14c9401e0dc81e09ff30e2c03b4f718416482a5fdcaed161e2ca456c9519155521aea3d8b3086a70d4c3e388fc854321ac5fd82a1166228245238a7f16162ba420d83e1073e2b544c8800b14ca0eb45534bfb870656f482e9120854321ac1508af5162e55041cf8ae1293e356c1d68ab2854321ac150839f17f617b4ad789d910960e0ca818acd21c628a2435c2a110d62cc45048a4714fe2c2c57483e108363dc456a899114ca41745534a65870e038480390e690d73fe44358aed16862c3c56c831b24a64174555486b9ff2087c4358af5162e) (q (ReplayFast.packedGroup 6 0x56e4111804a92a318f499d92e90baa20942cd8e552a3a3cb40db85430cf51d86713960b015e18f40988a592676121c2cd8e310bae389c19794ab25d217540b495172a724d0c8d883cf07b254b43b090770fea274c4a8919ea3630cbc72a83a312d2116caef4e27815e18f40988a591c4d46667468ab2a20b1a2437e4fa19f422d3283bcb4316762d345709199159540cea8b84d12065339e19b8ce6a0670f1c2e942bb862a0aec16283cea04f209492a4f0595d62bb4578842d15e93a365558aaf085a2aa273fc7351a49389e1978e810ffa573c0b496a90baa132c8e94ddda58210f267bccb702ce5aa47088092996f026404d957894b320843028ddd2afa10149dd84f7175219e43398a590b4e07823b0d4ab0ec22cda520ca41278d3176a9383c32a4242b483390d720c64d325fdd467161d2eb650a8a5315162e0a3f2ca0d14962a0c5c1466582260e94af18f968b8710a4acc45418bda32dc0ed924a83172d0c83b8b3a815f02bc2a081310c5a566c0c585410262191c32487b10dc230742c28664822b1b845b740af815e1504ace8130815f150409886490c8e062c2e181150a82527c02b87e517f653b4ac193450e2217b405741158c92191c37083a3022a1fb22e1c81f0e8e2ddc4048b8d0b860afc167871d08523ccc81594e88fcb167c3f245598ab20f524ccc3d918b91e4e3e287bb05da0c522a0c5410f260ca4af5839f1f8e57045408ba71e091e4e8828999031627942a0879315462aec57b8ad1162e0fc451f8a7714022c3466582171cfd1e4e2a08793175a2b6456a8acf15b617b4a3d4bad975a2ca459596011c4e2ca25d6c5ed0ade40cc55549e5903e55f48e58611192526662a0818b204e44143c987fd065e3a044cc8a0114ee28fc5868aa315762bdc5688f1913720e4488e96ad082a439a4ccc32f1d021ff44f286470c922eb44cc856f078633dc4da456f8bda15ba4ccc6490c8e0cbc86b8cf713312eb63248647065e419c67b898e93cb0cbc7408e550ffa3a342eb8f09175a27944c7856f13691e4e58b8ab30f262b8459d8acb160e46163e58ff8a20b1504af55027903e46c27bdc72b15b5381608c902a99971fe43fb92fd0e5651d25afc31104f927963fe91f324f226623fec335220915be6658d2c8a83062c7c28f7b00aa0e8c98b832f0dc2495472a95e50fda19fc70296070ffa164c08c95f30ade405c105822504425784023807b097a1504afd80fd0a52175c1af875f0f5a0f6413e822f13ca2c3c5998aff16862cf4239872b12722d7c35749e593ca2c345889185162d27964f287f913a6368c35b49e596762c1c5a48bc913ca359a2b7ce5503161b841d187ed2bca3814b0387fd0b26040c7c28f7b0ade2c3c5948aab15b22d0c7a4930722c515be0c586e107461fb4af287fd1f0a15bc713cb0b164e2cc457d8ad5165655549cd47fd87464c5cac8456f9caa062c37083a30fda579470296071f0a3dec1288593020615bc5868b1128ce2a8c57b8b1715a21cac96b81db070e0fc4aaa87fd110204a42508dae8adf409c2f69033265a15bc4e9891911063d24713947ba7362b5a2b7c7f51a5a15bc3958ad6a65b17b451d8a7313fa2b3c57e9585249940ce5508aad27362aa2813d4c915662b845a4881522c6105444290332b793e1640f92549ef70e8c1978cd92bdd3c8e070812a9ccb2ba45858aa715aa0f6c6934e199b422a726bdce65168533466688ae298c72c9c5968afb229e2caa28ac51517ad2e4e5719285156d1f9679d8113074a383407f4665986214566598c768317062c28a95b7026114560c581310c5a14543d886e7204e53b4a4a800b15d22b8c55b808d153d14560c581310c92191c1d18515022b161408a837d06fe1f3c198833308520bc417c9563012914561d1818b0262191c3169457048214543328f0f064e30c474081172bbd1996a4a87e50cca3dea3f2ccb9161d199665c957f15562b646ad8aec8a2b044ca15858f05e20be49748f2d0e3d062e332818b0a2918962ea932d0b9d171e5a48ae1169a50fc5654515a3fe52045c98c632a5a38620c5c66503163c8ca96947b0b3e18942e395150a2a18b43f28e532bf9145672a832f2a5a51ec0c594810a2a3e1408185932bea3cb422d85d50b96025c0b085d70c1e07fc1028d7b07024adcafb5515865e2c4c75f946f082a1004ae08ba707a13e16a968f85165a2afc57d8b2b08e63c6a7c2cf852a362c0c5578ac703b60e440268129110232545e4820b042e545456e551b8e4654ccb088ab9134650fc43f8acf178e082ca8a4f85968a2c045568ac51f0a11cca8d9284ac231c8ca998df3157114565938b3715822aa457e804d03b60e4429c92850a2a268c24388832c1f58d42c9547ba90251ea2e3ce5507464c5cb0385c72b23191c32485851e665642b03c5871e5a116cac8823d012d171e1d193171caa0cbc2cf80550b26046481595f9097a11749dd8097047a081c9fb83d50fbe171c75255f98b9614a4307854c9e471994afc95b71e45580ea378b12a67b1c84400933cabfb2cac5a28b01155a02345624f239caa162c22d8f23040e163419786e71c621f9c3f6880306da0f3aafcce550cca0e8c98b95f928af191c324801d28ad4c5e1978425262d57e6a96858b08b63c8c6a78968abef2cac56d8b0128a22ab47c2847301c232c2af3c7231be5) (ReplayFast.packedGroup 6 0x55f6157872f1bc155e615e82a2aac70c2439487a0aa7354e4577555d84160344947555588e611a2aa1cb0508e62ce25b3cb0b16ce2c9a9fdc3e127f554e6571914f15d55486b448e5d17020f7421d551d87ba2e02a8dc6950dbe3caaa8bce4f15c9534658a8b11161a534458b551595c64cac3418dc2a9e33f2c55d54bf96562c9c56a8e5b157d52f65818d47166d3bfe77f8b12a2e3202c8b8880698c7318c585518ba31617528a6ca6b229a299a17dc31105f535e65748d79153d4e767ed939ca94f2cec6638b42a9472d245a68f1f1685462e28e84590c492efe8c58bbf24515226b3e90372739137e27284df0cad51ee5a48683167551e6748880ca8ef1a5c34c8094893f121c24f960e9bdf14ac6f7546d8faa2e8c99051719d5245c281ed03d1015518e59d8ae123f62b2aa20c6970d32024aa1dcb4d1be62b2aa0ed47716994b56a558c5f10c65074a5b8e8717724b52a0ecb4d169248dc59d53e5968e2ce43958b4ea70f4e1c268862500f64c929e3c1d908794ee619494f307fa0af41ea535d83b62aa29a3c45914c14cb634b87d0a6370cc4a4252e7848a4fda93cc6831a2d494e5658b3b15ea2b84185920f842e0f6c18d93de9da70e1454d4b538b4a497c07b83ab1da616941d58b5305321fb28dbd1270e36449c948871ea33f16948f4516bab8a2bb2827d2910531005600a936ca067182c907880b002a413c2bf4f2b8f1646da6b1c24507464c447564d3d90421f9a673caf1156e2bbc57a944115992796718845920ed26deaf88298936b34f450340498096012404a92e70dae1a543c849ad9ac6078a4c7c68328f10bce7588936849304c41248e550d2e1a6434a82f302ce072478442f39e560bcc4f281311caa1f3c12486470cca263c00d84252875263e34c869727e626d402489b9012a26dc4c78bd70ade435a179c1311caa092417986c119ce26b432395e926d13fbe5538aa1233e2ab2673c1311caa0bcc36086df0d2a1a5c3e782490c5a18fc7f78169003615640b4801b270645ac2128c2319ce46a4819516b904218149dd905b9752355a7f7c6990d2e52fc8b542f38262395434c86970f9e092417986c90a46012c9d781690b12160c2ac80cf0fda0d640cc866502010bce0988e550d2a1a6434b82490c8e0bca795c63d04910bce1798cb305ee1b5a179c2f3275e1b5c04a82ef19cd0bce9dc82f319ce0252784c09901260cdc1e44d0d9a1a0072783ca8107a9296629185270da1283e3fa87f90e6a52c21e4d5cd07ad0926098824917aa0f22402c6d70ebe3fba1e4c1311caa1a541248a5929561a6434b8805079245ac04a8093004e26dc4b28791141e4ebc96b86df134237cc8564805849229640988e550d2a1a6434b809702d25aa45cb85d5082a175c290851d1e0e1b7c3609383102a20148454f078dae0dac3f4866d0fd9171e2e38b3a9d7f2cdc5578ac71ff22c0a725c4972675201681d8ebf29563e843fa89d310fe44944028dcb88e6085c55c4d4182ce1892691c66b0fcd2de614b874b0e31201675f8815207612f66dc93c685d32c0c3b18b00849304c412489e505d21a6434a93e502d22e5c1e485d52652027425e8804879305a41e48b9685d304c412486db16f24cb409882490db62de419a89e51e120ba2611c07b1e0d2de609882490db62de43c28e310da21754249905a96f309244f282e902621b6c5188167082a2de42ea8337012611645f486d0900b18ac151819d1a4509261248e5502621a6434b809702d2175428e8d4085270a4c1ea42498262092434a8c2324a605a41e4d35d1c95092640281311e561b7c1e49279066a00940988e5716f20924116807d2652372a93cc1311e561b7c1e48805066a04c472b8b79003a0924a5e80349e570ba41e48335100a04c4784ca3116f3395caa143c985d20f2472b82e916f220142e793291e12499a5bcc80505d23cac0b483cb1bf6384caae8b789e57201417485d50b9e13bc266955d0c56529c0cd93471bf528c683b8cb317621b4a402c13124f2395217bc2f90f210ba609888050db62794b5493e51892551c4f296a902621b6c51892e71e560bdc22c94f10baa1e1c0b086d30c560ba427e84f50f7d4b9e024804b0da93cae2e585cf02ce41dc22c804a94635aa4795877f1c9228c40b08c3e85ef279499481310db61b54368878705ee0a8c0b38e571e120f4a611c9ad02612016098941d18465aa4aae931b27ca4b9c4d38804a5cf04c461196a927ca4c6ca0e955d28c62016973932929ce508422f84ef0c5620145d282a2a8c75aa467b803523a7007c00e8dfa984704c4a0e860f2776518c24b859318464f948e954638c1e395434a8e4b27c950765cb8e5527cb1a5c34c8dfaa3a704c48e9809d0136183c24287d1066a0cdca4493e50926576cafc51d3934e474caae53c7a0862c02996c24b0a493caeb548cf7006a007c00e804b283a3caa93cc69524a6183c72589aca4a704c45cb89aca497528c59651f396261d8c58851d38c1e4eec5c6861116da0a5ca3151b187463c324d6c6990d2e19fc8b58027136a26e44b289ad233f1d8ca3c50778daa0bdc3684e318a42147436845258da6149436a4e27a8da2bfa4a8c8250dc2494a3b0c3a3262d04c6057863d02624cec4a8876106521f4422d80af0c7a04c4194933b0b3638c497486030c0e545c2ea921d02d2)))) (q (q (ReplayFast.packedGroup 6 0x400c21f91b587be5472801c30d05660abc3574bcf911a2acc0ed8af52a82297c5108a970b56034406b80df02a6400c2b2947f127e0c644258bcf06be0d841ec82c927265a5cb39500392461f2c2a89065050e0efc47489630cbe14cc5c084b707ba46d2689cd892d521b6cb4f88191fe254c44e98919263e15045c2923900aa4d448018a9f15c62bac0ed8e1f01a251146894ff18db63fc2689cd13102951163af88112d2a0f641af87cf06560cb4a2256958ff22764425843f087a0bf41c88d0f156d400e6c488190db64c7cb4f96a90a822e143198635247201549a885ab18ea106c1f089d3139a275c48c88e112c634bcb438a2b15522a8423985650ada37643e585530772400c1db56879b125aa436d969f18ea276442589d312320f8420d8819263e15045c2923900aa4d440ed913b087e0bf41938d0f15722b0470f8dd901a21d7c503958304961b4a9a8cb1715ca2a8c63a841b07c24ab40ed89d90722212c55d843f048a4d425c2cb3124922ba44e989cd07c2246447096870b56246420d8a7f148e5a443e58dd9190e0edc16f8b84ad0f2c2c4cccb190a9e5a4240cc5412d523624b4f931f065209248638999166220645854999933249b43fa89d310fe24643178b0915f22c6c58f8e1f08e61a0c06886af04160d82936c62f16492666317967e8a833624b5486db2d3e4c7c2a08b0b162e48e455181db0cb2257462f8c752d0e431c57245419b125aa436d969f263e5aac2a0941110334c7c59396a92d3e09248638b191656153cb4a89388a831b6c98f969f1b125aa4b558999183e24644ae89d30cb2195c3fa84e3103248e42a048198db64c7cb4f8d892d525aac48c89d30ff20ae460f895d2ad224d447f82492472431cb3f94510a9e16e425989390dde292c506964b1031431e34a8e5693331b6c98f969f1b125aa4b5592392d5a431c194824924da11cc5548999163549b65508af91333076c943865901a225744cc835ea18f5ac42398aa1218e49b2b58caa9218e5412b56d2390ada034440b8d13882a0c9c63b8ead25f61e3c68989b4ad572cc491c8ab32cea076c32c895f12321594705854f15ea092459256a98b2e44f2a20c3912603076c026865912be220c9808d959b2a04aa9d7c699288251dc04b93aead3f1b6c67585972d3d36de5598acb166236dc5834e9d957e2a9c1c88e9cad3f1b6c675859f2d3d5a860e08428ad3f4c7c1cf8d892c860c9c36d8ceb2d3e16143248f2906f95a7e98f85d7073e0c9c6c4964304922f3c2e75699940e03144da5697a7d216142e74ff19fe2125436d8ff10d2a3c3c526804aad2b274c48c969196165a2e5b38564ad0f2c3449c8b109e0f0644783531f8db64c7ab42caeb15ea360c577567f96362c943958b1eacf74a1c2b49675960e11cc59d567395662b2cb588af4acdf19142cd858ca60f4c1c095566d83b64b3ab32c5732a0d5406a80857cabc71b8460e4ea3874a3ec47ff81131c3a0cc42918ea32bc55976482890b10c201ac2889570a62b46a498a83d0a847185481e40fb8b2e03ec9ee46c395e22bac6648aec81f7598441085970fc21b7c07d81131f623874842852314a24db48e1864b1c6e3a8c136837e8b93175c8fb4293866a0a4a07dc6df2cc2165c07d91f7285a508c74940fbacc21f8407d83270b923a4c401955e8b93165cb3087e10dbe421408b81190b92162c19388211cce03e4361903716b7557c03f46c3864e13ec23e829914f2577c3258969013a3a3a2e4d16d08a631f4025861d09f602744b48a79085103ee36f9085022e03ec8bf916d00f618742e440fb8b2e449c87e86df210a0464b3087e11042597431686c30c96027407d857b0c3a1ffc23f929916b63954b3240fb822e015407d807b00f211fc94c8317004a08ac13b83750fa15996a9696651ca654f440d5665aafe206287ec44b0c1643f2842c597210959862cb94caa10b42145e1565d8dc2596640f8fb6a85b15f4a1680c500462f0cac9858ea5db1cdc976565790161d3c7445655a31e2f22b29c5a11a79594610b87352325593e244848b16c956ee2ef95baac8f2f1c3d08279055e094cab35645961a2c6c2ec8b26ac874c745928b310bb22c5ab1dcad716362c9cb1ac54f0bb24c62b12c8212c43202440384031d11587e64e892f09360d4418f961d96f60fbc6a95615a3be1a3c3a1561389360c743a18691125d58467ed93d8ac1f1b7c3f4560b8d2a1b7c6b1560788e6325460f90432bf736542b44e319c621342afcc43b087a0bfcb0a55f78f9e117aaf9c6811bc157be27e8622a0a7088411e827a882f0bfc20b9052a7530e3c18f80d5069919f664a8db90422292462f86831272360ca1b833f07f224bc42c8fcd203913de40384f70cf9050e07c83ab0b4a4ea40a142e7862a0b9c17583cea4eb24ec60f8c9b12ba12ac93a865eabd7208440488072bd3186481b55e591060492165c32906be488c07c82cb00fd39ae1f8830b1cd610eaaf0c3392b5d576e10187cf0a4a1b4c3c5870521f60072ae7caf3146a2b7aae6d5431629501e727940713a62b145608ab910fe453a682cd0516255716398873310b148ae39d922aab731b7c6f34d059a0a2c5aa86d50d2b715676200832906bd474e00d91d2a40b44c4b129204ab332c2c5688ff5154534c6a558d30ab231a0c7b7558582a60ef2ac1c699140d) (ReplayFast.packedGroup 6 0x132c32385cb03221e2434a89a713a24d3c5b6875ca15b317c5b188411702267439f92430efa1fd4854c4e1126d419e34a90a8a0c31a5474c413382660152815c39d1f2d05fe691817e9eb7451c8c64f53842200342bc834903063d6a799c39b19da3a4c53c4f01a0c21c7a730c333066250826abc6151015348e40982e5102d2dc645b8c9b1bee3c042534a2387462b12505c79b08851eae2cd8d3c8cf7202c30d8ef88c470ce41ed83490c46544478c45cd8b9a2af2160c82116ee1d1c30c861b1d12181440482c5057e0a8c3c187810036166c322966f058206e473046239d0a2c32160c8210f56348a151c71b170e1f0422e8543099d09cea8c8b1281fb13ec2bb40c588020ca481580fd0042008c06280f106be282c3f1807d08fe15f2062c40104e640ac410881f01fa1c3431182a3082a288c0628021174e0b040778b6d14f2175c19486b3073e2f5c3d8835d04ce30745b888170c5e2c845528b0916362be40ed867a96e32c645938b0b1a0e153c83c49c188e62a82160c32908020f54a2780790581188e19480fd0fa21c34010902b104209cc20089c1144603445d380ef07aa0b04a278b6d0d2a29e45558b0f16522c742eb81db0a9e18bc9e642c180fa0b043118a7894471c3407e8021205620841948401141601f403c86232911270607e80f101f65702386c0fd0046008412490d7172e355cb16870d1ff50a8e07e80210652100463f80c7079a282a07ed02b103e09cc194840116e229e4151839f06be03f45d38ea907aa1c2c72a478d873e0d7a151cf5316e229e43c682a3205629e440f89c10eb213ec9b68f3314461f8467549c196da03e42bd42a3a056207c4e08273065210043f187df06ba0b2c02a81fd15021d3415182ef04f91e368158f5316e229e4200878d059613ec8fb478d86520f543f185770af613ec3c64f5396e229e48158329080201f403c82c105963eac3f1936d25321f425b8c2730652100486b8b7120ce3a4c15e8f52a0cf54340fe82bd20ce03f4505502b8802202c856902b21af182c12450ad8802202440584fd065200848338ef900fe468c063939ea0cf01e40cd8a0aa0571004404880b09fa0ca45b882c11d2601fca86819b03fa282a139c32908020eac8f5835d06be092407980eb1f560af403f8273101213f44054273865210041d5835d104209ca7d5c32908023eaa139d239135a09cc02b4a23865210041ae835f14462a0407c8faba7824942799c32908020ea49b7955f06be0b2c07880f90e9a468c0b6809903820a8c9284ecf91fe48d274bc95d120648d26fdc5d918e71bdc62ecce51ced2ff639a8ec894fb48e44d6902904da015a4efcafd0e462c024dccecf161925962fa89418e621fd2478c4df0ac9170e02696168787338c3bc850f0d750c5e3e4831d063e20dc7d589df10c90b1e16383168097012cb10401f929613a46a985f9056e4b6a00ec38921cd006e00d801d1022567200ed02b1e6655dc40b832f1af9006e409801f003a006c6fd404b9716595a024c31b18e5009e8158f3317ae012c2cd859f003a007c00d8bfd0b86009caef831923a6192c09880490dbe3172013c04b0b3e419c00e801f00362ff44dc902b1e662f5c86b80e10b360f0c2e180272a4e14e44a088f1074642b40ed830b009a340444288831cc6326c47b895f1aea4a1425489cb27a6197404782b905ca0fbc8be404b803e006c00e804b2056164431692c70b87006c00e801f17fa007400f801b1372170c1d1902b1e662f5c86b961520ce03841c389650262007400f801b137229f42a790ad20563ccc5eb90d72a4e30ac9a64965a15a435c833801d003e006c4dc80e1009640ac79986db12ca549c74b8c2b0b361f2c62e5615874a170ab09c61516ed170e00f801d0036577c19785c29d2f3a5c36a538980f20a5c9c4559d803e007400d88171bf718b46fd5445a88a1faaa8ec3a9090551163f686e11055503e27c8e668a8f1f0c2a3940e808f04440868d0d008d4ed62c481c720ed4e4e7f19351959e156c3268aa119a2092457c91af8a9e44f62ec862f263141ce06f8566a0071054a9b4ff18b2e0eac0a180f723b926b61d583271c6e3e5c0dd89ac811b14e40469015123e1e5442589a327a62044942467b8a7211cc53d8a43140a19ec6588ae701a25672726cb0916322c94b2183529b6f1b7c19394032836358a4fbc41b19a63bac8a88e5d10c2354c1ee873913ee10fa33dc53908e632c432f80df12ba01bc39c873719a63bac83946738f960e3c1a541978ce619ec0cb81e0974739343ea477389661dcc37d46a18fb62e8c6dc447998be307c2a792890fea159415c818309ce354c41f806b10ea242c4ca8ff108f203941a08db72c2a24ba23cc00f01721a8423c4ff1983e153c2b284e7120611cc23287431b6e039405c80b7125e1bcc9da4db7983e159427390952c262dea6c4c00f016e4ed48178d138a1612e25e7c5a502862d4c93d925f09f2189a5c2d193235d151e2a3807d062920661cf84828a83514432c4483ad3e4c7c36d8d892d52150440c8b85090649b491c862f154a5a1c57344839fe21b6cb4f8d892d52206498f913d0a822e1491c805526a21e5c6898b3b2cea51ec5a484831566076c57a9541160e297c5108a970c6618d43bb924516c6231c5e78cb10ada14cc49d893f172a22244258db704a2)) (q (ReplayFast.packedGroup 6 0x1a0c3358b10984f2b4c5688a9d0c5e11cc99f94168f8b085c355897312ea30bc46e862315ce39dc572479396562b5455f8d0924f22ba2335c66b15b62b4c7898ace8cd719ac5628a9b0d064dd2335c217184e2a945568f131541146e40f912089eb207c4038809033a1f9c27a807f058a1f14335851a89eb207c0ce807d0c32187427a87930c423a0c205541797b62b525abc6df16ad39ae3918df31342218c5dd82811346322c97889ab109621fca1f8adf159a3c0c20a8e6b15a6505c2308f1a9cd750fc781841d083e28cc53587231be626844318bbb246e12cc5b188bf1cd608541078288a82f0cbc376830b04a20924a6c83cf297e0f644e58a29953a28a47cb5231959e453c56849258a160a244628925011618e426c4e6b8d061c8ca0b4d8f9b1e268a653c58f0dd61b9c57e8ca71676208459b86bf2cde39ac03a861526c215dc86fd45922d939ae55483911956395456b8aeb21a20c6c66dc8f711ae188a653caa90722013459b830b19322c6c65390df161a178c9188e6b082a0cbc66d83809cd7178c55483911cd65a5456b523195d65514a8283e12461437e1c8804d06162a0c50686b3178659bc2c785230d8e006c16896c70e421cf439d803515d655141f0843b11ee338446b8f9317ae22b486f8ad6ad8f0e44026830b17ae2b5c9598b690eda274c4ea89d919c2398c42582630f4e465493482130a6a107c3f24ca78fe22cdc18594ab166a40ecac792b313462b5c6708ca704c15b16562872b158132be3ea8caf17c55b0e1978f96ad8323344b5893517920d142b4561d8af22df4b0e83509383270455149fb95d2106c4fd56bf95e22bac5718ab7011a2ba2b5ecac7156e376c56256bb96062c04ad18f029093185442448e9877e23a42df55ef901657bc40455eba38a19ec7ed95eaad731fb43f4859b10553e064038f8110115ade195832d01255ad63cb8eff234d322664487dcad6703ccb58c39d06bd03be0778092aaef18bcac64961a02a326c4b0957692031b7c5b748e9920223a219bc33701253ab612286dd1d5a4fa4a0d931081d304a409580b501d15ab63c0878300355aae5be834d0af20d4418f83ef2399587e1c282170d02325464e88310d5a2df41a684e708da1f2cb0f4f5790424a8a5a8cd43137a327460f80e1071e1ce4b55846916a21f2c7ab56ab81c20e3c2bc86a727520d440c391cc8377208440341b9837606e41c0446b906611ac5c056a986520f52b4ac32917221ec2b23c7e30b1958561248b0b1632153c7fc52db87e24b6aa50d21d06b215ec27c857ca4ef109493b5303a776207c30e91caa577026ca505259a99e1ce4b2351db863e0c8c56a80c515d146c68e295e90cf53a5e4af895d1232317cb3d93032511269612489a50c5e2b4c59080c515f239349a749a58492269406283a9105647b4b078e971efb2c0c5838afd085a2bfa74bce692ce632e4557961703b6476a734cb211c9a2c6a4d2c813102e423c20a91b08c4309242eb8621018a269440f88031cd22b4456e8ad515a6153c3178e9726e139a673496150bae092458c854f1efa18b482e8aa701c22bec92c92bb0acd496673496150bae092431089a5103e2c642a78f7d0c5a417455380e1070e159c49a893b17962e54197968716ce4962b43c67f1ca94966a3f8b27063a0c7c5968a7f1412291c5e48c63067e582c59487671992311c40a9233891249627bec2492c2a18844d2881f24660eb42cf92631ef9595e43f8919119e2f241a1856aa46739a4b0a8aa701c2092458c854f0c42269440185d7065e159c49a88ff2465585612485d70c4203144d2881f1cd25854b2b862f16422a94070968726a2387c58d5687983e2574a478af8ac2b39a41248621134a207c2eb8251075a167c9319615269e18bc5028a7b14862c8457c8b1d0ece14e423986811b621ce439b95a924ea21fc6d18d9b179207a46615615902e563420a95592c2959ce59f8aff18e62ccab0bcb031cee2cda734cb0b04922c2431089a50c5e207c589881323e61d9c1978e689d2f0cbc74b53718dee2b3a734d60b161d13be2779370934b09243108f852c2e092431091ed134a39a406285d72caf58ecb2b9350ac7758ec5545657acae2b746fd8ad2acaf11ccb168aaf18e62a92b16c0e103b6476c2b656179cd20e8cb078f7c934b26941d1960e934b39a44d283a3190225a4b0ac78f01261a6c72a49a5961e39a42eb827316262c2c77f89b90f3e269432b4e69849239a4aefcb0b0c5e2c22a47c53910a939a61248621018a175ca47854f0c5e09242eb9255065e0e8c596960f269e5a4459489350ece2f2c40a8e6925fd523e5698b1915f249547f18b21154a523c9a74e138c1a04c25cbce13172e024aacece81012555de5858b091dfe49caa93c9430e1d4a562a792870aca198406f80d72529221e14f8886aa331dec21088149f3b17747ce8ec8aa1b4dc438d54e78d2e12542c58643276b163c9da858aa79b03e430b857aa7831d8c556539f94b241da9b7c62f15f54d3e593862f16354d368a08a0ca58f1e24942c78b003548d6a1086d9196638a60e48e28a3d71f3c195832d29cd025e3b18b4a812b2c6c58f813b1641024e0498097012a006a0adc15b0ba5474e3a485450f753d5e0c38f56a28f091436e90668f0f2c542f18b228f0b1e1c3c2801a934f40d42c9475d98e2) (q (ReplayFast.packedGroup 6 0x91436b470d89e251e210fc077089604c412491712b72201c40582cd043e5544ae043e980ee0fa43868ea91bbe2032718c6970d32024a530c07b1d5259f2386c3e9089604c41248e7b0e1a4cb4049470d889604c41f482491cf652122a5c54b0a32172a1f4c077089604c4530870d0982024c34c83e9101a092474891eb0fa129861f48077089604c436f81bb13ca59f4260809323d652121f4c077089604c4278870d0dbe1d6475482cd101620843f083e913cb01dc22582492ba51c363869347275e38c23c8c49514c11c36290879128a60264a3b89e48897182c22591f688170664164835b0815112e225860b0aea399a225c70d2066182c2d28577089603b4751952b012540ce2cb860b22c1005686b8249002a202c2d293bb20b640ca828c38516d60fc4b2889d29ae74c746b9501f95ca2a7c5718ab71ff22baa7a7cab3162e3d3c5834fbfa4a62d325c7d0870bca2e3c4404f858e7a0fcc8f84ed39ef23b4c54e4f79870e0e4455a4f4f95c22b2c7fc8b3a9c332aac59f8aff116a2b0a68bcb2716561c8c5964d1195ba48c456b4ce580ee208474491671015334e5b780770746015413e93f705d643c49b48092903f3394a4747a995562c745948f7915b11e4e48b853919a63efa218c4b3276d06ae80f807780ee10c440f81ab018a32ac2cb859b24f113d6aef8e0a835701dc3c984f50db61b840d58af71e9e42320d5c1ab103e3f8c03b879309ea1b6c3708f850b2e1fac688942c8357207c7f180770f2610c427a86db0dc247448e58f4f1616175c5008a77147e2c345848abb161e2a8c56886811e32577ca69804d0722076c671865912be257443f88831b46240c8fa81290b7606ac18b42c1a0a22a6a0ffc7a906f501de218807715f207fc1608afb26a2031465fcdc715c50b0627a86e100ee1b6c3c9881f0c9a47448468d07195507fe40f8fe280ef156c03b84f50db61b8416081fe91a3169c44d42c1903e38ac03bc55b0f2610c427a86db0dc2207c7f182c115ae2b049c98aa9070a474407080770636345c46988db119a30bca4085670bae2dda160c81f1fc61e4c21884f50db61b8446882c1157a2b4c7fc8aa491a32b645618ff915550b0627a87930dc2207c7f184730d020b0455a8a9b01c215a449a88cd1c3247448e58abf0bae18bcb1642c18f26207c7f19267153a0b0432685d90c5e39dc67294168583207c3c98391197e085410789f5146629ac3408ad523a22b3420d82c122922b6c8a28d97229625fc46896670d6a207419186392c9d452e1c8804d08e630bc6478beb0ad2421c8a59414a28b0e44026896b12e62f2c6178c8f103a599c84386370c72451265fc04d13ea28cc34084730f2e300c65f896f12d625cc11885d70bc217645f591cb2536452c56689dd1251499e2398ff9042e01246018a9f12e6472c61785d71ced345e18d83870c451e4e27a86db0862499c370881f1fc6345c3c981ff873e0c9c7e38e0d136a07fc3e8527996122b946e38b0a9a2f10c4933881f1fc649e427a938b26ea1b8498187cb0f8e0e2c10b8d17179230644234d1789ea1b8421892672606207c7f1927907161b6ca2c938b26ea1f2c3e38a0114ee28fc584855529a62c2c8e88ae50c46106c68b82c111b2234c5889467172a2e74470930d0e5a44ac7ae8fe8a9a729dc500821707160ce402687970fe2193431781db0e22472c2eb865912be21fc44188d710621ab40958f951ca611c406e8fc4a97f1d1c38c5459963a153c587538b95f2153c57b53759636153c5865303957a153c55d52799546153c55252678b2e207c27a86db1ec232aca168f4f0fd6344684283691a221f447489298a29313d436d82c12665423657e8acf15c62ae40248afe9f0b2c345728abb161e0124568443189ea1b6c40f843102612fe6688861517f245227a7c81f26063442613c9e31952440a3e2c5d928fd1e4e569854f15a1146e252938a80ef2b345728aeb156e01dc57144f5acb2207c3f483830fce3e1427a851b10160f649e791cb0e8e1c84613859b0f26167c7a794ed26ea1f145688b1124f22b923e2c473224a25d446e884b0f8a3c2ca888a9e9e9f334457b4c27acb2207c3f38f8509ea324c28d880b031e4f3c8e587510e8e1c847a7859b184d386655b831b1569309e3c98c27171202bc2e985cf0a3e13443248d0b8d2e2792613c62f08362b345729635153d2e2620d8ae68f8b2b5470c8acc819f033c049466ba11a2b5a28dc81f0fd20e8c3e284f50e8e146c40f87e907061d4c7498c9303222e346858fdb0bae1c847a78c270f964e4c99f926726ea19ac57f8acf17122b8a933c32f07a20f5472a820724cd4cfe5958b1915f63c4c5854c27a67e0cbc1e884152726309c56a8abf15f658545534c27a8b218bc6135459963a2be468f8b08984f309c58794d31621309e9a88d1f184e4c645555393a69e58ec586533fad02002c5768ae31a3e2b923e2c51b103e1fa427a8c9303221d4c7498b8d0e8e342c7ed85d70e423d3c9c987c50f962644b40933f26ea309c18d8ae51ff22a7a3e2c4f50e8e1d4c7ed8c930322207c3f493931e9e146c1c187e70ea63a4c5c687471a16175c390881f0f894e4e19783d1084e0f54933836b0f0a081c36947c58f264cfca76866ba6ea19ac3e25375956a2adc54d94dd15754cfe9c98af68f8b1f14613466b8f8e) (ReplayFast.packedGroup 6 0x362210dc07d06721a545b8821b03ce4df43e884c32d6d2dc63cb8251009a1bac5b84705953e2b8c575847308d2035c0688d030bae55943cb855b0fa654e44fc8a6f146e19fc342868123be2bb4976904304161c1481b84d511be3626a858ab68e0b20341b283632be25adc24a95f70e0a4b721aacae515c61f544de8c952a72094419c87971b12307c62f94af15ea1a545758ae515c63624a698d0306aa175c8e254d38d2a2bac57287c70a9e1f443548ae72d6e1c842668495078a53d4afb43559a0611a42eb80d11b22082c82187210fa20d544064d91874e36441b2832b2d6e200481b840709864df2a57caeb13f229bc14d93270d52410c94987f70d0e0ad40c19566a94740a49a88241206952563d880caa923153c2ec856515c636262398aea8113153c2dd85b91b12054404484b8a8f317dca3bc0df1c29519e06880cea4434884a2cd243295d464639c83ed04324642a21c76f2843107440a5417871250563eb8c6116d54fe699387f4a7ef076c6524cf58c5a162467a53f38c6a4b0432c41d18c6a07429eec1830ad911e660f8479250d3fb61c68fed069a0d448e687c9057247ea9dbc38d20121ab4a388fc50572434a9d7c31f01b60d32148c7c70f960a429c9d0710d561aa4108846aa7171a5c34c9560a7071afc7964f6398823d8cb0d537591ae349a9b4c1c72825145e2a485170c86162a75ec4871d794d462ce8fae9fb3153c7ec5307a60e159a11ad65f04692dce0168b72a68f0e44afc4bf1a0422fc292cc06924b1269632689a481ff199407f510d8fe244325c7c0df171d4cb60789442a5b703c4aa94ba38bda2e8a93bc6832a653ca6b5b949080773ca401d5061870e4b6a3b9c6890ee533661988cd89e13058c784502b864e5aca682c77f20c10cce197927682db0c9c81540f1866205b2049c0f1012505760ae809282c7058c0494117822e024a076c0ed012503ae075809282d305a404940cd819a024a064c0c90125031e063809282db0ccc04940b38166024a011c02302d90086010816c84e72c3c57282731a0949e65658c4d160d499e5a68acb116a2c1a92fcaa3154a4a24559494392864a227b9caaf15363dcc54f52538a9e17842378d029dc73b8c6c3412d95a604b457352359026382ca7251719c1a2aba7e8caa1154e45c47e852318b3e20ac7af51f19662076c5594a4d949a56728f5c62f1639473e55f862f157945c6553862f1549459e1cf96b8a21b393cac04f01a21a441c049452589961e2478085248f1f1e3c4b4809282bf057c0494337866a0cda7d5c19b1d26182c07882bd1f5515763e387f50aba1aa28b0d0f724c145263e7837d040a48ba706c59f229103fe08983a500ae38344d680fea2930e948a4841508365b0c5785149902e18b47d7466f8cde38aa8a2c0f72a1143c60899084945b449c51690230e2d43868e7835096e716ec2dc817708922dca846c113074a0cbc02b908ca1af43142018b8b1d26201a862c80b0c3e3be285dc08701121df2846c37b028204fc9eb80f503c51f165a280cb0d061f14590505b8b4a1faa086c10d27e519be1d5859f24be3fc4337884299af335c1a44eeda1ce0fc47764665874a167c7d78b59092e416c0e4908d0f9e199282dc78f20b542362cf8b59092e3ebc0e4866517620cc41999234a0b750842c48eaa9a3b07245184bbf8bb211cc68e489b8262226c5df875d2a36006a819c0fb19a53ca65df86e69d470cb42d08019177d39961968e318b2e4f726f3c1d90cb937962cb8115285a337e2cb95e2977f306419680cb0eaa337c14c80cb29b221aca558bbf23ee175c3fa89d313aa368c73194ab2a5a3df4b148d87167e33467298cd1182d337e1d18cde977f032c43594ab177d337e065832d19a60cb42d087ec99a720ac7db4bbf9676032c87080cb169a2d0ca648b490ab616ac316962322fe121c6648cfd12f2368c43189a329461e7c29c8bbe99a318b4243917e983b4314358497b8f9e25ec7184c19865a29162cb8e7a93cb1e1436b46258dbe0e8c31249b58b4a0eb49314855875a215244dc59f0222291242ac5a724c50cb6196890102610cb6098832d0e1b1b7c1d1931b00aa189689f8d0f058608aa225cae523e637621f4c59b24110cb609892090b36032c098821faa3a1b7c4158de68197112c0658b8d043e0fa42038625044a0ea4a438365065a4fe2360c39f064e4c6c4da87d10d824e0a312c70d08960fa410f813104920e7c19395c1263626d43c78ba700464aec312470d88960fa410f81310c92191c00d839f049a4e0c193931b13690fa6225813107d21b7c38683191ac6091434b8cd28e1b032c302821f00ee112c12494ed292a1c34577889b15c91c360658605043e01dc225824929da52542eb841b0e1a226c77f8aa31616566485d885491371d8c668898f229e3064732470d96562ab45888d5b15b50fa6065860513c9087e06586050896087a065c0770896092406583e91042169c44d917087d3112c065821f874a04c42cf890102262d6453e8bf300ae03fc35f910c8197112c03b813107d2087c01191eb004209241cf870d2d32032c36f969718391c3663b8bd726b6337a10fc21f10420fa403b844b0262092438685d321f603340658f291bca574a73dc3a324c51c3610f8821089609241f4802300ee04c4386945309a21474ae986df1bbf))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x107c0e983d9087d06ee75280f315ca36445748797059e2a7c0dd853913f229bc51b8ab7172624dc026876f1396259c48f8ce709523394b2e8ef293970e44026830b03b6222445d884b025622d44e58091068e1fcc4774ea581e62b9457485390bae268c4d4879512c63a6454f81db0cba18b48fb917f08c241f274cc665059d3646574876d1b222e4c4d48963059e43040ed8e918cca2a7a6c8c797059e06ee36f903281e727e45378a370ab606ec32685d90bd617bc2f6958115ce01dc5788ae30a722bac0798973192a258c4d08ce719ca43043b681db1726226c54f4ce78c6a5932672c5391cba433c3d3876f10c24bb20ddcaeb059e06ec574859b15c6175c2398ce519ce2bd42f18ae70c7a392c2c5849527065adc3e84ce7859e166c9048ab7263e2bc441091c51e362bba672c2cf03762ba42cd9209156e4c7c57894e72d6e3c6c5c88aee83770b3c6738ae315d611cc36d8af10dbe2ba42eb859b156e2b348288af510423c6c577867b1d2206ec1668ce516d9339e57482cf0b361eaca738af50bc62b9c31e8c991c960b3c078811702321a641258d0d1ac61b4c3af941319cd36261cf8edc81ff167c07f4d3d841622d25f2c0f10fa12dce0e68e369473045c8424851a91e2b8a33bd0c52c22471224cc46128590b3e33b807715ea2bb44288aeb13f229bc51b8597059e2b9c24c882519563d8492a8ae3159a4cac54f8ed3156e4474534969b13a6439c39f8d2d21b2107c20e93c88933165c24c8ab70d870e8ca22449995ea2ba42ee862f15d65a6c24c839f064e29f454f944115c512661288af515d217745758a6f146e2b3499595ad2b5e29a41c28cd713a6273439f87cb063e0c7446b91bb11fe2dcc1a842cf90a2165c575867700ee2bd457682cf15de58bc395849923ee118467e84872c02162a24cc72b0d02175c3fa881313a618b46d18be522fd0b3e42885970cee126434d84cd259a384c9d58e99059e5ab4a2b81191785126642891070b2e4b6c08b8bc30c8e126233bc85115da2bac3408a3915ea19dc57380cb0c1603ec2cb91f7292a4b34230932b099a1ab496d896b090e2f2c361467795da28e457a8d3d15d219dc4284d3d9b122bb2428cae502622b9c4288a9f1a7a2ba42ec862f03b619644af8919292134f60988aed15ce2b94575868115c6166c6c88a3915ea2084ae88d3c9b2311cc2a78077104a2bd465585e32b5e2b34b2b89d290a3167c576885115ea28e47af8115104a03fa428c59f10a23d5c07f4d8999762bc260cc5a50fd921466c48ae918322b9c03b88509b132bb46c48f5715e930661d68aed0262169460c8af5288a36264a88a3898331694305936d224e4b325b8cb53026119de41092a3035515262a4809b0a3219da428c62f246914965718acd15ea2da44e98c8b0faa2bcc1f886df0a4a152c578853924ca3aca2a5cae313a6322c3ea8af310a2152c5734851a28e30622a5c9d319161f5457989d712c624642ee8e7715ca26d4b368a9e8a4b2b8c4e98c8b0faa2bcc48c8af50d2a1a6460c8ae70bba39dc57289b50a270154312448195c62bac34a8aef0e5629bc51b86990d2e02cc55b8a69159a206457994fd07261a842388467139e0fd446f435584220a4424d4071a86e01c210dc51305b2218209cc4730e720c2403789a11ae903ce5738af52a722b8c57584730ab627e453785d701e62b3410d8af302620d548049043156e0864a8d852515d217ac24081388a4b2084aba8ea50c824dea240c5d70a490d562eb8aeb13f229bc39081bb15d217bc29292ec843703cc5668ae715c62bac23989f914de28dc1aa821b0f8e3f543548b5125da2a7c2f792bd15d1086e57187d51386326c0798acd15d611cc4fc8a372aca11a4ab580db04364024354904323be08644278851009e14d4255421b95d61cdc39c885081e7175c573953915ea156c3cb80f30e420f14b3e8481098a56ac2a540f3aa722bd45738ee90bae2b8c57584730ab61e5c354932120861f1c576820b04362bcc4108ae901e60f1474084cd2be21254afb421b8f8e54e457a8ae715c62bac23989f914de1f54ab284691386034464d8d8904362dc2079d6b70ab612047748ae315d611cc326854b16da20041b180d101e611a454f8af3290e5afa292c55b026254e434a8ae315d611cc4fc8a37159a3644390874f20121aa455b91df0dbe546c292937b0fa243ecaed84cd01653646a9c83c50ab604c44d8c6951e0121465718a6f13f217ec29c8ae70c9a2e044288d530bae54e457a8aeb08e6156c3cb8a3706aa1f547ea89c319362dc42558bc90d521c841e284810a962b3410b89b08a9759f49d984c50a9536262ad84d50e6e4d4c81b84852086121c4ed820b2d6e0d8a10dcae315d61ce43829043156e082c10d4b718d021a146a985fb121a397c909848e8e0b1ce410a904284372bac33f8ae308e654e43828d9104351c1677491c515ce175c2a78d0286ab2bac57186871792083c55b8211159a156c3cb84730d524c9c57a87d513862e740f48cc315da0d5410dc7970ab62b8c3ea89c3173a54e4575847313f229bc51b821b0f8e154ca698bc915da1b0c65c8767198620540f482e12465086e5718a9f0faa270c4e287d32a722bac23989f914de28dc681956508d2175c068870517921aa4a1b820b0e421ce4b3e885d11520e5410d8aed2296) (ReplayFast.packedGroup 6 0x314c8ce8c390b2a48cc9f246718902105424a80f10d9e295439087f101320b44126842505d63b947cf81110f7a19c41be964710513e7e52a87f10dba3e7c36d93e49f3f1fc486287db137a271c9728c5f109654c464387f309d237748df4671892e04448f787bd0ce216323d9c8190f6639947bd44818d9e120420a86d71bbf310c2c946d79b82045c1bb86970db112063678481233a1b5c2c987ad1afb190c322801a8daf29543678d992d8a44443f88481233a43145ea93e50fb6271464789c3116e26f462f8dc11d2241f402681030232045c09486970db243d4117903500360984a6a91e5086e452c26392892cfd120652a86cf1b32370439087f11afa4f9440c86db1ef61e4436886d71cca03c408b8f67090209342c782bb0fc61ef26beca550d9e35f46ccc6dd1bbd35f688886cf0fe25b1486287db138a322c64789631afa164c3d6862d23ba388c6918f9f102e59fc20f85dd1b3246fa6bec10302263ecc83e48058f9e47523d6c24d29d243d2367c7ad092a03c436747ad94aa1e143d6919d0c8a04642c946cf94aa1e1408c875f0d9d1eb63f88a550f0a04643af87ad186e59fc62586cf902a1b3c6be47ad823203c424a8c4b186e59fa365c04d1f251b2652a87210f9e1a6434b87ad0f7e1e1436486cb269220123d6c7f114aa20949f287ad0d2e1a643e78a550e421fc408b92210d9a0df41c0838323de19140e095070b1a462c06885952cfe48ce8a5854f0bc63852910c6d7049a269a901c43b05fe46fa8f7c78526ae006a8eec6490c8e006a8bbcb330e562cf2732d44914aa1fc437091771cca59fa8bbd1dd22ee0e1c83e517794aa1b848ee907d22ee38c48a551dd822a295282dd05b1832209437080570286002c84687b29a1b002c0144111892a125c08c8d0d022d04362c7858b022204349cf4047892a125c0234e619cc24fa26cccd991f8546768ce8b26a37f46c459a8741175946c6399872b0fc946763958b2aa2972c443958b0ca2232c043958afca18b4314a55911115960e4c1c293e515c2015c8675111ad8a43141c9838527ca3dec02b9110828703dc2d28f61028620948ee5111a956433e71588251359431686296c5072241f27bdcf7b15ad43165658391156541f6556872b155140ce4e98c8b0fb2205c591862f165d407e80f81bf0041407eac381bf00453d7e588870f163d3ce62ca84970b1535de32b865909c635da780cd5325da08643584ef399c61de49374ee993862e7405889c7109648844de4eb39046584a0b2c06909d213849c9900902c93a9623987c71a56351c10b821904223f544278d5309d2138c2b684ab01c2013a74cc7d518c22a62748c59d16b1378e10886ac96af1de460248518c72378a41ac77b253e30323fdc681192a317c4978c83067e1fda167c3f12511089e352920281e703846b9402995c61ecc5788aeb044e2b9423982cf16ae166c73d8ab70cca2a7c3fd80f31e360e4441a8aef15ea208433d8cab07b22b34014885096af0b3c3328b571ac736dc3864b57844e2b945718aeb08e61ecc16786652d7e2a7a3fdcaeb0ff62ba41138ae515c611cc167867f0d062bbc28987c70f6603cc42885651232274c9fc8af5104246c2428c227059e2b34332901e8a271b7c6b1931306620c9c28947fb8cfe0b3c3fd8ab70dbe358c078849516ad1fee3e38ae30f662bc41138ae501e60b3c23985390aca24ec64d90151d211ece3d98a9f0ff60b3c36d91ee8f671fec1678bd30f651fee2cf859b153e1ece574807715ea089c57280f3059e2064a6d8acc8a9716845e94227859e1ecc11385258b4239ea113c2270ff62bd43d98acd01e60b3c57495e115ea2bac292854b264d1fee07d87b3844e4cac74c8ab7159a2bac54f89f914de28dc3fd87b31d662bd475289d3223a2b8a3d9c2cf045e089c9958ab7159a2bac74c8a9f070e25d44ec89671d4a01dc5788e5b1dd236b457788b30d2a32743d987d106320dd41a680d11e711fee74c87fb13b2259c75281ab00ee2bc474c8a9f01e62142774ce99153e03cc2d0885190a22ba2752c227159a03cc6968af48ff7089c5668e99153e0e1c07982cf1d662bd475295ad15e21b6c8338aef0e561fec8ce89d29d6722ec74c8a9f00ee2bc445a8ae29d4b414457a479390221e4a113c2cf13960b3c7528597073e31b4193835f059248241138025281e11fa087c39f064e26d42d28f6101ee45148df8057027e0b240a18843021e01fc0f1882129653a962cb82cf0afa272e19381bba6361f4434b809281e706ec0798ae50b42272c1678aeb1cf62adc5e98af10bae47dc2308f1b15de2e4e1938b9093970b3c0798ae50376168473d8ab717a62bc45668b931395364679a838097272b345c980f315ca06ac0dd4b9381e62b940dd82cf0b422f4c57889b51eae2adc4e5caf520a22baa2bacf0f012506ee57481bb15e201dc57a85dd15ce0b3cb4f86db01e62b942eb85971cce47dc332911128ae0934833857483772ba40798ae50bae0b3c4e581bb0be2176c57a8ae701961a543d984cd0b2e4b324e5c5d7059e05cc2f985df15ea2b9c065869516da1f441e280f083772b8c57480f315ca14e46c88ea50376339c4fc8a6f146e339457541bb95d21e5c16780f315ca06ec4da8ea50a722adc49b8721061636442eb89f914de28dc4b3884b1ec220ac5758ce5101a)) (q (ReplayFast.packedGroup 6 0x47dc230882105ee2b7456b8ab515c23a7c78d8029006a2b6a17bced3178659bc8aa80d10c86208479a837d07021f8420a842517620bc468e8fbf00521c6c3648a34845709b428a915523ee1b1c410859b2676163c81a86430c8a01ec03c8199003611fc94c802504560bdc1b487ec85ef034402a87e105ee1b7c98b824104ee4d0c8cc802905fa0c6c1ed841b070e0d2c654843a85ef403c0688ed30dce43d45d2875f0f160bdc1e985c72956265c01446c78d8e4cec322859b0b1e3edc3f5851504da0e8c1b786e7194e184c30b90350afa4a6467a503581422a14aab4ca784da166c8fb915526c2445a363c59b0fd60e0c7db851504da40d406883a303621b9c9b08497092a1b1c9cb801b01e216241c08415084a00a465390df23ed329e2eb86151f7e329ca608735132d40d62cd916ea00f2d349238b48932f28d474f45158b3632ac2cd93cd04da015428a933b0b1e190c3228663284e006c8aa839f064e33ac4cb86e7049a54d49c584f70db1265e12093f505d609dc112822100fe11f408b45158b3633ac2cd826d00aa1f8428a94270afa15dc9c281b1132e272c3734997864e557c82a8241047a535228ac26d22da184c27989970c8619142c48514994f329c56049978b364f345e1900723c119a666c94a284db4c4c81a86df075a166c8f481b102263a449a8866925d218b4321826d2706006c1bf841517620bc438f8996a06b4c4c33286e68cd319a42c650038bd2216227bc2f92a3d04d609a84f69f67178c63a4f9f8bc64a5274fcadd1d3e2b5c7bdc7351c9d3a7e4e98c8b1d3e43b456f4e9f93b2212c1d88add26862ad433295ad1da63a7a79dc6df19813bbe193964112f2359c80191689dd31724668c97919a13796316917e8b93325462f86a90fea11842e44ddd904a16843f749eb8b4a0e9482d44798bc611e2367c44305fa1f02079c0f3222112161fa85f31a9506c6322930e81e71fc407993e50faa06c420f88170c7218d4b3f919d090a4af483e448582221fc407993e50362107c40a948d0e8212048b4839525ca12120d8c4810fe2246c088948113862e745ab965f137a317c0d891bf00b20fd470187f9229617a42f9967f233a41a431e85951f5e1b3c4f5907c982b13e494c4a55883e37724f5c7f101e64f943f981110fae271c425876b290212044e18b9d2cbe27146478c1514aa1e5c5ab88130ee2523440b8741083e121477481d5030a33fa41ac39d23791b3e3f880f327ca04441ca838920fa3dec7d786cf24f5121624081110fe203cc9f29481072a1f744e18b9d16ae597c4e3884b138a323c4de8c15036229543cb8a8b166a2e04a2c88351192107c0e78817254211020f1c9eb0ff103ce08880f303c612147d786cfa1062d62242c0f303c6044452a907d0d9e467441287b32532121484287eb06d30da43e847b380f6151427c918c8d9f03cc3d98f7b0fe21b3cb3f85dd03b634b461cc9d712c64b3a079c7f10d9e59fc2cb859f0b36452c83e919d263a153c0ed80f31ef60c9c1cf8e97259d078e52a8c39022a3ebc1d2811300ae050409f81bd0326078c41287ea98731ecc7bd87f10d9e59fc088907d285a478c8a547b38fe21b3cb3f8a55064e0e7c65595e3104a5b148628057233a26b431785dd260241f2367c11114aa1c843f881310b2e1b3c8ce87b31bca47dc2be96c5218a175c9d580d1187239943f58eef1e7641f40ed804d0256220c47b895f21c61964014862d1caa255c8bf845b01253bbe0888a551bca165c005942d211a00a2732c597074a0e7ca164c398b2e1fb467583a528591ece08881310b2e1c8414c87ed210a295436787f10d8633ac1b4836d001600a472a84572532045c6118207079d1b3e61c8671853253622a3c5e91ddd1206088917683631cfc3988b348223120424a80f10a8e044408c8381048a5b1436386cd1d5619c424386cf222229543d980f102320e04117837b0706295439087f127ca1f6c4de89c318be22dc64d81b120fa05b47bd83f108363c24b4241b1809a098490884a8822319c42a38481092a03c424b8487222229543f88f3500360e041bc82d10206044408983830db61b7483e93e52d8a01343ed8c911386271464d8c8f095204a40d884e3189e3992338c547090212540788497090e444452a87f10ce23cd400d838106f20b44081811102260e0c36d86dd20fa4f94b62804d0fb632444e189c51936323c2548c87102e04a4271945b1ccb05f48df467189021254078854702320e043668a550ce21ece40c966f1ef646747328e55005119c6240849501e2151c08c8381048a5b1475580b306f60e0c24b91110fe2205c31686711a82058cb3f80cf0c5e034481a919c8ce31fc49f28481092a03c42a3811907020914b62837b07061f6c64381a1138e212c4de8c5f2a624b943f984e92405151e240849714aa1fc420a86710036109c2a386db0dba4f94b6290c51f3e1f6c17f89bd138e317c42595310fe610ea2a3c4810fe2125c338801b0382109c0e48119082a125407886cf222229547d9824504965b1486280b3019e034481a919d0a8e1ecc4145035823216340d087f10c9a4d44b37859520fa4f948a587d9192226f40848c1f10f64a1c643881712a618ea7d9c4810fe2125c338801b0382072408c8415092a03c43678a5506fa1b4c1c1869923161634a83967f01a2) (ReplayFast.packedGroup 6 0x18bc2ec86592632259c845884b018a54f46db93d315890ba68f980d30fce032c1e9859b1d4e0ba43178dfb2075034e3aa82f301a61e4c3b186c70e09219e4af88668e0b1e4c3b1952d1d4e1b7c3aa82f301a6032c1e985970e0a562c72a95470d2e1afc08b858e9157371c01447938eaa0bcc3c980c9165504d62d088210fd61854a118d570356160409a93ba8f2754b436f80d3019640ec32687928eab034c06583d32a5a40ec36f854f23e61d540648ea70f2719943c9475581a6032c1e9854f23e61f2c3e3952d05d240ec36f87630eee295c50c8a8f22e22b1c02680c90b2e3a9c3aa908b042e0e2c71788b312ba098c433c62f060a1b24add8fa48eab034c06583d30a9e47cc0648ea70e0b18bc0628e0b00510f4e5908763163d0bce8f983d305e6422c3aa88670e0a2ab2433d1f307a6034c179908b018a00a419087c92a5a40ec17484730dbe1acc06587630eee2864547917116422b1c026839f14e20f6481b84d507222e3c3e288b311ea245c6d0929b125224b403588ab0472027a3e2cc95183e57ec3564705aa5a40ec58084730dbe2b145a287c901a63fe4026908b018a0e7c53883d92a7a0e44185843b11ee23d43ca96070f3212aa1e9d1f32a5a40ec36f80d301960bcc84587550f8a2d145298a1515162c7c5628b01155a11cc1e98c95183e24bc38285690d0a1a1c06b88370aca037c2f0885887a754b436f8ac516021d54556804d207611cc06980cb163e2d1445989170956129c3cc8487178a19fc1c883d28f8b47cca96903b0dbe034c06587630d062864547917116422b1c581892f178a013423989170e5e1cb43e2947f2536179488c4793963e18bcafe475581a6031401480cb1c1a1d8c58f8e2b0ce320846e38ea685e754b436f91f305e61d8c562903b16023fe43328aac85e7383475f42998bb2585a069d52d01a640ec179952329561b7c3b18b03158e0a64b1c8f1715ba11cc589859712c10a66179876301a6548c3aa8299295625cc5ca8beb13aa19c43fa85d723ee53fa338c0d305e61d8ca9686df158e2c0c8b8804d20761d54338863d267647cc243907a85e754b4069903b29561d5436f8b4905e62cac33891f30f2609b45564793849200a45808473158a013431e933b090e129c54a891685e7034ca96903b16921b7c5808755053252ac359864d05e6175c8fb92c285e72d143b78ac51516294c3fa89d718be258c17993c10dee07443c942f3968a0d4c5888ac516a62b6c10b88d52d0e56220a4c5dd0fea18bc71e40d3aa5a1b7c17989db2a4654b4179903b0dbe276c34194ab174a295c50c8a8f22e22c0c5638b210eee1dd45d889d313ae21fc6dc8f170a5a2144364820f042a119c4328d53106e0fd42f481d50292034c4334bb1951e286452b87f513e617a42f386c91aa52e96a9682f30dbe1d8c4edd03b29562d145a48ac5163e1db43b789db01923d7a4edcb451602274c4ea89cd10fe398c47f89370a6a276c35486b1042a2e942f4885117592e9634287c7151628545298851175a21045b1892720e212e40a485be93b72c0423980c916210bcea9694ab0dbe276c5a28b49166a2c045628b1f16562ff429c82f293b754b4a5586df0ec645c45a68b03158e2cdc5908b2d0722076c0268683177e3b242ee8b1313a6275c441896302521964081862d178526660be8fb492c3032c1cf875512c220ac3f549618b4219c43f6490993965702482c39f1ddd11ee1978e8108f5171e30b8845082a310c5cb447b9caa441c5cb81690666174c83f801b26b633a2025c821009505fe2398f168243048457c859b0fe2165c7344121933202bc2cb859b0b3e276c4b0812113822aa2090c5970b3e166c057899913b611ec5638b130c5e01340bf891919c24a1c11580d1073e171c63683d904164a244eb8963102e196420a8121199e4bea0bfc95f13a605fa23dc5970b3e166c057899913b6258429c862f24e6257c4ae89190f2a317c48187f90fea39445fe82b90e7624242aa93030a9e204c23d87670eda241448690ee92130f6401885bb0b7205e42248ba514ee24225d2c53923664a1c06885c714d62ad4035804d124e12a428484b893b74dbc57b8aa117b6257c4ae891918be46cc94387f9159e26de0688bb092c326dc5518eff12c22aea4dbc54f0aca307c48c895d13a63f440bfc7f90fea0ae40e8862f0dee295c50c817e9333166c59689990e6a34224ccc59b165a165c58580af0b3e1fd44e9891911ae276c3b38ea71652266455f8aa7136e2c2a4edc59b015e1fd44ea8e63165a37cc55f49b7849200a45c9899115aa2e7c1f3838b06951b065c9800a83cb26dc4d8849513b502be3f8859b0b2e4c74057859f1ac62e9436080af103207925d8c3d90b8d2e9617b931c932f1dfc38c46c588da1ab211dc09d04761b123f0c763246d1e3620e8fea8d9321444309245208d1b1e70681aa8cc7403c98a4645aa961f6a0cac0e7001a065230bd68f108a13143a486090ba60f140b445c7864e1e321e9c75f0f3a3d3436c41059922041462643698e721aaa17bc00b049200a2115cb2122e246cc56e40c984da166c28a86c70192198c3098617178645fc8ad916d0af9032628a826d0b3647dc8aa822b08a611fc03d8a852ac2421473d91f70456114c8aa826d0a2a11fc03d8a852ac24214b3794050d8e03242799023224e))) (q (q (ReplayFast.packedGroup 6 0x317c620873507ce1fe4274923f1dc23774471831b107e2174687889111522314497821d1bea03040f5957297e7317c54c83e70ff23104471831b0abe036c4978153035a2fca7f5cc5f07ce1fe462084e9247e3b846ee88e3193a0c6c4b8834f071e00b40c2883f10ba224443a88c5032a3ede2af80db125e2fcc78ac42108464274ac24bf3ac3652745f9909c8f0f317c1f385cd0f2e1fe462084e9247e3b846ee88e3193a0c6c2d592890bd21e1c5008a3f107e217442c8875118a05d468e8971069e0e3c0ca4d1d98be0f9c3fc85e9188213a46ee88e306363c5468e4fad9186586a6fac3e706360ee4a1482dd11853476687892e97df175c8aa8786979b317c620855b0e660f9c6c187f90bae13a43268ddd193a0c6c5f78bcd06963b9c5fa901d01a257142308fad0af6229c2d18d1d001200f45158df5043934762748ddd11c60f9c18d8d1d1e2a24ba68ec6910e6634727d9cb0d0bc62c6a5b2ca5b143a2d927d2c5a3155134764718fad0dea347278ac5b31f9a07aca144d1d9eba0ef2687c2b7281a07ba52cca591a392fce04381528b9b238c62f831b16d2106c69687212c3652741408d0f17e603cc78a8fb30b9a2c3c09886811f4a2c222e6c41b11c6317c2e6831b200a4fea2e6cc5f1a5a2da439088e30836586c1408d0f17e603cc7d9949d1fd6327418d8339076217347db916a9fd7343c718c6e11c613c5664e8c5f07ce0c6c2ad927d1a4e4a2478a81311f671a544cb4f15993a317c1f387f10b9a2c644a8925e97e7343c3cb8c5f1a5a238c20d949d02f62da4274831b2172377464e8bf317de21744c987430dda03ca722cc5f1a5a238c20d949d02f62da4274831b000e24bc32685b30bf12fce1c28ac11a1e0e1c1c186e117e62aa2687cc5f1a5a238c20d949d02f62da4274961b063642e46ee8c9d07ce343c01680b710ba21646a988a9118a21cc4458e451e9a2dac78a8971070e039c7d9855f02a6021c84e892e9e2b07ac78a821c9e9b2c4c69391709e2b34b40bd833907620944ac593811186021c3b781530b5e3452722cc5f16d234b427488e3083652740bd831b217237741f38c9d2c36343c06885d71ccd343e1a5834f070a0e1c01781eb22e221745b58d0e9bbb317c6ee8a8f16d62a0a6eece4514ee3c545498c9d18be0f9c3f8831b1a5a175c7a68a670dc2399c068834b07060e1c6ee8a631f7f16943614f4d93c62a0a78acc9d07ce0c6c7a680d11e293ede3408fa58b6624ba7a6ce4514ee317c1f387f90bae15fc2308f4d0af60e3c2cc8a629e9b1f5c751c9c319364122722cc5f1c8a156c64e85ed0bc629fc53d8f4d152604c475180e11ebf19945314ea38ab604c404280830102017402c805b07ce0c6c1a787e5042e299c75185138d2a144a7a6c5e314f617b453f83e70636487c95e8a6283df1a8c0f74df587160f9c8918d65214a37d402189c31936417a6fdcdfb1a593cee2f48d4a9d3f0c9c81492b91f2d39a6112832706c238f674080929c5f00d400d4045a06e0d741b1838301a201143ec4c078faa301c3d34dfb8bae16026d4c6871a430c844664d0f91520872674cc1f244a01ba667d187100d056e0ce819902b613340674ca982260e04126801b0b3a06c2653c6950b3620843f587d117ca0d9c24a8a16992f03b42be4967804a1a744b34c818e7e3484b244c4d83aa0fd40f14c19885a1cd4a3087f4982b21ac9a78bed0c5e49b42168b1c97db2c843178b2c977f105499e4bb1842e0e141f88d2d14d2335c4e98741063e0c7446b90e123752e9619b87d096a71f9c45c4a958af615dc07a8b6d1d9529c68c29062936f4a244db9286946b076c1c8812893b715144ed4a0b992e300a4edc6132319259e38c871d0a42133a4a1c3cf084e0bb6212801a85870b0c68782ed25cd1f9e1c8804d03b614e46478beb12c604ac80a948f01a236a2161d13f1e7609141d18d0f0f9e0de416192be8eab024c1af46c78f9e1a6434b80932b0519c62cb8e67182a15f2174c0e11b7909be5f68df681a709bc13e8b4d01960f4c06982e92ca63a9c3178c8104de09f45a680cb07a6034ca9682e92ca63a9c6e38af10ebe0cbc3c88597290a045c7848d910b1d0ba6069826f04fa2d3406583d305d20314890867100510ba6845826f04fa2d3406583d323e6153c8b880d30f5644f4753427d84fa47cc137917105d2422c0708a8f1432295c53283f115e209244a183d285d3034c1cf87f12d7109f62cb80d30fe21f9c064882a84df09bc332952c84df034c3b182e9165609bc2cd8cea84df1b1c8f98763278209f45a4876d0ede422c4b385e3163e0924014826f063603841c38d27146a327447a875492cf422c36391f327821d8c13e897d16911b1e3b182e91656034c2d087ed14461d8c13e8b4912ce1b1c845496781a61d8c1748b2b0b4233aa4b0c3f3225d235634b869901251e4e20f81cf283d1d563cd873b0e7a282c8ca81cf17591c16183873d1ae90ba6326827d01a620ac174912121150ba63b182e9158a09f45a486c7a0a240ea174c27d0c9a20ac3b180d304a2288c3f4427daa5a034c3af86c705d20e8c79d824500aa1f3c34c827b04fa0de43128225257d0ba606980cb05d2594c75386c707a618bc3b195fd20751b1e06982e905e70e9460c42e9aa5a199406583d323e6153c3b1952d27820ba44108ea728a2) (ReplayFast.packedGroup 6 0x21402c87e50756082c12c8bad014602a436a86d3090e1d7c84b80a70152245c3ca8c95134636e43d28a9700ee2a3a479c3ab04160e4c47943ab875629ac5488a93171b0e3402d808500ba020c02c80810fca085c4794a9195222a5c03b8a8f04b20eac535805b010a0174041805901022eb451389a310fe396c5414a9184b20eac535805b010a0174041805901022eb441ec83d07e20e14957876a907b0214041808100ba01648d843ab84b220f454983ab06c20d8c1c183d90ed623e47318a90875720f4549825907562a465138819151d289e3cb80d322350eae1d58a6301a2028c05289a3110636d21d5c259107a2a4c02d808500ba020c02c8081175a029c05483ab01ee120c5398a77151e034c3d289a310fe453c541483d872620f406880a3014a1f544e289c7191e212c0958a6322f20f643b5483d907a298c1cb84ef06c520f61c987d9138e212c3b583d9073a0d92277c3d9191a1daa12cca83107a2a4c2778a97014e02a497889c31cc6289c12c8a8e944f289c41ec4ef107a2a5c34a80a7010a020c040805d00b202a402d8819151e1f9439a87a71342317c7bd8e5714dd1fb61c183910fda169c531483d907a2a3c53584ef152e029c05283f1070a2a44221483d950629ac2778a97107a419c1178b8d07e222dc47c83850ed52e3610b80a701460972479c7d717fe4112277ca8317e62a4c4798bf315262fbc54780a7014a13bc0628a6f1522106c2204a91907a1a5405380a311ee23e46708e63152113be41e8bef151e1a5412880a7015229ac8a688b3116e338464e88f91346278c3b587a7223629bc1ec87210ebe4e2440686d10e2e2e342774bf397de2a3c41e8695014e028c1c987d71386398c45b8a91a2362a441304bef80ee289e5498393107a029c05187d7138622dc130822f20cd20f641e8a27152520f61c9883c944f20f4479c3911ebd229e1c58f5e857f0afc744483d91e62a4c36d8a8f00b601740408083010a01643f28251014e029441e8a6b229a22cc45c88b719c232744b188f91346289c54b89e314de012c453483d91e62a4c53986db151e016c02e80810106021402c87e5014e028c054883d045e098445c88b719c22fac4b188f9134641242398a7717de096454b4bef814e029433b8821114f110488d88112ad120f64798a9314e61b6c5478695014602a441e88b919c22fac4d184a9090e229a41ec8f3152629cc822820b10792f36410867a944f029c0548258907b029c05180a501520c9c6c692fb073e2f5c1ec8415038a20f424384a9123e212c21c48f384a2029c05187d30fae270c45b8c9b04c208bc3758695014602a43bf88c1a1361b62454c695092a1b642c593690b1d229e6cf911a907b1a5436c941306f91d0e8148a628abf5324a53434f800e3d920f7d12b04623314288848c832b4a5c32c417b852e0f52060c0c10bd2179c42e40c18ff21fd41fa873f10b9021e23085808013593c6624007810e030462f83e70ff2327419c94491e7a001c1a78008810f030462f83e70ff23274128808707123b9a043cc5f18820f9c3fc84e9032a00bc6ee831b1a1e24bc20d8c5f07ce1fe40ca88e32c3652740f585b3010d030662f85cd18820f9c3fc84e9032a0adc01781ef1bba238c18d8a5b0836586ca4e81eb02f6217441f8d531326253c060892f0b663f5404382511c890ef679a86d281830adc35186f50e85021e0ca8c5f18820adc1f387f909d23774017885d118a2164453883f1122238c18d821d1b0655b40608153010e06b47d640099dce0c6c6ee8195005e317c1f387f9188213a4687892f056e2174462864d11c632741a5855f203a20f42d98009147e2f34ab6434f832a317c62082b707ce1fe4274802f03de37744718c9d0636289c20d838d293a0d2c7739113069e157c1de483d832a317c62082b707ce1fe4274802f1bba34748014787ab0e164a1dec5b320390d3e62f8c4111c60c6c497841b0dea586a156c117019d065664e831b07ce0d3c62f87f9030a00b44b881950abe02ec4798c5f07ce1fe462084e91bba238c18d886f10ea222c41f82ad21720ef421185b302a5065664e831b07ce0d3c62f87f9030a3104274802d12e217346ee892f032a0e3c06a8a5b1672477c6d54195863624bc62f8c4101e61bb464e83e7069e1fe40c284e90f0e00b44b881ef0b9a37744718339032a2ce45259113055a42e479e9147077a2ccc05b868d0d1620ec41e889110ea231478a928901cd065662f83e70ff2061462084e9005a3774471831b12ee126c41f885d112221d446281952ada178c5f9478783de32742e68d5d169507be2e68ddd11c6327462f83e7063631043fc8ee1247e13a43c3855b118216ac2f481ef12e20d3c01680d1107e217443a88c5032a0e3c5f78f3683df23044718c5f07ce1e5c770923f0ff231042748ddd0bd200bc42e88c51bea16cc454831b125e05d40f748c18f0e156c62f83e70ff23104274923f1bba327419c8fb71fd600bc4608251071a002c773864d203923067db8feb18be310439a83e70ff248fc77088e311813ede62f85cd18821cd459c478798be37742e69047143a1e5c58a9205117a222c54c878707ce1fe462088e3193a0c6c0ba90231f6e0d3a823c78718be1e5c6208735247e0f9c77087f911c63fac0ba88c1a04605eca148df503d649c44605023805e)) (q (ReplayFast.packedGroup 6 0xe7c3f68c59041628fc5e48a3a8fdb38ac1cf8c591f8d1b5636a8a5a8f4700f401f81db0f451ebe32193508dab010402186d50fa91dae1d08cd88dab270c5ce8cc51495171e52585c714b6010402186811ad51af633f87d08c2f1f5452d45c7808200f40218a4b0b8e185c52b842d1986297c4bf898110422fac45d8a4728be28bc07d8a3f1cbe28ea30bc5c7149601dc4128a5f008200f40218cc512f2260462f88bb1a5a517c05786c3145d171e5258041008628cc36a8a57104a291c30b877114a6331403b8a5f0d6625e462f85c7146e382c6e38c750c5a290c05787af19d5171e19486b30ffa1f4434d85c7148618bc40b8415022e31da2e3c1310b8e05a4049860927724eaa30bc07714be1a04359804100861af44bc8dd9102a204c01484150c5a18bc521813125ae185c52946d5949610b43b38a5f018a376451b4499970e0a7c9f042c3a8be28ba054c15f019d029e193824528120e6ca01931127160d7a052c29f052e058c0ac84c300fd028e04d8942810b2c8403b8b228107249c25c4081941e2dac7d9405b8bea3d0a029c05100564334029405980a200ac01e8b8280a3029c549805114ce0e8c0538a9300a2299c02c805b00bb03ec2cb944480b7016453f80a3014e2a4c53b813114f629cc0528a8280b302a40538a930102020c02d808500b201740518fb51042209454b8a8f085a1f92054c0a715260204041805b010a016402e80a318b229cc3f28a77026229ec0528edd14fd0296239805b00ba014405485d924ea39da051c05114ce029c54980a314fe166c73d40a38146014453380a7152639ec3268a97014e2a4c0288a670b3e165c5318a77043e15bc53540a380a2299c0538a93014636dc53540a3814e2a4c03b849900a2299c0528a7724c6028c1c3859f14c502960288a67014e2a4c36f89b500aa0b0a051c05114ce029c54980a3010a020c040805d014a016402d89010fca29cc531847301c241247a3812a8933014453380a707462a4a12cc0f929e502d60ae807e814f1b5405a8a6b09321f644e3884b0ed60f6c5378259152e474453f80b514d612640288a67014e028c05287d9138a271c6478963109634bc3b5844104b2175c1ec83db082a2a5c537832f07a24e948078a630256038453b857f101a098694887d0816b02d424c8261014e02944e3884b0e861102130c4990fb102d65418a63067212640518081014a016453982610fb62714647812b025203a405a937902111e8e64f812889330204041805b010a016402e805114ce0e54531838914d640a41228fb507063364120822f02da105424c8a7f014a02a462a8b9d1ace2a2c3ea89c512c6314c32e8d2f14f618b42eb8b972d42173a24cc499072a298a36aca8f0faa270c7318c9b22361d7c0288a67014602a43b1876715162a1c1228695118113be54480f089330e0c24c838914d51266028866914cd09863ea84731d4508a607b8dcf044a4fba028c05115260e4c0288a9317ba0144549822914d613bc051805115260c9c822820b014a0d741b1839d01a23284531422984a20ce411489c3116e4532114d0b300a30144541412380ae3fc2028c0810106016c042805900ba08a47da8051152e01dc54787672236268c6d18ce104a2330c117812314d60e148a641239a9e4bea028c49914d6048c54780810106016c042805900ba08a47da80a70146014467086d50ece09b440a8a63082a0e44a9b82608dab01443ca8123151e0204041805b010a016402e82291f6a028c0548a7f0ece446c4d4896314e6204c93984a90c5a29ec243917f026101460918a8f0102020c02d808500b201741148fb5014e02a4028449982462a3c040808300b6021402c805d04523ed405380a900a2094402b812304521b5424c87a302623ebc1368e371f322d623d1c2290246126436a825100ae43c47d7826d1c6e29448e1449984521b543ca888314e60ce40528a6322ae29dc24c90488dab220c05180a50b3e165c5318a7707163c8a12cc3f10ed501464d180508287153c74b41238452094405380a504b229ac09183830722298c02b814314ee04c453d86d525122764425843f0e8710540b646d58722298c1c1822904a20f646c68e9f075707ec814412384b229ac114825102461dacb4483d907c2105453783291b1a4bec0fd824f013a0bbc4a1412384b223dc670888314d6029c05180a5208a0984105822f064e0e7c5eb836102060344091874284b3094419c838507e21dac47b8ce1229908a604280830102017402c805b04b22eb436a8a6b0fda2a4c1148077107a2a5a114c7ed1526096454786d514d60eac11487cf144e26ac425876b07b61e8a3f6c6d5171a29aa3d1ce5514dd1b561938228875708a41d582290daa229c54946d5871a0eae1938a6a845308a44798a9284bb1f542ec854f1a6908a612c805b00ba0204041808500b21f941d5820b0452016c042805d010601640408bad014e02a482288b319c232544d18db9152e01dc54780d30e461e8a114c05b010a01740418059010209645d687e50d060eac10580a7015208a436d8a8f01a61c8c6c787a28453016c02e80810106021402c87e50756082c12c8bad0fda29fc11488b3117232544b195691b722a5c065862f14f508a61c183ab0416094405380a304ba08bc36a86990d2e08a47948bd68dab016c02e80810106) (q (ReplayFast.packedGroup 6 0x120400284b69ad71a243b38f0318f60b746b5958e812f034c04b44d1865e134400d4db594221dc450a4daba43a15626cfc4e51a81366e15a8d41830e21722e2d1dd231645fa0adc5c502b632dc266869b21f64eac14b9529059a47e22e2c15b004a059c04c832f09a3109c1e441c781e61fd20adc16702b6582419b84272351056e26883370392071c2e2815b21f5134619b809b1a8207242e290fb09a201ec0b383d71e120804a2a8efd038e15fc2bb8d9b150a04dc1bf4d9b86b20dfa04bc097168d056e0b383d123521314708815b00fd363e14f8dec9aef03c41118225073a042c91747318e661cc418a4d6ba74226826a9c5c10b7a28bc2ef84a69a6b042c2c64d2f93e6380c18a45098b4a2aaa041c90318be590c72887f50ff216ec2dc873d0e7605e4226850900d6020a68ec8370fd934661ad835904fd20ee41d88909a1f0fbc9e34ce99daa2c3a672c83f0629336659b8077167503062398bc90d520adc54140518f460c5201ec0510181002601e805100112d960288b64995b01448894ca180a200f46744c9f807a01447524165807a01440b24c8d80a251a223cc03d00a211e263bc0511e01314601e805124b5310601e80511aed1b2601e80510d912ec6028803d1761219e028803d10cd10c6028803d0861306e01e805119c92ffe02893b697e7014401e8fec97e3014401e93928437014401e821a97df014401e945897d3014401e8eec924b00f4028892497bb014492c4b8d80a246d25a8c03d00a22d425c1c05125d911ae028803d08d52e060288f5296f7014401e961c96c7014401e90a2952f00f4028961e952700f4028964e9523014401e96aa951f00f402890ac951700f40288f9e862f014401e8316803b014401e801c93ef014401e89f6951300f402891cc803f014400f4a87807a01449a3467d80a200f433e45c3807a01442e14a8380a2559a53fc03d2a4108d6028823494f7014401e95a894ef01447e24a73807a014472e4a65807a014453249dd807a27724f4c051007a27a2537c03d00a242822fdc0510bf529ae028803d22f5251e01e8051128d299e01e80512d4d298e01e8c5094bf014401e906894b700f4028964a94af014401e966894a7014401e8d9a949f014401e8d18949700f40288f5c948f014401e90e6948700f48ef4a3f807a01449224a3b807a014499748ef80a223ba51bc051007a3b0a519c03d00a23d02517c03d1f9928b601e915291bf00f402888de943f00f450f4a2b807a014488e4a2780a2457a4dac051226526ae028917c935300f4028900092df00f4832491f807a3f52479c0511fc92306028803d1ed522e601e9070914f014401e8bf09113014401e8fc88d2700f4028869290cb014401e902c90c3014401e8f6890bb014480e485b807a014460d4859807a3cc242bc051007a3f3a009c03d002520ee01e883a906700f44194841807a01447c44837807a20da41fc03d16f520f601e805116c51fb601e805110c91e8e028803d10c11b5601e80511081185e01e805110b5022e01e80510115171e028883e8b0f014442e406b80a201aa253c05110b112060288b80862b01446a942c380a200f442b426fa21a1fd2088c1111c85095e6dc8b3b162e51ecb3a86ac832f1f04a0c831480872c9459d8b170a9e59d44b74041a70a455201fcbe7250900f6240826f14b600f401f8043032e28bc1c98257148e16540208a2b147632443ee80d11386326c70484a680830104517425784de296c0cb8a2f0726095c3d18a2a84af09bc52d8197145e0e4c020c48104de296c020803d0fae270c45b915904be28cc1059144832f0b0c5278481032e387451582571466500ca0484150adf2fa436b41978586293c0cb94031466095c51583a11cc1095e1378a5b14760e243eb89c5191e270c64d89bd18be00f401f80430f46291c253812708c20344240859500ea160412b8a5e832f09bc52d8a3b0586293c240803d007e010c0898a2b072a1e8c3ee8a471386271464d8c8f0952049c29580d1092a125c08c85890b0e01d408b819700361a648dc8826890312041378616890300f44e18c9b147e010c51d84a708e6292a137c2c3149e010401e803f0086292c51d8481145615bc517839104de28fc23984a7123e222445d8a351bee291c5ea8a5684df1204515856f145e0e441618a4f04de28ec020803d0b2e32b452b80c91bee2d4c523456f89020b0c6b18a4e8a2b0384962448185861994527426f8586293c332848100ee295c1618a4f04de291c01e803f14563d6448f8889146a358c517448184de291c52584810b2e167c5158a3b14be28fc2f682c3149e0d4c52b88190ade28ca240ca5f0586293c28a8a57090239ec517448194960b0c527881914661b6c020803d28be29a445984810b9a1dfc34a80290f22549228aca3b14be292c39a879704de291c1618a4f1eb2245c3ca8c5f13461fd44178d870bae28fc3af80d323ee1a54516426f9496010401e8043104a20842cd8a5714be171c5179051146614541368a3b147e28ac239839104de129a2e3c2c31cf6293a161c2c30d02292a161c041007a597c4c088bb14961fb4161965f149625fc5f586d5074628ec36a85c7007a010c41e47edacbe292c4bf8beb0daa171c01e804314661fb41d48a3b107b316483d8a3e8fdb1b54519965f149625e464a85c70d66) (ReplayFast.packedGroup 6 0x2b4c10b830102462c94502838507e22be453487211352105421384252d5a006c2a187c105fa10ec47b92a314562a924d4c32f104a3b041e783d1052e0a74173897d049e0e040df96ad18f2006a4bec6db0efe1ef24a8c7e715a6048c59280c1157a2c6c8288b208fcf0e7c3f349058e6a0c2c95847e7821e2c641808b1b02462c943f385a10fd62094590842d218e2c723f3c0c1021e2c64180832902462c9455e8b1b00420f641ff87e7140e1a7414f8b870b361d7c3f588252b7e2c823f3c0c1060200841ff835b0e0a48b45d286951f8d1c160878b190cdf23440c6c82504d90086194835f06ba2a04b5480a3174e0634010802301d50c063378ad306522c6c58f81232cfe2c940878b1901822af41808b1d263e2c840698df313420e7cb20466f824659fc58f8b2501822af458d9639172a27545b441238762043c58c87d3010a03140258950821f1934060810f0052048c005410f8fa6043c0428b251636030455e812315a619bcb3f8a688cdf048c3f78b09065e3a04060864d2baa395434e8597211a28e4a1641238fa6043c0428b251642206458e830102462c7a180c9051635048e0878b21103203043d8410f8fde2c240608abd1636043c592842d163a41445698af90602431c091430195f2030402b810f164a1fbc58480290a722c6c39a80c1157a28142cb866f154a01341808c5f0fea44c489c85d70be212048a8857708c212ac3ca89a31dd6361c288c76d10790c060268539122e25744d084a91b0e1c1418084870a2237944d4412396361cd43cb864d163e3c5434185c91341043e06087ef1612193455e8b1b0246043c0628ad3042e1f9c552885315f125463cb80c1157a2c6c58f80d31cd5214e1858b5323f91f9e3f78b090c9a03042d2908c8247030455e8391070a2a940918ad2821f00a47c68b890052030455e830b1636043c9078ad2821f1fbc58480c1157a043c55293d315f21f9c47d47ef8c9a156c3f78b2510a62a94b2180c1157a25f41c892ad15a600a41cf89510906048609094f692a30e7c0608b1b163a3bbcb4a8b1e90a7030407f47ef8c9a1fbc53e87d3010a2a940608abd16362be4046c47301191fbe5698af90ab619340608abd163629c407f8aa48a4b24dc8cb9008818303041d6c6df16de358a09cd31b0c49030629287ef0f562c6457c87d30a4a02141d68b09027217ac2f787ef16362c7434085d704a2281429c87671b622dbc390873917062a944068a7b07b221fc46b87951b462f2472f8cc303d2122406047ef8fa614940428b1b163a1a041d68b090272175c1288a0515f211cc3f78b190a7217bc2f587671b621c8439c8b83101a29ec25383d910fe235c3ca8da310a62f2472f84ab198607a4244804f018303049d1883e8fdf2c743f785251042532a3f7caf90fbe1fbc2cd8b188fdf14943e98b1b075a2c2423980850272175c93b8b1f238a333c5698807101600a418d872107b24c844ba91ed11ba349c552452582722c940578525075a04e4b218b25163610b459086e1104a02bc1d187ee875b0eb432680fb0b4f165c36143ad96362c642d083ad104a20845908b25085a149673d8b1c875b1684a65413982722c24b308139161238c409c8b09075a03ec59243ad82722c241d68b1d0b4e149458c45a78c9a44d21d6cb2106a710b458d413982722c744fb8665154904e61a98b210dc204e459289f7154a2c6c502868115f234943a0873f075a48e456943ad88e634b44e9887f12322f241088a5286a704e459283ad16322c6c1a98af882730eb458c89f7154a1f4c0428af90272240458e4139963604e429c8a050d021d9c6d8859f0e6e29ec3ca8e5f1d7a32e21d6c9f7154a169c1d6882123d10eb64fb8aa512a22c842d383ad16362c942169263163927de5e68ad3075232f459289f721222c624fbcbcd15a632f459280c500521f4c0428b1b140a2be40ed84730a72523c658895d01be01bc39b89f6997b2be45e68ad3163628147268b211d0654744128b1d16321a04692969d0e8232f44af895d1b46317c7798d2f14b638e440a877b0f4532f669287410d025a740ed847303a22f6c8608cbd0ada037c18a8e5992361e8a65ec91913a6295c52d8cbc9c9b2c6c72c87f10ab6166c7264e59979a2b4c58d95e324122c8473f8b1c979b038458d87d315f2387c49d893f183e2e5446e895d070e3d045928085229e523c58f8b1900962f3401483d91cb13d0648c924c9e6f120450f4f31a8860142794d4430f453c8e6ec80289e3f084c18a4f15963e2c6459080d30e4a361a0cdc19b08120d7a780d1c52bd23be2776c7ed17ee08da773c21b06293b860ed8391146a4ff40954ed5a4ce2aca71ecf0f1c793b0e2d0882519553a960788117245d399e73391f701a259ac8424ea39c1212e274bc92106290cae19594849cc30884a854e5d864e20d2722c0930af538ae014841b22063dca6f4cb2f0c5a18bc6f48b229c13248c41e4df58116232c186436f81e20dbc0674ded9b8e2ada624cc490f0a4cdc00d4ddd9346257c5f18d751ad7074c5394c8999122b02651c69d0e390aae569925115cd09562ca8b30800b00143b39623102500166e980051946261a002cd6b182606d43f68bf70daa249c41e87671e3e441400289d313aa368c6458e631ace1f5c3d081f104aa08da002c7f70fea061c15584db0b5a))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc09981ff168604fc7a7839f20f23f1c1fe92f3114504fe050813303fe015c12b8af5065e0e942cf81131f2e38dc917837d027e105421280ff032607ec7d08197144907fe09980a1162e144c042854f03fe19947a741ff82662b2c5a480a1162e59d459d8819295904ce12b8af5065e0e8c1b081ff1cf64fa4a4281330c4907fe1d1825715ea0cbca6488d10b3e044c7d7862d03fd23465838b3b168653241b08ae1074651ec0508b170a2602142a796751566015407082e90ad252ac49a893b0dc22f2c5ca92ff1ee2062a451d2b72b79095e12b8acb01422c5c28980850a9e228c570831b11a219942cf8b592992253424389f691a3028458b96751566358c070825e9147095c56583618746144ca3d80a1162e02142a79675167636dc5a194c906c2228c3e2820b12f2010c6639643090e166c99d95e32b6d228e193950b1b1a066413a8853a45a36ea1b0c3a30a26021458380a1167619a408a85a484af0ec40508b3b04a2095c105953b064e0e7c1b080d110a63f1c45180fe90a751ec0508b170a2602142a7967516762064a558d3a84af2cec583851307622d24050808504ae25cc617885306362b8445188bb962e590c73b48a38b3632acaa088251f41214e0508b170a2602142a788528a27028458b8b3b0262092401488a315c20c6c1968acb2a76144c5a4825712ea237433291651565144e59d80a1065a2b2c451953b049200a4570831b02622c5cb3a86952a820e141ed89e32376236447288f7172a0edc868900905022d343908996865b04c41d1832d2c1e451c289882a9147028409888a31176144c19648bb814204c440c8b4d162e59d459d8acb17263c6c5a448a3814204c440c8b93201516962d28b4c90a72cec5a4947b1146095a2d2cb172c863174515425f81422c5c59d8b4302621a04042854f18890286429825f1662209492a8acb16760284761953b15c216842d28b43285a11843d98c03253225d446e89e31caa2bd2442ce49052e234212fc64d0b4a2acc59d859723e21b0c5658391160e28d4026822f110a25fc4c08c8f117604ac4be825f01a20e7c6d948858b4a2acc2cb864d0d862b2c583804d01422d0c59d8cc525fe121ca64858f020626a444288b70f6225f251ac5970c9a1b0c56585a515662c1c0268a590c5a45fc5e18103146a221464d8b9d090e2c1c0508acb0b2e169455990ff0abe11843d8942c94b302845a18e53102e2d242cb80a10b4a1054aa092fb065e1ff4a168e811471028652c80a115952dee51f831494b3214c2d2951d0e190286429854b166216945598b3b1442094440c91f115c23de4a9d8c2715ea165cb438b0714b247d4356846108e215f452880d101422a1468080b3110232745bd4a598b4a2acc429854b1662165c36d8251160e013440c8ae11676309c57a832f23e225cc4ba8c8f117626a4680897d02060344117858d0ce229641c04a8f989e1e8cb3c4853951e214c36f80c919a5214e5a68acb0b2e16945598b3b160e0324598882b10a632aca9d4b878656024a5a9c06b12592a3e54780c910d52a3e32685a78b2e169c3738e3a8b4b16945d786e1233e20ac2d28baf0dc209b22d2cf6114e229f419785a494fb537c412949e8b4b0e942d28faf16b2044c7cb852306fa29ee0e48cb294e30e9419380f7075745141d58a0694572cc4b21926d0ded282e610856893ef25e4a5341fb83f6093a4d4c04d146925f65658ae12a760e2c12f49678ca6110a4acc8bf1079254e0c7901e92a3036c0718ce491a31c6c0b484cb0666006a450cdf31b0e2ae2248cfe717da1d9c8f5429389223ada0b8c61d1d26182c9dd817105250a5630e8e930c160a544b34705871a1c123f3c58711951e0e43d87ec8e0b085c619449987e20d448c780d10d5a11846fd43018c5e18b483a8b0880430c040428b2307261f644e3884b083e2814960843d07c22b9c1ec88171916291c56989c5191e156c1288021154a516c0268af880430e740104301810a2c8c1c987d9137a317c701864d138e212c4e18c9b140a0b1431d8a5f12b2254c17f891b083a22844888dd7088201ac0ee85f50fea2be42718fb8858b021459183930fb226f462f8e031386398c50288131a461e8c162806912ca2a3c58d42c5810a2c8c3ec89bd18be28146978b1a825b0fcc04889ce824702143ea8b22821f202475495ee81831a7424c4085824600a40608abd16361f4c502812d010a2c945c4810f15a6085c18d838517d1043e0968b21021e0aec58c42a387161452096c7970246030409682a302460304014810f16322af458d82c5171220841c88b2507c22412162c12301821e5c096810f1b122c6215dc8251b110a8e3828aa4832f0e7c412931f1d8623447e34123821e2c640608abd1636048c59283010fce2b4c4a890511642209453487210546109c21296ad0036150ca8181968547043c58c8123164a2c6c3f38ad301822af48288b2114d21c84412832f12a2308c18082bb12fa0b1403f829723520a8c4b3901f0f064aa2162c123164a0c040608abd1636043c58c87e715a64144590882514d21c844a882bb12fa2c7448d873f0e822be41c28217140a05cc0c784811c220ccc12795bd074a2a940268a2b11ee274c3c98d2d107a2174245847314150aee19782c50576104c0c7833292a3043c58c8951104a030455e8b1b0fce) (ReplayFast.packedGroup 6 0x2b5c47e8adc8103156c75f808111fa274c55489191a910ba60c6855b0fe204c41744139831a01542ad87f1065a04e4174c0851d1a4d0c2a785e303a303847a0967a831b012c0c692a2832f344456d4143806200b42b541358dbe034c0e38eb101e62282025c135032e0214025839f067218bc2f688171026348c428875f03a2257432c8fc3085e1fb4944887302850746317854f0bda317c4818dfd0fea071c2dc867f0e4243ca0a1c54f13a627344eb891911fe258c2b385bb17b6415c05b80e48097012c09a8197010a17b40a189f515ae2b640e88e031ae227cc240862f186e075e3bc813e83a3274c48c8e77159d050e09a8197010a18bc7058142809704d40cb80850c5e382c40b8851082a050c35981350bda065c042862f1c1600a4197854f00961e5c56b8a2917b625744ad8c5f127228ea0cbc04b0ab61fc40988249103200a4196800a828718bc2a785ed0ab634b44e6881311fe348c42885b90b76143441e888d058235ca025c1350fe2156c2f6804b06720c9c1cf81970262021431781d1134a00a47be967318d6205c0a18421084632e432c8fd30f4628648b88b3703ae0c543a08d2483a304c43f88120832f012c0cb8b930505065e2ad804b026a18bc3f782491726065a025c1350bda156c198804b13a6275c48c896303a2199417b82e884572b3c0708aa083a3012c4e98919026a156c09880850456153c31783610fe248c2025c3310fe20744918804a83a304d42f681c70d2a39545208028809704d42f687f90fea0ae42ad8131010a04d402581d116050cc609a87f10ab617b419887f50ff20ae419f8d630262021431781d11eee2bfa0e8c1350ab604c4042862f0a9e17b41b38a19167e45c41158c1f123225744da8c6b1a4607443d143678dee257c48c836199721ea219fc7f10ab61994706889b18324d3c65c8b328663156c4eb896306621994706889b1efa305437b433193ae258c4e989190ab6358c09882e9810a08ac7e8862f23664dc2160c0b702ee0542141c0d31025099e0a9825f911a20f212bcc6318525a4210fd15118a104d6504855b026a2b5412b8aa7173e097c124821e84bf156c6b9808484af156c3f8859f0d8603fa10fca65005107fe8b48cac826b156c09a81311652021498e8b270d0232042a7855b14125a4448c89d321b2214472c8d2e826b156c5b38b270fe2206410f8b2d157e020e78d8b931655012e2f1804b0ab6153c2d587f10c5e32ec5558aff158614e437b804d12be25743ca80830951012e5048cbb142100fe56a8add153a2b3c5688ad70bb2207c73b401580860054025803f026906ae7ad84f30a9100fe0d588210b361fac014841b074620842cd87eb0f5601dc37381b11e062b6c5c88695194e0d9c01f41ab904257ac03b819781a63c8a09ac04b0086208403b8d8915b9012e00a804300ee012c064802907b60c6c7ab88210c9a04d45868e85193a23d48688257158104d601483db06360ce420d88210b361fac1c1813507463c642978aba826b20842cd87eb07063d5c18d81350746188a09ac8210b361fac1c18f5707b6106c46d8c9d185e23d4868843d039a450c042854f074604561608ab88097005401483db0636010c7ab882100ee2cdc8b88b03070e06ac5898f4d11b22e5428a859b29962b1a00ac0431042012c06283b10c9a01dc0cb8135002a2b7456d811503fe2ad209ac82100ee012c0698135018a2c4c0ff946e832f01dc0698b0316022bf47358ab90746341c3f540158086208400a80850a9e5894390804b00ee034c7ab864d032e2aa466c8a0d070e038412b8ac1009a37cc5c789a30f56246467086e71caa4c6c2b488b50d2e119423780b316c5095e1d18d090fd5065e4108015010a153cb128721009601dc2398197155a2abc78d8a9b03ff0e8c76e41979ff20ba43419481158a288cb0741339766233437d86fd064212d4257828319c904563b186ed21122b5c20d8e6a8143058c1e8404381422cec5838513010a010c08a8132827f2144691883c822b04fc08a8057219e010a09fc115027e0cbc0218a7d1fc504fe02183a5022a015c2cf81131f2e2d647d7837d27ae4cd208ac0430a26021458380a116760454099c26d0b49045608a80438266028458b8513010a153cb3a8b0716762884559805500862b847a78ff901c215a449a893b127e2f2c5ca884b027e2d0c12f818b0d020c6418e831f0416086419f833b032e08bc6618cc50d6e12243bd8833152623240e7841f061a10e20cbc3a306f209dc20a8e6c832708f46c7413fac160cc43124043960e028458b8ab30266144c042854f2cea2cec5108327073e010c40c960b169a2b2c026813f04163b541c88b8f1166325460f87c5208647d42b486871706035c41f413f864e04cc021960b1596206459d80a1160e144c04285a5073e2c5c559854f2cea363463689ed202e03440cc8275049a282c24389a680870e7c1938b0701422c5c28980850a9e59d459d8b430d0241e43e2895d12f204fc021950b13da405c0cc8275045e09046628487134e164c59896430c5a47c432c4043827e144c0508b4316760e7c34083270416010cb21859b19d6578c1338ff7260904fe289808501422c5c5a18b3b073e59d42a786810f8a22cc7e3820b0086590c2cd8cab104a3b52099c0a1162e144c042854f160e2cec5a4825715ea)) (q (ReplayFast.packedGroup 6 0x22dc425802b08ee14240d3843b26aa11043f984811be624dc44e892b0a0e14ec9608418834f0e4c18587d7138e212c28489c31cc611dc45b802b1dbe0b9488f91a11be612043f9889d0886069c0ee852f1256287c28282e1078a14ea297c39306161f5c4e3884b0a120b94409450987ea567a172c3930fae270c7318477061622dc015841f05c911ee0b68ad088ef1cec854402b805600bc13142e585ca0e4c3eb89bd18be1db43d18961062910661c987d7138622dc4de8c5f0616077420c82e3078910663cc85070fee1e8c1f98314878b0e5c80d42d58a66194c5c6843c85770b5415d8b4085ab094419c82d5193a26f487642d588ee13a439082d50f2e2ccc10b83850bae28443eb83c5137a2d0c64a8419161e4ebc23d8b291046203c1ec918f2c6d11ee10b85ef17fe158c5f94419901a0f648c783510d5a03446d343c589d20e143eb89bd193a325410b8a1107e21d041a4918f06a20c7418f86ad030a129c41b846715fd0aee16a83851666175c508851500ee2ca45a185dd0be217cc04282bb11a6327446b88e111ea274c5b489770e4203cc2e383c508f6441c4488aed2afe02cc7f4841902a50aee16a80771686145459485dd010a556c5878251067245ac15d80f308ef0b542eb8b33042e0e14128833908ee464c4e9852f193a26f43fb90ed0a1114be10b8385231e47ec5348509968201dc5a1447796660f641f88b4300ee2d048fd968329010b565998217070a09445088b3f06161424270852f16821f5c4de89c3138e325464e88b7109646446d6826305aa061c035890b0a9247ec80487c90d0a128411384768a9309441c2821709c21f5c4de8c9d138e212c64a9191138622dc6d682d520a21c846c28b428a5f2cfc28a8b290c9e14bc3cc88128a5f14e432a84e10616085c1c28251142214bc0c383ed00d6242c2a488f7134611046f982e5083e21622a4c217070a21fc46b8eaf2012158c548452fa5c2464c47b4509967e0c2c5998251042e0e142eb852f0a12236473188b70f4a24dc7eb87210e6a13a439c8b43101a27841ec92e10eda107c0c08fb48a1314bc59f830b1666085c1c285d7142215243d3852513461184272887f1916464c35587d7030e0fb43e486870d0a089c5a084a7069a20dc58780d101aa14242c04549842e0e1412885d70e421cd42748739168615244d18ce11b5a20341ec82d585aa167a2a4c30b042e0e1412885d70f4a24dc27487390a91167e50892e106a24a740be823917ee129a2a4c721101a27841ec82e525c20d443b6841f133114be59f830b1666085c1c285d711ee23e467088d71916398c6d682630fae1e9449b82e316821c8439a84e90e7214545a18b29101a0f641a8876d030a38e402c4515806e0052289c845172d12be25785e10b7112a64e2896327e510e623994fc8843388493f95f286cf076471f4361827e21c469689d712c6274c46b83f10662003418e834b17b6039a19fcc6b0eea2cf2198cd2d139a23fc40b841f1a460fc409f87ed111a28bc2dd82c106610ba6331857b05d215f2198d24f05ef0c7c0a842e989f2189c0c88b98859f17c44a042bb865e056c3fe96ad08f63a047098885275509f61538314806f09f441280372546168419c942d0f664a648b68e550b164014014427d819200da11ac41f22d100de02587f123fe409c0258b0d02622c2401b85e70bd22c3c5008abb12365a6c0c6c3150287214486c87a2806f012c587813116120fc450083390fe234b44e9887f1b46214486c814323fe209457b859b006e2aec78c838519ae47d418b414380962c3208acadb01c22ab2040c6990d2e03acac1404b80960634136804b0b36012c15d8143010202142ad82490d2e1a5408a8c990c7a4e1a040c04b031a0aec0a1869501e61c3c4ea8e6313a6338448c85e30a9e1a6434b80b3010219342b2823515fa2aa4684846524120bda11ac54f0bc6012c15d81430d2a03cc38789d3123215944ec884b13aa398c32684731a0e0ba20a1c18d0fe23df4746855b0262021413e89790bc6153c15d867f0662274c48c81432cf60b3c330856501be035c59b8b3308ca0cb486c885104690cc62ad8131010a09f44bc8081073e178c2a7818d0fe23df415d87cf0cfe4a240e383d90d3a1a6c1af8cd52ac22ccc5eb93771abd0cb61848f8485ef2cdc57e85e30a9e050c560930b0722013445a8df703d22a2c4198f8525c622b43b78f9285d30634040804b0a9e178c1679209028619341748aa116062ae439a830b072237cc49b91950ede1db43ad84750a7624a449587a30902107c9aa42e98bc639da167c7f11be23df215dce0f010109f60408c1f18be26da115c58f0b1a190c79641d1853a286a0c6c0810576012a09cc71926821f0208ac6431c9502063f8818d027202142a785e3045602040e88aa8810308ac09c80850bc6153c040804b104a49540c6827d13a621fc48c88d7022a085c167906115410b3e10b904084fb0b3c042422b827202142f1854f0102012c41292550f2e063432689f515ae2b3c54e8ab508e601342b2893b1232326c4e990150e1e4a242718741253624ac1fa848082730204025855b17aa04c2040c04b0ab604e41748081049200a4ac5859b0c7a162c24a89b101e609f4a034081831a02140408b0304562bf439a9526810302142f1854f0272063404085e30a9e) (q (ReplayFast.packedGroup 6 0x193404a8b1d0a921f5c502825907b226f462f87f913e6490c42e81730bae1fc403f84130b2a195212cc095163a10b459080851646152457c87d713862e74058868116ae26f49218c5f13e6271c42581cd15ce17e41978b090c9a281412c87f90fee175c31d885d0e42105420f81730a123b041e883cf107a1e8c17e8297014a24c4463807f0b12151412884ff0dd211f43df81632d5909662168085164615243eb89c3173a02c43408b57137a490c62f89f3138e212c4e28c8f161228141fa83f117de129c2c38ad3083e4b0443988cb106a1104552830d009a03a205ac1cd15ce0254aea85f8812b0734573808516462c24592846323a22c8404a8ad307121f5c4de8c95193a218c8c8825907b20b2c58e95d5163e0f4c05a8723217e204c3f086830dfa510c18e892485972c940e68ae704b210140428b23012a2b4c1c487d713862e7458491d11642118c0208cc9090e16547d8903522a909660428b23012a2b4c1c487d7137a32540e68ae716122c948e88b2108c60cbc406872104b242fc9908b1f17222c7212cc085164607345738b251612118c04a8ad304b247441c487d7137a20346ab8863065e118435282cb2096165452842cb96422c7c1e98bbf1e050966584880d0e42021459191d116420e2457c87d7137a327464a9191140a279c8fa8dd50d620fbc3e486830d0e11c4253834d163e20dc82580d508fe2a9204ac1cd15ce2c2459291d11642118c1978af9010a2c8c327840114f21f5c41a872113862a9473188b7012a2af41858df31e5e0f4c105904b0e9a096204ac401010a2c8c1cd8d610596082c3a68094839b2be40428b2316121934502862515a6193c19387d7137a270c4e289c7192a398c647884b1c1607343d583d907c20f7441a8b2508c62a943f587c1114a0c5423887ef16422e0c29a86a90d6224dc96c47ef90923acc3908f17163d1fae96081b3286a04923e0c41b190e37643d18a3f22a22c7c7598b208f57106c3eb8e0b1bb2271c425843d087606a416c8c508d471a0c41c41cd8c4a2b4c1938b090c9e106c1ef843d039a075455285a3073a08a4351447f80f6168c07a8581152a11fa31dc9bd138e18ec62f884b1c421fda31dc9bd25ca317c78e885c8bf315240428b23163619343eb89bd192a317c4f98b1b140a2c7c07981c71b06367c78b45a581da024c1d745898fae352c4de89c718be490c42589f30bf20c342844359873a31fc5d3928e858b2a5407640418b4a2c942a480851646190c6be8ee50c5a1f5c40b89bd1712317c0208ad316d20b141ac829d01e50d66197894312a60f5a162c5a5010a2c8c59285490fae26f462f8ad316d21c847728d7d0c5a205c5c4832f0c8633e4a17838106f60ebc12682ef0b3a2c744a1858f1ca6308ca868b1e80833b946be85a5164a18b4409881717120cbc20f864327ea2af42c4838106f609341778b1d12861de41fe835900820b1458445899afa1694592862d1026205c5c48cf90b12161431d8e570d364b6a31dc64d163e1dc458e90f50cfe14b457c45a58b4a18ec91d8ad28c7718ec2d247a995a618ee31291d115cd169631685a5164235f4772862d065e1ea41c0863b053a0f4c40947a9849a3dfa3adc4011f75149e17c81c90a4e006a347c1b50d0202c426dcef314bd12fe40a82dd09b502d658f808516462c6c3418723217e2f646ea846113d22fd458440a5853a0a5c052801b097e4d9c05a44db8dfa1bfc34784db0a163a5c25b452d810a2c8c2a487d7137a325458d852d18be281458f80f3038e360c3ad8db88f2b1cfc240475b9a8e366a36bcdc10dae269a361c64d18a11a8e02b88428cab31bc722464f810a2c8c1c98395157a2a941938228868f11cc39a83470d61152632a864f010a2c8c1ca8549154919560428b230caa0e4c55e46698bda56c2055c0ab06b9195658d80850caa2c2459187d5137a317c60f8c950fe2590c32783830ff20f6473e85650ada034490585608cab193c0428b23064e195459087d5137a317c3348395154919a63278383237a3ae458d46558c9e0c9c0428b2307062c6c3ea89bd18be590458f9147163a1a041ca8aa501ee46f46e783d9041634ac2308d588ca71a047798bee8c9f0214591838915a518ee1e783d7080a407a312c3db06360ec40428b2307122e246ec8e0b190e099c21e843b2582086c16c886f0c2e255431189bd193a238c31d834b114e3fa40ec81db1ce5188e0428cef1645099e1ed831b11ee23d446b88e306960edc7f482df035e02dc0bb82668bc3231c18645a59c162b9a283ca05056e171c43a848112560c540428b230d4e1a8c3ec89c3193626f460f8a83123e15942b4892f0bda02e428389ff15f1167e04287d9164515260428b2307060e4c3348abc8a5f2c6c0428b230e7e11d42fa87f513a621fc64593211b7e4bc458e8aa5157a09140428b232052353456943478e6a02145918c9518be157460f855b140a19843fb84732526351c15a85652aca0d1c343802b150511de1f080851646281418583931a961f5c01589bd1386271c2ad8c5f1cc6212c89884770a122172283c5692aca0392104c335041114161bb931086631a0466295dd1dd9005e6968ccd07e2335c00b83510f960c742dd85b9102605dc28683308833223416042e58bea12020d3c735163500ae1c98edf0fae0c2c4e189c71cc6) (ReplayFast.packedGroup 6 0x48e0108b1902462a940ed808516460e545028e39056210740df8b250fb226f44e289c71916317c4b1884b194a04b4047c7a3011e0aae71190f7062906fe158841505aa2b9c63f8339055610040918329037e0e6c1808a81251d0c062008329174e429c04d8efd023239542c988d51e5906fe1af837b174e06fc85342b180422c6471c8123154a0b5440b8815190e0c041588b248603008458c81db010a2c8c1ca8a050fb245d481989c5138e0fcc4b1884b08820b64047ca57011e3b62158c0211632076c0428b23072a0ce43f887d9138a271c64789631096110421e82d904360ac446388ed12520fec0338183030e197c3ce8ecd0a79048e08d8339010a2c8c0108b191636048c59285490fb226f462f84370ab60c043a18816886f2c94010843682472c6c010839d05aa2b9c1948085080240ac1af883501a22c24af7882d27d6175c09189bd183e3f7221bd6430a0e1fe216ac08516460b541c98395157a2a940918b1b0c4a2b4c4e18b9d1c1618b408990290b26500c1178487198a2c721eec327206e40ac5ad42a7883628b421b888d09020a9c87242d5810a2c8c0108b1905aa1f647058dd9138e212c4e289630bf212a44de8b090836281458d849103b6368422083dd07be086c18a8475011e01ba248cb1b1c1618b420d8dd90c4a2b4c2968b25154a0c9c08990290c360e742488b1d0496281c63280ea89230e74010902902261d7c359916909223a7c8a48b1f040252fa30dd029045e044c0428b2328062c746788f1085ab17e40428b2300422c6420d855b0fb212a47058c870602008458c8e0b1bb2271c42589c512c6106c50281db0882197c16c883d05aa2be22fcc41b102e02145918021163214bc1ef83dd0836281431a86330ca21f644de89c3138e325464d884b1bb2110416c821b0fda0c5448884e909ca2c6c9908af9286e48f42c4c685091d14be20d915d1c1514b620d80851646008458c854907c245d440b44698f8e1a942344507823602145918021161228142a4931d0fb20fcc1fa89bd183e317c3fa873f094e21cc73e856516ea15b2246c0f72985099686b87ff04c911fe406826584ca0a5c7494477863e20da231c3d30c6620f21e9c9bd18be0b0c4094353963e1a240108b190c662c7c3b8881520321c0c60b949905c2113425b8923144d0d1e35b86bb0d161232165c4730d021f5429c8dc328da26f44e182170432084464d8ca109562d44479944684b30fdc39e8ba2843f1da453741a78a6e3ff20b8c69d0d361c5428f851d0f0e5aa204ac49713c900ae30f81708043069c0158ad3004202540428b23140a2be410e821e834f0214591802100562b4c1c487d7137a317c0d38b68843b0e243eb89c7109626f464e806507de3db40718dc50f960c7418f84691c2a11cc2328181107e110c452830b0439087e04a808516462be4010802b15a6193450280b5163507363b387c9063a0c7ca218a930d6902d61c487d71386326c4de8c9d183e32548c8804188e6327cab584691a06036c0b285fa80570214591809500822af41c980210fae26f462f855b0c9a02d4592847700562b9c7288b1f218e0214591809500422af45028b1d07261f5c4e18e63137a317c19687672456380c40a881328863cdc8d040b59636010455e80b5010a2c8c1c980210fae270c7318797039a2c748638b1f07a6579a0e6c041157a02d42008327010a2c8c1c980210fae270c5ce8e630ece33246f984870e421c8c0e68a792c422c7cb5480a30c3619b401192da816b2b9c0428b23072600843eb89c710960c2c3268b89043e011696084408083010458e8b1b008a00845c48c12808b010458e8681008a100409189bd192a02d46b041cd80421c843918a79163e0a5c74440b5841608943558e890e4229e2022c041163a00841a98b2480832be40208b25163600840428b23012a1f544de8c95068d01060108085164602540208af90faa26f464a8b1b08e6453c58f8695016a175c30d8e890c323c04112866d008a51342c540b5812a00840428b230faa26f464a914f163e238c32680b514f220345738b8907b2382c6ec821f035e1d7c9ea83ba816b0254010808516461f544de8c95229e2c7c390874d2086082c90c4053880e07d2010cb1b010a2c8c59080b50a9202543ec89c319361934502852f04b22a940108b1d15f211cc02987c70d0611a458f80d7228e22e45098abc80a702145918b2100422c7457c80b5012a14bc2a487d9137a317c7018c95039a19346e18d470a5a141c8a3820f1579008612c80b5012a14bc0428b230a921f644de8c5f1c0632540e68ad3064e156c02086810042121c57c8dc31a8e082c283820f157a164c1cd901680431a040428b2304b22a9405a80950a5e15243ec89bd18be380c4e28c8f13862e740e68a051e22577416589f31a5e3bcc52d87a30042205c029945a8597021459185490fb226f464a8dc31a8e07a4283425980824d420e6c0b507e215240428b23012a28143ec8d4d139e26f42fb85f50e82325464e831521a60d5448f8f6f063e2a246ff8468816b2c94590923b0f51025658d80b5012a0214591854915f21f5c4de8c5f13e6270c5ce8c9d0bf20734573864d140a2c74340924316ae02c4216825907b21fe431d885d083e061441e87a31262231c2c48df915a60ff4165868f2ab10b2e58480851646)))) (q (q (ReplayFast.packedGroup 6 0xfe00b8e5501921684761854b104a4a8ca1687b32531005e01f80430096005c2cd803723fe0cbc5c880fe802f00fc02182c700962aec50082490012590caef810f15a20e1469689cd11fe005c78c8b0c821f00fc07f82c70492043c40c87b0821f048402140ff858e00fc021804b1576092419780ff0b36043c01bc04b104a2f4c655803715a1043e0258af716222c4c8f9826d0e4a0c2c5518df325663ad44d18ad107b233841cf8d3d06b903fe021804b0012590caef804b1622374c589804b161603fc55181db1c7e0fc456888191d8a2c3a01fc077058e0cbc01f8b9106c21b9c0874361818a395416387f1002a03fc124832f172218943fe869b06c21f8c08b88091f0210145d48101019e0f041e38381256a1c6a087ce550fe2005403b8249065e100c31087ff1fb6043caf7870b23551886197803f199e2e443f18624807f0b1c06280770492034c310803f2c05188603b87f1002a034c16380c504920024abb82568807395403b82c704920cbc3f48801080645241b08ea9203e0f542ac8ef48807031403b82c704920cbc5c8803f01a6580a1b0c7fd0d363a92163c24907461d841b087f100ee031400a8621075a188c667863b0fbe2dbc02a84032096203403c82c725d5100e201900d25d518ee1b083ad0492188c312ce550ffa1a6c08b959525b50d861d1832f0c4a3ab4021804b0c4a409c58582492c862c34500800907622c3caef83610c7635c43fc91c107ea1204327d0d9027d18ee4eb8963102e196420a81db08f711ec551436187e2204c71f877903b20d8421988168c4b010c0258761074618948ff86df25ce4c4c02a46258086012c1d1882b2c1e47fa311c0770fe2034c00a80c50012188c5968b2715aa2ca45958a090e46394c31c8b6715f64cfc67e91db063a510c5494623801218bc03b828284af2cb45938ad50c4a2caa01fc55b0096010c03b80c5002a00242a783ad0cca00fc72a8ebf0cfe188c12b862f269e4dbcb0a91ce84af012c02180770012153c75f801501a6156c12b96450bb257f4312d43f157d095e025804300ee00542ad931904ad188e7f78aa88bf300b401783508b3f01dcac6455580522bca0ebc7d9005e084410b8ded0b3e26ec0eb88cd0d0255fc62941d78aaa155c419862f18a6204c0eb957e8b3f091436e862f18a6204c20a875f0da61f3c34c85498d2e148608b8380858b0b142bd44638e3a1c64290894286a70e248ec42d594ee1d1468781d91326107c20e90c1011506fe45e8921051248a437f4123842e47ec382834903062e0a042c3d92776110c26a81d906290086193837d120e48ba004c0851646048c5698009164a35340428b2302462b4c1c48009164a06fc58f8b1b282a2c8416a8ae7004220a458c8a050be617c42cf89bd1916317c5238b6913e638e420e8721062a295c3d188130ef21d7c58e81f98d2a451c01a8717216e04e20dfc12315a6002459280851646008458c8a0507e20e246a687d9139e17cc2f88c8b0e66291c2408e39083a118a004c0851646048c569838905aa2b9c0108b190c4626f44e189bb192a32745ce8e39037e2c74635891b107a22fc58d868106a61bb42a48c0d19861d7c5908747089e002418e821103f24ec4146444f8d3a29b2004c0851646048c5698623137615245028021163238e40df8b1d12362c6c34083891e220b54573832f06a631ac41e89c3173a113c466831f00122be2227ca05089e20cc74080b28a930d4c3768085164606fc58e8b1b00422c640918ad30c4627144b189bd193a32543f88a050bf2205c65c85490d020e2418e8579042209e49d88ea11a56186e2738a768bf3021459181bf163a2c6c0108b1902462b4c3118e39123631ac41e89bd071217e4006801109360d5444c45f980422c640428b23037e2c7458d812315a6188c71c891b18d61fb45fb883d138e212c4e18b9d137a327464a8389140a14cc2a48d0f102a222411b4549845e048c0428021163206fc58e891b18d638e416a8ae7082a0cbc776838106f2094495245338d020e249d8842104320c7c4088d2b1066111c6634353837e2c7458d80211632048c56986231c72246c635883d117e270c5ce89bd10c6325416a8b1f1ca629246b382db06a514b66b38507846e07c40088d6e886f09441d796a51acd06fe0df82d515ce0cbc20a812315a6188c4e28963138622dc4de8c9d192a1fc40428b230712008458c8a05086e2a9408993a507022af41178af9026e18b458d82171b5a141c5848cfb0d9a3952283c21720ae3f4c2398bfe8923107471c86591f8610d43d18f1f04b510de0df841d010a2c8c0108b1902462b4c3118e39138a258c64789bd193a0e2450281db194a20f43f6887b086e458c1b78dc9021110de0918ad3010a2c8c31189bd193a27146478021163238e40df841d12c6076c65287ed10f60fec3d1894b082a0b5457387f1060218b470090f70bf90fee1f78d7f274604221b7d16311e604241f693a286030cbc72a8b910d321a5c784811727fe0e020dfc0851646008458c812315a6188c71c89c7109627144b189c319360b545738389140a343c40b88150c5a04dc55281db1e1611041f6821b062a06fca0d8e54826f044c1978faf0b261254a008f9707023aac09b836f02c63cd2158c11b22c6040c82641bf80422c642c98af9090e14cc32f84e50945) (ReplayFast.packedGroup 6 0x12346e793e7243a4e52010c37b07020e0c1178e8a803339541978017019e05a40b1801b084a0dec1c0942f049a0bbc4a192270002192c2ca94a1075d005e1978205277e0e0200ac001104e06aa000c0190106156c0878019075a199403b80210106005400b8029006e00045678ab515ae023454e4001802e00a400a802100ee006433283ad0ab600dc76980830fa60c6c000804315522a6c55089c107b614e442685250f8e1a1434387370e7225446154043802e00a418d80210032156c33283ad1da6020c025804301c2017405780090a9e17641ed9172815f0794065405d8032012c021805d0012032c34a89b10eba125483b81191895017600c91af010500de56e831b249500660108083002e00a400c80af006e2b44587831b07b619941d68ed319b655ba01bc0af003201dc00b80c92afe00dc17983a500ba1b9a01bc02115b2005400b8029292e23d4003804301f600da064c0770042020c00b8029148a199476980c9008656b4090800711ea38aa064c0770cca165c0418017005204d40ce80d3019106762cb869517222f9424a88a906ea163a09ac02121fa449c9b640af803201dc0108017167e2c4c522958a803300641d186b30106005c014805d015d04c656d89e3158901de00b80290042005400580770086012c00b80290042020c7188ad1000e23d488190b51c15006600a80210031043e00b8029015f04c40ce4021815e00841d4810f0269056e4ef8b02826b01740ad410f804202bc00a8017005201dc66f80430262012c27a4021815e008409a80430096043c0578015002e24541394135821e01dc0698134821f005c01480af050604c4004810f0106005416380770086590c0258aa307c2076c3178e3e858f02bc141815b810604c40ad8008850702bc14180fb0f610a0e95380af002a20ac1cf805d0041095e0ec8d6a821f020c0578b71021e00220adc62f002e48d2057c0af02b601dc5c980d28493354c2ed85bc833b371c004415b815e2e4c09ac0cb0012020c00b92ef005103269778008815f20640648015073e010c0258083105632ac62c80af16262e4c09a40c99032459a040c7cf0101020e041839f002a056c00c4083802e00a400a815b010600847c74083802a2c9c00b8029083603240ad8abf0722020c4c88ad507b6085c9ef830b165a01dc36d804318b6012c5854083802a120c5968b2702b62afc0ce8b6701050676484815b802a0e8c02e83ad1616012c0218077002e3e3c014405d802a0172064c15b019201dc00a8aa7002e00a44808f8e82b7005400c8015154e015c4d640c9802a2a9c021804b16160324538801881930054553804300963efc58540378042015c00a801700522ca45618b3f006e032456c89ad1556106c9e940c9802a2b0c594801700520f6c1c28f9125c22dcc5554037802e23dc46b916b19c2220c57f8ac3002a2ca40108057135a0e7c5558e190722076c0268d94804301dc021804b00ae005400b8029006e2c2c55d813115ee2c3476f8c7513a6220c46b89e315a226b41cf80211546040c4d4403780ee010c02b8015006e2f3c0648b2915862aac0ed8391002e00a489d92ad11ee175c4418e66819301dc02b8015006e2f3c00b80c911ea33443d895a6821f005c45540c9802e00a420d80430f6203cca4085c9295100de00a8019802e343200ac0150096032401b810f15a20fa42cd801500961fc400c91fe821f00dc00a804b0192145408788551545043e00a80170052173447a86df07c2106c08d838708760bf402a8dea806f005402580c9002e00a455d803715a2173447a90d116262f5428a4037819200540258abb002e00a41f0841b0cde2a8c1c88037162624145864037819200542cd80368193043c0644121956a2b5c20d8904821f005c014859b0a96209462c8e651fc61ecc8b690050b1503f60fe9578818b2564144403b918a0b6a013c4fd01f9005e1978017004e056c01d8e81220e05a41998c71003500ee01380cb065e005c3e8803b074a0e7c06286630ce1031601d839f004e0e9419780170fa210942e2900f0ce100ee062832f004e005c3e8859718b6316482791f70afa29449d5810f08b61afc79685231d4a00ec82e89571509043e00b802702b64f0c8bf842508a9031600b83a3004e316c37086df007501e60ce8412804f009c00b832f00f21f4406286972baa00542cb81171786163ca1e8da4818b005c2cb80270086005c07d8027008601e400b80770dce0bcc3128017065e1f44062869f08ae50b203cd547002e009c02180fb0242005c1978027008600ac0628077002a002403c80d304ae18bc08740798412575c11680792095043e013810e84131a741044121865e08143e8410faab2167c021403f865e3a043fe8116804f005c01f80270fe2169c01f80270012005c08789eb024218bc00480f304da25742ee8813291a09242a0426d98be3b22124c0090bba24e44eb89631ca63b1a090d48101e62c9c5958ee91651043e0138017065e3a0472a869d1472005c0878e550d3a0cbc74080270242325ca1641218b2e005a087ce55002e0cbc74085750ce103fe1e080ce804f00fc07f87f1021e005c36d82f3065e165c17486db002e316c213842506d60254013410f8fe200fc07f8009002e20ac7b0870d2baa034c12b862f050503fe01f87f1002e0e7c40c882b18b1)) (q (ReplayFast.packedGroup 6 0x19747d182568dd7153c8e492888dd31e8427187a4812b1b74122809485eb40a417a816c82cb0a7431d406380c60592030c06500c1192e1cd8e6880070c74001419d8be60672113c7c9044d19262a7967a8c8701f4a4440a5889e02921b9c36d06e5001639280048c4f190c79c45ab8b56189a2e9c5ab0c95008e2d5802289a716ac26944cf8b56133a0b7c5ab02dd00262e980088b97172c00445cf8b9e00220b4c1690011057e0af8008898f131c00446098c120022306c60d00111846308800882c30584004416782ce0022305c60b0011130626080088c1f183c00446478c920022320c641001118fe31f80088c7b18f400446078c0e0022302c6050011180e30180088c03180400444cb89960022272c647001113362668008898b1314004416589ca05922fcc2ff10cd02262f1808880c301845ee401f8bf2007a0f7c01103dd000e0018b808dcf1fc469846e38a9e2e3a370d14117e11b7e0188a908db75ad413946d38fe2332a10ec5ab1175017e02f821c8d9b01ec4ed454d870e1e4a28bc5170a991afe93c828e8d7b0e248c846bb90462fe235ac72b24d51a96a0e828e8a0b518c14744af8a9e12ba1b9c3730a091a3e1cb8cfe8d1700b44a84671873a3a7a235c03108d519be0188a888cdb00bc541466780fa4ee2332c7d5051d0f766be94d4866b0e741ee4193866a064a149c69b0525198e34b90108c770cbc4a1423b813208ea312c39b20a5188e3b594a28c431a545f345d58d2a3caa22cc3a108b100ae19a802a8b9b409409a45c9a7b60bca2e2cc0b06c1168679e836a86e30e241b8445982261162293d3a514f616821b8c395153a2b5479e8383022611648128527045e0dc43af92df274a31541978b9d159a1aec243841b0b890dc679e8395153a0e0c089876b08b24094293837118aa2e749d2832f159a0904117841b1ace171456d92e91e490dc679e822f07060e5454e811308b2409420a83710b8a121c3ea89c3173a1af435c45c59e7a0904089859323ba314c004452787063cf41ca8a9d022616841bf832f25be149ca9f85928a4f105419787cf07063cf41ca8a9d02261dac22c902525d245a456d93231e49116612293e906fe1f3c07884952022149c2c942f98baa0022178c11326a23a446be82412856168417882f90f9e03c422c871e8b532b6c1ca8a9d204a4ccc08987d519e6270a2d3c6dd19821f3c75645a5a596164a2d0c11307420df22a4c7cf0d3209342a4459f83b60e5432e9211088510de07c93f08003000421b42b180020ac22cdc0012185165e00085a48a9700046f4454180024132292c00116c9145600091088a270004ad944f58002573a26fc0012b9912460009542891b0004a68448380024f9222ac0012d45104e00094e288070004a5a43e9800253821e3c00129890f06000932c875f0004a5243ad800251f21d4c00126110e9600092dc8747000444b439f80020eba1bac001104d0dae0008ac886cf000459743618002287217dc00110590bce0008b4685d300045a542c7800220a2147c001169d0a360008b04850700042d4427380022c52106c00115bd08160008ab0826b00045a040ef80021b8a054c0011671023600086ea8107000437440798d2a3cb203bc001165e2d3c09a862d0c5e002403b875f2d5a56cc6a78cf680ef00045978b4f162a04d431780090c6a18cc31685ed143a01dc4e989cd13b22464470884b00f22bccad9841b07c2020c054814518e2175461f85cf011a1314b5b932903ce01fc0b980ef107a0b443bd82d900362d0421d8383023230ea077c88d12de054c05b85668153000457983b907761f2c191832105be15945b2846d167102362ea8c3f0b9e1314b5b932900fe03bc08b80a8810700045a78af307c2106c597862f001218b456f800b29c23d240a28ab10baa30fc3b59147022e57d203cc205041a2e5c0468083265201e461f833707a1083634e844f1e4e0a7c19a8b7902c20f547ed93e281072e5c046932900f230fc19b8082840b0ca42898845265202342ea84c52d1e4874041408d82c202340b4408398e2156461f8083003501de0008b2f0c5e00243168b4f162a17b450e8d2d18ea1fe456f855507e60ca4289884526522ce46b88a5705a201dc00d8cf702ce32dc041413580022c542f686ed0f2e382c2aa8e391026205c69195590ebe105419782050116079441e88c513361df4139806909aa0a3410683d929c6598c0b6800926fe153c09a420d800217b450e87f91c7e274c4e689d703b624644b18ab109be4e940b6856515922b7c106896e84e700047058555065e205c20a819d143a0c541f987f91c7e274c4eb81db086633844b18ab102264e940b6838115922b7c1178490840b00046358fc31682257434a8c5f1a5a1fd43fc8adf0e420f640528e0683cb38e469187a283572b842ee8ad4833b0fd41b341358e7e09b47ce895d2125048604995011c89043e5948b430bba59da07dc001169e2bd459d8fcb159500a6014944a81a700045a78b471672538c6d740cba9021f5c4de88630dfa2b1459a91fb15b503260008b4f168e2ed459c40a1866e0282052c719014a1c5a057c6d51339023634d965b0ccd020e0e481c50baa34cc0674077a3ba31c4aa6869b02d1017614e842505f5012e59891f122c1010e2b2856701be2a2201bc3fd051e5aa2014d27b09f2) (q (ReplayFast.packedGroup 6 0x486c30247efaa6a38141bd448382d2173a0a6c14d09051f8e00d878521e90536390814d184a004a37ac5490cc643d4078942489db274c27646079a422772142cd230d91053630382730bae004c17983610e42120c05488230c0a1cb439791d1247620242aa820d07b2106c18d82850299117e34b849508bd181e00986150905180e301860700fd1bce0b386410b9d1a463028a78850b153c81888cf0d221bd43798a4b11d1053647283b9076e05340a586f1050a0c5440e86370f45165e07885972b951f7e2dc91150cb11ec670e95931f611e4e6e385548f074ba417c40c585ba03121acc4d506b24062389c04d0329169e3198e5289db296c8b44013802602a21acc28127760f3a0c8c53d0cad06269e2816c818f166c61b4037895a172a009c037002613b4179870d09061cbc39683670e42031c0c8831f06720d848b488151c72321c40b870303fa04d43bb81d30c5e0c5444688f30b4e038c1f78157031223d20c8c191041907f640a87770359064600984830e420bcc396872f09da00dc0638190835b38e4643883c83230c642ad9169102e1f8c09a40fd813203f405140c7863215541798415035a0d641068a7908020e749288c7f03220d741af8a8101fa07f419a8099018e008c30743598f960d9c1b0831f083e107412f81d30f46185c41e8315112223cca7c80e307de307c48c885f12ba055c3179056835b107c20e84150ab61f2c18c855506ce0d84102819b041a0c7c0d688f3107a097e3ba8c68835b107c20e9319035a18bc319825f02ad06b6070838703b6107c20e93191a924c1c319893f00b20fbc434419b8802494463f8ba706be0d8c1cd8a80806f120c009855509da156c179872f0e5a1a0c1b383610e4200dc09a859b035a154c3d88415083a107c1978713040a1e0c106840124a2066c54083591f8d1e0e0ed8793070e0384440812518d61e0c084471382264e940b68f9707020dac1068383045e085c38992fe8f6300dc3d84287a2d20bca0d6c037026a004c179872f22d20d9c17981350b36394c31986350d0624bc4bc88cf130e06b420e883d117e07dc14481f11acd07de41e89230d062eac6b7844d182d06b67628366806f004c27682f3006e0d9c2a7868303ee17642a7862f0e5e1cb434183610ace233c4a2902f02ee171c448854f119e25142dc902f0dde02dc0a881ad103900de24180130aaa13b42ad8721006e0a1c3e0c41509a100de53c832906561f44308860f0d2e01fc0b48667006e03ac9c588010a810a1e38684ed05e61cbc3968367041a0a1c47b85a68f27307c64e83e88b4f08341b08815190e1c0c3af877703a60c542d3963c8e0738e4353ca3f10290a1e397872d06c2246446b8287040a0fa607083871eda211c2bc83150d4e247c2b4428790fe1a0c14684591aa20daa0a3c5410206458a009c4ed05e61c34241872f0e5a1a0c1b383610fbe382c316862f0c6a18cc3c9820d0f66106c0a388d7050e0fa441e8285119e1a0c2a98551002601ac2e38927112235bc0a987c11315004e2a885530d060f9484c83b70422239c0098989124e35ba1f4c8d711e612043f79099042225ba143c8d70d061ddc46790310aa620620a3c20d05e60d844728987028e0edc38183e516f5051e10683b106ce0bcc1b08285050e20f44b788f30902038c1f283e9028a051c2e782f90a4a183c22294530b4e45ca381c3bf0e06051425682f890330d8441e85250902084484c479385e6106c3c9855b100b0c9c3f148018c8e139400d47ff823215023fcc45906d6475c14647f3840a11641b547ef81c6246446b856b0d4e42623f5c73305e51f7e17987df0f651fa62f790728fbf0c6c106832106460c642ad87de8fc718b43e8832b0fa71a5c3e947df88360d9c7058dd91c72321c31687770a4a11143e8832b0fa7020408b85408f8323ac1df45bd838605ba276c48304e61c3439085bd09da06642aa87b388361ec61798793a2d204d20ccc60b101a1e4c0cc87ab0f5215dc3d885cf264a16642c9900f092a2e1a3d8c51f0c8e1e1400d85990b0a160c3d6824d21ea3664402837d11aa0e7a3d5c5cb2a9200223d4cffb1b16571c2e747938c1615fc893854b0ec3382c2aa44ed8c1620341798a79277613b43b082048f0f1a6434b80ec8ec3182c2cc8c850aee449c23e854b01da1d34399475d83a610f23a6c6992a4913b608d874d082a182c17984d1026a13b472944d19caa0c0434c85490d2e13940b484d08e9b046c305881709db18b42a585cf09da43723a1ca2f094d1c965ed83668b7b16f439247339ca604d20e9c1d903a60142392cc3706cd1c7e19787248b7b0d9c31782f30e5e1cb438f88170dde1ddc3ba83670c5e0d8420f8a3f062a177c2de890312ba3102392cb5902262d5472a471f85e61bbc3bb859b0eea1d7c241871b0aaa0d9c317870d0e5e1cb43918361028a1c7c20a841f18fe28fc3f6820d0b4e231c18a85df03b20fbc0bb87250b7225144a488d7109637e416b4725865e0d845178e5503ce15241e4471f98a60d9a2d3c20d07060e142d3836a8e37371c1b3419b87360c9c4068d6106be066c11082251d26214a38ac5d710062e6a386c2f305d21c8c05440818d321a5c193839d02164fa404046bf8d7e2aca37fc0f31c9d095e29c8be304ae379c0e986fe8e171e8c5c146ff8f462e0c6ba42578a72) (ReplayFast.packedGroup 6 0x19d4316843686db10ec21e81cf11490d5e1ab81ba82df05bc2bd42bd98121ac214ac0091ff6173a111c65528710666405840b101905c63998a7882df1eac3d4857682571f2c2df40fd81fa19dc095861505f63a4c3a782950c3e182c0cc832706c6293474082bd022e033c051809b8b7a05bc2c9809b00f1028e19380a30c7605c41ad419981fa04ac749874f052a024c34d8e0e81fb3974077812b0c2a014c74981f50fba2714647811d064e0a9430f860b0bae06641b1820b04460f3472a866701fa0db436643cd938e212c4de8c95079a27144b18c530c5e3f0cad18d231f46074c32c43cd96562a9c5938abf15d2152c34188511bc2106c6ec84e7190e2a1c1ef88c086db0c9c1b182231caa199c1e680fd0d2e561c20a8425280a377a0ccc05301de04ac30a8e9303ea1f744e28c8f0c16034426988d506da195457d906d033220521b6c571064e187c305802b1f56024c1ae845b0b16163ca1e836d0046381a269c0ef0256185402987dd0c16395428b875288bf117c24a84d30a3e162a3a9c12b0c16185416946cd80461a7a32ac62f2b35152e5959471164d145e4e28c8f0a2e566c40b84152b4650240cc451790a2271464789c319361e5c316862f26de18dc5958aa715d237643af906d0eee280c55f8e9d137e170a169c9fb05a618bc6e3957b2a7910de70583c684c313cc28b419988362ba455b8a9f03b61a3a095c32710162034130857f0aee03e42ca840a80a7014c33b812b0802200c0cc8379864e38f403a41998aaa0c9c74085750afe449c2a58e0a8257014c077812b06f2185482580f900e904ae1468e5d040a3acc3a38367101a076c2eb860b1d2618bc0fa865906d6257c02688830256371c40b80d10aaa10541e6405380a618541b38e93080e397410281db03ea0dac28a80a90c16175c0a6832701de18bc1028367051a013432c895f10fe220c09580d11c8d014e0cc843700a610042b9c555012e3762029c0970a2602a404b82f305d22984029836b2bce3c0c4d0841510c63aec9284053864e0e6c0298d6104420d7c42c944f01fa008c45544ff8caa01fa21bd23b03330d9c0cc843703320bec40544378802155404b8d150c5e225a0ccc2f306ce10dc20090370aaa1d4420d9169026a371c0cc4437864e20343a98c9301f210dc1b1835f004a27ba1bed1270b950de617d867686ef3a042ba836285d70c9c11082ea84ff0e546298aa684f70e5455040ef84fe1b3445a805507060ddcb18861d00f60c9c1bc87d106fa03bc3a893cf04f639842bf847d022e1e3c067950702dd0d6eb5693ac84f70c9c1ad82eb0ae6024c22e84ff0f6a1ee468c40ef8d9a18741c1837704fe58c419387d106f209ec17d880727320d6c46a80ee916b0ddc13f96310d9a187413d807b08023ccc399c80b0817324c17d427f8d9a1874a25427b8c2a56841bb827b072a102a13dc6cd00fa0e0c1bb963100aa1ccc91d8327259203be02a80ef04fe09ec120900c88170ddc91d8aaf0e66100430a820b081615fc55484611a5604ec34085c911672e4c5554733a4761854366807b06ee0c9c1c18e5d06ba412c10585c9072a2abc09d8aa88d9b0ddc1938383206e39741af835d01f201fc11296308d8f208c2ca86cc84ff0154077827e8983202c5d484010f550dde193838306ee1f441be836b0d8e45241c8811304090df6305832707064f9c02a8379080240dc260857f1cc2449c23e81170b960df4120880089830c9c20587ab05d613040494379864e1f441c1835f10b2202c40680f908ae324c2bb859505f50dde1938383116603e407b820500aa0e441b580531d260ddc2008f3314ba0d748258859234603f40114377916603dc102839106d603e4193838306ee0d7482581f510b20884179807f0caa16541b3862f0e660ea41bc92bb09ee198cacd43a99ca60ea2399d4030e650dde45980f7040a0e441b58327070640dc20585730aee16541b3862f05d6024c1bb9403026a394c74082f286ef0dac193811906ee0de49fa83a90036394c14982f286ef0ddca89842885d708f417589688ae70c9c2b9847d0caa1e3c11e82eb86fa09dc0e282eb085122ce193838318da0d7c1648401206e10247498c850af615fc102847d07220dac730878f022e59940b780ce915703e4305840119da1a44405885900fe13c423e94270b951da63408769180922a61ec93bb087610f426a88a583aa29ca16acb01142a2cac17d879705a918c6318883c914709cc68f828c91431bb40a685d70c0a1854139854f01520a3426f8d1b02fd226e0bf828c91331ebc22a8ca8912f182c326862d05f60b32169cc5305a522262fe88858b8e253a169c60b05f6310c166c80710160b342e585cf17520b4a43ac4cb0b95133e0128f27177a01ec26748678bc634e432444b78e021bf43ba84b690b35adc9e880928eab1f3c34e869b0ea91c76262871c90ab05844298f2702d1214e266869b0e2d212634c8e6e908b1f3c34d816907a920862ce8d7d104234d2288c76f0a21210e77885f321a920ae34a8789105520d641a871690731c5c5bc8835898a01fa416c8131bde195a086c6a90d621a1c15a866c808f0434023858c9057132c38b482980fe209e0b085ce904b132c31f85ca90431674a73481f898a172a386c16100110e3619c838d0b4105360a6870c903b18142e548198bae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b8a010c05300ea0dc400b87d9138e212c4e289630c1609c4010862d2822191c0b78e0b00462a7a0b7c60b190a3ea489387aa8047441c30581db195e2bc4b56874710a62034078811707b22e4421e859f082a34dc0414021900218b4305816f0b0a160cacd8817102610543af87ac8033395434c8436802f006400b802100463954aea869b0f61008e03a83670c5e014c10690d705f608141c38e552baa00fc34d869d026a02cc671832f03b618bc3a390d700a6348c40b881310a21fb420a875f10f611fc1c0837b02124eec401839f04d609a43df852b09e619742bf895f01a25792010c01700ea435c17d87470042166485e90d710261d7c2278817058a105440182648043014c03a8371002e435c17d874700320ec43ec89bd138a32744818c8f12c604740108d23102e204caac84150ebe11fc1ec93bb1006135413083370166008c01f838106f60e7c1358269105a1efc2ef852b09e619742bf935d2582034484085791b8a08642e3831511221e8c0a8850d049100aeadd81db2182079409f8315117208640488de080470dc43ec8817082a348c4e28c8f023a26f464e8b2715f62b5455388512baa00fc594838119c6193c11787ed1e2221ec54983fb063a0d4c240402180a601d41b887d91386326c4de8c9d002e435c17d8797003218b4317936f0c6e18e45938ad5154e0cbc72a95d5007e19fc34d869d1652164c48d848700f24ba42e18f110f024eb477680210796519c2bc4017803201d4011802b0b3239547d88b590226148c22d85d3002e1154784402b803201d401180531caa0cbc1b3862f05e63b1409a86970d3210dc08b943d0ba6205c40984150056025a011c1990b32008c40b84151caa3ec45ac871f28b9042e2c5858d092a1d3408541998046014c03a837100321f644e28963102e204c20a83571caa0664103900f0386174c280835b1f460cfc5548ad71c02175c16a435b96022a841428dd31c02076c49485db24c10cfe029807506e21f644e28c8f023a348c4e3884b12c626f464a855b1f460cfc22982d59caa0cbc029807506e21f6440b8415138a323c08e857b05aa16141bd8381048a0e7a103c32f07ae081ca1e83c9013a174a19fcfa3023a2b6c54e82852b76076c437831501d21974048835a8333014c03a801900460dc43ec8813102e10541ab8e55065e2714647811d1a46258c1809333067e389c7d1819905aa114e2eb8e930cb20a940e942d580a601d41b887d910265234ac6867f102e10544e3884b138a258c4de8903192a1fc48e5857f08c2115c69586a90d3e084410c82d50dde081c8cd824883330cbc807819907ae081c1e44409ab760c521abd06d1d4e10241978e5506021a641e486970386561c00d802b86f602541cf402380ea0064316862f06ae3a4c30f802b065e395421b906d0d3e205422d84150b2646a408c8022886f39541808697084a109c08b94050b250d5e3168fb100ea00643178b2700a62b5459583710fae26f464a8a4910c632743418a090c7218dc31683b1154e10dc2bf84611e2e34ac390872d042220341ec93a306ae204420e80c5107a2eac25a8832886f0dc43eb89c3173a26f464e8b2b15aa2c9c0688579065e10dc8368b29102a359c48d841500023bb221bce5506024e2ca00859283330cbc807809d084a15642a48f2d080a456c2c9401980ea014c30582710c8e20040cc801886b7128478b41998c16435c14e82fb06b61d1c26293bc81db196487b88888033014c03a860b04e213940768c850af615fc2c29127207a1c3417d8c931d960062076c0750c1610dc2cc8fa901ea06649dd847d01da1d343d8443780a6182c138862d102e105440084e5201e0a5400485770b0a0cbc72a84d1285e005c22e8596881341b42a48e5484e30de42e785cb0b32403c13842618d36130c38b4247898a0024097c85502ce5ab203ac5950d76098430a85950aee2d6422980f103621ebc00d807501da091c0978faf0a4e31f404687871461098602980750b2a06c49b084090c2a15dc13086750c5a35f43b0805308c2130421b88130ebe46dc91a82ef1722198c07844c1872a3742204c075201e18542ca857703620cbc72a826108ae4a6433a807b1afa2a148ad9035084a0ccc6c8869e880f15fc893800886fb18f41bcd1290b950b4e14a857e81fb03145dd405381fa40dc30e944b00a503be20d8ae8813707b4336405381fa0b4c04d80ef06f2014c81b87d9138a323c08e89c71096322c26a840107b20d5c20a82232b4654f420d940915d22a7c6bc85f91bd9026e19384090802441c74085750fa2045c04d80ce86af27144e38c8f1096047421d843d28a221446298817102a2a9c593821b03aa1a0cabe831485a703f42009037080e0c9c16984c101de014c1bc87d9138e212c4e2896313862e744de886309aa0f64205841506ae107c20e841b2a8a54f45748a9f1af2076c652808b118a565cabf8d6703ee07c45e04357a06e0c9c3e8861d06ae15242bf880106f913063e887510c3a131434e8e810b96045c323880106b653acaa7440b937a27144e388e3191e212c08e843b087a205c40a8c8725820b6452f81db03b20a9c54f42d386f203f481b840105f619dc169861d09824e649ec437981fa40dc3638378879b106c578437981fa40dc30e8409080203bc2ca83790aee06c423084f303c2) (ReplayFast.packedGroup 6 0xf162a78ff286c714ec53987a686b71f5c4e3884b137a307c64a847318a2153c5ef92532aca12045c1927f20850d5e59986ed21d6285c11cc245011905e61978605050a1a5455585cd0eb62b0a05ec76715ee2c3458787d5137a270c4e38c9511c6326c42580bd15ca08e40bc8393072a049a11cce0b035e3fa45c98ad082f31dbc3b687670a221fb448881790a6a008c2388685091e128a0bcca01171a3e6c1b6812795760bc455140bd8ebe1d9c5878695050a4e2474483b115ee28043b7876d0dda19343f88207102e144430b87ed0f4618b4491887d17ee244409b8aa30faa0e544de89c3138a271c64a8c9d1206398c45b8c9b191e212c1ab87c70d0e1a1411c848f26a60db425c80bd030e05e42df40bd872a24c444685ff1706120453992410b7e1af404f87a7017a0434250812686af0e54500802306da0d5c0b983ef16da29e456843579706120493f8dd4867f2db441a4285a7120cbc13286410c7e006c14e8275884a1d5a135c63d04cb181440e84c5099a4eec03f848302c2221a0adc0b502b60e4c1ca8ac705e22aba0adc7f1002e193405a86ed04ca2bc41e68b0316261f546438dd9138e212c40b8b3704d6056c42881a90c0a065c21e84c5099a502cb3e80f10e121f42135cdd92a320b6459f8e1b17262b72132c017016a099420a841f083a09ac3ec89bd1386325464d827516062c4c59b828505ab204c627850f26bd0a1632686d5125a0a14162ca5f10250a165898b3708e619342a792530a7e4d7c2438e91065e2c4c557819b2ad62b7213ac415065e3bdc7448b130fe21d7c77d875f16061bb459b8473081a022c05789930d024c846e18721056e1d14929863d10a6120a132c017016a09ac58987d504ca2052135c32f07260e541c48ac7155e2b7420083350c323eea132cb03166e270c64d840d0dda19343f8820702b61d7c4e3884b138622dc168877b05b20b8c6be8b3f087604dc1ec8aaf078a2b1c12286210cc6006c31d8427053e0282103c8510c7a18140cb85cf098a05849dd904a82b711cc3ec89c7109626f464a808b015e264c99084210e8a494c62840af815e1df205ac64d002e02d40ad8b01168a2bbc588953d2a5e0bcc3ea89c71096270c64d89bd192a285459a847304ca2b141c9830b008a081a132cb3508e60bcc40a875f142a091422c85c9040e4b04220879d0f364d7c6a3848729f5081e643944318a220f42a792532aca29fa0adc0b5002e056c1038ddb0aa9081e3ea81d7937a3254b5d87631e0655148a7962a82b702d400b82e914322c0c5788b13079a2cdc3ea881708e61a0c4de9471192a238c10581c31b2e376439786f10eee056c2a786c92aca0c520adcdd90c5a19343028c510b9e06840d794b91fd20eec1df908b07b20c641b140b5816a025c00b827305d20bcc0a683b1092202a428a8f1712d632545d989a10fc2558c256815b041a065c2a78f17192a26844b58bb323120c7407e41978c7a20720adc0b505e60ba40548097029a005c13984911e2e25ac5d98bbb0502364c92840b582b62cd400b815b1622081c58087d5137a327464a8a150c9a1fc40cb8adb00be1af405a925310a24f2c7984197802e056c5888b010faa26f464a82650a9e2f44aaa85d701a229e494787210416410a0adc26b040e0ec400b827104ea153c0cb8acf02b62bf20cbc7d524a626f44e18c95183e398c0cb8bdf1ba618dc0eb4275802e0ec4103826b04e21d8c3f8863d0c0a172c2568275159e2bf41c49237130a1f5a13ac63d0ec619343ea89bd1386271464a8e63191e065c8a791012ac6374c781838900be28340eb83150bf606d49a88c4f10ee372455487a50212038421a812484e326e45868ad10d060e243eb8dd5137a270c10c821110c6398c07e426b840e0ca400b8f03082a09a60b6819a84cb0ca400b863d0c0a1a442e585cf09e21d643219351174d081e00b820704ca0ec4589854f15ba2c4c5a28b3702b71a0c0ad4265802e2c4c103854f168a2c0c59b84732aaa5574a384207802e2c4c5a283b10c9a1fc41038add07122c0c58987d9137a327460f8c95168a286459b84730d0629241aa8d9714a6056c90385fa840f2c0c348872108722cda0ebcdd31e0606d43b1820682b71f544e18e63137a218c64a81d71ede056c6e183432aa9081ea21805f2ac601420ebc6ab043208440e180fd1602351c58840fd9ba63c0c3b18d69036a03f20e1d4bd1625066613a8ba7234505be18e8476829f18b4166407986221f0a03ac0750cba120431840758bbe4802029c3ef1705008e39b8764801f003c2268a32804305841e84017802e008401180750e361552015c4590409008e0298075002e00840119411197e014c03a801700420dc401194110fb226f44e28c9512c6371c25d88131f4627e4575875f01da2bbc0158a9f0b322d647d7852300f2174c04c910709de1f42015c7d91b8e27e44e289631f46271c42589bd193a076c0158caf063e4ea40eb8af081db348c409828514921dd418a81d30bbe1962011c3710c5e28244c88b2715d22b5407783db0fae26f44e388e310960ee470d843d029e16dc51688b91ea1008600b805300ea156c3f8860b04e218b40b78021040a0d8410680a90aaa0d9c1c381db07b6440c47b88fb11ae258c6b28971043203b2010c075002e05bc02983710fb2271c42580210ba2)) (q (ReplayFast.packedGroup 6 0x2bba252c7d5137a307c64a877122d2589c252954489772cf42e687d5137a32545f08b332afe11fc57644a590a2124c2528a3f28411296364849385660f1422eca4906290ace2a785e529ad053e2eb8e8910321594152846d0d1504c61f480e50046208c302814f2b350396011801723a2117424587970c9a124c2a782b321da26f44e189bb11c6326c0728b3515d62b5caa28dd907b60c6c7a886f9076d039664e854f0972376409886830eee129407244b9aa2a2bba159c45909821f644de8c9d05662bac56b8aa907b634a2159c7d910a226f460f8bdf0a9e0f1425c841b0fb226f440a875f140619fc7a882b315b512e65668ae3153e0384aaa449394022c445868ae515a21a0c20d83890fae58ac4de87750eee32744718f511aba3fa41088840891748ec011447f8a9e1f6c42889bd183e0f14159c7db137636a46438815138e212c4de8c950d061ddc51f8f6f0fda20f41918837171a11b421d95651e2e0acc18a447788e627fa22ec8230c0a116a072cc950a9e2b5c56d866b156a2b3c6cb86c9125e11ccaaa886f1252559405c89ff01c90afe3a3877f0d2a1c644118b77057e19ea22dc63d0599115e411860516ed114e34a877f0e8e208c01a8b791d12203c9dd854523a61b7409c444d96221a0c586443787b6229a1f4d1d100450f5e31e9350855b0e1c1c282ac879f214486c94431dd90f2e26082f11e790f2631e858a875f1104372843c874b2db419f807d2cf90d8e41e87a309022e0c23a9320860710741818c47242e1ba4477412383e608da029c7d7137a327464a87a302463bb413c805325390d6e4538dd886af1cdc39c8b5107d21f2c70b42c5863a3bb2138cc9d192a2d1459b8ac70e5e1a0c10b8355275e1ab433780e30dbd09ae1aa80fc84d3005c132c4150335073622d869e83370ca41344101818a45a2066c13b2b2207b407e40b584e22c42022d2512812066c54091788047005c011827305d20a341b080b5092202a40808415083e106c20e8555065e3bdc744826b06b6083402281350ece07343b3854f019a32e4a3986370bca1c2a066c681063a0c7c5498cc712f2325460f80cc839b1a0467e8bc50916122418e831f0a4904060118101026a304c1744101804602a400b8273092202d40808555039a083418d83db058a09941d742c587b60c6c302863d0b9e05147f488e511ae278c69382ad86d60bc41024265841a153c1788261840a03841c391ac839b2e4c05a4101816a008c86380458d2a005c197815b008a0f2401a844f014a35f41e881372776101408082610559056e21284550f12125c36b862082b3325460f892f019b40fc5e440458d2a0cbc5b68b8b1d820f441e7815902ba1c1c14e801b09261b441d28f0d0119008e022841d0836107c0ad80b50c9a005c1e5802315ca2bac57187d508e626f44e18c1f1cc62e741328357019a2bb2011c415083e106c20e80230c9a005c3ea89bd1386307c64e8e63065e3bdc744835b04d6204c0e68bdf0c6e2bf456787ed0daa1e8c1ab83c5071224b4236836302de3db2132c4730ed20d5c16241cd802e0cbc77b8e8906b61f544e18b9d1cc626f464e8c1f04d609945ef9253086e2b5c40993cb039a017c31687e526a20fb47424023802e008a1e4c78b0f121fbc00d8ca9073e04646aa40238faa26f464a8c9d161a0cbc77b8e8906b62b4435e89c5191e2bdc500826b2796204c30b87a30c5a21f49a883c915461a041fd802306290f2e05a815b008a107420d841f0dda005c3b3876d102214443d1888d12460f241eb8aeb13f22b8c57687d508e626f464a8903019a153c92983ca819b18f430281970b9e441c5c884cd01990f5e00b80b502b6011420f841b0ece1db428883c9102210dc1eb95d515fd10deaea8b3287af1f544de8903183e3254491888d083a107c3d1841b082a1bb4239832f1dee09ac2a78bdf078a0f2eaaa956505822e0c2e08f871a8d0f26572836dabaa2c3a1adc32f0802066c815904a84cb11cc1ab8c6704c90d5e2a78bdf078a204cab28637040f1e8c05eca7317061e82050c6410035011640a815b016a005c3b380bd008a2ccc3ea89bd11c605e40508851040e18f43028aeb0b9e05147f48b9315ad05e61c9839502f22b02050c15b0a22005c05a80bd008a2bf43ea89c710961d9c5998a0d0ede1db43af8357092a125c0508aeb0d86494c5c68c8906da05e61788aa88143283440b862d026e2aa4454863b053a0a7c00d8427014101163b387d502f2214431e8197099a4b049a880f106b601141ca88b3098101164e3884b138a323c220811d00890d6e5c88afe808b270c64d89bd192a1db43b3835b121e2434022435b8f3a1e6c9af85891a8d011642789c71096270c64d89bd183e325402284730f3a1e6c18584ab1a8e4a4c02780d7117105e63b7876d0c2e227c3d185110ece1d7c326817906b60e4c1ca83890d860f2413d82f115710d6e3d1864d06b627f45718c51050b153c3eb89c7109626f460f83c5171a29fc21e85e502fa38520bcc617113e1e8c326828507260e541c48179102e18b41e48aff026e09ea1e4c54f0faa11cc9299555137a271cab2802d192a212c5c181dd14e6043421f42858daa24b43d1864d0fae0d6c4de89c3138e27f457f8c1f1cc6212c34a82850a9e205c316813715420f141b68363030e51da1b1cb8306c5) (ReplayFast.packedGroup 6 0x2bf440085d90ded08e63b681e483af1dbc31686351022144415888bf155212ec09b8aea83471f544e28963137a327464a876f0eda068c39c87370f32339c2888157038700c4016802f24ba27d20d1c7d5138a258c4de8c9519161dbc3b691410346415c40b841f0f46065c05a80691bba2b3a0d1c7d5137a32548a089c7109618d44088511032e068c1848f8b180d068e64a914111e63d5403741998faa26f448191c50266175c71c8dc70c5e09740b8d02f083204fa0abc1d311e6197a099d1c50c22183c81b8ef880eb02ec03180490046005c03a962b218e0dc461b86db0e4200d44158801003604dc3ff4075802e2c3405d80630092008c3ea876f0eda28043f889c3138a271c731896310962bdc77f807519ce1ce439b879b1836074c6f3865f1022061c21f4075938a258c4e18c9b1cc61dbc3b6875f140214e48d28d7519ce2aec1848511048a11644988a171546121c0ed948f26a632bc03a85fd1022061c76840bb80921a5405d8dd91caa2bc205dc063002e2c4c024875f0faa26f460f8299160602ec39080c590a626c205dcc1f192a2cdc2398d4720864a4c03786870d0a17ac5c98add04321a2a031c023165a005c5858a0900920bec59387d5137a307c64e80bb102a204c077862d218e2b540318357026e2a9a031c06315f502ee3af8023165a2c9c00b8b0b00920bec5b387d515f6270c0318c9b0f32128c2438a1704720e62031c7d508e626f44e1806f192a307c64e8c9b0bae351c94991c50f8e1f243438685030a2b541a9956b0d16036c03140b5a0ae0c542f5910e8093008c02482f3012e005c13982e906ce02a44c7828c80931f544de886300460124a9680171bb202ec0ab80b502662bba05ac023009254b400b89bd192a2f8405d81571bb202d461b80c5166a54bc1348371032e2b6a062c9c3173a398c4de88151ba6558c71c9443242620f436a892311e6244c90a8539018a2ccc719963f2302340a062c863192a03146c040b58092005ca8782690169055ea968dd913862e7473189bd10c632545958b271a2e2dfcab1827901f902eea968dd9137a32545f089c71096270c5ce8863193a52045968b13168a2cdcb198af1167e394c40a82e1146e3bcc71c8415107a07dc0cd88bf03e22b7429982da8093005c01180490176055c66e802313f6484c71c9443107a22fc17d8c9d11c6218c099953d15de12ec6298adb1012201c30790368267484c3b18f030266376420a8371072a05b454f40bb88962cb450c8b45166e0f3457880bb0e5a1cbc3ea89bd183e238c6ec870303fa1bc418a8b8d11e60edc1dd817712d9055e00b802300921c8405d844b05f627ec3ea801702ae0e4cb5e81d708b217220abc9c7109626f443192131c72510c41e8ea90e4204cc50a8b352a7a2bbc14288170c5a0b342eb84fd00de01fc23a82a5171a1d72099ce39288620f449187631ba63c0c6ec862f2a8a0f1c062d2290fc102ee5a287d5166e1a0c4de8c95038501261d8802305f6005c02480bb06e202d40628d1729de1f6464581330bae37240b88a0d166e2cd43948dd30e4e510c71c92130c5e185c0e987e511220fbc071815710bd05c63ec89c5191e26f40b88723142a065a0b8cc9d183e2864138825108b22abc81c89468267008c1d680498046005c3908ea9018a1004194804909fa01fc9ce832b0fa2066434b80ea818b0ec405a837107621f640628b37166a374c781862d082a0c02062c9c31cc626f44318371018a26f464e8c9502661af48a08171032f325464e86bd183e510c71c921306aa20f4349896f29f105c64e18e63137a218c1358b2a826726f464a8b450d0652f2062c66b15ba2b6c56a908b1bc21bf49098f031c72558c0f580c4816b02d458940bb88022022024c023080205c2011c0170046208c05d827302661d1c91d80a9041a0afc09a868107d2155418d83db032e153c02487cd06d623741788d270409065e30281970c7a203c97485cf2976164a099c0bb05e6008c0a6801704e60d841f48555034604d42cd8261051a02a42a786891e2611cc68f86a906461794099896a84c30bcc09a86890b36053491d820d06360f6c0cb863d095a4d4437d820526ea261a0d1c0bb07d21554179801704e6114c2a7845701520a341ed831b034611cc1b5845904c1115e05d802324760832229c0bb00460bcc450882308b5068e341851a829f0cbc44c414b992a307c497903f0d5d039636283168177008c07281a323a202ec91d86ed0f2e1f544de89c7183e3274471884b08ae2144229891b21b2050c41e88bf029e106c25d83cb029512ee18d83db147a35720a5c8bf17be153c56b9433078a10847b78b8d26620c540a583ba829f153c60f923b10462bac5668b7709360f140a74453aafe2bb456c8a4f102a0b6470d400f8fda20f44818c9d192a126c1a985330662003c0b741a380460afc07240bba4761bb400b8ad107122c340d18ce90fae26f44e38c9d11c6212c8e88ae508360c6c1ed8d5d1ea2382c7f4927f0175068e00b8b0d24762b44229914729e22b9205dc3b70696084405d85b702ee068a252cd971492408448f831489170c7c337903f0d5904c610b854f0d061f6c9a589bd063a0c7c64a8c1f14921ab4159866e8003044c00040e587d204c4072801709164d8c2a794810faa3dbc4de8c9517c212ec2528adb0636))) (q (q (ReplayFast.packedGroup 6 0x2a9a02cc62f0c7218b44088a3f164e2c2c3ea8059072609fc05dc459157d01664de8c1f078a271c4258c950a9e1a0c504847f016a2ba418a81370bca41cc553403b828e520402c86350c6618b4011815706e21f644de89c310c62e7401d8b35291a2ccc40a891b082a551404586d5065e22c44938c0f2932121c28380010b2500ee00b802300421e5c02c814702ae0dc4319863500761f644e3884b13862e744de9481017605d450a8adb040e2cf20bac7d91bb2270c5ce89bd10c6325440a841d01161b5445888c5124e05d411c8c0c82eb10743f684150fb226f44318c9d183e2844abf8ad9065e09c41ac81a31f6902ee1b887d9138e212c4de94810c6a18cc6da8811266602ec3bb8a3f033207f205dc0bb167900ee1b88b11161a2c3c5fd936315a230341d887d7137a270c40a8c9510c62e7420e8a49011600ec0fb4157828e016401087970046005c0ab817504c2376440a826515d5098602c86330c6a051c00b802302ae00843cb81752902205420a841b083a066c0b6808b0daa2bb45778a9f1162231449387d5072a26f44e18c0d192a218c5ce82398a0e07dc98682da839b022c0e988cb075d05d631a86330c5a36d4a468811064e1f440e68b3d0ef61f5441e89c3138e2e7442581950b9205d421088f2832b40a4089822f1366164a0bac7d5138e212c21089c512c626f460f86d5125a2ab4a289671087a06540ba8bac839b52043b88777147e20f40cc839507262aacaf681130ed607342c9415796222c3c8b484150836066c572414780b218b4011801702ae08e41b88b0d0fb227146478ad70c5a0ac4554814708b25a020abc62d0046005c0ab823906e209843ec89c5191e376413ac01904ea116425c42758a82040ca32426b9b2e1172130c017003258aa0abc6b300b218d4319862d00421e5c0118017102208e41b882610fb227144e38c8f1096055c0578adb05b20ac470d8aad026e2bba0abc7d9138e212c4e28963191e26f460f8c95102218d4319862d0eee28fc0fe801902ae116400584b882af1a0c3cb811d02ad09863ea89c70032212c572871108b2566211cc023002e01220ebca27011607dc45f892311620b6c986850683470d4c39787cb02de11b40a541998fb226f44e289c7192a307c4b1884b02af24a46cb80b511e60c540ab81d30a7a10f40bac47327b902d6397927f0d5501660118017165601645949169082a03bc20f841d0336297c1b8850f0c8901660118017161620141b88ad50fb226f464e88e300b22ba407784371bb10166316801880930cac19387d30fa10086010881300b200840118367009218b43178dd90aaa01d405a8611104d02d69dd804900460bec77c40758c1e207a031c41f083a0d8a010c05901520ba43b380630042083409a806f870a0e1c3f9402180460bec0248059002e09cc037804900b20ba40118767026a1a543af801704e60d9c40b84150836155419780210bb231cc1464021a7120cfc202802080df0834174876f0eda0d9c1b0862f0c6a20440cc85110f46155442783db1ab605d4133804f087610f46878a7f0f3a1e6c3288475051a01bc48b84aa80c7012402c82e90ece2e4c09a405980c6008c00b807506e21f5c4de8c9517c202d40d1823900b2075c5998ad710261f5c31a8633137a307c64e8271138e212c4e18e63102a246c135826084e3481ca7c426b8bd614dc90a42618fca29ccab883ed12cd075e3f880170046018c03a8371016a068c11c80590fae26f464a8be1138a258c4e18e631916404c0eb87d7137a32545f081970c6a18cc3eb89c31cc6404c6ec89bd192a2f844e3884b138a258c5ce8ad928663034664806106060d8c41e86d502ae244c29c91812c7e559202cc3710fae26f464a8be1138e212c4e28c8f13862e747318c9d161a2c3c56890130d7a332424388130c5a18cc31a85930206044c55181db1afe04a453995c900b108e605a87d7137a32545f089c71096270c5ce8b13166e2cfc56e8813040f1a046078c9d183e32541aa88151236289c4b7853329f23d144d541a3802e008c031807506e202d43eb89bd192a2f8486d908f03461d9c0cb8b32834701d40118063211e005c86d804906e202d43eb89bd192a2f844e3884b05f62cdc59f8a370176382c5788199999e184430793bb1df102ee3bd87790c6a20441aa8d0f08421a4a05ac7d7137a32545f089c3173a2c2c5968b291fce2c9c56a944306aa1a046068c131de6204ca67841f14be0d8c1e780e3152d01d6031804900460bec00b813300ea02d486d8c36816b47142eb87d5138a258c7e1819880eb008c03180171fce376440a826515d1018e03180490046005c03a80b51bb202ec57590c706e21f644e28c8f15ae37645758695186e0cbc0a38801053a1e2c13a4147826e051c55440bb816a018c03a80bb0092008c17d80170faa30dc4de89c3138a322c0998c95193a398c4b183712026070c0d181d79036569482b841f083a14c410341a38c6a18cc31687d51386398c8098371138e212c4e28c8f137a325440a841d107a065cb138137153a42042a08103024a04a406b80df00b222e462b8368816b018c03a80bb00921a54376802305f6005c3af876d0faa26f44e289c7193a238c6478963109606641b881a3141a2b5c0eb8e0b15d60cbc11c80b506120fb421d8443082a4d743ab8137053a) (ReplayFast.packedGroup 6 0x55401180170086106c0779545083a107c4fc8ae500f60dc456687d9032226f45768c1f193a09c434087d913862e744de8c951de60d5406387ed0d2605bc10c86c480f7055420d8ae517262bb43ea89c3173a01ec1ca80ed153d01ee20d815517262bb43ea89c512c6270c5ce841f083a105407890570d020c9c19c81550e8e3bcc409875f10a60424b3e807b00fa13141d293ed275a1a7417785208213175c308860f2d1a01c2078c327082a2044606822f1e1e1f440cc83808087008400081550dda1e5c0118171008603c408483710faa26f44e38c9d11c6212c099800b1c163baca8c814b190e09440d687a3117e231c25d83af15ae1944210807082671f544e3884b137a2bac56689f90842343c1aa8c871c72246c349410981e205c40218021000204241ca815307060c9c00081330d6600843a388170c5a37643af885302ea1844307880300fe0d741128d772c61054e0aa8aeb153e1f544e18b9d01d90426193833902aa1d1c3ec89bd1386271c60f88e3173a212c0848e0b1bb23bac0a59519190e18b43af883d02ea214c44685d70c22183c03f82a500e2283478787d1022e02cc33f859302a6216c2438321077e07c435c40718f4621bc3ec89bd183e32542e2868110ca0c54038967116e904260848aea83331a6c08b4109938e212c21089f9138a323c4e18b9d102a321c71c891b0ebe1e8c41e87ed10a603b4479887b1e1e2a7c05981db2ce2042421e812503060c52078c171004200040aa802301e20dc43ec89bd193a238c0c88ad915da0f6c1ad8e0a83231d1c3bf80c481e3010c010800102aa1d1c3cb8b9315da03c41c9839515862aac19a8c430c1e1d1c0ba40f18dda1f644e3884b1c1637646438eeb0c5a02bc0ba82d90c1e3c3c22081db15560cd4338404382e2008c5938023004200040aa8ae902ae2ca43a387d5102e26f464e88e31bb2010c1b8843715a9010e6ec875f10a603c440b862d026605d4308860f100601fc021838307260d741128abe8087183c308807f10061f5448d89c71096271464789c3173a26f44718c1f192a205c340842100863dbc62880ed035e06a40d98aa7077e1104092828105fa4d942b0404386460c84021417580ea59f2021c7cb1412175c38a8043073a2a9a0b8c021000205543a38023002e2c2c5868ae502ae2c3c50086ed0faa26f44e189c7102e32744718b9d109618b431986351236022c41e88c5097601d4568967d01da175c55183951b4259c45c64157a28e1b020aac747025e0554307824682ab0ccc19793bb07a20f542138297003601fc26586110e19052e0ec83df0879051e340891f14c62634af98d2b08ea1d12063c6810fb226f463583551ede25bc41e40498c6618d40e6404583de083c6e1403b8bd623c2015c5d90c5e314c3278851111a004c4ae89bd0cb210cc3ec40138a9e307c0224001804600041b380130a2a031c00b802306ce09cc05485d90a9e18bc015820d26321fe4102402b80460d9c00b862f0075004e000802b0b3604d405482f30046005c009827306ce051c2a88553009208340a595d91ca618cc31a80e1070e185c292887d0af2042465a4147800200ac2cd8135015214541798023002e004c1398367009208340a3814b840a58040898593090e4ce4146414786c2052c0a38e528297038449788cd110225ac49a88d3106215a42398946828f18d431995d9063a0c7c3f6852510f611b4084814b1102458a024c0010056166c6ec881504d21552015c0010046005c13980490056155400c84e508aa1342015c20d06ce106c0058d5b00550126000801705e6008c00980a904e601240a3832706561f4427286470d2e02046598117040a30c41b5828d09220a0c0bf858f12e6121c5f590fe8077382c40b8555082a00ea083c72f115e1aaa076c19505ea2002061c5530aa2270c5ce89bd192a0c5446f890d123e2f240f740bb91de161ca1840598d061cbc05d40459206159c160902e80031f5402280230002204c4de8903183e005c4288e0b00b22c9c5868b350bb2153c3ba81710acd01664dd80450046214400080210f2e005c02c8b111656153c2ec8a37147501666918813137a240c01087970d921dd44948059095e030c4e28963137a307c2ec8fc10321030e02c80231a461b2440b8415137a307c64a8017141203bc0cd849315a901660118e531c16205c20a89c512c626f464a801714022c2c5878ae500762b4457b8fa301d901163ea80450002520c0118001008a005ca408f832b36055c0ba8b3d054228544e2896320ae382c4e18b9d138e26f440b8e391de609a430b87ed107a0dc456d889110fa01641aa8155020e1a4c0618219106e11b46954175938a258c82b89bd192a394c40b88131c72284420a8a3f033609ac56c41579f4e2caa022c001008a382c40b87c115d501163ea8001008a27146478e0b0002008c00b8817102610543af814704ea200412686f4828f0c9c02487d10a92200205dc2150d5501664e28963191e26f464e836f17b5011600080171c16205c3e08ae480770cbc20080448003008c00b803b0c5e18dc31c8b2b1616153c02c8b2920da1f544de89c3135e2e7418c949922d2088c48d822f03e6105477683810336000202cc03b0c5e008c593801716162cac3168059017627146478dd9102a2ba420a819b04e902ee6df92f10176)) (q (ReplayFast.packedGroup 6 0x6420ccc77f0dba1754424882083230004565953b258a40245e4904123ea463c27482b90d1505c60008ae113ea01cc08d879702631f544de811d88f20f5a085c11d071201cc08d87970b3a04c40798171141a1f6490689bd15d611e4085417180e604741c4813108b205c20bac479137904c60008b4908b204c2099c63d0b1904c60008b3b14421674565813302622bd4085c63d021505c607987db137a325425e8dcb224904763ea89bd192a0472039c07304e608140b88001051a0834054828f228e57541b5855507163fe418d83e70f8e21320b8c073029a01cc1028273041a0e1c10680e100020a3c433817509e9055e0008b1707e212320a2c5cb099a120a08ec157159d01ce000864d02e201cc5008b0d15462c5c6a189bd0cfa001c58880a3abaa2b92039c0a3228e01cc3ed89bd2baa000408e8aeb000e2cea08ecc95023a001c9958ab7153e2b8c1488ff8823b00045598b0705462b2a051c00101462cec55480f3071e52c44e740a3832203cc0518aad08722a82051c0f3071e350c4e789bd138a0fdc1fc8c95183e317c64780a312ca071c08e8145062906460008a2116922acc1c780e10fb604cc4de8af5183e19240bac63d003105c600086b30c9a1e5c5708ad715a22a7456784730faa26f44e18c95183e326c14d8157228e1a543bf8ab5008630044ff84870a0624a450b90f51b8224344d3848f088a045a0abc00115ae2b84079866b1a8d05163ec89bd193a307c0708579123e15a4113814482ab000459d815381e62da20a2cb5d28f20c7418f866e82771a248e341338d061f6c4de8c95193a0d542528f50822b0bd40fd902882133b8c57e40f19002031a066c5d70b9d031e43a85cf02ce006a051cb3516020454949408595d62b946a38ae280f74ba42e5407591721aa2039d6190b4100ae015856880872a7455a8073159d00ae63b80db1485008e3b1813b1b021f847818dd3177656440f582dd05520ed4492402195b6422ca77813b0f420abc06640179ba61f84316803680271f243ec89bd193a307c1e2835309361a14007c68b08d20d32000c0170046008400080430056003c13980a9041a0d9c1b086ed0f2e01d43c9832f076217642a7862f10a2348c40b801311ea25747e186590cae079421a8a8f00d20f1449a8ecf08660212009cc1f212a004a03ac5d90a9e18bc7e089351276307c5ca895d10a2348c7e186591f4628ec0e9868104322f22009cc1f0a9e1594236849b1076004a007c0170056008c021802100021d1c3f8800e8077176401d400f86e201ec3ec862f1026348c62989c512c626f44818c9d0dda1e5c4288dc700ea2b44586800f1f86380432c813f015e0764217888d10e21a0405187cb17420d2a051c5bb05ee3dba007c7970dda1f646e38075161a2b44500862f138a258c4de8903193a177c2ed800f0f9616cc2d883530492120400193f7027d003e2ed85df0fb2371c3cb86ed00ea2b945868ad11402214431788131a46314c4e3884b13862e744de8c9d01462c3c67490d90c9e3dbc4388481063e2df41f6800f060a5a4a051c32f082a1f644e28963138622dc37687970d66451c01a80af15763c642808ca5003610d408c92ab04b501ee1b887d9137a327460f8a0916162b5459388510a9e126c15980a31b92159c2b2866f13d211b41a98d5d106e2644447807b0025028e56a83710fb226f447180a308363fa42d78e0a81472c2c1b887d9137a307c1e28ad50566153c4288a09138e212c4e18b9d193a32543cb8ae900f6348c40b80a3165243643278481001e08645be856317fd028e4098d231386326c37687970d6602bc2068afa80f72c2c1b887d9137a307c1e28ad50566153c24d88511412271c42589c3173a327464a862d0c6e0064594891b028620f429983148057010c015802306ce1e4c0218017005609cc2a7802306ce1764317832708023b3c49a895b0ace1c9406896b1040900ee317854f137a26ec4e284a9183e240c51d8963007615942dc8d2321b21124751402b80f6010c00086ed00421e5c01180170146031c6e385d90c5e153c4288c531a46204c0158433015e14343ef40758bb218bc2a789bb095201d2063c043002e008c010800100f60e4c051854f07062afc593914716521a043ea89bd16ce1f12051c747018d01ee021802100021d1c37687970046005c3ec89bb10a2031c2a7807b002e010c01187d9137a307c01080010e8e031c5ef854f10a2271c42588e3164e0f140518ae901de205c6ec968b0bae17942d7880d07b210ec1dd821b04f9028e021854f064e00840008747080229e42eb8e1501a20d7c947839b1502028c23140c786722c2c3178c531b8e10545728a790bae380423d407b8c5e176451d8dc7005501d60158a3a80870004010804300ea05543b040758086008c1b38021000205542aa841b002e09cc03a820d1ab6081418d80a90c5a18cc31a81130b260a34248807b070a0dac8a3813525d21a042e582f90bae0514a398dd91fd215442a9877b11ca149443f8de280f70a340aa855507b60c6c20d807b026a4ba42e582f90bae0514a398dd91fd215442a9877b11ca149410891ba80f705540ab855480eb010c010800102aa155420d8023002e205c5c983270e8e18b403a90372cfa1f4478786110d36045c03f858d03ea19c414140758c5a01d2021c0210002) (q (ReplayFast.packedGroup 6 0x7a015c96f005617dc071810b0ad60c7c236883280570b9424086e108ea036c2b5402187ee08648c9401f907a14446278e748027000400780a9051e000c1748273041a0d8462f922b0e6a1fd454c8c950aba327460f801f044e00aa007c001000600848ff800100060084009800f167651d45938ad7166e2ccc3ea82591d3226f462f922b00022cdc4e28963167626f462f87f5141a120410f890f13862e7473184a91826484c3f282e118f601069418346801f000c009804106e2003a020c0010006004c020802114422cc45a68b4305962c1a010c0010006016c5688b0d00422c5a02dc0010026016c009837100be000c009800f801e010202fc0010006004c020805f071a0e3c22c8ab280bf000400180130cca26f45988b4d1442065c020c00115c22b547388adc802700040098b17161a2b440018021a82e2c4a009c0010006004c5068b3b15ae2cdca58838900422ccc6a587d70bea17dc4de89c31916317c7318b9d148e4ddc48d832d14b612047798c4f078622b434691a1046d00860008b3b0fae26f462f800703460552009c0030c9a004c000934307121f5c4de89c3191632545ce8be10042505c62f8977167e490c3408ef314cd0086000934307121f5c4de8c9517c2270c5ce83551fee2d345a18813181a2054340891b1de6107c52f8053079e094407240138042004c1c4800e80270084000800307122d343eb89bd192a327435e89c31936307c510864d01c22c1c02f8d47193e004c02040e18002000c1c487d7137a2d3464e8c1f14420d5c55984590321008601080438982116479e402180022b840018add0e6a1f5c4de89c3192a317c4318e631c9e157456695d500422b72001c0010086000c1b3828f041a09cc2f68d2d13a621fc03b807385e6053444d80a88087000c1b8800100862b4458b8b0d00062c2c3ea89bd000e2b9462f8ef112ee322c50081571ae2120471c801d083a20f4635836c8087000c1b880010006010c02dcb3b28ea353456b40438006016c00780010fb2270c64d89bd193a307c64a8a21160e59d4598827106aa327caaa8f4502b21f2434283530d15003e3ec89bd183e327462f8977001e32540e18042801f1f24007405b80022b844fa8ad5159e17b43ec8f3f08e62f444de89c3138a12a407987410e7e352c3e385530aa2307c5ce89631b8615b47e1818317de237c56c91471569010e08e87d8801f1f1c343868500b6003a001c003015201cc09a868104e6083414684df0332010cb60854f0c7a4d44066c3870409010e00081350d020a3c1b0864d0f2e010c2a98551019a03841088837033608640ba85f5094d066e1fc85f7127903867ef8bc8819b00043cb864d06c20a3c021854f0c7a03849a8820480871a040ac9473019a23348c48c45122e25e42fa896b0e82036c5ab8bc90422010a0ccc68104e606643e5833b067a30b20ccc0010d0209cc3e5815912f22d5c48b828f06c21e5c0cc8dbd0ad21d0439f891914cd0666000831f063a1f2c3408273051e0d8432680e306860d049c891bb0bea274c4bb804282eb154c48f866f062a15b46149648826317d4640410b87f217dc071924e81b30fdc10c8b84819b0fe42fb80e322e5007e64a8c1f18be0d5449789771532122a001c073003e2c346748ad1071200043cb864d14022b4458b8b0f15ee1f544de800715ca19f458889c3173a3bcc62f8977138e212c64d9243193a013c5f78e550ffa1a6c05980430a9a000a027c1730a8e0fe4724863d1a9604bc066404380d60c54496883f0a7e119c24484a2803f000403987970086013c5068b3b003e04c4554401f80022cec57e87d5137a001c57589c3173a327460f8e9916662834326879701c2192431e80d90216385c00f85d7290205c62e7813382c23924097410b800203841c78b3b141a1f2c339884707ee0c5448f81e703d2359c59a8cad1c86175c0a240d98bea11bc06c401f871e1f544de8c9d183e3a643308e172ad63dbc232831d063e05bc41f84a707ee007c4e7404f8f2e193403980430266013c3ea8681137a270c64a8c9b17c2042c62f8a99183e32540068355093629ac1c6838f193e03cc1788aa0809f284457f84730faa013c4de87c70d0e1a1464a8c1f18be555414d89770d1504ce000864d0f2e2884583967516861a04027c7d51b8626f44e182170422086464a8c1f02b2326c3e58c9f123e019c427892914a64a6c0c3921f009d04764de835502150396000868114422b2ca9d80e482171f544de8c5f12ee325474c9649062a247c7b7831f0cde35146954043800201cc3cb8ae113ea1f544de804302360472021cad9159e50cc3ea89c3173a2d5c56b8dc3098200045708acf0faa270c5ce80b1138e212c4de8c5f08e651b439f82b713ea1e5c021825114b6380c2408bef11924b041d7404380022a745708acf0faa271464789c3193626f460f847313ea193455a8043041e30044ff8a8b125218f43d192c1093d028e0ba87d4813734ac99082b7013501ce0518273041a02a403980010b3a0a3c1b0845902260dac09985e31761028e000810b162e2b441c481570fb226f400380a2821705c41c4810b00e606643ed89bd0322001c0cd81a3abaa2baa0cdc171071201cc08581990fb626f40c88007193a32540cc95d515c64cacad696548323000464e8c1f192a2cec583967506aa) (ReplayFast.packedGroup 6 0x191c21381b903950286023811c80d300045108af52a820c6c1ed8dd91c16321c1338e1b14aa10f416c821b118e0c3403280692502432c153400b8002011c009800300162cec59b80e300022cec05082c7013d02860008b3b01e61c84560860101420d3c575400b8002011c009800b169a562c56383f114d2352c39080f30bae00d601a80f0801700040238013023a0b1c00580e3013f1c8407986950efe1c6438b90b70f6e04e2005c001008e0474005800300262b2ca9d8af50fae26f464a8c9d013e141480487c928f611841a680b30255027e00087d7138e212c4e188b7023a002c57a8b310006004c390809f02562d24197810482571a543bf803510721834078410580021f5c71c89bd192a54ec5658a21020a42f43eb8d23102638e44e28963137a327464a825f10ae02bc620411d8006042e31e85950c020de2050c77f1056214c01a844f0142120a082c001160e54ec5658a21073e2acc35f810501ba08bc460930482070004a3d8b490d561aa4524825f0422119c238883d117e248c14484b681f73c24a0240e580022cec3eb89bd18be1fdc1fb88631c8617cc2f88a0d04be0f4c16184bf0fc902ce0688e490c1a15fa052c0af10b9011e00980a5008e02ca05bc0f3139d02ce59b87d9010f26f462f914702a9011e3ec8047014a004c4de8c8b18be001c04389770a8e286457883f116d2291c42894b70e421cfc20a841d006a120441e8245065e14047028380810f317c8a38152808f02940098003016e1f5c0008b4d137a271464780010dba011c5988dc718a630dc57a84150ebe0cbc122879110921482023c00110a2327464a86dd0b2a189ca7380fb0c5a18dc023858d1566040c6bf808701ca20f4370831f0aae4ea489180b3125e082c1ed823f28f6082457a40e585a23812043cc9d192a0fb404340b780020294009800302160b1c59880010c5e1c845a686dd0fae30dc4e2875f12c61eec0728dc718a614ac05b8af5082a3c8478683a11565042e000864d169a1b743eb89c3138a326c64780e504aa2c1c07d862d0b16011c2c684871566040c6bf80db09ce138c25140fb8dba204c40b875f082a3664501884903621524a0240b789d202da072c0010e5e451c5a440b78002271c4258b4d04a2036c1f78181087a0b5c20e88c7228e1b245a440a58002004c05b8b3b014a038a070c06504260c147ca835108860c7c0ee938d01cd02960008b37167603cc3bf86950dda1c845608a0d00061f5c1a789bd1386271c6458aeb18be327445b884b014a151c38b94b11a5a291c2eb85dd0bce10545938cad065e02441098305262a098c1a891270b02047c7d240b7802602dc07180e0810f0a9410c8b7d270a463c06880870d5d031642880c481c738b43eb40e1800202dc009800314422d34565953b0a0a1f5c15e867f0f9251ec3438685137a1184382877f193a279c06883d90306038c07d835316f20c54197883f01aa2acc07081371c3a125c77e85d281c700042388b0681c30004326938504aa160205bc013016e1cfc3a087d7137a271c6458c9518be327448180071096151c0e1858709020c54465889d11160fc45238d2d10a2105420e85dd107a140431b88130a1a038455b82d7065e077408d839f0fdd038610b8df906920b043e585c0816f000400980030ab628845a68acb2a761f5c07d89bd138627144e383b1192a327448188b712c6212c05b809f01b6007c0ec80af259d02de03384e709d21374356925d0f8e1a1c34292410b7e223c05b8836813f00045658721054a1cbc710809f045a2d2420a822f04121a543bf8a1724ae0f0200fc0010fae21444e3884b137a240c64e8c951442007c06d83ef21a637e41a486ad017205dc0be87cb063a04ac21e85bb0892107431b8d1c81b700044288a2114ee0c54062ca3f28421b2200fc0011442007c057c185030e0d4200fc8850bfd004e0008ad715c2004c39a8e350fae175c4de8c5f10c61fdc0c3801f2b5a005caea8ada803f00044e18e63137a317c4fa8ae10bce27cca2188510902007a015ce350e6a1f5c4de8c5f0fee061c9e58bfd0bce00ac02fc315288621443d1402b8fae270c45b8e63137a325415a83070d621e9c13184a121f1004e0008add15ae27d457087d7137a26ec64a8c5f10c627cc0098251228e2b6c33580f3038e36e46c19437030e0c543368921002207b40f588cd096e16c4380401395ae1acc009800b15aa4d14015805f2baa000455a8ae115b602bc10786a0815f000457087d7137a317c4f98d7113ea390c2f98315090238e44318c9515b6449412f81fd147e10740df405f80022b84aea80f2805700043eb8ad51c7227144b189bd18be2b840d5862f186e314c97a8d4b1a4602bc21790ae802700043eb89bd18be325456b89f515c2000c2ad864d0026390c3fb95ad00565a1c007402b8002061c57095ad13e62b744fa85e7062a165431381b10f0a006c168824d084a1b2433183c1099e2b6a009c00115c22b5c56e80030e4203cc395877f018a1acc42885950c4e06c400d82d1006a293c20d8acc801f061c3559437056a2172001c0130002003c054828f00060ba439a8273041a104c5b584df13a6307443f8919068a479c35440138002003c054828f00060ba439a8273041a0d8400988f51342104c5b58b8513a6084410c887f123200ac02dd44314aa))))) (q (q (q (ReplayFast.packedGroup 6 0x85c4188c0306921d140b78447182d00363eb89c3173a02c43408ef31c7220f443889c7109626f464e8c950ab600341f6821927622df44f3831f21920242006c7d713862e7405886811de638e441e8871137a327464a855b090250dcb388103001a039c2bc410380022acc3eb89c3173a02c43408ef3107a21c43f689c5137a156c08187cb17421c1488583308207120464a892f063e05bc370846b1c3a1374243845081c71e5c07187d7137a32741fc8d4b014a085c05740e38fae26f462f8681192a02344e18b9d1916194c20f801c81c31cfc2f88e42819718243a48246816f2004050c4cb05f100f607881330665007e0008b431de61fb45fb86d5124e2d24a648ec50a59004e000864d0016000c2ad801304a2007c01e93430fae26f464a8be10142029434087d7137a317c4bb8c950e6a38d43fd8c830fee50dc10881870e86350201ec01f0026002c01e87d7137a32545f080b680bb5ab402e40b78f2e094405240b38de604cc2e780090c5a18fc266881700360cdc0e840a58fae270c5ce80b1137a490c3408c9518be02344e3884b014a4b0420f92e50fce0eba052c6811de602c4329808b07ea232c2078d4a807b007c61a800b15b20fc4508864d0006156c62f80071b0625dc5b48d2d15da2cf4390873f0bae00f442e86f30266091c0b996ad0b9e20e403f863f0f9e0bb48d4403d80162b643cb80030b2a317c4bb8a1116d21cfc2a385c7112200f44cd84a7090232741f890d31b06001c4818c950fae12644e38c8b0422212c00e8a2f14aa10744978fb5063e05bc31b88132176054409f84b10b8102363a087f7056a1aaa034c7d713862e744de804707d63cea023cc5f015a1a04779924317de2184969401f8002002c5a1868115c2288400982510c9a000c3eb89c3173a02c4779801f008e2d347fb8c131986204c0da82c500a5011e00086ed0fae270c5ce89bd193a32545708797008e0234300863d02e201a2046c0010d023bcc0588ae1144221443f68a2f125e0c7c1988a93160d011e000868114420c74108857906a60d245e386ad0306186a00fc0010fae270c5ce94c90abe204c243862d04aa162a009c013008e002c3eb89bd18be25dc64a8be113862e7464e801f0c9a000c2ad808d014210b40589243158e085c696802301490286a0b8b3e811b002c3eb89bd18be25dc64a8be1138e212c4e18b9d000e000c04680a1156e013c1f88a550ca502862ca8c5f193a325410b8498811b2b0c15d8d2c808f004c005800313ea2b6455a87d7137a270c64a9243173a43a40588595004618041be402382860c541fa8f3a803f004c005864d0006156c00f80f329021f5c8fd89bd13e219f4562401f81e6002c56c8adb156a4ccc3eb8c0d1026032c4de82330462325462f8863264227243fb8bb9102a0ecc49240138002002c5a186812a762b2c5708a210c9a000c2ad87d70a0a26f44e189c7192a327445b8b9d1096300c0588ef3003e004c5a68ff7198e304c6618813088e06d418b8052802700043768b43159654ec60184e70d023bcc058872115c219342ad879700262bd401188510c0218f409785ce80471b544ca874507da0c140488b7d01c2047c1314013800228840098fe114ed007e0008b43192a300c27386811de602c4a648b49102620549868723036a007c52f401387ca42aa005c00b0026008c023808d016e028459387d7137a270c62f80071cc648fc7788aeb24262bf429c862901662da205bc0010f2e52aca0b8b2720760422046c0a1016e000c0118601008e004c3eb89bd18be001c04640b78c9a011c011800b0f2e004c001855b282e283481d80010f2e52ac3eb8e43234e26f42708c5f247e3504a5b40b38e421cec3f281a101650286009800b282e011a046caeb0de602cc3908b68808f0004011800b00261f5c4de8c95193a238c43180870dda02345989213288638e404588c52baa011a046c02300060004300864d04aa0df2043c00116761e5c5a4949b200e1f846e98f0305ba142c26c81b51c11017e0008b06808f000457a95410975008e00580130046011c3eb89bd18be151c91f94170fae27144b189bd006a283459384810bba18bc61b826d0a221e6432d40478002008c0058b3b16621f5c61b93cb138627143b78e6312c60004598862f1442095c58340238016004c3eb93cb137a317c0118547247e00d40238a0d00bd011e0058023282e004a01ac73b0bce390a011c00100161f5c4e28c8f1386326c4de8c9d192a4f2c326801300062cec583803500461af4a2188510fda20f443d825500021a54510824508b206c455992c70db20fec24393530901008e0008b3b137a218c64a8b490fc2374c2da8022806b000459d800b0f2e1f5c4de8c950026000c0468acb1cb62d2400086950c9a095431393b50d2a06c496383bc8017004c0058035166e021c67740358002011c00980a1169a0fc405b8b2d1a96175c29789cf15e21c8401a80f2816f00045a6801307e2000c02386010fae26f462f80070fee52dc57887210de602ce4158e2e8143000400580470142047416380b700f31b7412280b30f0a025403c801a816f56b48a380b6814300040058047002602841638b31160e451c00087d51c7226f44318c9504a201a41d88b4901c61e3408140e38e421b7412280b30f0a02543de8311003502ce19781670232) (ReplayFast.packedGroup 6 0xf2c1c485a88007053c1068007000603341c1811b02263ec42cc8e1d0746148c0b585d3013206f40e4813d1ffe3e5c1bf8f671e9603d4197820304a24ba400083a900fa009c9be82f282d73ec408d83a3070620041c2836b262e1d820a7c371000d040662f91391dd6194a07ec5dd161500e6213803881f704d41b080e505e605342cd868916d227544c491050ee61bec4288e5322d20b7425a85ad0fda05bc4c140d99236008a02ecc5f1096017472740c984862d7a01bcc5f10c61fd437d85d7006d01ee52a8a5e80bb38840ff405b8c7a20942e592e9099a164c08c816b022d00664008018807b1cc46b683148043183403f400d8c1a182403f40078016001c09c800b01520834072841305d21cd45c2821116d6276442589d51cc6016c06c8989117e03eca21841b1ec63c0c14540078042002c1b080e5015208342098797000e15540068003065e1654313814f036211543f7801b0a9246e41cf402180160d8407280a9041a104c3cb80070aaa0034001859500420dac534814d1caa00fc115402186c203940548797000e15540108135007a0534179859b01b22e1411a8bb7019208442598100807b16540d896ad00ba35f4a66801b0b1614745de40218b2a180431e807b0791001e18d8007083623d440b9269102a2fa452a821b05b2085c10c85e0801b002c054800d0272000c0728413041a0ba40728735170a08445b589d300420d9c4ea89891cc600f407dc55501fa575417940798e42034c0a6400d80160d9c073800d041a02a40728003007a15540dc814d14d20dac07d862f00f103ee36e8817102610543af8a031b3221243c8854901f506e607280d30e4229a48a3836a81a71dfc0fc403d81ca001c20d8e0b11ea3fd41d1400d80160394209820d0152000c2ad8135001a0ec401e814d05e6166c0698b69170a22545db8bb513a608446d180b1124a394a01ec0e5082608343cb80e518d638e401e8a6916d22e141b589d313b208646d1884b01621e8c463830d05ae49a40ed8415040a0cbc9d2403d81ca0d8401e862d0c5e032c09985cf05f2183426684cb00fe0cdc22a91a8807b1cfc3a087211c7231ac150881303ca074c41e875f062a00f442189d90a56212c367403d92ee35c47788480801b08340728555001a1cac01e4001800216aa0d6c0011ee906ae0008f0480ef000403b410f8002043a069c00101a5032600080c8809700040254015800200520d4c0010439030600080c0834f000412a41a38002157a0cdc001200d06660009522832f00047fb4191800246620c5c0012925061600091f0830700047be4181800219220bec0012ce905de000947a82eb000435241738002062a0b8c0012875059e00092d482cb00048ff4159800221aa0abc00125f905560008d9c82a700046bd4151800253fa09fc001299104e60008402826f0004a4d412f80025602095c0012955047e000955a823b0004aa0410980022882082c00106e9040e0008b4881cf000416340e580020a3a071c001156503760008b1681ab00045a640c780022d0a057c00116610276000862a80cf0004208406580022cea029c001159501060008af4807b1a0418d800707ce39044bc8b851de6359c0588eeb04223bb2006c0010d02083414783610aaa0c6c00383e712f23bcc0588eeb0fda022c41e8873118a003401e87f709ea2e144e989cd1186233c470942902ee2e8201ec3e706361d040098ef10be627349278cd711c205dc89b400d80020a3c106855507ce0d8400680130fee13d45c289d301aa086443f86e080271d043ca400d87ce0c6c2f980dd249d002e000800d16762b5c0058b3300262cdc3eb89bd000e2bac62f923f138e212c64e8a0d0006156c9bb800510262cd43168041164e283ca218b690bae1cec011803d10ba031c2e784cd0a1202bc0b4930b04161a7411d40418002304c59d87d7102606d44de8c5f247e270c5ce8e63141a31ac77881a70fca129c63d82e112220102027c00116763b24593403d8c02172a009c001001a2ceca5880130c9a002c5998ad7141a00f4a469481166a03cc0aa89d5139a27644c4884b0df6246c7298a550a161fb452f84b50b6a05bc466403d986a00040068b3b15ae001c5758c5f1a5a2da427485d7193a1bb400180130b2a52c43cb8a0d009e32b415b835101a215ea00ec7d71026390c4de85ad2c19004e000800d16762c9ca5880130bba352a009c001001a2ceca58800b15ae2c9c0008b3b1a96004c2eb852f007a2baa009c0011676523459a80f3102618d4072400d8002004c005800d10d64d0c3eb89bd18be218c00e8b43167e001c39a8e3517fa3c143fb85d707b2005c59e80f1013a059200ec0010016003400987d7137a32545f089c71096270c5ce8e63268621ac00186811de602c471c87a30fda2fdc00e946b169a204c80986b7017a18b402983ef1f62048c7c89198803b317c4bb8ef117dd0036009800b001a2b640008b4307e2284459487d701c2352c4de89c519160aec2f9852f18be258c00e8ac315da25dc71c8415083a0cbc9d28fb527ee2aaa006c0130016000c3eb89bd192a2f8400087d713862e744de8c5f192a1a040068ae115aa023471c84850ca50036000879701c62cc400687d713862e7405886811de638e43d188c7107a24cc3f689c7109626f464e8c9500ca019c1f781d905ae)) (q (ReplayFast.packedGroup 6 0x4ba043c00300d20c9c0058029072a2a7c6e38aa680d301a40058087072a2a7c5538aa307c219a2043c00305ea05b408988010852164c0e0878280d3000c193800b008600a42e4839515564b4454f40298052000a020c1150155002e03480410192035402f87d722a2270c45b800b0d66021c9e58089011622c46e38dd91c1602bc3af862d01b64d4402980e306161b2a043c00b00d2032406a87d7137a218c64a8129010d036e001839b048a500c22c866300aa0bac08b40c98f2e01a4020810900161acc032811d00be1f5c4de89c3138e325447188b710963764705875f027603740be80c924a602242a7847f17a255940818a4f0b5e1a5417182d905be280c21d83bf00a62d843e480db1a8d032600580690082047409d80dd02fa052c3eb8e0b1bb2271464789c3116e000c326875f00be0f5c0718055029e014c36e839b1b325024a0180c90c4a0714a02414f809a516c7de8c50829703743eb89c71096270c45b89bd183e32540328109015e052c0a7810302ee07f46cb80b50901053e0018e391c1637643cb86b30dda451c527805305fe3f5c20b843b0882082c07183d90ca20e7453a413b800601a4020805f0fae382c31689c7109626f464a811d001604ec2ca858b092a0cac090413b990e019408480af1c72052c094810302ee02d4351831510c21a9a077c0ef0fe901a609d80f300d202b43eb8e43030e26f44e18c9518be398c9a68e87010a4dccb5d87631ba6156c0b3928b1b0e1e7c2d68c8c80d304ec0348c35010b03cc64a8c5f0fee3a1c1f08aeb0d060212034c14f0006002c09d80f300d2390c2ca85d7139615ea0a7c003027603cc0aa8e430bae512c0a7813b01e6390c3eb89bd18be1fdc0c38e87192a4d344e28c8f1c9e2b8c5758ab7153e2ba44f98e39059e013418a88771dc105be001832b0b2a15dc090861308bd055600586dd027603cc3eb89bd18be1fdc053c3d9014d005600185952896455400a8576828f000c3bf86950b2a189c9e681b11c921f8c24a94c7024104f6608934c81fb178c07e40eb800605b4814824b196603aca83413b801604a65c9800281df178ca8b405198c20142053c0a70005030e553882f154502b63eb8c61296d01ee50c80a3162501c609d80dc80df028c551406981e61f5c72189bd0bba317c37f8ae880bb06dc33c4047986e02ba011ce0f0005002e0058065018e011c06e804100de1f5c4de8c95023a0554011817d2641008e03280c70fae376409f91691826382c34089c3173a3bcca8c89c7109626f460f80dd1c42008c0a1898d078a1d12011c00700ca031c3eb89c71096388439089c5191e26f44718c9501ba042432683d714be016c07181cf035e06cc02f85d7025205cc5e8804d0f96051c0f583be8017011c0058b3315d62834aa28b0d18261f5c84f89bd138e4b942fa805c8017011c0058a1115da55fc58783e10fae427c4de89c725ca17d462f884b015a382c6ec8a551dce10ea005c06f0c9a1a043eb89bd1386271c64a9243173a212c5f080b11de6002c034807101e6008c91a83e100f5008e034864d0fae26f492180710e42016c2eb909e8017001c34087d713862e7477980b1137a325462f808d17c22714647924300de19340238ae50016008c52d8e0307ae205c62884a70b0e030c54f81cf036624444978125008a02e443640718fae26f464a868118be02344dd8e430fee4c841f58d4108da0c542ae860680df001c023806f0212031c0208065015e03743ea89c7109654647758c6b107a04740a5842111e601c2037c0470fae26f464a8c5f17c201bc61e80030d0226f462f826f0e7e1d044e2896313862e740588ef3025e040403480ef01da0f84205412f84de2ba40978a57188101be594936b2ced011e023806f027a0194029804101f6053c0718595018e1a0432687d71386326c5ce80b11de602240b787971c1618b42c584870b86017a0b7c9c3173a031c0cb8ed7198d04f6023814f00de1f5c4de8c9517c2271c4258c5f02de0f8409e909e82df26f464a8be113862e745768ab715d6490c05890e9004501be023806f018e000c03287d713862e743408ef3008254644e3884b0b2a4f340b582511ac20f6408e806714aa304c21d82a51be905ae001822504424e1427f413d9c9e106c21d843d0bd2179c710813c829f1654300857b0c7a06c4a5c85ce827b12045164047808e0424063804100ca02bc34087d7137a270c4e38c95173a212c77980b11dd620f409e80fb01c636845c694372ce104f602087d71dd6270c5ce89bd10c60944021801e808f01bc3eb89bd138627146458b9d12c603ec09e83e1008e01bc3eb89bd1916270c5ce89c512c603ec09e909f18be393c27483e10836102a09ecc9517c2317c5768ae915d62a7c058924313e631ac71c81db14ae1e8c15540fb800604548a2406f84a21f5c4de8c5f0016393c02180f2808f1f5c6a589bd138617742f48b9d165228240238b268087000c1cd83271d021f4488385750eaa045c32580cf031e019a005c1ab15da27e457587970149001e19c80038006002c106806f000d002e0018043001503d6a218034819b18f4301881f1051026631680368113108c969407d9a260222028cec90e1e2c2a01ad3cb006a0142013c6f3104a006a001c0070006009c072820d08260ab41c380fb07ae0812013c003000e) (q (ReplayFast.packedGroup 6 0x6a03fc5d71c85001659b8b33000a2cd2012c07f006a5204077801d0166009200ed48100322cd4a4680c900390096005813d0049023662f87f7030e3254355808d286e07242e3905903da24ba077c00b290201fc09e80b3262e20043ea8025137a2cd4a468036814b0e54052407f81e600d6005802d827a02cc0758e55007e1a6c0f4837b03b203fa004c00b003204f400481c1019604cc0d4807f07a203e4306819e803300b400580190136035409e8f97082a304c01a80c6805700ac55d4087961e00145884085966e2cfc3a08bee80f7214407a402d805a002c09e809b03563e5c01c87af1965014609e87210256033414b812f0176118a006c1c3001a101a016c02d006b026c005813d03563e5c0898039010900b608a808701fa006408d816502b218bc12e87d5102e067403d95b109520144016841d08561cf401a4087822a0064005813d02ca05642f687d50dce56c44de83d918be1fd4390809b0356044c0ee8087049e08048a48462810f021c128801902b204540b287d513862e742f695b107ea002c09e8f9703ba060c20a880101de20540ca9376822b002c09e802901f502ee34e8844800704540014007800e02ea0cac195000506ee0dd800283e30ddc00141e98eaa000a0f3c2eb00050796a25800283bb0bd400140818102000a090c121000507662ba800283a7235400141d18ce2000a049c093000507364bd800282db05b400141cba79a000a074c00701d10726003866c838b522c00141c38cce000a0e0d359000506fe6768002837b53cc00141b9a806000a0dbd27b000506bea048002835740a400141a9a43a000a0c9d2230005063e00383248313001c44940f981f2000a07bc0f7000505e6193800282e70d74001416786ca000a0a5c35f000504f61948002825f0ff4001411187fe000a076c2250005034e110800281670e6c001409b873a000a043c3a70005010630180b2803304f40208065010e1f5c4de89c3183e2e7404d8057003203741eb818101a21674069401980be06a400580ed00060bd400c40ed81da000a069c003073a42c204dc13d000603dc0058329073a0eaa034cb0f10a2052a020c0d3027a1e5c097800302ce046c0058173008201a404d90c702210106001839d00160ca402041738006059c1ce800b06520364814811305ea00e41258f35134d059e001839d00160ca407b85a3228a39745038a8105920f6490e93850b02449c27d8ca302cd04be1eb80d281b3178c2f38a0115762c3404d8b0f2d360362080cef309d9034e3cb811b0016039c080812f01fa0144034872101a603ca097c13d000603dc0058329073a451472e8a0715020f64ad883e30bae1c84079857f224e328a080c00302021f544de8c9518be002c194839d025d040609e800301ee002c194839d1cba281c1ec810102cf03cc1f1414b87ea194a097c0a1038e4b0c97c947481c31f544de8c9517c2270c5ce8c5f15762c3404d8b0b161e38e448d969b01c204bc329413d8276000c0a5813d031202ba0a5c13b029500f6062803c8277188c00140d381a604ea0a5c13d0f2e046c005814b02ce03f4034813a82cf000c0058329005101a62a78068827b04f403280030faa270c5ce800b029603b607680c682ab4d34586844d001d009e2a286748013000c19493590266180c0048027098a36aa0a9c63d0b9504f61eb813c8297000c1d386dd1e1a500c04083728203000c0998100827b000c1d3800b024e0284001800b06521f544de8c5f038e51d4b20815681d7000c11081928143002c099833301d6028209dc7d5137a32545f089c3173a317c5868af7161633a458789f31ae22d5c71c80b117de04be52b819c824f000c07b8e5d1cc2487406586090afe0a5423e816882030a7c443869d243a1d2438e40a18006002c0998e07082a109c40b801b0c5a0282075c0030faa26f462f800b07b24874ad886d30e92175c12340a3827a2862034cd030062028a028c0510fa9009600183e325ee3782005c00b070601a4b1880250157000c19380ea804b0094034c0030016040403480ab023b0e540c8410188b2000c311811d00d206ac3ea841b137a270c40b8c5f173a18b4080411d80060c9c014410f95760e5c551410d8f12132c4e84101800601a40058383064e3e5c20a881502a606549bb40ef800e1f544de8c5f192a2cfc599922b08e61cd408683e280d3000c193806900160e0c06d963101d73e5c17a92bb1d1e044c63280ea81b7000c055d4092806036c95d84f6810b105440b862d27fd01a60058069010a0224b18409b87262aea044c00305ea05b42ce81b1085102160018069001602141ca862301c50216001800b00d2188c0558797010a1f544de8c9517c20e5403740858006001c00586230112094432687d5137a270c64a8c1f18be238c5ce827b010a0e540bc891b153e049c34084730536382c20d83e11c062d5c04d8a5f035e0ee2064c395155102ae00580690706019a044c3951555019e0018327045216540d893cd02d60d740338313274e08f412083dc810f0e4c029406980d20096001800b2c6219c417a816d004a4aec747906a80d3000c034800b072a038c06382f5205205b411784290faa38a44e18487173a3314032406980d2021c07e87d5137a270c4e28c9518be2e744b18be1021e03bc61e92490e821cfc86c80b10202) (ReplayFast.packedGroup 6 0x2444e4401783d6249200ad3cb0f4620f4002800901ba153c00c80e30faa26f460f8c9500ca04240be81812aca035c5c18074802304f4099817b0081002600880050012035400c80e3072a1f5c4e18e63002a040c09581991e0600740b84015805e0046004800500ca031c06a801901c60e543eb89c3173a398c4de8863192a002c1d881972886304c6648cc310261054513822f00c222fc16d819b027a00fc1c04009800a002408180170032038c1ca87d7137a32540328011004a014c02c80150c4e165400581b100621e1400d9385049a10941874015800a006407183950fae21444e28963021202bc0c280150c5e43dc51f8408804b1b7400e8c53102a069c3af87911092048200bc03d002300240088019000a038c1ca813f0fae204c61b89c30c5a2e740d38edb03450056002804680230014063800902ee040c032801901c6002c1d8813f072a1f5c4098c0d137a270c64a8863173a02c40d18ef322d206d40eb4009805e002400287970ab6019400c80e3018e1a041ca87d7138627145ce8c8f12c602c4779814310de24a401a805300de038c05781850c5e56ec025804d01d1003e0dd9154800b006400880150faa26f464a8c5f0146001400781c7002e178c0124017802a1f544de8c5f001e071c00888630bae006400b863d02a613ac2e7810500b9005e2eb815702a2005ca3a4025821e2c340158b12802b0014012800f01e6004400c96310fae390c05689bd0bae17a42ee8c9501460fcc03d801516590016002800b027a02cc0dc81af262e00e420a801b092e15ba012c00f009e002c079800500320094b18807e809f0014007800b0166009472a81cd0c1206a201ec00d001500beaea800a803b10540d74011801e03cc00e87d507c626f464a8c5f269a071c0c380110bce178c1f98b11018a0c52008c00f01e6006400e87d5137a32549a68c5f038e0f8c008864d02aa17d40c3802f07e60c5445e84811256175c4e28c8f1386326c431879702a612b401e8aa915822cd457e89ff0ac6324434781a5085e1a9a01ec01900160ec425e803d0d061c045dc81eb1a7d00f65568ac508ee2c02008c019001e03cc00e83e30faa26f462f81c7030e32549a689c5191e218c0ab947500221a0c78b80c300b250dc24088792c0a2d9c0268e391dc100be00780f3000a00741f187d5137a317c0e385d7192a218c005825100221b7431e81530de6342c3c28849090500460c380f3269a055ca3a8db90d060ad4a1b83150392248400881eb096d0076017800f01e6006400e96311c86175c0028031a2aa074c2ca81cb0c4e006400581b10fc6312400d81e1092a3cd473c8425024233d4755402f801e03cc00c801d2c62390c01785dd0fae26f462f87f7030e32549a6804f157e2cac02c803c805f003c0798019003a58c472185d7000a002c012c0232636074c34b816905a5007600286dd001e03cc05383e2801f002caea80048013002c004807c801b04f472a81bb26361a5c0b4800c800b003c012948101e6001400c9631003a1f6c72189cf1bc226f44e185e70bd20fcc0178b9d062a02140628b3c801f001401280f3001e0064b1887db137a32547219481006250dc0288025000a03cc00780192c621f6c4de8031192a390c1f194810c9a18f40aa8d471602389c01b4051800a0064b1887db137a32545f089c3173a322c07983e307e6390ca40815701c2040408f400f804a52040798005003258c43ed8e43137a32545f0800f006352040798b33166a523404c8e52801f0f8c1f980192c621f6c4e28c8f13862e744de8c95030e156ca1b800f011a120443c80191c72194c5558aff009a3b82012c6ed00620144034802502c901a60188005003258c43eb89bd192a2f844e3884b138a258c62f8c8b00de01a2028c0190062002c002813d0faa26f44e289c71916325462f896310962f84b188069019a18f4028812f052e390c05d85d708c603c40a9806d028901a600c819102b2076c71c812d194a023c48d9443167d00c601886ed000a0064b1887d7137a270c64a8b9d17c2021c06c8e431a960ae401280691619021e0058133010e033409782972bfd021e01880a0810b2144329407d827a032c09981a92bfe2a040f84031806201be2ca800b00d704f48838e81024100c600280e70016008409e9107007e3a042cb80cf02ba058c72496ad01061eec2d285190ba5008609e80cb026606a42ac95ff01e20a5c01040258a9e178c00583b10faa56c468189bd07ea0fcc0188c1f18be240c94387f509ce01ac2e3892711224904224807c800b0094128801900de03cca4080850f2e021c08e80050fae02b47218dd507ea0fcc4de89bb0bea072464a8c5f03da1574466408580de03cc01282510032002c09e80b300724c5c00d87d507c626f41ec8c9518be2f840e380a50bae178c40085cb0b9e131c5d3816901a6059a037c01900de04743eb89bd192a2f844e18b9d18be307c0c8802502ca002c09e80b300724c5c00d8501013a178c2a792890fea41bca3c82b909ce214418a8f29010902760599317027a00e400d80eb016e03c40b081690bae0a4c3fa84f900a20272052c019014a2a8a037c0c90f2e00941288019001604f405987d5137a325460f8c5f17c201bc0529287251203441ec814a814b2c340528b0e8193002c09980b7827a02cc01c8333016e)))) (q (q (ReplayFast.packedGroup 6 0x6409a80a90d0218f4008801b05e605342cd841f083a00dc4bc84db1ca5000e002800706ce00742ee862f001601dc00c8003000208140ed80e7027a00fc74091070126033c0b196ad010638fc89683d9038a0b9a00ec007000a000c1b580a9026a246cb4d836700320074002813505e608d400280070b360534179813501521a0400f81c70016274c4ea863310fe262441e8dcd0df6248c914401f800e00242f985f10902169c41e4003800a0d9c00c80030c5e002c0168076803b008403b4003800a001c00c8001040a0d9c0ed813501521a043cb80b3262e2004001827300ee17b4179814d0b36071c005939b102a00dc4ea8635083a25744c4865f0df6135c5474003800a001c00c813d026a02a4340802105e605342cd803712f2460a000c01900020074002859d027a04d404d81dd022605b40e8800300ae35f40a08591082a3a6c0b981df01820a1a00ec13b0001006e002813500220a1a000c005003204f41b3801b0c5e002c03b80f703ca06dc01484f90352000478381bc8037001c00283670152006c07d827300ee0bcc24886b48037001400c80a9026a00140038367024e09cc03b828d029a2a3200cc005000e00240128205015204d400e836b2d36006c2aa841b07c21a0401582730262006494485131c1627643bc863910962a1a00cc005000e04d42aa8019003600741b58025005608141c880a91236193420d83e10d02137c017872100b6175c289801f1c1500be00395c31c9d00ae0028007001208141c880a91236155420d83e10d021654085802b0a26382c63a81e30ef218b431c89d313b207542c5883d10fe368c4258013090e10ec35582530d7100ae004800712365a6c2f485e703190096044801a803f078c3bc81cf14bd007600280b3003e007409a80a9004a006c3268555003201540f3802b005e180c289874b01da0c4c3af87790ef609dc4298a5f04821e3c0d08428805f18f40a9805b0b9e13340af8e48805700143b04025800e0014139855507c21a0437585e30a9e4a2419183210a26382c4e987790ef618e448c928d0a49007e09d801a803b006c05980668037001400480070aaa006420d83e1026a02a4340836700ee010c1b5969b123603ec102913b1c16076c1c888f711ea078c43f8c5f286e295a00cc0050f65005e00288a2802b001413994730519002e00287ea801300141b0400781ca001600c800501c6019400583b11b7e26f44e18c9510c6398c00a81030f1a001c06a8175033204dc0cd87e11ba6558c00b4007800a019400480dd0032038c6df89bd192a00540818d9702121e5c003805300b2006c00e831480371e5c00d80050012037400c80e31b7e0054081878d1386326c0328a3f0f460b5402f401d80321e5c003800500a6002406e80e31b7e27146478395210e013402f401b800a001c029801b0c9a00640718dbf138a323c4e188b7072a214420f8815102e053c02f4007803e001400480dd0032038c6df801502061e3403289bd192a365c0bb89c71096271464783950212002c1d88251003a321c40b80b5000e1e8c463831503aa0eba003c109039e06ccb578006803f001400480dd0032038c6df801502061e3403289bd192a365c0bb89c3173a218c1ca810900160ec406381a3027e359c7798e5322d2289c0da88bf003e016489589ab05b625bc06f81f7175616b470a401f800a002400c80e31b7e00540bb89c3173a031c77981030f1a394c8b481b5011622c40d18a271246359c09f89bd10c60e5409180710a0d006e002800901ba00640718dbf002a040c3c68065137a32546cb8177138e212c4e28963191e0e5408480af030a006c71c825f020e007c02987a3107a24a418a88f30e26421a00fc01901c60e540848251003a205440b87770091006e0028065002a040c0bb801901c60e5400480dd1b7e271c42589bd192a061408380af04be38e474a89c3173a218c00583b1018e04fc058808b0daa007c0fb88c5122601141444015800a006c06a9443004a214400a4025801604f4002801901c6019400480dd072a36fc4de8c951386398c5ce89c5191e006c01580250d2a03340978297021a18ea015c0d50212031c0cb868119863bcc0c5822f00c2105403181d501be12740924025800a002406e801901c636fc00d80d52886002c4e2896313862e7473189bd183e01940578e3924261e8c36a89132baa035408480c7035a065c6649013017a17bc3f4948f2c7d006e002800901ba00640718dbf1386326c45b89bd183e0e54032810900161e5c012864d0022153c1e2801b018e1a543bf805f02fa5594015805321fe27fc243892b0db200cc240402b800a006c8a380c68037001400480dd0032038c6df89bd183e0194012800b0022153c42889c3173a0ec434080b11de6022c36a883d1ede22c4489801b00a601140c780b90301006e00c80e3072a0944005813d01664c5c0758123007235f478896ad0036121c2a185930a52132408b4011808204bc00840258f2e002c37680050012037400c80e31b7e271c4258395015e061401d8e3902660094063802b082a38940d48111098a3412015c815123a293a012c0050012037400c80e31b7e27144b180af030a329471c86ed0076271c42589c3173a26f460f8c95072a0194084800b0d0202c43d186d5107a244c05b8053008a25bc3f48f45062a) (ReplayFast.packedGroup 4 0x1e5c00882f3029a145400a836b072201340bf813112e62e546478beb13aa421c4ff89f316a500560028001037206bc06d8119012a1152008c1290001003e1eb800b800e0014001807704e60d9c2f681c713a621fc039400380020044001800b027a051c0b7800f0fa2184c94c4011800200340054003800a001c1b38003040a002c0ed80e7000201e40068ec90bba30e2005c0050152000400581790aaa051c2ca814d0a2a00bc23081bb0af9002e00280070aaa000c102800106ce002c1b580e70722027c9c7400b81b60002001c0010102008a000c00500320ec409a80a900020814008801506d6000c1398009000e1a042a785e321b204c41c8891b2d36002c00b818c80170024003969b0d02107c52d883d0fda274c4ec8481122224646d188cf07ea075406f88691c3e02fc0f781888007001c00280a9026a00541b5891b2d36004400180190b2a001409a806b05e6002c00d86391ca5002e002800705e604d40e3800b13a618b46d195b48037001c00485e90bce120441e86371ca5005600280110006000400c8135002a16540e5816b016606c40df9317032607849c28d7d004d00561288014802f31340034015800a001c13985e30a9e02a4340828d09be005c00a906f27221d0439f891903da274c70181c88023001c00280030c9a)) (q (ReplayFast.packedGroup 3 0x4c002800b001e189c1b381490519003600080110016001400b800d04e6025c00d836b1a9e06ba00dc003002a001405484911e350066139870f13a621fc8a7828c802f004400280010ae50056008800505e5004e00880f3000d0046094800a801f002c0028455035d002e00080050271000e000800505d1000600380050006002c00084df04e6178c3fa8fd913a500060028003000205348a3807706d60a3426f800f000a001c00480a90006053403b864d0e7e09cc00585e30f2e08141c8804d20de1b8c49d80131936284a007c005013605b40ad80aa8017001400380090006002c26f828d001e081432680a904e6) (q (ReplayFast.packedGroup 1 0x3400c800d0002002c00b40018022001400080070012005400180a9012e0dac18595e71e06267c4d0841d083e0fcc1fa8863086248da005c003000e) (ReplayFast.packedGroup 0 0x13000e000c00a80050152))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472338 : (runProg 6 (evenMask 217) (s2472338,get4 s2472338 0) p2472338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h63 h64 h91 h100 h105 h107 h114 h122 h125 h127 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472338 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3199,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3917,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2356⟩,⟨⟨(R u7 Z285 7),Z3433,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4000,Z1004,Z1004⟩,(R (R Z1743 u100 100) u114 114),(R u57 Z2490 57)⟩,⟨⟨Z473,Z3621,Z473,Z473⟩,⟨Z1170,(R Z4108 u100 100),Z1170,Z1170⟩,Z1958,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3792,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u91 Z1374 91) u123 123),(R Z2169 u122 122),Z2835⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3935,Z873,Z873⟩,(R u63 Z1549 63),Z2376⟩,⟨⟨Z315,Z3475,Z315,Z315⟩,⟨(R Z1051 u69 69),(R Z4020 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1812,Z2547⟩,⟨⟨Z539,Z3661,Z539,Z539⟩,⟨(R u57 Z1234 57),Z4136,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2000 71),Z2753⟩,⟨⟨Z686,Z3827,Z686,Z686⟩,(R u91 Z1409 91),Z2261,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z929 91),Z3958,(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R u32 Z1612 32) u64 64),Z2412⟩,⟨⟨(R u1 Z386 1),Z3521,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),(R Z4041 u114 114),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1883,Z2624⟩,⟨⟨Z578,Z3733,Z578,Z578⟩,⟨Z1275,Z4155,Z1275,Z1275⟩,Z2040,Z2771⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R Z2302 u61 61),Z2909⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3382,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z976 u52 52),Z3976,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1693,Z2462⟩,⟨⟨Z437,Z3589,Z437,Z437⟩,⟨(R u7 Z1127 7),Z4061,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1920 6),Z2691⟩,⟨⟨Z616,Z3761,Z616,Z616⟩,(R Z1319 u122 122),Z2126,Z2807⟩,⟨⟨(R Z786 u96 96),Z3897,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1485 32),Z2334,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3206 u122 122) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z840,Z3923,Z840,Z840⟩,Z1526,Z2360⟩,⟨⟨(R u7 Z296 7),Z3439,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4004,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,(R u57 Z2499 57)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3635,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨(R u32 Z1178 32),Z4114,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1971 7),Z2732⟩,⟨⟨Z656,Z3806,Z656,Z656⟩,(R u32 Z1388 32),(R u107 Z2214 107),Z2844⟩⟩,⟨⟨⟨Z35,(R (R Z3313 u96 96) u127 127),Z35,Z35⟩,⟨(R Z895 u114 114),Z3942,(R Z895 u114 114),(R Z895 u114 114)⟩,(R (R Z1584 u96 96) u127 127),Z2380⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3495,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),(R Z4025 u114 114),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3689,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1249 121),Z4141,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2005,Z2757⟩,⟨⟨(R u7 Z695 7),Z3831,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,(R Z2275 u100 100),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3964,Z937,Z937⟩,(R u1 Z1647 1),(R u107 Z2421 107)⟩,⟨⟨(R u65 Z402 65),Z3546,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z4045,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1890,Z2632⟩,⟨⟨Z587,Z3741,Z587,Z587⟩,⟨(R Z1291 u58 58),Z4160,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z2060 u100 100),Z2782⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,Z2317,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3388,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z3982,Z982,Z982⟩,Z1698,Z2471⟩,⟨⟨Z446,Z3595,Z446,Z446⟩,⟨(R u71 Z1142 71),Z4082,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1925 6),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z625,Z3773,Z625,Z625⟩,(R u91 Z1351 91),(R (R Z2141 u44 44) u58 58),Z2812⟩,⟨⟨(R u1 Z795 1),Z3901,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,Z2339,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z3231 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3927,Z854,Z854⟩,(R Z1531 u96 96),Z2365⟩,⟨⟨(R u71 Z303 71),Z3446,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4008,Z1034,Z1034⟩,(R u107 Z1783 107),(R u57 Z2506 57)⟩,⟨⟨(R u107 Z507 107),Z3645,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1196,Z4118,Z1196,Z1196⟩,(R u7 Z1977 7),Z2739⟩,⟨⟨(R u70 Z668 70),Z3813,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1392 32),(R (R u107 Z2221 107) u123 123),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3318,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3946,Z902,Z902⟩,(R u32 Z1592 32),Z2386⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3505,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z4029,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1863,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z557,Z3701,Z557,Z557⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4145,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z2019,Z2761⟩,⟨⟨(R u7 Z703 7),Z3837,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,Z2281,Z2897⟩⟩,⟨⟨⟨Z163,Z3352,Z163,Z163⟩,⟨Z951,Z3968,Z951,Z951⟩,Z1661,Z2439⟩,⟨⟨Z421,Z3560,Z421,Z421⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,(R Z1901 u69 69),(R Z2641 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3749,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),(R u57 Z2072 57),Z2793⟩,⟨⟨Z746,Z3875,Z746,Z746⟩,(R Z1477 u125 125),(R Z2326 u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3413,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z3988,Z992,Z992⟩,Z1705,Z2478⟩,⟨⟨Z457,Z3613,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4086,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1941 70),Z2704⟩,⟨⟨(R Z631 u69 69),Z3780,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1359 91),Z2156,(R u63 Z2817 63)⟩,⟨⟨(R u1 Z804 1),Z3905,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1494 32),Z2343,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3931,Z863,Z863⟩,(R u32 Z1537 32),Z2369⟩,⟨⟨(R u71 Z311 71),Z3458,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4012,Z1041,Z1041⟩,(R Z1795 u100 100),(R u121 Z2529 121)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3654,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨Z1216,Z4132,Z1216,Z1216⟩,(R u71 Z1993 71),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1399 u27 27),(R u107 Z2253 107),Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3322,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z924 u27 27),Z3952,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u32 Z1608 32),(R u63 Z2398 63)⟩,⟨⟨(R u1 Z376 1),Z3514,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),(R Z4036 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1875 u5 5),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z574,Z3710,Z574,Z574⟩,⟨Z1269,(R Z4150 u114 114),Z1269,Z1269⟩,Z2028,Z2766⟩,⟨⟨(R u71 Z717 71),Z3854,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u61 61),(R Z2297 u61 61),Z2905⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,Z3972,Z963,Z963⟩,(R u65 Z1679 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z428,Z3568,Z428,Z428⟩,⟨(R u7 Z1120 7),Z4057,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1912 6),(R Z2646 u123 123)⟩,⟨⟨Z609,Z3757,Z609,Z609⟩,Z1307,(R Z2086 u43 43),(R Z2802 u114 114)⟩,⟨⟨(R u32 Z755 32),Z3879,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1481,Z2330,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3424,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3994,Z1000,Z1000⟩,Z1716,Z2485⟩,⟨⟨Z466,Z3617,Z466,Z466⟩,⟨(R u71 Z1156 71),(R Z4104 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1949 70),Z2713⟩,⟨⟨(R u6 Z641 6),Z3786,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u91 Z1370 91) u123 123),(R Z2165 u105 105),(R u63 Z2823 63)⟩,⟨⟨Z814,Z3911,Z814,Z814⟩,Z1500,Z2351,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3200,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z3918,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,Z2357⟩,⟨⟨(R u7 Z286 7),Z3434,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,(R Z4001 u114 114),Z1013,Z1013⟩,(R Z1744 u114 114),(R u57 Z2493 57)⟩,⟨⟨Z474,Z3629,Z474,Z474⟩,⟨(R u32 Z1172 32),(R Z4109 u100 100),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1965 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3801,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u107 Z2201 107),Z2836⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3304,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3936,Z876,Z876⟩,(R u63 Z1550 63),Z2377⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3477,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z4021,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2548⟩,⟨⟨Z548,Z3663,Z548,Z548⟩,⟨(R u57 Z1235 57),Z4137,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2002 71),Z2754⟩,⟨⟨(R u7 Z688 7),Z3828,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1410 91),Z2262,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3331,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3961,Z931,Z931⟩,(R (R u32 Z1613 32) u64 64),(R u107 Z2413 107)⟩,⟨⟨Z391,Z3522,Z391,Z391⟩,⟨(R u70 Z1095 70),Z4042,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1884,Z2626⟩,⟨⟨Z579,Z3735,Z579,Z579⟩,⟨Z1277,Z4156,Z1277,Z1277⟩,Z2045,Z2776⟩,⟨⟨(R u71 Z727 71),Z3862,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,Z2304,Z2910⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3384,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z977 u52 52),Z3979,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1694,Z2464⟩,⟨⟨Z440,Z3591,Z440,Z440⟩,⟨(R u7 Z1129 7),(R Z4078 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1921 6),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨Z618,Z3762,Z618,Z618⟩,(R Z1320 u122 122),Z2135,(R u63 Z2808 63)⟩,⟨⟨(R Z789 u96 96),Z3898,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1486,Z2335,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3207 u122 122) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3924,Z845,Z845⟩,(R Z1528 u96 96),Z2361⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3441,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z4005,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1752,(R u57 Z2502 57)⟩,⟨⟨(R u91 Z503 91),Z3641,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u32 Z1181 32),Z4115,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1973 7),Z2733⟩,⟨⟨(R u70 Z661 70),Z3809,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3314 u96 96) u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z896 u114 114),Z3943,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u32 Z1588 32),Z2381⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3498,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),Z4026,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z553 u44 44),Z3690,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1251 121),Z4142,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2011,Z2758⟩,⟨⟨(R u7 Z697 7),Z3832,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2276,Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3339,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z939 91),(R Z3965 u114 114),(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1650 1),(R Z2432 u127 127)⟩,⟨⟨(R u65 Z405 65),Z3550,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z4046,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1892,Z2633⟩,⟨⟨Z590,Z3742,Z590,Z590⟩,⟨(R Z1292 u58 58),Z4162,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z2062 u100 100),Z2783⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,Z1468,(R (R Z2323 u105 105) u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3390,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z3983,Z986,Z986⟩,Z1699,Z2472⟩,⟨⟨Z450,Z3596,Z450,Z450⟩,⟨(R u71 Z1144 71),(R Z4083 u114 114),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1935 70),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R Z627 u69 69),Z3775,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1353 91),(R Z2142 u58 58),Z2813⟩,⟨⟨(R u1 Z798 1),Z3902,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,Z2340,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3928,Z856,Z856⟩,(R Z1533 u96 96),Z2366⟩,⟨⟨(R u71 Z308 71),Z3452,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z4009,Z1035,Z1035⟩,Z1784,Z2511⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3651,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨Z1202,Z4119,Z1202,Z1202⟩,(R u7 Z1978 7),Z2742⟩,⟨⟨(R u70 Z670 70),Z3816,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1393 32),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3319,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3947,Z905,Z905⟩,(R u32 Z1593 32),(R u63 Z2390 63)⟩,⟨⟨Z368,Z3509,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4030,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1866,Z2594⟩,⟨⟨Z562,Z3703,Z562,Z562⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4147 u114 114),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z2022,Z2762⟩,⟨⟨(R u7 Z704 7),Z3839,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1430,Z2283,Z2900⟩⟩,⟨⟨⟨Z164,Z3353,Z164,Z164⟩,⟨Z952,Z3969,Z952,Z952⟩,(R u65 Z1670 65),Z2444⟩,⟨⟨Z422,Z3563,Z422,Z422⟩,⟨(R u7 Z1113 7),Z4054,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1902 u69 69),(R Z2642 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3753,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1296,(R u57 Z2074 57),Z2794⟩,⟨⟨(R u32 Z749 32),Z3876,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),Z3052⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3415,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z993,(R Z3991 u100 100),Z993,Z993⟩,Z1707,Z2482⟩,⟨⟨Z459,Z3614,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1944 70),Z2706⟩,⟨⟨Z633,Z3782,Z633,Z633⟩,(R u91 Z1360 91),Z2158,Z2818⟩,⟨⟨(R u1 Z806 1),Z3906,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1496 32),Z2345,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3932,Z866,Z866⟩,(R u63 (R u32 Z1538 32) 63),Z2371⟩,⟨⟨(R u71 Z312 71),Z3469,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4015,Z1043,Z1043⟩,Z1800,(R u121 Z2531 121)⟩,⟨⟨Z527,Z3656,Z527,Z527⟩,⟨(R u57 Z1223 57),(R Z4133 u114 114),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1994 71),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3824,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1403 91),(R u107 Z2255 107),Z2863⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨Z925,(R Z3955 u100 100),Z925,Z925⟩,(R (R u32 Z1609 32) u64 64),(R Z2404 u43 43)⟩,⟨⟨(R u1 Z377 1),Z3515,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1086 70),Z4037,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1876 u5 5),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z575,Z3712,Z575,Z575⟩,⟨Z1271,(R Z4151 u114 114),Z1271,Z1271⟩,Z2033,Z2767⟩,⟨⟨(R u71 Z720 71),Z3858,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1452 u61 61),(R Z2299 u61 61),Z2906⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u52 52),Z3973,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1682 65),(R Z2459 u64 64)⟩,⟨⟨Z431,Z3569,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4058,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1914 6),Z2678⟩,⟨⟨Z610,Z3758,Z610,Z610⟩,Z1312,Z2117,(R Z2804 u114 114)⟩,⟨⟨(R u32 Z758 32),Z3881,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1482 32),Z2331,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3425,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3997,Z1001,Z1001⟩,Z1718,Z2486⟩,⟨⟨Z468,Z3618,Z468,Z468⟩,⟨Z1158,(R Z4105 u100 100),Z1158,Z1158⟩,(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3787,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2166 u105 105) u122 122),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z821 65),Z3912,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1506,Z2353,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3204,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z834 65),Z3921,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2358⟩,⟨⟨(R u7 Z287 7),Z3436,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,(R Z4002 u114 114),Z1019,Z1019⟩,(R (R Z1745 u100 100) u114 114),(R u57 Z2496 57)⟩,⟨⟨(R (R Z498 u27 27) u43 43),Z3632,(R (R Z498 u27 27) u43 43),(R (R Z498 u27 27) u43 43)⟩,⟨(R u32 Z1174 32),(R Z4110 u100 100),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1967 7),Z2729⟩,⟨⟨(R u6 Z651 6),Z3803,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1386 32),(R u107 Z2203 107),Z2838⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3307,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3940,Z882,Z882⟩,(R u91 Z1571 91),Z2378⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3488,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4023,Z1057,Z1057⟩,(R Z1821 u44 44),Z2551⟩,⟨⟨(R Z550 u44 44),Z3668,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1237 u27 27),Z4138,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u71 Z2003 71),Z2755⟩,⟨⟨(R u7 Z691 7),Z3829,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1411 91),Z2265,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3333,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z933 91),Z3962,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1640,(R u107 Z2415 107)⟩,⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4043,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1886,Z2627⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,⟨Z1283,Z4158,Z1283,Z1283⟩,Z2051,Z2777⟩,⟨⟨(R u71 Z729 71),Z3863,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,Z2306,Z2911⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3385,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3980,Z978,Z978⟩,Z1695,Z2466⟩,⟨⟨Z442,Z3593,Z442,Z442⟩,⟨(R u7 Z1130 7),Z4079,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1923 6),(R Z2695 u114 114)⟩,⟨⟨Z619,Z3763,Z619,Z619⟩,(R Z1321 u122 122),(R (R Z2138 u44 44) u58 58),Z2809⟩,⟨⟨(R Z790 u96 96),Z3899,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1487,Z2336,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3209 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,(R Z3925 u114 114),Z847,Z847⟩,(R Z1529 u96 96),Z2362⟩,⟨⟨(R u71 Z301 71),Z3443,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z4006,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1768 u43 43),(R u57 Z2503 57)⟩,⟨⟨(R u107 Z504 107),Z3642,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1186,(R Z4116 u114 114),Z1186,Z1186⟩,(R u7 Z1974 7),Z2736⟩,⟨⟨(R u70 Z664 70),Z3810,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3315 u96 96) u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z897 u114 114),Z3944,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u32 Z1589 32),Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3500,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z4027,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1852,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z554,Z3696,Z554,Z554⟩,⟨(R u121 Z1252 121),Z4143,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2016,Z2759⟩,⟨⟨(R u7 Z700 7),Z3833,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2278,Z2894⟩⟩,⟨⟨⟨Z161,Z3341,Z161,Z161⟩,⟨(R u91 Z942 91),(R Z3966 u114 114),(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1653 1),Z2435⟩,⟨⟨(R u65 Z411 65),Z3555,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1895,Z2636⟩,⟨⟨Z596,Z3743,Z596,Z596⟩,⟨(R Z1293 u58 58),Z4163,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z2063 u100 100),Z2787⟩,⟨⟨Z739,Z3873,Z739,Z739⟩,Z1471,(R Z2324 u105 105),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3410,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z987,Z3984,Z987,Z987⟩,Z1701,Z2473⟩,⟨⟨Z451,Z3598,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1938 70),Z2700⟩,⟨⟨(R Z628 u69 69),Z3776,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1354 91),(R (R Z2143 u44 44) u58 58),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z800 1),Z3903,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1492 32),Z2341,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3929,Z858,Z858⟩,Z1534,Z2367⟩,⟨⟨(R u71 Z309 71),Z3454,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4010,Z1037,Z1037⟩,(R u107 Z1786 107),(R u121 Z2525 121)⟩,⟨⟨(R u107 Z513 107),Z3652,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R Z1210 u96 96),Z4120,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z1988 71),Z2745⟩,⟨⟨(R u70 Z673 70),Z3817,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1394 32),(R u107 Z2250 107),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3320,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z3948,Z911,Z911⟩,(R u32 Z1595 32),(R u63 Z2392 63)⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4032,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1869,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z565,Z3707,Z565,Z565⟩,⟨(R u121 Z1260 121),(R Z4148 u114 114),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2023,Z2764⟩,⟨⟨(R u7 Z706 7),Z3840,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1439,Z2287,Z2902⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3372,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z956,Z3970,Z956,Z956⟩,(R u65 Z1673 65),Z2450⟩,⟨⟨Z424,Z3564,Z424,Z424⟩,⟨(R u7 Z1116 7),Z4055,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1905,(R Z2644 u123 123)⟩,⟨⟨(R Z604 u5 5),Z3754,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1300,(R u57 Z2081 57),(R Z2800 u114 114)⟩,⟨⟨(R u32 Z751 32),Z3877,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1479 u125 125),(R (R Z2328 u105 105) u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3417,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,(R Z3992 u100 100),Z995,Z995⟩,Z1710,Z2483⟩,⟨⟨Z460,Z3615,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1946 70),Z2707⟩,⟨⟨(R u6 Z635 6),Z3783,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1362 91),Z2161,(R u63 Z2820 63)⟩,⟨⟨(R u1 Z809 1),Z3907,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1497 32),Z2346,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3933,Z868,Z868⟩,(R u63 (R u32 Z1543 32) 63),Z2372⟩,⟨⟨(R u71 Z313 71),Z3470,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4016,Z1045,Z1045⟩,Z1803,(R u121 Z2532 121)⟩,⟨⟨Z533,Z3658,Z533,Z533⟩,⟨(R u57 Z1225 57),Z4134,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1997 71),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3825,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1404 91),(R u107 Z2256 107),Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3325,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z926 91),(R Z3956 u100 100),(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R u32 Z1610 32) u64 64),(R u107 Z2409 107)⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z4039,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1880,(R Z2620 u59 59)⟩,⟨⟨Z576,Z3713,Z576,Z576⟩,⟨Z1272,Z4153,Z1272,Z1272⟩,Z2034,Z2768⟩,⟨⟨(R u71 Z721 71),Z3859,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u61 61),(R Z2300 u61 61),Z2907⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z974 u52 52),Z3974,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u65 Z1685 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z433,Z3570,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4059,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1915 6),Z2680⟩,⟨⟨Z612,Z3759,Z612,Z612⟩,(R Z1317 u122 122),Z2122,(R Z2805 u114 114)⟩,⟨⟨Z761,Z3895,Z761,Z761⟩,(R u32 Z1483 32),Z2332,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3427,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3998,Z1002,Z1002⟩,Z1724,Z2487⟩,⟨⟨Z469,Z3619,Z469,Z469⟩,⟨Z1163,(R (R Z4106 u100 100) u114 114),Z1163,Z1163⟩,(R u70 Z1951 70),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3789,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2167 u105 105) u122 122),Z2829⟩,⟨⟨(R u65 Z824 65),(R Z3915 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2354,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3205 u122 122) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z837 65),Z3922,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,Z2359⟩,⟨⟨(R u7 Z295 7),Z3437,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4003,Z1022,Z1022⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨(R (R Z499 u27 27) u43 43),Z3633,(R (R Z499 u27 27) u43 43),(R (R Z499 u27 27) u43 43)⟩,⟨Z1176,(R Z4111 u100 100),Z1176,Z1176⟩,(R u7 Z1968 7),Z2730⟩,⟨⟨(R u6 Z653 6),Z3805,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1387 32),(R u107 Z2205 107),Z2839⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3312 u96 96) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z894 u114 114),Z3941,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u91 Z1572 91),Z2379⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3491,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z4024,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1823 u44 44) u52 52),Z2560⟩,⟨⟨(R Z551 u44 44),Z3670,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 (R u91 Z1246 91) 121),(R Z4140 u114 114),(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u71 Z2004 71),Z2756⟩,⟨⟨(R u7 Z694 7),Z3830,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2268,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3335,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z935 91),Z3963,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1644 1),(R u107 Z2419 107)⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z4044,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1889,Z2630⟩,⟨⟨Z586,Z3739,Z586,Z586⟩,⟨Z1286,Z4159,Z1286,Z1286⟩,(R Z2059 u100 100),Z2781⟩,⟨⟨(R u71 Z730 71),Z3864,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2311,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3386,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z3981,Z981,Z981⟩,Z1696,Z2467⟩,⟨⟨Z443,Z3594,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4081,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1924 6),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z622,Z3764,Z622,Z622⟩,(R u91 Z1350 91),(R (R Z2140 u44 44) u58 58),(R u63 Z2811 63)⟩,⟨⟨Z792,Z3900,Z792,Z792⟩,Z1488,Z2337,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3210 u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,(R Z3926 u114 114),Z849,Z849⟩,(R Z1530 u96 96),Z2363⟩,⟨⟨(R u71 Z302 71),Z3445,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4007,Z1032,Z1032⟩,(R Z1772 u43 43),(R u57 Z2505 57)⟩,⟨⟨(R u91 Z506 91),Z3644,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1193,Z4117,Z1193,Z1193⟩,(R u7 Z1976 7),Z2738⟩,⟨⟨(R u70 Z667 70),Z3811,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3317,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3945,Z898,Z898⟩,(R u32 Z1590 32),(R u63 Z2385 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3501,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4028,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1860,(R Z2566 u58 58)⟩,⟨⟨Z556,Z3699,Z556,Z556⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4144,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z2017,Z2760⟩,⟨⟨(R u7 Z701 7),Z3835,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1427 u96 96),Z2280,Z2896⟩⟩,⟨⟨⟨Z162,Z3351,Z162,Z162⟩,⟨Z947,Z3967,Z947,Z947⟩,(R u1 Z1655 1),Z2437⟩,⟨⟨(R Z417 u105 105),Z3557,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1105,(R Z4051 u100 100),Z1105,Z1105⟩,(R Z1900 u69 69),Z2639⟩,⟨⟨Z599,Z3746,Z599,Z599⟩,⟨(R Z1294 u58 58),Z4165,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u57 Z2070 57),Z2788⟩,⟨⟨(R u32 Z745 32),Z3874,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1476 u125 125),(R (R Z2325 u105 105) u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3412,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z3987,Z990,Z990⟩,Z1704,Z2477⟩,⟨⟨Z453,Z3602,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1940 70),Z2703⟩,⟨⟨(R Z630 u69 69),Z3778,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1356 91),Z2154,(R u63 Z2815 63)⟩,⟨⟨(R u1 Z802 1),Z3904,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1493 32),Z2342,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3930,Z860,Z860⟩,(R u32 Z1536 32),Z2368⟩,⟨⟨(R u71 Z310 71),Z3456,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4011,Z1039,Z1039⟩,(R u107 Z1789 107),(R u121 Z2528 121)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3653,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨(R Z1213 u96 96),Z4121,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z1991 71),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3818,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,(R u107 Z2252 107),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3321,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z919 u27 27),Z3951,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u32 Z1601 32),(R u63 Z2396 63)⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z4034,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1874 u5 5),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z569,Z3708,Z569,Z569⟩,⟨(R u121 Z1261 121),(R Z4149 u114 114),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2025,Z2765⟩,⟨⟨(R u71 Z714 71),Z3841,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1450 u61 61),Z2289,Z2903⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3373,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z957,Z3971,Z957,Z957⟩,(R u65 Z1676 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z425,Z3566,Z425,Z425⟩,⟨(R u7 Z1118 7),(R Z4056 u114 114),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1909 6),(R Z2645 u123 123)⟩,⟨⟨(R Z606 u5 5),Z3756,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1301,(R u57 Z2083 57),(R Z2801 u114 114)⟩,⟨⟨Z752,Z3878,Z752,Z752⟩,(R Z1480 u125 125),Z2329,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3422,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z3993,Z998,Z998⟩,Z1715,Z2484⟩,⟨⟨Z463,Z3616,Z463,Z463⟩,⟨(R u71 Z1155 71),(R Z4102 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1947 70),Z2712⟩,⟨⟨(R u6 Z638 6),Z3784,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1365 91),(R (R Z2164 u105 105) u122 122),(R u63 Z2821 63)⟩,⟨⟨(R u1 Z811 1),Z3908,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2348,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3301,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3934,Z872,Z872⟩,(R u63 (R u32 Z1544 32) 63),Z2374⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3472,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4018,Z1048,Z1048⟩,Z1806,(R Z2537 u114 114)⟩,⟨⟨Z538,Z3660,Z538,Z538⟩,⟨(R u57 Z1226 57),Z4135,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1999 71),(R Z2752 u125 125)⟩,⟨⟨Z682,Z3826,Z682,Z682⟩,(R u91 Z1405 91),(R u107 Z2259 107),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3327,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3957,Z928,Z928⟩,(R (R u32 Z1611 32) u64 64),Z2410⟩,⟨⟨(R u1 Z385 1),Z3519,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z4040,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1881,Z2623⟩,⟨⟨Z577,Z3715,Z577,Z577⟩,⟨Z1274,Z4154,Z1274,Z1274⟩,Z2035,Z2770⟩,⟨⟨(R u71 Z723 71),Z3860,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u61 61),(R Z2301 u61 61),Z2908⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3380,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z975 u52 52),Z3975,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1687 u105 105),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z434,Z3581,Z434,Z434⟩,⟨(R u7 Z1126 7),Z4060,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1918 6),Z2682⟩,⟨⟨Z613,Z3760,Z613,Z613⟩,(R Z1318 u122 122),Z2124,Z2806⟩,⟨⟨Z778,Z3896,Z778,Z778⟩,(R u32 Z1484 32),Z2333,Z3095⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3432,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3999,Z1003,Z1003⟩,(R (R Z1742 u100 100) u114 114),Z2488⟩,⟨⟨Z472,Z3620,Z472,Z472⟩,⟨(R u32 Z1168 32),(R Z4107 u100 100),(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1952,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3791,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2168 u105 105) u122 122),Z2833⟩,⟨⟨(R u65 Z828 65),(R Z3916 u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,Z2355,Z3198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472338 ok2472338)
