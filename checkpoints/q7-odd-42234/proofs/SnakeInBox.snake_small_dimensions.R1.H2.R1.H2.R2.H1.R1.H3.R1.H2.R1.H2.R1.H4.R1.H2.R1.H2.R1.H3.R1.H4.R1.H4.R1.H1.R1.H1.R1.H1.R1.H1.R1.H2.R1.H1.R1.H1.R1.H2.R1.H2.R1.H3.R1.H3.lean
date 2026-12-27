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
private def s2472487 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (lf 128104447402121) (lf 14832738507) (lf 7449927727)) (node (node (lf 1695889) (lf 1187847) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 52233044189211) (lf 140754468700348)) (node (node (lf 50031738707987) (lf 10201284632) (lf 50031738707987) (lf 50031738707987)) (lf 16711622809) (lf 6778806339) (lf 3244315)) (node (node (lf 2885984291) (lf 16912449626) (lf 2885984291) (lf 2885984291)) (lf 4228259873) (lf 61030076604459) (lf 3342663))) (node (node (node (lf 1122437) (lf 3506553) (lf 1122437) (lf 1122437)) (lf 102816082649251) (lf 7449731143) (lf 62129856946225)) (node (node (lf 1712273) (lf 1106010) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 68725987057749) (lf 141304157569248)) (node (node (lf 6241624093) (lf 128654135607336) (lf 6241624093) (lf 6241624093)) (lf 104466222637226) (lf 13134568224772871192612) (lf 3227943)) (node (node (lf 55528894275619) (lf 131957099724906) (lf 55528894275619) (lf 55528894275619)) (lf 46734412128323) (lf 59930565189709) (lf 3473749))) (node (node (node (lf 79791760605864921497911300) (lf 139269) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 53331750395977) (lf 9445818464106941382832)) (node (node (lf 83417800140907063963435012) (lf 10201735192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464596172608667668) (lf 1826911) (lf 3547567)) (node (node (lf 6375612447) (lf 12482936890) (lf 6375612447) (lf 6375612447)) (lf 4094074909) (lf 131407277777063) (lf 3309873)) (node (lf 125906229502117) (lf 15503843527) (lf 139104396091627) (lf 3408225))) (node (node (node (lf 1286277) (lf 737285) (lf 1286277) (lf 1286277)) (lf 4228243499) (lf 186922681532436) (lf 140754200232120)) (node (node (lf 31338296188949) (lf 15302008932) (lf 31338296188949) (lf 31338296188949)) (lf 1515577) (lf 1585320401457348640) (lf 3326223)) (node (node (lf 1318945) (lf 16643981384) (lf 1318945) (lf 1318945)) (lf 1135011022027194524) (lf 136904835899561) (lf 3277117)) (node (lf 127005338427555) (lf 12175328513094859710530) (lf 9298240007368015970476) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 15906513101) (lf 132507192090799)) (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 3288703017) (lf 1558297154224209946) (lf 901214)) (node (node (lf 102815008792731) (lf 128653061865496) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 6913024035) (lf 3490077)) (node (node (lf 3422871587) (lf 131956428636256) (lf 3422871587) (lf 3422871587)) (lf 1441185969646010400) (lf 13355938164155175485482) (lf 3490121))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (lf 837765199746654370) (lf 14966989007) (lf 13577312605488510795824)) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (lf 31339638579237) (lf 68725718556749) (lf 3195139)) (node (node (lf 12684861595) (lf 102266661453876) (lf 12684861595) (lf 12684861595)) (lf 104466155389082) (lf 129757943210148) (lf 3408169)) (node (node (lf 55528894341157) (lf 138554572243056) (lf 55528894341157) (lf 55528894341157)) (lf 55530505183301) (lf 68727060930661) (lf 3391835))) (node (node (node (lf 368657) (lf 10200743941) (lf 368657) (lf 368657)) (lf 15906218155) (lf 101553310987325458780586000) (lf 2039929)) (node (node (lf 85772108734596) (lf 12080783412) (lf 85772108734596) (lf 85772108734596)) (lf 101167217803412) (lf 6510338079) (lf 3227913)) (node (node (lf 4228112407) (lf 126456320278586) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 130857454854310) (lf 3375413)) (node (lf 8412526040113757855876) (lf 44535120437257) (lf 130307900350669) (lf 3514795))) (node (node (node (lf 1679517) (lf 15301640197) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 1777863) (lf 68726792364093)) (node (node (lf 10330428900450345598984) (lf 15704662122) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638497305) (lf 123710025212113) (lf 3277077)) (node (node (lf 2214830105) (lf 15301640276) (lf 2214830105) (lf 2214830105)) (lf 516155) (lf 1080992019110461608) (lf 3440961)) (node (lf 1384489) (lf 1679437) (lf 7584211051) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 1695823) (lf 131407411994799)) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 68725987057755) (lf 7382745150)) (node (node (lf 1946378261) (lf 98967321215016) (lf 1946378261) (lf 1946378261)) (lf 34638576050203) (lf 1876069) (lf 3277089)) (node (node (lf 87650737709102135901454371) (lf 128658162139236) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4765294659) (lf 129758144315562) (lf 3293515))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (lf 3020251173) (lf 14966972615) (lf 141303419363561)) (node (node (lf 15944596496403) (lf 15704580202) (lf 15944596496403) (lf 15944596496403)) (lf 29140480991253) (lf 105181121517887267174711324) (lf 3260675)) (node (node (lf 14832378013) (lf 123157382692916) (lf 14832378013) (lf 14832378013)) (lf 4094124061) (lf 1892455) (lf 3522857)) (node (lf 88255274414894044227608580) (lf 97926681079912863791333380) (lf 68727060930605) (lf 3195229))) (node (node (node (lf 630789) (lf 12080021509) (lf 630789) (lf 630789)) (lf 12684992677) (lf 132506252353743) (lf 25233924152)) (node (node (lf 1252017190627065862) (lf 1187912) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12819308695) (lf 15101321423) (lf 3260685)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 132506789404901) (lf 3506485)) (node (lf 10846892702916925472774) (lf 1477224663142154248) (lf 139104396091621) (lf 3391845))) (node (node (node (lf 385041) (lf 15704342533) (lf 385041) (lf 385041)) (lf 16040468655) (lf 1826967) (lf 1711436585126035516)) (node (node (lf 7969714099905612644488) (lf 16644186232) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639529) (lf 9445746397716005191888) (lf 3277079)) (node (node (lf 87046200935750735069642768) (lf 16643981396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228341791) (lf 1925227) (lf 3547567)) (node (lf 89462576903014139050622984) (lf 7315497035) (lf 62129856897071) (lf 3309933)))) (node (node (node (node (lf 73733) (lf 3408249) (lf 73733) (lf 73733)) (lf 10994520702001000833058) (lf 5302214727) (lf 1080995317645164718)) (node (node (lf 663569) (lf 1105992) (lf 663569) (lf 663569)) (lf 1080961228892078224) (lf 51133398294557) (lf 141304224686305)) (node (node (lf 4093911069) (lf 11275026472) (lf 4093911069) (lf 4093911069)) (lf 11584834534455803985946) (lf 59930162274341) (lf 3227941)) (node (node (lf 93469629776035) (lf 128658296356966) (lf 93469629776035) (lf 93469629776035)) (lf 11880144576919061954627) (lf 68727060930667) (lf 3342673))) (node (node (node (lf 1630343) (lf 57349) (lf 1630343) (lf 1630343)) (lf 4094042157) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 29139004497941) (lf 16644104312) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608782372) (lf 138553499295948) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 131953475846196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 1612349146651181094) (lf 3260715)) (node (lf 125905692565667) (lf 56629748359235) (lf 110016824881924623630434348) (lf 3277151))) (node (node (node (lf 9887797121271134814212) (lf 589829) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 1080987069898653840) (lf 141303956054201)) (node (node (lf 1302679) (lf 1187930) (lf 1302679) (lf 1302679)) (lf 12752191638) (lf 53332690051105) (lf 3211535)) (node (node (lf 14966579355) (lf 15301640264) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 132506789404841) (lf 3440955)) (node (lf 127004935774371) (lf 58829174300739) (lf 139104396091565) (lf 3539301))) (node (node (node (lf 647215) (lf 16643981317) (lf 647215) (lf 647215)) (lf 12819226791) (lf 15101272217) (lf 141304224522429)) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (lf 12416622745) (lf 9445746397715736690848) (lf 3490073)) (node (node (lf 725166411895472272) (lf 15435874394) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228358201) (lf 59930565173323) (lf 3227973)) (node (lf 10920724719606218145800) (lf 6241755205) (lf 61030076833871) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (lf 101716705222821) (lf 15906480331) (lf 110620845065368920025317422)) (node (node (lf 1302663) (lf 1105937) (lf 1302663) (lf 1302663)) (lf 3288719401) (lf 1558297154291458122) (lf 139104060407996)) (node (node (lf 10404224882845128286226) (lf 123155503644696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973658265) (lf 6778806307) (lf 3277083)) (node (node (lf 3422855203) (lf 125359358771296) (lf 3422855203) (lf 3422855203)) (lf 4094042145) (lf 13355938164705535475786) (lf 3408201))) (node (node (node (lf 1220741) (lf 3539321) (lf 1220741) (lf 1220741)) (lf 129204361715875) (lf 7449862223) (lf 62129856716849)) (node (node (lf 1543675923) (lf 15033171975) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 53332555767837) (lf 141303889133792)) (node (node (lf 85837127663781805736280084) (lf 131952670539816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104466222637210) (lf 1603340847750348836) (lf 3260711)) (node (node (lf 29140078370853) (lf 136355146301546) (lf 29140078370853) (lf 29140078370853)) (lf 55530505150531) (lf 59930565189677) (lf 3490133))) (node (node (node (lf 684626317392527492) (lf 1187845) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686315) (lf 62127843418185) (lf 9445818463007429755056)) (node (node (lf 83418980732527781374738436) (lf 11274616849) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996881045) (lf 6510338139) (lf 3383707)) (node (node (lf 2080595991) (lf 12482986042) (lf 2080595991) (lf 2080595991)) (lf 8389107765) (lf 128108608413863) (lf 3195187)) (node (lf 6641602578041397330052) (lf 126457663250566) (lf 132507057873101) (lf 3440993))) (node (node (node (lf 1417349) (lf 1089626) (lf 1417349) (lf 1417349)) (lf 7449468971) (lf 1531274456545656852) (lf 136904768684216)) (node (node (lf 84626873552489231146975240) (lf 15435874321) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3825639465) (lf 1585320401457250336) (lf 3178773)) (node (node (lf 2214846489) (lf 16912449608) (lf 2214846489) (lf 2214846489)) (lf 1564735) (lf 136905372803241) (lf 3350935)) (node (lf 15503515811) (lf 129206509478091) (lf 9298226494919463764140) (lf 3506535)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (lf 8560118005452542083208) (lf 14832738501) (lf 132507192058063)) (node (node (lf 1695903) (lf 11274616839) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 1810525) (lf 901182)) (node (node (lf 10604478619) (lf 131951596797976) (lf 10604478619) (lf 10604478619)) (lf 1116994424494424216) (lf 7181459523) (lf 3522845)) (node (node (lf 6644097059) (lf 136354475212896) (lf 6644097059) (lf 6644097059)) (lf 1441185969645944864) (lf 131407546245291) (lf 3539273))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 16040730831) (lf 1657386792661942320)) (node (node (lf 3422740499) (lf 15435874311) (lf 3422740499) (lf 3422740499)) (lf 31339638579221) (lf 68725718556701) (lf 3219847)) (node (node (lf 14832345243) (lf 12080185396) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 127558718357668) (lf 3424553)) (node (node (lf 88253503491431971867082756) (lf 138555109113976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042054213) (lf 62129722662989) (lf 3440987))) (node (node (node (lf 630801) (lf 10201636888) (lf 630801) (lf 630801)) (lf 11879686309) (lf 101553901283135817486237712) (lf 3080313)) (node (node (lf 98966248267908) (lf 12482723857) (lf 98966248267908) (lf 98966248267908)) (lf 103366241058964) (lf 6376087631) (lf 3178765)) (node (node (lf 6375596055) (lf 128655343566906) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 127558852591782) (lf 3391797)) (node (lf 1368103) (lf 1477224663142154308) (lf 130307900350637) (lf 3539297))) (node (node (node (lf 1679533) (lf 15301910628) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 1777815) (lf 208915598770268)) (node (node (lf 10330428900450345582600) (lf 16107044881) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279119913) (lf 141302345490653) (lf 3162391)) (node (node (lf 53328528777241) (lf 15435874388) (lf 53328528777241) (lf 53328528777241)) (lf 516143) (lf 1117020816129425576) (lf 3473729)) (node (lf 26940786663461) (lf 5436448843) (lf 62129856929839) (lf 3441003)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 5436465223) (lf 1080995317913796814)) (node (node (lf 139273) (lf 12482723847) (lf 139273) (lf 139273)) (lf 132503030849709) (lf 53332555816989) (lf 7382745150)) (node (node (lf 4093878299) (lf 102265856147496) (lf 4093878299) (lf 4093878299)) (lf 32439015923739) (lf 59930162520133) (lf 3326241)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (lf 5033730115) (lf 130857655943338) (lf 3342667))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (lf 4094009387) (lf 16040714439) (lf 141303419363537)) (node (node (lf 29138736029715) (lf 16107044871) (lf 29138736029715) (lf 29138736029715)) (lf 31339638464533) (lf 105181121531399715324264476) (lf 3285391)) (node (node (lf 12684861589) (lf 125356405981236) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 61029808365639) (lf 3162411)) (node (lf 99517145063587) (lf 97926681115943859833552900) (lf 68726792429645) (lf 3277149))) (node (node (node (lf 368669) (lf 12080685108) (lf 368669) (lf 368669)) (lf 15906218149) (lf 132506252353741) (lf 25233924152)) (node (node (lf 10671562903) (lf 688145) (lf 10671562903) (lf 10671562903)) (lf 12416508055) (lf 15101321375) (lf 3293453)) (node (node (lf 12819112095) (lf 688200) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 136904835916005) (lf 3522869)) (node (lf 10847144907794593103878) (lf 1477224663142137864) (lf 132507057823949) (lf 3424613))) (node (node (node (lf 647185) (lf 15704563818) (lf 647185) (lf 647185)) (lf 11745452199) (lf 1630359) (lf 1711436585126035516)) (node (node (lf 7969822186296669536392) (lf 16912449553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639513) (lf 8302034753247350751392) (lf 3408153)) (node (node (lf 123705863954589) (lf 16912449620) (lf 123705863954589) (lf 123705863954589)) (lf 12819325103) (lf 61030211084387) (lf 3457347)) (node (lf 10920724719606218145828) (lf 5436448837) (lf 7584211023) (lf 3342701)))) (node (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (lf 10994736874783114616866) (lf 6375989323) (lf 1076488969238724782)) (node (node (lf 1187977) (lf 688135) (lf 1187977) (lf 1187977)) (lf 3959857203) (lf 68725718605901) (lf 141303956250849)) (node (node (lf 6241394717) (lf 123156577386536) (lf 6241394717) (lf 6241394717)) (lf 11584825526706189451290) (lf 1603340847750594628) (lf 3309861)) (node (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 62129722712141) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 1105925) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 53331750412361) (lf 9445818464107210014896)) (node (node (lf 46731190542357) (lf 16912449543) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782356) (lf 123160135041180) (lf 3449251)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 1612345298024710182) (lf 3309867)) (node (lf 125906229436579) (lf 56630151028807) (lf 110016824868412175078228012) (lf 3318163))) (node (node (node (lf 1286289) (lf 1089608) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 51132995510293) (lf 136904835801273)) (node (node (lf 1253401) (lf 15033171985) (lf 1253401) (lf 1253401)) (lf 12349390998) (lf 53332689952801) (lf 3244303)) (node (node (lf 12819095703) (lf 15435874376) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 136904835915945) (lf 3506491)) (node (lf 11745435815) (lf 58829979639883) (lf 139104127590605) (lf 3359079))) (node (node (node (lf 9961593105864873607174) (lf 16644087928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 16711884953) (lf 139104127525053)) (node (node (lf 50029725442067) (lf 102264782405656) (lf 50029725442067) (lf 50029725442067)) (lf 16711622837) (lf 9445746396616225063072) (lf 3522841)) (node (node (lf 1008894837821505680) (lf 15704342618) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228358193) (lf 59930565173291) (lf 3342661)) (node (lf 10920724719606218129416) (lf 7315497029) (lf 7449960527) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 548869) (lf 548869)) (lf 128104447385737) (lf 14027432133) (lf 132507192090855)) (node (node (lf 1433735) (lf 1187975) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 1558297154291458074) (lf 1153060608667254972)) (node (node (lf 10404368998033204142098) (lf 125354526933016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 7181492323) (lf 3391773)) (node (node (lf 6644080675) (lf 126458870415456) (lf 6644080675) (lf 6644080675)) (lf 11806195463340117327904) (lf 13355938164705535475754) (lf 3424585))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (lf 129205167055019) (lf 14027448523) (lf 1657386792662171728)) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (lf 11289668610479358230546) (lf 68725987057741) (lf 3162371)) (node (node (lf 10805813403) (lf 136350717116456) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 130307766132901) (lf 3309863)) (node (node (lf 55528357437477) (lf 138554169589866) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021443) (lf 68726792478797) (lf 3539285))) (node (node (node (lf 756683911430455428) (lf 1089553) (lf 756683911430455428) (lf 756683911430455428)) (lf 11611234469) (lf 62128917192781) (lf 811059)) (node (node (lf 83418980840616371454885892) (lf 11275477032) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366442524836) (lf 53332690034719) (lf 3178761)) (node (node (lf 4228112411) (lf 123157785346106) (lf 4228112411) (lf 4228112411)) (lf 8389107757) (lf 131407143297191) (lf 3227955)) (node (lf 8412490009117514285188) (lf 44535120453701) (lf 132507057873069) (lf 3473761))) (node (node (node (lf 1679493) (lf 15033171973) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 1531274456545656852) (lf 1153058409375531192)) (node (node (lf 10330428900450345598996) (lf 15436226662) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825639449) (lf 1585320401323032608) (lf 3195157)) (node (node (lf 53328528793625) (lf 737364) (lf 53328528793625) (lf 53328528793625)) (lf 4228341807) (lf 1117024664621465828) (lf 3375425)) (node (lf 15503581351) (lf 13826097355) (lf 1957999) (lf 3539303)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (lf 8560118009301034123400) (lf 15906480325) (lf 132507192058031)) (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 7583703085) (lf 53332555817045) (lf 770110)) (node (node (lf 1286173) (lf 136349643374616) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 7181459491) (lf 3178785)) (node (node (lf 3422904355) (lf 138553498501216) (lf 3422904355) (lf 3422904355)) (lf 1441185969377509408) (lf 130857723322570) (lf 3162443))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (lf 1417261) (lf 13893198023) (lf 1657386792527724592)) (node (node (lf 3422773267) (lf 15436144742) (lf 3422773267) (lf 3422773267)) (lf 33538661834789) (lf 105180088500219139439820828) (lf 3227907)) (node (node (lf 10805813397) (lf 12080283700) (lf 10805813397) (lf 10805813397)) (lf 4094124085) (lf 129757741613220) (lf 3457321)) (node (lf 88255274378863047984037892) (lf 55531042086981) (lf 62129722662957) (lf 3490139))) (node (node (node (lf 237573) (lf 11274616837) (lf 237573) (lf 237573)) (lf 12685025453) (lf 101553901350691461298487312) (lf 25233924152)) (node (node (lf 98966516703364) (lf 12483436602) (lf 98966516703364) (lf 98966516703364)) (lf 846777897163456660) (lf 6376087583) (lf 3195149)) (node (node (lf 6375858207) (lf 131953878499386) (lf 6375858207) (lf 6375858207)) (lf 95509714816837451367415836) (lf 1071984270166769830) (lf 3424565)) (node (lf 56627600613411) (lf 12101424440460528091144) (lf 139104127639757) (lf 3309923))) (node (node (node (lf 918828892453732484) (lf 15435874309) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 14967054487) (lf 208915598770236)) (node (node (lf 119307280490633) (lf 16107315312) (lf 119307280490633) (lf 119307280490633)) (lf 66524279119897) (lf 123709890961617) (lf 3211543)) (node (node (lf 6509830173) (lf 15704342612) (lf 6509830173) (lf 6509830173)) (lf 516127) (lf 1117024664621465768) (lf 3506497)) (node (lf 31339370061863) (lf 5167996997) (lf 7584211047) (lf 3457387)))) (node (node (node (node (lf 10872733828) (lf 3252619) (lf 10872733828) (lf 10872733828)) (lf 58827831894059) (lf 6376005711) (lf 1080995317913796782)) (node (node (lf 270353) (lf 12483354682) (lf 270353) (lf 270353)) (lf 797232803100295312) (lf 51133398294605) (lf 141304224751857)) (node (node (lf 6241361947) (lf 11274879016) (lf 6241361947) (lf 6241361947)) (lf 11584834534455804051498) (lf 59930162520101) (lf 3359011)) (node (node (lf 11476967587) (lf 136354743648356) (lf 11476967587) (lf 11476967587)) (lf 6644342851) (lf 1941613) (lf 3178833))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (lf 7315234859) (lf 16040845519) (lf 141303419347177)) (node (node (lf 46730922074131) (lf 16107233392) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 139103322218701) (lf 3293443)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 61029808136231) (lf 3195179)) (node (lf 125905424130211) (lf 13691822212) (lf 68726792429613) (lf 3342685))) (node (node (node (lf 630813) (lf 12482723845) (lf 630813) (lf 630813)) (lf 15906349229) (lf 1008921229322190992) (lf 141303956185305)) (node (node (lf 10671562903) (lf 1187924) (lf 10671562903) (lf 10671562903)) (lf 12819161239) (lf 1843297) (lf 3326221)) (node (node (lf 10671579287) (lf 737352) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 128108608659625) (lf 3359035)) (node (lf 96218610196643) (lf 1663051) (lf 132507057823917) (lf 3457381))) (node (node (node (lf 385055) (lf 16107044869) (lf 385055) (lf 385055)) (lf 12819226795) (lf 122060287819926) (lf 141304224653533)) (node (node (lf 7969822190145161576584) (lf 16912621692) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 9445746397716005191840) (lf 3424537)) (node (node (lf 123705863954585) (lf 15033172058) (lf 123705863954585) (lf 123705863954585)) (lf 12819325087) (lf 61030211084363) (lf 3178821)) (node (lf 10920688686960707141640) (lf 6241787981) (lf 7584210991) (lf 3285391)))) (node (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (lf 10994736881380318609451) (lf 7449731147) (lf 1974385)) (node (node (lf 1319057) (lf 1106004) (lf 1319057) (lf 1319057)) (lf 3557187619) (lf 68725718605853) (lf 141304157634800)) (node (node (lf 4093878293) (lf 125355600674856) (lf 4093878293) (lf 4093878293)) (lf 11584834533905444192282) (lf 1603340847750594596) (lf 3162407)) (node (node (lf 29139809902627) (lf 136354877866086) (lf 29139809902627) (lf 29139809902627)) (lf 46734143692867) (lf 62129722712109) (lf 3391829))) (node (node (node (lf 79790579942186610048679940) (lf 1089543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094009381) (lf 62127843434569) (lf 8892402629997261095088)) (node (node (lf 46732801155093) (lf 16912539772) (lf 46732801155093) (lf 46732801155093)) (lf 11363446580124630417428) (lf 138553499295900) (lf 3482023)) (node (node (lf 2214846491) (lf 138550545711156) (lf 2214846491) (lf 2214846491)) (lf 68723570860061) (lf 1612349146650951718) (lf 3178801)) (node (lf 99517413531813) (lf 12027628456416746422278) (lf 110016824881924623227781164) (lf 3342687))) (node (node (node (lf 1417361) (lf 688133) (lf 1417361) (lf 1417361)) (lf 7449485359) (lf 186923151433796) (lf 140754200363224)) (node (node (lf 31338296188951) (lf 15033573472) (lf 31338296188951) (lf 31338296188951)) (lf 104465954029718) (lf 53332555735073) (lf 3260687)) (node (node (lf 14966841503) (lf 15704342600) (lf 14966841503) (lf 14966841503)) (lf 851282596235411612) (lf 136905372803301) (lf 3522875)) (node (lf 15503532199) (lf 58829979607107) (lf 139104127590573) (lf 3408231))) (node (node (node (lf 1302673) (lf 16912449541) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 136904298930329) (lf 140754468831452)) (node (node (lf 50031738724379) (lf 10201137176) (lf 50031738724379) (lf 50031738724379)) (lf 12416524441) (lf 6913040483) (lf 3162395)) (node (node (lf 1335331) (lf 16107044954) (lf 1335331) (lf 1335331)) (lf 4228358177) (lf 61030076801099) (lf 3227975)) (node (lf 128104447402149) (lf 7315628109) (lf 7449960495) (lf 3408241))))) (node (node (node (node (node (lf 286727) (lf 3539313) (lf 286727) (lf 286727)) (lf 6789194545579406164104) (lf 14832771277) (lf 132507192090831)) (node (node (lf 1695879) (lf 10200743943) (lf 1695879) (lf 1695879)) (lf 7583703087) (lf 1558296054712582170) (lf 7449862207)) (node (node (lf 10404369013426501148690) (lf 126454038577176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136901614280857) (lf 6913024067) (lf 3440925)) (node (node (lf 2886000675) (lf 128657893703776) (lf 2886000675) (lf 2886000675)) (lf 1441185969646010416) (lf 13355929156955920744490) (lf 3457353))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (lf 129205167022243) (lf 14027448519) (lf 1657386792662171696)) (node (node (lf 3422724115) (lf 15301640199) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 68725987057693) (lf 3187075)) (node (node (lf 10537361557) (lf 138549740404776) (lf 10537361557) (lf 10537361557)) (lf 103366643761306) (lf 129757943210180) (lf 3375401)) (node (node (lf 55528894308389) (lf 136355548954736) (lf 55528894308389) (lf 55528894308389)) (lf 46734412161093) (lf 68726792478765) (lf 3359067))) (node (node (node (lf 237585) (lf 1187973) (lf 237585) (lf 237585)) (lf 12684992683) (lf 62128917192777) (lf 24831082546)) (node (node (lf 99516339658901) (lf 12080021521) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524820) (lf 6510338127) (lf 3211529)) (node (node (lf 6375596059) (lf 125356808634426) (lf 6375596059) (lf 6375596059)) (lf 8389107741) (lf 130857454854342) (lf 3277107)) (node (lf 8412526040113556504708) (lf 40136939708425) (lf 139104127639781) (lf 3490145))) (node (node (node (lf 1417373) (lf 15033475168) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 1827033) (lf 2072701)) (node (node (lf 10330428896601853558792) (lf 15704342545) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639541) (lf 123710025212121) (lf 3227925)) (node (node (lf 6509830175) (lf 15033172052) (lf 6509830175) (lf 6509830175)) (lf 4228341791) (lf 9150666052579048063144) (lf 3408193)) (node (lf 8486285992611741450374) (lf 15705145547) (lf 62129856929895) (lf 3359083)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 15906611405) (lf 131407411994831)) (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 7583703081) (lf 53332555817037) (lf 7382745150)) (node (node (lf 2214830107) (lf 138548666662936) (lf 2214830107) (lf 2214830107)) (lf 34638710399003) (lf 106993846205060452603936802) (lf 3211553)) (node (node (lf 6644129827) (lf 126459138850916) (lf 6644129827) (lf 6644129827)) (lf 1441184869865881632) (lf 130857723322538) (lf 3195211))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (lf 3288703019) (lf 16040714443) (lf 141303419363565)) (node (node (lf 1220629) (lf 15704342535) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 105181121531399715726917660) (lf 3252619)) (node (node (lf 12684894365) (lf 12080332852) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 1062977070777794724) (lf 3506473)) (node (lf 88255274414894044026257412) (lf 97926090784102505085681668) (lf 68727060930637) (lf 3178845))) (node (node (node (lf 368645) (lf 11275378728) (lf 368645) (lf 368645)) (lf 15906250925) (lf 123709085573325) (lf 25233924152)) (node (node (lf 1237015) (lf 589841) (lf 1237015) (lf 1237015)) (lf 12819308711) (lf 12913153249393756454942) (lf 3244301)) (node (node (lf 10805829787) (lf 136351925076026) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 130857387475110) (lf 3473717)) (node (lf 56628003282983) (lf 1477220814650114056) (lf 139104127639725) (lf 3375461))) (node (node (node (lf 253969) (lf 15436128358) (lf 253969) (lf 253969)) (lf 12819243183) (lf 1827015) (lf 208915598639164)) (node (node (lf 6789122479188201341064) (lf 16643981329) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825541145) (lf 141302345474265) (lf 3227927)) (node (node (lf 6509830169) (lf 16107044948) (lf 6509830169) (lf 6509830169)) (lf 4228341807) (lf 1117024664621449384) (lf 3522881)) (node (lf 26940786647049) (lf 6241755211) (lf 62129856897103) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (lf 58827831861283) (lf 7449747535) (lf 1080995317913600174)) (node (node (lf 401425) (lf 589831) (lf 401425) (lf 401425)) (lf 1080961229026328720) (lf 68725718605909) (lf 141304224751841)) (node (node (lf 2214830101) (lf 11274977320) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 55531981545509) (lf 3178789)) (node (node (lf 11476983971) (lf 138553766936676) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 62129722712165) (lf 3211601))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 8781650092566125297862) (lf 141303419314385)) (node (node (lf 46732801122323) (lf 16643981319) (lf 46732801122323) (lf 46732801122323)) (lf 93089501971846011145191444) (lf 139103322218653) (lf 3350935)) (node (node (lf 14832607389) (lf 128654940913716) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 1612349146651181126) (lf 3244331)) (node (lf 99517413499043) (lf 1630279) (lf 110016382146554406048989228) (lf 3244383))) (node (node (node (lf 630829) (lf 12483338298) (lf 630829) (lf 630829)) (lf 1433647) (lf 1080978823360118928) (lf 141303956185273)) (node (node (lf 1253527) (lf 737297) (lf 1253527) (lf 1253527)) (lf 12752191654) (lf 53332690051153) (lf 3162383)) (node (node (lf 12819095707) (lf 15033172040) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 136905372803303) (lf 3391803)) (node (lf 11342766243) (lf 58829979623499) (lf 139104396091597) (lf 3506533))) (node (node (node (lf 647199) (lf 16107217008) (lf 647199) (lf 647199)) (lf 16040452267) (lf 16711950553) (lf 141304224653501)) (node (node (lf 7969822190145161560200) (lf 92369177608216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622761) (lf 9445746397716005126304) (lf 3473689)) (node (node (lf 123705863938201) (lf 15301640282) (lf 123705863938201) (lf 123705863938201)) (lf 105015844126878) (lf 61030211084331) (lf 3195205)) (node (lf 10920724715757726105608) (lf 7315529805) (lf 7449960551) (lf 3309935)))) (node (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (lf 129205167038635) (lf 6375989319) (lf 62129856946257)) (node (node (lf 1450129) (lf 737287) (lf 1450129) (lf 1450129)) (lf 3557187603) (lf 53332555767885) (lf 141304157634784)) (node (node (lf 6241361941) (lf 126455112319016) (lf 6241361941) (lf 6241361941)) (lf 105016045559979) (lf 1603336999258325028) (lf 3211559)) (node (node (lf 55528088969251) (lf 138553901154406) (lf 55528088969251) (lf 55528088969251)) (lf 55530236715075) (lf 68726792478821) (lf 3424597))) (node (node (node (lf 79791760533807327459983364) (lf 1106053) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234853) (lf 62128917192783) (lf 9445818464107209818288)) (node (node (lf 46732801187861) (lf 10200743953) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 138553297830044) (lf 3514795)) (node (node (lf 4228128799) (lf 12482838586) (lf 4228128799) (lf 4228128799)) (lf 4094074925) (lf 13208364209366475784230) (lf 3211569)) (node (lf 125906229469349) (lf 12027736546106338197510) (lf 132507057873125) (lf 3375457))) (node (node (node (lf 1679505) (lf 1089620) (lf 1679505) (lf 1679505)) (lf 3154468903) (lf 186923151433748) (lf 140754200363192)) (node (node (lf 18143619751945) (lf 15301640209) (lf 18143619751945) (lf 18143619751945)) (lf 12752044182) (lf 1585320401457348688) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 16107044936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429847708) (lf 132506789388457) (lf 3178813)) (node (lf 11745419427) (lf 12175256455500821782594) (lf 8855504637150434525356) (lf 3424615))) (node (node (node (lf 1433745) (lf 16912523388) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 52233044189259) (lf 140754468831420)) (node (node (lf 50031738740763) (lf 10201235480) (lf 50031738740763) (lf 50031738740763)) (lf 16711622825) (lf 7181475939) (lf 3195163)) (node (node (lf 2617548835) (lf 16643981402) (lf 2617548835) (lf 2617548835)) (lf 4228325409) (lf 61030076801067) (lf 3260743)) (node (lf 128105521160359) (lf 13758980293) (lf 7449927759) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p2472487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ad24f7c01f003600640b780eb0de61bd435c86bb0f3a1da4232838909161284195868110f921064f7814906c6033c000c83b1082005c000883906d6034437782df0d5e1b6c03d8ab91576295a4f7c00310ba2afc43286970d3621f443a8a550f361b0c3d3883b002e29ac34583330bca17a442a8871002a21844f7849707aa121a55fc01f003600640b780eb0de61ae43ce8465091a218255ec2fb0cc51cc63608730957717fc344472b903a1caa55cc4cb10c1295e52b886c956f2ab43374ab5890a2182559ca3f13ed2ac600f801d14412abe0e581f69507175c5414aad93621d32555c9b10f3d2aa62f68aa789fa14da552c4fd0a752a8e27e8a9d8bda14e237fc1dd0a911aae54287288007000c35582f30dfd2866300868a8dff006c00c8a8a8d5701340a180011072034437686ab0dfe040c00180cf10f228641b1830f14ce21441728a9c9543130c54fc5ed0d112a7600e801b003203ac1608a890de5286643c804d0286000441c80d10dda1aac37f81050206000c0678a18953709e40474a998f3e139454bc6bb0f85286650c8a4985ca0bbc4288a491099286600f801b003203ac37986f50d721aec3a5879d0ed21f0c50c8851152e2a4c23b886510ba12342324a9787120ccc43e869710ca130c270848d10b92a562ab865c95270bec3304a9195121d9a547c4c709c62a3620b8688951703ac37c86bf1042193a544c82d0e952a1e3c18a85905a1f42541c5d900d92a064108a7f8f921be229fc5f70a7d29f63268a7b8d76206a37ec8250df929e640d881d0ed129de34684230d1529d603d81050db229ce41386fe94e30d8c3464a6f86a60c8a536c5f50d151cb639683870d7a1daa535c79d0f3e1ae435d8767105e1a2c1c386210cd929a6228863e94cf0bec16c4a65866619ba531c6bd0e5929863238749106e202252cc5dd00d9000e52c800294bf12842324a5d8bfe296e263868894b3050c026800110720da408180d10dfe209c3764a5389821a22516c66f140f2064391c82d1055037635c882b0cdd000e3918879000603740a180cf009a000441c80d10dda1aac37f810314a62134516886d003a006c00c8a5910a20a6c15e874b0d721ca450381f094b320ec00b8a0914af078c00a4a2d909a28b40b78864945b007400d801908ee28b4428829b057a1d2c35c872903ed28b617d8a2c94a70bfc529886d03ba0b6a52ac01f00361182529c2ff02de219423b8a2d945a1982524c83b002e28240eb80148e47000c06e8143019e0134000883901a21bb437786ab0d5e1bfc36d810314921c8c4364a5189861a32391ca5103ba2914428829b003a006c0ee872294a3213400e8019149f28440fb4a1d943a1cb2524c84110721a3434584231491293600f801b10321ae43ce846110b9292e2f285489493180403d4723948a1c8a3a9c6c10ea51d5623b8a008d671acc3ce4723948e2142359c6b9009f20643274003809e21340e580dd0286033c0268003000220e406886ed0de21aac35986ff0e46040c0e8826504be2914428829b14321d243618755065a0c52523c651103220b43a582bc948b0bdc16d4a438d7e1e8a520c51f147f118451ec7d510061e8251dc2bd14731e8c51bc7c90ea128d6416879c94670c143314a3193ae1d3a516c69b145928be28285f70a6d28b643a8a2b8bda1a2a514c5a910d1289e4fd8816944b206c40e87fe94470eec29b4a2189fa147a50fc787143b200c40f4a1b86d20e1a3bfc8150e410ade18a80798d861d52027c04f039603740a180cf009a007400c80011072034437686ef0de21aac35786b30dfe1b6c391877f020601e443c8a0910a228643a586b90e520adc0fd4a19853627fe00e801b05790ade0e58a0910a20a6c1c182b70d860e043aa8383062901e6420883900f2073c4ff807a942328443964079803e007400c8005000620e40e9807904b221641df81fb079e285e3c4872e942b154c32e47898d7e1e22509c5c70cfd1df62f286928e7317943454311902a1df2027c14304be1ce4188804e9417141432342b7803a006c3a48817056e282c428404f84be013c4208003000220e406886ed0dde1bc435586af0d661cd436d8723043601ec0e985f90d15284635e881f0ca1283e40b865093ff194c40f86bd0f0e27fc42c4a0d8ca227764ee874a93ff007c00c89fe94172824329887894130bec16d4a0782de0a3c4328875140b11dc501c55714031a6c32e49ff879e104c1e94739809e013400180010206086438187f50e7127f614d8339057127ee41b87da93f3102c03649f78756147a4fac4fd0a39278620089e093e714ac294840d0baa01b24f8c52b0a5210341da49e9886627a24f7c2270b2527b627f85970b0927ae41487e7906e1f9a4f4c27d011d279e27f858893cb179c4c249e38fb620dc39349e1880619f24efc7d113bb20b440c49db920602f449847e190061f824dbc9b7001d2766057845e93af1af43ea49d58d721e7422f49c3801e06a44e149d386ae26fa4e8c58f0b260954201806c939f066c0cc49cd8db2272e02c86ab0d9927262f38538938f1a9c05b86a58d4a003a4e2c00f1387016435288250d95270636b88250f2926fe2e785cd00d926f62d489bb868619b24dcc3ab12ad26de03d86a9104e1b624dac6d900f526ce33589b18d7620ba4d7c809106e205a4d6c1dd0a95) (ReplayFast.packedGroup 6 0x154c46888ed118a23845af85950b2e23a42be8af7002a164411388cd05362e3a2bec6610cba23442ad88c50aa623845af85950cfe0cac170857d171e1b0e0d382b9146227da2bec5950cc20b8428a867f06562a4c46482b90e921b0c2be4b5f96be069c5c7ca9311912d7e1d58b030a4519ee5af867b1191283e05e8809963619422bec7a71012120c323868907aa15f42f28b8e8cf723642758b870982122c050809f05ce283c36187a7090a120c344868d01f20f542f2836306d22334191867b0c7e23b45c8c5e9171f16344744b5f91b2139c5c3848b16bd2e361b4868c96bf13045af4b89815e118a5afc09d01362e24361881716be1dbc46080d701e92e263d384850d1a03e41b18b889717016c42380d701912e26346836914de23325c3c05f00b612fa5c2c09d01360b8417980f511812e0e179816f0c9e138454bca9710352e06195866e96ff0c044604b7d851e07e25bdc28f0c4d2de61d5845c95f70bfc04f809b15f52dde17f82da96eb2b844fb4b7386561a0a5b8c3050cbd1aee3e986bb105e19ac25088d496df13fc5b6cae10a3926be32389af0ca12dae32588f096d3078c2a74b6783c6152a5b2c5e916c70da434547d18bd21a2235cc64f10321ae43e8851c96c313fc28e4b5986d2294259ac2f30142027c1b4868b071217940b7863f0d3223724d8ca0d05811dbe17986508d832c941d58a3e8cb31b043b7420991d2082435c86f30fba19644788b3509fe066c4d888c5034e23245a680af08ee11ec46e88d1118205bc01d8b5185de03aa5a6c19b05912cd632c88f1166a0bec4644b35834e2c7e17f88c495bf17a459649b1813e026c103820f0396158c2ad88ed1392239237cc9b10fa51bae17d82c48d97111c31246bf888e18b2353c09f01362cd232ccadf041111b61d4851a8413082446281a711922d4417c87d111d213fc46a846d11ea167c5ac456b91ba1506250866a88db016c42380c90fa2196410488c50336069c46a88c90f3a11b435388dc88db23a427f85110142027c04e807f00fa234459283ab0b2a165c22e88ed09161a6427b82cb163e18fc23683530ad60ddc2a082de8d4f23a43e8865911e20824462819b034e06945a888d516a6230417088c91102210c0488b5f1036208435d86bf0ed21be4165832b169a0d4c05a80bb119a05bc02c8389071e1b2c1b381ef0d4e03a437580d096bf0b843284b5d82de2d6e1b4838896b32c944684b57815e11825a8c209118a1e745a84b4d86562d325a8c1a71192066c46a8b5116ab02bc1644b5389fe16841d6851a96a323445a7c3ab08c12d3617a816f0ca6206c41086bb0d7e1da437c838f166f07bc07546598fa223a427f8b370cb12d2e2ab86950cbd196628d85950b3e165c47a865911d92c7e050809f0b2a165c58f4b458b3e19b259ec8811086024405a80bb13891966050809f010201fc34a86430c7e155c30d42098cb223943e8819b11d2027c04d8b3d168a08225a4c4ff0b2e146a5a2c4ff0ab2146c2cb88ec967b1f4447484ff0a322cf25a1c16901720392588c36305bd1aa641386a8939b111c2f486248e43273403d420983ba0822357c23d046e0e3a32cc8e909fe196447685970fa22cf232cc19b11d213fc5888b430cb223c432588170d861f6c5a288c9034217dc0f48881012214e429b88d107761a243458265029a01ec36d86af0e4207425a3c5890b0a0fc41ef4b4591d20bdc5a1c4ff013e026c103820f03961954478864b102e1b0c3ed8b38967f0c141074b118a62028404f808100fe2cfc2ca8b10968302e415d4b3f8fa223a427f8b3d966e146a59dc7db0d86205c3254b398bee14e259bc8d10756235259ac2ff041d2cce173829b065a0ae2598c1dd05bd2cbe3658058965b0d8c3454b2b86860b9c594cb190cdd26ce4d9881a964f02f422f4b258756146a591c2ed0c9d1a9635386a4964326cc3cf4b1b9636208258fc64311d92c764198b1b9486117a58cca7d105d2c5e3358b1595be20aa589c3430cdd2c4630d863e961f0a6c586c0bd05752c2e1d58b098a362c1e4d987d2960b0eac28d8b03947a11723fbc07b0c061b7c3dd87f6960328c428e4aff86d21a3a3c6c8250f192bf60c982d305912bee0ee820c95f31024202852683c318340f0854895ef27841f24ad787822b5a2f1c40f00da12dc2f14af588160ed2579c47713052bc623b895695df18343204aed813a028446e847709f12bae1748ae9807603aa338c67115cf20a4561c6c31012191a3a5cac30e952b962f2868895c70b9c3274ae193be192a56fc6b915bb20643254adb83ae0b6a56cca7b0c951e1e401878695af182c2a34ad58b2a149a569c1e305b52b4612e838c959f28d440c4acd84a201b2565c3070cc12b26183865e958f072c16d4ac588f6198a561c82d0e512b0614781fa957f27ec3e74ab990da2ac44344ab5839614f254cc1bf151b157c2944a4d837e157c2df85288003000443c82f3149a193a52fc41515191b8600f801b14bd1ade03d86b70dc129ae19c83169493111c2714001819e29240004a5785c219824f7ca9908c921063ce882d0f810006000847710ca2afc42e40038d721e742304001819e000c42089ef02920d8c00049ef90ba21644f7886514aa007c00d80190f361e7436186b90f4e1bcc3c180eb079e0f4c0b083b7087211d427d84c10916)) (q (ReplayFast.packedGroup 6 0x1dce413878e8e6b209c39a46e5904e1b92399c8250e651c76412871c8e1720743854771905a2fb2091c82d02451d7641687a88eaf20b43ab4191906e06423a3c8370f4d1b7e3b886de8e8b1dc43ae46fb8ee21bea36ec7c90db91d0e3e487ac8733200c1cc46479026191a38ac8110c8d1c2e40686468e13203c323450f8f9a143a1ccc77307310a963a382a48e0f1d0c15247058e8a0a920c8c7150321048e38281228dbf1c2c09146dd8e12048a36ac707024501ee36f807a8da31b7403d40598daa0162367c6cf00b11ad63688058801f1ad400746b18d62003a356c6ad001d314627f8be4957f13f455f4a0f85da283a5fbc4fd17ed2d0e1728b428a7f141429f4c0180723002148c097052105c604a81708187006c06140c5803603120d7c01d035d06ae00e81aa836300740d841ad803a06b2068c02d01a1074601781d083a700bc0e943bd80620ef21dfc031077d0ec600f83b08767007c1d944498132112201fc019007d00f600c803c889b0264226444b8132112a020c0190081030600d80c0838f09140e34bf1813e31425cac0a117e12bee23d8b9495eb009c57a43c38ab62bea022c039078500ce019804488b3028422c44558142115222bc0a108ad032e01180ca8193008c06440cd8046033214ac09f05290a6604f829882f302740bc40438066010a4f4c03913d10ed601383b4852f027c14b41c9804a07220bdc09d02f5079e01b81e6838b00940e241c3804a070a610c0231841314e2b0866298a3090c14b4c4f82de0b941c44c4d80d60d82625c5e90d15282e1e0854e901720b44058a0a989318ec21586428fdb200c3f6482b9056193a619c1cb076e152a3f4c2b90e9b20743a646d9905a1fa2366cc370bf601ec36c88270d9a30cc2d385a500b1311e2e4858d07fe149a415c82b103131160ac83229887170c2e2806c988326fc33f4c3f843e0c8261ec3c1086d1b5e36b807a987713fc3014c3987a20f4c1c883b2986f129c61ac34b0cdd30ce336866b06960d2425280589863047c15d46d380b21eec3694c2f95b21ffa616c5990cd930ae24889649003200440187c4985311dc3304c27894a19aa612c4fd12d11aa6354800e8ef320543bc4777904e1dda611c59712d9308609380cc838f06540e34c1f832e0c8260ec4910cd520ae416882b0cd9306e2618ba89833112c4e0c9c100f5305e1138320982b0cac0cd82b896772cec29d4c138ac2197a3fdc5a918211f6e3fd87da9823189c33687230ff9303e194832102522742606c5950c59302e2e3858e875f14742918501075d30260ee82d6980f078c16f45df80d2019c2ef4bd1905e1f0c2538bd10cdd301648d8989128a0a3c50d4c0381ce03940b7891b0076255a600c37513d12ffe25a84b700d92ff62468bfb89862e0a5fcc06900d60d725fbc64d144e14ea5fac2c9058a04cc0644bf38666252a4f8c9f1004e14aa5f8c40908a92c1627e8b0497df158c5b84bed9016191a5f5c3ab12a92fa60da8528950f2a1c1e74a9b806e2a6a5f3c55d0a5d2f961d58be38c8e146c4eb880e97bb069c5ee8b8697c313f427f899897bf1aac0fb46d7904a1b5a5eeca3105712afe29b8abf0a352f6e14d82b8947b117451e851e97b3167c3354bd7851e18b25eac5a917a91e7e40e879e97ab0eac5e9cb2108b92f063128bc10ff91f4e40e87d28deb207437a4b1d817a2c745894785903a1e125e8c11909c11b0e14d832d0d852f3e27e85a916492f361d58464978320b45e04bcb82de1392277c4e70142027402d805f09de12ec25f84f90d3219e433a88ed177e1a2c040805f17230f945c84bc981ae23025e3c0a1013e17942fb863f0b8223a25c8c5e517212c5e2d48b16945b0cac5164bc586c60b5a5e1c5530a912f06415866a96bf0d8c1b48b5e977f0d8c03e805b06d223340858322977b200c4004bb789861f425d5c44707952cd63258acf08b92bb6040805f032a1e761f285908d67130c34444ef91b2139c02d805f09162eac26a84ef15da11e447888d5097e234446082f30d6623843ce8bb6946f06fc40dc5550a551e8e3d18a3705751e76179807f0102206c30b85c70c9e283c40c88c9105a2ee43ce839b08b9206e17985d10cfe0cac3288a0f1036232440e83530ed22cd44664bb7918223c424582f30ca22064416879d08be02ec468845d074e0e6c40f88031002283c46488810122210c0408bb711d22ee42ca85d111da17a43e886270d16132c0a6825b177701ec36c8827051a1b3402c4bb9908e221429681bb00292ede2e38bb595ee1632359c3ab0d6611725d9c59716c12ec614d82ba975f155429346db8db601ea5d6c5510a4d2eae02d805f09752ea62fb86888f8f1f243e34ba78b3219aa4f5c9eb0b092e962ca852897470ce433749b38c9a16a44d94ba193f620a23fdc8370ff52e7e32788f0973b26cc3264b9b82de0d0c5ccc4e10cde2e5e39187c0972b027404d80d717270c0407a4b8f8bce141429b4b87834e27d2273c05f00b6139c25d4b7f88f62b2a5afc32311992c7e54f88e48fab27ec3cd46bd82de138233dc0bd057915f622384de89cf2e1c46a84c10916139c27588d90cf623c4330865d0afa239454988c916be2c7c47288e109fa069c46883ab13ee1f5435e87a108c602f45bf4b5f8aba2a7c47647df903a1f7a2bec65d0102221442385570ab6) (q (ReplayFast.packedGroup 6 0xc5a66ec03b03f1336e2c283f10b11323e29585270326323a66cca730e6a086c18d80a50209335e39a89b499ab16fc6684cd380760f4a668c5510a5132960d384fd170e18046524ccf834e28345ed4cc7834e148a661c9a90bda267a53ac26314e932a62f48b7a866b0cd4632cca91261305628083e0952b0eac4954335866a263448d8a9513160bac5068967123625d41758cc318ca20244ba84cd0996259c48d8ccd13060bac05b8c14998b13342658c991989305646d886511460a6c3278819146a1dc422e839b072a33144c385c7142630542964cc58a1a1aa466289b498cb259c4ba891b1986322417588db10ca228c14d8cc705760cdc6324cc792ce25d448d8cc319120bac46d8865114602fc632c64f103228d43ae845d090a120c346868901fe0fb420e8c649987246c64482eb11b62194451830d0916125424c89cb18c6208c6678659099613346618cc6999f236c451830d10461964346868919860dc41b789870bf626d2666c2eb11b62194451829b034e193440c8a3515121dc464482bd0a02140c05f80b70d4a2cbc664c495167133063028546952b0cd44b3891b131a0a6c1868cc1152a260c65d8903017a33243a4875115122b0c5218a7f0ece118422f839b0916330c4c38505130a154c32e852b0a4e2bc42e88253007626240e180e70bd2064c0678ccb96221a2a664c29b065a0aea663c9b5130e33161b78c7d8bfa1a2a54ac91b19820a6c186883f0e921d445448ac314861d9c27e84ff130a261c661848b164e240c23d8a9518f9330e340867d065617046024cc185c20ba4330847b120532fe2a9855d197b26142f6898898ef0e6c2304bed87e6139219ac29b193e0cd41758b8d09861324263896510c2227c46b898117da25dc3278819146a2a2463b89b50db61dc46448cb308ba117c1ca80b70d5a06145994cb38946127c4e54c8985d6315e14d8c88888311044aa4bed8c92315a19acc9d05362e3426184c9098e2594430889f11ae25fc5f6897718ee26d436b87771976240417480bd066a32cc59381a30f421e943c3875305760cdc597895500760e9c22083d2866b02f4174829b09b2128c24f8b2f066a068c16087490ea22b0c5218a7f08c22bac1ca83b098ef0dbc34585e50bfa31dc4bd4cb78df61f925f6c4c30536069c5f68cb319792fb626184d9197a069c46b889f10c20ba405e8bed0de632da65ec901197711ec6304cb997d6119265bcaeb12a932d63cf845c99670ba451dc0bd14762c9a658c5530a5532be24f8c92995b15f44854cab891a2de2654cb59125d329e175864d10322a2441f4ca58a3e26d41fd89ca99471b6c37780d0994316e402c87f2993f2d6448c4c9d96b2260264dc8e311561c8264cc50b0ee1325e0e781cd136d32562478c938882137a648c52b0a4e323e12981c295f32be422a4c6d924a31b44d34c8d851e0e1a645c0d705b1322619a8c8783460ae2642c1fb03f205fc0e94c83851e20ea640c989130a31fe2f68b6298fb0cb46024c7b9342111c4ae4c778b8e163433e867f13c231da63cc39b033614aa63bc137097531d64c48a9f130931ce05e848d08bd31c64d48a9f133d31be2ae852898db0a3c171838698d7154c2a34c6983462cba56ec77115b90a16142862a98cf0dc4632c36f0e41318e175864e98c30c043304c5f8202271262ec44707a1316e04c809509c5316620886d691b3236400987ac98af218444f88d7123225fc0d382eb0c9e2fb440c4c5585361dc24f2c9e50205310e180865e97e3072c0fc4bed853628d45448771057a2f6c2808503017e02dc19a86a5165e127c59cc3ad08b9279653989b4917b1384547849f0e4122e617882e7122120fe196883e916b089c607443f888a10fc390415982b2042a458c2f5007607ea456c27704f60662454c2271886163a452c505167122862f38582913b13fc28d488d911a26842cf89929133009401182c8912b18c431a858c912327944c34033813600ca446c5990b522642444c7ad0922204a442c3390b52218c556866c910700e401b854e906f065441b487f860223e2431c1a713f9211e16482c704a2071241fc29b05c6069c15c483b82de0bbc1c74837848a070a416c3e50b19209e0d289f4802b21dc00a481d90be207240ac87f1029204e4338812902321ec408480f90e6203a406c85b1019200e42988028feb212c3fa47cd90de1f323e4c86b0f911eee42787ba8f63215c3d847ad90c61eb2047c847011d1ea642387a88f4f21143d34029907a00a23b1c0170ec5071e01281c6904b09ac5f84033804200ca021c021008500fe049803e807b024c01e40418126010201fc02b007d00f6015803c808300ac020408f907e023a009c013011d005645a8014903b227400a4815917a0052409c8a50029204645c8014901f22c400a480d91320052401c89100291fd644480148f9b22b400a47c9915200523ddc88d00291ec644a80148f5b228400a47a9910a00523d3c8830029021604280148107020c00a40398072005201bc037002900a601480148ec720ec00a4087810e005201ac035002901663b180588e271d8c389407b8f7601ea007c7bb001d1e463dd87908da31fd436846b58fea1ad2358c7f50d611c1640a87048d5b20543564719902a1c62377c8150ddd1b9e40a86e68d9320543644707904e1c1a3c7c8270f61) (ReplayFast.packedGroup 6 0x30144c683391b560da417189670d1a29dc34587451b5234544178829106a1d3403c865919c60c5c1c481471af735ec0b84d1591b60b8c19c88a3174619b424b85951a2a20fc4fe8983033631ba6d5cc9d066a0c3c60286a09b530ce414d82e91b2e1d243a98079106a0c5c5d18147092e34d26a2c18f1a89369e3a682ba9a771b4c39d8339053634ea6d2c5af0c49301648d88db11460a6c186869513120da419682e3180a1da43b3874d0eae315c5ed8317062a1a3469bca770d1606740a38263193f26d42f48d70993b327c64e836914a20ce434684c9098e36942508ba30d16227c46b829b105201e418a826300f61b4439d87031a6d369652889649b470ed42964da1955a2e8a6cbc2e9161934ee4fe8d3b1b2d367e14585b10c4d367600d801d057d366e04b862a9b3308442f285f504361cec369858f11cd10fe04c843e9b2f0c6c0ce821a99cb154c3314c9d993a327a66cc2e519c93276187833519b232726cac4c31301364e1808ac49b1f00ec6c94cd985361a546c78369065a0b8c14783870ed21d9c3a6875705762f6c62b83170d1a1a2c53b8111033a051c26185f50bd2227c46b8cd913692e4e06b847b1725364e66983d1073a0efa6c8c7470f7d363e5ac897c861f0cd418786670d3d36362df85269b1714b46c4c8370b21361e41b85289b0b111426f4d838aa217442944d81934613fc4ca4d7f8886166c3124d7d80760f3a6bdc6d10e21359e27183f509c134160f2854e999b077c16b4cc58a8e263a62ec42107950e56018802b18ba225a19bc29b066d0c3e1ca898d13162e344b3891b11b62194451829b12ea132c2668ccd1306359c6448c63061e206424a84810eae272c6b189b51a0a1a2a187c91b05d6236c43288a30536318c6808819146a2a243ae877108ba33141cd89870b8e14b40cd883717b616442c783d50bca121c187868a94eb0a6c15d8317062a02dc0a38a74872b2e34261889f11ae24644b2897f06d20e52618c5c70d050cde19b8c309af329ec6bbc8b90c9d35d61fe89ca9ae726d46b8c735043535be1db83d1119d35b61968316872b0bac631881915120e526b5c5c70a592d0614d83371681339614d8ce49ad3207c3f0853c9acf0bac32789dd19c532261758c88866b0cd46324d65867619b411a83149ac70dc41b789b49ac316d44134d4d86d235326a7c31506320a8c0824d4d866605bc1c44d399192004c4014cdf8c9e20643918a64866b337c1718334985712846154335866a337e64f891a866b0cd466f83691a9a259c69c89749a9b25d44c58b1906720a6c5d1864f10321d5c18b84810d1934e614d8339092e2e8c69c882e99bf0cd41b48a5110c2235c6a6864f12fe294446b889f10c2337c65d8d4f1201357e4b585ed12dd05260a4813f01d134ee0a28d3a9abb0a6c19c8ba30cda0ff415b87b3022a047c18b82bb1ab71d343ac47b3895a1ad43d94a0d823e283415d4d5987fa12b43da8c8900b1355e00987ba9aab02940614d538026204266fc29b0672337a6a8c64f116d337e61b882f10521d3403c8cde9a9f1a3426384c905360ce46a7882f10521d3403c82bb062e0c5434580b314e9353e26384c906722e8c33684a5056e272c36989b50fe21a2c14d83390bfa098c2fa83150b6e1d643a68862856f0a6c15b4d4d85360ce440c872315121d5c5d18c37062e1a3425284c91a75324e2528c929a971be43364d498bee26726a3c43b09c535162bd821a8003006c00c800101cd350e32788ee9a83035c0794d3f87a6233a69ecbdb18ae06744e24d3b8536315c15d86b5014a1c0c0824c89941a322269cc74d057602f465d89028e8b0a6c19c85f50c02098c4c48985062a155c3ac87450e9a20d45ed88630cda066c5d289829a6f0a6c41788290e9a1c2c03c8317062a063c2bf821b00a6068c08280b7057d34d614d83390da21b5c3818d35174619b425484ab165e0ade62b8235056e1d2269ac29b105e20a43a68079062e0a6c67182bb016e0412699c0b708bd34c6175829b0672206440b872315121d5c5d1866d19122f6c67182bb07fa067405b8b2f0d9e1ab456186fd0e66142c0828d2f84360c6a67cc4c719f1346e36b8d1b136934b627f89369a5724e42f689349a5324dc2f489389a4f24e462589369a4b02ec0754cfb891633ea691cc4908a934860b788f89a3f0eac1e74d1d89fa27da68dcb2f07421aa268cc5030a021aa268bc9850bee261a68ac32d06d20a6c3a48079062e0c54345868d028e098c2118d138d6e1ef42674d11931217a44c34d0f99662c9a054c0a901a134360cb8228872b0e545994ce5865a3392685c1e3006d341e049809703f5340e12e826703e5143e3278819146a340a1cac64f0d1a131c264868b10322a246718757146a067400e829b1a0e1d5c51a81a3033a069c00e829b093e32cc36989b50ee217f430082630a1e0e5418a82b508c1341e6808d0708ba34261ca87709a0f1ac435687030db60414682c2630639340e36b86db136a2cbc65983a10d5a340605b880887430e8422e4cff94f61d6267ec39b0a5933ee195868099f3297c26f4cf799d2086a67acafb118133ce1d5852299e321ac2e385d110e617a443b4cef932617a44c84ced817a2f32675c1cb114933a6285870a99cf2ef43d04ce5817a313c54882ba99c70a6c19b8ce1817e0aea66fc2bb0222)))) (q (q (ReplayFast.packedGroup 6 0x204e46e80131025270e0d089c29a7f072c5e24d3d869234be2da866c9563140c14e877089af16a427e85ed0d16135c29b87dd0fbe1c8c3ff866d06f6189a26bc5ed0d1634bc34484fd0b52135c3ff87fd0fa61f7c39189f50a362ac4551866b0cda0fe4090823d179e072c53d83630c961c2c47782ad118e34ee17d82d6979f00c469d44d78bda1a2420f8bcf00621a2c697814d09fa16a46cd86250dae1adc3ca87811a7a146c4eb88310cd60fd426b84489a7b107c69ac39107792f3e2f686890bda2f3c2f685a91a7a189c69a8ab113ae20c4345837b0cd934f601885ed09fa16a43ff87fd0fa61c8c4fa851b156219ac336868b047a0ea40908d2f1a77272c6674bcf9b361ffc3e98bcf11a534d601885ed09fa16a4312862708860f1428d89d710621a2c335866d1a5e333c698c1210472272a697c5ed0b52099412d8aa30fb6189a67bc339092e335e15d8a399472117a667c41f193f05344da4c8983ba0bfc1054c5781660a7c15d49dd86860b943a687d305820ae405c80b30c8a0a7428e851f0b6616d41cf89c4939314144e448e3802600d2442c4cb1575213630285488ecb02640498d3e831f132c344407998ca063c00388c3109a222c491836900f2245c3b2864b08ee2492431c23106291d9619c829b103229ec3918ba31b5e1a3425484ab13961d9203cc88b109a230c19c829b122e218c492868d1b8a1a2c53b85e50bd217b4490891f110a20bc414874d00f20c5418b814700f626d439d823113fa0afc17080b70e163464672891c910b0ce433685950b5224742c785531b0d218e34688631af220ba431c88b109a230c69789188ecb1d6418b8dc514ee051c4da4337817a2c8c4ee82ba84630604118821a833b2c543364185830a06b2003c18f18ca0cdc5c6819d06d20b8c4428c5710c6238c00387651b71001e5d184ab1b5e12a4369873b067219b42cc8497053601e464483151b8a001c10d486391c6221443148e38536365c4ff4885910a0ce446f8a2b11c6154c6dc87690ece1d3439189fd0cda066c5d2486389aa218c62bcdbb1069218e6ae889b1a5d0ade05e80e6833b2e341b488eb10ea22cc4b782e306720a6c15b882f10521d3403c89fd0576315c18a83170d1629dc0ce80b7028e098c36d807b0d5a1cec67b42b786720a6c5d1866d095212ac15b86d313961fc464f85b710c61d2403c8315062e1a2c53b814704c626d264fc29b193e1d3467482bb016e34f264fc75919ad318e2d4862c866f063c6328b8d05c60da4631833711de22dc43c83390536333c26584cd1a5e20bc414874d00f227f462b83151b8a1a2c0ce8c9e9a5f13342658ba31b5e126c24e89cb1ac5333e631833712fd322619c829b00f20c5c6e28a77028e34d2633c5a90c490cde19c829b05d6193440c881f0e462a243ab8bbd174619b46d78d9d0572371419b85950b5e16640ce8c67062a36643454c67866e0a6c19c8d9d0d0e366c5978d3b0e6612046974c6386720a6c26a89a7116621d447582eb199e318c64488190e462a243ab8ba30cda0cdc1fe86d30fe216dc6338cd7862a15dc3454c6790321c8c5d183390cda0ff454482eb066e0dc41b78c67099634c46ac4c6d89361274633418f98ca31b466b892712462e3423b818e9a6f118452bca430e29063e34b888b11860a6c1b4832d14ae246426584cd122e34dc3a48a8900f22b0c3b383151b8a1a2c0c78387136a17a41468d709a6f0cb414d82bb017a32ec47b4b0d85ca2c3266bcc6d053631945c68cd7117623cc4d48369065a0b8c69b4cd788ee37341718cd71b2f2a243b38db899af1a5c14d8dcf19ae36d4196883f1b2e32ec4824cd7899a132c62b8697053628541b4832d1b6e2f6c3b48767033a1c2c3ab83151b8a1a2c2bf85ed043622ac4718cd69b9f36cc1b48a15145625e26e6c2e3065a0da447588b3053625f426584cd1b9a1d2454480790ece0c54345838704c60a2456189b50afe063c6b84dcd8d2e0cb414d896f1b2e32ec4854dcb8bee1a2a214c12f09ea13ec21484569767069c5d94d739472118267fc6890fa217b44cc4c6d853631b449388c31116249449188b906d20cb43468dc50d1629dc2f285e9124235cc48e85c70b1e084418a8cff0c9935ce196829b0c9a2064544875716660c5418b81a10352051c6b94dc98f2a1122636c2e3053631b269bcd371b6d358e4da8d6314d9371e05e8aea9b3702646cd4dc586de29b252cc5db14b1370e1d58b489b83341c0d388de9b7b171c01280270a59139e6de809d0142139c27d4dbd813a028427c4c9980b21e624e3c9c7165d31b65c68c991b7a22dc477836918d936fe36889b50f72133c4e583a7092a11726dec64d104636ee32c8db986d236da64cc2e30536269c459887511d60da4196864d10322a243ab8c5716660aec18b831514ee1a2c0ce8147014a098c03d89b50d521cec64c821a98db31b41968d378ed21d9c3a6875718ae2f6c18b8d37062936de1968c8c9b6b20fc4b44db3907e25da636c32d18d936c62ab86628ef312942d7866a87670ecc3bc86ce9b5f0cec6d6c5b10cd936ae12e826703f136a615183169a2b154c2944c9d85de05bc1c64c65861e319255ac3b715691dde28481cd0a710ebe3bb89cb034a0eba602c6c90d9d1d160cd8cfc866b05b408f84e0861f0a6c19a830f193a228c43288db1236) (ReplayFast.packedGroup 6 0x72c1c68aa3051e21bc644884e9c1300446f287f502de39fc40a8695002a3824008885f091a1eb273fc0111132200c42f84a1162620bc3cf8de5164e1fd273ecb97162537e61b6872094fb29f43b44df1898613826f1c6531baf0b8400888991006378c6eb887b05c2379623d8de499130084012855b1911375e1708023004a375a16ac02300420d8c16a8df907150fae0ee8c0907d6081a6ebc2e71b7b0b2442944fb827e050434643eb84de0a5a013c027004a0fac43d8dd709f621dc2e88be6996319643d244fb80220fac43d8cb109f60d8c6eb8dbd10e61f342f3868a9bd309e40f34cb1804e009465844fb8c3a375c6de887307d621ec0138011004a1f342f384fb0a5e16546f48e7d05fe37c273ec1cb00221f342f387bb051e189c3ff8df78fbe22926f4c0111cfe200c16b82df05c20c0417f80cf0fea1eec14786270ffe1bd40088df701ce02f470e44fb9bae36f443980110f9a179c1f5887b1cfe200c2b087bb10b60a3c1718de903ce0b5c16f865b0602195c3fa803b01b200443fa80cf00c205e442f80bd01ce1bcc37b8a35177a18ac21c84fa9bd3004473f880305c60a3c42d85e70c3a0184032808d0112115c6f482d705be196c1808657019e1fd40bc803b10be02f407386f30dee28d45de862b09f7111c4338e1109f537a60088e7f10060b8c14781cb1cfa37a418087f5007607e439389fb114939f62f3869710ce111c45287db0c5537a633080111cfe200c1718cbb08ee1fd442f8867007602f40b781f915d629fc3974dd780220fac43d8e7f1006205474180151cfa375c2b085530f7637a43e64e8387d621ec01380250aba14aa740c28f0686304273fc023004a0bec1644e7d804e00942954e7b870e39de3368e158e461d9a678cbbd16f532a62a7847305bd0fae00880251952009c73b886f0a5a16542958551002a0fac3dd8e150a22193440c881f0e462ef4336881519e22dea654ce7710de0094013852b0022154429683eb0f76008c19582cb100632a44078dbd06862052654c0110b2a005470a8653103e2ef46544e7983960b7a73bc3eb0c92009c01285311cee39e42ca856d0a5d39e600883eb0f763854326881f177a39dc00a828f1c4d39de00883eb0f7638540138023004a14b42ca85d1102a193440c87230cda26ec19582cb10a539d60f382de9ce70b5c16f8e6f81ae0c2a70ac2e105d63852736c5ed0a79389e2f6862687d70044713880305ce0faa713c023004a206e17b82c887d7004440d87cd004600943278819103e205c36c87e107d60cac165880306860cfc1a0832d102a36f443985051c4e00542f38e6d0a71389e2e88e269cdb00443e688730a0a39bc7368e7183122b0a736c1e91cda1c7c0e84e6f84ca1a2a736c845002e1cd44e5825f19b50fae013802507d61654296425984ca09625a0c18902fe0ae212cc259070d0fae327881f0fc22ef440c86d91512004440d87cd03d221140108017004a39b400a882b102a36f443985e70a0a36e431385830b0a14e41408287051a061c0e581d1040e1dfc1f582fd05ee1cdc36787f510062d0412f481b804e009440d4e6d8022389c2e8882b102939ae209844c9cd3214c01180251ba9399e27284150895385e70b82ca9ccb0e744e24e6380460094730c3530595397e1d2845c9cbb211441e80170a7614e421089b513960eb428d83fd08b9396e24b866e9cb3125c22f4e57851e3956223862a990f0cfc6434e53867e0ae4728c237070d393e2508ba29c9b12845894e4b844a0ca2602cc050079392638c81ac9c8f107c29b4cf1804e00946784e4586860e1a721c22b064d33861a08ce09c83193c53c83889c7f156c3314e3d8d1a29dc6894e3b8d52333a19bc343066d38e6008832b0686205434b86809c6f0aec3a68e35905e2c4a719c5e913d938c62fd86d69c5f0fe43354e2d814a040a715c3491b5938a61d483f50795222600888889c4f009c012855f0a5d389607583c90895388e2618e218d1a12141b180f906451d8635a87609c3f28d423085170ee13876008881c9c3712a43354e1987260f7a67bc0bd19ed385e195882a9c2b22644294e1385da0cda708c48b08bd383e1c68119070d383641087c7103e2ef4315838109c933c64358cf10a59382e2f98a5a9c13216c22384e49baf009c0128dd69c0f00446ee4e0583520cfc15c4e03844a163a700c7230a2619aa6ffc45b0579144e51a87710a2611726fec16b09c937ee0d386b89bf30584077476d8f121db26fbc03b101937d618086629be7140428186a49be3018c01080250416083c13682969ae7069c1d58d73057937be23d8ded861219826f5cd990f7537a61a1828f1bcf17b46084de5804600846a04de385ca1fd26f0c84109c1377e1d581a7147937761d5880c9bb702fc6ecc3ad074a27126ebc5950b5214b443546738b6a0d143394b6183522d822e5c5cb0b9201b26eac32b0595374e1ac835b00d927e633f867d06b20d6c4fc4acd8cfe19f42948137159937461be80e49b9f0ca41908dbb84a236ea6e6c82f0cd91e8e3d184609b7704a41b04db98c4a36de512864c82b3042c0ac814f09e5097e12f8187043136d60df85289b3b0a3c3154d9986860b8c0d38d629b2f13fc2f4851b1b0f2dec6bcca850ff90ebe22483af0f2d35c61a38169071d358e3e9874d1abb14746acc6450571)) (q (ReplayFast.packedGroup 6 0xbec408865310321c8c336880d00222054010800310a6375c17d8811004e21ac17b87bb0ca60a3c03181ef103e1e1c28c8cd3079e104c40e802710d616cc50d8dd700220084001885305f6204432988190e46211400b866f0f5a12ac64c844c80c707ac4378011102a008400188531bae0bec408802710d60bdc3dd865310321c8c5a2880f103e298c03180610046009433685950b5221dc302885b007607dc0e582cb06be163c18f8ca89437375c00880210006214c17d8811004e21ac32988190e46286c40a8e078b6a37761a2866c94370044010800310a60bdc3dd82891bae0bec4088653104619647318857078e286a001c01100062072427c15502150e862ac86fe800702f4013886b1bae00440018bdd151220641d087bb1bc62032001c0bd004e21ac6eb8845002e000c0d38ddd0f421e944eb8753057a0b043228341109e009c28f886a9bbb02f46ee84609bc70eac51f8c889bbb009c703886a90bf009c4358845002e28d454482bd05820d04230884f875a3a1a001c84f0742000c40c43a18022008417f8de31021000e05e802710d600446ee800283d700846eb802710d600440f581e905fe0bf417b88110fea200c3258819104228d45448a7f10be02f45ee83a1057a004401081eb05ee200c17f881105fa1fd442f802710d6375c0f4864b103228d44108a7f151202f45ee83a1004e387c43543a1817a009c4358845002e11841d683ab074a0e843628b2f008205a40754bdd867e06a41604a31819e0b7a505c289034a07ca444c3ab1af9219e2f6862a8f5b135444441eb90ce215c0f583c7865a39a20f5c0110f761eb4433885703d6009c43584fd0042375c518885305f60f1c408823b0c96208c32c8a1a878f00443dd87ad10ce0f1c42b81eb004e21ac0108845107a005c17d82f910221fd43258819103e2a1451a87871442067c42f8461166a02ec05a83fd165e1a94406887b8076282a1e3c85703d6009c43584fd0042375c00885191462214c17d887b10220734325881f14c60f1a518c02710d6271e41f829b14c121ee42b802710d613f4010801105f60be440887f50c96205c411881d004e21ac422883d002e0eb41d28ac305461ab4367849901fa209e0b480bb0dbd07ae013886b002200846eb887b10a60bec408864b10322a1441389f51046196440f87e1146a0be43fa84fd004600941b48b8d099a2d8c30082cb06560e1c1c4885f03d605a472e487b865a0a6c5ee486780221eb4013886b0f7613f40108dd700c628c41b1808f06e6104414a8e171006069c4e389f51bf61f5c3ec887b14861d4c180868d0fea217c26180bd10ce0b047088e38938f16544e3868d0d16130c2f285ed10ce21dc34d8a68938f004440187bb1bae20443258819150a28d454489c710bd385e010802710d6211441e8011002e0bec7318811102a192c40c87230d1a1a2c2668601136a1b5c70b85b50b662cbc1a3849d0cdd385e013886b0c9620643918a8509fa375c42280171056209c28d866b068e0fe44e54a31802214c40108dd700c2008c0128e7502163a0c518885305f6398c4088e17102928c600887bb004e21ac7428a31170d3a0e03085311cea042c00887ad0042375c2ca8e8310063a143a88a8914862064329887b06021fd442f80bd1cb2117c40a848b091a19f434b88669d0700443d6802105f6398c40888150c9620643918e8306453a1600887bb0042375c013886b054e069c74283010fea217c05e82c106560c8a744c02710d6211400b83fb1d0f0e941d08b2e9d0b14c40088e7303ce09cc1944e83865619bc24b881c9ceb004404480d91ce939fe266868c9c130da46e54dbd81b20b7a1e3c3c7101935ce24b8b349913069c6b9864513ed22661b18dca878f2fdc1e381f68acf0e7c280851e874320f400b829f053a1a92010c0111132008216ac281070d008640180211019023e1ba8373011d00861d080111912204442f8dd7004e21ac01080250756194c40c8823150a28d454486590ace213c10581dd041e1f3414084fd13ee000c05e82b510960b546454ac7819e2b1a67dc3b717ed0fae0b780e48743008c0128dbd1bae004464488110ca6207c3c38819151228d4542802710d6217c41e801707d621dc4e3884f0ab2216c3e683ab09fa146c4fb823f0342000c05b80bd017e33ec1fb83fd07420f4c35286c5007933ee422883d002e272c59786c70d4a00f4505c3b9079d271e008880d0acf009c43581a7108a20f400b83ab13ee2de466386450a0614041fe846119c2321c4e343eb9bae004464488110ca6207c531881915122a14013886b0c3a0fac3dd8567034e0a3c5d9883f03e6203c3d881cb05ae0dd41b9808f0acb183c50543eb8c3a3224013856500c6008401283ea9913004467d8867191220546f5c6971851322667d8867002222644018deb0d36322400a4deb99f630a44334c89804e21ac00884d70b5226f4437882f191237aa6f2c4a1164d33ee00888991006217c73f88151c12198432f8de50fea11ac16c82db06c6072c4068011004e21ac0b780bd075633ec575884f1912158c3e68015088e2a8c4f787e509161964340832b189d33ee05e86f30dea28d43b48bcd19f6313a704c0111cfe205434a80151132200c42f8dd7004e21ac6f287f5017a05bc70487c30f961bd43ef865901ca033c16c82db06c6) (q (ReplayFast.packedGroup 6 0x2862560c03b05de2b020c5c8c102b223d4050809d00fe01f404084ef031623c423b8e6309e61a6c26088ed11b2125c73888e11d42232455e8553163d2b561cd8ad49d43125c74fc0bd1d3b2c4c74bcaab1cb139c60ac88f51cc61a6c4768bd511a1062e460818b11c20bcc0ac88f500fe01f404088d10756194c40c8a3511b213de24b845c831723444608e9d09ee01f403f80811d2e23640ac88f5092e193c4048819103e205c05e8a350e46298c464845d1cb619ac1cd83a7073a09042968b3d033606fc462803b03ee062c7384e9d8656056447a807f00fa020474e864f10321c8c72d88d89d2f3a5c1958e9d0b2a056441588f49d3b0bcc4604e9789ee16540ac88f5177f01fc03e80810c9e2064391866b092e23625c8c3330cd9233606482ca89ef230417082ed05ea232446281bf0589139e1a2838688cf1054211862482b31354050809d00fe01f404084ef08ce1a5c34c88f111da056426084f308f2230446a88d10ede20644118a351512196427388e111b2132c26684f70cee171c47485e9177e1a2a27bc68305e62204048884306563a5c4648353119a0da46e2838909ee0e1a273c4670d3223b434b88f1013a13bc0508159098213cc23c88c10ede208c32c8819146a2a1446888d505e61354440809110860eac2738b9106563a4c4648353119a0da46e28a7707120e1c0a084f782d20a346df44e7875623042ca8677169e148c05780bd03360b2c46444678142027427784f708ce139a74dc5f5136926b62aa89ac9d3317b447241ff8a9e151c0ff856e972313bc341415991da020402f815911c21f4447485c717221a2274bc0bd1d261d14160415991da056423c88c111a22354346807f00fa02041b5836d11b20eac3258819146a2a14440809110861a242308b350be602ec05a8495136a34644e585ad1649056627780a1013a01fc03e808109e62e14326881f14c61a34344836306d217b446688e508e20b7c0e581dd118a0a3c0f981591793069c69c41598142016c0ac8a6e970b2e141798bc89d2b165c5b64e93817a1182748c16509c13a3e26486da9d1b08ec1c34e8b85be07fc16c4e898c96277c28f4e878b3e1472513ca270c9d3a162d9866a9d07126c3354b098b522c2273ac59917a539ce24b866a9cd338541c44d79888e0eac3128d790a35398e23b84e69cbb027404d82f901e9390628f864505792c060d38b01107d38e62b182ff0cbd387e1a983209c3b165c2c14e1785b637a416c4da1844e1642099c2c9058a04cc6d04dd7858a37561a7835100d9374e16482c50a5214ac099840d1b4309540364a6d84b629b2687c55b14650cf6335866f0b5e0cf45974d0b881e04dc0364c198986192c40c88210d662cd43ae87c7075a0eac242868d19f2137c0a28269183132a664f84b7138621cc1aa867e93cb12242418145022a279264fc6810cfa0d5c4394c9390be0d6c3404c418fa61d346ac851e981f16cc23641199926137c270843b02321c825ffcb190cde2fd626c8e4096b71a2c53b84fb04ba26d2567c01f003a148a566c0590fe616da541c5151ab1296632689df16911fd646080130fe927e60b684a309c1000e00189f89437000c6e948e38006238a4fec00314b1172e00185ca93e7000c62049d380062b324e8c0031a1522a600188a8916b000c45a408580060212041c003010500d60018034810f000c0434037800600da01cc0030071220e00188829387000c5ff49bf8006303a43bc00317e9178e00185e290e7000c541486f800627ca036c00300d921ae00189d090bf000c4df485b8006274a42bc0bd02de2f740758d0f0d8e0102192c13702560c92429c3ff07c9212e1268296908b0bcc0b78e40907b17942a748118d3219f2401c245045107be00181ee8f770eac59a47ad8256042a1e3c415193d07be2f285ed11061f320f5c2c705960c140e2408f875a0e944e140658c0214e2031c1a5033e2712013c1a1053a0af2012cacf08c1008e05e8de28043158c50040119b4227f2001c02710d600446eb80210006212c18082f905fa204440187bb034e194c40c802310e613fc6fd85a3103a2a14013886b0a3e217c05f8e890ee1008e008802710d60084001884b05f2200c17e87bb034e0c044088dd70ca620645448b330f621c8c0f5886f00460b3c047860f0a9e152421680250add01863088e0280470044013886b0042000c42582f910060bf43dd81a7060220446eb865310322a2459987b103d621bc40f8a630e46018403280230646042c04580d307ca0b7c0e581f3051e21dc30280258b1a16542e089bb1029008e00880210006212c18088111bae009c43582fd0f76194c40f8a6310322a2454282f91006069c19582c1057219146fd851f1c3a39cc05f8e89002f072c50540038042000c429802502d2058c0118e6310ae0f1c50d8dd700220bec408802710d60bdc3dd86531046196440c8a8503d6211441e801706d229dc345838704ba1adc14789b50ff2180c4e58b531c390096010800310a6008c7318857078e375c00882fb1022194c411865916b5008e0018853004600946ea8011102a286c6eb80210006214c17d8811004e21ac17b87bb0ca6208c32c881f0f0e20643918845002e018c0f78d71107619b42d485b30a32272c42d84138f2e0c7e01d8cd31cd60f3a0f7c011102a008400188531bae) (ReplayFast.packedGroup 6 0x23c404e88e10ac2154c2b587850e561bd402d88dd11aa2394462844719ea0bec57d803b19a60e9c1ce8877033606ec0fd81f71c2e0a2c0e680cf167a039a2b5c6f511aa13be462808100fe01f469c805b11ba33d405e816f15d508de56c82368137026c47a423780b6237432484470c3a13bc2b585950d4619f447a85af0b62016c46e807f00fa020411b805b11ba382c3e188810122210c5e884e30d12272c27d8e9a8ad71ffc02d88dd088e1894316809d11c20a3c46285551d31026e5b5856b105e29ec5cf856b106a196441987c7105e1e7c5b5805b11ba2cfc46a84a1013a238404d81bb0f51026e04d88c511aa016c46e88810122210c375832b1c520b2418388c102de20ec22f845d09ca13841c48283051202ec1f989cb078d38a64ec88d496d7016c46e8b3f11aa1284335882f14f62dac04d8c1f918a0bbc67a4b3f80fe01f40408d39167e307c1728cf4983f020403f807d1a720b9c478456b91aa016c2b54b3f967e235402d88dd09422c825dfcc1f05ad2cfe040807f00fa34e446a805b11ba12845938b3f19ea23c259fcbbf11a9027e2508b9c813702744708561013e026c59f4e25898229c2697c3030591340e17b82c4967f06fc59f4c5d867219b261dc3090cc52fb611e823903e5292e0e58a4a979306540e24bc786a61a0a3b0c76106992e16113858e96df0d0c6cc8dcc966f28d422e4a2d83ae0b5a12dc389071e096c14849c1832621da416c50302fe147235dc4ff1d291a9e300868b04ca3afa19dc33b1a5d0f0e516864a81430ba467a409d80b62374050809f1d7a179404e882d078623942f684fd178e23b447a85630c7a1a9c2ca819b0d761472416c8c511aa234402d88dd013a3af44e088e5178e23d425085f711d213f42f2808100be2c2c2ca882c9383027467a8ebd0bca016c46e88d100760eac4e08cd3079e111c1db88ed0aae151a4e0c09d0f0e1f1475c40ef80760bbc0b7828f088e138c3e187c50e561e145de81fb19a6146435f409d80b6237447880ef11ca192c41087c710322a1427e809d118205bc5c2851b13820fe45f649c180b6237447880ef11ca192c4118659013a2304179816f10322a145c289f50d5e208453f8ebd0c0217fc2f688810122210c4e084c90d0e01ec36b838d07121d045978291023a2cda4e0c05b11ba23c407788e50c96208c32c809d11820bcc0b78819150a2e144fa86af1d7a18042ff88810122210c4e08b6f165d270607788e509fa016c46e88f10c9620645428b850a36027446082f310421f1c53f8ebd0c0217fc2f68881012238a44e0816f09c60cd47124b8580b6237447880ef11ca192c41087c7013a23040b782f31046196475e85ed11da18042ff85f70bca2204050809f012216540c5863f0d3e199c45e85b90fde2dbe71486d6917b08ec120838e83170ff41fb84e4813b035c02d88dd11e203bc472864b10421f1c40c8a851d7a18042ff84fd0122210c46888d516ea2c9404e823f0d0e39c44fc8caf139503be4788ebd0bca016c46e807f00fa0204325881f1046298c32c80ef170a062c1b585f50bfa097447688e9071a3abc0b785591182231406b8d031cba2f220c5c05b11ba01fc03e80810316144e346823789862362104c2390521062e47888d506da3af4343805b11ba192c41087c7103e1e1c5de8819150a14c44408091108627e40c588d1075632bc10486b70dae1fe4597823f046e2c9435f8c3a841310ec62e418b91a22a1402d88dd00fe01f404089f719e61914289848d11b103be02d88dd11e23af432588210f8e207c5318881012201fc03e8843010223440c588c101ae2354104809d06c61a1c1b689f905b20b7c17082f905fa072c69c88c51416069c45e838103e502763258819146a2d3c1d5805b11ba192c40c8a851102027404d809100fe01f44218081015e03bc17c82fd1a7223140d380b71d12159c281868d14ee1ab47474209831623044788ebd0bca192c4118659103e298c1b585f504ba23b41048559118a0bc468183870336069c19588c915a30be4162418b91e2234402d88dd1d7a179432588230cb220843e38a7f103e1e1c531816f05e6062c47682090ab2231401d80eb01d2028c7148d4716de0dac5684d47898e351a714c05b11ba34c62648ca386da1a325b7c8810122328a0c5c05b11ba05bc75e85e51102024442185f30bea111c0c584e309ca153c2648687076e26d41c683891c5234c2104c8f10142027c31e8eaf0b2a23a41048b6e9d7f13f429c4ebd80b6237403f807d01023aea75cc05b11ba33d40b78eb89d771acc46c4eb980b6237403f807d0102236446a84c3091a138275bc59f09fe2d1428e832b03360b1275ac19303893ace178864c9d6316b45974bc78bda23b434a8bc69d5f016c050809f0c8218f42e0869e9d5b170433e405b80b62352755c11b07112ba657482909843127424d89ca8317072c0ee88c500762df202dc18b08f2016a5afc34702b312ac33740f789520e9c22e405b9d5623c40ac88f50316028404e809b00fe01f402e805b010213bc27988d90982125c07b868d01ae0be4078836118422d7a07bcb85013a026c07b80af10113aae57d818a97770a1c5dd4ea98b620a343134ea78aa6197a752c3450b6220aa751c0bd05813a862d8866d0472189a738c88101220dac1b689b49cc706ec1654b1f86d6))))) (q (q (q (ReplayFast.packedGroup 6 0x253c52c894c9e6f0c0c1634f35911a19b2799c34312653cc64468997134a165c4d44f2f924a253c003893a9e5b02341bb4f2b932e3cac4d44a6b853629aa795cb4913490096012864a9e5303cc07a812d01993c9e28285389e4b253449c898919b2242a791c96d0a0a25aa790ca2b13513c5678a89689a9335244d14f1f932217dc4c74ecb860a3b2a78ec30505892f865f089910a0a263a78dc4bd086d3c66351867c9e2f135c4c246bb934a1aec4cb4f158942260a789c4ff1d113c4620283b49e1f056c0aa83289e1b267c24b89789e17069c17181f6944f289c75f416582ca1384784c14b01d13c1e1ac85d90cfd3c162af8e989e070a8c5614e75892e39d2780c5551dff06d44f84efd85e20a3c77d4c0582da05bc6024efb9b6e1afa77cc5550a91317e07e8c5e9def0bc46464ef58b323a026c3cbb30b2e361a779c74104b50b7606982dc9de30d0c1c44eef878230041b9837511013bb62a7860b0c1a004a775c26f0c7d3ba66c3851c82bb10d40ae827d00253b9e685828903f534960b48d2480c702d40314ee58c22183c471424f8c8218e412782949dc71c643674ee185ee302276fc12f02f13b7605180d09cd70f3c73583d2852f0834105824b052d071643b80c900ce0712540c2f50076194c54080e69db70bd401d8a4e9c6317f47184ed986a62f1c16380c710e53b5e24b84869aeb0d0c3b4882f1c8a0e244dd8b1304762d6c08d8d749dab0e1c54882b8987f0d5461f4ed385ee04ca768c2f312113b3e108858e9d9b0a3c64e4ecb83660b12636c6810cfa175c50d4a61907e13f45304c2190321c8c6e28c2118da3b262f9818e98db0dc46d78c6d0dae0cf2610cdc510321c8c6d7868d14ee133436b89b518420cf2111c22300253b1e28289ae9d8b078c0eb856c8c6f18dc27a4157864e055c0854ec386e6004a760c35706aa01b275ec6810cfa0d5c4fe4e8d87ae1c82654c69919511fde3458a770fed39461208e8c9a1708f4728405b80b6342a099c05b0265375e02d8dd69953016c6544c9f80b6327a6e9c05b1ba5000e02d80029437016c50d49fd80b627f22e5c05b0b9527ce02d89f293a7016c4e948a980b622a245ac05b1169004e02d80129803016c60049c380b6270a4dfc05b137d178e02d85e290e7016c439486f80b621ba021c05b008527a602d89e880db016c036486b80b621aa42fc05b10bd216e02d885a8f5b0c9c19081570f593ae60d489f504820ae2743c4ff1d0d3abe17e8c8a98af0b9462b4d5380b6354a74dc6a913960a744684e9980b606fc6da852b081a04ca74ac4f509f2101c22b4dd580b63752747c6e50e1d39c62508bd89cbb016c42f858e9aaf016c6ab48f580b60b6c2a588f50a9131160ae8c4497bf2f7c510443b877610ec1e842298b22163413b82288ddb1b943764c9380b6324c33e4e2d885a0f92714c1b511593066359848d0bda306270ec599126d37ee2a885489b2f0eac1e54d45868a0a341c34d0d88860ea41e54cf78e3206ba67ac4870906051c7164ccf89fe26ba64dc45709e1325e6328928990f135c49c4c1f84860a525dccb370f812eae0f28548973f17dc49b4b8b831a086a5b5c7470d1a1a242418269083a1fda5b0cae70cd52cfe4a381a712252cf64a685a9128d2c2e1d58baa91c7016c4714aed95da25aa57dc4fd0a352bb649a89851bca241a563cc2b12ce125c4ba4a9b82de378459341db83b60b5a1f5c0bd05ca0faa40ac05b002620524e6c5950b1a223247ac15b13d123c613d87a980b61ea2003c1e9000d18562cb8d96861f0a9c18746138b462d8225ec613011a185225cc4b900d212f21d7c099075d23b627e8b0a80c70074031408f803a023a03cc2a700f123a60178c9691cb0a6c67b433785e60cda470c2eb1bf523764368c9a91ab13fc70e48d185c6321a1e3c099078d23260188cce8153050c05448c5846a3512460c2731a19220e21680449007065440147cd80b6004c3e6488180b6004c441484380b62a6a3d4c013006d15ae0e1852c89df1bec3d24237965a0b5a050c32b015e0b1a02dc05b11a102760dd887681031bd439580e9158e07da02fc4c315fd016e02d805f076901f6261849109bd017615c82c1053e030a02dc09d11c20174293823711da016c04088f080b7016c46e809d11c20174293823711da01f447485950a5602844e687a90ffe06ec2b540a1813a23840da87a8813711ec1838662812300ec17781fa8103165403e88e9185e016c4e688dc80fb027447085950b8e026a02ec09d11c20284476855d0abe154447888c5046e017417082eb05ea232446080d700fe14b40c98e1680bb0284476805d00fa232203fc0d705f20b6a03ec09d11c208dc5dc405d814223b411b809d11c215742a8855f054e235402d88dd11e2239432888230cb2205c40c8a35118a02744708881012201fc03e805d1086020429681c302fa064c46c8aed091a23a46998a0f08be117428288c1017e0e9c1ce8ac301ae1ab415782df0d9e0d8c1448386846f027447085950ba2026a050c09d11c208dc47885610aa6239446a88f50ed21ffc57d88c5010201fc03e8d390142016c46e844719ea13bc01d86f714c61e1c1e8828f0c5614d40fc4afb918a0274470807f183e0bec57d88770376079c70b82d717160d8c163832b191923d611b88f1013a23842b08c1f046e) (ReplayFast.packedGroup 6 0x4202406c01310194246196829b161a20fc47b508f849a18fa1b3c3671ad93fc605f84a308bd3d9605f845e93eb16b40d489f48d9b17f4366433d9b5e0cf2602c09518093c1e30e8f6498b71a6478389c318d9215e17288568233316c08c43af959e0eba5adc09716b5301600c8c04800f0a9c0034f4580d63d127b2c5311ead386614d8f6487db0fb47f8425587da386202dc25500b5423626d838ca117025404b838ea113171c29442598be2096429c50878bde26d2842c5d10cf9420e052821aa0b73e4c4ab905b1255200e2e38527100614a2840c5971af1348e69186429a9b299470a8d4c9c1338244c35049928241244b549d99702276283fc1bf1a0541f60dd8dd2a0f7102c293507388fa41ca83cc69b20e141d683a8934a0ef11f46fa507598fe24e2839c3090cc9369e1b48da6900f1cc44034f6f837627c2401cf431ede200c2c8507185f6197a6d3c3330536369a837c93f20db0ba40114f179e2e26326d3c2e5017a369c6ba506b824e032261dc47b187527664ec82c6a0d33e6c555caab1bc9419e27e83ab20b1419620784070c85418e6328940a0c324cc2cb89369e4b3c944b7505f928e24cc4b48983120a33661b48cd8a0bb0eac22380bd02de27ba82dccd911f9416652b845ca0af0eac51e50559896261a829c69713113e167c283d0a0a317b44d4504f8bda264a7b5c08b1ed541362f68bc0a097004c00a4b5583362d527d3cfa7129939c623e8c6095670eac16382c5015e066c55946f99ce21be444e5049a08a2d8a823c5f712b941162fb896c811f02fc04750438bba06e42965041929a2dec489503d8d0627f4292903ca07f27f4341852d04a20d7281ec127059540ee4c3816f121140e60df881a9ff70fe47fd5037926613f449a48a18a0a22821afc86b048e0d7a81ac15302b603d2819c66b0cde0ccc59e5031872214da3e4c0130f91023e05b808ea05f216c3404a7594ee29d2816c85f0d0540ae17389349e6f1a0c79b80c710bd1ed6158851e895f01643da84aea053089c0cc502785ce23e2097c12d025e0b1a781cf030d4909d613a8322a04b0a6c561500f8d8e403a811c2b10049408619682e7070d407e4a2829b1261407604c809509c9096e08d825aa037108420b8d96a0330ac423050178bca2d8a80ac32b1a05404e3918f4aa02334f4597500f807a0f4a806c0bb01c9402e4178d751bf30dac6fc500983960b5a803c37506e6354a802c5b31fea1be42a04d619ac21be470350039076030a800c095012e0e327ffcc65128d3ff626384c9136a272c25383470cdd073e0e786011d7d3fee1fe851a9d57208c32c88190e460d1c755866e9c5f1c8c54285b31c5e2bea7fcc031005e14ea273c28909cd05661a581589d0b12947424ff789f6138a5e4c245179137e65af8df89feb0eb42d9851a9fe732cc0b684e49fe3106c70c4eb7950a1c8c75b414f86820e22092c14f024a05e2652c5ff19493fbe0d38e869fdb266c45289a09fd70bc417988f69fd325242fb894a9fcf2d8c4a04fe59342261c63d86249fc72d8c4944fe1895612a45974fdf8a4a17240994fdd88ce107c3ff87df145d3f6e1dd8a2e9fab1adc3cc8fd49fb30ce414d83149e1313ec7844fd785d60bd447c4fd5879e0f441f9844c9fa70ba40734fd18db2160a7e7c3631eb13b0e1ba8ec29f9b13045d44e038c12380a7e5c6010a6d390e72183229f9309441b04fc7868624ea5d0cba11e4d3f1652f862a9f87259c22389529f772c4c49b4f459e8a09147dd4faf9f5e261a7e0cfc1113a24da7e0c89d198e248231bc63709e53efe49681a7122d3ef649b896d130e0fac4844fbb9baa0c827dccba9130d07be00a81ef0d1127ae2cc89eb18593d6e7ad89269f6f17a44d44fa39f4625ba7dac6d90b093ece1a18c2c9f63089c1944faf894225b258bc4a1162d3eb635387209f57004c11081df03313ea679d85689f4f135c4a34fa583ca0b5a3fdc28f0ff53e8e4d484a113113e8616582c5060e03227cfcb63129d3e7658a866e9f3719bc1998b1312513e66199834312513e5e337866b17e61664532894c9f2b00ec0b84e09930a38244a24f9386d224fa7c8c11b071d3e3e344868d1eba17dc7c14a1f8c96287c6694f8d8b32189a7c5c32b015e0b2a7c4cf570d113e1e4a680791271387670e89389f0b1e244024f8386d225227c0c2df0f523dec01b4f7f91fe320c48b421b86360c5c130821a9efb3a6c4da4f7b83be0b7a7bcc987139226127bbc0bd00493dd662d88da83573b8c0d54f73804a047c59a4f71851e2472682cd0511013d9e4b48f6712e53dbe2c682770b213db60ea81989ed7022430c4f69837a0b127b3c96f09ae25aa78bc9831e2e26227b2c33906353d8e16c82d7006a077c4714f6186d2251a7afc36912a13d761b4894a9eb7069c49e4f4b9e9619bc5ec8bf29eb31a2c7abcf570bda17a44cc4f57933617dc4d04e4386e6390a7aac15b11c53d4e4a989670afa25ba7a8c96d1b9625aa7a7c135026e0b2a7a6c94100f224b27a5ca65128d3bae13e8eea9e931a845494ae195c222727a3c54f17c13d166ea82ca94f329e477b4f4387fe0ed27a0c9490bda2532424c95100f224f2000c00110911db63b683ce9adb0a6c6b64b3f967e24a25cfcb9f12693cfe2fb86929e7b167c4154f3b85fe198279cc9a50bee267a52cc94b128e)) (q (ReplayFast.packedGroup 6 0x12ea3bdc4f109f217e609881788a170f6c2fc858287631c8c51a8e5b0cd61174120811d07f62cbc35a80590dd21dec3f98d63076203041578cc10a161dc21d8c00b014e38041d84d63946a11741fd875d07560e742db8cc10182029c05287710af23b5a660ca3508ba0fec699913d0d49302600580a51dae12145a6c41b07c12d2e1478447007605bc27287c30f8a1cac3c28bbd16fa0f4429a8e5495fb358c6e6445588aa01ac14a468f85f60372290c3312239037606e8b4b1b6245b483c915b15fa1484347898c8a4330246ca866b105e1f4c3cf84c312ca25544bb897b179a0eac27f80af169a1482604c4c322c503768ad8b4b0aae36c48b6907901ba259c4b9809b11fe05bc27087c10e462bf48b240dda2b62d2c2ab916d20f245bc06e868fa0f2456c4c18db122da2bf44c3916b17b103762ab915b20f245b45a5916f01ba28d43cf87c1105e138426f866b07ee155c8ad907922da36c45a5916f0f3e20bc3378241146a1f047ba879b0e8e026c57e91632076120c1ed8bd90aea229c4348df90d1d2bf62ab8469198103762ab915b20f245b45a5916f01362bf460483ab120a03744bb4c0991fa255406ec16f1cb2138405787c101ba0b1a57ec09b08ca02bc346836314ce302469d8afd02f545be4c6809b121e457c0b78bb909c12d560b7803b09c21f0c37a808116aa03aa8b6d07905f62d2c8a3516b905e1e7c8b4c96722cf26e422e516592d22f644b650798aae41e28b1c9771302167c4bd51619cb211848afc9630756265a8add15b0aae0bec83e4aefa1ee2bba8aec3b50a4d456e2ab8036a2b313bc0754a338ac628ca8abc4c30af93da67b4806c9d6316ac75851558d02173c4e151539ab227da8a8c0d71e51453e0e0806ca29b069c2d48d62a2970ee41dd89b6a29325a44bb848d1305451e5638981131a12344b95145926625dc4c19143891a2a6a8a0c67f0cfa0d544e1513f95121dc455882c1053e1a941a08b2ea0a7122c24690530cf9142e6f9850b0b6d44f6558829d0b6e14343b8513b8ab6197a89cc55b21f544de1d58a85146a33cc89acb5508c144ce27e8b6c993b103c25d436585060d9464e513185da0a7c05982bca25f2a14743872309fe2d141568770886b10ac21a84f8938b029c08e89c484d70a54135826f064109c6856808d04e22be431c50ad989242b2602c7a1146a1e1c3e083d3180a1392896c6970cfe19f4895c4b5143508a62e5852d038206ec114840100d93f8689089709af707042944a4591c61ea4522413d8aaa36d2087c13d021e35ea407c013101d386e2d78e1a9f433d3c7d045d58baa18f26d7c5510a8d0cf66d78fe1067944a6082831a84570914115510b837e0c0c16245eb851a167431342858bd60a1277cc1dd1df1034e069910aa24f066c892c0af1cc1448e1d58024a24325841d589949373259c4dc8982a23f40045dd89cb065e0e1a88ec32f1395291669c8a451aad446e2508f9a9e7b25c44b689691e7a25ca88cc93f167e13fc5ba4ca7994e245a88bc95f164a264a7e1cfc312dd42f685e8966a22b231c6e088c2a227265c553899ea22306ec296510f87f20fcc26f510d934a13fc4cb4e159b5e38546a2510b85f20b62884d1091279277e32589df15f51aee35d89a8a21335b44a85107934626542cf89aaa20b05b41c4510382de2412880c1dd052d2c0627f8b00a1ff0b8c47b50fd93362f5c48f47db8fb62dea648c9f11922070c03583b4a1f7077417f88f591ea302277ac6970cb907164a689131296254477a892882f70714423412f825e05ea840c4ff210107860f08012a1f316546684431886210d42a350f784e209b42a450f584e609dc2a450b9a172265a879c9931216248c836895ea1e30eac0d389148b8b087c2e2858ea1db3a1c87650ef92be17a44ae4c4d80d2313201bc0370072152a876ccf312b943ae4b785e912d943a617f8c0891e3152c4788546a1cf1524219854aa08f411c4ad50738d36158c83950e585fe076a86ed0dd121d438e282858484870a54121824d0641438634d8e3884a7094c293840300d9437e2d7844317814376483890b09ae241286dc5a911d9436627d838884a714ac1298526a1af0c246295045a08a25aa86ac871115e239c39050d390d2229c46f87209a3b267c68e8996a1a3158c61d4fbb89423eea13ac275064d037619580dca19f190c31c8271052943362508aaaa197167c49b50c981b2238a555caab16253eee3358b131f76167c49950c78d2a38e2862c0bd01d5430e4a28967120624c4860c32d161942fe5ae88f8a0b7416c49f50bd930626244ab8dc3130d42ee17f8c12a173269449e89a91b0e249a85bc987207631ec27141db86e6076a85ac59716f541868308938a1670bfc6294adb81ae2b6a858c035006e0b6a857ca57164d42b657c86429e3b06fc78e50ab86c6084470f5055a0aa26222f0c06900ce1782854c1bb2051429e03381c110dd42962b090a3860a3a62850cdd51bae0b1c0e080c700d9320e1a18c82a13f111c5dd862aa13b1b14597803f034607ea84dc39b079d3fce2ae8d8c850f1f0c3ff862b050e426c26484c7136a3fcc5dd509b8ffe1f0c2718691070218aa643c9351266321c49e50998d1a1a241b185e51169276651a872313b12e5e5cb857ca12f072c69d5095961a2412320c641172b2e5431d50938bce) (q (ReplayFast.packedGroup 6 0x34fc34a8e21120602f44ab86751962117a33ad04b228a122c25c8d3f0d2a31d47108903017a0b9433c867502ae010c22f879b0f421e944fd89d70ea6439433d8a9d073626e42b085268cf70bfc322867b03362bd404287ad0a5a075c0e34a9d85fe262482c8aa9130615844e28297130a072c54e4aa9853a0a7c4c488db10ca228c4fb82ad227226142f68aa904b21a2c1dc8e3a9c432624184847b1c7e26142f6868b06c6322a63ad145097234fc34a8e21061211ec71f8c74a2cb1f4c3cf870b13ee0ac42314e21a096451448180bd12ea12e469f86790916117c3cd87471c41451682584b91a7e1a54245914522ca45b454d890aa2db122c25c81571a7e1a5433a904b228a45948b68edb08ba15848b7c39b0a4d45b651a87c10afa44728b2c4c312fa4594480516b9bc625528b2c4c312aa378c3e1879f164d451682584b91a7e1a5424581e9061211ec6298e3f228a308c261897d12aa25e48aac5ed088e0eac27e8d790b5a16ac602845ca28b3e24887d099010943de4cd895b0f52263a858c95f16f2264a825c96712ca12e469f84c30d2a25bc34485ed209541762be892aa09744e44b54fd5880238b276dcfa11db644727d0d14512093b6e76d89390f9a24ba76dc3ab1d761ea44854ebb817a05bc6f084649ccb24bc4ba8a9b1201390e17f913a9a7f34fc17f866114e211ac16c48019002137a69fcd3f1c73259c26189649bc7111c5e54d3f8972055c2458de30986122c71c82ff2176262489d8c2322d226143cd85ed13f61a2c69f8ebe9bc724bc4ba89551c7232ec85d897d120241746114db380d2313442783229b17259c4b28fc300f9355e74b8e72806b00d470b4d539cb2117407b80bb016a399269cc60106de1a2a665c5070ee123c62f48908886310c44784c338986255a611c983098625da5dacacf10d12e56308801295d715248738616810f17a44d340858106021c04280128b87170c229863894c307742ac884c948b25c424b897e8c1b1834305801293e70fd45eb49e985f2322a08cc881023117e62fc84f0938b3be401b81dd135a27a40ad82da91c7158487d48818d1209a4346483ba28227f425b83570d012076531878716fa30cc1e748158b8e19f429388138816274a407c2ff12411e7623b8ef4881f1a0425b89f283df0a9c19682b903de42447df42499b662462102c6970b823ab425a84b70cfe270c123886b0c0e1e720f7d09512d107ae1d588fc82af07ac34a815706a608145e3824905f60b1c064906b0bbe0c9c11381ee849309241028bc70bba171c1a981eb02ae41ac721809d0376195c4f8424986a6091617d82c6840b0d4c3d68fa1032a07ba0f5c3530cfe1a0420787450f5a09240368fa1026a06540f5415786a60c1c16282c7018e055c122806d040a19fc207868083df021c042808303dd08161a98307058a1a5c102415786a6055a102c09b025e0814019415782ae387a406c7471c451fd63e0875d1c451f3624687a98afa1e9e4208b788e8b0d4c33f8681142627f42ee812b1e9e06ec721453b8b52307229ac0910e8a334a100c09b025e01fc10080328a670d6433f451392b2165c4ae4029984625a2009c7a911c6004c01487cc807312a42d2866a8053332c2f288808027238c3d48b1100250056887845c802728ac346868b14ee144c29a88130c02130400981ef1aa600546ab82f10ca6207c3c3881900721e9c01488e308ea11e440687f50ee2236401d8533099a3f5229ac1ef1aa6004c00a8d5705e2194c28988130d16180434684c114ee28ac40f878700721e9c01488e30a7614d423a8479101a1fd446c84cd0ec700ec7ea453b802620740f78d530c8a00546ab82f10ca6207c3f0853b0026144c409868d098228ac82588230cb2298c40c8723146a00e43d387630052238c3d4847505be11e41bb880d0fea32a446c83b900763b6c40a8e591cb63b9c0c180f713891f2655d85ff083e14f2032c645053a0a7c35688e900ca1b6a3d8c5c71b151ebe41d91408a9b121c1f8866a802b238c3d48b11002912b63d783fd165e12b411f8ea2802b004c01487630f4e07bc6a98a6114f6005440a854d03d229122a6c2e71ae9005647187a91622004c2a6801500721ea439c854f0f911536575881300261ec439c854c8f630da43d8454d95d6204c34c854d0f9a372c40785c11769153600980390f52156439c854c95d73aec57586870a252bae47187a916221a32530c1ef0c96354a41dc85b22a91f2651587cc8def0a6c53041ef802642c40f7847b0fea004c40e88e30f52282469c80bd08ee204c3e48015101a111c3d3876305fe355c0b7828f00762bac37b86f5177a1e1c3b487c30d7e395c1e8883b1d9a138c0c5824104d20d045e741ef802600e44718475098207bc3e4c013103a2e5417f88e30f52282469c90f70fea02f41728013103a355c47187a9141234e44068de30f92157464850f786022e5600990b0904b019c10f8e5c8f6332a43d8445588aa1982320c30501b9115633185630d41071e0e38825040d093e3208455049d2bbe57790f70c1a2e5289eccbb223b24ac47e89551daf1234714c4c31535380605d845e9b9b0d8c84b412f860e2e4c6458153025d36c622380ef19a61e2c3c286590ffe3b343438e569ac725944c0914717a900de0ee855521ce3be401b8c071c524322660c40b1e9e) (ReplayFast.packedGroup 6 0x13546548b0115e22a4a102c6951975018e031835d0ac6080c34a820505f62a4c43b817b032611ac50447d788fa2b2a102c69516fe018e1ae85570ac6080c34a8cbb00c624cc48e8c23120a0b8c65480bd00460a6c0f787490ea22b0c5218be108be122c75640638d2a32ec1ae85570ac6073c0318919125e41b448041cf926a247c836890680c70d742b1869519760eac27e8063122223dc05e84610f362b0c7d08ca9193e246c24584c31d75018e34a8cbb1e7e23e403184d5091a42b2031c69505de2f7c0d2819f10a2223c46384fd126232a44948369040a31b449b87d716a6018c3f18715039e14dc34982a3099a452a031c2ef00760eac5218a7f0f121184692887b00c51f5e177803b0f9e1f5c4fd8a4314fe1a4c0e78d25099613346df4bdf8076214444784fd075618745108bdf147a1f3c3eb81cd091612542468789193e39ac43d89291e061e5279fc3ab20da069c37b8a2111f61f5c64f8a4309162de20f7c29b05ca07ba691c965170f25045ac89668173234c42e81a705d20a9c01d861d0cce1354261816f20c6327c24584e10f861f4c37a874d170e147c07588d117520ea405c8ca099b317042c74c6d86ba155c1028b9e96032564495893f122a1bdc4ad4a3b92d2250448b896b0dee24b22f1c48d20b1008e4948941128e244c011893e86bb1a5432f82e10cba431c1ae85e30d020cac6368c9f0b8216541018f3f08ee348c23d8fff20be336451d892d12da2c044a04a3b87563f043ec87530cb228ec627909111f53ffe82d89529e7f1a5432e90c706ba178c6368c9f0b8216541018c4308ee3cfa7d0c9130536244279fcd231a5a130c1b489291282450c47d4d2d86d2250a51dc931217e24a233acd2d1265178e34a865f05fe28ec1ae85c1040619d434a85d910e604ac2f1805b091616546218fff06460d8c6118f3f1262246c4ab8d3f12053cfe7d084c31e7d3e864bc8955160a259279fcfa112d63cfc4b64fa1a23a2c148578a9b120d308e6118fa112d13ffe7ff8c65129224fc5828940947719d434a865f06ba21cc09585d9040617042f1805b0916310c8328a3b203e3ffc89e8cd9215e0a6c4a0906d11f528ee1ae805b10e604ac34a865f20ca310c33a82e10cba176410185c10bc6122c2ca8695147541961918375059e18342a44a3b9a4644f482f8cd91476419266cc911122623dc66c8916a27b44f44a95065a0ca42ba51dc4ff147625b2857c92f125a23e4856c4c307562ee47745065834e14743eb87d914861d4c0f78b791281348e4c3893112362bcc5808944947728ec49b8c51125528ee51d892111ee13fc8574a3b834e28ec4848c5111f919d634a90708c870c14163435d8d2a19f433f81370cba0d74036824d0c8613b4691435d8d2a04dc03584b5080e433c33a8bef06b9080e34a855d0ba2419432f867d0cfe04dc126806d0816101c5f38203219d204e409867c84e3197c1018270a0cb17442ae86950c86197433e84ed20ca348a138d0ad04e214a2774c6bd1261361e4888e57125521fe6c3892f1b0e312c1b5836d111e231c2cb8b7b0ffa1b644f688d507b626d439a8ee9034a067c10c479191f221fc645441b9256370c49643ed8836086439d879100f613341f64ee989fe165c7744e759246245448e89171232249c49083ab1ce9326e74a80690262326a8c6c9210b3e247254bc64b152e29228c5cac30f9e1e6c4fb82b3856611820f5c1eb11fd41564a2836920a946264a68947127e244c6d88944a30f248c4898b6512413e4e4af895d1f26312a8c2c5c7198235aa3adc31d0eb6121a8c1c5e510d545163408c9d0cfd44b6649840f00b644b26d1d1451b4546063958785177a2a728bfc6630cbe11dc350517d916a021281ac47b060e15842a980d700fe27a47ef8e17032e40d471d884294f312344a18b6512f5000e53c835b13fa000c296517b891a24625b8c56116e109c6138917984960a527a7d0ad04e20a5253cc67f0d0227f42928f4e8ca729e43295177818e45d617c82c69983330434142298e8a171c6498a13000604dc11451738cfe1a042ee89c29af717746bd5171860e11f46724f8989863e228a7d14f05891cb6177828f06660da43968ac09b17334c3c387c51b1531be2df8c6e9b47171c509867d026e01b4128c2511b4545b62ad8c3aa28b173433e913f93c2102c3d84081833602023adc7430eb523d60ee855911e90b7617e82dca263214c217858ea257089c2938e3b21d3214c6d040c581d203ac05180c48c13181c3048012a0bb2f7415e802705820a7c1a08dd8a0970b8c0d384fd150a2a245c3851f17ba0fec1d2913e9e5b1a5c7384ea39646206454480bd0b5a009405e82ed004e146489882c102423762725c6970cf905460a9815105bd0e8e35483a3139538ee2c7842f0b21100e2c7859308060f926f0c2fb058a0b1c5e4906b064d34fe836896699630d0c7514c7586e6392a554c08b1e592a761478bd70b2a14d23d6cc932256103a050c7c30f821e7c39191610142396a33cc679098624bc4be8157060a1a8460989551ac6308a33cc67902ae0c143508def182644ec3d647f592be258c4ac84d712b51eb687b8a9f121642c40b78de08cf725f46b189768cf31a243468d2b06c643a233ac48b0972055c69f86950cf219d449c8931125e130c3fa905c8ceb412c8a2848b0972)))) (q (q (ReplayFast.packedGroup 6 0x15945b484290bca1a5c7988e751a4e42e41a18f351d0220bc6cc89928263155c04281e308ee301c16b847301b2195c5b48131086a10ac2fc41538aae02140f184771552054c32b82db08e603645b4827d0025054e09881531d2905e6092808503c62d9c2a484730bca2cb4603412588ee010c04281250d361a5c0bc82ff03ae42cc0e381991ece321c0cd90dd017a101c4b1915f147e3472203cc871ece437405e87f506860b9416087511486118472c83ab12ed05e60e78179121623e4483890f11ee0d0c2f6828f182216542cc8427121105e60e7827f080e26a449e897312c6249c05e8179067e068c560874b058105e613f81cf080e26044b98963127a02f4493803b089e12f422f8495133e26a42f688f310fa2cbc34588f311760d8c1b5836d18b205e225ec9a9051e267c2f688f31176260443e87a1177a298c638868b110a18ac56084cd06d61b5c2218c68889f349424c89d50de505e6042804508ea03640bc8f62884f109c0424407810a05f4203844f12de25ac48b85ed1d0216542cc842712d9113e042817d080e2c7424b8f0d12fa24642f68e810b2a16644bd8427844e36842c78e3b11060f9430c827d1b6611d2203c8c7111e214449a8939125e24b449589111a56125c14782d11aa61e7c41788850d16386c6fc42d18b620d146f341cf90923d340e784071f3620bc3cf8b2720ea24a213fc27f21fe23e213fc2e505de24420bcc01303be0b8432b82d102f23eac1108dce83df36ec194417982f2073e47c807911f505e67a68849080e3e6c417874d02f227c40cd8195196209fc80b892882f3321c0e781ef1f4d049623b866105fe109c214847501b20494098806308ee198417f865d084e11d406c8429024a04c42ae801305c202140bc8067039222b47d5835d17c2081451d8b01038a008c21284070d862d8a212c93d124e41b44cb41c5959623ea0bcc1790c6e13e422984be82633a5464d8178824b11dc33082e10cba04c427884f508721144212844f0856049476f81790ad20ed43408323109207147a684971202101e24b8861113e235c4978da7128504c623b866105c2197457a813102f213e422884070ad2000c25f4131891612dc098812b026e13e421a8323087211442128569038b21247cd8831177a07142c6859521fa41347c341c590923e6c417872b0bc214b40cd81c5120e266c4ad8ac1123d07167c38f07038a2f040088e1c884f0114213808b0ef510a623a82d10cc1106e4818945203e0cb405e8a39161908164b5820512b50a66487893d131a2a6c4b9427f84fe0664125829886bb0214111840285a7260c4c385971311094649c841b126504261ae896c800704241db82510bba27f42ed84290b2a0214001855308020834031820305a626244c3889112361f6c51742d380c608342008553010a000c12885950bba27f42ed84290f62122c101810908e6319416986571d7a3d3422cc48d12850b4e0318f570b2a198416c867706c627246e58fe48213018c12885db0bba27f4214845908020f9c29285950aa612f40428003041a0b4c32b8677040621046328f57139202147f2904102123eac7e6843693931ffc3cf8f5906c62efc0a142d384a217744fe85db0852165404280030aa61004106806305a6122c3d8c20313922f7c3d88c4512fa25bc7148938988b3c1c2238625100a1f1c5e549c99312240c4b388911262246c05e8b7b19ce117a169c66104a217744fe85db085214942ca80850006154c200820d00c63af41018f87192e27242608475019e0b4c0cc8211188a01e44a24c459e0e2f7c22386250ffe1ff437a86d921c63ef24e4cf871e0e3ee45ef84470c4a20143e38ba9216d10a60318697138610a43404251810a000c4e486971c9619fc25a82511385000e04e81bb0cae000a4e4c401041a272433e848b15ea14b40cd855300c6080c29a89891206259c4ab8931123602f4601cac108be290c397453580c614d24e4c5530802083403186570406210429acbdf0f6214d44e44bdfa23a254a4e4c06312fa25bc49c90531c5114d678385351232306c4904535888e0a3c72b87ff0e561e1429a4841840626244818967130e224449880bd05ca1a2c1b182d905ae033c0e58c03196e27223d8c90b15422402200c20d00c6171c420855317be02143d88f431ad620dc71d858f07ca18640348401011209f40858fb1207d1ec604285c70f6236841da8af517f230c25efc8410452195c578c09d0109210610686958b8e149c84488031e86055c6c44203920e25e44cd896b130a256c101848d0d290a5e0579038841b08340eb8084841b158461d806305fe010c106829704de333404246959082378a1aec90912f631cc49b4203920e25e44c28c73126904260848c450646056c23a41439286250447d8c73125102e61ed8e8c80c7018c34a80b902ae2a4c23b8d228173018c4a980b900c60d742ab8563040628ea05cc6951976018c1ae85570ac6080c6548c9f12ce122c42e88d3113625a44b2891712d623fc49684fd1f7e38e405c803b05de05bc55d84e10f861f043e986f50fbe1d742b380e9090a050c0324acb920a23dc37b88f8839f263c0e7895a8d872f848238b9f1fd23c7c1d5829b20b1081649a898f123e252417186c280c7018c4aa82051596255c88e815716b224fa565c35d0ac6018c2ab82030d2a) (ReplayFast.packedGroup 6 0x2a4c24b8f9b1252459441743c588f625241e289511f4e3184868869b07a90f1623d83c51e5a0f5243dc6b312851c260848ab712890f1608489451286018c5554109929204247968950821341cc23e90b31f4d01964a4820d1286018c084891312522504031894d10aa232c44986971ce2368c47d894b127e1414171828f0bda00ec345844f06d60db403283a7073a0f143a78709110a0a7c7be43c5977a1f8431583c5171d019605e84610f361e844fd8ac30f0e221443d8064956f250c555c4c30bc12aa6211825d0dad2a862d681a519e51e3642a848d08be19bc08e845d0cd60fec4658241165e1e3437e8485090602941c9810300ee05142ba869294f3123422e839b0d1e252449f83ab128e3fcc5d4894a80ef12142418c09020601dc1f04a75895629c605d8808947f2d7c01c8b2f1bf238c43454a3b9c5e3eb251cc5ad067e06a46ae49d58bea273e1b5868a93930b9c3268a07137923de59e866a915b132427d84e09123132474843b1946a0ec472c488385d6331c28f8f13194209045414841853e02dc15e43a39a32147428d81a1074520061e2845c8fd3456422f47db99c629d233cc4d50cf1113e05d844e8f63407c861477b89fe424a3a5c2e51961142e282850a8d970bbc5a546c39352249c56089628cef23fc4808e5b121d172e74b8e5a8b27171c21a89ab133e26044b985bf13521654325881f177a164c2fc90510c49164e2e385bf086a26ac4cf864b103e2ef42e5810d0b2a26a44c088f3117621f48288f21110a164c313465b892a0e9c59a4637985e1b2a2fcc49507e62cd22f1c477216501e64978079128517863448b8d1e8117767398cf11061164e1b68bba8a6b0d744854435886a03ba292c8fd120611c465641098212251227cc98d02de243a25ec1bb033112e6261897888e3240c2618900886b171c2df82fb1fbe0bec8bf44319e1a25aa215c2fd138910a65168084884b192c212881e884f22e47cc882a884b2ef4713441b836a3db2203c4a90686208c32c8819151229ec80586d7117a1c34256817086bb11ec1ae43d581ae0c04019812f1e510d760e3899b06ba0a6449c80d700fe1a342608475010a220c0228433032e372c2c989a086bb0a6449c836301ae299a14cc2a701dd08162488b128407376c16041eb934213fc2f1897c83ab2adc15c41cf9aea0d0c3f441c78602035c5698084838b05b427141799a96148a0a9c4771a1d04e617f8e3e82631a5c41d410989aa31947c38aa1128503be0018085060203bc56d803281df11ec180915080470b8c4de8343229a20ba001c0cb004602140be8003127223e44978931125a24ac0bc8447091a04246f1820d0f861f148c089108007032c011808502622f7c0018c2301de04e471c82ff14e228b209cc1090756240405e84610f4a1bec1f580cf03ae2dda001c023019604c45ef8139041a000a09cd1470272054c2618d95155624020a9c29915362c4c5cb890a8273451c71c89731cfa3d4a077cbdf184604e447f8e39122e03bc4b74139821224048368918821312342618eda800704c40658023080204244f880030aa61954235865b04060b641b181390f62165429a413989163af48318a791e490426065813117be066c13f810912fa242c76b896e8213042447f90eb0272245a084c447021202f448088f711e2123426188011cad0426084879b0f4a1d1c3a982c106560cb40a9890111f612347114153946a1f043d08a63088e2f2c560917a8213117c084848d0bd2240448c81399cae201c56041318196008c481896712ea255c4c480bd01f2263409c891b051e41b461184011a2204c44f8819b15821ca43958a350ffe118456a86268263100401180cb026104e609c80230196259c4ba8903017a03e44c682e5008602141069149137211843d087a513ae1d4c72082ff03ae066c0e381988273008c065896712ea240c05e80f9131a0b94042845f08361e843d289d70ea604e41068c23137242f40eb8e41044e273a09cc02312ce240c05e845f0f42298c065897501f226344c489571236054c2008ac1033627c4098c0030aa6196c42040f9958e3a72065c023019602140be8063228e05e407c890312ce25d474f898c81f305f40318179228e03e447f8e39173625ca07cc17d00c605e48a380f9121e365454d40f982fa018c0bc80f90986433448040f980c62f7c0be8179228e399407c813118e634cc22e8ff10dc22c4c2ae8eff13e2221c1ce8829106609fc0cd86ad0e8e1f1c0088701090a13840b3810281f3018c25c91470f3628d43cf87470f8220bc241848509c23e6c4dd866f07aa03e40b085950656368409c83271f7606542ae886e82f3451c463888f10a223e44978931125a24ac49e84c31dd21f0c3e0879f0e46354c1a2866e82bb250447d893f122641b44a341539206255c48d8d3f130504c6593845d03d62412092c90f12e610944b1402388ee0214092846f08e2134c26880230eaa1e74218866305fe04c2011c12509a2134c0098471010a008c0ea8b768047049426884d3002611c4260808504fe054c2ab855d1f023b0c13e835d17c208140e28b8d0045054e09284d109a611dc0ae85690006054a0aec12509a2134c238846f010a34140ae8c0682a711c40428131839e3b0c7c0412588ee021409281e3227205e42ab855302620d8c0a98ec30782)) (q (ReplayFast.packedGroup 6 0x130c2be88b310ea046262ccaf3189211ec23b852522d625f2579c0ef08ee262462c85a915e611ec630c2fb15e1316623b89671892199c23d866b105e1e7c62c89751aae45a44ed86a1197e41c262cc477189219ac4188bbd13122dec48d4c4988ee2b1a622c32b048930d6302858e91ab17a446a4c2f86d631f20c7c78d0dae38c40c74009818600248414c23a1ea307c31e4bf18bca188c5f8854e8ad701ac2ed856a95df451c337424f95de093a5cdc97d0a6a31cc49c4a67935238cc4d2456981de11dc2b490d7006645c404d80d714ce40d47e74569838e03bc183809b0ad22e5e56d80848be317c48434b7784fa3d525aac2ef19192d2e24b8a64967b125c6a94ad5920202f44b2488d9d6e1f744528dcd1b950ec624b83b082932cf4333888d220e192c0a4836d0d1a13348b1414997362c7c0658be1103e1f843d688190e4605245cb8b5f16952b4e1b690d8959739a4337488d911a199c8b1847b08ee2d2c5658b77158e05bc0ae8ad505f602846f8488d81de199c8b1888d05f62a4c519869b231a2b4c0198b77025e130c2488b5515952f0624e8c349737032c5e04aab875635ca0a4c5b30b4a2642065c0cb155630bc0658c2307820edc59e888d0cce274400982df05ae095c0678b9b01ae0b842ab85591596441c8c6803b0ca22a0440f88210f0e29fc1e880e902920fdc52f8c44985f032c61183c1076e2cf44468667185e274400982df05ae095c0678b9b01ae0b842ab85591596441c8c6803b0ca22a0440f88210f0e29fc1e88a770d1a03a41fb8f09188b045c5cb4c2f81962aae06c81e5980e0212065cc230782032c446866706c607940098375188a155c2ac8543220e46345698c2f0ca20a0c40c88230e4619645558669070d31164e880cb0a9107961b180cb04ae07941b98549185f22343338559185e155c8834c2f8cce2b4c06586511032208c75587230cb22aac53b866907fa43645cb4c2381962f7e5b4808496231344269801281972c44446860d18462ddc26986670196441c06c847522c6021423c8b4b180e2f7c327849706ea404c40c4b11911a183406c85e51621308e33385e50d66458a588c68b0a8a2c42065c88d038e1a3c0654c03807632125efc2f315952f2e31d8c490c352f064c7859f13312efe632806497370f0406c81e183c202125bbcb7713052e5e5c989910b6a43525c9c5a70b3e434a5bbc59f130d2d2e4b6859f12d12cf64ae859f12b12c2644c89e895a72b4c7988b09124e0bc41719107127a00cc5804b09a31a2b4c17882e3220e2b540198f3116032dfc34d812e95a72b4c8c682ef15952b56865893295a7249c177890e959724242cf8904957720bc53d864f0d1a25fc261898a956f25b4739897a95573e5c6fd8f4a94072cbc75881a90a45280655d85ff1c8d0fd602b83fd07ea0e8c663900e91ef192c50381588f5b17fc511478d899a328a277c3431cb5116628b8dfe82bb02f407c40659402253422c8065127e071c47d878d08ee04e4489815d0aa61e7455e8951078a20c47cd415d927e28044a6894712820eac032878d08ee04e427784591612254434b8a9302b91e360329139128224fc3c689470756280403281c7231223ea3c6c9450f5a25443c68942903b0d8c01b478d9402253449f894109861e32277c64508b2019427789470aa620744a290770f3a11dc4a88139157a09fc7cc89f11252066c0ea481d903a130c4a1481d940225342778947127e25043d689510f1a250a3d6ca01129a01942a98803103a252a277c4ef128a250449f83ab00ca144427f894b2272280422c815d08ba1e7c41788f712a21a5c3d6415d80ca24a40e3815c89df01942779139122513be49f8a01129a250422c80650756111c22e87a10f0e334c2774a01940223ec55580650aae37d2500caab00ca280c5004aab88f611dc47d8a01928a018c4a8894108b201943479069125121ee6f183c50f89116622c8940903b17a443d41c38326070a277c1c711f5116622c84ee8e1313247fb46cb888e2eec84f862d0bea1b5c75844ef80ca2514077847709de251c2a98abc89df03bc4a2893f09160eac277806508ee343c4899079129a1a5c6498615129513be4a8849712850f16177803b14c6207463c8ac08213118427780e680cb250c4a083c50212125c2468951128a019434b814385f630a2084ca01129a24fc1e28949021225140a1870907ab11ec1ea4143928223ec6f186cb0f86244c3cf814314f30a5c22f41099286250408482fb14f22aac1958e5b1bd62542555c10905f628044a6893f12820f1437582c71e3a066c0dd80af1226385c60180d711f529e6417872b05f628044a6893f078a25242f6868b06c611dc4f490b310ee23ec489816183362b02084ca01129a25041e2892900ca25447cc8b13105e20d43cf8659164e23ec084891300660a3c1718161071d28061e2855d14021d544a24a01928625040318951092e2aac2618a79146a1e7c3e0882f0d1a28042704aab928213544a1806312a20f142ae892901f202f46c988fa94030df472d478d891a15f43e187c10f3e1c8c3ae878c8bc31574500416182c22e4a22ac2ff08a90f164a08943078a23ec5558945091a130c0b78a9b09c224a43e1879f14f21782555c949128625044a384fd127e11dc5558fa712a21a5c7d48ef495570eac031869b12a2) (q (ReplayFast.packedGroup 6 0x31741fe8e2b185a2e8c3ab8a8905362f6c15f82ed0036047c35a86d30e061ba439d8009148b02dc3b8827f118b0dbc1b888c5225109fe7ec8a6b04fe23124ffc7230672092430e866f18ba0ff47158c2d17461d5c544829b1cb61274522885d0d6a1b4c374873b000e27fc5ed82bf05da00224ffc723067219bc24e8c5d136f0ff45d1829b136d08c619c829b062e38641308230936f06143b846779cb6226a2f0c8b710f226da0c2c23f1dc6061213fc075020909263ab8723053626ec1b485951fb2084454e827f0a2205241248c3512d613f43b8424995121c8c19c829b1c9e2c3472d8a890e460ce4333824912ea41cc33b427f8e4626ec54e861d05361d5c1b48d6516260ff45d18a6b022a2a2413f89ff0da61fc42db8fd90af6315213fca9d0e462c4c171827f122e1c8c5898a9d04fe0b941708563158a23fa13fc2e515121c8c19c86670536393c13f85e1212a240c34d90ba8bc341cc8a3427f85c60a9c13f891d123611f42f04a9d8e462c4c3ab836914d604544dd83fd1fb20a6c6b28ba315120ce454e801b014a1b4c3678b2f0e361cec37386fd18d226f462c8bdb05ca030c5a5810500ea23143b84c59830231640d64c6992de2c3429a4c5996260454153830d03d23e1c7d9823100ea17d4082848115fd2a7615d82bf05c60b9400e81810a6a1b4c4de8a9c97472e8c4694c4587361934619c81f0f0e1d925d1c7231746125c46b4bf1838e22fa0c2c51503092e6e24e8b28960f0cac5944af380fe37a46454ab79cc60212559c39307c12abe3258a25944a18b2550c50305422b0a54ec71b03592a1e817867c94431ad436787030d5a0e4c67a4a1781ae079250ac5b3160e3fd2478c169068e2b2a446c97d09862622101d0890b8e20dc29391310b2107560d382e306862c4c5b781d5105e16d414f829d0e9a080c62046958aa61a52407c16f05de03a2217ca8714410f962c78591085e0f9233dc32106ea0dcc009465f860a314a2e5ca1716f914963508a14816302c429285cb135207ac32f815720e219ec032465f9a5214942e589a903d643ac29a80b10f3a3b5c68845cba1d6149429a865f1a5202f41a185cb03d5197e05882fb0cce45fa292c525038e3d5a292c0b10bd2197c4c385250f9711dc55e4525a1d617a429289a50f96125c4bd47cb9a5243ac47885e90a4a2c744d2471d868a36b236ec36d02c63bc232fc8f109aa149405886a10cbe41c4694465f8bd2197c4908525134a008c6418cef0ed21dac3958785177a43bc63d8a9c8cbf149426a86a10bd202c40f4880f0cbd14967ab81c703d643ac2f48f5711e2149434b8d112076130c24684e115361f2c694865902ae3d7489c8ecd1241149647890eb1eae02c432e81eb0bd211dc68890ef098612343e68cef041a21ec490435d96b201920f5c97d0bd225ea058d0eb03d61494694835d01621b7448440b1a1d607ac05885251a52055c03282a10c8a3d5c2a98cef21de0eac2ad85310bd217f443a88eb0a6a25f4491803b05f62acc1958a1b07d20bbc22787af0e521d9c3c18b5d1cd61e543cc80590e3a074c50547af950a28d489a851e8dbb3d5c2a98cef12ba0eac2ad892113421914058906d007634a40ab82fb15660cac7ae82ef051e0e1c3b487670f0a44dc30f83d283d743ac7ab855319de156c2928d2906ba07ac4d088af10e2239c4bd892112ba24241d586dd150a28d43b88aa108c2140428180b50d5a117405d84950d9d1b767ab855b124225741ae89090076154c67783ab13421ca43c183d3079e0edc1778bf083d743ac7ab855319de156c2f484ff10ea23ac29a897d1246257c3b88be500760eac3c185a30b4207ac82c8e6b093232621aec0b102ae01941ae85e912f62dfc33dc69716b23442292cf570ab6154c87585250bd22484677895d20da071c484452586ba43ca07dc48d216102c67ab85530ab614947db8f570aa633bc2ad852509fe3cc433d88b310ea23ac29a895f124625f42fe85fb0f5e20bc41987d31d0e2274607878d031e067c0d2839f0db62cbc3568347093a05a407d80b10db91ebe4758875116619ac703849d0936063c597467b9eae154c2ad85e90a4b33bc79889a1134a24844bd85f30bea2adc4d0895d105e20c441487d3177a1d1c5eb84430a4a146c29181a50cf612743c690d48cf714044738871115e1e3486a86b7136a1e4c68c83e101f6121a292c95d075625b2238c2fb1119106634b87ae87670eac44e41198aa6149a070c0e1076604643e18c588767038441987c718b10466070897d12aa2464579844708f6240401d878507a60e6c39584770cce19ec624866b0b2a058429640e195e6312423b847b18660384238890b11fe15f43e187c10f3e1c8c72c866f015e0cac12280ee81c311ec23b8c4915e630cc1d9892312de130c01d81190f3e1cac72c8b9b015e0bec12282c90656066c72d88330f8e1a34270836301c22abc69d41198f8620bc08c43b388f611dc6248af31866149422384c300fa1f0c3e0879f0f0a1c8c3ae866f0cd62e9c29d82410b5e0cac00f84850906044c1c9841911a60eca20cc44718e639640578245118e244402c803b0f260f4420c83e0986730cc4a988fd0d7a1f0c3e0879f0e4631cc72c866f125602bc62245258a4a23fc7e18d8b122d149622e8a350f3e1f044178525023319bc33582411122) (ReplayFast.packedGroup 6 0x24c04a81f103962f0c2a583b70636080c23d87c311a622fc37a8dc68637456c463806311e6154c04980990cba18bc29383430736422c3b487850799081646d806311e61ca4391820511ad0c1e124819b05e21082166c8071b3509260248073009601c4023806f03de435416688c7060e23bc18d88f30a56092446f452b85d6069c7f786ab1a0d09260248073009601c4023806f03de435418388ef059a231c175831b11e6092447585510a560c1c47782cd118e0bac6224249812e02642cc824886370b34463830711de0bac0248073009601c4023806f03de435404b80990cc623ac18d864d103e2ef43c38765073614b42ca85e90c51198e175804900e6012c038804700de360c86981a708410c6e039807100de012c023804921a637043558bb2860f0c1c479806311d607bc16688c7009201cc0258071008e01bc86a831b0ffe1f4c3c28bb311be154c10d852a860f07bc16688c7009201cc0258071008e01bc86a83070b6f0d0c1718e7721150c1e039807100de012c02385951a2a2e4a166c1ef059a23bc18382c905960b84195908b0ed62ef42db4307859a23bc0f783070b6f0c6c34788ea863718740588d9a860f0c1c45f80af012602543ff86f516a10c1e0f782cd11de0124039804b00e2011c03790d5012e026418380dd119e234c47580b10c561ffc3e98dc311be154c6e942cd85e20b340578093012a192c410882314fe196407588bf15a20cac84542cd859a22fc17a824505950b36178864f10461964845832b05f20b32122c32b14fa422a10dc39b0ec9080e46d8c49203907be10d81ef11de0bc410188df048a23ac2df8cd103361082122c09701321084326819b103e14a45de8c0c840707bc477820311e6025c04c8eb3103e2ef41228c6311d5091618d81ef840607bc479809700e601c4037804b008e0264024824511b61a3c47585b721a616a431687fd0e4614ec46b45b791a6086c10188f303de0914467868f11d6236c250887b117e1a8456442458436091417082ef0cc611f445f424583de41e4475821b040623cc2db908b20020cac19983631196091483b906b06450926512864c83df07bc47588c7040623cc04b809506860b8c2db838e83df07bc1248cd511bd0926463820311e6086c42681cb04920d0c531876b05c6422a124c1a7012e024c0fa41ef83d220dc0cd820311e6231c10d8097012602541a182e30d620e3c47787690ece1cac12481f11196072c2a490e70a9619ec60081ee8dfb16fc61a46b185d610863268a1d1a0d080e21088df0436171c29382031af6200c1a98bc70816270c25d8135156d080e0f4821b0842080c46f44218d6223bc15f86b111de10844758097012a1bf40ab88cb0b6e0da41c645b78436025c04987690ed61cac5de85b68dfb086c21088eb0a2207a404b8099222a298c395876b0ffe422c3168d9b065616542f286830a8e3f542c646b1884223ac10d809701260bc4326881f177a298c2dbcd9b149607e2210c063063723bc178821b012e024c326881f14c607e40e5884c8437086c18d88ee84370bc410d431b84360afe1778bf084ff0b8c4634231848e270a10dc2bf11de155c4758049009601bc0388073008e08c486981e9012e025410d88c7222a1ca43978a630e562a243e3876b0ffe0c6c479883f1196106413f421b919e0124025806f00e201cc023823121a6025c049821b039607e439787890eca0eac469427f871a366c3438f7484370afc47788cf0aae23ac049809904361cbc39587890ffe0f441db827e84370afc47788cf1a0e066c10d433d8d2e103a18dc0970132318a10dc0970126025404c86eb1a760bec504832b06c6056c10d83b707a21e2c32c8384857f08c40f4809701261924326881f14c61e1c0fc81cb0ade024c04c86051ade153a13fc83d1b3508c62a988cf0aa208c447588ef012e024c04c8651103e2ef453187871a0e0f4c0cd839b181a14b2118c55305e223ba10dc54f1dca0b6a0e6c07f117d045679c911281671ddc0e68aa508420ef2007ce6709c100268a58aa4800f1c8c62e83390cde0ff4004823f003a001c5d1875705360da47ec8a6b022a1b4c3f88771047e14542bd85b680132a2414d8339057e006c5ed800717461d5c3918c5d0cde0ff408f80090a22003c35a8acd0e061ba405982ed0ee215ec18a831b028a029410d8104816709245d180070e460ce43378c5d07fa2a2414d82bf00360024288811f001e2b345ed82e106d20b8c6e58925138a2672007c29b0eae1c8c1b48d6480132a2414d8339057e1c8c337811f18ba0ff400d8bdb04922e8c3b8800905da02cc45b89951be64042004c29b0ee21c8c62e81490ae22a2419c82bf0cde047c1fe823100362f6c003824917461d5c1538009132a229c56682351aca22e4530831b131e029428485070d62003c38186e90e76231410dce5b0185002639183390cde047c62e83fd00362e8c3ab829b1a7a2ac435a86d30e061ba439d80090436125c13f4231800e2a241248b33134d001e3918ba3049208c443c861d12e20cf439986fd02b227fc19c8c5d0eae2a2414d8007136e291415f423193fe1c8c30e8c5d0b5238ac19c8c2d0cde1d5c54e8007136e045470c82310302392439b49b7803a1c8c62e8339136e19ba13fc72302b231743ab829b016e1dc4082814504fd2a7639183390cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c04b88b7048a222c098888f03ea22ec10d88a7040a00bc015803101c6224c1a9864d103e293c3f0819b0a7e461445740e38146025c351821b114e04c444781f5117614c418683691b9622bc40180850c6206ec07140a3848a222c04b81f51176081434c80a31165091610d88a70262223c0fa88bb037e340c1a98893048a228c34c8c7f11650916098888f0436229c0fa88bb037e340c122888706a6224c1959039015e025c102802b005a039c37a876916b9091617b8b96840b081445b421b812e22dc0178031043507d604b88b7005e00c40fa821b89fa2cea0fac097116e08140238131111e229c44d8097116e199c017802b107200c434e81f50c9a206440f8a350e46298c3f08b5f0a7e22bc2df8a99113e222c24b8e5b1ce607dc5f6832b159a066c16583fb1711081617082f305e2221c5cb888a8407192c45b41ef805e00c47364131812e22dc1738131114607d4459869903dd07d604b88b7005e00c42f68d690c9907be04b88b705ce22ec1a181ef10321c8c33b889e83df025c6a841319136025c26a8031005e22dc1738bf7114e1a7c153802d0c9e207c41087e114fe14fc1f588af110e03a463288930a7a17940428227181503a617e8b96812f00bc0188097114e03a445984d7154622ec3f186970f12228c44d8b0b112d03a634d88a3026217dc45780e911262d6444f40e9810a03a484c41318d1203a6261889e813321ac113835e812f026404b80e9111e222c017803105c6028c459855d026214fc45784351b1a31bc41b858f0b22181c42941318aba1d54451888f11761f743918b130942226a051c02f005600c42f680a281d302644478097111600bc015803100c622cc2f682e3014714f44f18b7c8133025c445802f005600c404c88a30d3622cc2f6853d0fca1cc45be868b05de0d8c4f488868133227c26180990aba2a7c459409985f641f404240978ac2025c851888e812f226c10688bb0ac230ec44390cd0bc6228a049cf0b111501f63ae848480e7089c0424071811619ea037c97d00c625fa025c4a916710126023801900561c82023c09311de01f446182ff008e236c04988ef00fa230c46988d7091a233c04c901d11be1f0c3e0820d0f3e1c8c4798e591cb62c4c057832b0c86231a023c0a3012623bc0378071009201cc023804b012e237403e88c30d2e1a6c23b88f311d6314c26b90d28147024c477806f00e201240398047009601f44618c13119e434c46988d7013230a446d409987560124025807d013212346028b78812f01f44618093227223ba04ac085032614a2049c0a3118e07bc03e88c3012e024c04a864f1042208c53f8659071a0d8c75788bf043603aa051c0a303de03a404b809510461964102838c81d307bc32740a383de22fc04a809300fa230c05188df207202bc54540a3917e0a9c0f7809300de025402388cf026219444108a7f01d603a406280a30dda03420f7c07d11860bcc45f82e1172d04c632583ab186501f603e88ef05e201bc038804900e6011c02581ef11ba01f44778097012a07d409888f30c9a208c32c82030bca17dc473908b071a0ccc1b1917d1195080e03e88ef03ea04c4479864d0d160d8c04b8093103e298c0fc81cb104619641018245117d080e03f8203118d091604b809300fa23bc326881f14c607e40e5882114fe025451880e883eb01bc038804900e6011c02581ef11ba01f447788eb0bda36dc6cd413180fa23bc508807d11de04c44638245012601f44778d070336025416282cb05f202bc54588be826307a41538131103e298c3c38d07222a066c0fa421b817a234a0fac5d119fa1d92098c07d1a85038e33385931ad646142c683ff143501f603e88f300c623ac0f788d700de01c40248073008e012c46e85ed01c6237c5b186891196130c09888da81c701bc038804900e6011c02581ef11ba01f4479806311d617b46cd87ff0fbe1cac0f485111546072c07188c705c64452071cb2d1a7501f614c88c701c623ac0378071009201cc023804b03de237404b809303ea1cac03e85ed0ad21a2c45f836305de425c0fc407d81c623ac0378071009201cc023804b03de237404c88db0bda366c40287c700fa235a0fac0e311d601bc038804900e6011c02581ef11ba025c04c81f484070d0c84541f58ffe219a071c097012a07d446380e305de22fc46988d70406396c41a8659071608161b189e884070bbc45f82e103de07a419586eb15e6064c03f40e383ea231c0f781e901c6422c800832b06660d8c46586eb1a76064c0f3808d04e619ea071c1f501c61da20e6c2fb1ba5038e39586f5118e025c04980951a0e07e40cd81cb05f6282416480cf015e038c0e641f583d20a9c171834321161da4395911503ea239c1a182e321161da43958c6f0336341a0fac34305c6422c3b487850e5601bc0388073008e012c2db85951726341c0cd821b17cd07be0f7830711dd07c6325848d163507be0f78049009601bc0388073008e07c4869824903360afc0248073009601c4023806f21aa025c04c8d070e521cac54287ff1d0e23cc03188eb0162165c31441f18492066c0f7809701260264467830711de154c0f888eb01620b340fa81cb0a960edc7c28d9a83e30c1c47785530eaa0c1c47782030492066c8ad88c7040a07c2101d15b04fd07c68ad88c700c623cc2a988cf012e) (ReplayFast.packedGroup 6 0xf144188e1b10c20464294839b03362b04397872b0f121ffc6be8cd3076e10f463585e50d16367c32e426d841e24044ba8401041a1a844b28981219a24bc347855d1ede0bec55e846b1c2d083e44590a5125d082e0df8561060a082c107826d10961baa445c561187625942b0820d1302100448090cd12ea1a6c34ac2ff22fd0836077815700ca08345b180630c9201bc05885ed0d2a25e2200c88b1302018c65d84010162224c0ab888e912732ec001488f96c60192445d0bb111632ec0708a930005222e2ae8c4320e22404497888b0eaa25d2445d0cd12c9221e2a0827e910709cc3bf81d0901f1ce40fa45d78bae1a12075c16f05de203c76e80ea90df085410980b88d871b0c487486790ce0f8240dc1b31035219e3b9827e8bab179477c406780ce1754125886e907309c46e441e195ae0782329c7ff0f86292435f81670d510fbe329891c846724bc70f8942800b00140f6c5ed1fba1a22002c7d1000a2b643f54005907228ac0a682730efe09243c9827f0bda22848718005105e20c43ef8a7b177a22943268627030e07b40e840058cda19ac090823307de11fc0fb800507bd20e628285ed189629b413088391f19021e058808690af179477c8f5690a708f409082fc909b05243354087810e268a01ac2f9006920f62d385a503e920e67da87fc900f381c5af81f48fef0d0488247e5984a25aa3edc29703e9011e1d589f70a3608fc0d5402b84e207d2004c02b008e00222f0c0470bc1061602381848f9b011c56647b38056011c51043f58056011c1fa43b18056011c1d84765808e280a3b1c02b008e38f20c7c02b008e063a0eac047005607522f8c02b008e17c2203c0470056101a05cc047005602e2365c02b008e1b2a3b0c04711050e8e023802b07451ce6023802b15511cde023802b1475073e023802b039d1c860158047147d0fb6015804707d9148602385208ddb00ac0238ea28db7011c75846d78056011c82546d38056011c8a546d1808e00ac82e46cf8056011c59e46cd8056011c6ec44ad808e12b235bc02b008e1d8a087c02b008e043a0d5c04703551ad6015911e8d6300ac023909e850f011c01582868d5b011c65046ab808e4272354c02b008e2eea352c02b008e369a047c0470056023a257c047095d1a7602388568cef00ac023900a8cc7011c0158d128cbb00ac0238df88c87011c0158ffc8c5f011c01587f68c5300ac0238c5e8c0f011c0158d748bc700ac6f945cb8056011c71845b7808e00ac61045938056011c5b54591808e1d822a0c04700563a6a295c04700563062287c02b008e279221fc02b16b50f1e01583c6885700ac02389dc8843011c46443ff808e2f3a1e6c04719650e560158d1886bf011c01587da8637011c0158ca4860f00ac023850e85fb011c3d942cd8056011c68d42c9805610fa15fc02b0d510ade01586ac852f00ac352427f8056011c4da42738056011c36d4271808e00ac36b42498056011c35b42458056011c368407b8056011c03d421b808e1ad2102c0470da5016602380588407011c36741f7808e272a0fac047165d071e02388e881c7011c01586cc8197032c5ce40a38c7e3bac14a4097932e25cc8af8a3c812715945ca4031891a2022017cad715f100b639c8bde8057024c45b802b005a226c017888b012e221c179864f103e20843c38a7f01ce028c057888f2072229c0188896812f038c017888b1136025c455881f0f0e225c018842b114d00c601580311a3d038e0498202805f024c45b82f1012622dc017864c814700ac01682b6805f00ac017881f14c607dc0cd8787012e22ac44d803116fa22cc44b83cf0756229c2a889f08127025c455802f005600b401880a3114e225c07188870126222c177889b07560f3c3c586fb0e62203c5be88a3140a22ca049c0971156024c7214131817a3222071c097038e22aa049c89f112e024c07188a30986018c45980a3114e1f3444d409381c6228c05188a7012611ec44388971176226c250809711562f54459868f219a223a049c8bb026222cc04b88ab0d1e223c44f80e31146028c4538097115600bc0158491162620bc3958139012504c645d80a3114e16a407188a3072a1e0c39185411135038e05188a7005e00ac018869b08ee22cc071888b0ad2225c44d888707560bbc2e583ce81c7025c09c88aa8147028c17d80ee8147025c4558ce508ee228c44b8ea70aa600ac01888e301460f3c1ca839b1166046406e862f191e37ea051c0971156238c445855319ca11dc4518ac5110e00ac016878b0df6203a04bc0a3012e00bc01881310a0a13f445788a7086a038c29e85e50bda22cc2ae8c6f0eaa09c431d41319ff2038c45387e30f12225c01580311a3e226a071c7e50e62028c04b802f0056038c4478b71111604c40fb819b16fe07be17d88768263025c0518b7f110e2dc4177888a81c71f8c53f889b0146025c015802d197642ec443888b017a3f4a051c8b70146021409880e3111504c617e8ada81c70bc407140a3910e028c44582f501c7025c017802b0062194440f8a630f0e1f840fc81ef0a7e2a9429e8281116622bc45385e50b7e18fc44b843907a1028e44380a3111e0bb4017802b00622fdc59188a7103e1e1c3f081ef0a7e22cc457855f112e426c6c640a38c96208453f82f3005e00ac016803117ee039c14b88a6812f)) (q (ReplayFast.packedGroup 6 0x14142f389ea84d7174c83d420f8e6a09fa094c129109d04e605b80bf0fb503ae01d8365027203aa0e7ccbd111a17b425c40a385d6028a0a1c2050e8104e637782728147069c52340398072011c4bf82f10c9e208c32c836d10c213ec1c4833312860cac34684c114f6181c497882114fe07a404d89011e1200ec4aa409b88f2035c4f482f900fe11d477782c51bd206ec0854039808e25fc178864f10321c8c5af84d51046196440f878710c200e426786630f7a1edc1418b1f06d61c4c18884e7071a01640b884a90cd625541fb8d8e8073011c4bf82f10c9e20643918861171a1a34344888112860d8c2f2809b125e028c1f480391baa25ec08ccc170109028e1b1804712fe193c40c872310c219741a2882b0b4e45f44bd409b8c9e20643918b5f1656101c4dd4079868a22f4415406f808e192c4bf4047814601940238919023225dc324886100f201bc4c08d2d013624bc0d3829b05c6073a04dc07912fa026c0aa897482630ba409840798c3a028c02380790272028c0238065013625d448c811912ee050c696869705de260419983048287028c023861d00f2026c0a1897482ab1a6c0a1413984da2402051c09b12ea011c48c811912ee04e44c0820f050e24bc0aa802312fa1a6c5b7859504d60dd41b986090026114484780a284d704e44c0811912ee0a1c497804712322dbc2ca8155189a083c135806d043e0f92135c1391302083c0238919023225dc04d8975050e24bc011897d0d362dbc2ca815504d60d3c4bc8b1f0b6616d44aa82e3034e2184086812903ee3ec463a81e705ae0c04480803b08561da441786dd162609fc17e83bb075610ba135c24d04860d840948c7482ab026c4ba83090d36011c48c811912ee0a1c49781a7041e04e44c0886105c60d0c4aa8b6f0b2a05541b1837506e6182400984510c7e0a041c387691ce210ac48041558d36305c1908323043e0894135834f03ce0b7c0aa860914d2004a1a7c5570c0a18ea184c287125e04e44c08047123204644bb802312f90a1e17d8286860b16a41478e7a85870cac1a8918318210a1e08c8047013625d41078139130224644bb810b06560d441438847044e21ac23b85e50cc21a6c3fd897c850f0464023810b058621dc136c09b12ea049e3eb869b0ad1042e16382c517920c9c03881270215083e136892f023225dc4bd813922c6260404d8975008e2464107897920f225f40588b7b0ffa0bec75b426d827204648b1897b1302011c48c89771fde275c41889ba82730c3404d89750c9201bc0ab84190271083e08c847112ed026e04d8964840317cc13f41398c3a011c48c811912ee25ec058887e8137135404d8981027224048a3804712322c74177816f1a9a24bc100806481c303847a4420185f6011c48c890105de046443b8de106560d3c5658eb5178904e602383d48137135404d82010c9201bc4808047123204644bb8955075636c204dc92f12aa13540238919023225dc83683d51201011e89c8139041e1e744ba89550c9204e403789650136127c251820f023225dc4bc84fd091607a443084470bda35e461d85950b5a1b6c4808683050e0cac3e9874d0f0a1f7c4fb8b0b154605fc1dc8046841f192409c806f023225dc4bc84fd12ca026c24581e910c225541d5820f12ea111c251849f0bda35e42ca85ad0db61a0c143820306561f4c3a687850fbe1b244fb8b0b07a62a8c0bf83b9007a011e0238c57052d083e4bc820f02721a5c79d420f92aa1954107847712e9083e09c8649023225dc4b283ab00de026c245877b12f6324c543892f0cfa1a04032829b0b2a0cac57d87d91bde1d4c58689008273026c4c08c490272026c8a38981023225dc26b897d0ac61a6c62482ff0cc904e609c89788137026c4b2420b89ae25da04dc26d12fa158c10789810416240408c897712aa0c1404d892e860b0eac5898cb5105d09b61078981023225dc5ea8954841f083c4ba820b120207a4324806f12aa09b48b6897884db04648aa8976841f082c480847d041e1a5c6f6420f84162404839897d08fa0c2408c89771302135c71f89788417082c4978305041e26041368deb12e909b610789810c9201bc08c897712aa0eac5dc8de2841f2554105892f023225dc430820f12fa2fbc320869b12f225d427e88ed200a16d413687c30f821f7c3918a01100e1974698868b0c0209c2136c8ed0b6a13f4802816f0756224435e8d4704da119405d81f5067b2c7c138426d8f3e20bc321865d1431083e08c8977041e199c23b8d62841f082c497811912ee28cc687897d21b625e2105c0bd023225dc3248955179a1e843d28a3513ae1d4c3e082e5041626040378dc31bc625ec4ba8419067a01941958bb084171e7c71a40ed837e197c105804301da34ba106c47b21660f5208cc20d12fa15746c98118841b1004106861d0d4215a408cc20f123208344c0840110c22404177826d0d3625f4147811912f217b44ea868b0d12195c531872b0ed61ffc6b88b7b0c56367c2d7872f83ee0f1a32bc901041e2464200826d0232255401d869b12fa25e42f6820d0d160d8c177898115822df40cd81cb1a760b5c4978657174a3a02375c9d500550466200820d04da1a6c4be89810aa6083c48c890112aa0f1441881190b2a26ec3e5892e82331004106826d0d3625f44b289810aa6083c48c890112aa) (q (ReplayFast.packedGroup 6 0x3f2c441425989360962008cb13155a0d0c00882c1090a120c3448111083a0d921e7ca73061109663d5882f0a9906c60d8849b092e21740fb41b190c2259409fc4a903ed00f6023897f04d224644b284ab0952218433385950cd216c42d481b1007a07dc4bb84310e3e193440c8823146a196409f8259125e06fc296839b16ae40e212cc64d1046196440f87e110322a2415c8d59053a09640e88538807b06c44b284ab10c212a42d881f70d8e16a44bb8595008e25fc13489190aaa36d4497864d1032207c5448787135a1d2c16083b712aa00f422d83ce836325942558861095216c410187190b52011c4bf8269036206140d6829d135d04fe31085f1070e04fc1c742ad92ca02f4023897f146a117c230839d055a191419b42ad92ca12ac51a8de515121c8c023897f05da21843b88183055a0a7c14b84ad0cd9105e37e8605184509a61788c2b0c9a0a3c40f8823177a298c32c801908aa11f413483871a8a0e3433481f716f62f5c3878797082e112427d842e84d30bc4147864d1046196423e881f177a11545318019185609a46cf8d9d16f607dc334870f071e04fc0b884b90f2e0f1c20a82650856112225cc2f1051e1934411865908fa09a4344447d868e3e42134c2f10c9a207c5de8455051e298c00c836d04d111c64f4892c88ab16bc4f94019803200740fd426984d20bc432688190e4617cc138871d03e910be178864d103e298c40c8723051e05c42178267085510be30f84170cda09c41a281f488570bd466e441987ae1254241440790421f1c4564401946a3c8c22e845f1a120e9c09c850d0a1226621e9c3ab15c10e167288d0b22650dbe0b68b9886cb2c4c41487470d1a0db41a182d514e612141848e3706c30a7c0814351845e07d219ec343105e2c4c3368251093a20f2168c1f504a31e34442827082ab0a3416840a1808e03bc0aa80a10ad211dc1288667092e0cf44178831106a1e7c3958bbd0cb20d444ac8993120a11748b080f7073a02d405d83611a1e263c82788850f1a275475490d286c3264c4ac8497016224747b882ef00762b045be817f0d9e0afc1688ea90e3e17d4642435182aa03bc050849706a2343c05884d506c223f44af89150b520a3c1778b7b17ae35c42fa85f309ee0eb422487950f2e09c40fb836d1a890d8624b8b7886a3199c5bc87f4867b125c0778155014215a41288e5b20660cac6f08ecb01090a1e24b8bd484a3055414380a082ab03bc0aa80a082d7163c60f863e81f3094449b40b1803e006c23140a18162011c05082fb054e130c250868d11021e340b587c109c233e41be82731cb61b9c07c416b8942276207cc82f105220cc3cf87470f8e117c24286bd13f2029406040a18162128402384c3171a028407c84c3171a0194346868906c617948be8b9e814302c402384c3171a1a343c6836302d60cf429880b10942011c26180a10c3a24cc3c886bd0f821efc3918bd90b250cf605085570162011c26190fb15ca02842ab8dfb03c632420b5c4c3094203e658988290d121d1c440878d0906121420e827f14e60c2407c40a18162199c25080ef054e0bec19e804709860d4433c806501da1fd487b8a5d0d1a02841b78371153e1384657827110ea14d44c9816b03ea16d447643518cce038219ec0ef0cce44e40704309814a04440814105820a0c06539827e846f02f41d841259b8a1d8a058c0b1126204944ed80f9008d0496333847b08aa0f52058c125008e02c44c4855d04273dbc042415d9b961f32092c125130a011c563898309fa285443291690f3e20bc442878d067a201a092c68f1312011c058c0b1126204940ae8902824b125c4ab820d024902c6333861d0d422dfc24b895717aa02c44c1412597aa260a058c6670c3a02c448d85610d2902c64ba81e91206199c30e815d01c224c2001c081024a000c34b912d00c602c444741258102055c001cf2d0005025e3f38ac30b06161415083dd07ae084c3ed40818102265c4b18097024a08da16ac78d110209fa092c0ef024a00cc5808096824b025c4b18081132e049411bc56906110496868809792e602048af8963132e21f44878043012e24f4092906d017a11843cd87a10f4a27ec4eb86592272267c1808d1d09fa0a7414f819b03520ab4154823703962a8c55285390772180415f86d30e7e058c1b68291070908de17f82d7040e0d8c16a41ef83ae40a204bc96312e6243c023808122be265c43e82fb012e1a3c89c89a9124e00ec0f7819b0d860bbc2278729150a28d43d78cf30ace118428186db016a0a5a04bc2fb10ee0d444cf8081132e0bec27e819b012e451c23b8abd146607f4661823686a325cc4cf8081132e0bec8af84fd0f5e1ca443b819b012e451c23b8a930d361b0a1a7c973228e2de2184c9a9061225ca0e6c1cd02e10c268a387a706110c064b98081132e267c27e8d36839b09143884081860215746c9890f060215743aa84f9060215743aa898d1b2a0d3c49382ef12c600ec4b991470d7a2a6c3e1893d039a0bec040434f860215743aa898d21a2243c4b991471b2a1af454d87c3127a1e7c53c430193520a1c1a788e306010d3e4c6899f1b2a2a7a180c287060211ec2924309931a451c6ca857c860326a41438927121e154c4b1898d228e21ea143c2870ad23182143c56900050a0e0c981e684db26ac4d189a7133a) (ReplayFast.packedGroup 6 0x58c4bc835f03d604a21afc5ed0c8a0a7414f89d50da614da15ac98110c2011c4bf84d512ca00e404d892f12aa09a44bb81470576250c1b1837506e6312c46c897b145615944bc426985ce193440f878710322a245428a39024907ae023897f12ca026c49782e70c9a208453f80cf01ae240456a8dd11c25051e023897f0072026c49782e70c9a207c3f0861d0396051c4bd81eb1e4e087e4e88978828f171c04a8ec5010904a64c08955008e25fc01c809b125e0aec4a1896505ce19344118659103e1e1c40c8a89150a187426a88611896394c4bd812512ee171c0428227225638ec7628ec306be0b7a092c3ab1eee009459a80b707ea12ba04dc04712fe051c48c82f10072193440c87230136260425c826912862e9c4bd812517020ab2092c04712fe259401c891910c225e4178864d103e2ef440c872302aa17b470d8b5f0d161a244ea872f1b39026e023897f028e246417880390c9a207c5de8129024a0d4c04d821f12ee0ad44bc85ed16f616545e384b71386070446642b5843e25dc0a38919024a04a41a9809b0072187404282ad013a06ec0f58b2d0d29087e0a38919024a0d4c023897f05e200e4326881f177a187410f8979055a25ec0f590b4855b02140f182270aca19ea10fc147123204941a9804712fe0bc401c864d103e2ef42f68b7b0b2a165c10f897b041738ec33d41259286011c4bf82f1007219344118659051e13546968125037b13ec1c64147828e06fc17b80e910ed051e0a3897912ee06f401c8d2d145506f60a3897909fa082c1a9806f10322a140de8d02843f00e42ca8597178e25ec10f89c2837b066c0de851d138616545e3420b828e25e401c8981041606fc023897f007225944c0863b0c9a206451a82ad0b2a00f4296839b08ca3e2c59442ad808e25fc4c0863b0c9a206439181bf202a19b20a3c955028e260415681b112ed0ab601c804712fe25943258819150a0ad20a3c04712fe25944aa81b112ee0eac0a3848b1669051e4b28039008e25fc3258819150a370c4bd875709aa0ab45e38683128634b41958b8d16c604940a385e51d9e0c62156c9650072011c4bf864b10322a146e1897b0b2a1734679819b1da506c60df8a370aaa14a42068ed2807325541568919008e25fc332863b0c9a207c3f08787036225ec4b2803914ee297c2fd83630d12107c51783d112f200ec20bca1712010ab6023897f0cca18ec326881912fa259454484ad12ee157c0748901055a1d2c49782f71d3106c631d804712fe2c64023897f0c7625f42568977082e25e432681b1163e207c3f084d50d8e0d8c1b6917d0bca1824344866301b239e43e446c7808e25fc31d897d095a25dc32681b10b7e1b0e34586498bca135e039858e8363208c32c866512ca2d7c31d89431a5a0ccc0d844178b7e18142a88a611b5e105c2298e2d0b1912b6023897f12fa199431d89650c9e207c3c384d510c2135c36389010d9225e44aa83ab095a13fc012897b016a29841ca8413123112b6023897f12fa1b244bc89550cca259426b863b0c9e20643918b5f150a1b0c28884d516ea2c9432484ad14c2067c48c46c98cca259426b804712fe18ec32788190e462d7c54286c309fa25545ba8b250a9a12b2363c6c3125e18ec023812912fe01fc06b84790396021423a81e319f625e2361c665068618ec023897f12ca21843278b2b1056206425585b5150a2a245418ab115ba0a7c36687b5004919964c0897d18b619920d8c3890cda0e1c3378e51036210fa06fc0df18711a5e5a08882844b08944df469585f20ca6537906b1cc104a62688b111c4a13043468d2d0d2a04a41108084825319ec09483288d2b389458882df0cf3077c0424665925e0aec65489428cc328043314657800e013a324c04712fe18ec3268819150a25dc607872310c225ec0a4884d168a192474346558b6607da324cb2510a5190626a8762856b0eac2d482b50a4518ee023897f09ef0bcc27b89008be312847ce43c387860b122f3c64b103228d4333914717d61172267c4fd14021cda1afc32106520d5c427427b84ee09ec63a832102520b7a15dc32d05360c34023897f05ce34b45b18b8d14ee04141c4838709f61ce412e86e3048a1ee42b1881915121d5c26782bb06be35b40b6816f1aa9158e0238ae312fd0416196829b0ed21d9c3a6875705760c546b68263028e029408881048aaf014c0b845158c56189c11f83f703ed0ab6023897f12021dbc40c82ad0a22135c023897f12021dbc40c872316be0bcc4308515047a081438d81af0a9b05f404245158a2218740cd804712fe21844158595047e334410287cd12f21c6c28281af03061dc2256c861047e086c37481f70f2e011c4bf85190a2a193c40f8787103228d40d5845d08c21dc425080a7095a0c7c4aa42ad855a255229ac509056d13de023897f05c20bc45cb891889af011c4bf8b15008e25fc25484d7008e25fc2548a6512860fa429a82e105e6240485084f712ed14d6023897f0952193c40c8a350cd614961fd845c89ef011c4bf85b3075a12a4335882f0fa629ec57d876f1d6625e4480891903ba011c4bf807f09af2cac49742b58b52011c4bf8a850e4628d443080f70cda0eac5a78b25047a11747b982b50a0609a40d544b98666011c4bf82f104d22ca2256c4611ee60302218c973165625c2217c4fd154a)))) (q (q (ReplayFast.packedGroup 6 0x55e44282d4828f20cc3e3868d09c20d8c0b7811d88e223fa077c3430d122e642ff816d06ca0dfc34640ed81a2020405090e505fe03b47b3855b220241dc02140ed8102028406882ff0d4244ec7b340d1810202840768e3901a103b685d808101421a6c14c80ed1259034685d808101421584350868921f617948228d8d086a0342071c15701dd028e00d801d058101be032894e80d30f741eb87da80ab0b9c7024047834e238405182b9023a1b6a01cc2db1382385a013c34305ce2cac327882b094e129453d85a70c0e07dc698836b01c5002602a892f001207ac4c04009808e25fc02a892f05ce01a401c89750ac6206440b8a85151234c4037897914ba2c7c13f8735031613f40a38571004e002414e81a103223ae410e400980aa24bc2b18817004e218401c89751a6201bc4bc8b1f031613f440f87e115860a7c0048954804f051c2b8804712fe01bc4bc818b007225d402a892f0ac620843e3881915122a14333886106361a3454f823909fa0b9c14e8027034220b475c83351d120fec356431b83160154497856310322ac401c8975008e25fc03789790316015449785631a622c7c52e82730efe09fc4118659103e1f8440c8a89150a0b9c43081cf04721fdc345831b03a108e60e58055008e00e44ba806f12f22c7c52e8d3106c6220c16f82d703d239ba0e7c4fd05ce3ae41c281a9053e1a1c74482bf07222a9a0a3c06f12f2062c01c897500aa24bc2b18d31163e297413f8735103e1f8440c86d9150a01a44bd8ba90c26229412f81468317011c01c897500aa24bc2b18d3100de25e458f8a5d04e61dfc13f8773103e1f8440c86d900d2250c4bb818b0d160d8c0e7897b0a0a08e413d82b5914a07440c3800d168d09ee0f4830b2012229211cc0d719d60b7a0e7c5c7010a026c45a912b1b422bdc13d86310c31062e01c8977031601bc4bc8069128617942fb81cf12f6174426b418b80de25e403489431752443c4bd40d19e861632037c06f06c6105c037836b008e25fc01c897500aa24bc2b18d3110421f1c53f881915120b9c430816f151e09fc13986ef12ca0fac0c58d0101a108ce1a08b4318ae03420c5c3eb079a034419f8c5680df00e44ba8055125e158c69888230cb201a44a1868b14ee17940858901007225d4023897f10c201bc4b2410b81ae02146038eef16d101be17387f702de313c1c6833f04ba15341834055807225d4037890102de011c4bf82f310c234c402a836b0316260432788191042208c53d87230f8e1964547807904e2042c5e88d6703e9062e02a836300d2250c53782a704660d4c037818b0d2a087e0ca8084831741ac1634055807225d4698806f120201a4346868b14ee062c02a8980831700e44ba816f008e25fc17988610c9e2ffc55d882110460d143e38659071a0974085c643018f062c6134055807225d40b7804712fe0bcc15386670c9e20844118a7f0f8e19641c6838904ba1ce411c873d0ebe1e541a68055023a0484272862315d2112a037c04712fe031c4c082f900d2250c08590a107d21444037891905e200e44ba886112ca451c04f864f080e2064410882313d21c8c3e3865906c62d7c67c84e70d1a1c8432189d50f99031e17c80691286042c850804700de00e43a285db018e1a8c5e381bb04d61544579410b80de0be40348943043e0d4c085421f856a25da037c21f037e25dc03782b5856a2602037c21f037e25dc01c82f900d2250c023835322ee0b1c0578965228a1a8c76c848b00de206451a8cb8843f0be410f882f14f601ba15dc3531a05087e1628069128600e4195835315de2602034c04712fe13dc034406b943645dc7b4406987be011c4bf803912ea0aec497837313020da4186886112ca193c40c88211046101c51a87570f8e19645b18b8d0bca087c206890105f201fc220816d08ca01a403583e9118208bc1c3832f03ea172c72e897a845f0da421f838314e607dc1178d4e88cb0be450d9177229d11061c4838d09ca0cac19783310e720b1c0fa80af07e61192206c369007225d4430816f16ba0e34272832f06621ce422081f4843f011c4bf803912ea193c5c68b63104619641ef8407103225941b4886112ee087c0b78b5d071a0cbc198873903ea0eb459b421f971a0da45b182bb125e0dcc4c0890100fe03a410f82f9007201fc2f285311b96073c579897b032e33621efc3690d1a011c4bf803912ea0f44197836910c2132426384d90c9e208c32c8b63071a097413f83cd12c90f461b48bf517190dce1b4804712fe00e44ba863b06662ffc34640c786a60b2c06389fd198214b2012c51700490ad6023897f0072179c4b24227853e0ada0f5c667008e25fc01c9147165507862a881e081c7038c263827e81c7206439180e30d11051e4bd8505007225d4263897b0bee1a2c66d8589145e3c9c132839707be1dcc21041298a7214f428383bc81cb11146d2409b810a089c71d403d844e387a01cc03d013624bc01c8965008e25fc43089550236039201ec04712fe00e404d892f05ce193440c8723162600f44dd411b85ce1934411865910322a24029834119c202fc4d8829d053e009440483ab073a046c14b838f0e2e0a3c0d640e593022594023897f12aa00e404d892f05ce19344108a7f103e1f8426a886104d225dc0a382b505ae0b7c06780d712020c2c56a80e5006e) (ReplayFast.packedGroup 6 0xa7c14e86450b7a112c3f78ff10e660a5c2e582710f3608641ec87e70b1100be088822b041a08742ca866708f6169c2d284a1005e0c342a9829d053e2c4c41788330f3e1f1c7f88d31024633e41b582cc8aa7199c0d7812f041a05ec2a98b09028d154e09e8551214e2b5c57c90ce805f06bc097836f0bca0f542a8802f0c7112be2ce859b03e9112e02c87f30b790c9e22584de84eb0f54359414f9836051a091c2a7043a372c3458d3114ee1a3428a8275028e17f40b384c303ea29cc1e6814f017e0d0408381230ecd09d634585fd0ab504460318511066a08342d085a3031604442a984ae80730c9c13a80388ab734c453b827e895f12bc004455380de08341b185530ab605ec1a982f91c3e087c162455b8456087414f836d06d60c040b38271048a09fc0fa8703079a3fc405f8341146a1e7c36a87c1020e130c4fc455386da0dac1b1806f0a2208ac10e81650a9a05ec14f8049079a09fc180c5fb14b501261b6836b1536012426184c70602041a024c0bd05ca05bc1b6836b15362c9c3f484c70f4a01241a086de8a9b0d4c70f8a6f20d60b1c16582f71791145e6e5820c895b09fc3b984ff13ce2d1c1cb8a2e8223018c0c5820d001208ac27f8a57091a130c2d185a109fe087422f870b0f561214088821b0e061c2c3d58483090a15d40528103028a1a4a0a7c17b043a1a2c53b85150bca17f40b381f5095a053a28acd310a27172c3454507842a085c1c844f781da08aa273c0e90472377c0c844dd82ca03a411c406380c608aa26dc369041a372c0a344d98d7a08aa25ccba9028d059e0b68167005512be528822a895b05ec17183a10471129e10681eb0b2e04ba23dc20d0b3207aa189c6d90eba19142c38313090d0fce1f9816709ba136c13f84830ee62aca23bc2710db511c6322831c88b32b9c72d4415882a17e433142798c4e0fdc31540b380fe09e44f4405180a202ca070c4a701c10fe63228458800b166400243f580361eca059c3f907e901de24b807680330064355400d801a02ca235c01d0a290e8e56783a288cb007c368411b892e3022026c04d0235115617286dc88830b9c51c443b8b3e1be221ac6bb032904e600d81388863007c36641ab803a06aa20bc64b032901ae17c806a830b00740c2440da056051a201ced104190fae45c823887bf0b9c17988f901d222e21ebc93d05ce065213dc1eb045639540c84003800609ea1eac0031a910f16001843084db000c1364391800617821b9c0031b010dbe0018f9e86cb000c7f0435d800644821a6c0031e790cd600191068637000c803430b80063f1a182c00314b10bfe0018f2e85f7000c78c42c380063b120ffc00303fd0a66001830a8473000c492422b8006262a10ec00310f1083e00186a2841b000c4d141eb8006269a0d7c0030d3d065600189aa8323000c4b0418b800625c20bdc00312750596001890c82a7000c2b6414780062672097c0031329049e001856e81d7000c4c580eb01db130c00440eb971a443c03740e39a62220413840e1868e0dba06ec2490ff101a60018879129e268c08080fd00d102864948951165601ba040c937107e2482032c51312bd000e00180e10011018e5ac800880bf12348ab402180be0022008c58510de160a001c01105f6000c09780208023004400180ed025e246c06d806512ae03742a98967014202040318989078a1d3c57887b081bb000c093406580220194001812f01ba038c64040dd8006260c008806506d203b4097891b05de037480f8931065a069c76a828f1312018c07540dd800603744c480ed01b6260c097891b137218544c3808510ee27045e485651a7628245bb8402825f000c89c812792ce028404080630022320403240ed824e03b403180031c42240a093c0030042000c4818033025d03be3b48e0f071a29dc3c681cc81db000c075c0810142259a071c0630102038c050896a81c7018c04080a1000600440328967122e254c6158a65105e20cc41a86f50f0a1f1c32c83d511fe0bbc01d843b02ca03aa070c01106b900860088bbe8007000c05080e1053224b40a984770006028433380210cbe3d9a070c0030142051c00180a1122e0044032833306d221741538953024e23fc177803b01c225bc182828f1c2a1cb41c387690ece1dac3958723177a2df4532845502fe06bc38d8009093a0812070c00308ee062a068c1df162100e60ca822a8047083c10c401181c60204050801108ee062c0a382fb0ad2008c5788f6680470044071808108ee062c05080ed028e15a44b780d1122e0bec14782ad19ca21dc4b48bc90b520b0a008c0e3010203b406880a1122e00248a38e39007224b41718b13105220d43a386590022008c0cd8fbf12de31bc4b4403981c6034417d80e10d1e03bc23d846b007103be07180d101c20bec0768abd15260f542ae86350c622e140bd40e181c20202011c0a112ce245c011834312d208347bf40ed81a2038c04080a1122e03b423b80ef0317028434d8a93028f0a6449640ef8142254c4b6896f21d615a42cc828f11fe2dec7408c110ffe24b4195872b05f6058416240ed8102028400491471c7202844b687d112de02844b383d511fe05bc5cc8343125a1a3c60d896a81a3038c17f80ed11ea020405080ed21c2259c8a380d112d22174004830d12d638e407781471d0a19bc339834703ee)) (q (ReplayFast.packedGroup 6 0x13c40c8821d001211e40c58165049a09aa038c089005e0f541068147043a04ac34c81950b4e06e400981df16c601bc038817b185e020c78782df0012072c6fb833c80e308340698071010736f40cb808280e305940c8821d00e20cac004818b1cb6093441741df86360dba095c08907aa019c2ca812b03732cb45b1806f02a302141108f7b03be333406b815e82570f540098b2d0cfa06541ea8147041a04ac2af8dbd0396079c45281970fba1c8c5b1806f00e20cac0048e5b031504ae5e5852904960a540da8082811304ac19a8243011206e404240898b2a04ac19a802f0aa2090c1498089064a019c1aa854502a20d66269846909e50d562ca812b066a154404a854a864b1654017812b064a0cd2044c551052602241d082950c7a0c9622982cd876a2eb2149c60d07422eac009845122f218f2121c12b21f20cd20e3c5510742090c788863c825716540338811005d019e017812b08a2019c25a81c70c16023458883e71879071e01780670012270c106812b0822051c1ea8505052613340c88ca900de0da40e3832b06b205ec14d8c550e161f743ac85371ada0c541dc81010a0d071e017812b00ce051c10685050012122c1ea82930d3232a403784cd038e45cc09741c78322062c208821d0756415c22e905903361e6c14d82a313f605ec29b85391a060ee40e3823885272bfc654806e80cf00bc09584510b2a0cd4149808d0c16154477c863d00ce0a52149c20d02560a4c0a342bb85f24282149c1910012104410e81950b4e16940c5826b0f1a372c1b1836b04e220f43cf821d049a39640b280bf13d205ea135c82f05750936282879f0fbe1c2c3678189114904ae017812b09d213ac26085951622134c13589c3052618fc2f2824c84d7083419a81e1097109361ec8aff00dd04ee440818e8257122c017820d043a16540958335025e1a6400485a10b4632a462d867f00de05ec195836905360d54166412b805e1654095813b049a2bd45d6424d802603644e186990c36093431f84ed04af011423a424d849a45ca09dc02f041a02240f0814707aa141404481e1028e095c4e1800909161a6441d806f06d208b40c586670a22187410e81910d26132c26682490fe616f41f883fb20b2117415182a10f421b4c1cc8390825704ac00981e107aa0dbc18d86790275057e25e841b053104ee009808504423eac192867b097a3f22095c02f0b2a0654245820d011203640af812b097e102c0a38195041a0f541b7831b05be0b640e5813b174219ba09dc30b05ee0a0c296412b82760874095415f81b204ec0178195041a0874135812b821a05cc095883d02be0d8c289426b8aa209ac25f42539e86094a1eccca9005d0296052846286ab33a4385850d0af615e4314875a859b1d6418b831501fe03f42bb821503ea1a4c2658270850b0d54106414587362eb2088c4831b22138205cc2f920fa00d2017c111025e16541ec802f02f6021488881bb19a211ec0ca8af505f500e61a98bc7007209ac09584ba805f0b341068595005e11ec0f58087032a167417d8009091608e40c5822b043a130c0c884470afa1f0c3e087c50f3e1d745de8ff1090a120c1428691028a02e2017c3d90222083401782cd045603b411585530e921e6c09785510472062c34485730aea1c5429f87431fe2112c24180088897187410e84a111a2112a2a9cac30ae61a2229fc12f0b2a0fa48ae44a3810a2d9c2398c0686432d6403742cd82220f6416681eb041a0c8462543f783ba2baa190c363006e04ba166c595022204bc1ec8555074218345f48082838708ac60d80088047098401141238afa0642031c271095d01261f4832119b5003e01d800e805f00bc0b281c304720bbc115816f022208340c5806302f6319405e812300920fdc1fe83fb13dd048e11f8241117a2a4416040498246187411590cd053e087422584a30091048e11590cd032a0a7c2ca81eb05f616742cd848b009301240914063822204bc166847b041e018c0ca42cd822204bc16681bb010914be25086430d790f661ea822b06531acc00442cd822204bc017818b0456083410e859519a2051c6e58329032a33f4166432986c60da4194806e859b169c2d284a10599070e0178165022204bc115820d043a16540e1847b0b4e16942af818b219a12840bd813d037e051c297839b059b117451a879f0f8220bc67c82bb8cba372a0e1c111032a08ac017816502de04bc10e85950316070c0bd829b05ca02f403782bb03360b3417d86830c3a0cac76082c107d21d445448a430ece3fc445e844a859b122c16642bb82f6062c0b2822b05760b360768a9a8577122c54682fa838704440ca812f0b2a04f40df83d505760dba017c18b045600bc2468008805f04440178195025e08ac10683d9059a08b411d823f046a16740f581c30a2b03b434641c38c8a08341b1836b06da322c75780d713d20b8411c82df02f6072c0e1829d053e360c0a383d50a2a1c9c0f9451593f61f9c52e853f0b120e5c1c843d984560fdc1fd845d146a1f0407684de864308447608320859b0654097822b059a048c0bd83d90c3a083c031c74500c601ba1ecc5bd0a2a1fba091c22b05360a7c0918355989607aa166c195025e08ac10e859506c60da41b5836d1d5e01bc06b89e905be05ec166861d041e0bec33f83551d82070c205852c859b) (q (ReplayFast.packedGroup 6 0x7040bd889d150a1ff43e787e717c60a7411041c180ca08340f5812f010e00bc0c5835d113a1f3c3f389ed04222b7c70f406589aa0a54032887112ba25b43258819103e208c51a8bbd0cb207944c880090cb61e344ea81c1126e0b9c0268ec9048a09cc35490d50e220cfc1c781711eee384c1ce8226838300243c681c1178e0ba42ca89fd1eae33fc086862709961aa20f2c06512da0a544ae864b10322a24542887109aa199c0f28937009a1104134865b0f1a3b2437541e580ca25b44ae864b10322a143dd9123091602bc5e38e610b2a066c6794065852a17a4032836709aa03e41d9892b05ce19343448819103e1b645de87e1189627540f28363029a256c004850514023c9c1288771009206244418795089236721d9c00903ca0e663258819146a29543e884cb189605342f4881f177a35fc3f085eb13aa0a140c7893503ea3c9c5c7880b0932062444188011b3903e62f4885d12a624b4173864d0d12206440f87e1189607940a6896b1e460d7c3b8406586ce0a541868029001203e4495806512b103e6325865b1032207c5428a35177a03e452a87d109960a12014c02912d224b427f82e70c9a1ae440c881f0352068436c8bbd04410d9e14a800906ce0d4c26a85e9073241fc48a82f10c9a0a3c7648689103e13345de82791b3a275441c4399873217a4325865b1032207c51a8bbd14aa07043e88bc7099a132c2ca89fd0c4e043435443998bd20d4c83f891705e21934147881f177a189c625859506c62f1c4f48323138641ac7a24367852a312c1aac363067b27a42a6429580120a54175c30d12720bac4af82e70c9e1e3440f87e11032268443a81e513363fb44058a2f163e062414f86d283cb021478081e3040e153c2f2868b06c60794192c2d701ae0a62103c3c108e6081a175c96f1342264c032c4ff00c90a564b789a1052a192c40c8a350db207045e3859505d23d5c4cd8f592156438a174c353010a3dbc81e8a6f06c61a2c77785e517bd0a564af89930756448c8938f12850b1f44625814d0bd20a520e0c9c31c22070489240658c96207c5de88190db22a141428add00ca2dd41589122852b275402685eb00550a1628e81a903420a04110895d164a25b2110c7d1189617a4233814d04410a0688b896e84ef0da4196829b1daa0a043be863c844f0a7411340ff81fe0d9a0afc27709c607dc0af4277892637f2137c5ab08d9093600583970a1d04ee44086890276184c2fd81f502ce124c270424b8ba22042121c2f3204d088601189ec842f0da44a2421586d225320dac3870712058c0da4201840238220ebc1d7178d081e7618c068403130c7c7415b8366056a0fcc2f314a2240a0f3c2f311f9075e3408873041d056e0eb8a2d05b6081c0ad826f06ed077e27e85ef144506e61958ec1070e0e241f481b582d21aa20bfc52d033626c20afc4c504fd04260c58b05032100462b8802f0916062c008812f03220d9458183b2802300440a389c30bb212d434c855113a501a61d98190802317dc2828009138608b42b8802f00d21c2c3ac87eb0b06438c1ee8ca900de0da457f8217099a0042034c9c30bb21a648a089c300de0a6c299817a802301bc106802f0b0a08542c1821d00220f6c03483311b520e42067c49716424582046c49716c1020e2fa820080cf146c2918503047a06aa031c40908ad011615382eb07d500be0c58067094e00bc1068595008a018c04689ad09a202140da80830a59023611c820d005e019c253847b032a011403185950322057c043817f03720e6c0ef817b011a033c06b816500760bbc05e8108811b13440f2808c83bf021c0ef41b9832208e42ca852d0a4e066c0a981e5019e035c0b2803b037205ec0efcbc706dd06e617480bd01ce1bcc5448b73058105fe4e1817f208602120bfc4b50769057e1b18067050902360a9852701073d0c1da84051e35018e1db83c1028e22640c88147145e1f8c3c484110b2a018c11c8153037205948b78d7c80c707ac51787e314fe1f74544821d01d2059421482f702f627546e5836d04e209cc25786ef04650116106806703d6166c2ce84a70b2a0234031815f008a0edc28881eb006e150c11c82d7142e021414c828f22220e6c041415f83220edc02280370a52149c11c819b0736285c0b28d7d0f161cc4560412b9f4a05fa068c2df08ea03440424063811a019c04384a70b2a0644095823902be054c03181650373035c04a82de80c700bc033814703d60a3c043820d0b36167426a821d05de00ec6e5836b06da018c3ff862b175210f41e38663089e07da031c6f50fbe34947ed806282bf019c253808d142e02140f18b6905ae185c13b815e82ff432416c412b96c601bc04281511dfe004c06c8e8a811b019c04381de811306fc17b887681070b8411c8191043a059414c803b1afa0a9c3c586fb0e62349404881f9040605fc67b407181d20592033c067005e1654408833500e2020c2ca8067005e083440881950b4a169c04483d5028e114409585290a5a18c4208808d0a0a08740c58f4304d61f7c29b83b7162210da095c595005e019c044820d102206542d385a507aa051c042819b02fa06d40dd823902f60c2c171818b0822141410e826b0e9a1f7c160853702720ee40c840838b2a019c017820d102206542d285a701120f540a3807108a21044408819514a6) (ReplayFast.packedGroup 6 0x207c3f08bbd10322a2451a8a8509aa199c8be812b157206d40dc80e7126601341af865b1d9209440fa86a904fe0cfc23582b883730eac0ef80a9044906d64c78935075601340548268808f192c40c881f187e2a1454487e11386043449682e7008e04ac8be404792d211044a9885d12d61f943d68ebf06be09bc13f8271008e07dc4418341168104ae308860f0256004c50b829901b22cc20b0c06500d6019c1b5836906da0d8c2b885e50be61a1c041827114e61dcc0b081b9128e215449f864b07562064542875d0012196c0da41b980ca019c1b185e522f906d68918f7306121b6c2448c15164905868be8940821b0d4c2a691772059037600480a994aa33243448f73099609c435486db0c4d019e03280670d1601ce2e380dc80cf1a2c03580650152019c07381bd00e5039e17882f3021a2472039c06b01060194054806712b2192c41186590bda263c43485f50be6179407383c100e6251c320865b0a420fbc0da810d81d22412039c869021624140dc807280cf06f42fa85f3048a1c4413880830bda179426a8161021a0bc417982e70c82019c0f380e91229043613884d5021a216449f87630c9a208c32c8819146a332429086b50712045e24c811710110586122871104e213540b082f105e60b9c004806712b6042c0f340678c960eac32d91231032208c7b9801b150a196436d81710d52019c1c5416184921e6413884d50c9a043440c881f104621644ad8a35177a1964004810b11fa33240da8113024229c2089c6db08921aa4316410d8c9a208c32c8819146a2a141d5876314aa196c7b981f70db6342c67940e7931e33142a780d183ba049a054c95312d2192c40c881f10462a143c38659015225040de80e705e20bcc06840e78bea17cc2f6808304e60c44073844304de0ea428083bf0795039e42e85211dee06d4068c91701d223fa054c5e50bda25ac004882513860c344a9885d0bea17cc2b884d50cce06f4041824504e609c43b986f10efe0c4408588ff0c960bcc40c881f1042208c5428a890eba2ef4531878714fe196406885030a02074c1df8d0d036a0f8405481210226121a054c2f30f1e29cc25986db03ee1aa467a84870882282c31680a900ce0f2407340d185e6217413781b501a204341a0885f178e24b2068c6db03ee342c35c406b80ca01ac4a680d10b8e2d8c06ec5e50b1e16347a1821f1ad5034606882f105e6248c074890a81a3199c26a80650ae201ac4a6821512be25bc3258a7716c6208c32c88190eae2a144c980d1037a0582068cb6312be1a344c985710cce09741318e0f00121eec240847101b901ae032827d06c60db41b5806b187e193c4e18819103e2a143c381fd01a2171c5e381e5050b026c04281510c322e12068c95f12de264c06882818d12297c20f8d9681a31354124879901a20896331868881a325bc4c983ab09aa196c2268d97076e089406b847901a108964b7890b0a9a3ddc49c41fd86c630fc4e1896f0cce179445a82810b8e08946188bc70b1a0cac76089391e8605fc623856b07c635ac05e81fd00260b74485428192be15c44c983ab203601ec03887f109fa2bec5ba823f0b72196c004427d80ca09f42e386c284fb01ac4b7864b04fa1a2a035c2f105e60b9c491890b12720d4c03584b51e6d09f64af8993103e1e1c80d857109aa199c0de81610bca208c32c881f14c6180412e826713360e1c085832b121610ac49181dd0aca01ce039867a837b1e3400441618756193c411865910322a1403d80710fe22bec1c285b90cb61d8a06ec99312be21d45ba91171ff6342c356407181ba180a032c4d500ca01c4106895d1342252c4b68f5d0c961a3441186590d1627547ac8a7702c2215c49082f1051e3bdc1c68e0f065e13ec86a8245074e10543888a1f02e10586106864b1046196440f878710322a1443889910756058449082f1051e06f4087416193220eac106868b0bca21c40ee80e90806043c27d838d0c4618846cb8b25076e3d1a087ca7713aa1d8c13f865b1ee61ad2038c4d500ca01c408785e902c20dba108c5551df200dc13e83f682c305847c941c1893229c20b0c5e909aa3f9c325881f177a17ac6bf8c4b0d122d8c4ea8363029a21540b0918705e2367421e83c70cc60a140fb8929093227a440480bb11f505863258c4b029a0d8c40f87e109aa03a401b8f830a0a1eb433180890731043e10a868b12be3d5c2fe85fb0bee17940f5896f129a21d428886670c96206440f88230eae1e1c32c8ef9230e0bc4004878d031e196c139827f0e1a1e543f78521089a0c441c383891b1e0a2408781710b7a0c6418b84990b020c4a038c06500e205845b2806e82c3192c40c8a851f2617a46258f611b863f9a038c06503d621d44af894d12de264c32583ab09fe2064542828116a62d8c2d185fd0012063c7b981f480cb019401781eb010e0704004816102f6083404381eb0322087403887ff0ffa1f7c345878d06c607940a3835f10150796042803703c60c946034071810e07ac0c8820d005e35fc312862716f608e40f282e500e107960c881eb087a021c0c58191043a1a2c3c6836306f61aa401b8499017e051c66b845f0faa0d7a0b0c353032241fc11c8b7b0ffe1cac3458363064627a4835816502c239820e0c065010e062c0f5820d005e0c341ae812f06e6227454287fd0bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x442ca85df00ca327401e4065861a00a41ef830d0c9e01944c189931322024e07687d080cb207c5de88190db20f7c049881915122a1404b8441159e01940a8ca851512110451a89d51a62382c5588ff1060d019640f8bbd10321b640328986812f206454289a109fe445a049c675127224dc4988d2916da16147058c4b1a6217ac0c08022805300a44b7408186a619fa01ec01106a6075a008c03d0102062c008817318b604bc0bd8199028e13f40a8806f05360cb437b864704721d4c0748b0d02c90046040820d007a0044017818b043a05440378093028e0f540048191012e092c09740978a0a31441d58b050a360a8c24c80970f9d024e040815100de00f4106801103161a640da82a702d6024c09785d10599024e0c8832d053605841d58093047106d6040803d18b605ea0b0c4ff138d020601e8081037232a40b0817318b615c430e864b1032208c51a8a890eae1964004878d03ce2c7c442825104fe1cd40da836904120f7c0ff420985360cb44318b3283ff1cd452a8933206e33241c28add0a422e2c0fa80fd063106d651a8c5b0d32251c4948ead156233240da41e79f06252449a862f0d16097481041df84e609fc3ae8a89150a2ac402a81cf085e093411341b9807a0664040416182e6316c49682e702c21f943268819195231544a0416182e625a462d892d02c229846538940834f0a7c21890190a3d04b60d384ff0ca2333c40c829d053e2a1451a86130a3e06f42184081807a020400481df1952079c0dc864b1032207c4118a3515121d5c3f0865914aa3e3c096836916c62e7c82382e7053631546b68e5309021002096c94b129224a47f48dcb114a0b9c1b181cb025a0b7c001c0d7000507f677381f683cf00f404081df195241220efc5510d3217444098bac810305440048081037241245f0864b15ba20645428ab903ce077c49b829b1295077e3258819146a2a142fb8dcb1fc6077c7b041e7933210343258819150a2ae44c78f83036e25220efc78d03a6077c2e589ce83bf063c0e9c1bd1992184c0fa41bd89323d920dac48b1386384422e822d074a04e2040c03d195200240dc861d09aa06f40e98d771032207c40b87570f0e02044c8894712663d845b1832d053631542bf831481032a240ef8b63010213fc2fe90250369077e88c894a83a703a4121864f10322a240e98947126624141968b0e83a7074c1b4868b03b317941d041d3925224fc47d80bd224506f64b68969128224b427f82e70c9a315440c41b998b600f20dbc6510f1a206451a8cc90ca2205c5508a770d16208c32c8819150a13fc2fe85cb15ba09cc13f82a3056e14841d283871ee6227411d81f4836b2a1449989370cea24444958b53031e1dc41d591230dc61e547b980a7063e03020b9cc5b0b821a646548a1302e62fe41f241998b8218142c781738d323ab4118840e82d72fe42eb41618c0a170434c80610b8a270c3428ec108a6170c2ac816a82a332a401e413392d624d47098906825b19343448819103e132c266880b0fc20a744528b1f110504ae1a9907e82330b9417184dc82271e3444289d5110504361c682090711039e13f827103ee1b6c1d68afa81bb06240e840c98dda283a035ca89150a26844c989230b4613fc0d38ab11082147c21880bf08c901965588220805300a44b640639c3e3b842a68bc915a100f601e81eb00d6051c2f6836f007a0194031806b03d6051c2f685c70d160d8c142406b80ca018c01e806b1006155417f85c701923d0c2c685e506dd03262e380a9a2220212035c04701523d0c03540a98b8e02266d0808480d7171c6b58baf106e38ec0428ec303c9019e5d7856a80c700f40c581eb03220874032835d025e018c1b1836d06d20dac0378c3f13860024086817b00ce051c2f680890bda01ac54f90670996126423b406b89fa0a7414f86d3154e1f745428a3500d5022627e8abf17ca0eec1dc829d053e0e42031c03d00c6051c51581ea80c700f40c5835d011201bc031817b05360cb417f817b012703a40b280bd05ca1e8a031c03d03160d740f5819100c602140f1807f02ca024c195835b0192206c093823916ce0a3c177803b076e1db41c34093810a1a0c4e184b7036e2332031c0650b9e217c2e689c306b6021405481e3024e15942a5854900c611bc234809302e613ca054c08503b206cc2b28199059604cc031858b044604b41ac81fe8113019401e804700cf0224033812b09ad022618d860f07822f7a039ca85146a1dc4035d01913ed019e42d8118808f0d4c156403d80ca01ac033836306da0da41b58047007a25044018855127e192c40c881f15122ef43f080730d1202a4298815301d223ec17980090cb6132c13f80891fc601341af80bd0d5211ac15e40a98c961a244118659103e298c5de85110ae213543338949006e0024489865b09962dec122827300f61c443bf87f1015209042dd403d80ca011c2e3806706c6026c0428151002622d401e812b1ed502a628889490aaa244c178828f16f6321413c838f0b7600ec2ab404780ce0dac1b4836d00d601940b080471282251c49f864b0756206440f8a35177a0372023c36306da0dac02384d50c96206440f8a3515122ef461f89c3021a002434480e714aa132c4ac892b04e6092413880a919920b9c3cc83a50226089c67040e7987e00244e1810d0c96) (ReplayFast.packedGroup 6 0x1e345c68067130625a44c8848d0bf6019422f4067902e0024008878d0006008430e806712da261c246852b0b25019e440868910321d74010861d031e17ec3ca8067083201ac41087c7103228d42468cab064d01ae03380111102063c3468363103228d45428865042e0cf40e9893080cf00445d48b8d0d1a0d8c41087c710322a1442e896712d6250402d892d12a6325409d4063834a147202dc35300c5000e00880090986132c266898700b6261468b864b1032207c40587e11e4e372c1008b1f039606241b1888305be0cf4001405b8012130c00889870042016c5b1868b128a0d8c04281e3040e301c06c8eec80b7130c26685e50d0e172c4c189670c96016c17881f901d2246a02dc819146a33244118659150a13fc43281b7005225140fa810b09323804481403d80f6059c3a0810c8053168c685851c804300843448029002213da010c0210022083c2f2805b005200f40974051823205ea01ec011005213dc01481eb0022062c1158009091a1ea40c840298022083c010803d00b617942e38a1300520ca4028405b8b8e19f450981370b1e163412389e100d9014665e8b63128a3b044f08088808f127c2228e0c807b0044014803d07be011c1948011005200f41ef80470c9a20645428ab91abe34ac02885ed02a2263a028c03d002200a46af83df008e264c4cd852b0011011e3268819150a2ae440f87e112ce26244c28cbd130624c44ea8ab109fa289c5158a010d1227d41b6866301ce044c05f86d6807b00a40108011041e002401e80471abe1aca023cc930916192c41087c719f2019a01ec011005232f45b1868b06aa2512014c0210022083c014803d045220542aa80470bca0ca2023c5c70b1e163441b8f431ad500f601e8329005100f60148051008e0084008820f0bca17cc325882110461f1c32c806707be016c434893301da2e344a3806b007a0a3419f838f0216440a035c5f301c5016e32588210f8e20645448a850bea17cc03585ad0b56187c384808300b6007c00d801d1c822142035c64b10421f1c40c8a8514f617d42f98acf00d627e4346836d04e2054401e80570ca624aa035c64b10322a1456788230cb21324343808302a201ac146908d155d01ae5428acf079a2a5459b40678c9620643ae8c930012122c6988b59098607c4032c485079e0b5202dc167079a1392028c029065225a402380290022192c2fa85f310ba199c40f882110462ef43e3865912a63f0c02887090b5a16ac31086cb02ce0714272868702420e2a028c8210f8e207c3c38bbd0bea17cc2f2885d088e3bf435f8709122e0a3404181dd01d21e3c2a788ff076e05bc6f18d0d152e057c258868702422112023c02912de192c40c8a3501f60022014c0210022083c01485c70452284c40a867d126215541878945227e3b02014c0111312259c4328021041e260c028868b06c6085c02389310052032450b8902805300a44ab40518bca00444c4898312ce008410789b90c96255c40f80290f0e187c1e583b70a9e03442a340298c960eac40c881f166e2a1451a8a890f0e122c5928b4f192619142818501023e24c402a8f77027202dc0284021802200a410680210386051a01ec9f903ea127c6c24021807a0044014808703d608ac10782110472008472b8190804308ac40287c7004201bc75e80090916130c0914021804208aa01ec01100520834043818b03d608ac0979081032100a6325803d00523e240044029802200f47ab8b63103e1f845de88190db22a24014820f10ca261c4b38989130a3de482a85eb0d161f444ea8b8f0a0a1d141b1836d083e10841ef893104e61cd4024825f07fe16246708397044d00a632588190db2004401e8f5716c6019c035802900ca252a014c011007a3d5c40c8a851572019c0358b6300521acc02d89911eb20d541ef8151126d016e40f87e1177a206434585eb1a622754705827f04921dcc1e687811c1a111c02d898f171e34d459a405b8db22a1402d8b48805300f47a88355005101ae7ab8b63103e1f845de88190db22a144c3898305a63de42f5882d0441019e7ab8b6310322a1455c88230cb2207c3f086d915122f844c4896f1342264c7f6894d13362ea434582650a562804698836304fe12b419e8735030e24e40e7825e807b01ac01e801120aa024c01e806680d700f40088989042a1452033cf5d0a29019670585e9189601945b1836307be0bcc4f488fa80cb34c44ea827f0ee617a43e88c4b16c6130c7b0830500b7095446a403d8022083c186803d1d7a1d1424583df00b6002433f832b1d820fa420580670a5a05f40cd864f05d63b2440c8a3515121d74040817f0572028c14f8065166a06f41fa878d13aa01ac13f859d057e0e744ae406b903e2ef43c686a9012e3bec877862680cb03e44b6405b8022083c01e87451d7a122c2ca805b001201941ef864f103228d422e88210f8e1d7403589d5012e130c67c87d109c20fcc26f4097903e2ef46888b7b0422246a040c937176e24c2035ce23131101964b3896f21d618dc4a9403d861a0044107803d01020f7c014806505a641843278a7b012e122c680806b10d2264c4c8859d0fa2166c4ea8d311c16130c122816721a61c0c1a080bf020e1b52035c64f104229fc40c806b0b2e21c40a8406b951228d443a806b03d203a44858ced0d39025e00882fb007b)) (q (ReplayFast.packedGroup 6 0x21a432780ed9032039e1d88008812f015402d82e701a203a404b40e387622062068c003134a03a40018997124e04b400440978292194440c8a8521da43c47e0405b8c962064542805a80ab01540c58165012e06440bd812f14c241b411c409780aa00bc02a8165031605ec05e8003032a033c0044093800625cc1a1834c80b7024c49540558006015402d896911fe25cc5918819225e001c4b6808f8152250202dc08f14c2016c32888190152000c04b8947000e265a04bca85012e001c489906f11f502a63028a610b8a02140e481e32051025e001890f12c604c4493408f8006023c4cb890502920bb4799882a811f025c0a4808f12120f4c47e408f82920bb4591882b10320d24391808f1099025e001890f22be3dda02ac933125a24ac3258819103e2a143c3809314c2181402a83b717bd024e0018933127a052433a8b24811f193c40c8a89146a02f423083f9135e29d414e829f0861020600a864a80cf02cc141807e80cb251c4a08b25127d01861ca851a80b73f5c1f540498092118202ac8f91222222449540498eca02dc2f14025999614d43b840218c8a193c40c8a89146a332402a8ab10a02004609c80250579000e008802100060024024822b09862d6403785c10c921a22024c05b00220f7c32780090042000c2e085710c3a012426186890bca135c5c38015891a0052024c0030cce004401085c10012016c02483df0c9e20645448a3510ca259c498878d037a0184680845d0736149c5d6855f130a255c48d8885163e196c1ce888680c3000c40c87570042004424580650d1a018410b40658916004402d89310012000c010848100c2251410b8d6c80c330c484285c106ae02144548da10c62094a024c3df00ca193c2618689110220843e388190eba15c430e878d16b20124496896900c233e427082d500e205b453984fd090a0d8456e4061891e124c3278b590c3a15c4024894112d224b442e878d09861a244408a511046196440f87e110322a24030896b0fca22140ab8add0dca07dc14f8bdd067e077c144900280c30d8c32788210f8e207c53185710c3a14c4530806100e2245c7df8411151e004c1c080d91cf207ca032c3df0c9e20645448a3510ca259c49889830f1a2ac40de80811a02117c22e8431011e0e9402a8b33056e407c380806700c9020649883df0c9e20643ab808106d235b42408b8c8103259c1ef864f103228d46648931037a1e3443288230cb2207c3f08a89150a18744a2806711021a340408985110a055c0fb81df03522f7422d876081031a24440881f0f0e15c430e853100e2406c4ab406792ce0f7c3278819146a332449881bd15621e3443288230cb2207c3f08a89150a132c0338985163e094413f81cf03e9019e30284d680b7002402d801104560c84004805b03160044115848d09860d4c406879b0f7e117c26c80af22ea059200ac4c31032205c4108407146a1d742c987c7002a11742418881110a0e4c433405b80b60bc400480030ae2008430e801100ce024c48d8a4d0101024e5ac848d09861e3452888810d1201f41bf8071083a0442024c48d0986205c20380488103002400880210006016c178806705c2246c4c18a61130a13f4325881913721eba033c5c100cd016e0048021000617042b8861d0022193c40b878d00ce016c0088021000617040048067010208a40498803112a3d0c0544093800600842e08353178e122c40480af156d020600480110c9e206451a8021000617040338a550f1a208c32c8757130633240408945042e1a345b1916709161264240868306560e1c18c873906a1020601080030b820d4c5e3848b101202bc1638e6105ee2f241054067854e259c2618a5116b20d8c4a08bc709162e0c08e405b898612342c98b5900f9012603e8592807b131c264803c807300340cf8b74800701241068011045600240a78049002208ac0c58009091a130c01080030ba200e40bd8a9b02ca360c2a88bad03360e6c22e8a350f82137c21c8ad701d208e4171827700de0c6c2514039845608340a7822b0ba2360c2a880390641005624f8014809301240048021000617440088b8700b612343258819146a11740a2820080b7004402489450012000c010820116c615442f289d10a91012618680090102016c0248067133201f624684c314a2055c3c68a7300ca1f0440c84e106fe193a032ca3500c9019e24684c30d1222042fd878d00ce09fc327803114e62064184807c8093016c0408009000600444c38d17130a141400888651b961e344428b1f06c609cc13f809307be24c43278819146a1b6440581bd0092089c0fb83dd0b0608d42c4409380220c3401085d1054e04ac5e389e91236122c4818feb1d663b1c40480b5103e1c143f0877680b7020401080030ba200446c18551175a016c01c839b07be193c40c8a3508c2276c04983630945024e34585e502150206004801112ce016c82286b280b700242618021000617442a88bad14a21a241b185e51756071a001c011000608ac004837304ea0044115818b025e1234261805b02f62a6c273816480b7004411584c3171a1a34037836300b501b62d186af0a3901ae2c882051de5018e27f85a300c5019e24686890d1a1e345c685fb06fe0b542708a730f861f043cf80658eba117c18484848007192c004801100061a2440c875d146a) (q (ReplayFast.packedGroup 6 0x442013c02712cd05be24b8a0f0761014e029812502f608ac0c580eb219a0f540b2868b06c63aba029c053013f042c4b3893100d22caa029c61d0022014c288802700ba0444186807d80fa002202ec64f10421f1c40c8723146a0044288861d0942027c37084070cde33e41208b5f0e4214943e640278c9e208c32c881915121c8c496811d10ba25ac0cc89bb186e29741a18027163e34c425282710f9a1b8c03c823f02de0172029c1a703d206bc32788190e4606941008053035106be0f485710c9e206439181a503520054029d11b00a506a608e80071281069e498810b0cae25120d2c931024624a47cc83d11f35068631984f2819f076434440038006033a0cfc00307ad028600180a08337000c1a7419980060f1204cc00301310656001826c822b000c08a418f8006299a0bfc0031f6d05f60018cc282f3000c86e417380063c820b6c00309f105ae001916082cf000c8af4161800644320afc0030869055e001910882a3000c19a414f80063d9a0a2c0031e2d050e0018fa2827f000c79c413b80063caa09cc0031ebd04de00188488263000c43e412d80062692095c003035d049600181948247000c49e411f8006243a08ec00312e5044e00189a88223000c4cf410b80062632083c003132d0416001892681f7000c4a840ed8b6a1952071c64d0d122e7440c847f1fa10346001899f140209cc3bf82490f26269479c8c1b05690326326881f0fc21a9c40c8e2f09fa2a1439180c31046196406484fb06da3aac0a1810c819313f450086a7099e01ec1a3874104b62ca2061c5b50cda08f428e40a984a207d4049c347173501ce001896280af16bc24d8b9c80a7000c43e89511ebe0a6c1968b63171a29dc082902115a60e2412e87390e7a0a4402980571ca6356c117405580a6068c14488d105820e3c14f81711d1e030a024c78d0091012e001878d10fa1ab40fa80498b96273c0c74021936616a432688190e4619b40908ec90a76126c01081f513aa1e3413840218c9a207c5318bbd10322a1411e828b0a4618b40fd83c9075d00460108003002204bc0ca805503d616a40c5817b061626f41b2882f02f21e7c159402180060044097819500aa07ac2d4818b02f6087401087670ffa0c2c4de8afd105e06840d487d30f3e012c4ea8ad30091012e02584ab017e039c231829f074a0afa025c13f03ee0e8c1d680b708c5012613f808314be319a010c003002204bc0ca805503d6062c0bd821d0e46386c2d4866b02b22a145448a3501c60fe4024401180060154008892d12d201cc4b940118006008402583df0021011611b88188023011402a80210022024a022c00300aa008404980a9008a0bb4074890e8153000c02a8021082e20644c689a910fa0544049c003127a24c458b89388043000c010897312d224b402a8073939225ba010c0030042265c4998f3305ce01ca047c65d03ee280452f87c90e3e14246ce81d080e7000c4cb804d80d22ca2010c07300420b9c008402180e6000c02a82e71352193440c8a851512110440f878710fa13540478963009a2c940108124811f000c02a82e70c9a20644d4887d0192243c07480ec80e70f7c001893d00aa24e44d98069892e002202ac00300e60154115819502f6062c2508b13105e1f4c075820d005e01a409740738006023c496897300aa259c61583c48097265c78a8b2b126500463278819146a2a243918d3d00961914008404b8126193a008c5030a02012c008405581a204bc02a814709fa062c0bd819106ca03ec8c58003028e065410e84d50c3a13f4039906701ce2b0c5f18d370f061f7425487cf0b6a02dc3d689f7034202a207dc4fd031603ec15482ab148103ee00184fd031601cc3ee87ad0f06065410e861d01f61b0423085b50b661e7c33b40fb80060a7c14e84fd0316065410e84d5017e0ac41579057188212a44178d3d015103e62548a1481cf0d2c25580bf19ad038e5428a350e462ac43b88d3d02b2069a068c055011e25a43f280030c3a135442e892d12e625ac4a9864b1032207c3f08a010e4634f471780d10c96207c3c3881915ba2ac414f80a881a32f0400440a980b207d43cc8297089a0e7c1dc83ca812f0d2c5068b28811f000c30e808f015221a44cb80970006192c40c8a35017a458400440a980aa023c06880a90c9613f404940a992b60eac32580a91032140c2808a350e46448c07b8d3d02710346001896322be267c27e80a98c9601cc40c409390322ac432588190e4634f447b8add053e10c48118e88811f000c02a861d127a21443258819011e036c073408f926a24ac81b864b103e1f843d6893316ea090c001893d1256192c40f87e10d4e208c32c88190e460eac4ef85b3047e214430e808f03d219745af81f70e6e1cfc27d810c811f000c47c893d1256192c40c8a3510a224440cf86cf0011016e071864a80ab016c0c5817b025e01540018195043a03a411c8009092e075202dc00300b625cc49682e70126193c40c8007011d016e06882e700b62984328881901da001c07c80a9128d03e606882e700b62984328881901da001c5448a8514c202a449f8b3f1f32454a076c003151228d4542899712c6457c5588003124e3d6c6448cc713ee2de42b38d5907fa090409c40d1800624f4428805501b6187404bc0ed0c95016e02d82e700aa036c30e80d1012e) (ReplayFast.packedGroup 6 0x47c06b847905be2ad423a40518246001c0898ae3103e1f845de8819151228d40cf8a2b06d6053405e805d01060144146833f084a08fc1604083829a10546dc83fb1d25017667081bd0c8a1982028c14d026201640fb83ff0fe609fc5c785bb08cd01061ef8041000e214449a89391a5624b4326815514560dac40c881f0e462ef43f08e1b16be023a020c01900ba025c3268819103e208c53d8723177a1964715804110da25ac48f860706862b4c70d8051051e19740418fc4808320643918e2b1046196440f87e1177a2a2426a85ed14560d0c58989bb01460ff4020865d16be297c5008d9d0129025e32781e900ba0044288801910321c8c5448e2b012e21b44b583431c362d7c07481330406241c14e8719035a1d2a04bc8190e4638ac4118659103e1f8454481e909aa28ac1a18b131376028c1fe80410cba2d7c5008095830a356202ec64f000e25bc40c8723008f13bc004404186862b4c4ea85ed0152010417e828f08f9010605482fd012e191414e85391402220a00cc007003207ac0a385ed045604940bd818b219a12840b28b130d1620c41b18bbd1d5e09ec1478238803300641ef80070c9e206440f8821104628d45de8a7f0cb2000402080470246042c0b6811302fa047469889d51b3a2dec7f888bd0591011e0f483df000e193c40c882114fe00043e38723146a2bb40238931127224b469080c714ba055432e8a2a808f0a641ef864f104229fc000881f0fc2206439180cf137638ac2f68a2b153e16bc1b182d7039614e429e8645012e27541ff404187be001c327882114fe000440f8bbd103228d402e8123021604440b6811302fa047408f8d3113aa29740b990c51fe209c402386c50d62010202ec3df000e193c40c882114fe00043e3881f177a1c8c51a8aed00ba24c449c8d2b125a23e475080e513aa14ba02ec3df0c9e208453f8001103e1f8440c872314f6033c4dd8e2b0b5e01744b38903066e19dc3228a0080bb28ac54f814d0c9e206439189d500b9006604f80db07be001c04a81310246042c088811302fa0474082864f14561a2440c881f008e0dac1b684c7146a2ef4531827f04e23fc472b8018812b0f7c003864d103e2ef404a8931127234ac6c3409587be001c3268819103e2ef43918a7b01aa26ec06785af0b6202544328cbd12ae259c6ce843d0ced025632688190e460ca4003809481ab246c48b83430be1033e00389891c9a25ba04fc3df000e193440c87231d5e0d8c345817d197a34ac04ace4d1abd006600c828b03ed02061b88e7e80ef2d3403b407d983a39cc4b3405d9c5630dc705827f0ef207da015cec900ae00aa028ce2b1c3605640fb4007800e01441ef800680ab1acc2fb8080804f12444b340078022001c013807d00aa017404a82990141025602e8011000e01f41ba803680bb00440138007001201f402a855100ba027c32780cf10320a6454480d5012a16542138123023a047c14d90c081ab036416d405d82f6017403740cf8dfe03362f2881d0d150156269855108f205d406a80851e0227c4019819301e237ec0668135034213d2003c009004e00440038055024a05ec18580cf0b7e04940c584ef105e1e7c06f802508f2396405e816481bf380c04d8012819f051c10e8125041a00bc1ea8505137620c43f690e30a16160c3c68ba91b9609841ee847f04e6089c33840b787f60d143e640a181b20dd416c4055801201544288123126a24ac32688190e462c7c4968e5b0cb60d14054405580120154088834300f32ca424b896a80ab01e4004802709aa01546bb813100e6041440c881f104628d45318659163e1e34128870d023a196c0de81f5067e0a240d1838f116205c202ac4d50c3a02843268819103e20843918a890f0e29fc5e08885000205bc48b805512a606641a18b1f0f1a1adc24d8c5704fe0ee42a040a189aa036c029805481172c7c054407980120284004802700f204c4039864d103220845448a7f110a2c7c3c6825104e61bbc074811f0466047432d8f7703ea0e7419f82271c2501e626a80110a221874074864f1032207c41088230e462a243c38a7f0cb22214000808b11fe254c0cc8455068626ec58f849b04e202a43ba879500f208fc22680df05810286088805312d5015642e891706863acc59488191046126c5448659163e1e3402a80a8811728d411b8e58804b022c26980d904ad001e01384d5004a001a02ec18b024a23940b2402580120044288861d004a2144091893512520da43268cdf1032208c755849b008b1c8c32c805d1721009600480450262044407d81390536193440c875702ae03fc4428d390202009413940458012187432b8855008a250204fc0fb1282125c050407d8c1a00442a88bab002600442a88ad6800f05ec0a3818b00de0494003876706720a6c10e80e70d4a0da45b18ad3071229dc30081cc80bb39440ae40319d66244a013c011004e1544018822b0012130c095868915ae1794067824e806300c404f4053892e2caa018c61d0012130c0298123023a193c018848d1032208420380bf016e1d743e3848516b233e40818a7305a9014e26184910c9e2cac40c8b8310a20ec4496404d907a3a0c0fa4045892e193c0228808804f009c11580eb07aa0ca2013c0110a22187401380531262042c1a1804c80a71874008851100a6009c632805d00fa)))) (q (q (ReplayFast.packedGroup 6 0x375c00340b980221c1a058c0110e09027e00882a4812b0b14003407d8376001a03ac1bf000d01c617b800680970be400340458032012c02280b9000e027c00c804b00ea04140228eb3103228d408e847900660aec04a80350ba602bc63b9110808b001c04f8019009601d430e8009008a04442a8807d00e1027e00c804b013e02c405cc0070aa20be415d8dd30ba602e414940b1800e012c04f8551214e006403a807180e2174c15d409f800e002400c804b00ea187406d82f90576174c01a806700fe322c0508fab032e0d8c71d80b11ea101d60038303006d012e074804b020e01d43268819146a00cc04f811d001205ac05784790129027e0cd8072812b001c17c8d4080b725ac3c680bc809703a430e800901b6006404f804b00b63e7404a832b055a032a025c00705f2012a04fc007013e022e24b849b10ba245c4b4809512d6358404540bd868e133a05cc37501a502c624b805a811f001c0d981ee80f3023c43a405b966a007c02d406580f2192a00cc01900863fac03280a9813e001a032c019008601d47f5802500c9029617981788147245c17a88fe80a7014c003409f93a201fa04bc10505ea047a04ac2f1122d009600380b313d211e4012837681070bcc482408185e6241a03ac2f10209019600380191fd60b840338009004e0f0a025c0670785010603a8267085605c200cc00700ca0104025811300e603ec00c85310362041400481390c9a0a3c6e28a770102294403d8725103e29ec5318c0301dd019600c80410096044c039864d1046196440f8787020e03ec098811d02ce04e45b18b8d0bca010c0828127051e151c1c683b702822c2c0874043800e0bdc074804302b60212025c0190096015e2a88213000d012e30e804101f604c400c8531020e04e4039864d1032207c4118a850eae298c32c8b63171a179408e81670012196c04081b70f763dcc317848104ce097413183a1070e0c740828bed0c8a012c592404f80763c246d587628083001c00c804f012a193c40c87230012020c24b866b0b2a04f402085af1f2e15c472d8241146a02c43ae806500ad02560038019009e1544109407182563d3a032c64d104619642db891313aa0a3c6b8878d0055013e038804f02922a14391866d17e60ccc4a384ff00c901c603880090c9a20643919033092e020e42e808280e3002432688190e4602545c888230cb218742b880190a62299404084970cd23f9c1b48b8d070e108c12e8070812b24fc4a08aab128d023e5148bb4804f125c0134083928216dc4b7407da14e001a03cca0700f9017e07e84990662209a02bc0111cb6125c335824116be202410d80590dd21e4c08d80c080ab001c074805382a602e2023c64d140e3cd2020ccdf129900fe43a805b12dd00de78280068063016c47f40198062044409c8173001200c409c80fb003204740888131006e041475988230cb222140408d3904e209fc039865b0a420e241c38289022e07d201bc007149a04fc5b140318062002401f886d129200dc4cd403f8062002400c8511007e0da45158875008100fe42a894d1456015c0aa836b015100de2db864c806300240188949066601e2018c009007e00dc0038019001225040188497160e41fa01bc64d06d2206441180370e4619645c88a65110a372c0408d391ca20ff486a403f800e187400480190a2215c452680310c9e0da41998819104600dc39186591cb62e44532885d007d00c60048855128200c424b881914f62ca45ce8a35068a0d1c442878d163e02a4122825907f61c0c052810280830da40204045823a015408540419456193466f8819104600dc39186591722372c01fce5107fa1f3201bc3691d55006600c81070222047407d864d10322a1409c803702ce2bea01bc107022219346e58a2b1a72208c32c8819146a0474728800904a21fbc66485b8803300644c7894710d23d844b48a2b0c9a337c40c88231d5612a40224019803221b44a48f8312d60ccc3268cdf1032208c75584a90e46196419d8b8d16c62b4c4078386803313f4326881f0fc21a9c40c8a850e46030c55c8e2f01520022008c2a7000f00dc0bd81190022001c01b81eb024a05ec01f8239051e01043b38e4506c6079400c4041806e1c8c020403f80ba006201bc3df000e00dc49c864d13aa2064391812310a224b45af80090f1a396c1a2802a806f011c08e8007022604c41738011003214c43268819103e28d453189d500a600dc082828f00123b243c6827104fe09cc362877f190a06f402f833f03ee196c24a8a0f007d017e17380070c9a206451a8009008e04743c6811313aa3b2413880190022014c01b8105051e207c531853104e61dfc64281bd0e1a208c32c88210f8e0e3c039805f1f29014e00c800701f604dc2ea8b62808f011c0298008806f3be44d68c01006d011e0048007008d01760668ef880a70d0c173864d16522064411849d0e462a2432c8e2b01462b4c028c9d50055011e029896e803300640bd81190032051c0c581250616010441788350f3e1d343ef865915a6001c0f585ed13aa0494185817b043a05540048497110a09fc139804703ee338405f8645044e40c4231404784e60c442d790df1d021a5c094404183160494023817a8033006400380110a220104088817d023a1a2400381131456048c571881f0fc213041b184d500a2) (ReplayFast.packedGroup 6 0x26428b401980060004115812f031603ac106835d087500560008147025e00240018001031601bc19984fd08b2125c72d82a305420dbc5c6882f0bfe1804266879f1cbe0e42008c00109b5003e0008108801700040c5906703210016000821c80070494000c0050006000408f811d0262003c02e8105012e194440f8bbd0016044c4ea828f002204b40bf8c4b0fa236742f58279078e07dc0e08008801700642a881e106ea128a002c0010222003c08e8003023e1dbc58f881f0fc2206400c830d002204b428288a5145e372c500836d00f6092413987250f02202c0c480b101ba002c05a80ab15020ef2000c00f0006000417080150002000c040801b003a001200dc00f05c2000c01b8fea800b100c00282f3121500564e28fea80030074004801b00120074001864d104229fc007800110321c8c51a85110c3a024c00f801512d9006e04980030c9a208453f800110321c8c00d89a1003f0124026883d1bb90076008800e8037000c326882114fe00040498ea50035005e0f180c2802b125c72d8e73016e1172008c003003200442e48085017e027406182cf182d004e2df8011810a026c87480d8801f000c009811f020e0064186876f1032207c54286d9177a00540968c2f001e044c0af817f0276063c46a87d10bd6007a007c013020e0474001811f0ede20645428015025a2d4c098861d00220414031800f002e07d2007c61d001e004c08e8003023e1dbc00a812d185e207c3c381070b9609c41408072802f000c30e80110026041408e811f0ede208453f82f31a4a00ec039400f80260044082800f09aa000c08f876f104229fc40f8a6305e61e341b6868b0d1a013c0394011802e004c08e8003023e1dbc00a812d185e041c40c8a8516a605844118659104229fc179813100320c340f4802b14ee1a34014801104e21cf40fa816902190046098816302964034008401780260474001811f0ede00540968c2f020e20645428b5302c2207c3f086d905e604c400c830d0222045409f88a514022ea46e58421029a1cd400b806307fe097c05d84ad13ce11fc40440178026000c08f876f002a058440f87e1022228040968c2f1752372c0a6807b0e4a229417980dd1d8d003e009811d0006047c3b78015025a30bc0838819150a2d4c0b088230cb220843e38a7f05e604c4085816d002e34c4180806d003a0414138827f0f2a07d41e6800f1a490076001811f05e604c40f4802b0d161a342fe803c802f004c0838015025a0584001811f05e604743b788230cb22064542816d00da042c1808d3117fa207c3f086d900320c34088813f0d4e01ec12480d1095a1cec3c0803904310056009801502262754004878d00390056009811d0006047c3b7881f0f0e298c40c8a3505e6041c098861d002a13540048cc900420444302807302ce3dcc01381051afa0c7c1db87970a9e005c0fb40278026008453081108043004c08e8003023e1dbc40c8a35020e0064004878d103e1f8418684fd0d4e2804124827f15ba1e040328105007202e4053816a802b1874009811d0006047c3b7810b0ae20054004401f83020fb200ecec904e209fc009811d0006047c3258819146a2a14083813102ce05ac7b980b50db60182009c003004e192c40c8a850e4601e4009801f109a002424b801c803f004c01380030c96206454280790ae2002400f801d814625a4010896e8027007400c80710182076c050836300260f04016402b86c60302013c0270292192c0ce8819150a1c8c5da884d0242002424d8497068a25b402481f4804f187400e8531000615c43258819103e20843918a630f0e29fc0158feb00020024013801f006213544b489171c0e1e344a9803b012600fc335866d093607dc101870f0dce03141be83830d160104317403f8b6600ec07682030f2e1b9c18f80c50a3202441c0843e8057298400ec009008e2f840a4802b00063fac0228651173a20ac5b68819103e126c24e8345003a1f840fa803f00922662023c5710056000c7f5864d1032207c54287e1157200240458b9d1652090400f805b12d1009e0018027003e014c018403f8f1a133a00fc49700320c343258f9d166a20641a38345003e28d4391875d1cb219ac1fd805904361e4c3818cf5072601da015c1e9000601940a48be1007e187401580a500a219340238b9d0d720d1c1a288170952031c0c18ac2807f01940f4864b10322a143918ab9109a01a401f4065803201560478084807f000c47f8969007e25aa029cbfb12cd01464c9898f000a2642022cbe10006264478f808301c500fe17980c88007000c022804b0226322c1b18a2b01520442010c021122d00ae4b5800512d9000e054804500aa000a00dc78d00a1000e004801b08f2011400c804b01d201fc64580d701660284019884301e62c440578475078210cc216814f139a000a00dc0a90056006c02280528057006c0228019019e01d4195819d1f3a16540a1852d0b323d0c0448fae80370024013804501b6053c0a284c303e2192c34680e1007e3e74203806500360dac1bc85b10055001e03380068023004403540d9a222001a06ad07f000d02ce059800681a7293400340cfa216001a01ac035000d03364f48006818b004406240cb9ede001a063c0110355030e854800681833b84003409d813a001a03fc07f000d02fe6ea8006817b)) (q (ReplayFast.packedGroup 4 0x61c1b68022801f000c0058001001a005423d818b028e17b45bd87fd0e46003a00ac013000e0214005807d01960b0c8144013801a00040a385ed06dd00465aa800c801f000c7398008801b002c00081ea8017003402b800a801b000c0008009001a0d940c5849717a50036000800b02a2298411c819106ca02a40008003000a04bc0a880eb09aa16cc0c58009092e18740b282ef0076117422787a101da1e1c209400b8002000c004818b00160c340a3800d041a00bc1ea85050d1239cc345808d099a132c417883106c60dac3cf87ed019a09142c28165031a027c05a8e58801b002c00980068017000400180050012001c0a3806f0316125c1b78369002229945c685ff0c02034c075882f106a133413f82390f3e1cac32c802502ca0644177803b00be03dc0fe4007800200541868147025e001c0b28009001608e40c58005000613f424b888501f20bbc58f8d61001a003c168400d800a000c6b084fd06da197413f8273105e20d40fb83110f3e1f7c385834702d202ec36f8bcd015a0034058400b800200240a381e90015003e478800280170004001818b092e04bc27e819106ca003c005845d20ae16d42d9879f030620bc5af80c6800f005400c80e9000211e40a3804b0166035c0668035000e00cc58880f508ea0d8c600809502ee) (q (ReplayFast.packedGroup 2 0x4c00b8084800f000c000800500de001c11c8369066600240c58b4b106a1964008800e8027003400180010012064409782870315003e0548164800f01540214005801a002c0008003000a051c00385ed03160554009830d002a11ec10681ed001e08e4038807501aa02f419583e9032a09ac3ef88a50d16) (ReplayFast.packedGroup 1 0x38003001e002c0068001000a021c009805d047200242ee818a801f001c001800b000211ea003c005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472487 : (runProg 6 (evenMask 217) (s2472487,get4 s2472487 0) p2472487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h63 h64 h91 h100 h105 h107 h122 h125 h127 h191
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
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2472487 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,Z987,(R u70 Z1940 70),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z303 71),Z3940,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,Z2280,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z599,(R Z4023 u109 109),Z599,Z599⟩,(R u91 Z1411 91),(R u57 Z2496 57),Z3445⟩,⟨⟨(R u1 Z798 1),(R Z4138 u109 109),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1595 32),Z2716,Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3863,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1041,(R u7 Z1977 7),Z2863⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3962 u109 109),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),Z2341,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u6 Z653 6),Z4043,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1476 u89 89) u125 125),(R Z2566 u58 58),Z3501⟩,⟨⟨Z854,Z4158,Z854,Z854⟩,Z1698,Z2759,Z3712⟩⟩,⟨⟨⟨Z164,Z3899,Z164,Z164⟩,(R u6 Z1077 6),Z2022,Z2910⟩,⟨⟨Z442,Z3980,Z442,Z442⟩,(R Z1295 u58 58),Z2382,Z3339⟩,⟨⟨(R u7 Z695 7),(R Z4079 u106 106),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1493 32),Z2627,Z3550⟩,⟨Z889,(R u107 Z1789 107),Z2781,Z3759⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3921 u109 109),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1124 7),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z539,Z4002,Z539,Z539⟩,Z1375,(R (R Z2458 u44 44) u64 64),Z3390⟩,⟨⟨Z739,(R Z4110 u100 100),Z739,Z739⟩,(R Z1533 u96 96),Z2688,Z3602⟩,⟨Z937,(R Z1875 u5 5),Z2803,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1000,(R u70 Z1947 70),Z2836⟩,⟨⟨(R u71 Z311 71),Z3944,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1174 32),(R (R Z2302 u41 41) u61 61),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,Z1421,(R u57 Z2503 57),Z3456⟩,⟨⟨(R u1 Z806 1),Z4143,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1610 32) u64 64),(R Z2726 u61 61),Z3658⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,(R Z1051 u69 69),(R u71 Z1993 71),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z379 1),Z3966,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1271,Z2346,Z3319⟩,⟨⟨(R u70 Z667 70),Z4049,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2589 u113 113) u122 122),Z3509⟩,⟨⟨Z863,Z4163,Z863,Z863⟩,Z1705,Z2764,Z3735⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3903,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),Z2033,Z3052⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3984,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R (R Z1319 u89 89) u122 122),(R u63 Z2392 63),Z3353⟩,⟨⟨(R u7 Z703 7),Z4084,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,(R (R Z2642 u113 113) u123 123),Z3563⟩,⟨Z897,Z1812,Z2785,Z3763⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3925,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u107 (R u105 Z2198 105) 107),Z3178⟩,⟨⟨(R Z552 u44 44),Z4006,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1389,Z2463,Z3417⟩,⟨⟨(R u32 Z751 32),(R Z4116 u106 106),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u63 (R u32 Z1538 32) 63),(R Z2696 u100 100),Z3616⟩,⟨Z951,Z1905,(R u63 Z2808 63),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z1958,Z2845⟩,⟨⟨Z315,Z3948,Z315,Z315⟩,Z1186,Z2332,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨(R u6 Z638 6),Z4032,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1442,Z2541,Z3472⟩,⟨⟨Z814,Z4148,Z814,Z814⟩,(R u1 Z1644 1),(R (R Z2751 u113 113) u125 125),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1063 6),(R u71 Z2002 71),Z2890⟩,⟨⟨Z422,Z3970,Z422,Z422⟩,Z1277,Z2354,Z3323⟩,⟨⟨(R u70 Z674 70),Z4055,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1484 32),Z2594,Z3515⟩,⟨Z871,Z1716,Z2768,Z3743⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3907,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u70 Z1100 70),Z2045,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z500 u27 27) u43 43),(R Z3992 u100 100),(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u91 Z1354 91),(R u107 Z2413 107),Z3376⟩,⟨⟨(R u71 Z717 71),Z4088,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2674,Z3569⟩,⟨(R Z919 u27 27),(R (R Z1824 u44 44) u52 52),Z2790,Z3776⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3929,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1146 71),(R u107 (R u105 Z2209 105) 107),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z575,Z4010,Z575,Z575⟩,(R u32 Z1393 32),Z2482,Z3427⟩,⟨⟨Z761,(R Z4120 u106 106),Z761,Z761⟩,(R u63 Z1550 63),Z2700,Z3620⟩,⟨Z972,(R u6 Z1915 6),Z2813,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3859,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1025 u5 5),(R u7 Z1971 7),(R Z2857 u127 127)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3956 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1215 u96 96),Z2336,Z3304⟩,⟨⟨(R u6 Z647 6),(R Z4039 u109 109),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1452 u61 61),Z2560,Z3491⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4153,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1661 u41 41),Z2755,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3895,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1071 6),Z2011,Z2906⟩,⟨⟨Z433,Z3974,Z433,Z433⟩,(R Z1291 u58 58),(R (R Z2376 u106 106) u109 109),Z3331⟩,⟨⟨Z682,Z4059,Z682,Z682⟩,Z1488,(R (R Z2616 u52 52) u59 59),Z3522⟩,⟨Z878,Z1749,Z2777,Z3754⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3915 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),(R Z2063 u100 100),Z3097⟩,⟨⟨(R u107 (R u91 Z519 91) 107),(R Z3998 u109 109),(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2439,Z3384⟩,⟨⟨(R u71 Z727 71),(R Z4106 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,Z2680,Z3593⟩,⟨Z928,Z1864,Z2794,Z3783⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3933,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R u107 Z2256 107),Z3200⟩,⟨⟨Z580,Z4016,Z580,Z580⟩,(R u91 Z1404 91),Z2486,Z3437⟩,⟨⟨(R Z786 u96 96),(R Z4134 u109 109),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1588 32),Z2706,Z3635⟩,⟨(R Z976 u52 52),(R u6 Z1923 6),Z2818,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,Z988,(R u70 Z1941 70),Z2829⟩,⟨⟨(R u71 Z308 71),Z3941,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1168 32),(R (R Z2297 u41 41) u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z601 u5 5),Z4024,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1415,(R u57 Z2497 57),Z3446⟩,⟨⟨(R u1 Z800 1),Z4140,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1601 32),(R Z2721 u61 61),Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3864,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1043,(R u7 Z1978 7),Z2869⟩,⟨⟨(R u1 Z370 1),Z3963,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1235 57),Z2342,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z656,Z4044,Z656,Z656⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2567 u52 52) u58 58),Z3503⟩,⟨⟨Z856,Z4159,Z856,Z856⟩,Z1699,Z2760,Z3713⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3900,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1086 70),Z2023,Z2911⟩,⟨⟨Z443,Z3981,Z443,Z443⟩,Z1312,(R u63 Z2385 63),Z3341⟩,⟨⟨(R u7 Z697 7),(R Z4081 u109 109),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1494 32),Z2630,Z3555⟩,⟨Z892,(R (R Z1795 u97 97) u100 100),Z2782,Z3760⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3922 u109 109),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1126 7),(R (R Z2142 u41 41) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z548,Z4003,Z548,Z548⟩,(R u32 Z1386 32),(R (R Z2460 u44 44) u64 64),Z3412⟩,⟨⟨(R u32 Z745 32),(R Z4111 u100 100),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1534,Z2691,Z3613⟩,⟨(R u91 Z939 91),Z1881,Z2804,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1001,(R u70 Z1949 70),Z2838⟩,⟨⟨(R u71 Z312 71),Z3945,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,Z2329,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z4028,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R Z1427 u96 96),(R u57 Z2505 57),Z3458⟩,⟨⟨(R u1 Z808 1),Z4144,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 Z1611 32) u64 64),Z2730,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1053 u69 69),(R u71 Z1994 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3967,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1272,Z2348,Z3320⟩,⟨⟨(R u70 Z668 70),(R Z4051 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,(R (R Z2591 u113 113) u122 122),Z3510⟩,⟨⟨Z866,Z4165,Z866,Z866⟩,Z1707,Z2765,Z3737⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3904,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),Z2034,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z471 u73 73) u106 106),Z3987,(R (R Z471 u73 73) u106 106),(R (R Z471 u73 73) u106 106)⟩,(R (R Z1320 u89 89) u122 122),(R u63 Z2396 63),Z3372⟩,⟨⟨(R u7 Z704 7),Z4085,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,(R (R Z2644 u113 113) u123 123),Z3564⟩,⟨Z898,(R (R Z1820 u44 44) u52 52),Z2786,Z3764⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3926,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u107 (R u105 Z2200 105) 107),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z553 u44 44),Z4007,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1390,Z2464,Z3422⟩,⟨⟨Z752,(R Z4117 u106 106),Z752,Z752⟩,(R u63 (R u32 Z1543 32) 63),(R Z2697 u100 100),Z3617⟩,⟨Z952,(R u6 Z1909 6),Z2810,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1013,(R u7 Z1965 7),(R Z2853 u127 127)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3951,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1193,Z2333,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨(R u6 Z641 6),Z4034,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1445,Z2547,Z3475⟩,⟨⟨(R u65 Z821 65),Z4149,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1647 1),(R (R Z2752 u113 113) u125 125),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1065 6),(R u71 Z2003 71),Z2893⟩,⟨⟨Z424,Z3971,Z424,Z424⟩,Z1283,Z2355,Z3324⟩,⟨⟨(R u70 Z676 70),Z4056,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1485 32),Z2606,Z3517⟩,⟨Z873,Z1718,Z2770,Z3746⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3908,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),Z2051,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u91 Z506 91),(R Z3993 u106 106),(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1356 91),(R u107 Z2415 107),Z3378⟩,⟨⟨(R u71 Z720 71),(R (R Z4102 u100 100) u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2675,Z3570⟩,⟨(R Z924 u27 27),(R (R Z1825 u44 44) u52 52),Z2791,Z3778⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3930,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1148 71),(R u107 (R u105 Z2211 105) 107),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z577,Z4011,Z577,Z577⟩,(R u32 Z1394 32),Z2483,Z3433⟩,⟨⟨Z769,(R Z4121 u106 106),Z769,Z769⟩,(R u91 Z1571 91),Z2701,Z3627⟩,⟨(R Z973 u52 52),(R u6 Z1918 6),(R u63 Z2814 63),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3860,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1027 u5 5),(R u7 Z1973 7),(R Z2858 u127 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3957 u106 106),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1223 57),Z2337,Z3307⟩,⟨⟨(R u6 Z648 6),Z4040,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1453 u61 61),(R (R Z2562 u52 52) u58 58),Z3495⟩,⟨⟨Z845,Z4154,Z845,Z845⟩,Z1693,Z2756,Z3707⟩⟩,⟨⟨⟨Z161,Z3896,Z161,Z161⟩,(R u6 Z1073 6),Z2016,Z2907⟩,⟨⟨Z434,Z3975,Z434,Z434⟩,(R Z1292 u58 58),(R (R Z2377 u106 106) u109 109),Z3333⟩,⟨⟨Z686,Z4060,Z686,Z686⟩,Z1490,(R (R Z2618 u52 52) u59 59),Z3524⟩,⟨Z880,Z1752,Z2778,Z3756⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3916 u100 100),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),Z2135,Z3098⟩,⟨⟨Z527,Z3999,Z527,Z527⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2444,Z3385⟩,⟨⟨(R u71 Z729 71),(R Z4107 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,Z2682,Z3595⟩,⟨(R u91 Z929 91),Z1866,Z2796,Z3784⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3934,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1155 71),(R u107 Z2259 107),Z3204⟩,⟨⟨Z587,Z4018,Z587,Z587⟩,(R u91 Z1405 91),Z2487,Z3439⟩,⟨⟨(R Z789 u96 96),(R Z4135 u109 109),(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1589 32),Z2707,Z3641⟩,⟨(R Z977 u52 52),(R u6 Z1924 6),(R u63 Z2820 63),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R u1 Z7 1),(R u1 Z7 1)⟩,Z993,(R u70 Z1944 70),Z2833⟩,⟨⟨(R u71 Z309 71),Z3942,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1170,(R (R Z2299 u41 41) u61 61),(R Z3210 u122 122)⟩,⟨⟨(R Z602 u5 5),Z4025,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,(R u57 Z2499 57),Z3452⟩,⟨⟨(R u1 Z802 1),Z4141,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1608 32),(R Z2722 u61 61),Z3654⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3866,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1045,(R u71 Z1988 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3964,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1237 u27 27),Z2343,Z3317⟩,⟨⟨(R u70 Z661 70),Z4045,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),Z2580,Z3505⟩,⟨⟨Z858,Z4160,Z858,Z858⟩,Z1701,Z2761,Z3715⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3901,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1089 70),Z2025,(R u57 Z2927 57)⟩,⟨⟨Z446,Z3982,Z446,Z446⟩,(R (R Z1317 u89 89) u122 122),Z2386,Z3351⟩,⟨⟨(R u7 Z700 7),Z4082,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1496 32),Z2639,Z3557⟩,⟨Z894,Z1800,Z2783,Z3761⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3923,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),(R (R Z2143 u44 44) u58 58),(R Z3104 u122 122)⟩,⟨⟨(R Z550 u44 44),Z4004,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1387 32),(R (R Z2461 u44 44) u64 64),Z3413⟩,⟨⟨Z746,(R (R Z4114 u106 106) u109 109),Z746,Z746⟩,(R u32 Z1536 32),(R Z2694 u100 100),Z3614⟩,⟨(R u91 Z942 91),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2806,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1002,(R u70 Z1950 70),Z2839⟩,⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1178 32),Z2330,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z633,Z4029,Z633,Z633⟩,Z1428,(R u57 Z2506 57),Z3469⟩,⟨⟨(R u1 Z809 1),Z4145,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2747 u113 113) u125 125),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1057,(R u71 Z1997 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3968,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1274,Z2351,Z3321⟩,⟨⟨(R u70 Z670 70),(R Z4052 u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1482 32),(R (R Z2592 u113 113) u122 122),Z3512⟩,⟨Z868,Z1710,Z2766,Z3739⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3905,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1097 70),Z2035,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3988,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,(R Z1321 u122 122),(R u63 Z2398 63),Z3373⟩,⟨⟨(R u7 Z706 7),Z4086,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1506,(R Z2645 u123 123),Z3566⟩,⟨Z902,(R Z1821 u44 44),Z2787,Z3773⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3927,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),(R u107 Z2203 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z568,Z4008,Z568,Z568⟩,Z1391,Z2472,Z3424⟩,⟨⟨(R u32 Z755 32),(R Z4118 u106 106),(R u32 Z755 32),(R u32 Z755 32)⟩,(R u63 (R u32 Z1544 32) 63),(R Z2698 u100 100),Z3618⟩,⟨Z956,(R u6 Z1912 6),(R u63 Z2811 63),Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3854,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1019,(R u7 Z1967 7),(R Z2854 u127 127)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3952,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1210 u96 96),Z2334,Z3301⟩,⟨⟨(R u6 Z642 6),(R Z4036 u100 100),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1450 u61 61),Z2548,Z3477⟩,⟨⟨(R u65 Z824 65),Z4150,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1650 1),Z2753,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1067 6),(R u71 Z2004 71),Z2896⟩,⟨⟨Z425,Z3972,Z425,Z425⟩,Z1286,Z2369,Z3325⟩,⟨⟨(R u70 Z677 70),Z4057,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,Z2613,Z3519⟩,⟨Z875,(R (R (R Z1741 u97 97) u100 100) u106 106),Z2771,Z3749⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3911,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),(R Z2059 u100 100),Z3095⟩,⟨⟨(R u107 Z507 107),(R Z3994 u106 106),(R u107 Z507 107),(R u107 Z507 107)⟩,(R u91 Z1365 91),Z2435,Z3380⟩,⟨⟨(R u71 Z723 71),(R (R Z4104 u100 100) u109 109),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,Z2677,Z3589⟩,⟨Z925,Z1852,Z2792,Z3780⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3931,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R (R u107 Z2221 107) u123 123),Z3198⟩,⟨⟨Z578,Z4012,Z578,Z578⟩,Z1395,Z2484,Z3434⟩,⟨⟨Z772,(R Z4132 u109 109),Z772,Z772⟩,(R u91 Z1572 91),Z2703,Z3632⟩,⟨(R Z974 u52 52),(R u6 Z1920 6),(R u63 Z2815 63),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3861,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1028 u5 5),(R u7 Z1974 7),Z2859⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3958 u106 106),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1225 57),Z2339,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R u6 Z650 6),Z4041,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1454 u61 61),(R (R Z2563 u52 52) u58 58),Z3498⟩,⟨⟨Z847,Z4155,Z847,Z847⟩,Z1695,Z2757,Z3708⟩⟩,⟨⟨⟨Z162,Z3897,Z162,Z162⟩,(R u6 Z1074 6),Z2017,Z2908⟩,⟨⟨Z437,Z3976,Z437,Z437⟩,(R Z1293 u58 58),(R (R Z2378 u106 106) u109 109),Z3335⟩,⟨⟨(R u7 Z688 7),Z4061,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1491,(R (R Z2619 u52 52) u59 59),Z3545⟩,⟨Z882,(R Z1768 u43 43),Z2779,Z3757⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3917 u106 106),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1120 7),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z533,Z4000,Z533,Z533⟩,(R (R u91 Z1373 91) u123 123),Z2450,Z3386⟩,⟨⟨(R u71 Z732 71),(R Z4108 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1528 u96 96),Z2684,Z3596⟩,⟨(R u91 Z933 91),Z1869,Z2797,Z3786⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3935,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1156 71),Z2268,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z590,(R Z4020 u100 100),Z590,Z590⟩,(R u91 Z1409 91),(R u57 Z2490 57),Z3441⟩,⟨⟨Z792,(R Z4136 u109 109),Z792,Z792⟩,(R u32 Z1590 32),Z2712,Z3645⟩,⟨Z981,(R u6 Z1925 6),(R u63 Z2821 63),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3832,(R u1 Z10 1),(R u1 Z10 1)⟩,Z998,(R u70 Z1946 70),Z2835⟩,⟨⟨(R u71 Z310 71),Z3943,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1172 32),(R (R Z2301 u41 41) u61 61),(R u63 Z3231 63)⟩,⟨⟨(R Z606 u5 5),Z4026,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1417,(R u57 Z2502 57),Z3454⟩,⟨⟨(R u1 Z804 1),Z4142,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 Z1609 32) u64 64),(R Z2725 u61 61),Z3656⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3868,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1048,(R u71 Z1991 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3965,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1269,Z2345,Z3318⟩,⟨⟨(R u70 Z664 70),Z4046,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2588 u113 113) u122 122),Z3508⟩,⟨⟨Z860,Z4162,Z860,Z860⟩,Z1704,Z2762,Z3733⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3902,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),Z2028,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,(R (R Z1318 u89 89) u122 122),(R u63 Z2390 63),Z3352⟩,⟨⟨(R u7 Z701 7),Z4083,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1497 32),(R (R Z2641 u113 113) u123 123),Z3559⟩,⟨Z896,Z1803,Z2784,Z3762⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3924,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u107 (R u105 Z2197 105) 107),Z3158⟩,⟨⟨(R Z551 u44 44),Z4005,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1388 32),Z2462,Z3415⟩,⟨⟨(R u32 Z749 32),(R Z4115 u106 106),(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1537 32),Z2695,Z3615⟩,⟨Z947,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2807,Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3839,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1003,(R u70 Z1951 70),Z2844⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3947,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1181 32),Z2331,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u6 Z635 6),Z4030,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1431,Z2511,Z3470⟩,⟨⟨(R u1 Z811 1),Z4147,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2748 u113 113) u125 125),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1060 6),(R u71 Z2000 71),Z2887⟩,⟨⟨Z421,Z3969,Z421,Z421⟩,Z1275,Z2353,Z3322⟩,⟨⟨(R u70 Z673 70),(R Z4054 u109 109),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1483 32),(R Z2593 u122 122),Z3514⟩,⟨Z870,Z1715,Z2767,Z3742⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3906,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1099 70),Z2039,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z474,(R Z3991 u100 100),Z474,Z474⟩,(R u91 Z1353 91),(R Z2404 u43 43),Z3375⟩,⟨⟨(R u71 Z714 71),Z4087,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,(R (R Z2646 u113 113) u123 123),Z3568⟩,⟨Z905,(R (R Z1823 u44 44) u52 52),Z2788,Z3775⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3928,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1144 71),(R u107 (R u105 Z2207 105) 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z574,Z4009,Z574,Z574⟩,(R u32 Z1392 32),Z2473,Z3425⟩,⟨⟨(R u32 Z758 32),(R Z4119 u106 106),(R u32 Z758 32),(R u32 Z758 32)⟩,(R u63 Z1549 63),(R Z2699 u100 100),Z3619⟩,⟨Z963,(R u6 Z1914 6),Z2812,Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,Z35,Z35⟩,Z1022,(R u7 Z1968 7),(R Z2856 u127 127)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3955 u100 100),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1213 u96 96),Z2335,Z3302⟩,⟨⟨(R u6 Z644 6),(R Z4037 u106 106),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),Z2551,Z3488⟩,⟨⟨(R u65 Z830 65),Z4151,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1653 1),Z2754,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1069 6),Z2005,Z2902⟩,⟨⟨Z431,Z3973,Z431,Z431⟩,Z1290,Z2371,Z3328⟩,⟨⟨(R u70 Z679 70),Z4058,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,(R (R Z2615 u52 52) u59 59),Z3521⟩,⟨Z876,Z1746,Z2776,Z3753⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3912,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1110,(R Z2060 u100 100),Z3096⟩,⟨⟨(R u107 (R u91 Z510 91) 107),(R Z3997 u109 109),(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2437,Z3382⟩,⟨⟨(R u71 Z726 71),(R Z4105 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,Z2678,Z3591⟩,⟨(R u91 Z926 91),Z1860,Z2793,Z3782⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3932,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1152 71),(R u107 Z2255 107),Z3199⟩,⟨⟨Z579,Z4015,Z579,Z579⟩,(R u91 Z1403 91),Z2485,Z3436⟩,⟨⟨Z778,(R Z4133 u109 109),Z778,Z778⟩,(R (R Z1584 u96 96) u127 127),Z2704,Z3633⟩,⟨(R Z975 u52 52),(R u6 Z1921 6),(R u63 Z2817 63),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3862,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1039,(R u7 Z1976 7),Z2862⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3961 u109 109),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1226 57),Z2340,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u6 Z651 6),Z4042,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1456,(R (R Z2565 u52 52) u58 58),Z3500⟩,⟨⟨Z849,Z4156,Z849,Z849⟩,Z1696,Z2758,Z3710⟩⟩,⟨⟨⟨Z163,Z3898,Z163,Z163⟩,(R u6 Z1076 6),Z2019,Z2909⟩,⟨⟨Z440,Z3979,Z440,Z440⟩,(R Z1294 u58 58),(R (R Z2380 u106 106) u109 109),Z3337⟩,⟨⟨(R u7 Z694 7),(R Z4078 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1492 32),(R Z2620 u59 59),Z3546⟩,⟨Z886,(R Z1772 u43 43),Z2780,Z3758⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3918 u106 106),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1122 7),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z538,Z4001,Z538,Z538⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2456 u44 44) u64 64),Z3388⟩,⟨⟨Z735,(R Z4109 u100 100),Z735,Z735⟩,(R Z1531 u96 96),Z2686,Z3598⟩,⟨(R u91 Z935 91),(R Z1874 u5 5),Z2802,Z3787⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3936,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1158,Z2278,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z596,(R Z4021 u106 106),Z596,Z596⟩,(R u91 Z1410 91),(R u57 Z2493 57),Z3443⟩,⟨⟨(R u1 Z795 1),(R Z4137 u109 109),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1593 32),Z2713,Z3647⟩,⟨Z986,(R u70 Z1938 70),(R u63 Z2823 63),Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472487 ok2472487)
