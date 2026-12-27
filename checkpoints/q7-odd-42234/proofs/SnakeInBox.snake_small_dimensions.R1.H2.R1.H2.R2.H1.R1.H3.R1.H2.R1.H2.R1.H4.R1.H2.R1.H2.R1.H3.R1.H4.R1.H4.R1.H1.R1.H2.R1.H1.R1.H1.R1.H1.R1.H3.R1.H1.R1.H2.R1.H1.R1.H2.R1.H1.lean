import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2115163 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16040943791) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 3490133) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 136355146301546) (lf 55531042086981) (lf 55531042086981)) (lf 51133398294605)) (node (node (lf 1695903) (lf 136904835801273) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 3219847) (lf 1400875) (lf 1400875)) (lf 119311039013061) (lf 53332689952801)) (node (node (lf 118208171532435) (lf 3195149) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 15033171975) (lf 1450033) (lf 1450033)) (lf 7449862223) (lf 128108474425541)) (node (node (lf 12684894365) (lf 3244337) (lf 12684894365) (lf 12684894365)) (node (lf 105015911276699) (lf 139649252048936) (lf 105015911276699) (lf 105015911276699)) (lf 122610110881991) (lf 16712016041))) (node (node (node (lf 172037) (lf 16040960177) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 3375457) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8412670172896167501956) (lf 15101304989)) (node (node (lf 1812127763) (lf 140753327849660) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 1187973) (lf 129205167055019) (lf 129205167055019)) (lf 58829979639883) (lf 123710025113761)) (node (node (lf 101715094462601) (lf 3162391) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482805) (lf 12080021521) (lf 1482805) (lf 1482805)) (lf 53331750395977) (lf 13208364209916567371846)) (node (node (lf 14966595743) (lf 3391803) (lf 14966595743) (lf 14966595743)) (node (lf 11658617006051033448476) (lf 123157785346106) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 119311441764505) (lf 13355929156955920744490))) (node (node (node (lf 1122313) (lf 1153052362330144944) (lf 1122313) (lf 1122313)) (node (lf 1035920284480454790) (lf 3506535) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 127007083520195) (lf 52232909938719)) (node (node (lf 46731190542357) (lf 1148553160883421374) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 14630821978) (lf 7315365933) (lf 7315365933)) (lf 1679437) (lf 6778806339)) (node (node (lf 50031738707987) (lf 3408159) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571348) (lf 15435874321) (lf 846777897163571348) (lf 846777897163571348)) (lf 6107586627) (lf 9076843046387410583718)) (node (node (lf 87046200935750735069642768) (lf 3490115) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4094042145) (lf 119860995244116) (lf 4094042145) (lf 4094042145)) (lf 136903761928345) (lf 1639370194860736556))) (node (node (node (lf 1417349) (lf 16577781975) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 3482023) (lf 101716168335525) (lf 101716168335525)) (lf 57729796874311) (lf 122610245099727)) (node (node (lf 7822230220957683957892) (lf 3260675) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 10200743943) (lf 7449485359) (lf 7449485359)) (lf 14832771277) (lf 15772442787)) (node (node (lf 2214830107) (lf 3375401) (lf 2214830107) (lf 2214830107)) (node (lf 136351858360472) (lf 125354526933016) (lf 136351858360472) (lf 136351858360472)) (lf 121510330671253) (lf 136904835916005)) (node (node (lf 15235063971) (lf 3244363) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 126458467762266) (lf 13356277955) (lf 13356277955)) (lf 12765570287955624935450) (lf 15906676941)))) (node (node (node (node (lf 1204357) (lf 17114718415) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 3424599) (lf 125905424130211) (lf 125905424130211)) (lf 125907571876035) (lf 12839352759550854397980)) (node (node (lf 139273) (lf 1121531562716496056) (lf 139273) (lf 139273)) (node (lf 58827026554915) (lf 3408255) (lf 58827026554915) (lf 58827026554915)) (lf 119310502109321) (lf 1585320401457348640)) (node (node (lf 963857191810515078) (lf 3326221) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3288703017) (lf 15435874311) (lf 3288703017) (lf 3288703017)) (lf 14966989007) (lf 128108474179749)) (node (node (lf 14832607389) (lf 3391797) (lf 14832607389) (lf 14832607389)) (node (lf 855787295844221082) (lf 117659824472116) (lf 855787295844221082) (lf 855787295844221082)) (lf 122609976533143) (lf 1925227))) (node (node (node (lf 1220741) (lf 17248936145) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 3514795) (lf 3154452519) (lf 3154452519)) (lf 56629748359235) (lf 1826911)) (node (node (lf 10403094675) (lf 25636626526) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 11275378728) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 120410416455883) (lf 123709890961569)) (node (node (lf 119307280490633) (lf 3293463) (lf 119307280490633) (lf 119307280490633)) (node (lf 169328347742228) (lf 13422362641) (lf 169328347742228) (lf 169328347742228)) (lf 15101206735) (lf 13208364209916567142438)) (node (node (lf 12819095703) (lf 3522875) (lf 12819095703) (lf 12819095703)) (node (lf 12685107373) (lf 136351925076026) (lf 12685107373) (lf 12685107373)) (lf 136903762043081) (lf 130307900334283))) (node (node (node (lf 79791760605864921497911300) (lf 1153051262549885104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 3391851) (lf 26940786663461) (lf 26940786663461)) (lf 118211393151171) (lf 69825364418591)) (node (node (lf 83418980732527781374738436) (lf 17249067257) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992683) (lf 15301910628) (lf 12684992683) (lf 12684992683)) (lf 5436448837) (lf 6913024035)) (node (node (lf 102814874558611) (lf 3277089) (lf 102814874558611) (lf 102814874558611)) (node (lf 2539558) (lf 16643981329) (lf 2539558) (lf 2539558)) (lf 51132995625029) (lf 66527500755045)) (node (node (lf 1008894837687255184) (lf 3162439) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 175925887369248) (lf 128657088397396) (lf 175925887369248) (lf 175925887369248)) (lf 9150593986187843141784) (lf 15906726093))) (node (node (node (lf 1679533) (lf 25233924200) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 3473779) (lf 101716168335497) (lf 101716168335497)) (lf 57729796874249) (lf 140202699612319)) (node (node (lf 47830433718291) (lf 3350935) (lf 47830433718291) (lf 47830433718291)) (node (lf 11142328842871013457958) (lf 12080021511) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 15906611405) (lf 59930162520133)) (node (node (lf 2214830101) (lf 3162411) (lf 2214830101) (lf 2214830101)) (node (lf 172627352576042) (lf 139648178307096) (lf 172627352576042) (lf 172627352576042)) (lf 118761551593620) (lf 15638257865)) (node (node (lf 12013887651) (lf 3490127) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 125359358771296) (lf 15235342531) (lf 15235342531)) (lf 122610379350171) (lf 61030076833871)))) (node (node (node (node (lf 1335431) (lf 131407411994799) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 3359067) (lf 99517413531813) (lf 99517413531813)) (lf 117111747322053) (lf 123709890977949)) (node (node (lf 1187977) (lf 17248919741) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 3539327) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262142083443769540) (lf 123710025212121)) (node (node (lf 18143619768329) (lf 3260687) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879686313) (lf 16643981319) (lf 11879686313) (lf 11879686313)) (lf 16040714443) (lf 1044961022799544484)) (node (node (lf 6375612447) (lf 3522869) (lf 6375612447) (lf 6375612447)) (node (lf 1548349) (lf 126455917625396) (lf 1548349) (lf 1548349)) (lf 999917878962077846) (lf 59930565173323))) (node (node (node (lf 73735) (lf 17248919761) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 3424613) (lf 6912532515) (lf 6912532515)) (lf 47834057990211) (lf 53332690034719)) (node (node (lf 12013756563) (lf 141304358756543) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 12483338298) (lf 3020251173) (lf 3020251173)) (lf 129207314784459) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576596) (lf 3473689) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740197) (lf 14362001425) (lf 101716973740197) (lf 101716973740197)) (lf 8265082710607389065360) (lf 135805324288167)) (node (node (lf 1318945) (lf 3375425) (lf 1318945) (lf 1318945)) (node (lf 851282596235411612) (lf 119860189937736) (lf 851282596235411612) (lf 851282596235411612)) (lf 136904298930389) (lf 1071986469458690250))) (node (node (node (lf 7379454313395251101828) (lf 2023603) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128487) (lf 3178861) (lf 57727649128487) (lf 57727649128487)) (lf 7896134315035445444742) (lf 123710025195727)) (node (node (lf 117108525670547) (lf 17249018081) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 15704563818) (lf 15906250925) (lf 15906250925)) (lf 7315497029) (lf 15504023779)) (node (node (lf 120407194820755) (lf 3522851) (lf 120407194820755) (lf 120407194820755)) (node (lf 20804059158) (lf 92369177608216) (lf 20804059158) (lf 20804059158)) (lf 1531274456545771588) (lf 66527500754985)) (node (node (lf 6644080675) (lf 3342663) (lf 6644080675) (lf 6644080675)) (node (lf 4765294659) (lf 123159664394326) (lf 4765294659) (lf 4765294659)) (lf 52233044189211) (lf 130307900350637))) (node (node (node (lf 9961593105864873607174) (lf 141303956300009) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 3375481) (lf 128105521225897) (lf 128105521225897)) (lf 12101532530700077023240) (lf 8265145767599913156766)) (node (node (lf 2080563219) (lf 3514795) (lf 2080563219) (lf 2080563219)) (node (lf 16040468655) (lf 13422362631) (lf 16040468655) (lf 16040468655)) (lf 5436465223) (lf 57731139018789)) (node (node (lf 6241361941) (lf 3309867) (lf 6241361941) (lf 6241361941)) (node (lf 172627285327898) (lf 116559507521576) (lf 172627285327898) (lf 172627285327898)) (lf 52232641470535) (lf 128108608430249)) (node (node (lf 29139809902627) (lf 3260753) (lf 29139809902627) (lf 29139809902627)) (node (lf 42336097181763) (lf 139653010145376) (lf 42336097181763) (lf 42336097181763)) (lf 122060556427418) (lf 69826438291535)))) (node (node (node (node (lf 1597603) (lf 9372022478413690945710) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 3277149) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7822338331541218279556) (lf 14832853197)) (node (node (lf 1204243) (lf 17181802684) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 1106053) (lf 129204227498147) (lf 129204227498147)) (lf 8560262142083443769480) (lf 123710025179345)) (node (node (lf 1261025489527685128) (lf 3195157) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12148170899) (lf 10200743953) (lf 12148170899) (lf 12148170899)) (lf 8781650092566125297862) (lf 61029942616163)) (node (node (lf 10551960966121102983190) (lf 3473719) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 33539064504365) (lf 109963645616186) (lf 33539064504365) (lf 33539064504365)) (lf 1108007568553853078) (lf 61030076801067))) (node (node (node (lf 1122439) (lf 17248886961) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 3359079) (lf 127004935774371) (lf 127004935774371)) (lf 98530627489893313900199942) (lf 69825498701903)) (node (node (lf 46730922074131) (lf 1153061708850118878) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 14228168788) (lf 4094042157) (lf 4094042157)) (lf 981897982156300482) (lf 9445746396616225063072)) (node (node (lf 1269787) (lf 3195163) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 15033171985) (lf 103916265447589) (lf 103916265447589)) (lf 5704933395) (lf 131407143297191)) (node (node (lf 2214830105) (lf 3522881) (lf 2214830105) (lf 2214830105)) (node (lf 139650796044462) (lf 128656283091016) (lf 139650796044462) (lf 139650796044462)) (lf 136903762026649) (lf 1071985919098699946))) (node (node (node (lf 1286289) (lf 16712130791) (lf 1286289) (lf 1286289)) (node (lf 10920940888539839889416) (lf 3244399) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1646665) (lf 140202833862871)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 17046741118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758980293) (lf 15772475619)) (node (node (lf 981871590655615122) (lf 3162407) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614182553) (lf 116558433779736) (lf 136901614182553) (lf 136901614182553)) (lf 1531274456545656852) (lf 57731139051561)) (node (node (lf 10699552938607316860963) (lf 3457353) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 5570617411) (lf 136353804124246) (lf 5570617411) (lf 5570617411)) (lf 52232909840411) (lf 15906676941))) (node (node (node (lf 1302663) (lf 136905775325369) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 3473785) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128106595147973) (lf 9371950412022486253726)) (node (node (lf 84023517438318590189256710) (lf 3211529) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 14362001415) (lf 12819226791) (lf 12819226791)) (lf 6375989323) (lf 13134550210374361710628)) (node (node (lf 10537361557) (lf 3359023) (lf 10537361557) (lf 10537361557)) (node (lf 103916399648939) (lf 125355600674856) (lf 103916399648939) (lf 103916399648939)) (lf 1540282755446358086) (lf 136904835899593)) (node (node (lf 29140078370853) (lf 3375445) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042021443) (lf 139653278580836) (lf 55531042021443) (lf 55531042021443)) (lf 1810525) (lf 13503584176538181550126))))) (node (node (node (node (node (lf 286739) (lf 17114718439) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 3539285) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 139653681234026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 51133398294557)) (node (node (lf 1695919) (lf 1153058410315186392) (lf 1695919) (lf 1695919)) (node (lf 25841543503907) (lf 3416479) (lf 25841543503907) (lf 25841543503907)) (lf 128107132035269) (lf 53332555735073)) (node (node (lf 711652314142883974) (lf 3244301) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 26941189365801) (lf 15033491552) (lf 26941189365801) (lf 26941189365801)) (lf 100949364644900102929465414) (lf 128108474425509)) (node (node (lf 14832378013) (lf 3260721) (lf 14832378013) (lf 14832378013)) (node (lf 105015911211163) (lf 102266661453876) (lf 105015911211163) (lf 105015911211163)) (lf 135804653084887) (lf 15638012073))) (node (node (node (lf 303109) (lf 17248936169) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3408225) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 14832804045)) (node (node (lf 5570224147) (lf 2089087) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 10200743941) (lf 129205167022243) (lf 129205167022243)) (lf 58829979607107) (lf 141302345490593)) (node (node (lf 119309428007063) (lf 3211543) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661720085) (lf 12080783412) (lf 33538661720085) (lf 33538661720085)) (lf 12396576851988690042896) (lf 13208364209916567371814)) (node (node (lf 10671579287) (lf 3440955) (lf 10671579287) (lf 10671579287)) (node (lf 103916399665325) (lf 125356808634426) (lf 103916399665325) (lf 103916399665325)) (lf 123709622509769) (lf 13355938164155175485482))) (node (node (node (lf 40134926082057) (lf 1071986469257216176) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487942) (lf 3539303) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 118211393167559) (lf 69825364451407)) (node (node (lf 46732801155093) (lf 17249067257) (lf 46732801155093) (lf 46732801155093)) (node (lf 90673421238059478307651620) (lf 15033171973) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436448843) (lf 6778806307)) (node (node (lf 10404224882845128286226) (lf 3178785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 828761849185206420) (lf 15436226662) (lf 828761849185206420) (lf 828761849185206420)) (lf 6107586579) (lf 9076870068535266164902)) (node (node (lf 123705863954585) (lf 3178821) (lf 123705863954585) (lf 123705863954585)) (node (lf 175925887369248) (lf 123159530176596) (lf 175925887369248) (lf 175925887369248)) (lf 9150593986187843240136) (lf 1639370194458083372))) (node (node (node (lf 1679493) (lf 1144050661371723990) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 3359091) (lf 128104447402149) (lf 128104447402149)) (lf 44535120453641) (lf 140202699612375)) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3154468903) (lf 10201653272) (lf 3154468903) (lf 3154468903)) (lf 15906513101) (lf 8634112179769926238370)) (node (node (lf 1946378261) (lf 3408169) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 126454038577176) (lf 1531963) (lf 1531963)) (lf 120960776315076) (lf 128108608659657)) (node (node (lf 11476983971) (lf 3342667) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 128657491050586) (lf 13624713411) (lf 13624713411)) (lf 12765561280206010400794) (lf 15906676909)))) (node (node (node (node (lf 1335429) (lf 17114718383) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 3473751) (lf 99517413499043) (lf 99517413499043)) (lf 117111747289283) (lf 123709890978005)) (node (node (lf 270353) (lf 9445854497302006923448) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 3441023) (lf 58827831894059) (lf 58827831894059)) (lf 128106595131529) (lf 12986944728738600452128)) (node (node (lf 1253401) (lf 3162383) (lf 1253401) (lf 1253401)) (node (lf 11215841098488869093392) (lf 15436144742) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 16040730831) (lf 130307497435301)) (node (node (lf 1302559) (lf 3424565) (lf 1302559) (lf 1302559)) (node (lf 855787295844155546) (lf 119858847760436) (lf 855787295844155546) (lf 855787295844155546)) (lf 135804653068439) (lf 61030211084387))) (node (node (node (lf 1351813) (lf 17248936113) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 3309923) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 53332690034775)) (node (node (lf 12013707411) (lf 210015244632158) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064422562) (lf 12080021509) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 129206509478091) (lf 123709890896033)) (node (node (lf 119309428007061) (lf 3375385) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141674136010772) (lf 13422960712) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14027432137) (lf 13208364209366475784230)) (node (node (lf 14966579351) (lf 3178813) (lf 14966579351) (lf 14966579351)) (node (lf 12685107357) (lf 139650460008506) (lf 12685107357) (lf 12685107357)) (lf 119311441666201) (lf 131407411962059))) (node (node (node (lf 110512261243017) (lf 811091) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 3441003) (lf 22542605918217) (lf 22542605918217)) (lf 127007486173379) (lf 105784551419033653416149022)) (node (node (lf 83418980840616371454885892) (lf 141304358969569) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218155) (lf 15435874309) (lf 15906218155) (lf 15906218155)) (lf 6241787981) (lf 7181459523)) (node (node (lf 120407060603027) (lf 3391779) (lf 120407060603027) (lf 120407060603027)) (node (lf 2539542) (lf 16644186232) (lf 2539542) (lf 2539542)) (lf 51132995624981) (lf 57731273498697)) (node (node (lf 1335331) (lf 3211591) (lf 1335331) (lf 1335331)) (node (lf 21475229728) (lf 136353669906516) (lf 21475229728) (lf 21475229728)) (lf 9150593986187708924056) (lf 15906726061))) (node (node (node (lf 918828892453732484) (lf 3080313) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 3506547) (lf 128105521160359) (lf 128105521160359)) (lf 12101532530700077023300) (lf 140202699579599)) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 12080701492) (lf 11879702699) (lf 11879702699)) (lf 8707854109071898132676) (lf 59930162520101)) (node (node (lf 4093911069) (lf 3195179) (lf 4093911069) (lf 4093911069)) (node (lf 172627352576026) (lf 98967321215016) (lf 172627352576026) (lf 172627352576026)) (lf 120960574849172) (lf 15638257833)) (node (node (lf 15235113123) (lf 3178833) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 126458870415456) (lf 15235375299) (lf 15235375299)) (lf 121510733373595) (lf 61030076833839)))) (node (node (node (node (lf 1597575) (lf 140203773485231) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 3391835) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 121510733455565)) (node (node (lf 1319057) (lf 17248788669) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 57349) (lf 102816082665643) (lf 102816082665643)) (lf 7969930299079227113608) (lf 123710025212113)) (node (node (lf 18143619751945) (lf 3293455) (lf 18143619751945) (lf 18143619751945)) (node (lf 797232803100295312) (lf 16644104312) (lf 797232803100295312) (lf 797232803100295312)) (lf 14966972615) (lf 1062975421309026468)) (node (node (lf 2080595991) (lf 3359031) (lf 2080595991) (lf 2080595991)) (node (lf 4094124085) (lf 128654940913716) (lf 4094124085) (lf 4094124085)) (lf 1108007568621101206) (lf 59930565173291))) (node (node (node (lf 188423) (lf 17248919729) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 3457381) (lf 6912598055) (lf 6912598055)) (lf 56630151012419) (lf 53332690001999)) (node (node (lf 801725406134829203) (lf 140204310388927) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4094009387) (lf 13422362629) (lf 4094009387) (lf 4094009387)) (lf 129206509461699) (lf 9445746397716005191840)) (node (node (lf 7969822186296669536392) (lf 3490073) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996995749) (lf 14362484822) (lf 103915996995749) (lf 103915996995749)) (lf 5839167571) (lf 128108608413863)) (node (node (lf 2214846489) (lf 3408193) (lf 2214846489) (lf 2214846489)) (node (lf 140200551866543) (lf 123158724870216) (lf 140200551866543) (lf 140200551866543)) (lf 123709622493337) (lf 1071986469458690218))) (node (node (node (lf 630789) (lf 1859763) (lf 630789) (lf 630789)) (node (lf 26940786647049) (lf 3195245) (lf 26940786647049) (lf 26940786647049)) (lf 8486430125394151096454) (lf 140202833862875)) (node (node (lf 117110136283283) (lf 2105569) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 16643981317) (lf 12684992677) (lf 12684992677)) (lf 7315628109) (lf 15772459235)) (node (node (lf 120409073901723) (lf 3178789) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973658265) (lf 98966247473176) (lf 101716973658265) (lf 101716973658265)) (lf 1531274456545771540) (lf 57731273269289)) (node (node (lf 2886000675) (lf 3375433) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 125358687682646) (lf 5033730115) (lf 5033730115)) (lf 51133398278219) (lf 15906726093))) (node (node (node (lf 1302673) (lf 141303956299961) (lf 1302673) (lf 1302673)) (node (lf 128105521160329) (lf 3408249) (lf 128105521160329) (lf 128105521160329)) (lf 12101532530700077006856) (lf 9371954918371161194654)) (node (node (lf 47830836371475) (lf 3547567) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 13422878792) (lf 11745452199) (lf 11745452199)) (lf 6376005711) (lf 59930162274341)) (node (node (lf 6241624093) (lf 3440941) (lf 6241624093) (lf 6241624093)) (node (lf 105016045559987) (lf 117659019165736) (lf 105016045559987) (lf 105016045559987)) (lf 52232641470487) (lf 16712016101)) (node (node (lf 55528088969251) (lf 3342673) (lf 55528088969251) (lf 55528088969251)) (node (lf 46734143692867) (lf 126459138850916) (lf 46734143692867) (lf 46734143692867)) (lf 999920078253801626) (lf 69826438291503)))) (node (node (node (node (lf 873787397950718084) (lf 16040960233) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 3277151) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412634141899923931268) (lf 14832853149)) (node (node (lf 1543675923) (lf 17181671612) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 139269) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443753096) (lf 141302345490649)) (node (node (lf 1261025489527668744) (lf 3227925) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12550824099) (lf 10201735192) (lf 12550824099) (lf 12550824099)) (lf 1712209) (lf 61029942616103)) (node (node (lf 10805829787) (lf 3506487) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504349) (lf 116560715481146) (lf 33539064504349) (lf 33539064504349)) (lf 123709622509781) (lf 61030076604459))) (node (node (node (lf 1237127) (lf 15638077617) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 3408231) (lf 127005338443943) (lf 127005338443943)) (lf 98531217785703672605851654) (lf 69825498701855)) (node (node (lf 46731190509587) (lf 1153061708850118846) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 14362001413) (lf 7315267629) (lf 7315267629)) (lf 1053955576194228418) (lf 1859683)) (node (node (lf 32437673631771) (lf 3244315) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447573) (lf 15033573472) (lf 103916265447573) (lf 103916265447573)) (lf 6107619411) (lf 9076870068535266394310)) (node (node (lf 53328528777241) (lf 3547567) (lf 53328528777241) (lf 53328528777241)) (node (lf 139650796044446) (lf 136352864600136) (lf 139650796044446) (lf 139650796044446)) (lf 136904298930377) (lf 1941613))) (node (node (node (lf 1417361) (lf 16712130775) (lf 1417361) (lf 1417361)) (node (lf 10920940892388331929608) (lf 3285391) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 44535120453701) (lf 123710025162911)) (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 1187847) (lf 1433647) (lf 1433647)) (lf 14832738507) (lf 15504007363)) (node (node (lf 981886983952629915) (lf 3211559) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716906541208) (lf 117657945423896) (lf 101716906541208) (lf 101716906541208)) (lf 121510599237829) (lf 66527500509225)) (node (node (lf 11208532131) (lf 3490121) (lf 11208532131) (lf 11208532131)) (node (lf 6644359235) (lf 139652339056726) (lf 6644359235) (lf 6644359235)) (lf 50033349713947) (lf 15906676909))) (node (node (node (lf 1433735) (lf 141303956185305) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 3506553) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 110514274869385) (lf 1843297)) (node (node (lf 87421443301523) (lf 3227913) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 14362402902) (lf 16040452263) (lf 16040452263)) (lf 7449731147) (lf 13134568224772871192612)) (node (node (lf 12684861595) (lf 3506479) (lf 12684861595) (lf 12684861595)) (node (lf 103916399648923) (lf 126455112319016) (lf 103916399648923) (lf 103916399648923)) (lf 1540282755446358038) (lf 136904835899561)) (node (node (lf 55528357437477) (lf 3391829) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734412161093) (lf 128658296356966) (lf 46734412161093) (lf 46734412161093)) (lf 53332555817045) (lf 16040943847))))) (node (node (node (node (node (lf 548899) (lf 16040911055) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 3359063) (lf 95119098552483) (lf 95119098552483)) (node (lf 112713432342723) (lf 139654620758136) (lf 112713432342723) (lf 112713432342723)) (lf 53332555767885)) (node (node (lf 927837191354318982) (lf 1153058410315186360) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827026571307) (lf 3359103) (lf 58827026571307) (lf 58827026571307)) (lf 114912455598217) (lf 1585320401457348688)) (node (node (lf 963853893275631750) (lf 3260685) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3288719405) (lf 15301640199) (lf 3288719405) (lf 3288719405)) (lf 14027448523) (lf 130307497681093)) (node (node (lf 12684861589) (lf 3309873) (lf 12684861589) (lf 12684861589)) (node (lf 102816351084699) (lf 109963242962996) (lf 102816351084699) (lf 102816351084699)) (lf 122610110881943) (lf 136904835670185))) (node (node (node (lf 565253) (lf 16040927441) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 3440993) (lf 2751782947) (lf 2751782947)) (lf 43435608825923) (lf 14832803997)) (node (node (lf 5570256915) (lf 210015244632158) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 10201636888) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175256455500821782594) (lf 123709890961617)) (node (node (lf 119307817394325) (lf 3227927) (lf 119307817394325) (lf 119307817394325)) (node (lf 169328817643556) (lf 12482723857) (lf 169328817643556) (lf 169328817643556)) (lf 12396644407632502292496) (lf 108202919607636519910162470)) (node (node (lf 12819095707) (lf 3473723) (lf 12819095707) (lf 12819095707)) (node (lf 103916399665309) (lf 126456320278586) (lf 103916399665309) (lf 103916399665309)) (lf 136904298930391) (lf 131407546245347))) (node (node (node (lf 79790579942186610048679940) (lf 1153052362329948336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 3211625) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127007486189767) (lf 69825364451359)) (node (node (lf 46732801187861) (lf 2105599) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 15033475168) (lf 11879686315) (lf 11879686315)) (lf 5167996997) (lf 7181492323)) (node (node (lf 10404368998033204142098) (lf 3211553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846776247694688404) (lf 15704342545) (lf 846776247694688404) (lf 846776247694688404)) (lf 102157552558725185994768402) (lf 9076870067985174806694)) (node (node (lf 725166411895472272) (lf 3195205) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 21475328048) (lf 125358553464916) (lf 21475328048) (lf 21475328048)) (lf 8265118743802991411352) (lf 15906726117))) (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 3391859) (lf 101716705222823) (lf 101716705222823)) (lf 57729796874309) (lf 122610245099679)) (node (node (lf 1237015) (lf 3293443) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 11274616839) (lf 7449468971) (lf 7449468971)) (lf 14832738501) (lf 1876069)) (node (node (lf 4093878299) (lf 3457321) (lf 4093878299) (lf 4093878299)) (node (lf 33539064422427) (lf 128653061865496) (lf 33539064422427) (lf 33539064422427)) (lf 990910679573102740) (lf 128108608659625)) (node (node (lf 12013854883) (lf 3457357) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 136354072559706) (lf 15235326147) (lf 15235326147)) (lf 12765570287405265141786) (lf 1957999)))) (node (node (node (node (lf 1597573) (lf 140203773485287) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 3490135) (lf 125905692565667) (lf 125905692565667)) (lf 125907840311491) (lf 123709890977997)) (node (node (lf 401425) (lf 1153058409375531192) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 3473791) (lf 58827831861283) (lf 58827831861283)) (lf 128107668971721) (lf 1585320401457250336)) (node (node (lf 18143619768341) (lf 3211535) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702701) (lf 15704342535) (lf 11879702701) (lf 11879702701)) (lf 13893198023) (lf 1062977070778040516)) (node (node (lf 2214846491) (lf 3473717) (lf 2214846491) (lf 2214846491)) (node (lf 846779546229620890) (lf 123157382692916) (lf 846779546229620890) (lf 846779546229620890)) (lf 135804116066455) (lf 61030211084363))) (node (node (node (lf 1613957) (lf 17248919785) (lf 1613957) (lf 1613957)) (node (lf 6912548903) (lf 3375461) (lf 6912548903) (lf 6912548903)) (lf 56630151028807) (lf 53332690034767)) (node (node (lf 10403111059) (lf 210015244632158) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 12080685108) (lf 1417261) (lf 1417261)) (lf 120410282221763) (lf 141302345441441)) (node (node (lf 6789122479188201341064) (lf 3408153) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387141674136010772) (lf 14227767313) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 15101206733) (lf 128108608643271)) (node (node (lf 14966841503) (lf 3277117) (lf 14966841503) (lf 14966841503)) (node (lf 12685058221) (lf 116561655005256) (lf 12685058221) (lf 12685058221)) (lf 136903762043033) (lf 131407411765419))) (node (node (node (lf 6198790635083801870468) (lf 24831082578) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 3457387) (lf 57727112241189) (lf 57727112241189)) (lf 127008023044291) (lf 105785658223678075989245982)) (node (node (lf 99516071190675) (lf 17249067233) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 15436128358) (lf 11879686309) (lf 11879686309)) (lf 7315529805) (lf 7181459491)) (node (node (lf 120409073885339) (lf 3424547) (lf 120409073885339) (lf 120409073885339)) (node (lf 20804059158) (lf 17046683665) (lf 20804059158) (lf 20804059158)) (lf 46734814781461) (lf 57731273498665)) (node (node (lf 2617548835) (lf 3227975) (lf 2617548835) (lf 2617548835)) (node (lf 175925887369248) (lf 139652204838996) (lf 175925887369248) (lf 175925887369248)) (lf 1794139) (lf 15906726117))) (node (node (node (lf 647199) (lf 25233924200) (lf 647199) (lf 647199)) (node (lf 101716705222821) (lf 3539315) (lf 101716705222821) (lf 101716705222821)) (lf 12101424440460528091144) (lf 140202699579551)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 12482723847) (lf 11879702695) (lf 11879702695)) (lf 1695823) (lf 59930430971973)) (node (node (lf 6241394717) (lf 3244331) (lf 6241394717) (lf 6241394717)) (node (lf 1414163272302936090) (lf 102265856147496) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 990910679573102740) (lf 136904835915977)) (node (node (lf 8338730055520019054755) (lf 3211601) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1017924579749298371) (lf 128657893703776) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 122610245001371) (lf 69826438324303)))) (node (node (node (node (lf 1335443) (lf 140203773452495) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 3440987) (lf 125906229469349) (lf 125906229469349)) (lf 125908377215173) (lf 14832853205)) (node (node (lf 1450129) (lf 15906611389) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 1105925) (lf 129204361732267) (lf 129204361732267)) (lf 8560226109437932765320) (lf 141302345490653)) (node (node (lf 1261025489527685140) (lf 3326223) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12550840499) (lf 17046683655) (lf 12550840499) (lf 12550840499)) (lf 16040714439) (lf 1062977070777794724)) (node (node (lf 6375596059) (lf 3408183) (lf 6375596059) (lf 6375596059)) (node (lf 4094124077) (lf 136351522422836) (lf 4094124077) (lf 4094124077)) (lf 1108004270018969750) (lf 59930564976683))) (node (node (node (lf 319495) (lf 15906513073) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 3506533) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687883331) (lf 69825498701911)) (node (node (lf 1220629) (lf 140204310257855) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 13422862408) (lf 7315234859) (lf 7315234859)) (lf 129207314800843) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576584) (lf 3522841) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996995733) (lf 14630469649) (lf 103915996995733) (lf 103915996995733)) (lf 6107603027) (lf 131407143526599)) (node (node (lf 53328528793625) (lf 3440961) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200551866527) (lf 125357748158536) (lf 140200551866527) (lf 140200551866527)) (lf 136903762026697) (lf 1071986469458493610))) (node (node (node (lf 630813) (lf 16510632114) (lf 630813) (lf 630813)) (node (lf 57727649128485) (lf 3309933) (lf 57727649128485) (lf 57727649128485)) (lf 8486466154191170060422) (lf 123710025195679)) (node (node (lf 99516339658901) (lf 17249018081) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 16644087928) (lf 15906218149) (lf 15906218149)) (lf 100344827939109294114947140) (lf 15369789635)) (node (node (lf 120409073868947) (lf 3195173) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280873) (lf 102264782405656) (lf 136901614280873) (lf 136901614280873)) (lf 1531270608053633044) (lf 66527500738633)) (node (node (lf 6644097059) (lf 3408201) (lf 6644097059) (lf 6644097059)) (node (lf 5570601027) (lf 126458199326806) (lf 5570601027) (lf 5570601027)) (lf 51133398278171) (lf 15906726061))) (node (node (node (lf 1433745) (lf 136905775456473) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 3424633) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 114912455614661) (lf 9371954918371161129118)) (node (node (lf 5838659603) (lf 3383707) (lf 5838659603) (lf 5838659603)) (node (lf 12819226795) (lf 14227767303) (lf 12819226795) (lf 12819226795)) (lf 7449747535) (lf 13134568226422340206660)) (node (node (lf 85837127663781805736280084) (lf 3457325) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105016045559979) (lf 119858042454056) (lf 105016045559979) (lf 105016045559979)) (lf 47834326425623) (lf 15638241481)) (node (node (lf 29140078338083) (lf 3162451) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530236715075) (lf 128658162139236) (lf 55530236715075) (lf 55530236715075)) (lf 120960977551514) (lf 13503516619794991923246)))) (node (node (node (node (lf 1089541) (lf 17248936173) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 3318163) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8412670170696942895236) (lf 15101305045)) (node (node (lf 1812111379) (lf 140753327849660) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 1187845) (lf 102816082649251) (lf 102816082649251)) (lf 1663051) (lf 123710025179297)) (node (node (lf 101715094462613) (lf 3277077) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824083) (lf 11274616849) (lf 12550824083) (lf 12550824083)) (lf 53331750412365) (lf 61029808365607)) (node (node (lf 10805829783) (lf 3522871) (lf 10805829783) (lf 10805829783)) (node (lf 4094074925) (lf 117660227125306) (lf 4094074925) (lf 4094074925)) (lf 119311441764553) (lf 13355938164705535475786))) (node (node (node (lf 1368199) (lf 17248690353) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 3424615) (lf 127005338427555) (lf 127005338427555)) (lf 98531217821735768159698950) (lf 52232909938767)) (node (node (lf 46732801122323) (lf 1153061708849987774) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 14362386518) (lf 4094009381) (lf 4094009381)) (lf 1053962173398221003) (lf 6913040483)) (node (node (lf 50031738724379) (lf 3277083) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 15301640209) (lf 103915996881045) (lf 103915996881045)) (lf 5839151171) (lf 9076870068535266394278)) (node (node (lf 6509830173) (lf 3391811) (lf 6509830173) (lf 6509830173)) (node (lf 1144019321196232862) (lf 139651399532616) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 123709622395033) (lf 59930565189709))) (node (node (node (lf 1679505) (lf 17114783975) (lf 1679505) (lf 1679505)) (node (lf 10920940892388331913224) (lf 3309935) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 57729259987013) (lf 140202833862863)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719403) (lf 1105937) (lf 3288719403) (lf 3288719403)) (lf 15906480331) (lf 15504007331)) (node (node (lf 981886983818403986) (lf 3227943) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136351858458792) (lf 119856968712216) (lf 136351858458792) (lf 136351858458792)) (lf 121510599237781) (lf 13282196222757367775272)) (node (node (lf 11476967587) (lf 3162443) (lf 11476967587) (lf 11476967587)) (node (lf 6644392003) (lf 123159932829786) (lf 6644392003) (lf 6644392003)) (lf 12765570287955625001034) (lf 1941709))) (node (node (node (lf 1695879) (lf 141303956185273) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 3539321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119311039013063) (lf 53332690051153)) (node (node (lf 118207768879251) (lf 3260681) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 14630469639) (lf 16040583343) (lf 16040583343)) (lf 6375989319) (lf 13134568226422339960868)) (node (node (lf 14832345243) (lf 3178801) (lf 14832345243) (lf 14832345243)) (node (lf 103916399583387) (lf 128654135607336) (lf 103916399583387) (lf 103916399583387)) (lf 1540278906820018198) (lf 128108474212521)) (node (node (lf 55528894308389) (lf 3424597) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 136354877866086) (lf 55530505183301) (lf 55530505183301)) (lf 53332555817037) (lf 17114718443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16040911023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 3408215) (lf 99517145063587) (lf 99517145063587)) (lf 117111478853827) (lf 53332555767837)) (node (node (lf 1187857) (lf 1153058410315055288) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 3383707) (lf 58827831877675) (lf 58827831877675)) (lf 128107668906181) (lf 12986944728738600452128)) (node (node (lf 963857191877664902) (lf 3293453) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3288719401) (lf 15301927012) (lf 3288719401) (lf 3288719401)) (lf 14027448519) (lf 130307766132933)) (node (node (lf 14832345237) (lf 3375413) (lf 14832345237) (lf 14832345237)) (node (lf 855787295844221098) (lf 116560312827956) (lf 855787295844221098) (lf 855787295844221098)) (lf 135804250415303) (lf 9150634525732254580904))) (node (node (node (lf 1122437) (lf 16040927409) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 3490145) (lf 56627600613411) (lf 56627600613411)) (lf 47833655337027) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 25636626542) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 11274616837) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175328513094859710530) (lf 141302345474265)) (node (node (lf 101715094446217) (lf 3277079) (lf 101715094446217) (lf 101715094446217)) (node (lf 169328817643540) (lf 12483436602) (lf 169328817643540) (lf 169328817643540)) (lf 14027448521) (lf 13208337187768711561254)) (node (node (lf 14966579355) (lf 3506491) (lf 14966579355) (lf 14966579355)) (node (lf 12685107381) (lf 128655343566906) (lf 12685107381) (lf 12685107381)) (lf 123709622509721) (lf 131407546245291))) (node (node (node (lf 79791760533807327459983364) (lf 1153052362061512880) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 3359083) (lf 1384489) (lf 1384489)) (lf 127008023060679) (lf 69825364418639)) (node (node (lf 83417800140907063963435012) (lf 17249067233) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 15301640197) (lf 11611234469) (lf 11611234469)) (lf 7315497035) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3244321) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 15704662122) (lf 846777897163456660) (lf 846777897163456660)) (lf 1744981) (lf 1908841)) (node (node (lf 1008894837821505680) (lf 3342661) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 21475328032) (lf 126458065109076) (lf 21475328032) (lf 21475328032)) (lf 9150593986187843240088) (lf 1941739))) (node (node (node (lf 1679517) (lf 25233924200) (lf 1679517) (lf 1679517)) (node (lf 97318121824393) (lf 3424627) (lf 97318121824393) (lf 97318121824393)) (lf 44535120437257) (lf 140202699612367)) (node (node (lf 1677910035) (lf 3326211) (lf 1677910035) (lf 1677910035)) (node (lf 7449468967) (lf 11275395112) (lf 7449468967) (lf 7449468967)) (lf 15906480325) (lf 59930430972003)) (node (node (lf 6241361947) (lf 3522857) (lf 6241361947) (lf 6241361947)) (node (lf 1414163272302936090) (lf 136349643374616) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 120960776315028) (lf 16712016103)) (node (node (lf 15235080355) (lf 3490125) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 139652607492186) (lf 13624729795) (lf 13624729795)) (lf 122610379350219) (lf 69826438324327)))) (node (node (node (node (lf 1204359) (lf 131407411994831) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3539287) (lf 125906229436579) (lf 125906229436579)) (lf 125908377182403) (lf 15101305051)) (node (node (lf 663569) (lf 17248919773) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 3506559) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119311039013001) (lf 1585320401323032608)) (node (node (lf 13745439023113) (lf 3244303) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702697) (lf 15704580202) (lf 11879702697) (lf 11879702697)) (lf 14966972619) (lf 1062977070778040484)) (node (node (lf 2214846487) (lf 3506485) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 125356405981236) (lf 855786745484361882) (lf 855786745484361882)) (lf 1108007568621101254) (lf 61030211084331))) (node (node (node (lf 1105927) (lf 15906709713) (lf 1105927) (lf 1105927)) (node (lf 3154436131) (lf 3391845) (lf 3154436131) (lf 3154436131)) (lf 56630687899719) (lf 69825498701915)) (node (node (lf 12013723795) (lf 141304358953183) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 12482723845) (lf 3288703019) (lf 3288703019)) (lf 129206375243971) (lf 9445746397716005191888)) (node (node (lf 7969714099905612644488) (lf 3424537) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447603) (lf 14228267092) (lf 103916265447603) (lf 103916265447603)) (lf 15101206729) (lf 131407277777095)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058205) (lf 117661166649416) (lf 12685058205) (lf 12685058205)) (lf 123709622493385) (lf 129207851638955))) (node (node (node (lf 7379382255801213173892) (lf 2023651) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 3539307) (lf 26940786663433) (lf 26940786663433)) (lf 127008023109831) (lf 123710025195735)) (node (node (lf 117108257235091) (lf 2105593) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 15704342533) (lf 12685025453) (lf 12685025453)) (lf 6241755205) (lf 106993846205060452603936802)) (node (node (lf 102815008776339) (lf 3457315) (lf 102815008776339) (lf 102815008776339)) (node (lf 20804059158) (lf 17046839422) (lf 20804059158) (lf 20804059158)) (lf 51132995510293) (lf 66527500755017)) (node (node (lf 2885984291) (lf 3260743) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 119861129461846) (lf 1597507) (lf 1597507)) (lf 52233044189267) (lf 130307900350669))) (node (node (node (lf 647215) (lf 25233924200) (lf 647215) (lf 647215)) (node (lf 97318121808009) (lf 3252619) (lf 97318121808009) (lf 97318121808009)) (lf 12101532526851584983048) (lf 9371954918371161194702)) (node (node (lf 5838675991) (lf 3482023) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 12483354682) (lf 12819243183) (lf 12819243183)) (lf 5436465227) (lf 59930430971941)) (node (node (lf 4093878293) (lf 3260715) (lf 4093878293) (lf 4093878293)) (node (lf 1414163272302936090) (lf 109962437656616) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1761367) (lf 136904835915945)) (node (node (lf 1351717) (lf 3244369) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (lf 122060556427466) (lf 69826438324271)))) (node (node (node (node (lf 1597587) (lf 140203773452463) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 3490139) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 121510733455517)) (node (node (lf 1712273) (lf 17181802716) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 1089543) (lf 102815948431523) (lf 102815948431523)) (lf 8560262138234951729288) (lf 123710025212065)) (node (node (lf 1261021641035644936) (lf 3178773) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12148170915) (lf 17046757502) (lf 12148170915) (lf 12148170915)) (lf 16040845519) (lf 1892455)) (node (node (lf 6375596055) (lf 3424567) (lf 6375596055) (lf 6375596055)) (node (lf 4094124061) (lf 139650057355316) (lf 4094124061) (lf 4094124061)) (lf 9076798002144061472918) (lf 61030076801099))) (node (node (node (lf 581639) (lf 17248886993) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 3539301) (lf 96218610196643) (lf 96218610196643)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 29138736029715) (lf 140203773386943) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 14227767301) (lf 3288703013) (lf 3288703013)) (lf 129207314768067) (lf 9445746397715736690848)) (node (node (lf 7969822190145161560200) (lf 3162395) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 99517816152213) (lf 14630920282) (lf 99517816152213) (lf 99517816152213)) (lf 5704933443) (lf 131407143526567)) (node (node (lf 6509830175) (lf 3506497) (lf 6509830175) (lf 6509830175)) (node (lf 105015844126878) (lf 126457259802696) (lf 105015844126878) (lf 105015844126878)) (lf 119311307448473) (lf 1062978719843958954))) (node (node (node (lf 9887797121271134814212) (lf 17114800375) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920940892388331929636) (lf 3342701) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8486466157489704943750) (lf 123710025162959)) (node (node (lf 117108525703317) (lf 3162371) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 17046683653) (lf 15906349229) (lf 15906349229)) (lf 14027432139) (lf 15369789603)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614280857) (lf 109961363914776) (lf 136901614280857) (lf 136901614280857)) (lf 12544200348022960848916) (lf 66527500738601)) (node (node (lf 6644129827) (lf 3424585) (lf 6644129827) (lf 6644129827)) (node (lf 6644342851) (lf 128657222615126) (lf 6644342851) (lf 6644342851)) (lf 52232909905947) (lf 1941733))) (node (node (node (lf 1695889) (lf 136905775456441) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 3449251) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 119310502125765) (lf 9371954918370892693662)) (node (node (lf 5838725143) (lf 3178761) (lf 5838725143) (lf 5838725143)) (node (lf 16040452267) (lf 14228185172) (lf 16040452267) (lf 16040452267)) (lf 5302214727) (lf 13134568226422340206628)) (node (node (lf 10805813403) (lf 3522861) (lf 10805813403) (lf 10805813403)) (node (lf 105016045559963) (lf 123156577386536) (lf 105016045559963) (lf 105016045559963)) (lf 52232641372183) (lf 15638241449)) (node (node (lf 55528894275619) (lf 3277139) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412128323) (lf 136354743648356) (lf 46734412128323) (lf 46734412128323)) (lf 122060489179290) (lf 13503584176538449985582)))) (node (node (node (node (lf 73733) (lf 16040960209) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 3342687) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412670172895966150788) (lf 15101305037)) (node (node (lf 5570207763) (lf 15839494332) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 1089553) (lf 129204361715875) (lf 129204361715875)) (lf 58829979623499) (lf 141302345490641)) (node (node (lf 101715631349911) (lf 3326229) (lf 101715631349911) (lf 101715631349911)) (node (lf 837768498751226002) (lf 11275477032) (lf 837768498751226002) (lf 837768498751226002)) (lf 53331750412361) (lf 61029808136231)) (node (node (lf 12819112095) (lf 3359035) (lf 12819112095) (lf 12819112095)) (node (lf 4094074909) (lf 119859250413626) (lf 4094074909) (lf 4094074909)) (lf 136903762043093) (lf 13355938164705535475754))) (node (node (node (lf 1630343) (lf 1153052362330144976) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 3457383) (lf 783718705347707014) (lf 783718705347707014)) (lf 118210990497987) (lf 69825364451415)) (node (node (lf 29139004497941) (lf 1153061708313116862) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 14630469637) (lf 7315234853) (lf 7315234853)) (lf 1053962173398212802) (lf 7181475939)) (node (node (lf 50031738740763) (lf 3440925) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571364) (lf 15302008932) (lf 846777897163571364) (lf 846777897163571364)) (lf 5839151123) (lf 8781695141208057757862)) (node (node (lf 6509830169) (lf 3424579) (lf 6509830169) (lf 6509830169)) (node (lf 139650795946142) (lf 117661971955796) (lf 139650795946142) (lf 139650795946142)) (lf 136904298930329) (lf 59930565189677))) (node (node (node (lf 1286277) (lf 17114783959) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 3342703) (lf 97318121824421) (lf 97318121824421)) (lf 40136939708425) (lf 140202833862815)) (node (node (lf 7822122132367603810436) (lf 3227907) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719399) (lf 1187975) (lf 3288719399) (lf 3288719399)) (lf 14027432133) (lf 15772442819)) (node (node (lf 1286173) (lf 3309863) (lf 1286173) (lf 1286173)) (node (lf 136351858458776) (lf 123155503644696) (lf 136351858458776) (lf 136351858458776)) (lf 119311307415701) (lf 15638257893)) (node (node (lf 12013838499) (lf 3195211) (lf 12013838499) (lf 12013838499)) (node (lf 97322144410151951708749891) (lf 125358956118106) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 12765570287955625000986) (lf 1941677))) (node (node (node (lf 1433759) (lf 141303956054201) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 3187075) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107668906183) (lf 53332690051105)) (node (node (lf 118208171548823) (lf 3178765) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 14630838362) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449731143) (lf 130307766132963)) (node (node (lf 10805813397) (lf 3211569) (lf 10805813397) (lf 10805813397)) (node (lf 105015911276715) (lf 136350717116456) (lf 105015911276715) (lf 105015911276715)) (lf 1540282755446259734) (lf 16712016073)) (node (node (lf 55528894341157) (lf 3473749) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 139653412798566) (lf 55531042054213) (lf 55531042054213)) (lf 53332555816989) (lf 16040943823))))))
set_option maxRecDepth 524288 in
private def p2115163 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3946718ab71b162acc6d48ac310b6220c3a38dc5004a007c69589fa9b530094010801f037e046c496892f11d623b44fd89b51b4215626c5c85b1b6d338e42d8021003e327c2ca86291b1623bc498811b037e2b0c6ac8ce315ad362e42d88830e8e16542118025003e25944ec846f156636a46c54ce38846338a6fbc3e108a5338e4418747004a007c6db8ce29beb1fc44524de19bc233f26f9c7d900d5259e47989669be3343c5164def9a52329a67ec025004633f26f6c4150e1930863ee8c209bd71af43904de98d7a1c9a6f3cd87156d379645488d50c6a2b0a6f1c635115137866de89629bbf14544234ddd8cd6205445c4ddb88da2aca6ecc4470e75375e4528dd59a1e288269dc8bb1a7622f26e9c2f9010937464fe868f1b9f23b45124c4d989a2a126e6cdc91365372e27a88a49b17008c00f87470f0a362a6e4ca831311371e3a7886c9b8b333455f8dc38c9e164a6d4c85b0b5236a44414dc18f0222126dfc9d51b7b2a0c5174dbb945224ca671c8a91566338c5474db990b6327a6dbc77f11051cae3f3872a9b6b10442b14db3932636c654389b09b5332d46d44daf91da29d26d6ca7f126d36ae1c883c69b4f1d9c3c08da7159536a656587851b4f08b45534da5835a0efa6d1c8a90a02229a6d0c3c71b3f17e46cec3911135366e33185f09b330c541c44d978c5e24360388145121a24e654089389b2b08b43b38aca9b27234c5614d9190d6344668888a89b1f23d454288a89b1b0e9c1c44d8b84b22a9a6c4c8d51585361e01280211b01361632e8c7c9b071dcc4414d818a6615526bfc8ef12c935f64268d7b930e2a1c5314d798cc212d42fb4d7790be35626bac8f3140535ce40188ba9ae3343c4c34d5790b616946ab4ccd804a00846664d6f8ece220a6b6c59f0b2935ae2d488829ad3008c01083291acf0d246b2cc23130d358e4758a3a9ac318bc4544d5f837e2b0c454859b1abb18a42c94d5b8b4614bc35b4d598b36355e32c85929aab1b543894d538ea23546011801f198f331c12c4d4195362a4c4358a7111ea2a1445488a70a0235026a7c3a7113135361a48d4b99ea264a6a4c8f51a8f2a144534d458652350e69a89889a831fcc0384d3f91e6264269ec803117134ee336880b010934e62aa8d3793f634d64758a7310d534ce3eb88489a6321b4697ca73150626241944d2d91e22802695c8eb13aa11bc21185949a531554693ca3314c227fa692c3291a472804690ca29131d347e4ea8d1d950627ea68dc3551111346619486f91a2f318c4c64cb78b4a216c65b4d0d99722acc6868025003e1d042118d15999211ba689c8a71a2329c4687ca871509343635d86d11a0e2b1a685c7211a1332b45384d07804a008c682c6f91a0731e44364d018cc6166267fc42d0e4133f635e86f899f727645308a7899f3229c67bca8519eb23d4679ca7110d52576537895c99e30e4c1b44cd58ea233545654cef91ea267a676c7d7113133ae0118021065133a65598ce7888e332a663ccc712c9339620a849a99c711bc4edc8f113b533063e68898997321840128023004232e42238a73199623ac55b89fb145e155442586f919813386467888299bf232456b4cdd886e15e4280872099b715e466cc8ad19af282453b8a8a99ab1d1c43087570eb62b1c55986d1088e1d024e6ca6f139932e665a8cb899a71b144264cd1885e11ba667c53b0c7a10dc2bc4ccd8a6a1552665c59d0b2933264ec8cc791de29e44364cc58fae2282661c8f514e221b2660cac70da21d8c3a04cbf9006211a65ec86d18ef31dc4c44cbb8a6a2ada65cc86f15a532de46a8882996b218422385a90b2932ce49e896f94b625ba658c22d06521c9c657c987195b2a1c51c4cab90a2159c2b48341031232a6272806a994f0ffc37c4ca58d7a1bda651c857119616fc4434ca18a6a2132645c4db1915327e2cf8592993b2a1454588f511da261c4d88997064e0f1c086834a99371c4438784e70fb601aa64cc7110e1e139c20c4c958a2a325264bc85910a9291e5438a46992b0bf40424c9390ae232445c4c918dba006a647c6bf0f45323626e82cb00d5258654389609917137444b4c8986f617c2643c293071532161da83b30109320e46288bc9903154421183ef07d931fe36b885498fb231463dc809117131e65178c77950629ca63ac0f701ea31b2639c3490e4631c64cc8c6f94c228fa636c23104663046608800698d70c940f7871298d302d41944c67918a22ea632c1550be1318e4778a3298c303bc1a54c5f87fe154262ec22d0691316e6268a0498b31f1c3d84c578cd2199c0424c5591d626241934c5390ba1b6442a4c51909e1ec2627c551189b23d44fc4c29800e07fc6144c4b8c3201aa624c3ab1835311e1d583a900d5311618d831d0035310e3d987b905ae13740354c41918a226261fc7c7113d30f62d5859498771ff43d94c39918a225a61bc90d11bb015c46e8900986b08ec17f4c3391ae001a618c6df096e1eda617c6df0dc2006a616c0c51857001c614c05711ae29fc47f4c27869230965388c23950e264a610c7df00d5307e3ee806a983b231444d4c1b8faa1f4c0354c19896a305e33385ee982b111c2c74c1387fe2eca608c07111b62a044864c0f921a01c2606ca63150e29c2605c3e507c61ec2604c157001201aa603c029015205e40ab807300d5) (ReplayFast.packedGroup 6 0x354e402873a9527222c5498d519a822aaa683c76b0e7933563a38023003e0d4c5538259045a1d7c5654a9399aa1d1c44580531546009400f8d5310de29cc53c88eb11de27ec4ec8a931b0e2adc2db8ab319a211bc56584230ebe208c3b58ac7154e341c6a886bb04461d12549ca931aa733543a3888b1c522adc6a98e159c3a361a6a9ccd511161d1c4378a7311d627ec6a98a7511da289453888f5150a3852714ccd50e8e222c0298aa301ca2a7454a801d01b238a455d886914f223bc4ec8d53026615a42458ab300a233443b58aca9c5b18ac3444d538e8e222c4348a7911de27640298aa3004a007c1a98aa71aa63544565822310461d7c3b48ac71566341c23786bb1c57108c3a24e2980a62a8c06c80e5153a2a5400e85950b2615a42b384790a260f84272869508a6106c3b28051025e388e0c18d8899ab3354445805315462a4c4358a7114e623d44758a8513f6361c55b85b31c462b0a713c8030e79389611183489c47378c4628ad699a3009400f874f19a12a4e0298aa3157616ac2d385a115662b0c5498ab69c430b841e54a93911603940128021003e21ac5388a7314f223d447588ef150a27ec4ec8559118a2b5c45486290cfa2a4c2cc4e1f9a3a29ca70eca011c3721a44788a7a9c332a7454a8ccd157e16542c986650a26021266accd51116014c55180e5153a2a5400e886b14e229cc53a88f511d623b454289fb144a38546c38ab701b204cc0988e1900a215a42b384e5030601ac10883ad068d386666a805315460394445886b14e623ac4fd8a7111ea2a1453a88ed144a38546c38ab701b204cc517804b154e354c5658e0d9c1e383270ac0e51576385455b8ccd157e164c70bc6630c5222a456b4e1580a62a8c07280d90262159c2c981b10bf21a5c314868915853436169806a99ab222c0298aa3004a007c1a98aa719aa354c4358acb14e229cc53c88f511d623bc54289fb13b2383c6868abb1b0e2adc2db8e149a1b222c0298aa30b5634343ad8ab299ab222c0298aa306a62a9c012801f1aa621ac5658a7114e629e447a88eb11de2a144fd8a2f12ca276466a8abb1b0e2adc06c8e0f1c1a3856559875b08de354421182230e85383e3f28803114e2b5a706c0250046365456387570df235446fec6bb04461cf266ac88b01ca343466a82231bfa1652686c88b01ca35441118d0c9bcf1d5c5638d95882a15a26b4c357110d337e1ab88849957361c55d4c4d91ea28142bc488b95a6337c6268aab00a62a8c011802111162aec6b48cab10b22b2c1948989131a263c47588ef11e2258c5198a011bce22343a38cfd158e1de43bd8ab31c1a2a9a655c05315463134555888b157635a465588849ad3008c0108359154e0ca44c4898f11d623c44b18a011b2a379c4418859159608b46b44de78b72379a6fdc7fd1925222e6268aab00a62a8c01180210b5a216c707888b1bf60ca2707c85b00a62a8c2d68c4d1556008c0108359154e0ca44c488eb12c6220c6cac023003e1d1c6ca4d898342071a66fcad31c1e337c6c44e1391ea2a146f14cdf989a2aac01180210652261c47a8a851bc6337a707cad31c1e2aea6fdcdfb131938465438a2c9c1f014c55185ad189a2aac072802300420ca44c388f5150a216c2c986291152337a706c023003e08b43a982589c1718d4704cde31c0f335c2bc4e0594ee28226f2cc5b0af1369e5438a04989b369c0298aa306ae37947028c4d15ae215c655c8870b72381a626c05315460d5c7028c4d158616fc4438cab1c0f2adc6c389ff1bf723bc5198e00989b0d5c6f18c4d150a221c47a8cab1bf53816442888d10ae313456b4de599be369c6f288d51586378c54288f5145a38026f2ccdf00a62a8c1ab8c4d111232ac55b8d8713f223d45428de4989b16e42df8ab71586361c6268de29b2b365412c4cab90a22a7400e80d919560d0416983429b4f2aec42d805315460d5c2d68da71111380e6568a2c9c031d1c3b387731bc338045654da78f022a9c3a38023003e369c3b3877304b22b2c6f08ac69c0333f45634dff909e376e10a87770e1d014e07780529b971f7c6e2c3ad1131364e54e801d1136225c60fc3af075a307a6afc42f0e41356636988549a8b185444f4d41804600846a24ce9842a1ddc671c6d30f8a1c3a54dc7510eb633a2549c42308d9238e2798dca80a703946718ad301d6364c55d8a9310c2217c5658ad71576014c54d80250042007c4358d4114e229cc53c8a7b1216244447a88eb11de23c446c88e3150a27ec4ec893313d6286c45388a902361fc431481b1037e192c5618525199a2adc2cd85910d6e108c2978dda95272aec0128021003e21ac5398a7914f623ac47788f113f62764499811b036206fc5618a9315ae19646ac8dc5156e168c2ac8ab30bf2166435a84230a3611b2549c01f004221ac53d88f11266046c0df8a7311d627ec53888f5150a264c55d8d5f156e33345494ce999d22b2a6a9c22d1aa537f6011801f1aa60964565875b088e2aca6c9cce315a6008400f886b14f623c4499811b037e364a549ca9b1526229c45483490a02192c1738915943e23a603888e91229371642f8d591b8a2ada671c0ef19c537ee4fc8de69bf314ec31585de9ba3214c3d94da9837e046a6c5cdd10ab134ae4fd8a831445338e55d88cf19c61694561859f1b522ada671c8cf1576)) (q (ReplayFast.packedGroup 6 0x28e26c0c39116962cac4fd86f1048e29944c486bf10da29c447a8a390e461c840e6842f08522ccc6c086150b422cdc58d884d15b62a740438543000e235c46c88ff12a6015c1008e81817e0c9a6c0cb2b085e2ccc42f84230bf22cbc74085510a6a166459b81230c1e172a378c1ef012a02443a387490e961bc413f8b4b16560d542da85a90b822c8c5978b331636030c6c04725945e2d1c35f86f5168e1afc0f783ef1d162cac1ff8b2f0e4a2d2c04a809110da29c453a88f511da28e45128e8704ea088c39187270fca1f9c217845b169e2ccc2cd85a110be2cec58d88b90c5206fc3464e87968e1afc0f783ef1d162cac1ff8b2f0e4a2d2c4368a7b11e224cc53888f5147228144c983f51d1a3a1c1a44e9187260f1a743c7e903de3a4438f87e7169e1fa43f28adb153a021c74388bf10be18a45998c750afd3a4603a8073076e3a4459183a7062a226c2ae83449d232b6c54e808706420d7c1a585a118ea2cca746c7210e4610bc22f842d1666166c2d08b3b16363a34747c1bf02313a3656d8a9d010e039c0758c6c8e4b025c04a80910b3e16e43c08b331636211c13c842f0fca088c3928a3f01de23bc4cc834c9d171c5c04b8095012201dc03a8adf0f06211c13c84950fca088c2118725147223d4538886d169616a4122801908ad3a261c983249d0f1f946334cbf812e02544628cbe9d0b1dac13c4e8390322112740c3ff085e2ccc3318659166e2cec29a85fb0aa139fe3b8873a9cfb23fc02b4e7b8c521ad273cc6bf012e02543dd884910061d1c73bc721168539a6314862f1cd139d640c88429ce716a42e08b33163639c62998e6f8186154a736c75507fe1bd2735cd030de939a62f78b369ccf15e42aa8e6588460fbc24a4c3391b230ca731c42f0af1397e72f8a7a9cc31eec4244e5f9a5a154a72ec8ed14ea21aa72dc0c3064d396624a8b2a9caf0ffc72ac6f51a4e15424cfc0710fea244c50e8a5c814b298c4cf836b109a02940a24e53850e0a342ef85dd027a0504251849f1855394668b86f693bb29fc4ee4e4f87c6136420f4e4d91362264725c6251841392635e86bf17fa1fec6004e47815e040a271c4e309be1c32722c807047a1cf2721cc8b0971354e2278d529c8313a471fc62100d538f627284189c77218400c844d0e761d04403823e9c632fa42d28bd29c47388c5d985a5175d388e2d485bb17a13866272841e9c2f201c4234e0f8126025c5998b3b0b4a1ada706c03b007e166457d4de7977a1d645fc4d938fae2cfa6c4c747005600b455a87530eb235465668ac91a2b1b443884cd58086046a668cc4b176e1d645bd4c4b8e961d345b74a9b8c36312a549c4450e75259629786b88d43014c551801d152a2a743508a9b00a203944458aa715661d6c68a8abb1c2a2adc6a08aab01b22a4c09681b10046007c4368a7911de259401289d908de108c6688acb04b2088c53a88ed136a29c447a8a851c1e0f1c3a2839110a60d02549c88b15261a845538a9b1566345455d8d411556008c3ad801f10da29e4477896504ba00944ec846f084611cc28d8cd115960c0412c822314e623ac5178a7111ea2a140298aa31c1e1d0c4228cd51c61345644586a1154e2a6c559875b00a62a8c0728025003e21bc5388a7314f223d447588ef150a27ec4ec846f0846332455b8ccd157e385c2cc4cc98b42165254dc88b1536354265cc7690e792a6e44586a1154e014c5518023003e2a6c55d8d89156e16dc06c8de710da29c45398a7911ea23ac4778a85145e259412c822d15961da47064a9b91161a8455380e50046007c54d886d199229e456588ef1972259411182589537014c55185ab0d422a9c44580e50e8e2a6c3ab8751156e2b1c56586d1088e21ac39d8a73100e23ac4fd8e189993222c3508aa70046007c1168cc68d43222c6a8805315460d4c68a8abb0d422acc549888b1b122adc06c8d89156e0094011801f10d633245388a7314f22b2c47a88eb11de2a1451789d90ed6364c56387550dfa11cc3dd851b1c1e20fa6c9ca95003a1b4410a83430e220c6418b840f003534564458d5100a62a8c68a85a1156e2a4c01280211c7629cc47589fb0ab217e46c94d15911634546a84dc38c5222a268acd151c462adc0728dc3157e33344fd88eb14e638ee435888a9c47014c55183531a2a039406c81310ace1a5c2c94d159c76388c44586a101ca34542ca4e239c7a014c55180e5153a036409885671c46164a71ec88b00a62a8c1a98d508d431a8471dcaab1a82222a71cc52f093138de18788469c672124178883e9c631eec37e8ac68d43014c5518e310b6e1a82718c05315460394025835302660364350cab70d422aec4458d899a6e361a350c05315460d4c02580e5153a16ac09a813302fe1a847188d890b2d38c671980531546039402583530b5604cc06c8ab71116033471888eb1c6b29cc4334e31888e2b2c4fd8a2f1c3233f403f8ac70efa38c2719c053154603942d585950e8e014c55180e500960d4c2d58133019a04d471881a10b251a860298aa301ca012c1a985ab0266033409a81c30f0638c424c86a10b2d38c654e8a95003a110c21f80850036081c11b827a9a2b2acc2118e311596113468a8ab3003a1d1c3aa8ac70da2085464c4e318e9e3452717ca8b1b5e219a68ac025003e3452714ca6113b13326668874f1991) (ReplayFast.packedGroup 6 0x2d1c35f833d06763be477dcd030ded3be604a80910e8e1d5c13f8b1e9dc339b41ff8d289d93042c05a86f1168e1afc03b805d00b22a847708b3310b6167c7578b2f01c6037c19a8015002e02a425d8ef90df628cc47789ff0aaa156429a85f91d913be63728097012a1eec46788490ece3bd2770c10b0dca025c04a805915423b843dd88cf10923a9c43a87670aba038c06f83351def005400b8ef58dc62152770c0b50de22d1c35f8ee113aa2cea779ca9113730f1c479c8f313713b8608588cf0de22d1c35f8097012a01dc03a8ee1150a23d44c38a2d1dca1bdc3a3888510b2215c778c819108d3b863788b470d7e3b843a386f7145a23d451c877f16563bc43b38b429de31d1c21787270f023bbe1168b1e9dc315bc3728097012201dc56f805d00b22a847708b2b0b6a038c06f833b002e221420f885908ae1252770c6f1168e1afc77086f7145a28cc47a88ef14722634772888510b2215c5a18b4f1ddb10bc773c7e70e413b961c880b506760cb45914ee1812e02543a58b43108e32fc3f28b4f1db718d445249d58b7616c45958b2f0a660ffc69486fa8de32d1c37888eb125a26544d98ed31696275435f81ef1db62c7c0fe8b231dc202d47738b331dca2c6c2dc85c1165e2cac29983ff0aaa3bae4fc8ee991ea298c4264ee5963e3b8405a8ee7166603bc7724ee78b4a16a42d68b3b16562c6c0df8cd49dc307bc0498091068e0e441a5834901ca092409683c3163606fc6308b3b0b4a2cca4eaced316961bc447589d51366265449681ef110221e47708b2306aa0d5c58f8b1b06960d240778223049a0924125822d16662d0c2d285a91d5e2cec595846f037e108c1e1811b0e820e4405a885306893b9608b8115008606fc59585bb16753b8e1d383449dc322040f78095012207f458f8e2504f13b6e04a80910f0209fa769cd350de13ae63a488669d6310bc3934d818fce1c8a4ecc34904920f12378ceb1169602943788b1f0eae21b453c88ef13b229c447a89931d7207f45918a65168e1afc6c08b1b01b216dc595884d0a762cdc1a583490aea092c30a8ed308dd36067588b4b014a1bc458f875710da29ec478893314e223d44c98eb90a8e07f40f98a65168e1afc56d8a9d109a14f429f80ef069a001c76d824b1b02235a76fc53d18653b7631485ee9db7045c08a8043165616bc0df8b3a9d9317d459b4eb9968e029435f8a651d7124de3dd825391a6225a052c6f1163e3ac45a5875703fa2c8c0f981fb145e27ec5a386bf153a021c59982530b42169c7648b2f16761eec3de86f310da29c453a88f511da2a144da8edb0bf217ec303805711fe227c44b88d907220e9c4628937164e2d3c454863b01493b6e56d8a9d010e15642a8809f0a6e001c46b88d911fe015c76cc1bd02de0f1a76bc8d311413b562fc889e84a73ac43788b3306c2094a769c3ef0ad53b463dd889e9d9f08b43934ec98b5616845958e6d165d094e3788b1f1d622d2c3ab81f303f628bc4fd8b4715b62a740438253163616ac2d085a716562cbc59d83ff1d7e3b2405a85590aaa3b363038ecb8a6e14e46154ec98126024409680e51d8f21b46a3cc250695094e3788b1f1d622d2c3ab81fd164628bc4fd81ef168e094c2cd8b3b1a8e0e4475bc1bf10de29d447689b5078d351e5a3807515be0cfc1a3885110a60c5c2ae889b047e227c437881d105a2314538873d169e23d45a187e71a8d094e085875703fa2c8c0f981fb03de2cbc75b83911d7e094c56f8aa1016a3ad41a183cf1d8b0c5c18c801a9d7f1afc3de84010de9094e3ab80970126094c59d88d30b462cac1ff85590aaa17e429a86b50c9e2cda129c1bf10de29d453d88ed11e226d449983cd04a6046a75bc05915420cfc1a3831901bd3ac63788b1f03e607ec5328a2f13f62d1c35f8eb11d6e2ccc2d485ad0b3e2cac58d8b2f0eb21bd43dd87bd1d4e17e42ac85510a6e3ad275bcb471d6e2cbc2da8b2b0eb23afa761c767119e2212760c993150e24aa75fcb470d7e1bd43dd8ea70c2a2cdc29d884c9d6f1afc75b4e61812e02547304ebd997e2d0a758ca65168e1afc7578b331d623aee59585b51d732cbc75bc53310993ad656d8a9d010e02e40608c2a9d633abc1f786f1163e07f45918a6507fe3ac45974eb3997e2d3a758c5b1166601dc039805d00b23ac429d8b370c2a233c44d856b074e0cd406981570bea17c425d867707d6215c42a4eb1968e1afc4264ead8ece32fa753c8cf112d1bc60f7809501221bc45a18ea716961dbc13c827f044621fc7564eaf8b52167c59583ff165d3ab604b8095197e211c5a787e51d570d244cb8ea991da2a2c4534ea78de22d0c0f7809501221dac13c8ea584463532751c8f51d43264c1a44e9f8afa117c08b4e9d837202fc08a4e9b800e256c46dca8111b53a6604b80910ee2111c24a4e97837a30de61b80709d2b03bc2be4e93857a0adc1e64d81823223640dc891701951c96077834c8de327ec0f786f11b021c92743c7a30f3e131c2524d81968e3a1c43f8b4b10ce29c447a8a851b023a363f388a69d1706dc1e54e878d7e0254048827504fe088c43d8b4b10ce29c447a8a390e461f9c6c0c8c5169d1c9638b89fb03de2d1c35f8097012a024403b80750de21c943dd87bf0f7a1bcc42288490fca20643c087831696226444b8d8104ea088c3918cc39986))) (q (q (ReplayFast.packedGroup 6 0x3d1e24d8b2a9e8b369c5384f438eb621b27a0cf0f1e7f28340778f3d91e2266c1a54f3791ea281479b4f3b9d063bf279cc0b501860d045914f378a663c3a79ac4991655386e70d8a0c9e6723d40728f329d073a0c4fc4f33940a15ea78ecf1d064d3cc603a80731e5f0e9c1db4f2d812e02543fe8f2b8f8e211275dcb470d7e1bc47048def0dee28b447a8a6314723c8c04b8095119232fc4238b430fca1c842178eba9e471bc45a386bf1e462cec2dd85b116562cbc2998f29994e3c9e7748a2c9e472d3c5a38e090de21afc04b80951bde1bdc51688f5150a233c42387e51db53c5e3f288429cf30e441924e098de22d1c35f8e09169e1dfc73c8b2b0dee28b447a8a391d31399632986b49c131bc45a386bf1cca1dfc5958ca7165e382478b853b166d399651688f50efe1d9c5958b431dda14cc29d8b2f1e2e2cda730c5330aa1117622e877f1cca230c7328f2308ba16d459785330de22d1c35f8097012a024473086f7145a28cc47a88ef147227fc2aa83ef092a108c65f884716863c963f287209e4711742e08b1b0de21d1c7328857119232fc4428b430e9a2c7c1aa8b2301de0ca4790cd6506953c766d389869ccb11742da8b2f169e16ec59d86351cca025c04a8f1c9ccf1f944524e658a66025c0488a85151623d447689f91412399a69cce650af11196211849488bb27543788b470d7e2cac69c8b2f0b622cec22e87470e962d0c6f78cbf169e18d46f18a8511ea288451686fb07de11942b58f1f8bf21a1222ecb2b168e1bc469c8b2f0b622cec35f8097012a11745a786351cf21bdc51688f514722a1474c8f1d914a1f9478dc8cf108d3c6630a85ee88bb2cac22e853b166e2d1c3788d391e2e2cba6f8cdf10ded3c5e42b89d50dca01cc02e80591542232430a856b1136106c1f183e5002e17d442a837b02ad3c4630a856a88bb2d1c3788d39165e1174704c5b1167616e458d86f1168e1afc7048b4f0c6a39e437b8a2d1d0723d47884e79812e025403b80750f7637bc43d87671d0538262d88b3b1c121bc45a38097012a215c46488850ece2d0c2178eed11ea28b465287bb108a1f9461c8e790c2a28fc59b88ef0c56282c2bc4eed885e232442b8b470d7e281451c85790e4218a43f288b89c131bc45a386bf012e025443f88811cc2211c37b87e5145a23d451c8a851db62d3c65f8eec88bb2d1c3788d39165e16c459d85b916361afc3a3874b168632fc5a786351bde3c4447a8a2d0df611747044f15941223b4789ca8b1bc53c465028f0f81de15ea69cc6bf1e2127563788b470d7e02d44ea8b1b1e1e2cbc69c85ad0b822ccc5958f118a660ffc2aa89ff11de28cc37d8ca70e8e37be4678e609a732d1c37889d516363c3c59780b50d7e2d2c69c8b3b0b4e16f45998b2b0a661d541ff8dee9a732d2c5a386f113aa2c6c7878b2f0d7e34e459985ab16563be63aa8d03194d34e633d8b4b168e1bc44ea8b1b1e1e15bc2e18459168e1bc44ea8b1b1e1e2cbc29980b502561b9404b809501222b7c02d8aa11e221d1c3ab87491df22c7c5a1827d03b6087c066801b088212541f78d389e232cbc29986bf15b62a74043886714e229cc47a88eb140a2a144fd8a2f1dfa155437b8ebf0bf2181c1fc87bb0f7e015c47f8c3911b22d3c4e48635114a15e43f687e708753c3e05a86bf0b7203642db855d16962c8c595875510da29cc4758989145e1bdc3dd8f0d865a3c2e1c8889e9e130d544424efd8a66154a776cd5f16853b265a386bf1df61d1c3a48ebc93ab275446286e502163b244ea8eed16962d1c35f80591542226c2ae8b2f01c6037c00a801706323bf442a885f10ba2ccc5a185331e0b1d24606c84d181a21b277ec84f0dc632fc401876911721a442e54eed80b22a8442b88c31136157407180df002a005c18c88551d5a1b8a74cc7470ece3bb45a149d5968e1bc477e8f050d7e042c76489d51d323c2444d4e59812e02443a387591cb13c2602e80591e153a665a386bf0de2042c7648efd1e0a275405a807700e6017402c8aa1113617e42ae8b2f01be005c05484bb0bee19dc74c8b4b1d5e1bec693855893ab275459b8ee18c1e226a4eac097012601dc03985cd13aa15742cd86790d6927562e68b4f016a27545a586e5012e024c048807700e6017402c8aa1165e037c29a80171dc2107c59585a3166619e431f86b50bf2154c4fc89ff11ea23bc5028a330af21bdc2118747092927562d289d516653c165a78f05166e234c59d862f1e113c2e2ae86269e13233c783cd9116953c164698e99119e2d2a74cce991a6b34d45174e9990ca3bf408586f1168e1afc04b809100ee01cc02e86f70df61d1c3ab87490eaa0fbc58f8b4316563a6424a85c70cee11042ae84bb0bdd3bf6764810b00ee017402c8aa10f763bf446788d316962cec0df886b14ea23b4512889f0bf21574313868901be18a400b80a91e0312ec2fb4efd9d921eec44c4ec9821602d45a386bf012e025402c8aa107223b245a58efd0f763c0419e833b1df221b45388a7314ea23d447588ed14722a144fd89b51e062d3c4628c39108a17e42ae87e510062cbc06f8b430aa6029c39085330a6a108c5998b371a03217c6804f03812e025445383c70fca06fc42288d316753c067648b4b072202d43788f009dfb3b245a58391016a1bc477e8f0196463bfe6a1832c9dfb) (ReplayFast.packedGroup 6 0x2d0c3628773167e1e0458f8747012e025403a807315be211445d87bb076e08b4708859501ca0d3c4c988f5145a3e0c5918d69062a3bdc0814f8383fa3292708cb4308461c9c477ca3f11de26641a446959c22264a055c05d00b202ac34a86590cc6189a34ac0ab165e18a45a7869516763e0c7c58f8e9f2307f437c4f8f812a025c3e388450ff62d0c3f28f870bf23e3c47a8a8511553e3e3a38a21145a29c44338b4b10b61dfc3c0877316562c7c59f83ff0d7a1a2437c81bf03fa2c6c5918f8d8b5a35a27c5cf870e8e233c5a58f899a22219a7c3c7c7012e02547c087e51092233c5a58f8599ee22927c1cb47169e02944544f81812e0254423888f10853dfe04b8095119e1d9c42340a5812e02545428a8911ea23ac5168a7110d62d2c46780a5167e1dcc69940a58f12025c04a807700ea1afc05287470efe1d9c595881907fe3df442240a58d7e216c3c4856f1bde220c0528eaf0df53df63dd86f49ef7025c04884470eda16a424c4f79837e1a227b9c0c306513d7e35e8f29845a1c8a34ac0ab165e17e434886950c9e2cdc29a86791696216c44388831ebe2d0c7b98b230ee63ca43c08b1e9e532d0c59f86bd0e8e07f43bf8f291655358e6b18a649eef2a2c4cbca77132d3dce1aa8b1f1ee61dcc59f4f73845a14d43bf8b2b07fe154475189f89ee32a2c7b7ca7714793d7e42d8d6e9ea307f41928d17194d3d2e5478d2d0aa13c1e3e388189d0734cc59f4e738186397c4364c818db21ec233ccb4f015f18a46c840ab8c5201dc03980ab169e19dc34886791e0d02ae5978b330a6618a42fc807700e62b7c5508f4b167619c47a885e70bd202ac427885110ae2d2c2e185c7015e21ac5388a73190223d44758a0513f615ec77e80e5016a39cc05981cb003539ce190810b0a662b6c54e8a7114e629d447a88eb11da28144fd8a250af615e42a88efd01360f4400388d711b2245c06381690d1102be5a585330c5217e4049809110d629c453988f511d628144fd857b1dfa039405a8e83025902ae03980771e9619c42f38b2f16663d4431485f915be2a847af88531ce62d2c2e185c71ee202ac18c801b190221aa055cb4b10a618a42fc809301222b7c550886b1902006c7b780af015604b2640c53314e229cc47a88eb140a27ec64085789edf2d2c31485f91edd3dc67a58f510b8e2cbc5a585c300e62ccc31485f90126024456f80591542005418b80e1021204b47b7c86b1d0714cc04b809114e229cc47a88eb140a27ec2bc855108460fbc24a878306b939ce5978b330a6617e4049809100e62b7c02c8aa111863db47418015062e03845918109025a2c6c73985c49d07230c4428853166617e456f8aa10ee62cfc7048f6f101a2d0c7b38b2b08fe170424383ed16363a0c00d4f6f90a601d402d88bb0f720dfc1524f6d90a62cbc599807515be22047b685c119be0d645958f6f1ee208fc7b98b3f1eeb1f5c3874f738a663d9c1ff8b430aa21d044fc8c4d884631327b8cb2b10a62ccc597807715be2a8400c81e508a232643a08b3f1ece2d0a7b7c05b1542077c10c4f6d965e2ccc2998f4116353a0e2998319164639ce7418e729ed72834514899a9ebf01cc03b8f4b0ce217a47a886290bf23d7a091c12b024602ca7b4c34914ca2a0c4ca46e3802a005c3714f65940e2a0c5324f5f90aa2ccc0398adf1ebe2d2c4618f6518a61b446488b3f13aa02cc70488850246041a704c7471c113d9635d8b2f166614cc03b8adf15422d0c7b286d50dae115c00d8f69165617142178579140a282c47a88ef13f228fc77e80b50166048c44287470ef63bbc3934f69812e02540488779092a1c144244f6596862cbc5998b3f1ece2cac3bf8f649ecf14cc21783ff0af2316c2a84f65812e02447b183e907ca12527b1c097012201dc56f805d1542115c20f84949ec3230c3a3874d110a2c7c796835906aa117458d80c316453d7e5978b3310d63d7635d85331eb73ba45384f598f7e015a648cadf15421b6c6484f4b965e2ccc29986290bf2024c04886911e9619e45a5886b14e229cc47a88eb140a27ec77e80b5025e3d5e7878b1a9eab1d1c423884910061f5c5a18749167d3d465978b330cf22d2c7a586290bf22cec04980911b9e2c6c09780b510d6387c77e4dcf837e21ac3448d759b9e29d233cc07700e619e434a88c30ced19e66ba888700ee01cc42b86770c1e19e26bacf4b16662cbc31485f9012602447a886951eaa2c8c7ab8b1b025e0d6405a8b1f1eb2220c42c8b43045a0d244ce8d751df93d665978b331eb22cfc0fe8329131e23c45008efc9eb314cc3bc876116562d0c2178de59bca3bf27abcf551ea62c8a7aac53306ae0d5458d8b1f01de15ec5028a0b141a23d447788f113f228fc4cd8f55110621645a1822d069d3d567aa8b2b0ee6317c59f4f558e8e025c04887790eda2cfc5a186bd045a154439383ef0846124a7a8cf4b165e2ccc29986290bf201dc0398b3b0cee215c46188831eaa2c8c1ab835516362c7c07781bf0af6281447a892b0232010c7a84f5591062cbc049809100b22a841908f53163604bc1ac80b501c202ac58f8efd10aa2804478898f06520c9c0fe8391167e1bfc44c4f538a663cee0618f3a9ea31dfc5954f4d8a663d327a7cb4b1e9b15ec67accf514093d2e31480e5165e2ccc2998f498696266c4788a0d0af5)) (q (ReplayFast.packedGroup 6 0x1f944228f7f0f8e3f665a187e7168d3f5e1ac8b1e9fab3dc44524fd394ee28242bc4fd1825e2c6a7e7c2390e793f3658f822d0086096274cc7470e9e3a627e5c7e5114d3a666728b2a8d4f118459b80ab012e024c3538e0f16963a647c08e73118a1d1c59d8fc9969e3f1e3178f889d331a9c74c4ce5812e02446724fc5884615e27e1c8d10d6d3bbe77787229f8331141524e679d7a024c04b8fc116762ccc29d862b1ccd3f0646386b69f7f217c2c74a2789721eda353c7e508c22cdc05580970126016402e87d70d4e1ff43fd86d3169e2d0c7078b4b1ce62cec51386269e071dd46f64e7391a61ada707c7d7012e025446787731091289e31788a5151629dc53a88670e8e1d3c386841516551a9e3eb87e5166e025c04a86a70ebe200c4248b4f119e234c5a58b3b0c5e3e12353cb4700ea01dc5a188190d8a1f5c04b8095118a21243b98b4b0eee2c7c3a387e510de29e45308a3f1e51118659b80ab00ea01cc2fc84610cf61a9c5138b331c1e166c2d185a716962cbc5958b1b0a6a387459f8f0310be3af445e87d7188239cc7978b229a43280469083269e072d3c04b80950fae212444c8747072221b453a8a77136a2a2c7814fbd90be22e274cc7d7012e02544224e1d8eaa0ffc51cce1d0aa1289e23086a7166e02ac2fc853b144e2d2c2d885bf0b762cbc58d8b2b1d322cfc1ff855113f22a1c5028a391f7a2d3c31f8f0e9f7b215c45c87e510062d0c2178f611bd53eee541828113420da274cca27169611842df8b1b166e14ec74c8b4f1f7318fc7a04f3d9e1e3cf45064e9988c21a9c5138b4b0b6216fc58d8b2f0bf23a645938fb9164633b61d38cec9f7303bc0618efd1f6f0d2c769cc2313f13a660558857117a01d40398363076d289e59b84610d4e02ac513863f169e3a647694fb5872222627abc6bf0ded34f642e8d3c9da73d5c45c885d168634cc7694fb1869631d41a44ed3812e02547968845168e1eec3eb86c5167e3b4c77d490f921e01c27abcb2f10d629cc46c8f4f950629946504e998c3a1182685cd0b10cd289e5138d91169d3a0e54588a899b31d7c3864a2788c22cdc29d86a7015621ac5388a87140a15e466c85bd144e2caa66cca71150e28147ab4a27885e3362230cb370156016402e8b3b0c4e289c2d085b70b722ccc5958b4b0a7618ac2308b4f1d7a399e4368a71150e28142bc842f118a33667418b43150b217445c44618b722d2c2d08b330b6e2cac2fc853b0c5622a45458a8514ee2a1c5048a75144215e443784610d09289e59d8f4f01562c6c5138b4b0b6a167c5958b330a7618ac7d88b4f19b2233c5a78097012a2d0c2178579141628345308a29147e2a3c7338f81108a1dcc3e38b3f168e1af474c4e679cce2d3a66cc62b0a763dfc3f28cd91e1d3ec62cf8b330b6a2cac461885711723a0e3f28097012a200c46c8b43085e15e45058a61147e1c843a3874b1d053d5629d862b1e1d39de3eb8c409a67025c04a8f54944f289c5a78b1b167602ac2fc88c51a6629e45308a3f1f5e2ccc2ce885f1656166445c8ebd08461f9440188d91ced3ebe53a8a77144a18ac7bc4d33918a025c04a8fb11f5e200c5a18eb9167e1dd46994fb196563af44364a2796362cec2fc862f1ef2289c5148a8f0c5e3ecc53b8a751f613ece2fc8a251ef13ec645287e51f5f298c7c04fad8fca21127d5cdd50d113ea67bb834a9f4f1a541a54fa5837e1a246ba886e9d7b1d1c3a78ebc9e9f03940398adf1f4a2ccc083853b0c5616e47a74fa581ca167c7648b4a9f4728a45134fa180e62b7c06c80d302053e7e00b81551e013e762498b2a9f3703941a54f9990be164a792c09301220d5c2dc8f249f2706fc78786891b4e28827c5c783163d298e3a3886c91b3200c3fe8b430d8a2d1a055c8d9015601dc03986150c3a19c24b0c84d04b225845314f598d7a3b3a47fc07315be0474053810291b3236447f4f47812e02443a387570936105459f4f2581b204da772c86b169524ce04b80910e8e1d547a348ff815601dc03986150c3a19d247ac6c50e4123c62118f2491db02d47c948eb86c20d0a46cc65901562cec42f86290bf2025c04a88c51e5a23c46208849108a1f944018b43168e1b143a388d91696167c3b9877f0f02221c59f8ee5163d2366362874715b62a74043886714e229cc53a88f511d623b451c8a2f144a1c8c39086850d1213c40de81b7045a08cc58f80710f061ddc4858b2b167e236422d852111fe3d6437a48f18cb2231479687bb0fae2cfc7c58b4b12662cec31485f9012602444788dcf163604d47cbc0e51d93351c4354e1191ea264c1a549338de23b22478c6590cc61f5c59f8f8b169623147968b470d7e1eec59b80ab1676217c31485f9012e02447088f81197e1f945a1874910d229c45398a7b11ea23ac4788a39145e24cc39086f508460fbc24c85950ad22cac072811d016a117c08b8b1a9c232d2c3dd885f15b62a74043874710d229c45398a7511ea23ac4768a63145e289437a83ef0ad23e3c3c18b2b07ea373c34286891636147c0db811d0b2a3e5c3b58e1118da2d0a7cbc54310993e3e1ae80d906c13e2e4628f2d0156217c2cf888310363e2a772cf8f164607f47728f9591ea28e47944ee5930e28b437c8ee51f270fbc2b44f8f80ba2a84197833b10aa15a41f2841a9f172d1c42f88830ece) (ReplayFast.packedGroup 6 0x15f21c2c4610c2a2cbc1c28b43014a383c4678b3f1dda215c7968c4f1ec23aea776c4610c2a2cbc7078b3f119e02943078b3b070a2d0c2fc8b4f1e0e18d43bf8f671655313e2308615165e383c59f80a50a660e145a185f910ae33843a3877f16560ffc6278eec9da7215c46488829d8b1dfc7d748d9812e0244211842f1f390e161c2885901562364461845c91b30e1446c8b3b014a1d9c5a786351f0d38265508adf1d8931163fd873a91b30e143b38097012a1fec46c4c2f94ee27f246cc8d5108d117640688b8870b1d9c1c2885919c10e1642c80a50ade1184055809701222a8402e88d910a60e1436d86d1167e2754617860f0c2a107c22e8c45110a3fe475d84951cb23f5c2e24c4588c2185459780930122224c43f812d1e722c6a617c8d90da22cfc70480a4946329dc51848d990b202942b784610bf2183c30a8b3b11b2233c65f8885169e18d47b6885491b31d847048b3e814b02ac0398adf166623645a5885b1f8216b40528599185e391c42a4c2f966602ac46c8b4b08c202947e08c450156118459988d91696216c0528599070a2d0c42986bb01ca3f042d48b2b0b5a2c6c30a8b2f15422b7c2fc8c2f0da602b40538b3f0bee3abc3a587a91f4e329c0f78fed1646030c1a58ed30ab13fb646c8b4b1f82025c04a83450686224c4408848988b216c2cc85ad00e62b7c03b805d1fe50e1603b805d19221b647f840a5966623645a58fc10b52216c56f8077014a0fa47fd40a591b22d2c2308b3310b602ac5508adf10aa40042fb8feb07020e146228fed089a2d0c05287c7186102965a78b3308c218545978b470fce02944535001966623645a5885b1f8216a456f807707ce3fee7fd84529f8323645a584611666216c055807500e62a8456f858f2002230c45e83b71f8221541c0900318893f0646c8b4b2002230c599885b015601dc56f8fbd0b1e220c39783e91f8124be53b892ea0032d3c46c8b4b119e40027fbcff71519400e1f385f6a00302ac59988d91696216c2c9858f110e220c7fd8747084603940398adf168640040818359163e08b41a5899914c228fc7ed8728a0032b7c03b80171f831dfc2294f918d7a1d347c849d794ee275a685c59d1a153e5e36287e71e51264e4cb834a91b32ccc46c8b4f08c201d40398615165e3e5c427885110c22d0c4358a7314ea29c45418a77150e26845328a8b13260efc7468b470f8e4004449834b08c22b6c0438a9d114e1f943f887b10f6617ac1408389164e0dc44548349032a028438e8c6d0a6e21327cbcb3301563f047cb8598a0032d0c5a78f071fba1d1c7ffcd1310cd26764dd899c9f8323647fd8b4f1f823ff63f28cf89f832d0c21184611f021d1c4338a7914ea298453b8a3f15163f0444787d71fba37ac59f4fc18e8e2d0c211807500b62a8456f80771d1a2d1c7e086bb0dbe1c9c2298f8b845a3e2a7e0c8550f621ecc25b81e91f813fee23080ab00ea016c5508adf00ee01742268ff910aa31147f585f709761f1c3fd87b303d20a927fcc72d0e6a3e027fbcc6f0e412366055885f118a34cc69e8fbd16861f9446c886714f229c45308a87147e264c39084231feb3e6c2cc4ff382063fc600b80ad1e013a663a4874f167e2cac2ce8e989fdf1ebc1c74fed8156320a7f5c07300b23ece05881569ccf218400b844d020616626b3caa115be3b1442a46a7837e1a3a230c0ab012e024c02c805d08c21a9c73986269a17218460a46a78d4e2cfc6b38b4b0c3a2cec2308b3701562a8402e8d0b1a7a2d3c733862f166621842c7844d088e106c2b48933016a38bc43387e514e629d47c08a8314ee1dac4c48fb3163e2c6c06c8b231fd307f41944e679ace2d2c30e8b3b0156342c69e8b4f166e18ac7338f358e8e3e2269ec8c51a79399e6b38b4b0c3a2cec59b862b0a76342c3538b3f08c2025c0488f81197e1f945a788a5151629dc5048a750af2219c21187551e69342e6b38b4b0c3a2cec3538b3f08c22cdc5a187490d7a399c7c087e51a162ccc29d862b1f5e2cac7f3c42f1f9315e43908c6f14153ebe04b809115be01dc24c849b080e115a685ce671f021f946b38b4b16861a9c59f86bd0e9211840558faf1f7e108c6854faf9ace2d2c5a186a7167e1d2430e8b3b1f922cda733cd6716962d0c3538b3f0d7a1d2430e8b3b166e3ebc7338fe51666217c7e44fe58a7630327efca8314ca21327d7cd6716961a9c59f87490c3a2cec59b88c51f91399e6b38b4b16861a9c59f87490c3a2cec59b80ab1cce3f7c5a788b90fca3eba7f1c453002e00641f48fe1863e21527d7cd6716961a9c59f86bd0e92187459d8461166e02ac04b8093012217e44338a7914c228fc39084230b1e2ccc2178faf16562c6c2498561026d3f7e3178fdd1c5f38bc4524fdd812e02543f287e7108a1f1c5a34e679ace2d2c3538b3f0e92187459d8b37015601d40398fc7169e22f445c8e6710363cbc44c4e679ace2d2c3538b3f0e92118459b80ab06ba1e0c4348b2b14e22a1c73389931ddf3e6c2c94d678d4e2cfc23080ab119e3bbc5a78857117a220c45c88030f02206c5a18b1f11320e447988b2303fa08b46b383249ddf187459d8b370c5e228c46786a7167e11847ed8d6f16861af44528a8b14ee28f47778f07812e025403a80771f023c1c4244eef8e8e1e047774d6f90b235ba7edc097012a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ef43318f691aae28ce7c38a329ed33934757c029005a15a2519cfed1fe207f437b8a3314c227fc1c98d9b97362e645cf8d7b8a6a317a6abcba307263da2504c85b0b5236da4c8cff3101620243fe8a2f1192216c2b789911412198c30c88bd1c1a02140d281a90bee1664625c3e7097528264c888950312282442d88c9145e3fcc404880b0ffa200c1c88d7b00d201841698d5700262c2c58786c518962c1c3b98c091106156c71e4c4b989635b26abc85b010a19b445e81a91aae327c3134d6d90b600ec01f8af31ada2b9a6bdc99103120c841d84c1f83fa0ffc6934c098ee61c524c8c85b119228bc7f9856f18720b5c3eb87dd1036220c2d685a51322198c45e85f1034a05ec6044a0990b623245178ff310120c842b78781110a220c1ac85a90b4a3abc80182d7112a1f5c1d8817b1b3626464328a090ffa200c1c88991183e2fcc5ef8b6117ea030c3628ca11af60c9a60fc80307220ffc60f8be117d62d8c29a85fb018634842a85003912e21240c49001859e0ec2757c81f1d5d3fce51788c910b63ef445d86590cd619b47f988830b520edc1778ffb9082211c7fcc7dd0a613fce4648a2f10b622ec7de866b0cda196433187470ece1dcc3bf87811e623fca6b6cf511ada2bda7f9c391076e0bbc42287bb112a1f1c62b8fd71ed33fc45f98bf5178a2f7c5bc822d0d8a3da46504ff19f0e3fb47c08bc71ea22eda7f6cf8716de2dd47e68b709faf167c2b34fcd87fe328437a8c6314d13cc64178eaf8a62138444b4a2f9192216c2b7805900b602947078f2d1872226c59f83911fae28bc45d83b10ade0294798889a945f1eec5a386bf1192216c401881b1686221444185ad0b523abc3788b1b16561d2c37d8a2f14662a0c5308963131a0c9459183551f993f5e464856f014a226c1c88c390f76383c59f8f2d168e1afc42d83a716463f5c40d88830b3e16b475786f1165e2c6c37d80c3146e34fc1934fd79c1e2cfc04b809511923dfc4238b430e8e1e047c08b1e9f3b0214642866d1179307e4628c391036220c41087bb10061ff47c3839113221d2c1ff8f510dea28b45198a8714c226341938325018607bc5718aa516a2013c13c82231d41264661c839110162ad47118af316ae3084061817b064e307c4c88bb1137614d42fd8a030aa53e060fe8f391f0528265048fa7118a3e7461c8c570fba200c40588090ace15ac0168c2107563e042cf8fd71fc72c4c0424f81805a0c847c08bd89faf01e42ce866d1bee22f47e0c1a90b313e9e42b885f17b13e764018321101620245df8bcb15ee2ae442f8085187219b440d8c21117a220c1d581a90b523c1e7f185989ddb005c00c8fe09413200c3fe8a091f0e202c40487e51dda2f2457b8ab9165a2bd455b8bc7010a30e40c587bb1842057c1d5817b1736307c5e0853b1e0d3bb640187fd1dda3e1e35e86bf17f53db60bd85f49ddb30e462b8eed0ad53d964268f651e1d3c1e4268a6914ca29845418a4d140e1e743cf8ccf093e0a1c7ce4eed8fca200c3fe880918723c1c62b88210fba206c3dd88c507de00b461083ab1f0e3bb47b685669f3b0a2c61b490b94fe242a7b6c02d07de0c844268a6914c228cc37a86fb0e9a07bc7ce8bbb0836215c7b64f9d8b6a16dc2448b7f06be09fa7c3c02d06422ff442b88831f0316d420d8f6d802e00641f28fe09e73345c1924f0798ae1f743dd853b0ad60fbc0168c211c36159c0bd85f51c062f84776c42f0e9634e270dc3e30975380e5f285b5176134e63908e030de9315e014818518412826462880b0ffa200c5fb8b0715922fcc5fa8bc510ae1b1461c881b1842220c0bd859f0b6a16c45e98bb517d210bc5048a750a762f7c60fcc570be129d64268f650af12826314862b0be22f7a4c4cac9183e2e3a46bcc391136235c4c489fb184227f6014802d0ad527ee0c283af0ace167c5ca4989957a307c5c448d7970e2ae460f4283870a2d2c59f80a508c202ac04b80910bf2183c30a8b3b165e14cc1418b4311ae1d1c3aa8b2b1a7a3e045a787e50c6a22945458a7713fa282469c855091af0e145a584610c1e2d0c0528615165e14cc2b78097012217e451c88d707de0ffc2e38b2b0ed2126a480cd3d169d235e5a180a508c218545978533070a183c59d8b4b0bf2219c51c8a7314ea29c41f7840107fe0fe45418a77150e27ec4c48a25140a154c480863511ae2d3a480cb2b02162d0c56d80970122021c54e85790af61a143448423013613c40b4849508761dc44e58b1f1502240448c8057018e313e0fc894b873a0c9246bc0ab1a790a0e05284610c2a2cbc299838516962cfc56d8087153a17e43a486bd05063ae451c8a7914e20fe45308a87189d0a0e1c28b4b167e1d2470d80a50846118430a83850ade183c2fc8b4b16763bb42e185c7167e1af43a48b2f0a66025c04a80911d7228e45398a7907de10045418a61092a28bc4fd8a3f0aa60a0c5a788c51e5a1e0c3788b1f0dee1eec42287e51e510a0e5a58b3f1d7229d453b8a2514e62a0c4a58435086e042c31a857b0d0a1a2404d81b7037a116435e8adb010e2a743c18523163e27ac4f68a7f1502235c48589011232001c0388057018e089c0fb828303b1349e2a88d270df13bb659f8b2f0d7a1d242998adb010e2a7475c8a3914f229c41f783f914c22a1c46c8c4f947e281466e872718ea) (ReplayFast.packedGroup 6 0xb470c4e478076391a673c86119cd115e01f845688a300fc2284455807e1152229c03f08a51076016841c80a300e40284531812e14c206ec02901b9037e01480de81c300a40704313812a0c4a0e2c0930389013601c804c8393024c0e4404f8072013a64ac03f1929040e01d8102820f00ec083410580760412121c03d048508fe01e823e821300ec0844419805a1062071c02901c508860158220838f024c0e34241807a0902122c03d0489107e016841e883700b420d4421805a108210fc02b043d086e015821a843b00ac10e42198056086270dc4d91c35393e0168e4ea09706fc1e34cd3896a17ba532ca8314ca334a824cc211131411e3e38898a08b145c2848846a08721042858848949b2984526504194fa21aa6a9c8611aa537664308dd8931729dc4c5503f90c22152524ca83149140f642b88baa0771f3c3d884d90e1940e60d38388a06f0a6c1c3490b921601c281ac2cb054d40ce2728712a063217c32c88bc91eb10bc47a502f85ce0d22816c63b115140ae7e68714920f015c50e8906a05314ec2bc502790961bd2812c0ef069a3dac2bf4ffb9ff6163a46dc8db000d37466e88386a0470b7c1a4502185420e1a80fc391203b02d4193501b93da271654089c4a0331e142e0888ca02f077410f50158bf21a22809c0ef16b140461638386a01f08c43648722a0171f9c452500785460e1a7fdc62911493fce3c288889fdb0e447e6c1ef06493e7642d88889ed310fc2c74f318ef62212797c53b17813c1e54588a49d53104c3864ea1871e0e1c0bd8c429caf1eec3d94df38fb637ca72ac89f105a226a4e4ca7f139138fe30a889b1b6317c42f782d702f6322c03543bb8bf21854344862b17150ee61dd807f077128160df8f0f078e36c45024e0d8e9e10bc4338f450afd35b632488a8947b3aa451e4d5788a2141c28a88429a771894311806a9a3f187c71f4ca18bf632663178dce990b18cc34684f10af131ce03380690761312e3a488691a121c9a517cc99140300b438849918d7a395a46bc8c9145e28247ce89911402235c03c807b15322bac6258f2f188239343dd87c70fae3f345834c4b9f3a235c585899115d6216c4648a3f15ce08b45048af30ea622ec3f287fd161e1b146394a3f8f023c2246bc85b201628bc4648d3b10b6402c4648a09145e312c40582ef1f7a19647fd878118960bbc40588c9145e3ef432c885b201628247fd8f31108a1f1c3dd87470c520b6c6428a0113223e7468f8f8711ae2b345c88be1176e30841d7889b1c9a17e45e383ff13f714d472a48d7919228bc504885b20163e744c88a01190a312c16d880b05de3ef431486591ff6347c798884510ca235c3e387bb1552355c6108e4d031227ea46bc22d1f3a312c177880b119228bc7de865910b6402c5048ffb1e6221143e38f870f761d1c314807f14022644432856f06923a844ca8999150e2a0c5308a2d1442299451f87271942235c44a8dbf157235b26dfc59f1ed135b63dd8c210312108c3a38a0910b6226c72685f9030e2e1c5d68bc31ac61bf40f78347068a22041ab8e470b29358e22d86849943328437a83ff1761347e3a387731e622b245ef8ac7160a2cf45f98ba316f22114610822d0f8e26240af834917ea226c726899513321b142fc8bc51506298429a89a1142628fc2ef8e530bba1c8c09f836909f6127c1ca8c36989728bc42d900b1896021264fc2090e1d312e464885b0cda22e43f281a9193e37ec517900b190a28047ce8a091e0e164c2cc85ad084637dc22983e910aa35b46208333065e302444287470f02312c44b85f91f0e347c5198b7516e21c846b18ca09a3f2f1c5f08bb716c62dec29a83ff0086154468f846e9adb1f943dd87d7103622141aa8c4b1f0e33446ab8a33178e2edc5b183ff00861bd46df846e9aaf33447f64c4b97e62ed45fa8b790d8a1d4c519c22d11de1c82500c85b201628bc464856f0cc622f445c8dfb1c1a202c04281a5035217c42fb85990c32312a4c8cf9d10b6402c4648a09145e15bc19089910cc622f445c8e0d190a202c803808493230c847ce88c91412216c6b68a33140200440098a99160e1dcc3eb88851106225c620859f0b4a062471e89910752189c60484e1043209b44244a0190b6402c51788c91a763e746b68a3310b6402c4648a09145e32146ab89910b3e16b444d8c410bf21f5c5f98bdf17ea2f145b085350d8a030c50085529f3b216c8058a2f1192200c69e8d6f0ece22ec33685810e86374e01e8dd29adb216c8058a2f11921f1c3fe8c4111763fcc1ba8c850f6a004c7214a3390b6402c4648a09145e3e1c519859f11063da46ab87470f020e448068d6d1f3928ce7c3885b201623245048a2f14661eec44b8c410bf226448068f9d15e62bfc57b83ff201314d42a88a01940232845148a6a9467216c80588c9141228bc5199009201b202c1d988baa0133f347ce4a3390b6402c4648a09145e355c4c88a330b4a226c620878109d214c48029008a01719ac63e50099f9a0c84042866d117a401e0d48f069f9b3e1c5858af315fe2bdc3a58fcca00b0c3c40588469467355c2cf88c91412264462087c70f76226c2fc885b1466200c69e87671176160439d87430dba3fc601e82f9047d28ce6688a329aaf2324504899118821f5c3e387bb113617e4517885b1ade220c3a387811036)) (q (ReplayFast.packedGroup 6 0x42a427b90ad8806270c4e48c330d9210ea855c97b151e22a2854c57908b61a146c78a20a14f249448750a5951222a2851c8a921433f7c544509f99160fb427384e5112d426e59c8ac3160234746e48fdf0d821b0c84d509d8f76225a84dc329064a031405e83910732237c44d89030bf24222839c5350bf642545038a230af215ec342888b011e13c401b81fd0a6a426c36086c3212227e450189bb1a7e177c2ee8325027a05042619072a1231b0c36086bd006e154477e83ff017a424284dc5352133213484bcd3f150142566e48a80a12700dc27b90918876001c4e8508f95f22cc455d908d9a3a37247ef8329064a1b0436180c5017a0e646198e7d21171814844c4010aa1421e253908591be278270ac75703fa21ac70a8a3914e629c453d840107f234746e48fdf1b4e3e8c77e83250d8615e434280c5017a0e6401b808f1855420e5c69081971618ac5c4507f97862f043158bbea0fb1af435f90770c5641ee5f5880d17d941de5eb880d17a941d683a907716fe2fdc5d49071172941e63ab8f88a0ef41d48358d90a0eb41ac6028bf917e22b5c58a8b4d17022eac5ed905f179a2f9c5cb81fd0a76219c2fd8a73147234746e489bf1fbe10041fc8553064a177c361809d02c641ce1cc8c2aa0e32a04837cd71115141b649c8c0e95030e4c540506ba0d641b45ee863f17a141b63178635179d41ae5f88bdb0c562f9a834c2950f69419e2b483e10b294196284851309313a861518ea0a0c7120424388428aff03bc2bf506180ee01cc33a505f97f21d5c5c0505d9be601ac20b8712a0b70bdc17d81ec847b08f43a250598546306c3d9505798361ec282ac0830a1e29fe3dc8a7f0549414e3ab8fa4a0a301e403e8670a02f00fc01d85949b031b146c04f81834e055a7b0c9d5167d3d665148a0d1c771afc37a4a018056280258bc36917492c4e5fc8b811eb22ffa587c07f0ced2c2e0158029068519ce370831710a919be33980810cdd2c1e03e80790ced2c0e411882d0f612bfe0d5810895f71b6c39d404f8122013a57bc6bf044a07cc146834d03b22662579c5670ac6036c70d8aef82ae17d2575c00900160c7a573c0ef16b92b8e2b481870ac52a5600a831915292b7e033815695bb00ac0148346953300fc01e874494ef077453b4a9581a62a1e1a1834105a6086a541c76d11112a060fe832494ff1ec416587b894ef0b1c10c4a6f83f63292536c8571ec129ae3a68f8094d31b6c71d4a67870a3a9a00dcabd0035298655c8a6094b72b1452d4a5395aa294a515cad9145528a65688a28943b2ad450e4a17955a285a509caa5142528465668a10941b2b2450649f7955227da4facab113e927c656089f0810b2a8404249e9954227a24f3ca9f13cd00e60138038805f2a5c01749af803a26ba028c02b202d013e0138050809b009c0264049804e013a018c089006101160448044808f022402440318062011a022c031008901260188048810b2a64042401380260212008c0110109003e007808480372bec00d4a6195ee006a52dcb030035294e589801a94572c5c00d4a29961e006a50ecaf30035285e575801a94272b8c00d4a119616006a506cb07003527de573801a93eb2bbc00d49f195fe006a4f4cadf0035279e56e801a80f701ec00d407980f2006a01fc03f003500f601e801a807300e400d402f805e006a4d7ca95003501f603e801a807700ec00d4057935e015a003c9af000d247e4d7891e80e3287403848e5943a2392494ca1d1251241652d890491cf296c47348e194b623824f2ca5b13e1273e52d89ce9307296c4c148fd94b623f246fca6f11bd255e5378956924b29bc492491b94de246a47dca6f11f5277e5408a5293832a044ef496b950225aa4aaca8112a92466540891892e729fc4b9496994fe25a24acca7f12b1248653f892092ef29dc4bb494f94ee253a488ca7712210f7e54183de937f2a0c50949a1950626824a0ca87128126ee5438a10858726ec1614909937624224d4c9bb135124d64dd89348a0728a42814951945225424a6ca29129926f65148a1692f728a450644d594c2135249fca61127d076653081d8909b29b4426497994d621324bbca67109925d6534884c8d9f28ac367454593ee15124b9c9f50a89140e4f4850289ab279426a495193ce13521efc9bd07bd253e4df83de929b27041ef42e992f60ba24a0c97905d10b0e4bb82c2927f25d4161491392e60b0a0ecc94f03b124464a681d8921325440ec4199928206620bac93f02e901c64898070920b244403840579212015a481c90300ad239e4828056800f239c00348e591ca001a470c8e1000d237e46f80069ea31d647a84d398d7a34e24c8c74b132138ee0098e3a98eb00cc63a4c6d806a31b2827c86b17dd355e01f8d569def02c477b4e678026399a625c6bd189540ee369903a93131f5c4c44ec58b6a3b12395c6c50e5540661ac90189ae721746b94d8d862a36327c1c74d1f0541364628d329c8b1b7472240f9806603e2185c08d0615070604581c08193008406440cb8042032a100c0230401080e0118202846b00d411a4439806e10e221ec037087910ee01b843a880700942014047803e011a022c01f0089149604785248a47023c2914049803e0122063c021018d405e16390169ff3025c7fc4df7807e37da796c8c51e5938f60168e3c9c33) (ReplayFast.packedGroup 6 0x436e362875f17fd433e83590cf21af36445ec50cfa0d6433c6c88b7ea19f41ac86788a9151636bc82790d7218143663eb870ca1af2a2c6d7886b152223cc85289a11b92151c5698b110726412c193836b06d20c941e2813d0282073c0fc83070192245c4b48c330d960a4286ac75f0e75433e8528fdf0a7643266c88be4a153141c29843bba0d60eec5bc8b8f17f2366e454843b95162a444c5899711e60e4c4ec8324877719bc1b1843b1b3641ac854906b21922e5c5b58b8d172a2e2c3ab853b07763032864d0c920d6433c6028b8121a7350c54050cfa0e22dfc866c86b1c27384c53850c9a0d62fc485ad07116ed366e8358d9b21532f6c5b990711711366e6cd90a917cd41ee06488e112391db642c876c9b3741ec6cd50af83f60e541848287216942665408b80a0f714ec83d8b97077642846f143bb96422ba45918aab155a14ec36086c30d7e2e4c6f18a89151e26fc7d190750bf20eec69d85dd0d0a177c0de82ad098642160a08c2aa0f714ec83d8b8121462b9455385470d821b0c1c98de315162a24548898b134223cc1b5904b20fb04f40a08c33122e0324193507ba0fa14ec84c81fd0a76219435d86bf20f618941c2908511522b646018d3b1502306c4c3889913760b242ee849d0f6d421635f86c30d821af429d8a8b151228c470289bf0af215ec2ef85dd006e222c0a09085215d41f629d907d213142ee48d8902a1631d9c442509b89a639f2841ca5d0fe91db63b68882a0ff023c045868ca0fb17e483dc6bf20e2300c83ac7c7112d366e5f88b7720e22e32253c76717d510ee83a843b17422e6c5578b6d17462e0c5cf8b9d0bf614d431584a717521d5c4358a3914e629c41ff83f91a3a369c2a980bd13cb26fc85d85dc894f324c2538b9b173e14d47ef8c93094e2e7c5d08b9d0c562e6c29a85fb140e288c2bc857b0d0a1a242788b9b173e14d45d085fb1dd225e44fc89bd1b3615442ef8459080242dc49e89e50a45129e35e86bf174a20345d3443b887641fc847907d2106129c5ee8bcf0a664312253c535094e18ac5ec8b7315762cc457c907aa11f2fa45e9862b17bd41f642b908321362dcc5e78bd1192607f429a85fb20fa423c774899513f2433284dc533213618ac8648b74a137426c5bb49c3966e004c007801113e110ee21d89c3178a2fdc5638b0517d22e3c5e98bdf20ef14cc2fd886b14e629c453d8d1d1fbe369c70acfa30af22a1685686849387270c5e08bbf179614ec4358a731fbe1af483b8a85178d270e4e18bd916e62aec5988af9179e2e245e881fd0a6a38524e1c533094e270c5b58b9517161d5c4338a7314e234746d38579216215ea4e1c5331386431655f8afd166a2dd45f2907b83fa3856435908d14e5270e2998e1516fe270c839cee919e5270e70a85fb0d7a431454289c29c2b17ec2998e1520e5270e2998bfd1c2a2dea253cbef10d629cc7ef86bd20f62a145f5443b88762f145638b79160a2fa45c78bd317be17ec29984a71a3a26fc7ef85530aa217741ee80bd098a270c2bc8da714421a1427790cea1a3100c00389c6938717ec2a884c50aa602f41ee8b05158e13dc86744a78a6617ec59e8b05158e281c51185790af61a1434484f1031e4344774897912ea27e44de85530aa2177405e83d108b6132420189c313ba242c61984a7045207c414481d8a1a317ec34284f1160a2b1c1ed90ad13f226ec2ef85dd0282130c867d0cf0d921b1484350cf9a7a2fca856c3db09e2154c2a880bd08b61324856443b88762dc45e08bbf170e14ec649909920ef1af435f8bc7101a2f2221dc85708762dcc5e78b8917a2324c0fe85350bf6423c4ca90cd13f23ba435e86bf20ed43362a9855101860ffc5ad8baf0b82220c3b690cb98ba2f5221dc53308762dd45c590c9992642cc84c50c7930e2a02861c99d069142ce35e86bf17c220345f1443b8a66215c85990c319261f948638fdf0bf614cc5038a23147615e42bd86850d1213c4775843aa18f1af435f8b91101a2e4a21dcae91556154c2a8809b021a05a41ff83f916a6031c5c285c1122e220c4e48c330e8e403c21d50c38bf614cc42b886520e6324c8628fdf12f229d44ca8a231a5a1a1427890c2a18b1af435f8b7b101a2df2861cae5154e2c7429985530aa2030c1ff83f916a22dbc2e088830eda3ec45bd50b38a662ddc5c6909b9926426483dc6bd0d7e41ea83ad06b2166426c83a50b1937e33342fd85530bba42c42a850c190d62f9285fcd870a6642fa859d06b2165426e835909b179a2f145b89071170d426e835909b17a62f6c5b98bcf17122f4445481fd0a6a423c544509ba1362f9c5ef90a996ea41c45c5509b8a66426c5638b0517d22e3c5fc85fb2151426e299909b172e2e3455588a90bf62a2c5448c2f1c0a26fc2a88efd0af215ec2ee90b187fe0fe404d90b0a137219484d88a917e241cc5c0509b8a662a2c5448c2f1c0a25dc4df8ccd0af2426c85fc5fb0bba13dc848509b96ee07f484d50bd90ae22f2859cba117362eac5578ba317062e7c5ce85fb0a6a429468e89bf1b36154477e85dd08b20fe405e90b2a17742c42bc50b991be24ea85bc18f014205840a150b58f7e24fa859d0b1215615e2858cfdf21271af43619092a15f13dc84984a70eb20ff426386fca153429468e89bf1fbe154477e85dd07ae02f426290ab0af2))) (q (q (ReplayFast.packedGroup 6 0xfbc2b48563016a17e4194898713763ba46b187210e4e1fac3c682270bc21fa470a48ed9b7a372437c88ed06510eee5fc8b8120be21a484a8a7283b303a486b83bb0c522b045f88b0115862ce45628b3b16ee2f745f78b8d08b6190c3228bed03b2342c8918bea83b32fbc59c8ac316022ecc3ad886914e629e46e481d9222a2faa560c3bb21ae44843178b8b17ca2b0459b845b17c621ac5398a711b92343c746911517c144861dd862921ae03a456c8c0515ae2c545a68b4f17022f9c5cb845b0c5a18c460191211a162ffc891c75110d229cc0ec8a78a2432e045a68b1515ae2ef43ad886b14e629e46e481d9222a2ffa88ec6cb222f15047ef41d998de1b147ef85430a82432439187eb121e237c14681f103b14326115822718210eee86b80e921922b646028bf1169e2e045f38b9708b6300c88b8bff0ea21b144348a731fbe150c2a083bb2239447e1c98326a23b1d444348a7b1f460d8c3eb8897113217e480190f78a361a121ddcc0517022ffc3a8886914f63e8c5398dc91b5e2c5456b854707263a2487b832703e22da461985a1122e0eec06485f9223706f434451198a36211288bcb810da21d7c8828bbd1e8629cc6e491158ebe4432887c5a10ac5442e0f78e88a1f71f9c71750c9a1ae432487d88a915162a444c58f6f1b5e23cc4358b7f0726442c88751138a82150c36287e70ea63604390822b044e10b470a8c3306d60e6c1cc8e7d222317f487e510f87262b545a58b7f08b630041e283250492360287ec5210d0943ee87e88a915162a444c58daf11e643ec886c6d107261f5c19281ef0e1d43ee1c98b7b21f6442e744910984aa0f12883c1ef0e2944166858ce71bb2145c0d58674a2071c4438682d5043144063eb883ea1ff138c29850fd8e8e22a45458daf0ebe43ee4348bfc87770eec2b350db873207e419250d781d2167c83bc85b1b05116e3e6845b1a76225a70ac5430a8204fc608445b8fc61b4c44c82d305921c4c3d987b7081e144472143bb8ac602d4383832707222282074c3bb01d2116a542c53315162a3c6178e051c2a25da22dc6e520d6116c5428c0517e22b5c58a8bdb179a2f9c83b8b96950b116c83590d708b641ac54290c99b222e52542d06b08b643245428d11209d2a1637288a90a762a2c5478c2f1c0a36bc4bb8fa30af221ac01b8bcb15a62a12626c86b189a29c2542c5fb150942ae36987cd0f62225c4e3c8991916433a22dd06b08b62fc45ed8bcd17ce2e5c2fd85330ee6436c60189c70d8a29d47ef8ee9084610bc5038a2313f22ef42bd86850d12154c2a8851b021a0fbc24885c116d1271e5ed8bcd0a662fc42fd8bff169a2c5456b8393127e30bc4c5855121f60c9249fc9a3142a247e729836888b741ac22d8bbf16e62aec5988af9179e2e245e885350bf61dcc86d8bd721ca2f544548a8b15122a346178977137e154c2a886cb0d9a394c2ee80c5017a0fbc619849f0f22345473e81ef07320c2449f445b8dca41ac3b990db21562e4c5c38b8d171614cc2fd88a915162a245478c2f1c0a26fc7d185530aa215e42bd85dd0bbe1a14344809b07a2127c09e845b021a100c063891f138d42ae86d906b21fa14ec8558bed21ca2fac368885911522a2c4cb8e050af2108c7128740a1fb366c5ba50fb87de07bc68a50aba1b641ac29d90ab21ca25445be50db8da61f3444b88990e1a1394867c1890c4d42ae83590ab0dca433c42c86d10a7615e421190db0e820bec11f86d103b63dd2867c53b159622a47038037178e17ec86788a8a1f3030c2fd8552a19f2a2c5478c2f12ee3e8c54240e9877603a486750ef9bc6412c83ec8f315212546454822d1eed03a6835907d17e22e045ed8be7172e14ec5a78ad90ee60e4c0748bff05d2300c3628a751dd210bc4c38bbd064e16d420a80b50ad10ba636987cd0e1e225c44c82d31a7503a629d877307262d3458a8ad70da2216444185b90b6a2da45de81bf008643bc60190f7125e262c70289770232335419285790d961b3407680e9017e07bc0fc84230856236c61987110e1e39f486d8741181e0fbc3dd85fd093e14843f28223060e0a2c4a882e8a1ef0e4c87ac9b5209543c628f8c36a1df1f34386855b112d41f6835907d16d62e345c590ef17113dde7bb8348a1df14ec6f18a8b151e2a444cb8e051f4623cc2bc857b21de43c442c90f398ba2e42878cb2115d22aac44185b90b6a2d4c5c281bf01da10ac34483cb078e17fc2fe82b9060e30da877c7610ef22e442178b84a1db1b147f3507da0d641f45ee8bd10a760e4c4548a8b131625dc19286bb03de43ae3eb87730e1d41f6835907d1b362dca83ec54720fa0e4c6f190e995162a24548898b134223cc873c32706d6412c1e38161013a06340a280c921c3246c49d507d8a8e14ec8708aa715ca0e4c6f18a8b15122a444c58e0512ee2684479857906d20dac82583db03ae41f2872c6c50fce438e7ef8a891149438629d85470726378c5458a891522262c7028977134223cc19283270af215ec1b5904b004607c404d803707b6437e09e907aa1bb145422850db8da21d8442c873aa19f0eec8678b97171a2e548668b88a19f1b9483590cf180a2b5c58a8b8117b62f9c29d886b14e629c46e48fdf1b4e1aec2bc857b07b60e4c744832703de07c404d88e51eea436c60186cf0f9a10bc38984151779) (ReplayFast.packedGroup 6 0x261c4c78ee91a5a1aec2aa855307de17e483a8bed0d8a2fac3b090d8a11b14d4194832703de0e446608bed211a154c4fc8ee90d761b145f587611ee94236193839b0c8a190c30085d116722b0c5808329064e07e41c888dd1982303c5f6828b0fde0dc4453907793522a42662cb771502261c4c78ee91a5a1af435f8beb17da41d42fc8e6f16be27162d68d6e86072ddc85a8be9138a2d7c06188a9151630bc4c585530bf20c0a4e2c85b0b5a220c3b0895117d50c0e1938391198906ee0ec80e903762b5c58a8b4d17022f345f385350bf60c0c602886b14e634746e48fdf0aa21aec4e28bf91d120fbc0f78d198fae1c4a4e2c1fd21190c0e5e685fb0a6a2e045a68b1515ae216c4e28bf91e422da406183031cde34640f789f9140618a477489350d7641dc2d48bbd0086045c07287730e2228bc1f085989a3317ec29a83031cde07c40fc89f91a3a26ec7748a230bbe1774342813d02820f742618c2a938b216c0fe830316d216b44418a81130e3ba435e8b3683770764074909703763644317863b0c722f0455f8afd166a27145ef886b14e629c468e8dc91a1e44a4607890f1a323f7c86d8d830aa2154c1eb80bd11be07447444d838c0e181446e4d1997822bf455f85370a72237c0f88e88938b21ac5398dc91b7a21940fe8757218a24c6194854d9096153437c41bb8ade10ec454862f0c7618e45e08abf15fa2cd45f2885b1a322f7c8948c0f121e242c4e289cd1e422d7406181bb12620c0c73781f913f227fc5018ee91c5234fc193839b1cfa360c2d48bb100860fec290847308da1d4c1ed843c9263030c33f86070c0a39f41cc81f9065a261c4c78ee91a5a36ec2aa8cd507ae100a0ddc6390c7618bc314884b0a6e14e449881ba9e43216c2d68d8283772bf455f88db03e224e459a80c306523c844c3898f0b5233bc6968dbb1762156466a83fb037623740a2839906d544a645387e50fde42ac5f14f2190b62cd457e8abf1106164c2c787470ef21d84072842317622f8402190c90e4e045c49a8a429263212c42d8b3515fa2afc314867d0cfe152c30386050a9234944988b5d0b5a220c2c787470ec2108c6588be0926324c419485a9131e2ec46dd8cd49a4b07c40fc8eca9263216c44185930b1e1de4072842317620454021846d1c5224c268cc62f166a2bf455f86390c7634644538a810726261c6118cef1dd20d2c817836b0d821b0c60780a111b5346642d862f0c5234646928b5d0b5a3c842c951279aca2a02692c1fd01860ca44c78d2d0ab20ffc5048bb09a33212c0fe885b0cfe152c2a48d2516ba16b444187471a3134960fe885b065226344c78c631b761be466a87471ad62ec23c8c3ff185e1542181c0c31a4a39ba161c3dd151226fc5488e530d9a127c250879111b630cc73e8c0f073207e418182c2a24b262c54051238a6e14e461950fd8c0a43f262fc5350bf6317a890ccf71ac1425e5ba8b710bf614d43178ae5154e15bc1c988a915162a24548899712ee26844df88f306d60da42ee904b028204fc0eb83dd11b6129e49183bb81f20d2a0ecc0e903b20eec5bb8bdd17d22e3425390d317dd129e5bb8bf1212e129c5f68a81072641c44c38cef1a1e0dac1b488a70bae0a043f287c71dd21aec3d944a78e8e167c5bb81fd0d7e23b454484a692e703946dc44a797e2229c3f384a68777076407483bb12e62dac5c78b8b0c5e22a454589972242167c6cd5121a0f22e5288ad11d1fbe444e2a188de9b370d241168d6f172125ce1dd81d901d225cc6cd90d317be18bc1c988a915162a444c58daf11e60c94884d10910d144163e0805714ad366e8828bdf0c5e366a882d0710c5218bc5f28db91e4303947908a80a1af0f4421e497392e60eec0ec854716f22dd4317839311522a2c5448a911316265c4d088f306d60da4825813d02820e4c1e28325064e0adc81181f701924196148896f123925ce1dd81d901d225cc5bc8b1f16ea435c3a3909716fe1d543a48b6f16f616746858ce7220a06ac36d86dd0cea41944fb50d78c5e3f1c5bf859f21ae35bc5bd50d790b6167c35f87e7114a2a2c4cb8f6f0e42108c6dfcf9b0b2925ce1dd81d901d225cc6df86290c5e2f7c5f286bf03fa167c42d90970b1e1d1c21188ed14763b9c6b78be0a12f167c42d88829b7f25cc8388dbe9e8f2d045848c369b7f2f7c5fb859f10b622a44418a8b15122a3c7b789a11f4636fc3bf8bb49b7f36fc6b78bf29b7f2cf45828ac7222643924b9c5470ade36fc3178bdf157e2cd435f81fd0eae21a45398dbd1b923f7c37b86f9064a0ca404f87bd0f7e0f541cd89731cf936fe6df859d1f121d1c3ab87511e8e2fcc6858ce7220a06ac36d86dd0cea2834832d06501fa013284ac1fd11d936fe7c4875715831d6c5da43bb83b203a45fc8b8117ce2e5c1dd86291502263469f8c6f14fa36fc602859f10b6163c2118ac09b7f417c4344ac191061d1c6b78b1287772e5c5c08b4f162a2b5c5fc8363077630142cf8ac115020e4c4c68987131e318c6378fa31ade28245ff8bbd0b3e216c441874703fa1af45358ee90df21eec2688dbf0a86150444b8189076217e41568d630f821c9c528822718652b062cf885b11062b043bf8bbc9583167c42d888315822cde3b38bfe9583220c3a38b4d162a2b5c5609097146d2b060fe86bf11da28ec51186f70df2)) (q (ReplayFast.packedGroup 6 0x243c6078e7d1b060fdc89b88dea2bb21ac5398dc9225a268444c8897072217e41b58369121a44de29c80bd1cbd0fde29b83f70aa13cce6d789a288770e4c8a385cd08763ccc89a88a7226e18d431c863b22be0c9469f8a7d22b9457e2e6843b1e6644dc31d86390c6a44d44538393228e27648aec86b22b72c445a4915b130e308c677834b214e02841b5515ba25a0c9c05e915a93b329c453e8c2311e627628adcb111692429c8ad8994a14f0d2c81790a701f1456e4d0836b121a0da28a6c5510d760fbc38951378b9a44d445448e391c61a1289aca8b1316436c8968ceb152223cc54489a11b5e0e4c89d83c506d60da41928327060e09540e780bd10ce0514588893b127a237c4b7913f05213cce2e68b1d15ca2dfc1c9913710d6229c4548a730c7618e46e489a1225a0c9c1b58369017a243271fce0f167d2716799812c887744d471f843b06c6456c8ae86290c6a457c8a689a3136a271444d9163872245861b581390be1271689787bb0c360e4c8258a6b18422af455289c51599457e1b187e51132225c1c88c730c360c941d88987059e33bc1b58139108221143bf85310a0a17da8aed13508764534741514f87fe1bf221dc43b03fa0d8c454862922b644bc8a7515b80b2016c1c283b1113544be8a4912f1b61453e1b18899112e31cc30d83b111320b3c44b861b070a0e4431a862903fa1f941b1915b1b9226cc825914ea2b7226416788970c360e141c881fd0fca0d8c19380c3229f45648a74cb3828a32cc14851598ee621028a7c06117a645145b04e3f9c7e453c45351578ee62b228aac6bf17ad454e1ff8558a2a31de4441514f951645364c58e889c7f229c89a914d0c7218ec545898b225a07f42e6914f152223cc1c983c7011638fc3eb8b04a29f2a2c4c5912d151226840fc81f103fa17341b18899112e0e441c2861b064e0dac1b483b1017a0514030893d127225bc54888f315163dbc0f783c7078a022c183824904aa303c1488d81160a2c2436887611935453689a843b1149452e2e0876ca2931f5c564513f8a6e1b2c4bb5135963e2aa489f86290c6a2dcc6d88a9b0c3618641b191350fca0e4c8a28b51228f030c8258dcd064d451642d85ad0b26163c07f80fd02ae17dc28683e70976405c60d91438dc2450614c87b2a26b2c7c554913f0c5236c454d82ad0c762b9458e85cd226a229a89fc8a9226f2a444798a8913422a2c4c5839315ca2c742e68325227644dc89a513d8a6615ea89dc393227306dc1e3513787320ac41b451359516262c8968a9111e62a244d083931c7e0f141b5832700de44ce04e8145127a260c185511b8c0e446a898c53312ed44be30d8c20a25b0e6c836c0c5064d38fe54888f315122684545898b07260dac1b48327078a02740a282dd20d91e5e07487971c7d44ae009800f007944a63cf84c70f45449636987d10e2543a62909097808611ca843c6d10ebe1c3a71fc3631c7e2b645a78b81179a301430a889b112e36c41c882d721ce2fe43e69087076138fe71f8bcb16e22bd459690970c7618e4862c86b216b29cc53e8dc9134223cc855c393216938fe85586151136225c16b839113fa0d8c86288a90c5238fc2f885ef00ba01dc5a58c0721ce15ac59f87cd1c35439e0fe8757197b32f419250d983fa1bf2862c5cd215142ae5bf8cf70c2a27f458f8dc31b611e5e3cb80e8a1532a444798a8913422a2c4c5839321cd1e5e1b18797169e06ec5e647978b9a1e5c5978ab916e22cb457a90970c5218ec31c8635177e36c430c8a9b21562f143f18393218a42a445389b51366262c4d0832706d60da404e8163121b0b9448650c587262a2c5448a911316268447990b5864e0dac1e2904b078e02740b083070192246c48750ab965e2ae484b86290c6a2efc6d88a9b0c36186489289b515163084854c85b11320e44167904b114e2d643f285ad14122114854858e9b63226c6d88896a12f17341c990e91151422660d88988f2f0d8c3cb81bb8c2a226c44b82d713fa38fc0dd87cd0fc201ac843c17b030a17d42b58f6d8a1e386a3cbc6151136225c16b836300b20ec20ecd07706d506ee30a889b112e0b5c4fe8e3f037606140358c8b0bea02a47c041bb85ae18544fe85670ad616d4273841b00d60f8c7b640e983b203a45cb8b6b171a2e2c0dd8b95210e2e3c4358b87171a2e2c2fd85350c5e29cc53889bf1a1e177445287e51fbe42ac3cb8b92a10f18bc83c41bb970e2e345c585fb0a6a06ec5c79087171a35845c55087951630bc4bb85510d760fbc3b990d89fdb0ffc5c241bb8c5e2ba455588a90bf614d45458a89151e30bc4bb89bf1f46154436086c30d7e177c2ee868508020504277908681d307640dd80e917de350c5e18bdd0a6a2fc484490971fda397e72f886a9fdb2f74322864317862ddc6628be90a6a02f47f6508d8c8a190c88e908c9fdb2ce45618b0110d629cc5388d1d1fbe343c2a886bb07de0f5c8468bed0f9a33047f68712a11b1b3446d908d181d425e6c88bf0a1132ddc86d8b3915862c045f885f90c02180c46e886b14e2422468786430c8a41d46078bed211b1fbc45350899a222fc2662c53516722b0c58081fd0eae21a45398d1d1b923f7c86d83290d821b0c06280bd186639f4181c601211103a60ec81bb17862f7429a8b7717e203a41818cc517d23c845af80c3211a) (ReplayFast.packedGroup 6 0x18d431c863b0b9a456e8e188a70726456a8e1c86b14e2308c36791c1806600d41a8511f90d6030c5398dc9223d46fe3e68712a37b2cdc8624e8187363a028ddc2810f6543165968af5218a2f2a8dcc08f01162d243478d759aea21aa8dbc86b18ee44b28dac51f085611c28d9c7f323662e443ad8d0b170946ce17087f305ce2e4412d8d0b00862e128d4c7470eae1d443ad8b8f172246a45c251b189ae14c28d7c3fb08e546b6591800f0026004450b51ab9ef22da27e9ca8b085e3f4a8d4c6d11bd9469e0c1813689f713ec1ee8c10a34b064c0508144a3471af43a686f8a34324e40a2519f9a860c9a8cec01113ed466e0088a52a33326841b550bba17603228cbc09b0a7e15ea8cac7e717f9464e28f868c822f147c60740538042007c0298116a323105438a518f931e36ec08b515183e230aa8a2c53f014215ea884c93d028943ae6a190daa09336b473e4e078f320a42195c0c50655368629c80bd0aa5366e63789749aab1af47a84d4989fe15e24dcc6471c0e37d2471c63911c510ee4859109181d03a61b180e908762e5c5b58aad164626e45c38615037636c444d8897172a18a47c48757131126e65c68b6b21d62e546aa8b8f1a9222a45458a8f1522265c7d188f313722e246cd8b53037e368434449b9a2a235244548a8b152223cc5478fa31c0a14cc2bc8c2f14622c845748aab06c626e40fd90491132225c1c885f9078e0f143428e61036e06f418384f1080230da824c7c717261afc4bb49b9a092225c3dd87c71371446635f8b92a0932c8c55685f90c361a148b68c210a362e1444c877f2005366e2d68d9a9a932c8c55686290c6a2e246d885f90c362a6c8a28b53037e41244d891191a9141265918aad078e0e4482451198fca1f7c44c8391059e0f1c4db8fa322321a3a8a2cb23155a36c454d861b0c32216c1b185ad228a164c3f288a7231b03947d451598182046a8a8c7590e9a2e145c88a091ade2e242e086351bc62d4c5458a8f152206fc4cb8fa311e61a246cf918c9aab0d8c5918aad225e2e346aa88a9151e3e8c3eb877320063c7e44b851b1e3d35565918aad225e31cc1c886290c6a2e246d88a9b112a0b3c6aa8b53037e0f1c4d88d0f114e1f948ac4d55a25e36c454d82d3112a186c42d85ad228a4544441858f0a2a1d846fb8d5508a546361e28251069144be44d88990fc62a6a875cb2115d22aac5c68b6b06c644bc3ab886714e629e45388a7d1a3a35fc6118d0f11e6229c4548de30a0218a431d8b8921d607cc0fd902f017545be0df8b528177242c6078d832302397c2a8840107f239f405d88daa1d7308c68e8dbd16422ba4555916b1216303c03888f714ba45bc8c68b53037e0f1c1cb839522ca02e42a690eaa31b2e140858eef0062218412c822d1721462e5c291898ed237628c3c3ff230228e2777c5ab1ddd44be5918aad171e21ac5388d0f114e22a43f28629225e226444b8c7315360b241678841108a1dd43af8531172214143f387b5172546160fd915d9216303c6c1915d2302397a8aec0c10172442673e83f711b543ae7748f218d861b0446d49b99eae2e4a4a1c635227910ee074836308762fc45628b3b12862f0c30a81bb1b6202bc5f7494397e22ddc59c8ac3160217341c989b912862a04193832517d2030c0f78b5f1e422f442999109114e2a2c4bb86bb21d544263b98f75209f1b443698beb143f1f9c5f649438726261c4c78dc919de343c69689b306d60da445388a9078e0f140ca82e50a020584184890b181e23a44a18e7d1272287c0e081450c96030c29f8efd099e15524dccb7707262fbc8278e8913722a2c5488daf11e644224dccb7717e22fbc1c990e717d22ce458088a711521f5c280839310d6457453e81911371413e69f8a7d209d460e6c18e6f230314dc29c88daa2ff263c6dd8d2d131a38a463180c300860ffc8b68cd50d0611ca8bcc90b181e243c46f8e7d1b060fda8b4c1e3054935764ca8a89069622a40728d5c8f2f308c6778d0f069222a4453902d044a18e48b446cf90d629cc6e486cf1d1110ee3cb843b01d145de06280bd1cfa240c619917391f6089c0188258945f295c3e0443b887628bc5b48b378726451a517cb8122f230145a68b1515ae151c2e68393166e2f6c2999173225a436c192832703de07c405e9177145e2a045fc4a2f8d760d8c3b9870f0f9a300c51786c510b22ffa517d1511dda28ba8a8c5c122a145de1c989771dd2268c4da89f922ed45ce1c98987131e37246118cef1a5a26cc1a5834906d644ec1e383c501ea08940b0830922e6051259bc85b1e4216b44418bf91502261c6118349045a2cda8bec53317b545ee7748a2d0ded45e65a68b1515ae17344358a7314fa34746e489a111e644b486d83931d120c9c0f880bd22ef45cc89d9175828a0daa8b9c93b127a237c473860507ed45c62d584470b2945be3ac8dbd194e1afc35e87f4a2db0ffc3ac85511096329a8b5c2e105ce095a8afc86b14e634748af46cf90d629c468788a90c7218ec4538a731b9244b44d08d1d03e2008c8b589a11a3a07e40f881fd004618146c18d25120e303c7ef87ef0fe60b9436783d706d20c8c2aa515d8b9a45728b5d13722d214dc2a883d71fbd45a647088df127a243c0a2916385ca0dc244ed1631139459e09c836aa2cb242c6078e7d1b0610042ac515f9216))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192e48a864aa4231afc7a8520f9a461552906c0bd1e41482e0fe8258a40b024c04b80a50d691ae61fd846a815702ac902456d805200b455c861d0ad902ae049809701561ae2904c61d0acd481e35f8ee8a40b024c04b86b6a407242c47b8030a403183c32786b286570e6c19551c78da2471a8d4c0c30aa930562d18c14a2b710bc879c721109615e2650d139181d1e5e3ba86d31bd903a607488cf0f2d301e2fc8f0a93b306fc1e5479793b22e5c5908ae915562e345b58b95180e2e1c3cb875b10ce29cc5388a7b14fa26846118d0f1f4623cc7c48da3114e378c31d8ca11ddf0d2c8538539013602848ad8e5e994306fc82583cb072e0e541838c0f1b062374290868e8f2f27645c28b95171a2dac5cb886b14e2308c687879716a622a46f1862917123bbc43090f28f2f27645ca8b8d180e2e1c4358a7d11e629c46878a731a3a2e5c5908ae915562dac65081bf209622a46d183cb072e0e5431d830722ba000c0028796a2831b241138722980f27645ca8b6b2352301c5c78757171a219c53e88f314f636ec5388d0f14f235fc22c8b971f12368c4538de30c5218bc31d8b89171618542f7914116a616848ffc56323f70f8c8d9c4d9083545062a38b2115d2010c0df904b2366046c08c8397181e026c48c80ca980f27645ca8b6b23522e3c3ab8b8513b22e5c5c683631f1221a4314862f0c6a29c45c58b891846343c30a85f10bde342c2ce88a723d20f8c26c8b9123c61f9460387e7216a033c3ef8b931dde285c4279140a35327645ca8b9716d603a48d48b850eb621ac53989a1172e2e347c486290c5e2e2c30a85f123f604e48fec39106d547e685a856aa3532e545c691f90c2a223c5c591a91f8d47e65ca8b8d19ee47e28fdc7d7113d47e620a91e923ef378c5c449d981d2233c4ec51f5837e0322819c6d320661b4c389870f10461dd48f9cc0b083127660378b81180a0e4c4358a731b92276474451f1884e47828f7c1bd02e21a228f6c41523d147ae05a856aa3d316742b151e7813603e2634c1ef18d147962d08566a3c718542b347798e1e1c4c3bc84189fef1fc42168ff71be9478629e8578a3a704cc09a817f038d44d629d8fde9f3b16b47ce510d8a6615e2541c5c1150542ae4dd8a20a1531af44bb406f80de233c074506587220c9a662c50d09751b3e8e985ee8ba31f1438643f192360322037c3f11516262c6d7806f16ee2fbc43487470eae1d445f4910d17d50b0e53b87b680df01bc07483f119ee2f2c5a48b1115a62dfc54489bf1516262c89685d10d9e2f9429a85fb1fbe17742ef86bb093a050409f82c320e230045fb87cd0f6e1ec453b88230e1d17461f8806f19ee2f2c5bf85cd226901be1f8854700de18bc854406f87e217446628b7f17ca476c8f08bfd16922c442a38a9111e62a244d08a8b1ede262c86d8393227642ac1b58369078a0c94193806f027a05040f88255049203246c09064a3c32dfc545898b072641c41928bf703de3dd63af86d11ee9475e2ff91d6a3bf300435f8bf6a3b72a444798e818726412a662ccf707e117462e6854721520fc62e88cc516ee2fbc454862907e22d7c8ed906b0b423a044308d0b0b262ecc072875b1d8d476e31486150be204e44358a7321d726848e143f18c522fbc8ed8bdd20d6190c32288a707e23a068b18bea87e32fbc59c8ac3160221846858bb30eb6010c43590eb14e629e45388dc91c52308c740902f06960d2460780e501ce089446e859911b6108c1f8846ea3bb0a041b451db82162fbc30a85f1216a159c2b583ef10d629cc53c8a711b7a38a461191db17d210545d985c90eb6010c237842306960d24072822d0b3221845f551dba1ce1d5c86c91d987223b428ebc13d0bbd331666288a89c57088c71551d5834e02ca8e9c1a70be947464828948a39f1a342658688a39b12743d850b582f202a406e4cc58ba20d8c314862f216a2dfc5f286150be204e466283932397412c1b591c9934226ca662c62f17ca18d45ec862916ce168466289871b92308c6ae834910c208b45fe50b590d629cc4d0862f0c52174485a91c916e942d64358a730c7218ec31785d10a8e472c57e8b352169435e021847121ae11ca8e5c9a10c52472630a91c58be246de09c91c2a2c71d44862c22d184f309c434508d9762342c5f04cc58c2a27f42b185670be217bc05a81790152055c1f184d9064e020403983910976306c44f45d1a18a2fbc4548bc316ee2ce45618b01238a2f743218645198a2fa48db90eb10d6423453986010ba2268446e8c0f22c6229a8e3c7631bb1423629a8b3915862c04435913714e634747ef85510d7642341f78bed0f9a1c4c53b8fcb0f6547165e18b39160217348db886b14e637244d088a71b460e4c48651b98d861b042698c2a921b0c9c1b58369017a065448650c5a18a22a4367c62f15fa2cd45ba8bc10d9e2f92862d1b9218a22a28dec7cd113d43162fc8629218a2dfc5b885f102722b945538b1d0c7218ec453915b1cba268a8adc37106d60acc1728d83181d431631c863b237a18e431d90c50cfe17348ad808d169221ac53e88f30795456e31a86390c76456a8e1c39306d546e6454863b0c7218d48dc8b1d154e2b945bf8b7110d6229c89b8a7314e234746e48c23214e0d2481780c31cde303c19481cd230146e631c863b237a18e431d90c52372) (ReplayFast.packedGroup 6 0x8b44fb5281957a42fc93a88c310a249fc45d85171016021293fcabd217e0024005800d24ea230c562927700c206b493f867115d62c2c48a8a12a4ff06b493ec083076d49d6649880319262b1493b805f001a002c0318009142249d44f886270a763abc2da8ab5085e1ff456886c514e949ee42888c3117a324c17e83b524f320240425277801a002c00486290c6a18ac56c89f124eb2324428800d00c6324c6fd88bd1016202425d808524e706942fb52718ece2b32937c853005a00ac3b98710a4d3003400580090ece1e043bf8a1113ee355455a526588020fe461550bfa4ca2b6455e800d0016002493490bf142d49a656289fd157214cc31a8f41154a017c0148027001a002c004835711522a2c5478e051f4644f4072812d036249b434485fb13e142fe9328ad9157a2b144fe8ab90a6618d47a08aa500be00a4013800d0016002485f89f124da49bc096812f10fe225c44d87bb072249a2937caff0212068c2f8526d838e066c92985f0a12318d42998a97003a378c5458a8f150a30bc70289771f4615e434284f1212142fe31a8533152e00742fd8de3150a2a2c5448c2f1c0a25dc4df90bf0af143b68768ad0a4cf143c2fa52659186226c1c888970f762af456289fd157214cc428805f001a002c004926524ce0c541b98a17117a2bfc929926924d73d04509526990a600a4013800d00160024097812d110217041ac8a01156a27dc56481fd1b120ffc1928d170df9499e428805f001a002c0048aeb065e496c3978a12a4cb230c44d8851001a002c00486290c56324c45e89f106e60bf42f881a5076d498e2cf8eae8e5f230c006800b00121cbc314891524c3235c00d491595420034005800901de0d2c4cd897b1e1e44f429d8a61037627c2397c85111862214443800d0016002464988bd05fa0edc04081a9122a006c2d485990e5e114a48acc930fca1d1c006800b001203bc1a5899918de34f46fd877f14222454568525f833e22f292dc8c3110e00a401380091946496c2d68aff025a494e0d081c696170d5c92983af074e17e430a8619070a183c44a806b00560024006802700522c2c5628ab910a621443bc8887159217042d68ab5157a0ffc299855113f2343c6f18ad924b62bfc334925d838e04b292dcc93117a0bf41db81a9033e04b2929cadd11360e1454d47d183fe3d5a3e7c7d10f9e01aa928c22d0d8e0d3407a88dea49f0e441a251f3845a03bc2178e951e4f283c654c99d069d311e21a84371821259e1d683af00d521ce44c8897075a0ebc65442e990b22ffc42d8bdb10ee21cc43c884f169e2b6479383ef188e2da41ac8b81045a0ba44b38bf923e62ef420987d71a1b226444b870f031234328f9cbcd07de11642178753249e1c9c39486c50fca300c81d87cd23e5493e2998a3b148234744ed897b1cc211ac2bc85f90a3619f492742e997fe2e0411683ef169e2b649298be70a76259c5fc82e9082a300c5de86c5085e1d4c7ef8a3b0e4d311e793885917fe216c5ed887710e603bc1f78c4724b649445e6525b97f21af45a78ad924a62f9c29d9258a4af0ea41d59256a4b345dc1a552579a7601ac2738896a4a706ec30a889b112e0ea41d584e700d5311e07783ef169e2b649298bcd05d2105420b8c03177a1b1421792550a762f9c0dd8c47225d49562be8fdf140d494e07792518a66030c7db8554a1f314d487c524f8c521abc5f852498a66030c921cd210aa9480e1f08456a2ef3f7c4ca4b1386160f324b3cbff0d7a1b945a68b15170208b40fe874d234628b451b8cad1846259c5898723069a09642178437205e03dc07792029e4f21645ff885b17b621dc4398879109e490c5c08f27175645dc3dd87d717f2491e1c98a6aa2ef2e049248bff045a2264386839117f20c943a6898d1afe31bc12c924716253c9e427887724862e04924885917fe08b4190885b17b621cc5a78b4d162a2b6456b8f271132225c386839107520eac2fc835b17f20c9454d8d1f1a7601ac085874d131a263c8358bcd098235fc6968e611ece095c77e83f9061245da793d243170221645ff8b4f15b21eec7938391075629ac6f98bf89e4f490c427887710b2216c5ed887310a22d3c56c889b1e4e39345e6524390b62f6c439887910a20d649214f278f7614cc1908bff169e2b645c0924f17f21af47938f82a49f1c446f98a77249b05f41c6524983de07f4924524396d203bc921924d1756493c4ca834aa49f2da49218321169e2b6468e8dc9064e0e4444c889b0bf2493c7388bcca49f15a469d90b505960e32926c39324970d2c62acc55132949263888bf8a48f108c2178041092e2ef2922c38905920e3a921c0b5018615a45e6503585c6074c1474d999b320e3417a9034a4830854387523f9e4e1bd291ecb3b0022003c52d4c2983ee30a2622c6d9188948ee3618fdea473308c774834b06921b1c073923781d631b2691c3271a46154a91ac1a3020548ce29e84270af948c6025849694ff214c53f522f8eae21a2916c41123d148ae0088013007548a63218df4a44f1fec39e52258b2a144c6fb5223882e3362910c08f011211cc594521f8c7e2f4a90ec5350bbd486e469889aa433030c8cf4c7798ee0c9a90bc1cf05620a420e8c1d10405463e05e88de803f008400f888b19d6463c551521588f20f8420d52138c16159a48ac8f51569)) (q (ReplayFast.packedGroup 6 0x69c1c5528580be018c63e8d850cce189a941c085201a2baa940c029004e070c0d4812ca4ff214445d88bd1016202432f8084a4f30ed45754add80160024006858515ba285a92fd25324be071a56ec72f14a64864552800d001600243978a530052009c4358a7114fa308c479834b078e1a7607281b10259161618a8add15620e442c28ad90d3a1de455c8161801a002c004872f14a62a7c54b801d10d629cc5388a7d1a3a26846878c2311e60dac1b488a71b460d241a583c7078a065417281d3014205841578c0f11ba10ec49c860123491de60168029001a002c004856b0c2a18744f8862f15891a76006800b00121cbc5298027005622a45458a91132e36bc4798349078a088c180827513ee0944437458595ba0e4402f8029004e1a743bc8659158a494c93c8aa5025a16148bf5279801a002c004872f14a63b260df8e5d878e28ce72e89b48ef31a74006800b00121cbc529885110a6009c01588bd11721f94401880b10121ff45088245010a2b440d486c50b261664211845308fe280413d8ac913ee1d24519469d801a002c0048add07220c545588851153e2a5c0148027003a018c55e869d117a22e4401880b10121ff4508808515a212ec0c5819f035206942fb812d13e2284c29d80ef069626544cd89a112f60da41b5857d051a0a2c0a08c468d3b2af402f8029004e002457f8779154a04cc096869d24a521f640592788ef3003400580090e5e294c0778ec88e5f233c43e8779155a1cbc9318ab910a200340058009110a221c5048a3f0e8e1dcc3b385ad156a27dc5648a1124e2284a93dd12313a7254c100487d8e5e21f42d48ab524c62ae4429888114022b241ff800d001600243bc8aad06aa27dc1ab8a13008616946c4887f10a201840318fad159a354c298927b084611bc4e98d0f24fe211c39e82ed062549fe3f28803114e2b6293dc85110a649de39d920f8e82201c11f487d8ef22ab4006800b00120d544fb835714261cbc9318ab9241e1d1c43e8a090ee61d9c55a8ac9142249c602183ff1f5b1af41168349132a26646de8d7f1c5231bc37a825b08e61c8c3dd83010a363eb2907c85119c11de64678778a2ff017c0148027026e04cc07f81c6a2af1b043618c329b3f07f48bf83288ef30024005800d0e5e498c55c885110a61de45008883159216a42d685a5156a284c56283ff018606fc6cf91470722226c2fc85591b16280c23489350235367e42887790e5e498c55c885314022b2444185a9001a002400585ad1426030c55a83ff1b3e16945629147072222643dd87c71eb11de63bc91569f2b0ffc65383291096483a3bcc77f156a1cbc9318ab907fe1d1c004800b001a235c3bc87670f022b641c88a1113ee226435e81fd0f8e468c5688a2d0fce3e52937cd210ab1367e51a8a371a5a34fc1938d9f0ab149a62d6925d86b2221a8b0c6c10d8630aa585c8830ef31dcc9348ac88edb10bc4bc897b1d291cbe5858abd10a20034005800911a21de43b688870b7e284c44d8391001a002c00480ef24ba2ab418a8ab10e5e2b6448a834b0c7e18a44ca89f11342458292ec39113fa2ae4006800b00120c8478e831f0c52322493d89f10c7e2b623b6cb0b11a21de444d8391112e1eec4fe8ab9157a2144006800b00120cbc50b925d0c5249bc5648f1d154a16fc1ac888313ee1d1c0fe8a6b064a2b344c6876d18c62ad41ff90d89e3b14cc0618f1d1e1d4976004800b161623443bc889b065e0c7c006925d191227c292ec00b0012003458588d10ef2226c1978a17072227f455c8abd24de2b2492e89f7112e1eec5358acd06b616fc6b7525d8a660034005800906b20c7c509927b1f722b623bccb0b11a22144006800b00121de450e8db78b7636da3bccb0b0c3a2ae455e88d100120034005926f159214cc2fc885107fe15444fc8c230ef2220c2df8c6114251de655e8b0b0c3a2ae49378ac90bf21de431492708ef31de444087470bf22af4585861d15722344004800d0016183c4f8926f1592214492e8d6f1599497629983ff0aa227e465686bd085e3d9c390863f0fca22e456c4779957a2c2c30e8ab90a660024006800b0c1e27c42fc88d110a2214c031802b110a221c2df85bb0d22284c55a925d15921de43b088950f9a284456e8ad1142e1b147758e70a4bb214444292710c7e2b6493d872ea17f04dc099819d038d2c2e55e925d15b22b14004800b001a49dc85f9281119e2c2a93ac1bf1ce249ae695868896172b1455c853300c6017c3139277001a002c0048b0b24d549c67b39270a29345243bc4b0b957217e4030800d001600245859091142d497655e8ac50012002c0069277217e17e4428885300be00a40138063118649d493f8315142e2bfc92e92831572189c7a986670cd22a9404283b324a622ec0978817110217045088a01156a3d9c5645283957a42fc004800b001a2b1493b92818c2a3abc2dc89f1142614ec7a0525d957a49fc85f80090016003493a8aff11862b1493b8851110e4a04508925d0c2a16d42dc89f1156a284c29d8f3f1cc549760058009001a0c5450b85f900be00a401380631572189c7a9866924ba2a92940c8c310a242c293fc8c310a249fc45d88030012002c0068abd217e49d4562927700be018c50892810cd227c4313853b1d5e16d42dc8ab51426398c507899d15d61cbc0778355069a) (ReplayFast.packedGroup 6 0x4ac61c888d111354abe2d28eaf15724ab42fc885b06422634631810b001a002c00488d1110e220c1ad87470ede1e145088ab50d7a0ffc84ed09d0de94ab62d2885b02160c84006800b0012234494688871106030c1ad87470ef61e143b78ac9156a28441ff86bd0ab227fc5018c631a7e1bd419387bb1f69367e0618d9ea04b10bc81252ab8e224aa64278882a54f308c5104f9583fa1d647ca52a583f22372951c7ed12154a863af8d14a53f0d2c0cb88a8a53b02740a1529b81d60d2a94cc3fd099611aa94bc02d00564a563bb87149e2300b40148f109283308c54f8a97003a448c48581cd039e408c8178940935b239c4d65285805a009c3a392851b114a4e54f8a97003a21ac5398a711342343c6118de3205a229c6d18eee8adb0024006800b14c216cc2b644fb81ce13ea948c6bd14e94a3e31a8914a51b0034005800914c216c42b6528b8e862b32941ce63142149b607b857aa40f16642ce8452a22b19a42f75091805a00ac3a387490e222b2268cc00d001600242fc860f13e214d42a9416b879605ac1e24aeb918e22e256ec4c909963982500c94b078e05b40b48efc929705cc0b78efc8feb16ac2c9472f801a002c00486bf0d7a28a44068acc8b0b07dc8c0432f86f20a920d0c81701090586006800b00121cbc529805f0052009c0d088d3158a21ac5398a711a3a308c2c28ab902c21fd4564834b01ca252c500832f0a7203d404d80e70036155472f8aa507fe17ec50e89f10b5649b40974a0183420024005800d0e5e294c4358a7118460d24111885110a6009c015822504622aa4566876b04f220ac39e494b8fea2b242c28ab9001a002c004872f14a621ac53885370d823ba2197c32f15b20684004800b001a1cbc52988d3158a21ac5388c231a1e2a7c54b801d11b640b44538da3205e303a3fac853005a00ac68c4779a0460c2a348c1ff129505861978ad903420024005800d02c227d44698ac50b0a2ae43978a5310d629cc68e85f9062a285c6d08853005a00ac4478713159229ec7d18a711846343c54f8a97003a238c8169091114e429c817921901860e7c1ce916482c3214c016802b0012002c00681a1111e1c4c56485f90e5e294c4698ac510d629ec7d18a711a1e0cbc56c88e303420024005800d0e5e294c4698ac510d629c4611832f15b2343c45387e5140222a431d8de30b0a2ae453989a11a3a36f454f8a97003a0d240b08eef205e0e541cb915d22ca1b0c0e6854d1dd11616006800b00121cbc529886b14e2343c197858515b10f5681788a6865f23140d0427185421eca0d0cadd14e206841ea885104e22b6445d88b9035a18a4006800b00121cbc529805f00c61a4432c86630cd62b14042900d15d60cbc44d85f90c4e373c75785a115491a461ea885104e22b64611834904460d2c6d388b90c520034005800910a62a7c54b801d157a03d407b86910af2108c3a28a11046608c46234691805a00a4006800b001214ec29989f11e222982138c853005a00ac1388d19159109c60d083d5001a002c0048add14e2308c5008d0f14f238a45398dbd153e2a5c941834b069209c445488a71b46065c8178c0f11d2297c348877914c11a46611902f06922a5c006800b003a002434889f7045a08943fa9181240d1a4654f8a97001a002c00e80090ed60d4c5088a130462460491c427187aa0684006800b00121cbc1ae869104e21e0c3b58ab9156a28441ff86bd0dea1eec422851b08d61c7c88a5283801a0024005885107aa214c56e8a711846389439e8a1114fa23cc687802700563a341a48a29045a2aa413c8301078a411e1c890469403003400580090e5e294c42888530e8e28045648749159a49fe712873c87ab2b741ea8ad90fca344a88ac4231846343c006800b001221441a588ab01ca18a42bb859900350f563f2800d001600243978a5310a2214c54f8a97005a00740158803101620243fe8a11010a2b44362818b07aa1c4c564874910d229cc53c8a7118de308c39187210846445445e81a90b32403c119834b157a03d46235115801a002c004866d0cd22af489a89f087ab202c404808503161ff4568800d0012002c4018a110e5e294c3f288530f76206c5008ac90e9221b45398dbd1eb2003400580090e5e294c4298a0115921d24362886d14f231bc3918a731b7a32940e6872114922a7c54b801d24fe1e7c3ce83d505c613dc2628c0f121e270488a84a4a4ff003400580090e5e294c4298a011e0a2b2293cc7fb23111ba668e8fdf0dd2154256ec00d0016002439789c590d6294a0d0c00d0016002456e8a6103422b64348c00d001600243978a5310d629c468785858ef222a20d0c58510a2068493c9283005a00a4004800d00162b74530856b0bf23abc3978a5310a2017c0138809117218a4348866b0cce2b149298abd13e214ec4358dcf14e2271455241a1805a00a4004800d00162b74530856b0bf21cbc5298851004e22ec45e927f101620243148ac5010a06840d5812d1b9e284a942c52f09352b762a3800d001600243978a530b0a285c56e8391072627d444c87bb0f8e1f5c5688ac9250a2b64435800d001600243978a530d7e214c5398a711b7a3f7c6878e6d0a66229c7468a1d00361f948c48acca5131d5c0fe8efaa50f06b4943528591321f1c44d885100c2002c80682a7250a02141da88bd250f))) (q (q (ReplayFast.packedGroup 6 0x2a9454f8029004e0034005801d00121a8c1a580e5025e16b42d08a53157221ac5398a7d1b9223cc1928327078e0f1434b82b7013606dc6c1892301f11a8e006800b0012267453e88d713891a5e0f88ac5078e06dc1e2856f0d662a941908a970052009c006800b003a0024072812f025a16b42d585a106ba294c55a8ab9048e21ac89b8a7314e203e46e48c2312460c941a48955056e07341289187040515b646e8922834320540d041f18d662a94004800d001607c400d85a70052009c2b68ad915a218a434b86a3115246340974d9d909a08b486146978ada2b64004800d001607c400d8ad10c521acc55285a70052009c4548a8b1522265c479834b01ca04bc0d886971b3a0f1a568c8d30ada2b643598aa50012003400581f10036169c014802715a2213c42d886114a62844848886914e229f46878c2311e63a341a58a2901ca04bc0d89047078d2b463598aa50012003400581f10036169c56880e5069626644ce8c6f14fa163c2118fb7142227140b0800d001600244438359110621544fb87470d763b3a7dbc16110d62b54441872d10a92b463598aa50012003400581f10036169c2c94947953e2a5c5398a711fbe343c61188a71b460d2494f871d121e07544a0c95d04691aa64798e908b2f0bf41df456d8d662a94004800d001607c400d85a710be196446388b9117a0bf42b68597023e03fc4a086b68b2f169c5508029004e04bc2cb81c3192915b63598aa5250221f2265c2a107660e3a0f8c00d001600243598aa503e215bc2df8ad106b227dc2b68ab90a66018c01588d11ade28441168349132a3f7c35d86bd22922b220f8c56d157219ec3598aa5001a002c0048a531f6e16f455a91b915b2132c4368a7314e229f46e48c2311e6354435686a920460f2c0e08945128e23ec0f846ad81ee0d2a354c56d15720034005800914a61acc5528fb70b7a132c4368a731b9235445388da714f238a455a853306422a7c54b8029004e46bc47c8c0f085615e42be84f301ca03d4235847107f60fcc022824706ba04b435686a922a236741925151953e2a5c00e81f983f245428d7c56d15720034005800914a61acc5528fb70b7a46e456c84cb10da29cc6e48d5114e2369c53c8e29156a14cc54f8a97003a07c447b88fb121610ac2bc857d09e603d423583fb07e6240c46d906d873a07d41924d51873e41b20f8c86d14e6347454f801d03e20e441ce88dd118e4802265cab5005a00ac3a387550e9e35420f8c86d14e629e46e48e29064e0c9405e8a9f152e007426588db03e207d402291ae89972a7c00e83f3084e3984235846f09964a9402242518602088c013802b0e8e094413c8aa8a3731acc5528fb70b7a2ad42b68ab9001a002c0048a530a6619ec54f8a9710d629cc5388a7d1a3a308c6d388f30696280407b88d30c8e46e41e383c50382408c8e851b98a6621ac5388da70c8e29cc6118d1d14fa23cc500834b01ee2a7c54b801d07220e748dc8c0f11ba48061fd8e610bf2226a323c647085615e28dcc86b14e2343c61183d4a35f237456e91ae9f6f0034005800914a61acc5528029004e21ac5398a7114fa347461188f31f6e454e7cd812e9f6f0034005800903623a444fa81b11b561acc55281c3036215b455c816100be00241e3834b069228041e5839d01ea03dc8118fb72372454c1c451b982c2017c00483bf05ea0e348a9c1591dc3234c7704fb782c22a7c54b806100be0034005801d0012231c44d8ee10bf205641c4838d0766021415384ed18a610ec1188a109e9325f41854f1d871227d274fca9f152e007473086fd23721be22b6c6b3154a151c2b64ad18052009c0048133026e27f60ce81088ef71af450846b38012003400586b314a61dec5628ad10bf227f41c8921a9a4322a46d1864a93fb00340058009243227f45304ad1801a002c00486b314a6348455c80c315a227c429a8e5e95a31dec5628009001600343598a531a422ae430780c30216017c4359219226e397c5398391073a0e7c1c9884b0a6614dc68e8dc9149227d400d85590652193c2f885ef02a612740e28ad1143a168c708c8d324012b4654f8a97003a454c1fd8ac9120646f446f889f15a2073c3dd87a09a431dec562861d13f9250628580848ef7003400580090d66294c190810b06be009c01581bf10d629c453d8a7d184636ec47983490796088c180827513ee093c116811b159a030c5308f1113fa27c42fc8dcf0c5218bc69e8ad88d670024006800b1c22006c69085a9156a1acc56292631572030c42d81bf02c22a7c00e877b228e03ac1c8839d073e233c44d88990bf21eec42a86bb0fae2b241ff91531b1627e44ff851f0a423ba46318e7d12821bea690c8cf001200340058e110036216c08583211a411dee3598ac5001200340058e110036498c3bd8ab89c231acc562800d001600240778d1914c23c444f8853b0c563d226aec7fd054d3466077877b837e030c08a8e1112551ace006800b00121dec55e80ef11a24a340618d191e3a232c1938d5d0c5217e44c78a1d1b7616ec08a81b10d6534663bd8abd251a030c07792b11f6e34626aec0c30a6649241938987131e369c6dd8e9e9a43221c441878106b5232e0618d211ce11dee2d28eaf15724ab42fc80c310b6042c19092b1064e37249578ac90ef6232c6ae8ad88ef7221c441877b06b5) (ReplayFast.packedGroup 6 0x340058a5310d629c46118a7d11e610ac34bc1f10d662a9402f8029004e0d2c0728697025d10ae2368abd03e22b14006800b0012294c4358a7b1f4629c46d38c230d662a94190842b15721cbc123835d0d3a32141148348990b11b455e81f1158a21ac5398dc9189e35445388c230d5a2a7c54b801d22be2c2e11283488d3b14cc01480270c66321434e913c8e5f11b40f8842b0b862ae455e800d00160024529886b14f63e8c5388da718462aa4585834904661cba585caa908da2af40f88ac5001a002c0048a5310d629cc6e4842b157235442e18a7118461ab453e88f314f63e8c6d3834b069203d45688b0b04621cbe566872f1d3718a469e472f8a6615e4211872e961714cc4358a711b4e2a7c54b801d22be18cc2bc8c4708623a6c11a4ad1873a0c9447ec2b707891cbe562802d004e0034005800910ba1dc424a851b0d0a17ec4f88d3d0cd2199c0d0808504761d0a351c39d1d260c92215c6b3154a16dc55a842783e22b14006800b0012294c4358a7d11e629c461186b3154a0c8402f8029004e0d2c072842b084e091c1ae812d0d2f06c40e3819f03363c72215c39f037a3972213c46d157a07c4562886b14e2308c1a580f50692151c3568a7b1f46369c54f8a97001a002c00e80090d2e0e7478889f10a7618ac888857911ba240c2158427181e08bc46f469788da2af40f88ac510d629c4611834b01ea0d243568a7d11e629e47148a731b921acc54f8a97064e1a8c1e2424d88da2af40f88ac50d662a9454f8a97001a002c0048393049a298434b85b90b6e294c55a886b1cba29cc53c8a7114fa06f40db8dc91c52308c4798325064e0d241a583c501360924351c2512046032448b891d121623f402291b48d2f0024006800b049a0fce7578a60849b09341f98ad510ae0e4c4618b0a87e70e4c3598aa50052009c4358e5d14e206c46119152849b11b455e832100c2017c1b183b107261acc552800d00160024126886b15aa215c2e08ab50d2e265468e8dc91aa20c9419380bd24b6230c1ac889b13ee17e473083fb07e6454234bc6b3154a09344358ad50b822ad442b839306c6017c016800d0016002401583490446496c440835913ee08b45668d1515923d4439786bb0e7909362368abd0d662a945398a7914e234746e48e2918461ab41a486970b822ad442b8393064a073419380bd1aa207c4562846d157a0c84030805f06c60ec43598aa5153e2a5c006800b003a002492d88c306b2226c4fb85f921b60934114824b236a10ea34bc39314e63724192846d157a29c46118349039a088c3568d5114fa23cc6d381f1158a14cc2a38a9f152e009c006800b003a00240158a530b860f1418082b7204609248af8aa90c6609e42bc8771086e2842236c1f1158a1acc552800d001600248238ab9212216b4529886b14fa23cc2368ab107264a4c7488ad903621a8a236c00d001600243598aa503e22b14568904715721a5c0cd815313e217ec006800b00121acc55290910b5a294c0f88ad101fe411c55c8ac5226e0c840148027025a0d74123886b14e637246a88a7d11e629ec7d18a71184629e47148d1d0b562ad40c5856f069611b41a446978d662a945689047157200340058009212216b4529886b21860ed47678ad888db1a5c1ce846ca18705841c483910d662a940f88ad1208e2ae4006800b001242442d68a53158a21ac5398dc9064e02f41928a7d11e629c4611818b0ade2a7c00e8f1d06960f140d880f9056e1a5c6c189229abb0584030800b1aba0e3a78ec161001a002c00483c71d220e4478e50918d662a940f88ad101fe017c0138029025e494c2c986b3154a2b4407f81f1004e00a4097819b033e06c48238ab9158a0584006800b0012217c42d8ad914a64a4c43589f514fa0e244798daa9f6f16842b44ad18d662a94006800b00122b448238a609d9f29c468781f1158a15bc359902d114e368c7678a71184640bc5398dc903e22b143598a9f152e00748538c0f017a360c1ce832695a32b4456c81f1158a1acc5528a9f152e0034005801d00123edc2d68ecf14a621ac5388a7d1a1e308c479902d1152229c6d1867f205e0f1c607839d1b053ede004800b001a2b4456c81f100be071c3598aa50052009c09780e5069626544cb899d151629f445488a70c5227146de81f10d662a948bf8ad902c20034005800910b60d6442a858f13ee1aec2118fdf1f6e28a46ac86d9159228440fe874d0a9a32c27dbc85b0fce2b344678fb69d9f15bc5528a9f152e003400580090b5a294c435913714e2343c611902d114e368c8534ad183e22b44335808510be017c0e388c5201a2ac41c986a295a31acc552885f03e2017c0e38aa115a23b3c56a85ad1186324c45e8c950b1d3b3e1cf839d0d662a948238ab9064200a4013802b10ca3b3c435830114e2308c1a5834901ca088c097812d0b560d7413c80e510be058400688550b321cb463e8452a08f16847574ecf90ca15bc0f88ac50d662a941908a9f0052009c00e886b14e629e45388a7b14fa34746e48e2918463e8c479834b06920f2c07281b7025e04b42d5835d156a091c23680030a7202f489b8555065218141ff8903139f255c101446d953e2a5c00e80f91246249c6c188dd11fa273c29090fd07f60fdc02288db08da08c427e843c95a307c402f81c70d4715bc0f88ac50d66)) (q (ReplayFast.packedGroup 6 0xa4015924e849b0034004800b00be2ab40b0802900560d0c1ab8a1306aa27dc030887f068a2a841268ad9074e0fcc55e80ef251e24541a58ac50c7e26542dd928d13e236f455a8d890c1e225c3dd89890f8e1f5c1ff8f5887e7017c5568161005200ac1a28009001600341d38ab106860d5c509835513ee0e440308a9f152e498c2d285a915722b1455a81bf0086412c4da89b3136224bc4cb89a11a1e046408d8349253e0dac6d188a901ce03041148d96849b0034004800b24c20034004800b07e6284402f8aad02c200a4015834306ae284c1aa89f700c2093456285b10b762ae455a853323e50936006800900160fcc508805f155a0584014802b06860d544fb822d06ae284c077834f132e09321f9c00d0012002c02f8aad02c200a4015834306ae284c1aa89f700c2220443f8879005a34544018ac911ae2af407783f3158a16c42dd8ab9156a36241ff8427069e088c3a184510cba22e2213c043132a26644cd8d1d1c5236ec4bd8e61212e046489e85f90a3606c473d43f382c200a4015805f155a0d0c46b8abd001a00240058357142603bc4c9824d936a0d141c8904a83431c94509406180be2ab40b08029001a002c004802b034226544cc8997133a36f468e8c6f136a29f44358ad506860d141aa8357072227dc50983c7078a0c1c18481b3037e06e4562806111aa4a146b78a11049a2b2435e83f3153e2a5c00e87270e4613fc60788dd0802468c37a81f309a646042a8424d805a00ac3b992aa834300340058009034226d46d789c50692017c556816100520034005800900560d0c1aa89f7045a2b340f8c8cf1add06861a4805f155a0584014800d0016002401581a115aa01841a18345158a0d5c1c8904b14250686432834b0692039402f8aad02c200a4013800d001600240158343068a0e441e383c50362408c128812f10de284c1b080ef037e091c00d8ac51d5e2ae45398161001a002c0048e1113e214d44a38fdf15b21aec042c85f10a9018602f8aad02c200a4006800b001200ac1a1835513ee08b456688d51add017e02f8061084e2a44479869680c311b455e81f1158a02140318ad880bf11b455e81f1158a021456c86350d662a9454f8a970052009c00e81a1049a21ac56a85b90b822ae455a853300be26544cd89971a3a37244bd8fa3136a2a2c500913d0c8e43f456888ab01ca03dc46e812d181e06c4710405f83e21acc55281a100c2017c01480270696039409681b1038e066c2138a9111e63c72213c1f108da2af40428ad91bc62b12126c08515b207c4562846d1c262af20d0c46d157a07c4562808515b200340058009034209342368abd03e22b140428ad90c6a1acc552802d001a002c004802b10f216e42e0835911022ae455a89f70a663624213834b069203d41168acd1a2a2b241ff81fd08561f944558a8b152228c4617898b11e628046278e9e88571d0c39e84230d7629d2213c99b132e25ec5458e630af222ac56684230fca1d0a126c46d157a07c4562808515b2088c1a48063932e3c4a030c6b3154a00a4013800d00160024213807f0352067c0968061044608fc1a48359133a41045294061884e067c3598aa5004e00a40d4812d00fe07c42368abd010a2b645628061001a002c004806306260d640d0d0cd14a5018e213819f0d662a940138029035204bc096818b010207c42368abd010a2b645628635153e2a5c006800b003a00240d08ab5049a16e41ac887f157227dc03185330fca22ac5458a8f1316265c7028fa3189e35441a4864721fa08a461b442783e211b404286b3154a017c01480270012071c08483bf0b2e04bc096808305de0be40d0824d10fe018e0d080631569093655a846d03e209320d0c46d157a07c4562808515b218d43598aa50642009c006800b001200ac2e085b714a60d7455c886b04f214cc53887711a1e308c6d38a1111560d2438f857880c711b40f886b3154a018c22c853103422aa41ac824d884e170a0d0c321048e0d744408846810b11b455e81f10d662a940148027001a002c004824d13ea10ac42b869d0e5e266c4bd87a71572068429983b3076a0214084812f025a17041ac887f11022ad411f887d117218a42898e6325151e9e21586b3154a16e475741a1834207c4004800d001609344fa842b0d3a1acc5528029004e321409787a7025932160d0807f0856215c004800d001609344fa846d15fe068c6ae88c08f4f215c43f903d0f4e22f20d0c72f133625ec0f88009001a002c215869d10ae11b455e86b3154a00a40138109025e04b42dc85c110fe2ae455a903d117a14cc0d0862925051cbe0f88009001a002c12689f508561a742368abd0d662a9401480270e5e04bc09685b90b8221fc1ac8ab513ee3624767885700be018c642889b07660ed43138349010a199c11688b9102a2b32767c1f100120034005824d13ea10ac34e80290d662a94013872f025a04bc2e0835913ee362455a85b91572220443f846d157a1ab454f8a97005a00740158391190a0ecc1da834b0692021407a822d045213b45668c0f1a2a2b247908f50990b2ae42998857001a002c004903d117a1f9428b86290f4e06840428a11102643b23d3c16100c2017c005806300fe19a40d38627071e225c3d382a68e5f10ac42b800908da042457f81a9118622f234ec85700be230c92f442b8012) (ReplayFast.packedGroup 6 0x2144429803d007e00e44f4891f0f76365c70f8a0d1c42392c3a08a11106616d452987491d7229cc6de877b0ad6125462b8831113520ce6cb8e7b113620cc4678a52906700246cb8e7b1136247c70f8e850ad600f401f885110a6392c3a08a11141a28743a587bb00723ae45398dbd194a07bc56a80db142e3e0c4fb883304f12b560048ad5123d39ee6cb8e7a9c9738846cb891f13d2392c44d8e9f090e315c2b54e9f9b2e392c44d8e7b9c3e247c4f48e7a9d0b139c20d4e7b8fba315c20d856a9c9720b448f4e218012247c4f48c210012247c6cb856309ce387c20d8567007e00e40c2889b1c4220b424c4e219062247a70fc7d7123d38462db80dc8ef700244288853007a00fc1f784870dea1d043bd4d978012247c4f48e4a9b1316dc0974d2989b212e2197c2c9065d247e004885100f200ec01f807d190a296c48f8897113e30e4467839114a634a46c4867719923b245094d898be232246aec17b02ad34a65158a5b224227c248fc009190a296c4f4861513e2247c7268c41119e28ac8908a52923f002403e86230c2a12e44f889e91a7617e46428a5b10a2214c03c803b007e00bc4f389af07220ea416489f50f6e28a46948a2b0cea18bc2cc801b0a76378c54489a1137e247a694c00900fa188c30a84b910a627a469d82c90f6e28a44b383a913ea224c1c885f9190a296c428803b007e34a446b85991992332c5298629142614c47d28747200534a600489f114b600bc4f389af0036414429d862b1a7a284449f86c512ed321630e825298530b1c1524ad982fa056256ac9e918412b36406874495931b6442e8744958b0d041a2835504352af64308744957318d43424ab5918e225a558c40107f230a2556c6151553227c80f856a954b1b643fd873e953f1af44c48947152e2a7a550c7690929251e6528a6f128d2a7e8648c0f04ae0aec46e4a97845645ac39149c581da15ec0c88114931307ec4a3c1f3185524560fb832891d703bc08a487d9c3e155240fc5330f4f030c35947398db22044138472f901a22ea38fc63f1f111bf640f86b48d670ffc6948f948d3b0e740ff832c8d2f10bc341c53b0c5615e22a6c4530b310fce29d83f288db146c24a443b86020f121f9c63f0af50ade0df811484a31f943d9424d98660114214846e834317e484e416d836e30da0b0c63f115104461c88e5480c314ec315857a80bf14cc2be402d8bde145c3d8402b832222a2014c7390b31009e4608823117900760e68324801b0b7c1e2400b8da646fa004c161154200a4015805f155a0074564834500122aa44c4929680130034004800b004e2844116846c804f0074564802d00564a8200ec00d001600241268a5300be2ab4013802b10d629c453e8c2311e60fcc1e283c70602044450e8697157a00743c1816d04fe088c1a981a0803b00340058009049a294c030886b14fa23cc1f983c70222287434b8abd14e2308c34183c504a20aec53d8fa31b4e29cc68e8a9f152e00744fb82b7060e2ae42a6843b154a16f456281b70d3a243c4818633099a134c342469d801a002c004824d14a621ac5398d1d14e2308c6d38a7d11e60fcc1e38251078a0aec0888a1d0d061a5c55e89f7060e0adc55c854d087614cc3ab8a791afe017c54b801d11f6246c01880c70aaa1bcc1fc8259044a237a21dc533153e2a5c00e80ef03663c3c1a7857d09fa0894485909b08751a5e030800d001600242d585a3142606fc5624683801a002c00480610696039c07a8aa50b56006a2a6c00d001600241268a5300c221ac53e88f314e634740de8a01158a168c00d442b8a723f7a128c00d0012002c0888a1d049a294c030886b14fa23cc1f983c5060229cc6de846d044609440b689f7049208b437b8acd0d761afc3b48a290ff61cfc23e84278f8e210a15bc24d00c2017c5568161005200ac2db88ea82db009c015878304f10446006800b00120934529886b14fa23cc1f983c514e636f43aa811108da0b7c15b816d07fa1bf437a81cd04921af411a830b12ba260215bc00d001600241268a5307e6044423682230eaa21ac53e88f3078a0c045398dbd004e00ac15b8309194a2aa47428acc82db00340058009049a294c4358a7d11e60fcc1e2811108da0b7c3aa83c714f238a45398dbd153e0074213816d11ba25fc215830b157209248a74111801a002c004824d14a621ac5388c2306922a7c08884d3003a00340058009049a294c4358a7d11e60fcc1e282bb078e05b446e89ed12fe1d5453c8e2905be10ac1858ab9049e0ffc239846f0d0613c42924111801a002c004824d14a621ac53e88f307e60f1415d8755078e29c46118a791c52017c5568161005200ac236842707fa1334239824f15520d0c1a98a1302220d2a213c00d001600241268a5307e611b43aa886b14fa23cc1e383c514f238a4213842b14c111b6006800b001209346a68a5288572a7c00e846d11ba25fc0b080290056017c5568343049a018416f830b048e0d842d9842b036e2b12236c061037a06e456285b3154910ae0b080290056017c5568343049a2a7c54b801d1cfa2374485894512fe0c2c123824f06c2042c82381c1236a2af2213c00d001600241268a530eaa21ac53e88f307e60f1c5388c2314e634746de8a9f152e00741ff85590aa205a429c85370a9a240c1a481cd11bd0fce02f8aad02c2)))) (q (q (q (ReplayFast.packedGroup 6 0x2314422487f80ba01dc36986d50976225c61c88d3169e2cec734887f114939d62138b4b1b5e298c6d784271696219c36886d3084e2d2c04b809500ea01dc82687d71ce93aee0aa838c9cb30ffc5954def909e16ac07e854c99631b7c36c884f240d2b5642786bb15b6021c54e87210e46108c2cc8b33085e14ec6678435165627143c190c9163d291e122827490ff1b443698fd8903718a47c4473793da148a213ce3f1fb60e1435d807500e601dc02e86e50e6e21fc5a184270b3e16d42d8924f16662cac59d80b51ec210bc37086df13d2034c8d68a4710361e0458f81fd1961291e03b807500e6109c02e83851fb61b949278f610dc21b7c4f480d3235a02a443f8b430b6a2cac2cf8b33085e16c459d87a915aa17d451689c31b4e1a0a40dc097012a210c3f287fd0e422d3c6378a8d1db5109e43f86e51fb6025c048805d165e46e42138b2b0b521dfc7b144278e6e3f6c35d84270de23aec6538b33145a343c5238a671fb6169459d8b4710fe2d0c1c286bb0f76235c5a787e7114a1e7424e8e68884f109c7ed887b012e025479584271fb621ec1c287a59036225a213c87f16861cdc7ed86bb012e02546f78b331d7614cc21784270fca1ff43d28fc9169e212431a88d51675109e04b8095084d37be04b80951bde109c04b80950f4a233c4244def90fe025c04a807500ee233c46b8ef090ff1cdc7ed83850d7601dc02e86d90db61d9c3788cbf1efe12ec6f78b4f0fca3c8c37b8b33145a16946878b3b1cd2229239bc6e51fb6017443f85b5165648043a58737168521fe3a386e51fb6025c048805d23721cdc5a1874b165616a47b147378e8e1b947ed884f012a024436e8f7f0e6e1cd472c8b1f239221fc13e4f639ec60fa424a525b8f5617ba56acb430dc2016c19086e5043e3f6c03a87bb1f062c7c1228ad4a4af0e44196524f8b6a48042b552498b8216d4071522b837e3eaa8dcc3e5083d1ac64278097012601d4039807700ba18a48dc86b116662cec2c785930c5e39a41f489c3097617c437080ad13d13f6e4678fdaa40b05542fa4ffb848a09e27edc84f11061dcc59f884f11060e1402e877f165648042b18b2f07fe48145a78d6f1686213c441877f16561d1c1c286bb112e3f6c3dd8d390dea108c2178a2d1666343c7fd5205909e220c3a383850d7601746b787730efe2d0c59f8b2b2402158c59783ff112e235c3dd881b16661bd445c8533145a18a46d38e62a4030f9420d4a6d9d5a2d0c46b8b331c1e2cfc5368ebaa3a30f9474251c980b628fc10f8ad4a3672ccc32c92049fa33f7c4ca8c609e2f14ec85081609d670fcc7594d11884631121f9cd11168647448d98b2b1a222d0c04b809500ba21ac5398a711b7a343c1f986bb0da21b6c59f8283083646e42b188a5165e1f948df8e6c87e721ac5388d0f07e60a0c8dc88a89e1b3c5c45243f38fae0fcc072886b14e6372468e807500e601dc386870f07de07bc90091ad1fa22cbc8e480b50ac23c327e8c093012214cc2aa80b501863f42900c70f0e1a0fbc07280930122083c9008b2f0a66155405a812f01de2c6a900c40f13d2034c8e4c56723c611821f9d1c9165e21ac299807500e601dc5388da70af60fcc4a191b91386183c59d51c9a392478630a84608e87213c3a151d18ebe1d1c14191b91f1146ce8d98283239346e46c851bf8f76210a8dcc097012618a431a86b1167546d609a8137014e04228d9cd111686025c048876319ca126424d8b2f08460fbc67a8533012e024c2bc86290c6a2cec35885f9235f34dc2a84d11a35e34442b788670e2e025c04880770e8e1d3c8c18b2aa35f18d459d807300ea01dc31f89c3012618a404b860f0d61463675c8a730d7a44d246cc07500e601dc59785330af223641f78e4f0aa217ec2f789c2a30f03642b351838932480c24d4e518eb207f47288a80a2ff0e9c18a83868e5f21743975153981646ca8a8cbab1f2e2e9a8a7d1c906d1452615187b6a2270d0c19f8185222544be18a833f074b0e8c1d2806aa2570c5c36b8343067e1c3c388818509ce444e16b806aa1e7213c3d950ed90a20e241c78189059201aa86dccad1b4e43ca866c6d70e25430e2cf8562a13b13a40c4806aa13715048895091a0ba188468f8c2121130ea444c505d9136225c1d58c20a0b314d4606505798360ebc44d505193160c92823c52f0b5e1aba820c76b207b08ec39e501f8cfe397280bc8a71b4600ac1708c0ea007499c2f84f59818a446c6958efc9e3b2c6c0088013001e284a789d0cb06920d2c11680ef16c53c462438e3c95ab02540488279110209d2439c8c715a90f461e891e0801300244394ecf8012495a4b3c00912cd3abe004922a8f9f00243e74ea180124222686c0091a1936c60048db09d3f00248974e7b801244aa732c00920b9116e004845a9c9b002482c4e4b80123a8203dc00900f52c1e0048b069c83002482b4079801201e201dc009007501f6004807c807b002401e4e218012405a01fc009007d2a660048a989a77002469d4df3801237ca68fc0091a3d387e0048e4c9b2f00247204c218012308254dc009153532360048c8c9937002464d406b801201aa621c0091885306e0048c1a98930024624469d818606fc48a869d0236460c47c804695ab025c0498e64959b1f943ce491f831205f41c5483390a2214c566477b8012) (ReplayFast.packedGroup 6 0x2d1c37886bf0df63cdc51646b188c2225a232c0c3163511863078460884f21fc59786ff167e1cd459583ff0d62109c5a5805d2372119449982830d7621bc5398a711b7a343c37a87bb187222a45a7473588ca1ea45a1805d0dfe21fc8dc80970122126c39684928d6311943d48b430dfe0a0c31486b11201119602e80770f522d0c36c86db09761bfc1418735167611943148e6912011cd63d48b430db21bfc59f86f100ba21fc8dc8b2f084e2d2c35d8097012a024477c8b2b126e3bec3a384950e6a234c42349378dfe0a0c49b4465928e2c6c37f87a916861b645178b3f0de221fc59784271696213c35d886b14e636f4232917116561d546534465884e2d2c37f87a9168621ac5388da700ba21fc8dc8b2f012e024459985c30a661da42328578945f1ea45a18c9110fe2cbc2138b4b01ca03f47a68b32928f1ea45a1805d0dfe21fc8dc8427012e024408585c70b96111c55047a98dfe2cfc2138b4b0e9221fc5978e6b10ce1ea473a8b3b14fa23cc53d8fa31b7629cc6de8cb10d762b6c0438a9d223628bc59585ab163606fc6e786051b561bd465283f90a9e1bc4749811b0dc21b7c48189e911f602644a380469b57109c5a58e6b19621bfc1418b3f0e9221fc59788670f5239d459d8a7b1f46446c5178b2b0b562c6c0df8a7d11e61eec6d5889e945f39d459d86ff167e109c5a5874910fe2cbc735886714f63e8c5398dbd0f521aec0438a9d194e39b487e86f1057e28ba73ac6ff167e109c5a5874910fe2cbc735886714e636f465882830d76168c59589371cd939ae65886ff167e109c5a587490e2e213c03b886714e2308c73583e91b7d39ae2138b4b10fe1bfc59f874910ce29e4637805d23721aec04b80911bdf126c24984231f161c9a3d4c62919621bfc59f842716961d2438b887f165e213c35d807710ce29cc6de87a91656329c73687bb07d2163c7358dee87d30fa42294def99621c5c43f86ff167e109c03b86f10b961b8436f8def13d139ae37f828304a51ea673586ff167e109c5a5874910fe2cbc4338a71184629e46378a731b7a1aec22c8f2b1cea1bd41fc8f5d1e461ea40e6834c9e471f9437f86290506213c3588b4f118a22e23d4ca7918de11647ae850114fa23cc3148cb10ade1bfc59f842716961d2414186bb15b6021c03a8073153a01dc2d186f116761b8436f89e90132236c46f89cb08721c9c173890f0c623c8c4e187a90bdd3d763148cb10ade1bfc59f842716961d2442786bb15b62a743908723084613f421c81cd0b1e272c37888db0dc21b7c04c89e89ceb1bfc59f842716961d2473a4f2b8dfe1aec2138b4b167e1d2477d8e7590ce29f44798e7519613c8e37f8283113e0e440c883c69de31eec61c4e758dfe0a0c3dd8e750d623b6e61c8b4e9ceb1bfc14187bb113e0e442d585a31636412c59d4e6b8dfe2cfc2138b4b0e92219c53c8c6f14e634743148cb10e2e213c35d8097012a01dc07281970b26166421183e908a611fc39087270b56168c3f2850105ce2c6c59d8e6b237e3bea735c22310fe2cbc2138b4b0dfe2cfc56d80950122021c54e81ef039a09e48c28b1e945f015c3c48a2e996321fc59786ff167e109c5a5874916663d744334af385760f124e2c8c7113521fe2138b4b0dfe2cfc14186bb00ea01cc03b887f07de0f944e28567016a2bcc36c86e1168627a43a480d3235a21a45398dbd1b921bd43dd9065113d2bce5a38cb116662bcc37f8b3f084e2d2c02e887f2402271404b80910932111c5a187490846330c37f8b3f084e2d2c3a486bb012e02547738721169e1f94462884695e732c459986ff050627142b3805d10fe48042138b4b109e1d1c23c8ccb0b1e029c3c18b1f1a06271443f83ef0dfe2cfc14186bb00e601dc37a86f90f7607f444b889f18722c8c4698675074e2bca658c9c510fe0fbc2138b4b0dfe2cfc14186bb07e62d3c8268c390f7639aa4e2c05d0dfe21fc90083ef084e2d2c59f86bb090e16bc2ce8b3b166627143788d0510d629cc5388dbd1a1e1bec3dd8cb1209a2d3a658c097012a18d478649c5884e2d2c02e86ff10fe48042ce8b330b5e121c1f78b3f05061aec04b809500ea01cc03b86d916863ae43a48a731b7a1bd43dd8f2d0cee46344e1925b108521fe37f8283167e025c04880770ad6158c4ea86d90dbe271443f8495155b47a422b487f9cea21fc37f82830ad62cfc2b189d50dc21b7c4f480cf084e01dc05385c9155a32c273ac07300ea01dc43f89c30dfe2cfc2138b4b0506158c2b589d50db22d0c75c8a711b4e1b8436f89e9019e2c6c2d7859b16562ccc217853b1d29271637f8b3f050615ac2b189d5138a2b563e38252938b01cc03a807710fe270c37f82830ad62cfc2b189d50dc21b7c4f480d3235a033c58d8427169602d436c8b431d7229cc6e4891514f636ec5388da714f231bc05380990e922b6c0438a9d167639d46588b330a7627143158579188e3cb456a87f3169d39d643f86ff167e0a0c2b5856313aa2ab6796906090ff1bfc141856b167e158c4ea86e10dbe27a42138b4b00ee01d403980d3235a1b645a18eb914e6372405485f50f522ab237fc6d10da61bfc04b809500ea01dc3eb88431092231440c46ff9cea2a2c2138b4b0da22d0c3698b470d76025c04a87470dfe219c53c8c6f0eea2cac43f80a5085e1c8477387e5169e)) (q (ReplayFast.packedGroup 6 0x1afc3728283012e02444338a7314f236f463782591656225c3dd86f50dee0fbc3788dee84b319e45a78f2d10ce29cc6de8b470d7e1b9414188970f761bd473683ef0afe2cba02ec25918c629e402e8b430dfe3ae45a546ff8cf22d3c37282830dfe096451b8d3f00ba2d0c03a807300ee225c44d87bb07223cb453391ad064a29ac3788b1f0f023b4a533c679169e235c37f885704b228b4611805d021628fc7898b1e8dff09646318a7900ba2d0c33c8b4f1d7223245a5425984b201745a186bd0cf22d3c37282831e5a231444b87bb0dfe2cac3a586f507de15fa37fc679169e23143728283112e1eec7968b430dfe1bc42da8b4b0e92329237fc6ff0cf22d3c46286e50506225c3dd8b430d7a025c0488ed309363ebc5a583ef1d321bd237fc6e5050619e45a78f2d18a6231444b87bb16861af404b809100ee1d1c65286f50de20fbc556849284b31b9414180ab16762cbc33c8b4f00ba2d0c35e825916961d244368a7b1b7629e46378f2d168e3afc04b80910dfe2cac5338ca50dea1bc41f783f90936124c3c18423163e1c9c53781f304963ad46d44a678cf23bc45a746ff965e19e45a7805d16861af412c8b4b1de239b212cc679169e3cb45338a6d0f763b4c3a3877f1cb21bd202ec25916561da402e45c7a04e154202ec6ff164609645958679169e217408586e5100602ac21380970122017439d8dd90882171c20f849a98a7101c2bf4b238dfe2d2c12c8b2b1a66346c4358a7118460d3237fc6791d5a2d3a2bfc5631ec215aa12cc679169e231433c8b4f1d5a2d2c4018d4901562cec22c8d3310ba1b942138097012a01d402e8847108a1dac3dd8b1f008615fc3a28d03047e00640f2886d083629cc53c8d1d1afe38a412c81fb16462cbc73683ff21d21bfa591c6e5050619e45a78c530ac515fe21180431a9202ac59d8d330dca0a0c33c8b4f10da29e45388a7b1afe38a46d38dbb04b211c423781fd0afe0fbc1ff8b2316662cbc22685631c12314e62986f09a9319e45a787551d5a2d2a699c679169e217421382231a661d1c7134d338cf22d3c0558b3b1a662cac111885d084e35243a2873d08461dac3b38b1f16960894114804310da29e453d8e291b7611c4237851f07ea3a3c56d8087153a03ac0738c108aff03bc2bf8681023136ae36181cd0ded352633c8803169d34ce2138679169e088c65cc85d100632e268dc0e501de339c5994cd5802e0372658c40114710aee15d82c10799324626984cd0d1d31a615c830a91b318e48c946b18d7a1c8a33cc8d9163e19e447f8b430d622d2c689922e91ff1af43a6822d147a1c8a358c67911b22c7c35880ab16761d645958f7b03e22ccc2e085b50c6a2c6c59788ab01de2a2c702913c8d6319e404b80951efe1d9c46781f10ff621243788b470f761afc6f888a68cf3236458f87e50cf22a2c6d7922f16961ac47bf8b428d63233c7ee46798dca0a0c03a807301562cec21380771ac2270c47f8b430d621afc6f188a9168e2ccc31488610bde17c425b867910a91ac647f8b430fca3dfc5a588d9163e1d5c372828300ea01cc03b86b1235a07f494491d919791ac6039807500ee02ac59d8d611386378c4548b330c52218435848ff91b22c7c1168fdd119e35345a548d9812e025446c87e511fe2d2c3c08f1a95430254048827f03b609f247fc0ab167621ac5388d0f1bc623643f2886b14e2343c6118b33014a23fc5a187e7168e01cc03a807701562cec6b089c3084e1f1c3d887b3096e291c6e185f0948f01cc02c8a47002a0a8c0ab4a4780ea016c4f48155054925ce1f3845291ff109c430876b24fd236646c8cf9169523664538781012a024403a8a8b132e23644b98a4716460d5413f827d040e091447f8b3319222a845974a47932e262c1c2809501220d245238cb104462cbc599827918d23f5a4b9c9970f0202ac59d807500e601dc31486350c5e2ccc4e18cd5235a291c1a58973165d33561c286b099630254048834918c2088c58d835904f932467928c6116352a867028781012602442998a471e1e15e42bd8b231636108c0728d1b06aa31144ea812c91ff1e043728f7b11fe2cbc5238b23119e28fa523c997131602540488349044609e413e81ef06b23dcc58d48d99c0a30bc3c0838511461b940558b3b00e601dc42d8859166619dc5a186350d7a291c3a58b2b1d8a2cbc2998f0f11b2170458d4a4790b22d0c42d8b331ede381404b80950122456c39087231656108c111849910f209f2517c5a10b25251e510868c91ff0e1404a809100ea016c02e90c30b3e3f5c20d801907c2165447f8fa11112087c49bc76f148d24ce66a830a920300540ab487f8a6628e209ac0930122016409b8135014e0382439c5011a911ea610783448e6b1fcc45346ff90961b043618eb50aa91ac621385f110aa0c547f5467981623fac18d89e88157234c0554461896e17ba055c0970126118435a80ab0dfe19e45a540aba36601cc03a807708c221cc4e1853b012e024c35a86ff16961ac43dd80ab0e6a1ea459f904d0c5221b45398a711b7a308c6d38579084621fc5a386f11ead21fe4068e2515911ea63eb86b08e6b1ac46c98b430dfe2d2c69986b10f7602ac4368a731b7a329479686f08dff02ac2d88b2f0b4a2ccc2df8b1b0b762cac35880970126118435a86291c1e1f1c59f83ff0f76) (ReplayFast.packedGroup 6 0x2144429874115f60bec11f4ed18ace15ac2d7841a9d8b3dc43584ebd8c2617d275ac6351e813ace3db87b105ee0a92757c0590022003c00989f49d2f1ec474b87b49d5b213c45d4e999232248a74bc6e11cf70bd41524e7580b2186430d89671d4139ae02c9057112d39a602c87d71d52343272cc22d0ea61c9a71fc85303564752713c50d07ce12e2707c059096201ac30881470be1382642c876f0e7937d618e831b142d040607281011712250c66b88a6967f068c59f4df18eaa0ffc2354def8886163a6eec783093137563f38b929ba71e0c13e495992b2254a4b4d03512d239f26e0c5e30bba065494e4d9f8f0621226c9c28105b10c3618688449ad31afc60646578cae196c8d64d67820201e26a4c7bb0a3620fa69cc505236134960778b5299cb03a45c14cbf858a0c4a654c5a50b1d3156169838698a71f9c47f4c4787fe10bc3a58d38985b14cc4c84c2989b612ea5a7c62b0d092d2e5d181fd16d92d1e0d483b6968717dc2f7817d02ad2cfe05681569637016445e8b1b11712cee02c800f1d5d2cce29b81f718592cbe1fc8fb0965706fc9358e6e856f030c15b4b278a6629d44268437086a26747d84b2398aa318258fc4970932137c20f4b1b8352325213ec04b04f92b6e17d805b80b2016a564c84b215901be190806e8fa31efc3e8474380b205e4035473f8e861cfa4f2c53b13c92ac63ac8d9e9313008c4c44aad80462ac2550c037188d2a760118d2495271f14819406f914601ba541c035219129fe3a78fe694df2b2c7a34a6d8fb2488a523c74d14dd27a61ee909292e7145c82a47058d8a3b9a2c6c85f1bb9161e4039040893721848b8446590b22a0a11ec6dd0479109e3709148866f2034564432f8b364822174c85705d104d61799168814b14344b940978e0a474204ac1e9065d024e0ee8c28812302b491a408780b200440078013142101de549807580b2003c0098011153101ce02c8dd280b7004473d4059814a2cac02d8b3f0eea0294595805b167e109c5568b4b00b221ac5398d1d1b92024459780870b562ccc62983ef1cc217e465f807700ea01cc19b91ad00b62cfc0f7870b1ad1024603b807500e60cdc8d68aad169621ac5398dc9014a2cac02d8b3f084e10548f0871103de47ac1944087866e2ab41af8b1b00ee01d403991ad169621ac5398dc900b62cfc21380950122030c7b981ef0e2209fc1f78087163d01665568b4b014a2cac04b8091093201642238eb316650166556805b167e02945958ce5012e024424d83ef026a01dc03a8073066e46b45a5886b14e637242048499012a024c02c92030b0e0d7c232812f016a0384194801503de3fea232c42701fa16344f48a6d10a904d603b807500e60cdc8d68b4b165e21ac5398b1f06ba021c09a84648b0f016c59f80a516561df404a809100ea29fa055cdc90649021e6e48d1d00ee01d40398337235a02ac59d8adb010e2a742aa85590c0a181c6928328866f0cdc5458daf155a3b9219bc05b167e02945958775148e2ccc0528b2b084e025c0488337093612542c3843f1acd0cde5568b4b148e2ccc0528b2b00b62cfc21384091c1221ac5388c23066e217c4308b4f16863a345a387c724822c7c5238b3310c2364a523cb2310a22ab45a580ab1676016c59f842700ea01cc03b8aa1148e2cbc299886b14e634744d08c5307de39842aa85f90bf602d44e18ca90e1e0d143e38391074e386c59391670be932a602d8b3f01562cec3858de31db52c8e550805b167e109c591805b167e029459584270812359a556c05b1c7d291e02d8b3f014a2cac20a8ca887e718bc34440a5955a32a41f7805b167e383c5a583f3169e30e475e85f9014a478443f8b2e87e702ac59d805b167e383c5a58aad19521164213807500e601dc6a4886714e2343c1f988a9114e18a431787e5138617bc2f88e1b07c6291c3d943f3969602ac05291e10ade0fca6c9cc5d168535a678583249a93016c59f8e0f16962ab404b80950e8e3ff44214d33863621521f9c5c307e5346e0db8e969a07375455c4cbf955a1c3a654caa118a7016c59f842716471c34556c05b1b252a8602d8b3f0ee62d2c3a3875f168621b45388c230eee317458f4a7f84fa2a841224a6d80b62cfc04a80910412079413c4a6b8c7237d24eac353068524de2d080dc9067217442a46798ebe1cf21c2c1e5047d09666548a4280b7096433c8b4f00b6215c19bc42710a901761ac8dc080b709641c2805b14d60cd4768805b0cf22d3c12c885700ba2c6c19b88c91ad10cde02d831700ea29ac19b8937047e2c7c05a805d163609647928b2f1c120c5433c8b4f0b5a17044ea8b33165614cc3ac83ff0aaa27fc63186f50d7a2d0c406883307ce29fa535c05d1636096402d83570632024c0488073025a04dc2d6810894cf07f479c90d880b709641c28679169e230c44d8391112e1eec03b807500e646b4372805b00b20ec418d821f126e2c7c5358ead168524de12c805d16360254048807506b224dc13f42598cf22d3c4628258935b077410d46ff874e227a378c9ad0741171e15187b284b32d2c33c8b4f209a09622bfc0d90689096612c8b4a850734746de85c684b309645a18679169e32fc3b48b2b012a025c40188450f763cb45a386bf0dca0a0c4368a731b7a1bd473686f707de2cbc378856284b319e45a78f2d168e))) (q (q (ReplayFast.packedGroup 6 0x4c0617e82f50f654bfe5c08bff22c63012577c019083e393c0338aeea5fb0bbc17e88b110894bee00c841900ce1364577caef25f306b40d285f295df005457752f782f2055a758cbdb17fe3ac45de448b89164bd604192f381020eda978c4870acd4bbe0f2885490fb21f443352eb8d8a1c8a974cbc90d8a2f1a973cf4716ed4b4e5ce85331735400e3ba84188917020c18d90030706122c36b87090eee1d7c96b448b8032122c3bf841b09b24ba2399cbf517a62fcc5da842f0e09122e399848b25b9465696a92e71f1e34147fdd19518013e3e5fa87e717e5122e801814d010200643338c1709521434282841b090e122c3c18fbf1f1e23343574f8f80d6071c2b38f8f236a42d41058ffa8e674bac96e87750cce20249698732a5db30047ea8bfca5c34b845cb52eb9c9e4ba660b92dca5cf229c5458a311b5e1be44338bf6a5cb34145fc52e397fa2dec96f8bf2a5c330145c08bf925bf07f468252dd810602041df52cfa59e2f4a96dcbeb0c6a2f5296cc6dd192d4b5e12181eca5ab3e1c5fa86c517e54b4e38486d70636020c00c88550bde17c443084a9070610640f6877d04854b465ec863517dd1cc639881eca59f18d45f452cd90c62152965c33f068a0d4c06f52c98d7e3412963c5f3258b0ddc44f47338e121b5c18d80190832136426f85f30a320e0c22a873303d94b0e1d5806aa583120495fc4df08314af64308594a57731b41a4458b829a216c42885f10cca162c2c1800f1eba4aec1df8388a577003c01c8391074a06040c291ad0ace04bc53092191e394ae603584b11c814ade17c83be8213068c056810893b710bc299846b13b625e2661c74919861ac295ac6d10b2a164c28983e8836b06d43448197023108ae11592b38fd61c8a927c011249d4ac61ff8dbd1a3a3afc599cca71b4215645998550a55f44ac44d4ee3862a3b8a956c3a717554aae8018e1b0be94a968df8344a33f15ac05a919ea547185474f88970f9a37cc0bd81852543400c2fa8e1b0ad50bae422883f05d60b143bb8312a53b39842a88535179d4a5e42983429bb31b644068dd8a5270c6418b925aa51f16848c3528d8b424a1406c856709ca34ec4b3928b84220d1a942c0d91f6d421609e9084a507342c673866d0cd62cea940c8c522e149fe32c8d3ca4d7054c0434c679016319a6f7c59d1bdd499e2b48ae301b92bae32e8aea9a0f200c683525b889a00fa184c30924b5498e2268744a4c30bbc422525f893a177290dc8972256486a92dc1ad0a2e0bf4927c00f002628aa184c517035a0bf4008425d91fa0c2412e51598372456291ac811101e2cea911c805100e2cea168c847107e0b44189520792ae240a227c44d089e003c01f52038026003c008801aa3d73ebc03a872d0b31478636e86db007547662838450a3ab013c2e181329c1f195470751d190020c3c4214959839a0b8c15889588e370b940e9871b046947266eb868aa37f0c6418b8a2aa36314cc53a41eb8f6a1ec40f582a495bb1fbc95146b995ba1ae253fc7e70d8a29fa44ac895236146ce1d386ff23630d0406a8c20a33b20e441682d8a33714d42fd8e5ea32717c42f7814d096201aa4acc23512b2080a8c6c3c51b9b3734192518590b6167c2c75037875240da4e2c61d138945c670f912b22cd45a62da877f1da5459e44c88970c46259a7eac7e71faa36028a4d1bb06d144be44d889722571f744b35113a09641f46b050ed95021af46be50dd8e7a43743a0429f853e0042874c817117543261c681a502b1430e44f90ad875642761d4806aa127226c44b83ab1be5424624f8c36a0c3231482b8e1f20bb0ea469d5057918a3f9a82ac33f1f1e0d127f5c8d31fd5267e4538da3133d2bce1608af291fb0af447e504d82b201ac0d2904187520a5c1c350398ffe20040075033a0661b7c37089f6a0671ec43db82f70ffe3c8a60ac84f1829409e8138b790ea22fca813c7490eae2dea02cc05921393ff602c90ec9ff701648974feb80b242427f3c05920b93f8e02c912a801301640044ecf80b23b3a4b3c05912cd1f3e02c87ce9d4301647504d0d80b234326d8c0591b613a7e02c8e9e837701640dd4e6580b2399222dc05908b5393602c8e4c9c9701647254e4180b23902008c0590021003e02c800e802701640094d3b80b234ea6f9c0591be5347e02c8d1e98af016462b4e1f80b2387a6cbc0591b2d308602c8c209537016454d4c8d80b2323264dc0591935013602c804c809301640244c9580b23252035c05900d5310e02c8c429837016460d4c4980b2312256cc38d070e069456c4fdd8a6641ca7edc5370a7231b27ecc74903fe329416083249faf1da440284450e7d3ebe02c805b001e004c008803f0e7d32e6401885d19721cec22280729f431af43a486f49f171f1c3da461780b2185c309806a9eff060c2b3413b920604ec4874f7b85a6087a7b1c8cd20613d8602c896711320b541a24f5d80b2004c8cd4f5780b2199c3348fe289cf016410a92410e22139c8894f47845a2faa79bc8d514113cb667b8160874b01641d24c7f90a6213c63f86d513ed3cae02c8c1b0f653c9602c806b153612b42f746fd903a1bf2791c0590026467278dc5f71a0217bc789c17d167d3bc6053810291830ecc1c382f711813b9e0d690389dcb10b428f84709d4708b43a686bd03fa1be47518a2c9db7) (ReplayFast.packedGroup 6 0x4d063bb878308354cfe5eb863517d90ef60d683bca67b218442a831d063638828aad15517a54cee5fd9339a2c62df2998c3090c2a4cc2981c0832605087618d821c99a7214c3708cd2a66f1edc3d984b50fca229c9275335801e021c791916314a54cce3318fbe89070c54241533186124c968a98e18a64306a459d437f95360ea474f437386fe0dcc16c502597422db45d58b99174a2e745aa822d0c6a4092788c55b1e214c662f388b70f6119ce42a8673063201e2988c0e9175518465f88bcd172e2cac5b4438187020ee2245c61100d50e061c0848b035a194c458866700264c0e9708adea5fb214418b83191c414b1e5e492c71799122e1c083e309160c2297ccbcb18022f645fe85331cc21b14775526f97962d9c5ca80c324dd4b1e7468bc6a4fb061c0c48344a4c32e740778b5487030c2430a83810612454e3ba8e3ca00703a473dcb9b25a628e2709c517002534d607492ff26062e747098ba099a702cc03c4c3b932e36bc4348b7f183331745fe4adf85fa498251ac591167e17da1c0c3090c2a0e02509c77f083525ce097835a916b1aec3a292d4877b02040d28e1b0bed0e061848e4f2616386400b83810bee0ef41dc48b392ce3f82413cbc510fe2fda2f9ca3518c634b453c8867179639845ec448b802e0e042fb43bd835a22c445b866724c2004a1c0c17d034a055a184c747091649f41de83090e021c2498085f3081e4c441c08827265601f48a94827a32617c414d83770f661eae41382d887030e0445b88b50f660dfc42a4381a32617c414d83810f6622cc6ac45f386121dd42f981ad077a49f4184870126021eac245874726522b7c28b801322a51eae1848701077a49f42f988b7116a1ecc1bf8d588be70c2480185ee89070e941a2430992e617cc98883bd09061eac995927d09161d1c18484070efe4cc2184d311265618a48fd8adf0bea1f9428b83090706004c3db8a1d1cf61aec42786d9010e22b45458f6f1abe4c7c90149738be64c441de84830f564cac93e848b07de22c445b86630cce194c6058adf263201cc97091fb066e121c0438a0d0d7a4bf45098a0c8f5717cc1de927d09160bf417a930112e62b7c4298155096247ec1c684870ace034484e44838be64c441de927d09160fbc2308c65232617c42f7807b141a01f414d837723f6121c24187ab18761ecc35d877f1eba334c69a8c1899a7411c5094c3b945601ec03e87470fca1dfc7ff8f5c8f57122c93e83bd18ca118403d807d262217c41bb803f23260a6c01e85ef07de1d1c19b80870d7a30ec42787ab117230646318a7910da37ec5294c198e8e1be40f7919c95bf1ed41c185f492e70bf4605807a877b2b7c60c840f09164c4493e870126020ef44b9874719a6454e3b98e7b801e4cc2669d31124fa2b7c380930109160ef44b988b1116e194c3d992e1054a0b1442243bda60217c4669815700ca39ec3d987fd0779306693e8adf0e024c042459153035a25cc0098c18a2a749f456f87010916118460cc7751831334e669800e98334ca4963841895bf4be498883bd091649f456f931125f23064009800f141a01cc01f8337010e1af41f792f1116e22c432992e122a6121c50992fd8efe294a509c013247a003c3a38d0510ce29f447988450f060c044fb81fd235a461c4ec8a12a2a7454c990841aa5e317bc2f891fb25ee4bc297cc48b24fa2b7c98882fd258a454c24384830ace4bdc2f892fd07712b7e72792f9258a2b7c2f789730a2e46e4990c0691d2d2b7e7278adf0be94b1e0348eb2a58b0bf48348e96a4fb122c9628709264249f49928897113e0ea41d5806b09b24b1c45883bea66328ac3148f8914a54cbe7b88e8ca65b319498dd31b0bdd4c9604182f505de386c90285f500f60ddc0a6840d26494cae007850f240929fe5158a61003628a450e8a110a6629fa8a8cba522a22db2994c4d907c61062801c4d907c6400a865d0cb16e549f693e83b8a64f0dac5d4532585b201aa551cc0518022eec5ec8bfd1d1a10bc7b8870480a7014c551527da4fa22dc99086670ca64b844589261076d4c8e9698b9d1e1e2d52990c0811c364be28ccd19914e54c563628fdc9ae335c472d527d8be217bc0d2927d1c354b169629314a61f4c3c545531f8b3e388298dce1b07c601f298ac5f326224aac44b92f723c6121c8fd93150bdd2d2e5a58b829bab37545c8531988f20f84228530986a60d02970c48309be14c260bcbf918061afc97045f3a61217ca438c87110a917ce72792f926320ef472792f9182e2b7c98d85f295bf004c0078adf083d46c621791b0a63b357444f531b9162225a98cce4f263217ba97bc0a925ed4c6617782fd2616211498ac8b107714c362ca8676a617120c26f842095df3414983448b89164c44008930b15de4b1696292aa95df122c577931100220bd417e930d0dae105420b87b31c3617bc008931507714c5e2c08450a62b0bbc17e88b10ca64c4e2988844a62306b40d285f0a61b4c2c986530f94621be2986c07f15de005498684870ace4bdc955530d80fe006400a841b00ce055c955530b8dc24c02577c48b00322bbc98586d70e124c340088153035a17cc70d84b120054c3618d82f9053b0a740f6530b95de4c26727889f06ee17d2983cb7917e62fd4982ce8d1ee23e5a97dd22f17012bbe97d877515dd4c0e074886f1751)) (q (ReplayFast.packedGroup 6 0x38be8208221187204dc53f8747113e18a41f78391182e38bc5ca8c0116fe2fdc7838bfc9c5f4b547178f811baa341497181fd0fce2df2820c241077a0c6c184904121f50a7629990e4826f08841208a7f0e8e1c0438483bd002a0c6c3bb8775009e0a747f5889f07220ea41d58e6521f6494c99480e10bea1b3c1be81ed0446484c314831b0cee0d749bf8137222a3e249765115980a2e5c5e6921916d10a76120831b10aa445496b86670ca622bc970829ca5af0c6c2f790fb1c360a5c04192d6a1f717bc2f884d9029a01aa1dec22104821d1c99686291eda48145298a111452415c87d8a2a844308843af87690ed60ef2398c3a9113d08861208a7f0e8e1d7c3b4876b23f6106c955920500d208849cd831b0dba227c42a837d0e614e760fe8cbca7370fbc1b953998a26145c3a25397852e07b2992cbf917023a8c5cb51f397fe2e045de8bdb23e62da2783c1fd0fce4144783437394a6285c50689f706e628a2808c2a3071d29fe1208309062a4c9453f84e50ac2185c1d2901109054e563f293939c5e28aa9c8c7e51c5d4c969928a7ea6ff4dfc2f75387868a04ac19f52138106090a7c0cbf71f1e38ba14ec011053a416c17688449d7b2f1c5b88c5317910a7614e801094ff1bfc1204a1394fe294a285cba316da3a8c5d2424184821d9c2858241270e454c75e877f142647ec033806909ca484c2cf88750bde17d43678f810cee005477b80830ffe4e42587c083161d4e4615287b4a42727f42b3450b84824e1c2d8921322a6142c3bf91fb13f93ca67948b6aa71f27f49558e1b271b020497b538b98ba2daa75ec30904824e1c8a98ebca7132fcc5bd8a8117213af642b877f1426232401391fb00ce3af445d86690cce202c30553878482454c3bf841ca2a71dcc1204edd868a0cfc1ab80de8483090476e861522a54e1662e8b70a6f7108c3824edd84821d7c61c937b04823b746028a3d98022ff43f387470eee28f45bf4edd98724dec120889f0e8e094c76e841712ce1ddc684538383b2229a76ec7750e8e4ca43bb8edd17fe4e068b18b80a6ff160c42a537b84821d7c1208c390eee225c44f877507221c2438083ef0e8e208c4698b030f66136425a932905020b244b38e6502f606142f891e30c524dec5d48c05259a22a29bdc86f14f229c453e8e2918de369c479922101d22e645b68ba1174a4dec2d0937da0962d529bdcbab155e18a433b8b9d0316398c8ad91f1085e212c29f87f115061c9a684c0e91a114de699c937790ce4dd65388d0f1d1928f651e8f969dbb3b74981d30311514dce6008b7f17fa2f2c5ec8f970d8a14cc6cd536b98062ffc5c0917d045a1b149b58974a6e33a345f5536f8a26114a67dccfb212d4db6056803a9a1321a46849150a6d731bc7585369a5a230128bed17d17991a6e34d869905d70bac3d9536781ae159a016c4b500594d965d0863517394d8e024835f04e94d865ea8f0f16c54d7e5eb8f0f16c94d761b38ba0a22b19a404091150be2136470d87fd07054d6e4739108a6b333ac555535798de39629aac35d02594d4e2178e58a6a32f1c5df8e6317594d3e061887ca0ff41fc59c534da40e080254cc075047a2a6263bcc7710d134966928b88a693029c01d4a8786c22a1a17bc7b105ee1eda9a1c20503d94c360e38d889c27204c14a87b288f3054403c43818a22386a120c747048221c461c847926821e0c033806909b2107470985f513fa1b3c44f862902723e048f19075072240e434d81eb0f6a020c14086770b420e041b68ba91742320675b8b5486db22a483b836c87032eac602838110cd11e612083bd0ed211e4243887118721d1c83a889f1046234c986841123c6259c0c283b122860b24795884f190234d2986c871083e393c03380690bde17d436787b103d63e04056884f01064c32998c8a7260730ec54552cda0ee0da2640c595014e388214fc6e1053e1eca1c1c14702a20e0c0354aef98f2468a4fec5ef152a17d21ded1fb0f0e1fec6404383a28601e2120c871077a27f42438f33083e01a472785f500ce3e0400a82a90ed21b8c0588aef0f060c2412092cd034e1984305889710460e0a978cc0523332ffc8628b809e674aac8f18a95834e4bda4fec871077a18a4577874723f6106c20e85f500ce227c09c8f81072202a48f189fd0ed63bdc2c1886293fb27f44548a8b151236bc4d0886f264d27f65fc8bab180a466497d4133826e2a544fe8132877b17bc1de8e4e9c332e8c5d38b4b0d7e1be2709d1fb083613942f74aef987221c630a8e188c17003c0ab450b8c1638621dec5ef25e2020470d438390720bfa1c0cf3306dd0dce0fe92c886132bbc3b9838115de4cc41f283091c26185c3058383077a0f841f1850b077e1e04177930310e208741b9450b87664d0c9a48c930a16004a709caef061213943bf8420843b0c5410e4a138ee6284a577d33107020e0c1de8aef0e120c2454d83a91c2631041df4e1385ea0bbc16c438387ca0f8c3db930118160e0c2fb81ad1c254d2e430858ea6930ecc333801295df0c2430a933107ca0f8c1c0830915362bbc9a3c29b0f6d2bbe1c083091536139421087830ed24c2c99883e107c60fbc1de83a926861d1c1df82f505de0b640f78aef268b2fdc6028c0116fe314c5fe4aefa5aa2bbc97245198a32004a9a1c3b3076a004c33388090a31) (q (ReplayFast.packedGroup 6 0xea4210930b242a0c243c184cb1131146696a85f30a32219c53c8c6f1ab2209c43f87ad0df114665fe8b7f17ee3e445ca44cb9046146426548f5904e2f4a384c85b0b311c061868c8922a60f841f18017048204dc01685f90612186c30785f7167e055c0cd87011e3610242e1801707de1d1c3bb881f118a310402788bf00120e443f280e1025e49bc4378a7918de356443f88f5178d1c06120802d1912454c6e8870900320f8c54d80170c3604dc2fb815700fe218c3808a9318620b2444c47018e121c0415584e5142e22cc8ce80089ba300b427287091912454c1f18409002e186c09b85f702ae066c59f860f07c209042cc8a3510a2172c6e880e10eee38ba753c86714e629c44d08d0f06d6392e5d38bab1d1a2e92717c04f26a937464b393869ab32dcc5ea8bd7045a4baa654c85b195132263848241026e00b42728775265210641f085f702fa054c03583a91d3e20dc41185192339321e0b78e7c960f08b45b848f591ea28ec6378d1d14f221bc7308bca91eb2c1c47a8bbb10fe2eb2583cc0110fe2f221d2c483062a0b1c1d24aef8d7a357a40fc7fd1815146614985188f5f0b243db4137826e0c3601684e50ee61dfc30a842082db2dbc62e8bb6826f207c186802d048213943a3813708421da43c1816d26891a6e5fb8c5316fd05b63148f8925e104de40f830d005a2a6c09b869b0f5e0b6c156860f048218a42fc874708121d7c5778ad316222d245f78c01179630145fe8bbb11521b147fb8a8f1f4643f488d816d0d112bbe3af87770c521d1c981830d0ebe1ddc3a3919894ff0ea4643469b861a00b4120881f026e13942fc869a861b00b43078a9b026e199c33488c525c2004c405830c8d3718a41f787470d3610843b4878314fe4dcc6024a7f90ce29c468788a917b621fc5e6469b8c521d1c204875f0d35285e4318fe0903f04dc1f28019005a179c618881f1d6622be1648b031131207e14d8a9a848318540164137805a17a427285f906120fbc3a382411e223ff44388a9b0c2a04dc40f831d14c2294c710887f0035207e18d8297071d1cce96a87328f5f198433280128f570c5442a473394623dbc37a87328e4b1c9471d8b928e4b38ec86c8b7c8d9f2ee45be8bd717262f2440f8b64805b3a9c016437b9b1e28b210ec37b043a0b6204acbb5178a2f4c8d88bf2805b02541f185ef012a0f8c00b802d0bea1b3c98e469b8bda29c44338aa28bdb343c6d388a9177a2f6c5ff917d1cc5162e42e90e8880b1c945ac402da0ae02543d5840507c617d40a685ed0d361bfc1f2802d0d9e0fbc3a3858b0ed6227c1bd8feb0f5e020c81f86768f5f05349298c17009e005c0708629002619842e18109025e3e245fb8bbb17962dfc5ec8b95103e2d9a3d6cb8703fa2dc23d5c09507c617d40a6869b0bda10843b4858a8d37227c205909c8b1702541f185f5029a17b437f83e5005a18a41e783ef0e8e4b542c584c1080a102c44f83911fd61a6c5698b11169230046028bfd17ee2eec5e58b9517de1f9c4528a8b15122a3c5188fa3194e1f4488d81f7120610ac46f469ba5aa18a44348a7314f636f47d18f89169a2b5c58a8c03179a2fe45cb8bf125ca446c3e881f71206463c63b43bd877a2ee22c5c09507c617d40a6858a8bdb10342c5d09d113d132e265919c874b0e941c344cb843a0e1a1decbc917f62f5c175c5331cc508862848517108900b6367802d05ee004a04acea7012904de3808854812b0c241208137077a132c3148747044202549a084d9240a17d4529837d0f6a1f943fe9392812b08841848241026e0ef4265809514fe1d1c17544cb884e17b43d542eb87220bac1bc920514a6285c4fb939d14190de642985ed1fdd0bae17584d92159088604a83bd0c5204dc110824106120fbc3a3841d06f24d043c184d9240a1b3c52989af13ce01ec5088a1d141a01f44348a7914e238a46878da7115228ac33186532406296c2178e0d23e2312c235851f18e9107618d900686f302541de8137048229fc18483ef0e8e0de435d8853070e0e2477387af02aa40cc5298a1725be28321bcc221012a0ef409b824114fe0c243a383ef06f2132c20e43798c520fbc1bc85ed07120c7420e4095826e02548de4379a40a1ec49ca8a52812b1c041de813704820c243a38775012a0bac26c85ed26521eac17585ed0c520de41c7858b053606ac03c806b030a02ca1bcc31d06f2294c51593910f65162e17585ed005a35641c7829b05421eb4035932b0b160614583869b0acd0bae2fa837d0f6d0256380802d04821ff4334865309961ecc14f92e100f602546ac88af05d51eae18d9010899719a418e815509964caa1dec5ef09b24d041de8a7f026e09048c9829b0be2054c2f784b504420c241f7874715de0e1c6e8821d0f552bbe6328c8905a610743708e4b20b6004220eca53142e283450889f710de07f457743bd848204dc8c9829b0e021ecc38487ab026e09042f784b50be2054c8c9829b0e021ecc56d870918ca1d1c644939714a621bc5388d0f00f61c043d987fd266d04de1108c39077a04dc96a824106121d1c82086291eda17d43678e2f0f06107444f8ecf06fa3fac41188391e0e00443308eb11f122a8a7c0c1bd078d3ac67588c049e0f08dc17f4eb190d229c46d38a7918de2ef45ff8ad7169a18a433b8bdb1d6213b470691f118e9) (ReplayFast.packedGroup 6 0x14dc6f489cd087113ae5bf8bfd00362fdc6298c008177303c29181b70d1500c600d8787017600c427587470c2a1f1c83a802d113e18348f4856b11a6061403583a91a69184e5c1928916d913ae3e484b10a56104430984ea9c23022c04683ca806300c479a4ae581d22e8a508c00f1e45246629584ea83f707ec81b92c28c1b259c44f4493906e124a0fdc389070e05347884031803602ec3c384590e8e3aec56a891916f62f1c5f5886714f229c453e8d7f1a1e23cc31d8acb16122d043c488a70062267c0fd916a84b71f1c650829b075230c44578a110dc20c6c243860d24d60e32018c63b133e229c183916b05ce05ac1e589d903e6096c33f803111ee23e48918cb111b924663148ad50e8e458c5538ae5163a2dc45bb886714e2343c7cf8b6d00de229c3f9886714fa23cc5398dbd0d7a246447e8af30ded246631d8639181e246453e88f314e2343c5398d1d1f2238446c1805500063df406391649f3f1f1c650829b075230c445789f70dc20c6c243860d071a054c7914f91914e1fcc607890b11ba25f4185816a9efb29ec7d18a731b7a06fc648868f09923e827aec5230d1d3c6e26986f49e230a6c0354035806e00d43934ebb80361d1c5f990c516f1393e3e38ca105360ea461888af141a1b8418d841d090e09c41c681a50021328654d919295ab183c56a4a6f896213aa05dc74701763e2252ac74707de3df409b4a4791ba1bc465049ad858e26b205dca6f16fa2fec00d8bf5159e2c345a28a5525aa1e1c22c874710ce29e45388a7b14fa31bc6878c631a5a23cc6e88bed0c6a2f5c52380bb1791291e30a917123d220b409b40bb8c7618e431a88a70fe6243c4e68a9701762bcc5234e118c7602ea54bc005044e10e43934a6f94aa006c3c38e0d16f62fcc83c8747152e29ba6e8c60f11a6486a537d2d517e6219c5398a711a1e308c53e88f3178e2c2c5374a978c2a45c441688d3005a47a496d4a6f914e1fbc6d18d1d1b7a3afc2158dd10f761efc54b8e4f140229ba6e8cebf1b462b2c5848b411c761bdc1fc898911be057c4878c211c9d2a5e45387ef1b462b2c5848b410b9a1eec3df8e4f1ba10f6627e857107b210e252ac01b25aa1d1c7088b45161a2b3c5fa8bfb17262df40fe886914e636f437c928909a229e46378d7f152e29f44798a711a1e3ffc3f88af30f82294452a890b120e00ac758c39f078d384600d92d50e8e38345bd8b9117e64a240fe87bb0f7e1ef4434802d14e637247588bc71c222e42758c6150ad6227c05a92569c2321a45388d0f1ffe38444544ea7818a0e7c1964e118fda1fbc4348a7d11e629c46878a731b923844727c02b0c760f1c5f583910c1e3b5a0e2c19b02ee0712725c52f0b461aba708cd5114dd38363a393769ba302ec3254d098b36158a61dc0e5023128f65d287e7174d285e069856a8037006c50b49f393e6085c54d91bc93e70b4c3e686d3041e259c2588eb291eb470c1a58193014231b21bfca4d1519006e54987d700360dfc47a86d30e26085c1078a9b1d6646f4258896691eb28f43eb801b04a61ddc3a388f526f22d045848acb16f62fec5f5886d1f124cc461d8a7314e218a431a863b0c721fbc4d18a8b1a3a308c58589f3113e17c41c88c8982723a9a4f9ca9b0c2a0ab4963915d1ddd23d68a88f711c950dfe12987d700361ddc549874711ea1f5c369871306fe225c74f82d3153523d668488f484a71f5c307825288ff166423f85928a4b23a44f9852484a3268c5458369114e0a041284c55832e315263fc6c924a131ee08580f898ab064408c452588de11c42648524837306e461b4a938e0e04da52dcadd1cf928d6706913d178d207e3338c7a803700b400d86d30e26209c184837f8da61ddc4118a770f650c261bf889680371ddc97f87770e8e23d440f8feb0eea1ddc3a3881b0dae1b544298a350036319463f8a29260a284200dc3e90c3218547cf8309003528d6040808300fa05546328a9b077e491240fc81f142f1ddc97f481f8eee1d1c40f88f597fa30049828b7e903f1ddc0168713104e29dc3a3881f041a076c54d8897113e20dc4118839075601ac27584a911ea0ddc40d85f09427343c6c792db1d1a4cfa47ac31b071e0bfc0a98010903f00b43898827103d22be18e8eba904f1bfc10b8a9a903f00b43898feb0eee1d1c10c82d3113e18544378a711a1e17e40f792c710de29c46118d0f14e6372468e88a9114e368c6ea933b1b423dcc3f38b4116124b6c2b7929f214d1c1630b856b1c22158a380c00f1eb909c640082708c1b4c04810448b8c1a122a2f9cc550431153605285988a33004c59d854c890f12d43ff87b08893158c2b580d90b91107e3f38fc880371b5436b8a13003618d452d4309909e0c242cc430d8bee055414b8293007e112412043098daa1b5c01d42ab97fa1c1460042418026054c2fb402d805a185409b84e504821da421042418ebe04de18682410e0200b427281370842121c90a85f906120aac9998421083e0fbc3a3881f118a1e0c45f80090fca1462265c3a918810aae12087011c9e00b4272841f026e17dc00b861b0996055c03f860f242a10842438a35153646e42fc82ab115e30c2155c4210f06107c00c83ef0e8e4b5415585f3104e00244b3919d03de1be447a4827a0064be2265c2410e02393c01684e5083e04dc2fb81531536))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3be473682bf07b2181c30291048227219c5388d0f022500d696a82470bf2186454d860f0c2a0ab44338a711a1e20dc5298a711846343c53982470b9a1ac401a88a88d6336f41238b4116122b2c5db8bfb178e3afc1ff8ef91666121e51c927b070707341a4403594e2343c08986b114f231bc7148a7307fe3be49108a3926ea00d46de8cfd13422fb45d383830c7218ec1908486906f219c5388d0f25aa20dc529cf8f114d269e81a8e86906f29cc1ec8d1d1b7a2d045848acb176e2fec5e38ebf07fe3be4599855903de2e4405a848287b329c4687811307b21ac69ba8bc887b329e4637803514e636f467e8e291a3a0ffc77c92210ab207bc05a8ee326ea0e0e68e83ff0ab22fb45c98b330186161412dc52111f23aea089ce8d177102b6018878300361d1c3c487c7005a02b40898bfd17ee2eec35e825b070622a45458a8f13163e8c34d8b9507b22aa45e543d994620ffc65383d90de91a6e3e3802d0c1a39ac41b8a6e87b30afc5888ad303ee25dc891853314a22f643e0864f21fa2fba1c1c61507b22f2a12dc0310f06044c5dd801b17ee02b43e3874704b62f2c1c18ba907b222a454489a10be217bc09c84b10c1a470c5ca43d987fe2d2456987890bf22a6c30782ad17de22a45458a89151e30bc1418fa30ab243f4344816922090e0e1ec8ca086470ea414d934710a60e32089cf35015b044c0568ad525a102b600d811317ee2ff431487c700621e0c19184610be217bc25884b5014a41d44118383053e1c04529814b015a01ac2cc829521e50c8e3c18bbb0c52096c5e583ff16922c4456982470e8e17342fc8a9b0c1e0ab45f786390c760f645d4869b0d7a229c5458a89146230bc7b789a10df215642a886b1013e14dc24381cd11c20c8c062893d22e91a6e3148a9b04b62f2c3c18bbb0c1e2fbc31d8639055a18642fc86bd07fe2d245888ad30f8e1e2412387470fca1fcc8a1890511d201c4607893d123a295c4b8898506161a6c4d189a7146230bc7d186f90dea15642a887c1013e460402a8c9103ee23c60df80c68d370f645d482ad0f062eec12d8bcb07fe2c4456987890e8e173434d8b95072616141b489b30522000c1c991c3079206f40a245859b7a3f7c2c286f88d370f645d485cd12ce372c108919d05020a541b8836902720e5c6bc85f7028a1c0425b809900f10f6618887c704820ea47f74113803618a412d80310e8e044c5e283d915aa4b3a1eccbf30c52401c3148e4f174615bc4338a711a1e29cc4d088a717d218ec31c83d88a8b0e4c1e243d998462c1459e8ac706923f6c91c8eee822718a4089825b8f8e00b430a85f10bde227c23088970ad612c4411874307060ea497b41138e8e1e0c3e3802d04b6044c56a92da82272b543a3878307b2219c5388d0f02250f6656a87c7005a1e0c3a385f910ce15141ec863517860ffc43f425b8c521f1c12d86150be217bc2b1856b0962168430690b484b718a44338a791c5215bc3e3869b16122b2c5db8bc707fe401c5f5863904b6212c360887d147217e433e85ef1be212c421e860d139648345c8425b8c760ffc314825b174a219c5388d0f14e6268468e87c71df2229c5848b410c521e243f2899f05b60b9447884610be217bc25884b50706021a478c1ef0bf22a6c2ac9143016a0dc41b4813907220c8c6bc85f71722021c25b807906320d1234dc62910ce29c4687856f200e1514089c8a70c5217bc25887c70c1a17c409c886707b21af434d8a7918de00d45398dbd19fa38a44d087890a021fcc478863b1b260ffc77c8e6d24420afc48288e9181e360c48e8a570225364e2f881391736470c5c348f19742470c5c6454590ce0f6431486bd0d3629e46378a711a1e186c47888a715360c442fc86bd10ce29e4637803514f63e8c3e387890b9a1f9428087f32286364c31d8545011e022c347454595360ab42fc86bd10ce29e4637803514e636f47148a710b9a24144748c0f123a295c0898a6101323ba42a283f508521bd423585210f81044e35e886714f231bc01a8a731b7a33f453d8fa31c5234741ff8ef91cda28e42ac87c10a72460402a8521192207dc2398113018d364e4338a7313422e8459c8bc30c963be40ca81ef06d60dc41c88d9287b318a435e869b14e626843e3878917662eb45cc83d90bde12c430691c517090f665388d0f1536229c156863b0c722ca435e8a7918de00d45398dbd19fa29c43f988e9181e274452b8ee907b246046f481cd1b561be426887c08d371f1c1208ca107520c4414d8f230d3622bc53050078c1e234c6d84089811e0224598842f08e10f7e21483de96670ffc6de8d1d1665400e2ac8551018a3b2a275c7cb09d53fbe14d88af1e46294a7cfc21125953e468fd856a890f14e493d81cd039e1ac43f9837106d224140b29108853f1b84243801110020a7a478c6df096e0fb44788e409e47081414c82d89d770114239442783021ad2138c4b1084d090636f84b7090e09c4120469b85b222bc0f782051df22872275c3a306220a6c10882d880631a6c3e3803109d5314e88d868511ba13c44a8c9ed01751a6e00d803117fa254434d8c0092a300c400d878717fa314c4a88b7e9a6b3de45b34c53805a2b549b48c530c2a47a2629cbf717962b545f7863b0c7218d45bf8b49162211643a386bd045a317447f899513321fcc7ef8c6f121e) (ReplayFast.packedGroup 6 0x2e040fe8bff0d7a00d4539425b8b6e461a120c03100362fe45ff86bd048209c41bb8391180a1d1c1ef8b9721ce21a463b8b8114e602d46de8dc914aa3f642b58bab172e1d1c4348a731b923a243c18bbd162a2b5c5a68bcd08c22b545f8825b0c0a1ac2230cb1515ae2d346018fdf0a964ac21efc2410062006c5fc8bff0d7a09c41bb869b072230143a38c890be107ce5f88747179a219c53c8a7317f21af458a8ad7169a1e0c5c090af08c2181c73e83df25ca07cc8918fde87bf15247ef4377980a17e430a86191536183c4b382ad04b509c6120803100362ffc138824107560ea479280311536319451590ad0fba00b41d3801b0be21c142f78db106fa0ddc0a987870952208c41c8f07249d09c685687dd07560ea47928a9b18ca28ac13883a707be3fac5f842419dc2090472a84878062006c5fc8bff0d7a30142fc861515360ab4243825a88c31d1c4338a7d11e629ec7d18a7918de2c5456b8b4d08b21e0c5c0822b08c2161447cc1bd115f0e5c1e345859cfa237448589ed036e3d7212dcbf10e8e2f344338a791c5229cc6e48d1d17562c5456b8b4d172e4c441c98da115023a24896878324322ab40fb8bbd0b0a096c80144878e8e30145e6886714e2308c15685f917f22ffc35e8b1515ae0c844578787177a091c1ff84871df122be3a3886714e2308c3c1883798ba2e02120cee100622fc45ff801b04820a7c44e83df1c3e20b444f43df972e1d1c5fc8c03180a21a45398dbd0fa2372435e8b1515ae2d345e68ebf106e181c73e88af0f062ef41ff8ef903ee448c43e80bd0bde30cc24e83de915f2e5c5fc8b81182e07f42a78328906f3014601874710d229cc6de8bf91d7e2e5c3e88a7b1f4629e46378d7f1b92347435e8b1515ae2d349588da1106d227637f882d1fcd0a7e0188c0300362fe45ff86bd180a2c5456b8b4d0e8e17e430a86191536186c3078bcd055a2fc44338a7314f229ec6de8dc91afe31bc7d18ebf053e2e5c89b92b1106f2ef43c18b81182e07f411583f908c23a9c05dc6bd1cfa237454f89c9186627b405d8637152d0a7e3a38031179a006c5fc8c0510ce29cc68e8315053e0e341638483016a15641ff8bbd0f064bfa14fc03117fe006c5fc8363179a0ab4602874710ce29cc68e8a7918de29ec7d18dbd1d7e0c8414f83150d7a055441b8f9f0f0d20de190874710ce29f44798a7b1f4629e463782ad06c62c5456b8b4d08b21e0c5c0822b08c23e0452344618fd21c8427e8c52853f1af458a8ad7169a1d1c378911b129605bc0de85530ab21a3c1ff84f30a462ef44f587831392448c54b8b8084831f1c14f8a9b0482208c44c441d839e0da214fcc6508c228ac151831b083a0e340d2814d18360a7a40dc31b0719090614d8241228622bc51544278c1e225c417842718411b8e3078fe68cfb3ce437c45838d7a07f47cb803514750f6617a83888557185470f8137a0ea225c6108c5702f64a82089c0132479037660d880120d102b60fe8e35006b36f46e489311fbd00c600d874700621e0c05692d5006a2ff45dd8c010fce044c30a83d90c52402c5458a8f125e3dbc7d182ab1abe2f6433280dd0cfa04dc79992ab105a160c77b8d5d1c3d19f63278bef0c52158c2b585a1016a2d9c0df868d08c6046a06ec6151fce20b4016889f0dfe158c2b583ab0b06168406e86e3063a21521ecc1130c2a02b401a8c0117fa00c43c1801b0e8e17c42f78db1027247ec416889f07220f645d481d91d190f6630a85f10ad6158c37f90b50b422a8a089c0ad006a30045fe87e700621e0c5dd801b17ee2d245888ad325aa091c3a38bcb07fe044c314900b1faa2a2c5448a311ede3afc6538e3b1abe07343df8bd90c9e206c5f741138e8e006c0188783015a00d41ec8bbb17ee2f2c1ff8c0117fa2d245888ad325aa091c0898ba90cfa2fbc7468a8b151228c47b78ebf194e38ec6c081cd0f7e206e358927b1fbd19f65dd8bcb07fe30045fe88d31d1a2a2c5448a31134238ec3dd889c82271d1c00d80310f0602b401a83d917762fdc5e583ff18022ff43f38b4916222b4c96a83631fd62fbc089900b1faa2a2c5448a31185e292475f8ca71c7607343dd87bf0dfe2e542f79003093a181c4b487a282272f2c5dd8bef07b22fdc1ff8c0117fa1f9c5a48b1115a64b5412386390c7617c42f7814d093a308437f8b951d1a46545458a8903fe3dbc52481131b021e8c6c182e3181d0f665e58c0117762fdc5fe8b4916222b4c12385f915360ab4089c3ff25aa3a348ca8a8b151228c46178f6f1d7e15446c08b33039a49ea01ac0350e8e206a01ac0ad00361d1c01a886717ea4dd45f940358e8e006c0188783015a00d4089867d07b22e92358c1f716663b347ef467d9c1a02b40898747003600c43c18035174e0f662f88db10272298c4168a73113e26848fe41138e8e006c0188783015a00d496a824702262fec7c48bb718ca1d1c1ec85f10bde36c47f5814d23f620b496d85630ad61bfc49b43d995962c245a08bc707fe3be44338a7314f236f47148ebf1cda1eec3df86ff172207dc5998feb17d6181c33e8d831cfa11cc47c9123269e0112089c747003600c43c180ad006a319496a81130be217bc6d88feb029a47ec41685630ad61bfc06e88670b42284c53841138f06091c3a381131fd6219c9ba8a731b7a33f45a28bed1792)) (q (ReplayFast.packedGroup 6 0x33f61c98f509667163c0528b3299bb2f6c3f38bd6996737545cb4c8997721f9c5de4c659f1e2fe2629cbc90fce2f3260bc7e10c32225a599c5ef1e2617da1efc0c507bd2cbe07a80bd24952b564d1836a955344c45ec420d8fc608343894a2b96f62df43628b7114562dca551c51109752a5e5fd8c5d16f92a4e6f9889f0e260b4c1d84a6f97ae31845b24a6397da06fc5b24a5580321b547f048398c2a20e2523c17b00d528d630788c71b61285e1e283c705ba063465949ed89621ec2371c4cf1e35184e5c786bd17210c2616482a48063006c01883090dc600c43ba801b0c26199c3298f5710161f5c4628c3918822a6c30c82cf262525a646282aa8e0b31746388e588dc700c400d86e306131f5c46283088dc700c43ba801b0e8e184c31486670cd2198c32987d7118a30e46208a9b0c320b3c2988867108a29e45388c6f1b4e1f944059203001e021c008801322b62872309c0310eea2a4c00d87d704a623142658c391882252c54d86190c360b3c16985310e26211442786d51016009c30584bb24e510165e38b070809161654d87df211115363e386e2806300c400d88c5046e2f641558bcb17fa2fdc35e8b4916222b4c2a685758c522c9a2a7c2f51f16179c83a454d8036231411b82ab0e8e132c6d885f917fa1af45ec8bcb0a663f7c51d8a07132a2d245888ad325f2337459744cb918a1ff43e386e3117102265a08089165111fe008801314190ef62fc90568063006c0188379a0ae2a6c3ef84ca846f198c1de854c845729545da40bb802e12ea018c01b06f200c432980ad8c1e36c2018c01b06f208dc01884590f0611fc31486630e8e219c5388c2314e6372415592d50176285c056886714f63e8c83f8a711b4e29e46378a731b9236f496a8ba3155e2bb45d28ba717422e745cd92d30c262db45c18e1922363afc66e87bf04563fa42a785848177219c5388c2314e6372415592d50bf22a6c1568dcb017602b69c4938b015a2f147ee8bd2815b02b47ee8574815b2efc0568b728177219c53d8fa320fe29c46d38a7918de35fc5398d1d1b7a4b545d18aaf15da2e945d38ba1173a39ec5cd92d316da2e0c88d840107f2368466e822b017511fe018878300360de4155874710ce29c46118a731b9208dc96a8db11536372c1de90cb08fe3f745e28b870aeb2a045b8447f97462e6c5b680ad17050ef642f84a908fe207c013880b264100c600d837905561d1c4338a7b1f4629c46d38c2314f231bc53989a11b9208dc96a87870a9a27b431486670cd241fc1de89fd0e0a284c50b8a4714aa00c48f88a3526b23f7c7ee8575178e2e1c4b487270fd223d252acbf3178a0bac5e94a47975a2ebc515c5331dd1285e61c912b1ca900c64338a7b1f4641fc5398bbf17a22aec57c8b8921fa00c2509cba5173a2e649698e628e0b2a6c3ef870493fb1f9440580870022003c0099203143a2bbc50649ed80360de42a6878705561d1c4338a7918de08dc96a8db10bf22a6c15687df1b96252c38287e513da2fcc5da8d5f17a527b64338a731b924d6453c8c6f12d23f745988af917ae2e249588bae92d32f1c5df8aef1759252e040808310120edc45f4937802e00641f58fe08c17182c0098f008a9b198c42f84a9103e009c40585190cc606a40d2854d0bed24c68578902913b31745bc487d80860c2a2a6c85f08fe1532309cba3174a1af430942378f8e08da41cc5f125ee15aa11bc2370f06006c3fe837910721b8c40f8c390e0b2a6c30c831126251b8e37187049073183c83a4379918a006a11bc23700361d1c4378a731b920de4382ca9b18710de600d87fd22860de446286e3103e22e445d86690e0a179c61c4705a58a46b4009800f1d5e40cc5408a0c8dc701943fe884f1e560b24620437980361ff48a1829b18621ecc3da84b506f20ecc1da933486f3213c1bc80268d6321441a04237846e006a34dc85101aa4c22254c6631f7908de4628236890f03f401d43df817a2ab219dc18f03810c8e7798e8c849b1af4126429f9892226a126cca5155a1bd2120c5b70ac508de73a8e6a83e70844035413782fe06041a0411190a23da497e40319b7a329c0ff86b0803700c4602801b0c2a39541c88111105a00b409b919f172d04de00d86151caa0444416802d0ad6234c41c81f30f060904018829f067a285c306844901b20cec4fe86610cca012413a84ad249e08dc01e41118c2a04da00dc03103e61e0c5de8247048218a400d8bf917fe1af46028b1515ae2d343a38bcd07fe0c8c5f88ef910ce29cc53c8a7b1b7a38a47d18e6d223643f415f8e7d120623ec0888b9703ee448c43e80bd01860932088c01b00622fe45ff86bd03e61e0c5de8c05179a1d1c120832317e2219c5398dbd1cda18a453d8fa321fa3be415f8ad7169a446c48189571342091c190829f04022eac243811108390c8e5e686290c9e2f6c4368f4505d507ce018801b180a1e1c1ef8bf117f22ffc35e874710d229cc6de8a5503e6185472a8563072216dc138cec916d107ce00d803117f22ffc60287470f0e0f7c4348a731b7a2f341388bab2622121c34d8c031d7e07ca138c031003630143a38869179a0a7c1388b96853f09041d3889d1536179c2f4829f0fbe0c8a1efcb8117f21d1c43683df14e5118662b889687bf37445cb88d31b922a043718baa86ef027c064427197f2) (ReplayFast.packedGroup 6 0x372c68f912e9fab0d2c07b80f525752a7e3a68a9e921b14044864fad8e963eb2459d0ad116502360469016959300dc5644fc9a09a05724dcc43713713d763078f5c9f3f008c93d4f8f967647aa7b4c31523653d860348f609eb3181c7ac4d99862a36624a5c8c512950e9603483a49db7006476d4b4f8bf62d3a65cc7691971037603280dc9a0f21746834f39909e4ad2726c6e11c99083636b820c946b194c51a4f338a264c5a536c6d114d937d618a8df49a530f8c694405985ae016272ec1b71cb93c1606286071df9264e0db868881e7264c7ec800301e6457a77bc6bd1e093ad65698b1117fa2f2c5f78bd9172a30149b48533072622a45458a89151e38144bb89a11f46250c36386c9264e446c8d2914521711fae3f5823325d532be31a900a986304040dd88c517fa30043628b9517b214cc7ef8a071dd2261c4d8839316922c445698327064a354405e8c3125f217e46578bf71d3f1f5c44b4caf8c0a0e4c19380bd1aa20c9429981ff03ee39f461983c7086a19fc2bc4c3183de2d2458883ef155a2fdc3eb8714956314fc4358a731b923a2453e88f3072607dc76f89171f0203224c9c74921163f64882824c91972ecc5c28b3716ad21c636987cd0e1a3bdc387481f914e41dc8e1448fa5aa3f7a22bc42308d90b0e5e88269a0962d6a128cbbf18c22d62121cbdb16d245f47e84127974a2e845ce92d3058504861ff816c8203207c0dd88cf1562038c3698c1681c71f1c467889920ea2a6c1648c310c1e3d7450482cf2086115c420880105a621c407190190b82090c441888d092e213c4288121024e1edc0f685eb016600e2071c8cf20ea1f1c44c8a9b059230c44388ea70c1e3d7450482cf2086115c420880110920b4c1c8861b0bf2038c75a8caf109e1edc2f580e910a2213c42087e5109230c42478879092e09a40f68039207202cc0728db304a22e340808b9684a3232c4c98250891f2234247827e995f2214441835b091e09e412286e125dd2ac646780ad15612c964678e9f0fae305c44b86d515360b4c1678c0925822122558cea7119e207c0dd8ab11e663d742e08883109e305c5048aeda03232bc96a8f39155e2c945d28b9b15da2e745d58635164d3d7630c861b1536308444c8f45859e3cd279cd01901d132be6578bea95633a9c46781bb1562216c50488851b620d6c30c861b15360c446108f359092410c2984ab1903e233c0dd8eb515623a7c3eb8c17112e213c54d8883059e0b4c2e2884909023022558cea7119e3ccc0748a05940a2ac2799c8cf1b61281696a85f90c362a6c6108311113221041c887e51e662e245c68b53172e14cc31a8a049e67232c4538a8b131625dc193853301862d6a75acba1173a4b4c5d58eb516a936ce5e18bbf170e2d647408db318c1230e6be8326903f3a9c42b88c3192642f417e83b7034a207a60bcc170fae3432692cbf517723d445be4a55a4b2222c4b98d25072629545b08b5f16b62c645978ee912ee27e44d889871346422c5008ad126b6470a591cdad028929561c98b3716462f424b9d013177d207e40f84cb1b6217dc52a86190c3625cc25d8c2100320fac4598c408e13220c42d8fbd217a207c40587089c1731745bb435181de10bc1a88e0b1332212c9ab4edf8a7e3b7a793c20f1fc51c4610a84e70e2210248df4b2381862c8a161cba70c6a4392104c20905853c962df8f069e4708541aa8f1b9fc63c4e13f827b061e0912161c6d30f8a1c34387932905853c1e1ac888c9e031f6c38642098da61f14386870f2652084c1048eb29def4ca417bc2f701261eda558cbc3177e2f345c38b591d0241f46f14a558be217dc26d84bb156229524edc5330d7a276a6cdc849108e1f2c40c49db9b36276a384c8570b5214640d281a90e1217da6a4c5332145276e29986bd12ea318c1ff874b15de276c37a87e51a91037e054817901bd22261ac888891c706fc4da8a251516412c1e588e30d1e40b44538395072e0b842908c369ddf2ef475dc6bd1abb0ffc6724caf97d22f0c5f88b8d16ee2fb42c1c74d0b0521ee27484e11091109e3a98b78837700c407081bb0c2a21ec2b385f10ac605e40168c1b271d03860188427118602b4018878101c130b65c88b87171e2e246168b84966732bc19249739dee2ac2070cebb0062109c64988c3217a0bf442b877f11ae132c0278db10c32186c1db8b47033e069455880e1166622044b94b33910e04b42e24ab1802e2a8c2fb442780621dcc0188ab111a2109a558c0310f0200c43bf80311aba216c75d8b330b5a2ac26aec0310f0200c43bf8ebb1aba2e945ff8bf316f62e4496d90709dc32e8c5c78bc517d22cdc5b04ab195622b92672ceeb0aa12ac60748ce517362db45cc8ba115622d526aec031119e3574213c4271dc1357601888cf1d761d1c6ae8ae49d9b2dbc9238b849abb1af49888d5d01d217e45ce92d317322e8483a842f0c6a28f47e44ec9972e2ef45c0917d183d357698880e9173a2e6c5cc8d5d17413aee0188ea7919e372c54d912e98e3356463890ca9cf7366c6af4e7583ee285a727cd0f1c9d1c26052870891972f345ed88cb16d1393e4538bf8820f041c0594e3587fe2ef270cc3ff247d11fe007847e826703641ab85b9026538364768a3a9c173a540778f269b272dcc7a88b889af310bc7054b339666164a6aec6351ecd))) (q (q (ReplayFast.packedGroup 6 0x314c0938208884f33442138bb49dcb2f4c5da8bf326a62de2367c6cf17e9314e7f58236884f109c5f9470985d22e5a329c987064908de329885b01ba198c46482370e112c966298bc6807700fc01d859881c7216c2d48ff281bb3a9c32985850202198442d8b25119e037450480e30c32186c54d8f5d0a6230843c08899059e21143f2931101d23b945d240e39136225c6398c2102f617d449b84ba81bb194c2c281010cca198459288cf01c641d43c08a9b0bce0374757c0e91d5d3af675e8bc49a671b5c69943d987b20e327cec39125493cc6424883f05e20c4a78dc75326093c4e30d8c209e0f087c7894eeb844607bc13c4e338b1e164c0528e329dcb2db447f8ba29d9b0d5c7ce4ec197422f0c5af8b8d0726396a75ad04b16a5232e4658b98985317dc61485f09d53125c1f28b1e9ce3084c3874e33812217da709c58f014a17ba6f2c40d0e1936ce7758e6e9b27215c4648a3e9acb14cc6f247d98fb23aa26a4c065042e326a413c6d30f9a209c389802d0e1d34661ad888499af40cc1ad4c3b876a22f24dcc1bf187522262e087851111194e43280e10b0b233c2c28fe684a70f7c19240f781ee03d460842099d4e040432986510caa18a45c88b87235a094c35e86c50c2608245c942538202194c5cb8b890c5235245c340e184a603845ec8c0526d22ff45e58533137222a454589971c0a15e421a8bfd16922b4c7ea4c31842a3c6a070c25301c22c3c5ca48eb837e318476088ea961f23146e58a9b0ba34abc61c454f8da61742129c25301c23a9c592861284a703841298ea71721094e070854f04a529567a08b608aeb245c063454f820218a47538aab16422ba45938b8884a703847538b8681c3049c070854f0ca62f2c5ec853317fa18a412990a31809153e0938bfd0a9e1b1460086bd17ee1aec5d480e10642173475a8f570f9a384c54d8fe88a9f049c5e58bd901c22ff45888b4915a615d21edc54f18cd049e0938b0f14a908261ed8208961f183c4688b2520ea4b52104cb0f19ae1dcc1048bd718622ee266bcbd3176a30c64548cd705d52c3e5fc8c030ee608221edc7c507b5295607081270ca618a452a8bc717aa35245ff4aed8f023c1a52ac0e1024e194c3148a54943b28744414a5591a2183c44d8321112e0b5c1d8818102be0e443dd8b250f8e29545418aed17b62ebc5e98cdd07fe1d2c45687338e662a2a576c53312f23f7c4bd8a8905d62ef464488ac950716ec4b24a55977e2adc57a8bcd178a314c4568a8b1316265c4bb8c610a7a14fc0d04a1d85d222321edc8d50efe14bc71941d79cb62d82093c0e10c521734093884b14aa2c245f58bc715962f545d28393143a2ffc4548f5915162a2470289a1128615e41b5836907b645148d281d72171295650e86bd06422c9496a8ae50f02038a423c8471ff2210250ec8c910ae1aec59292d50ffa41d43e393191175049e070812717aa2f1c2998629143a428c5ff4a1d97aa2e941c98beb10ae2f1c68c8b63164a01748198bf316f63d445db4a139ce22da2502cf0f16d1090e0078013048527f6464880b117517b65408d6518b90b0e007801300222872125c3591e61090e0088a6083430c9419381f720f5049e07086290642090c5ce8b9b1742233c5928ba30586049c5aa824b14262e6450383ff0e963d9c6de81a0824f2e845cd8b9d1756233c93a85f920ea049a161cba310ae34645aa903300ba2e641ff850a84972c943bf80e315d9090e0708a830c520c841258b0f01d21e0412188cf164a406407185ed1eba26c444b889b072630840bd85f50a1e20647fc843b108d090e1908b2501d2233c3c080e3140a090c44d88a907222a2c548897711e614cc161424b964a038442b8a8306422954819805d04962f4c4c6cbaf0726364a125c6291506199c3348393131a2c145f4822b176a2b1c59e8b791eb2281c5058a0f085e1d4c68e8dc91c5231bc4798325189e1ae4393913b1cfa00341258ee5121526364648cd1186217e430c861b15363d9c2988c2116de310454082cf131a211463789fc98633344190889720ea30c43dd8a2d1d9a0ffc3924a55872629545e8914716b529562998a549863225c83a87bb248e28aa596c3931cb62a045a84a558726173452a8ee9186129561908ee9136244ec52a4a83964a2efc3148a831b662f345968f7111512c964678773164a4aa460b4b2d919e0c845e280e90f0240645d680e318a62bba541ca830ee62c947694a838cd2199c42b88cf156e2f0c5df8b2d0c522f146d99033175a10bc3a5805d16e22a04728898d130e37243dd8c6f21b626cc44b8c4113fa37a489d85e715360b245418f8b17912a0e8098a750a7e1fa4541405d919e0172819c77f0b823b4a6d9c3211b6540866d0824ca02f005c00c831e9863261c61850138a7a10d453a4c319cb62d7a070cc3102022ff407082538d7a094a070cc3102020384129c25317ed0386618810117522f645e58bfd01c2183c1c9853311a6276c7748bbb130e14bc72d86af0b7a2d9a808c0c50c0e154a803c0c50aa530c619085cd02022ea475a8bef1796132c6184fef80964c327e4c0151f913e3e4308f8e9cd31dd47344aef8e962bba669c6df19a53fa63e38c389fc70d4c946445ba546116a254c80d09521b64397858d10be22e4336807505ea1ee498084dd00e6389c3a24fe191a6) (ReplayFast.packedGroup 6 0x320a129cd1d1b92094c2a841e383c608fa018c051099600c216ac1db048906ee48188df01ea0d2a079cc3311be39f449d8287073205141b740e1858e0a9a018c2d512d200c41bc80e080630b544b4836700a206ec5e48acf161a2d145f68bd717f614cc587803110d62e4c5398a711b7a34746e48c231b4e3c1402f8379116e0d241a58bf5046603ca0ddc2d506ce01444b481bb15762cc457c8bbf17aa2c3c01886c5171221ac5398a7114fa36f46e48c2311e635441bc88b706923ba45e98ad104621d2475f8eca83770b541bc80510376123c4fe48b792962c3c4628c17109e320c45b88b8891f14cc462848f10d527f64b48ab715ea2f1c9748b0f170e21ac5398a7114fa37244d08c2311e60de45cd834918ba3ba41c98ad10a8a08cc1858ab112f9017e21b89fc806f00dc019805f15f127f6319910c931b02d4771481397760ffc5fb47f79786304c5f4476198de37a233ccbc71d722f12334c6d10cf1199e10883448cc70c2c4ec463794ba1fda2a6cc9b042601aa1edc63724d90d9e16a805107b606ec40588c506ce0bbc4208f131b610f6e02883b306cf202c46288be85ab014469e4243872a0f14157836680eb0e5446e405192d2199c334805100ea3cdc08040bb8ec21b44245407580a2199c3348075010e3d5c4b486670cd2090c3319203002240f400789e7135e18a44358a711b4e443421b843510d629c46118fd480eb0144334866710ba3d5c4b482430cc6480c7ee86bb100601d2028c0510a9a02ea016c7cd19c600b438940bb902623141ed40518cce25a440580510202215c4fe88c90ece0be41778d6f0e7e211c23e8e1680a3198c4b48051006202ec16a80e1131a25a45df8b9d17aa2c3c5c4839310d648645398a7122c62d6c6e48c231456012c7448349061e3baa558cedf14ff0a341b4498d80a2198c4b482d501c221ac4b486291016198c028803105aa03844628b0f131a14cc247ca7114e63ba424786bb182d263655b8af517864ba45cd8b8710d629cc53d8fdf1f4626345e291010fae3c7a4c6c39310d629cc6e4832714fa23cc8258ab091632fac3a78bb281772c3c05d46cfa18a170e5db82ff8eaa2fca05dc2d500a200c44058667118a211c18782ef18ce213c60b80ba85ab0ecc53f905680a301443af885d0da2199c3348c9518cd0146587805082ef33d4886405190ba19a4331862912d205dc89e919500a2467442e880b05aa0bfc5e98533231e319c35d8cb885ff170c17f8c011726434c5be42ff8d7e0bfa2e1cbd91712434c5b942ff8a66463a16ad19d17522e9c5ce8ba3043f1afc7ee405190ba3914187823b00a245141af90fa80a3202c028821f05fe0b54458884082ef198c333905b233202ee4b4919d2362198c314835d01761b3c0bb8bf7171e447c5b041778d7e05dc0c1c98d171105de2998fdd1eca2d9a05dc04f0cc625a42e186690cce46d40e3817702fe019c0c191d50bea02ec57f51b197522e9c5d18b9916961afc77c519d97962e6c5e28b8721a62dc28ccc85d232b0ecc633505b8ed6416a8c9cf4116a138ae29989971c0a25dc1a4910d0d7638aa8c7ca75109a108c4ce8e250e7d41de3b8907694ff2a6c2f48a7ea2eb2fac5e18bb305d62f428aec59d0acd054600b8150a2b70c9c5b5460b809636220a8c1510c15143628685f6a2a716dc918515190ba2bea8a2c23b2287012c13c513d8ed200c2898c80322571da439f47318096460a0abc06b0e62055a878c35f04ed143628683e7185112b603384ad00f2055a120c24121e1433610790cc9a631c4c3a381ef1a61449626784c90d09445622083eca2131b6c36e807a8acb16dc2b250fb8ee209da879c217224943c68fc85f0a1d32f445778be88e6318543ea8730a0271b1c80950e7809209e252fca5f0fed436e5c891c3174943163a4874f176932366f9806b113e0b4c387437d86fa323444f50b99d7231e47d044e786a6139a0a8c15118511c1e36d86dd00f100b6383802ca13b1484878505b90ba205c11d873d20b61cfa699c6d1081e34cc42a831d18a541ee3aa875716dd41e61ce88e6a0ef08ec39f5069862a120c1d182c70719416e36d8450a09b200c64950419efe46d2728c6bf1ca140f6333866900253dfe0e3817f1efd383635e8e5903fa383281cc5b906b524de2dc925c916f0edc45b81a50bee24dc614503397d22d844758bd29ff34e245d24ff38b6a1e144414259885e08b407782591cb13cde3b38f369fd30c6464b4811902240f2056c8d101593d7640887b89e6f200c7d741d783ae2e3a232c35708c904de09b81c69db73914008442189ca1082764c9ad071938ce28985170e751a7e17882ed0e791a6634c869f1105384e5e98c6116c133465ed8c6116d1284e5e68a1317b5075e0eb8bc499531a9444147cb85361f2c3d94297852e0e3264ac48b00e6325439e437f8f3a0dfc4534ca386364b62644cbbf1bc62f0a629c03d007e1d0256dc013002200ea46ac6db0dba00ea41dcbcd177a2e5c5c08b690f4e2fe2417c4411db51ade35f8ec889171d0456d873a861b0d5c651427d8f0a0d6413e4237885e4a4210ecc89176d047e46a87811e49040611b81270c9e040442d864f0b4a164c65488d51e6e220c4438e13014a1dcc3c0848b0bee0c34719811f0d6e14a4417883b07d2087442a42098d8a1e7a093c23710ca)) (q (ReplayFast.packedGroup 6 0x23248b888570ee61f5c7698885112e16c42dc8d3b0c460d6c1888f34895b18ac7c943398022004c0078a61095a1d9c08089c30a6a0ce450680870d7a1e046ce8a10895b233c2564cad8a6a3d2c6b044ad995a12b44e180130022003c19c8a0d14c20ffc67e80870d7a14d467289db0bf6480c65b811299fb14d40088013001e00fc02d88590e8228fc35d91ad110a0d647748f1d13f246a2256c0110026003c530803f00b600c40808585249e216439f8c4513ea28fc3f291ad110a12b41c983590c523c746b888ac995b004c008800f06722834530803f142232b44f88031020216140da885924ee27d48d686bb19f932b60098011001e0ce45068a110eb229841ff84590a6a35540898ecd0bf61f942a889f91a1e32b46b0924f1e6e3d7c0434d558022004c0078a610a6a28447f589f51aaa3c8e7f091ac9aab004c008800f0672283453087a707263c746aa85bf1ade021a19cc0110026003c22c803f007202ec3b9905b235a3c8c3b988cf0fae0ce420c84df00d23cc219cc70d0e2a213c44283391131416e82d85f9119e3a7a82dc0110026003c530803f017604044e18535010e1dcc46787d720b6425e4268ce51a7e0fbc38a81ef1cf339e444c505b8fae004c35d86c50e1a25a471e9074a09b17ec3158f5286a308b41a84e398b7638e2823c61d20e9388642d8e209c731dfc71c503f8726355281ec9c50c3a0b5c55a50319152493a7f4c7d718713f5672187b08a7b14f43658fde9ba718a42cf42d58b72012c80c83592082020403f9183107a374c16a827e9f5f168c2238590865f308406d832e9d9b211c76682d09f5721842c481ab091517465de8b850cf62d5c4658585176214d42fd862f165506d62e881b49f1b216c7c64f5781fe488a797c4e5068a49f42b086269d873b0c5ed4f1f89421fa43ce4f1398463ba41a583490a86150491b47af80b2062436f871309ca0f8c3d7806a9e13103c2b580590e253c160de816507993b36298806906253a9e5b08f0517bd388e145836880eb0e5c03a4d1198c22d7a4ebc6dd0e0e442403e8fae91c7378c545899718c11e4636d83e124ed17462fc88cf225d0d5e5ac8bcd22262f02198c5f9119217420dac35703e216a419884651d4e1d9c766856f1fc221640da8b7716be2f0c5f48bdd1c461fdc29a80430eb23b2467289ff0d7e38a45f68d1108dd06d60da8b6916b22d845ae8b571ac214d43c841b5837e045c7848bcc822f06d45f38afd157e2f7c59a8b9f16ea2ec4471875907fe30bc4cb89d70aa20d24585929b212e46041148116836b14d40df8eeb036927666878d60836b2b5c58a8b4d1702379c5de8a29008615444ff8a031a3a35fc714893511e6288c84b915913b209740da909c9e133bac5e04f05837e3bae3178fab1ac13b265e187f70aa11e463c88a8a88cb0c544678fe7074e2264610927d02fa3b221abcfe106621d9c42c8eeb06ae11947538e2b9c5641ac7a08bdb214622a48aa8a8b15121fec4cb87da9c5741ac5b48b5f16b22d845ad8b5d1bc63c5c54586bf1c561fec5b24eeb9d4e304a1abceeb06ae2be2775cfe10b8a07c276ecbd316e62ebc8aa8e198eb23862722d17d0062304a2cbc38d070e06942cb4e3588a247640418e44982738d46098bbe9d972b9c5e74ec39e822da2722c80505a10cc6198820f1ee90cc646783309c6b304c7974c9796b63de45e843318da238d442c87671e12391444283e11a2a0cc464b4e458da2483c0d440bb90b206a440280ba9c6b1d9c36888591fd2314a6fbc65b0b4a164a1f9c8a715162a3c6178fa30ab22f045ac81bf07e5167e7d488a8820716542c781ab0205029e2cf80a71bee38d214bc31b052d38d62cf885b244a36e26fbc59f020602040d58df72309040e77881030ace005c311841a814f216c2b49267014e005c6dc936f0b29382e2aa80c300ba2da26fec89b0faa347a6d8c75510d1349e3eb8f02865b07bc196442d885210b46084d019132225c1d48d1e99c31b347ef4c3780b2459a3b7c8590ede22120dcc3c5078e0c1c0dc4c2990a60fb233bc6bd1df519c633880310ced305e2748626982714d42998bce968b17ec315845693b30c1c4ec445794e629c453d8d1d1b4e3e8c73086830d0a0fbc22b4b43882a2b8a598cbbd16d22e0442c885b17fe47cc5ed884b04b12c3e29a8be68d6707f469386b3017a03148b04b0d81fa478492d8abc85d30d545cb82e919c11c463c283550e212bfe0808af990b23b0a57ace1f103a227a218c23512b6257c46d80710a7a18cc218857895b733445b4899721e91f3e36987cf0e26085c1078eb309b601aa558c8d3208d297630a861d173e18bc5d04a358da240fa515c2230e7d063e0c7834a94532f3471a8bf893fb204c5e5445d90ba11724f0c7652481269e5aa8e5b170525a6009800f002228a245bc79306d1169e2d38090806328d401846af8b7a1aba3fac96d13c2269a3edcfdf1bfa0d2202fd03105fa3ef2028c5331d7229cc5388dbd1a3a37246d38fd91e0a422c02f83db186d00c6028803112d24134080450da4fa3b72256c00f18522d0c00784ad0975132e87080c6891f1f6c42141a98da24352018c1a90062217c0288c7c86f303fc3fa43679c162faa13bc35304ed06a602884cb006201441b3885f07320de40d481a50a1a34021ccc00f15b50de6018885f00a2) (ReplayFast.packedGroup 6 0xb0c6d388f3016a1a5c82592031f6e3c72017c01b249e004c008800f02f229844629171235a02ec3808e1f072200c44e189af005e415c83a8c3913ea31cc4b48c570d7e0644089886b14e629f46e489a11fbe44744798327064a0dac2a1904b03ee437a0c8c6e500263b420bcc01b249e00c44e181790bf6044c79180bb0e0221ac53e88f314e2308c5398dc91a3a006c9278031138605e42fd81130c06180429a82470026004400789e7135e00bc1a4834b15a2240c4ab8191065215540e68203155a0ffc07a82c30332480a0c8c01b249e00c44e181790c06004c008800f135e279c30080bb0e0221ac5398dc914fa23cc56888dd12fe25145388c23069617ec12380c306761de41e541798026003c008819513ea006c9278031138602ec38081910a6a279c4d7802f10d629cc5388d1d137e3f7c61185510bbe177435d817907ae0d2424e84c5010e075435e86c5210a11fc4b482ad0f9a3aca0cac013032a37d48d680bb0e02064400d924f0062270c29a8011001e397c43580b514e629c468e8da70aa20e6450683ff05860e9c9848f1d1e1e373c2f14399a35a0854771419581761c0400d924f0062270c29a83990036493c05d8701032200c44e180130022003c4d7802f032a25a446287fd00621f1c1fb88bb1c8631041ba8f8a87ef213c7ea41958a6a1b144bb884d12f233947ef8a15133a34b453985dd069236844368eb9093e0f4c118874f21a106460088013001e006c9278031138614d405d870113ce26bc72f886b14e629c468e8c230aa206441db834b0692065c04d8fdf02f20f5c0438c6d0c7a18b49018f630225064605d870110d629f44798a71184629cc6e4801b249e00c44e185351cbe02d4009836307ee0f1c1e281690322065447e8325235a37d41d38fe12612044c0df8f1c832b006c9278031138614d468e8551137e004c008800f13ce26bc017843b032a39f4811890a8877006c9278031138614d40098011001e279c4d7863d09f218b49018dc1022624f40cc88e707f60b0a1fbc36301761c044358a7d11e6006c9278031138614d472f80b507ee006c9278031138614d405d87011cbe05bc4358a731a3a15445388c230026004400789e7135e00bc21d83fb032a0b0c31e862d0bc7480c0cc811287ef0e4400d924f00260ab41ce82b9235a37d41e593091e3a06fc08988c71a3e226a0cac5351a3a15444df83f7098a178c6e0809d032a24ec49c88df181e08bc1a4443b9cbe05bc4358a731a3a15445388c2313ce26bc01786f11cfa0d2489b8fdf03aa0f5c61940f781ee34021ccc08702f241ca01dcc2318c1006e19c8a7d11e629c46118d0f0076044c05d88a30026004400789e7135e00bc1cc80871d1a25a43e38349114e1f943f8871d0036270c7898161253e3ba42a190a68037234c307801b114221041c8843a895b1f4c4f64399867229c468780110026003c01f805b0ed63f2c39f4339817621ac380403b81761c044358a711a1e22a413e8a711a1e1f9405d88a300260044007803900b618a431a862f240627c401d8f8f00360efc1cc80871d1a213c4b487c70f621ecc25881fb054a024c162c2c504f109f605d8cf90e0100ee42880130022003c6f188a9240618a401d41998022004c007803f0072168c2978ddc82f3217435d80110026003c01f805b066e1d044b487650d7e28320abc76b154903de6248dfc81db04fc0d9864101da43ac0cc40bb8026004400780bb196e222205dc0110026003c01f803901ee0b0c71c81130efe480c33880bb0b6a45a424b924f082209f44f88f7f02f2055c98d4179802600440078039167615846c488e31e39055e00785f10ace05e40ab427d8026004400780bb01ee0b0c3bf8039007e16d424b84151c72044c8b4924f0932146c901827d1ac22a2c5478e051f463d5455c8f1d0bf204cc4678fe71d5d02ee90180110026003c01f803901ee0b0c71c811314c214cc05d85c11e3a1b249278031138617ec25640bb8022004c0078a61007e00e407b82c31c72044c3bf8b1f093202ec28d81011da6270c92785fb1a06358213ec0f705861dfc0088013001e00fc01c805b0672222490187c51e3a170480c827d107a1262444c0f705861dfc0088013001e00fc01c8e39167632d42d481010b223b4c33a47c58022004c007833914c200fc01c80f7058638e408986c9249e00c46c989c3209a46b2364c0ef1e2a250a19cc0110026003c01f803901ee0b0c71c81130efe16d48b48cb70932493c901851b0c6a0b5478e81bf1b1e251a16ac77f1112216416a40f7802600440078039067232dc5998f1d0b7203dc4fb811f06b2410207bc339001e00440098cb7240600fc49b847f0176021c21787731192493c11680f711de396207bc22d0ea610bc0098011001e279c4d7802f0d76212c36486c50d8e0d244b4899913361f146bf8c6f12f61c3c394857d0c8e07bc8b580f696670044009800f067232dc5999202926f003c0088013067232dc901893716663c7265bc85b263d2cce464924f0672233c15589c315db14ec7dc4937919e003c0088013067216e471092030dca00e46b780870e9610bc5768a11026638348d648c9867211640098011001e00c442b8f371192270c98f8087240614ec2178e1f22e20e448d68cb7141a1af467e8f1d126e284472c81fd166533f679f8e94996f)))) (q (q (q (ReplayFast.packedGroup 6 0x19c42890ad1dce227c65085f90c4a2f9c6bd8bcc807b1f1c3fd876b0a521b643d881911a72210c188830123a22ef44308bdb180a1ecc03592b92076136c25784ab17ce41ac3378bf9113e1144007853b1b620e440ab8a7114fa08e409a8da711e600f41be8375079a06c40d780fb14090646294886117b630143e386d90ff61ecc5f8876b0e2e064422b8b690096195c18882c71d4a450a32bcbdb0f8e1ec4602806b2572136426b8be720d6125429d8c4c88af30143e387b308ae227c16492b917ce33d47aa4457837e1f1c3d885f909b601ac18888430a363184953868e83232f6c5f8806503222da40778457113e34ec54d8bcd20d63d3222bc39115b506460328bdb17e2091c5a68b1515ae012c2f18b9710d629cc5388a7d1b92308c6d388f30d5a115c44f839106920d2c006801d0321115e5ed8bf10bf234ec54d8bcd17ce41ac22b45e380ce259c34d452991a61dac3fd8657061e178c00785290f8e20fa2f1c65706221fec3b586ab0db21a4c0ab85e318b11aae3e4852d107d1a4e32b83110ed61fec36c87c71a3e1ecc3d8883f114204d426b90ac8caf1dac3fd87c71081178e7078e268a33030c0fe8f731a2e3e5228bce4517b6284c62d8a048a1b201c402800e89f340bc3f6890e89cf1b6491340879826228c835819911522a2c4bb86bd010e1d9c42c8e2a898b31845b144ad96b62dcc5d78bbf0f4e2f4a23fc6d91c8110ee335866d088e41dc007441fa28643c21fbc80323110f5e1118668877b03642d99208873307dc0018915064a05bc85d437386a6012c3be821509ce3c9c6188d1510a20c642048c52807319b43358038867314ec73d43099a0237cc31083ab11350b2e31f841e85871b4c3e681c5912e1c340cec4e51a1903de44d86211d4102ee5ba8a8117bd00fe46890751fc21f1c30f86211a3e183c44c82d3059e0b2413e87e50ff620043ff800f038a00fc5c880bb104a14bc1618ce3170a216c5c7874b1cf62e2205dcfe103f62e5c46880f7170641d43078b8b0c3a2e1c3e3861f0c42226468f82cf059209f43fd8b910ffe20042fc8d9b11021dcc3bf8781171e2e1405d81830c7e3d9a05dc00f0cae3f0c0ce80ba838b183c30e8c1310b6169432d8df7058606747e1403f91a21f1c83a861f0c42183c44c8d1f059e0b2413e87ff1002003c0fd80f7007e213c43b87b70772212425c86930d563f7c00b899502ba3e6c0d7403f91a21f1c83a861f0c42183c44c8d1f059e0b2413e87ff10021fec0fd82c31b36220401f87b70972005c00c88b2807f23443e390750c3e188430788991a3e0b3c164827d0ffe2004161800f072200fc05a88c2807f1b7c370803f1c7e3f0c0e181c5033a334a161c8d1104a32a213ec7b5188621141f58529097107ee46890751a3e1f1c44c82c90c1e1ff442b8d8503f509ee4cb89770d7a22720fdcab50f661ed430f86df0971066652a8bd282f34bd445d85171179041e040815b020d016e467805a82270ffc5ab408796c6021c5ff40bb90b6164a043cbd5178e1b245f5405b810e161402d4087874e226444d84e919da0c5400a805f1d4201ac6cc80a91ec1017e03281871589016e1d38899113613a4676831515b20b2c69d806b0a1a061c0ee8ac4807f01f403d80790175006e18a83a7003500b65e08efd179d006e864917e80272ebc7a08b568023196402f400f805a493c01889c30022004c007803f0072021c02d833710ba006c50880bb0e0244c440182c3035222d43ad8a0d10da29cc68e8dc9118a044c8d6912f22e217e46bd8a60822723143ad905903fa0c9453083911c3d00b64518039010e0044009800f007e016c19c8a711a1e044c36c817908fe1f3413e87e5157a2a643d983bf240621440b089f1005a12b40fd809282f30ce45388d0f114e0044009800f02f20b0c01c808700b600fc3f2912a82f31b940898039010e1b64007805b0022004c19c8a711a1e228c01f845902f229843bd827d0fca2af41df92030f8e05843d889f1096247ec81881fb0c5220e20bcc1130072021c1ff87fb01761c0400d8a110eae044c01c80870db2003c02d801100260ce45388d0f114600fc39f8abd15320efc90188510f8e058443f87b30f6227c42fc84b11caa07ec1844113801e016c00880130072021c05d801b067229c4687803f114e1f9439f87470ebe1da450682c3115218a47c7920302c2378c4f8811311a63744155837307fe298201dc3a71ced00e600d8a110176458c380402f9a3a45347ef401b8022004c007803f00b6006c927802f08fe00ec01c8086807721740ca403981761c044358717007602ec380803910d629f447980110026003c0bc8a610036493c01f8b3b2406217c6bb8ccb0a32332408986291e3a3a046e783bd13e900ee5388c23069208c4119834b1b4e29cc00d924f00260044007802f08fe05e453080311386279c4d786ad199e03d45508c750d0644740898969118e116a01cc02f08fe02ec380886b0eee29f44798a71005e11fc8d682150022004c007817914c2006c92780391676016c13d827906a60c0478e83cb037e044c6bb803b240506563b286d10e81064607a8430805f0044009800f02f2298400d924f01761c043728031138600e402d88c522e2387c8d683911ef600bc69d861d0c460b3c089827910d61d1c3b58783268229c453e8c77010e) (ReplayFast.packedGroup 6 0x3fe462e915a82a3216442b88cf0556037200ac481119e225c44c8189110609b40358967215a0b3c424884120861a943f28f350b6a11f43c2803101ba31144038741002a21540f2831e802b088c018801502a208fc31480e309c73ddc4564481919e225c44c8189109e220c136806b12ce42b416788491082410c3528f350b6a492423e878500620374622850d100e1c1c71f815084db233c0c480690c3e188c2708f31003e28fc1d841c5919e1dcc3eb8481038a213c442889711320624167806b09ca1384604826d1e6107163eb8773119e07120cec19d112d12063eb8773119e212427187d70ee6233c424884f1106225c44c86a510f6062479a806b09020b4c60444e389c6343241cc2fb05da21023ecc7750fb120de20787128227044c5ac481b8c3a3b5a400d3470f96144469447ff9136305c44c47cf9712420431a8031172d1f264688f248f8b03548d347b998ba2dd2206c40d0e251e9e1d78df28f0b225c86788988ef71b4466c47798626210a3b7c317063201e2245c99709151ab635683ad075e37cc38846ad918e1ab2388cd1f15691c06797889e8d93295c3e146b199da1f347358cc1001206243e746ad9132226c3f18d1e8d2b11d495f465d8cba1a5234dd0ad23791a5632f800e8d270c7403c445188a247646ef41198a2606ac00740cb8232046c04d80ca8ba31ffc400800e8b971d34481917324c916ee2d785a31c89161642c90b0883f1e0c20f457d9f061a5462e456d862a0e32295d1770691145e3d985110f6d13763d987b909ba12e2248c8b9117640340d6800e87bf15e42be862b15cd0d6606b81890acd0ba685688cf0c463f9a161c5fb17cd038e3c28491172e038c5e685b5119e2872071c78509222e5c1618bf101c60d641748b690b52030c4758bda81c7151c57f80e30f0a12445cb82c320d60f7a248c78506aa038c5ed88cf0ede4064446888517fe2da42da85bb109e3914080871120d62fe435e8f6487bf151c57c81010f0a2e5c16183df119e40621efcbe717e217ec2a385ca858723442dd8a1c84cb2f0c75d8bea803f233c00f41a5871a0e1c0d283be808f24ec49e88df20da239a00fc58500b617e424887810496304c132801f17a218441ac90190ede2ecc5f591751ece281c5f48a6505862fb200fc2650b0a17e402d849104961e04123856d0bf2161402d8c13003e2e245958b5a803f161402d8c130bf2007c5a98b8b0d9203bc7aa81bf172e281c5078e051da626fc49a8a250b8a046434384590a56011c5c988fb13de177426184a10a45007e2c28c130bf20d8c4328f53003e2d7458c8ae10ba2145c50e85c50a562d943498b610d7e25e4696897b1b420f6c1ef46939cd21f5c35d909687bf1afc4bc8ce51dd234b44de8401130e154c808921d07be050c1929079127914ae3e387fd113220fc29590ac8ba33584656859f15162a2454283f901ea38141ff89e48adb09942c285f900b612441258c130f020d8c1ac901900ba1dbc42b856d177a2f6c5ff8e631ece281c5fc8a650586300a2b6c4fb17622f3c5f08f6721ca2f7c1618be289f735845458a89151e2a44617898b1c0a26fc7d188f3243a177483f911b0d0a1a2426184fb08ae2e4227dc59f199a2b4482490b684cb16142fc805b0922092c6098bc3178209941ac901900ba1dbc42b9351179a3814245ca8b1ac109965df8b5912e63cf2125c26511ae092c5e18bc116b22f349158d608497216c46b8265091615bc2b68b0115862ce45ee8b8d16be2fc429a824b13f2343c61189bb1dd222b41a58349253617740ea902f09f515b62e885cb11522a2c5478a91185e24bc4c589971f4623cc029911b21fa41fc34481bf036e2d4c1a58da115a215b407c46579a3a195c77e87bb1f6a094a32bcdbd1a3a4082308cb8d17a23cec5af45cb97ce14d43084529876a0ecc00744e78cda003a255cbc30bf240642458b59177e304c7c944918b0a12445e18bc10c5e18ac5e688d7177d1246314849110ae22e445e82fd076a31f400744918c52161402d906b09222f9c5f88b970a6a09945b4802921f1099642d92688053280c69f893517e2122c2fc8b6900920adc0728f731cb607bc1c888991842061c0be87bb09162ef442d87810fae22145fc899117fe12ac6a984e704ca00a442344e784f2208439e44ab90a602cc46a44918b0a41ac245885b00b617e41f985350c5e190c5618b39171a092c4fc8a0318463ba469f83490d76088c02e878116be01247b98e5b03de0e4491c827911322fac4108e088497154c2a880c30fee092c5af43f3a0d62e2c5ee848b176218ec57e8b35157e216c02e8b5d018606fc8a38391073e0e7444c87c70fae2f8c75383ff1b160fcc2908a5a8917216c3c28d6a88af2e141758b8881a3034403c43cd91520df641b8bfe85470a8c40d42c58d8e445a102c205058a4d0a0d8c40709210646719848a82af2ecc3178bbc81f72fe45f4862f17bd01f62cc8593088e172a03dc1ad1f8101e603c807d00f6003a01ec76b007a139c1118d4d180900f636c87c70ff61ec4294876b180a06445de8d39108647441808311007a019c0d88b9710d629f44798157215a227c0be8ffd077e020407d41b180ce21444b3860d24fa061c13686b081f7019c42887c710d629cc53e8d1d11e6055c8568ee701f632845fc8d290a9d055e2a28baa81f7)) (q (ReplayFast.packedGroup 6 0x25e469683ff0aa248fc2fd874b17c107c637d83251fd9023e00a88cf003e226c7f3912f18ae1f740e281c68053233c02e801f225e3f9c00a8c211136060462b87dd0f8e1eec0e2808f005245a40e341e9973a2e8c5d28ba1173e2e643158236838f15ac7428137a4023bb2090cb89171a42047a08b52811f023c37e8c92811f197434c900480b7319c32e8c828053228c46b8e450062233c0bc81c500be02543f2880325aa21344ce8251109a34fc760899d005217ec765834a80b3269c5cd4029909a34fc760893500a625e44bd899d12ee292c5128a1500b60f7c1a58577011d007e00a87df119e365c69d8059104200a442b88d7117622e404a82ef0ce20c4c00f8178805300543ef8d3b153607143e38d970052048409b805d010d04de60985f9038a216496a81c68243071400a87c70fbe365c54d80291a7604848358c13026d048e5ed8b89177e2dcc5e98bd50b062f5a090c1c5002a1f1c3ef8a9b005234ec6098059104230840c3817d0bf2233c42c858503e206d418982ed0d3e1cfc35d88530db6275c21180b30246039492a805a820f44645c7405b97122efc5ad91551b6500a6467885b110616b402d8a09002a1f7c69d8a9b0f8e365c2fc80290242041c1254121919e216c44185ad00b63462083c5f9024900a64678a090bf207145cb8bf1179a2f9c5b4826d107643e412586290051016600a87df1a762a6c0e287c71b2e17e446781071106016c02c805d0242021c2d4824b0c5204945cb8bcd04da28a40148e0a824b071407d88cf024a18bc5f68bc30fee1afc804412587e62f02043cc1320d6021c7614121802a1f1c3ef8a9b1a7607146cb8059003e041c02d88cf00ba17e43dd88a311ae0874722805f012a1f9440192d51fbe21344ba8977125a26545038a231a7e26a45268a1500a63b0404787cf069629bc76592610f3a17648e1408fa6464d7c1a5879f00663b2c729808f01161a1a04ac8bb035a22e202cc10700b6233c442809519ae016202fc00f0ce2202c6494059919e041c04a821d00be016c00a87df0f8e365c02c8c210f76211c405800f11ae071469d85f9185a2a6c4678121178e2f142be8b708243228c72292d50bf2049485e83b503d23f7c672908f132a0482092c629035a04940f4421da08a31f20f4d2d51fbe21344ca8a071a7e3b740b682eb1ff104960be891f071207a41534095802a1f1c0e2805f020e016c46788830fbe34ec54d8d970bf20c7468c85ad182641ac0928ebd25aa438c04a8ce507fe087218ec8cf1106221417dc5c106b50bc65b58b6d16a22cdc5b8426f8b5215bc5f68b8d16ee2ecc7188e511741017e083805b119e221400a8c2102fa1f7c69d8a9b038a1f1c6cb85f900be0d6a08bc6bf14dd017e44188850b5a452c609811710a6017c651831d24ee01e4211844b108e1f94401906b024a438c66d9154824b2e045fc8bcd1806379c35b4117822e1b6c42a411790aa1b74091807880bf214c80b845121ba1cec17d838480b7233c44180150fbe34ec54d81c50f8e365c02c85f918421f7402d8a3f19be045c45188d702f239142e2805f097a214c18b831900f204943c89114824b4b544268979133a34b44bd83672196101494e83df07de108c61441178bf206d496a81250b5207841368ebd0a6a2f7408b8b5c84db2c3c5e641e1a5aa25e44268d2d133a3b241be81370c5e1ee45f04125a0d6304c092405fa4fa017c0f08854820f00543ef8d3b1536216c60981c50f8e365c42b885925aa17e4083826d038f071c096426d90b6304c42c92d510ae109c0e3936a820f00543ef8d3b1536216c60981c50f8e365c42b906b10b24b54467810710b6304c42b906b10b204da0e3d0a102a3215c42d906b10b222b40a887e717d635845f0415197da35845f14137a5aa04964bb884d151626741e64107a032038c4bb8979151625ec9b0900b26bd00560e288cf112e22640c48481002a215c42c885b020e0024272806b05920b4c16788491082410c3f281250556156c30e856120d634a4136888d1e6a1edc3848485103222b413c807f15160d6c0e389971f363622092c4e50842049c2978626820f005442d885910ae214424088cf112e22640c485f9038a05440348c8b10f6187c30c862309c2304c41f82f10d4a016c7988355111a04b4083813703920204092881905ee0d0a096c0e317f22f347778bfe820f215c3f288cf112e188c42d86191826187c835885910a217e40e288ad15162a246178e05137e041c5658bc717aa2fcc5f0910d0af603d46bd85dd13d2428a083c8cf112e186430f906b0fca22b454586231826071408390a917a5041e7028c2f06aa016c44b86230c32304c30f906b191622640c485f90af6398c2bc80e50846427c08380b51dfa12ac5d6410785e20d0c17b820704de206403c812d020d1a9646781891e62007c1d84151802a216c42c88570902233c44b889903120e440e2806b12ce42b416482d3059e212442090430fca054430e860f0d4a14bc609888d0e1209b408f827b151622b416a847d0d7a21347ef899d147605b457790ca88fb2f5431f8be085ab487c5ef427b931609ec7fc411f823e439a136c839048a206400c8a2682a3233c42087e510ae216c42c81c51e6a0544313906b0b6a22342b48709016a22b4545898b132e09b416a832716a60c7e6308b8884db) (ReplayFast.packedGroup 6 0x436462787bb0d6613043c2408f8066304c00a87670efe1e043a381c50202047c0478b9d173208dc5d2408f9826023c0568c13023e048c35e82370305048e1ff8b9116f63fe41c989871ea2299c67786bb25aa1eec1b487fd2375047e5e98bb517e622747b58e62820300543b3877f0f02071408f8101038a00543c087670066304c090827b151622b44d180e30efe02b40478013119e0ffc09185bf110e049c092850a824f00543b381c51baa184c01f4125846e2b2c5a08b0917c22dec7fc90db0726261c09f814106d23d446d38f2105ca191c60741239826048404783ff01c608dc5f0808717d504060e280150f021d9c0198c13020204865cb8bf917562e048768bfe820300543b3877f0f020714080811f96f208ac5f98f6b18b904060e280150f021d9c0198c1301c61dfc056808f04f62a2c45687e513461d1c0808b6b0c2636745c8410187fe142c11b8b7b072647741ff884f1ea2299c72b92d481c72f4c5ce8b8916e643b45ea40ad976a2e145cc8b6f21da2eda047cbc517362dc45e390ed170d00ce00a8767119e0aac0804013802a1e041ad87670efe0714467808f110e215c598801301ba02b400fce1f0c3a11849044013982600cc00f801306c63fac7f385f901c62eb45ac8b7106a22f1a071c4fb0c21023e00a877f0ece1e040e2808f0b8a304c7f580138026066400f80e316a62d645aa8b51207e2d8a071c1991e1e281c6e48ff90d7a09648c9408f802a21d43bf87670f021d1c0e288cf10ca16c406e80ad02f2017c04a87e50ffa023c7018bcf16ea2d741a88be0811f023c0718b9d0a7607a2071cc710a76464c0908f4121da2d8a06ec8cf05d2387a056c0e92049023e5e981990a762f7a02cc1b500b2011a045c0431f59021e2fd8cac80b314d496a852b25ce17ec0f04047884e2f7c5d88b7516ba2f049388be080672f7c5d88b7517162d7428c8bc080532e2c29a8b86803f12b45c440158052233c00f912f0066221444182fb010e233c0198883110a00a400a801f225e3f9c3e387bb038a011c1ad85bf0b5a391402c8b9717f2300c5d58bbd1ca22e0202cc1c5119e05e402f80950fca200c96a84271dd225d47ef898718de26547fc8d591dca05b46239384808f021c4678033110600a400a801f11360e448978fe70f8e1eec0e280590b4a09bc2d6808b1dc20bc43ac8047170e2f247288b9a808f0ffc3928a371a7e23cc023904b165a2d52045c8cb175901664678033003e226c8978029002a1f1c0e280871146220c610817b1fce1f743dd808b0b7e2b9404780ad00b23ba45c28b99218e2dba056c0dd1825023e08386bf00de2e9a02ccfdf1512016470c8c888117233c0198885003e44bc014835a810f00a4467801f225e00cc4429039110501760b08b8880b32ddc6f18b72808f3ad45c640338052005461088cf003e226c0c08c57225e3f9c3e387bb038a215c42c885b00660aac2b385b50b6215ac2dc842716620fbc39981508067216496a885710b6049c0918c1312ee21347ef8975151634fc4ce8a3b18c63fe41be81511506109c0b68ee50dee276c3d64029802a3084467801f1136060462b912f0fbe1f1c0e2802910ae216442d92d50066049c60989771516011c0718a8302a1011e00a87c7119e007c0148857225e07143ef889b18ae00cc42c92d510b6049c609897912f625dc54580470f9241ac0a8935122ea0b0c0964047802a1f1c467801f1fce00a442b912f038a1f7c44d8c570066216496a885b024e304c426899d1a7e25dc5458c2103020e440af8cd102a2304c045403390b2159c2da856b10f216e40248e8500323c1a014c8cf002a007c44d8c57225e3f9c3ee81c500523fcc0e34029815a023c00a8c21119e007c44d8fe700521f1c02e912f02f60e443ee81c501ba021c1368a09006604942e78b8b17ba2d748a38bc08067233c00f8fe7225e0054610889b00ba00a4056808f0f8e1f740bd80dd04da0714043839102be219412581170696222c08f80a300662a2c544898b13423b0402c836b06ae17ec30281930a6e2e2c59a80470289047e454826c822f265c74140b3816601e206ec0dd0bea17c428784bb0db63bb2056c08f119e220c2d285b1182602b432a81010ca21a642868e37001d023e00a8c21119e007c44d8fe700521f1c441805d225e06041c8815f038a023c2d28db70b62022c08b898681171eec9ac81d700b208744bb884d12f225d44d1899d12f6318c1b48cd104a200dc0f881ef039e0ac44bb89a306d20dac426899d136a091c3dd852b069629bc11181930142047c180883507861ad4045862924ca438c91f84f912ba1c6a047c015119e007c44d8fe700521f1c02e8883225e0e440e2808f0b5216d407181171362261c760821d2096428c31a8b5a822f308c77481171c25023e00a8c21119e007c44d8fe700520ee43e3888300ba44bc123818102f60e440af87bb038a023c2e2856f04021aec96a8d530b0e003c10e898718460d2c1a480e5044606bc2c08740843b041c0eb86bf16ca396c5e44201909a34fc0eb821d0e2e25dc426897912ea268c69f899d1a5a318c760805906960d241b583690142064c0e982e3046a256c4af893912aa24a48d280f90b9a0d5c0f890f90562080210ec101109a25e449a8d3f133a34b40298ec106ae0d2c019821d170a2d5c594869c843b))) (q (q (ReplayFast.packedGroup 6 0xfc35e805916a609645c44059802a00fc35e80290e8e07f402c90ed16a9016611680478086258201fc027002a1dfc3b38781038a2de45da8bf3178a2d84053835117a5009e2a38029006600543bf87670f02071401f88d7008e009c05d8fe10662038c02c4027804e00fc46b88570a8e00543bf8781038a233c7f584650b8a0d6c4434027807e235c42b80150f0207140458feb08ca004c314802718fa0ed402f408b808e00fc04580ba81c700cc00a8767038a233c35d92d520ea1f1c3fe89c70f6102ee46b8029002a1d9c3c08747038a004c3148c931bf61f9496a8ee901c6261c73d8ff88117011c01f88d710ae00a401980150efe1d9c3c081c5119e0c34198817900be02543fe92d500b33574847811e808f00a400a877f0ece1e040e28bb516de2edc35e8d9c807f00543bf803f0ece00a43c081c5008e3fac7f080ac808f00543bf8033007e2ec45de8767038a00a40ab8bb7176a1af4851403f805200cc00a8767119e00fc02c8be117ce011c7c68fe1179e35e45ee4047806600543b387810a8e1dfc0234059807e3f8401f80fb01760ffc00a87670f02233c02c8b8117fe022c5b44059807e00cc2a380fb119e00543b380bb07fe00a43bf8781038a016473585f9010e099207dc03f017600a401980150ece1d1c4678f8d1fc241ac07d8bdb046e2ffa07dc12317d62f4435e842f1ece0b2c2fc8e6b17d902ee01980150ece1e040e28bf917e62f7c44e8997151635847f08be8807f00a401980150ece1e043a381c5002604b401f906b1fd6048431f80e2807f071400a87470f021d9c019812d002600a4467803f15962e445f98b0916f62ffc1ff812503fa1914317850b04f63fe41c989a3130e19f41b58c230d820504093403f90b6071400a87470f021d9c019812d002618a401488cf007e2e3c5bc80fb17f208b47f585a5260a09ec5d1888717ea268c1c9852b06b641d41b486bb0c420a0479588250ba2070c739403f8d7a00540148781007e36745b5403f802a1e0435e83ff10b61d9c014877f0e8e071446780bb154e2c745c086430c5e21344bc8b77133a26a47f585a50692142c443839311ea00fc692842909462532096cbdf16ea2f845c580bb845a02ea014c033002a1dfc3b387810e8e0714467812d1826057c0c18199036a08b40e38f8d005202ee05d8348838f071c29a80150efe00cc09687670f02011e0e288cf008d071e00a8767006604b40da877f033207140c18c1311ae1e043a38bc102be09b49c281c701762f0c7f08028838f122c9c241b597c214d45e34199976214d45d6418397be14d45e2415f96ea14d45b8412d806600543bf8781009e1d9c3a381c5119e04b42dc811d02a204cc29d801317be2ec45ba8b8b17c215c4706411d8b7200540e288cf10b63e3444380130c5236e42c7811d0ace15a43119214825b233c00a877f0ece07143a38781006604b40a89171014d040e2c78595020606ac778856882a32f4c5d78b7317aa317405d9171171104b6425853b17622dd45ae825917c100de5ed853b17cd004e01980150ece1e043a381c5119e004c46b803716f22f7c5f98bf9045a4c141a48bf5132e41d43e38a8b11323584456818917d21f9468f861f02030b24167827c806f233c0e280150f021d9c3bf801311ae00dc0808b9116f62ffc09290711749049e42d856f16160d2c1b385a5110e23841ad892718f5049600a876700662f847f580dd17d6048c5e3410182021af400a87810ece004c46b837d11ae216c00a87810e8e233c1a58c5d01ca04942d28887007e2df48058a8b1ede4dec2ca4125806600543c08b7501d2428c5b6853501ba2dc2091c3ff010d040635e80150ece004c46b885b00661e043a388cf1332265c6378a8b02462e5c5c58f291ac237540808b8c8247233c0e280150f021d9c3bf8013006e265c54586bd11ae216c01980150f021d1c46780bb16ea2e046b088ad0fce2ddc5be81018b4a00fc44340bb933231bc6bf89951b7a1af41168e5903fa482c22f91a2806f2ed45c28b6f176e07f411683490afa26543dd8dc91cf1004e01980150efe1d9c3c081c500262ed45d78bb1176e05b429d86bd22ed004e0098033002a1d9c3c081c5119e00dc5bc8bd317be2fcc44e842f13361c144bd92d50d2e41d430e8be8806f004c06e80150ece1e0401b8b9d17122dcc2f68bd4806f004c06e80150ece00cc3c081c5119e00dc5c88ba517c23fe429d8393130e33bc4dd8ee906d21aec96a828120ea1f1c3db85f924bd00de0e280150f0200cc00980dd006e10bc35e8e5916ea023e29d8236806f28ec6e480370a7602265c580bb173d00de520897b1cc5004e00a876700661dfc3c08747038a304c0098bbf178a2eb45b88bc726a208b421787611415004e467808f1fce17e400a877f0066304c009810b0ece1e043a381c5006e2bc45598bb5170a2ebc5b78b29176e3a8c35e8d7d080207f46278d510652195c05e89630b9500de467808f1fce17e400a877f0ece1e043a381c5006e2b1c5828b3d171e2de45e98bf3045610bc5038a0b141e359468e8dc91c5231bc4ce80c50d72313c7728c7f120500de467808f1fce17e400a877f1fd600cc60987670f021d1c1ff929d13f227fc5018da718c638a469f80370112040473184571d462dca080c0151c020ffc01987670f021d1c4678b9116f6) (ReplayFast.packedGroup 6 0x2e548b18b6a809b03745a9804d063d06e632e8c3b001d013606e804d00262e545b581b9172e33e443087e504ba2e3c5cb8b0b0e2e2c845558ae9049629c46878da304320d24173890f133e426c092425d9c4a19a2125cf43245e2e148e38b8e837321845a98b2115562ba493f8d3d100623145c6858d1ae618a433684a9092201cc5c98b830cd20d245c78225245e414c0928a790bfa17fc84d893081bb004c6a58b94809b004c5ca804d1a9631845a9404d971221840098b9516d62e2c0188b9719f21f945a9804d01ba1b6442a918b0fca2c845558ae900861d6c4378a7914e229f46bf8e29184623cc1a4902f253609741118abd08461134238846f025a13d42648b83181e01d40dc40dd97121f945ca8b8b00622e5c38b8b6b16422aac5748b930fde1fb406e8b8500861d6c4378a7914e229ec53e8d7f1c52343c6dd88f31152097462a8add11d2192c4e881bf21ae046c1e38521190d03760189189088e44f42d188530dba1cfc074823f170601fc17982f905560e3a026cb8b171221840098b9516d600c45cb8cf90fca01345a982fb170a092c8e39189088e44f442986d90dba1b6c2c785950e7e3aa407480dd1ace19840488073248a2e0a17dcb8b171221840188b9716422ba4021875b10de29c453d8d0f1b760bec5c987ef0fda22a43148c550b2626e432542fb9846343c0188b970e2e2c845748789205e4a6c4cf420584720812178c3e122050bb63628d9c836310fc0d842e9887e101c8a942e38cd6139a16ac52f1b3d0b2e6be8e5a85872334806865d11710ac660a918885571434430808b02aa1b746a98eda854f1434039873e8323431417f40fd90c24af42c780ff01fa064213ec65d117d09ee3b48527107d09be1888d9e84cb1a1434484cd1a35027e04f91f484b3139420d425191a6411a022c3ff0eaa212c6828e6d03fa07fc0fb912311ee39f426984cd0ab211cc06180448433191445441db83b60862125c4470c9e4d2a0bcc6d500f1057608f8c371cd500d60fb80352475016e5d3801300b605e45ce8031173e14ec5d488c70a5e057432e880b04962e8c128812516d909463c1900484971dd4880415d82ba34f45cd9315174905e602d88c70cb23d8c00885a30a5e0edc0cf8e7280b7004c5d4805b17322e9c46380111ec619640188b9f1a7a2d1c5d28d770d8a1d3c82c8b9a80b72e640098ba900622e7c5d38b9d0a76016c30e8ab50fae2e8c35f87551819016e0098ba9173a00c45cf853b118e2e9c125885d02f2016c69e81e91006197c5b68073024a19a45d1424b97362e640188b9f174e2e94362874f20b1040601887c70ffa41d43108d1f0c3e040407b42378dc632c211ac50105c2242a115c76f06890876201901b0a4508063aa8db118f238ea015c63b00561a220fdc16f0ab107c605e8328806b212c01a41e990ba34f43b588031ae605e404a86590cba03ec03990050db61cfc29791d883c3257c11a41d78db61b749a441c791be388c48741c5835648d2090c0210241070e896890c82a315bc0a841b580321e420ccc6c51e3d061e3fd847e82bb187455840d3806242ca03cc0d300f105260a48078829f053c03c40cf819e01e2066c0cd00f105560aa8078816302c403c40a9815201e204cc09900f1005e00b815c82b3005c0ac4105802e04120c1c5fb1325057e29a860107f628e20a8d3610af6398c0778b5680ef204403b414b829601e2099c533235d04b618d8692824f227c38a8391065901de007880f00ed006e0c38d3b0c2a034c163801a824b1d5c6b441238d7a1d3484a41218bbe17740b183d31855047e44d86251d4104760fe8ee90ca5044e0fe917a81fb03f48f040fb835a3252071c5fb07fe1d644fd40dd8c2e158c2b392ab08221d0a05dcbeb143e2fc2056c50d0e7d00a642983170051029e2c99253025d022e2268afa81130614169833d0761017e8498d3b0fc6422202cc6591f79011e737855102262d8201fc66b10123ef2019c62f201500a618c925b24ed009e2509090802b06b40bc8670802700a400a877f0f02013c3b381c5007e011c06e808b026602b402380150f0207143bf804f007e022c0998013004e00cc3b3805916f20b545e9908f17f210bc0fd92d50e09016602380150f0207143bf804f007e022c09980130c521d9c06e8027005200cc3a388cf02a2016457787e51926048431f812c80b3011c00a8781038a1dfc027803f011604cc06e80331476290c6e4899d0112011c00a8781038a1dfc027803f011604cc00986290ece037401488cf0c7e18ac0908367192618743d24047808e009e01380150ece2f1c06e877f176e071401f8781009e022c099805900bd022e08e803e80b3009c00a8767178e00fc019877f0f02013c0e2813308fa004a01fc027002a1d9c467803f00b245c45e34059807e233c8b88047804e00a400a8781038a2f1458386bd0a5500fe0138029002a1dfc3b387810e8e00fc02c80dd175a2dc45e38b590f5a2c1c35e804680b3009c01980150efe1d9c0e28059176e2f1c053801308fa017e05d8bfe80b300fc0138029002a1dfc3c087470d7a01645d68b7116b21eb4583804680b300543b3877f038a029c01f86bd00521e0402c8b6f16e61db45a84059802a1d9c3bf81c5014e00fc35e8029045a01645d78b5701de45dc1a64059802a1dfc3b381c5014e)) (q (ReplayFast.packedGroup 6 0x18c1a544458e8a3172179cc6f1139078e01886d9101a1cf439d84450882137417981e29167010c747489d884637aa3d4d26326790f8e36a83e30e190c5e18b87a88b7f02f4062870683c316fc0f046b594e629c41628c230d6922365d990e917d5222e1638d3a9113189461043d78c4a0f5c14bc6231a7618548568fc9052d221e20a84811e050d463118d3b0c2a0a641a8488583fa34bc91748838ae22612168c76910060bbc1684881a05a41f4745487f9d8a229a2f9ca770be521ee2be8a5e90f3020c03f8670903746246858ce70ed220147d5432f865e206a43bc7dd1141009e1458287004d21d6040807f08a60064122486593ba14621aac3551d2d19d6943867490b702145ec477d8c4634ec4498f44890b1df4312848485871df48f682c3090b37cc242485981b6215e610889e907b036469d8893105d20ee11687f68ef3020c40487789073085494a424b862e092a417c35325151cb6430872d105d20d603c8566905f4a4c42a482780ea0daa412c88f26ce306a410c40f0259206631187dd08222462408cbef0c5218bc78c8be485ff03641a9821505fd112e038844a8fef3ddc6b0406580ca123c1668c9a8fc7022438947c99ac22e023dcc77523211eb64548b96835706ac72347a587960ae432b4791971645fc5cf47858daa1b5c0664781814603e23bfcad715961f9c5674773980a2fe46618bfe8edb1444454476797de2f649b4862b00622f923b0c5e50bc219542ff85268ea706f40db8b230a311d1609189948e672f847318bb08e4b34445e844c5898a2f5238dc1b701f11c261cf8f80884f109c5ea47078b4a1462248c5830a31119629d90a28843119421041d188ca0742022c49108ca0112186c49108ca0c32382c49108ca3482132c49108ca09920e3c49108ca071a013c4650922009a11ac465092208d2090c49108ca048203ac46500e90e66232839883f3119424881f8885b1244232842c8e031244232926488631244232843081e7119424880f28dfb11949a641bb892211940dd46f1892211948bc425388ca124412940518922119402846eb89223b7a0d0c49103411ae624890d08d6f1194882424d88ca1244126469d8922119434e46b5892211947d846b389223e7a352c49108ca2542325c4650922192a292c4650922149234cc4650922400a349c4650922267a343c49108ca421233ec49122ad19b6248846515b904ee2328491027519ae2328491164d197e2328fda8caf119437846558922426a046c4910119194e24884651311194624884651559191e2328491153d190624891808c271244891461188ca360a2f6c4911e41070e232849103851766248846522bd172e232849122c917162488465153917062488465214d16fe24888e4800f124400345b9892223822dac49111b516c62328491127d16b624884651c2916a624888de8b4b124461945a389221194607458589221194487458388ca1244485457d89221194474457989221194482407189221194038457788ca239a2b8c465120d015e23280568a4f1194481451d88ca237228cc4651cf914462488a848a1712442328e5289ff119463a44fd88ca31b227dcf7115dd13e63a98d5e89ef08b475544f5a0f62b045bc438597ee2ff435e834797fa36745bf426b874e49343ff42638ede1d14045838504d6098c1a340778ee21b6403b42b388ca12444d088a711520d2c1ea929f0a02429c03880a3014225c47ef836b06e20acc703416586d20dc40b291a488af1dbc2db845686b71da41ad445781b2115a273c5f90dfd12b606d8c2086b316cc463903d0c3a27141de856306b23b3c1d844ab8ee203f622385ab01f912a62ce8d948923004c5888d4b2381122e10a80090e2912168c882131a75120636b86d507ad0bbe3b48e1705de35ca23fc7cf171911c603f81a488cb11c4232447d90ba06e2161c59d168508ae106856b082e103c4b3822a83732334161900d101206e2239c1790ad511c65198e1088df101c2b1446580262d22049cce308ca35243e6870d05ee024c26c93291a761832232c82713e511861648d1e88af101c2b441c58db211343a2858f038a1652113d141044e37a427f843888a31b6493c444b930a0c2a214ccfb1e85109e35e8bd288432c445698c10882710542b541d1857e481c0e840fb9c6603ea18cc6d90631074637581d0880b101c66a8568880704b41c643fb92ce0d1405a8d370ab101f6430807c830718c40c143f3887213dc27e85dc853f1b0c774411f853e417408f43df90a631aa14fc29f112d0f5e067856886a30064370835087a70b4c0c2806a879b11ec09740938da6338c3e682f70e1a34a420984090106024c1a843c3825a21521adc82f0edd0d5e36c933c86ab0b243da43518f661edc28884b8866301a42748f30865b476c6b0431f8db61b7403c431d99de28b218cc7fb0f650c4e372886520be1d2401e8bfe85ff0d0c17f8346861b18f4320890e85ff214c784876e841b34ec1d6820c82f31b5c0bc420d8c4a34ec6f98217041a0d1442988370edd083669d82170c4a37cc2b0820c80bf017c18a82ff1a76185444782170e020d14106c713041a05e217fc7d70dfd0bee31685fd0a3a1a1217cc4470da221843b1874125de49da155c7e507ad09760098b9484971b7442a40dd90be3ef445d83b305c501360268b910026) (q (ReplayFast.packedGroup 6 0x212c35f80d30dd22f8c2fc86ff0f6647745cf433b8f7613044b38c40839716c45e0802d00262f942258bdd10ce29f447981cb067614cc29c8a711846042c55f83c715e606dc293892507750cee2258f8117b9072e0098c0d17c900b61c88be7039600b215ecbe70722072e2fc8c1c805b112c5ee85b11782004c5f2886b14e634746de86a917160e440858be7157e00b415e84c12116100442585391826156442f80c7122e184c0e5833b176239b43dd8c4086772f040098be510d629cc68e8559016a304c6de88090ede121c1fd9309093607bc5ba91a317c100b653d8fa314e634741c8844b17ba2f041cb816f22362e7c2ac802d0c520c541ff885f11822ec42d583790b1e110c00742bd8b622f040098be510d629c46118a730d522e2c1c8810b17ce2afc15e83ff07f20cec29385191236273441088d5018d20865d88bc100262f944358a7918de29cc68e86e5157e154c77e802d0c26217c0e588090ede0334243930909362dd45f09027044d20262d5801317ca21ac5388c23087e36fa19dcbe7072a0cec5cf42bd9a3a36f42a88559109614e4063891d0aee0af416086fa8f0f036498445b197ce16c4354cbe702022e7c354833b86ea0cec35f8be28d532f9c3548be104422f7a375c89f0722467a110c6d110ba34f4110848c8d532f9c37586a88e671b5441b46eb8d8a04045cf833b80262f944628895179e418419d46a982022e7c5f3837517c5193645d8c8b18a10dd63fe88c50f8e31041ba88bb215a0eac4278c8b1c8119265388c231fe918ce3268579143505262b687b50292306a30bc0eb1d8d0a5e31282968b634a045c5458b8c7629c46878c230ae70f54349448d918a35ca0d9c1b301d60452225c44b1fc22e2a237c39314e629c46e489a1184635441a58349064e00741b580bd032605147ef893b0a6e16a2225c1011fd62e7a218c95504050ed623783b485a314bc46682d0883f0d64609437386964a6c07384fc85bb0854472837284ab23143eb8c411fce1394856424981d6160a0c6cdab069105a61c98a8b15122a444c58daf134223cc744832710d20da48e183c715a20f1412a816905ba0634899410187260d8c20f844514e629c453e8101031e372461188f31d120c9c1a4834b15a20f14006824901360434218441f80262f9443586a914f90cee7ee8bc082032e7c5398a7d11e629c46118dc90726004c5f2833b0c52107c69e810117c22f740c788e722c618cc568844b0789107e5cf839314e637241938a7d11e629c468789a117ce19241e283c7238605a4046809d23410406469862914e2308c69e810117c22f8c1a586c50ae63ba219dcb9f14e60e4c6e483271d1229f44798a711846343c55f841f11522f745f388d302022f8c29e834906963a4463081cd01ea05a419d85b91291107e5cf841f00262f942b7886b173e0e4c5398a7114fa372461188f31d120c9c89d834906962b441e28e810492003404d843181f20c2c4c18926883f004c5f2839306422afc5e7886b1cba29cc5388a7d1b92308c6d388f31d120c9c1a48ad1078a07bc8cb8223039a0924006830116ea0c2c218841f12fa1c5c3758732888b004c86043eb888e16621f4c7630da21f5c6f643dfa16a0f4c1c642418c5241ac30b8240876b158c2b3841101a201aa1d9c58b0cb90d5641083de868f2174334433987ea1bd213ac5b7110d091614681c684431d7c07d40858ace15ac2ce841b2402405c0424039a2e20ecc5d48c730c4a222469d82cf05920b4c13a8d7317fa0d1c60086c503ca00e20f3c9770b610796110894a807345c46b98bfd172a00c45f283550fca202c0f28bbb1e6a1d1c19c8bd91f4e00e464141e58f7200c45f28b9517ee0d7c5bf841f044609140f3852b03ca14ec42d435fa24e30621aac841108a14c43ba848d0f062fdc2228b7e868f1ff47568f2a84eb34ec16982c9059e22243129171076631cc1c8803125ea09d43fe83551e560fac7214275980222242fc92f5076a003c5a381ad1a7a09d45fe86c5175200c45f28ad30a560d1c4bb8223083e16c49b187670b423e6213ac03117ca14ec5ec8fa70b32164c2d0859d0ab60d7c79a804907d221d438982750f0d0ed65ca880b15be210429887830eea1da42468b7f17ee11145fe43b3a0ba415a1bac3b50766003c40487c711ea31f428783750f6923d63e3884f0f660dd61ba8898912b217c01f900d001e0b8c61d47ff90061d7c880426ba25e00c467683a7062a31043ff889504d649f41a989ac91df111c89848eb979614d453248e999761952473c2330691063e53e88f314e2308c0c783c691cb1e1494b46818a421a0403a83c687e329cc6e4832714fa23cc5388c2315a20d2c825852701360fc2470ccf7203e22a2093c56b016a049a46fc0d50f0a326a46ec49f0c021772015ca7b1f4629c4687802a91b729c46118d0f14e60d2411282b291af1d2457988fd0ced235604d834a91a31ecc65f8844919f0ffc3ac8e3a8c8f248c31883ba83e3404c35e929103fa3f7c4ba884d1dd2339421b8963140e28ec6318d3f13f210041ed81f12022191a465d10d1b0e2b245a748c98eb2307a0b1c09d02c6050a378c0e7072a0e5c378417f82fe072245fc4a3093e0a1c3834745951226fc5458c2f0c06154c0b185de83831d140e0489d8cda14623a2c57912911cee125807880c7) (ReplayFast.packedGroup 6 0x16845cb886b14e6372409780b520ca1202097c0130fae09d47f585a123ca3edc3118625081e04b414b84871e7202cc0a78f7f026204bc71782730a99120605a80d71be6227c2b084811a621c32274c42f0a7629d2267c687038106ae018802a82231dbc088843f0356332a0e0c7610bfa1782013c79f004e1e720b5c9b5151605ac1e58da3043207020eed04b20fa22a2070c1dd01c111ae02790be88973a6407c4445878608fc93144438f62302c2578ae300d510f627484db0f690f5e6d68518876b04fc4bb8ad48743004c5d4417982f20402136c0131809032e251849f0e0d010e35f8a7b1f4629cc5248a590a4e0bec3de849f0ff21e7201bc67b01d20c8453d8dbb14e2308c5398b810b9a0d2c88e8fdf01ca14d429d8543006e09b42da85b919ce248c48e8bbd009e0e8402181bf1d6e0e5c06543a181ca2da407c80d90b4204bc0c58f7e83fb21ac53e88f314f63e8c5388d0f14e6268401181ff03ee07f43e483a11ac22eac01e83932386300c89d8141223a071c17d8686874329c468783a11dd21af46b08bfe874329f44798a711a1e29cc6e485350a82150c2dc891d1ac22eac1c983c7064e06fc0de80c8869f0ea414d82b885d334ec1da42e185d204b406784870c1602cc0cd8f7e85b30e444118cc085730c4416c4255825a0f5a0b8d1cf0d1214640b8839f064d08ae73b82550eee0e4481541018ad608ac20b870b0c19028e28e8736805b1b842e3402b805a11145388d0f1152112c5ee802d0c6a004c5f2802b17c20ae43a486bd02022e2c2228a711a1e40b439a8a6b0b0629f44798c2314e637246de8abf1fb21c2445385190dc63df41a58ee90146170215cc44b17ba00b415c863502022e2c2228a711a1e40b40158be10e6a29ac2c289250b0625f44a98a7d11e6308c5398dc906920d2c62e8ad104620c2c10183cb065206fc8f342b9888a29c468788a9005905be08582b701ca01f2015c013005a112c5ee8101171611145388d0f115218a46f18bcf1b4629f44798709205a29ec7d18c2314f238a45398dc900562e7c55f83d506962b442c180e50a3205bc5ae81bf00fa21840098be508962f7468585991762108c2268521025a1a3c51a84cf17be1d54235416f805a004c5f28101171611145388c230692088c53e88f314e637242258bdd15a20d2c68783d51bc62f3c43088a70fca368c384902d00562e7c55f810b0b82000c05185d91fbe2f0435d85a10f5104060098be519e6343c2258bdd005a40b40808b5d005622a44538da308962f740df801317ca0c844358a7b14fa36ec7d188f307960f1c1708235057225f44d589eb074201540b781730d1e24cc291410180562e7c18a8321005a228c0098be50896042c1d3810100be1e1c82a8bdf135a2dd491787910b2e11c453892dd256e343c33a88a922c641ac5f085a110c2092c58685928203004c5f2802b005a112c5ee8abf178221ac5388a7d1a1e308c479902d1152378c4538da302020af472f86070cfe18143d288e0857b0af448b88d51db2031a15ec9210b06479c173834e8507397c080c5390b8100ae15e801317ca112c5ee802d10d629cc5388a7b14fa00ac6878c231f4623cc45388a91bc60404141833a878302341e0851d055e0da2141c7e508962f7455f81bf20960f2c3478395072e0c0411a851b0a3214843eb8bb10eea210a080c01317ca00b42258bdd020221ac5388d0f1152229c53e88f314f63e8c15e802b14e62f0455f8bdf087a06fc82583cb072a0e5c17082350a3225f42008c9106161d5c141443d805a112c0098be517ba21ac5388d0f1bc6229c61182bd005629cc19dcda30566000c2e04101857a004c5f2844b17ba04045c5802d114621ac5388a7b14fa00ac6878fa311e6229c4548de31b4641ac19d8bdf087a2d747f188db16e910f6451844b00262f945ee8a711a1e22a48358629114e29f44798a7b1f462afc0df904b07961a3c1ca839705c208d42d185190d023df4846433b88962f740808b8b157e08348f6928f17622d740df86a707961a0417085a2857b004c5f2802d1b22004c5f2844b17ba23841cb83950bf204045c588a3157e18a483586350c7618e433f886b14e629e45388a7b14fa36f47148d0f1b7623cc45383cb05c208d42d18585122e25f428c8611139a134c2678bc1251e2d7406582bd17be3e845f08d0b17621d5437192990d8210f215ed1ed10fa2ec2016c02d17be1aa45c5801317ca112c5ee8abf057a2e7c19d839112ce13042214473841a105c239444390d610365398a7114fa268461188f306960da41b583c7078a0abc05087528667214c3b7833308190cee73b8be6857b1aa45c5802d17be00ec5f3402d80262f942258bdd005a2d744358a7d11e629ec7d18a71184606fc1a4834b18c20f1c1e582df01d60af47bc868f039713cc319402d889616c43548b8b17ce00b45cf80d3918a09aa016c02d0b622f040098be501a6112c5ee81cb10ce29f44798a71184629cc4d08dbd157e0d2c1e383c506d60da40c681bd01420abc50b8ebf0ea5072e0098be5089616c43548b8b17ce1d543a4875717622f845ba880310ba12ac4628d3d1ae609ac04a8879076d034e2d88bc100262f9406987550e921d5c3738bb117c22dd42558fdd179d034e5f386a917160cec3dd802d00262f942d88bc110ce29cc4d081cb0d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29cc93f803085eb079442e8085171a06e40f4423d90ba0ecc45e4031810a2e3402680311fbd078e406885d118e2bac17a872e810b07940428b850ed2078c12e81ab047a2e2429d886b14e60dd40838fde847b078c0f28085170a21740d58dd9088e041c33c8a731fbe14d45c39283102e41dc11e91510f5201320f1c1ab03ca09740428b850ec60fa45c3886b0bf629ec7d1834d1ef22d4c380853514e634742a89125137e466c37281e317264474670866f0bbd1c06255804b168a2e221a6c085170a0794368876304ba21ac5388c2310ba18a43e784470e82088c1a680e507d5021638081ab06ea09744358a731a3a1f5c46287dd171e041c3aa8c5f1fca2e1c5c48e1f1112315c042470183ca3a6c12e8d750e021a1428d81e5100606ac1ba825d1a7a23143ff8d73107e041c56f87471fca0b8c5c447018bf230e233cc86b04b907961ba81e487470d2411888fd074507960d581e5118a2e4c12e8b91171e1d24555886914e629e45388a7d134231bc61188f30cf214d45c390611c3e2e0c1c886b918ba0d241188369078a19541438981061519e612e8b9103ca2e3c3a4886914e629945c941e5972219e40f246b98d8a003495946218d8a1fa467f441984260ae20f2c1e5119a0dd45c986c503561f5c73b8fe90e2232146398621059e0b4c5c385351b3a2dac3bb82d5083e1c5436a841883cb09741ba8b930d8a06ac46287d71cee3fa4639818910d601ac2e6900114f20b4c0f28c6f0f722e143be85310e9e1ddc42287e51e5119e65c886e504ba3fac4628fe920c22e3444a85f9170e2e2423f886b02ee10dc217813314f610d47d1821d0d0919be04e86b88ccb171c398853b0a5503f63b480fc8b6716cc00f42278c56089a221c6df088500163a6800484c7214413141118b3a04420e2c861038900a642880288c4f218440045cd8b9a189a00bc5cd002d05662e68158897b173425e44b98b9a12e225fc5cd097d056e2e6815a8beb1734337402b8bea00aa2f7c5ef005517c62f8802a88f311e4015415582aa00aa0a5c14b0055179e2f3802a8c37186c01545eb8bd600aa0a3c147005517a62f4802a829b0534015415382a600aa30ac6150055186630c802a8cc31994015464f8c9e00aa307c60f005512d625a802a896f198401544b1896e00aa1ccc4b10055021644a8084844f17ec4654005800a089a131c85304c50006000839884a7094c69140478a8e011a0f4c8cd03d1115671a845488bb11741d0411188ae044233bc5350e89079646281e4803f234c00f454d90d61202264c6790b61107e3bb854c82030834080421d89920872018c031083d16fe29a88dc88531d2433b41e390ba078a010c0210b7d0cc63ad842883f313841984023804607e2012c0250e011bf601186fc900b01a483446b9804a1ae23ffc8c50ffd024e369809290031b6c93141d1804607420d8c59d036109ee402827a85bb0d4c16e434790060d1a3fecd410c990c6e311922c852f0c6c14b419188b20642189c31304d9022e430808a807b0dd401e47f98da227823e4c8b10cb91ed682f826c8d2b0f8434a45f78bee00aa3d4c48718791e9606d83a483fb0e4c9664013802607f20b7c01302dd1e860098ffa86bf004c1af4039802600e23c8c01311d51dce00987728ecf004c3b347618026204239bc013150d01f6009807c8843004c21047318026477a01ec01300791c2e00989fc8df3004c40946e980263062373c01315511b8e0098e2e8893004c22446c380264c9a35ac01320a91aa60098e4886c3004c1b0467580262dfa32ec01317dd19360098ad28c8f004c600435d80260d72319c0131775172600985c88b8f004c5ec45b180262f2a2c7c01316cd1376009886289b7004c5fe448180262fda22ecba518962e8a12cc079106a09642b444278a8614d41e381bd037e06821c2c01307090f5e1eb814287cb004c69a43a58ace15ac2ce8e8487473f7c1628c5d0a8616944e943758f8e3104462907507461f1c1ba87fd006206241d882cf0592079479586df1c863e2a1d1c7c7118a0dd43fe8dcb113239ac4b3864d09b63a5a19bc49d0bc106ee36086c303750bd601886d908ba06b432e807305ea0cdc7ae83e709b90d3e3c1873084e729cc38b86b5084e3f7a047c01317b22eec0478bf682eb101c1f6414980262b4c5d48c01028204f4065413187460a4c2b6412f96d209b456b812f17f204c45cb814f14e637245248691029202d406b8885065224541938c21170207bc1c8839f1a8a227c0158d3b069e0ae460182810d7e3f7c2a186550196149c3de87a082932da40a791e5111205220a7c86b04d905265b485a114e2308c0a48851025a3e6c833414994fa23cc53d8fa314e2308c53c8c6f14e637246d78b6923ca34ec15685a123c600ac7db83ef0bf204c45cb812f17f209b47f58bf10ade2b5c2a38149079e0f94203880110aa2ef460188610eaa080435f87bd17fe303484a83990fd6150c32a85b51302149c323830b073e06f478291ef02e905265b491e5052e3edc1f786250c4604c40978feb090e106c0598ce7029e2ffc7f79324826304bc5fc8feb04da0c549479285074e1e1c06c82970c2a188c69d862507de3cbc82f92fb135a41a41d281ef14e6165c23892dd1b7a056469486f90836052435d91891f0d04be7f5812f00bf0e9c02f412f84da) (ReplayFast.packedGroup 6 0x7f445443f5a0a22a2a09dc7bf0f7a1afc3dd813b051a428c001865d0c9a14d44548a89151e26847d1836906e20e4444f85f90ea61a2209dc3f50fda1fbc3c790a30c9a14e429b86130b52146409d839706d90fd632e864d21c622b43098a8f0a323e8c88d43b393520dc20bac1a702b501b637285b10c8e037413687bf0f7a1eec0368615113e0e4408483a103ba0ecc2b5856703b205d21d9c26d0c8e136c7468a9111e60e4432e838106ca158c1fa85a107650fd6136864709b63a3454888f30cba171c14786330b6e0eca0eec26d0c2a227c1c886e50cba08e40c2838106ca158c0ee85f102722cfc1eb85c71bc62a241f9c9a10d850f5e2d088610b3242d4226873a83bb0e44136865d0c52143c1eb86710b4207742c743d7816a09b41c8865d0cc2171c6f18a8b1522262c47983d701b20bc21ebc3910767412c2c743818bde2a5401543659eda386c9c685f0847309b430a889f072215ac2b381d902ea0e820eccf6d09b247ec1c085f10c1a418c0bd900082eb185401587610272076445441098c2a227c1c8826d0dca197432386ff215a0eac0ba858f03ce171c3b3827d0c660a3c1a6856b0ace47ec20585ef0056494c799815302aa0424371876b047202b21a6c26d016a0bd683782f1864e0972147c64709b61e8427d8cae84fb16dc6da41e78c2a09b435f86e50cba19342d0831b23ca158c31991fb081617bc3b080cf096e198400782db0382136c805874b15223fdc4798265078d070636e933c82eb1974085861504da412c4d88d0f115218a43b085f109b247e2036c5b10c8e037413687bf0f7a19743dd862f0382079c03688ab151e3e8c0ba827d1ef20b6c007826d0c5e22ac2d88a9111e62a2c4c583a10c8e1afc2c7827b0dfe0e9c18a857f1a760b1c238427d8cba09b431788ab152223cc5478fa31516262c1d086bf03e2163c2d8826d25ba09ec37f83a7062a15fc445917e84f718bc326825d2146000438486550a4d07c67bc865c82eb09b431788ab1512292454586470c9a17fc29386bf02ea174c4bb41758f460a2432a897680db079c2d881c10742197406e826d0c5e191c3df87bd0d7e19343dd81f1094222945458a89131629243d1806d0bf217fc44f86ff0ae20e4412e8971051e073c192406d8c8e18bc4528a89137e128403683a10c9a17742f081750a8606f41eb41758c8e1284276862f114a4724544851f137e292431985dd0bc21e8c29d81390502171c18d90ad097a0e34429812d087e05d20f8c1e703e109960de81b7092107c632e80dd04da18bc32387bf0f7a19343dd81f11bae09920f8c62f0c9a17e42ff889f0a3a0e442d181b71de622aa0f3c65d01ba09b431786470f7e1ef432687bb0fda1fbc3c681e703e217842fc85ff1152227c28e8a910722168c479913883e3197431789bf2149079e323878d01ba09b43f787ed0b6207041d087bf0f7a1974136862f0c9a1eec4548a8b15122a3c548892f131626fc7d188f303ce1bfc2fc826483cf18bc326825d0e12079c2b8851d037e412c4c285a307960e440c9830b113e22cc2fc86a483cf18bc00087090a3a149c2d186552272301c2ee41c18cba037413681c103cd07961b4837100ea09ea0e0c0dd04da197431786470f7e1ef435f864d134209f40e0879505ea438a0e0c0dd04da1974317864d0c8e1ef43df827d11562a2c52489bf13420d8c35f87bb0f460bc4145828d0bf217fc26781c1113e14741e7813f06ca168c0f281f109da259c31984bf103109f64df89a10c5e1fb43f7878f04fa17fc28e85a3027e0dc217ac5db06e10bc63d185dd051a1504267427d8fda1fbc3c685e1027e04f4248427b827e168a11ec9a1027a0daa0f8c7bd0f7e149c28e86bf06d20dac3ca828b051a04fc34386550b460fd4212894e83cb09b41d087bf0f7a1afc32e864d04ba07940f889a106d2470c3c785d521c507c613681e70cb907960f281e7951235820f2c9a1137e0da48e1850b051a150434340dd8f76231406e85b11c3e00e461c40dd8cba06ac2fd85350c8e23143df87bd0d7e193406e87e5100608f426d85c7112a0e847ef8ce5109a25dc75d8a3b0dda0fe44d48a151bd6403c1f98687104e272a06ec8c501ba18a47de876681bb19740d585fb0a6a231435f87bb03ca171c7d380dd117602541db8fdf15be288c87b41e58cba06ac2fd8535118a1afc32687bb0ade09ec45c809510f2003c284883f03ca09740f384db1ece18cc3c181f10ce909ee32e81ab0bf614d42a388c50c9a1eec42e8c391882136c0c48f670b9a18cc270883f0f06079433a81f104b908f632386bf047a44d40d5423d8cba06ac2fd853b0c8e1afc11e86ed19c908f640184db035615bc3b38a07205210d429d857b199e28ec3f286bf0c9a13fc39141e78cba06ac2fd88c51a7a12344018879035a003c13d85090c6620fc464876b0ce907960d5853b118a1afc2b787670c9a1eec89788990bf20e441d381e70741021640a80848373233413e4107918e08f2042c1a90a0e1fe43af8d490ef100c60f281070db609740188ea51a0d00c60428b8d03ca200c08386db0032217412e8b6b05a22e143ad80310ebe0bc40d4410783ca21740428b8d0372041c0f482d0820f02145c688cd03ca2174401825d170a0bd45b5875b00621d7c0d4805908a900c60f28085171a0dd412e810710de)) (q (ReplayFast.packedGroup 6 0x224c035821305260ae217ec89f005642b424e83e309ae1e8c096884305020bf41c743c98bd2055444f86d51bca42b2160c77705fe0ad40a681550daa0f8c386841f09ca17ba15ac7770be217dc30d861907c612ec551806b0a0a0c442474055800e017c1f981d70f42136c2d886470742091c36284810cba19343dd88a715162a24548913f12ee268452488f300aa0e441c982c1072e227c12e861b0c32085403582b900ae0a0489440558a720da41b5828b056a0a3430985a912fa294449d830b0f860f2402a81b70289059e3dd85f909a6181c44f839102ce0da20ebc64709b6075c2d843f38f42136c1e9c4f70ce90e1e84988990c3242b214ec5c70ece0a7217fc6d7193d0aee36a840f0e19059e15a805681071b443b28e7080bf001c32381670106136c3d08e8d152223cc5478a891492268454589970b1e120432e864d0f76017c1d08c5d0cea0bfc12e881f06920d2c384839311ce2bcc89d80a104620f141b4879504ea015c1858633099a25f421685830c72140a02fc6c50902197432687bb00be09743848af318ba015c33a84c1225242b4140889f083234ea041c1670b1e001c24088a30f761b441f482bb1eea29b43af90ad0e1a227c2078d331a7604b443082cd058e069403683871aae020c15342bb85760fa436887bb07a6188c312875f083e1c3402785610ab60d7485f43d387420aec12e83930cba1eec44f8c731eea07bc1e991e50b8e0fd46f143558c66197432685c723e2444434342bb81b204020b3c0070902197432387bb02ce097402f820d07420aec26d8a6d0c190aee0df83231d1a0e5c54784cf1f4632420b3c65d06aa412c15d83a1000e12040b3865d037e19343dd84bf1e1613342528d3b0c2a14ec31785c723921e84368875f10c234cc780435585760e843238007090219740df864d0f7626d44db898b1f460d5464884be86ab06fc87783230b8e136c1aa8a348577191c00384810cba06fc3dd8e81072643bc4d989b10646171c4d08d0f09b60da43688a6d0ebe1e3c3868d531156103c25d876082cf001c26c825d09a619740df84810c9a1eec25f816700ae0afc6e682ba82cf17e432e81bf0c8e059c44f83f3215a29b426343f384ba0e8474083f31365136626984810cba017c1d084cf02ce05cc8e544cf8c9a133c1608056899f193402b904b056a453a263c32309b512fe1ce839f00ad12963dd84c1099a134c26390ad113e1854317868b2156177221cca350ecd10960aa802a81bf017c1d38341067e037c14444219fa632ba16ec2dd0ce90ece26684d309a22ae46958e6080af015c36440dd8e8e1d7c06e40c3914e1fbc06142898ada0f6407040dd9f2e136a061d02d1b46168a036c07f01c211c2003c06d0766037413680c30f42136c00386470f7e1ef432e82890c7222b45458a89132e29241a4826d0cba18e429b85390f42136c323864d0462184c2d4851912da181c81a8c8f09de06f48e442898a6e14e435f81d70f7e197432682890c7622b45448a49084208c42d487f48843197431d84e28513075c326865f265e14cc29b87bd0d7e1cac6c0874b0dde10e44e589d1138219042be84a50512323c4848a4e8767037413680c309b6191c35f897715163a320ebc65d0c5e14d487240c380da191c06e80c30cba17ec136862f0d7e14d44bb8a15151617743c688ac818701b432380dd04da1efc3de86bf0cba193406185c70ece14cc4bb8a25151635b488d889d1149030e00383a100da151c3dd80c30263218437f83150496215430d86190db601ac0aa8805026203340eb845500f9030e03680dd04da191c3df87bd0cba097406189b515160e6e12e864d114e368c11787ef04ca3ac428c422fa05a19b445340c38f7e1ef43268c2f131608bc2c780c31aa23dcc48a85190de6184c2aa422f84da1afc32e864d01fa08bc30385190657262c4bb854b122a184a117c6e50a8e1c2c319810b132e30bc518856f0cba19346d086990ab207dc062916d0aee15c44938985045e0c2c1a5888101f108be35f828903ee08bc48842b78a8e19742c7807d0277039415b400780da191c06e826d0f7e1ef435f865d0c9a04ec314862f0c7618e425f825d099e262c21084250b460a2c4bb86bf0a7214dc00380570aee278c49e8e87028a0ecc52740078a6e14e435f839b06560da40fb89a5000e29344f18e86884b262c308851d084a0cac0fb86408843262c35f87ef12ee44fc29c8420899f0974323864d1346292c26c8369099e0e6c44e44d984ba1974323864d05160a342d186410c221474062839b1a45133e1b887a3027212742fb44218c9a168c210851d03ee0caa25fc26d0cba18e431d862f0c8e1afc326844f09b61e847468a8b151225dc89f89a1149214e425f828b051a108225fc3691d0e0e5c432444f84da1d9c32e862f0c7218ec31486bf0dca2184125844f0ede11342cc80e505b61f947d488a685b711341e788610d7e2bec313876b044608fc33a852b05b62bdc29c8420889f218412585470cba193442a86db096e01f424d8599019a1c2c059813908f2113c16d85a30b06099403a861112fa0dac67289a3134219044cb89b316162c4a25bc86110aa1b6c125848726da075c2f887370c3618644b3866700d504ee32380dd027601b222ac661096e003a212c0c5185e262c2ab86f3065504ee09d826c83fb) (ReplayFast.packedGroup 6 0x12620bccf9916363efa034cfe100ce1cc4034861502f23c5c2e341798cba01a430a8d61151628c469d83ad00ce1cc40038647090205e49428fe307de19d471d86fb0eb207bc31984570afd05e632e80690c2a35845478fa30c5e17e41f240698cba01a42e388e30b1e019c89781790fbe30844168891103a096c2e384810c660a3c10dc0d9230e15ac742801907c22bec42885e304364e1a0bcc6470cba01a42e38de3151226845458e05132e238c2c780d90ece228c03384810c9a1bfc306889f074213042528391069218cc1b58369051e47c40e982870d0e0772034c17900ce4a3c32e864700d222a46b08e8d0ec217c426d809110c2339c2c991fb07ae15aa0bcc629115219744518067090244bc03485c70bea21e4471858f01b2096c2b5863323f60a3c01581a7001e144c0bc8c21105a025c7428e33015a00642f1823e82f31bfc11c4069a25e2a444798a8b1462001c3238481251e163c0df83c70722227c72a8af5184220c43d280db0362022c2b5863309b60fbc3a58e3a80cf1f5c106860d020205e444f806700d20cf473244bb96be3f1c5b444b58ba23e2a252c4110ac901b6036815889334a04136448f875a20ba064c8d50191122e31885a288eb29f4479870907e110e60358d3b0ace061444f423b8f12001c326879d117e1e7a0a4c11d11a610dc80586291c9504760a484db1a3e1f7c30f88d3023a1b44104c75f1a190476104814909b6183c30e8d1f0fbe234c21c85b10a6a1e243988ee9130e25dc52584810742001c3268113225a04743f2850d0316009a08ec7df11a62104188811c8413347c3ef88d31a01044e3a3876b022619d20a4c7e70d8a183c30e85b10a6a347c1568789000e25dc4d18a4b04123fac1d0823b051a19140a444399b8a097221bc63309021d2c3f38789000e1b1473d923f0b8e0fbc684870a88670dac5ce43978c1215dc50c42d7912e226c16b85ef0be2322c52341498742191c003879d0c9a009c0a4839706d510be35d86a90f6510b601585ef034e3eca20cc28d06e105560a683f51c9a05521fac4b10dbe1ec21f9c7f3046621fa1f6c6dd1f9d0f9e42986df02aa0e321f1d00f07c61b1c2d443e3a01e1c8c390823308590bf636c880f05f90f0e31485ee871f0e3c3d843b38f621f2c1c7c39900d50bf625a87b085d71b446a942bf873217ba14ec7e51e55097e0aa85f0847714d4871420f8c7e0baa0ebc6db089a0fb20e8c4990a2a460a0d2c7770ce903763bb80dc800f06947f5800681bb037433a41b587ce33120d2c0070f76234c0d2860f112d06961d081b504ba0e4c0d285b10c8e19343dd853503ae074426d86c50f223ba41da88c312ee49642958a3b130e02d406289a301ca08cc11883250d860da40f782bf02721e3c0ed87bd0dde008428c87210866160a0edc4810eee0bfc38788530daa02ca0e8c1d7048e06942d88535074206d412e8393000e191c326871703d209b40ed8fdf1dd225dc2958a89130e268c1928369057e25643de81d083b70e840da825d0726191c39887931eea0da40f790511345075e0d285b10a6a0e840da825d0726191c33a811d05da136c7ba81ef064a261c67788b71dd1047633a85b10a6a0e841c984810e6204720e8c36b06d204fc09e878f0516146445686430b0506d67f0800683530fbc3bd41a5800e1eec6424195913e0386044856a80ab1d9c31984e90b8d001e02a826d000e120402b8085918a3fa401c8e7680af191c02b84db0d8a015413681ab000e12043dd85b10a6a23147f48e7703121734032889518e6367433a87770915019632e85b10bf614d426d85c70ece1b9c6729013144a29d45a7842f086e087202bc00709021b4402a826d10ba1eec042875f210e0d1c401870d03520194283805680cb0194421825f03b50216003848100aa09b43dd805f8ff21b4442e875f210e0d1c401870d041e08fc0d480850d3e210c02bc47521fd015602f800700aa015c12e87bb09020384428876f02cf1b443af81b50e19017e003864700be16c402a805704ba06541d084810da21eec3af870d07de059c21c8a350b8e14cc73081a513f1059e240865d0c9a1eec2fc860d113e0ccc0b389a1146a2a246f185c6832b001c02b825d00aa017c2d884810f760c540e884e7032907462998a350b8d065600380570902015436887bb0ebe1c341f7825d062a017c2d886470aa227e451a87670349015e02a80070c8e017c0708195074212043af86d10cea015c4308a690785015e2d8865d0b8e1d9c29983b3034a27e44c390110c9a313c02b41a59a1e3ba43c588a4832b038403741178cba19342e387670ed9038602a800709021eec3fc825d0eca091c368805f01c2045c0ca88610e7a097c7ba41958b62197432685c70ece14cc7ac8de30766428c54584bf03a2414208bc3010fca20ac4538a9111e63ed41e240e18f76001c240805f00aa075c2d881170fca3dd40f780e109021d9436887bb0e1a0fbc3fc825d114619344538eab1516088c617898b064a0e441c984bf0742134c0d28e6110a204b42e3844d0329045e3b286d110861c3434a81a90e7e21441118439022e0d220ebc7650da2201c11d830f0e7e210c34a870c80ab017c2d880070902191c3dd84db0f420fcc0eb8055053a0a4e36283870eee0bfc160862908aa402c1878a8914920f2417e861b0c32))) (q (q (ReplayFast.packedGroup 6 0x1e1c03380d902020d144d685b702ba018c06d861d0c2a34ec3128623111e082c2b4806d080e0c648138041090e02cc0ba815b0b22066c1e6404190de29c46878c2304020df200dc06701b6083469d80170082075c428876f02224a0400d4041a502019c06d815d111e0d4403c83cf0aba158405a820d0c2a18742fc801700c6006c0e6843f0422081c08280410926125a108cbe922422fe2103c3130e922fac64c8b62820b21a45398a7114f636f46878c231b7637840828d611b522da206dcc3f00cf4a0400b806301b603642db84571fc21e1c2bf806703de081c30a8d3b041615a41f784070422121c6739027017609841be8c25029d098681392d51ac24c3c98342118422096e67b8200840f036c12d801681b7005c06d8067040e34ec130859d0ad2101c3b781d684c3081c7f086150bf2018c4358a7114f6343c6118fa3014d081e06d801722ba081a108cc0317f21ed49644207802e036c0338af51caa159c2b5840708ee1dbc1a2834106c2081c130873f09ba3bd20acc02b1eda17c206dc01702b2019c06d88590bf218540e692d500c608445f88ad718062da45ff814f1b9e29cc53886310c5a3f7c88e8c230a86096627e83488423073467b81c8839b0c7c40d41c99ac24dc45f64159865e036e031886b1fc229c453d8d0f18463e8c42c85f90c2a029e3928449040246aa03fcbed26e22fc201bc4490d0900661c083650ac5005e94080db1a7600643ea82ad041a188c31286150c3a018c00b80d9091e13d4027806d00fe4a142d0920123f6106c17b80370afe03fc42880a680ff21bc5398a7114f626fc6878c231f4608045f88ad7177a2fe45ed8bab089214ec88891d703763f92036c315206e0a6c402847125ba056425c84b4802f036c00c806d039a187431281c9041a34ec30a85f900c60d6c0eb876f006e005c03f818b042209644358a7114f629f46878c231b763e8c4798d6100a62ef45fc8b6917fe2eac3aa8fa50d4e239c31686810b4509663b787fb089a098a108c3b917e22ecc5f487551b2221bc3148a71035e08166118f9a839b34ec3ea8351041a18742e4801b04b101b606d801900da34ec3ea835100f20f3c2ae80b50c3a083430a85f900c608144358a7114f6343c6118dbb1f46014c08281511ac246aa082cbf116be0d245f58da306e501b669d87d506a201e400dc61d0c2a17d469d8625006e0724106801b020a0ee400b81ae806f1b7c2e88e411e5612cc14a800e80334a0406d820d0c46189469d86150c3a018c00c810b01b2123c27a82110ade4a141f7841b00da0cf443484f514e2343c6118d6115ae300c5fc8bab06fa1afc1a48037039a4b2219ecbf117d22ddc5d088db245d01b618a848300da2012108c4f510de29c4687820118062fe45ed8b810a760492081c8a917e1020618f88548033036c10686231a760064040855b0ac2106c0eb83e110a2040a040c01901b6187410686231a761854031833d03ae1dbc040847283af0d1410582108103075c25e80810a1e399a1adc20d0c4634ec14b835a867b018c06d861d0c2a083400c8d3b0aba11cc102c04910c20c7c081844d0ede01e410586b50ed608120a8c86b14f636ec0298fa30c5e18c4316815717f22da45ff81bf0d4e045408d80e708c613f462540bb97e202ec7ff401981b6187431281c9041a188c69d86150bf2018c2fa8151067a158420d8019020a0f841ad83b9002e06bc28684ad089208444288afb0e8e3e9425d421184220d12256c49917e10d6e18a84830423084439b433d80c6036c30e8615041a17242b480b5067905464358a7914e229ec6378da71f460d6c2248c970a760542224c62b0c5e2f6a1adc0bb11190cf6819886b14e2343c6d3820104361d545de421b840212ec5f88f5517b5036e61f92811fc2036a100cd6102c22f4206dc06700c6227c3dd80db17f22ef4601820107de0cf206dc35b00ce227c44d8c2101b612b440e882d0fbe018c224821b23f621ac5388d0f07ca0f0e1e188a8895b17242b3435b865e0d6a252c2df14e2308c5398dbd008619540c682250f7a220c1854499a2422b0c5f48bed17662e8435f875510da36447ff8c0d14e6191432185d70fde26841b88585051a1952239c86b14e629e45388a7b18de343c6118dbb00a60f945fc8b69177a300c5ff83490eaa185c3f586210462299432a858487cb358405d88a686b7018c033889b113e1eec19e87dd105a20741f791fb0836022c1ad83d710d629c468788a91ac20f0a1ebcbf921722ffa1adcbe921722faa19ec4ad0ad50cde06c84a4847f259c1d387e1082e11cc11cc7e30ad5074e1cc838080d3163c2e3853b0ece3d02031c06902ba1e24033825125021f1c32e826d0472036403185f90c2a34ec3128893107a358431782ad0cea2a2c5448a8f132e38144d089bf1f462c2c0e983a10dd21b643fd8f2b0f620a0416383710d6a0d6c8fd928506a9074e18a829b100a165c09c83371f15018e06c865d0dfe183444f91e5074212941c885c70ece378c0318a8b15122a3c54880f5132e38144d08fa311e60d241b58369078e0f140e981bd055e0d5450b4239a50209b403482510cba1f1c2c781bf047217e4775861480371f1c1a8815d112634ec18a84eb0d6a006c39b42398dfe183444f83a10722412c4d989b11342343c1b58d6102720e64015406980d2) (ReplayFast.packedGroup 6 0x2b5c0978bf917e22ef44358dcf037e1d545398a7b1b7a3e8c3e8808f23de05cc63b40cf802e00040068615003e198422a80970c520104326863304ba120400386470e6219744548a8b151e28c44978fa301b2033c2c740d9801a097430a91e5221e035c1f788570df60e4485681ff0982079a067c547037e1a34055811b016a47bc2b5808f07de07fc37d40ab88d2119c71d40978c2a0a8425a87c70732430a047c689239e0e5a020c001001a1854057801f803e17c42f785a1216a3e42000c00d002e0004020808f172e09b45d58bf917e221ac1c98a73002602aa047c0410002003400b808f0f8e025c12e85c709020e843b3839311523c5c5448fbb085d025e0c28040811f00040068041020621ac5388d0f022229cc4d080ed115101060008017001a18540478041172e09b456b8bab18062fe45f88bbd17b621ac1c986bf0eaa39745398a7b233e303463b8dbd1b92268429e8fa307de47ec29f8e890dea17bc0fb87bd0c5247bc079408f8c2a000400b800d20ea1f1c44f839118e6025c1d8900105920b4c040856b0ac602d41c085c9096204a409580cf0dc2310c411827f01d22d2c1d08eff1705010630a8001002e003400c85c9011e18cc12e85c709020e8432e8767072622a41478a8903ba268461086c301ae04e4020408f802e000430a80190b9221ac5388d0f011e15ac8fd83c2811f003400b86150032157c06b8c2111521854375847e8003005c00086151a760364047826d17e22ef45ed886b14e2369c34b8bff0ff61b643e5408f9a760a6c4448615002e023c2e384810ece10bc23240d9800218540aa80d904d905560008615002e05542e387310ece11920aac001011f061430a4001802e00043e3889f072242b41d5815302aa09b43b3815d016a15ac8fd8187011e136a0aec0170cba00340adc2f113b2261a0aac15310d629c46d3815b17e22ef45ed84490d2e14ec5ff87fb030e00b40aa8a0523f6033c2b5415b90d629c4687820102a5055636f84af0f61054e1cc802b021305540a985d08003005c000826d0b8e1cc43b38465000209b400b84810ece1cc4006825d000e056c61088571e1642b4260810903fe0d342b583ef06f61bea000c15d18062fe45de8bdb0d7e1d547f2815d180600345cb801710d629cc6de8bf9177a1d543e88bdb17e22b5c53d8fa314e2369c6e4854702b6215c1c890ad09820c9c05a85670ad617248fd810b0bde000431491f123de465c3834185802e096a0aec01704b6005c0ad8857072200340ae91fb015e17ba0aecd91233e11fa0adc14d02b215ac2b180d70b9104465c78b8517121d5438f410590d629c468788a90c7e2f5466e88a6820709b42e387311e2d03b631f8b9d22aa0e4c77485d70865025e0c2817b0ad647ec01540178c3a005c4e28ab5118e30840c080970b5e259204bc61d002e2714463810304a20e44006835901da005c46381031fd6003430e8fe9156a271462b87dd10d629c46118e130f7615ac76883ef012e3bb485c885d0989040e42f859b0cb205e2076c1ab0c8e171c29d80310c661934463858f01de040c849805b18c23d040768995133618f44d0897b06d60da491981410489040e0d5853b0e623f4206dc11f04fa209486140178b66005a040d1fb24021eda00fd1ff0bdd006e85a8158802f187412888d31fd6007c00d826d0b1e171c00b80ef1ba60b5a00fc59b003d006e006886b14e629c46e48d0f18464d6466888a91b4618a416b8161003619145c48bd7173a0f541a58349223a0e4c2c280e7003a16a2031c18502f601060ac856a802f09b42c78aed0b8d0036940801712ce188c0068063251e020411f84c1075a0e9c1c8804101b621ac080ca7314e229f44d08d0f184623cc10083c515ae2fe45d58bdb06260da429d823d181a0abc0dd40db8fa6188c1cc85ef005621e40d385d103d5010600b89670c46003419b8063251e020411f804104b603665fc8bbd17b6300c3aa853b1ad1010600b89670c460034031808101b208fc26083a7072201042b587dd03b217bc314886b14e2343c08188a915ae10345d54081877a0032036c51f0c5a1a32020c6230032074c2b3401b96b605845b4400da502005c4b3806300363f84006831b103201b41cc400d80363f843c48017074e259c311823f0722018c020800d17e22fe45b483131d6d00364358a7314e229ec53e89a11a1e308c6dd88f31ac222a46d1834900a62e84322800d06960dac34980a100f30b1427e406d90d629c46878c2304023342020cfe10036005c4b387d3074e188c11f83af0722018c1cc8381085a17bc015856b0ace18a40d3813909be172425a890108aa0a0439b91d10e8e21ac5398a7d134223cc9ae807906da4df200dc01712ce0e440318fe100360c6c4358a7114fa343c61188f30e4a09c46f1826880373f8400b83a712ce188c11f839100c60104256806d0932006a036ceb7097501060318017074e259c311823f1fc201043ee83b909820ebc1d68391003201b44308067055202042b581d902b2102c21685ef08f21cdc22a850d061e30d2040c335010101b6367886b14f636ec0298a7d11e629c46878a73134202ec03680799d6e2da2036c8a7147a0f141e381bd0781019e430824a808317244358a711a1e369c00c82010436006e5de875517f1006600c8566802f4a0400d801708ae)) (q (ReplayFast.packedGroup 6 0xdc12e801b07420e4c00b865d0902193400085470ece171c45490ef15162a242c7898b13421b0c0448f17047a050436081a0811316dc006825d07420e4c30a8567016a0bc201bccf7001a005c000801b006e022445486290c5e342c5f48ba1171a2fac3a486bd10d229cc4d08fdf0bae470a044c0af000200dc30a91e9080e16742b3801b00320c6c0068d0b0be204e497b90b501521d0c0a381a306f21b8414c88570b22214479583910112108c3f281ed04464e0c22e4037802e21ac5388d0f0402003400b886b14e6006c5388d0f1342185400fc8a90c5211fc9b291b70be1006e000800d002e02345cb826d17e2053c00f831b0b3a04bc856810b003602ec2fc8d3b0c4a373c2028629006e04b4601829b01d611c42e840bb811a09b400f8001063642b42ce91e9113e159c42b83ef080e1eec06881c107ad00de0df8a7d11e629cc6de826d17f218a4318862d1a162ffc3a480d90fa2033a00dc0410035007e0068017011a2fe40a78a7b1f4636ec5388da714e626fc6e48bf1172e00045ed801f0176300c2248bdb0d0614ec56b8459140a16dc06d86910bf238b401b81bd09e2028c26185dc817714ec047cbf901031afc7ef401f97b6005c5f88ad7001a2e5c2a38615003e02045b481bf01de1a4474e808e811b00040068017011a120432e80bb0636167485680c9008218bc22887c709b610e444f829b052e22a45458a891522265c47982ad0d7a1974317859d04ba19341a490a311ce048c09482310cea1d1c32a82e11302198c2c740c9800202ec00b808d0cba0034398801b0c5e22a45458a911316265c479862f0c8e001c12e864d0e12167c1a490a315a203942a18ce709b61e8411880cb06fd006e2ce800d0c2a020400d40bb802e023432e84810002171c3b380bb008214ec3e388e32146163c35d86a90b6e1f2c01682e88177023400087310b8e02ec29d80170ece428a05dc0170b8e197430a808111c6163a046ccf7011a3584064801700022fa405d8dc31516265c6d788690e922fac7cd8ce68177005c00080c9063642b42ce808d1a1602ec08f87c708720a6c07585d1104620a423881b1025903ae14d831b0f963e2c42786df1bde12e205dcbe917d61d2405d40c9830a0236000800d0c2a0104040808d0b3a006e8f4801b0acd023600b8001003e3642040c5b704fa159c85680d710ad014e0389082808318543e3889f02a642b200fc615001a18a42f8814d10ae0ea485684110481000600680170002014c0208b9704da2eac5fc8bf1177a0e4c0a7875514e629ec63b8dc91f463a24348801317e22b5c5cb85470c2a020400f8b690c5206fc05f808e8083014c0008041011a151c006856f002e197404bc62f074209741c988a902b60cb45458a891522167c4cb823d11e6026c064913b08950236006801700a601046c8862f15862fa45d08b8d02220e4c4348a7314e229f44d08d0f11e60dac2a283c70282175c04685ed1fbd020630a91e5221e47ec1c04041801a000430a801f0c52014c020825d07420e4c4548c9d1516163c4c5901d23c9014e000800d002e025c0298b97025e020460187c7180609b45f88bbd037e21ac53d8fa300da29c46118a731b922fe456b869101d62ffc35e88e701b203cc0b88249069503ce4358a731b7a042c31885a313be14743e080bf0bfe043c0a840eb8ff6218436c803d0e7200b4222408180a6005c000812f012e00340408b96819f2b5c1e58709019e146206cc5fd1ef9033e11a858305be1dca040c26d17e221ac5398dbd177a2fe43aa87d1037e29ec7d1806d14fa23cc5388c231b922b5c0408171069603ac079408184da2fe435f8bf110d629c4774854314e644745de8755037e2b5c04087170d7e29c47748a731b7a1f4453e88f318460f2c38484a5069102065f88bbd04da21ac53d8fa30c6206fc0368a7118462b5c12c8bfe80a700040068097019e014c24080d90b42042c00b865d04ba18cc3e38d610fee2a241118103098242b421c889f053610bc0408255038a04a43a584da82534254476867503de0ae2081c25d1ac22a4447987091516262c568864d0a8e09ec28c86bb0d5219f43e5802d0886026206cc0170205014e0678017012e000400680530b4203647c48747218a170c3fd808b06ad04465f48755176503662d086290c5e055c321864501b22b0c5f48b8d03222fac43486bd07e629cc53888ed1dd216140fb865480a7014c6c8410f83220ce2029c01710d629ec6dd805314e2308c6878a73019e1e2404b862f0c8619145af80798696039c1ea834900f21a4a067c097001a005c2a380cf0c66120400386470e621974087810b04ba35845458a8d1522262c4798ad104f60ff424f85210bfa1352087c097002e033c081c65d001a0974319858f037e18bc3268d610b3e03ac64e8a8b151e2a441ce898b132e3e8c47988d902e203ce1e590230b050366430934b0b2611340e08486819f36440068017012e0004314862f02ae2fa43aa886914e2308c05d834b019e21840728a2e819f18bc5af8be902ae1d544348a711846343c53c8e290c8a190c31480bb0696033c43080e507aa043c2cc84230a49033e4348a731b922e345f4891514e2308c6878bed158602ec1a5871707aa0d24073911d110a078204bc001001a005c2a38615003e18a43308455012e033c6018b9704da) (ReplayFast.packedGroup 6 0x7e00f8001006e3fa473b87d71a760b4c3dc4037806e0dd400f4037802e007c0368001006e018c42f88c51fd239dc01f8d3b0c460b4c16785310e662114229880b05c6003c03d8c82806f003400f8031002e00dc4358a731b9233ac53d8fa314e2308c0368083035600042a38fe91cee1f5c1c8877d0eee05b4865862b002644441f84083806206ac5618ba117662fac3e48bed072621a43628a7314f229c453e8fdf1b9226841628c6f184623cc2a18e890036188435c85a3070616d203fc39310d602345398a7b031e11d42a1854113423e8c17d8a7f038d01b600086d1003e018c4628a6d0411018e3eb8000806f418400fc001002e00343eb806d003e105413a87b9032a17e4242931101d229745d08dcf16a9007e036808300021f5c01b800d002e151c00f806315ae2fc45de8bab26222ffc3a78393048e1ddc17f8dc718ee0aec04c8a7314f229f46e489a1058a31bc4798e89003607bc6718c0314ca1ae4310858500e2246c2d48985013e07d4589406399e6005c00089d917421f241c9806f10d21ddc5398a711b92343c19281c903de338a00fc06d010600043eb8037001a005c3728615113e0e44639807f10d629cc53c8a7d003e37244d08c6f11e62ef45d5931117fe1d3c744913b048e1ddc37581ef19c6018c0ac8c0300d604e435c8621055a0dbc2c281cf139d007e0068017006e01b430a80010fae227c03f801f14e2343c6e18c73072217c42f7817b014a01ac59f85990b220b4c42785a1083e326c07487471901007e4358a7314e22684687801e80ff003403680010fae185444f8c730106005c5f88ba10dd601bc0b488a7081e4d04454904f191a18a40bd85f080db020c00087d7001a005c05d806d082a3c0c3ba82750f72214c03c886b14e629c453d8dc91a1e308c7d181270bf2029a03cc4a906360b0c53b83de80db02ec041803700f201fc4358a7914e229ec6378c231b763e8c0648ad7177a2ffc097874f037e01b405788e7016e4a6c2c280710c6e0f8a05bc0b701ce0452057c001006e020c05d807900fe032409787d7017e373c2fc80ae817f00dc0648bff010602ec03c807f10d629ec7d18bbd025e1d3c56b8a7d11e636ec5388c2314f231bc53986310d8a06fc0368dc911ce0b1453285830a86173c27e86a70e4e1484231811b017e1a8c28c40c990d629c468780791ac202ea03fc44910d629c46878da700fe22a45de869717b501fe4358a711a1e11244548bfe80f302ec0418037002e2b0c5f88beb0f9221a45398a7114fa36bc6e48d0f184623cc91482190e6a01c44c2807f0f1201e48b1816b15a20c2a05dc08300021f5c30a80af913e42b420b86ea8107003400b8b97171a44840418017000200343eb80370c2a227c1c880af082a03843dc40af97222e345c2874f10de3adc5388b531a1e1eb4314847f0be217bc2d091e525ee068c05285908107005c000800d0fae2e345cb8037010618bc0578b851e061b4c6598f84815f2e5c5c8874f1f8d020e00b8001001a1f5c01b8b91171a2e5c30a8041113e32cc5c9839101062e1413a916f0645020e5cb874f1ffd00de00b80011eea07bc01b804d007201a46a18e8880d32eac8908ba0809b00043af87d705763dd453683e9001a42b4096889f1a760a5c04182cd058e28d42f984711aae4b74153403780021f5c3bd8a6d001a005c5cb8b8d006e448401cc75f0fae0aec7ba8a6d0da20fa430a889f191a0b4c031817b08720c643fd85f11e6604d439f403780020fa400b800d215a227c69d86250ab61584041804d06ba11aa00dc13f2385000601b80af09b60034000803100360e8400b848106be19d400684810d7a06ac4628e1f007231cc61c8c2118ae0604034885f074a159c2b5859d026d01a62e3806900aa14ec30580e524b1026e4d08a491fbe066404d40af815e26cc000800d006200dc00d83a10726005c32e88c51c3e00e48258c390b1e315c8f28014815f00340008031006e120400d83a11b922a0433a80170113231469e8803002a1dac2c682e308760c3c423403780020dd40008547002e00340d580310036022401b92d517462fcc5f48ac7015e29cc2a640af872637244d082c51fbe3a2419391c306d2150c2eb813d0baa073c6e785b9123a0dda04dc5ad06d5022600083750036003401b8017000200c40d5854725aa022404b886b14e63724675809a813f06f404f409b94fa23cc6e481ab0a82231470f8391084d025e96a907281132b0c5d08bed17d60e4c3a48c77197a21a40fb8a7314e229f44d08fdf223a308c47991c30a8616941a58e91027a245c0868376806f022401b408d872621ac5398a7114f6063c23a8dc91342338488e8c231f460bec193834b0136071a044c01b001a000442e8017006223146b988031c3e163404a83b7072231cc03988ef0c4e106c298919f11122b7a01bc001002e006c00ac85d118a35cc00a8d3c80374184000401984ca1a3c34685ff0a3a122a009c1bd0bfe38b2000c001003600645fc800d172e2eac1c98017029e29cc6e48327016a09b47448a7d11e62fc400986150ace16dc7408b688033006c00b800d0a8e00dc32e80890ade025c00080890b3a003401b825d00360e841c986150ace02d400c862905e9006630a91e9080e16742b38019063617c409c92f701521d0c0a3881f0dc20a6414e4089801a)))) (q (q (q (ReplayFast.packedGroup 6 0x225c03c860e803f3f8412e87c70f1200042d888d30902029426d86bd1fd60e841c9835f0cea020c29a897912ee2134295925905960ed44bd89a3151634fc11986c306d2007c192814101f2485c4b78926803f18fc10788ad0c661f942978783107d006e010826d11a6191c08e8e9f0042191c00085b104da1cc400d84db0f42007c2e380990a6a1e445448148803f047446985331fa2438c21b858f0c5214bc357401b80421204398826d0c8e001c00085b10c9a1c5c7f583a10072171c00f85351fbe3ba44268977132a261c4d48a4b1fc209741c9912d2386006c72d802702821fb42e04039874214cc7ef8ee9109a25e44ca8987135226f401c8fe104ba0e4c1a58349225a2a048e18369003a46941458941127500e629983a10c9a18fc87185bf0fda1fbc0f282870f36142c2f28603027e2272010c00100720084053809900f202bc5e68bff17f214d435e8fdf14e6021203ccfe10f8e234c7f586d31982225c04f8c7300f2347a057c039013200843c4800119e6343c611805d114e368c10c873506921614118871d11d23ba2053c021014b1f1c3fd86d90f66027e469907508c203da02ecd0f184608642b94021807215bc0008feb0042026402e8bcd18062eac5ff853505da1b145328ee9109a14ac92c8a73130e26a411880850dca3f845cb83931d12006c72d88c306d2479c14384311245021675c8bf880bb01743eb8039004202647f5856f00023f844358a7314e2021404f8dc91a1e1aec3bb88a70e1e28f48858cb2813f29cc53880851a1e308c10c88a71b460d2c1a483d5147a1dfc19d81d50b0a2a5c07386cb0b51017601080390132000496a805c8133234c307864f05ad0176042886a80433fac01c8001003e01745e68c03175614d404c8bf90fae3dd43bd8fe103de0fbc01040998d7e3f7c92c852b14e603941118db1177a1da42238faf0cb602b202ec86100ba21ac538808d9a1e308c45382ab0691017600f800110d621845388d0f114e22a43f2862905621c5c5398a711342343c61188a71152368c10c87e500ba212c3ed834b07aa1d1c35086930d7e1e645e28ba3176a057c0f2405d9e9e26845e48b9b0fde16147ef88e90bae106200fc86111a63f84307864f003e17c404681b500ba4d2a046cc7310ed02165398a711a1e3d3c963405d8b4e166201cc8d300ba1f1c7f080391fd61b4c660889718e6347c30782c900f30b4c28b87b70f5e12e201cc05d1fc2000403c886b14e629c453e8dbd1a3a372461188f3010a2f345fc8e4517b62ffc5cb8ad106261af411b8038810b3f845398dc900024d645388d0f1b46020c0b08bbf17aa14d4139408391a6183c83a407980ba3f843c4871700f221ac5398dc9010600f45fc8bab21322e5a041ca711a1e308c4538da3253e01ee1ea805280f31b643fd87c711a61ce43e58d1f114242b429686ab0ed6234202ec05d000201e45e68bdb18064c545ff407980ba3fac000886b14e629c46e489a11a1e4b1c45488a7147a3f8408280791965017602e87d711a61d7c368819d0ef500865cb83931d12490c4c3898f19de3ba469683690d9a1b2c2a882870c02008203cc39303850176000805d00db2f345fc8bdb043e300a02ecfe110d629c46878a7313423fac454862900ba183c46982d680bb343c076805c80c72eac0498ce322162e5a026c3cb18d20f1a020c4f109e605da01cc26d15ae28040dd8fdc806f218436c87aa806714d4181402b98360e3a00fc64f0c1e17ba00bc217131900364ca8a731c263ae42624001802e000400f8085000200ac00687cd0f2d003600f800100560fa426d826d001a097400b80070c8e1e8436280330742207c453837f151603a44bb849d090a104c2ed83808067007c000802b07d2136c20a826d002e1974006825d0fae349c3ba82750f72214c2c78079037e171c3b38caf15162a3c4c58fa3202a049a015c01f04da005c32e800d04ba000401587cd08b61b4c01983a1072600dc6b08a8913420da414087b70f66145c41182bb0e1a105c25c4037801a007c12e803307420e4c00b800100561b4c3e6826d0c2a00e48de8c730472103c01b80410cea136c37483d3132a1f944d0914880831b4c3e68777083e338c17f814b05ee17c469c91d108a900de13683a104ba0e4c32e85c71bc62a2c4c580e90eee3f346714033802e000401586d30f9a007c136865d009a136c020883b0cea1ddc671870d0426105c69d869a8057007c136800d04ba001c3238033074200dc26d87a1114e1b1440f837f151625dc09c849d0bb618540154037803e00cc1d0826d001a000400b86d1006e018c32e862f0da209743eb8a6d1eea1d7c0f78d530a620e4c192918d130e0c046878f0c80c700e40004037803e09b401983a1001a09741c98647002e197400085c70ece378c8778a8b15122a3c2c78e0513423e8c361836902720a1c14683550c2a05642b580d7152500ce00f826d0c8e18cc0268033003e018c26d4033803e09b400b8001009a1e84003864709b61b1432e86330fae00dc0198a8914921e74006825d0eee0aec17f809904da00cc54888f31516265c4c5864d06921c241188ad1019500de00b8001003e136c3d080370c8e0a4c031cf1b0ce900de32386c5000e19742e38767195e10845458a890a763dbc52486151abe13e43ce87470cea127415d82ff0849) (ReplayFast.packedGroup 6 0x1d1c0f78353006a11340458f570b3100d63b780cd0685008600d865d04da18ec31c8629000216c429985c700ce120403e80e5096e02443b785f705b61274566400580061cc400290a304d90016001801b09021cc432380010b621974002825d04da3f7c77489b3151227e44c38ad121160e6a002c00300361d9c136864709021cc400085b10cba19347ef80bf15120e840618ee912ee27e44d1908b089e01d41438368800721ac0008003179a2fe460186bf14e63d3c53d8fa314e600040018bcd00362fc45fc8c0315ae001488d8039172e01b45ff87491b7a008435f8035017501b60018039172e006c0008bcd17e200145398bf900da023c53d8fa3223636ec53c8e2914e6372468e8dbd15ae01145de80fd16d206fc7b9869d239e1712036c003000201b201cc00100062f3400d8bf114f63e8c002911b14fa23cc5388c2314e636f45fc8c0315ae02b45ff87491d7e01ec1a488d7046200e2056c00514e2308c000800300362fe460186bf018e1d1c3da8755177a02dc22384ab06960d24072822300fa198405640c786422f345f88a7b1f46446c53989a11a3a36f45fc8c030d7e2b5c75f806d017e2eac0648b6901fa2ef45148ef91cda1eec3df85190aee24747ef85390c26031c20e8c070ab103265f8806d017e2eac5398dbd179a300c5fc8ebf064229ec7d1911b14fa23cc4d081bf1ef217e406885370a7215249648e3b1d26194c3dd86b3113e0e4420e408f811e300a060cfdd17b500160018bf901922ffc3a48a731b9236f40008bcd18061afc56b8005172e00d46a880210177184c7ef40058006300c06480bb0ade29cc6de8001179a2fe45ff87491d7e29c4611801b17e22b5c068853901822eac002834b081a065c07c8075124500160018c03019202ec000801b17e203440608bab0ade29cc6de8bcd17f22ffc3a48ebf14fa23cc35f8ad7037e033c06a8b81115e14e429b8a7918de29cc6de85190ca627243098ca700090356000801b0006300c5fc80c917fe1d245f881bf017603045398dbd179a3afc1238bab14fa23cc53c8c6f15ae1fac206804d00ea25fa060cbff00362fc400080c116d24e0418a83a706a64c247b4833f01aa18640f940c186c60c842b78bcd17f22ffc3a481bf019e29cc6de8ebf14fa23cc53c8c6f14f62b5c3f580c101b1033e53e88f314e636f406740c1837e3e8c6dd860701821a3c0d981ca81b3195c1e340d1980601ec5fc40cf8f7e3a4c65240bb800202ec5fc40c98c5229ec6dd8a791c5229cc6e48d1d1b7a00040018bcd00362fc45fc8c030d7e2b5c21580c910c23f7c0678b971aa201145de844701fa166409d8b68819f21842b7862914fa23cc5388c2314f238a400d8bf100022f3456b80bf17560d2c07281970b3201f41f5842302162ef46f880f90d02248a064c00100062fe460180bb8d7e02de5398e451fbd02964df855302c64872042c5a50aea1552001cd91000618bc00d800117da18bc5f48bc310d614d403dc6bf1eb5000e00180b7000202ec03d886b14e2343c52992d519f202644358a7d11e629cc659808517f61d2405240bb800602dc00d800100f633e419092d50efe319431d86390c6a02145fd886b0fe629c453e85a3184623cc46b86110176042c15e8282817721ac53e88f30c7218ec038898514c6458c02640858c7618e431a87ef0cda168c4be886b14e629c453d8a7d1b7a34746118fa311e6021203dcbc5178e2c9405d4003819202dc31d86350c52006c000807b17ea033c4358a711a1e229c5e2886b14f636ec5c7863b0c7218d431487ef02de21ac5398b8f1b92354453e88f314e2308c5638ad10b82000c2ec40cf8002006c05f8ba310d629c40678e4e80f701ec67c40219d7e008203dc717019202dc31d86390c6a18a400d800101a203644358a711a1e308c03d886b14e2343c31d86390c6a1fbc33680c312fa1afc4358a7d11e629ec7d18a71184629cc68e8dbd013202160428757009a06fc21585c081b32f2435f87ef0af2249c43580d794e2308c539834b01ca01f47ef810b0f01034600d8001017e035c0688ba681af1fbc2d1866d0002006c06b87e510d6033c4358a7d11e629ec7d18a731a3a36f435f8861155e02143a3875501162e643b784b707d5035e5cd80d190d6033e5398a711a1e308c1a5833b01ca042c03e40c9816e18d45eb91550c6a00045df8bd3003603244358a711a1e229c4358a7d11e629ec7d18dbb14e2308c5398dc91a3a36f423f8635157618ec31c87ef0cda15e42d1897d124e02143aa87570d3a013433f8da10775032631a8bd310d6344c31c863b0fde19b44be89170b460c8431a8abb00022efc4358a7314e229ec53e8dbd1a3a308c7d188f3010a1d5c02681bd037e19fc21580c7050502164f58ebf015e184428c808504ca148c1e383ff03f502de05b801b17da21ac5388d0f114e15bc3f687ef0c96065c6a340bf80ce04c41d38c21029a366205bc01b016e2fb205dc7491ffd02de00d8be9003600045e886bf1fba2f0a057c7bf11fa1bda053c619057d02963f987f10c7600d438488d70bb1027e3e687b30f6229dc994800a81331ff4555408584ca18443474083a1260e1c30d8df280f30fe401285a90d0e180c186921c8073184c28c40278e9e0b545d640218fa2146200fc5350c06401a00dc8d3004209b400d87c7003e)) (q (ReplayFast.packedGroup 6 0x237c4ea401780060014323826d00ce2a2c7b780dd132e262c6178a89000216c43eb801b002e09741a4834b01ca01d433a822d09b63dd403d81ef1fbe0c947b983290a663c2c2c780b50b8e186c24d806d24a61b8a03ac0830fae1b9417f808f01560f2408b80a91da9005e00180050c8e09b40338a8b1ede03745478fa3003619743eb83150dfe005c2fc858f01be3de41b08629011d019e002826d0036197400188a71bc622a43d085c70c5201b2029c5351a3a0292002c00500061f5c00d800100a62f346018bf10a6a17ec4358a7314ca34745ff81a90aa1014e029806719ee0f92033c77b07de021c4358f2d14e22f44430808c80a744845e140499ac22f0a00bc7d70dfe186c30c806b042e237c7714005803600145f68c0310d629cc5388a7d1a1e308c4798de3002e2e9c4538da3205a40bc19d858300a6458c01cc1bf12fa013200bc0050036300c0008bed10d629c46878de317ae29cc6e48003002e2fec01c8b9301564ce201cc0050036300c0008bc917da21ac5388d0f1bc62f5c00187d700fa024422a40178fae28d44308131025a2e4c0558166800b00e4362884b000601240028bff10d61d7c430806d14e629c43308c230a1a1f6a002c017009200e436280050006019c4358a7314e2268468788a711521e64314806d17222c5c1c98ba480db1f5c3af877b146a21841758e1b00e9019e2b786cd0d8a1aec3eb801b1bb621ac5398a711a3a26846878c23114e368c3f78799005201b45658b17174a40b415986f1069500a63af8028802f00e4362884b000a000c3eb801710d629cc68e8dc900ce2ffc03d8b9680cf006c00187d7000a00e4425801710d629f44798a711846343c5398dc90132012436686c500ce01b44548b91205a18e41ea870915a21762033c75f146a04b47e5808a809300e4362800500061f5c00d804915ae2fc45ff8bdb10d63dd43bd8a7303de0fbc6e481330bf2181444f8391064a10349568b96809300e400280030fae006c033877b07de0124435884b0fae006c5398a711a3a26846878551114e22a42fc879926ca227c1c883688093212c3eb801b002e21ac5398a711a3a3724687804900f7212c3eb8f750ef607bc1f78325180e1542024d1f71719005e37f85f90c36186472f801700d500e6002800300722b5c435807b00922e5c06080ad08de2eaa056cbff10d629cc6e493810157020c3eb82c10eee0bfc22a83c90152227c1ec861b0c32214c20f40a98722224c1928159220d023e3eb82c0809301ec4358a711846000c060808f0fae11541be834906961ddc10a8dff10720c3c11180e504f209dc024848908f61652048c315074e1bfc2f483d8811f21ac5388c2314e6268400187d700fa2eac1be87771bb6085417f82b50daa04e40548f9d06d501f600187d7062a0e9c37f82c10bf2186c30c806b042e3b8c19f83fb06c20fbc3c2871280f721ac5398dc900061f5c0008f750ebe1b443bd81ef07de01ec5cb83250722227c2fc861b0c3204cc20f8bdb05f229a471e407b8ff200a4060403990d629c468788a910d6006c01c806d000a019c2b78a7d11e629c46118a730c7618e4746842b114e08bc0618acb0fde25f47ad86410b822c2c0df804c80cf364403392da80db2fac033ccf71d1900e600280030fae006c7ba875f0ef607bc01c806d10d629cc5388d0f1846019c51a886105d6386c6e180759eea077c36887d70bde17dc30d86190162107c0b34067915240b46e486350c7211fc2158f7300cd01b601c87d70ebe1fe4014886b14e2308c6878a7311523474655863516e62c2c06186411fbd00e64358a711a1e308c45488a71b461fbc7ee929f0c9500a60148a34800b000c00d800117862f3400292e910d629c46878c231bc6229c1a48bbf0fca088c010c8610cd100160008bcd00362f0c4358a711a1e4b1c454902d1bc6229c6d18629177e1fbc2bc892701ad000e00180050e62000400d865d0b6214d4136862f21450016001826d000a1e8426d8481004200042d885390a6609b400d865d0c9a229c47f8a8b1522265c479803502160d2c1a488e704621904491897f01f206dc02640358c9a163c0df8eab11ce0134118864112fd0086001826d0e6200143d0826d2142229a002c0030e62191c00d800100ae0014010825d0b6214cc2e3826d09021974326803511522a2c5478a911462262c7d188f31aa22b4401c858f01fa18cc37c90fd0df614640fb86128073262c32e864d037e07c41958170806b16c429985c70a721204136865d0c5218e431d8035021603f437c803903ee1bec5168d0f1846019e2e088a6807314e4299864d0c82248c06180f91f5100d62d882b700fa08144954021800600042d880050a66171c430871709021cc4323801b00ae09b405f8067074200844548a8b151e2a44518892f132e3e8c479803901fa18cc37c88cf1c761bec33a874703de0d4c01a86db089a022c2c3850d08aa03fc2cc40398cba19342c781bf03e20d2482583cb0d1a473c2a5854900ea046c71d8a45049e02ac3ae4021800216c429985c700ce218413684810036197432686290042265454488a701861f94320828d161619d43b5808b0ede12dc03e83eb06a6033437c8035261207bc1c886fb063a0da2010c629000216c429985c700ce21842408dbd1492008407e86330df2233c71d86fb0cea) (ReplayFast.packedGroup 6 0x2ef4663825708be119c183872900721a1200bc017000a000c0078ce900360d8c04987470ebe21a45388f89184618bc1b34017800a000c0078ce9003621ac5388d0f184635841008ba116ee00dc7a38348801f001400187c700360004010800f00520d8c00b8bcd17e22fe429a85fb10d60c4c70e8e5f14e229f451c8c0d177a308c14f88f308021af446a88f917fe009422883950201008601080298cba09b42d884811ac218bc2fd85351512428c4df86bb0d5247342ee40218f12005c56b8bcd17e22fe45cb814f0a6a466c2fd831314e6031405e8253147219441ce84010d6e146433e8efa802f36443c4862f17862fa429a886b14e629c47ef86bd00b9003e002801b00020c84007865d04da16c41d0862f0bf614d46b083a7062a2a2454789bf1f46177c0f881391b1a0f641df818b1516265c6178a890a6a19dc2a9805311aa132a007c005003601a400280030f8e006c00083a70dfe0c542fc800f002e2f345f885351b9e397c5b480b51dc64c244d6838d0b2e05f421e85cc802f3644007c0030f8e1bfc2fc80050f12006c000800f15ae2f345f88bf90a6a1124189886b1472397c01b8a7d080202d45ff88f31dc63b640f7842911ae1ada007c003000a006c000862f0c7e2f0c5f48bd10a6a00dc77b8bea800b000c00286d30f8e006c000802d001e005c12e826d07420e4c037877705fe21c4671870d0fb207bc1098409083e0c940a589870056343c6e140178002000c3e38005005a003c00d801701d21ddc67182ff042621c4369870d08121f6420f814b005618a46c88d4300c5005e00d800300022eac5578b9b174221ac5388d0f18460d241a58de304462e7400b8ba522c6239c454886b14fa23cc31c863b0cbe013200bc7fb0041003e36987c70d62024c3ba8b0307324ca430690f30051001600b8481000216c413680030f8e1e24002825d001e00b41d08393115207f45458a8915220a044c589a111e610bc1928d5115a20dac2158e74805b000c3e3802d00061f1c08490ad0546011401a8da505420f9c9804035a15a0e2c14d8029113d003e00b800504ba120400085b104da006c32e864d000618a43b386390c76003c01e84db0d7a01141d0835f072600d44d189b515160da41e288a705ca0abc11a8f48808b1f1c08490ad005617dc14d84b1080500f600187c700361fec36c806d10c211443d987b1074234e4074876b0b0e0fb442183110549003e31480a6800b005c1368003001e0e84240800509b61af400085b1003619743268789007a22a48518a8b15122a3c54885370a72265c4d08fa311e60d241a588e7223608c42d4893b12da05948d28243052100f600b826d0006003c1d08481000a136c35e8321000216c400d865d0c9a1f1c3c486290c7218ec053860d0bf2186c03582ad006a268c4da8a25151623e439a86bd0b06168c48b893912d614642008ce50a72197c0a2834906e2265490b8dbd1a3a1bec2e588f1192100d64cb803512ed00e6280887a805b18640a9402b814e17c4014c61b00d5005e00187890036000400b8ad7179a2fc45fc831310d629cc5388a7d1a3a308c479802917fe1af40158bab11ae0d2462e823111f211bc016908b0dfa1adc214402d8d7a184c3598a510852341420087c080570c4c56b8789001e2e5c4358a7118460d241188c5d0696239c0288a731b7a37247ec8d1d1aa21af453d8fa31b7629e4714842b181a093432080450d6e3244491869d0e3500a6001801b007a00140369310802f000c3c4801b000200e403a802d002e00a44358a711846343c5398099114e40b46d1802b00ce00d47ef404d8c7218ec2bc8071124e261402681bf0cfe479c72f402d800621ac5388d0f0f8e229c45487e50c520fd4016825f0c36186403583b3215a0a6c1f34075803600e44358a711846343c53989a100061f1c3c487170ff61b643d9828100da229c03a902d205e1a4a03acba119e22e32036c0030f8e1fec36c87b107320fd40848739005a0ecc09690ad0712369430d825e807321ac5398a711a1e22a400d8001000a000c007801700521e240158039114e1f1c31480a70c1a186c03582ad0c7618e439a858312fa18d4435916314e229f41858c2311e60f2c0df833a80cf1c7438c8c2680732e8c557886b0e921af45388f89184618e431d8c0d006b197c1a4402b90d6162c6c8402997d22fac3a48eb90d7a0fcc5388fdd1a1e308c94f8704802f2f0c5e384c914e629c453e8d0f184623cc5cd88a7115231746f18735205a140419d85830071003e3e38109074e1bfc2b6861b0c323c42002c0030f8e006c3fd86d905fa31641fa87b307321dbc4b3860d0c36179c2f5802b07660a64163829507720d1400780cd269205fc0d74003800a006c00080570b62197400187d7002e14d42fd826d0c5e191c32688a9010e2a2c5448a8f07de30bc4df8a4919c23e8c3bd8553243a16fc2ee818309b61e8404e81210942128c362879f0b6a0a142d14017800a000c3eb86e50036019c5458a891316265c4d08017074200a412e80e90726470c1a58325064e04e407281ef016a076a014c0050c8e09b400085b100ce2a2c89f80031ede037454888f3132e30bc544801b0cba19343eb8321006a19d43748b0b06961dec01483ef0b8e2804630853301ea021201ac2470ff208546ed84db0f421aec4298fdf006a))) (q (q (ReplayFast.packedGroup 6 0x19742fd85351a3a26fc62f85510aa6487431983ef016a04e43b48cb910a61b7436d80fd016621e433881190a123f5c822849504ce3fc2005c0c5073e348a004c00306ea000c0d5800111460024006800b0a6a025a006ce45012d002600181ab0012002c29a885d000a001c0188001118a12344018d3d001e022401f809506ba01cc47784f5009e21b45398d1d1b923f7c45a85810b12474c76085fb008d002e0028007000600c40d58001156e2f245e1807f001e2e6a004c00700060054001885d00121aec2468d3d0a5203ec9cc87470446309a004c0010006228c7229072800f000c1ba8003035600243238731000e001401880010b6214d4240864d0016136c3c88ee912f225d44ca89f9130e26f452688e7003e00cc0cc86910a320d2c2c1819301e2065c1a485e50462032a005c009000a000c0d580010b6200c423e83a1072649fc1d086470e6214d4240864d0b8e19945978fdf1dd225d41da88c3132a281c4fc8987149a03140198325003a08ec0ff902f10e61242004c00306ea002400188c70356000496a800b10be19647b1805900221f9400683b7033e005c29a8fdf14e621b46ad86ce802f2f145e387491d7229e41798648801b000c007800b80124b5400188c7114600047228feb1fbe29cc006886d0e8e409c367804b0b7a14bc80281d1069e4bcc0dc4009800649fc00181ab001214d40f1847d020e4bd442e88c7100634f40f480950c520b4403984f510da29cc5388fdf1b4e45547e288b48013000c4518001001249fc722400980022f1400181e3179211f409281e916e100160018375000a002c26d8003035600042d880090d5a19742fd85350c8e1b141768ce50cea0fbc3eb88388017000c012800980060dd400284810016136c35e8003035600042d88fe10cba17ec0048535000e191c4c88633070a3ba44ba8ce513f2288452683f90aa6060c0cc80b5118a44bc00b85ab00960d4c3e290be802f19342c780b909fa14aa007c8c51129002e0018375000a3f8432e8481001200042d880030356001c39888c5007e123469e800b035a0224039867511de038c319400980060dd400181ab000a171c7f0800f0cba00042d885fb0a6a1d9c7c9858f0c8e002426d86c505da0b7402a400980063f8400a80050cba000c0d580010b6217ec29a80090b8d003e0018375000a003c33a8481000606ac00085b10b8e3f8432e85fb0a6a19343238731002e0e84295925912f225d46728225045203d44de90af080201e200bc003035600142e38fe10cba00042d885fb0a6a00263b38f930012163a007c0050b8e3f843b3800f000a120426d86bd000216c4326866a801f00147f080030902003c319885d002e203436c80771cfe11043394017800a171c7f0865d000606ac00085b10bf614d43b38f930b1e1204007863300961dc43988a751fbe33942118a2307de11b45a7400f800a197400181ab000216c42fd85350b8e1d9c7c9858f1ece136c462826b00290026001800101a50016001837510d600840148003002e217c0d580090a6a003c0028a731a3a15442a983ef016a006c4628e771fd21f5c01f8839075e259c19981f910aa1dd438186d508a60d0c1b08487016605d42cc402980060014012c6ad0fae017a00dc3170f4e433200bc01b002e000c0d580090a6a003c00286e510d629cc5388a7b1a3a308c6d38fa30aa20fbc3eb8839219618ac3418b4f1ac60f44020821c8043001401d80028037005c0018009000a1ab45f68bd1262a2faa00bc003000a1ab400a86d1002d00260018005000221ac5388c2300362f1c46287d7001220e49c2401b80060d241118346802f0c54419401390d629f44798a7b1f4629c46d38a73137e36bc55b8e45177e338431583db0d0601840098df90d0a177407a84f10946032c2da85b90b462bcc47e8285127a0c1448983950285003e00180050bf23fa2002c00306ea3f8400181ab000223140058005178a14d44358a7314e23f7c61192d506922174401801504461f6c39688b4800b000c462800b225e17e47f081ab000200145e4886b0a6a38745398bb91fbe1aec96a83f7002900167f08005000621ac53981ab0a6a0202005d12f074e0c546a78c2124fa05f41444005800606ac35f88c50642228c0008ab7178621ac5398a7114fa36f44d08c231b4e23cc0028b9b069223e41118fdf1c8a003c057800b0f761ef444c8527072229fc32a400f8eaa1d245d688ef178d002e4358a730d7e3f7c2a18a7d11e629c46118a491b7a02bc77d818d01960e8c474879d05ce010a002c0011786000c46281ab04d622545ac8f55177d000e002801b0002003c37280170006193432e826d0b62097431785fb1ac214d4595859f21462a2428887f703aa26fc2ee921d07ba02840c985b9124e03e2001c0170006003c3698005003600040108bcd17e22e5c29a886b0bf629cc68e8dc90aa20fbc005854f03de1dd43bb832505b2027a010c003000a1e2400d800110d629cc5388d0f009214d46118d0f0692229c7ef871d00b9005e001800f0da6001400d800119d2005c32e826d0b6219d431785fb1ac214d45458a89132e26fc2ee849d18b21fec37440178006003c67480050f8e1e2400d8001002e2f345f88b810a6a21ac2fd8a7314f229ec68e8d7f18de3e8c2a8818307de002c3bd854f03de2ffc3a38775045a) (ReplayFast.packedGroup 4 0x1d1c3a78751002e2fb45dc8b7d1a3e14bc13740178a6a1b14672884d07de34fc8154015801a000c0d58535000e3fa42fc8e7707221f5c00280311b920c940f7802e8023000c0d58535000e39dc7f481890bf21f5c462800b000a00045f583091a3e4004169802f14e621b43a38c9b10921c5436a852f1c79003600380031cee3fa40c483910fae0dd4462800b000a00c4372800117862f1c5e492e90612347c02d9001055a00344ca8a73270a009c436400d83562adc4518dc913420b145328327064a0da48e18e450a860a34145813d10be196434385a5013605e448b8953099a13442dd837704060cc45d6400980122fea005c0070442000a004c1831a3a43e46668535223a33847ef85b5044e129a003c0070012197424080010b62000c0028031035600341ba80570c8e00444ca8a2309b617ec29a89910d7a19344738975109a002c6728a4d1a7e10040cc869101460062008c00900060dd4323800d035600043c884da801b000c42e81ab000e002432e80010b6217ec29a8481000a00c4462848d100634f404a86291656163c006899514461a1428d8003035600241ba86470e62200c42e88c5012a001c00080571a7a16c429a8481000a00c4008800f05c60e8404482ef072619d49088632802319c42898349022628aa006c1ab0c52)) (q (ReplayFast.packedGroup 2 0x1c0018e771fd206242fc83910fae0dd4005800500621b940d588a30002003433d85cd10d613046398a7314e229ec0078dc91846369c7d18e450022354489b800914ca0c941158bd716fa1a0c21a80228023004c5e4400d801a004400380031fd217e473b83910fae0dd44628005006206ac00a8a7310da) (q (ReplayFast.packedGroup 1 0x17346398221001e136c36280648017000c0028031001206ac1ba8647000e3fa42fc8e7707221f5c00085b10a6a347c1698f7509b60bb40d280168013) (ReplayFast.packedGroup 0 0xe1b9400180050356000400483751cee3fa432381890016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115163 : (runProg 6 (evenMask 217) (s2115163,get4 s2115163 0) p2115163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h25 h27 h28 h31 h32 h44 h58 h59 h61 h62 h64 h91 h105 h120 h122 h125 h126
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115163 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2836 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z866,Z3713,Z866,Z866⟩,⟨Z1710,Z4159,Z1710,Z1710⟩,Z2334⟩,⟨⟨(R u71 Z312 71),Z3098,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3868,Z1004,Z1004⟩,Z1836,Z2444⟩,⟨⟨Z513,Z3373,Z513,Z513⟩,⟨Z1163,Z3963,Z1163,Z1163⟩,(R u7 Z1978 7),Z2570⟩,⟨⟨(R u70 Z673 70),Z3547,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1466,Z4047,Z1466,Z1466⟩,Z2201,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2889 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3758,Z897,Z897⟩,Z1745,(R u126 Z2371 126)⟩,⟨⟨(R u1 Z379 1),(R u126 (R Z3210 u122 122) 126),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z3902,Z1045,Z1045⟩,Z1866,Z2470⟩,⟨⟨Z561,Z3422,Z561,Z561⟩,⟨Z1269,Z3983,Z1269,Z1269⟩,Z2022,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3591,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1506 u62 62),Z4082,(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2253,(R Z2725 u61 61)⟩⟩,⟨⟨⟨Z141,(R u120 Z2907 120),Z141,Z141⟩,⟨(R Z948 u91 91),Z3791,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1775,Z2395⟩,⟨⟨Z434,(R Z3263 u125 125),Z434,Z434⟩,⟨(R u6 Z1077 6),Z3922,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1905,(R u57 Z2496 57)⟩,⟨⟨Z599,Z3462,Z599,Z599⟩,⟨(R Z1318 u122 122),Z4003,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2081 57),Z2644⟩,⟨⟨Z761,Z3629,Z761,Z761⟩,⟨(R u32 Z1601 32),Z4114,(R u32 Z1601 32),(R u32 Z1601 32)⟩,Z2269,(R (R Z2777 u56 56) u62 62)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z3039 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z3830,Z979,Z979⟩,Z1805,Z2419⟩,⟨⟨Z472,Z3323,Z472,Z472⟩,⟨(R u7 Z1120 7),Z3943,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1946 70),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z635 6),Z3508,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4025,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,Z2161,Z2675⟩,⟨⟨(R u65 Z828 65),Z3665,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u65 Z1670 65),Z4134,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R Z2300 u61 61),(R u126 Z2796 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2840 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3719,Z875,Z875⟩,Z1722,(R Z2354 u62 62)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3102 u122 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1017,Z3882,Z1017,Z1017⟩,Z1840,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z526 u91 91),Z3380,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u32 Z1174 32),Z3967,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1993 71),Z2583⟩,⟨⟨(R u70 Z679 70),Z3564,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1477 u125 125),Z4053,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2214,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2893 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z903 27),Z3763,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1749,Z2382⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z3906,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1880,Z2474⟩,⟨⟨Z568,Z3428,Z568,Z568⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),Z3991,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,(R u120 Z2045 120),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3596,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u126 Z1516 126),Z4087,(R u126 Z1516 126),(R u126 Z1516 126)⟩,Z2257,Z2732⟩⟩,⟨⟨⟨Z164,(R u120 Z2911 120),Z164,Z164⟩,⟨Z952,Z3803,Z952,Z952⟩,Z1783,Z2401⟩,⟨⟨Z443,(R u120 Z3295 120),Z443,Z443⟩,⟨(R u70 Z1091 70),Z3926,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1918 6),(R u57 Z2503 57)⟩,⟨⟨Z612,Z3472,Z612,Z612⟩,⟨(R (R (R (R u27 (R Z1344 u25 25) 27) u28 28) u31 31) u59 59),Z4009,(R (R (R (R u27 (R Z1344 u25 25) 27) u28 28) u31 31) u59 59),(R (R (R (R u27 (R Z1344 u25 25) 27) u28 28) u31 31) u59 59)⟩,Z2122,Z2649⟩,⟨⟨(R Z791 u96 96),Z3642,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨(R (R u32 (R Z1611 u31 31) 32) u64 64),Z4118,(R (R u32 (R Z1611 u31 31) 32) u64 64),(R (R u32 (R Z1611 u31 31) 32) u64 64)⟩,Z2274,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,Z3839,Z985,Z985⟩,Z1818,Z2424⟩,⟨⟨Z478,Z3328,Z478,Z478⟩,⟨(R Z1132 u31 31),Z3947,(R Z1132 u31 31),(R Z1132 u31 31)⟩,(R u70 Z1951 70),Z2547⟩,⟨⟨(R u6 Z644 6),Z3517,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R (R Z1450 u25 25) u31 31) u61 61),Z4031,(R (R (R Z1450 u25 25) u31 31) u61 61),(R (R (R Z1450 u25 25) u31 31) u61 61)⟩,(R (R Z2167 u105 105) u122 122),(R u120 Z2679 120)⟩,⟨⟨(R u65 Z835 65),Z3686,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u65 Z1682 65),Z4140,(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2306,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2845,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3733,Z882,Z882⟩,Z1730,Z2359⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u126 Z3199 126),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3886,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1846,Z2462⟩,⟨⟨Z532,Z3386,Z532,Z532⟩,⟨(R u120 Z1202 120),Z3973,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u71 Z2000 71),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3570,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1481,Z4057,Z1481,Z1481⟩,(R Z2218 u105 105),Z2706⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2899 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z3778,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1757,Z2386⟩,⟨⟨(R u65 Z411 65),Z3247,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z3912,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1886,Z2483⟩,⟨⟨Z576,Z3436,Z576,Z576⟩,⟨Z1297,Z3995,Z1297,Z1297⟩,Z2059,Z2629⟩,⟨⟨Z739,Z3614,Z739,Z739⟩,⟨(R Z1528 u96 96),Z4104,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2261,(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z190,(R u121 Z2938 121),Z190,Z190⟩,⟨Z958,Z3810,Z958,Z958⟩,Z1794,Z2410⟩,⟨⟨Z454,(R u126 Z3302 126),Z454,Z454⟩,⟨(R u70 Z1099 70),Z3930,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1924 6),(R u121 Z2516 121)⟩,⟨⟨Z619,Z3486,Z619,Z619⟩,⟨(R (R (R u27 (R Z1348 u25 25) 27) u31 31) u59 59),Z4015,(R (R (R u27 (R Z1348 u25 25) 27) u31 31) u59 59),(R (R (R u27 (R Z1348 u25 25) 27) u31 31) u59 59)⟩,(R (R Z2138 u44 44) u58 58),Z2656⟩,⟨⟨(R u1 Z802 1),Z3651,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u1 Z1644 1),Z4124,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2280,Z2786⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3083,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z3858,Z995,Z995⟩,(R Z1824 u44 44),Z2430⟩,⟨⟨(R u27 Z486 27),Z3337,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1146 71),Z3955,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1965 7),Z2557⟩,⟨⟨(R u6 Z651 6),Z3524,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R (R Z1454 u25 25) u31 31) u61 61),Z4037,(R (R (R Z1454 u25 25) u31 31) u61 61),(R (R (R Z1454 u25 25) u31 31) u61 61)⟩,Z2181,Z2683⟩,⟨⟨Z847,Z3692,Z847,Z847⟩,⟨Z1694,Z4146,Z1694,Z1694⟩,(R (R Z2325 u105 105) u125 125),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3746,Z892,Z892⟩,Z1741,(R u126 Z2363 126)⟩,⟨⟨Z368,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z368,Z368⟩,⟨Z1037,Z3898,Z1037,Z1037⟩,Z1850,Z2466⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3413,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u121 Z1252 121),Z3979,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2005,Z2595⟩,⟨⟨(R Z709 u31 31),Z3577,(R Z709 u31 31),(R Z709 u31 31)⟩,⟨Z1486,Z4078,Z1486,Z1486⟩,(R Z2222 u105 105),Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2903 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3784,Z928,Z928⟩,Z1768,Z2390⟩,⟨⟨Z425,(R Z3258 u125 125),Z425,Z425⟩,⟨(R u6 Z1071 6),Z3918,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1900 u69 69),Z2487⟩,⟨⟨Z580,Z3443,Z580,Z580⟩,⟨Z1306,Z3999,Z1306,Z1306⟩,(R u57 Z2074 57),Z2639⟩,⟨⟨(R u32 Z751 32),Z3619,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R (R Z1582 u91 91) u96 96),Z4108,(R (R Z1582 u91 91) u96 96),(R (R Z1582 u91 91) u96 96)⟩,Z2265,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z3027 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z975 u28 28),Z3821,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1799,Z2414⟩,⟨⟨Z463,Z3318,Z463,Z463⟩,⟨Z1105,Z3938,Z1105,Z1105⟩,(R u70 Z1938 70),(R u121 Z2525 121)⟩,⟨⟨(R Z628 u69 69),Z3498,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1421,Z4021,Z1421,Z1421⟩,(R (R Z2143 u44 44) u58 58),Z2663⟩,⟨⟨(R Z814 u25 25),Z3656,(R Z814 u25 25),(R Z814 u25 25)⟩,⟨(R u1 Z1655 1),Z4129,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2291,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3088,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z3862,Z1000,Z1000⟩,Z1828,Z2434⟩,⟨⟨Z496,Z3352,Z496,Z496⟩,⟨(R u71 Z1153 71),Z3959,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1973 7),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3536,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1459,Z4041,Z1459,Z1459⟩,(R (R Z2191 u44 44) u59 59),Z2687⟩,⟨⟨Z856,Z3707,Z856,Z856⟩,⟨Z1701,Z4152,Z1701,Z1701⟩,Z2329,(R Z2831 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2837 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3715,Z868,Z868⟩,⟨Z1716,Z4161,Z1716,Z1716⟩,Z2336⟩,⟨⟨(R u71 Z313 71),(R Z3099 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1005,Z3875,Z1005,Z1005⟩,Z1837,Z2450⟩,⟨⟨(R Z521 u91 91),Z3375,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1164,Z3964,Z1164,Z1164⟩,Z1979,Z2571⟩,⟨⟨(R u70 Z674 70),Z3548,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1468,Z4049,Z1468,Z1468⟩,Z2202,(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2890 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3759,Z898,Z898⟩,Z1746,(R u126 Z2372 126)⟩,⟨⟨(R u1 Z383 1),Z3211,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,Z3903,Z1048,Z1048⟩,Z1869,Z2471⟩,⟨⟨Z563,Z3424,Z563,Z563⟩,⟨Z1286,Z3984,Z1286,Z1286⟩,(R Z2034 u56 56),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3593,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1512,Z4083,Z1512,Z1512⟩,Z2254,(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z161,(R u120 Z2908 120),Z161,Z161⟩,⟨(R Z949 u91 91),Z3792,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1777,Z2396⟩,⟨⟨Z437,(R u126 Z3291 126),Z437,Z437⟩,⟨Z1079,Z3923,Z1079,Z1079⟩,(R u6 Z1909 6),(R u57 Z2497 57)⟩,⟨⟨(R Z601 u5 5),Z3469,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1319 u122 122),Z4004,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2083 57),Z2645⟩,⟨⟨Z772,Z3632,Z772,Z772⟩,⟨(R u32 (R (R Z1608 u28 28) u31 31) 32),Z4115,(R u32 (R (R Z1608 u28 28) u31 31) 32),(R u32 (R (R Z1608 u28 28) u31 31) 32)⟩,Z2270,(R (R Z2779 u56 56) u62 62)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3050 u91 91),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z3833,Z981,Z981⟩,Z1806,Z2420⟩,⟨⟨Z473,Z3324,Z473,Z473⟩,⟨(R u7 Z1122 7),Z3944,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1947 70),Z2537⟩,⟨⟨(R u6 Z638 6),Z3509,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1428,Z4026,Z1428,Z1428⟩,(R (R Z2164 u105 105) u122 122),Z2676⟩,⟨⟨(R u65 Z830 65),Z3670,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u65 Z1673 65),Z4135,(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2301 u61 61),(R u126 Z2797 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2841 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3721,Z876,Z876⟩,Z1724,Z2356⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3103,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z3883,Z1019,Z1019⟩,Z1841,(R Z2459 u64 64)⟩,⟨⟨Z527,Z3382,Z527,Z527⟩,⟨(R Z1186 u56 56),Z3968,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u71 Z1994 71),Z2586⟩,⟨⟨Z686,Z3566,Z686,Z686⟩,⟨(R Z1478 u125 125),Z4054,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2215,Z2701⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2894 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3773,Z905,Z905⟩,Z1751,Z2383⟩,⟨⟨(R u65 Z402 65),(R (R (R Z3236 u31 31) u59 59) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1056 u69 69),Z3907,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1881,Z2476⟩,⟨⟨Z569,Z3432,Z569,Z569⟩,⟨(R (R Z1294 u25 25) u58 58),Z3992,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u120 Z2049 120),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3598,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u126 Z1517 126),Z4089,(R u126 Z1517 126),(R u126 Z1517 126)⟩,Z2258,Z2738⟩⟩,⟨⟨⟨Z187,(R u57 Z2926 57),Z187,Z187⟩,⟨Z954,Z3805,Z954,Z954⟩,Z1784,Z2404⟩,⟨⟨Z446,Z3296,Z446,Z446⟩,⟨(R u70 Z1093 70),Z3927,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1920 6),(R u57 Z2505 57)⟩,⟨⟨Z613,Z3479,Z613,Z613⟩,⟨(R (R (R (R u27 (R Z1345 u25 25) 27) u28 28) u31 31) u59 59),Z4010,(R (R (R (R u27 (R Z1345 u25 25) 27) u28 28) u31 31) u59 59),(R (R (R (R u27 (R Z1345 u25 25) 27) u28 28) u31 31) u59 59)⟩,Z2124,Z2650⟩,⟨⟨Z792,Z3644,Z792,Z792⟩,⟨(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z4120,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64)⟩,Z2275,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3840,Z986,Z986⟩,(R Z1820 u44 44),Z2425⟩,⟨⟨(R u27 Z480 27),Z3331,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1139 71),Z3948,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1952,Z2548⟩,⟨⟨(R u6 Z647 6),Z3519,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R (R Z1451 u25 25) u31 31) u61 61),Z4032,(R (R (R Z1451 u25 25) u31 31) u61 61),(R (R (R Z1451 u25 25) u31 31) u61 61)⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z837 65),Z3689,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u65 Z1685 65),Z4141,(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2311,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3735,Z884,Z884⟩,Z1731,Z2360⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u126 Z3200 126),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z3895,Z1032,Z1032⟩,Z1847,Z2463⟩,⟨⟨Z538,Z3388,Z538,Z538⟩,⟨(R Z1210 u96 96),Z3974,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z2002 71),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3572,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u32 Z1482 32),Z4058,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R Z2219 u105 105),Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2900 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),Z3780,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1758,Z2387⟩,⟨⟨(R Z417 u105 105),Z3255,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1065 6),Z3915,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1890,Z2484⟩,⟨⟨Z577,Z3437,Z577,Z577⟩,⟨Z1300,Z3996,Z1300,Z1300⟩,(R u57 Z2067 57),Z2630⟩,⟨⟨(R u32 Z745 32),Z3615,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1575,Z4105,Z1575,Z1575⟩,Z2262,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u121 Z2943 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z963,Z3811,Z963,Z963⟩,Z1795,Z2411⟩,⟨⟨Z457,(R u126 (R u120 Z3304 120) 126),Z457,Z457⟩,⟨(R u70 Z1100 70),Z3933,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1925 6),(R u121 Z2519 121)⟩,⟨⟨Z622,Z3488,Z622,Z622⟩,⟨Z1415,Z4016,Z1415,Z1415⟩,(R (R Z2140 u44 44) u58 58),Z2657⟩,⟨⟨(R u1 Z804 1),Z3652,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u1 Z1647 1),Z4125,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2281,(R u126 Z2787 126)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3085,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z997,Z3859,Z997,Z997⟩,(R Z1825 u44 44),Z2431⟩,⟨⟨Z487,Z3339,Z487,Z487⟩,⟨(R u71 Z1148 71),Z3956,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1967 7),Z2560⟩,⟨⟨(R u6 Z653 6),Z3530,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1455,Z4038,Z1455,Z1455⟩,Z2183,(R u120 Z2684 120)⟩,⟨⟨Z849,Z3696,Z849,Z849⟩,⟨Z1695,Z4147,Z1695,Z1695⟩,(R Z2326 u125 125),Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2886 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3754,Z894,Z894⟩,Z1742,(R u126 Z2365 126)⟩,⟨⟨(R u1 Z370 1),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z3899,Z1039,Z1039⟩,Z1851,Z2467⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3415,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u121 Z1260 121),Z3980,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2011,Z2601⟩,⟨⟨(R u71 Z714 71),Z3578,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1487,Z4079,Z1487,Z1487⟩,Z2250,Z2716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2904 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3786,Z931,Z931⟩,Z1769,Z2392⟩,⟨⟨Z428,(R Z3259 u125 125),Z428,Z428⟩,⟨(R u6 Z1073 6),Z3919,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1901 u69 69),Z2488⟩,⟨⟨Z583,Z3445,Z583,Z583⟩,⟨Z1307,Z4000,Z1307,Z1307⟩,(R u57 Z2076 57),Z2641⟩,⟨⟨Z752,Z3620,Z752,Z752⟩,⟨(R (R Z1583 u91 91) u96 96),Z4110,(R (R Z1583 u91 91) u96 96),(R (R Z1583 u91 91) u96 96)⟩,Z2266,Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3028 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z976 u28 28),Z3823,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1800,Z2415⟩,⟨⟨Z466,Z3319,Z466,Z466⟩,⟨Z1110,Z3940,Z1110,Z1110⟩,(R u70 Z1940 70),(R u121 Z2528 121)⟩,⟨⟨(R Z630 u69 69),Z3500,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1422 u91 91) u96 96),Z4022,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,Z2154,Z2667⟩,⟨⟨(R u65 Z821 65),Z3658,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u1 Z1656 1),Z4131,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2294,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3095,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z3863,Z1001,Z1001⟩,Z1829,Z2435⟩,⟨⟨Z501,Z3353,Z501,Z501⟩,⟨(R u71 Z1155 71),Z3960,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1974 7),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z667 70),Z3542,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1460,Z4042,Z1460,Z1460⟩,(R (R Z2193 u44 44) u59 59),Z2688⟩,⟨⟨Z858,Z3708,Z858,Z858⟩,⟨Z1704,Z4153,Z1704,Z1704⟩,Z2330,(R u120 Z2833 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2838 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3716,Z872,Z872⟩,⟨Z1720,Z4166,Z1720,Z1720⟩,Z2340⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3100 u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1008,Z3880,Z1008,Z1008⟩,Z1838,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z524 u91 91),Z3376,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u32 Z1165 32),Z3965,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u71 Z1988 71),Z2573⟩,⟨⟨(R u70 Z676 70),Z3550,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1471,Z4051,Z1471,Z1471⟩,Z2203,Z2693⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2891 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z900 27),Z3760,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1747,(R u126 Z2374 126)⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z3904,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1874 u5 5),Z2472⟩,⟨⟨Z566,Z3425,Z566,Z566⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z3987,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,(R Z2035 u56 56),Z2617⟩,⟨⟨(R u71 Z726 71),Z3594,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1513,Z4084,Z1513,Z1513⟩,Z2255,Z2727⟩⟩,⟨⟨⟨Z162,(R u120 Z2909 120),Z162,Z162⟩,⟨(R Z950 u91 91),Z3794,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1778,Z2398⟩,⟨⟨Z440,(R u126 (R u120 Z3292 120) 126),Z440,Z440⟩,⟨(R u70 Z1086 70),Z3924,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1912 6),(R u57 Z2499 57)⟩,⟨⟨(R Z602 u5 5),Z3470,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1320 u122 122),Z4005,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2086,Z2646⟩,⟨⟨(R Z786 u96 96),Z3633,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),Z4116,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64)⟩,Z2271,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z3835,Z982,Z982⟩,Z1811,Z2421⟩,⟨⟨Z474,Z3325,Z474,Z474⟩,⟨(R u7 Z1126 7),Z3945,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1949 70),Z2541⟩,⟨⟨(R u6 Z641 6),Z3512,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1436,Z4027,Z1436,Z1436⟩,(R Z2165 u105 105),Z2677⟩,⟨⟨(R u65 Z832 65),Z3675,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u65 Z1676 65),Z4137,(R u65 Z1676 65),(R u65 Z1676 65)⟩,(R Z2302 u61 61),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2843,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3722,Z878,Z878⟩,Z1725,Z2357⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3104 u122 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z3884,Z1022,Z1022⟩,Z1842,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z528,Z3384,Z528,Z528⟩,⟨(R u120 Z1193 120),Z3969,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u71 Z1997 71),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3568,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1479 u125 125),Z4055,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2216,Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2896 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z907 27),Z3775,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1752,Z2384⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3237 u31 31) u59 59) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z3908,Z1057,Z1057⟩,Z1883,Z2480⟩,⟨⟨Z574,Z3433,Z574,Z574⟩,⟨(R (R Z1295 u28 28) u58 58),Z3993,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u120 Z2051 120),Z2623⟩,⟨⟨(R u71 Z732 71),Z3602,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u126 Z1525 126),Z4102,(R u126 Z1525 126),(R u126 Z1525 126)⟩,Z2259,Z2742⟩⟩,⟨⟨⟨Z188,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z188,Z188⟩,⟨Z955,Z3806,Z955,Z955⟩,Z1786,Z2408⟩,⟨⟨Z450,(R u120 Z3298 120),Z450,Z450⟩,⟨(R u70 Z1095 70),Z3928,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1921 6),(R u57 Z2506 57)⟩,⟨⟨Z616,Z3481,Z616,Z616⟩,⟨(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z4013,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59)⟩,Z2126,Z2651⟩,⟨⟨(R u1 Z795 1),Z3645,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R u32 (R Z1613 u28 28) 32) u64 64),Z4122,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R u32 (R Z1613 u28 28) 32) u64 64)⟩,Z2276,(R u126 Z2784 126)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z988,Z3841,Z988,Z988⟩,(R Z1821 u44 44),Z2427⟩,⟨⟨Z481,Z3333,Z481,Z481⟩,⟨(R u71 Z1142 71),Z3951,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1958,Z2553⟩,⟨⟨(R u6 Z648 6),Z3521,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1452 u31 31) u61 61),Z4034,(R (R Z1452 u31 31) u61 61),(R (R Z1452 u31 31) u61 61)⟩,(R Z2169 u122 122),Z2681⟩,⟨⟨Z840,Z3690,Z840,Z840⟩,⟨(R Z1687 u105 105),Z4142,(R Z1687 u105 105),(R Z1687 u105 105)⟩,Z2317,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2849,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3737,Z886,Z886⟩,Z1733,(R u126 Z2361 126)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u126 Z3204 126),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z3896,Z1034,Z1034⟩,Z1848,Z2464⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3390,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u121 Z1249 121),Z3977,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z2003 71),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3574,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1483 32),Z4060,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R Z2220 u105 105),Z2710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2901 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3782,Z921,Z921⟩,Z1760,Z2388⟩,⟨⟨Z421,Z3256,Z421,Z421⟩,⟨(R u6 Z1067 6),Z3916,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1892,Z2485⟩,⟨⟨Z578,Z3439,Z578,Z578⟩,⟨Z1301,Z3997,Z1301,Z1301⟩,(R u57 Z2070 57),Z2632⟩,⟨⟨Z746,Z3616,Z746,Z746⟩,⟨Z1576,Z4106,Z1576,Z1576⟩,Z2263,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z964,Z3816,Z964,Z964⟩,Z1796,Z2412⟩,⟨⟨Z459,(R u120 Z3307 120),Z459,Z459⟩,⟨(R u70 Z1102 70),Z3934,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1926,(R u121 Z2522 121)⟩,⟨⟨Z625,Z3489,Z625,Z625⟩,⟨Z1416,Z4018,Z1416,Z1416⟩,(R (R Z2141 u44 44) u58 58),Z2661⟩,⟨⟨(R u1 Z808 1),Z3653,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u1 Z1649 1),Z4126,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2283,(R u126 Z2788 126)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3086,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z3860,Z998,Z998⟩,Z1826,Z2432⟩,⟨⟨(R u27 Z490 27),Z3341,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1150 71),Z3957,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1968 7),(R Z2562 u58 58)⟩,⟨⟨Z656,Z3531,Z656,Z656⟩,⟨Z1456,Z4039,Z1456,Z1456⟩,Z2185,(R u120 Z2685 120)⟩,⟨⟨Z850,Z3697,Z850,Z850⟩,⟨Z1696,Z4148,Z1696,Z1696⟩,(R (R Z2327 u105 105) u125 125),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z2887 120),Z35,Z35⟩,⟨Z895,Z3756,Z895,Z895⟩,Z1743,(R u126 Z2367 126)⟩,⟨⟨(R u1 Z373 1),(R u126 (R Z3208 u125 125) 126),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z3900,Z1041,Z1041⟩,Z1852,Z2468⟩,⟨⟨Z556,Z3417,Z556,Z556⟩,⟨(R u121 Z1261 121),Z3981,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2013,Z2607⟩,⟨⟨(R u71 Z717 71),Z3579,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1492 32),Z4080,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2251,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2905 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3787,Z937,Z937⟩,Z1772,Z2393⟩,⟨⟨Z431,(R Z3260 u125 125),Z431,Z431⟩,⟨(R u6 Z1074 6),Z3920,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1902 u69 69),(R u57 Z2490 57)⟩,⟨⟨Z590,Z3446,Z590,Z590⟩,⟨Z1312,Z4001,Z1312,Z1312⟩,(R u57 Z2078 57),Z2642⟩,⟨⟨(R u32 Z755 32),Z3623,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R Z1584 u96 96),Z4112,(R Z1584 u96 96),(R Z1584 u96 96)⟩,Z2267,Z2759⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3036 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z977 u28 28),Z3824,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1802,Z2416⟩,⟨⟨Z468,Z3320,Z468,Z468⟩,⟨(R u7 Z1113 7),Z3941,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1941 70),(R u121 Z2529 121)⟩,⟨⟨(R Z631 u69 69),Z3501,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4023,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,Z2156,(R Z2672 u56 56)⟩,⟨⟨(R u65 Z824 65),Z3661,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u1 Z1659 1),Z4132,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R Z2297 u61 61),(R u126 (R u120 Z2793 120) 126)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3096,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z3864,Z1002,Z1002⟩,Z1830,Z2437⟩,⟨⟨Z504,Z3355,Z504,Z504⟩,⟨(R u71 Z1156 71),Z3961,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1976 7),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z668 70),Z3545,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1462,Z4043,Z1462,Z1462⟩,(R (R Z2194 u44 44) u59 59),Z2689⟩,⟨⟨Z860,Z3710,Z860,Z860⟩,⟨Z1705,Z4155,Z1705,Z1705⟩,Z2331,(R u120 Z2834 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2839 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3718,Z873,Z873⟩,Z1721,Z2342⟩,⟨⟨Z315,(R Z3101 u122 122),Z315,Z315⟩,⟨Z1013,Z3881,Z1013,Z1013⟩,Z1839,(R Z2457 u44 44)⟩,⟨⟨(R Z525 u91 91),Z3378,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u32 Z1168 32),Z3966,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1991 71),Z2579⟩,⟨⟨(R u70 Z677 70),Z3563,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1476 u125 125),Z4052,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2204,Z2697⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2892 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3762,Z902,Z902⟩,Z1748,Z2377⟩,⟨⟨(R u65 Z396 65),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3905,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1875 u5 5),Z2473⟩,⟨⟨Z567,Z3427,Z567,Z567⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),Z3988,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,(R u120 Z2043 120),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3595,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u126 Z1514 126),Z4085,(R u126 Z1514 126),(R u126 Z1514 126)⟩,Z2256,Z2730⟩⟩,⟨⟨⟨Z163,(R u120 Z2910 120),Z163,Z163⟩,⟨Z951,Z3801,Z951,Z951⟩,Z1780,Z2399⟩,⟨⟨Z442,(R u126 Z3293 126),Z442,Z442⟩,⟨(R u70 Z1089 70),Z3925,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1915 6),(R u57 Z2502 57)⟩,⟨⟨Z610,Z3471,Z610,Z610⟩,⟨(R Z1321 u122 122),Z4006,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2117,Z2647⟩,⟨⟨(R Z789 u96 96),Z3641,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z4117,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64)⟩,Z2272,(R u126 (R u120 Z2781 120) 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z983,Z3837,Z983,Z983⟩,Z1812,Z2422⟩,⟨⟨(R u27 Z477 27),Z3327,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1129 7),Z3946,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1950 70),Z2542⟩,⟨⟨(R u6 Z642 6),Z3515,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1449 u25 25) u31 31),Z4029,(R (R Z1449 u25 25) u31 31),(R (R Z1449 u25 25) u31 31)⟩,(R (R Z2166 u105 105) u122 122),(R u120 Z2678 120)⟩,⟨⟨(R u65 Z834 65),Z3677,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u65 Z1679 65),Z4139,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2304,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2844,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3724,Z880,Z880⟩,Z1727,(R u126 Z2358 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u126 Z3198 126),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3885,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1843,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z529,Z3385,Z529,Z529⟩,⟨(R u120 Z1196 120),Z3970,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u71 Z1999 71),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3569,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1480 u125 125),Z4056,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2217 u105 105),Z2704⟩⟩,⟨⟨⟨Z88,(R u120 Z2897 120),Z88,Z88⟩,⟨(R u27 Z909 27),Z3776,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1754,Z2385⟩,⟨⟨(R u65 Z408 65),Z3243,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z3911,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1884,Z2482⟩,⟨⟨Z575,Z3434,Z575,Z575⟩,⟨Z1296,Z3994,Z1296,Z1296⟩,(R u120 Z2054 120),Z2626⟩,⟨⟨Z735,Z3613,Z735,Z735⟩,⟨(R u126 Z1526 126),Z4103,(R u126 Z1526 126),(R u126 Z1526 126)⟩,Z2260,Z2745⟩⟩,⟨⟨⟨Z189,(R u121 Z2936 121),Z189,Z189⟩,⟨Z957,Z3809,Z957,Z957⟩,Z1789,Z2409⟩,⟨⟨Z451,(R u126 (R u120 Z3301 120) 126),Z451,Z451⟩,⟨(R u70 Z1097 70),Z3929,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1923 6),Z2511⟩,⟨⟨Z618,Z3483,Z618,Z618⟩,⟨(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59),Z4014,(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59)⟩,Z2135,Z2655⟩,⟨⟨(R u1 Z798 1),Z3647,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1640,Z4123,Z1640,Z1640⟩,Z2277,Z2785⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z989,Z3854,Z989,Z989⟩,(R Z1823 u44 44),Z2429⟩,⟨⟨(R u27 Z484 27),Z3335,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1144 71),Z3952,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1962 7),Z2554⟩,⟨⟨(R u6 Z650 6),Z3522,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4036,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2170,Z2682⟩,⟨⟨Z845,Z3691,Z845,Z845⟩,⟨Z1693,Z4144,Z1693,Z1693⟩,(R (R Z2323 u105 105) u125 125),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2850,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3739,Z889,Z889⟩,Z1736,Z2362⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3897,Z1035,Z1035⟩,Z1849,Z2465⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3412,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u121 Z1251 121),Z3978,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z2004 71),Z2594⟩,⟨⟨(R u7 Z704 7),Z3575,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u32 Z1484 32),Z4062,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2221,Z2712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2902 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3783,Z925,Z925⟩,Z1763,Z2389⟩,⟨⟨Z424,Z3257,Z424,Z424⟩,⟨(R u6 Z1069 6),Z3917,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1895,Z2486⟩,⟨⟨Z579,Z3441,Z579,Z579⟩,⟨Z1303,Z3998,Z1303,Z1303⟩,(R u57 Z2072 57),Z2633⟩,⟨⟨(R u32 Z749 32),Z3618,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R (R Z1581 u91 91) u96 96),Z4107,(R (R Z1581 u91 91) u96 96),(R (R Z1581 u91 91) u96 96)⟩,Z2264,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z3026 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u28 28),Z3817,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1798,Z2413⟩,⟨⟨Z460,Z3317,Z460,Z460⟩,⟨(R u70 Z1103 70),Z3937,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1935 70),(R u121 Z2523 121)⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1417,Z4020,Z1417,Z1417⟩,(R Z2142 u58 58),Z2662⟩,⟨⟨(R u1 Z811 1),Z3654,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u1 Z1650 1),Z4127,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2289,(R u126 (R u120 Z2790 120) 126)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3087,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z3861,Z999,Z999⟩,Z1827,Z2433⟩,⟨⟨(R u27 Z493 27),Z3351,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1152 71),Z3958,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1971 7),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3534,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1457,Z4040,Z1457,Z1457⟩,Z2188,(R u120 Z2686 120)⟩,⟨⟨Z854,Z3703,Z854,Z854⟩,⟨Z1698,Z4150,Z1698,Z1698⟩,(R (R Z2328 u105 105) u125 125),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2888 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3757,Z896,Z896⟩,Z1744,(R u126 Z2369 126)⟩,⟨⟨(R u1 Z377 1),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,Z3901,Z1043,Z1043⟩,Z1860,Z2469⟩,⟨⟨Z559,Z3420,Z559,Z559⟩,⟨(R Z1263 u91 91),Z3982,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z2016,Z2613⟩,⟨⟨(R u71 Z720 71),Z3589,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1493 32),Z4081,(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2252,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2906 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u91 91),Z3789,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1774,Z2394⟩,⟨⟨Z433,(R Z3261 u125 125),Z433,Z433⟩,⟨(R u6 Z1076 6),Z3921,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1904 u69 69),(R u57 Z2493 57)⟩,⟨⟨Z596,Z3454,Z596,Z596⟩,⟨(R Z1317 u122 122),Z4002,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2080 57),Z2643⟩,⟨⟨(R u32 Z758 32),Z3625,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨(R (R Z1585 u91 91) u96 96),Z4113,(R (R Z1585 u91 91) u96 96),(R (R Z1585 u91 91) u96 96)⟩,Z2268,Z2760⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z3037 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z3825,Z978,Z978⟩,Z1803,Z2418⟩,⟨⟨Z469,Z3321,Z469,Z469⟩,⟨(R u7 Z1116 7),Z3942,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1944 70),(R u121 Z2531 121)⟩,⟨⟨Z633,Z3505,Z633,Z633⟩,⟨(R (R Z1424 u91 91) u96 96),Z4024,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,Z2158,(R u120 Z2674 120)⟩,⟨⟨(R u65 Z826 65),Z3663,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1661,Z4133,Z1661,Z1661⟩,(R Z2299 u61 61),(R u126 (R u120 Z2794 120) 126)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3097,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z3866,Z1003,Z1003⟩,Z1833,Z2439⟩,⟨⟨Z507,Z3372,Z507,Z507⟩,⟨Z1158,Z3962,Z1158,Z1158⟩,(R u7 Z1977 7),Z2568⟩,⟨⟨(R u70 Z670 70),Z3546,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1465,Z4045,Z1465,Z1465⟩,(R (R Z2195 u44 44) u59 59),(R u120 Z2690 120)⟩,⟨⟨Z863,Z3712,Z863,Z863⟩,⟨Z1707,Z4157,Z1707,Z1707⟩,Z2333,(R u120 Z2835 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115163 ok2115163)
