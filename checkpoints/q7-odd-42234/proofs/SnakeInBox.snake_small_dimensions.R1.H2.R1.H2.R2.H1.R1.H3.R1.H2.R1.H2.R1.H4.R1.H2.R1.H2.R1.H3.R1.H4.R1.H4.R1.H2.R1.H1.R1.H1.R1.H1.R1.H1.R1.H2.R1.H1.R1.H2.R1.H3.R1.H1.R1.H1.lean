import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2312686 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (lf 7449485359) (lf 13893198023) (lf 16040911023)) (node (node (lf 118208171548823) (lf 119860995244116) (lf 118208171548823) (lf 118208171548823)) (lf 136901614182553) (lf 1794139) (lf 1711436586065690684)) (node (lf 4228112407) (lf 860289795624386718) (lf 15369789635) (lf 3162391)) (node (lf 127005875314855) (lf 963883583378350274) (lf 8855486620552901755048) (lf 3490135))) (node (node (node (lf 630829) (lf 125355600674856) (lf 630829) (lf 630829)) (lf 1450033) (lf 131955422773452) (lf 132507192107241)) (node (node (lf 101715094462601) (lf 138553095848026) (lf 101715094462601) (lf 101715094462601)) (lf 103916399648939) (lf 696397) (lf 14093884496544365527102)) (node (lf 2214830105) (lf 97322144410151951708749891) (lf 130307766132933) (lf 3227943)) (node (lf 101716168335525) (lf 119310502125705) (lf 129757540335786) (lf 3457383))) (node (node (node (lf 82814444134824463330082835) (lf 2064508) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 14497259668) (lf 1007699)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860077) (lf 52232909938767) (lf 141304157634800)) (node (lf 12013854883) (lf 125907840311491) (lf 128108608643271) (lf 3359035)) (node (lf 11745468587) (lf 13758980291) (lf 15906676909) (lf 3391859))) (node (node (node (lf 85772108734610) (lf 125356808634426) (lf 85772108734610) (lf 85772108734610)) (lf 1396149973036613654) (lf 999917878962077846) (lf 141303956054201)) (node (lf 270365) (lf 4228309023) (lf 1144036915530088606) (lf 3211529)) (node (lf 125355869667493) (lf 56630687899719) (lf 132506789404841) (lf 3162439)) (node (lf 7315365933) (lf 15906480331) (lf 69826572574767) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 126454038577176) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 16040714439) (lf 140203773452463)) (node (node (lf 118209782210711) (lf 136353669906516) (lf 118209782210711) (lf 118209782210711)) (lf 136351858360472) (lf 122610245001371) (lf 17181941948)) (node (lf 10805829787) (lf 1144019320927797406) (lf 15504007331) (lf 3424537)) (node (lf 127005875364007) (lf 1035945575865442498) (lf 16040960227) (lf 3375457))) (node (node (node (lf 1679533) (lf 138549740404776) (lf 1679533) (lf 1679533)) (lf 7583703085) (lf 5704933443) (lf 132507192074449)) (node (node (lf 6789122479188201341064) (lf 136354743648356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015911276699) (lf 1024029) (lf 140203773386943)) (node (lf 10805821592) (lf 13624729795) (lf 1044961022799544484) (lf 3457321)) (node (lf 128105521160359) (lf 128107668906181) (lf 62129722662989) (lf 3342701))) (node (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 1761367) (lf 679987)) (node (lf 120409073885339) (lf 139100906021037) (lf 69825364451359) (lf 3219847)) (node (lf 8338730055520019054755) (lf 125908377215173) (lf 1071984270166999238) (lf 3277117)) (node (lf 12550791339) (lf 14698537163) (lf 132507057823949) (lf 3375481))) (node (node (node (lf 47830433718291) (lf 138550948364346) (lf 47830433718291) (lf 47830433718291)) (lf 101717107859607) (lf 119311441764505) (lf 140754200232120)) (node (lf 10537361557) (lf 69823216705591) (lf 778273) (lf 3244301)) (node (lf 30239724216359) (lf 12027664488512367419458) (lf 136905372803301) (lf 3408201)) (node (lf 15906218155) (lf 1062963875027697860) (lf 13503584177088541343790) (lf 3539325)))) (node (node (node (node (lf 40134926082057) (lf 139648178307096) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 5436465225) (lf 62129856946225)) (node (node (lf 963870386419859607) (lf 125358687682646) (lf 963870386419859607) (lf 963870386419859607)) (lf 94902964506261946789871642) (lf 122060489179290) (lf 69827243663455)) (node (lf 12819095707) (lf 175926021685280) (lf 59930162274341) (lf 3162395)) (node (lf 1384489) (lf 1477224663142154248) (lf 15906463915) (lf 3490145))) (node (node (node (lf 1695903) (lf 1638472) (lf 1695903) (lf 1695903)) (lf 132503030849709) (lf 5839151123) (lf 141303419314385)) (node (node (lf 7969822190145161560200) (lf 136354877866086) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844221082) (lf 6376087631) (lf 140203706269886)) (node (lf 2885984291) (lf 55530505183301) (lf 61029808365607) (lf 3178801)) (node (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 68726792429613) (lf 3309935))) (node (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 1540278906820018198) (lf 2039929)) (node (lf 120409073868947) (lf 138551150198940) (lf 140202699612375) (lf 3350935)) (node (lf 1315075283132653602) (lf 1026937276696404162) (lf 1071984270166769830) (lf 3440961)) (node (lf 3288703019) (lf 5436448837) (lf 139104127590605) (lf 3473785))) (node (node (node (lf 30238650327059) (lf 119860189937736) (lf 30238650327059) (lf 30238650327059)) (lf 855785096552530086) (lf 136903762026697) (lf 8389615707)) (node (lf 846764701413228692) (lf 69823216672799) (lf 1859683) (lf 3162383)) (node (lf 56628540137507) (lf 127007083520195) (lf 136904835899561) (lf 3195211)) (node (lf 12684992677) (lf 5302214727) (lf 16175194319) (lf 3441023)))) (node (node (node (node (lf 11275534473) (lf 109962437656616) (lf 11275534473) (lf 11275534473)) (lf 12819226791) (lf 7583965257) (lf 1657386792662171696)) (node (node (lf 1261025489527685140) (lf 138552827412566) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 94905178115550791936065562) (lf 745549) (lf 1720444884832075838)) (node (lf 14966841503) (lf 1597507) (lf 1603340847750348836) (lf 3178789)) (node (lf 26940786647049) (lf 110514274869385) (lf 15235375275) (lf 3539301))) (node (node (node (lf 1543675923) (lf 1867876) (lf 1543675923) (lf 1543675923)) (lf 131953275027628) (lf 1531270608053633044) (lf 8892402629997261095088)) (node (node (lf 50031738740763) (lf 138554572243056) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 8523604055) (lf 141304224751857)) (node (lf 11208532131) (lf 11953940561512800755778) (lf 1612349146651181094) (lf 3424567)) (node (lf 8560118009301034107016) (lf 1486230763086635074) (lf 16175177933) (lf 3441009))) (node (node (node (lf 1243039678521843730) (lf 139650191573046) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 34638307581975) (lf 122609976533143) (lf 3080313)) (node (lf 1286173) (lf 4228341807) (lf 140202699579599) (lf 3514795)) (node (lf 125905692598437) (lf 47833655337027) (lf 128108608659657) (lf 3547567)) (node (lf 4094042157) (lf 7315497029) (lf 69826572574823) (lf 3195259))) (node (node (node (lf 10256777031044749778962) (lf 136352864600136) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 855784546461073558) (lf 1117012018962530504) (lf 8255135803)) (node (lf 4228128799) (lf 140200551866543) (lf 6913024067) (lf 3293455)) (node (lf 100616656707747) (lf 118211393151171) (lf 132506789159081) (lf 3359063)) (node (lf 1433647) (lf 14027448523) (lf 140203907735759) (lf 92369177608216))))) (node (node (node (node (node (lf 548883) (lf 117657945423896) (lf 548883) (lf 548883)) (lf 7449468971) (lf 14966972619) (lf 17114718415)) (node (node (lf 118209782161559) (lf 125358553464916) (lf 118209782161559) (lf 118209782161559)) (lf 101717040758936) (lf 6376087635) (lf 141304224653501)) (node (lf 6375596055) (lf 1144019321196298414) (lf 15369789603) (lf 3227927)) (node (lf 100617059360931) (lf 1035941177416278210) (lf 9150634525732254580904) (lf 3539287))) (node (node (node (lf 147339658756124) (lf 126455112319016) (lf 147339658756124) (lf 147339658756124)) (lf 3288719401) (lf 131955422757064) (lf 141303419363565)) (node (node (lf 101715094446217) (lf 139652607492186) (lf 101715094446217) (lf 101715094446217)) (lf 103916399648923) (lf 1024085) (lf 141304358887647)) (node (lf 270365) (lf 13356277955) (lf 128108474179749) (lf 3309863)) (node (lf 92919941079177) (lf 119311039013061) (lf 130857051963562) (lf 3506535))) (node (node (node (lf 10134659219) (lf 2080894) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 118761551593620) (lf 1007667)) (node (lf 120407194837147) (lf 8389107757) (lf 69825364451415) (lf 3162371)) (node (lf 15235080355) (lf 125908377182403) (lf 131407277777095) (lf 3391803)) (node (lf 11611234467) (lf 14698520779) (lf 16980484301) (lf 3424627))) (node (node (node (lf 116558702747794) (lf 126456320278586) (lf 116558702747794) (lf 116558702747794)) (lf 105015777091763) (lf 122060220711062) (lf 136904835801273)) (node (lf 237589) (lf 8523341879) (lf 1144036915530023070) (lf 3227913)) (node (lf 1368103) (lf 56630151012419) (lf 136904835915977) (lf 3211591)) (node (lf 11879686315) (lf 14027432133) (lf 69826438291535) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 131951596797976) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 16040845519) (lf 9372026984762097385646)) (node (node (lf 819742003801809042) (lf 138552693194836) (lf 819742003801809042) (lf 819742003801809042)) (lf 1531963) (lf 14899962058) (lf 16980476092)) (node (lf 12819112095) (lf 4228358193) (lf 1859779) (lf 3473689)) (node (lf 819750800968704162) (lf 1646665) (lf 16040960203) (lf 3408225))) (node (node (node (lf 13691617436) (lf 139649252048936) (lf 13691617436) (lf 13691617436)) (lf 7583703081) (lf 5704933395) (lf 132507192074417)) (node (node (lf 7969714099905612644488) (lf 138553766936676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 8389304349) (lf 140754603065566)) (node (lf 10805805208) (lf 1017924579749298371) (lf 1062975421309026468) (lf 3162411)) (node (lf 101716168319113) (lf 119310502109321) (lf 62129722662957) (lf 3162479))) (node (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 47834326425623) (lf 1666398938913718322)) (node (lf 102815008776339) (lf 139100906021021) (lf 69825364418639) (lf 3227907)) (node (lf 1351717) (lf 125908377247941) (lf 1071984270166999206) (lf 3350935)) (node (lf 12550758563) (lf 14698504387) (lf 132507057823917) (lf 3408249))) (node (node (node (lf 30238650343447) (lf 139650460008506) (lf 30238650343447) (lf 30238650343447)) (lf 105015642841239) (lf 136903762043081) (lf 136904768684216)) (node (lf 12684861595) (lf 69823216705583) (lf 6376005665) (lf 3260685)) (node (lf 56628003282983) (lf 12027736546106405347394) (lf 132506789388489) (lf 3424585)) (node (lf 11879686309) (lf 5436465223) (lf 13503584176538181550126) (lf 3359103)))) (node (node (node (node (lf 145138219417609) (lf 1376296) (lf 145138219417609) (lf 145138219417609)) (lf 11745452199) (lf 7583965263) (lf 62129856716849)) (node (node (lf 963870386419851410) (lf 126458199326806) (lf 963870386419851410) (lf 963870386419851410)) (lf 94905178124558541550665770) (lf 14698496154) (lf 69827243663423)) (node (lf 14966579355) (lf 1441185969645944864) (lf 1603340847750594628) (lf 3195163)) (node (lf 26940786663461) (lf 1477224663142137864) (lf 16040878283) (lf 3514795))) (node (node (node (lf 1695919) (lf 1736788) (lf 1695919) (lf 1695919)) (lf 132503030849705) (lf 6107586627) (lf 141303419314353)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 8523604059) (lf 141304359002361)) (node (lf 3422855203) (lf 55531042054213) (lf 56631493189671) (lf 3309873)) (node (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 13429788193594314162220) (lf 3342703))) (node (node (node (lf 46730922074131) (lf 131953610063926) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 1540282755446259734) (lf 3080313)) (node (lf 837756402579759250) (lf 138551150084252) (lf 122610245099679) (lf 3416479)) (node (lf 95119098552483) (lf 1026937276964839618) (lf 1071983720075411622) (lf 3473729)) (node (lf 4094009387) (lf 663629) (lf 139104127590573) (lf 3506553))) (node (node (node (lf 47832446984211) (lf 125357748158536) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530070) (lf 119311307448473) (lf 8389615675)) (node (lf 1302559) (lf 105015911309487) (lf 6913040483) (lf 3211535)) (node (lf 56628540203047) (lf 118211393167559) (lf 128108474212521) (lf 3342673)) (node (lf 15906218149) (lf 6375989319) (lf 16175194287) (lf 3473791)))) (node (node (node (node (lf 13423018121) (lf 116559507521576) (lf 13423018121) (lf 13423018121)) (lf 16040452263) (lf 12396716465226540220488) (lf 13577312605488510795824)) (node (node (lf 1261025489527685128) (lf 139652339056726) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 94905178124557991190806554) (lf 1024091) (lf 1720444884831944766)) (node (lf 8191210140627843104918) (lf 4765294659) (lf 130307766132963) (lf 3195173)) (node (lf 1333091880732508196) (lf 119311039013063) (lf 130857723248842) (lf 3359079))) (node (node (node (lf 1812127763) (lf 1884262) (lf 1812127763) (lf 1812127763)) (lf 131953275027624) (lf 119311307415701) (lf 9445818464107209818288)) (node (node (lf 50031738707987) (lf 139654083887216) (lf 50031738707987) (lf 50031738707987)) (lf 4094124077) (lf 6376054815) (lf 141304291885304)) (node (lf 11476967587) (lf 117111478853827) (lf 1612345298024710182) (lf 3473719)) (node (lf 1400875) (lf 1486237360290627659) (lf 16175177901) (lf 3457393))) (node (node (node (lf 117108257235091) (lf 109963645616186) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973036711974) (lf 122060287959238) (lf 3080313)) (node (lf 4093878299) (lf 4228341791) (lf 140202699579551) (lf 3547567)) (node (lf 94569275629730) (lf 56629748359235) (lf 128108608659625) (lf 3490115)) (node (lf 7315267629) (lf 893005) (lf 62129856897103) (lf 3219847))) (node (node (node (lf 87421443301523) (lf 138551887888456) (lf 87421443301523) (lf 87421443301523)) (lf 101717107875993) (lf 1117012018962530456) (lf 13946306041455445753914)) (node (lf 6375612447) (lf 140200551866527) (lf 6913024035) (lf 3326223)) (node (lf 127004935774371) (lf 127007486173379) (lf 136904835670185) (lf 3408215)) (node (lf 3288719403) (lf 14027448519) (lf 140203907735727) (lf 1245208))))) (node (node (node (node (node (lf 141841429446674) (lf 119856968712216) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 16040714443) (lf 17114718383)) (node (node (lf 118208171532435) (lf 126458065109076) (lf 118208171532435) (lf 118208171532435)) (lf 136351858475176) (lf 8255168603) (lf 17181941996)) (node (lf 6375858207) (lf 1144019321196298398) (lf 1892579) (lf 3277079)) (node (lf 127005338427555) (lf 1035945575462789314) (lf 9150666052579047833768) (lf 3391835))) (node (node (node (lf 1417373) (lf 131952670539816) (lf 1417373) (lf 1417373)) (lf 7583703087) (lf 5839167571) (lf 132507192107185)) (node (node (lf 119307280490633) (lf 126459138850916) (lf 119307280490633) (lf 119307280490633)) (lf 103916399583387) (lf 696349) (lf 141304358887615)) (node (lf 270361) (lf 13624713411) (lf 1062977070778040516) (lf 3375401)) (node (lf 128104447402149) (lf 128107132035269) (lf 1941613) (lf 3539303))) (node (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 14295793812) (lf 811091)) (node (lf 102814874558611) (lf 8389107741) (lf 52232909938719) (lf 3187075)) (node (lf 12013887651) (lf 117111747322053) (lf 127008828350631) (lf 3440955)) (node (lf 12550774955) (lf 120410416439491) (lf 16980484269) (lf 3539315))) (node (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 119311441764553) (lf 140754200363224)) (node (lf 499741) (lf 8523341871) (lf 1144036915261587614) (lf 3178765)) (node (lf 30239321546787) (lf 56630687883331) (lf 136904835915945) (lf 3342663)) (node (lf 11611234469) (lf 15906513101) (lf 69826438291503) (lf 3441021)))) (node (node (node (node (lf 13020446866) (lf 136349643374616) (lf 13020446866) (lf 13020446866)) (lf 11879702695) (lf 8781650092566125297862) (lf 1974385)) (node (node (lf 963857191877664914) (lf 139652204838996) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638710399027) (lf 122060489179290) (lf 140754468831420)) (node (lf 14966595743) (lf 4228259873) (lf 1859747) (lf 3490073)) (node (lf 1035923583082487970) (lf 1477224663142154308) (lf 16040960171) (lf 3440993))) (node (node (node (lf 148439304618014) (lf 1490998) (lf 148439304618014) (lf 148439304618014)) (lf 11216124826914795126824) (lf 6107619411) (lf 141303419347177)) (node (node (lf 7969822186296669536392) (lf 139653278580836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 102816351084699) (lf 1826911) (lf 140754603065534)) (node (lf 1335331) (lf 1613893) (lf 1062977070777794724) (lf 3260715)) (node (lf 128104447385737) (lf 128106595131529) (lf 68727060930605) (lf 3211631))) (node (node (node (lf 12013756563) (lf 119858981978166) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 1540282755446358086) (lf 1859763)) (node (lf 120407194820755) (lf 103916332482716) (lf 69825364418591) (lf 3285391)) (node (lf 55528088969251) (lf 954875284611965122) (lf 8781695141208057757862) (lf 3375425)) (node (lf 837765199746654370) (lf 981897982156300482) (lf 139104396091597) (lf 3424633))) (node (node (node (lf 47830836387863) (lf 116561655005256) (lf 47830836387863) (lf 47830836387863)) (lf 100617327796375) (lf 119311441666201) (lf 1153058409375531192)) (node (lf 10805813397) (lf 69823216705567) (lf 663585) (lf 3293453)) (node (lf 56628540153895) (lf 12027736550504854511682) (lf 132506789388457) (lf 3457353)) (node (lf 12685025453) (lf 6376005711) (lf 16175194343) (lf 3383707)))) (node (node (node (node (lf 145140366901257) (lf 100066832859176) (lf 145140366901257) (lf 145140366901257)) (lf 12819226795) (lf 62127843418185) (lf 62129722499121)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665754) (lf 122060489179290) (lf 69826438225983)) (node (lf 12819095703) (lf 175926021586976) (lf 1603340847750594596) (lf 3277083)) (node (lf 22542605918217) (lf 119310502125765) (lf 16040878251) (lf 3391845))) (node (node (node (lf 13825851550) (lf 1753174) (lf 13825851550) (lf 13825851550)) (lf 132503030833321) (lf 6107586579) (lf 9445818464107210014928)) (node (node (lf 32437539397651) (lf 139653412798566) (lf 32437539397651) (lf 32437539397651)) (lf 846779546229620890) (lf 6376087583) (lf 141304359002353)) (node (lf 2886000675) (lf 55531042086981) (lf 61029808136231) (lf 3359031)) (node (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 16175177957) (lf 3375473))) (node (node (node (lf 46731190509587) (lf 136351656640566) (lf 46731190509587) (lf 46731190509587)) (lf 837769598262853778) (lf 122610110881991) (lf 3080313)) (node (lf 981871590655615122) (lf 1564735) (lf 140202699612367) (lf 3449251)) (node (lf 125905424130211) (lf 1026937276964864197) (lf 132506789404901) (lf 3506497)) (node (lf 7315234859) (lf 7315529805) (lf 9298240007367613317292) (lf 3539321))) (node (node (node (lf 47832447049751) (lf 126457259802696) (lf 47832447049751) (lf 47832447049751)) (lf 828762948696850582) (lf 136903762026649) (lf 8523833435)) (node (lf 2214846491) (lf 105015911309471) (lf 6778806339) (lf 3244303)) (node (lf 10846928735012546469922) (lf 127007486189767) (lf 136905372803273) (lf 3391829)) (node (lf 15906349229) (lf 7449731143) (lf 140203907735783) (lf 3506559)))) (node (node (node (node (lf 13423149193) (lf 117659019165736) (lf 13423149193) (lf 13423149193)) (lf 16040583343) (lf 132505178579145) (lf 1657386792661942320)) (node (node (lf 1261025489527668744) (lf 126458467762266) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105016045559987) (lf 745501) (lf 14093884496544365527102)) (node (lf 2214846489) (lf 5033746499) (lf 128108474425541) (lf 3227941)) (node (lf 1333091880732508168) (lf 114912455614601) (lf 130857723248810) (lf 3408231))) (node (node (node (lf 3422740499) (lf 1966192) (lf 3422740499) (lf 3422740499)) (lf 131953275011240) (lf 14497259716) (lf 9445818464106941382832)) (node (node (lf 10404224882845128286226) (lf 138555109113976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124061) (lf 8523604047) (lf 141304291885296)) (node (lf 12013838499) (lf 125907571876035) (lf 1612349146650951718) (lf 3506487)) (node (lf 1342097980676988962) (lf 13893214411) (lf 16980484325) (lf 3482023))) (node (node (node (lf 117108525670547) (lf 116560715481146) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973036711958) (lf 122060287959190) (lf 141303956185305)) (node (lf 237595) (lf 8523341883) (lf 1144036915530088654) (lf 3383707)) (node (lf 125355601207458) (lf 47834058006599) (lf 136905372803303) (lf 3195205)) (node (lf 4094009381) (lf 14027432139) (lf 62129856897071) (lf 3309947))) (node (node (node (lf 118207768879251) (lf 139651399532616) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297257) (lf 1117012018962432152) (lf 2072701)) (node (lf 2080595991) (lf 140200551833775) (lf 15504023779) (lf 3522835)) (node (lf 100617059377319) (lf 127008023044291) (lf 9150666052579048063176) (lf 3424599)) (node (lf 3288719399) (lf 14966989007) (lf 17114718439) (lf 100065759117336))))) (node (node (node (node (node (lf 1335443) (lf 125354526933016) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 14966972615) (lf 140203773452495)) (node (node (lf 118209782145171) (lf 131955623329876) (lf 118209782145171) (lf 118209782145171)) (lf 136351858475160) (lf 104576584825607806998102042) (lf 140754468831420)) (node (lf 86441664369572614550798358) (lf 1144019321196232862) (lf 15504007363) (lf 3375385)) (node (lf 127005875298467) (lf 1035945575865450695) (lf 9150666052578913616040) (lf 3318163))) (node (node (node (lf 1679517) (lf 136350717116456) (lf 1679517) (lf 1679517)) (lf 3288703017) (lf 6107603027) (lf 141303419363561)) (node (node (lf 119309428007061) (lf 131956697071716) (lf 119309428007061) (lf 119309428007061)) (lf 105015911276715) (lf 1024077) (lf 141304358756543)) (node (lf 10805821596) (lf 15235326147) (lf 1062977070778040484) (lf 3424553)) (node (lf 101716705222823) (lf 114912455598217) (lf 68727060930661) (lf 3309933))) (node (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (lf 3959840803) (lf 118761551593620) (lf 811059)) (node (lf 120407060603027) (lf 11658900734477227884572) (lf 69825364451407) (lf 3195139)) (node (lf 15235113123) (lf 125907840344261) (lf 131407143297191) (lf 3522875)) (node (lf 11745452195) (lf 13893198019) (lf 139104396091621) (lf 3252619))) (node (node (node (lf 30238247673875) (lf 136351925076026) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957911) (lf 136903762043093) (lf 140754200363192)) (node (lf 10805813403) (lf 8523341855) (lf 778321) (lf 3195149)) (node (lf 56627600613411) (lf 56630687948871) (lf 128108608430249) (lf 3375433)) (node (lf 12684992683) (lf 15906480325) (lf 13503521126143398363182) (lf 3473789)))) (node (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1712209) (lf 62129856946257)) (node (node (lf 963870386017198226) (lf 119861129461846) (lf 963870386017198226) (lf 963870386017198226)) (lf 34638576115739) (lf 14899962010) (lf 2089087)) (node (lf 10671579287) (lf 175926021685296) (lf 1876069) (lf 3522841)) (node (lf 1035927981531652258) (lf 1477220814650114056) (lf 15906660555) (lf 3473761))) (node (node (node (lf 1433759) (lf 1523770) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 5839151171) (lf 141303419347121)) (node (node (lf 7969822190145161576584) (lf 131956831289446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844221098) (lf 6376087639) (lf 140754602934462)) (node (lf 2617548835) (lf 55531042021443) (lf 1892455) (lf 3309867)) (node (lf 6789194545579406164104) (lf 8560262142083443769540) (lf 68726792429645) (lf 3285391))) (node (node (node (lf 801725406134829203) (lf 125356540198966) (lf 801725406134829203) (lf 801725406134829203)) (lf 12282388627) (lf 1540282755446358038) (lf 1851570)) (node (lf 120409073901723) (lf 138551150198956) (lf 122610245099727) (lf 3326211)) (node (lf 55528357437477) (lf 1026932878649893058) (lf 1044962122311188646) (lf 3408193)) (node (lf 1417261) (lf 1679437) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 136903762043033) (lf 8523849851)) (node (lf 12684861589) (lf 69823216672815) (lf 193520355377184) (lf 3326221)) (node (lf 56628003266595) (lf 118210990497987) (lf 136904835899593) (lf 3539273)) (node (lf 15906250925) (lf 7449747535) (lf 17114734831) (lf 3408255)))) (node (node (node (node (lf 110512261243017) (lf 102265856147496) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 7583965261) (lf 1657386792662171728)) (node (node (lf 13745439023113) (lf 136353804124246) (lf 13745439023113) (lf 13745439023113)) (lf 94905178124558541550600218) (lf 745557) (lf 1720444884832075870)) (node (lf 14966579351) (lf 175925887369248) (lf 1603336999258325028) (lf 3522847)) (node (lf 26940786663433) (lf 128106595147973) (lf 16040681643) (lf 3424613))) (node (node (node (lf 1204243) (lf 1785946) (lf 1204243) (lf 1204243)) (lf 97318457409704) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 50031738724379) (lf 136355548954736) (lf 50031738724379) (lf 50031738724379)) (lf 855786745484361882) (lf 6376054863) (lf 141304358969585)) (node (lf 3422871587) (lf 11953868503918762827842) (lf 1612349146651181126) (lf 3408183)) (node (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 16980517101) (lf 3408241))) (node (node (node (lf 46731190542357) (lf 138550679928886) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 122610110881943) (lf 3080313)) (node (lf 981886983818403986) (lf 4228341815) (lf 140202699612319) (lf 3482023)) (node (lf 125905692565667) (lf 1630279) (lf 136904835916005) (lf 3522881)) (node (lf 3288703013) (lf 630853) (lf 1957999) (lf 3187075))) (node (node (node (lf 10256632915856673923090) (lf 131954818023496) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 855785096552431766) (lf 136903761928345) (lf 8523833403)) (node (lf 2214846487) (lf 140200551866551) (lf 6778806307) (lf 3260687)) (node (lf 10847144907794660253730) (lf 127008023060679) (lf 136905372803241) (lf 3424597)) (node (lf 8707709976289488486564) (lf 7449862223) (lf 132507192058031) (lf 3539327)))) (node (node (node (node (lf 368669) (lf 119858042454056) (lf 368669) (lf 368669)) (lf 8781505959783715651750) (lf 114912791199944) (lf 1657386792527724592)) (node (node (lf 101715094462613) (lf 131956025983066) (lf 101715094462613) (lf 101715094462613)) (lf 105016045559979) (lf 8389353549) (lf 1720444884026638398)) (node (lf 270367) (lf 6644359235) (lf 130307497681093) (lf 3309861)) (node (lf 1333091880732491784) (lf 128107668906183) (lf 130857723052202) (lf 3424615))) (node (node (node (lf 5570224147) (lf 2031736) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 118761551593620) (lf 1007715)) (node (node (lf 10404368998033204142098) (lf 139654620758136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107771) (lf 8523603999) (lf 141304291852528)) (node (lf 11476983971) (lf 117111747289283) (lf 131407277777123) (lf 3522871)) (node (lf 102816082665643) (lf 120410282221763) (lf 15906676941) (lf 3359091))) (node (node (node (lf 117108525703317) (lf 117660227125306) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 118761685827734) (lf 141303956185273)) (node (lf 4093911069) (lf 4228309039) (lf 1004422578034032798) (lf 3178761)) (node (lf 125355869642914) (lf 56630151028807) (lf 132506789404873) (lf 3342661)) (node (lf 7315234853) (lf 13758980293) (lf 69826572574799) (lf 3375485))) (node (node (node (lf 100615985504407) (lf 117661971955796) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297241) (lf 1117012018828214424) (lf 8389500989)) (node (lf 4228112411) (lf 140200551833759) (lf 1876195) (lf 3195157)) (node (lf 127005338443943) (lf 127008023109831) (lf 9150666052579048063144) (lf 3473751)) (node (lf 4228259887) (lf 16040730831) (lf 16040911055) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p2312686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1102549c2ff09b61aba548c11508c52a3e07584928de31f5c3784a1f8c96287c2264a8d8d821aaa3d5c7d70f551c1601680770dee1ebc3824a8b8d661aaa544c6b70cc927fe33789fe950f08ac30f47b58f6a2a16115861c9507092c13c47778f9e1dda3cbc7cf0f2d1c263e7870894fb29f43f94a818b3212523b5c7cf0ed529fe23288d28e7f1d6439f4a7d91fe14da53dc599056d29e602680d294ef13cc2d386c49383092c32747cd8ca61f343e787f1138129d612e86430d3129ce35a85f50d5529c633a897c94df113429b88ff0efd29b63dd875294d7265c513869a94d3092c4bf4a678fe6299630e87bb8f7a1eea531c36114c310641c64a5f8ad6173a52ec2dd0d31296e2ec836114b326bc34b4a5780de28541718a2104b9295612c853c94a70974481825a8deb1bd40164945928a194a528c5550a49293e2fe86aa949b1ad44a947918f261e42525c5250a860caa524c1cb056d291e2d38512948b17bc3604a43935a1e22520c64304b51fae3f587ed8fda1ed251fc60b0b3528f62ec897c8f171f843c54a3b84fe02ba48ac50d122928e651c831494230d5c5084a3985aa175c3564a378b2a0ada51ac1930c3128ce2d28512946311ac3354a2f82da14e2516c2e3136628ae12d8a298fe21ce63e78738944f1fc4512c7cf0f3d288e282859a94431e043c9873c943f1dec3f187c0943b13f43274a1b8456067250cc5fd0d59285e4d687c88db31e0403782d704821b6439e825c942b01bc227498193021e02509c22b0c3128462eb8536941f09f44ed4a0d84fa09d2505c2b90d15282648285148f7f192c3df8658940f061c2a94a05824a2682501c2dd1403049418847578d6a1a1236dc6db0ead27fe25c869693fb090412e48cb91961e5a4fdc4190c2d27e620c861e93ef0d8429d49f583260c3a4f9c06f13e30b5c12e473582da14ea383c7350fda1c1a363c7db0d8d27be09283168dcf1b9c01649ed80de11424f5c1dd03ae0c5a4f4c11f05c20c524f3c12509dd27960b1853893c7159c2a446e58dca008a362c3330a251b0e36286c293c30d8422649df805a179c37c87870f611a7616e869c85a30c941ef8352859f0b4401282ce93bb012c04549db830206da4ecc3e507c614924ebc5f713ab06142a549d389fa14a24e8c45d0736118a1bac3750a91273e234845e939b0ddc22f49cb8abe152a4e4c6751365271e36a86528edb1ef43b649c582c6154a4e1c2e9131927061718698937f0d2422149bd8a0a15224ddc16304e91f7e4a387de937311bc33549b78bde243a30dc5a50c3526d625c89b385c61a6a4d8c4b9131a26be494844c8efb1f3c3be49ad8fda1de24d5c4e9062926a62bb86bc934f16dc34249a586c214da4bfc4ff0c9d1bee15f829487db0fb44bf46d1805a1b4437d49a3862a184c27749a1883213ba4cfc323070515162a2864e933b034415b499b8b9200aa4ccc5e30d2d1c9e3e787268b9f0d2429245cd8b9a173a4cbc5d9132b13cc29b499389e614ea4c8c4f30bb214e24c7c1810a95263625c869a9317136430386aa93130ddc2a44987843200d24c2c55d0cc9260e1ab853693031b643e9865692ff0fbc34b497d929e1a5a3cac7e30f29173e2e7802a8e1b1e4c386494b8ca617644a5497592ea19524bdc345087925e639a89778fda1d3236ac6d50f991c463eb871092eb1f343e7875092e7046418449718d360fdc34c496f862225b615c86888e271f6c389496b8b4e24824a4c65712921a6a4b4c44d07ea1a5a4b3c6030d551ca63e888ff0a711b5e36b872892cb133c4b1c3c90929258619f843c8ba7174c015495f8bea1ab23f0c7e30fc12576233866a92b7119c334495988d619924abc4b30d3525562698462927324e439a49538bde1aaa3bac5fb00691b4e21c87750da625463e58656929f252432b494d8cb6252e34c89498f92251e3f687ea928b14dc4a1c9250f91250628b8905920a196249fc7cd0f9e1ee249ec4d108c51b3636680be927713cc28b472b8d8a1cac0de47218f8e1c823a0c5ed0a951b7636e874092731b743e48658926f0ddc396493192621ca249ac3570e5924ce2ab866492631b5c3e88658925f16f4343492d88e21992495c367089a0fdc29b49298efa1f3c3f8492786ee153a260c42d09820d9c226472d88ca117a366c7150d9a1cb40de49258fda1e6a491c3330a2d24862798514923f119c22e491d8a52149c1f385cb0055246e294852707ce0d3248cc4091221245e3048409006924560e585a2922717b42d14911843a00d2487c6b70d5524361f0849292170f8434242a38546123a484c5030c9d241e35a86aa920b1e543f187ca920701d403988d092031cec47fc7bd0f4123f6025864e91f70bec26d86b091f30ac408c848e91ef034424748f5865e144a479c06f04b923c60b6825a91df141432748ed8a5614942b8815a91d70b2c46d48e98b3a168c0fa83e10055239e10c81488de70f0c01546e78de61b2601186c90dcd1b0e361800491cb142c1e585a091c7001401186c30fae1b92470c25b11bf1f2446ec7ed0e69236e2e285c3005523661e484d50915235e32688c491ab0ba434c48d386ee116a1e2c3c5065523460b88173119f001401686c70fb61bca466c6f30059232e36a87e48f7f1efc3f687c891930c9c192859a918f020c22f48c58302153a461c0e90055) (q (ReplayFast.packedGroup 6 0x2a3a147c28f16b92e262de852a96b3129425086c88e171db4385498588322a124b7c42908561b0a343c4ad00ca247a147c28f16b2210c4098841106e12cc16e869b0fe21fcc3fb87390f761b6c3438b4d107d1a1e233866912de04943eb8b4702da20ec3af8985106220f411587c305721a1c2d289f8970f10d436547a98b66008c3d4436d86360db25c2c4670cc92e0e2348b81810611725bfc4330e8d2df60b58167119d2dee294852503e6056a5bcc08304e52dde4458b75892e22825b9c9290d2d2dc624b8884851f0a3c5b5884096df1b6c3fb4b6996420ba40b68b6896db296c43d4b6b8b7a1a125b4ca29168d2d9e115830e96c30ba412e4a7189fa155c2a4444780be111a1f5c34306550a3e41c83eb108220d45a48b591086204c41f8837085a2d843298a710f961f243a18747135a251c1238249089a113c34d83f502020bac14786f5090e0c7436543eb969220d41f5883696cb15743334ad384822d5a1f5cb5907d6210416a884310262634189c7f30fee1b6c3dd86890d0a0ae42d285b7107a08ac569831296c711d413f866887d710b45ac8843102621045b082dd131a1fc43fa87f70efa1bbc3c886db089e08fc1208065105a09cc3eb806d024a13bc1f58311062a0aec11186f107a603943724b61885a191c27a84f705ba26343f887ef0fe61df438b87bb16c2113205dc0bb11c52d863448685057216942db8295052620f405c80bb14261b2c1fa82030de92d7e01d8486969f0b5c42c477188e21d7e2b18664867308ac3b84005867200143af4ab589e62ad205ecb4f01792d764198b5b892e20da5acc6770cf2228a381c7030de92d5e3a387ee96ab00143b24b5389421b925a8c837095e20d25a7c71311992d3632b87c9128e2c9a5a5c67716452d265a484b30972223a5a4c89b095e228a5a3c24104b52d160e0859e968713645a0c4db00690ff61fe840707692cfe0e58ab6967b105c20986e687470e8c1d48638967701bc22940d58226035259cc011033d172e2e5802b069614aa59bc217043605220c2c1850aa52cd60e58ae50b392cce572859a966300cc2018b2f8b4607a40e64b2d822e0242595c80b150e1fe2594c40707112c8e5918b2785ba1a6a592c11301a52c8e4d9884496430ba434d4b1f883200441c8454389ba102c271802f022e182c2a1845e963b102c30584e1805e139226ec4e10062137258dc6270c5a166a58cc6730cde21aa58bc50b0c9d2c5608b808c9627141c2a44b1189fe0d0c1e584450b3607a424985bf11852c3e0058145079a168a586c50b161714340064b09810e09ca583c49b106d1f8e192833f0fc52c162a58553073e161a225c4f302da1d1c29d844b04bd1f8e2cd81e90ba91f763278441087a011c1a1800d049a20b23edc59d0fb314ac3c0c13b0f011f5e3fd827f10591f3e1e583c3069e10f23e3c4710f8b158c33547c385ae0c3a3e0c24d0f5f093c006479387960caa3c3c4710f0b15bc33541e98b3607a42d1478183ca056a3b8c24105ae05b412d8979061d1d6e0b6819d142a00523a5c14f1241008e3a58022800b1d2c002402d8f0e00b2375c7af0dd51b3e3d786ce8d971f1c365471d8f8e1c72381c7c70e051b8e3e386e28cf71f6c33d47598fb61dc238dc7db0e351bfe3ed86fe8e031f5c38046ef8f9e1bba3a3c7e30f811d0e3f187848e2f1f8c3a141078eb2041a020c75900811c3e3ac87468dfb1d6438743218f260c8237cc7930f0119ee3ec867a8def1f7433d464b8f8a192a377c7c30c950c863ad8320820f1c5c08340418dfa0102016c6f900591bae37b802c80471bbc01146e98dd2008a367c6eb0045001636780048d971b2c0024a4b8a0e292a551c4f315452ba627f8ae88d3b19dc34e4b038d661a124e1c677138519b6140866c955f09345574ad185022b424ebc50913ad244e282891291ab19dc46a4b018cde1a6256ac1e515a92bfe2b8866a95fb191c12181510a292bee01482d295f30f242454af7899e122a57ac37f0aa52bce1e485050bfe166a578c5050aa52bbe1e4840c95db0c8c2a74aeb929e27fa574c5bf0b360f7c2924ae782260ac2572c5b90b7600aa571c1c5055d1bc6378802c957b0d8455e4ae18412081c12d4adf897e1a6a376c0230f0e1bb256ec4c3085a113255dcabb0c2d2b6e33786808d8f1b1c0024ad98c9228523aec7db0eb919b62bd84770cd92b5e02280e900c52b5609d815e95a713b430f4ad1802e11dc0574acf8bfa1ac2566c17109f614e2538c4b314e12b2e0e582ae95930dbc22f4ac789a21ac2562c2211587058c0d74abd957a14da560c5710ccd1fb630b879b8fda1e6a518c57b14612afe2bd866a957b19142284abb8d021f843db4ab9868e149255bc2b7055e03ac474499b805a1bc436f45cb8b96266a3b0c7d70ec12ad62fe888495670604138479f8f9e1e7c29c4ab184820ba414a4aaf830e09e2556c68912ef123c24581f501d6242c0154305822a046448f4303860a00bc1814779824a285418889770ef12aae1b08653142e114a520c2f10f7b133434d47a18f3e1e843e787bd0fe21cec520869895530bd448c43eb896e13bc1f5844c954f009c01482cc954b04641834aa38caa250c29d4aa187ca107a54fc241153b0b5c12d47c18f82192a54dc1550a4d2a0e17b8a82953317ec17c86ac952f07b41664a9588ce) (ReplayFast.packedGroup 6 0x8f2181c24d179d08f625484a70dc9080e16085ad0d0106664c885a7146a24820b4c0390cfa1aec1474039908619dc409828f0516210401c86b9107a0b741158169095a12cc25f84bd097220dc41a8199106210641018a670d31080e35c883d0832204c41a822b1086175c2f085d90da220ec3b285050916193c1e483cb04061fec547846f060611740258081001a00d40a28141043e16740f7823c8407065400887510ed60db20ccc22b08d6116c1ab83771076176434c87f10fee289436d89970a7a065441c816d0ff61f5c3c2416985ba19dc34d87f70db61fcc3dd881304560c3c18a82bd0576047c0b4841913f218742d285d70bc217642ef883b119a14142ce86c90f0216a441c85570a4d05a616e86770d361fdc36d881304560c5408f830f05760af40ca87fb0fe61eec3f887271062066430e8417167a1b243708015033a05a40b587d70f8a20ea0ccc5e10bbe2f244668b3d10721b242d4861e832b049418a40399082210c33b8813051e20fc01c883313fa194c3e587d10f921f5438b86d70eda23744a386db0d7e0b745a689710d32263425684b3097e175c41a8837182e1fec101882d01060664231883b06ae16dc60d883906662a8c28c8195071d306e27f864f0b36093412787b187960032101c24104ba01e401d8202833312b446e808308c60d5c1be8c1b10720ccc28c87b1071e13ac0cc8314983713f460cc7c10c9d305e16e812514060c5415d8c1693fb20c441f88430cae1f2446e894718321fec16e86770d36263425689fd1069306641f8841007220cc32b87d50db61f244a388430cee204c16e812514061a6c4b88315057612fc60bc2230e0530562d5861897cf13ec0b385389793175c2ec883b0a0a16f42ac8be70b3900e641f88131792305432987d50db61f4c38687c9128e1f4436b838b108619dc16e8b4d12e21a644c684ad096612fc41a8837091600e43fd84690dff10f4100c32500b30f7c1a74039886e00440928a030402027404d82bd119a00e437f8058982b20fc41888430cee0b745a68655095a12cc25c87c9106e20d446e848f08ca11044fe8bcc980f123c5e68444979320fc4218677180e1fec5a68bc91085301e42186570faa1b6c6038a029827128c4464c1186c20e32607c6e30dd13036196843c981710641b0844d17eb2fd41c643d9882e0f6430b4c0986b22fda603c2b90e1530161a48c0388ca10f2600c4f311692ffe234844097fb07fc0ce4bfb88ca11023c2c4770f092fe6293852b0ade0d3253ec5e306be29f44cc4bf7885e11325fac9ad0ecd26e613f89b897e7109422647c588ee1f1251dc08308de28ea18fc31f06d5234e23588d284cb141432f854b04ca193a5f8c47117752fbe54a8bcd091d2f665ec848a97db16d42924beb8a562fa63c085a097cf1e042934be5849e193a5f1c55509fa171c2934be188322f7e07084ee97bb0934484436d87220db45c54bdb979a124a5ecc11309252f5e1268bd58a1a193a5e9c3d309dd2f460c48552979f060c13849bd937a22925e6c0e9008a0182593c0e90889271e008839106da0e4a46fc16d0caa237c5a3470b8b7a1a2a37dc9c70e89080e14d829503a6080c38142978cee2c9a147c28f160e0a3c1458b191086128c24082970e161fc43f787f70e721f8438b8bcd105a090417486fb03ab0b0434081d505251bee17484a9094e1b94388824104ba03f437d4bcd8db620cc5b187dd0ff51c2e147828b1632210c2518833052e2c9c25684b909d2139c41a8467123e2e1454a845b0cd210f4032805106ae027c19683970ff620c404c870b07192f2e36d87dc96c316c43a54b3984822d823eec2dd17850a5e41f894f107e0a3c1458b191086128c4198bcb052e2c9a389c05d01e10a5e40986570fa21b5c3e587170fc2120425684bf097a12e441a84a709521f7434c8201119a1c4c36482c10d0207541498297049202fa3eec2e905d6233436482c10d0216c40ed81df10722ce427f883108ca1f72100c2010bca081c41d819d14fe00444184bcb8ff620fc2518833164e2f2625684b9106a11a45c1882d04820ba432b87c911ba0974032845c978f05b4470c8e10ca92f161ee841e97870afc5004881968e20b2380c49b0946220207ec0fd007602fa208c411071901de3808076978300e4218844e977f10442774bbd869214b25ddc34908792ee6218803b089d2ede1a1843c976b1c5405f4a8f88de2e024b4c4cb12d10c4e1fa844c851f0a3c421884110260b7433b8a8f06261a6a5d9c83d0bb220ea5d7c5c70d092e7609287fa8f6327f4041883108c60ccc1ab838c8a3323745ce88cd005a1ec428c8baf0ff604941888bb185761c0a5d7c9fd10612eb62af898893fb11b422e8065010627f44164bab89ee13d43634ba989722e4a5d2c4ff17492e9e09f81cc974b16f42934ba3884a226a4e6c46d13992e861bf80348a330ccc3ca89230a3213cc5ac85ab0bcd2e7e0dd859c973b0804103819a8e072d64466407984ba2b8438180788ebf11ac3af4b9b89fe14aa5ccc4770ebd2e5e23583b6972b14340e1859c972710942274b91823e0c425c7c4250ddd2e3627f85c10a552e2e0088392955b16a420b8616951f12b44bbc68912ee1a12485c6850b7a1a2434281f5155a2a3c077802b1216124c0228b24951f07d4220844508e20f9c1a7802b064a))) (q (ReplayFast.packedGroup 6 0xc5a116c1d9045934260ef8702977f12f45df4d0785ce1c0a682c4f30a71340e25986969a0316ac37247a185c613cc0b687a10a7133fe2db868a8f3f05b43cf49c98966272267ec329070533ee35c89a68dc32d6437047e386861f8a658c225196116b62d682290c3133e62f082ef1601133603684cd089d0c4e1fb831292d326b44a38968988f19cc6234cf785860c3a67ac2e311e533ce1e5848a918b156c4624cf1928e237434d864311e533be199894098e3049463884ee99db1b142508ceb83be1ea2674c58f0915339e024848e99cb076c1874ce38b4a184434582b9061d338613c81a904e5337e06882b4942f285c3294cdd887a111402d847c99b726b40834cd991fe1fcc4ff4cd7864e0d4a66ac0d109251a7620c83330c2e1a742894cd3864e0d3a668c3271959059612181651881318e4d6894718c6177c667c6410d2d02c605880af0086024a65bc55b196d33362bb827d0ccd0166464805898f709d463d82729997072c2d04cc98da21eca55bc4b90d2e11341fa836a91cf14342c581f311ce2ada663c251198b094c0064cc38c0a1ac24fac925135a27d2660c4d3170f0334247443388ce10f207fc433170d02f624380ff01ba02f265fc6890d0a0b2c2e64cbd8ac205fc2a54169815e005c0b44cbb94fe24dc08b808a997313a461c4cb78ac21752365cc7304861b2a617cc2f091d32d6409883b105a20f419c882e9967198c0d74cb184521b9a5fbc31b17ed32be0778060995b0f9c1a74cab88e60182654c3df079931260f38c48994f07b411c4ca581d6034a651c67509662522650c1e5039931fe2828c7e993f1334173869e829b053c0a688e2993b01bc04c4c9b8a0a18046214c9982c6324264bc4c316990236087808c992b169428a4c9386c2041e21684af089902e605c82db020d3246113814f0335323e0448278991b10b4261844e99170b9c3734c898cea130c34d4c87885a12bc2274b2f8aca2cba642c48b1907102c2cd4c818c06135435840fb81f203ec34d4c7f8bfa154a63ec6b10c4e1aba63dc21903191d3e18786810fc21d3a63cc65b0fa21eec5094c77839a168a63ac20503fa0c3a5c4c4ff171131ce122842b0e8d31c630a83168a9b14142a64c6f83ae0c3a2a8c17f0aa131b62348442981f303c0094c6b87e614da634c1c90b45319e10e830898cb072417c82b698c7132c1ae844c942f285c4f04c618bae12b43554c5f8aca19aa62ec1c9056d316e2578a1498b31acc3444c578cd219942b882828f1323743c442f18316154a081c2f104ba040c34d4c5585e201ac12e47498cae285c22846cf8d9e1d2239fc73f04bd314e03a844e847b19cc11e4c5182da1ca6394865485db19dc1768ade81bf0c5406f830e989f0394070c0e106213136236845c9897177c25e869698930a840e647dd89961f72623c2bf0d0131161778ae10d31310e0e4859c98830b8c12d4c3f8cee297261ec11902260aca61dc125187325d4188496f92de1c6638c8150986f0a043344c3582da066a4eec9dd00620e0a3e1c22b0f8530ce2b1838098630cd419788e2985f100c2494c2d891e04441804c2b8c0a1ab2614c10d024d27b62e085bf00551e0e0b6806f06c200444f6877f0f061b5c37e873f033a026c1868260984f0d941b388ce8c971cfc3254c2587ce00aa611c0c9092530861918388983f12dc59d4c1d8562079c15b4c1b857e0ce2606c6170f6f24fc32a479d89e23034289479b84a2003234ec7950f6d0c2e12e8b9105c21bc20ffc69d0fd6284a0ccc66f0b4e13cc2ec81990d3207fc29b879d144a1f843dc8681061618620ffc5d90cde066434c81ff0d2e13cc2d38c1b0f721edc3cb87e11242144c34083d701ca07743cd4c1b8cde17640cc86970b4e139c30b41998bb213cc33785a70fe21fbc3f98797144a1f843dd89210a2626440cc868103ba04bc1eb80e5182f1bb438f81509793119c22d479b8d922f220ffc5d90b4e08140ff89910f3618625e7c10f01152f261f9810511992e4612e820504bd0d66217835908a12cbe0c0827d03692a3e2b980170765299e3268b2e94b30d146014a5188be101c4cf4a358812267a49dc34b14a1220602180608fbb177c1ae8a588e1f169c30b46fb8e1e1fa236fc4251035174e1cb8323069d1746512848d8efa27f21b6c6fb05250a3e33b82eb0bc21a62132c5d10ba5065e36f801480730a2c1478843102600e40b4836d032e12b425984bf097a12e441b883504ca128c4198467152a247c21e845b00862fbc040805f013e034c3e2848d0802267a132c2dd0cee0994235869908b60ddc41d85e5119a12a425384a30916123c36488330786073c4618a94832f0b7415f867710261a6c3f887ef0fee1e5c39c876b144a1f8436d86810946126c2d28833106e099441887dd0ff611d421e832d1276065c3e2883b0cd615a4440883893fb0d844fac5370c8a113249dc7fb08ea110402f805b087a175c464800d0a1a16742cd81c30de51f162ae866a832f1f5c188830f168e13b40cb839284cb1fbc3f084a31066129c33b82bf0d0212a43fb86db0fe2289439c879705ba15d45f88471107210f42d8832d0d921f14132883b110313cc49d89f50a7109962ba85ed04c91f1616e85d704ca20ec2f185e50a332e4446642658f8e14142a5826502c622021b6c0390cfa1af4147423d8406) (q (ReplayFast.packedGroup 6 0x193a6f0c6bf0d09250e165802a846f00ac1e18b328127043c02480928417250c32a41e38c7618d410581e30ada08da6a5c0cf091d323e27e817b1bc5303e27e85490aa6156c0c54b418a0a17f44c4491b89fa156c0aa891a8f6f08ac2a3472b8246049460746a59a960c522a3c7b713f102ee27e855b0a9502de05b80ba86f30b441d84375968629fa137c4fd06e9061e0c384d904de1a9c3518b4109b613641bc81890a8e19341268de08a8f062413c8c8f08b206121bcc24f006a06246b9426f8bfa1caa0c3c26f030e37ca137cdd904de0bf417f8ba084df376412786b10a8e35ca0c3c1870d62379c5578de908c5061e17e82ff0d4a061c5d0800d0a0e0de413785529be7262c6af86ae8df71bec14a4df1849a00326b3c4651acd37be0be82789bdb0bfc01a4dc982fa09da1bcc03506f237226f5c3cb0b3537a61be800c9bcf02246e54c8f991e35cc6e58dcd1bc337840064c8f85fe323a6f2c37f05e60bd401a48c589fa23126f1c55b0a9d37861be85529bbf045c6eb4ddd881604644884ddb8212089c0cf4dd9810e118a6ebc6010bfe00d257ac3cb1af1061e0c38509006a181c57a4dd5857a2cf26e7c4d91b9d374e36086ae92eb25d40ca4dd1836e06d40f582389b9f180c3584dcd8a12141c0064dcb8c0e182401a4dc99686118a6e3c2f70d6137162f982330c71370e0a0813d036537062128a1e828f167c2cd814703991d2621287489b7f060413a4dbd8c6618b40fb4c25952a10cc0778c248de7123c24580c90de536ee39c86ef09f2294a6dcc27f04fa0062571c2c915c536de2bd847104fa19aa6dac4710aea2a226d9c9e9167936c60aa8528832b08ac0ca4daf8c0a00d26d6c2d70525071e0e380349b57137c3584da98aa6152c2ac838093bf277c44c43758ab20dd26d3c68b1b4b0b2c672c2c9005531be34486850596099261cc2e31095277e24d888e8e3f072c0a441cf8d3225c44ef416983c23392084c1dd18dd035e239843d068a110446181cf1b360cec0068bbb1072017c1968095016620bc06b8d3f01a62c944bb8031005e042428688db03861a2c2ce82b90bae05a441f86b90d66182c42187c7187e1f5c3f78717156105a62eb850d025a05a442185ef0bfa20f4327883b049a13cc416865312820ce416b87d102a230e43dd871f02462ab437641698ca211cc3478c3f02d200e43f7827b0e2e2ac44164da391b61a2a6d0c6ad0d5e085c20580349b3f17c46cec5f30069366e02d8d128f7f10943df4429885210ac4684d998b6e167a6cbc1f102bd365626a8d9389ae00d26c8c2e31175363e49288dd0e6a191c12f4d8d81ba1952395c6ad0d56262c08c872a9b17195c16b80dc9b13236c2ce4cd184ea153c668854a9b0f10142454d858086022a573c11915cd086e326854f1626086c0c54bf597ea1142365c6430d95360e34f8a27944e3412686c5d91a1a26426c0c2e30d3d35fe321864114af12e452b48a39afe230433888a29aff19bc33a88a09afb22e433788ba9af718fc5044d798b42166c10b81cc982b08a460a4ccf8b36333c2cf4d7785ae294a6bac5ef1666167c3568ccf8a1a1e8e10a81cc816b23fc3f987a30df2176425c8ccf13c1015620083290799010636486c700aa02d402049278ace249a6b9c08704f12cde0aa8b369ae318243584d3f821e34fa6b7c4f30d8935b610e82150b3935ae08c8d649ad315642a54d6786e6116a6b2c111091d358e24b88329ac3104c30b4d5f85fe1cae17e8034882b05b40b8815086630b0c114830e84071054198838c81bb1f5436d87c911ba1f2c38b87e10ce60afc1208c4704062d1c14a829307b603743728c75026a1caa6aec01708f5356e02e804e8bf317e43554d5986ae31fa4a1c9431a09355e201859a810b02140064d5587f22f126a9c06f0ff501ee03d800c9aa300e44174d4f908635360cc883c9a97047c59e4d4988d632823efcc3f0fbe311a350c7470fde1a826a3c3cb0701351641782411059350e41782bf1969350643285a710c134fe02480d29a7b1abc66886aa9a7720b43fd882f1a730b5c5e14d3790ea29861998a609a6b128c4424d3389e6144a698c4090b350f761fc83dd084134be168848a9a5b020422e4d2b824e04a4076801701590b4e07782d298570bf4615496789b2259a694c42506c20ccc20c8bf513c133f610781b699a3045448c4cbd843600d2584c24f16111b2e32386ca83ab19cc0ea47e3864e1f8a587c64d161d2d2e1458b4a9277172449d42038ce6080a598c40b166117de2fb8cbc830b14240c24b218cee2c82558c6771561332e2868cca87d714041f54ba784262e9a650c40119f9147e28f8cd098930514624413b827632825e7c049179d0dd61ba8034811b0124046478584fe1e12693c3490889349625c8361071a27d43b347b593ea1ed2229c45312522632691c6471881348600380609a3f17743814d1d8f02167268dc5711a2d346654a8043123d345e23a87a5850219aa39fc2530c9d066e0ee81d903351b3e39f87a4858f1b3c1634d1583961672689c473088105e60bc8270983f1bc41b38c1e999305043274c6198c213ba4e5c4f7025e14522f5ccc90bd517d62fa89ca9a23179458082051a09343e00480609a1b289c34f451180220494115841909de1e343c787270ed61eec0cf8b8b0a2227e2685c1db03c2) (ReplayFast.packedGroup 6 0x194c3e587c90f2a251c5238e8d852e20ba6d0ce6d0881300660085d910a62c844324c0190c62c844284a47915a30045234b459c2225f2577c35305a2009c014849317b234fc592800708be2c74272879d8b3e00cc0e643a58162395c740857d07523a0c1cb83a515de01646d0883f068a135c3ce844092a318145a2479d9d1a00ac4a88795006a3a1441e88391082169c3ce4e8d80ba00d43028e750019368626b82d1006a18142cf86c11b413a0e0588e571d023a0c2be8d2f068a0ea46144e8b928e270a744c02f0c1639e2614c48b0792110406e8c291d0f00bc3054e858c0a07042ce4e83816201646e94e818ace2bcc28282011cc6166c2498601022600d273fce7f159d395e05885870afe0e5c02c8e571aa239fe2828af31432135c3518c7f0b3a084c01a4e578162161c2bf83a91af20d142208c290bfa35426ebc50515e6116c26980351bae16742a981c1174d35e62828af306a60b4401485a117b2071c6bc41478c1205fc2a940b18162051c72b8a23954e1a2a0a3ca230abe0e5c1d4805901621d5c4d3868b0c4e051c1a284411cda30a407782cd07922e540f38d890c9a39f4272800d005e045c02d818d04f2210c678c03919e2386e1718844828f0d4c16880270052122c2498bd9028e2c9402480331c3539f622f8e7b8086003273ac50d038e1672711c50d03861682058c0b11cea395c2bc802700520f7c1a88e63092639b45ec8b25000e367c2cf81cd088200cc1198e229cf3030c0668e77853200aa73ac0b11aa139ce01c886710d221ac58c897c9cdf117c3278087161539b62458e690925288e10085830bda288a70fc05918f930a624788c3008a0a665ca800c81630a641d480590bde1ab4058864d1636167416881450e8b1104208c047001902c602c8c7d09ae17bc35682990af239b420883a911be0e5c72483ad0c9e143470f8c29050a02c43a28dfd0cae1f54735c6db1a75387e01383530882287e02e800c88231f0402c8c7d09ae17bc3568299075215e446c864f0a1a10442178745868a11040158c830926166470f442f85a200d42cf8493042634fc13c4411804e0d4c220805f00ba0a24735429980b239b42f7832d04020d3c731859b0b3e124c0138029095a1344278864d03762e9c0598d3f04f23514737886710f222f442a88b1112e19cc1b082d70532287c3a2842f0e721dac2088a529cdf194c3e587c90e2e26b473786411ce219cc42d885f13c2218a738c8991166278443d4e6f9a8a20bc14cc29905360afc16b88569cdb157c2828a1904022c6a735c271001a060c01a4e698226320a733c4cf09a62c2401a83030019399616e88609cc708042454e6185ba21a246fc86910ae0b5c46f4e5f8ad215d41a74e5d842a083c0fb4e5b85f2394a72cc1c50b41291e45688bb148e230272bc56d0af20d3a72accc70c9d393e326850d1bb92bbe26a860315dd3926268845a9c6b27fc42f4d439a862102709c9630069383601c886a829305240064e0990d2226442b89c3118133c601c8e0d1c26217c42287ff0f9212e46784ddd809e003246fc86910ae22cc45e88df1051016670480591c6a14746b68ddd068635ac7248e3f0019392624782a912fd377671a851d1ada01647048e4f023238fc6ee833d0019377672780591c76377271ace491ad601647278e351c7e382472a833b001939561008ddc9ca7135401a4e359c9e39246b580591c1200cc10e82f905e638d4722820107520e5c6cd84411b0a1cb42724e5191ee0032727ce0900b2393647b8e4b99e60032724c05905a2122c6eecddd1c89391e2ba85630c1539162cf82ab092538d610e88c90019016602c851d1ada382471a8119166200d2721c119006938d602c851d1ada38666b28e0b95f200d2667ce3b1c860d3202cc0591ad60c1c6b5805911b200d206ec48b091e080464183a9088101667048ccf1ad60cb4019821d1ada3904464805909e20f0c00683a9072e0e942208c830086123c39680dd09c9335e45488bf117a386445840dd841e085410e82d505fa1a9c342863b1c6a052c0ae857b107e250432988611156213c06e88a6999f0b447058e41006a122c598840b19ae00a46674e43805235e2720c21d168a333a71fc0350806335271ec46308b611bc5e74e0d90d621641208e0c9c770f7c192834c9c73230445988bd129622e271bc8630bb2219271ac05d059e38ce0fb802a9c63380c42f8a150ffd38be4a78e0e9c5b00cc1804e2b8d7618ec2be4e2999061102713c3971c4b0c8c1c04e239c4218ec32e86ba9c430e941f1841e9c3f18cc2bc815d059e07da178c56505e138760758d3e990701146414e1b88be1392465c8cb188d38660cc88b69c1338246b58e190069115622a83809c3314346b64e178d7a19a270ac2f905f600d2709c0390caa219a708cb190cee21a2707c69b0d322dbc2ec8df49c1b20ac45a88bf178e2162705c11902221242704c50d0792166c6ee848a9c0f3324702c03910d1332601c886b10c2218c0cc8864990703a406949f78806320a057c89b116a27dc43e40ad9992154a031c0ad015e03b40314e0390be109442e4e0187520e5c22d4dff8946220a6fec4a3111137ee60988c09a6b34d44594df9918212e444c4df7897222426fac4b911252dbe45d84b9112906565b781949be722bc1b088769bcf12e444b4de38a12)))) (q (q (ReplayFast.packedGroup 6 0x32592c4070816154a0d2c1a5043d2c766c8885294030b8c42847999402221a37ec6fd0f3127f66ff88aa8f3b3444373451d999600321a9c59b1cae182a1a8c2a50b4102c602c80b10a3a27f41a886850d16197432f86b905722a9c1a9834f088215ec2b18e6d01de30a4201802b196a399c58e84e5172a1f0408b8c7a86a3147405883510aca35421a8c0b106a227f428e879d0aea397c100802700523684233848b09262f6459284e5000e00cc2f88e2689c300cc270479d81620d444fe851d1c4208041a7802700523684233848b09262f6458e8b2509ca001c3ce4e27839a167a710c0b10af614744fe8e069c3f17643d04df1833221826a9ce7b18f50d464fe851d01620d442ba857b0ac6381a581c86b116a22ec415833910b128fe70688350072216c40b886310ca21141b080b502da176429e4a2f902628bc41649fd816215c428e8d508eeb20ec4098523105914fe72b8af7147d147605880590eea14742ab856304020d3c1a8802713fa39b432784410a7e354a3bacb030161147602c80b11b3a14743ba8df09c13164c3274df18402398c26b84d51cda00d422086051aa719743564775816201646ce857b07521dd42208e6d1a8637c432785930a1a1ab473d865f18f51dd635b8c7d0d5a135c26a87749837208460d884e8a3b02c46ce851d0ad215c432780591aa638242204d538cba354a704cd431be3011c6f84d9d9066302e251884094f30afc53c4a9f8ef2226253cc3391091280625188b893fb124c5ec8a788a4705b454f436d9166226445c8a6310f50d3615f882e8163148c058855506da37841a6452381620db41a686850a4615b435f45cb8bae30fa291c6850d16302c15c85230a3a01642c28627163616741e48e3b03ce172c5d380eb01de123c220883f0cb61f443e487d511fe26b436d803910b6205c431886b13fa11a422b82890ffe09dc70d8a0093fb21ac25684e510be03cc4f089fd18120d8432284310bc62df429d4c0b8ad61afa5d1c04900192d3e5a7886a968b0b74431462b822e043c2484597974622321a6c5970162147457b836d1b3a0d322cbc0b10a3a302c57b834b06da0d342918e210aaa2f642b586bb199e175c3158597091e12b42698b448b2f0b3c2cb4d9d9c42367435d8ccf83c616725a2cb45199e1fc43be8a250daa194c43c88b113fa225a5a2c8bf0ca62d143e44ccf987e38d44344c0b81620d342b5851d1c76333c2cd85a10be22f640e3434d86da02c41a6855b1aa1285e078802a8b2f39e406185971c651b7661f8e1b0d310d361b68e27059e02c4291851d065a1b742c2834d06962bdc50b8383181613943278e1f008e012c01a8e09139e04a270fc255006a05140a08e75042207dc718802b1a4b11a4642c05f0881302e1c18a17091e320c2208c0b08d22f3c2314c0b907e387c6054a178062285c744848f095a302c6924af787923212413c3c915ed1b761b680b11c4e0d242b988df104e1b7470084ad1c1a00e471b8e729c4f02c428e8c189c3f37e458c88431c5e0b7425c885e9a4b21e445888bf116e225c20c85d91a49382672b848901e200ac0e0822f03ed37f641984a31c092d165a288b5113621f41b089f4869b38ec1a68ccf0b36168472b8027000e3a0c018860a9817196c3e489471c122c64591886b1176362c42c4a1780623a24269848e8293167465e81488dbb1b746fd47af9bfa22f236ece110cb61f244a38e0f05ba10be43484a310b90db605887af0d160ae434287570a3a016419688d91d1e12b426b84d10d46389c3278e750b3a39fc11f81bb001a093c70f8a170c821b7443288b7085e0db236ece8110ce21e4458889710aa10641b082d7071a1b741494a17981622bc43b88b7142e2252605ce8110f222c460588969d1f236405887af0d160ae43ab851d00b20cb42478acf01d634fc32787c11c3e0e0c49e883f107a3a0632d88350fa21db44188a63107538c600d8287035d387e2b98cb49baf224c50a88088dbb1b743b34dd38c3a076c30b4dad818600aa3d7c7af09ae01646e984d71c3d35e601a80c71d0a00aa3d7c7af00b21b046a94c11908e212c20c8c109aa71abc35686051b291ebe058851d0bde16740dd88d91cea15b42aa864f047e1ebc46f883f0caa1f2c38b882d105e19cc15f8dac8f5f1ebc3274ce1908e27844284c11908e30444284af3910a21fc4f0886c95df36bc356482790ce209c45888b7183621523bcc4a310fd10be16b8852875b0b5c42440e381c61b4a1d2c035030a0032058c3a501621a1435f83a5075a2f6416882010752110426b848f01ae2f321d6c3a5016201641968af30afa15fc1d483ad072e10bc34584410d0a037415c8c8301de12b435f82cd185e134435181ed03ce39d46c4864d1cf633846a2883f001a366c01a821f0cb6058c3e587c90fa61f543ca88dd0f221b6c6bc825f1aa620d2217c32d06a60b44013848b092639b453c8d3f095a2bbc05984d509a200d4302859f085e1a2c0dd82b9024e02ac6eb8867112e222442a880d084a0b5c3bc4dd78ca61f4c3ea86db0f221f244d687cb0e2e1e546bc8e3104820b5c1484d7990a6214442787fd18e234ca579c0b100b22bcc6bc8e810b0e03741d483971bae39fc2724e8381a6071c20584909caf166c10b85a0948f218446a884e874b02c41968e571d023a0c1d28cd7095a) (q (ReplayFast.packedGroup 6 0x636068800c829f0d4c41c83530b06053c16281db0b6e0164345843d180611142398bcd01de0a24657848f185e00ac003804309ca13841648d6b031a09dc67841db9076076c1a985830c1a0e2c5008691004620a24a1c2e705863a9a348ca010cb625f43e587c90bc617944a3869b05ce233442087951d3e2d8474c40238ca61f2c3e487d312fa12a425387e1128e1e442f185e50586008a2dcc2bf1971076e1a98583029e0b140ed883a858b16e41e1841d068a0fa20edc14f095a076c2dd848f118624142798a330889076e1a98583029e076c337869109e619543e882c511fe260a0edc1db1052194c255c7cb0fa21f243f08e9f11fe251c1618d111d51076e4a786531aa21f4447f8ea509e61f2c3ca83530b06053c0ed86950a6e0d5c1628b611d3e3aa2162c4ad1d2237e20edc6990bae12b447b82c50de5053e41d814f06a6160c25585b700b22d340ed86530f92251c4a1867710c22b8e6d28cfe92871a6c16a8e2f128639920edc8130b6e01645a68b451066194c3e888ff1d4a128433b867d094a076c16a82e315c52d1632a87c9128e2d125a6c5b70a312d1634d82d50b6e2d344d9851915c720bc416894384961d2e4d58ae3128512ae1a989fd029e1d2c414881b0cde19544be87cb0f92178c2f287e1128e0b0c255869a8e97053c32a87cb0fa21f243f088ff128e3a943a5888b0cde0b0c74f89990d360b9c753474b8e96280633788408a330f0c20e83e883b71f244a382970faa1b6c34f81db0bc614623a5c6550f961e543a58b61108126ae15882af01923a823a5c7d111fe3a943e587c9128e266434d884109573a7c255414f86a6160c30684ad1d3a3aac0a788230ca61f243ea89470db62b2c4318677095a26ac16a8b450e9628024d5c4bf039e088c4d5414f895a053c40d86530f92251c56588171d6230fc2f286530faa1b6c3e5879509e63ab408481690a293ac616a82dd05c6205c3a58814829f19540a788329d5f0b5416e82e310ba21243a5c24b15c61bca0a7c38b1d5e1f2c3ca874b0fa21f5436d86d7029e05a2755cd351d56206c2518828858716c41618ada9d57194c74e83531d56160a3c9c50b0f253abe3e888ff1d4a3ab625e8e969d571f4447f8ea50f961e543ea86db0dae0e2c755888b097a053c0ed8e969d571f2c3ca8b611d3e1f4447f8ea51d5312f425f8ea79d322332752c16b0bca34120edc7d50db61f2c3ca81da9d470f6c2894ea1838a00aa162c1c5172a239400640e18faa1b6c16280e09d3f1e542d783d71a653a76256835313fa2b2c74dc03910c12b2e2db86f3038a0b2447287d9001a14341288acb0be2310c15a8111006933de2f2877385ca1a6220dc3c307d1089e1138cf68047008c3648773119a106c07d84ee94670cb451980589d3312a436445198d920b1c28c44ab8956322a0edc1690e95053e25f84bd05ca3a5c37a874b029e076c0f086e3033e27bc00a4e97897e1c0a74ac3350b5e144a749c44508e62f32748c46508b527de043836f00190d4e1a989f70b7a3782747cc3f10b93a2661f882e96cf214c5b3881493ef0d4c28d85c709fe14ac4fb86849d07019413a435390860d4c41f4abd80d2309a52ec4f90a6d1f36231839f08b90d4e329835314ba1f347418e1115793a0e27f8e110ca6219443185d90f92251c34b84ad1c87193c126824f1c951f3652e83530f9a38443298abd85ba1f244a38bb30d311f361a987cd108929561b08a5515791f361a9886314ba21942ec8e110f99297652e88429c43031c2474a5d907e0d4c2da856d0a36297268ec03910c52ff60b58bfc94bb384432a87c9128e20bc27f8a5d0bae1f6a090c1210dcd146e290805886a70d4c28d89c106a6170468e8e21107d38c62c882b49c43210c32a87c9128e35f425686f29afb2c746be866f1166215c2ec8d80963b1a6c34b8b1d0bb2280268ec5b506a5337e43d84a310d9331671f88f68bf313542fc451d8786335428e4b9b83e21c2a4fbc4ff0ada189c68e47d984a6337a1a9c4ff0fb22e6c4fb83531ada390a1a9c9f706a60f2c24483c3149238847184b9b80b21f645cd84ff11ee33140ab86f2998b0164662800c9a9716740e286f2998b0f2c195859b08120d4a1dfc48f091603241df802a8fb3352c2b6805909fe310c2f887d911ca168424480350232292466282b6988717cc6214d4b8ada016427f852b0be21e042ce85f31a9600d2740cca108c517c61e485f10b3539fe01a80cf092939ce16e8b4e9cbf206c0b688489c8f13cc4d24a658bde23221aac5570ac60d523c7ca650f1d085e10b82130aa538d626784d3006938ce2518848864f0a24139405980b20c9c192860a99cb1a2c19f8ce4828f051c2c34e2f9366213a57bc17d043d2a6621289e08c172f6457b8e5700690d4635b8a988293182c7238557040102c615685a080b302c402c81491c6a38bc71983509c6b332c2448a489c6730a453dc64d091229ea717c0b100b238bc565c251159538be0a480b100b238ba1a8c35107be38861a884891492331415b81c5039200ac077800d1c4238fa718c353091233141584e2f98521224713ccc705610d461a88492949309445244e21822e013a585c4d704a603446328e3e829302c402c88f70916123c37983c9038a05243cd82ae8293071406788f7054607c458581489b230b243454c2999aa) (ReplayFast.packedGroup 6 0x58c217883b0a7214ec1fa85e906ca1eb43638247108210bc33987bf1065112e2178dff1c6620ec33984f30f7e112c40d496395e6008c2f789430192258c26a8b450046258c26b84d50bde1a9c3488b4d8b3a193415b4b459c2a1ab24b1c02318fa258c70a4af380461d5c0118af30bde2e540ae82cf168a17e435586ad09ae397401a4b4580462bcc16785ef172a05746de81c11b2a2cfe70c8c7c95e7008c571c5ef038a16742cf83c91c2a29ec63e4adb85f617e401a4acb89a21aaa3d4c7a9005529f673c848e9423135c6b249fd8946237a4a1c0590bde00ac1e1841b1c8a18c435648a980fa00323d4c3c31ae912ae02f8d1286a723fc3dd85dd1a0a07f430c40238046210a024ce6d0889008e25583530092008c45288a70bb222a435f86530f92251c61f88610e963782255c4ab107d1d2e4758688895712ac41d46c5979a1102255c353009215fc01184ab0b4a064446d80d909e620f45d9865314121f2c3e887950f7623fc30c8aad1322075c4e58c1687ff0f7421083ff0b3518a6109813f031d16b6239843c8957012435f8685004510ae1e18da4858313cc50441e983d21bca011c023108508d650a8858804701241a98cd70afa008c45388a511561764337897d0bb222ac32987d10f921eec4a385ad16020b942538ea88047008c45788b3046a194c33787cb0f921f844a382c30d2e312c34d84a70952178464542359166194c2d387cb0fa21f843dd82c309ce129c30b85e11d51008e4208653033219bc1c584ab004506fe44381991115053e31d8bc50b3d0126024884282632b945b0410584a20ad2071c2150561036e0df82ae809320fc02480db029e0d4c09880e3058216dc02c8ae3004e00a41e1841b19aa332c314800d0a1608da071c83b0b6e0164071868b0d0a111431880ef0ca61f244a3841b00560b2474640e389e619f42bc860d046a0414320867710b62174329833319de1f2c071879519d904162bc82350ca61f244a38105085508d627985b700b2194c3e587d10f921e5447f8947135a1ea432086c515e6134c5b0874b046a17cc71a474b804e0f0c5088c28846b08d43a58e450796003471f81c91b4a1f62362c4f30cfa183425088310d8a248c2528cea8f5316dc02c86970d36175c16a82350e960f0c1f486310d0908d6326859d05421a2a102c2c9038a396432682b48263012406d814f06a604c432987c9128e2b2c14b88608263081432987c9128e2b2c09842058af21ea433e860d09e6194c3e587951286190433b82350409250e32987c9128e1a6c11a8eaf020b194c3e489470d361a5c2f2899909e61f2c3ca829710b61b1467781df1a0e2172024c1051bce036c25685b7029e15e4679848f09160f0c65089a70c4e39e45b0800d0092118a082c35301b6053c41c84ad020a1ea62db8059091e122c3458cf30d0a11141e18627118639e41648c82820b15e42db8059020a37d42bc87a8920b12e443747a98ca61f4447f89051062391c41a4105895a0414247843d088a11a45e64105907612b432987cb0f2a19f430684f3046a04143208677040b216c42e833319de1b1407183db19d5041625684f30ca61f4447f87cb0f2a1f244a38831120a1a6429b8d05020a081475783f30f512416329883109e61f2c3ca83f70bca12fc41987a999de342436242358b6e310c37982c9046a07145a24179849a05e206dc0db107d1e9e23e843c8ddb076c59f800d15ca0f2c61140db86a620e44a780da82630a5c43140db8262036c7464131929e2104376813101b60d4c0a785790ca61f4447f87a7120a20ec33786970bae1a6c16a81db09e60b543d4883501a2094c66a8aab183a0f0c0328d5b0055241633786970bae1a6c16a81db1402003428583cb19e631a471a47a9801a0f2c6118a108f4f01641008c2315c91bb60a78579106104c609887ae8b6705f401a42c185822182215c29710b90b064a7829682630d4c0a78579058221ec44588ab026222cc2798cef03be183425085b30f4e129437642c186a637fc69a866f01b613cc1608a7d0ca61f2c3e487e11d3e251c34d86970412250a160c14f0af2337a06dc0db107d04c64828cae81b712b40a7857906a604c457280db058227f206dc13115ca16945a68e11095a0d4c0a785790322036c160c48f091603a40e1c2010889036e06c86530f961f244a387d111fe1f8406d8cf115b60b0425e84bf0946129c3ce888482632d3425681c315ea123c24583c30056030c0638b610019036e445887b116613cc67786530f961e5465781df0fa223fc38b833310d2183424084bd097e036c25080e30f51036e324842b12de04bc0988d050d2a179414d82930dd6036c5da4b618a1a17c45b0803495eb002c2858af499e312ac4314b618be639d2508c50b07960cac5088b32838712b45a68b6100b2053c24781c3008a11120e1ccf3046a003416781c296c32d3425686530f92251c679814f046a00a41a9857919e2123c24580cd0792367c5b04cf1885e00342e58b948387054c0e181f6969b12b45a685bb0de532be459887b1ade222a5a6c4ad188623dc247848b001a033c1e48b4c9887142c1e585f1188639fa5b0c41f1c552d362868c4300692d160fb87d902a600320a7c14f107d2cfe0ed800d0a1637aa500c0d104a623dc4b282b71307134c348c1c90069076e2868251167d))) (q (q (ReplayFast.packedGroup 6 0x24465cf865d0b071abc355858312ce2442465c5a703322234465887c99af335c435436d913213cc45c887b066634a41b684b709761da43b38795124a248c2898e4703be347a465c8cb14ed2b16443886d0832169c1b08c470fca1f9c3cb876b144a1eec4b58391132627e40a5800f15893366301803494f3221c53c881a99af37c44324ccf9bfe128c0df4ccb804626dc2bb8d50998b016421e4caf94520982652c467173d26c61b089b08dbf1b7c40e4b8d971a38f42474c7d99b22692621c00901152e7e22d8b8d9942122a3edc86910f620a43ed8856950333cc5c64023804620fa37dc2410ce60afc62382d70df529f6132868b0a561dd60f882cc8d9b211442f863b0ffd15f60188e2c83f70bf435840418e16123c0f880eb0055008e02080ab004615fc27f85bd0a3614ac0a587810cb61f4436b88e50c9e1f040fd87c911ba1dd20fdc86310ca205c1158b9e80470104011851b14fa1c2c16680eb091d008e01185d7015615f4020848f19e6122c05985930b16193c02c868b047e013415c8ca515021f0432a87cb0e2e1b3441781fb195e0a520fdc6410c7e19543e489ad11ba1f4447f8839107620b441a8d050a6e0b5c12e836503f51b36749843c83f724ac48140f5861e0c440fd80f50d992d361eb8ea2968b20e44a1c4f31075008e0118041015615f432c87c911ba250c5a28b4d1a8a310c41c883b106631f441a4caf99160eb416b8851109e31f44254c8b90c2218c42e885f18fb13cc3df4c439a8a310a4a1cb4d0f922374321802300822d14055857d18861f5436d87c9135a23743e888ff0d62250c634cd6b0601250e16a81f90c86190431f8c69021220ec4198835105a12844958c4f12860972634c6430c8218fc41c883b106620d4416894112560cbc5294c438f9a2b1c0328c3585aa09744164b4d80461ac446c8d5e968b123c06e8cf30916030c1e188db1cf101060208b450046181430184ff0a3600d45a6852b02762394327813d17192ed627f8e42973f205c61a884483cb07944724b8d970e00325a6c9ed0b16030c2484b3f9aca1aba56dce751af2003253ec1591719010653e80ab00462cfc45c88b3115621a42798b4d1116194c3e887c90faa1eec47f89ad0d56175c5568d050a6e180c5cf885704822b340b98adb113210941b3836512062e4c25d804111992b6e56d86ae969b2cfc43480ab14fa15f40118b450bae180c5cf88570ca622cc45584f30fa21f2447f88dd0a6e0d5c5a6889906ce0d9456b4b9f8d5e08746f64b4d88ca39225a2c0ab151a008a59fca7d0156008c35786ab05aa087459f86031bda1e642178d8d1c652cfe0118a7d0d5e2bce6b280dc95c70d9c1b2890295b708742c18d8700692b5e1208d76808301042d58a0903ae1862540c48f021e1f3253ec0ab0d811f6e1b0852312021cd2055c0ab004615b428d87da8be316d46a5447989fe17c2123c4ff0bde16d41238479199d1f6e27f85ef0b6a1f6a508c48f088a044464149fd89fe35b42ce813b0a551bb66ca85fb05f22c2c37641e9879207a24b1c6b5134d254e15f86730fc21c5c62382930b4a2e7a055c0ab107d250e03a86e68f5b234429d47a9910a21fc723886c8eaf134456585f918fa17ec01a858389a204540888583092918ee0928c9c8b071f3474040ab81562b942c180c9004617bc2dd86f311b2124c26b8b0b079600d4318c2f90bd3076c0064583815616dc2d285798ca62104225c7cb0fc2107e623882e81bb03740d2441b985600d20d2c5e9091d02ae0d289a70896008c05581a50836135c26a82470bde016420f8579006a2d840ae82cf035a00342c189430f51160e16785ef1cba1ab220fc583083e18ec305c2330069106e0118953034b02ac02c80230bde1ad4318844b059e1d5c2c1860b09aa135c3538b61035a106c01a800d034a00ac319c05d0889069631987ad03820692305c44b0c6202ac02c80230bde33cc247841b0c151d5e01186b508960b3c05580590af21d5c26a84d716c205740d68035058a00343d6802b1287031c02e843f01e211cc09447ad838236f23abc0ab058a112c02c80230bde33cc247860b9cf217a6641844488f3254c26a841e848f009c01487a88157008c2f780ab0896091c2bc895309aa135c01a82330c76053c20f81c1004e1ea2055c2470af2008c35a86530f9226b466f80ab18fa12b42688a9f08f21466251883288f322cc54c888a835b142c1e5860a8157008c31880590bde1a9c20d8cf3015629f45b040ab80461a9c123857908961ad43198cf30c62016420d86530f96337c3ea86db0f2a0b3c5088b3f001a00cc6b6821505fa0e0c24784f115ae031c69f802b024e24f40fb8479029606b40558d3b1156248c445444b804617bc22586ad05f22b6a225c5ef15c6112c4a180c9169a07246ca8c7c88970be417d86a716c2310c662800c87eb034454087d8848f008c3ab865b12c61f2446e80230bde091c2fc86ab0d5a135c16a803505fa237c2178e3310762d1c4fe8e5e848f008c2c189630cb61f2c57980590a3200ac57a87170bde18343198247001a2d8428684d70b3a31f40dd82d505fe237c6a2842f057e19cc14942478cb61f2446e87d111fe1f2c3478037018e2364249848f09ae13443538035153e091c2cc864f047e093c22588de848f196c54f81f90fa223fc2ce821f09e2) (ReplayFast.packedGroup 6 0x36743e681bf0142092441c882b107a0ffc431885d10b61764279869d0b4a122c247868b1c3a20821ffc83b0f9a367401181bf01422e7c237882b107a092441c883303ff20c416e85d909e61a742d584190cee1a643f987f50ff61eec3c881250c3a13bc5df82251d2d0286235845d08b619ac245836f07ba0f0c0ff82d1172e36e40508267979e123a0ffc4ff0b7a2fe4327804b04ce04f412a41bf9b3a1f34011882b037e092441e883b03fe20e2124c4ff0b7a14943cc8526837f20ac1248d9d0f9a008c0df84ff0b7a1494293834702960ffc181877908ee20f43c0859d0b42175c2028c21076a003c3c2803910be205c42284b9045636044a38725033d0c0e4178bb30b7a13fc292833d183220cc61f87f1106a1df43f641bf8492008c0df87791aa106fe41582490f9a20e4181883b107a20e46a8827d105e17642798677106620d474484b905ba06fc3f88d0d047e1df40b18e8317510c0e6a283030cee39cc4198e0f106a1fc421289430ddd20ae1248842904311746a484628fdb1fec416806f17511f9e6eb88508fbb11ac22e89f708b506fe61f81bf10691f3667d8d9c8f6b1ae45d7430390be380c43587ff14ae2112124cd9d0d660c0c6ce86b304911c4638880be8f5338ec5f447999c7600f672b803c8ef311dc3d2476f8afa1ac236fc2d70ff9192e09e85268b2f25e4246c24113e50d4e1ab840f075d0ce6120864b0a4506fe5c787f0829b06fc441413b88de1e9201ec13b0b41008e011814d007a242c32e8441091e10f407488db00b10af63598b6a807b00f4011814d0d6625da124c6af1516087418081110d662a2c342858b0921059e5098812807b0534011803d0ade1b7c057412f810e31ea057c5690ae215bc41e8d1d1c1a176401c885f102e216c1b084b908321ed201ec0af004600f419c8023015e04bc2ba8e9b1c1a00e440b88451a3a387c41e412f804600f40578b8c807b02bc0a68023007a06442bd8577107635140b3812f10c221cc45688831122213c33b82e90491059e43288bb115e221c453867709e6123201ec0af029a008c0b3857506a600f468e40af804635442bd814d0dbe008c6a8857b015e0af445240af804635442bd827d0ede20ec27981ff113621f42cb888d06c20ccc20c8a6117ea1d9c032892519e602bc3e089ba83ff17643bc883503fe20c23bcc86d10fe02d43d4476f80460d4c2bb883c8dbf2e7c32e8976891b22545b78df31b810d4e01181670aea20f20b3c023029a33ec2c0412f89e604bc44d887d111a2d3c199836114c21da43b3876f0f2a249436d851319c614da097c5d9025e217c0b3885a825f17642798677187e1fc43be8a250f5214dc29c812f120a21bc4238ae3172504be3b587970666248c608851303be04bc120896f0ddd0ce62bd8b8c857b218443988ad1cca220c4488677049310944d841ff897234a20b3c0b51c8d00f601e886b10c2205c70f8844807b09240b3803d057a17640ff87a110950af611588591606148c15d82bd0e761ce43dd83530ea236cc54341ff8bb212e40ff42499056208436f88150cee176461f84f315a500f60b3803d1136387c4254167915a37dc427867716d100f62d285ab0b5200f45058338807b13cc42c88490cee176416e8c3f097210946c18a6f0fe2059c1b2877d0dde2ea401e84a511c5053641d8023029a092428d8ceb1082332c011814d14f22ed40a643038d5e1aac61582ff19b10926011814d0ade0c0c65282488607008c0a685710ade332c5da8a3e8493008c0a685711bf90536011814d0492119c24683031c0210f2246c023199612342bd8e06891b008c0a68ca50493210441c8ccb029a092441e882f0046169c2798471188e1f943cb8a33087909264208839091a008c0a682491996160441a85a70ef2216c20c87cd0bae1e623e6caf30d611de62d38c470fca28943bc8e4710611de62eb86ab0cbe1de23ccc7ed1c8d1de63f2879712d6052c3f387bb144a1dac2d384f3106210644fc83610722088429d800f15851236665883c8493332c12488b9115621ec460889906db0d8405a8996849309246a28ccb19ae2c646a788a710e6213c456889119fe0ba405a87dd0c8a2692124cccb0492229c43988ad112237dc67f89ff016a12343f84249804605346658cd7163209240cc8842849322ec16e86bd1c1e2d8c3fb8bcb101505366658023148e09240a683030af6350a181c911004505361248ccb06062104011857b029a306c453414d804620bc41e814d10650c0e665836d1bfe332c3cc842f14ee20ca124ca470046332c12480230ef21f3423580870112116c1b9836f1a7a00d4006865f05fa0c0a3bcc023173e19743578c2b12ce37b2124c779108237fc4198799085e05362d384f30af6311c33987e50f2e25ac2898e95065e20d427984250dde092440984a502991de62c0827d06da37fc3bc84a3158929de2d38c470fca1e5c53b8830958b2b1442e4a479826008c676857b148d304e6678cec948f332c0118b8d18251f764278a470fe21f746dd4ccf99e6008c2bd8ccb0f82304c679848b0c9e32842868dd90019304e1b68ccf1825342610c818e9a0f22e42ec88c099ff229c2ec88ac99e300c4743436d91560db44454ced9996381a675c43d142219743574cdf88e210f260dcc1b10c129e62b884a314f221723efc5d90fbd)) (q (ReplayFast.packedGroup 6 0x16ac3c8826b072509d64218013906620ec41e85d900262d2c3f887f30fea1dac3dd8791106220e4199841909420e4c6e9826b8e5613ba009c5d910b621842798012843b0874135814d1bf9087613586bd000a053405084d3099e09f401a817d043a115c334426b800a09ac2358275060f05346a8427584fa2afa135c14d014212b400283ff04d616044dc8839107a00e442d88170a221ffa135c005029a028426984cf04fa09ac22b85b3043b09d413b864d049a093c1838215043a1d6c006426b84fa00140a683ff014212b43358839108620f441d853f0bb213cc34b87f10f2e2894519853706ae1e4c22f8e6f04d626ea29fc677105d0ffe27f85bd0492193c28d824d0a562e6c47643f58d160fa46d2414d800a14fc3eb88851106221c0a6888d0bb21e3c40d83f50f420ffa3ebc4a30fad25960f88160921b07d428e47d7800a21043da83f58c9a2c3406887d712ca0ad44c183f48fdb11ac523478f800a1e3c3da864d0a16143400680d10fae1f641fa82b10392134c18447d79b4a0f0c66a47b58c36193a3c7c24b138209f458b850d001a2c24068808705ea2594370c98704e9004e19984190d3a16ac560876b07261b84009461b84a2094c00683cb035a308c46d453f92fe094c128800d079613fc29f861b09251dde2de8da68e7728ac34c461b819227b22e4cae7061105360a688848a3b24342ea41998b922ae2002c005153e066432880af0b7a1c2c0d6851d1b490016002883a8a1f18c4640899b006913361878315057213b430d868a800b20cc2518651015e066400288410bae13fc2de84cd0b36167471d81c5039623b2266c5bd09fe15bc29283471b4d001641981990ca202bc39d800488ef0b7c1128314800b00143f881990ca202bc42184b90d3e0b8c21cc4ff138220b204bc41919621872002c8330332194405787b5141a210c212877d09722784418860d144a1ce42878477102600143fd8785105a28bc0b68d22800b28945f3822b0efa109425c844d06ca0d9c4f08ba90e4e1ddc0928069099a1e3c5be8005033a025c21c4477884a1df425c89e1106215bc22683571752019451284770fae1fb223bc281002e11dc5688a8f076a34ac1a38031084129761b28a5c8faf1f5c4e04a0d9066066432880af0e771cec60549e586c22c7a3dac833033220f43da8c0a8faf13c43eb499189ae0bec357478f882e1e3c5e947d793ca283239dc6b318dd0ffe4e0884883331944057873b033220ec41a883310722d1441e8843084a2ecc25c8a6f0fae12941ff47d786ca0d9c212877d144a2ea44c8806502c6240c416824b141a09d440987d71d4a2f9c2668abc95831ee430e82251d5a0c363f887b90f1a0c342774aa5823e13ba186c69f061a1872506c24b141906660cc8651015e2a86359874b8e961a120ccc73b0ca202bc41d8839108220f40cc884314f3236452b4a7785f6266a52bce15133627fe01a86318c62094c0688c649337033c524802f09ae2044728492b88ee1e962bd87a490230f2c73f46318c0a0724318850b0eb70f2c2d143ff89e6109453783670f721fc425083ff193e1cf63788c150dc91cee32880af1b3a1c1e35c8cbe8df3094c5738c1d05a6013a1a8c3510d6e17e46c989b6829b053444646ef8ce619dc46040af815e20fa336c1b9036a08340c74303824a12343838c9c82f313fc5f640af905e05e433686ef0142210c4198c0b00722d14057824913fe0c0a377c0a109aa135c2788833168a00d425188410d662042336c83318161ed45a24179907605e441744e189aa135c503803482f320cc37c88350cda00e4377866d014220f42708aa504fa05e421284ad108619dc16e8e8d13621fc43fa88310efa1e444ff857b175211343fd806506ae049413b827309de058c326824f081e34340068839067a0ec40d185288df320d405088330cda109425688431a8a19dc5ab8e8c8cdb1bbc0508c0b095a135426b86b3083620d4212883d006a20b40fc86f910261b643fd866d13ee20c469488388db31b6450a46f98456148c39d873d0e721b5c47f86f90ea224ac3ad89e913351bbe05084ad14ae302c35c8843106a19dc746842500721fc46668d450ddd295e35b89a71815281e17e8a068fb71f6c44c427b84f63722523c57b0cc928fe322863f11822db445c4a0b8ae20922408c5bd0c0a35b4356463d8c7a2a8431b4235846a2042503c6b70bf61ab24ffc477002e15ec1fe84e5022e043456849f785022b024f9c4ff0b6a35b21f2c3e508411e2e277878b188d26ee733845a825f001c09748e784a2239a102c5c50409262e2858e4e92f3093c6b949778bfa2b2c2828a1913161aac26d89870aa600d410a85a31ada0f8402a475b93c21d6a265c4cb18c504be127812e829310140a440ad8a1202b24b7c16d1b1d239e0e588e682df13ec0b7491b8016246a4abc67512ad086e005821a8c631814318496b961623da4a1c1191cb524ee0fa8c24924b1424503492389fa35a2488c503166d24160c48ba091c7143459a428b851639ca22ac40708a921ce27e893a90db1a3c708482b864a32a2410c6c90dca23340b786c28f9b1874275c4eb06291e660eb81df13d613ac30f416f8bba05bc29c47798a4a0d1c02044798bba31d429c43bb8bb62332190c6f90642113425b83ba87ff0b942f2869e837f16d423c40a18046) (ReplayFast.packedGroup 6 0x98c23a866b0502350a131c1f304c6099c48f4263809e1acc42081f304c611c4362848e84c707cc0118263060213fc2fc864e860307cc02780230036182c2c18d6506021984714848e8c17013c35b86b31a8517e624784ff018603344f6864b04a9098e02786b704c5165e004800b04aa2c5a2c1cc811b5e1ac2180c57d0602261c67e41f3809e1adc35984d509ae1a8c2c181f2845f0704117821e8b0711d42c187a51a85160e23a848d09fe193c220805b00be09544f68e74891b11d41a8c7cf1b4107ce02786b30d6e12b4268835117e207cc43488b910ae203c44c887b024a123420c878909dd07ce02786b709a20bfc35984ad06a22fc40f9804f0d6e134417f86b3095a135426b86a306a213fc5f8864f047e2c4409485830b4a39d42cd83c30912135c26a8035001a3a141678047142d160e15f867309fe160c40487fd1006200436f841906c2254c55d87370ed21dec2ed8a5317ee0e322c1c5831a721d4439c848d10690d46420826384c60d44417426385fe35042d388071122098c42741f390be218c422885b03e61ffa2c1c125108e10643c543518b06311a17fc80b10a6225443282638b2e34e2027c26305fe013c615827d0cce365401142ff8c6226447298cd90d5507ce092836108322cec0a7ca4309dd013e02786af0d561814616404f89aa135c57782631372135c094890b059e1e6c00d86a90602013c10a820f09fe193c2ce85a3119627b4244804701e1013e48582630f36210435484d706020d4459682630afa261c10a820f00360bfc0a785f903e616946a08d6d11ca167c326800d0912013c028892d0b4e202c4298303112907ce00d835104c618f433381af0296057c0f98e8500b2182a31ec01b06a2098c33181b30296057c0f980291d0a23941a7860b89e211140288583125a311c28a86fd0d9917e63e7859f0a3e10f22c1ce6b0fd10bfe2868e750c9e147c6e1813d196610f2131c5831856098c4c882f7190200d2131c5831856098c3578c811b25098e61582ff0d56008c33382631c12122a17fc2ff1ca5160e2c1850f0b06250c35586031c29160e0a7890b1a85138623a828286a32e142688582848f080428f859e829f17e46da85ef136e135c0a785770c1618f20a7c351136e13846da82470bde1ab416a87570bf2269c4c18215041e053c2d2851f087a11140288475121a24b43f284f30fb51f96486892d09e61f94623885f108a205c42d899b0ffd1f963f287fa8a3f080428f85a2937311d461b47578eae2e124cdc6cf0c921e0a4c1c90f0d5a135c180492d900e213c430830311212436404889310c60c0c42847e58fca1fa438486db17861b323edc7db1165232e2b88dc304a91e6e2388a468e6b15bc49646cf86c205b403786cf0e691c1e1c0888c8b77060413e8cd115650f163ec832911190d56002835500b108de30085a281a3001411b80d109ae0bec5674185801600d41c086090309034611b80d109aa27fa108c609001a0dc458940d1846e001437c80d10b76084400285570a0a034400282370df200d4002800d1a5e0f12068c005046e1be40688e128df30be46b845bb8b7600d446580048b7708dc0028505001a16ec2f48d71006916ee303837b0a9108de002850501410846465803481430284002879b0aba1ed410889d7121a00d2108c00501421e6c2ae87b50e0e17b42dd823701921be42f4821100691ed6203840b0a911e6e3da879a86ab0f9c1aa479b800a260c3cd490d819e0464524479b800a266c05089bb0aae1e6c4dc80348f37326c30081c90b4612241e5890d0f3526ee4cd80a1000a26ec272888d0bd228046f449bb814226e606786f98df200344cec3cb17b11be608b81190df1084630081c90b46206c3d8420d842208342a5499b800a232c00280a1080e102c2a4803313820bc22ddc1c50b7616724c1c2511bc523de0138afa91970f242ff89148bd322344c389190a95028600285050142193c154848e878b0dec1e240a18142001447b85ff19e617a2050c8f7000a0284679800d03b6180401a42a38c9e1bcc15188bb8b8a1a2a456c883112222b46fb8bf2911b153c65e85488fb3101420085488813152c204854e8f37038c3ec879a9037094c4ce47d783e6057a3d0c02907c223b23c7c52903e614923adc899116621ec40788290f06215a050c013019e23dc524800c802700bc0188810800b004c46c80050026134452b80a08dc320ec42188411a9a20e234ec08304fe1b845bc4013802636722d9c5770275004e67d801281c7038c15a445780fa117a1dac08900690c1e006808b159109d61288bd4843b38cc42b41ff876a0ecc1f184208027004c183414d81de1c2a009c21d029a02842568005002611ac41e884304d61fc439c8a2503fe115c41c41ff829a0874002801308d607fc42180a1095a315c13a86bc88af351441d899706ae117c032882d07ff0b8c12e427584d61c2c15c827484d7300413542758fee1b6c4178a030ff509ae5a58e1b0d3d07fe2bd813a802707fc0a680a1095a08740098dfb108235f473587f680271af40c8809513ee004c43588b51176230446588ac83ff053450582750142064410e84ad108620cc41c883d107607fc1354275829a028410e84ad000a11bc1408aff012a064413a426b8bb2216c4308845066610642798d81061a1a743fa876b0b52))))) (q (q (q (ReplayFast.packedGroup 6 0x3473a82998b4a20fc137c6530f961e5441d82639a6620e211ec4d709aa17f41d28d95001a0e5c14c417f8c0a2a32020c04102fe00fa108c861100e213c448814d84c608f209cc6c1185501060208d94812715cc6d8404184a6111473683cb00a200fc21e8473009e134402084ff0c9e011c0068bdd04dd010630284d10272094c2228e6d04220f741e58051007e10f4239804f029a135c26a80930082011c021817d04df0e7c41f417d85fa37ba020c43d08e611145e6804102fa003209ccd9504a6135c09c417d804a147473a41398bfa141401f804f087a111447781391cda011c1e5800d037e0504582414d89ae1354268803f009e10f4222847304a639b41e5826f02fa13fc0a68a7c82fb08441ee8051012605f4181c39f10ce215444b8303101905f65eb84110c9e164c2c7868b0d0a03bc16686a7006a05f4117439f8ca61f4c38682f18ff620b431d883484df23bc2fe8047001a00d41d2839f053105fe2d68c06827315644e989230272156427e892304de05fc5bd42999b9a2752108c329165106fe2b3817f042214242a540e786e20caa049c57f00320ec2020c43d1956111201fc03f0126013c02085ef0156099407384ff0b6a06fc0bc8ae914ca0a1656d848e84cb33cc245848f0786030c5728e7881cf0104073803f1cc60692073c03f0bde039c70a86b084c701bc5c88c1e819b033424a41578e3a1052073c603079224541314041809e00fc13280410d822cfc0738cd904ca010402786c1007e1aaa020c093007e008c247848b00820f0c0618a81019a00ac46d850d0d16055c15c81ed03e208043278bd7088a10f40a08061014a06cc65a426584ca180c52b4265807e1bcc110804f151908862e28d9083771bc411e40e7809e024c01f8631004618140178a8d00830694731834b00822e9201fc04f007e20fa04ac8b310c61bec428403f812a0cb401f8093009e02ac4b184d104a620ec42088310bde194c22588350b4a194c3ea86db0fa21db41b0838d081e18e433f84ed04420c5a04ac4d5007e024c027896309a2135c4ff8653070e1e4c420844b0b4a2d8466e800c807f013c41f81bb009e0254268809309aa135c360825301ce0994256832d083600fa0ddc04f09a206ec3d3426590ee21ec42d80351b1630ac42341bb8126134426a84d7012a094c02483c31b5e194c1c38793088a210402d805f089600ac2d2829881cf22bc431803501ce30ac4284095812a2dac342868911b603ac07781c30925025612986a30d4e13442568093009e02541e181bb08fa10f422087cf09fe1c2c28d80ef03d106ee0278093095a134426a84d70d4e1a8c129809507860f2c41d81bb065a080427f85bd0c9e39d4006824f007e20c20ddc44500b6017c46d8e76812b368423e88311cda1114196883b007e20d412b86530f9226b43e888ff0eda1f2c38b80951cda1114196849301660d8455589e1071a27d403286410c8a192421883ef0a76058c10382790e0a193408085a303760a6c417403f8ca61f443b68265106a194c3e489ad0fa223fc3b68361155630244f0838d13ea00fc03a864507de1eb2132cc1110a5094e3188d94846f0b8446841578a06055c29341e984ca00ac34581f10a4d062608f8cb081cf362c45940938126062426880e7159e141446c848f1422044428d85e881cf024c26880e7031317f428284d10df207a447d80348127024c1298189159e33cc2fe850511b228441c0851b0a91062647785fd09aa135c1788b1107020e9428d80470889024e129809301cf398c5088ace812717f42828253009e135426b8d9501ce17dc0a380930a1d051e2fe8505028e0f2c1c08c7f130e084c50c862d0b39051e28282371636085450c40e789aa135c2828d9504a6013c07381471119039e1c08323091a10f2054c6091519024e00e80090a0e0f14589854b1cda124c1918189087e034c049828508fa039c05442f189aa135c0c284fd05e20d0c287448d88aa0c8c194804885e3135c26a84fd0f1e14a4446815b1b2a245c138c17f0175085e4fc8830809f085c238804f0ac614142fe88ef0a92152c1b881410e89085e027821709a22f241bf85830a0a2b3c18285e90aae037210bc04f04e214142fe858305e2135426b85f9006a389410b8a710a3e1672178c5fd0a0a2b3c2468cf3070231fc2a480ad04320bc22fcc583009e23bc26a84d7030a111473680470f61160e027825391de09d4318825304c600346ca88108a1f135426b8706891b181c3b743018d6e2d9217fc2ff117109c602781f30a0a17f44778be5138200341e58a671856281c35987e3009107ce1268de2811b06046e8404f83e6013c268808d17ae1f72046c04f09a23292027c1f3009e1adc046847104e2197c6dc830111b20d4661081fe8603337c046427183e602345eb827108e219ac21e833b00b200345f2858f1b4109de3598840811b02340f984ff17ca2f5c02782770d462c440064277976a07ca133c343001902360f9804f04e202343308350811b09dc0f98bd7009e1acc35b830109aa1a8c1338387091a08043f18493001a02341278c7a891b1e4c006824f18f6010c22243019cc6301c13bc1f3091a09c617b850e84cf135426b86a7006a05f413b8271049e2c52131c4d50c060f240f484950a160632093c12701da11020f9ca79009e1adc35981f30046) (q (ReplayFast.packedGroup 6 0x5f632d87d10f9223fc46e8a5d15ad03d61ee8378809f18140fd403786ca0d9c0278903089d005630480d71ae2086437c81b101a629cc0be883f096e12ec01984490c12086407a82fd05aa07e42408015006e02fc4298845119a194c0c2c7d50db6128462781be817f12dc25d86570f961f5438b86db189e1bac46686f10e2a02fc0c2824116a6074615d830f03a20a420dfccb10d920aec18741858cae1f5436d87d10f76219443084a117561b243cc85ab1411005601984490c12086417e82d50a5e07e40178dcd001a154c096818506ae0e2c0df87490ca61f5436d8015108a2ec45b341b581ca0aec36440158ca61f5436d87c911ba1f4436b806f189e00b446686f50e461b8c00a81b5168e05dc6ed8b58836b205c2508ddb0d9106c628381530aa505f606980d71ae2086441f86570f9226b46ac8bf282cf38846c441538652122a07ac4fd1b51035e6ca80d70946034a06bc0d701ea00fc0028277143103d601f80050a0a181426b84d509a2086410a85e918fe168c2b18d4681af035c60580d281bb21fc445885d10920afc33983ad0cae090407087cb0f921f543f0871711ba26b436d81d505260a545a38135177203d206bc96301a6035c0d2817d007e12b431884d1015e054c41a835705fa194c3e987910faa1b6c3e489ad0fa21eec5c9806501ba20ec1b381b1107a129412b81f902ce2334382812509422d6465882bb062d059e032811f05b601b427783150ff61854309827b02cd06c621286530f9226b401b8bc1001a1b4c1968792834b18c4417417d82fa134441a84810d1e00fc25684d103f218c4057867d0ca61f244d6807511ba20ec0c1c36706ca2b5c416417d807e12b42688631015e054e32987c9135a2fcc41a40759c06218c42f8845089a113c1b3807300ea309c46684fb048619ec3df40b38166195a06bc83f0cae034c26880d7106905364f482bb1679035e3e489ad0a0a181431884ad17e60d5c63f8bd102c6193c11f87c911ba20bc54e882c81a700fc41940b38f9226b45f98a9e812b2604226404f8862192411b8a52809b10641ae89f9031213ba020c5670aa100fe46c803f009a01042f78265006900fe01f804f107d00fe01f80d7009e01044b1804d091e33cc2f781fb015604c43188349065a00bc64180b3058a110432b80d30f96031c3ca800d10722d842d28d33012904c60178033159e14142f440d78c6200bc02681a481a72b940158231074501366ca8041007e013c05582c50bde034c06b84ab008217bc01f82c5009e02ac06980d712c60534167804d0676135c0948183001a2d842d28579107d035e572802b046218da069c04f107e135c01f8041009a0cec098812912c6053416781530d4e0d24268804f015617bc06b8183047a00342868bd701a5035e02784d1007e010426b804d067604c44b1814d059e0d2419682c50bde2b940158b6107460704742800d088207dc278864d00a2010c0a580d7128224b2098cd9b095604c40064153858a18bc1188b61005600342558129030505363768040809b3654026825309a2013c0a98c2b03621112026cd950d4e01044b18253059e135c268803f058a17bc027814d02a605f4572802b16c2070474281f709fe0574222804d0363014418140d3850e0b3c32b87cb0fa61f8438682f100a203c424485a31cae084c2d280d3083e237a0c1c0c70e2505f60a9825309a2013c22280511cda01741e5800d17ae0c0a0a9c5ad007d0536317823116c206b40158633001904e60d981630e5102ae2af80aa81af0bf406b40dd85fa060c126827881af05f419340d383622b5410f404d84662bda020c04d01ae034c0208603170e00d2020c041009e035c546404d809e010406b817e8083035c0698007007e01041a4832d009e123c540896b1b36037402680451c1623bc2208605075607ec0a640d789aa135c01a804f02a604e4020832d007e0d2426a80d309ae00d43188153009e13440da80d7107e0bfc13788390b4e210206bc4d509ae00d430280d6836b00fc6cd80d282a7135406984d7006a18142568041007e013c6cd80d7107e0d24196865504de169434582b90faa1b6c3e98791107a31c43fd414d850e20fc13785a50d160ae46cb866d1969035e01f850511de011c220839507521522069c39715f2013c01f8041072e0e7c1a2833b01a6035c53b800d17ae098c012883f02a601845fd814c82a700fc020833b01ae00345eb8a77072e0e7c02784731a5a08820a6c34504c6008c0798349065a194c3e587d10f921e543f088ff11ba26b441d81ed0bae08440b18841029a054c1d58440829b3514417882d02da20743fc814d1049054e0a981b48423351468288410422229a0dac2870369098e6d6848e8443008c1a48345065a11cc25583510056005c41f86550f961e5441d81ed0bae20e432a87d111fe13cc51741ed972a169413140d7809e00fc0208349072e0e7c19d832d001a143401a81c70c0a0a642ce40d3809e00fc0208397073e0d1419d848f01a6033c061800d004600ac46d850d17ae1a2c15c81ed03e2193c0a080d7050e06c465a40d781ae123a069c397091e01041cf803f068a0d24196804f01a603ac14c868a81a700ac11080d2873f00fc1a2833b06922b3c28285fd11b235ac2f485d307490e5e0278041065a00fc1a4833b047a135c26a8d950c0a) (ReplayFast.packedGroup 6 0x2c3c2ce83e10b4503360a0864d0812152c300858b17b200d2054c42d18b501fe00985a3028a299c3d18033005e36aa03ac45b08be136426d804b001a00d43028b0e807f180c2fe8382802b079457a4013807e004c068801501ae00145678c2d15f204e2011c3290701004e41f88d90026035c00a80351aca034a009c015006a35ac06b801500ea004c03f8023007e2b1c06e80a909fe0332054c075158e175c03f8015006a03f4044893d06ae194c3e888ff01520dbc3e0827902c614f441d40a981ae005403a807f158e175c526803501fa022449e8357007e194c3e888ff01521db407a88af1a6e229207ec0d700ea0054009803501fa255403286551a8a1f2446e882f13e220b207ec07f00ea2b1c2eb835701f904c60408c4c81fb20ec07acb45128903762c5848a815322144ca888280ff035c00a80351ad62b3a03ac83f01ae2be406b801500ea01fc6f680d280eb00fc03f8a79090203d454f8d3501ba10bc21286570f961f243ea871711ba26b436d821d00ea02a412082d7153a313c12e817301f9037644580dd10ba0eb42dc40f5807e01fc53c801501ae2b3c2fe85050d560b5467986c101ea152c0b1842f0cae1f2446e8b47043903d628285fd0abe158431683810b3a31fc05fc13f031501fe46c883501ae29e400a80bf00fe00fc09c84ff004603d203fc0bf002a37b406b8015017e04e432987d111fe29e40a58023029a33cc1c4813110721f042eb8a4d007e391c682816304f201fc23d862b07ba0b441d78830829b035c00a81391075052e06b80151bda1ac209ccded159d02fe06b8a79007e052c2fe8023017e13fc07ac5bd019b2e943bc8248817f035c526814b0bfa005401f8a79029a194c3e489ad0fa223fc01185d70d1e120405f885110a6211401a884f00ea391c68284f3108e14dc1ab80cd05b207f43ea86db0fa21eec26640cd81ae33cc329884f094203cc42987d50db6233437a86f10e42061409c803f102a05d407a812d019a003209cc22b18f20c5c2d581230d9102fe33e8653027210943e489ad015202fc41d4139884a194c3e489ad015223743e888ff0fa61f2c431886100ea2974682813911a20914529414d807e194c3e888ff0bfa175c42e8849110a220c55a853706ce05f20a5c14b002a29e4634414b81ae1ac205fc6530f9226b403a87cb11ba1f4c09c8b4702fa05cc29a80bf17e504e616b82df119a1bd40168759030504c600a803481a71ac452286ae802700d417d8c810d6200d400980cf14920a8c0068595103502ee06f86a480eb0d9c03a40b38c32185c1e98cb0815f060405d4075896e2fca00ac0d7007e005400280d11ae2182410a890f15161aac03a8505026235b42d185570cba0f842ea845d091e009469f407581ae00fc00a80050c1235c410c81b1006604c46198c7e802b20fc0578605007e005403a8a9f158e27cc32b87cb0fc2035c3188075007e18140578015153e2b1c35580b31a6a008c107802f0066034c09c8c470b4a2d8472086391c962f1467389d082731f2446e87cb0f2a181456386ab0166008c679820f04320b540fd803310ae22ac46f824109e60974032893d08ba0e0c1d0839b036637140a58c9481a700fc21740b38a0a04c43168d6c815f035c3028a8d00eb035c0df883d034a035c01986310c0a07ec03a80af158e0b5410c820f19e6035c01186530f92237406986530f92237441682410a460974032893d08ba0e0c059881281a72144120825d00ca24f422e8383016611b44118975101102ce23683a1050e06da057c0d70c6206fc00a8605007e01d401180d310fe225442f81fb1096224444986530f961e543e887d50db60b5c12087c911ba096c0598e4b015e2f1c40e876d09e6330c107814d19d2390407a886f08322984199839319de14d4007814b027103d616883dd01ea35741d7414d8c0a1ac410a816681670b5c279802f006614340e38e751b12169406c8d3314120cd408481570dd102be0198153071101d606b81bf0c0a07ec3188015007e35c428281310432085467985531b1216741ab80d90b4a16f403a8377107a194c3e8876d106620c4530883880eb07e4019889510be212c1c086530ace1f443ea881d0f761b6c3e1822b029a2a1a00ac03f089201d400a8631015d005603a803f002a035c240863103c205fc2fd81fb1a6a128c212844903f221a442b824105ae195c3e587c90faa1c5c46e89ad0db62a7412e80a9189e05c40398c27016612dc07ec6f10dd6128438a86e501fa07420f0c449111621740f085fb03f60eb415f8cb901b90786443860503f6362c424417f802a035c0bf418581ca1b940f081dd1411051e48e8159005502a625d8c5280eb005422480d7015235c410c802f0066141409885f5028d005606b81bf002a035c318802300ea034e01780330c0a13fc2de8ae91d0a2bd4142407581a60054224803f0c6202bc21281f901ae120432987c911ba26b430281fb00ea22bc432885304822a7405f8037089901d624081f9007e112400a80d30c62035c057860503f61a3c33e8074817f12dc16b8ad7000602fa0c1c4250892218442286f709e612846458c7304861b2c613832f064101d632987c9135a237441d8075096e12ec6a28653089200b44668183030a20b20c1c6f7191501d62128449089a060c03a418585ae06120dfc5fb120d))) (q (q (ReplayFast.packedGroup 6 0x210c5d982e30441088e35989768357172c41741498c0636ba045c17b19f613fc2de81850aae022c0028b6b0d6619740a485bd09fe32841118a350b35052622d845f022e150c6ab84e2811706142de8cfb16d625fc35984330aae13fc1a18193009600341268145011616842ce802f029106160bd8ba5030a06ac233897f027a1d120d5c4ff0b7a14943d48ba482f715c40bd81858a0216f45d2852506820c941ad400980160024518846b06de09f422d845f022e0c1a0bdc571030a001c124817b000e33ec0028571146211ac27f85bd174a14940d5803d068e01540ff418589fe06121a8c7ed0d66210a0c2c5710e7e0614006417b800e13f41d1873f06a2003448d817b124d0d46003857109fa002c1be8b1303fa13f41a885bd068227643d083e8874713f42b88007074629c40fe8248874715c41bb800704910e862828a190bfa293c08c80dd04de2cc42038924873f1924322842d10e2207c402884d0d9e22721cdc837084e20ca1cccc8910690e5e41a8b510db21fea1cac6ad02321aaa16dc03501ba17ec48742d982321ab20fec46b0ac60ddc469840b03f9085e1158216833315ac0cc42bb85b20b6c15d8dd48727259c6158a9300690e2641a8b510972004c42141ff83fe116a1c0c11901b9056e281815a83df0d5c0f74379881603721adc4ff0eee00f21a8c5570eee092219ac56502750cce41584050b390cbe33586690aea1af2135c4f309ee05da018c03104d50a0614081b300360e841d580f4865710042d142f385e63172193c8d71b7d05062d58140864320c454c8834837712fc0dd40d581aa22ca082c1cb02090c2627f85f085d717941758698860713e45bf40938692024a0fec45f03fa116a0c5c03503162c9217fc505006617fc63b42f19bd2154c178898685fb118c22e837708fd0bc608c8a90850f10b414342d3848224e454e42d18186124a151c1810ac20a8a167c82d102605b455142c5919a1b4436487b30b5e3a7c2f383d3150d0a8e28287408533141459941398272227a149c94f16410a462198a9504022f6a145c1630e750a1e26189af19110a165d385a284f7004c13d859d0b361e8c014805484f7004c2df85c100aa1e8c2d1426f8afa1ab420586ae84d700cc184426596e22272131c3e70879094e21e844107ce230a11ec46706ee158c53f81ff87fa07fa11bc4b3052d08c64cc85e307e614f2111c5bd09fe2faa0cbc7c911ba05b43e888ff0a72191c12f825b020213e429e8be7135a1b5c52a806f00e6309c361819717f907be2ad822283a707bc11c41bd85362ac40e981bc844713f42a7422182da087e34c873b0fe2191c3cf421d991a130c5b94219933619143c14211991a1df43f889c8841f00940e28d88840b19a44d4866a83fb116408b888c83f723141be81810ab613f420480af12f200341268aaf12220ed20f6c27d15fd079625c84af10b2004c426411388ce10cc220819302263614269845a82a7054c4f241e18cde176463e84b90c8a296a0ebc8c1096622820e3c8990936223c1df8e50836f12e44da87f10e721df40db409b8022049438487390ed6026c0b283911716271c033831b16a906de56c8cf4836312e44c6892917e5068615a82af0222319a0becb4f0516386a0acc2e31099044e0c9899f0062361206ac8a31182341c34b4061983a0b4c15840479a8a21b402380431059011e69d884080871d344a387510e722c8c34383fe800f056406a813b03621acc233866b04fa044c021801b02fa10cc54a8201036e001c0bf832306fe0d3c013802900c2346402384e3005e08e42a281b282ff117c0bf845a800f0684003834f19a62bb2003c02700520184003815e82b30354219834b06862a545d2815902aa06fe50f802a830b05545d2411388ce0354335827d0276044c21983490309044e21980d50276119c335827d036205f40df81a50e5a0dcc359891f06ae071c2718113060a0d1419d81d71b4a389a0ebc91f095a0694396835703ad071e25681a5068a1acc233844109a62f340e381d7908609ac3f88a2503ae19dc145883b107229ac41e41d790ca21844cb8862838f186c6d289ab01c60c220dfc0d50276119c335827d034a0cec0be81bf17920e640e38025152a39ec6c2802f0472370c5ea41c7837e34640e341bf88ce05fe08b817e834b119c0d24185830a064a06ac1b108ce15c42bd8565037e035404181930879035606a8433152a017c02d802b07ce0cfc006827514450356359846703c2117c22d807d0102009446d8cc5004a236c06a84e3080608140eb41e18052174c21941d78b2e388c00641bf837e10ca0e8cca10b3506fe2bd8565032615c40c28087037e2f242e98027038f018454a41bf88ce15c42bd8201036e15940c98185011206c432f86b302fa138c0198441010e006c0308027004a0d3c66982390016057c0d7826d0c9d06de5ed84408327119c0c941b188ce1e6c5c286691372159413e81a5887a06140c9ca51123d0616233817f030700c408b899f179105fe6c2844082fb15dc35c8b84808732ec49b80430881059e2d48d0082af1af45c241538ece26b4649414d8302249a0a5c35b06be233a0a0c9210c32272c0eb8193182d04fe3808b768273126c45c4121861e0c44111812081fb0dc419e83b081eb193419540dd89be004c27240d78502317a069c1450c9a) (ReplayFast.packedGroup 6 0x190c5e3408b8ff61a3c0a98813043e022c1f4883d032a1a62045c5050cde19d433b8841106e20bc0fe80a101160a4210fc82d0d1e054c409883b043e210467d81bb0c7e190c517890111e1087e416816d0cde087a0ddc68f03750fa61418cfb0f8a2104233851887cf3614621834f08850f8607782b2877717741dd43dd86462dea1e9c50513810f160328934877f10b4262806d089d0ebe1738ade875b14ec1038536874328a44e1439f9332178c6354151826605421c0c4c905ce1a6a024c9770741005602482ff002a149a1adc40307010bfe2828c18823b0b8408e831485e711d468742eb8456049436d89ef1a1619fc1634299897e2a9213dc4191962025c30f85e104f50a3e4d684190972132c5f9830d09de01342f0811f04f71bc40b341fd8ac607f2031c46f00c5099e2338bdd087a0d0c0adc05b032500a61a483e50842173c296802902b5095613e8204808f33ec2d98046836f35fc0db424f8c8e14cc12f424d8c7e2d32110ce9f0f39079617387bc83c317843b941d78d661ab20a0c0210281010e12b804280c709340314075802601d209dc68f1639031e22480c6827312e422940d58f8239ba065c67705d503162f682988143004c05040c384960bca006c0c50019021e065800c80b7021c006404f80b60032025c04b00190116022800c807f16f4019888b0b7a01245ba40338b7a16d408988bd006622e402485a5007e11a423280c30d8221ec20c865b0fa21f243e987bb128e1e444fd8c6101a900fe01980490b7e16f42da85a509fe10f41a483430272193c03a83ab070600fc027413990f622e44598d0701aa1fac4fd404f9b9e01242df84ff00aa09ec0a285a2806716f444c8113117a00cc4078049114216d445c88b313da03642d286c10186196c3e887c90faa12643dd8947135a1b6c06a84c1190e01b46588a390c3100ce2de8113117a012409c88a1113210b44f6865b0f9226b4738813f00be11cc4df402f806600bc06e804e82732284257889881ab075c06a41138b7a012409f80cd80ba15c402485bf0b6a13fc5f880cd0276119c21e81ed0686064c0ab864f13ba01d2066c05d1a362fc402485bd0b6a04e44ef8837085a12bc08980cd093621ea089c78d0efa126c73840cd895e1064277849b018501fe34b82971c6d01762da85bd00fe0784089804909fe1af439a89c116c6017406680391a3a0f7441e40cd819a22620f0c5bd009201fc2da88a3037720b4110883a82a70d6c416407f809216f403f813e81870494407407f89fe030c03f864f08ce054a03fc1bb01862fc42e084ff1382193c5eb824f001a0d0c5bd865d00fe180c2c5838707d501fe03f86ad078e357a0ddc0c309fe193c0a9cbd7087a093c13340cd917222cc450882910f6054c40740c393da030c3c384710692111c14140c3809216fc27f80c30c9e119c21e81930686012c0068075028a015401f85a2818716d42de89ed0092030c23a8c848187169406189de811f23f404740c3873e1d6c06181e5073e1d6c06684af103e22743c18804818720f41cf80cd018e1dfc3dd80c2819b126c43840c78fce338422789e100de2002061c49b08322a1c40f40b5898630e202ec467170a148421e4049837613fc05a81130b820eb40248c19002627b42ab8bf10c9e07840668255018e01742478441152a030c27241bb89fe044c1d680491832004c4f681bb190a11a4417883f0cae1f2442188351d1620b20ddc013075a35442e080b50b7e16f465b81bb019a28720ddc5c1075a044c02480b513da13fc0dd800d018e0174247844508820d2423e845519822232142c6bd173107861e485ff050a1022061c9ed01860b44247858b08aa29c20ddc3c905fd044e2de8d9c816b16f42da83ad0b4a02d400983af107a044c328801311820ebc7308e388227004c089886b10c6176460684e712f9044e00988431076194c51e87cb0f9212f43f08947051e06ea05ac5b5107a16f44f680b5022600143d741138026017c6428d1308ea11a443c88bd117e22c40f08896816b02d4002883e816b004c2de85b5075a27b42d2804902260efc05a8e3517dd02d641d801310862fc400983af016a0f4c1ee40b58bb237e405a4113875a012400985bd0b6a00cc1e28bf10706044c1f088c11bf222cc68380b5913221ec51f80b513490f8641d83ad009227b45f880130b7a0ebc2d283dd07a6210a1eec86b10b6078442f411388ce2a540898bd71cf90f4e2ec8bf107a61fcc3dd89fb10610f4e34b88d5095a123c5f780c703ca2f7400643c58b4a0efe45e88bf10ce1f7c45843b5818e00321d7c6ef163221a2024c3cb0686012204ac42501290eb64f680c909260f2c1d5ccc712fd0ea6212896884ff323c607412f8ec20daa031c08304fe00740978062874b08043f18cad0b350e5602f8da2831714142fe8a19149e0e841ca82f903160374201891486ff1acc332407d8ac627340fe807d1b990bc66e6854108ad0a2e2b183771312153c2eb828a849b09fc2378b81118e0dfc1788119049a193434e42f196120e92126c46f118e0dfc5c081190d3a2464126824f05e10e966f48459155d0e8e08c85e882af001c0ab432f88e20cba0f5c56504fa07aa1adc2e3108507960f2884a81af11d406b41fd83fa26220f5cb2f13b607ac0af434181de1dd2183c4ef14862852110c52f1026)) (q (ReplayFast.packedGroup 6 0x177c466410d83e607aa031ca270d3100763c2846f03da00740868062814713f44e0401582f633ec051801483ff07fc527435b8d5a0d6c2cd41ff83fe28620a7c14f13c105d637a872102e90fa625684911691064e59086871671060e0c1819287cf30f427140a3800e33ec01480a300310f763e08278878b13646b343b78bfa299a106c00704190ece64288da83d707ac6db801a841b0a0c4ae408d89fa283c106808c81b7397406d41b7905a06dc41a4397872e20b2051c0a300510e8e28380e6836b06d446642698f8209a46ee438f8ad62ef2174c7b90f1a26840c489f882333a3442140f180be03c204dc99d019e123c6638119022e2f6406782b1183a0f0c524809b005502160428ddc81ff121c07f849d0dd1093e091811f043b1c4437241bd837a21ba0a5c835085a20da033c83d0bb2019a08ec11d106d031e20a851680df224c44e880900de0872033c16d0d2e1fc439c877d144a14e4566853d0c8a191c063886f10061cec62a824f05de019c0a541b7836e1fea0dec1b7100100ee38b824111aa2c841748b39188a040c1fb8079005a00ec39781bc86b31d941b543558d5a1aac6b68b42868f24c450d433388ca26fa0e5c1cb038a021c06083c100550c2656a87d70b39065e2b285050bfa065c183c8410377004c58341978a92065c0dd42f9801a00aa175c2d10f81043623a8b831476043409342e1800a04fa168c33b08790b3e282837d0aa6116c6ef845e858b0f7410d42918796331a142c3290c460c8c52541ff8f6a0e8a090c505024105660c682b4816b194c49f861e813703bc16883cb1bb901760c68493085602aa02cc697016a1a6200ac0590ade13fc02e800501a2005202ec09b00ba1c04702405d89fe270402cc05d00b102d605a815880bb026c14284ff0ade017400285270a4a1e041a3833d03fd026e2b7809b09fe2e942de87810a4a0ccc2d042778ade2562130c441087a017c46d8ce48463027c0c9422788ce2f2422f811707cd085e0278440840f0d0c1d541ff8b3a168420283cc814715bc1a4895d014631b20ddca8b0746075a0cbc407151502a641b87fb105a02a451088f282ff092c58b89c117ae39340c680c3092630bc01a8d6b14f505961aa82ff06fa1e4a090c5ed0b3902ae05580e3091e124c20180348157033c47c40a1979a0182014c3490ade11c41db83b307f600a2045c6750bbe131c4be406b8b561452019c82d00b220fc04588370156022c41b806b1082204c02c883f002220ec00c87fb105a02842eb8497106619643e887c90faa1eec46e89ad0a4602a4417883502421ad40b2803308ca20e42bf81ff06ae0b3a090c6ab0d5a0be45a140a19ac620b40b680a116d6082c41c40a1905a05b43fd86b50caa20f43e887c90faa065c4ba8c510f7623fc46e883505ae191c0b2853d078a097a019c03316d613fc35a859d0f022e245d283490b09022e008883b00b220fc40980131086054c416816d0ff619545e387d10f92190c32388ff128e23744d9853b04c212b41ab806500de118c41a406b9026016441f8011107620b40b687fb0caa1f2c3e887c90faa1eec47f894711ba1b6c291882f093620dc009884302a6028433781bb046233dc070822704c2175c4d9806b095a0b141848838802300440ca801100b220fc3fd882d011620d40378981190d022e33e801100b220fc3fd882d1026022c41e822b024225d432d82e105be0b5c3e887d50f761b5c36d89ef02ca05fc24e82c7167a0f6c543417f86ee066c0b18c7e82cb1fec41e821707b61274175412180b220fc00880ab1059022e0088059107e20b404580ab9086253c4e4408b8d6a25da008c059107e204c41b8011127220b43fd806f107e004c42180a10bae054c67a816504c2190c3238649048a058c10386570f961f243ea8795128e26b44b486db1482114446686f106ae1b1c2a6831b06b220c40558559107a20e4115851301be059a008c83500b220fc409882d106e004c42180a10bae054c3fd85050c9e00444188bad0115004611f85d70022196c3e887c90faa1b5c3b688dd0db631045708c551bb6058c2a9835706fa0e441c78cc707de0f4441788cd036a0482045c975107901661418059052220d4183808b106e14143278039105e0344663846706fa05fa04dc03901a220ba045c28300b220b44098291106a0c1c421808b0ff6120404d883d19f61f1442084670e01026e2ef8277106214bc4e4841901361fc2183c013106e0c1c2338d62860f004c41b866906031acc0ca4291905a1fec13b88310522004c1808837107a10b4257812508320c1a148c7fb105a06dc42142778ac61f1c3358667106611ac41a81b71086087e251827680b3016410cc00516b9047633a81ba80b3204c416883b0506047402c8471107219ac3348575107a387c42181fd80261acc0d0c837032b126c4204059905a204c141811d107605b43fd8831043220d4233843d032619ac33480650b0218b435b80591086054c41b8caf1391047641d816d0ff61e1c4188011043220d4233843d12ba064c2b48065107a08ac50d87250dae23744b7875304c2097c08e82df048a090c0a540a18d1e054c4a6882d0d1e054c050883b0ff6190c33786750cee210441b882f0a0a195c3e4894711ba29d434f88f300ca12b441a84630de60df410781c50592331c0d040a1929a) (ReplayFast.packedGroup 6 0x23c13a84670012071421e8a9501e2027e3268cc7064a3962047c46700ba00242c4858d12763954159806111b62b94233843d152a0c8c5e6845f08b6027c0ac8e1680c30094129405d81b601740e28061198e023c233809104c600ac21e833b06860c8c69282268123232421e408f80ba01841568cc70c9a00240ed80dd0392071406d80910b36232447683c1078e0c240158035087a11c423a808f01ea137408d80ed088903d600d80db0d5a1adc330865d047206e4019409180ba01841568cc70c9a00240ed80dd0392036c048803501ea0c8c08881d711b61374222810b01da023c08d411180c2331c07a832300ba07240488035055a193400481db01ba071406d8445087a11c423a8387011e343c142811b004e13741d286ad032e175432e82c481eb017400481db01ba06840308cc700ba16441f581c501ea0cfc015833b065a072404880350b4a0ab4326800903b6037441b80db105a33ec0eb874b07d2210c26e86750216023c00d811b01da1104330865d03a6086c41c813b0fe21e5c3be85131a6619146eb410b88ea0982048c05d0b2201841568cc70012076c06e883701b6024467d81d70b860fa426e8843021603d4206833b0845042e33a835706f604ec3f8877d15ba20d2048c05d0012076c06e81a080c300240ed805d038a193c4bf810b0562018421e81ad19a623dc00481db0c9e141406d8b17021a01740e28061035a06941c284411cf6287c4bf843d19a60f8c085859901ba07240eb84dd0256103408d803480c300240ed8b17021a042c158805d01b6193c282862912fe03740e484710036018467d81d70e96329c56a88430cc206bc08e40618012076c58b810b012201846ee409188ce00240ed805d01ba20dc06d8b17021a07140328091022e1ac442180db105a08440e3410b8012076c327850501b62c5c022805d038a00340158a9512fe2b540e48087006a18a42cc80dd021a1104222847107c6006c1c2840d09ba1ab435b8661047206bc01940dd8392071404d86f3006a100c6178c29055a2c5a02ec00903b6017406e80f1962e011415b40dd80ba00243268cc70b460c9421e84751a1e2f341f0405d888211142388207048d002606d800905520aac0888b1704ea01144bf805d088211142388246801309d400440319062261440940098012036c0188b170a160a9c06e830500ba168c19483c71792385427140dd80622c5c14e814301e22a8442180db01ba368a078c10b024e11d409440dd81e206da018c0310286036c5508843021a06da018ccc71caa00c42cc82b5028636941ef8432806300240188aa1034100c606e8e55198e036c018814302b600d408a898b143e236c6d1829f0b3d056e10a80e311d6167a0a1c0090341037672a85050012036c02e82fb19e233ec0d0405d8292319a004c2750026036c018848f09260f2c72a810d0a0a09d402e809b0026036c06e81a508ce0024141832e81b705fc06d410d88ea085a073c0d70219036e583884101ce29a406d80d102b620da06dc0d1049633ec6db847102ba06b416485c5038a07dc06d823a81cf092c48480d1160e210441b80e71b6e056a073c143160e2104073896511760582073c50d01cd050e12581430c9d016e1258b1704ea016a16dc40d006903460688b5c85a310f4179844482b72a844218cfb09020f4c0ad8b49176620c433a883b0d2e1fc42e88834853733ec41e415b84962c5c219827502b5072e0e5844080f32f7c03c42698572369418b83cf02461b92128c5db1ac1078e2da84ff0b3a297c2cd8d5503c5093e2868d1480f32d34372403b8106092c5c0846306fa37945bc8279155e029c1348087120900064b882410076000403c424385ba253c65c8296826b16a42d58123049e059c14d81350d85034e1eb8336815b17f428688ef015a051419580d2835b0b440d64221809e0a220e5c261009d06fe0e481c5039600d41de83c705f1068e279839f044103f64e5824304b5039e128871e8127039c2ac84fd0b9e06fc04989ec81cf156427e85cf0b6a0d24073858b01f9024e0498a1f1a4d03f60df85590692274c1b880fd0346153207ec3490ab213f42e780fd01ce0fe41f241bf8ab213f41a489d316f604f450e40938a06024a0d6c43d08820d140df40ab813606b4663818d056e30bc348405d8e9602ac663805c85b3193c358859d054e16742cd89fd028a32841a1804b08c50b062798993075a05d20ffc50503fd062e359818a815702ac34181ac817f02fc2ce42bd976e110421e804f00be0d2c28181e884cb15dc68b423382e60b7c12d40f9861e03e418b41b3800a09920b4c01304c905663028b42819b004c44e82bd093622ca050c16902120b02004c009198e15ec33286bd04aa2fc413a80a11a1200c418280351b3e08cc0e480cd0af6365c49d81b30c720e741d38e7d088503360ac80e307ce2e8c22e40a18142110202ac34b06860d2400980cd09fe193c02a807480471f6401141d38612166c0e981b884df1adc13782d905b50a16076812a847b0e8459c421389fa16ec4c788c5050a1f0205fc213017d01061bb86b717920dd411e86a3008200621d2c6b712bd060e0c18a950a161434027418388660e940c1814887e7224c1f7c4b9095e0e0e4218291802620da055cda30192308c14880aa80ab0154698838283e7169c115874e83d7)))) (q (q (ReplayFast.packedGroup 6 0x4600d882d000a20d41c48043107a002441782d7000e35140db8e8d145a08f449587f10fde1fcc3fa807310621df438b87bb0f2210641b68c0917c213bc41d80d71066125c0d884a1026a0132003c067002620dc0ca80050036062c41d8013106e065400d852f0012010c3598028800b001c002852f0431001600381b3000a019c0098837060225da002c009105e006c4168d45000a001c0cb88430022210419a8043107a20cc0bd88390cee20c43fd806f094a128425e84bf04f629b403e40118a32001e0028449003620b402180110a5e010400a80070d7a015200ac009105e006c4168011000a112429780410071004641d801108ce006c4998557002a20dc24d8841057a083200ac0050086004c0c286bc8023010c41d8011000e159442081bb02ad004641c8043107a006c4168009105e0044409801d108200543e182b9072a2a5200ac01b105a002441787510e9a1ce44a38014803b006c4168009105e0b5c339834d03e500560c9822310850016021801b002a0074013800500460024009883709362104014c96d1969009e0fe80048047009c3b8401d802a0014009883709362104359875f04ee004c41b801b105a0024417867902d2204c5a2839b067100560028013106e1a3c1a88194800b00244178039000a010c2bd8156800b008c002801d027e005441c402380360024417882d108619dc0be8d450a0a0a2a00ec043001220f400d8843105e19dc0be8d45000a20dc259883b1066176427984270d41006e00e84370136006c00e8437004605945ad40238036008c41b850505fe209c1be888d01122552011c497003b20cc00e883b0036119c28288ef18320df4167826d08bd007600d883308ce008c420801d04fa06ec102401d804614bc00e80091082010c0dd8cc8803b010c00d8467001220bc0f6801d003200a402c80388047006c003806700ba006e00d88330046004c5ad4023871220d400d8833001220bc421867705ba0a5c01c81b10fe20d5c3be8ba900ca026c13e8565064d006e02180231b6e006c0228835107a0e244188419008e210c5d985d10619011e021883d083220d41c48013106e052c24d814f1082049435989b90ff50116011883b003736dc06b801b04fa010c2b2808d01cd008e0118b6303fa019a017c0b7010d008e0048d51106a1fec0928043107a204c011883b07de004c41b8061029612745f88839168a00bc3a887550e4e1df4512879109820efc083844f17a60d94034882116fa3242017c22b001220bc4f782b9057e3164420402380ce004c41b802306021dc2011c0230aae004c004802f11de02b402483b70cba1bfa011c0130012141401785fd11de02b42a48023076d010e021855d008a1adc0ff4045801220bc01c8cfb1082128c41980430aba011407382131999011602180d71086002402381b6808700244178cfb108219cc04f8045108602ac132806d105a35140db80431a7501b6421800910820d34417867304aa36dc233838910761fec418883502320b744d883610fde126c324843102721f8438b806d0952075414a84a7043902ae0338045813e00244178013106e36d435b804508ce11d40308ccd105a01042168396808b2a242bb8044813f33ec170409b800a2d6a047c1230311021e24c80fe80fb049423b81b5140501be09289b30fe21fd43fb87390f221b6c62a84ef17a611dc50184130369019e0048d5080c3004c41b806107e6208c43a880900de019c457406f8a2203344524061906a0184009883709360a6c420406799f60652030c013106e065400988370d6620c430684af085a324c20c877f029e1eec09286850b4a2caa02cc449008220b4009883700c20c0402c40618026017409f4059808a016202ec6b3072501665c282670b01011667d8841001206ec6a8404184ae20d40208045034a001c68d818280ab256c2338441086608c40d240458012119c02284ff0226015432784430a5604f42cb8410808b119c020858106fe25740c18282808300244db86b70bde09bc0f186ad08ce2d0c10a82470879009e03e80408013034413a8061021a023c0228e55088211c400d8027031a01740438149169211141968837108619d40048cc70b2a0abc06d85051b3e0eac2eb882d1b2e1b843a586610cba0164037866d0fe2019c41e876b103a298c40c4061811e2c5c28582ad00c216841928b27011e2c5c156850b00c2168419282d080c3023c0308445087a03a417940618676018446d8275004e01740d0809b06f23932030c05d0b16169404780270bae036c4168c2300c2030441b84750292367c4218b490cea1a5c3f987bb037a27ec41e408f84ea017400480db01ea2c5c047858d0b160acc0fa88eb013e0cfc1a1802b0baa057c07789130be6188c31286210882063c333828109c1027e222843d01de0bca047c00900ba03d458b808f0156111419f809f005502ae004805d01ea023c6878475015607144b0802a8157142c2d083250879023e0048275011e03bc055868b0341023e004805d01ea023c1928444811f002402e80f50a1609d42d080dd106e2c5c150868b0329009e02e800901b609d40478027001a03d2013c467087a009c19d834306463214113408f811e09d402e800901da00ac54a80b101e203d66638a371ca903c6076802b067e10ca058c045162e142c1e080b081db) (q (ReplayFast.packedGroup 6 0x54028806500460a4433c882f001e20e402086550f9226b446e87d111fe20ec105899502c6009c2578037150620b2011c291090a20c41488679105e004c41e800f1072010432a87d50db61f4c3c887c9135a1f2c3ca8b451076008c0838365092e019c07b81011345019e2ee85db07761bc43ae80d31a6616ac307807880470c1c011829080a320c414880150cf220bc02086550f9226b41838c870045011614880410caa1f2400a8679105e23743588dc71869009e1488679105e20c41838023906a125c0288832802f004c41e80410caa1f443dd830710760a4412883670b4a20d46b18a591b4d0056009883d001e20e402086550fa61e443e488dd0fa223fc3b687bb0f960c1c41d8b4505221d1c1818427085a10d44198835004600541ab801b00ce011441883c508ca116c5a184db02b201a412885db082616941058a851cea058c4098027035a20b411782d5002d01a60348368808b10b441a8019008a14d4092825f0ff6020c41640698ec61d94363816f0da1019e148842d106a0c1c2138833002620f402086550fa61e443ea811f096a011405c8831105e014652c846500d10056148842d106a0c1c2138833086a004c41e800f1072010432a87d30f221f4447f876d0f761f2c3ca87d510762d144ca83ad0bb601444188a5908ca005403384b5017220bc034c2751b4a22ec0d64067802620f441d8041001e20e432a87d111fe26542ed85d713260c1c4688b7d058220b40968026802b26542ed8993023e048c4688b7d0de200541604051808a080c08f81231962012e378803f82ce27e2013c291078a29642328d5f035a1ac42e28b4312a2070406d850b0b39008e148800f168a0104009883d107219543e58747085a20d42138833086a20ec18187d30f221f4447f806500360d5c4ca8993075a176c0b18023007e20b40138831008b120c4d0403f84b2005a011c11f024a2344382401b88c61cb44e784ad106228143fd40178caa1f2c3a3843506061f5436d87c911ba1e5412d81710d86005c490849d02cd005e12d81710212008a007c013008220f441d8291001e20c420c865b0fa21f243e987bb0eda26b43c88c93106a005c00c85d7007e006c25684ef092e049441984690ff5006e27f859d0b360b6435880451c76006c4fe40198832185c30e801906be00c425a83db093a32c200cc4190c3a08946e98a8507220e341ec872b00a1005e020883d001e20c432d87d30f221f443b687bb08320a4400c819100960e441c680171ba618741ec872b044a01464d084b50962127437340178522003c01f84ff0bae074400b404b8522003c418883b008220f432d87c9135a324c41a87d30f221f443dd835706be012c01f80168097106430e8031095a116a018c41909de1264047401780320a4400788311076010432d87c9135a324c41a85d709fe117c00b852b02aa193c02580911ac50066148800f106220ec020883d0cb61f244d68c93106a1f443b687bb0832204c08580310f6e0cb42eb85a5071a13fc1ab80179192166c1ef80750c9d003e020883d10760a4407f800f00ce005c409822b003220d432d87d10f921f543dd86d7135a1b6c0ce819f020e321c0b58535150a284c0ef80bb093a040459e401981fe010441e8067002e0064409800f10760d1c0b1816d105a020c013845e802f003c14880f10082005c2b987fb024a196c3e487d3135a1c343c8809d00a201a41998d6280d320d41c4810706a613ba033c0ff001e0104034865b002e1f4c3fd870d024a027402881111a4e019a07fc291008203c407f865b00d215cc08687d30f221f244d688350712041c24b835710660ec42398113881e279c3fd4069808220f432d87d50db61f4c3c887c9135a1f4436b883b0522204c1158111106a0e240838c8709820d946b184730ff604944ba89ef077e127403484ef17a60aec5be849b03360b1a088c291021b11946b1403f893600fa085c813107a2a1c54285a50bae13fc2ce83550f022e2402c40ff85222eec6b140f18692358a03dc07b006903b632b804081d318641ea861c81cf02b406740dd8f720a3a00fc01f028100461278010810f09c404340db89020f3206bc48109b903462498836819f122c41b40cd891e20da064c18d106d031e1da88368183032441b40b7819e20da058c4d3106d02b61e488368157133c41b40a9879620da04fc3c3106d026e27980c68087194c021408d8ada051a044c6750701021e057827e80fb125441b4005800a0882039c00505f901be002828880db001435f4067800a11ea030c005116d017600286ba80b300143604055800a21e2024c00508f9011e0028896808b001423f4043800a2222020c005107d00a60028586804f0dcc1b78d5f07b9008e3a3830311e210d436187188027004c41b849b12c6210200ec35506b5006e47d824f039200d45a183c7080222a4231401582ce272a008c59d037e166a003c007106e19c442040098c862382003c013108219bc4214005803620b400288350712002441782d7000e351400a8011107200744218119036e28b43f88d1b1256058c3be883306422fcc0f7883a803b001441a80070012006c6a280130152346c4fb821f10650056004882f0cf219dc1c14011800a20d400d882d001220bc16b80071a8a00444218013106e02a44958831092e20cc06b80471075) (ReplayFast.packedGroup 6 0xcec23284410d362c8c16a80d505d600945eb84591bde001202dc00b00aa11942208019019a320c0988bcc80ab195c3e4894700320e2408c402591de1f0405480668033210c020800b00aa119400c802480ab013c00580d700aa1d2c0368019004a16dc3458da505960d1420e812b01221112001c003063a02f202ac6570f92251c040401988e600642208da500be01d2027c74b00da16dc345804d1b49002e421800b008101264a7823680170124005801b8966013a005c0410092002c00d84ad009f196c3e489470231012642180410e9601b42db80490cea002c0278469096625f42eb824f0395013e3a5806d0b6e012433a800b0cae1f243e989470f22013c34d869705aa175c3458da500c2331c02a805b04f209cc03781a9034e044c31c40558cae1f244a3867502a61a6a027c4b30093002c00d80b1003a1d2c0e4806d00ee16dc04f8da68037020c06680cf08d22f340e1400b90860104005867500aa026a005c0550016269c2db868b154e025c1668a9703ce07c40478445087a006c02480a9014a029c027850d11d2189c0dc8d5080ab002c2db868b1b4a0b2c020804d01ae195c3e489ad00aa21f444d8079192610b445a85ed07a603141278061046a0804027844480ab195c3e48947009a19d44ab8d0305aa175c0ed8061198e01542208445009208041f18247018a072415283851bba103403d405583b6013c02a40618a160f042cd405580920a145e68d0f110210f408d820107c6091c06281c9070a0b6a026c09f01a2011e03180b71b3d002e04e806d10861a243428aa703ea169446d80d9012e03bc0758675088a08041a78cd307d2002c191807f00aa0184023882f05ba0a5c14387f30fea1eec3c88499009901fe4218657129225f43e4817d0bae251c123807f17a2073204ec06d0e95026e41a8c97105d025e07780eb088a080406840918d160b2c6d28bcd0876220406183f5077a00d417a811a811f080466985a081071bfc067408182a60e62012c441179a009407782c91a4206b2012cda3020a00940d640758d1201d43454079895e12cc44d40779b3e366203ac5cd00d901a6015844101de1a2a033c33b0745018e060805911c6032202cc0a90a16166a028c2ef0bca05cc031404b8bc207aa022c59b013e00aa01fc0c101a100de06480cc800b1f040028d5280630d04222402f8a062a6a013c50106861492011c3af12e2233200ec0b1015600d200dc0cf1cd2034200cc47312f5005e091811f0dcd0056007852f00820a4400a80191062005c41c801b0abe159c32a883d10261f2c3e887c90fa61f5411587950f761b5c4d687910db6126c4208023003a20d42168c87020e0d5c28285fd18fe058c648802700060c6427a8bf70e8e144c33c85a5105e004405f82570f820bdc15882b904d203e44f78076804f041c216802717be2a1c5428167062604ba013c1070826105c1b58763093a1b2200ec00f003220c400d80410caa1f2446e8567002a0ddc0c3882d006611b4178801d1399008e00780191062006c02086550f9223742b38015095a0e241bb8187105a00cc23682f108c20076032808104be372c4e2401b801e006441882910a0a17f45a080ed0a9220d43e4835719b5005e00780191062005c14840198082003c29782910d1e004c41e801900b2006c25684b509622b3c01185a5001e14142fe801d0c9d008e32d87d10f76151c4fd82250bd500762ce868b1ada312200dc01300320164020883d0cb61f4c3c8800f0bfa141429782911342125c09288330ff6006c41a8bff0c9e11a41d9843d0b3a23240a2804e8037196c3e987911342047c20c8bdf052212643ea86db0f9226b43e887bb0d1e041c1ae804d012e17ac1048ce280330104009883d0cb61f4c3c887c9135a1f443dd800f0bfa14141488977149e20d41c4801d17c2041c24c85a50099005e0498d62802b08fc477800f80820a4441d800f1072004c41e86550f961f443a187bb11fe005432180191062006c12885db096216a42d5820b132a04dc00b83f106c600bc417401b802a004c41e800f1072010432a87d50db61f443dd87cb0f2a0c1c33e8b450522006c0138a090a26187c1e884ed062a0c5c4f58022804f006c009883d001e20e402086550fa21eec41d85a90b56009c09186c9023e0eec276861c804f004c41e800f107216ac2d48015008219543ea86db060e19f41488315062e008e146849d058d006e00a8013107a003c41c80410caa1f4447f87cb0f2a20ec5a2829104520894115801b0b52184430a808f0416265409b80230dea05d438e824511a20c6c04d4023808219543e98791052212d4277401b845608a402086550f961e54504851302660f5c24e8c1680330054009883d001e20e402086550faa1b6c3e987910fa21db43dd883b168a0a4400c85d70bb6177400d84ad096a1ac41dd86f105aa1c6c0508023045618440a88a088047037c01f401b883226840188bdf023e012a00ac013107a003c41c80410caa1f4c3c887c9135a23743e8876d0f7620ec14880150cf220bc0118019192610642eb85db106a006c032805b008a20b4256830b00622f7c01f401b802620f40078839008219543e489ad052220ec0118c93106a125c41987d10eda1eec3e98791003217742ed801500360d5c1018485083226840188bdf023e27e42d586e68047))) (q (q (ReplayFast.packedGroup 6 0x1452008c0150005002e31a8d550b35000e0008007108220e44218021105a007c0c8800b0b4e19543e587c90fc2251c340801d05c626cc1a68699095a14142eb80cf019a000c04f80a90182032400888e70055007600385a70caa1f2c3f0868101ca1f244a38cf90fa21eec045849f004a001c24f86550f92251c67c88dd0fa21eec3e587430b4e07740ec8a090c32191432384f50206007437a875917561c841dc826b04b6097c34a8b5e803f00040038021105a210c41c8841102619543e887c90f76251c00585a7150e139c4d9400b8002001c41c86550f92251c3e587e10f2a00844168843108220f400f8153058626cc34c897101c212b42eb80270d020d3406680c100522d343648023071207e4005402989e22b940084027800e23744a3852f0b5e1b943d585e703f231140018d44804300040038839108200842d386550f961f8434083d30699009604486c90039008641e82a307a6354200fc0010329007600388cd00960fb4387401b800e068a00cc8330002302a00bc0c115ca011a003c001000d002e00e8002800b02a403e400381ce033405b8034800300540028d630006000400b897f001613fc2db87c100b202a42f985a1007a31245d28627125d005e0208005000616dc000804f105e00e42b6802f049213fc292833d0332023406380cd095a210c4a78b4a8003010442180030002002c00b82dd105d005e00180010016183400b86570f921f544a386db105e19dc01c829705da032c4b881910041005e0018001107616dc2f68054801716dc023804d0186092c6d282b1056a0bd40e28035005602b401f40019086000c30680050036007c0be80010a7e351432b87c911ba251c3e586dd075e25c4005801700321d1c416842904b5007e0a9801f0c86006c41d882d000616dc02386570faa1b6c3e488dd128e18344788233004a1a7c2eb8059049e331c01b804d1b4a0ac407185c8804b12f425f8021805a1ccc2748026803f000c32b87c9128e054c2db86990d36175c2568059049e00da00dc6570f9223744a380030c1a14bc00d817d0a7e351436e83af039e2b84416401b800616dc2f685050b36027c02c80471936093c6638da5056225cc01b401989e614c4169884e802f211443086570f921f5402889470db6008c0508b5880172144431865704820a4c3e484bf128e237401840019092221402182e30f961f243ea894711ba1b6c42e8e8f0cee2c8429189c301960bb41fb80010de20494398802680130e244d9882c800701040368b6b107219f400288430006002441e88330caa1f244a387d10f761b545568019097e12f432a87d10f761f244a38c3f0f961e543ea86db11fe20ec5a2820b003e0094381400990862ecc001c06d16d6253c41c80090006018441e8843000a194c3e886d50f762ab400b800b00331a7c18684a505ce0b94209873c801712fc25e84ad0ca61f443dd8aad0faa1b6c3e9870d0f961e5400582e5119a3a2401d87fb173a01cc032809900a6015c3738bab0f3201aa005c4bf097a002a00bc0171b0220b200bc6530fa21eec5568153097e12f432987d50db61f443dd800b894a005a004c00300c220f441c88430ca61b5400586530fa21eec004401799621f32005c4bd08260c32004c3890d3e129417382e50035000e030883d00da210c0028009000620e432987d30f22019c32987d10dae1b542f085df0bae141400584a5002e0b9c378804500420ba4418814d00523264409400b8ca61f5436d84bf0d2a012c5ac822909d602d2001c5050bae194c3e489ad0a5e00cc4488df7115a0a5c1ab88610032083c125838b0006002c16580c1007e38c434640338ca61f4c3c885e10bbe0e2401985ab00b500ce32987d30f221f2c1c484a50f9226b43ca86d50bc2177c00b82e70d261bc436880450eca20d4010842517e603740248ab6802f194c3ea86db0fa61e443e587950bc2177c34d824d1af6042400b4009907a195c3e587d10f921f4c3ea80630f7623743c886db1072210c004882c802f005c4d140098bc2177c17180090b5616a430880170629002617187950bae141429780fd00be00cc4d9800902c600a441840338bae12b4418837713c6116c236803280c720f403088390fa61e44421806300cf16ac307829916b2012a031c843105a1f2c3ca87d50db61f2446e85e10bbe0b8c07e83891366129431f86431af6144c12e81091862011403886f080c30014419405f8bc2177c20c87b713f20a64114804b005a1c6c3918afd02ee310202dc5a90c1e005c277405580b20bfa024c31f11e901162528b52806331140e74003884e19d432b84c3147a1f2c3e480950e86251c1d481e50d360784001402986ee2bc2013c315045a0c42012c2e5044a11e406f80e9058d000e368800306b1006e37881670165006645289bd15e20604014400b91b60112002c041002a210c00d882f0092006c002800b0b8e006434582b9004a0d24018838e804b210c41782dd0cb630ec3e487fb128e04642568389019a033c2348bff1906043c65084608037001402788430cb61f244a389c908710066002800b0b8e21cc4218da7105e0b7465185550b8e009c5f1887309fa024c34581e903e203ac03481210bda033422a8ba70a99002e002806d16d5001600a88430082006400d80190a7e016c00580550032253c00e84ad1806) (ReplayFast.packedGroup 3 0x20f2004c011108629a40064005804a233425386c88003004c00c80411086002c01c8009105e195c3e489470002078c2eb801f003a12b425982d5002e001407a400b801200040058843003620d457585d703c5002e00080090ada210c005800d803620bc1a68242801705e4602834b0686331c2b684ff0b6a002c046802f1b3e003450f8084801300440204007800e0022013c00703c100960038c4a8047001c07d4021800e252a00fc0070d2d007600386988003000402e401b80022102008c839002a004441d88430002001c32a87c9128e1f4447f87cb0fc21e542798841003a0ebc254801a803b001c2d8868103ba)) (q (ReplayFast.packedGroup 2 0x210c051800c800f005442186550f92251c00480030016001c00a8843001202bc2eb80a31d11002e0048001002a000c41e88430caa1f244a380270faa1b6c00d800b02a62c0407083310bae09c40438ba101e60012005c0151086002405781ab015e231455481fa8013003c02088430012000441d81530042) (ReplayFast.packedGroup 1 0x41000220f400388130456005442186550f92251c01387d50db6006c001815301c20cc418a80230009000e00480150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312686 : (runProg 6 (evenMask 217) (s2312686,get4 s2312686 0) p2312686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h32 h44 h46 h48 h52 h58 h59 h64 h90 h105 h117 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2312686 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4020,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1120 7),(R u71 Z1997 71),(R u117 Z2845 117)⟩,⟨⟨Z507,Z4114,Z507,Z507⟩,Z1421,Z2276,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u7 Z703 7),(R Z1581 u96 96),(R u121 Z2522 121),Z3422⟩,⟨Z933,(R Z1794 u67 67),Z2696,Z3722⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4041,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1163,(R (R Z2061 u72 72) u112 112),Z2886⟩,⟨⟨Z561,Z4138,Z561,Z561⟩,Z1459,(R u48 (R u46 Z2340 46) 48),(R Z3237 u59 59)⟩,⟨(R u32 Z751 32),Z1661,Z2579,Z3501⟩,⟨Z979,Z1834,(R (R u117 Z2751 117) u125 125),Z3789⟩⟩,⟨⟨⟨Z391,(R (R Z4061 u26 26) u90 90),Z391,Z391⟩,(R u57 Z1229 57),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z609,Z4167,Z609,Z609⟩,Z1490,Z2393,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u65 Z832 65),Z1725,Z2623,Z3589⟩,⟨(R u117 Z1034 117),(R u117 Z1884 117),(R u117 Z2786 117),Z3835⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4083,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R (R Z1347 u28 28) u59 59),(R Z2221 u123 123),Z3097⟩,⟨(R u46 (R u6 Z648 6) 46),(R u32 Z1540 32),(R Z2431 u112 112),Z3352⟩,⟨(R (R Z897 u66 66) u90 90),Z1754,Z2680,Z3642⟩,⟨(R u6 Z1077 6),(R u70 Z1941 70),Z2815,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4026,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),(R u71 Z2003 71),Z2850⟩,⟨⟨Z519,Z4120,Z519,Z519⟩,(R (R Z1427 u90 90) u96 96),Z2317,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z714 71),(R Z1585 u96 96),(R u121 Z2529 121),Z3434⟩,⟨Z942,(R Z1798 u67 67),(R u117 Z2727 117),Z3758⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4046,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1178 32),(R u57 Z2072 57),Z2891⟩,⟨⟨Z574,Z4150,Z574,Z574⟩,Z1466,(R u48 (R u46 Z2345 46) 48),Z3257⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u65 Z1679 65),(R Z2591 u122 122),Z3512⟩,⟨Z986,Z1839,Z2765,Z3817⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4066,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1235 57),Z2170,(R u57 Z2928 57)⟩,⟨Z616,Z1516,Z2398,Z3320⟩,⟨Z840,Z1733,(R Z2641 u123 123),Z3602⟩,⟨(R u117 Z1045 117),(R u117 Z1892 117),Z2791,Z3858⟩⟩,⟨⟨⟨Z478,Z4088,Z478,Z478⟩,Z1356,Z2253,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u70 Z664 70),Z1547,(R u48 (R u46 Z2439 46) 48),Z3375⟩,⟨Z903,(R Z1768 u3 3),Z2684,Z3653⟩,⟨(R u70 Z1093 70),(R Z1952 u110 110),(R Z2830 u53 53),Z3879⟩⟩⟩,⟨⟨⟨⟨Z161,Z4031,Z161,Z161⟩,(R u71 Z1146 71),(R u48 Z2016 48),Z2863⟩,⟨⟨(R Z525 u67 67),Z4125,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1449,(R (R Z2326 u110 110) u125 125),Z3225⟩,⟨(R u71 Z726 71),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2560,Z3441⟩,⟨Z951,(R (R Z1824 u44 44) u52 52),(R u117 Z2736 117),Z3762⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4051 u26 26) u90 90),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1193,(R u57 Z2080 57),Z2902⟩,⟨⟨Z579,Z4155,Z579,Z579⟩,(R Z1477 u125 125),(R u48 Z2384 48),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u1 Z798 1),Z1705,Z2607,Z3545⟩,⟨Z999,Z1848,Z2771,Z3824⟩⟩,⟨⟨⟨Z421,Z4071,Z421,Z421⟩,(R u121 Z1260 121),(R (R Z2194 u44 44) u59 59),Z3052⟩,⟨Z625,(R (R Z1530 u90 90) u96 96),Z2420,Z3328⟩,⟨(R (R Z866 u2 2) u26 26),(R Z1743 u66 66),(R Z2645 u123 123),Z3616⟩,⟨(R u6 Z1060 6),(R u6 Z1918 6),Z2796,Z3862⟩⟩,⟨⟨⟨Z486,Z4104,Z486,Z486⟩,(R Z1370 u123 123),Z2263,(R u57 Z3111 57)⟩,⟨(R Z682 u110 110),Z1553,Z2488,Z3382⟩,⟨Z913,Z1775,Z2688,Z3663⟩,⟨(R u70 Z1100 70),(R u7 Z1971 7),(R u117 Z2835 117),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4036,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1153 71),(R u48 Z2028 48),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4130,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1453,(R u48 (R u46 Z2331 46) 48),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z732 71),Z1640,(R (R Z2567 u52 52) u58 58),Z3488⟩,⟨Z963,Z1829,(R u117 Z2745 117),Z3783⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4056 u26 26) u90 90),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1213 u72 72) u96 96),(R (R Z2141 u44 44) u58 58),Z2908⟩,⟨⟨Z596,Z4163,Z596,Z596⟩,Z1481,(R u48 Z2388 48),Z3301⟩,⟨(R u65 Z821 65),(R Z1716 u2 2),(R (R Z2616 u52 52) u59 59),Z3575⟩,⟨Z1003,(R (R Z1875 u5 5) u53 53),(R u117 Z2782 117),Z3828⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z4076,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,Z1339,Z2214,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨Z633,(R u32 Z1536 32),Z2425,Z3337⟩,⟨Z884,Z1748,Z2676,Z3620⟩,⟨(R u6 Z1071 6),(R u6 Z1924 6),Z2811,Z3867⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4110,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1374 u123 123),(R Z2270 u112 112),(R u57 Z3124 57)⟩,⟨(R u7 Z694 7),Z1575,(R u57 Z2502 57),Z3388⟩,⟨Z926,Z1783,Z2692,Z3716⟩,⟨Z1110,(R u71 Z1988 71),Z2840,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1126 7),(R u71 Z1999 71),(R u117 Z2846 117)⟩,⟨⟨Z510,Z4116,Z510,Z510⟩,(R (R Z1422 u90 90) u96 96),(R u46 Z2277 46),Z3199⟩,⟨(R u7 Z704 7),(R Z1582 u96 96),(R u121 Z2523 121),Z3425⟩,⟨Z935,(R Z1795 u67 67),Z2697,Z3724⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4042,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u32 Z1168 32),(R (R Z2063 u72 72) u112 112),Z2887⟩,⟨⟨Z567,Z4139,Z567,Z567⟩,Z1460,(R u48 (R u46 Z2341 46) 48),Z3245⟩,⟨(R u48 (R u32 Z755 32) 48),(R u65 Z1670 65),Z2583,Z3505⟩,⟨Z980,Z1836,(R (R u117 Z2752 117) u125 125),Z3791⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4062 u26 26) u90 90),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1231 57),(R (R Z2167 u105 105) u122 122),(R u57 Z2925 57)⟩,⟨Z610,(R u32 Z1496 32),Z2394,Z3317⟩,⟨(R u65 Z834 65),Z1727,Z2626,Z3591⟩,⟨(R u117 Z1037 117),(R u117 Z1886 117),(R u117 Z2787 117),Z3837⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4084,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,Z1349,(R (R Z2222 u105 105) u123 123),Z3098⟩,⟨(R u46 (R u6 Z651 6) 46),(R u32 Z1541 32),(R Z2432 u112 112),Z3353⟩,⟨Z898,Z1758,Z2681,Z3644⟩,⟨(R u70 Z1086 70),(R u70 Z1944 70),Z2823,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4028,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),(R u71 Z2004 71),Z2857⟩,⟨⟨(R Z521 u67 67),Z4121,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1428,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z720 71),(R u32 Z1589 32),(R u121 (R u117 Z2531 117) 121),Z3436⟩,⟨(R Z945 u67 67),Z1799,(R u117 Z2729 117),Z3759⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4047,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u32 Z1181 32),(R u57 Z2074 57),Z2892⟩,⟨⟨Z575,Z4151,Z575,Z575⟩,Z1468,(R u46 Z2348 46),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1687 u105 105),(R Z2592 u122 122),Z3517⟩,⟨Z991,Z1840,Z2766,Z3818⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4067,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1255 121),Z2185,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z618,Z1517,Z2399,Z3321⟩,⟨Z845,Z1736,(R Z2642 u123 123),Z3613⟩,⟨(R u117 Z1048 117),(R u117 Z1895 117),Z2792,Z3859⟩⟩,⟨⟨⟨Z480,Z4089,Z480,Z480⟩,Z1360,Z2257,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z667 70),Z1549,(R u48 Z2444 48),Z3376⟩,⟨Z905,(R Z1769 u3 3),Z2685,Z3654⟩,⟨(R u70 Z1095 70),(R u7 Z1965 7),(R Z2832 u53 53),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z4032 u26 26) u90 90),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1148 71),(R u48 Z2019 48),Z2869⟩,⟨⟨(R Z526 u67 67),Z4126,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1450,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3226⟩,⟨(R u71 Z727 71),(R (R u32 Z1611 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3443⟩,⟨Z952,(R (R Z1825 u44 44) u52 52),(R u117 Z2738 117),Z3763⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4052 u26 26) u90 90),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1196,(R u57 Z2081 57),Z2903⟩,⟨⟨Z580,Z4156,Z580,Z580⟩,(R Z1478 u125 125),(R u48 Z2385 48),Z3291⟩,⟨(R u1 Z800 1),Z1707,Z2610,Z3550⟩,⟨Z1000,Z1849,(R Z2777 u53 53),Z3825⟩⟩,⟨⟨⟨Z425,Z4073,Z425,Z425⟩,(R u121 Z1261 121),(R (R Z2195 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z627 u69 69),(R (R Z1533 u90 90) u96 96),Z2421,Z3331⟩,⟨Z872,(R Z1744 u66 66),(R Z2646 u123 123),Z3617⟩,⟨(R u6 Z1065 6),(R u46 (R u6 Z1920 6) 46),Z2797,Z3863⟩⟩,⟨⟨⟨Z490,Z4106,Z490,Z490⟩,(R Z1371 u123 123),Z2264,(R u57 Z3112 57)⟩,⟨Z686,Z1571,(R u57 Z2490 57),Z3384⟩,⟨Z916,Z1777,Z2689,Z3696⟩,⟨(R u70 Z1102 70),(R u7 Z1976 7),(R u117 Z2836 117),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4037,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1155 71),(R Z2034 u8 8),(R Z2883 u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4131,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1454,(R u48 (R u46 Z2332 46) 48),(R (R Z3234 u59 59) u64 64)⟩,⟨Z735,(R u1 Z1644 1),Z2568,Z3489⟩,⟨(R (R Z973 u28 28) u52 52),Z1830,(R (R u117 Z2747 117) u125 125),Z3784⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4057 u26 26) u90 90),(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1214 u72 72) u96 96),Z2158,Z2909⟩,⟨⟨Z599,Z4164,Z599,Z599⟩,(R u32 Z1483 32),(R u48 Z2389 48),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u65 Z824 65),Z1721,(R (R Z2618 u52 52) u59 59),Z3577⟩,⟨Z1004,(R (R Z1876 u5 5) u53 53),(R u117 Z2783 117),Z3829⟩⟩,⟨⟨⟨Z451,Z4078,Z451,Z451⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2217 u105 105) u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u6 Z641 6),(R u32 Z1537 32),Z2427,Z3339⟩,⟨(R (R Z892 u66 66) u90 90),Z1749,Z2677,Z3629⟩,⟨(R u6 Z1073 6),(R u46 (R u6 Z1925 6) 46),Z2812,Z3868⟩⟩,⟨⟨⟨Z501,Z4111,Z501,Z501⟩,Z1409,(R Z2272 u112 112),(R Z3129 u53 53)⟩,⟨(R u7 Z695 7),Z1576,(R u57 Z2503 57),Z3390⟩,⟨Z928,Z1784,Z2693,Z3718⟩,⟨(R u7 Z1113 7),(R u71 Z1991 71),Z2841,(R (R Z4016 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4023,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),(R u71 Z2000 71),(R u117 Z2847 117)⟩,⟨⟨Z513,Z4117,Z513,Z513⟩,(R (R Z1423 u90 90) u96 96),(R u46 Z2279 46),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u7 Z706 7),(R Z1583 u96 96),(R u121 (R u117 Z2525 117) 121),Z3427⟩,⟨Z937,(R Z1796 u67 67),Z2698,Z3735⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4044,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1172 32),(R u57 Z2067 57),Z2889⟩,⟨⟨Z568,Z4147,Z568,Z568⟩,Z1462,(R u48 (R u46 Z2342 46) 48),Z3246⟩,⟨(R u48 (R u32 Z758 32) 48),(R u65 Z1673 65),(R Z2588 u122 122),Z3508⟩,⟨Z981,Z1837,Z2753,Z3792⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4063,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1232 57),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u57 Z2926 57)⟩,⟨Z612,(R u32 Z1497 32),Z2395,Z3318⟩,⟨(R u65 Z835 65),Z1730,Z2636,Z3593⟩,⟨(R u117 Z1039 117),Z1889,(R u117 Z2788 117),Z3841⟩⟩,⟨⟨⟨Z474,Z4086,Z474,Z474⟩,Z1350,Z2251,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u46 (R u6 Z653 6) 46),(R u32 Z1543 32),(R Z2433 u112 112),Z3372⟩,⟨Z900,Z1760,Z2682,Z3651⟩,⟨(R u70 Z1089 70),(R u70 Z1947 70),Z2824,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4029,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1142 71),Z2005,Z2859⟩,⟨⟨(R Z522 u67 67),Z4122,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1429,(R (R Z2324 u105 105) u110 110),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u71 Z721 71),(R u32 Z1595 32),(R u121 (R u117 Z2532 117) 121),Z3437⟩,⟨(R Z947 u67 67),(R (R Z1820 u44 44) u52 52),(R u117 Z2730 117),Z3760⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4048 u26 26) u90 90),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1186 u8 8),(R u57 Z2076 57),Z2896⟩,⟨⟨Z577,Z4152,Z577,Z577⟩,Z1471,Z2382,(R (R Z3259 u123 123) u125 125)⟩,⟨Z792,Z1693,(R Z2593 u122 122),Z3522⟩,⟨Z993,Z1841,Z2768,Z3820⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4068,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1257 121),(R (R Z2191 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨Z619,(R (R Z1528 u90 90) u96 96),Z2401,Z3324⟩,⟨Z849,(R Z1741 u66 66),Z2643,Z3614⟩,⟨(R Z1051 u69 69),(R Z1900 u69 69),Z2793,Z3860⟩⟩,⟨⟨⟨Z481,Z4102,Z481,Z481⟩,Z1362,Z2258,(R Z3103 u123 123)⟩,⟨(R u70 Z670 70),Z1550,(R u48 (R u46 Z2450 46) 48),Z3378⟩,⟨Z907,(R Z1772 u3 3),Z2686,Z3656⟩,⟨(R u70 Z1097 70),(R u7 Z1967 7),(R u117 Z2833 117),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4033,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1150 71),Z2023,Z2875⟩,⟨⟨Z527,Z4128,Z527,Z527⟩,Z1451,(R (R Z2328 u105 105) u125 125),Z3231⟩,⟨(R u71 Z729 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3446⟩,⟨Z954,Z1827,(R u117 Z2739 117),Z3776⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4053 u26 26) u90 90),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1202,(R u57 Z2083 57),Z2906⟩,⟨⟨Z586,Z4157,Z586,Z586⟩,(R Z1479 u125 125),(R u48 Z2386 48),Z3292⟩,⟨(R u1 Z804 1),Z1710,Z2613,Z3572⟩,⟨Z1001,Z1850,(R u117 Z2780 117),Z3826⟩⟩,⟨⟨⟨Z428,Z4074,Z428,Z428⟩,(R Z1263 u90 90),Z2201,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z628 u69 69),Z1534,Z2422,Z3333⟩,⟨Z875,(R Z1745 u66 66),Z2674,Z3618⟩,⟨(R u6 Z1067 6),(R u6 Z1921 6),Z2805,Z3864⟩⟩,⟨⟨⟨Z493,Z4107,Z493,Z493⟩,(R Z1372 u123 123),Z2265,(R u57 Z3117 57)⟩,⟨(R u7 Z688 7),Z1572,(R u57 Z2496 57),Z3385⟩,⟨(R Z919 u3 3),Z1778,Z2690,Z3708⟩,⟨(R u70 Z1103 70),(R u7 Z1977 7),Z2837,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4038,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1156 71),Z2049,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4134,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1455,(R u48 (R u46 Z2333 46) 48),(R Z3235 u64 64)⟩,⟨(R u32 Z745 32),(R u1 Z1653 1),Z2570,Z3491⟩,⟨(R (R Z976 u28 28) u52 52),Z1832,(R (R u117 Z2748 117) u125 125),Z3786⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4059 u26 26) u90 90),(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1215 u72 72) u96 96),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2910⟩,⟨⟨(R Z601 u5 5),Z4165,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1484 32),(R u48 Z2390 48),(R (R Z3314 u96 96) u112 112)⟩,⟨(R u65 Z826 65),Z1722,(R (R Z2619 u52 52) u59 59),Z3578⟩,⟨(R (R Z1027 u5 5) u53 53),(R u117 Z1881 117),(R u117 Z2784 117),Z3830⟩⟩,⟨⟨⟨Z454,Z4079,Z454,Z454⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2219 u105 105) u123 123),Z3095⟩,⟨(R u46 (R u6 Z642 6) 46),(R u32 Z1538 32),(R Z2429 u112 112),Z3341⟩,⟨(R (R Z895 u66 66) u90 90),Z1751,Z2678,Z3633⟩,⟨(R u6 Z1074 6),(R u70 Z1935 70),Z2813,Z3871⟩⟩,⟨⟨⟨Z504,Z4112,Z504,Z504⟩,Z1410,(R Z2274 u112 112),Z3158⟩,⟨(R u7 Z697 7),Z1578,(R u121 Z2516 121),Z3410⟩,⟨Z929,Z1786,Z2694,Z3719⟩,⟨(R u7 Z1116 7),(R u71 Z1993 71),(R u117 Z2843 117),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R u71 Z2002 71),Z2849⟩,⟨⟨Z516,Z4119,Z516,Z516⟩,(R (R Z1424 u90 90) u96 96),Z2302,(R (R Z3206 u122 122) u125 125)⟩,⟨Z709,(R Z1584 u96 96),(R u121 Z2528 121),Z3432⟩,⟨Z939,(R Z1797 u67 67),Z2699,Z3756⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4045,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1174 32),(R u57 Z2070 57),Z2890⟩,⟨⟨Z569,Z4149,Z569,Z569⟩,Z1465,(R u48 (R u46 Z2343 46) 48),Z3247⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u65 Z1676 65),(R Z2589 u122 122),Z3510⟩,⟨Z982,Z1838,Z2764,Z3816⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4065,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1234 57),(R (R Z2169 u110 110) u122 122),(R u57 Z2927 57)⟩,⟨Z613,(R Z1506 u26 26),Z2396,Z3319⟩,⟨(R u65 Z837 65),Z1731,Z2639,Z3596⟩,⟨(R u117 Z1043 117),(R u117 Z1890 117),Z2790,Z3854⟩⟩,⟨⟨⟨Z477,Z4087,Z477,Z477⟩,Z1351,Z2252,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z661 70),(R u32 Z1544 32),(R u48 (R u46 Z2437 46) 48),Z3373⟩,⟨Z902,Z1763,Z2683,Z3652⟩,⟨(R u70 Z1091 70),(R u70 Z1950 70),(R Z2829 u53 53),Z3877⟩⟩⟩,⟨⟨⟨⟨Z141,Z4030,Z141,Z141⟩,(R u71 Z1144 71),Z2011,Z2862⟩,⟨⟨(R Z524 u67 67),Z4123,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1440,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3211⟩,⟨(R u71 Z723 71),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2541,Z3439⟩,⟨(R Z950 u67 67),(R (R Z1823 u44 44) u52 52),(R u117 Z2732 117),Z3761⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4049 u26 26) u90 90),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1190,(R u57 Z2078 57),Z2900⟩,⟨⟨Z578,Z4154,Z578,Z578⟩,(R Z1476 u125 125),(R u48 Z2383 48),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u1 Z795 1),Z1701,Z2594,Z3524⟩,⟨Z998,Z1846,Z2770,Z3823⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4070,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u121 Z1258 121),(R (R Z2193 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z622,(R (R Z1529 u90 90) u96 96),Z2419,Z3327⟩,⟨Z858,(R Z1742 u66 66),(R Z2644 u123 123),Z3615⟩,⟨Z1057,Z1905,Z2794,Z3861⟩⟩,⟨⟨⟨Z484,Z4103,Z484,Z484⟩,Z1365,Z2259,(R u57 Z3106 57)⟩,⟨(R u70 Z676 70),Z1552,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3380⟩,⟨Z911,Z1774,Z2687,Z3660⟩,⟨(R u70 Z1099 70),(R u7 Z1968 7),(R u117 Z2834 117),Z3882⟩⟩⟩,⟨⟨⟨⟨Z187,Z4034,Z187,Z187⟩,(R u71 Z1152 71),(R u48 Z2025 48),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z529,Z4129,Z529,Z529⟩,Z1452,(R u48 (R u46 Z2330 46) 48),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u71 Z730 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3467⟩,⟨Z957,Z1828,(R u117 Z2742 117),Z3778⟩⟩,⟨⟨⟨Z368,(R (R Z4054 u26 26) u90 90),Z368,Z368⟩,(R (R Z1210 u72 72) u96 96),Z2117,Z2907⟩,⟨⟨Z590,Z4162,Z590,Z590⟩,(R Z1480 u125 125),(R u48 Z2387 48),Z3295⟩,⟨(R u1 Z806 1),(R Z1715 u2 2),(R (R Z2615 u52 52) u59 59),Z3574⟩,⟨Z1002,Z1851,(R u117 Z2781 117),Z3827⟩⟩,⟨⟨⟨Z434,Z4075,Z434,Z434⟩,Z1322,Z2203,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z631 u69 69),(R u32 Z1535 32),Z2424,Z3335⟩,⟨Z878,Z1746,Z2675,Z3619⟩,⟨(R u6 Z1069 6),(R u46 (R u6 Z1923 6) 46),Z2806,Z3866⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4109,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1373 u123 123),Z2269,(R u57 Z3118 57)⟩,⟨(R u7 Z691 7),Z1573,(R u57 Z2497 57),Z3386⟩,⟨(R Z921 u3 3),Z1780,Z2691,Z3710⟩,⟨Z1105,(R u7 Z1978 7),Z2839,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4039,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1158,(R (R Z2059 u72 72) u112 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z556,Z4136,Z556,Z556⟩,Z1456,(R u46 Z2337 46),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u48 (R u32 Z749 32) 48),(R u1 Z1656 1),Z2573,Z3495⟩,⟨(R (R Z977 u28 28) u52 52),Z1833,(R (R u117 Z2750 117) u125 125),Z3787⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4060 u26 26) u90 90),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1216,(R (R Z2165 u105 105) u110 110),(R u57 Z2923 57)⟩,⟨⟨(R Z602 u5 5),Z4166,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1485 32),(R u48 Z2392 48),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u65 Z830 65),Z1724,Z2621,Z3579⟩,⟨Z1032,Z1883,(R u117 Z2785 117),Z3833⟩⟩,⟨⟨⟨Z460,Z4080,Z460,Z460⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2220 u105 105) u123 123),Z3096⟩,⟨(R u6 Z647 6),(R u32 Z1539 32),(R Z2430 u112 112),Z3351⟩,⟨(R (R Z896 u66 66) u90 90),Z1752,Z2679,Z3641⟩,⟨(R u6 Z1076 6),(R u70 Z1938 70),Z2814,Z3873⟩⟩,⟨⟨⟨Z506,Z4113,Z506,Z506⟩,Z1411,(R Z2275 u112 112),(R u46 Z3178 46)⟩,⟨(R u7 Z700 7),Z1579,(R u121 (R u117 Z2519 117) 121),Z3413⟩,⟨Z931,Z1789,Z2695,Z3721⟩,⟨(R u7 Z1118 7),(R u71 Z1994 71),(R u117 Z2844 117),Z4018⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312686 ok2312686)
