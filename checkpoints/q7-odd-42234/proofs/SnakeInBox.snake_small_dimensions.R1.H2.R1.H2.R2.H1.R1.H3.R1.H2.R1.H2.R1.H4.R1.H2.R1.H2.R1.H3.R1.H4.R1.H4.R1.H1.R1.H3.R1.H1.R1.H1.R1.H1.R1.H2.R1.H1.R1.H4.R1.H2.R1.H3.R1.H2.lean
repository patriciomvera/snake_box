import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2454614 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (lf 8560118009301034123400) (lf 129207314784459) (lf 69826438324327)) (node (node (lf 1695879) (lf 17046683655) (lf 1695879) (lf 1695879)) (lf 11879702697) (lf 119311307415701) (lf 17181941948)) (node (node (lf 119309428007061) (lf 126457259802696) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860077) (lf 8523604059) (lf 3162395)) (node (lf 88521290514576) (lf 125908377215173) (lf 16040911015) (lf 3342673))) (node (node (node (lf 172037) (lf 12483338298) (lf 172037) (lf 172037)) (lf 1053937981860438178) (lf 15906480331) (lf 17114718415)) (node (node (lf 1812127763) (lf 15301640209) (lf 1812127763) (lf 1812127763)) (lf 12819161239) (lf 122060287959238) (lf 141304359002361)) (node (node (lf 120409073885339) (lf 128657222615126) (lf 120409073885339) (lf 120409073885339)) (lf 8523341871) (lf 122610245099679) (lf 3195179)) (node (lf 1400995) (lf 56630687883331) (lf 136904835899561) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 16644087928) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 14027448523) (lf 17248886993)) (node (node (lf 117108525670547) (lf 119856968712216) (lf 117108525670547) (lf 117108525670547)) (lf 16711622825) (lf 977398781112287384) (lf 3482023)) (node (node (lf 10537361557) (lf 136354877866086) (lf 10537361557) (lf 10537361557)) (lf 1441185969646010400) (lf 1876163) (lf 3309885)) (node (lf 96218610196643) (lf 44535120453701) (lf 15906726091) (lf 3391851))) (node (node (node (lf 1679505) (lf 14227767303) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 941365585509941392) (lf 25233924152)) (node (node (lf 10671546515) (lf 138549740404776) (lf 10671546515) (lf 10671546515)) (lf 11584834534455804051498) (lf 1024091) (lf 3293455)) (node (lf 12819112095) (lf 1663171) (lf 15638241477) (lf 3342661)) (node (lf 10920724719606218145800) (lf 8560262142083443769540) (lf 13429788191944442740780) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 1053955576194228418) (lf 69826438324271)) (node (node (lf 927837191354318982) (lf 11274616849) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 14295793812) (lf 210015244632158)) (node (node (lf 7969822190145161576584) (lf 139651399532616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685107373) (lf 6376054815) (lf 3522851)) (node (lf 2617548835) (lf 8412670170696942895236) (lf 15638257893) (lf 3473749))) (node (node (node (lf 1220741) (lf 14228168788) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 1062963875027697860) (lf 140203773452495)) (node (node (lf 10403094675) (lf 15704342545) (lf 10403094675) (lf 10403094675)) (lf 104465954029718) (lf 122060220711062) (lf 141304291885304)) (node (node (lf 120409073868947) (lf 125358956118106) (lf 120409073868947) (lf 120409073868947)) (lf 11732696719070832476190) (lf 140202699579551) (lf 3178801)) (node (lf 10773096719422698307588) (lf 118210990497987) (lf 15638012073) (lf 3375461))) (node (node (node (lf 6198790635083801870468) (lf 17046741118) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 14966972619) (lf 1153052362330144944)) (node (node (lf 14295441557) (lf 136349643374616) (lf 14295441557) (lf 14295441557)) (lf 16711622809) (lf 1794139) (lf 3227913)) (node (node (lf 12684861589) (lf 138554169589866) (lf 12684861589) (lf 12684861589)) (lf 1597507) (lf 1892515) (lf 3408193)) (node (lf 127005338443943) (lf 1477224663142154248) (lf 15772246187) (lf 3195245))) (node (node (node (lf 918828892453732484) (lf 14630469639) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 5704933395) (lf 136904835801273)) (node (node (lf 7895918115861830975622) (lf 117660227125306) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11584834533905444192282) (lf 8389353501) (lf 3227925)) (node (lf 14966579355) (lf 46734412161093) (lf 130307766132933) (lf 3342663)) (node (lf 92919941079177) (lf 8560262142083443769480) (lf 15906726061) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 1187845) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 5167996997) (lf 13503584176538449985582)) (node (node (lf 401425) (lf 13422362641) (lf 401425) (lf 401425)) (lf 12684927125) (lf 1540282755446358086) (lf 1720444884026638398)) (node (node (lf 50031738740763) (lf 126458065109076) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021021) (lf 69825364451415) (lf 3309861)) (node (lf 3422871587) (lf 43435608825923) (lf 15638257833) (lf 3473751))) (node (node (node (lf 73735) (lf 14630821978) (lf 73735) (lf 73735)) (lf 7315267629) (lf 6376005711) (lf 17248936173)) (node (node (lf 46730922074131) (lf 16912449553) (lf 46730922074131) (lf 46730922074131)) (lf 8120639529) (lf 136903762043081) (lf 3219847)) (node (node (lf 981886983818403986) (lf 138553095848026) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551866543) (lf 1144036915530023070) (lf 3195187)) (node (lf 11611218085) (lf 127008023060679) (lf 61030211084363) (lf 3506533))) (node (node (node (lf 368657) (lf 10200743943) (lf 368657) (lf 368657)) (lf 1433647) (lf 16040845519) (lf 1153051262549885104)) (node (node (lf 47830433718291) (lf 109962437656616) (lf 47830433718291) (lf 47830433718291)) (lf 34638710399019) (lf 122610245001371) (lf 3244301)) (node (node (lf 4228128799) (lf 139654889193596) (lf 4228128799) (lf 4228128799)) (lf 5033746499) (lf 1876069) (lf 3547567)) (node (lf 15503581351) (lf 128106595147973) (lf 59930565189709) (lf 3285391))) (node (node (node (lf 647199) (lf 15435874311) (lf 647199) (lf 647199)) (lf 16040452263) (lf 5839151123) (lf 136904768684216)) (node (node (lf 18143619751945) (lf 128655343566906) (lf 18143619751945) (lf 18143619751945)) (lf 104466222637226) (lf 1024077) (lf 3227927)) (node (lf 8191210140627843104918) (lf 97926090784102505085681668) (lf 1892455) (lf 3490121)) (node (lf 128105521160359) (lf 58829979639883) (lf 15906676941) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 10201636888) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 630853) (lf 16040943791)) (node (node (lf 1450129) (lf 14362001425) (lf 1450129) (lf 1450129)) (lf 12617810068) (lf 122610110881991) (lf 140754603065566)) (node (node (lf 87421711769747) (lf 139652204838996) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 69825364418639) (lf 3424553)) (node (lf 11476967587) (lf 56630151028807) (lf 16712016101) (lf 3178845))) (node (node (node (lf 1122439) (lf 15436128358) (lf 1122439) (lf 1122439)) (lf 90673421238059478307651620) (lf 7449731147) (lf 17248919785)) (node (node (lf 86321931657363) (lf 92369177608216) (lf 86321931657363) (lf 86321931657363)) (lf 1515689) (lf 119311307448473) (lf 3326211)) (node (node (lf 270365) (lf 136354743648356) (lf 270365) (lf 270365)) (lf 1144019321196232862) (lf 663585) (lf 3178809)) (node (lf 1368103) (lf 7896134315035445444742) (lf 1630363545496281130) (lf 3457383))) (node (node (node (lf 630829) (lf 12482723847) (lf 630829) (lf 630829)) (lf 7449485359) (lf 12396576851988690042896) (lf 3080313)) (node (node (lf 10268893331) (lf 125355600674856) (lf 10268893331) (lf 10268893331)) (lf 33539064422427) (lf 14698496154) (lf 3162383)) (node (lf 4228112407) (lf 13624713411) (lf 195719848296484) (lf 3178821)) (node (lf 26940786663433) (lf 119311039013061) (lf 68726792429645) (lf 3391859))) (node (node (node (lf 1433745) (lf 16643981319) (lf 1433745) (lf 1433745)) (lf 3288719401) (lf 1744981) (lf 208915598770236)) (node (node (lf 10330428900450345598984) (lf 116561655005256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1548349) (lf 12839492371139302883356) (lf 3424537)) (node (lf 270367) (lf 117111747289283) (lf 196819494158374) (lf 3244363)) (node (lf 6789194545579406164104) (lf 12175328519692063703115) (lf 139104127590605) (lf 3473789))))) (node (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (lf 8560118009301034107016) (lf 120410416439491) (lf 61030076833871)) (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (lf 11879686313) (lf 14497259716) (lf 16980476092)) (node (node (lf 6789122479188201341064) (lf 128656283091016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107757) (lf 6376087583) (lf 3195163)) (node (lf 88521290481808) (lf 125908377247941) (lf 15503777959) (lf 3277139))) (node (node (node (lf 303109) (lf 13422362629) (lf 303109) (lf 303109)) (lf 1053944578930204834) (lf 14027432133) (lf 17114718383)) (node (node (lf 3422740499) (lf 15302008932) (lf 3422740499) (lf 3422740499)) (lf 12752191654) (lf 122060287959190) (lf 17249067261)) (node (node (lf 102815008776339) (lf 136353804124246) (lf 102815008776339) (lf 102815008776339)) (lf 8523341855) (lf 140202699612367) (lf 3309867)) (node (lf 1351717) (lf 56630687948871) (lf 128108474212521) (lf 3440993))) (node (node (node (lf 79791760533807327459983364) (lf 16912449541) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 14027448519) (lf 17248886961)) (node (node (lf 14295408787) (lf 125354526933016) (lf 14295408787) (lf 14295408787)) (lf 16711622809) (lf 1117012018962530456) (lf 3514795)) (node (node (lf 12684861595) (lf 138553901154406) (lf 12684861595) (lf 12684861595)) (lf 1441185969645944864) (lf 1876131) (lf 3309887)) (node (lf 11342766243) (lf 44535120437257) (lf 15906726059) (lf 3441003))) (node (node (node (lf 1417373) (lf 14228185172) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 5839167571) (lf 141303956185305)) (node (node (lf 118208171532435) (lf 139649252048936) (lf 118208171532435) (lf 118208171532435)) (lf 11584834534455804051482) (lf 745501) (lf 3326223)) (node (lf 14966595743) (lf 1613893) (lf 15638241445) (lf 3162439)) (node (lf 10920724719606218129416) (lf 7969930299079227113608) (lf 15906726117) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 1105925) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 1053962173263995074) (lf 69826438291535)) (node (node (lf 1187857) (lf 11275477032) (lf 1187857) (lf 1187857)) (lf 1378133375235407890) (lf 118761551593620) (lf 210015244632126)) (node (node (lf 7969822190145161560200) (lf 117661971955796) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107357) (lf 8523604047) (lf 3178789)) (node (lf 2885984291) (lf 8412670172895966150788) (lf 128108608659657) (lf 3359063))) (node (node (node (lf 1351813) (lf 14362001413) (lf 1351813) (lf 1351813)) (lf 7315234859) (lf 1695823) (lf 140203773452463)) (node (node (lf 10403111059) (lf 15704662122) (lf 10403111059) (lf 10403111059)) (lf 12752044182) (lf 119311441764553) (lf 3162371)) (node (node (lf 837756402579759250) (lf 126458467762266) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325103) (lf 1144036915530088654) (lf 3211569)) (node (lf 11342749859) (lf 127007083520195) (lf 136904835670185) (lf 3391845))) (node (node (node (lf 7379382255801213173892) (lf 1187847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 16040714443) (lf 1071986469257216176)) (node (node (lf 14295474325) (lf 138548666662936) (lf 14295474325) (lf 14295474325)) (lf 136901614182553) (lf 6376087627) (lf 3326217)) (node (node (lf 846764701413228692) (lf 139653681234026) (lf 846764701413228692) (lf 846764701413228692)) (lf 4765294659) (lf 1925315) (lf 3440961)) (node (lf 15503532199) (lf 1477224663142137864) (lf 1071986469458493610) (lf 3309933))) (node (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (lf 12819226795) (lf 50033618214979) (lf 140754200363224)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 105016045559963) (lf 696397) (lf 3277077)) (node (lf 12819095703) (lf 55530505183301) (lf 128108474179749) (lf 3375433)) (node (lf 128104447402149) (lf 8560262142083443753096) (lf 139104127639757) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 1089553) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 7315497035) (lf 13503584176538181550126)) (node (node (lf 663569) (lf 13422960712) (lf 663569) (lf 663569)) (lf 12617973924) (lf 1540282755446358038) (lf 141304358887647)) (node (node (lf 50031738707987) (lf 128657088397396) (lf 50031738707987) (lf 50031738707987)) (lf 16980091053) (lf 52232909938719) (lf 3162407)) (node (lf 3422904355) (lf 47833655337027) (lf 136904835915977) (lf 3490135))) (node (node (node (lf 188423) (lf 15301640197) (lf 188423) (lf 188423)) (lf 4094009381) (lf 7449747535) (lf 17248936169)) (node (node (lf 46731190542357) (lf 16912621692) (lf 46731190542357) (lf 46731190542357)) (lf 8120639513) (lf 119311441666201) (lf 3227907)) (node (node (lf 1286173) (lf 139652607492186) (lf 1286173) (lf 1286173)) (lf 140200551866527) (lf 1144036915261587614) (lf 3227955)) (node (lf 15369314469) (lf 118211393151171) (lf 61030211084331) (lf 3359079))) (node (node (node (lf 630801) (lf 10201653272) (lf 630801) (lf 630801)) (lf 3288719403) (lf 8781650092566125297862) (lf 679987)) (node (node (lf 47830836387863) (lf 116559507521576) (lf 47830836387863) (lf 47830836387863)) (lf 34638710399003) (lf 14899962058) (lf 3260685)) (node (lf 6375612447) (lf 5570617411) (lf 59930162274341) (lf 3391811)) (node (lf 8486285992611741450374) (lf 119311039013063) (lf 59930565189677) (lf 3309935))) (node (node (node (lf 647215) (lf 15436144742) (lf 647215) (lf 647215)) (lf 16040583343) (lf 6107586627) (lf 1153058409375531192)) (node (node (lf 84626873552489231146975240) (lf 136351925076026) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 104466222637210) (lf 1024029) (lf 3277079)) (node (lf 2214846493) (lf 97926681079912863791333380) (lf 196819964190790) (lf 3539273)) (node (lf 97318121808009) (lf 58829979607107) (lf 15906676909) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 11274616837) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 893005) (lf 17114718439)) (node (node (lf 1712273) (lf 14362484822) (lf 1712273) (lf 1712273)) (lf 103366442385556) (lf 122610110881943) (lf 140754603065534)) (node (node (lf 120407194837147) (lf 119861129461846) (lf 120407194837147) (lf 120407194837147)) (lf 4228341807) (lf 69825364418591) (lf 3457321)) (node (lf 1351843) (lf 56630687899719) (lf 15638241481) (lf 3277149))) (node (node (node (lf 1237127) (lf 15704342533) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 6375989319) (lf 15906709713)) (node (node (lf 10268876947) (lf 102264782405656) (lf 10268876947) (lf 10268876947)) (lf 1515673) (lf 136903762026649) (lf 3350935)) (node (node (lf 237589) (lf 138553766936676) (lf 237589) (lf 237589)) (lf 4094042145) (lf 193520355377184) (lf 3391803)) (node (lf 56627600613411) (lf 8486430125394151096454) (lf 1630362445917274154) (lf 3506535))) (node (node (node (lf 9887797121271134814212) (lf 12483354682) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3154468903) (lf 114912858317001) (lf 25233924152)) (node (node (lf 118207768879251) (lf 126455112319016) (lf 118207768879251) (lf 118207768879251)) (lf 34638576115755) (lf 122060489179290) (lf 3211535)) (node (lf 6375596055) (lf 1614019) (lf 1603340847750348836) (lf 3195205)) (node (lf 26940786647049) (lf 128107132035269) (lf 68726792429613) (lf 3424627))) (node (node (node (lf 1695889) (lf 16644104312) (lf 1695889) (lf 1695889)) (lf 3288703017) (lf 5704933445) (lf 141304224653501)) (node (node (lf 10330428900450345582600) (lf 117661166649416) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4094124077) (lf 1826911) (lf 3473689)) (node (lf 2214830105) (lf 125908377182403) (lf 1612349146650951718) (lf 3342667)) (node (lf 8560118009301034123428) (lf 113813212455107) (lf 139104127590573) (lf 3539325))))) (node (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (lf 1400875) (lf 129207314800843) (lf 61030076833839)) (node (node (lf 1695903) (lf 10200743953) (lf 1695903) (lf 1695903)) (lf 797232803100295312) (lf 14497259668) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 136352864600136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389107741) (lf 6376054863) (lf 3244315)) (node (lf 88521156264080) (lf 7822338331541218279556) (lf 131407143297191) (lf 3391829))) (node (node (node (lf 565253) (lf 13422862408) (lf 565253) (lf 565253)) (lf 1417261) (lf 15906513101) (lf 140203773485263)) (node (node (lf 5570224147) (lf 15435874321) (lf 5570224147) (lf 5570224147)) (lf 12752191638) (lf 118761685827734) (lf 17249067257)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705583) (lf 140202699612319) (lf 3457325)) (node (lf 55528088969251) (lf 98530627489893313900199942) (lf 16712016073) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 16912523388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 14966989007) (lf 17248690353)) (node (node (lf 10537345173) (lf 126454038577176) (lf 10537345173) (lf 10537345173)) (lf 12416524441) (lf 1117012018962432152) (lf 3547567)) (node (node (lf 10805813397) (lf 139653412798566) (lf 10805813397) (lf 10805813397)) (lf 1441185969377509408) (lf 1925351) (lf 3350935)) (node (lf 127004935774371) (lf 1477224663142154308) (lf 130307900137643) (lf 3457387))) (node (node (node (lf 1679517) (lf 14362001415) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 6107603027) (lf 141303956185273)) (node (node (lf 14429642899) (lf 109963645616186) (lf 14429642899) (lf 14429642899)) (lf 11584834534455803985946) (lf 8389353557) (lf 3178773)) (node (lf 10671579287) (lf 55530236715075) (lf 15906676933) (lf 3227975)) (node (lf 97318121824421) (lf 8560226109437932765320) (lf 16980484331) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 1089543) (lf 1597573) (lf 1597573)) (lf 58827831861283) (lf 1053962173398212802) (lf 69826438291503)) (node (node (lf 139273) (lf 12482723857) (lf 139273) (lf 139273)) (lf 12685090981) (lf 1761367) (lf 210015244501054)) (node (node (lf 1269787) (lf 119860995244116) (lf 1269787) (lf 1269787)) (lf 16980091067) (lf 8523603999) (lf 3195173)) (node (lf 3422855203) (lf 8412670172896167501956) (lf 16712016103) (lf 3408215))) (node (node (node (lf 1613957) (lf 14362386518) (lf 1613957) (lf 1613957)) (lf 3288703013) (lf 5436465227) (lf 9372022478413690945710)) (node (node (lf 84672462880915) (lf 16643981329) (lf 84672462880915) (lf 84672462880915)) (lf 1515577) (lf 136903762043093) (lf 3187075)) (node (node (lf 981871590655615122) (lf 128657491050586) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325087) (lf 1004422578034032798) (lf 3309873)) (node (lf 125905424130211) (lf 118211393167559) (lf 9150634525732254580904) (lf 3424613))) (node (node (node (lf 7379454313395251101828) (lf 1105937) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 14966972615) (lf 1153052362329948336)) (node (node (lf 7822122132367603810436) (lf 139648178307096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1531963) (lf 6107521051) (lf 3178765)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 5033730115) (lf 1925283) (lf 3506497)) (node (lf 11745419427) (lf 114912455614661) (lf 1941613) (lf 3342701))) (node (node (node (lf 385041) (lf 15301640199) (lf 385041) (lf 385041)) (lf 16040452267) (lf 6107619411) (lf 140754200363192)) (node (node (lf 18143619768329) (lf 125356808634426) (lf 18143619768329) (lf 18143619768329)) (lf 103916399583387) (lf 1024085) (lf 3162391)) (node (lf 14966579351) (lf 55531042054213) (lf 130307497435301) (lf 3424585)) (node (lf 101716705222823) (lf 1663051) (lf 139104127639725) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 1187973) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 663629) (lf 17114718443)) (node (node (lf 1187977) (lf 14227767313) (lf 1187977) (lf 1187977)) (lf 12617973908) (lf 1540278906820018198) (lf 141304358756543)) (node (node (lf 10404224882845128286226) (lf 136353669906516) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16980091037) (lf 69825364451407) (lf 3227943)) (node (lf 10699336765825203077155) (lf 56629748359235) (lf 136904835915945) (lf 3539287))) (node (node (node (lf 319495) (lf 15301910628) (lf 319495) (lf 319495)) (lf 7315234853) (lf 5302214727) (lf 16040927441)) (node (node (lf 10182728842672787832836) (lf 17046683665) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 66524279021593) (lf 136903762043033) (lf 3260675)) (node (node (lf 4093878299) (lf 126459138850916) (lf 4093878299) (lf 4093878299)) (lf 17114325167) (lf 778321) (lf 3277107)) (node (lf 15369347237) (lf 127008023044291) (lf 59930564976683) (lf 3408231))) (node (node (node (lf 368669) (lf 11274616839) (lf 368669) (lf 368669)) (lf 3288719399) (lf 1712209) (lf 24830951474)) (node (node (lf 10256524826167014998022) (lf 117659019165736) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33539064487979) (lf 14899962010) (lf 3293453)) (node (lf 2080595991) (lf 11880072519325024026691) (lf 195720318328900) (lf 3424579)) (node (lf 1384489) (lf 114912455614601) (lf 68726792478797) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 15704342535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 6107586579) (lf 2072701)) (node (node (lf 10330428900450345598996) (lf 138550948364346) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366643761306) (lf 8389304397) (lf 3375385)) (node (lf 2214846489) (lf 97926681115943859833552900) (lf 196819964190758) (lf 3162443)) (node (lf 128104447385737) (lf 12175256455500821782594) (lf 16980484301) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 11275378728) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 14027432139) (lf 16040911055)) (node (node (lf 1204243) (lf 14630469649) (lf 1204243) (lf 1204243)) (lf 12819308711) (lf 119311441649815) (lf 140754602934462)) (node (node (lf 102814874558611) (lf 125358687682646) (lf 102814874558611) (lf 102814874558611)) (lf 4228341791) (lf 122610245099727) (lf 3522857)) (node (lf 11476983971) (lf 47834057990211) (lf 15638241449) (lf 3342685))) (node (node (node (lf 1368199) (lf 15704563818) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 7449731143) (lf 17248919761)) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (lf 2039993) (lf 136903761928345) (lf 3416479)) (node (node (lf 499741) (lf 139653278580836) (lf 499741) (lf 499741)) (lf 11806195463340117327904) (lf 1892581) (lf 3178813)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 1630363545428901930) (lf 3539303))) (node (node (node (lf 1286289) (lf 13422362631) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 14027448521) (lf 25233924152)) (node (node (lf 10671562903) (lf 128654135607336) (lf 10671562903) (lf 10671562903)) (lf 34638576115739) (lf 745557) (lf 3244303)) (node (lf 6375858207) (lf 13624729795) (lf 1603340847750348836) (lf 3227973)) (node (lf 10920724719606218145828) (lf 128107668906181) (lf 13429720636300764741676) (lf 3252619))) (node (node (node (lf 1302663) (lf 16912449543) (lf 1302663) (lf 1302663)) (lf 11215841098488869093392) (lf 5704818709) (lf 17181941996)) (node (node (lf 101715094462613) (lf 119860189937736) (lf 101715094462613) (lf 101715094462613)) (lf 4094124061) (lf 6376087639) (lf 3490073)) (node (lf 270365) (lf 117111747322053) (lf 15638257863) (lf 3178833)) (node (lf 8560081976655523119240) (lf 120410416455883) (lf 9298226494919463764140) (lf 3359103))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747504683) (lf 129207314768067) (lf 69826438324303)) (node (node (lf 1695919) (lf 10201735192) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 118761551593620) (lf 69826438225983)) (node (node (lf 7969822186296669536392) (lf 138551887888456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11658900734477227884572) (lf 8523604055) (lf 3277083)) (node (lf 1335331) (lf 8412634141899923931268) (lf 1071984270166769830) (lf 3424597))) (node (node (node (lf 1122437) (lf 14227767301) (lf 1122437) (lf 1122437)) (lf 3288703019) (lf 15906480325) (lf 140203773485231)) (node (node (lf 10134659219) (lf 15436226662) (lf 10134659219) (lf 10134659219)) (lf 12349390998) (lf 999917878962077846) (lf 17249050873)) (node (node (lf 120409073901723) (lf 139652339056726) (lf 120409073901723) (lf 120409073901723)) (lf 69823216705567) (lf 140202699579599) (lf 3522861)) (node (lf 55528357437477) (lf 98531217785703672605851654) (lf 16712016041) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 17046683653) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 13893198023) (lf 1153052362330144976)) (node (node (lf 117108525703317) (lf 128653061865496) (lf 117108525703317) (lf 117108525703317)) (lf 16711622825) (lf 1117012018828214424) (lf 3383707)) (node (node (lf 12684894365) (lf 136355146301546) (lf 12684894365) (lf 12684894365)) (lf 1441184869865881632) (lf 1892547) (lf 3375425)) (node (lf 11745435815) (lf 1477220814650114056) (lf 16040943819) (lf 3178861))) (node (node (node (lf 1679533) (lf 14362402902) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 5704933443) (lf 141303956054201)) (node (node (lf 14429708439) (lf 116560715481146) (lf 14429708439) (lf 14429708439)) (lf 11584825526706189451290) (lf 8389353549) (lf 3195157)) (node (lf 12819095707) (lf 55531042021443) (lf 15369543845) (lf 3260743)) (node (lf 101716168335525) (lf 8560262138234951729288) (lf 15906726093) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 1106053) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 270353) (lf 12483436602) (lf 270353) (lf 270353)) (lf 12685090965) (lf 52232641470535) (lf 1720444884026638398)) (node (node (lf 50031738724379) (lf 125358553464916) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021037) (lf 52232909938767) (lf 3227941)) (node (lf 2886000675) (lf 1630279) (lf 15638257865) (lf 3424599))) (node (node (node (lf 1105927) (lf 14630469637) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 5436465223) (lf 16040960233)) (node (node (lf 1220629) (lf 16644186232) (lf 1220629) (lf 1220629)) (lf 3825541145) (lf 119311441764505) (lf 3195139)) (node (node (lf 981886983952629915) (lf 136354072559706) (lf 981886983952629915) (lf 981886983952629915)) (lf 17114325179) (lf 1144036915530088606) (lf 3162419)) (node (lf 15369281699) (lf 127007486189767) (lf 1925227) (lf 3457381))) (node (node (node (lf 237585) (lf 1187975) (lf 237585) (lf 237585)) (lf 8707709976289488486564) (lf 16040714439) (lf 1153052362061512880)) (node (node (lf 1237015) (lf 102265856147496) (lf 1237015) (lf 1237015)) (lf 34638710399027) (lf 12765570287405265141786) (lf 3195149)) (node (node (lf 2214846487) (lf 139654620758136) (lf 2214846487) (lf 2214846487)) (lf 5570601027) (lf 1053968771944300706) (lf 3522881)) (node (lf 15503515811) (lf 119310502125765) (lf 68726792478821) (lf 3211631))) (node (node (node (lf 647185) (lf 15301927012) (lf 647185) (lf 647185)) (lf 12819226791) (lf 5839151171) (lf 140754200232120)) (node (node (lf 31338296188951) (lf 126456320278586) (lf 31338296188951) (lf 31338296188951)) (lf 105015911211163) (lf 696349) (lf 3211543)) (node (lf 14966841503) (lf 55531042086981) (lf 1062977070777794724) (lf 3457353)) (node (lf 128104984289447) (lf 58829979623499) (lf 16980484325) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 10200743941) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 7315529805) (lf 16040943823)) (node (node (lf 1319057) (lf 14228267092) (lf 1319057) (lf 1319057)) (lf 12349374612) (lf 1540282755446259734) (lf 140203773386943)) (node (node (lf 10404368998033204142098) (lf 138552693194836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1135011022429847708) (lf 69825364451359) (lf 3309863)) (node (lf 11208532131) (lf 47834058006599) (lf 128108608430249) (lf 3391835))) (node (node (node (lf 581639) (lf 15435874309) (lf 581639) (lf 581639)) (lf 7315365933) (lf 6375989323) (lf 17248936145)) (node (node (lf 10182981046450943836164) (lf 17046839422) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1405189058262794264) (lf 136903762026697) (lf 3285391)) (node (node (lf 237595) (lf 128658162139236) (lf 237595) (lf 237595)) (lf 17114325151) (lf 778273) (lf 3309875)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 1630363545496281162) (lf 3424615))) (node (node (node (lf 630813) (lf 11275395112) (lf 630813) (lf 630813)) (lf 4228259887) (lf 5436465225) (lf 2039929)) (node (node (lf 10256777031044682629126) (lf 119858042454056) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 33539064487963) (lf 122060489179290) (lf 3326221)) (node (lf 4228112411) (lf 13356277955) (lf 195720318328868) (lf 3490115)) (node (lf 26940786663461) (lf 128107668906183) (lf 68726792478765) (lf 3359091))) (node (node (node (lf 1302673) (lf 15704580202) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 102157552558725185994768402) (lf 8389500989)) (node (node (lf 10330428896601853558792) (lf 139650460008506) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104466155389082) (lf 8389304349) (lf 3408153)) (node (lf 2214846489) (lf 117111478853827) (lf 1612349146650951718) (lf 3195211)) (node (lf 128105521225897) (lf 12175328513094859710530) (lf 16980484269) (lf 3441021)))) (node (node (node (node (lf 73733) (lf 12482723845) (lf 73733) (lf 73733)) (lf 837765199746654370) (lf 13758980293) (lf 16040911023)) (node (node (lf 1543675923) (lf 14630920282) (lf 1543675923) (lf 1543675923)) (lf 12819308695) (lf 122609976533143) (lf 140203706269886)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 8523341883) (lf 140202699612375) (lf 3162411)) (node (lf 1368227) (lf 56630151012419) (lf 136904835899593) (lf 3318163))) (node (node (node (lf 1630343) (lf 16643981317) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 7449862223) (lf 17248919729)) (node (node (lf 10537312403) (lf 117657945423896) (lf 10537312403) (lf 10537312403)) (lf 12416524441) (lf 1117012018962530504) (lf 3449251)) (node (node (lf 10805813403) (lf 128658296356966) (lf 10805813403) (lf 10805813403)) (lf 1441185969646010416) (lf 1925349) (lf 3277117)) (node (lf 10846892702916925472774) (lf 1646665) (lf 16040960235) (lf 3359083))) (node (node (node (lf 1417361) (lf 13422878792) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 14027432137) (lf 25233924152)) (node (node (lf 14429659287) (lf 136350717116456) (lf 14429659287) (lf 14429659287)) (lf 32439015923739) (lf 745549) (lf 3260687)) (node (lf 10805829787) (lf 1630403) (lf 15906709733) (lf 3260741)) (node (lf 10920724715757726105608) (lf 119310502109321) (lf 13429788191944845393964) (lf 3375481))) (node (node (node (lf 1433735) (lf 16912539772) (lf 1433735) (lf 1433735)) (lf 11879702701) (lf 1531270608053633044) (lf 140754468831420)) (node (node (lf 119307280507029) (lf 125357748158536) (lf 119307280507029) (lf 119307280507029)) (lf 8389107771) (lf 6376087631) (lf 3522841)) (node (lf 270361) (lf 125907840344261) (lf 15638257831) (lf 3211601)) (node (lf 8560118005452542083208) (lf 120410282221763) (lf 1957999) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2454614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1634544c19f03a52a1e54188b2950b0a4c17c8a830cf222ca541c6a70cf91a8603c8077061a0ce4350867c950312c4256889306da225a53fc31905551abe3f786ae8d9f05fc1a343c18d9e01d20fec1a30782229c04c809503f9264e04d809900c2017c30d899314f717f43254577846608b41a341fd8b22072c0fe43c1834615dc1e04a798b7a16e420983f48aef22ac15c87f3013202540fc82030372198c45786590fbe1b1c3d985750c0222dc35188b30b9e19e417c8292878322ac1e085cd0b9e19f445943c18f56068c2aa83630aee224c1b6889714f222bc53d83c094fb1b1c3ef865894f70ab41598955110d0f0645581a306c615dc449836d112e29e44578099012a197c3ef87e30d8e1afc3d987a3057207e40dc85750af217fc300839b078222dc44d84af110e1a6427d817f0a7529e604c80950b4e0b0410145778136026404a85a90c9e07f41f282030bfe06e41c782ad0aee1ecc36387df0cbe0b04457499381360264351899294ef1b3402d4a75855a197a537c4fb0a0229ba539c36d0aa929c652a855494df134c44f49678d5a259a536c39b092129ae2e6865094d31fdc35f87e30cb9299e03a860f0dc21e7c3e947758fda1dd2532c359083e0e2a531c1cb0401298630f864e94bf017c030809b0bfa194252ec04101f5296e49384ad1231296625c895694af0ec42524a5592e61962529c1c3054d294635e8a4f8fc21962526c803149727ec32c476f8faa1dba524c7e70cb1291e2578a4581921212521c83b0b9e20ca51dc9c10fc128ce164866e944b0b243364a218af2285e0dc82a694171b1c3c5849093ff26ec3f849f78a0e28744f5c99f09211e3e3f2878e93d31ffc3c549a593161ea24d1ca27106519fe189867e8e370e6c2b946e38b660b922cac595142e20fa218c43114151aee03a86bb0dc516564ff80cf0e3628942ca89e513220abc40d81cb106e27ac18c84ed104e12dc411839b134a1b1c3fe8a1d13452696012801f0ed60f1a2cac2ad0ce226442ca82af10351656012801f13ee165441189a5106d1c6e06789ff144205fc010801f01f61bec360871b0ede27a2510c17f003e008407d86f90d7e1d2c37a86c70ffa279418c8341143a211c350832f10860bfc40f4a098252136a4ffc82b019e27fc5048a21095a28ea510c81110160abc40d89e51322071c25284a3089a05bc04449ff9056033c51989ff1442290618c89e4944312b451049ff819e20ac51989fe9443209c010801f02fe03ec37c86bf0e960d0427682f9144127fe010801f13fe1b0437d8a3093ff12941c78025003e1dbc1e389ff104528fe1ab83ba946728cc18c80cf13c928f630586889467268c5198a3b904e13b44f54a3989f614ea51bc2bd0ce128d627d868c946720ac0678021003e261c27d868d0ffa1b1c37a8a3182fe03ea517c30d0d0528b609482f6945717c4034471d8d8a1c7238cc7e50e3128a64dd87a89387270c4c44a27804a008c2ac4a058bea2812512c2ad004a007c157881b1322072c33688370b56208c4d2ca25073626943dd4a258372072c2d588371046288e1cd857893d71a9c42149e9804a008c00f8991057a06e433689eb03be27a44114a218d02210a50fc32f05e52876283868c9437149c50cc6290d31285e0bf82b30042007c50ac0fb14271bf436187e90cb91e864dd87a093931a6c4e4869c942309bc0444a09855a0abc504881a941f0af43374a0d8a1614ec505c4330d1127ae011801f0b5627aa504c5a70cd9281e3fa87aa940b17dc0344a038fd228063d386fc93ff169433549fd8c0215ea4fdc6bf0fc51c063f6870093f31f8c3f2874a93ef16ac4df49f58d1a10fc34547038fde1c0a4f9c65d137a1a324f8c491087a1a224f7c6c70ffa1a324f6c30d05e527ae0ef881a93cf009401089e693d30f1c40d839b039620da4f3c46308fd279615e82a493c71b0438d49e18a3a101426d49df86f2120a2fdc5fb00d1277630d869a93b70ed425449d98fc2275e3fa87f293ab12b433849d3895a19ba4e8c58d0cd5273e280868c935f26bc38d49cd8a4212a24e5c61b0d31272629486230111271e3f0865c938b0ae415349c388fe1ebc3ea878893831fd43c249bf858e19c24dec7df13771ffc3fe49b98ae626de4c587de936b147c25449b3873215ca4d8c76f135f1f543f349ad932e1ff238ac7dd0e2926ae2c7861b0b0d26a61d8899a934f0e041f549a5878e1dc6361877093471a9442349a18746124421f8572933f1e3c3f288028ecb1f743b2450f88da143c1d18490933b0e3c2b9499b895612924ccc7e70cbd265e36389958fbe197a4c9c61b0c9d264615e82a6931f0f1c21783ca931b0e8c301857293171ffc3d9498986da15624c3c4ad0945094e129820e930b1dd43f687589303113c4c049838b9e16da3dfc7ff0f7d2606139808892ff1a9434c497d8a92006a4bdc4210cf925e6351869c92ef1a8c4bac6210d3125ce3d587f50fc11ee63ea87b892bf257c00349718d461a6a4b7c12909a925b61c7845292d71b043d749698bca1a0a36dc6a30cf91b3e36d86b180b61ac436749678d56001a4b2c00700b61aac3f686cc8bdb17b42f5806892c710144b0c52309a5257e03a86af0fde1b6a4aec6db00e9256e35f87f692b31f5c3ff87de92af0324243495581920a5a4a9c02901520504095807700d1) (ReplayFast.packedGroup 6 0x17fc32546bf83fa22ac35f88b70b4a1b344498557134a1e6a35fc66303fa22ac35f88b30b9e155c3d486c70f66169452f88928d7f198c0fe86bf0aae173433e46bf8f521b1c2d2858d1126229c35f84630f0a225a4e1c5ff0ae51eae1c783e48f0b0e9c2a88061102a12241ad83868d9b22ac04d809900f601e42e686a10cc61634316864c8d7f0e6c352878b0f6612442b984fb0bfe1a6235ec2c1054d1a862e786bd11650e9e0fe80af0d42221c0648897074e12d425e889b1126118c1b689c28d7b1a9c53543a7915e07f435088870192225c1d3889b0966224c356ca5513110e9e45786a1110e032424684bf077e22ac0fe86a1110e032405786bf1166225c231884b1022022c32c87df0fc21b1c35e878b0ffa1e143d5847f0aae2a4427783670b9a174c02d86cd0db61ab445b87630a0e1a2424886070c020e9a3d7c2f90d051afe2e784ed112e12ec54b88ae8d4307f43d786bf152e1a844574aa3858e19b254fc4ad12b51a860fe88b300c2017c2a885fd013602642ab87a90d8e1ecc3fe84ed112e12dc25688931136297c331864b0d4a1a8254cc1770a75297e030805f0aa217f404d809914be19342c685ff0e36229a531c099012a0ab45314a9794aa155a4acc65512b2197a3cdc58d1462229a35fc6bf0d021e6c35388ae8f371e6c3d787e383fa155a3d7c6bf115617342e7868311651b0620484da8d7f22ac17c86c1115e1ebc2e685cf11660c3444787890fc61afc3a58a970db622da54bc2b315030c7c528c17f06811ebe36088af03fa155c3cdc7ab0d7a1f843c4c2b30cbd1b0607580af03fa01ec030805d102a1e6c44d84ad1502225c0668015002e02a42048a510ab61ebc360878908fe119454b4a518aa222ac04d80990b9a173c45986a70ca216342a7479b85f21e6c52885cd15051d3e40483410d8b1b143a74a5185f21e6c3538a50951b1ff436387a90aad2a1e316864e94a307f44558a510aae1ea4363878b0f6616944498a870b1a229a543c39b0af215cc0dc85ff0c0222dc34c84fb14eb125c067899094a30a3c3364a318736255630085728f3707f445588b30b9e2a6c3fb86bf0f5a155a350c5ff0aa722dc19ec5070d1107f60d181fd0d7a1bdc3a48553115e25543cd888b0d420a5c14980af05f20c344598a31110e0abc54a80cf067928c625d895b89da225a350c1a30f36222c02f805d12b602bc518889b14a2221c25d84bd01fe225c449846306da11fc3c486c10f5e155414985cd054a1a8418b4a519116256c05781a3055e2a54067829305f20cf6152831902fe0abc07d81db067928c625884b51126221c0bf8041055e03ea4adc1a3052d25562a982bd115d1e6e04c80950b4e080a37ec95b0f591b0e15e82928aa729440fe42d38c0215d20fec8ab0fe607f44458553115e255416982bb110e0be4156865f0fc61afc3a587df0d8e1ecc54d88b3061a223c0bf8341068e0c6418f81d7116e1a8c34d85ff0c3615d445342d392aa0b4c15d888685a7068c14c8553115e2554156865f0fd21b0c37e80af05a628c2397c5d10d6f0dac2aa46ab86ca0e4c1e342d383fa222c4aa8a751156154c4578a8d055a197c3f486c30dfa02bc54c80d10fc61afc3d1874b034a069c3ec87ab0f2e212c408808b03b603b454383450e5e0b4c4598a9f0caa1b34235c46f12cd0b4e18c84791156212c408808b0cea2a8c29d813d082a016c36686d30d5a1adc355873f0f36001c18384f908d60b4c1f984ce954713ec2838979116d1cbe455881101160b3c145872f0d5a1b3439e8a9f154304f41834a9f8b9e0c142aa841900b52a661568a9582fe03d24aac1a30526068c0fe888b151a25544438553152a22ba546c55314ea07f444581a5034e1f643d587851156225c5488a8c952f136444f4a8d912e12340d184c308c6212c408808b09da13bc459805b0d9a1ab435582bb151a0a4c1b3830d000e223c144865494eb226c54b82bb11362a5c2a981fd03462a6444b8a75152713b44594a7583461eac0fe888b034e06942a9889b152e2a6444b88ab00ba205453a828f019a0274548884b1022022c5498367000e1aac35686cd09de016a549c5550b9a1a0a53ac8ab0f56154c45781fd1116068c0d3889b152e2a6444b8a91110e0ab44258811011629d43f187e90d7e1b0c3a586fd05320be4549830d016202cc447817f00b60d041a386cd063a076c35680f90dda035a54cc8871136222c45784790956224c53a87e30fd21afc361874b0dfa2a6254ec36309112a6e2e7867895330104156884b102205fc07d80f9015e027c14c82f90682056406b86ed0d5a1b9409d80b6952f07f444581a5034e1eac3c288ab109620440458a97110e12cc2578893112e0db45488a99015e11fc277846708d2259254cc097012a037c0814a9783fa222c2a988af03460a4c54aca8b15270be45434a918ba20dbc2aa4a87856a05fc33087e30fd21afc361874b0dfa0d1c0ed80fa8aa71eac4558553150d2a3e2c686a70cd92a1e2aa85cd0b9e2a1a546c46308fe2a2e057829694d7026c04c8a6a8aa707f444581a5034e068c42588110116017440a8553112612dc25e889706de0d9c277805b0d9a1ab43558007013a0334542c2bd052d154e540855303fa1fcc0d1836d112e0af42a884bb00f201dc427806100be2a142fe82970d4e030c07482a70cda)) (q (ReplayFast.packedGroup 6 0x1f2641e87c88f4f20943d3479f90321e7a3cbc8390f2d1e4e41a87928f0720743c1477790421dda3b3c8310ecd022640a80888ebf20543af475790261d5a01cc027007100be406802e8e8b00743a2404d804e0132024c0270091012e013804a808702340214045811a0112021c0310085011601880448113203c044401380260222008c0110111003e00780888037219c00d47db90c6006a3ebc87f00351f5643d801a8fa3220c00d47c990ee006a3d3c85f00351e7e429801a8f2f21cc00d479390de006a3c1c85700351dde42d801a8ecf21ac00d475f909e006a3abc84d003501fe03f801a80fb01f400d403f807e006a01ec03d003500e601c801a805f00bc00d47459016006a040c081003500ee01d801a80b71d1402d40078e8a001a365c7450d9501d63cf80748da71f4436946b98fa21ae235ac7d10d691d563e887668ea71f443af46e18fba1b82359c7dd0d651c3e3ee870e8de31f7437846e98fba1ba2364c7dd0d911c263f787088ea31fbc3e4473b8fde1dda390c7ef0e411c363f7870c8dcf1fbc373471f8fda1c7a389c7ed0e251bb63f686ec8cab1f9432a47278fca1c9a1aac7f506a91cde3fa87968e6b1fd439d47318ffe1cc211cc751047106563a881948dff1d4437f47258f4e1c92399c7a70f251b5e3ea86d68cab1f6c32a47318fae195223bc78308ed0d563a983548e4f1d541aa47258eae0d52145c73505151c26398828a8dc31ccc14546df8e6e0a2a11cc72704711b5e3928238832b1c240ca40758dc201d2369c6df00e9016e36b805a8da31b4402d46b98da6016a003c6b9000d1ad635a80068d671acc0034b15807e2c5213ec09104f902de01080b68353008c0d440d78066035a06ac03301a906fe01a81be874b00dc1d24373804a0dca1b8c02506e1010e00f804288b3024c22c4045803e011205ac0210169109604d8424947f00fc51f46c78d461b1a1dec03f07790ee601f83b8877700fc1dd4389805a0e22026c0390099118604d8460819b00a4066428581320a120c1c0970305012601c8048830b025c0c2404b8072012a129c22704a5260601f898081d300ec0744385805a0e120c0c0970301074e01e81d2871700b41c54387805a0e1a1c6c02d071906de01581b695e7107c5794a65805a29925a6c40509a51f663fa87d88f8b1f543e24b4b8fe61972534ca6915352d264d6833c8b8b171426c4b4788da27aa3e0c7f50f812d161bf856e8fe71fcc3f04b4382d20bca5a0c5e70bd201a259fc21705e11b6636c807484830904110437587920f2c1a58374967b143434646d580b61e7c36a4b3b8a2211b42484b3984ee080a594cb2909411abe35780068ebb1f743ae475b8fde1d6a59bc04702052cd60ce82f0966714fc2a1822105e11fce3fa87f30cf12cc613482f68ce716ac2588672965f18043444b2d8a022b62595c21d05e12ca627d8688964f16ac3384b258a3e1a7a591c38f08aa0f8a590c5a10cd92c7e236890c945717cc51547638fda1d8a58ec1cb05452c6e0e782aa92f71354269824d028625ec0344b1987362c5e32c86cd092d2c561dc8443089e192a589c26d04412c46282853b085e1242587c16f06712c3632d89b7936e15e2583c297052605240664a8985fe23c2212c42508c127264e4803b007a26424e4cb0715121a944e4833516191f663ec8654961b2a2458383370111284601e8a109617188c584c3310d352a8e2d38aa2960f149c4bb4b058c462c0e19a869a960316642b74aff895a1212544c6a50132026c36d8aff0d322aac32785a700f2213c507866909362a241534aff8d4a18bc57ec2bd0cd92bee186868095f321ec0444af782d612a257ac529066e1a7236cc7ed0db12bce1ac840895e324bc25b88fc934b15cc4d2855495df00a40a48a0495db00a4016848894fb272c45b478b94fa1e2a575c32f05552ba6352866a9583026c04a838f07362b023c3c7e50f0d1eb63f287ac95cf1e4c3d388070d111be63f286f895cb2b94402476d8fca1db2572c7b90ae52b8e2e482f693971a8c4e54ae187362b7e248857315bb1ee43c8499781360254427807b07d20fac1bb83bc8f67265c3d94adb937a1a2256cca4d0d112b5e04d80990bfe193455585e515ab229c30088aa95a72a9c3444ad18bfe1a2a567c3190545269e04d8095134d2b360858886959717bc04d80990d4e16643284ac9863e1a2a36ec6dd00e92b1e1cd8494937326e432c4ac580ea1b7c3e886f301a92ace5598660958716744454a63856a298c44547a58f4e1e92560c3e311252afe30a869e957b03240854abb8d52193255cc2c30211270e1c789c2956f02bc5574ab581860a62559c097012a0ab4159888701be12bc0844ab18192221a557c363090d2ab625a8a329557026c04c86a70b1a193a554c5cd0aa92a9e40187b78fca1eda552c0df021129ae00a80170a9d297e06c80ac92fb026c04a807b109e018440a83bd07160f923fec32f05ed1e6e42788150a8e25f23c2c097012a0ab41598109110d1b364f487de8d8f026c04c86150bca193235fc8ab03fa1afc35085570f521b1c3d986cd0aa2026c04c809500c2205435289930c9e229c2ff8573071e0e6c44984b707ca0d6c1c546cd916e22ac35f81fd0aa2026c04c85070d42155c3d486c70ffa1b3432785ff06791b3604d809900c2017c35386890bfa) (ReplayFast.packedGroup 6 0x3400580090a5e1d9c15e87d505761e7c32c87eb0d8a15c428f817f06820c6465e80890d3d1d9e006800b00121d9c57684dd105132f6005808301ce328a65dc0e7055532e628c8a3c996311b46584cb78c021a2a65ac45504ee192a659c62306561a7a50bc0cf142d32c62888492995f0c8c1e04cad8a221a32655c2f919531a0c31c8680994f11b427e8492993f118c24a415182a2054c3464c858d3e18cc34e484184de074a41ec83d10822a16014802b150920f641e8c8498ef275c3a4483d8a7e20f42b8800d0016002464f8ca1102620340168029003a00ac33087e70fbe1fac3dc89bb0d8a0a5c14c82bb05f21e7c63b88490c021a2c344895515920c8c190843b0eee1b6464b87d71696175c2ea8a77091213dc4144c77994231dc652c2f90632294263bcc7700161a6c34e80890c4605b4651c1d305553286156852e993f00a40158c9d85720a5a64dc25d04aa0cfa64cc0290056319264bc029005632561868298845b08b419f4c9384360bda648c43b0ae5323e10d833105ed323611082f493f319744fc834097af14145eb4c8b94021d32644c26d05ed321e30386d8990b14f441c4c8386d610541e246cd8d9a125239fc6b90e7d10e621c8c81869a0fd263fc327167931f609e8c7b82720d020adc6b102b6257263ccaed0fb531de004800b001a1a8c63ac7d7005a00a427684890fb531ce0bf83410e9627ec3c440898c4618840444c71972a1c2c0d44c6f8af2034c5c14c6d86de0d9c4b24c6b88921362634c0c90529319e03280630bf9319617c829898c71254630cadd0af1317e1d083a312bd3176189831500d1316e09084d898b30d5c1de4c5785e608fc17b425b84b6063c1074c5585e60bd4135824098a72e242aa4c51865e0bc2627c41106e131360dc8ace98970af41514c49806e1ac46224c478a4e18a434f4c45887605744ae4c4388de0e4c24a4c4186fa307261fc011002600ea605c393072e302a28ac515147928fe252844d147d2f4e049808d17a530f628a8688983f0d8c60f4c3b88c6124c366865c98731c0405045fb8bf217ea1b4c369078930de01b8033092930d62c6867098670abc5fa4c3189e613c453b4c2f855e30b60bf8344985706ec2ba4c2986b2107c1c34c2789da2462612c6c90da1308e1c98c1098430e0460e4c1f815e122260ec4ab0905306e25784848fdb12f43f64c1989da234a60bc5a50ce1305627688949827182c1cc8ae5147930462378490981f118c2484593897a164a55cc0df096a2ae2606c4b717a1301660284d298171abc5fc4c0981420b8a603c041078d30160b484d89807105429d4c01839a0a8a5ffc7350e912ff65c388c097f70c0433c822b05c12fe6193832512b92fde2ed87dc97eb0c7c5f54bf3856a19725f8c0c102952fbe17082e50512045a5f6c41d08c12fae17f8a5097d31384276890c81430554050811697cf115c1cb83c897cb0574282895c97c712ec3374be180221e0a5efc0110fa92f565ea88c897bb1cd41714bdb892e124405280d497b318044a04bd788ae14ea5eac4fb0a0e2e1c49140218042007c2ca80f697a70f2c4484bd18702120a5e7c707022d11de000800508ed27c628c89f0979b10f424849eb8a3227ac51e4bcb8512259a059c0b301f52f261b683c6978f12cc5c24bc58a0e2ea25e1c46708d21aba5e0c19d043d2efe25a8b84977b1f342ef4bbb88c6249a5dcc0df14ad2ede5da81cf095214745d14a578966295a5dac1cf076e2e8a5d9c08d0122078a5d8c10d09a92ebe12c825f03b92eb65cb895c9757119c32a4ba988c6124a5d3c17906812e9623186549747004c007803c974316e420985bc973f17442dc479d80b61e7427c497b8d0225ec33e4b9d88922bca5cdc77d08b12e66304868a972f13bc27586b0972b119c2348966972714045aa447588ea1aca5c8c5df00b61f325c7c3270d192e36452887107812e2e020817f01f12e261b18482970f12bc5c2c0df09452e0e0de81bb12bd2e060bb8b7f8db21d625bec4af09052b6e56d865a96f7037c1524b798eea29da5bbc91709ba24c25bacb55100627ec5b9c2b10cb9282e50587de96e319b416184c096df1b144044b6d89be29da5b5c6010fb220043444b698fb2293a5b3c327064a0f0236bc1a705f609ec10486d696cb12ec5194b63819e0a92089c11312c92d7e3ec8b5e8fa71634336460f8fa6183a5b0c093011e14ea5adc5e50cf9227e44f8013001e00443b3411596b6045236bc5d30dad2d7e4008b5496bb13744994b5b8e0625725acc46d09252d5e50684eb07812d5618f868c96a32d445a9c5010a0e246a5a8c92709fa24ca109c2130b952d3e270892e9107149c294801290ff0f641ee864a90f71384499487780f601dc2984873807e00ec252486f889a0ef2435c4e11259217e42f88679296173c49e486382d204aa42fc55512790e9e1d388a290b7173c2aa485785fe2a6a429c5550f25213e04185328a5f00ac01482968a5714bc042852a909b020403e8532908b05b4074483183360a4a026c09500992096242848301962bcc40ec12b09b1205607282a490170054405480f80ca04aa405c0c30fff0a5c14a8249036d1fd625b85938b2619c23f7c4b70fdb167c33847e582fe0abc1a347dd834e155a00dc82d00351f6e41487da8faf21143eb47d590821f523e8c8490fa1))) (q (q (ReplayFast.packedGroup 6 0x26c04c807900f6192c32886a50c5916fe2df806112a61544561897d874e15342a586bf81861d7a350c7b9100a0cf22dfc6a10aa2254c04d809500c2225c56b85bf112612c42d2897c8b7f254c2df81fd0d7e262444d87a913761efc4c98a831525264e45586a1114e154402f80610b9a17f44e488b70c021a242db83ed14dd16fe2df89530cc6026c04c899314f619324c9c5bf12a6198c317867d152516fe35088a712a616fc44d86bf08c60e6c4c985ff0c2a2b7c543c507116d264e04d8099150d16fe04d8099132616fc543c64b14f7179454945bf813602642df8ac10ca1264e350809b013201e403d84ed11661a9c4e48a868d4315444a9807b00c215142a3858d115607f44c98a7b08121a8445b85ff0aae1ea44dd8a6f0d1129ee04d809900be01845558a7a92fb25f41af83e4997f171c2694ac3896e265c24449539586225c24189530136026403c807b0d4a32fc451853d0a7e15842b28c0a997f2b0c44b8485197e030c3cd4cbf80c22b0c44b848306b615441c385a512a61a9435384850136026403c805f00f6030c3af854d0bfa302e316864a965315342a5875f077603942524ad786b60e2a566c07900ee01ec03084fb0a0e226c25084a30a0229bc1af889f081213542a680ab0ebd2b0e4a98ac18d4e2a4a55ec12909b1254e3358599114619ac03085a51126265c241889706da254c5494a63954e1a2a4a9c953116e2744453866b0b4a224c33e8ad70b9a26942aa838f07361ea444d89bb1651254e335806113a216642d288a71146224c4cb8483112e0db427688b30cfa27242e6862f1136155434c84630f5213ec4f48a6c8b170d6c41c43938b16224c4a988a71096022c40880610a7a151c3cd88a3070e027428384830cb2225c3f087df08c60db450389bb13d212443ec85590d1a0e4c0c68c0b05171ad4145499786b60e1a2c5c953114e163c4a9858b0a0e228c453809b0132025403083e907d60d5c1b1838b132e19743f087df140e26ec34485ff0aaa269e2e6864a932f025c04a82ad14c62af4443458b92a6229c04d8097012a162c4d383e907d6225c1c7836308c6265c3c6873313821fa423f865d015e0ab45318acc932f118c283849092a7026c04a85070cb21f9c3ef87b913d2254c5608893132e225c2318491071e166c1f44ac193d226ec425809b0132022c408839b14da125c61f847108de17fc300860b0d1a15e445581590bc62e0c561864a932f15c4246859b132d254e28386590fbe27a4246868500f601dc2998953110e29145604953914619643ef89e90d0a123403b807b0a662b042428b890cb21fa43d287df13761f84503884b011601e403b881100f615542ac85cd046a329444f895311660cf427985d919722874306805b0d621e044ae815902a22c6465ec4590a75254e02f80610d0613541868952994b19643ef89e913761f84425808b102211b46568cb1165a1f64248826101a603440c68c5e958301e403b807b112e118c2488ac114ca328626e84d3113d31661f48c5907d5326618682f0992f0a9c42082a498f3005c0664c7597fe0b82635c297052605246354c73852631be184830b00d131ae126806898bb262c4f48c3f0922125c305846f08e231ba61fc98b0ae511d6256848288e711cc23a4c11850e1f6208ac4cf02ae04dc08a46b78bb21ada5dbc53713f12ed634589f502a209644ae455d804a008c2ae4baf902e221436a45dd80b61f342ee4ba38186032c0964b4198d61352591c8870022004c007879e961b05ac0744b0786963042004c00918b92bb60048c3e8bf700242fd497b801225ea542c009176928ee0048ba2945700245db407f801201fa426c009109901f6004807c8077002401d40818012020201ec009007921ce0048872807f002401f4a05801228aa4b2c009168121260048b06907b00245024069801201a22f6c0090bd920e62138386906b1444344482d856631ca410c1430255206614a8299058e06da0eec2b9036d00ae014801d00560772297c58f07c900762ab87dd003907765c1895d03ba08c4358402b837a2ebc2ba4029834e00760d28964801b28ec23f400b81ce0a92004c52f00120aec40c400982fe14bc4168c9710423264650800d0016002415e87d50cc21fac3628341063e2124416802900560a64650800d0016002429782bd0faa19843f586c5003a20e430d8ca512e120b6006800b001231d2414c5db10270c0c33c480d82ca03a23b3c27b0fc9007629782b9003918d61cd808988da13f4248402d877612a2013c1b9019e0aaa00ec089105a003400580090f0620f441a802d004e204c23c8463150a1f5432c87e70fbe1fa43b789e90f4a20343cf84c302fe1d9c3d3801d09222c8c29d401d801a0024005883d106a1e0c044882d10262a143ea86590fce1dbc406879f0ece1e9c23c84c3005a009c27d850709fa212400e838f07c60f9c32086350d31204e004800d001631e2406c2bb0a5d104e13d81a703b90076044882d08c620f441a800d001600243c186590fce1ee43ef89e913421f8450387e91942204c406801d092a2c342b980d301a206f45c1895d06ce1c9439d8555082616c41fc476787360db46034089811200340058009192e31d2044c00d001600242978ca110420af415d87d50f3e19643f586c50ece0224424476799322a02044cca11932) (ReplayFast.packedGroup 6 0x1f8c1af8393112e026403c807700f620942a688ab0c02227e45b851f09ba227a412c4990ae2017445985e50a9d1f8e04c84a109460d7c3f18393112e01e403b807b00c21d7c2a6840919411f8e07280988b8f0d7c1dd415b8b9a1b6a04cc4991146167c4578393112e212c04588111136118c32c87e10fce1f7c50389c10ede1ee44f489a10132224c4c48a7306da0e6c536823508fe15cc2bc8495190604ec12f815a813301ec2b885c70932167c4578393112e226c32c87df13d2118c0308ad7013602541f283e30132033c24984991146167c45786590fc2281c02e88b3104a19f42e685e50fc520963518a868b8f0d7c1de40998ae2026415682a7054a067c2d4884081331264451859f115e19643f586c500ba22cc04588110b8e02642e6868305f229fc63e833f04622094363841b03fa222e02d85af1779209604c805d1166173434182f90b3e22bc1c98897113619643f586c5061a223c53f833f04621f8463e8463104a0a243ec48258726225c24c88a306ce0dbc02e88b30b9a1a0c186888f0b3e22bc44d86590fc2118c425808b10221b4460886b28d7f08c419f40998932228c2cf88af0cb21fac36287e1140e15542ab82ab0932228c0fe854d0a961d7c04e81a30726225c1b3836f1096022c40883190132222c63e80288133026404a8651857207e22e3c57100f2067c2d481d28727171c1ad8651090a1afc1c941f1855607c4152439391560e4c44d88250932167c45780610b8e265c328809b012a0fa41d888a7071e254c3dc87e71565254e02e88b3013602644aa8573116e17fc351864e904b0e4c44d84990ca2121403085c7132e167c45783d11336128405385a9111620944b587e70cb60ad455848258ca2171c1b1849911460174459807700f615542e686830db614c41868824872719442e383630b3e22bc24c88a300ba22cc1c988b70db6173453846518932171c1b1859f115e228c32881fd0d8f19644b985588ca3167c45780610932171c4cb84ab113612e444383dd06c6228c04d809900f201dc03d8545114e19643f08a070aaa15642e68651116e14cc2838ca5113e32fc325465180ba1b1c45945c792fa126629e853f00ba22cc24c809b013201e403d85ef0c961944351862c89331264401855f00c201ec29f85410812017445986db116e29bc4c986888b7f05d41a0449993f6171a02fc12905e901762cf88af14aa017427688970906126402f88a306b60d8c4a985be80bf120c1ad859f115e01ec29e8bd10776128432c889b0fce1ee402f48778b9e155a2dfc05d090a256a2a9c097012a0ab406c810280bf14f4453838111260e6c2b985ff10ed017603b807900f61264030805d0a7e150420484d314490176451859f115e16fc32c87df13761f84503854b0a9a1d7c04d809900c22a4c02e848906c6265c2aa83dd0956173444d864b0bfe18542a9405d8a9615343af88a30a8a229c54984990cea01e403b805f00ba01ec030889715ae270c0db8a7a93872a4c24c867500f201dc02f805d00f6270c0d18a7b85320c5c4b78a7a9387167c45786590fce1ee43f08a070136026404a8a971312173444985a907ca270c3254a93893201e403b807b0152030c26a889714f7139444f4a2181ca12a22dfc8a30b3e2a4c45744998b3e22bc2df84991442228c53d8545152722ac0fe85cf152d29ee2cf88af0b7e22dc51088a309f619d404d8099114e19643f087df140e275c4dd86890d1a28f42ff860111562aec18c884b011620442e685c30cf215542ab82f9027a08cc20c82f116ce223a510c59f115e22dc27d899315b1126624c88930b3e22bc2df88b70726226c27d807b0b8e1f843ef8a0713761a242ff88770906225c4c988a314e6173c45585451651264e29e853f15a921de04d809900c2265c2b085650c95171e2cf8659115d12662e385bf0136026403c807b10ee228c29e859b0932302a43bc5c71156173c43b8c5312b521de2cf8a55115d171e2df88b70a9615343af859f115e0e4c44d809b013221dc4ad8483090a02a405384d9133617042e383d10c9516fe2df867500c2017c53d88a71442224c24c85fd0a9615343af859f115e228c2e686590fc2281c2aa83631325126604d80950a82166c2b283e507d612644374a7b80be01842a2853d0bf9288654985bf1442026c04c855f0c9e17fc2cf88af0cb21f9c3dc871b14f6226a549c5bf0b9a167c457807900be1a5432c87e113ae288433c82f905fe2ccc4474a218b3e0efc2df867500be01842fe899709da15342a588970ebe29ec2418693891202f426245bf8b7e1a4c53d84ed112e120c244859f115e226c32c87e70f720efc2628101017a03fc3cd88a7073628822dfc6930b7e224c2cd84ed112e25f6241897d09112a0e3bf845894f701e403b807b0a3e2896270889e932713b44e488968d270d6c1b1859f115e018434988a315ae0e1c2df83dd090a19643f08a0712a715542e788ab0d7f153435f46938ac216fe04d80990c961a4c328459f8136025403d89530b7e228c29e853f0a82289444984b10b3e0ef41f28565132528962df88a3159622cc4a98a25153e226a512c5bf114614f429f85991156229c04d80990736289432786a5116e1804572833c944b16fc451853d091a14fc2cc89930aca0efc2a185410ebe254c3188a250982272606184889327)) (q (ReplayFast.packedGroup 6 0x3426340867d1a0f17d40044d058d7e1ac45da4d038c561a6a680c32b00210c46188830f00d133fe270891a99fb1a8c57d4cfb865e29ec34f82ab057e211267ccba3053133de15888d494cf1a2c4fa8a668d7f08dc35f422d846608b2635c6170c32003a02ec05d18d531ce02e8c72801301740044aed80ba2bb22fdc05d0bf525ee02e897a950b01745424a2b80ba28aa008c05d0021003e02e800e80270174009488380ba220a502c05d1409259602e896495df0174577483d80ba20f2024c05d0091012e02e804a930301744c0406980ba01a22f6c05d0bd933d6231895899e7163c30e8cf1875e161a677c931195a2542676c05d1476003c0098011007e161a552c2bf154933ae2f285ca99d315242a387d499cf1504672c5430fa9338e125829897bf01740098bde95f30174291852515f1338634d8ae50555337e213848899bb26b46564c6f80ba31ba66dc24d04960a6a63bcbf518ee01e25f0c05d00262f825c0c44b09a52d0e0b78b4286eb0dd45c0853a99b30e6422b83c899af1a3c553857499ab0a3c1524cd380ba004400780130eed333e66785ca99a31b9c3774ccf8a9a09ac10f4add95ba125a666c0e50555332e1dc8cc9802e03a2663c62b0d3d302e0b28c0a998b05bc65f4cc39536173c30485570d6e04f41198cc18d6214344ae4cbf82ce1352652c12105e932861d684a099070f742d640e381c601f262fc44117d9314e56489ff00f107160e281fe989f0db44d24c4594ee1c7c1074c35873618044d24c1f80f227fc5aa4c118b9e2692605c0ab02552f4602e800f15d92f362768910978329942694bbd838e0a8a5c6c18103060514023810697070b0417b819d03a5189e19a86268c4b149c31286988c4f189c34d4b578c422cce02e80110026003c3eb4b2987ce0fa4211838a95cb09c451d4adf81ce128a51dc05d14752b5602e814100d100a60118028959b00dc62f4acb806a2e0a561c83717192b0601b8c44869b0d34627458b84d22f021aec44706b915962b2858a95670174008800f00261e5a406c0ab10192ac646f81cb1281284602e8a109477004451d4aab922e25445e28924909300540d78848953f1be438c80f9142e077a549c2bd05292a1e57984d294fb010415781e294f70cbc1514a6f892e295e4cf8a1c93e3037c15d82a6938721244128015192d26f62858a3c93270f1429a8a6c92fb0324162829692b70ae414942cb89760b2c33849538d4a2bf245bc2bd1167166433848af833206da39fc73f060d22ae06484888fe71fcc32c48a783860a8a451c341068e095c13e489f8c1a1a2c12e85749137281c2aa48978dea1dac07d8c1f078d224e25d8c34911f0c8c50e488b846208dc1a34887845e09f2425c0e501592046359850d0db91f8e15d82928f57141c56c479b8a021a223c2ca4d0d151d7e2e78a9b0aae167e17c81a3052515f60cb81b68aa7200c3c78ba886bb0d741dd452f802a04aa24cc68d07d7056424943a782b20f021c9c2c30ce107f619782a481370e6c62e876a8133067417b4097887e2f32045c9e9137627c203dc3210c1a1a2a03cc2ff0cf101de20384d280c326f4345405d8726225c24c88a300c2224c1b6807b0b3e22bc03b88a70a8a22ac02e88b31096022c40880790cc21f843ef8a0713762a442aa85cd0ba61b6c45b84ef012b1a343448a7706420c8c643407980f201dc453879b0b3e22bc3c282b301b2221a030c07900ee229c030849907262b5c04d809507d615f41f1407b80f201dc453805d116613ec5668a7c80f3018403d8077114e15142a3840900ba22cc03c84fb14de29f203cc079110e126403b88a70a8a0e9c04b8099114607f41c988970b3e22bc32e87e1140e14bc52b8989112514be2cf88af093201dc4538545074e01e444380970cba1f7c4f4806107262b5c44b809b012a226c25f84630b1e1eac248409980ee229c3cd8393112e167c45780cf01b630ec44d409780ee229c2a9879a80f301dc453806109320e4c56b859f0136025407584c3098e0ec4297407780ba22cc03c88b702b61264451859f115e0e4c44b80770cb21fac36287e914021f8450380991096022c408855514e6155c1b78367112607f4259854d0a96221c3af809d09de05fc159801d0aee11f436880fb0d92011203cc4991146167c4578393112e01dc32c87eb0d8a1fa450087e1140e0264425808b102213bc03c88930966221c0bf82b309d6025c2aa855706ce11f40fe857701f615342a586d10ebe1b2404e801d0089025e2cf88af00ee026402e88b30726225c32c87df13761fa43d284ef00f2224c2598887056605fc3f586c51096022c40885cd0d060be41a0834706420c8c1188b5680f31264451859f115e0e4c44b80770cb21f84503805d011620444c48a7309d607f411a888a80ef1f8c04c84991146167c45785710726225c02e88b300f619643f08a07012e224c2e3898914e612940d185cd0d06037c17c859f115e0e4c44b86590fd61b1404c805d116601e403b807b110e0c34412888f055a2a0444f4825852e029c42440978b3e22bc1c984990cb21fac36287e70f721f8c04c806115ae0174459809b012a0f8c1c7849f0af206e44128683012e0a9c44382f9055a05fc53f8340812f025c04a8109051e0412412c4990b3e22bc1c986590fce1ee40308ad7013602541f1838f0ae6) (ReplayFast.packedGroup 6 0x32dc1cd8817954e2552010c021102d14c66de87d6871b0e3429882431ad604a442984d305d61a0c1978d8f06b621346ddc4ad10e5363e27d831906c6363a429caf306b20202298c38d198a0c6442986831ad619f417c8db70286121460583dd0cc630a426984fb0d2a0ce4043826f0a6612bc4e282a7055a14c43468803101227ec362866114a223225ffc2e317fe2a02298c8f7129614c44a74c359272251c4a68905124625042e78c349b731474009800f10e5363e6c5868d10061eb44fd8d8e876703941d9803e90a70e346628853067209cc1338db9010e3694299864d0d522bfc6db8d6a9b5736ac5aa4db9810e2a1a6d9c0ab01d11fe63fc80789b532524300894290a70e346b581671b6e214c29183350026003c6d4812a9b4f0b1414a4da587b6108c2304853871a35ac0b38db709a6107c1ac8da6871b0e345328da510a53636439884c90a7090c6c688530b4a0d6c1c4485390a60c641b18dbb1781368e32c897310b5214e5328d9d06c62584009800f16660e243e487930b9e214c4b587e70cb216945ef4d8d86560e326c0cda31b661a3440189fb0cb636321c6ca651b3a090c1c68d81067229946ce8961101e36e426b4d8194ca367419c8a6512c2203c6c080131b7f003c5998dbd89da1f6a407c013001e203c1c54dbb89f6362c346880313f619646dac915103b13b44a6438d8106299426c8db509a636e41c683dd010e207429984a51816050c3414db98d2a19f26daca6509b236d42694db78152367a6dac083071a099c1398db10c9a169434a86a89b67217c4a8438d87120e3400b880e9b630f6c211838c9b5f01940338316903b0f441ab8388848720741218cc51a01320e6348a45058a320a40ec243198a00442a1881c9b5b32dc6d5cb6f186520762a68083103a006400a8d6b0256367c6d4c0651b4f364c1c3481d8a8620726d0c3310666004240ec81d048629946d0816f1a01369634182eb09b1368626b81271a0120766d0859b00320e2c5328d9d00ca2072514ca29129d368e3d4896b13761f9c346865b129d368600c838500ca107c40e8d9d82de059c26b481d802a2072616c337066a0042121c243185a36741ee8085002a2d042428d9f828204aa6cec543010a090c00c8015070e01940958b409b37249c4a28a23121136564a889491a1a250a6c9c3dd090930b600c8c2d1b2a0ff46c9400d801a19626ccc8e908c6239a6cbc3dd07a212826cac0850486021c19c8c2d0486021400c80151b0204ac0328d938b360e126c8c4ed121d30b61218c2c9b03148c26b4c2d94ca021c04289610671090e2a18019048616941c38067083e108c0cd84d308a22d0417585a7010e0a143268665052528c649b891d126a28c447f424396820bac341831906c60cbc61684fb0a9a362c12185911ae628a2121cd8116820bac616854d065e147422284510485363e32c8d8d928e24e442d894c84871a0c043801906c635fc033838707ba163c1214c2d9b022d04175832f0242006426983fd080a112c220838707ba163c0348019070e0d8c65082438d060c6424286a90c9a09dc1218d8b1452032463982ad185a1982514c947127225044a68cb71452216a616c7df0fd626ec3628c2d196e35dc3464c2d985a231a6c5c94f12a219644b9885e97b32f644a34d89926e180449a4d81803236042d28599071136062a18d809b0f309c4a84d8180320e2c532838900ce108c2d48d809b0b2f344a14d8189b2134c175852308a236026c1c6c71279360604386831aff0a1455d4d7d85260a6415d80cc9af7254428389249af3141c48e4d778a0e247a6bac507124535ce526868c994b31bc6524d7182d6059417b47b38f6615d26b7c1bd1adb18142ba4d478022351a6b5cb4115e613626b4cb4109b22bcc24441c5835607123a1c12709a90ca6144873082271d0c194410f821e044a693c3b11a4d359e0a1812e9ac714a46b14d658d4634226b1c527147535860b482f7168608fc1104d4983a235226afc00f03a233326aec33519c1356e01e82aa9ab30bdc13482aa92e3188c4b84ca1895632826abc72d114535560e382aa9aa70cd419b80129aa3122407f84829a9b28842948d4c9a9f004c1d9888299e318a46784d4d9442149c0074d49855633346944cbb866e32ea6a2cd451a91352e4d4879d81ca34a2298c8e3127a13ec45a8847119a195c48480410cc21f9c3f487eb0dae28043d286c50a62131c0bf8beb099211e407d8c0302761e726a4c16f08a209cc6a3c00f00261f426a2c45102de09cc0084d43845a09ec0f140b382f602ca6a0c61d0c3e2f42123c64f0c8e091c1424d3f8e1e1b4269ec52901ce16142544d3b85722c7269cc013001e004400d4d378572346269ac1d1150a12a2699c09f01ad34c6311862115d934be02483e89a5b0ae45de4d2b91fe241c54d89029a5315242a3803a94070ad40208661140603da693c5970b0d34960d782969a47074419a82a29107220c2544d21865e1a7a68fc6190502192a643c5cb0342087a20ac609190d0da620a836895c3180457046cd88c61b3432c4d1d96161a6c3108bd09a370c345178295018a20f268cc1cb054d345e3218639049d345626a84d3024210040344d13895a128259fc30f167d16ae2d584b7137d017615c805c9a230acc4634d0f838600f2686c60115a60b4a685c1ab0525)))) (q (q (q (ReplayFast.packedGroup 6 0x251a6d1c7c91b461f5a719c89f0781135e4f282bd09ae36025f9c2b115b5299620f8a6518de15ac17882f3071a04a456a8217042a214a1e8cbc5123d087e1e8858d043d218e26b80e8843f0f4471a8e331c7216945f98c2900ca019c72184ad09a6136460288630a66005453580870c2e087a427c087109d087e10f85ca9c8738142424e4183a20a8a71fcdf3192d38f67028d6b15e638ee0428db69c730f441218e330b4a2fcc3528c851852019426c869b0a4a148c3118de29c6f0af414b819b0ffd38d61e88e330b4a0e22719c59907a138c670589249b8f13b44a1444f9b8e2c9422783ba932719643ef89e90fce1dbc4938bbb0736264a717cacb0af138b6478894911ba30cc4634e2b82b2257207ec2a301fa0aaa714c31f11c9389e3ef89bb0d1238943008d849c4b37744a44e238d1a38866f286011c31387e055803a9b1f23cc18f8d8e9c3b253c32c87e70f72366a70dc8f509da239a70cc31f11dd135e0b684d69c2f35d44a744d782ca135a5ddcbbb123136965648da49c2b0c7c709c50711d1055e17382e102ae045a708c52504863212707c911121629b447c4e0d89da24521e8c56107a1382e276890a9a7f34fc0d44e09827600326ffc1f10a9a37ce053803a9b67071c13a487390e6071c15182ab057e36ca6f0c69f0896134a6ebc1b1052537366f98de08897112c579423f847e0a626adcde11ad612142928db687a3090c1e88dd70b52019420f8deb09b2381443180ab15d91dde1be800887b704946ad43d187a20f6c70183dd048637fc2428dcd09f6030c2a687d10f061ddc5ba87d49c0f03942a6803a9c0b134c6ed84d89c0715142d64dff87162994032806709a613640b48863181631ac2e5858b8b160aaa6e6c4d51b9a02a46adc54d00f9203e6db829887a3090c1ed8c850a4a18546ff83dd07a2371c4b1854d1c06203c2428a45018621146ad480f94ca203c2e584d904d237f2701c0650716380606584849bff090c1ed861518520e1c2e584d900ca019c2c58dfd98160aaa6fdc925128629b44834df99242379450e4d81854a0a8c01d81cd17a130d604280830c5a35fa1edc3db1bda30d42c78d809beb2dbc5404df39ad612146edc1691b6d36063418009062a107c26c8a6b10c530d66f6824318520e1c26c806510c6302c0548aed9bea16b415c8c9d03d60aa2514c1d1055521ce0078aed14760aaa1edcded1bb6090c61a83dd07a20f6c2c785a909f60d8c6fc8dfb145229144394a299b0228a2439c8731016213442282a9032e0a5c06588631ad521ce28e8521094a20545e88c0110e536061568d810cb61f843ef8a07137637ca6fdc3631b1537e61c58a6509b201940338c0b02d212946fbc533010e11446bf4c3589f60d8c61483871b16019420784d9181605a46fb8591186a14746aa8de29bef16b46fac57f055537ce3448de51bde180442d8942986b30d432c87e10fce1f7c503876f13762f4c34686891b121b1c2aa8023046a36a442d887511e2248449f8cb91be313cc5b34def863e23b26f6cde1178137ae61484d29bd30c7c47a4de78c022b22514c8f3063e28a26f2c31f11e1378e007812a9bc3134c6e6808515e5376e1218ddb190a14942918ddf8a9e0684008819f0c461a6c32182749bbb13b44894ddb8b1e186c61483870d361a7c032806709b2190c29285230256005400782230afe09d26e8cd131ba212925f9c59917e532361958c8c9bb30cc429180129baf16742d483869ba7141c4904dd18a3a2f426e7ccb70baa18245614dcb996e35da4c0c51f1b8e260434c4dc78a3e12826ddc16b17a1369619e88e89b3b245c23189249a8b099c0fc4d1785760a5a667c16b02ce02b403e4c83810e0ce25f9c5a5070d266e5998af90d2f004c008800f0f92368c3c942438ac2090a1c6cc6f0531090e34b8d9d198a266c5f98c831b8a0e341218319199e0ddc2d28dca999f33146e284fb063230a46ea85ff08a2351400987a7199e1514559869110061edc38d8dbb1a711a5e6ce8cc513362fcc6418dc5071a090c34a86970a460d6c6ea8da518520f746e883191b9d320e195899a97e73674662899b071a090c18c836300ee25bc68a84d509a601fc3c98081042e0bac61483dd07b6371c6e985450b4a16a45ef87831b9e345c4b587e719062fcc3cf4dd38fa201fc04083190bfe16943c28bde9b8f0cbc4cd4d178ab2068c68b4d9d93360e34121831914ca367455e84d31ba6375434b8451002613ec1c485a51b8d37562e582ef09b1374e1ad807e933715844cd4ccf801e372a0aac15507812b5e5a6800e9337266c662833904860e3456b8cc51336258c009800f0632373434b86951b4a333c1ee8dcf1ba316943ea4dcf8026003c32c87eb0d8a19342d482770f062914617879e999f30a466783869b9b134c26a8c291b6e364a4cdc243071a2b5c662808704260d6c614807f07ba0f442428db7014e13544cd83350a652b5e5328d9d0426203c269845115ae333e0338cce901f299440784d8842709cc1098cce9b971f4427d8d730fa937265538cb69b8f1f546b987d09b8b003c2248abc95c31f443ed801b0f921e9c57087969b8725bc42984d29b83240c46e893f124237044634ae188c62b821acc41f06b20e121d9c4a3076612821c6c561071937061cd8c069b7b20941534d8f929e251c48289231282) (ReplayFast.packedGroup 6 0x25444a588e312120c9c70e8927037a19643f087e70fbe1fa44eb87350f7227a4500871b0c0604ec17f86790836175c2d982e105ca194c09b8155158d04ee4eb8927037a06e447b8881108e22d418c82ff0cf2106c2eb8bf9019e0564154895d055a0aec35888cd027604e452e4bf9873612546218b1908e205745654327928a166c484859d11c623dc4408847116a14e415682bb0a82150c32d88cd0fa21f9c3f582ff013a03943dc86c5169635bc20d85d7064e180c5fc834102ea05ec1e04bf9863a23464ae84f30d610c9e2ba857303720e641ca82ab15960c642df42d18abe16741688943129a252429c82ad1bd23942168c55f0b361674168890511e625044a3860111be22b441f8539055a0aec67388c9013a2b2417f831f100620243db86c51c060b4c1a08399072a05d456542d18cb2166c2ce87e70fbe1ee44dd82d111b62374468860112aa1a2438d838f09f6392446a42d18b36395c3f586c50fbe26ec3f089d70b3a0b4449f83270a7315042a185631c7e0a5a193c2ad057638644628ac905fe01e41a0817b0d7e27d46e742d19cae1f7c4dd87e70f721f8416883271242141c29c4327907621d445487eb0d8a1f7c4dd85410a861f240728c97055a0aec5448de5118e2d2c19f834102f6106c68242d193ae1324300895505a632dc3448037071e10ec19384fb1c920b4433c841b0bae2fe438d848f0742208c44887d905122b2a5fcc899105637c2168c43b006e18043e082cf05a21f642de8ba1091e0d4c1fa88990e762fe272bc7df13761f9c3dc88e511de23c430089550e361a241c788e91cab13ec72445698ad207ba729c7df13762b22728c9ad196d17162e282f49c971f042db455f8abe0dd2717c12109a91346642859b0a3e149429184fb0ac6150c2a08e4f1c5e134417b822104d20aac0678db50cb21f7c4f48e311c4e38e658c8ba91221134609484d1007a38e2717c06318ae0c240948d7c9c4f241c6e9c4ed11f137166e2896e9a03392c4b04ccd8a4625d25efc90707362492598c32d1a010dd6517837493df26ec4f78d77196e374a570c4d509a604841ff806895a70fb426943758a7e0dd2504c00f17bd212e1ae84a8805b004c5e8802c86eb0dd42cd89090b3a238c4a7894b128a211c45a8a0909f6361c42589271c3a0e6c58c86590fbe27a461f8c2314da180c2388acb029e034c0ac88cd056227e415d82f918d1212e28e85211a8e0cac2a085430fa204a45988ccc86eb282427d859b03de0dd44258e4f09f62b82409c5d71025212e4a08905128e248c3008ad30e3514e632c87e70fbe1ee44dd89e90d121a3451e8601115220ec481892111ba308c1cd8b191c5e29b21baca090b3616740f78e2706ea339c09480c310950dd65be847909f6154432c87e70fbe1fa43b789bb14021e94344868d16c2098472886070c0221c441b894311b6240446284f1056a01041ba8489015e14e407d4e518912030c2a085430f91389e50484fb1b6a2b86713865894132b842cd81ef1412393e241848901921312717c15908e238ba726c60d0db128262cd85410a862824724ca211c91392e20180809c47100c0094ae19b0e166c711896f0a82150c57085070035388e2cd84d306ba388a724ce110951388e25484a101be131a646cc8d05e5373e0a88dce94130d74504803e9c2315042a1803a9c0725044aa894680c3196430080609ba3302c25444a7807e00ec2534add8e360e6c56e4dc1897629126d9c4ad1ba136c62e78c1e9b4726ec4f48ce91212249c4a28bbb14d936361408db299f72934674ce230d1130d638a81be97e7362456c4aed92061e2c489893f12422b8e2318a6c83df0d6c0f74863888a114432646978d4a2c2a334c4d115c515ae2928129191e371226bc8db0c022372227c46316d50e264a3894d1c8e24e2121c4d309aa107c0908068843f1f042dc4215843a0bda0f7c38903de158410a83dd090219a41c3829700ce066c2d381b6842b0e2424280c303de158412185a5185237ac10a851d09ad08560f783890ac2291412184850b4a30a4061886313c9026e4548875120624fc41d88c711ba026c6e041ef843e0e24121836303de0f74240821518522af4227854900762bb2227c5ad089e068c0d587d50d8e1e4a227cc9d0b5908562b581f787060e320f7c21f145e0e241218363090a032c06181ef0a7a08546148c050b22380c2a48ce900fe07da10ac36306fa31bc03482f105e6085410b8211024e1f540fbc7d701021a5a0f7c389090a030c065821f145e090c1b1856117e6107c1be84d30b5a07bc3ea87930fae19643f08a0710b61f246c6803d089e185467d41ef843e0e241b18243145e291424280cb018615845f9841f09a60df402585ad180a108c0d58a6512c21474228886303de0a4c0fb8aba83df16b41478abb03de0aa25f9cc6f00d20bc410a82170faa368c3c94a658356004410c81c105020bc414781f8871315841c485a50ac20e242c78561043e28bc6d883890486299455e83630b5214c42a68e11186a134c60284fb0a3a004410c82f105f2362c6fb8e2517e6391e42d86fd15352fce4a688e1128618045f94df7927223646c48bf2986b28bc55e838b0a62019c2a68a2f186a37dc2694e118ac2090c10f8a65145e2af4298854d12c238446ef4e459b2224ea71ccd8105560aec4314e358cb2)) (q (ReplayFast.packedGroup 6 0x69c564860d061e0acc5e388b8861f19643f586c50fc2281c3a0822d03af1afc2ab405f9a2a085c187854b00be15343c141a786320c7c59f88ce80870ac432d8043112a179433a84fb0b5e0efc60a81a70eb6075a60ac319063e239c59fcb3f1a291d6e207875180121a0a0ebc50d0fce1ee46578b790a1625743a8875b0fc2281c51387eb0d8a177c35885550aae05f41b8834b0ae615e434381d70689010e3f586c50bca010c04780910f5e0d1a021c3bf182a1f8450387dd0fce1ee45bc8a270fd61b144f180430d7d1b266c286c91b2f234c27688e08d93196419380b30d9216b26bec0cf01e930563f387b9195e2de43f08a07144e1d0628587408d931f9c3dc8b790fc2281c51387eb0d8a1f7c4dd89e3077e305445886c9122d305660a87e1140e2fdc5cf87e70f7232bc5bc8a271983142c28688d0995f06f4306857496570c646f48c6f05e22cac1798217036e2b5414c41a78fd61b143f08a07034d0dbe48b836f18f7106c2aa4baf842e01a200dc54d0a96006a5d3c7eb0d8a0c1463d4b9f940e176420c855496f300dc01a8578864f13ec05980590b5a35e42a6854b0f2603941938a2095a715343c94aa986421a2a1a9c4010851016605985ad00b224dc46e83531c6a1f7c4dd8aa91a1218e45aa8a2f11e12aa63ef89bb129224fc344860d147a20ec43a88a9077e1f843f48a070f4a2fdc27984f1149f016c358878112ba11640a8853a915f0d8c55481ee90231ac439f8ba712b91f1611e88ae8ecb13dc657435380b2237449f80b3126e20ec43a88a90b5a0efc32c87e70fbe1fac4f189bb06a625ac362850712421d9436489128ecb342460e863903dd1b26158850d0a16010c345860d175a069e35f87dc80870ac4286850b06421d0436e87dd034e08c411b86c903c61f9402143538cb21f843ef89bb129223741a984fb0a0e24842558d9709050d4e3f387b9113e281c5fb84fb107621d445489130f8a0d4c15682b5118e20444fa8765178e2482408c83b10ea22a418c868716f615cc490843b0ecb146c4ae84f70d610d4e50389130f8a1f9c3dc889f17ee0d4c3b247c586de17642aa476593ea13dc41d8875115233021a9c913107621d4454868715a5016605985ad00b2236c49a8353149e1d944a187091ae51d9641b8871114a281c4eb887710b62a6c0d38419027a293404a4353926a20dc43888a5099219643f087df140e0d4c4dd89430e121a2c4fa860910222444286876512ba06942ab85d3172d1d9649a86590fc21f7c4dd870912221a2c3048a0709f61d9453585570f8a068c23487d9051223bc1868e2f1af92046684863903de30746bb47c593ea20dc43888a50aaa0d9c40847658d1618244fa883710e222942e987418a1a2eb2384c3191c3227b40908437907a28ba1a9c5cf106e229450389d70f8221dc42d8a9b0466069420c813d0daa016c391877b06a6260c2dd860905fe083a1a9c4371901016605985ad077e18043e2805906a62b62247c68910021f044eb88030f5a21dc42d8a9b13061064119813d086a2de46404353911221541a982b3117219643f387b905a606e44f8850711a90d4e300865b0f661f843f387df0f7226ec4aa8cb708760c840ae80750dba1c5c3b281bf06a606443ec43078fc21f9c3ef8a0713ae1ee44dd887710b62a6c4aa889f196e08cc20c813d189101661df82b100b10b3e50389d70ebd016630084c90cb61ecc56d87e10fce1f7c3f487eb13c61ee44dd8a010d8a2554167867500b20144027808f00a602340488bb3068e2b240d182f9060e223464a82930e8202bc15d80fb175d016665b815d08761f040dd81bd006a180456086dd0e421d94564835300b21f62167c65b0fbe26ec65b87e70f7225543f086010f6606ec0de8adb09f6132416783a711610b3e0ae843b0f82275c01a8ac10dba1c843b283530fb20b3c02cc70900b2083c5cf43538876123c1a983a4859f0b341678a9b1bd11c2639d87210e111f1630080b30992228446c87c51bee0ac432d87e10fce1f7c3e087b9137625546b78cb708760c645608def0e76326410285bd17420d441fa47c58166236430085ad1c8a0ac432d8adb0fce1ee43e28d789b9f13b449d47098e12000c1fa85b70b7a174c12d4d05960e1d863b083708f8b2b6c3e2857297f318043da880112aa1a243e2c38f09f61f12569c65b0fbe26ec3f387b915b615cc345843b02ba2eb23e2c4ab09410e9e3e08ad31305017602e8daf12b50dd615882b3117104ee477860111e102ce1ba894f027614fc4a2859d11c60ac42cd89090cc21fac36287e914021f9c3dc876f0bde15a44a58d6f0d060024207853905f2220442388b505760a3c4668489008205fc3f2891919b202cc1a080f904f60e9a2afc7c510090dd629f8bf9027617bc1ba859b0b3a20fc43c88ad128223cc46f8905128e363c18f8601196e200c40388090e321edc3d286c51c060b4c6158395037214e42af89f119ce0ab427d88c9013a0104540817f0d66350c17e8c030da12fe609d85ef06ea166c5fc86590fbe26ec67484fb1a0a35dc6fc86011ca534167248c4386ba134a5fcce570cb12b1e06c803a8abf267472443d789520c9e1eb84a2827714fc09d42d1819612220aac2b50082034c32f87df0fd227a4500849702a603e209dc55f0b36167416888b5108e22044a2894f11ee) (ReplayFast.packedGroup 6 0x1a2a09ac0b3003616a40ea84c9026a0c1c450886d126a362447f8baf126d0c1e09a801b0b520754264830710fa22c44a18949120e36a45d7c65914ab1f843f387df0f821ee44dd82d312aa32dc12e843b15820e540ae86dd0e761c5453c818f037d0c1e18381350036295432c4abb8612375a52ac7e1140e22bc2d48abb0fc216a456987e113ae23c452a8b758bb60c0433c46518372194255dc7e109f62b4c55d84d512de134c5708121024e1f2403483fd00220a040e081ab09120324025865095771f8455d8ad393ae281c27d85cf074e15743008607114a21c466189009577089452ac7df13761f9c3dc87e1115221d441d893f173e2eba369c3090d9306c44ad430781660c1c722440994aa2aea183c135003616a432c87e10fce1f7c1838a070f7226ec421887d1162250c4a48907122e2aec1698955196e1ab41b68a910ba61022183c4ed1222244c44a8827060d102612e818918922b045e18e08861f0204204413589f6006c2d480b30d92259409a86d31c8904d636489650b9a0c3c27d80b3003616a40ea81350da7135426981411852122209ac1330cb21f84503855d0fbe26ec3f387b913ae04d45ba86790602142c28684ed09e2244443088951c651b2627d80b30d92152c36984d509a61004034811f15a51b4e36481ef061e13ec00d85a903aa2fd45e38135922e241c4a186ad0cb21f845038abb046a1f9c3dc873506da23d4458887d108616bc264850b0a1a04d42758e09172104d6329846918e206240c585750d0e183417482e10da604d45e74bf589aa134c2008ad509112f1e32c84ed1222218444a8827178d2dd640f8859111a2f1c47746c9861e13ec00d85a900ee0a0c03180670a9a2dd426a84d3024a101463586c896eb01f409584d4965724ec55dc90714e6245a187c4fb0166152c187896f15a50c3e27d854b157625bc1874abb8a9a13ec68a82250a9625bc01787450eae1f5c285850d0cb21f843f387df173e1ee44dd84f31c651b262308aba8b8b3294034404386120a0c021424f807a2712021c2170362093a00dc01b0c72010c2fa80090d01010e021894d016624e42d68b2b0086006c05985ad12ca293c6da41bd98de171200dc04311be250405985ad03de006c36489470c022fd44798b750d12202436281bd0d06120c17c84b911920abc54041bd928e2504300868910061edc70187ad11be34340dd81bd11e624e41df8915152224543008689100e1e944018787100a22b443c883f0dae13bc53b86b90da22e543758b6b05121acc1b3839f08fe2a6405a4b7596ea23cc46f8939122a25044a38601115a21e441f8ac91006201440487ad0f6e1b5c3628a911c060b4c6b7843b0372385c28689f112ba232435882af05fa2a025faca2f00351b2605985ad0d92006e02180b3127216b44a6801b16572cac6da4b75983a385a595c4c90eca13ec4a389410c020e9c5fc8d748ecb25044a38601115a20fc2478689154e380a37ec54d0a961f52253c3210ec9006e021894d016607bc49c88df0b5a1bf452c88c9003623cc2538daa9533016c358878112ba116454c481b96de2d52253c4fb1c2e12ac2a5848701861534253401b982a069c18c801b0d1a200c40388090f5a1e3c3d286c517ee29644648479115a20fc1df82af02fe0d041828c1d1246300c33b805b1a0a155237ec0431b69017e196832b141101665fb86fd1051010e05985ad00b2010c59580b30b5a01640218c150ea202cc40d8059008607bc2d68a590cb21fac36287df1376236446182b5127630545fa88ed034e0c6402f868c903702cc2d680590086305440d8b3f8bca1d4240dc0b30b5a0164021881b16572594527c2d10196364a40dcb3f016616b402c8043182a206c46d81ef14b2231415a865b0fbe26ec3468319034e386240dc059008607bc59f80b30b5a305440d48b985a201a240dc3bf1656206c42a888911c2293c52c88b891a30c8c41488d096570efc52c86590fc21f9c3ef8a070f7226ec5138b790d1a0c6459581a716ea223445d8a4f8cb20acc3f087df0fd22b6c27984f113ae26ec3d2860b0c1a20a45274b3f816616b402c8043167e30562f3840117c3117c1be8428967f016402184fb167e17a426a8ad514aa22bc2444bc78fc21f9c3ef89d7173e1ee44dd8829175f227c6604b3f83de0164021805f09f61d6a533c08f01220d123adc4d500ee272424483db1b3d017e0f780b30b5a0164021801b89f625bc60e85070035010e02c80b30b5a010c02f88db0eb6179c200845f03de10a23adc65916ea1f7c47789bb0d1a0c640d3405f816601642d6875b00bd1e0e0078be08eb71794364c1ef0d911d0621785728d9317943a88401064f117c214405f816639146cb8043016601642d686590fc21f9c3ef87e9140e275c3dc89bb0f4a289c5bc8caf16c2017c48b8829173e28f4346832311a1017e354865905622b6c02f85ff00ce179c200845f1afe193413185ca80bf1f8450387df13761a3402f8bf71655069e63782f305e204845d7405f8fce1ee46578b790fc2281c51387df137628f43468b2b173e1d92021c0b300b216b419386c90086236c32c82b10fbe1fac4dd86c510e2229427d85af034e017a187c54d0f2d069e18c8b3f1c31017e2868a6704f214dc1a2404389f6010c40d88551112234c283865911aa1f7c4dd805f119e))) (q (q (ReplayFast.packedGroup 6 0x23dc6558000837b006c059894f073e0c1c2d683bf11c613ec49e8945110222d4158865b0fc21f9c3ef87e90fd6281c3dc89e914021e9436288af037a11e42448ca9183a120c05782f9124e12e4466817f105a1f94601853b01f603d40ac825703b607642ac8575160e10cc5bf8370837b02cc00d893d128a253c47182b1060e16b432d87e1140e22bc48c843b11ee06f4654894b05f2002454883550bea117c1f68428887710ec183c01b016624f41cf8307129e19643f08a07115e123a3a0c64d17da172a247c5a91b0e393c27d8909129e19643f487a51b0e28045be88cd056605fc29d8489139202bc07d83c31b16152c2474307816616b41df801b11c625441cf84fb127a25144a78847116a0c1c32c87a30fc21f9c50387b9115e2fdc613870b14b22332385c17f09e213cc29d86b10efe116421987408e1312e45224329972a0ca44b346b7871e15e21cfc6b70e121c2c00483150bea07bc1cf84d50912302c6db828f198a0a921cfc7090d6e002400d80b3127a251438585f503de19f4320842907da0c5420781bd129623dc17c894f12320d54484835d06da264c6e884d486ab246432c87eb0d8a1f9c3dc87e1138224f44408847116a16a447182b10dae35bc2778b9714ee1b4437487651b0606945ca847f0fb20a2401480b506aa05fc1cf8341063a25723b2c36708f61f64144828712cd1c2e35b830d0e1332a435b46d383721eca35bc3070fee006c4a880b30d6e23dc03c85cd10ce1b4c371c1ef0eb51b4e00d8d8680030004143818b02ad1ade00d86b70166006c18387f712a2219c33c813d0606252c16687c3127a25144a78847116a134c1f689830b762a5c27886050316311235bc96f00ee123e2a687d0860f006c525894e84d709ac17941898d0202565ad867d107a2bbc0a18d68803702cc00d85a9012a123c1838941120a251c30081890d6e13ec5978d0d10061edc38d89230a4210ec36981ef1ad618e453588210d011b4e0dc84830936271235bc0950312123c183801b0b5202cc26a84d312f630a41ae8639091205045178dd11b1d06262478307128e2504300801b0b522414059893910f220fc0ea84c9122a0db436984fb165e3434609880310021eb43db87c1152226242aa8e030312174c1ca86b70dc623ca35bc8ad107e0b342778a770e3e1dd435b46d38166006c2d4848f060e241449c891506da251c4a08879107e07543e588f30da6200c40087ad0f6e26242aa8e0305a606242e983950dc706a4638870b17961f62369cde711e50c1e2478095060e10ec27d8cfa88771d9457d4307891e006c2d480b3060e10ec49b89350cb21f7c4dd8def196d10ee1668659126e23fc6c48935114213243f087e70fbe1f043dc89bb05a625545978cb704ba10ec1ca8ac10e421cec2698a7907da096c11585b6860f02cc00d85a9012a123c3e583070da613546f684d3091219641ae81410fbe302c4dd8ce9095235da369c8ef127e240448886590fc21f7c5038735137629cc5d885cd0e121a0c34582f90dc50c1e24787cb0166006c2d4809503aa132440b83070c021b4c26a8ded12f6122432c8639028236dc3f387df0fd61a0c6058cc50f7226ec36282f916f20b4c59781b914aa0aa40478091055a0d1a369c4c90cb218043f387df0ede1ee44dd8b790da62cba183c817091e1f2c059801b0b52025418384d51bda134c244865906ba05046db87df181626ec4e68df8902f006c2d4848f12061f2c71480608fab173451743078cea22a441d89130d5a19643f08a07060d1f2e04a897b0ecb18e451746d394aa22541b68bd2860f29cc11a83068d6f096c53c448f812a06f62f281ef0ea2100421486410cf904d628388fa812b02cc2648135037a025449c876512990bbe411889112061804344848f102d02560de8135003616a40598bf305de1f2c4528871106e240449f86590fc21f7c50389d7137613cc35b86d301291f2e1778a4d0d121a3451e86010c1a22a443a883b0cb21f844eb824f0da7176c54b82330cf10bbe6d48ad8848722bc72741bd85de06f44798135016624e41218b5510061eb445789c90df9194618c82a885df04d405982ef0cb21f7c4dd868d037a37ba177ca4d026a090c00d86590fc2281c3468319115e12242a58dfe849f30c419186d8837b090c00d85a901662f0c0de840105de393c2a68abd0906152c24d824e8793024c046889907360f22177c1ef1852316c4b241bd8086069c2e2806905de0b440de81ee8487090c6da41398272355a2efcb751be110265268b54848702cc00d85a90486241c48b893b08121ab411a88b1108616bc183c4eb0bbe1f2c27786d4848702cc6c88d85026a090c60986590fc21f9c3ef87e9140e275c5cf89bb0f4a1a343dc868904c22d845138b7911a1090e00d85a91c4d04d6059801b0b5204d449c8307128e207448a89410c0225342e7824318a623ca121c9410c02253448284fb15a61ed4400871b0d16248c18c896f0da61354570824309a6122409387d516fa2b5402583fd14c90c1e5d784fb003616a4059830709a637ac20088b8860f04d400d84fb175e2f0c479894d128216a411285e9050606c40f78e1716fa012c27884f30a1a142c4568879107e0c1c53b88030db21edc30686510ae92f0e0218d14975f04d46da40438bd2010a183c50b0a1a13cc6f88a771c9a) (ReplayFast.packedGroup 6 0xa5c2d48db70186012c26d81f91c46343a319c1d90036251c30a8633077a1a6c0ec801b066a2be2319c01b03b2251c31c81ef0c662be4371c54d0a96272403f463383b2251c31c86e2879316a47274257914a090e1e4889083b3006c0ec824304ae148c292847d865e3474670436f8022004c3c9430b8a3e0c2c23e42578036089412141d984860b340ec801b09921a8c31984fb0a46149428f8695042219643f087e70fbe1fa43f58a0713ae1f043dc89e90f4a1b145b082570b523894387884310fa250c49d8917124a0dbc47084ef08c62ea41588d6f13421d3c3588e2b10211d3e2e987dc8e1f391421cc85b1536173c43b802508320be409e823305e229dc10287750b7210e42dd42578cb21f7c4f487e70f721f844eb8a070b5a2bb43a782570e1e38c23a7c75b11fd095e54d82f910e60bca108c01b0d2a147c29285230c7207bc3208ddf06c2004c727842904ae31bc10882f08c67006c3198d2104850f5e19a897086170c2c1eb8ccd190a188c6dd424380361d3c121475b926a243c571891c8e9f1b6c6838ca88e8323bc47488e51b3229b223ec51f061633346428623097e00b21eecccd0e9d090e0ec847d0036090c32c87e10fce1f7c50389d70f7227a42e4884310fa22c44a1893b11ea252448b83dd1c621c3c23185a9134223846b786d7199a2eb40a68b0516650f7628f830b190a333431184bf1665090e23e81d900361d041ee893b0cb21f8450388af0486333452c8a6b0e9e14944228d5d16651d3e34c8c850c77188c19b8b3284870f7449d801b08fa1d0432c87e1140e090a1eec6590e9e16a41df83dd09f607643f087e70fd2281c4eb87b90f4a1c2431d474f803611f43a086590fc2281c4eb8e4f03de22bc2e6807911d90f7600d81d90e9e17141ee8d5a8e9f134c61485c48e83147c1858ccd190a188c25f8981095600b225fc51f02d6059c25f84da88fb076400d86a308fa13ec28f87410cb21f843f387df0fd2281c4eb87b913d21e942e48e3116c2210c43e8943127623d44a4891708c60dbc277870f0e6212442d4828705120e8447086b30dae1b423a0c01b08fa1a54292852303b218e40f7870b8912377c1b08e048c772d8431d8833126a23b449b88c300f2175c385463b96c21d0442b893f1076237431d88c68e83207c47788cf117618ee5fb870a88fb076400d86a30c7619643f087e70fbe1fa43f58a0713ae1ee44f487a50d8a1724421887d1162250c49d88f51292245c548847d1c62118c4d08c8506321c3c1df85a911c20ac46b786d718fa2eb4358850902f21dfc65e470f9286245c23189a112762a44458887d1086241c5958dfb07361c6c1b685d30a1215e412f8e09078111f60ec801b0d4618ec32c87e113ae1724503893b122e1fa450084d509a6321425f8167019e02ac6db88210e1e16a447080df053e0ac4465829b02fe068c07a847d0ab11c3e48b893b0b5a241c1ae89890942068c26382c5053518ee00d863903de17122f6c0a701d1179e020827c8b93386c6c880790b9e37722e2c4d5091236dc0b38c84897f0f5c425448f8a9a01fa219c43309a910ee19a8abe886736dc24443e3865e2afa1dec6150d310e2e4a18ae3122d0d4e49d8989122d0c2600d8225865e321210ec6691909076610e81d912ca0b44527856483b308740f7822505a216a40f7801b0612019c200835303b10c2603480431c9e147c3ad4225843a16b460a822504af293c0344225803608742d681ef0cb21fa43d287e70f723054112854d04ae29641df8355091227243ad8e0509f6101c5b0879f0fae1d14385879684af0cbc0d3421d80360d5430a82570c720c2c32c87df13d21f844eb8a070bce17a44b285cd061216a425f821d1c4e2cac33c82f90a9a0ef41858e310d3213ec2928e39019e0e2c0c1814b023e152c298438b858a0e2c08343bd817e38142038530871707d414d421d8b52185409081a70b8a323c10e833306161a6466684fb1bb2003c69c8ab30fb62b8c3d3430980360d5430a82570c72179c4b2863b0b5a0c2434d8ccd18590c2618583090092130c2a5838b07c6258c1de43098a960c22185c51f0d310c260628531023e297a12bc3090a9607bc00d83550c2a15344b182570b5214c408f84d509b214942e4800f05021d0434a8d2c84af006c2d6830b0092095a185c063036e031468b430980360d54184854d0a9610cc4b18531061632142928d2d001d10ce2d68049003618542a6835503de152c4b1825784ae0c2e1858531066a003a12bc01b190a1a6c592886f0c82095a185c525197d0c26184801b06aa0c2c2198069062e10047028da688670d542a681b1058a152c14b80bb0a610c2e2a6830a873f149426a430b80360d542a5853101760aec3ff430980360c241858121143d0c2600d8353042e0c24628435383de1854034840106a63754320869a86ab1a8c5ad430786663684009800f0fb5036e06d803a84af130c1f141d99c0a12220e0c74f196d06f62f6868281672e144f88b7b0a3a14845084095828a051c14a401b860e02cc65480950c7207bc2448643037a16a41cf801b08760a444e487511c9e03241478e050a3a148402581f907fe351c0e0803c816702cc00d893d037a16a4484894f12320c1c32c87e1140e29cc27586ad046a211c45a84ef0da21c3c53b87010e6a0754264843b0352)) (q (ReplayFast.packedGroup 6 0x132415e867109da1f5e485891911f20bfc18f850705de190c6d188010ca61fc439a84f309e22fec3eb481787261f2c57486a516e10e4e3e58393057a204611f84d4872712f41c9480f96de28720a5c14b02c2060a11cc2390d4a1f2c57e402d896200b40b3816b1096136a11cc2bd04711fee473890f12160bfc28384f309e2307c2ed87d68473361411c87fa847f033414a82971b5e08fa11cc7cb0ce212d411c47fb89921fec47a884310fa22c448b8951124a35ec6f4846316aa200c400878f0caa1cd42758aab09220a1c14484ef019e0e841d189e513221ad4359826f0e0e1b4419c80a105f6053417282070db91fee3e584c91c3638c46c884ed09e613c448c850705fe307c2ed86710faf209c44a805b0f021b543968a770e022464718850716aa202436288070f4a200439a88030f1e0c7c3eb83bf097a1a4445e81d502fe14ec1a1845900e609f23ebce311c4e383c1cd86531812125a11cc4d5019a0a5c14a8e37036208e2066c0a902820332348c9171232234c485869111791f460728c968f97006c04d87c38d4e25ea3cfc913178a24822d0c6a71a1114e62d082bd0a711e5e6f987fe8f271804629475b86da2422319c9e5019e18ca1b7c00f06dd1bf60d18a8a8d9302bc71b46918a0e36aa337c1970079177e2cc85de8c870e6c4fb409b8036166404d85df8b4e0f7615e854d1c6e325c2a58df28137006c2d385990b4a0f7404d86630c7207bc2ef88ef11b624d44a2893f1202250c2e782ff00f2391c3fd836d0d8a244461989571189177e00d809b0cc60f742d285df11ea25444a489071b522b2440187b712aa1c6c1c784a11249177e04d863903de006c33184830c850bbe6fc86011b49026e1ee801b0b321b2404d88ef126a251449f89430b9e0bbc6bb8db085df12b433782ad146631dc462409b8d920f7400d85a5013625444838da90eb635ec492871b15ba1ee4067880514821a4204dc6c907ba006c2cc85a70b4a1bf404d894b05de23dc4718b65057a233416787490f6a366c157876517d50bbe6218d128137006c2d285990b4e0f7436486fd09921d6c177879311e224842838c131b822484283839b11ba22a443a883b118e026c62e836b0f521fc45fb85df09e6287453b88030f1e1edc24b8caf01a61b623c9c4c9003616942cc83dd0d921bf43ad82ef0b9e1804629879285df04d4177479391d21a86350871a8ecb06e418c8c4a8eb712b4507470f86c611d237ec93d126e283c2568d7914622a9c59746c99b0a006c2cc83dd0b4e16946c3863b0c862524483893b1bd236a465b82bd10061eb43db89890e3638c40d18bbf1385190e00d859907ba13b431dc91711ce244c487891909a2173c629463398c606e4151462f988612822e2c9270c0224822b4c9030c0224222b1cd8912791346489860112310f7600d86a50d3a1a6431781ef0422006c35286990c4617fc666830b0d3a16642d283dd066e30b46a98ab31a72003c3d387930f921f6c1cd836d182112fe5d28922879305fc463438b836632721b4c3130d910c2619a869e847f09240a18068844b106463d42238b8e12a210ec63b0d39076617f88ec832b05840b58108803707640ca838b003608940cac1d900360da40ec821d1282006c1848af90c460654319869a832b253470686950c86166c482851f12460e6c57c862309f623cc264853f128e088c0dc85790f6a1eec3de87b90e6a1ccc5368c2309e2194c23882ff115a21e441f87f909e6175c53b870112ce08340008194844709d42a1856319ce088c061823e8613087400d830912ee0f22184c21d061236d20c4c6a303110f261e48c85066e28221e4c33519090c2600d81d90ad2171210ec1d9043a0c241c5c01b0a4a148c29f838b08fa006a1c5c01b06d215a434a84d086130c2410ec1d900360da400d821d03b2166c28f85250a4613ec2b483b30cb21f7c4f487e70f72389c7188e39019e0e2c19a8d53185a36fa1d9c51f1c9d0e2e7188e27055606e45118d84804f1f9c3ef87b913d215e40138496843b076400d821d06d317bc36d421d80360874642413f82be04fc6f1423982860c5a10ec31903b2166c2ce801b043a19643f387df0fd61dbc3dc89e90d8a389c29f83c9108621f4458894311ea252448b88e1056235bc19b8335166610ac1d98e3107160e6c63e850906d22574358827b04121afc11682fb04710f2600d8335043a006c0ec859d0b3614fc32c87e113ae1f9c3dc87350766389470d8e311c4e0c641e482f90cf2135408682e50b661c6c5e643c9866e158c40784d48767006c25f802d0a72150c15d84c7076508760ec85690423135424481671b6d076600d83c919fa076400d83c90e1e2be410e85250a462534706821108f9087610e86391615087610d8623066208742e5456b8ad61bf2387c01b044a0f2221cca0713ae1f0421c43c983b2006c1e4870f190a25c457c470f83b2006c1e486a30c650ef635183bc879307644a68e0d03b2006c1e48633190a2be4385c6230d3518ce19b8335199a28221e4c63303b2253449c88f305fe391c1b185af00360f2464285230a4a1c2a1e4c63303b2253449c88f305fe2a6c3fb87ad10ee068c3fd86c51c8e0d8c18c870f079216b446f8a5911920abc5f543c986c60f22387c01b0d2a0c64321894d11e612fc5be88c917d60ab415788df066a) (q (ReplayFast.packedGroup 6 0x3f4353c6a71a4218a43a18a3081fb177c29185250c362c2467686950912120c26281d101f92cae4a389390b9e2532594c1c90b0d2c265848cec9643151c1dc47d38d4a1f4a580c61b12fd2bb603f8a3095d70cd45144ae1866a340a56ec4d31c46152418745df8d4a177a569c7e511b12a662918525002500e60078013007105160c0814509092a2e16787b48bbf3334545869d0a4a177a545c3370bbd29562b281ee8a6314c452a839f824e0e7a52ac531005a16343528697199a186c676484d8a8e01fa04ac09503011a9e1988cc68a6300b452a85490a8a14c4093816f14bd14c6353802d0a92151c52a884d0a3a14c4007832b1abd21364278dc510992a160e8858694cb09a45164a5f810628aa52bc407180928ae51582f68abf16dc2af868a94ab1a9c4b7802d0a63151c2a48530948b004c008823893ff021c0428e2309a51f461608b1c8cd7193c33545698ad22402335cbd114ad193e16089a68aa715042a1807e89a315042a1808086171a344ff8678840f0a1411d824505e102ce0a88340805b081c059851f0d4a0c2c016866a896b0cbc34e43c189a224421a9c83b10ea22a41e04307906621b445083c0847300fc01d84a884030a040e382008167168410383070472148428e84fb057a154c32787d10166270c0d18a55093619c42d2835319d2361a1a9c80310021eb44eb85c906a6389a059c4b501651f4615e85990a8619c424d8c968c9f081c18382390a3a148431985538b4e26fc24d8a5684d709ac17a437f8b4a28da183c37f040e154c15e87d11386066c18385411c6e1f14066864e8d2315042a187da893b19e471285cf1b210dfe52f82070d220b042d3837f0ce229ac24e8a45095220940d881ab15c200ea522c2c1134e2912348c2c10ff61a4252fc2070582269c2a08543060e20541968dc494ab29544c84a57938a295650889e4949f0b045904673858219ca522c51d0a42126c51d86bc893b12c424e85c706be1af40e1808093c3067c15543e787ce0d6c59449a786562ef24abcdc912a91e8629d87a1165d1fee06f8a528d2312d45df8b7b0656255a2a9cbbf01be0b0c5bd851d1662325a1bfc2c10a96153418388150252039419689e114220a9a183c03b007a0a9a145c553165d081e10385a11c61081e32b81e506fe081c2d0828b1222243c4898917060e24643e182bd059e2002145c65703ca0a2c34b86a5199a1fec518428b8b42081c1bf865703ca0b346c284c90d2213b4231884312a235ec43e89491b522dac3e1880310021e3c3e08bc5092216e405183a103260a2a348cdcf09da118c42189511af622c44a48da9114a1a245b585d30ba2200c400878f0f822f1424884ef01460e843688a770dc21dd40c98a788c9f0a4417a42078a9a0dfc2a585a10cae079410386910656193a348cdc5065a03844f242078d2201fc03e820686ff0dfc2cc895286ff14fc2cc865703ca0af42a186710a82269c260837f036606d42b38049192e20347088c8d12de31bc4378a4188be0f921bfcc730be20dfc58049a7857a150c2a08a410366269c64b4a41948217c42a18d17160202ec4268dc294830b24519cc6f18e60a540da80c500d128c651d8bd115d528ae62b8220944f0e842b949a781b238423fdc52506661a723f6c42f0af50c1e34b86a5199a0c1c4c185250d391f5e0bc853a8f1b05fc60188d0891f123c0948c8e891f152c247430786620c1a353c6a715f51a462a5854d010112f61528b8305550f7e25e8c16840f2ccc276898283cb079447983df1246253c70b8941122a118c18f8b551002200c3c78491178a13bc40486c509920e8439a891508c621e4456883f09d61f64144828712ce1acc53b870505f602841728227040e0d0c0bc8acc87bf07941ef8d65129918ee69682a51802152c3cb43df9c1a07960f289110b42371a0f2c1e50b42386a0f2c1e507bd18ce29f83dc83cb08e431d85a1109e2c3c27d89e5019e05b45e8844508a2079449289511bd2295c55541e593ca312c15e8e0b08c60794713839b0c65079623180cf0b4a19c425e8493104a1e340cb89d703a601e40f289a68c7708e429285230bbf27ac235cbd1147626421efca270b4213242ef890f0a7e166448b82bd0ce21f5c3f6869108d606cc1ef805d1601177e48b8919099215443fd82bd0c76177c3384a278472149429189eb1305193e69683dc884b193c212864893ef13b459949eb866a1c2a4c9ca6b1041260e007801313051c2e352870a8f4f003c00980110f4d260e00887da93031a94551497b848a1932383c70701411f4600a87d092af14846dc48fb866a352242dc16f10b523465b08a98803b157400e48b99b9a120a457c091176914e629e8538914b0e8c4f54873804631c242dc0831ac1215e28f84d29097074451540b3857602ca411c1d1150910462088c808e670c740bc89f88e4b023c048834687f31ccc39284910a0a0fe240bc3210c1a1a3a3e1c507165d19ee33d8b45001108e63e182bd047100b634c869d199a188c01642398f9608e433884b5102111ae4738911117a246448984d105fe0c7c564817f0382202415786c511a60d0c0d98b38872706cc4ad42ef88e211aa11cc239102e250c4928951122e118c6f486430726241a11ccd85102e0e4c11c853f104623a447b850705de267c3a048238f9608e41c9853f102e) (ReplayFast.packedGroup 6 0x25c40e88aeb14f60ab415d880d05e60be40c48dcf005e147c198897103a229ec1568aeb0576203417982f9031220740a28e3083132454489890f14d2245a0a2c46309f619643f087df13ae27a45d480cf076604a405682f3015e0be4006836d1a5504162c881c881fb2ea40678aea807f154c53282aa8073165c594402f83fa00e430a83db020a258c07e870916462b5c00880770bbe28245e8803f136a34e40c48b330eae00bc3a28a23056609340bf865d0fc21fac4eb86c5028a334c03c84f317d613c444581838d620c6c5f2414583fa00e41c48d14820b00e421d81fc80731494291851f09f6177c07e8a2303fa18540c4818315f22a646768bd11666004401c886f049a2c8c06484b9028a0412126c011007233b4159817f0cba1f843f487eb140e1e94362853b08aa0f9462c836307020dbc2aa85cd0cee21fc13b8346830707f4313852501fa1c240c185df0a3e07f4247825109f6288c60a86150b5e06241df84c90d2a1534371836307020ddc03f809d0186151424283d904fe04cc126811f05f2136405685c1019e347c43f863b04ee0ab4187883f10f224e44a689231192250446f87e50e961d343d6878f0f4a2fdc24b83a30f190c3e32e87e10fce1fa43f58a0713ae1cd43dc87a50d8a2d84367896b16f20fe4225830f15a6230a187ca0100421b1c11a85d914ee1b443808775140200841a3800102fe1acc45f846f061d112e46587e511c10fe62aa8079127509fe4b2806904fe21fa187c3a107f1093608f8bf0842303e444241fd849a177c07e8a2309a613540fe838115e602141088e3d061e29ac429882103360a62187ce3d09aa03f438484d315e6328440683810a9234dc6788de1053a1ffa108c24d09a6112c0fec0fd0e12093426a84d31392307440686930c36188c31081fd04222ad42a185410ad60c3a55ac2ab06c2067c2a74693849a1a4c1268d2094b312ac56f4a21839633c24cdc22118a10c263118308849b03f44cd85230a4a003c5108623173a0df46b58abd1c86047c034827f049a21fa511c58f003528864e4899b8a4a148c0c480fd0bbe28841b183811336288407e837700fe147c3848a229443149429180fd0bbe0b4452c8a991476004401f80391356006c1f2845f00d22bb45104ab3836a15ba52cc48901fa296428f8845156638140e6836100fd2ace19882a505560a3c13482f0944721140e6c335039a0aaa4c2c2bf008e0802126c24d04962ad2367c6cf117525ae36788c48ff315cc4a145e3866a35522b5c06507fe01f4095444b889634821a6c34d130a1042219c7510012338a1f1c04907c90ece2a3854900fd04064838a23124903f607e810107b614fc1d943db80ee0f6c26a43b3876603f46f58432876704041f180fd8bbe040430a80fd00360ecc57c856b11e606244a6851f1c9e0d8c2f1854b0a7e1e9e61483870b96108c59c45e38b9a178c3fc893912d615521d9c0fd0202177c28f81890a46185400d83b306c62d1429284fb15662dbc32c87e10fce2d6c4eb876f19a61e9c51d8bd11a7201e41cd85cd078a115415586950c8d2d6e2ef851f16b604025b7c907124a2ccc1cd8b190cb2033c3f383350f720aac5b2c1b90af12ace07e81010bbe147c291852515662d6e5ad854d00fe030c24284c5066a03645984b5b8a9604025a2c5250a46123c51843b38bbe0eca59cc2630c952cc615d82a495db06d42f9856e95bb18846904389865e0e224d8c2830362080a1c4cd2118ae188c31081fd824e28c209fc943124a1c6c4834101820203f426984d506ba04fc0fe84a9015605945e88d311a0234842198543185107f61c485df0202134c0fe8e3d1852121426285671a2d1f2633b833e8713040426981fd1852150c6e141fd8bbe393a09fc10109a6021c5798083196610ca080c10103121494291851f01fa177c00d813f1412253447982ff071207f46b5837b0706118456e8a05023e33921c4ce4f06c60e2209fc0fd0bbe006c08081890a3e26c47278e3d1ad60dec1c18485098a03ac29285230a3e13ec5768ab31a72003c3d3801117a2334c01c8b33027e2c641cd87c9005e1d5c08182ff0cb20ab43ef873313d230fc53686030c0a11c45624aed8a46118456e8a050ada050c14c4add8c46192c13f8069023e154a4d8c1010312177c28f84fb01fa393c1b18e3d1ad6043424284c515ba26c449a891d11fe24dc476839b05fe19643f087df13ae1cd44f48c3f00f229b42d9865305cd2b7649d89b18d8e068c68b41fd8912120c26280bd19cd0406292852302022e7455e81fd06f6150c57641fd81fa147c292852314420d6c2a7819f0662360415582bb1089040628f85df0912120c2628d51020207f21e5c9b1079528862928523153200442a740fd8a7a03f2353c51f010e0edc5108adc81fb1a9c07e861b164a147c2698c2904211a9e07e851f0d4d2c8619b8a1081fb151429e80fc8c571a7c19a81cb19da111c2c340fd8c5603f42698c2904222c2630d869e9173151c2a4807c8d27084434f462b8a7a1494291861b0c5633b42a383b9150918ae0c485230a4a03f42ef8693001e18ac72746938a8e1a4c41c81ee8d2715242a3807f0bbe03f434988b88c5707bc6b58c670255072631581c91642161a07ec0fd0bbe295472740fd81fa14f46148deb0a4614942a4861b19da151c55e807e81fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c4bb80dd003606245048cbf12f1049669e8cba81bb037400d81250256051472441578be6192a0a2c01b066104ae0fe801b01ba04945c08b2502ae2d3418787cb005e02140c48bc1066226d442b8d4d01be0a7c220814507ca13540248db7104204ac633864b03e60a6a198c44709a50c3e04286a707fa215a0fec12500362b720abc125003625da092c0dd0312006c1878125066e2afa0a2c02f098e18ba092c01b031203741878157197e2c9434e83310f9618c407389b5094605142e383a9079e13542b781250cde0aaa0a2c0dd0036062418780e7136a0e3c65f8b25066200bc0a285ff02ae07f44dc8dc68663006c06e8189061e32fc584430f801e29120abc0dd0312006c4b787431489051600d897881bb037400d8b4d0289053e03c8e1a828b006c0c480dd005e051455f8077185a0cdc6df414581ba006c1de40dd805e359406e8db4827f186c690411f81760e2a06ec14509da196400d84c91aca00bc0a2814f124a0e2447a80dd0c421a7c18c842b010a25244a184630f961f844e084eb09de04fc0ab811f06c611fc057856709a6345c223844106b2130c697411f89a21354269811f07fa2814559806882af055c1c5413f88c61f843ec82870512275c503887d108622c449d8331027e0fe436385d31a7d04fe3f087c106ce04fc0038781061d04fe1b380070d5e1dec4ae8411041618142de40dd9aca06245998337027e1e2406e88ca827f006c0c48d65005e053c1c48b33066e1a7434f86370bfe1f2c3f387b901ba130c5438943027e26741f0414f805e3594718814509da053a0c1c5490ffd053e0a28d65071214f401781830312006c30d869f066e2ccc2a3839f0cba1fac36287e11382281c3ef87e708560c644a488f510fa210c4588463127633d4144828709d613bc1d988e10dae2e5c53b86d106521ba41b3855508fe173405a8c2f04ee09e4325895d08aa053a1d9c69f066e18ac4b0439f85660ac446588e11a6e07262a48ac68307252447a887d108622c423186590fc21f9c4e0876f0b1e16242c88e271276238435687d909d60db436b82891c1211fc36880290dd21aac02080b4828b35941c4802f0992209c44a88611216245c48988e70392244427884f303fa051415982b1117a0e7c469414585fe19745a581450bae060c5db41fd83fa245a1cfc1b31a2e02ec34841c9805e245c47382ff0036186c34f8319105a22f429e81c91a6e036469443898312006c6908621073e28c21b7c1b30add0cc632c87e1140e2a443f586c50fce1ee415886d718fa016c3c0830f1ade2eb2187c7df13d214240a78ae308b108f611e822084ff0e8c13f414f8fd21e943ef89e90a122ea40a7853a81bb03745984309806e00cc64f886484ff14146074263806e00cc3668864849b0db4356800d034602bc64a41e5920a0db449c418980360c220abcdb709a903f617d86b080371494291801b005e260c6b289f6807f27143c1402780662b1200dc02f0a3e055c718802f0a3e00fc00d848f03ca196401784fb0a3e006c247803f03ca055c0138d850fc21f9c3ef87e90312281c4e089e313d21e9401b83a11752033c0e68b6113ce0cd407e84ef09da033c2d78d2d0a7e2384155893b056206e4275841317220072013c02f0a3e006c24781e5066a209c44a88611216244448b88e705fe196401387e10fce0e8c1d08a0713c61ee427984f10a9615343ed809d1a5a14fc469890f05621ccc0154027805e147c485833509f6009c32c415786aa006a082c04907cd03f604e854b00fd00fe2a2801b8a4600bc311801b005a1c2c352858d04de099c4e88587084a0f4c530401b8a3e00bc00d83d71c61006e07e851f005e04140f2803f003613ec26483d702ae19643f087df0fd206244f487a51b0a2ea45b089c113ce118c3ec84ed0146033c12888f5050e0cd456682a501a60aec4654157904e225443089131222239c48b81450cba0ac415988d3130a22f20a2c2ff0fc21f7c4eb873513d213cc03c85d70baa29dc0ab87d909220a24143814482af1c04329847105de08340ab4105805e33f46da802f19fa147c718802f19fa00fc1df80fd003613ec26481050cb20cc412684630fc21f9c3ef87e9140e27044f189e90f4a279c6078ba9186e098c7128b6108723642131c0cf04a225244a1893b09de0e8c54885e3054a0aac47082ad057606e420988d11195093644a8913122e243c32c84390fc104160828552828b0e844b3403f805e147c6b28e31099200bc27d851f01fa359401f81e5028a118c32c87df13d2389c5368d84828b209c44a890b1226244447388f9122e0bfc58c839b0cb21f843ef89d70e6a27a461f84f30cf2383c2d985d70ca60b9c61c8c30807f359401f881d005e359428f8e31007e359428f80fd09f6118c32c87df13d2051201fc331005e359428f80fd09f6132448a88951216244c48888f9122e2c6432c80cf0fc210e401f890e828b13b46fd40fd8a7a00bc28f84fb1aca03f45118549109a04140a2881d03a2348c4d582ad071e19740c4c7df13d2303c718414591ce245c17f8189055a348a082c623066204a451682f304c631bc22f864b08422af207ecd65005e148c28f84fb020a051407e41fd8cb227642e440fd8392207432c87df13d203f471841c9922a244c473890f11a6245c15882ff14d10516017851f0662) (ReplayFast.packedGroup 6 0x200c3c787b7092e285c4fe47f1871619be2a184a18a8201f209dc13b003623ac2d084a08ccf1e3c3db8491092e15e40528666827704ec47485a111ea23bc47b87d311da207c44688590cde12dc472850707361a84609860d0fb61e3c3db84970af2033c0dc89908fb71fdc414824f9006093a337c7db0b421fc40ea87d3027616846e082bd146e026c4278b0f0cdd1fc625088ea8fb70f6c46744a189c223d209dc7d3095a0f6c3e984ad11da168447a88ef11ee0f74478813b0b9e11d41b18555134a1ea44dd838f094213ec59747d3805a23ac47384e50b4223d23d3cdc100591866472853d11da151447885cf111a21642a48547013a233c01e88f314e20ac41ac836b06ca2d2c1828028887f10fc12c86d88b9313dc27a8a77094e10543454529973e38ca0b1c2bf0966058a268c5470a9237ca0a7c675029d07ee33a85c88263141c53741238c321e9a061c12314bd01f6061807c823b047403e4119823201f2091c12300f90396072807c817302e403e40bd817a01f205dc0bb00f904a6094807c815302a403e409d813a01f200bc017026104b600b812c802b005409640e9802a03a208fc11f0a52149c50881fa823f047c59081fb854a2054708411f823e0eb4724411f823e0394268411f823e021442484a31a6a325c4c084c6823f112c06f89f1066e0cd46a78d631a6a150c0e9811f00f906b60d681f903f6168c02547cd926213f4492478d82fe232a3c1c815114e01f23adc46314161972338c463011506566018cbc83030a9c0cf8c96812b013404a41098192345a083c4bb0ce1031e1528109020e065406381808b270b0c2c946c995161c6a313c01b02fe238c15785a112a2252c2b1802d057a0b3c37b85c50ad2010436480fa8b8b12dc60b42c98ae2006c2b1802d0b420f6c25684bb096e1714164894b12a20b1c16787b50c4e366a328c17d0a750b2600d803d0ad20e6c306860b0c0216842b18da90e1607546e082c9105219442bc8627837229ac31346518f72201441d88a910ea093e1278a1c8593141c3fb87f10f1e1edc4dd84970af2287406782c9037219423abc4ad07b51d36597895509f60e3c689474589da22f2385c03d00591bf60e585868dc70ccc00746a78b4207d2349c52712e91a462808b2e8d030e6c6308a6c8cdf0a941518845002a074a333c0d3159502b6056807c81c31a6c0b786988077038401d463b858e0a5231bcb63194d18be46e85cf11b1189e6258b0d132114462888b548c4b18943138af5001d18ae142864a8c3f031415d82948c2f1f342f040bf817e01f22f9c451073d178e28087a0836b06d414940d98a0e033c53740a7857234dc69d803d0632253c69480d9014e233414a82f9105902de07c80fb013e02da2efc6170c32003a2c4c919005a2d722b5c667094515761958c928aa7021464145338a52003a060c0c100f901de03b896f00f914b615e8c97010605ac0e98c4a8a4b150c14b853d192e029c70843258c1a0c94345424b849606da291c55d1065020625484a30762131a03fc16f15ed01f603e808100fe003a08dc11b09b1147e2728918891f187c30e800e88970aec5bd4441995a267c6584439866a0cdc510800e82c7011c5c280df154a058c5c644258a222d1a1fbc68904c21a32164c2c111b908e619b800e807f120c242842715a9003e51d800f06322f44155400f88d6282401f8783056208e46a386610fbe26ec00742399aca2ccc00d8a24822b11b4288811509220d441fb403f83aa00fa009cad10b0d0046658851115cd003e0098011001e1a3450e84fb047234e207fc42501fe091a04ac2c915722dec0b0809488431e7469b43f187e2180c2db43598cbe25cc43b423f913a006c45a40ff88c2019c14240fd87f2006c1f340ab85fa03f201ec2bd0a7a03fc055880b117200f20e2ccff124900f615e853d01fe02ac405858d146e12b444980e9054e073c2a3803c81570af407f88930fea012c2c68a37095a2a3c3e9853d1a76072c68c82011362071418c816b0a8a34a406780ab067208846a08dc505ea161c5a882f9071e08fc43583590d1a21ea1acc80310021e3c4eb8a9b06b108fe4928cef133e125a07fc2bd151e1f4c2c68a370a7a07d411f80ff1a3210840558d2881ff07d429882bd146e38dc07f82a713ca10e40e8843b82ce0ce221cc1f50a620af415389e503a22c3c26a423f857a2a3c0fa85310fa6163451b853d047e108421d84390936148442582a688770af454781f50a62204221cc2bd109e2c3c62589e5039e1e5c00b88448843346426a84d9093611241d943e58a0e28744cf8c0e87132eec00d83e50712242a209c8ed11ea2a6c47843f990ce25421f3c9291262173c49643e587122c7a1f0c481199d0f6e2d389be82bf051c0af818087b3375c03443d3895a28fc4c341b5836a01a21ccc3950732257a0facbe916ed07ae26e891682170b0c06484bb12fa19c40f581f505460f4c08543d786fa122a1e9c19501290ef637e847e876705b41cf43a9936e19621cfc52d003614ca1c4c46508c6246a1acc929194e24720ffc1ab038607fa198c279063630ba187c1a30ab107f649984e112a107ce2b3848883131a043188682828b2934597412b841e16ea06ec9190eb624f201fcbd1147600fa017c2f9041a0b8200dc01b01ba00bc580802c81bb03740178915103a)) (q (ReplayFast.packedGroup 6 0x15621d5c2bd07550fe62a583f88827069c2a68319146a01da1fcc54d00ee04a42ae84d91682003c662866887d312b43858be887ab145c36c84151879069e0d3854d080213642a5812887730ee42fd80cb062a12242b68298877319bc24483830ea107ce51785fb0bf2032c0f9838c81c30384581800e875f24d42b188ff10d624f21d5c2cf0f6a20041698765196d0cf631080fd8dc61a72024ca070e1e1552009c67500922cac009887b01fa21bc183c4b706fd0a760168be8802719d40248b2b0026215a038c46d0a26034c24940498cea0eac03883070fbe26ec03d8049137a0cdc14e430787aa03f4437865d05661c2442640fd91f219d41fc80fd165619643ef89bb060e0cde1918b3c860f01c433a88f907f21f7c4dd807b0fce1ee44108049053b13cc183425f8af2097c2b9424f857631a207ec675067a03f44498013005a11d407e8893002600b425685cd03de28da07ec675067a19d407e82bd00e20e6c0098a43003600b46e083f9109a1fd443a88a9126e176c3508c130c1a0b24127862f0eda199c02086aa81fb141c27e80fc839305a425e40b38a4e14ca052c5d7165e32dc624895480e3004c2e7403b88da2562009c0a5112619d447c83f9002600ec429803d00e22caa024c5d90baa24da01dc8f9014a224c0248013077e17342c882010a8e2c541dc803d0075029605980a50392208c3e982aa8393029405980e70b060aaa059c0a5076e19d418c829d001e0cdc1fc81c90b1a1644595862f10a602cc32f82790fd61b143e441c9814a19d41db829d001e0cdc0248013077e07240e580ff007a1aa20e4c0a50cea0edc14e800f066e0fe40b3816f01ce0c6415382ad09aa0f9c28081c8853b029418c80490b9a19d412881d1066a099c1fc829d01661f4c32482a70ad61aa2059c6750b2202cc2c68b2a816719d4429865f0fbe1fac5d389bb0d8a27d433b841b01660c1a14ec0a50cea0cd41fc81d1063213ec24f82a7055a072633a89f3053902960248013077e19d4100885303920c6403f879d095213ec05285870b1a2cac32d87df13760ebc19a832b07f22d5430c43af89f619d400785270d1a0fe2052c5cd009207243ce84a5095201fc33a81d10afe28446b184450c8e029435441c98cea072414ec03d1655072602481c90403164437e41c9802619d431788530cbe1fa450081c9095228a44b0833c8393033c06f8b8b1099012633a861b07f200f4595848f0092224c07385ff1a6e214c32f8b2d0fbe0f9c4dd89cd0d16161453f40a589da12b443d4049807a19d430d83f90bfe1eac595403b8cea2cac01d83f90cba1f7c4dd888f0cea2cac01d865d0fbe27a44dd80870a92151c024862f014a0a72024c5470a92187433a81cb0b0e113469b80cf1c3e32c40e4403b8cea214c1598549109a151c5638d368027173443780130c3a212c01d8048814b0a14122823b040e0bd418c8129195a0f9a024c675075619d434286a88077004c437845d075e08042c78593009213b41f484b710f5004e2a3886f0b1e0294009848f150a003a009c58f0a9219d41008853007a2cac01d865d0fbe26ec00980c3029a22e444986750402214c317829d075710bc1fc429d8fc2275c20d86770fd61b143ef89bb0cea104c5aa831f0a322e9c19f8279060d004e18c8337053a004c1fc403b8cea00f4595803b1172224c1008853054a0c640b7833702ce0fe466e81c989aa0f9a0bbc48f1422161a052c86f071e029401d88b9112619d410088530b2619d4595865d0fbe26ec4f4808907ce006c1fc8a1d06322cc2052c38f10de22e444986750402214c317884d007a2cac32e87df0fd226ec4f48a010f4a022401083e700360fe4283875b09e6125c248817716c200cc052846f0bb61764014805b0ec21b1a01dc8b900760ebc1d581c9101a19d41d984d5067900ee2a489630a8e00ea4b1c58f0a9219d424785870a8e074470f800f16820cf245cc549117226a41eac4ed10f508062e682b90073072c679858f163a34640b5800f091e099c100803907aa192a4b0c5210a3a003a2e7c9350b9e24fa47cc675085f006c19ec4e107cd05de49b85d50bae2284419867509e6016c53b878102ee11642178431011203f20bbc8a110da24dc33a853b09c205dc1f3801b07f2105419e48b98a8e03923e9c3b50fa50d4e15f80df1a3101c6283865d08361fa43d28b610fbe26ec34489e90fce1dbc279835300e2181c0458a0d072e20ec49b8471092e176c3688be70de203b406a43538cba1f7c4dd83f7111e0c1e18389370bb60d4a183c5d70b9e0c1a24cc51b0931224e49085cf123921ee48985cf121d21be48185cf11fd214e427885311c20ac4595803d1b82219e01681f490a7213c317886705622cac01e8dc1005a214c487486b8d422472433c62f109e173c1588b2b007a215c6e0891290af11e4016885389ca0f9a427c84f0c5e0abc426484f91c20abc465484d918e173c461484b8b1e117432348499092059400a48499c3e05940964845947a182c64848218c1626ca28bc51706461a3240ec2bd054626440b58cc8902b15242a3807c901705ac07447f78a9a01f209dc03d02751f5e28687d68fa71524072413b8fa604ec40582bd0b3228dc57e86a50fed204607283d29017303409d47f7895a23a447b850711de23941cd813b0fea14fc47847f5965e) (ReplayFast.packedGroup 6 0x21643f48a010fbe26ec18f868d09f601dc43881d5011a27c406f844b05762ee40e784a91a6a058402683b50176040a046c031006602320f0c0310fd228043ef89bb034e220401981e1089602320f0c07710e20c64195832d001e0edc3ce8a350951069e430801b09ba21a2049c033006e125c65385070b9e2202047c077007a21c203bcb79034e21b43dd877100ee2194049808f006200dc0f08673058e21744e98bc910c107860498b79034e21b43da8a07011e01dc4328571057a283c0f089d30962068c430898910b9069e3de871d00ee2194049808f0ae200d40188a4f10aa069c0ef81a303c32ab415e89d31385069e0478093055a14e433640f3960a02ca06bc2b3017b00c4019817f078d026e15f87fa811f023c049c879006a00dc1d4408f8d4a2204047886d006a00dc049860110ea15e42d0887d110201dc43285710f72201405e885916aa2e4c27d886907d2026c51b40bd80ee21942a6854b082621a4280868d063203944f240938b4221f401a80370af61ed43dc880515921a2c344813b063213ec2808869074e069c43a408f811e1a94440408f80ee21942b8808f10d200b425680930cca22ca049c07710ca02462568a36811f140401a8d0d0a7e21d2046c51310a101de046886900ee138443e407780ee168443c4077811a21a42368076811b00cc01b801b1102023443c8507162d023600d8881006a00dc283808d0f221e3c3dc880313fa21d45aa83f90275023600d88810a0e00cc01b849680ef1e2c61b406f8a86150405e406d857234dc268829480d7021425e40538b4224ba00fc04f003e3094022404f809e22b40358053113a00b4036889901e6222421d8b610f461db42d5825680a7014c27088b080db03cc444804f115a0b0402788ad01e6222403685a713a901b6035804f115a225401684dd113901ae027861c80a7013c313405189120e0c0048298809f013c03b83cb0122023c04987e90fd61e94362853b0e4a0d1417c8319049e112c44a889909ba08fa027c0f3111201dc046808f110a0f7c4428077011a01ac047804f00a22244108836d091a197c3f48a0101f603e405b809f19a2035a028c88501e6222415c8077011a01bc036806b00a6023c0278051077e18bc0f08ac30cbe0a5c3f087e70fd2226450387b9140203ec07c809f0695078644280f31112072c69d8d3702d633cc0f0429780ee03cc046806d00a6023c027865f0fc21f9c3f48a070f72280407d80b7015e1b9437582970e261d4c0d1855906e200141d081bf0af118be4428077011a023c1e587e10fce1fa450387b914021e9407d80f901620d2c44c8b61087713f411fc507047d0d2e035806d00a201bc027805301e622240678d371586123406b89c50dde1bcc0dc870d0eaa15e41d28005069606a42ac43cb80ee19721b6c077011a024c1b683cb0cbd0f7e450838b015e2852108c88500ee03cc444808d011e084469b80cf078f284c07c421180ee095c3b7899883c301dc0798889011a023c0078d2d038e0c644e280cf14ce322c07c407780ee22d400d82b3110a078444c844b13e20cd45908d6312ee2e1c0fa41e180ee08fc047809309fa078203bc08f012601dc44c850703c314ec52587a280ef01ac036805100de013c02980f311120acc44289f103962b0c15687fb038e06e422583190d0a023c0498a490f720b4c45486590fbe1fa44dd87a5139e14ec44e84fb00ee10ec26a40f381e622b432c80f3115a0ac43f586c50fd228043f389e30122023404781e103720d1418c82a305560aec067821081e718bc1e380f3055e22146e08895005a139444e40f3878e0754079872514ce0be417f8319111a1b0c625819703a6021c13484bc81e703cc3a54243803607d2079c76d0e321be4035806d00a201bc0278053078e2b0c048808d011e2ecc0f081a303720af44c88297019e02bc079888507be27c412144bb86ee120a1e3c03d115a12ec0d182b1078d18be2d088b08c4f168445644bb8976187601e88ac89770ac425d80af011a023c32c87e90fd6280436280fb110a1f8c17c872489770ac432e87eb0d8a319439243c78cb626bc5d942c992a236a43fc41bb985606ec2bc843d0749025604a85a7146e00f42d083c7096e12ec4a2895109c224cc04a82c70096169c2b681ff05920fe42a5807d0c7612246d7899685930f1c25b8909127a0254163847914b6252c16486c88c3321e441f895e8bf30e6c3fa45cf803621a21a7c34f0fb1164e4f8884116f516260d882970b0b152c03e456d8a7a1fc4016456b82520bd2299c2b3119914966e18b9d09b1101e14387308237052408d8407015902f605e8486814b17540524519995e18341908a62812b00f404a82bd0b8a162204ac5a112a2025429e84e112660af401685250ace07f63378488812b00f404a85a11b0e238c4a881fd119a0abc0bf89090082249c4a2839b09c224cc44b898b0e360f7431341fd9b820f1a04ac09503fa0f1e2d08d8683fb238c48488cd008212b41e384a5019e144c37b8a070b4207f423a88b706c62544614885f07f2390a1e3c8e312122334020838f08ea0d8c01e83d3019e0f1c3b986ff0a2705fc15780f8897b0bc4196832b001d10e606980d112bd0b0e21c8d3a820f0b0c083449f80fa0a52237c5490a8e01f40c1442f900609ec1ea84e316d90ef650389c1077a))) (q (q (ReplayFast.packedGroup 6 0x249400d805308da1f3435285a70b1a23844a18dfb0d021e540dc86ff057a2644067833311962f8c0fa43338082144a070c6a501c2188431180b304390386352869301c10b46041833314550b2e0a18848842f04d45a886a5042d04d616581350ad607be01e8632826b0b2c1d5801b012a07bc09d831f05fe13ec01e87cb005a35dc0838601196e200c40087b713ae2a6c6bc82bd0fde150c09a8c970a5a1c6c6648957185635bc415809d0a1a0e62165c70b058219d400d85a7012a07bc09d831f09f60b2c2d5804b074e153429f854b1bd626c4168807d062e20621d3c56b003602541d3803d1aed0e9e00d809509f6180465b8801074e15b46bc41ef8a62085c08d85cf0d32198c332863903de163424381811b8217b234cc2bd0a62041c2e78699033e00ca34cc4fb09aa20340948547192d173e298811b09f6169c165866b09aa203435e819f13fe04a210bc21715f90eae1d588d48ad724841d5c50709fa025400d8052842f15ac04a850716a213ec2c685a50b32247c3e5802d123a085c1d589208ad7006c270805288fb010419881c90dc5085e08d8d150a9a177c2f482170a96172c2b58c5f12f501be1c0806e88a30afc56382a6858f024c39641c98de2069a0b6c50109f62d4c5fe890c81f30c0c4458b4a80a700f449580f91252168449880530d4a0b1c46b882f08a2169447e816d0276283c15e81c9118211f448d84ad03e911f60bf82af05fe13c4279847d0e961e8c1a0834706622f5c18e827b0bb911f61cd804102fe0abc37c876d0f6e2a7c2898be70d56097c0d28030839316846e081f482db00f402986a5059a05b40e4445192a6014a1e2c29505261f1417a806b019a050400a812d01750cf6285850d09e213cc2ee4053812a195c029893101f20b1c01e892b067a0f74496433d81f20eac49442c78cae014c0fa82c702162302163caa3007a0b1c19e80f9125224ac3ab891b0736114464e81a309120d8c2ac87a90f62262c4f487710af20f140dc853514e9114649580eb0b56012c163833d0eae246c37e8931073603e4494882f0b4e1a940ff809516a201f43508c13103a18340dc85cf0f6e15e219ec65711fa2bc459340f9867a03e4352809481f311442cc81070a7a1144460859902fe11f446b82af1256235c3428657105e0af451b89d50a86325c578891b16a2033c020839b01f20f1c37a46979ade029223ec7f108a3243437e84ed12610cf62cc8afc839304ec34b833d0d3105b6197869b08a227ac23e816d03911bf632b8052873f021c041839e8def30d40d346e382fe0abc2898d3301f51b764a188c51b56236a36cc2f704d228aa1e9c0e5192d091e57f8475015e35f41e940ff8d4a25fc07f8445048d1b563ba80768c57021c310862a8da303dc5cd46b39a861acc05b46c98356327235dc07d0909160e2a4854701ca059c0b482ab0b0612a235cc5f517c11ad627d850109a624ba2f8c3830be11ace374808e8d63232c3c6804109c602da11cc33504711abe4718b93119d1aa61a2822f07bd122e25c848a8d3b3264475452582521492339c5410a8602ea10ac215001d17c62f8856e8cdb211c41b8601107514be0b3814305d614ba08dc66d14ae046a336c11b0032049c0418215865a28aa08dc127023613520b7c94f0f66251208dc21502de05b408d8c04842b1d0c0b7812705ee030c0ce8b43024e35ac244816d02de0a3c154411b824e0bcc62b8401042a046c03446698a8614fc0614667869201f230ec2a7054a06e430e4649958e325a323c5d70baa01da31dc9231c2e13f400d892e8c5f133c1e584e3011d189e4958a6d11f9080e148828f0405187618c8cd68c33078403b45dd81ee01da027c04f0c3110e602785dc806300c40278438814b013c05243d58062013c1ea442f809e00c4217443f809e00c421f45cf809e00c43ed4529809e00c429445c98062013c2e440ab809e02aa1ccc031009e0e6208ac04f006204522bdc031009e31b229cc04f1a7d009e027802685df00c417744b1809e2e42194c0310651129e018887288e700c4468443b8062013c2534415809e00c4660410f8062013c08744138062013c20a43df809e1cfa1e5c03108e50f1e027803118b90ed601888ae805300c402780288057013c018802a803b013c018801c8753013c560436d809e2b321a9c03117290d2e0278b96861300c40278bac852f013c0188b6684c700c40278be4800f00c4003425780621ad211fc0310d5d084601886b283c300c44b341df8062013c4ae41a78062013c36e40f7809e00c436c40d78062013c35d40758062013c03a40bd809e1ae2049c04f0da9016e027805a811f013c368408d809e1ac203bc04f14ed00de0278aca806b2a9c38d4033854e202c1514031811e21e401b8855056202f40478879006e21541588033011e21e401a80310cb61f9c4f181df0346042201bc07710e234dc0478879006e035c4284037811e21e406f88650cb21f7c4f480928067023c43c807710e200c40198861011a21540d38851056619743f387df0fd21dbc4f48a01061203dc05781cb071634dc43680e7006e21742478d26834f069c046885510c201dc43887df13d20d4c1844037806200dc5e441a7811e196443c40bd817a2142046c861011e21e4131808f10f20ac40464161949a273a046c08f10f2197c0d3888103c2) (ReplayFast.packedGroup 6 0xdc11782b9078a32543e2853d0a7e24ac597892c878b0c340668ba3010a2d0c07383c5095220542e34223937605b418c853711d627b434e830d003e00dc34284fb16a208bc15c843f0d5632540658ba3078a21240428583044510fe10287bf131626ec3e2853d0a7e17b449543c5819a29645d1422f852a0a940668165174505b600f8337006e230429b868d0d1608bc0b68930845f05fc029892f0566007c417865d176e1fac18186c5068a096419e416d82fe014c49782b30cea19743f586c5068a0d0421f822f0e7a2a8201bc53711d60aec01b8a330a6216140fa4037806e0aec29b88eb02da0c3412783c482db00dc029892f125219643f089d7140e0aec49881f501921d7c3ff854d125900de15d80eb003e014c497858512621a0432e87e70fbe1ee44dd89e9066e07d423c870902da1a3418c844b163a00dc48d4585857614dc68d88ea8acf0c344ad4537803e014c497853705620acc46b88c10ace014c32c892e8acf1a143f387df0f7226ec5aa84fb16a2037c4f884a91a6e06e41c7857912550f66004861f07b10cee18f83b506761c0c046822717dd06d615d80090c3e06d22acc1cf0ffe276c05d453780a624bc00f831f13e6014c497855905fa0bec18f8685105e2d44286850b0a6e19743f087df0fd21fac50389bb14021b14564834504b210fc0ef86e50e5201dc1a5890d148e230405b8567044a24a22b3cc210bce23f22acc31f135a2edc5aa413f85fe2edc4f9401f803e24a437e81f50cde1bf44988053125e007c4948933027e24ac34c855903ea13c427987eb0d8a1f9c3b78681105e0e2c24488d707020dec47e856711820aec69286488acf05fc5f58331008203e418e8cd90bb9156637e81f511d6007c49481fd03ef19bc2b381f688e30e0c0fe43998a8614f43398ac705760e6200fc01f121a13b437e893087cf023c2bd86e9016903ee0bc86f10681007e029892f0dfa24c4340865b0fc2281c07d80c9003e0be414c83c383462a742ac401f81f60324029892f0dfa24c4340801f0cb61f844eb8551126619e42e683e70e12122461486150b961f1408440fb80a624bc37e89310d02007c46b865b0fd61b143f48a010dfe11e42a88933105e23040bf80f901f62d2c3f284f309e217341f38277011e185437480b7008223f4238887f0b0a122207dc6fd1262014c49786810cb61fac362817f01f21fa43d28a010fc2281c37f8479105e0be418284f10cee023c54b85550eba068c1e182990cce0dc200fc6fd1262014c49786990fd61b143f487a51402075437f868109e613c431c83630786122405780c9118205fc07d80f9003d18e634c87e1140e15542ed86388787014c1df83630912393c05780c90dee01f446080cf06be05fc07d84a9078628e231cc82f09e613c4046872b0d321fac36287e1140e075434085550ab219dc0d188a312fa18e237fc5510dfa15341f389310d0224cc34c87e10fd2281c4eb8a010aaa01e41b188eb09121bdc067832f13c11bf66b289328def02bc0648a9511810ede1db83f48bdb24cc285892d0c021a2c5d085bd12aa15d412e835107ea1cec1d443018bae0c045a54359890607d200ac14300290b460b482d0827f35940fa86f70bda23ac029892f027e359449886810cba1f844eb853d12522a6c1ac82f903462d0c67c8a1e8bdb35942f646f98d46277209fc13f11d6272c2f6c53d126224a434082ff0bda1f844eb8a9b0def151449646f182b205745d445c990261722313c0e7095112ee186806c88e312ec35d403791fa014c4978c23105e24ac3138b19073628f423880cf0af206e401b82a90572235a355c2bb13da033464a469b897a0b2e16582f68d331a042f645d98bb20232349c9df0d751a06029892f0d020ac446b468197d2014c49787f112520acc46080c912fa068c54e86c68a532114294466585960bc2331c97912ee08e231cc17f118117b6029865d125d173e4a2801b12551696494801b127902d623f8e090169163632e87df011613d42ee40518cde0142089c075022515b62bc825f0ded15ae1b2855480df12e40374531870622aa296c86312ed14564e5861b13ba0804226823881b7036c254451380ea1cb225bc6bf045a2a5a243c7b510021d320bac175064607021e3c5170a2a03da1dbc2110ef1060e2a485470176060a07ecb0b0d2602cc07e437f91f602ca080c3b70f3a12a2070c5a101b3038406c81f481c31c2c06cc0d9124a0384256837e81c3036449284ad07b623846e088cb120e010407084fb1a26261c06785130df61dbc1c7890711c212b46e088cb1712301a070cdc11196036449284ad01c20f6c47082af0f1a00f44a18951078e2cbc0808948878f200c123c6f9048d0406256803d0a9a120c2a5881081b300f44a183c7096e03844a8848d17be03640dc810081b32644625831901b1040601e8943078e12dc48380e112a2141c2468d9502021a043dc846d100a24c450e83f91bd10f1e6e088cb01c20f6c47082af007a250c3c689510a0e1234421837f120e2f7c02083c70dea1dac07d8ab7180d10c621886d08757035c3c043a78a6207d21ccc38b192d0386070801b073212dc0fa439995d2169407040ff832e074a070c9810732241c07089250036014c23687cd074e250c6fd87910f7227ac07f85ff0e350e9e30d8b01073e03fa1ccc90701c2)) (q (ReplayFast.packedGroup 6 0x363413a857d017e0a640a180ac815325942a6854b0b8604743fe4099924a1e2c044408784be1842031c01b003e13ec0598b591249005604c832f0036005404180630556073413481d105e20bdc2a781430259018e00a8087065e006c34d826d0432348403180e509360d6c1ac4063802a006c043832f0d3609b40b2401580360cbc00a8063034202a2074c0131695018e51580630cc9005607480148217042c4a14107805a006c061cb4f1299005619782ab0036030c083819d002a0bdc0b48d210c6212d2083c0c3065e0a9400d824105e20a3c6378cdf03e9030e19782ab033e074c2bf85470b02030c6908ced088a081c32540fd89c2250a04cc099065e0aac07e8b3518a209a4120822104760cbc155810703e21504334800f0c423484222864a81fb0cbc04c82ab01fa067413482ed145503f619782f702860264155801b140a03a40ca80fd020e02cc00c8b1b032e0054642856f010a12a425183cf077503f607e80990286281419782a50556006c043808304e20994096840d051a079c3208561085231ba0f3c64b0ade108c0f38461079a12920f3c42310fe11820cac32f0556150c083827102cb0e7c69041078a7a074a074c32f05720a9204cc32f0036026416582f081330264197801b00c609b40ca406394560884031884881330cbc00d80a904320262054cd710029026604c80a91a4203a40738621001d03a604c801b065e18e453d82ad01d219743ef89e9038a033c00d8ca7003d03a6016801b169d02a6016801b065e18e453d82ad019e13ec0598b4f0036007c32e87df13d22d640e24099865e006c04c81651a4202a400a8219033a02cc1558a7b057603a2054c32f03ce0aac36c832f03ce0aac04c801b020e09a41788143025a02a412181f70911041e19781e702ca348404c800f088a07b417881430a7a281408341ed82ca348404c800f088a0cbc0f382410a7a041a0f3c32f003619240b281959a420e7c2a080e482cb02641978165032a079c6448a2a83cf006c424806302862c4c6284195865e0aac3108ae482cb0264197801b02ca0056178801505ed059604c826d16ad0266197801b010a020c04c81650d36068410a4099865e0aac0ca8d2110b605a404c4195805a0cbc15282ad055606e44a685ff032a030c58d87b31285065630d808500320b4410e832f054a0aac04181d30c62321415f81e7008a15bc1ab888282770d8c44d410b805a17fc4a682a505560ab43694107854a0aac0e981f103da192a070c21b0656363206cc78d03290116016894d03aa232c15989250036007c236878d0f9a19743ef87e909c6137c26e89e914021e9458880890a760e3c04a894314da11643bf87810dce1b2c02280b6812b186c100403d821e0242016c03d0b42219c6e08095005a16841ed83e901b1025601681ef0216041c09d81ff012a03842d083db01b213043f88013183d038610b80e083ff260401640498036007a016c5a101b2066401e810b03de168406c8049012a0af4083821719d2200440187b710121b14716813b0dba180411e802d0aea0b3c0dc83af1322312c40e866f101a154c54983b31b5e1b020f7c1ef007a0c1c01641ef860e1a9a085c03d021600b4353410b860e1684083810b009607bc3f882bd0b4e07fc2a5807d09122a4c6d78386847b161406c410b83de00f43d3810b0d4d024626f862e8093168406c829d0092166404840498b42036414e85a101b2195c2568dc10092236c462823d07e61a94507423d82fe0abc083813b1866091c3a540498b42370408382bd13a61a9404a80490e92121c3198e2c80930254083813b063e02546e080d907ba041c09d8013009223644618dad126d066600d8584826b0e6c212411b833208f2083c61f07f20af41d385c50c3e0e9c08389d514aa11d2083c61f020e046c2a1853d0a8206046f9852509120e9a08dc61f074e046c09a85490a8e04a4160832b168211aa160ce41145504d6083861f074e046c0c0813506320a8c0cf854f1b82332209ac61f0b42036400d83af042e004c04a89ef06161ea417c855703461b0a083c64f06320e9c2d582c10c3e169c4ea801b012a046c33581070cce34644f787a90d7a067c2d080d9026a10ac2648479168204a417585410026256c0d1834d0aae247449a85f9126d0d362b488ff1206157c1a6855a8ccf20345a0464f8c9e0b0430f83a702361f4445382a5145604a41af8db30f4e2032324ca2b1092018c0a1899a8c7306741658b348c3f161407045ed8a96381a2f3c2eb01591616270801e884b109465643d187a224422c1c54b07a50e9e2d083a68a6f05e4191834089ff0d8c214443f827623ca1f9c095129d0fbe1f983ef0c310b5e3f386d70fd61b143f08737140e1f7c0bf833106820bf421f83cb0e620b5c144821107e6133c28184ff044a177221fc4df011d0f160468a82844712ac242416d85a6014e0df818f000a29e201bc5450a92151c06180e51a6a0aaa00fc053125e00dc46082b3132a00dc460817f00a624bc159801f105e26ec19b816d0642088c498865d0fd21fac3d286c5141a0cf607c80f7067a08be2798c0300ed088e4dd816d063200dc29b88eb13da088c1e2880d063214dc47589ed0d3a0c3401b822f05560ae459a826903a610fc40a80cc887f325429e87c4878b05b418c853711d627b434e830d003e) (q (ReplayFast.packedGroup 6 0x3cc1f9831f0a02079c0e685d10ba6056c34788030f821cdc39a8551040e17342de820b041a138c01e80910d0602341a4811105be0b640ef810f085600240d0834d0d71056e39b87350a02181c30485b30b62138c04681df0222133c32982e8821f17442e9808f011a0b8417185b504160834088810f0796077c1b283910e4d042e4008b9281e715440ad82068167004c0598d65124902ce00985cd01661b6c49d40b38026012405980f302b607ac02481090192068c04c86c709722aba079c5cd021502ce00986590fc2281c4d185cd01661b6c46540b38cb21fa43d287df13d21f9c3dc87e10b9a0124653808901a202cc2e885d301e6042e36d894281e713f4271807708da18d41d183a10fb211cc30281e1032215d2059c6db12910056031801b01e6004c00a82071276252442188f51286174c2e8828508f2088c059810b170e188465088cb0d3e241c15983190f1a198441687e70fd21fac17e80ab0f72280436280bd0e560d1437580b7008209f430282550ae9088e031801b002603cc103828508f2252449d85d10ba6250c421804904a20cd413786231a5a232c3c6869f10a6238432c84fb0fd228043d284e3044602f40dc86eb0f661ac43018472850b012407981ea821702cc11c800f0d3e039c085422393e2232c1598049066a34b415588e1019e0ccc07a8907015e13741118916844f13f415f40638b9a018c1138239066a0a1215fc46d0cb21f843ef8b690e6e27a4203828909c6308c1f7803c820308e41bf8100850b0d6c35182bf0cfe0a12113c6f900c7006c03189dd15c20c6411c8a1b14321134222853d0c521734024864d012a0a141138245049e07d2031c01b05ae018a1ecc4e300ed0b5e34a8239063214f40c18101044f004c4658843002a23d44a4820712760124492846d008a213c470878905ae101c3ef41838a92151c15d8ac71a32060a031c01b002a012469d81250a7a151c2a482070026214c49d809d0cb6186c4a488f5124a210c2e985d10fc21f7c3f4869f08da13f439b89e9080e1e941cf84e300c612441f7803d00b6033c1ce8c230f020a9415d80d8824b0dfc623869f198e049400740f38d4603cc331417399fa00520a9c31d02220b94171833f0682089c1068653051205cc0a983ef099d0f3664d8d6c875f180c4d943ad860602320c1c53d030500e62a482a7054633cc0b5853d0a8e13440078797052a0cac01c83ad0bea36ba1d6c2b90a8a14f401c8cdb00d217f418a806c84df27c4137844a874f0ae42c4439980ce10ca1adc6a30a290d662a08398802f132400b412d899204b21aac4c908150d36264840c825f1324097432f899214aa00fc4d9003d0c2e26a801e825304a400f43078806007a090c121003d049e093801e85e30ffc00f42ed8a42007a175c405003d0b4628e801e85970ff400f42c38802007a13cc279085d06ee00281ba813302640e242c18cea127215fc6a30a5907d626481f4824720e409142b5856a297215ec2bb0b2500c62ca8030804b00942bd429f804614e214ec659032909d632c81c484e319641f9426d85760f62132c5970585095e29e846e848f34440e64243819e2d62120c4d3003d08f626d801e839319641cd87df13d230fc5ed860b0c1a072211dc5410a860392110c17f056614ec65a8346843b0394155421b81960302016c02d17b105be016816e843300b431d4217805a1ad2040c02d0101013e016804e83cb00b40f24207805a2caa02fc02d00bd080601684be83ff00b472741f1805a2ac20f7c02d17a907b601688de83cf00b441f41d3805a130a0e6c02d128d0716016894c834300b4482419d805a13120cac02d1245059601684c6828f00b448a4119805a232207ec02d128103860168938818f00b42d640c58a8a171a061c02d1b6902a619b83f701ed006e00d835503ea00b4054854506aa14fc00d801f01fa031c06186590fc2281c4d1801b003e16bc0e281990189031e1aa80a9018e066402240c7805a006c1aa80c30036007c1aa8545015203f432c87df13d207140cc8099194e011c25c80cf057e031a04ccbdf0131021e1d08087144d031632c87df13d2143c23687eb0d8a1f9c3dc89e30fc2281c49d88e109c6137c0448ca705620e845b480a3005600740ac86bf096102e62448709070d02a606280a906aa006c05c81f4818b02a430a8d2101c202ca05cc54d00360ae42a580e50fee02b4152829502ce359a054c02d06aa006c0fa80b9015215342a2853f0a961aec3fb84ab091216b409140b98c2a02cc34f80b9047200b42a280a90a7e18541d68447088616b42e5864b047618aa05cc0b30c2a1a7c2a284a9053e15342c140a98a8a02a44b281330b9a0d5429f801b003e02e4062811909c223d449d89250f9a0114236865914e2238454b8b690fbe137c14489e9023b2c1c0144119805a030a062c02d0036007c29f83550b9a02a405c8965018a030a071c0d50742095c37940c589c204cc47a893b124a1f3432c8a7108da1f7c54b8b6913d2068c1448ca7160e37ec20c80cf00520aec06288e1166e051c14d40c1890a122425588388173189430a835512ca15342a580e30b82006c31e811d0a4e114c1d680e50aca128c05c848903e902e601680c10172131a071c01b01c6046405680c103e9047631f85c30a9615342f489650a7e1854007833501ca) (ReplayFast.packedGroup 6 0x34dc0de802c807f123415682df0192046415781ed019206740ff8c29050a007c55d803f145d0b7e24683f303420ab414a839909120c340048c29084e007c12081690be60e7c643821500690a060ae83ea84e7140456d42378a06077a115c2eb048107ce2ce836e83df16ec2dc860707e90746685807c824b15342a5849e8237152c2a68128820f0b0c120410188ca0902040c129061501be401835080bf101c194402f805e041c1f9405182020492017c02f046e014202bc34d06150146037814700a200bc07081cd0b9a03f4016805f0102015c09b82df0b3a150c0e884fb069a2cbc14088010f82046c341801f06220fb420e85bd0c96081413982f683a3150c185811b8a8204a202bc43f005e0384028806f00be02040ea81cd005a051c0f38ac9063e200c40088091756195439a86c505be19d402b811785f20e4a02bc46905c20b8c105822b041a0d4c10887290f8e1c1413e85e10686015c0bc81168103073407e8081028d017e07e806f028e0734028802f01c2046c21f81370102150c2a0823b02520c2c168834d00be356209bc1950432113a08dc1cd00a201bc0a3802d005e106c0f680e103ce046c15d811915920c7c40486c507a5046e07e813710062cbc08d8218826f080408dc543021901be01781cd00a20dfc0f9838101fa00b41ec88070f4a200439a88030f6e04640e280e10b9a07bc08d843f00de0684341831107062df438d819482370c7c0e281e70b9a1a0c17c82e305c208ac0e88417026e046a0e8c65103a10e0601782378a7a03820f9c02f00a20dfc20d81c501c207cc21f831f03c208dc09b813d17fd08de0f38381046e046a1c0c31f01c2079c0f0811b150208ac63a437f805e038423c81cd03ce13cc1c8817f0a7a078407e87f103da0dfc0d081fd870207f21c8c0e1072204621ecc1ef165d0e4603781a10a7a03f401686a1148e06520fbc59d03ed0dfe2eb85d5011e1ba402080b70df61bd43dc89bb0d2d078615787f103d901460f0811900a207b408383f3005e03840e681e708360dfc21f831f07a61d1c4dd8cb707210f4e157817f11162fac1a082fd02350dfe01780e103c2106c16b811900a207b415781070ca607340f381f3038a175c33b84f300ee0dfc1c8c53d01f90dfe1f9817f038205d419080f70a1622943d0819508ae30840d042d7805e038429e81e1028e046402881ed055e041c1f9817f005e07340f380fd06fe070411b841b09da0b5a1bfc10707e6051c2e6831f087e28bc16fc4ed0389014602882df06b713b40a34351887632da16fc02f0fe203820fbc1b303ee15ba028c02f01c2071416f81b300a10b9609480ac85bf07840a3802f038a041c1f9811902fe03840f3853d036600b42b3843f063e2b244ad880905f200243628343081e08c416bc4ef0235041e024802f01c2041c103c4dd028d041e1dc8106836b14c40da41e1805e0d6407040a99376022c05441d18836046e02d8616821b14f42a083d281070fb4120406b8106046c035410b861a32644f680cd052a0a6415c87c481e7077c39d85bd14f20d444aa40818a0211945b5402f8aa2081c017810a809f0c6401b403d88261a2a017c551007a073407982070ba617442e6802f07e6142c286850105ae07340f3831f010203f40168cb71006200432a8bab0e6a1f04234810d04160834027410d85c229e417e86d4810311e4172402f8b9a07342e885d30aa2081c079803d05ae00bc0f0842108f20fcc18f82cd0b9a07b416f8119055e13742a4854701ca02041a681d1054e1a0c17c828f150202b43a4810d17b90d3617682d1001d0cd60e882a1161e020216fc2bb089609bc4f880df161e15620f0c3f3032a118c5af402f8aa2081c0e685d301e600f42e685d105ae03f41f981e716d62cbc234846710021cd418f84ef00ee1a0c01781e085af073416f822387e600b414382890ca62b2440188090f0e1e3c3db86c50446143428584ef01fa15440f38077004a0c240f0847f195e0d2405781ed0d92153a111c3f3005a03f42a881e705ae04642778077004a1a0c0f0847f05f20d240578a810a9e1b2411142d787e60aec16b861c85d3079c0ca83e509de0e8430c42d7819e037c16b42df850e0a2423c83f305be200440486c503060fcc14382890ca6046427780250d060be454082ad07790b9627d821905b315242a382d885bf0c7c5aa8ac9066e27d427d82190c12013c1a4854905b3060c072808085af2f140ca427782d204ba01ec551040e051c07985cd007a1a0c51782bf04ee12240ad8241003e05a44c9427787e610fc18f81cd01fa32dc40486c5005a0be4142825509060b5c18584fb089209dc257849b02322a04156861c84ef13ec1f9831f039a03f465b88090d8a06541cf80350c5a068425c811902fe2a041a187a1055e09dc22a81ed0b52192a16bc1491b6e302c0b38cd4857f205410a42858482376c00f4255973a2bcc71d830a842b0fcc34182f90912056c00f814318160852111c2af03d9085610b843f063e1a3440486c51a6e060c12b81eb82320ab4540415b883e1d4201ac1cd01fa00b401a87c2806f00dc2a48d490a8e0b44094821482230c34127410f82fa05e42ee403d8aa2081c0a3803d02171f5421f409188260f6201ec0f307e6042c07983f3063e154410381cd0b9a1cd401e85b5099a1a0c17c82e4807b))))) (q (q (q (ReplayFast.packedGroup 6 0xc66e58ce8802f039c0188055010a004404e865d0fd2280401087eb0d8a1f7c4dd87e70f721dbc3f087370e6a27ec025830d05f205c418c812d119a23dc484894b02a6039c004830d11ee12342fa8d09031225141d7847d0d5e0ae40a08016831334ec40a86af0912010423e8363131d04b618c812d1bca0c7c69d86cf04f21aba042c315061a15342a587f701ca021405641718fbe1fac4dd86c50682273c044405581ce0c340048313006205c4008809d0cba1fac36287e90f4a28043ef89bb0fce1ee43f087c1091a103c17c84790cea00fc18c81890336233447b89091296173c0bf831d06360ebc1a380f708fa1ca43cc827d00aa13e20cdc32306420c7c6f288bb0d9e05fc50680750e46388470c82d301e6063c1294189801217d440a8d4909120d340ad824082e317d4161854d0a96090407282ed069a05c4109858a807f1f843ef87e90fd61cd44dd8a010d8a008419f8341007e02260bf88cc807f05440bf817d067622ea018c0e70012103c18682f9013a00440ce8693030e00fc32e80890b5e1f7c4f489bb0fc21cdc0628185006204563cd831f022a10f459d88e881131f7c4f489bb030e03140c28189006323dc4848927063613f40448ca718460e5c018418986321e6c097831f0d0e2c6c12188e8818b1f7c3f589bb0d8a29440c2403f818a00fc2424185917e22ec28888cc822b0c8c190831f03be23a439d8cb101a20452062c0c50909039e07383b90d060a6414a82b90336092a0c0c01f173a0c2a097cce91c2a273a062c28504aa120a042c277025e12a404280c4826b13f42808926825b1404674411182fe0ad204ec011013a044417c830d018204b46b28134829b1fdc2444135801201ac08c8c41032a0c3421f82f907e60c7c6fa8a1c80d70324035412d9aca10fc1f9831f025a065450e88090d8a2a0408c81090192287440187ad07860382096c3f3148e152c3fb8489023230a45408217103504464b4809c818311c4004409d8182042406481110576093c0da8c1b049200240ca806b034210fc6b285f507e600d410a814d019e34dc04e40c1823200446b283f3025a030417c830d001210fc620831f1502203c0ca40c1825a0ee407083bf1aca0fcc08c817f039a079c34185f7107a17d409980cb05320a5415c81ed036e1f1400c81870182065410c8181087e2bec0c4863d026906065aa8803100a201c3c786d70f4a300c29d8077078a0bbc5884135897a0bd464c812106320d54197896d084904b60e68d6507e604640bf8011025a0be41868009087e17d418f8a8103821d1c07e89bb17260afa096c12d033a1a0c700883c825b0ee434185f7107a032c10d8299052a00640ee403f85860a12019c54b0fee0a62008cd650021005e0328180802304d401f8033002e310402582ad00220dd4032812d077206f42fa8d0902820606364848906f203943c180ad199e04ba0b8c5df19d5050614881f904ce01f41b084290c8219141014033807e019421b4017855a004409a8375007e05040198065030a074418c8181055235540e1807d0d72019417883fb002e0cbc0b8800e830301940678c0b03020a1416583b30615074615988cd117e141c6b94181856622ec45f88cd029b0c7c2204033833a00cc3494141830206742424135807e0ab408480c9049e04d40d5848906f22b1c056815f020607a422841358022291c0888d6501aa0ac446a88cf01df141c20440d58562238a035c37d091500fe00882ad0012093c14a8293019601a40d88374802305041568011019e01ac084824f049200fc04ec57d054d00fe03580c9049e042460d8195062a002408880eb0282004406781d50e1206ac15b84890e720de4376809d015a03540a6812f009200fa035c2ad02320abc0f6836900d6002403480cb052901ae156811901de0a540c08485061a10fc035804905be0672077c06501de20f434140ef82320abc0f681410022033c1568aef01de1204529869281df046415781ed055a0c340a08011019e34dc07e80ef054a0a9c0e381c300fa152c1af8361039a0a1421484550bc60fcc11c888308b607fa035c2af03da050407083f3063e04d40ca806b037904d61f981a10282004406782af03da34dc07e8135007d05060da81e1023100460a0801103da0abc08c80c9049e12e41eb800880230ab40a08d6507e60da43848181019601a46208195006601f400882f10d71060614a8777091105066b281408067070c019414181c20ab40a0819500d606f40f6825703020abc06f8118837b0ab4523804b025a0c3400481bd09121b24614837901ca090415381c7069906f6148828503f20bc403e412d855a0a54073c683019620f2035c2ad05be032c064811900960abc0f680e7061a28bc4188293037a074462a806b0259039e1f982df0192046415781ed01960ab40738293037a07440d1802f0a02151c5468ce881cf0b7c0648119055e07b41f982ad052214040fc807d01ce34dc15380fd03720b82073c1ed07e6039c15082a3037207c4170cd0d0a960732150c2a11a8a0ce20fcc1c303f2229a133c48106f21a4c3c181c303f30a9c0fc816b04ce0ce216fc2ad052a0c34004831518361214244811906f20abc0f686c90f0603941f0812f015905061f982ad007e0046246801108820c6418f843f061a04441798c99052a0a4c40681410f8a) (ReplayFast.packedGroup 6 0x101c14480a70152238c18c874f007e04cc3d740538fc2281c48c894b127a2a4427787eb0d8a27043ef88470712249c3ec8c3b0eb6028c02988f7050e029c471874f00ee0f9c19480d306620e7407b405f809e252c079819b128a13ec3f387b900be0acc0de405f809e252c079819b128a13ec3f387b900be06f20c3c46908ce1f9c3dc87e1140e01dc014876306a626240dd405f8012013c4a5893d01e605fc0cf819b00be1f845038919152213ec42384ef00ee0d4c0c3854f06c204020dec16f1199067e3f586c50fc2281c0db410387be024c6ab405f8fc2281c48c894b127a251454884fb0fd61b143f387b90fbe211c3ec816f119a05fc27780e711ee0a2414381030572238c3a780770266017c1a4830b0d06153c18a819f0a5e37f2081c28705121f041de8241004a0fb42e982090b75039e33a82cd01ce0c6408141b78ba615dc2ab419b8012246449e8945108e0e244938509031201ae47b800912321f7c4f4894504fe19d403580d50566022446641898fbe27a413f87e10fb21f9c3dc87c1140e0a24143814504be15b40ef874f069505161d0836d0422082c302877914f101ae3f08a07127a251454887eb0d8a1f7c4f487e70f72211c03584b718fa0f7c03b83cd01ed014e48c84eb108e014c0a240f389f6013c4a58009014e035416c89270a0a14243f08a07123224f40538a9111c603cc0a2c183119903ce3f586c50fce246449e884700a623dc36b83310611014e3f586c50cea0b34079831918fa014a044c2c51a35014e0bf86a91059013e32c804f00a6002404484dd1225022626e87df13762cbc5aa868d0632002448880f311cd013e32c804f00a61f7c4dd8089126e2cbc49a4103896e0f7c1a0408981121f7c4dd8053009e33a408a868c81131f7c4dd8053009e00240448ce9020624fc40b87e90f4a27a43f089210f3e118c13f810b95c613ac085412187be03ea085c3370fb210c4051853b02fe009a081c7e90f4a1f7c4dd87e10d1a0c6407389bb0d12181c5978837066e0fdc27789e9140e247c1e884630205022648981451221013e02780890f12060c461408980a6013c00487df13762d5434680f511d9013e32c804f0fbe26ec044805300121a3418c80a985b235241a6408980a61f7c2b880a9124226ec34483f7066e19c404440a98fc2270427787df13762d5450380090d1a1a2419b83190826054c69d80f3119e23a46cc84eb01521f7403b41038fb213ac05180a9004e29cc0bf84310a75013e0298103149a00245aa868d009e239a081c6590012242c3ef89bb16aa287447380f5863203ce18680f480a714040c481210012066c08180530cb21f7c4dd8ac90d16042c47640538a1614340c480090242066c081878506320c7c19080e7089601d406b88ef11e222ec38b87230ef6196415987e10fce1ecc50387c10f72014c079874f04b5040e286850b09f619b42b18687020624fc306865903be1f9c3f587b90d8a05bc12381b5896e0d2a0b7c9f101be06e435b84a88207180430481df02de0acc15888c509ae037c04d81030951066e489891100c20c6418f80e711cd0626090818589f6002416c41218a1a142c2838921123a04846bb86010cb226e43f087e70fbe281c3e087b9137615d465b807b159205c61d4807501e61c8439d871704b61d3c02941218012141c485891d0242384c0b88ac9100627ec14e41718a0e05c41598183117d05c6286850b0c12077c18f8507105605ba090c507123a061432e81710fbe26ec345831913da048421b4185897633da0b8c50b0a1a18240ef86870a0e20ac004890b02df19743f087eb140e1b141a5815f8ba608b42ab415b8a9228bc186883d024231520a9c9e7105502a628385d3015201da035c2810226098403541338b9a20f42aa8133004905062d1838b03660e4c0a4867b0bf619f209ac345110e0d02097c191037d04b64d68ac8822b0024085c31901cd040e1af854e81eb326469d87c50d560a4a073c44b0215034638f8076818b0e3c72a40c1821e14ec271808d046d02763f487a502fe137c27183c50a75022603a860e810b1794341804d062101ae12e816e809b0b0c08d801e809705240a18017891230a400f401183021222004cd6501ce002404e8017148e01ac189830d00220aec32e87df137627a4026804b0112273c48489270c6a15144a2404d8022027407380090182005c0358a470cba1f7c4f489bb0212068c15d840f061a01340428089863204d431b892716aa23a2042c7e10fbe1fac50389bb0d8a273c423893d11ee2424493894b03ae089a026c017057604240738009148e01ac0648315061a12242fa815b030209040af8c0b073e2c3c08182a903d20132025c5eb0586090400f839f02d2177c64340179aca012c0738009002e31041df840f061a0be404e80110cba1f843ef87e90fd6031439b89bb13d21e943628185010a16bc08a88f7124e0c6c399846d026a05fc58886d10a7502164dd8c41010a23dc493846d0d7204d439883ed05ba133a042c79b025e17fc343858f0bea0882025c0e70012005c620837d061a0be404e8011091202bc147828505860bc403e81870a9219743f387df0fd2012c3dc89bb14020c640108055119a23dc49385cf06361ccc0bf80f5019e0344154836d16c9015618f8e1319d1012e3ef87eb13761b141a083c90112)) (q (ReplayFast.packedGroup 6 0x1c3c084590fae14ec0bf804e80a70094000854507e6021421f831f0bca002402a868d10121b1434182f9150214dc08c80530112013e34688030f1e03f40a381e7032a080423183e509260a2414380e280572cfc0004025805600240008025009e0c642f2875100a60b0c03585e50ea20b0c03380850102321c1348cea804b00ac0008659004a015627d8052809f24f432c87eb0d8a1f84503808511ee009c25b893d108e17942d786750ea2103c16184b10aaa0d8c19380dc805700040428009009e37bc042831f11ce17942a288ef0cb21f843f387df0f7227a401582ad05620acc46788bb04da02d41618d991c261d041de845f09fd00ae18f80850a8a23bc18c8055005502063a882c300ce152c643854d043a0e7a015c0850bca2b6c2ff854b0ea200ac03382c3190e33ac2a6839f04d2087202ac3190d0e384c3d981b90a9a0154155406b8bbe05a400f40558a960392029c5e50055013e00085e51ae6011e27d802b820e1d42013c17d05fa0d02000c0270012051c26e802700120b5c000804707e610fc18f81cd028e079c027853d01fa00b465b8803100220243e086c50b72083410484ef00560d4c2758076805714f407e831f028e195414482d509d60ba4029834d0a8609bc0f5810c804f009c004802b0063137448c402b804e1374013800900d60f0459640278002009c4a58047005601546fc402b900627ec32e804f05622372013c0310002009c29e805f11ee25142a18847005617bc0048053009e0af427d834d01aa238c11d88cd04a219740bf87e70fd21fac3dc87a50d8a1a0c29d82f90fca0d0413d8319063a0d2c15581df0372180c3f64027806200ac00080090712249c0358945008e23dc02788470bde0354471865d19ea1f843f387df0fd60a2414387c10f7227a43628d6f004e02041b6875a804f14242828145092a009c18482fb0ecd02063d780fa80d714f4000403180aa00c202fc5430a8208ec0948081069a0cac6ac4055800214f42f7800906b208ec517805309f60d34674880313f619741568375038e0a9a029c23b06b2150c2f784a9094605942cd8141079e04342b7828d0d0500c6000853d008e2934018404f8bde0e2c0f98255050900c602a8030808f00042f78a2e8057002448c80010a7a0f044888ad909f6141c48583591c9222f41c787890fce1ee44aa4001800200240a384dd0002002416b81cd01c200ac07e83f3005a011c0a38653026e013c137834d00a5013e00083f3039a002416b802b005a03f40a380470ca604dc02788010f8216dc1f685b9100e1e9440187ad01c211a4233811902fe017c2778c03003a11ec2ad818b0452129a02fc4fb0201014e06f8b85095212cc1c78c4f0341011e00083f3039a002416b802b005a051c07080fd008e013c40087c10b6e0fb440186550b72064c10284eb0f5a09041688053087e0a2410481330445014e18684bc809f0fcc564868b022a10fa023c1e7032a086409b828b0f862294051880310021e3c3e084eb181e16e42db83a103260eda015c0010012051c0158463032a0b5c070814705b202a42a482d105da151c0c18a11091e039408c89c503da011c0d081e502ca29cc25287b1071e1dc460340478b1e0ec42c3402b8002002416b81cd009e014c1f980e1028e079c015815b0a92200c4008805100e202421f87ad0caa1f043d286c509d613bc16c80a9008e151c1a683350232039412882a7138a0ab40f68a810dae29cc16a84730c0e16e2029c19507e6038400481470056200c3d6878f178a303c067838f1a6e29cc0d0858f0306074c082404f8002061410c4047977229cc0d0402b96aa1a3407a843e8003013c1388009009e246426e805f009e0004012c7df13d21f9c3dc87e10012246449e82ad01aa0acc46680a704da251405a8389124e0ef4607836301ba0e3c2d4804714810006004804f1232017c3f387b9127a252c4238053128a00ac03588f7004a039c3f08a07152213bc39a817f033e11ec03b85550d8e1c041a985cd0001009624687e70f721f7c3f088470fb2101c144802501cf233405ac16f011309bc1a640258fc2281c54887e909de1fac3628a0102fe067c03b80930266009437687110d061b1c0d482f9068e0d040ed831d0dc501ae24687e1140e246449e8a9109de1fac36287e70f72211c33a82cd00d60ebc539824d0ba6061c1ef8103079a043a035c2cd091a1f845038919127a2a4427787e70f721f04423806b02f205fc466808911c61d3c6b7807701ee1c7c3b18603037626e410784350b7901ae3f08a07123224f454884ef0fd61b1442380e680571f845038009123224f44a28a9109de27043ef88470712249c3ec8c3b014600ac47b8189080e05e4069819f07cd00ae4a2800912321d6c1d08c3b01461f7c4f4827f0fc2281c49e8a9109de1fac36287e70f72278c4238675059a01ac466808911c61d3c090802a80d7034c035405380be0024027891909de1f8439a8a07127a252c4238a9100a6056c47b80f3119a2ee448480dd0d5a29cc2e685d300ee02f438086eb016a0d4c000c7af000102d64e087d9051202d2079c05302b623dc3f08a071232252c49e8a9109de1fac3628735108e03ac0bf80f308ce11a423d86c70aaa15dc01485cd00ee129c341870105f20002079c15b11ee1f845038919129624f454887df0fb2) (ReplayFast.packedGroup 6 0x39c099810702b604e43f387df0fd21fac4f187b913d228043d286c51ade005400e80ff00820ebc31a847d09ba0c7426f84e30d6500760ad8107077e048461080fb08da13f40388b110756036200ac0e70206006c08a87e70f7235bc3f487a514021f843e08a07023e012407980290e9e137c00a83f10182011419982b50ad6027c271801c808b14d404e40298cb61f7c4f480f301ce006c02480fb016611b427e8ca709c629c454b8959160e10640518028800f0214081803f009204cc02280a501fe19843ef89e90c6a001c07d40a58b3a048a022c0850266056c08381d5007e006c08a80e30206012407980450cba1f843f387eb033e281c3e087b90d8a005415c855707e2068c14982f9014a0f3428988a282670214081803f009204b404c8a4702d104b63848120824706cc3f8838b07260ae4412812702920a9403482390506188422e8156800f1fc400340e98576042406481af192e12241bd8ac6810b066401fc03f01c60214080853f028204b206ac27b046a078a01fc4e1007d030e02086e2814b0c742df403f807e0544042853f01d200fc2a883590cb61f844eb814f0fd228043ef89bb0fce1ee401080c311e2239c03d84f70149030e18f8122807f021406a894511ee0bfc42387f111c62dcc3f387df09e61ee401f89270e6614fc4a58d6f0186077c1d18603187d00fe47b8b730fd61b143f48a010fce1ee427882ff091a291c29f8c21119a00fc4a58909063a0ebc23e40d581aa03a64778e19027d035604287f101aa19743ef89bb1b4a1804072c53f1bf103560428a470a7e021432d8c210fc21f9c3ef87e90fd61f043dc89bb14021b146748021026618044aa82d3196e2114714815d04ba13c41ca80d701ee1dec1fa85b709e6191a063c60104e502860a98826810f242c1e08b48810b021404380e30202196c3ef89bb028a2d52043c08501ca2514423892711ee24f417f865b0fc21f9c3ef8a0713ae1ee44f4822500f22a6c03580a10712246420384f71342035403b87cf010e0ca2050c0e511ee021449e89450cb61f8450389d700d601e411287eb0d8a1f7c4f487e70f721cd417f8927108e1384279873301aa01dc37780a117d62edc4668bdb0e120e6c48440a18e020c6c13181df074626842bc84970ca60bbc05080c681cb039449a865d1bde20cc07488ec8247196c074c7e10fbe1fac07489d713761b1403c8cb70d7e106c21c40e581ca20dc4778e1905fe19744fc8b4b0fbe1fac07480d513761b141da833e81cb196c3ef89bb0fce1ee43f08a0713ae01ac4d1815901c903a618f8ba681cb196c3ef89bb0fce1ee43f08a0713ae01ac4d1808511d2223c05440c7831e0b9a042c085018e047c08180e3020203cc08286590fbe1fac4dd86c5064a31fc4de81df025606d2063c0850cb61f8450389a3179a36440a887e113ae053c055c5db0fbe26ec3f387b902b204da042c0c7023e040c071810101e6196c3f087e70fbe1fac50387b913761b14422889f18fe077c0428025020e2a0411280aa810b0404071865b0fbe26ec63f87e70f721f843e081d502860212063c4e101d2196c3f087e70f721f7c4dd87e90f4a00940c389d700f2106c00982ff0312031c01f83190a9a152c072814d0246328a0c3ca071346275c47788f711da22ec44f8b9f105226f419b817f082a03dc1174025804a0422074c1d5030e0bfc07481438572152c2a687f7024a03941d380ad028603d20c4c4ab0cb61f844eb8485183a01e41bb87f70025061e477881f11ee0204476418589f6020a0bec51b171d011e0a280fb020603fc02381c882f3070c0d6415989e631fc294400b865a002a041c7c1010616da090c4dd0209042e4de80fb028a0564085812082df138403ec5430a8208ec03e82e482db040c0a28b2f0229030e18084f10119000600080c28133000404c40d980020362022c001008905a600081f482cb0004164415b80021e320acc0011b3905460008d86828f0004712405d800201720a2c0011af505060008da88273000413a41378002386a09ac0011b8d04ce0008e2c825700046f44127800236ba090c0011555047e0008842822b00044a4410f80020712083c001119504160008916820700044a141018002254207fc001120d03ee000892481eb000418b40f3800224ea073c00111c1038e00088f481bb2cbc686880104b6087a06ac5db0bb1033e32d8adb0fc2132c72540a989e614a2053c34d01130bac11e401f803e046c2ae40858002250c42281a70e2a035c3bd89491b521a440b640818cb61f7c4dd87e70f72227c3f08b9f140e275c03587eb0d8a02040a88323174e0b1c09a4081908a227c2948075060a04e2035c5db0cf208cc2ab40678cb61f7c4dd83c709d201da032c07707de1c7c095405586422e62029c5450025013e28b841315520f52023c51b1ae6056458c40318cba1f7c4f489bb09321632015c50b0c0e2b6a012c26f01fe27c200fc34d04560c2c093800e801323b44738a7311c9001e15c81b3023e27c46de40019aca001c0048207000e002401880070002002426e85e50cb21f7c4dd8b93145e239a003c0010a7e00940008085087e0fcc2f280090a8a014c15680470056019420782c3000e041c00f834d1816084c1524007863e1a3440387a5100603f40a381e7032a080423183e50c86229414482870742))) (q (q (ReplayFast.packedGroup 6 0xbd43e280328017001c00581730036002e04a80130032075401c800b0cb21fcc3f087e70fbe27ec50387c10f7226ec4d18085027a139427a830300b61dec007806f007e15541b38a97048e07bc0c5829e801f0e24007893c807f0254009801900161fcc0ea86590fc2281c4d180850606275c27a87df13761f9c3dc89fb00de01b4040888f007d003e54b807116d1002e04a80130032075401c80070572002c4d3800f0cb21fcc3f082f9140e268c04284e5069a09041858307019a04a40d5829a812b006432c87e1140e268c0ea808509ca0064044c00902a1021601c88bd1232243c044891080d70ae4005855d014e003a00cc019000e02540b940698cf204f423c803900d615542ab809b011e0a7c0ce875d000a0efc1b84019812a021403482b90cb200643ef8935127a24dc4dd8d79165d027615c8124812b13840214085812a02140b98006812b01a4042809500960ae400c404b807224f449b8d890096033a04dc65b0fc204ec241409793ae19e409e8a070aae01ac112829f017a11dc0c687d8812b001c03482b9134e0d3432c80190fc2169449b8d8901050226159808080d313840344085800e01fe15c854d0bda152c09282a50fee179a034c0130087001c01c8043009a046c637806905e6032c0a54079974e1772038c18d053d00e6003803900cf006c0b94047923e00fc2318498807f26ec48f8911127e118c04585c880730d640238067020a00e401f865b0fd21e943ef89e913761f9c3dc87e10202060c0818121016a01ec0854067808e00e4064803f0cb61f7c4dd8101057604243ff819713e203ec5678a1c80a31394273882711a6243c028891100b21464033406f926a24dc181806280db248448f8063908a01ba023c4e100c619643f08a0713ae054415d804680c700e406482bb049e1ffc17c854d00261fca02ec42d0789011e0048ddd0ebe3642022c6590fc2281c4d187df13761f9c3dc88d3121e244419b8059015100e602e810100720b14075804502c20c6458e844b008d0116022805d89c200e601c80450cb21f9c3dc810101d6060c02380b50205011638481050202060c0b18103028a19646b987e10fbe1fa419089bb13d21e940854039858a001c01d8c27001219643f08d91059e051a004c0070236157400480388077032412786c918de0134244818106f204a201cc00702360bcc18c832d1ae6003c27d8088801319643f089d7000e0be4637804d0581001e00382ad001200e41ba803b07160e4c0a480f5048a05e4250838b0726052463c8127036601742ce81f302460e1201dc03b0072001c15981068077002400d8013000e00e402582ad003100e61ac8007007200240cc803e8073002402481690012006c01c8109049e291c0d182f9024e07fc1c38357012a02cc3f98a9701e500e60048049025a066400440198fe6167c54b4009801214f40228007055a002400e803f06ea00ec064824f0ffe049c00c81cf00720e1c0ff401d8b22007469d8d370aa605ac0bb8183199501160048007055a10841ba8b7b04de154c58780df13b60112028c2b111a5012e15988c2804f0acc4624009800e0024013803f8562039a013c0070012009c01dc2b11831009e003837501d2001c1ba824f024e032415687ff003202e2004c027020204ac01f8027000e0acc083816304de112c04d8553161e0ce4004835f00fd009e2708027007619643ef89bb179a309c6d2804b0c0203946c8404b8cb21f844eb814f13820284055403b804e001c01d82b30e8900ee0b1826f0896037c1a683390952059c1ae823c804f001c3f8802700760acc46688bb01de22fa01dc709049e042409381b1009601a2013c0070286004c5238247056623144668793117500261dd80da800f002429e8006801300240718007004e03cc03680ff0cb61f7c02487e1140e1fac362805101f611b420389e90f82018c342811f0ae2006c08a855514e600ec2ab836b06ca041414481a3047e084408487cf020e01c4116808f05fa05ec1a0407185b616e413080970c2501b632d87e10fbe27a4028804901f611b4503826501ce018c07985550fb2155c14484fd09c6106408e4027800e14f4013403d87620bb431340278012038c080806d01fe196c3ef89bb0fd61b143f08a070256001c08089f501e6047c19b80270a8a04540af872f007901b603680090202038c003865d0fbe26ec5aa84fb05b20512036c009020204ac00381011a9600fe0a28d72807b01dc14b803c802b02f43834009800e14f40cc803f002a01b44e38013140e275c33c82ff001101b601f8013002a01b432e8b4b0fc2281c0ec855506c607fa036c48d00da291c01f8013002a196c3f089d70cf204f450385230fd228043ef89bb00f223dc47288ed119e22ec414833709e2010403b86ed0dc501b6003803f0026196c3f089d70cf20be40364045889627c40e78a110176333a01fc545000d00a61d88bb907c500760e582b9007100560cc8015000e151432e87e113ae14f40fd4015800e0efc29e8d4b0cba1f843ef87e913ae26ec50087a50e1200540108545002619e4544813d00f223dc70988ed1052369427883f70c0e11ca00ac0071a9619743f48a0100421f7c4dd87e113ae14f446688bb118622fc0be8b7509e213cc2a28b4900ee104c4634007810a00fc00d811501c6040c08f8049000e) (ReplayFast.packedGroup 6 0x34012835a801b0024001800500760d6a004c003000e001421f800b07e603f40708001001207b402c8519001a04646198dab0e961eb41128414801b000c070843f07e60c7c0648025032a287440187ad09120d8c18781088017000c00283f3005e00b462940098006001c00281d5087e0fcc18f82ff01c2002408c817f0286065410c8a1d183e13cc40388090836176c04687a50d8a1cac3bf853b068609f403982590d421162004c003000a001c21f83f309c20c7c17f80e10e1206842788143032a086450e839b0c86307c27988010262194c2ed801517b9001e00181e6800b043c001c00b002600340818101000a00240828039020e1e243ef89bb00f61f9c3dc87e1000e0b3429f811502820b4c4aa8cb7108a0c8c03a80d7034e1c5c3b4801908ca20d43ec81910dc204bc00180b10146280c1d24019801a04040028039020e1e243ef89bb0a7e001c00d816c8013004c00c8039001a041c15981030012045400680c7020100660038005001a040401c81070a7e01f43c487df137605b2006c0050a7a006400680390a66009c00282ad00720dd40d988250a7e0a94123831900c1006600680050072001c00c8374801b0034009c53d0009003600480130042196c3f089c102a61fac36287e70f72001400689451296249c27b898d005600a4011402b9ade0f3408b88e2805300e446680d30a1230ea006c65b0fc227040a984790fbe27a44dd89d7001a011c32d87df1376015427b87e70f7232dc42283230045003632d87e109ee00e44e0815308f21fac36287df13d226ec3f389e3000a1544463893f124201ec65c846309ea126401880f7060603e43ac87f30d7e0c6401488dd0066035407880ed001a1b341d08372805300e40d982b9104a0a92011c0f703be191c5a584f50759008600980050a7e001c272801b8a86150411d8129015a02fc502801b021a0a3c1358056803706040f940138012004c00d80871231006e00d8007000a006400980090072211c4a288cd11c6252c493865b0fce1ee44c68d6f0fd61b1400382cd02fe13c407c8021073613cc0aa85dc80430084284811300f100863f487a509e611ca00dc0130012196c3f586c50fbe26ec011801b127e00ac02a84f1066e05fc27980f91585006e32d87df1376008c01c87e9140200843f586c50f4a006a011c039118a231c3e188be803701ec4de817f066e0cf200cc1b30b3a07dc2f88a0501960e32009c0090cb61f9c3dc80050026244448c83c115b603142b94013800a05bc00340098a7e00160038067000a040400481050072041c3c487df1376004c08a805501e61f8450387eb0d8a0acc08f815b066e00ac0db83088027001c0028009020a137408d80130a8a040a009c005020200240828039020e1e243f487a50fbe26ec0ad8a0d066e13743f586c513d21f9c3dc87e1140e0acc079811f000e227c08580f700d6039c27784eb00ee222c3ee4009800e00240b980050012045400c81010072041c159865b0fc2281c07980130fbe26ec00d80e70e9e001401c81070566196c3ef89bb0a2e1fa43d2811f02b62cb42808c030121006e08089cf063234ea00cc013001200fa009c009000e004c0b98039000a041c1598101028209ca009c0050206002408a80f30072041c00382cd009204040a082b30cb62b6c3d987e10fce1f7c50387c10f7226ec44f8165108a32dc0ae81708013151400c80050036040423c8039020e040c159865b0fce1f7c3f487b9137628043d2889f108a0f1c372877d0012039c083815b0a02138c06c8041016d002600d81030032040401c80070a0203641df807f0131001600580230026010c32c87f30fc21f7c50389bb0a4604f400284e709ca0c0c48c8913009e01da002c039008a008c009800900861fcc32c87e1027a281c29187e914021f7c4dd87c1028e05446c8800510ee15543a2874f034a089404680770dde1dd40148e0b111e0bbc209808b082216da014c363000e12340148dd300820cdc37140298b1e00f41d88029091e161c01b845d14210116011801300861fcc32c87e1140e1f040ea8005827a004c291814702a2364443b8233044a01dc14f8775000a062c0f7404389c2008c004803f800e00462a488150a8e04a4008402389c202242708019800e010c00740098012002e03380068013002c01f8051007e0024009800b0072001c166847906ea012c32f8b4b152e1f843f387df09ce13a417c83030346008c50387c10f7226ec03b808f053215543ae80af0032238c4a288cd129606946b783cb00ca256400180a314060dc200cc019009e24fa01fc00b001200fc01c83750cbe1f7c4dd87e1140e01b41128151001600e41ba865f0fc2281c4d187df13761f9c3dc89fb00261fcc1818147008a018c09a403f800e0024009800b00720b3423c83750cbe1fcc3f087df027a281c4eb89bb13460c0c03685550aae089401f8363011e024c0ff875d00d20efc0d2837100061b7c1a7406d802624d449e89371b12016e0c28b2e807f12343f9830300720dd432f87e914021f7c4dd87e70f721f84503813d08f2155404d8225012e0d8c255808d09121bbc057803f119a0444484403f80720cdc29488c501862402004c00b007e0024028c0510a3d002601f8151001200fe003800b09c2003a019c231046a29f200cc5170a51003e026811b18de)) (q (ReplayFast.packedGroup 3 0x1c0f6800f00b214641578014800f001400183f3001200340ca80130232038410c817f09e6000c0028007032a03f42788017039a00bc01680350f861e8440089d70f8220a402e85b6802f0134637809c8027000c0648709002e068408d8034801b001427080050006003408c801303da0abc07083f301fa146402c8009059a007c00ac003000a001c07e83f3039a00bc016801502ea143409e80dd09e2034200ac00307e600b401781cd01fa001400384f309e2024c046872303be142c06e4013800a138400482b9134e0d34001800901fa0fcc00f81cd005e00b404187b510020b4c626868a801b001427080050006) (q (ReplayFast.packedGroup 2 0x4210801c800f060c000c0050332001427080010006002c0ca800707e603f4007800d039a00bc0fe81a10e361ed43dc880500b5003e00183f3000e14fc016400b800e017c001843f0016003629f8007800e00262708004800f001c000c0030001001e0028003001200340ca82cd01fa03841f980130232) (ReplayFast.packedGroup 1 0xa000c1ad80010a7a001c0048048800f0014003800109c2151400840078006001421f83f3000e0464000800b03da0abc0298c768017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454614 : (runProg 6 (evenMask 217) (s2454614,get4 s2454614 0) p2454614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h56 h58 h59 h61 h64 h90 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2454614 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1002,Z1886,Z2817⟩,⟨⟨(R u71 Z310 71),Z3977,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u120 Z1196 120),Z2158,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z569,Z4107,Z569,Z569⟩,Z1490,(R u48 Z2385 48),Z3441⟩,⟨(R (R Z789 u96 96) u112 112),Z1733,(R u113 Z2633 113),Z3696⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3912,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1053 u69 69),(R u70 Z1941 70),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z379 1),Z4001,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u91 Z1365 91),(R (R Z2217 u105 105) u123 123),Z3291⟩,⟨⟨Z616,Z4127,Z616,Z616⟩,(R u32 Z1543 32),Z2421,Z3519⟩,⟨(R u113 (R u65 Z837 65) 113),Z1760,Z2688,Z3758⟩⟩,⟨⟨⟨Z161,Z3934,Z161,Z161⟩,(R u70 Z1093 70),(R u71 Z1988 71),(R u120 Z2902 120)⟩,⟨⟨Z454,Z4023,Z454,Z454⟩,(R u91 Z1410 91),(R Z2271 u112 112),Z3335⟩,⟨⟨(R u70 Z664 70),Z4155,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u32 Z1610 32) u64 64),(R u121 (R u113 Z2522 113) 121),Z3603⟩,⟨Z925,Z1800,(R u113 Z2732 113),Z3803⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3957,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R Z2059 u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u91 Z512 91),Z4046,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1450 u61 61),(R u48 (R u46 Z2332 46) 48),Z3388⟩,⟨(R u71 Z720 71),(R u113 (R u65 Z1685 65) 113),(R u113 Z2570 113),Z3641⟩,⟨(R Z976 u52 52),Z1846,(R Z2779 u56 56),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,(R Z1901 u69 69),Z2821⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3981,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1235 57),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z578,Z4112,Z578,Z578⟩,(R u90 Z1512 90),(R u48 Z2389 48),Z3486⟩,⟨(R u1 Z795 1),Z1743,(R u120 Z2674 120),Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3918,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),(R Z1952 u110 110),Z2849⟩,⟨⟨(R u65 Z399 65),Z4005,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2222 u105 105) u123 123),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z625,Z4133,Z625,Z625⟩,(R Z1560 u27 27),Z2427,Z3545⟩,⟨(R Z866 u26 26),Z1774,(R u120 Z2692 120),Z3775⟩⟩,⟨⟨⟨Z188,Z3938,Z188,Z188⟩,(R u70 Z1100 70),(R u71 Z1999 71),(R u120 Z2907 120)⟩,⟨⟨(R u90 Z463 90),Z4029,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u90 Z1417 90),Z2276,Z3353⟩,⟨⟨(R u70 Z676 70),Z4160,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1640,(R u121 (R u113 Z2529 113) 121),Z3615⟩,⟨Z931,(R (R Z1824 u44 44) u52 52),(R u113 Z2745 113),Z3811⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3961,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),(R u57 Z2074 57),Z3098⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,(R Z1454 u61 61),(R u46 Z2339 46),Z3415⟩,⟨(R u71 Z727 71),Z1704,Z2579,Z3651⟩,⟨Z980,Z1850,(R u120 Z2783 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u6 Z1912 6),(R Z2830 u56 56)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3991,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u90 Z1312 90),(R (R Z2191 u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z596,Z4117,Z596,Z596⟩,Z1517,Z2394,Z3495⟩,⟨(R u1 Z806 1),Z1747,(R u120 Z2680 120),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3922,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1073 6),(R u7 Z1967 7),(R u120 Z2887 120)⟩,⟨⟨Z425,Z4011,Z425,Z425⟩,(R u32 Z1393 32),Z2257,Z3320⟩,⟨⟨(R Z631 u69 69),Z4138,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1575,(R Z2432 u112 112),Z3555⟩,⟨(R u90 Z882 90),Z1780,Z2703,Z3782⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3943,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1110,(R u71 Z2004 71),(R u120 Z2911 120)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,Z1430,Z2317,Z3375⟩,⟨⟨(R u7 Z694 7),Z4167,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1653 1),Z2541,Z3620⟩,⟨(R u91 Z942 91),Z1828,Z2759,Z3823⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3967,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1155 71),(R u57 Z2080 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z538,Z4085,Z538,Z538⟩,(R (R Z1476 u89 89) u125 125),(R u48 (R u46 Z2343 46) 48),Z3425⟩,⟨Z735,Z1715,Z2594,Z3658⟩,⟨Z986,Z1866,(R u120 Z2791 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3904,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,(R u46 (R u6 Z1923 6) 46),(R u120 Z2836 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3995,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2201,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z607,Z4122,Z607,Z607⟩,Z1534,Z2399,Z3510⟩,⟨(R u65 Z824 65),Z1752,(R u120 Z2684 120),Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3928,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,(R u7 Z1974 7),(R u120 Z2896 120)⟩,⟨⟨Z448,Z4015,Z448,Z448⟩,(R u91 (R u90 Z1403 90) 91),Z2264,Z3327⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4150,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1584 u96 96),(R u48 (R u46 Z2450 46) 48),Z3581⟩,⟨Z898,Z1794,(R (R Z2722 u49 49) u61 61),Z3789⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3951,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R Z2034 u56 56),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z503 91),Z4041,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1436,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3382⟩,⟨(R u7 Z703 7),(R u65 Z1673 65),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3632⟩,⟨Z957,Z1836,Z2770,Z3835⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3973,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1168 32),Z2117,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z552 u44 44),Z4102,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1481,(R u46 Z2354 46),Z3434⟩,⟨(R u48 (R u32 Z749 32) 48),Z1724,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3665⟩,⟨Z998,(R Z1876 u5 5),Z2796,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1003,Z1889,Z2818⟩,⟨⟨(R u71 Z311 71),Z3978,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u120 Z1202 120),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z574,Z4108,Z574,Z574⟩,(R u32 Z1496 32),(R u48 Z2386 48),Z3443⟩,⟨(R (R Z790 u96 96) u112 112),Z1736,(R u113 Z2636 113),Z3703⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3915,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1055 u69 69),(R u70 Z1944 70),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z382 1),Z4002,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2219 u105 105) u123 123),(R u120 Z3292 120)⟩,⟨⟨Z618,Z4129,Z618,Z618⟩,(R u32 Z1544 32),Z2422,Z3524⟩,⟨Z845,Z1763,Z2689,Z3760⟩⟩,⟨⟨⟨Z163,Z3935,Z163,Z163⟩,(R u70 Z1095 70),(R u71 Z1991 71),(R u120 Z2903 120)⟩,⟨⟨(R u90 Z457 90),Z4025,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u91 Z1411 91),(R Z2272 u112 112),Z3337⟩,⟨⟨(R u70 Z667 70),Z4156,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u32 Z1611 32) u64 64),(R u121 (R u113 Z2523 113) 121),Z3611⟩,⟨(R u91 Z926 91),Z1812,(R u113 Z2733 113),Z3805⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3958,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),(R u57 Z2067 57),Z3095⟩,⟨⟨Z513,Z4047,Z513,Z513⟩,(R Z1451 u61 61),(R u48 (R u46 Z2333 46) 48),Z3390⟩,⟨(R u71 Z721 71),Z1693,(R u113 Z2571 113),Z3642⟩,⟨(R Z977 u52 52),Z1847,(R u120 Z2780 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3896,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R Z1903 u69 69),Z2823⟩,⟨⟨Z315,Z3982,Z315,Z315⟩,(R (R Z1237 u26 26) u27 27),(R (R Z2169 u110 110) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z579,Z4113,Z579,Z579⟩,(R u90 Z1513 90),(R u48 Z2390 48),Z3488⟩,⟨(R u1 Z798 1),Z1744,Z2676,Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3919,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1067 6),Z1958,Z2850⟩,⟨⟨(R u65 Z405 65),Z4006,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2251,Z3317⟩,⟨⟨(R Z627 u69 69),Z4134,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1571 91),(R Z2429 u112 112),Z3546⟩,⟨(R u90 Z873 90),Z1775,Z2693,Z3776⟩⟩,⟨⟨⟨Z189,Z3940,Z189,Z189⟩,(R u70 Z1102 70),(R u71 Z2000 71),(R u120 Z2908 120)⟩,⟨⟨(R u90 Z466 90),Z4030,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1421,(R u46 Z2278 46),Z3359⟩,⟨⟨(R Z682 u110 110),Z4161,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u1 Z1644 1),(R u121 (R u113 Z2531 113) 121),Z3616⟩,⟨(R u91 Z933 91),(R (R Z1825 u44 44) u52 52),(R Z2750 u125 125),Z3816⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3962,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),Z2075,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z527,Z4081,Z527,Z527⟩,Z1457,(R u48 (R u46 Z2340 46) 48),Z3417⟩,⟨(R u71 Z729 71),Z1705,Z2583,Z3652⟩,⟨Z981,Z1851,Z2787,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R u6 Z1915 6),(R Z2831 u56 56)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3992,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z2193 u44 44) u59 59),Z3245⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,(R u90 Z1525 90),Z2395,Z3498⟩,⟨(R u1 Z809 1),Z1748,Z2681,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3925,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1074 6),(R u7 Z1968 7),(R u120 Z2890 120)⟩,⟨⟨Z434,Z4012,Z434,Z434⟩,(R u32 Z1394 32),Z2258,Z3321⟩,⟨⟨Z633,Z4139,Z633,Z633⟩,Z1576,(R Z2433 u112 112),Z3557⟩,⟨(R u90 Z886 90),Z1783,Z2704,Z3784⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3944,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1113 7),Z2005,(R u57 Z2928 57)⟩,⟨⟨Z481,Z4037,Z481,Z481⟩,Z1431,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3376⟩,⟨(R u7 Z695 7),(R u1 Z1655 1),Z2560,Z3623⟩,⟨Z947,Z1830,Z2760,Z3824⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3968,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1156 71),(R u57 Z2081 57),(R Z3103 u123 123)⟩,⟨⟨Z548,Z4087,Z548,Z548⟩,(R (R Z1477 u89 89) u125 125),(R u48 (R u46 Z2345 46) 48),Z3427⟩,⟨(R u32 Z742 32),Z1716,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3660⟩,⟨Z989,Z1869,(R u120 Z2792 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,(R u46 (R u6 Z1925 6) 46),(R u120 Z2837 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3996,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u90 Z1321 90) u122 122),Z2203,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z610,Z4123,Z610,Z610⟩,(R u32 Z1536 32),Z2401,Z3512⟩,⟨(R u113 (R u65 Z828 65) 113),Z1754,(R u120 Z2685 120),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3929,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),(R u7 Z1976 7),(R u120 Z2897 120)⟩,⟨⟨(R u90 Z450 90),Z4018,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u91 (R u90 Z1404 90) 91),Z2265,Z3328⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4151,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u32 Z1601 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3591⟩,⟨Z902,Z1795,(R (R Z2725 u49 49) u61 61),Z3791⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3952,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1122 7),Z2038,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z504,Z4042,Z504,Z504⟩,Z1439,(R (R Z2328 u105 105) u125 125),Z3384⟩,⟨(R u7 Z704 7),(R u113 (R u65 Z1676 65) 113),(R (R Z2566 u49 49) u58 58),Z3633⟩,⟨Z963,Z1837,Z2771,Z3837⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3974,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1174 32),(R u46 Z2122 46),Z3199⟩,⟨⟨(R Z553 u44 44),Z4103,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1483 32),Z2382,Z3436⟩,⟨(R u32 Z751 32),Z1727,(R (R Z2620 u49 49) u59 59),Z3670⟩,⟨Z999,Z1879,Z2797,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1004,Z1892,Z2819⟩,⟨⟨(R u71 Z312 71),Z3979,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u96 96),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3211⟩,⟨⟨Z575,Z4110,Z575,Z575⟩,(R u32 Z1497 32),(R u48 Z2387 48),Z3445⟩,⟨(R (R Z791 u96 96) u112 112),Z1741,Z2639,Z3708⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3916,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,(R u70 Z1947 70),Z2846⟩,⟨⟨(R u1 Z383 1),Z4003,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2220 u105 105) u123 123),(R u120 Z3295 120)⟩,⟨⟨Z619,Z4130,Z619,Z619⟩,Z1549,Z2424,Z3531⟩,⟨Z849,Z1768,(R u120 Z2690 120),Z3762⟩⟩,⟨⟨⟨Z164,Z3936,Z164,Z164⟩,(R u70 Z1097 70),(R u71 Z1993 71),(R u120 Z2905 120)⟩,⟨⟨(R u90 Z459 90),Z4026,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u90 Z1415 90),(R Z2274 u112 112),Z3339⟩,⟨⟨(R u70 Z670 70),Z4157,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u32 Z1612 32) u64 64),(R u121 (R u113 Z2525 113) 121),Z3613⟩,⟨Z928,(R (R Z1820 u44 44) u52 52),Z2736,Z3806⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3959,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),(R u57 Z2070 57),Z3096⟩,⟨⟨(R u91 Z516 91),Z4078,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1452 u61 61),(R u46 Z2335 46),Z3412⟩,⟨(R u71 Z723 71),Z1696,(R u113 Z2573 113),Z3645⟩,⟨Z978,Z1848,(R u120 Z2781 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3897,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R Z1904 u69 69),Z2824⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3987,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u90 Z1306 90),Z2170,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z580,Z4114,Z580,Z580⟩,(R u90 Z1514 90),(R u48 Z2392 48),Z3489⟩,⟨(R u1 Z800 1),Z1745,(R u120 Z2678 120),Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3920,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1069 6),(R u7 Z1962 7),Z2858⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4009,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1375,Z2252,Z3318⟩,⟨⟨(R Z628 u69 69),Z4135,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1572 91),(R Z2430 u112 112),Z3550⟩,⟨Z875,Z1777,Z2697,Z3778⟩⟩,⟨⟨⟨Z190,Z3941,Z190,Z190⟩,(R u70 Z1103 70),(R u71 Z2002 71),(R u120 Z2909 120)⟩,⟨⟨Z469,Z4031,Z469,Z469⟩,Z1428,(R u46 Z2285 46),Z3372⟩,⟨⟨Z686,Z4165,Z686,Z686⟩,(R u1 Z1647 1),(R u121 (R u113 Z2532 113) 121),Z3618⟩,⟨(R u91 Z935 91),Z1826,Z2753,Z3817⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3965,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),(R u57 Z2076 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z532,Z4083,Z532,Z532⟩,Z1462,(R u48 (R u46 Z2341 46) 48),Z3422⟩,⟨(R u71 Z730 71),Z1707,Z2586,Z3654⟩,⟨Z982,Z1852,Z2788,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R u46 (R u6 Z1920 6) 46),(R u120 Z2834 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3993,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2194 u44 44) u59 59),Z3247⟩,⟨⟨(R Z601 u5 5),Z4120,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u90 Z1526 90),Z2396,Z3501⟩,⟨(R Z814 u49 49),Z1749,Z2682,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3926,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1076 6),(R u7 Z1971 7),(R u120 Z2891 120)⟩,⟨⟨(R Z442 u26 26),Z4013,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1395,Z2259,Z3323⟩,⟨⟨(R u6 Z641 6),Z4147,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1578 91),(R u48 (R u46 Z2437 46) 48),Z3559⟩,⟨(R u90 Z889 90),Z1786,Z2710,Z3786⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3945,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),Z2011,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z495 u27 27),Z4038,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1433,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3378⟩,⟨(R u7 Z697 7),(R Z1661 u49 49),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3625⟩,⟨Z951,Z1832,Z2761,Z3830⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3969,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,(R u57 Z2083 57),Z3158⟩,⟨⟨(R Z550 u44 44),Z4088,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1479 u89 89) u125 125),(R u46 Z2346 46),Z3432⟩,⟨(R u32 Z745 32),Z1718,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3661⟩,⟨Z993,(R Z1874 u5 5),(R u120 Z2793 120),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,Z1048,(R u70 Z1935 70),(R u120 Z2838 120)⟩,⟨⟨Z368,Z3997,Z368,Z368⟩,(R u91 Z1353 91),Z2205,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z612,Z4125,Z612,Z612⟩,(R u32 Z1537 32),Z2419,Z3515⟩,⟨(R u65 Z830 65),Z1757,(R u120 Z2686 120),Z3749⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3930,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),(R u7 Z1977 7),(R u120 Z2899 120)⟩,⟨⟨Z451,Z4021,Z451,Z451⟩,(R u91 (R u90 Z1405 90) 91),Z2269,Z3331⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4152,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u32 Z1608 32),(R u121 (R u113 Z2516 113) 121),Z3598⟩,⟨Z905,Z1798,(R (R Z2726 u49 49) u61 61),Z3792⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3955,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R u120 Z2043 120),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z506 91),Z4043,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1440,(R u48 (R u46 Z2330 46) 48),Z3385⟩,⟨(R u7 Z706 7),(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58),Z3635⟩,⟨(R Z973 u52 52),Z1839,(R Z2776 u56 56),Z3854⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3975,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1186 u56 56),(R u46 Z2135 46),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z556,Z4104,Z556,Z556⟩,(R u32 Z1484 32),(R u48 Z2383 48),Z3437⟩,⟨(R u48 (R u32 Z755 32) 48),Z1730,(R u113 Z2623 113),Z3689⟩,⟨Z1000,Z1880,Z2804,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3885,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1006,Z1895,Z2820⟩,⟨⟨(R u71 Z313 71),Z3980,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1234 57),(R (R Z2167 u105 105) u122 122),Z3231⟩,⟨⟨Z577,Z4111,Z577,Z577⟩,(R Z1506 u26 26),(R u48 Z2388 48),Z3446⟩,⟨Z792,Z1742,(R Z2645 u123 123),Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3917,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1060 6),(R u70 Z1950 70),Z2847⟩,⟨⟨(R u65 Z396 65),Z4004,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z2221 u123 123),(R u120 Z3301 120)⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,Z1550,Z2425,Z3534⟩,⟨Z858,Z1769,(R u120 Z2691 120),Z3763⟩⟩,⟨⟨⟨Z187,Z3937,Z187,Z187⟩,(R u70 Z1099 70),(R u71 Z1997 71),(R u120 Z2906 120)⟩,⟨⟨Z460,Z4027,Z460,Z460⟩,(R u90 Z1416 90),(R Z2275 u112 112),Z3341⟩,⟨⟨(R u70 Z673 70),Z4159,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u32 Z1613 32) u64 64),(R u121 (R u113 Z2528 113) 121),Z3614⟩,⟨(R u91 Z929 91),(R (R Z1823 u44 44) u52 52),(R u113 Z2738 113),Z3810⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3960,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),(R u57 Z2072 57),Z3097⟩,⟨⟨(R u91 Z519 91),Z4079,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1453 u61 61),(R u46 Z2337 46),Z3413⟩,⟨(R u71 Z726 71),Z1701,(R u113 Z2577 113),Z3647⟩,⟨Z979,Z1849,(R u120 Z2782 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1025 u5 5),Z1905,(R Z2829 u56 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3988,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u90 Z1307 90),Z2181,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z590,Z4116,Z590,Z590⟩,Z1516,Z2393,Z3491⟩,⟨(R u1 Z804 1),Z1746,(R u120 Z2679 120),Z3719⟩⟩,⟨⟨⟨Z88,Z3921,Z88,Z88⟩,(R u6 Z1071 6),(R u7 Z1965 7),(R u120 Z2886 120)⟩,⟨⟨Z421,Z4010,Z421,Z421⟩,(R u32 Z1392 32),Z2253,Z3319⟩,⟨⟨(R Z630 u69 69),Z4137,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1573 91),(R Z2431 u112 112),Z3553⟩,⟨(R u90 Z880 90),Z1778,Z2700,Z3780⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3942,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1105,(R u71 Z2003 71),(R u120 Z2910 120)⟩,⟨⟨Z474,Z4034,Z474,Z474⟩,Z1429,(R Z2302 u61 61),Z3373⟩,⟨⟨(R u7 Z691 7),Z4166,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1649 1),(R u113 Z2537 113),Z3619⟩,⟨(R u91 Z939 91),Z1827,Z2758,Z3820⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3966,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),(R u57 Z2078 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z533,Z4084,Z533,Z533⟩,Z1468,(R u48 (R u46 Z2342 46) 48),Z3424⟩,⟨(R u71 Z732 71),Z1710,(R Z2593 u122 122),Z3656⟩,⟨Z984,Z1860,(R u120 Z2790 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3903,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R u6 Z1921 6),(R u120 Z2835 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3994,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2195 u44 44) u59 59),Z3257⟩,⟨⟨(R Z602 u5 5),Z4121,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1531 u96 96),Z2398,Z3505⟩,⟨(R u65 Z821 65),Z1751,Z2683,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3927,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),(R u7 Z1973 7),(R u120 Z2893 120)⟩,⟨⟨(R Z446 u26 26),Z4014,(R Z446 u26 26),(R Z446 u26 26)⟩,(R (R Z1399 u26 26) u27 27),Z2263,Z3324⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4148,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u91 Z1579 91),(R u48 (R u46 Z2439 46) 48),Z3560⟩,⟨Z894,Z1789,(R (R Z2721 u49 49) u61 61),Z3787⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3946,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R u48 Z2016 48),Z3052⟩,⟨⟨(R Z500 u27 27),Z4039,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1434,(R (R Z2326 u110 110) u125 125),Z3380⟩,⟨(R u7 Z700 7),(R u65 Z1670 65),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3629⟩,⟨Z952,Z1833,Z2762,Z3833⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3970,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,Z2086,(R u46 Z3178 46)⟩,⟨⟨(R Z551 u44 44),Z4089,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1480 u89 89) u125 125),(R u46 Z2348 46),Z3433⟩,⟨(R u48 Z746 48),Z1721,(R (R Z2617 u49 49) u52 52),Z3663⟩,⟨Z995,(R Z1875 u5 5),(R u120 Z2794 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3911,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1051 u69 69),(R u70 Z1938 70),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z370 1),Z3998,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u91 Z1354 91),Z2214,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z613,Z4126,Z613,Z613⟩,(R u32 Z1538 32),Z2420,Z3517⟩,⟨(R u113 (R u65 Z834 65) 113),Z1758,Z2687,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3933,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),(R u7 Z1978 7),(R u120 Z2900 120)⟩,⟨⟨(R u90 Z453 90),Z4022,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u91 Z1409 91),(R Z2270 u112 112),Z3333⟩,⟨⟨(R u70 Z661 70),Z4153,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u32 Z1609 32) u64 64),(R u121 (R u113 Z2519 113) 121),Z3602⟩,⟨(R Z919 u27 27),Z1799,(R u113 Z2727 113),Z3801⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3956,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R u120 Z2049 120),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u91 Z510 91),Z4045,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1445,(R u48 (R u46 Z2331 46) 48),Z3386⟩,⟨(R u71 Z714 71),(R u113 (R u65 Z1682 65) 113),(R u113 Z2568 113),Z3637⟩,⟨(R Z975 u52 52),Z1840,(R Z2777 u56 56),Z3858⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3976,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u120 Z1193 120),(R (R Z2141 u44 44) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z557,Z4106,Z557,Z557⟩,(R u32 Z1485 32),(R u48 Z2384 48),Z3439⟩,⟨(R u48 (R u32 Z758 32) 48),Z1731,(R u113 Z2624 113),Z3690⟩,⟨Z1001,Z1883,Z2806,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454614 ok2454614)
