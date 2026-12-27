import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2156231 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3326221) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 14631370824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9445602264933595545776) (lf 53332690051153)) (node (node (lf 9961593105864873607174) (lf 3277149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167038635) (lf 8486466154191170060422) (lf 132506789388489)) (node (node (lf 84023517438318590189256710) (lf 11274616839) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827497320592) (lf 4058707078566841499718) (lf 69826572574799)) (node (node (lf 2214846487) (lf 105563317338136) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 123709622509781) (lf 207816154234938))) (node (node (node (lf 303109) (lf 3277083) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 139652204838996) (lf 2751782947) (lf 2751782947)) (lf 1613893) (lf 1013431976446263456)) (node (node (lf 1187977) (lf 3195259) (lf 1187977) (lf 1187977)) (lf 7315365933) (lf 128107668906181) (lf 7449976939)) (node (node (lf 88520954929301) (lf 15033491552) (lf 88520954929301) (lf 88520954929301)) (lf 507942) (lf 53331750395977) (lf 131407411994831)) (node (node (lf 14966579351) (lf 116559507521576) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 136904298930377) (lf 141304358756543))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 125359358771296) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125908377182403) (lf 129757943210180)) (node (node (lf 29138736029715) (lf 12080685108) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 129207314784459) (lf 62129722712109)) (node (node (lf 32437539397651) (lf 11275477032) (lf 32437539397651) (lf 32437539397651)) (lf 1116998273120764056) (lf 8855446076609906966672) (lf 62129789829200)) (node (node (lf 123705863954589) (lf 123157382692916) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117023) (lf 53332690001999) (lf 141304358772929))) (node (node (node (lf 9887797121271134814212) (lf 3293509) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 136355146301546) (lf 128105521160357) (lf 128105521160357)) (lf 47834057990211) (lf 130857454854310)) (node (node (lf 117110136316053) (lf 15301910628) (lf 117110136316053) (lf 117110136316053)) (lf 35737416622121) (lf 14027432139) (lf 16175177957)) (node (node (lf 2214830107) (lf 15033573472) (lf 2214830107) (lf 2214830107)) (lf 104466155389082) (lf 6174711828) (lf 9445818464107209818288)) (node (node (lf 23092294615075) (lf 131953878499386) (lf 23092294615075) (lf 23092294615075)) (lf 35738154827808) (lf 140202833862863) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 128656283091016) (lf 125905692565667) (lf 125905692565667)) (lf 9445602263833815416992) (lf 53332622934096)) (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 40136939708425) (lf 128108474212521)) (node (node (lf 118208171532435) (lf 12482723847) (lf 118208171532435) (lf 118208171532435)) (lf 4026966052) (lf 16040730831) (lf 61030076833839)) (node (node (lf 4228112407) (lf 14630977560) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 123709622509769) (lf 2097340))) (node (node (node (lf 1351813) (lf 3277089) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 126458199326806) (lf 6912548903) (lf 6912548903)) (lf 55530505150531) (lf 1153045214162190496)) (node (node (lf 1204243) (lf 3342715) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 8560262142083443769540) (lf 131407546245323)) (node (node (lf 119307817394325) (lf 15436144742) (lf 119307817394325) (lf 119307817394325)) (lf 106115288703145) (lf 101553310987325458780586000) (lf 140203773452495)) (node (node (lf 53328528793629) (lf 125355600674856) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956079) (lf 9150593986187843240136) (lf 140754602934462))) (node (node (node (lf 110512261243017) (lf 3211569) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 136354475212896) (lf 26940786663433) (lf 26940786663433)) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 29139004497941) (lf 12885991488) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 1053955576194228418) (lf 62129722662957)) (node (node (lf 102815008792731) (lf 12483436602) (lf 102815008792731) (lf 102815008792731)) (lf 4094124075) (lf 1794261) (lf 62129789599792)) (node (node (lf 106113677893785) (lf 131953475846196) (lf 106113677893785) (lf 106113677893785)) (lf 1144019871287689390) (lf 69825498701855) (lf 17248952545))) (node (node (node (lf 1286277) (lf 3227975) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 139654620758136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98530627489893313900199942) (lf 130857387475110)) (node (node (lf 7822230218758660702340) (lf 15704563818) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62125695672361) (lf 15906513101) (lf 16175177901)) (node (node (lf 4093878293) (lf 15436226662) (lf 4093878293) (lf 4093878293)) (lf 35738222026781) (lf 118761551593620) (lf 141303956185305)) (node (node (lf 93469629776035) (lf 116561118134336) (lf 93469629776035) (lf 93469629776035)) (lf 106115691389089) (lf 122610245099679) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (lf 5033746499) (lf 53332488618016)) (node (node (lf 1695903) (lf 3342701) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 43985364615176) (lf 136904835670185)) (node (node (lf 963857191810515078) (lf 13422362631) (lf 963857191810515078) (lf 963857191810515078)) (lf 103916265447573) (lf 14966972615) (lf 110621361574202983892762670)) (node (node (lf 10805829787) (lf 128653061865496) (lf 10805829787) (lf 10805829787)) (lf 12953559197) (lf 119311441666201) (lf 2089087))) (node (node (node (lf 188423) (lf 3227941) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 139652339056726) (lf 6912598055) (lf 6912598055)) (lf 55531042054213) (lf 7248584740)) (node (node (lf 14295127719955) (lf 1187845) (lf 14295127719955) (lf 14295127719955)) (lf 12684992677) (lf 8560262142083443769480) (lf 130857723322570)) (node (node (lf 7969714099905612644488) (lf 16107233392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 123709085573321) (lf 8855513644349823500462)) (node (node (lf 35736342732825) (lf 136350717116456) (lf 35736342732825) (lf 35736342732825)) (lf 8523341883) (lf 14967070875) (lf 17249067249))) (node (node (node (lf 237585) (lf 3195197) (lf 237585) (lf 237585)) (node (lf 26391030841352) (lf 131956697071716) (lf 26391030841352) (lf 26391030841352)) (lf 8412670172895966150788) (lf 7382818854)) (node (node (lf 83417800140907063963435012) (lf 14228168788) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745452199) (lf 5167996997) (lf 16175177963)) (node (node (lf 120409073885339) (lf 13422960712) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 1761475) (lf 132507192107217)) (node (node (lf 7084274890716363292816) (lf 109963645616186) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1581121) (lf 12913288357932668928030) (lf 141303956119745))) (node (node (node (lf 1679517) (lf 3195211) (lf 1679517) (lf 1679517)) (lf 8560118009301034107016) (lf 118211393167559) (lf 128108608659625)) (node (node (lf 47830433718291) (lf 16644087928) (lf 47830433718291) (lf 47830433718291)) (lf 91882494582086001678942224) (lf 5436465223) (lf 1957999)) (node (node (lf 10537361557) (lf 16107315312) (lf 10537361557) (lf 10537361557)) (lf 35738221977629) (lf 6308945942) (lf 140754200363224)) (node (node (lf 29140078338083) (lf 125357211287616) (lf 29140078338083) (lf 29140078338083)) (lf 141300197744801) (lf 140202699579551) (lf 3227913)))) (node (node (node (node (lf 873787397950718084) (lf 3277079) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 126458065109076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1614019) (lf 141302345490593)) (node (node (lf 139273) (lf 3342703) (lf 139273) (lf 139273)) (lf 4094042157) (lf 128107668906183) (lf 9150634525732254580904)) (node (node (lf 17593863946260) (lf 14362001415) (lf 17593863946260) (lf 17593863946260)) (lf 101167217803412) (lf 1712209) (lf 132507192058031)) (node (node (lf 10671579287) (lf 98967321215016) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 123709622493337) (lf 69826438225983))) (node (node (node (lf 1237127) (lf 3211559) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 15705260138) (lf 127005338443943) (lf 127005338443943)) (lf 112713432342723) (lf 130307766132933)) (node (node (lf 10403111059) (lf 10201636888) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 1486246156383649867) (lf 130857655943338)) (node (node (lf 7969822190145161560200) (lf 17046757502) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184537) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 87045020344130017658339344) (lf 109963242962996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405487) (lf 53332555767837) (lf 141304358969569))) (node (node (node (lf 368645) (lf 3350935) (lf 368645) (lf 368645)) (node (lf 101716168335497) (lf 131956831289446) (lf 101716168335497) (lf 101716168335497)) (lf 56629748359235) (lf 131407277777095)) (node (node (lf 99516339626131) (lf 1785989) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 6241755205) (lf 130307900350669)) (node (node (lf 837756402579759250) (lf 14362484822) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637226) (lf 981902380739608722) (lf 132507057856721)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (lf 35738221944865) (lf 123710025195679) (lf 3187075))) (node (node (node (lf 385041) (lf 3211601) (lf 385041) (lf 385041)) (lf 102816082665643) (lf 127008023044291) (lf 136904835915977)) (node (node (lf 2080563219) (lf 1105937) (lf 2080563219) (lf 2080563219)) (lf 132503030833321) (lf 6375989323) (lf 62129856929839)) (node (node (lf 12684861589) (lf 17046839422) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 119311441649815) (lf 1153058409375531192)) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728433) (lf 9371954918371161129118) (lf 3195149))))) (node (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 123158724870216) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595545760) (lf 53332690051105)) (node (node (lf 1302673) (lf 3342685) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 8486466157489704943750) (lf 132506789388457)) (node (node (lf 87421443301523) (lf 11275395112) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827363070096) (lf 14027448523) (lf 69826572574767)) (node (node (lf 4228128799) (lf 109961363914776) (lf 4228128799) (lf 4228128799)) (lf 12685107381) (lf 119311441764553) (lf 17248919741))) (node (node (node (lf 565253) (lf 3178785) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 14631485526) (lf 56627600613411) (lf 56627600613411)) (lf 46734143692867) (lf 1153045214564909216)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (lf 11879686315) (lf 128106595131529) (lf 7449960523)) (node (node (lf 119307280507029) (lf 15301640199) (lf 119307280507029) (lf 119307280507029)) (lf 507926) (lf 62127843418185) (lf 131407411994799)) (node (node (lf 14966841503) (lf 117659019165736) (lf 14966841503) (lf 14966841503)) (lf 4362592303) (lf 123709622395033) (lf 140203773386943))) (node (node (node (lf 79790579942186610048679940) (lf 3244331) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 126458870415456) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 129757943210148)) (node (node (lf 46730922074131) (lf 12482723845) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 129207314800843) (lf 59930565189709)) (node (node (lf 32437673615379) (lf 12080021521) (lf 32437673615379) (lf 32437673615379)) (lf 1116998273120665752) (lf 8855446076609906933904) (lf 62129789829168)) (node (node (lf 106113677910169) (lf 125356405981236) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866543) (lf 69825498701911) (lf 17249018097))) (node (node (node (lf 1286289) (lf 3342661) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 139653681234026) (lf 128104447385737) (lf 128104447385737)) (lf 56630151012419) (lf 1071984270166769830)) (node (node (lf 117110136348821) (lf 15435874309) (lf 117110136348821) (lf 117110136348821)) (lf 62125695688745) (lf 13758980293) (lf 132507057823949)) (node (node (lf 2214830101) (lf 15301640209) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 5704810516) (lf 9445818464106941382832)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (lf 106115691421881) (lf 140202833862815) (lf 3260675)))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 131954818023496) (lf 125906229436579) (lf 125906229436579)) (lf 1597507) (lf 53332622934048)) (node (node (lf 1433735) (lf 3342687) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 43985364631620) (lf 136905372803273)) (node (node (lf 711652314142883974) (lf 12483354682) (lf 711652314142883974) (lf 711652314142883974)) (lf 4026966036) (lf 13893198023) (lf 69826438291535)) (node (node (lf 6375596055) (lf 123155503644696) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 136904298930391) (lf 17181802684))) (node (node (node (lf 1613957) (lf 3293473) (lf 1613957) (lf 1613957)) (node (lf 3154436131) (lf 128657222615126) (lf 3154436131) (lf 3154436131)) (lf 55531042021443) (lf 1876069)) (node (node (lf 1543675923) (lf 1105925) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 7969930299079227113608) (lf 131407546245291)) (node (node (lf 101715094446217) (lf 15704342535) (lf 101715094446217) (lf 101715094446217)) (lf 106115288703129) (lf 101553901283135817486237712) (lf 140203773452463)) (node (node (lf 35736342749209) (lf 126455112319016) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956063) (lf 9150593986187843240088) (lf 1153061708313116862))) (node (node (node (lf 6198790635083801870468) (lf 3260721) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 139653010145376) (lf 26940786647049) (lf 26940786647049)) (lf 7822338331541218279556) (lf 1892455)) (node (node (lf 46731190542357) (lf 13422362629) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 1053962173398212802) (lf 13429734148749316948012)) (node (node (lf 120407194837147) (lf 12885426193) (lf 120407194837147) (lf 120407194837147)) (lf 4228341803) (lf 1745091) (lf 62129655382064)) (node (node (lf 123705863938201) (lf 136351522422836) (lf 123705863938201) (lf 123705863938201)) (lf 1144019871287689374) (lf 69825364418639) (lf 17248952513))) (node (node (node (lf 1417349) (lf 3293511) (lf 1417349) (lf 1417349)) (lf 8560081976655523119240) (lf 98531217785703672605851654) (lf 132506789404901)) (node (node (lf 7822230220957683957892) (lf 16107044869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446957) (lf 15906480325) (lf 15906676941)) (node (node (lf 6241361941) (lf 15704342545) (lf 6241361941) (lf 6241361941)) (lf 33539064504365) (lf 1761367) (lf 141303956185273)) (node (node (lf 1351717) (lf 117660629778496) (lf 1351717) (lf 1351717)) (lf 141300197744825) (lf 140202699612367) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 14631469140) (lf 125906229502117) (lf 125906229502117)) (lf 40686628405315) (lf 141302345490649)) (node (node (lf 1695919) (lf 3211631) (lf 1695919) (lf 1695919)) (lf 3288703019) (lf 128106595147973) (lf 9150666052579048063176)) (node (node (lf 1253401) (lf 13422878792) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 16040714439) (lf 132507192090855)) (node (node (lf 10805829783) (lf 131951596797976) (lf 10805829783) (lf 10805829783)) (lf 12685058221) (lf 136903762043033) (lf 8523735135))) (node (node (node (lf 319495) (lf 3309861) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 15034171488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 6778552356)) (node (node (lf 10134659219) (lf 1089553) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 8560262142083443753096) (lf 130857723322538)) (node (node (lf 7969822190145161576596) (lf 16643981319) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 132506252353743) (lf 9372026984762365821102)) (node (node (lf 53328528777241) (lf 139649252048936) (lf 53328528777241) (lf 53328528777241)) (lf 8523341871) (lf 14698504347) (lf 17249067233))) (node (node (node (lf 368657) (lf 3277117) (lf 368657) (lf 368657)) (node (lf 26391030824968) (lf 136354743648356) (lf 26391030824968) (lf 26391030824968)) (lf 8412670172896167501956) (lf 60480052314150)) (node (node (lf 83418980732527781374738436) (lf 14362001413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226795) (lf 5436448837) (lf 132507057873101)) (node (node (lf 102815008776339) (lf 14227767313) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 1761427) (lf 141303419363561)) (node (node (lf 8264866511433774596240) (lf 116560715481146) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356260913) (lf 123710025195735) (lf 141303419248833))) (node (node (node (lf 1679533) (lf 3293515) (lf 1679533) (lf 1679533)) (lf 1400875) (lf 127007486189767) (lf 136905372803303)) (node (node (lf 2080579607) (lf 17046683653) (lf 2080579607) (lf 2080579607)) (lf 106114751783081) (lf 6376005711) (lf 62129856929895)) (node (node (lf 12684861595) (lf 16643981329) (lf 12684861595) (lf 12684861595)) (lf 11658630518499585654812) (lf 5839044630) (lf 140754200363192)) (node (node (lf 55528357404707) (lf 126456722931776) (lf 55528357404707) (lf 55528357404707)) (lf 106115557171361) (lf 9371954918371161194702) (lf 3260681)))) (node (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 128657088397396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624729795) (lf 141302345441441)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (lf 7315267629) (lf 128106595147913) (lf 9150666052579047833768)) (node (node (lf 13745371906056) (lf 14362402902) (lf 13745371906056) (lf 13745371906056)) (lf 103366241058964) (lf 53331750412361) (lf 140203907735759)) (node (node (lf 12819095707) (lf 102265856147496) (lf 12819095707) (lf 12819095707)) (lf 4362592315) (lf 136903762026697) (lf 69826371108926))) (node (node (node (lf 1368199) (lf 3227943) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 16107913328) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 130307766132901)) (node (node (lf 1237139) (lf 11274616837) (lf 1237139) (lf 1237139)) (lf 3288719399) (lf 120410416455883) (lf 1941613)) (node (node (lf 1269787) (lf 10200743953) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 87046200935750735069642768) (lf 116560312827956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691405471) (lf 1567305453124812828) (lf 141304358969537))) (node (node (node (lf 368669) (lf 3178821) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 136354877866086) (lf 128105521160359) (lf 128105521160359)) (lf 47834058006599) (lf 131407277777063)) (node (node (lf 117110136283283) (lf 15033171973) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 7315497029) (lf 130307900350637)) (node (node (lf 981871590655615122) (lf 1785873) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637210) (lf 1744981) (lf 141303419314385)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (lf 35738289143856) (lf 123710025162959) (lf 3195139))) (node (node (node (lf 647185) (lf 3260753) (lf 647185) (lf 647185)) (lf 129204361732267) (lf 127008023109831) (lf 136904835915945)) (node (node (lf 47830836371475) (lf 1187975) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607913) (lf 6375989319) (lf 69826572574823)) (node (node (lf 846764701413228692) (lf 92369177608216) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115557187741) (lf 14967038151) (lf 1040491)) (node (node (lf 55528894308389) (lf 139650862661696) (lf 55528894308389) (lf 55528894308389)) (lf 141300197728417) (lf 9371954918370892693662) (lf 3244301))))) (node (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 125357748158536) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933595480224) (lf 53332689952801)) (node (node (lf 1433745) (lf 3162463) (lf 1433745) (lf 1433745)) (lf 129204361715875) (lf 1646665) (lf 136904835899593)) (node (node (lf 118207768879251) (lf 12080021511) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 14027448519) (lf 69826438324327)) (node (node (lf 6375612447) (lf 116558433779736) (lf 6375612447) (lf 6375612447)) (lf 12685107373) (lf 136903762043093) (lf 2097388))) (node (node (node (lf 1122437) (lf 3211553) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 123159664394326) (lf 3154452519) (lf 3154452519)) (lf 55530236715075) (lf 1153045214564843680)) (node (node (lf 1450129) (lf 3277179) (lf 1450129) (lf 1450129)) (lf 11611234469) (lf 128107668971721) (lf 7449960491)) (node (node (lf 88520954912905) (lf 15301927012) (lf 88520954912905) (lf 88520954912905)) (lf 311318) (lf 62128917192781) (lf 140203773485263)) (node (node (lf 8191210140627843104918) (lf 14631108648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592287) (lf 136904298930329) (lf 140754603065566))) (node (node (node (lf 79791760533807327459983364) (lf 3309867) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 128657893703776) (lf 26940786663461) (lf 26940786663461)) (lf 125907840344261) (lf 127558718357668)) (node (node (lf 46731190509587) (lf 12483338298) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 129207314768067) (lf 59930565189677)) (node (node (lf 1270031589472165906) (lf 12080783412) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1531963) (lf 8855446076609772716176) (lf 508967238280806448)) (node (node (lf 123705863954585) (lf 126455917625396) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866527) (lf 53332690001951) (lf 17249018081))) (node (node (node (lf 1417361) (lf 3162439) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 136355548954736) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 127558852591782)) (node (node (lf 6641530511650192507012) (lf 15436128358) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446959) (lf 15906480331) (lf 132507057823917)) (node (node (lf 4093911069) (lf 15302008932) (lf 4093911069) (lf 4093911069)) (lf 35738222026805) (lf 50583239688212) (lf 9445818463007429755056)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (lf 106115691421873) (lf 122610245099727) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 136352864600136) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 436900847076114464)) (node (node (lf 1695879) (lf 3178861) (lf 1695879) (lf 1695879)) (lf 1053937981860438178) (lf 40136872591368) (lf 136905372803241)) (node (node (lf 963853893275631750) (lf 12885426183) (lf 963853893275631750) (lf 963853893275631750)) (lf 3557064724) (lf 14966972619) (lf 69826438291503)) (node (node (lf 6375858207) (lf 125354526933016) (lf 6375858207) (lf 6375858207)) (lf 12953559221) (lf 123709622509721) (lf 1933500))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 131955757547606) (lf 56628003266595) (lf 56628003266595)) (lf 46734412161093) (lf 59930162274341)) (node (node (lf 1812111379) (lf 1089543) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 8560226109437932765320) (lf 130307900137643)) (node (node (lf 119309428007061) (lf 15704580202) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184565) (lf 101553901350691461298487312) (lf 9372026984762366017742)) (node (node (lf 53328528793625) (lf 128654135607336) (lf 53328528793625) (lf 53328528793625)) (lf 4228341807) (lf 9150593986187843141784) (lf 140203706269886))) (node (node (node (lf 7379382255801213173892) (lf 3309873) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26391030841380) (lf 126459138850916) (lf 26391030841380) (lf 26391030841380)) (lf 8412634141899923931268) (lf 61029808136231)) (node (node (lf 46732801155093) (lf 13422862408) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 1679437) (lf 13429720636300764741676)) (node (node (lf 102814874558611) (lf 12886089792) (lf 102814874558611) (lf 102814874558611)) (lf 4228341787) (lf 1745043) (lf 132507192107241)) (node (node (lf 123708011454621) (lf 139650057355316) (lf 123708011454621) (lf 123708011454621)) (lf 1144019871287591070) (lf 69825364418591) (lf 17248821441))) (node (node (node (lf 1679493) (lf 3342663) (lf 1679493) (lf 1679493)) (lf 8560118005452542083208) (lf 118210990497987) (lf 136904835916005)) (node (node (lf 1237015) (lf 16107217008) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 1062963875027697860) (lf 15906676909)) (node (node (lf 6241624093) (lf 15704662122) (lf 6241624093) (lf 6241624093)) (lf 33539064504349) (lf 52232641372183) (lf 141303956054201)) (node (node (lf 29139809902627) (lf 14631305280) (lf 29139809902627) (lf 29139809902627)) (lf 106115691323553) (lf 140202699612319) (lf 3178761)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 123159530176596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13356277955) (lf 123710025179297)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (lf 3020251173) (lf 119311039013063) (lf 9150666052579048063144)) (node (node (lf 18143619768341) (lf 14227767303) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524836) (lf 16040845519) (lf 140203907735787)) (node (node (lf 12819112095) (lf 136349643374616) (lf 12819112095) (lf 12819112095)) (lf 12685058205) (lf 123709622493385) (lf 8523735103))) (node (node (node (lf 581639) (lf 3326245) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 15302606948) (lf 96218610196643) (lf 96218610196643)) (lf 97926090784102505085681668) (lf 59380406452260)) (node (node (lf 10403094675) (lf 1187973) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 1663051) (lf 1071986469458493610)) (node (node (lf 7969822186296669536392) (lf 16644104312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 123709085556937) (lf 9372026984762097385646)) (node (node (lf 53330676293661) (lf 102266661453876) (lf 53330676293661) (lf 53330676293661)) (lf 8523341855) (lf 122060489179290) (lf 17249067201))) (node (node (node (lf 630801) (lf 3309885) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 139653278580836) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 6912786470)) (node (node (lf 86321931657363) (lf 14362386518) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 6241787981) (lf 132507057873069)) (node (node (lf 120409073901723) (lf 14228267092) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 1794243) (lf 132507192074449)) (node (node (lf 8265006124671624773776) (lf 117660227125306) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356260897) (lf 123710025195727) (lf 9482770504547611443392))) (node (node (node (lf 918828892453732484) (lf 3342667) (lf 918828892453732484) (lf 918828892453732484)) (lf 10994520702001000833058) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 47830836387863) (lf 17046741118) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 7449747535) (lf 69826572574827)) (node (node (lf 10805813397) (lf 16644186232) (lf 10805813397) (lf 10805813397)) (lf 11658617006051033448476) (lf 51682885550102) (lf 140754200232120)) (node (node (lf 55528894275619) (lf 128655746220096) (lf 55528894275619) (lf 55528894275619)) (lf 141300197728441) (lf 8265145767599913156766) (lf 3326217)))) (node (node (node (node (lf 73733) (lf 3195163) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 141302345375905)) (node (node (lf 401425) (lf 3162491) (lf 401425) (lf 401425)) (lf 4094009381) (lf 119311039013061) (lf 9150666052578913616040)) (node (node (lf 17593863946248) (lf 1785991) (lf 17593863946248) (lf 17593863946248)) (lf 846777897163456660) (lf 62127843434569) (lf 140203907735727)) (node (node (lf 14966579355) (lf 105564391079976) (lf 14966579355) (lf 14966579355)) (lf 35738356244527) (lf 119311307448473) (lf 141304358887647))) (node (node (node (lf 1630343) (lf 3309863) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 16644784248) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907571876035) (lf 128108474179749)) (node (node (lf 1269907) (lf 11275378728) (lf 1269907) (lf 1269907)) (lf 4228259887) (lf 120410282221763) (lf 62129722712165)) (node (node (lf 17044376608787) (lf 10201735192) (lf 17044376608787) (lf 17044376608787)) (lf 864792845361676440) (lf 8265082710607389065360) (lf 62129856716849)) (node (node (lf 87046201075363972919820304) (lf 117659824472116) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200686117051) (lf 1567303803253391388) (lf 141304358904033))) (node (node (node (lf 630813) (lf 3195205) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 139653412798566) (lf 128104447402121) (lf 128104447402121)) (lf 56630151028807) (lf 128108608413863)) (node (node (lf 99516339658901) (lf 15033475168) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 7315628109) (lf 15906726093)) (node (node (lf 981886983952621714) (lf 1786001) (lf 981886983952621714) (lf 981886983952621714)) (lf 855787295844155546) (lf 51132995510293) (lf 9445818464107210014896)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (lf 35738289143840) (lf 140202833862871) (lf 3219847))) (node (node (node (lf 385055) (lf 3342673) (lf 385055) (lf 385055)) (lf 102815948431523) (lf 7896134315035445444742) (lf 128108608430249)) (node (node (lf 5838659603) (lf 10200743943) (lf 5838659603) (lf 5838659603)) (lf 7084346957107568115856) (lf 7449731143) (lf 62129856897103)) (node (node (lf 1302559) (lf 98966247473176) (lf 1302559) (lf 1302559)) (lf 12953559227) (lf 14430036119) (lf 1040443)) (node (node (lf 55528894341157) (lf 116561655005256) (lf 55528894341157) (lf 55528894341157)) (lf 141300197630113) (lf 9371950412022486253726) (lf 3260685))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 126457259802696) (lf 125905424130211) (lf 125905424130211)) (lf 9445602264933327044768) (lf 53332555735073)) (node (node (lf 1695889) (lf 3277151) (lf 1695889) (lf 1695889)) (lf 129205167055019) (lf 44535120453701) (lf 136904835899561)) (node (node (lf 118208171548823) (lf 12080701492) (lf 118208171548823) (lf 118208171548823)) (lf 33538661720085) (lf 14966989007) (lf 61030076833871)) (node (node (lf 2080595991) (lf 117657945423896) (lf 2080595991) (lf 2080595991)) (lf 12685107357) (lf 119311441764505) (lf 17181802684))) (node (node (node (lf 1220741) (lf 3244321) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 125358687682646) (lf 56628003282983) (lf 56628003282983)) (lf 46734412128323) (lf 9445746397715736690848)) (node (node (lf 1712273) (lf 3309947) (lf 1712273) (lf 1712273)) (lf 12684992683) (lf 128107132035209) (lf 495455339819909162)) (node (node (lf 101715631349909) (lf 15435874311) (lf 101715631349909) (lf 101715631349909)) (lf 4161060886) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 1318945) (lf 123156577386536) (lf 1318945) (lf 1318945)) (lf 8523358271) (lf 136903761928345) (lf 140754603065534))) (node (node (node (lf 79791760605864921497911300) (lf 3178801) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 131956428636256) (lf 22542605918217) (lf 22542605918217)) (lf 125908377215173) (lf 129757741613220)) (node (node (lf 46732801122323) (lf 12885426181) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 981897982156300482) (lf 62129722662989)) (node (node (lf 1270046982769180699) (lf 12482723857) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 4228358203) (lf 1761493) (lf 508967238280806448)) (node (node (lf 123708011454623) (lf 128654940913716) (lf 123708011454623) (lf 123708011454623)) (lf 864796144299262110) (lf 69825498701903) (lf 17249018049))) (node (node (node (lf 1679505) (lf 3211591) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 139654083887216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 1071984270166769830)) (node (node (lf 7822122132367603810436) (lf 15704342533) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605737) (lf 14027432133) (lf 16175177933)) (node (node (lf 6241394717) (lf 15435874321) (lf 6241394717) (lf 6241394717)) (lf 35738222026797) (lf 14564368533) (lf 2039929)) (node (node (lf 11476983971) (lf 109964048269376) (lf 11476983971) (lf 11476983971)) (lf 141300197744829) (lf 140202699612375) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 139651399532616) (lf 125905692598437) (lf 125905692598437)) (lf 5033730115) (lf 53332622835744)) (node (node (lf 1433759) (lf 3309933) (lf 1433759) (lf 1433759)) (lf 1053944579064430763) (lf 43985364631560) (lf 132506789159081)) (node (node (lf 963857191877664902) (lf 12886007872) (lf 963857191877664902) (lf 963857191877664902)) (lf 32988905898004) (lf 16040714443) (lf 110620845065368920025317422)) (node (node (lf 3468267126628559306774) (lf 126454038577176) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12953559213) (lf 136903762043081) (lf 17181802684))) (node (node (node (lf 73735) (lf 3195173) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 136353804124246) (lf 6912532515) (lf 6912532515)) (lf 55530505183301) (lf 7248584772)) (node (node (lf 1812127763) (lf 1106053) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 8560262138234951729288) (lf 131407411765419)) (node (node (lf 6789122479188201341064) (lf 16107044871) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 114912858317001) (lf 9372026984762366017710)) (node (node (lf 53330676293663) (lf 131952670539816) (lf 53330676293663) (lf 53330676293663)) (lf 4228341791) (lf 14967070923) (lf 17249067257))) (node (node (node (lf 7379454313395251101828) (lf 3326257) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542538801160) (lf 128658162139236) (lf 22542538801160) (lf 22542538801160)) (lf 8412670170696942895236) (lf 7382818886)) (node (node (lf 46732801187861) (lf 14227767301) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 5436448843) (lf 132507057873125)) (node (node (lf 120407060603027) (lf 13422362641) (lf 120407060603027) (lf 120407060603027)) (lf 279256166205571098) (lf 1794263) (lf 141303419363565)) (node (node (lf 123708011454617) (lf 105565599039546) (lf 123708011454617) (lf 123708011454617)) (lf 1144019321196232862) (lf 12913153249393488019486) (lf 141303956250849))) (node (node (node (lf 1417373) (lf 3162443) (lf 1417373) (lf 1417373)) (lf 8560118009301034123400) (lf 127007083520195) (lf 128108608659657)) (node (node (lf 1677910035) (lf 16643981317) (lf 1677910035) (lf 1677910035)) (lf 91880723694654925561987088) (lf 1695823) (lf 8855504637150434525356)) (node (node (lf 10805813403) (lf 16107044881) (lf 10805813403) (lf 10805813403)) (lf 35738221977645) (lf 6308945990) (lf 136904835801273)) (node (node (lf 55528088969251) (lf 123158187999296) (lf 55528088969251) (lf 55528088969251)) (lf 141300197744817) (lf 140202699579599) (lf 3211529)))) (node (node (node (node (lf 1597603) (lf 3227927) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 125358553464916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624713411) (lf 141302345490641)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 128107132035271) (lf 8855486620552901755048)) (node (node (lf 18143619768329) (lf 14228185172) (lf 18143619768329) (lf 18143619768329)) (lf 103366442524820) (lf 8781650092566125297862) (lf 140203907735783)) (node (node (lf 14966595743) (lf 139648178307096) (lf 14966595743) (lf 14966595743)) (lf 7084401006900703232156) (lf 136904298930389) (lf 8523604031))) (node (node (node (lf 1122439) (lf 3162407) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 15436824678) (lf 127004935774371) (lf 127004935774371)) (lf 97926681079912863791333380) (lf 59380406452260)) (node (node (lf 1220755) (lf 10200743941) (lf 1220755) (lf 1220755)) (lf 1433647) (lf 1486230763086635074) (lf 129758144315562)) (node (node (lf 7969822190145161576584) (lf 17046683655) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184553) (lf 132505178579145) (lf 1974385)) (node (node (lf 53330676293657) (lf 105565196386356) (lf 53330676293657) (lf 53330676293657)) (lf 96114251527134608856825886) (lf 53332555767885) (lf 141304358969585))) (node (node (node (lf 237573) (lf 3277119) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 128658296356966) (lf 128104984289447) (lf 128104984289447)) (lf 47833655337027) (lf 60480052314150)) (node (node (lf 99516071190675) (lf 1785861) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 7315529805) (lf 15906726117)) (node (node (lf 120409073868947) (lf 14362001425) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 1794195) (lf 141303419347177)) (node (node (lf 8265006124671490523280) (lf 14631256122) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356162593) (lf 140202833862875) (lf 3162371))) (node (node (node (lf 253969) (lf 3178833) (lf 253969) (lf 253969)) (lf 10994736874783114616866) (lf 127007486173379) (lf 132506789404841)) (node (node (lf 5838675991) (lf 1187847) (lf 5838675991) (lf 5838675991)) (lf 106114751766697) (lf 5302214727) (lf 62129856929871)) (node (node (lf 12684894365) (lf 17046683665) (lf 12684894365) (lf 12684894365)) (lf 106115557187765) (lf 122610110881991) (lf 136904768684216)) (node (node (lf 29140078370853) (lf 131954281152576) (lf 29140078370853) (lf 29140078370853)) (lf 106115557105825) (lf 9371954918371161194654) (lf 3178765)))) (node (node (node (node (lf 172037) (lf 3244315) (lf 172037) (lf 172037)) (node (lf 25841275035683) (lf 136353669906516) (lf 25841275035683) (lf 25841275035683)) (lf 1663171) (lf 1153045214564909264)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (lf 7315234853) (lf 128107132035269) (lf 1925227)) (node (node (lf 17593863929864) (lf 15033171975) (lf 17593863929864) (lf 17593863929864)) (lf 4228177943) (lf 62128917192783) (lf 140203773485287)) (node (node (lf 12819095703) (lf 109962437656616) (lf 12819095703) (lf 12819095703)) (lf 35738356244511) (lf 136903762026649) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 17047437438) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125907840311491) (lf 130307497435301)) (node (node (lf 1220629) (lf 12080021509) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 129206375243971) (lf 62129722712141)) (node (node (lf 32437673631771) (lf 11274616849) (lf 32437673631771) (lf 32437673631771)) (lf 1116998273120764072) (lf 8855378520966094717072) (lf 62129722499121)) (node (node (lf 106113677910173) (lf 14631206964) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117039) (lf 1826911) (lf 141304358904001))) (node (node (node (lf 630829) (lf 3227973) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 131957099724906) (lf 128104984289445) (lf 128104984289445)) (lf 56630687899719) (lf 130857454854342)) (node (node (lf 117108525703317) (lf 15301640197) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 3984911095072614334532) (lf 15906726061)) (node (node (lf 1286173) (lf 15033171985) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 6174711876) (lf 8892402629997261095088)) (node (node (lf 2886000675) (lf 128655343566906) (lf 2886000675) (lf 2886000675)) (lf 35738289045536) (lf 123710025162911) (lf 3227907))) (node (node (node (lf 647215) (lf 3195229) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 8486430125394151096454) (lf 136905372803301)) (node (node (lf 5838725143) (lf 10201653272) (lf 5838725143) (lf 5838725143)) (lf 8855234388183685070992) (lf 7449862223) (lf 62129856897071)) (node (node (lf 2214846491) (lf 102264782405656) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 999917878962077846) (lf 876603)) (node (node (lf 88253503491431971867082756) (lf 117661166649416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7121298999747529801888) (lf 1843297) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p2156231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b5e239865e94d72d9c5a688b714d6231c1958b6e94d729ac5ae88bb11962d244698021003a094c17688eb0046123422a8ad711c6093c10e8b4b0cd12d765ae8b6696df2d3445b88ab00362bbc58588df119e03842a6854b0632082c00c4b6d8cea19825aeca6b1176008400e8b0b119e093c129822905da238c475867516ba2d2e38b8b4b11e52c261cd83dc94d72d9c011801f161229ac5a688b7065e2d9a5b5c2fb08012da611a826c94d72d3445b88ab003629aa5b3cae5117d2d9610e866896c711543344b61843a0c8256bc023003a2b5a5aec02300422d7431988de96bf08743304b5d9156006c223865f0c8a11bc105854d00312c0e1be878895c323bc5a688b716062b825abc3830f112b86010801f16ae2b845adc3330ee92d661998772962b1bec3cd4b038042007c57088ef16b21dac3b48b4d116e03b445888ab0046007c00d8b030ac6233c0708135162a013a5accb5911de2d3445b8023003e1ddc2cf8b0896b323bc5a688b70042007c1998ae096af167c5aacb0b119d2d4e35d8746962b1a1c5784b0395e619e458a8b0296a3069c09b4b4d81ee2d325a5c021003e2d2a42bc809112a215a428c8a310a12a7654e887e968f0e541c98b46969f1b5c1be878c969b2d244694b4b95de1df43bd88df1186239c36b830d167622fa5a4c023003e158c2a388ce968f1b9c03a4885913e2212443c023003a2d02406c37706291fae04087eb10191f9640487e5110e173a5a2c73d0c1d2d0e293860e9683149c2484b3f8a4e2cf62df860e96770e0c3c64b3982ae0d8259bc6e300e92cd61c687889667171c3cd4b31888e190258dc6e716352cbe37d864e965b1bec3284b2b8bde2ca639487a4964f11d432f4b25803e007408f4af78f4e2bdc3d44b2385ae0252590c6730ee12c7e22a864e9607008400e869116052c761968774960f0e345834b1b8dd201d258cc5dd0f512c5e34587709037227c40d4b1591c608a445d4af38d222bca589c1a307992c461b18788903b228c40e4b0f85f6101a586c38306b52c2e011801f0ac52c262b188ce960f1ed43c44b058dda01d2581c24f11752c0633d83370ee52bfe38b87a695fb16143ba4afb865a1dca57cc6f10cc12bde2f8871d01292bd61c7807495e70cc43bb4af191be2bbe01180210c652bb622e864e95d7226c41d4ae9810213bc04a4ae78f6a1e12572c021003e0c32571c44709652b8618688be95bf19b43b84add8dae1e1a56dc4670ade13fc3274ad988ea1992434c89b10d12b5e22f848c95ab1c5c3b14ad3871a10223e7c7cf0ee12b462188632959f1ee42d28774959b21bc44f885a9597191432184eb08952a262898a88958f1cac289809495470a2435c4a9f846e19ec3324a8985b6025213cca9f148a28cc55181510ef6292c56382791596248446e8aa90f1a1eb41cc835706422a2410e81e895472a7c522877b14962b1c13c8acb0f121ec45238a3312c2248446e85b506b60d7c55484b5150609cc0f3878d0a161aec5514acb958e09e454f8a450ef6292c5198961124223741c3838500ea2b2c2da84bb15061eb2565ca9f148a2b1c13c877b14960d4c3d64ac7946616c454f8a450ef6292c490896114662abc1e188dd15520a0c1b04aa38d4e19a43798a428f4708a43284279953e29143bd8a4b04f228cc3d1892112c22abc16a85b106c109e654f8a450ef6292c5198961124209e43cf8a830a1e16d4267c3530f1109e63788a9f148a1dec5258a3312c2248446e895f04f213bc2a487290a1e1c6c50a8a430b6a291c554854f02a22894327846515461e341ac82730552133c03a86eb14812a8e1b1838306aa2a8c4e04ac589ca1e1213cca9f148a1dec52587a9158a1e0c3d88a4704f2258446e838700ea1bc45198921158e0d842da8aa904e612d427181e50c8e2904564c6bd0d4d2b1e54f8a45070627041b186f10ef6292c5198961124223741aa8155012a1cac5218aa315512b16519896112420d641ad82d5158909e6519896112420e141ac835b04f22b160aa809495070f141e18094899f1af4353862f0e82133c25b843115052b0e38d8ac18f621e9255fc0ff01fa2af6117823114eb29d40034abb83d6191a55cc0bf06192ade1dd835a953f2a7c144892111ba2aa45194ab581ee0c8a559c4310abd2ac61148320955f17b42f58094955b1f6c0034aab8c8e19043438214951f001c0fe8a8e9553155c2aa801895430e1c53d4a9f953e258446e8aa906be0e1c5504aa98d6e29ec1c3835e953f258446e8a9f02e62a8453d86b6954f1acc35c82b509ca01d254fca9f11ba24844b0835903362a9c35986b909ca2aa400c8a3302a2130c03a809505660b5c0f44aa9898a28ca553c19b12c2248446e82db012a143c35b8a3302a229ea552c7af0f512a8e3288309043a07ac0f44aa192c223745198385098201d254fc15714652a7645188249537201454cc061152f1f743fc4a958de61942549c7d7000d2a460038a8f80c21f5c546c89f0fed2a2e1cc832095131aec4b088dd03d60acc03a86eb0c622902543c7af0f492a163d787a6950714a4437889f10ed2a0622a856e94ff28945018a7d88be193a53dc6df0dba01d253cc37706b529de2188a0294eb02043ed88a3100929ce402808094e3105c3584a6f8aa2154c00c4a6d846e1992535c54b0a9a038400c82050631) (q (ReplayFast.packedGroup 6 0x1f66070831884972e9c5be8489128207ec4a281eb12da018c45a89550d862ea44b087d9176e0c6418a8431017e0d8c4a885610b4624f407380a9071a092c4a647d992da12244a081fb128a07ac03188b517661f6418d80b701cd1f664b68489128207ec54689448faf1f243c2424b83de07e447b88b1012e10ac2ae80070fae1f643fb80610362092a5d4c56b03d617fc2d58ba9176704b45d94b7d891225040fd894512da25645be8bbd0d762a343c64bbf8a9e25725becba7091225040fd895916fa25143158bbf00ce01943c4878d06861f2c3774bc38f961e3a5e0c6bb0f192efe1c68342977b16442c38951176b2dfc4aa4b7d891225040fd894503d62df449e85910b0e25444aa8431176a2ee605f8562976b028c050812f063a03b41c68383129a25245c6c39b06452df6244894103f625140f5896d16fa16044b0831506c60e341c1894d12922c260db8b0896fb07ec4a281eb12aa0c541b1838d129a2ed45dc8b7d12c225c42c48b8c8d871b0c5ddc4330c5d2df605380a3177225843e48b7d0c492ee60db824b87c2092c08f4ba7974e25b431786bb0d7a2eb44b84bb78ac62ed605f8318974f12244a081fb128a07bc0fc81eb12da23dc458809700c622d45d389510b3616842d3895512c224f4219842b176215842dc80610fee1f643eb80070152039c5d9ca8d06352ec647b88b1012e030c0658a90975b1f0c3c24ba78912250421889550b3e24f4020859712c216144ac81fb128a07ac4b68ba717530c54546c38315192e9e1968653167b06dc4a64a8d8efe25223f0c7af0f09194e07b811c891307ac31580a50142019c032865312d212244ba867b04e21db45d486ef0f0916162c7858512a210c44aa44898ca625a4244896d0fc220ec5d3897090771af431747e18cee18bc35e89708913194c4b6862b00ce01945d689710dde12223eec1b101920462244c62d084225a412188f7116212244b087dd0fc22a344a88b7f084a149c4aa874b0e82161c41d86f9127a076c11980ef155b001c41c87db91461f6a546c0a7014219f423a84ac90770a5c31688f71162025c5bf842f0a4e25543a085870dee1bd437c893d12f20c8407983990102200c3ec87f700c206cc59e47e1891225843f08324900b06dc1f047e18c5a25a412181eb11ee22c405280a1012e08740ed826b0cfa25445bf842f0a4e25543a587410b0e0a5c15f893d046620dc3ec87f7105a01840ff80c9036604623eec48912c218b43b38969048607ac47b88b1014a028404b8959100a08740ed826b04ce19f44a885ad085e109429383350e961d044a68297057e1bdc1198837107220ec3ec87dd0fc21fdc3ed880700c2001c040813d836a03f409e85c5074a063a402c95903d618b419280f7127a03f407f80ed12c21d9c47b88b1012e0c841cc8a8d065e0cd44a2894d03ea07f41d383a312f22e5c5d883d7167a1d04293851f12a202042ce880512aa1f742158aac967b1bc439e8b3d0f592ec63a1874b07c21bdc2698baf836a2a6e54d8080972f0d8c3c64a8d8732258405280a3014209c4097867d017e25442d4852701c21d2c4a2830b06c60f4c1ff894c891318b44b48243172e19f44a88b7f085e25542cc8581127a256407b832501ee23dc458809703b615cc24384890e961d0408d811d052e0afc0b1823300c22a3441b4b97884207ac05380a5014209ac10e8b96975b194c4b4867717512e5e5cb843112a2168c2c484ad127a256422a8bab81ee15ca5d4c96d174f2b545cf4ba5853a0a5c1f04b9792aa16642c0893d0ff325643f3c0f70649194e4b6865312e21af4379824303d623dc45880a50142025c31786510c9e1d043a1821d03b61034269848709e20a5c13387f9128a07fc197882d105e20cc49e87d90fba1f9c5cb87d70fde21840038047086a030c08d4ba18a4e1d023fcc24311ee22c404b86510c9e1d043a1840d09a6121c2788ba10fba1f6c3fc885d000e018421a80c517470c2c0b6856097430aec47b8097100a2124433808105de11a45cac3a501fe0c8a329c96d172a194a5cfc77b12f12e563bd8b94973b06bc1d283de972b1ec44bc46538ca62e4e35d8784971f03342b146538c5e25b40f580a50142194c133821d0ca21bc43828b9b12f1194e4b681eb08422e4c4a8843112aa194c2128b950de21c144bc8b8f17372a2c3d34b9986ca0f725c7c707171e0e645cc8335127a2e5c1914b8f8e0a2e3c4bc4b99810a020c1cc83c717322d5c4a24b9991ee22c404b830506820c8c2c38abf12b12e56327865108be122422e89590b02161c4b0893d172e04745ca81b7128a0ca44a64b9791ee22c404b80ef01e62af25cac8f71162025c191811d0236060c0608abc8ca7029c05280a10b0a1a344ac876304d6117c378821d0ca52e4e05380a501421a3c3b1826b095a1bc410e84550ca52e461b28308971f1bc437987a70f6225c256ac0a7014a1ec456a4b8d92a22e2e35e8b7e971319f432f4b878fee01825c2c1fb15a12e0e5bf895097030ef42024b7f886218ba549c7d915252df62e9895c96f7117c2b74b79819a15825bbc0cd061521be44f886e96eb105c27184508dd31f2c3744af587222bd238cc719047619825b9c6eb0f092dc638c876296df1e1437586ed16dd1ba63c286e90dce2dbe03a8b5d87221e225a5c335039e04da5a4c38d062d) (ReplayFast.packedGroup 6 0x331c37d8b2d063e1e6a557caaf1425335e658827099a30df46684cd581ee2612668ccd1195a0ffc0d3865304de1ed45108cab043a2cb450c823919a61f9c4c24cd3922e25540e1809508e61dec50d87210cbd3346656868f143a19f450c8953119e24543da8a21165e2cb42338465157e331a329c03f0092194c4c24c9981663262667c71f0f5933366638cca99933324665c7b5144133260768cad198f1f34662cc931429330e378865e998308741924cbf8ef6286a65ec5350c41215e32883b78dfa1bfc0408857076d2f3e37d837d08020b7c5e7874299772f043a14cb986fa2f02537ca6f196f0a241ac4cb58a2a0252659c363196307ac1844caf84222032656cca9142132ae3e58a1c9953153c5094ca78df6329a646cc8d0f51329e31887430ca207ac16f8ca5843a099a651c19102de074a650c049039e168c09b4c9f8e8607ac16f8266993b1a1c3b94bf18d222fc264dc6910eed32661bb837b01d5325e3d387a90a2a068404a4c958de21942649c5c30ae132462228640954f0d841ac8173154d323e0408c670fd932362f38a1299171aec3a54b378d761aca372c6e5166d3226177808118ce211a643c84710cb227c4324c7d848a18c21e5c07100de1bba1e4c3cb011e0f2263dc5c10c1e3016278856e962f01c4039839695ef0c6418a817901cd2b2e565802b0c892a0e274853c8aef153c48e85768c6b0e6c190457798f618d43db8af718f61edc58b863515061c7416687a50bba31f4346854f0aee28dc2a789a504521edc6024c85890e1822640c2070c852a0e3db854f150632043468773066226fa640cc7b0c6a02542f88577033e1edc58b855108fe15fc2c983c10c6a1edc2a78c7b012a17c464087a499071dfc4e84c818f6e2f2c3c4874d0ee60cf41ca88d916352a0e2a78a8298db1b843c2457798f618d43db8717185e2c8433987a70be215dc3338b2380762c8a541cc7b0f6e18d46368a8318ff1c741e187a6950724745414c6d8f6e2c5c636878898f717bc5614c7985ea1c743b14b178b1e2c5a638c91d012931b631a8c7917961b842a78c6d18e228d263cc6350f6e1e943d385dd0bde17c463c8c7b0ee2163c1e382cd18fb1d743b186e70a7931ee3db86350f4e1e942f785f118f2179c33f868d18f60f1c16687610d7628d45ff89a498f71d643c24c79877e0e4404a88af16361e1231ac7b7014a029c3b28be11796259435d8c790c6a1e9c3b1868d128231ec5ff894498f702140418ad3078d18d635d87b70c6931e63db878917961aec3b2896517c20e0c4a28c790c6b1d343b88585049618d263cc76512ca029c05287b70ec61a345ff89409507025454185f10f5131c65e586bb16fe2f2c373871d0e361c544668913163605cc6388a0098ef1dfc5154c75926a0252639c77f13a531b638a871d0e3631b448b88d117961b9c58d8173142631c65578c6f8b6a107c2644c6d8a921c545e588d916360e1c635ca3918d31dfc4eb4c67913e200a632c4170991318e51e859b140131863bf89da968f23845a389c298bf07dc62ec36f0611310e621812e98b704dc09c80b302213166218848a98af1b243184c558b862fe2629c6fb17f131463db8770989f1aec626c2ed0e95305605380a108aa117c60a4c4b8452195a614c59b1851312638f87a4988f1dec4b64c458f761dd2621c399181d310638287a2987f0d6c61ec77d1291305e1d88c17073625e43da894c98771bc43a04c3981720d6a61bc39907bd30d6379896c9867149c0db8610986307ec1864c2f8f621c5c3d2443b814e028447d8087096212cc21d84828fb3029405187d897d31bc45f44c2d826224f2615c2370cc12fee1948bfa98531a14571c0a701422b8a613c7c50c4d3096293848a8ecb1b8405380a50f8619fc3b24c23842219c43224ad3814a028c1968ad29827304c4b64c218ce2190260fc323157e0c82403c8070101307607b845f0ae5306e05f80ed025d30663708bcc982f029405183990736101c4a64c1589562542609c24b18231af43184c0f81da0c8a606c1eb0c61302e2df8bda981308a41924c078de6193a601c39918061d0a602c3210ca20e64601c6f10f4d30061a1831897ff07ec3184bfd884212aa5fdc21104e12fe61d3879a97ef029c05287c30ce61d8a5fac6bb0c5d2fce05380a108ea19e42c784b097e3163c3bb4bef819a0c325f6c5270c112fae0fd830897d31bd4358896c97cf058c3054be5845e19425e4cbc90ca92f8e0fd8632817b020c03180bd02b52f8605380a50e2a1b443b04bdf85da1d0a5eec5d70c492f6e07b857097b31aec5e54bd786621dca5eac1ad0c1d2f4e3d7878897a306dc5a14b9f973e25b25e7c6bb0f0d2f363d8878697971ec43c24bc9845225025e3c7050c9d2f161c1831a976f03dc49e4bb388622d025d3c2450e852df6293874a8fb30e641d8840506fa2522244c7050ca1092e244894103f6251412587d9071a25323ecc96d091225045d387d916fa0f441a14b7d83f625140f58bb2849712244a0824b03f625140f58b7d127a038418d4b7d891225040fd894503d60c6c5be8489176e25025dec42f0c5d2a36212845709191f661258b7d091225040fd894503d61f6449e8a8d063a2ede05f80f717530c94123811a951b092c5be8489128207ac0fd89450fb224f41c68383129a25243fbc0f71719))) (q (ReplayFast.packedGroup 6 0x205a409c89b10251fc644d87f0913b228c44e487f914621fa438c8a310e121064518840905f228c417481191462042405c89f101520fe44f883e906f227c41b4781914a1e0244ec8a10f01202e44e8780901322a43c04801914e1e02040c80b01011ff6404808080c3200403047fb8ff601823f4c7fd00c1001e3f480068fc71f8c00347df8fbe001a1dbc6fb076d2afe0188abe957b00cc55e4b478dc22d1a67bc6f314f92abe19d8aae99bb0cec66e4ac7807a2b1a080c03102010bc604e82f08373026c0dc41bb813606ea069c01f01a50bbe04e82ee83ff00840ff420180420802119c033046511a601a846888d700d42354437804610da21ac023086914a604f8528808b00740224043803a010a296c09f0a5914ae04f852a808f007402340d1803e0342671c2a519c533d63e38cb4854702941514caf865232ba569c7c715a52a0e0538a8297c31ec45f04543814e150a241c03d090511f601e847c890300f4240447f807a11fa227c02b089d013e01b804e8a8b029c2a2453d814e14f22a0c0a70a8114fe053853e81cb009c07240e9804e03a2073c02701cd03ae01380ea85ff029417f42fd814a0bf2181c0a50605074605181d0809700dc02541d78146075a026c0370099074e05181d2951300f4544410b8072042a087c039021d043601c810c847f00ec11f423d807608f2088c0390221112e015844a86030294180421b8052086a0eac0a303a9090601d824088a300ac228444d80561132229c02b08a508660148218842f00a410b421580520852651c0a3194533960138ce498cb138c6324b7580562dd2679c6870eed33c6102820d05190a8e151830099df06dc1ee4ced8f962c0a675c049026d33363e88b02999711ec3344cc38da21e1a654c4c30d61316e1f18788837b2c0c3e58ccd143a06f466583bd1442245c4aa83b9077602541cc8ceb13fa149c6548ced18b6330a676c7410ef6284c35d8a1b19d3130c39086b098b706f448b895507720eec04a83bd1442332c3e38ca907e20fac3788c5b0cd132a622a847b19d2284262dc1bd077a28842ff8917077609746548a110b52170c62d8bdb130933ae239867d19861e6c3bd85c3143628443908b2699af1b5c3c64ccb8f96332a666c7cd1429332e50c81bd077a288450e86fb07321f3450a879b195b170c6564cc98a9e2842663c5bf0c413316024813899831b6435884e30c8132ae0ce835a99331b4c36a8074991b0a041ac41bd837a2c0a633cc670101302e154828c979f146430741bd837a32aa574c64d064129be16382c5064106f65748335130a332c0de8cc7142106f63da8a21037a27f41be87cd142a149c5378bce8fcb1f940404ae9837a27f43da8a2106fa1f3450a852715d22f3e5e0874095d306f44fe852706fa29bc50885c30c1e069c1ff82df15532f043a54a6f8dea286c48b88d114dd1ffe03088890ffd217e3e38b0290070c7c08c41c7843a03b419241bd838e0cd44c283291376217c12183d1090a2aa45108cad01ee0c8c48a88cf12a60ecc1da85710b86172c04088091006225444f88290fda011c08d811d019206f2554cae915511f6e3ed800690c322244304ae998161ea2554cc8d14212a5e28f874890bf071c19a8985199232b242bc2ef00c22a5c42446539136217a200c2bd05760c820e3caa9195a071c32981a706fa100a0e3c4850486254c48a88cf179e26146568857155232bc4dd80f70d120c9410e826d03d60c241b18403034e047402387ed113e200c19182c308020bec50e82f705e60b7c1e8891712aa32645108cc5076a071c5744c99993a15ac3d48ccd0c2a16aa200c857195e26ec6568689155210042038363034e194c66b4c9786c60d625e7c8d115522f3c50a804910ae32bc4dd8689195a245c4aa8c9905e60bdc64b8cc10392070c03a8095088a14bc25684550a261e9c5108ce98b8615ba660c40319b632961b18ca1817e0c2a64cc401196609c242ec8a310b92f3e0248c9919412abe34885a70ef1215e5548cad10ae261407b8ca505be0bec1798a1d155e286433e8bcf0e861aec65ac37d0f152f3e3788cc10cc12abe48b8955155e2f3c51087a70f52178c65a4ca5995a215c4c280f715521004203836306ee069c4dd8309064a194c0f58ca499a71a443b94857942e2aa465688d110ae0b7c17d82f3143a325c6508aaf143219f46748a2119a6100c66d837706f602dc0754ce98f4e1bc438f874319cf1af450d4aaf92a6233c48a8aaf14422cb4597846708ca2afc6624aaf922e255455787a8992f2aa40248cad122e255446880ed192e28846628c998b46073c09c8c990805215e0248aa9195a0f441a28953122a10041b1837713760c240f5827104ce19f4347821d143228741928b2d064203fc42b4ce5816a05c40754ce383ca086266dc049025d33660d383fe999b08743c88689068a254c48a826d040e336450c86610e3e333266cccd90e92193c28c8455096133661db864d031a15d2668c1e706b133361468358955332b45548985199303dc6664aa9995a33246688cdb05f6287448b88d1194228543da8a2119b208745968a19046e2aa45094ce18de2337e22a865e99b31ed451085c319b22864540866499bb01242d3813699b7334417d8a1d199232b433e8a1919b228543e08ca114422614663c0f7198d33663da8a210b86) (q (ReplayFast.packedGroup 6 0x292c6c78dfd144234ec6b28b5114aa07ec5f58d11061a0d244fd80cd018e2b4431886330f96136c215855d14ce1fec3f487f10fbe20a402281e104a6087c39f8d471ad718240c2861096a31df46fe8d8f1c121df46fe8b51149628846c78d6b0fa9382e29284db0e8135ae4d98a670b7e18ac6b28d3b12f225dc49b88f311ea1dfc68e8a630dae335c1b18af5099a13043ff86b70d6216d444782730de204ec366834f031a35aa5a8c77d1b1e2d44704c7cb13f62e440f586e1068a1dfc3c68a63162e191c32187530d0229c42254b5196a2381e2a78a3e96a31f545338a4b1442381c4cb897911ea28c42b880ed0efe298c36b8cd706c62bd41fa830916a207ac50784450c8d381e5bb836319ae38163bf8a629c07115c2b74e01836a05ac3054dff815604026fec77d1bf7152451f4df99b9206ea6fbc0bf0269245e2d389169beb213417787489be7190c3238685089537c62a38def8a9234326f6c09d0e9137ae04f8d0a9bd3164c3bb4de78a4e379637d8740923b169c48e4de38a4e1d226f0c3651a59377e282854099770d8c65d4ddd8c8e376e48986b69bb316e46ebc0cf0ac12d462428527009e16a45a8860e9bab14943044dd383020c8a6e8c66b0dc2190a6e7c52717da059c30745238a461afc3a04dcd86c62f025b1c21d16c5372e020848c837306e46e4c7fd1051371e30784d50c15348601a802f1a4224426e2c1ed0619370e36b86469a8f342c6a34dc1885a12426dfc945001e004c00888a8830f351432840af830e02bc0a24dbd8a36116c2474dbb831a17045394db9802222826dbc01111f136d605585709b67209453981b90a36183a6d8c01f003a2d3408d4daf8922253a6d6c1ed152136ae0dc8c7a9b5313f42b74d9998ce36645394d8f9b1e369e3be89cc9b4b272437d89c49b47271c37a89c89b43319c5398d510ac2157c219842b170e03143ed4d9f8cea2c9a6cec0ab0645366e6338a731aa2158406580c31b332e1c21387da9b2f1df45254d9583160c8a6c9cd5116f136460f3828a9b1f1df43bf8a63136634bc52a8d8d97262ffa6c5c4210abd36261b28cee9b0f19b44878a5c9adb169c6b64d858862158a6c1c099013a094a6c0c2bf058a09326bfcc6714e62e1c6a884330ac935f6633880714e62e1c6a884270fbe35ee0638560884f109c2af4817864629bc40b81009af3031c2b14d77886218da6bac6fb13e535ce47086d70dc223a437a88ec9ae3294437a8a4e9adf27d437a89f69adb1a143b84d6b8e861d041718d0a9ad30d946b3c1af07b935961b68d63819e0c2a6b0c013001e00ea69ec6610c8a19040f18d3c9abf1b6c3234d5d808212426adc6c70a4a1d026acc6d7188d355e0fd86369aab1b5c56e8cb30c8d354e389865e9aa316e42db8a989a7f16dc69f4d4f8d762df26a6c6cb00c222426a5c5270dea1d026a4c967124e2a6a6a3c1b90c213516113822314e9350e1b2830a9a8307ac5c84d3f8a42182269ec2b3042934ee1b581f7061134e617688049a6f0bb43a44d3594be149c5044d3390de2e1a698c563061a10840f586449a5f1b5c3c24d2d85da0f6a695c3b1064534a6289847c9a4f1b0454c4d2585c61d22691c4dd170d3486293848e9a3f19e43b84c71813e026c307495d92ba31c2003c437000e218a68ec77d147d346e3c28789072229ea40bc817100d34660dc87e91051345e2db8d158866157a689cd0f147d34461b28bea9a1f1df44eb4d0d947e28cc2e18a228a0f141c28884b0954f0a245534d0b8a4a147c54d4d098ae203dc4c84d0781ee15d2682c19703a5340e22486469a030b5416c81e899ff08ec3344c9999321ac267ec5070a8533ee288848299f3023c2fc4ce38082123a2fbc08f0bf517ce2fb80910be524e604680890bf524d63a987570d61110e22184aa92630684088404f8142013a496c0f71311248600a89209253198433484990d39249601e803b0cd1244e0f289129243036c18c83170562085a48ec6790eed246e1cd83da922f1a143bb4913854a0852487c39b1561242e0fc8630803323b400c490791aa243a481c8d1121523fe464890691f7237448148f991e223fa46cc8f511f522be47488f89157233445548a9918222a2453c8b9114d229647288a49147238445148a1917a228244fc8c5113d226e46c889a812b22d404a4895916a2252444c8b3111100de0128036805b22b4016485980362162164c02919c50a8e16482a2809f0094027404b804a012a026c0250099011604c80448087026402140478132011a022c02f0089010e0178042808f00bc0234095915e0252009c013012900460088094801f003c04a401992620062487c91b0031242e48b8018920f243c00c49039242006247fc935003123ee49c801891f324b400c48ab92260062454c9070031229e47f8018914b24a400c48a3924a0062450c9030031227e48580189137247400c489591f60062444c8f90031022e04580188113022400c403d807a006201dc03b003100de01b8018805b00b400c485991560062046c08d003100e601c801880c32164030400790b2001a427c859109d20d642c88348feb21643fa408191120202439c88910e521ae444886a9057222441547fd912a1ff23f4c8950fd11f8e44a87e290f7225443d484b912a212a3f9c8950fe51f7e44d87de9063226c41848179136) (ReplayFast.packedGroup 6 0x9400d85591dd223d41d383231d7a03b407f8131034e0f741ef836306de10043c487c90f1a006435d8ec714e62a6475f8741177635ca774c5d71dd20e64776c7b30f513ba63d98ee89dd7069c0984ee99cea22e41f688c9004e009419180ed0262069c58883dc97330e6c5cc4ee78f661e22772c56b07da2324006800b001203b408881990646067c1cd8ee386b6227a770c04315193b6e3f488810b75389e73a88b90b32389a0c9c027004a002409a81390326044274bc67b0eed38c671887da9ceb0024006800b07da232476d88dd1dc23b8c1b8836f06c622cc456801b0f121e343d988f5074e0c8c19080f701de241c2a388d1019a0c340ed8e970ac6136473a4ee3916622b4006800b003600245bb89031c4e151c2ca88d5119a03dc7178309064638cc19285731c622f6c0ed87db1c693b867668b7911a13b6e004800b001a3b344688edb1dbf3a9c4834edd801a002c0048ea69db703dc1f688c91daf06dc06681189ce70dbc71c4bc3819a0c2c478c3630f8a1e221f6ce7306fa0fb447887c70f1123160668c3087db39cc013802907da23041bb831a87db39cc46288f507da2f0a765c1f715312f0e006800b001222845e188e11d963a5e47086d71d2d3b2e01580290c8d2f0e1a2837d17853a3e2858668978707ec186830917fe05a41e888b300361aec150837310aa1ffc3638bc311d92cfe1da80f30645192601580290d0619221f6ce73001a002c00483ed114e0024005800d068a0f4459f8e2b9d96240a59fc0cd16ee0c3414e8b3e9a9f184408f8527008d2cfe06688b300362de42b1816d09b215161b983fd8fd2214a1f6c00d0016002419a8e8f0032231447a8e2b11ba39cc1be8767116601ac0348027004a006c0148ed7025e04d40d381c30a8a0b7c1f682f307fa0d6c1ac828d012a2b740ad84ef09862cfc1368d4f114a1a4c37d8b2d0c9e164446a85c308ca3b6655f85709a9f19f439088cd1a9e1ac259fc2df00560094006800b0012095c12087210d621aec3a585190a4e22ac23984ac8a8b003400580091d1e006446e8e7306fa01ac034802500da00a41338271043a0c841cc835b06b2056c168828d012a0904261867d0e4219744668545167e145a747ce7306fa0094005802905f63a3c5b582670cee0ee41204b6b8f962daa76bce7306fa01a400480ed06460e641ad81990222153c0ad4e2b9ce60df4013802500121f340e78e2b080604bc2c683bb022138ae01380251c5539ce4628e729dab103c25b4e7f90d211aa462ced5118a002c004800d0f6a1e9c1df83c11cfe025276ac8c50f6a1e92769c4670c9d3b4607f8570918b00340058009118a0f0476889070be23b3a768c8c50ad63b341e0800d001215642f68ecf8f6a1ea2766c00d00160024765c549113523a61e087c10bc61ea2462c8e905aa1c9c46248e980d6002c04a8725051a231647488c5077a3b261be8358918b1dfc4624d69873e35a2599c70116653b1e38085cb0f353b161ef816507b53b0e3d987a49d830b9453787489d6f0b9475b8eae9d7f134c26a855e9d7b3aec1ee816702c6158275dc16d02d2158275cc21d00d6009401482b7044a08c418088bd11ca19f41354eb79b9a0f6a6ebcd511bad3ad63a483d70c213ace2158a749d632c441ed4eaf85ca29bc3a14ead8e560252755c7cd0f113aa629386109d4f153c44d4ea583fa3172751c2870d653a86006800b0012175c44d4e9f843a3a761d383209d3715741864d9f8e26367a74cc30d0c5a159274bc77b11d13a3e01280291d1d3a560d1819d06b93a4e2f08ac29cdb39ac73681d49d2303b40d3812e9d1f0bec1384b1d8fa22c72739ce7311e937f61768dfc9d1b1bcc3d14b93972618ba2c9c5931d170cec3ba4e8985da0932743c2ed1d0b08a41264e8385da246a740c6d10d61377e2578ddf096539fe2f5889a9cfb19e423e4e7b9af607f40fa8e79819e39de2198e7588562a42739c77d118939c65f588e09cdf33bc46e461583ae074430a8e6d832a1ea2735c19703a939a60fe86309ccf038418b4e6586c60c6a731c41d0a0a120a730c46508ce29d272fc393072a01d272ec785070a0e1c27580749cb716fc2b74e59882a120a72bc53b0c5139562e08d069ca7393c3c44e518f0e393e1b183089c9b2c441854e4b93f60e6c4f242c186b60a9c1b041df8582077c13a4e4986b60d7c1698c0a9c8f08443214e45864638cc1d28c669c87065c0e84e4189a210d271fc2110db61b6418a831902f201d271ec27913b138ee4b08011001e23ea547c1f5151d38e601a8a991c6938de195880c9c6b13ec0c68a729c670c8c16183249c63115c2b94e2f81820c2a716c011002600e2715c1cf027138a638986609c4f009c01585689b5f027c04c8dae9c4b1f243c4429583ba0a5413b4e23818e1f7a057c81b015d38860fd8c10905708040dd882b1065387e43b85289c3b10845dc4ded813e37b2582c6eb1609386e6c181fb12c5386605180a70c51385e01a80310ae538562e986229c2714a4030887c9c2310cc3638d569c1f0ba43a54e0d843e369a704c7ef008a08941284dfd836e0f7a6c7c6c90e85361e11186509a8f19bc598421f8efa26cc6c7821f0f8e27ec6a389b30f8e27ec1b2830903d61dfc53186d71b0e190a6a3cd1114a92d4636386c906931fc43fd421f8efa26cc4bb893711e6)))) (q (q (ReplayFast.packedGroup 6 0x23c1f688c903263b7446a809511ea0e9c46e85c300d601b417e82650f360c842b786f10c9a115433188e480db2a940ca8e7511720094013819f026204bc04883ed1192064c76e88d5012a23d41d388dd0b8624c4333876d00da309e378879a954b0fb40c98edd012a39d445c8069004e009400481d502220f3422b8131025e024c16682d71262199c3b6806d926201b446646679dba064c33349319dba23540c988dd012a23d42e183ed11920e9c73a88b9060a0094006800b001200a42d3833f04d619f445286578f360c84326856e80db3b740c98e7511720034036848508fa14f432b88bd0676199e76685a88caf0fb404a88f51dba2354182800d00160024121833f0ede199c3b188a50032117c11486fb0cad1fce1768de2812b0fb40c980950fe639d445c8027004a24c4098812f0eda1e241f681930012003400580950fe6009c73a88b9004a24c40978131067622843b7802b00520d8c7184931812a002476e81111262067c55247f380d21ebc7364095801200340058e2b0fe60fb4464819311ba3b7446a80951ca63a4445988ad0036358c75483250ae215cc7658dbb184e3ab4063855f1b9210b473983089d533b7446a8009001a002c3f9889f07da23240c988dd012a394c1cc8e91172a39d445c88b3115a01a40138025003603b418f81311dc6069c0ea819118f6182c1ad8a7306c63aa46a84e53832639d445c83ed00d2009c012832301da394c0984e919cea22e41f688c9004e00941d184011c660f7c0768eea812b3b7446a819311ba0fb44648e7511720c1476688d1012a090c19f8e911d720e8c11283209d730fb44648edd11aa064c46e8c5f1ac62e54004800d00161fcc44f88b3115a006c5398d7d1aa22a641108ebf06420c9477186089d23009c01285c118f63a442b840959dba064c76685a911aa0034005800907da23243f9889f117a3b941d18321043a08c475c88e5012a16fc6174ee5917a0fb44648edd11aa064c46e800d0016002476688d11ac616a45ca87f3113e01ac01280291dca0c8c19080fd043a3bcc77a81db045e0c2447283630cfa09ac04a85bf185e0a8c180855987860d6204ac67d0ade115404a8667078a156277ac8b3115a006c6be85c10ade3984556c461155a08ca779c36f06123bc614b83da9dcb3b740c98ecd0b5212141f688c911aa0034005800911a22e543f9889f116622b400d83991d9603f418f8ee30ade115404a88a51cc2119c3f58ee50f4e1bc45f24ee58f22003400580090f62006432886f3101102560158025001a002c03680090cfa12b444d8ee50bda17ac2ac80951ddf08e43334ee58f5a30bc39485409dc70e64035800d001600242df856d1136195447287ad0ab21cac38f8155051a0d82765c3ed11923b7446a819311ba358c5ca88b3115a006c19285710ae636ec2e0881d100e051c4348ea11d5a157c2068abd08d53ab6459801b0c0635441b78ea9974a0c22613c8b300360c2c61385609d43031c0584e7180b60dc418583e102d63aa41784e53834e07540ca8dc183223702713c371036a0f723f9cedd11aa064c46e8e7511720fb446488b3115a0034005800907360d9471389031ca6167446683dd036a06bc184830b06420c8c1ed80ab048a1004069880f102a319c3f980431b79389e7138e5387da0c140358069068a0e5c464836507363b7446a8e751172009c01283dd034e3b940984e318c8a39c2713ce2707da0c140358069068a0e5c5e94e2787da23241b283091dba23541cd832103b608745ca8d63032623742ad88b3115a0094006800b0036002401485a907b60b7c14b8401048a35f445e85c104d615bc33e8467114937061f688c9001a002c00483dd17320d8c7714dad981e04c2613c36f1aa10d261a48042904f13ec32745598e523ab20c9c009001a002c0c98ede88af0b6c1e641939cea22e422b800d001600242b585a503260cec450855911ea1ee475087a90732209a478c28707860d82413c5a50f7201b43d287a905b62ac44728b210e52347c04a853f038a309a2acc4570f8a0fb446483a7001a002c0048e75117215ac2d28193067622844788321045223945908d2d0031115e71388d10bfe39d445c83ed119215642d188cd1b8223d46b18b951b5a0e8c20083df0376209441387f108ad36b61f688c91c4e234473a88b90ab2168c6b188cd060a22cc4568027004a38c43f78a7308b615bc2b984f301da03f4245848f085a108c0218243067e04bc30d8e53116622b400d81f71b5938c61f688c91c4e234473a88b90ab2168c6e088f51ac6233445988ad0036115c3f687f118ce116c2b7857309e603f4245842d08461fec3ed836f03e20c226b1c3711ac5115e22b8d7386c63b9a22bc30b0612031c45988ad0036115c3ed81ed03e2010c6b944579166006c21184570abe122c24684d51d96010a6e4c8ad00360c7c0ed8e309b8339d445c85590b46233471388d10bfe0fb446488b3115a0e9c1918ebd01fe37047748b1107ba0f6c0dd84011b913ba62e58eb788b615ba6e0c30507da23241d38e2711a200340058009064603b40138e75117200942ac861b025e0cfc12180ff0b4623342ff87c900323b1c75b8ebd116622b400d8a7318ce1fb4411804303760f741b78d7395323afc6e045599c4e2344006800b001215ac73a88b907da232445988ad004e) (q (ReplayFast.packedGroup 6 0x138c26342ad855a0c02552c17302b124c6152828a91f7002460048ed966a1ed446c838d0f1a24c4472c8e500121b5c45186d10032225453d839502be1b7c35d802d111221643c48aa50f6623fc47d88ed0e821d0c6ad851f05ca0bac5c38bcf1c89239600488d90d761b5c36f889514f60e543c48aa50112022c1e6877d11ca227a552c7b5154923b600486d100321b5c451889514f61aec47680090de20e543c4815f007600f4016888910b21ecc47d8669114a18c437e81eb063602fc06e80e3114e240c0db8ba50dfe04640798d7e91db1b4400c83d111b223b45474c018de21bec49288a4979f00240af8039006e00b442c87410e862f7c29382eb114222ac6f580f301fe229c483832f01ba164409a4bbd862e0c6c1988216968f170c5ed4aa591b22a3c1ca8aa50652085c18d81710f120fac5864aa59146303440648b5801222d2547c77d113d24c63bd88ae91eb17341d5879a91db002446c80890116225437a88af14f60f34472cb0d02a2226a470c5c30c1123763d9878491ab10cc2158a8e91a31c4c33148c195b6119425c8412915b22cc45688bd118123262b984fb0ae122b6318890b115923066a28a73049a0a6c54c48bd844e360432848b981ea15c40c28118916b1f3468d48b383f222b60f78a908c9307d4186452d81ee04621f6c68b022d0c9e2d08d1e85fb1c8c75142658e3e1e9a127c4f50a5109263d887a683631d4431241938d7618c208bc5a10ee102561b781fd061d01ae5e784aa80d30b9c0fc824c80570e643d4402985ca37aa013c7c70ee5009639285eb0f59006e2d784c680170b0c005400d83b60c22005c2bb07b5002645a8027005201a446082fd11da006c470831b001222f45a3864880130034004800b004a22940c98ab0804b006c47082fd11da00ac014866b0c89006e006800b00120bf4476819300d223041f688c9004a00a447283db07ba0b7c08b88ab1262235400d868f036209c410e832f04c9006e1f688c903260034005800900d623941ee8117115624c446a88f507b6092414d88b3115a006c450809505c2234429683271172168c46e81af049e201c3fd85c109ae1374304424f801a002c00483ed1192064c47283dd04920f6c14d8117115623d449888d511420b8404a88d10a5a0c9c03488ad00361fc4409804501a2158c316842b049e08843ef432783260fb446488b3115a006c07b81ab17b60c9c2b984fb0442319c6918d98926301ac1f688c9001a002c00485910b12229c0db88dc91eb064c006800b001201ac19180ef01fa22e42c889068a5b064c1f68ebd1191092600680090016045c45583ed1192064c47283db05be0bf447688f5043a06c463e88a0812b0254035806911820fb401380290b3a30020d8c02500521a3c1354117822e09245de81b08493239408b83ed1192064c1ed82970c6106c61f688c9032623941ed811711ea0aec1ee82fd1166006c4988167153221240d882f111a209146bb411783260c84459811709ba006c1f688c9032623941ed829b07ba059c54c887910920bf415d81b105e2234412484310922123430384f10a59045e1f688c903260034005800911ca0f6c14d83dd00d22304013802911ea24c421784d70922092445e8319065e229c08b832292630034005800911ca23d41f688c903260f741ed8ab30362240a47ac193064106c6459801b03622a644248027005201a4460831905fa025403583ed11920aec17882430686166447a81af11b906c603583ed119206d40d888dd0b3222e247ac027005201a4460831905fa02541f688b3115a006c5c38a9918ce209442482f1048609241a181130a8e06ec6de88d491cb01a4460802700523992466c61109e614aa17ec2fd11ba0034005800907da23240c9806b00d22304015802700520c6418d836306460f6c1ee82ed117a0cbc45380f7022e241c2c0858911a2233447a88e5184623842188b7f0e7e124247ac06b001a002c00483ed11920bf446e80691182064c191802700520c6418d836307b60bb445e832f114e03dc483858111a20f7408a8589119a03bc0d882eb064208bc45988ad003615842b184d908462a4217ec3ed1192064c03488c1004e009401482fd06c60f6c1ee82df05da069c0db88bd11720cbc097826701da087419341938012002c00681928ccf1cfc1f0409580d223041f688c9001a002c00486670736025444f4667801a002c00480691182009c01483190666229c18d836300d60fb44648667120e162c7374667801a002c00480691182009c014831906662ad445342fd80d2230401380290635099645380f7064d01ae006800b001201ac0c9c3ed11920e6c44f8069118202560138029178901b626e855e80d70c8c076806911820fb44648027004a0034005800900520c6c1b183dd034e04c445380f71dbd01a603483ed1192025447a83a71ca501a6036806b07da232404a88f5074e064c73a88b900d2009c012832301da04bc0d38dc103a901b676e88d50326237404a88f50b860fb446483a7060a01b417e833f0f360c84378856f0cce1154326893111ca099433142fd80da3b7446a819311ba025447a85c307da23241d38e7511720034005800906761dbc450832104522394613866080db025447a83ed1d3e2322035c3ed1192025447a83a716c22a940ca8e7511720094013819f025e) (ReplayFast.packedGroup 6 0xbac176818506c618ac0428083010e1df44a483831d3a36fc0068b770612358c4154f3f91ee025c1ed83dd1d7a0b946fc4f3b8f9a25344bc83a71e75107e20f8f3f098d3d16066893c9e7725e479d8965010a020c043877b0f3625b43be86f10dae25244ae8f438d621acc26282891e7f155c44a4f3b8f9a25344b880850106021c79d83a71e461e6c38083231d3a257479f893d01ee3d062a789589e7f23dc04b88b10b1a168c2cc895912a2255407f80fd1c062b4453981db0fb53cf61c18bc09e77029c05180850106021c31081871e333c644ac4f398cce183a79bc7fb023e1fc40234f35979625e2799c29b07b523063fd8b870fbe21bc4604f318d761cec3c6836307b53cbe10e826a9e5b0f8c3d34f2b873233ba794c6f31e4f15bc792c46508ce3b643284f218f6a37066e087a49e371ec43b04f198ba625726c6c8790a552f7605380a50da21d7a5c0c38318792be66c6894092370904135443b814a028c5c0436d97ba25721b5ccd10479071e0438085010615ac5db843b129a0cac6df81c71282061c4bc88f7014a028c050809711622b543da89711c32258448d8363080a0e641de83210646252410e822501da03fc1b5836d0262342c05f830d048a2be43a4491b81460284041830b017e02ec098443b830e25e478d81c71282061c4bc8ad512e20bb43b3856b176e0f4419f8f19123625241c1843a817702ec0884f198ad62edc0c389790ece071c1e8833f1e3225841b189410877061c4bc80a70142019c56a89710f1a0bb435d8b7d12a212c4259846f087639ec228443b884210ec31f895517720c6a0e3c18712f2071c78dc9611e331ecc70c41c7830e25e40438085010615ac5db832f1b7e0cd44a681c715aa25c41b8836f06c62e545e088f711623abc6f587410e961bc41e98f1796c219820e3c0a501460284184830b03d602fc13581c702612ede05180a101063c4a21dc66f15c5061e0c389691e362edc33589710ce2250478c80ed0876254447b80a30142025c45880f701fe03f449e8137026202fc7908f171c063ba453a8f2387661c0c3cd4f21810a020c04382211d3a25341958dc51b7d2ede78c843b176e254278dc43b12a23c6478d8bb792ca3c7407680a3014210c45db4f1f8842190278dcd591e363c6278ece7b12a930b605180a10ac602fc0668c2c9e37190421080ed0146028473d8955176f158c05f8131176d3c6678b857088773c5c2b8818708763c6407689690cfa250478b8965014e028c05080f7127a04c478d8421150212aa78dc0bf010a020c043856312aa03845f18dbe9e333c5c05380a1150212c2789c137027202cc088443b830e25a405380a10cde12c422a80a7014615bc2df85c30c4225820c3c8f7014e028404b88b11e2e3c4c5bd8951087625542b8856f08aa11942338c150962108434486810ac625044b88db50df61e6c0c481868877192c2b5843b0d02111c4b88c15165d3c5e2e18961014616fc05386209e273c4c4b085c31e2d3c4e7898e189e2f39ec033856f182a10642284f15896239642594f138f9a253405380a30f9218844b885bf18a53c461c88a7a9e1f0e0c1ac4f0d93ca31044ef4f0b85121ada783c319062a05e47834381862a0dfe1bf838100e93c2618c83150c8619140bc84eb1e0f0ad403a4f058fd62262781c3310666012a780c37b02a205ea77fc16f02b53bf63c48785070e2c6a77dca7b072a1e2277cc53b0b2a187a77bc2390cc13bd63da872b077e1e9a31bc023004218da5b2c3210de22d92775c0db01c6056a772c93d0022004c00788a69dc714942db88e09dbf06d42dc860a9cc712cc73184ae81d302dc0744edd8de6271a766ceb906420c8c11480f7131d3b2e4cc89c5136e243c4da4eb9956228a200dc21d0cf625a464a868d00ca019c34386ef0cf602140438a870482005c0f3801b0d713ab618c80b715ed1dbe05280a104d61dbc13343e386c60e6405280a107c60c2419081eb03f60874133894097bb1ecc5ee4ea9836e3a8e5cb83dc9d3f0bac54d4e91881a15ba73dc0850106021c73ac54912b939ce3c6836307c139be12184851c6224f42c88e6f12b139763158305014e02940508e5d1ce625a432a821d04d6193c0f582c90de218c435d86b30ebe304c4b84e7395aa25c4609871f164e19844ac821d06420e6472d87ac9cbb115472e896915aa25c4609871f0cbd397605080a708aa12b4210862b014a019c31786330d7607ac125826b17c208744b886510de21cec53884510f1a16741b18805127900260048e5c9cbf002472f4e2d801238b2582c009160938fe0048e3e9ac300246b04d1b8012346a553c009154d022e004808a9273002449c4c9980123262044c009011100e60048038811b0024046403b801200ea01ec0090079249600489248dcb00243724af780122bda58dc00916352dbe0048b6e95eb002457a46e980121ba2555c009155501d6004807494f7002453d4aa180122a82737cb9511ee025c458867d0d1e25a44b88adb18261a7c73784651cd939be56d8b9511ee025c458864f0ae6195437f831f045e3bcc6d04e6d983e39961d1839b1ca702044004e31812e22c46e4c0cd036e025408f8d930fde011a6e0c5e712b936f60f88a9897bb029c0518bdc9b0339ec2b04d2388be2cba63ec4eb0899309e00c883b115d30062ce8130979f))) (q (ReplayFast.packedGroup 6 0x224e0b2836d12c22db44a889710a4e322410e8979188619a422a8741058a122c2178893129a18ac330869d014a028430785bf0f4a1eb41f58c0d04cd338e782871091271d2c4bc869f0c960db44b08097116206dc175860f0c2216fc41587ad0e220e644498f6107b932e60b28979010a020c04387b504ca2cd43c483e31b7d32264b8836d12c22db44a88527043a310c33484550cc219ec6718940988705944bc8b6d12a20db44b086f10e2e1c7c4b8896d17fb149c5d3c6bd0e81087e0b28979043e25c405380a10cd21c7c4b68c1317fa20ea5b6cb6d02ca25e410e821f12e203dc4ac84750cca19a433e86f10e3e25044b686bd174e30425e0c42109652db60b28979043a087c4b8864b1c660c8c73d839912aa2db45e0895908ea1994334867d0de21c7c4a0896d048a30fe35e87429783076c1b6896111ee025c4588571119217144038d9b15d607e41194b6d82ca25e410f8971182225b438f87ad0cd216fc22a84751a0e256210fc71716d9064e07b8f5882cb021c0428083187e36fc1b6879102ca087c4a489410326253465c8bfe82cb1df44a48243010e02140418c3f1b7e310c49e836d12c2064c4a6862b014a028c032806706fa2cfc6d98f41080a1f2c4b88165019a25545e0878d1f061bbc6a78743191207f414c83089a9f1bc47aa4165810e02140418c3f1b7e310c49e8b3f06da25840c988f7012e22c4186830b03fa2f047c18c890e861d2c5378d0b100e05940b687f11a9d322647b8097080232227c1c51f0e021d027a0c193129a0fac3c44db386fa029405183ff07322ad47a04c43832625346d98941066a310a6d9c087010a020c61f8dbf0efa064c6d98955012e22c40fd8bff06120c3431982a1019e329626d85449887021c0428083187e36fc0c9894d014a028c0508c4303d607ec4a08267043a0c84192839901da0ffc652812e9b6736cc0438085010630fc6df8193129a029405180a1188607ac0fd894104ce08741908325073203b41ff812f06c63d5a621c0a501460284184830d06c602fc62183fe9b670db44b08f830b0e25642e1859d12a2380c2ad8113010e02140418c3f1b7e064c4a688f7012e22c419a894103f60c2418681691b6a034c40788111526088419083b3076a36ca7c1c1871eb130fe0c9894d071a1e3473d8193129a0e347c38f8300c63e2418d80e7016a30fa7c4c6bb18193e1e0c9894d071a3e1c35d8b3507d6303418a4f87832625347c2c38d0f193e0e0c9894d071a0cac7c0c31503d63dfe5e086309efb0cac733486190c221327bdc5691ef3152c2264f7787322ad27bacbef127930f61be8c3c9ee712c420a84509ee3137426b86109edf0a641784f6987ae09327b0c16d15313d0e54c87ef00893ac610d81e89b9b0db4706419383263d825fbc6c9170d2ede65d83da83273da44b48083010a021c4ae86f10f220f441e68dcd17ee25c437a896d03261df44a48eb11e1d064e5db8941010a020c0438dbf0efa07ec4a481931e853ac61448f649b9b0db45db8941074e0f443c88dcd12e21f541768eb09b9b2edc4a080850106021c7b78dbf03f62ffc6e683089edf1df43bd894912da3db61c18f6b8da21e327b4cbb712823d9e1d38ab09ecb155c2aa88949ec70294050827103c609ba5eec27104de078c10c4bb79ec21bc45db897106da25847a085c30ef615bc74e896d0c9a2f7433b89689e83020c04280871e8111fe20d847e9ec30e9c042808306da2584043879b0b863d067a0895c9ebf1f0c7aec6d10f092ede5db83a71eba3c725b1c56f16c63a727aec36d12c2156c5df89590b86061c2b7879b0b52115437886fb171225a25dbcbbf06da25844ac85c3176e2f6c49e4bb792b20e9c19d8bb70b4e25441b689610b861e6c5bd856f0de225a422a867b0cbd3d6e38187489eb3151c4ac4f57817e0c2c07089449eab021c03385490a9a152c2638aa311293d4e05180a100c63d4609c8137016603aa7a7c67112813cfe47b809711623a7e1728e9e982b028c0508c150ac215cc05f80ed02613cee35d86b097d30f340f383609117019c37886f512da2fa435984c5122637ca2e8c7eb111617426d4c4ff1b513c66105831a9c3301844454b838aa6039c18d482b89e613fc3a0436d86da1f243d98b83105625925c1c36d0f921ecc4bc80a3014e3cec2df8621170625642c6893d0b1225442c089551ab21e341b18b771ea1356635d8b7e97070214041808712ba3d3c1b687b30f923cec4bc89710b9617343e6894d0bfe2e0c3c683631ab2044c1d38f3e9ab30db4043808501061ecc4bc8b830f1a1df44a483831b7e0d8c5bb893c97070db43e6894d0146029c3d987c91e7616fc31089791056259435d8b830b463d1c49e436d814e028c31280850106021c1b68e191e310db61b689791ab21e1270cc36d0f1225e470c8f519702251270cc965014e028c312836d010e020c2b585fd1c323d3e2a489549c33029c05186250b7e38642b8878906c61e1435d8b7f11ee025c45889510b4624f407880cd16f2158c1878649085623540fd87db02ce1fbc7a6c047023d300e60183da9e970bb41f0436d810a020c043836c9e9319a432f825b0d3920ae05180a71e7616fc31087cd129a20ac4aa85990b0224f44ac89791e8f0e9c55a482b9e761f344bc8971188e25344bc85ff19ae0d8c1d383db07ba) (q (ReplayFast.packedGroup 6 0x25e43d880670c561e3437780bd0f3e3d5205ec549017a0d6a125c0bf0639087e14486b28177087c4a88087010a020c2468dbf15f2020c246801b127a028c05080bb066a15ec125895518021f9e2a685470221092e0b28087010a020c6df824b12e2253404b806500c622c46b187e70f1e0d8c1cb830906160d140fe878b0d7a1b1c2c247e79ac618ac03280670d761bbc34f878b06160d943b7478b91ee025c45880c70f16157c46a86308f171574317476f9ac60db44b08165012e22c404a85610b6e16163ff88008177123405d857b817e021c04280831c9a36fa05dc083003624f405180a119b604e42c880ba891b092c4b8816512f22c1c3c4894d06c60e0c4a48e83091a250228dcf6512b9123600d893d065e252405280a1091a0c4c133821d0c691236051801b127a0cbc66d80ed171911fe197859d01c23312125c24b12d205944bc8ad50cea146c4a8424b82ca25e45f080a70142087c4a887850d7618bc3188421049612ac25984550d1e2f221f1c1af048f0e941ee421f8f0a1aec5bf8f1c83270f741f082bd05e1006e73d836d12c2255400d897102ca25e40c9896917c225b436180a70142087c4a883e30c6218bc1258421085612cc255868f08aa250432a8bff121607bc12389451762047c5838b3c87c705945ec8978843f255400d897102ca25e45ec8b7e803705944bc821f12ea1ebc3c2801b160e0f8c4a6401b8d76044c0b28979010a020c0438dbf17fe18c4317894103d6006c23f862b014a0284031806704d61dbc3488951086225547bd854d01c911fe210819312d2029c0508085010e090412d80170ee216144ac848301ee12b42b9845f12a1006e05280a10ee6006c13343e386da25840db816512f21ebc3c4836307060f741cd8948843f39ec0428083010e255410f86f107c636fc24686bb08fd12360c9896906da25843288b7f0e821d0c28f82bb091911fe5cb8b7687c70db44b0819312d2087c3788d5b0c9e19444aa816512f2025c458830507c61aec36487850f1a1ed41b1894d036e3ce40058ea907c238e439f85b90c210f8e0c9896906da258432784550ca225543b38113014e02843188b7f0c5e1d043a18db312a21084215851f052e09140ff84ab105a16ac432856b08d1087e4aa836d0ece05944bc8113014e0284031821f07c6251423f878b0c6218bc0f58421095616ac609857b17060db44b083630f060e343d38f2b129915ee0428065010e019c3c686b30d620e0c14580170af51e2e0b2897906da258435d87850f1a1ed41c1894d12920e6c754447f86da25840c987670c561cdc05280a1010a01944a8869317162dfc5688527086225b435d81eb1aba1acc3c689410706364413543e392aa03341f18d8512a10f8e1b6896112aa087c3b3816512f2044c05380a1010a020c043848507c62ffc3178e310842253425587b51b8216aa1f1c48512aa0db44b081930ece05944bc862b0e6e029c05086bb0d7a25b43588b75095a1a541218e31129a1ed4796878a843f25540c9896908aa193c379896d043e0f8c23f457b8a9e131a246c36d12c2033432488f7012e22c45ff863103fa364c6cd87ef035a3d3223fc08712a211fc79d8b7e87c705944bc80850106021c033846d0a9e154c2bd84c7112a1e943d68aa31125087e043841d0905064e08983e312a2064c5da89450fce2f0433e8675043e12344b88669191232e2246c3e312a2123423a87f89973029c05086690956304c0428cb9068608f400a81e315ed39c62a9855111293226315808500ce39c210fc65b0cb2087a5e0c7e703260f8c4a8816512f2044c31580a70142322438b871f12e22f044b64e7188a2395600b823c8fcf0f8c4a88bf312b212343f34bb587c625442468bb512ea2fcc3fc4bb582ca25e45da871f032625541f18951022618ac3b38c890cfa23144a04c8986da029c05080670cbe2c9c23785ab08a212ca5dac3e312a205944bc80a7014225b45da89410cfa2b544b88bc18d7a18bc6098bc098873dcc2594bb587c625440fd816512f2029c0528e210c6225c435d87170cea1d7a0c9c48d03260c92449c7b5078d0f8e1b68961112625c4293848d02ca25e45da894d0f6a0f8c3a086f117350f8e0438085010605944bc87b5166a36fc35d86bd0f1e25b41f18264976b05944bc836d12c2224c4b88527036e183c2df8bb50d761af44b6871f0f5a0e647514bb586da258444989710a4e06dc30785bf02ca25e424687410de22db654587ac912705944bc87b102ca25e428dc717014e02943b086bb176a05944bc836d0106021c2a385490bea1e92246c16512f20db44b08b6d12a2087405380a5188619a43308455112619dc4a08221044a0104247848d0a3614842128e55023a06dc644894d0d761efc3b04e5591ee025c45880f301de29d2644c36d12c223dc04b88b1035a06cc539890b1531224e10e8c430cd21154330836d12c22db44a8864b0c56025c45889710a4e322434e8243091610bc449896d0d7a30443a0874b1b660a5c1628233107220dc4178a99108e07fc0d98e7105dd224e5b6895106da25844b88527043a310c3348455091610c44aa808711261aec358841b0a8e11f2449c1650d3e2db44a8836d12c225c4293821d188619a422a848b086225543258741058a224c0d68d071caa3d626d9c1db0c61341e47b809719c5) (ReplayFast.packedGroup 6 0x2a1a554c01b12ca19fc4b88687128219b44b4845f0c76244c67b896d0d661bc4625441f86da1f644ac8485003625943b38aa90ce219ac4b88bb50c762f044b6841f12f2061c73d85a89793006c4b2820b0a9a152c44a441f810e019c38f86b30d62079420f4bc183d625041b689610a4e1214042808300ca021c5e08dbf042a005c0f1847d0ef625e433486f11a6e25343da8e509783006c4b2851b810a020c043820b0a352ed63ec8aa90036259433889410cd625c44ac86470d762ecc4b68bb186da258429388f7012e1d0437886f50df21bdc4bc8c4d129a1ed43d387a5073216fc6e7860f156a0c8c0c081b895531f644ac801b12ca25a45548971176233dc4b686471767006c36b896497631f644ac8969155225c400d89650ece121434d821119ee25b40f58087010a020c6df830906c62d4600d8cd712c92aa63ec895912d2117c00d89650d062f223eccaa90fb1039600a80e48fb3006c4b289710cd625a4341894104520c845a8894d17062b9c3e587d912f12e0e00d86e112c92d4600d896512e219ac4b48683128208a419083991d3a25e464a87a70eae25c405380a51e352cf6379874095f31f543c24aa995521aec00d8965010a020c043878d0c8e0d8c0f58e7104160592554c36d12c2149c0428083010e1d043a586f115522be44b686f51e4225e257cc01b12ca021403286d70d66335c32381e506fa0a2a554c01b12ca1bc44a682ed128219c44b486f312da1b5c359864703ca39c2449c087010a020c6df8d7b0ab61d9c00d89650ad62de42af893d08422cf44b88b8312f2224c4a68af90dae25b45a88aa90c8a081c28d4b51803625941b6896112820bb45be874312a21bc437989690cde34f257cc36d12c22be44a082ed16fa1d0c5a88950970710842b5855b003625941b6896111ee019445888e11dc6170c293877b1d2225b421b86d710b6191c57c8a9303b208525a8c6f10036259432086470cde244c4b486b318692cf61b6855f084215ac2ad87670036259437086410cd61a044b485a918292c7e1b68961012e22c41768c4d16fa094c75f8f4295f3006c4b2836d0c82191c34482610b523d4a554c01b12ca1a24338895119ee25a24a2c77f12d9224e2af84210f6a10ec4a4801b12ca1dfc6aa896c88771ed41be843a906f03b464947e784de3d8c120478b891618045bd476f81c2161e1978318891b08441b5c329062905961848dbe817b078c11e40bb86d6198200dc16512f2006c3d780ba803702f40b2897901761ed44a6862b00ca12342c383990736252400d894507063c3c18a857983ca085a00dc16512f202ec3da894d0b0e0e6c4a483990f6225c4246894105da02f400d893d0146028404181fb1c420934184830d12da08741148363017e25a409781390e3e19a461c85790221161e2468941017a006c49e80a30142021404180870b0e36fc0fd832318360c322c3c16512f202ec3da894d0f6225c4246894105da0f6c1b183df06da258405e801b127a0c5c3c680bf01c21aec4aa8c4d0c0e1582246c587043a0c842468949017a1dbc4a283830af60c523b7c16512f202ec3da894d074a0e8c2c3821d017a1ec44b8801b127a0db44b088f70146028404b88b1064a03b409780bf012a0c2c1b1837107a6342c5544587891a252405e862b014a02840428083010e099c0f58587073215ec6df82c9192e0c222bdc1eb0af5161e05080a5017a099c0f5848d1292006c49e80a3064603b409780bf061a25142bdc3831efd12360b2897901761ed44a680bd003624f405280a30142305c1908323043a03b4133812f03d62e444a283131efd02f60b2897901761ed44a687b112e2006c49e836d12c2029405180a1010a020c04380bd12920e6c1908323043a03b42bd8941065e36fc5c88365173207ac0fa830b001606d413580bf015604c43b7848d0b0e25423b7c0bb02ca25e43d8801b127a18ac4aa80d30b3a203c34988370c9608ca2bdc94d06da258447b809711623a0c176822506c60d9c1b48b9d0f1a342c62740bd868a05944bc80bb0f6a25343d889710c56006c49e836d12c223dc04b806500ce02f44a2832f070625043c682ed0d761bbc3a5874316fa1a7c27a8525173a15ec6838c6704521fb402282508af705944bc80bb0f6a25343d8897105da025c45883a3044a0f6c762806907fb0ff41ba40bd868a05944bc80bb0f6a25343d889710c56029c0508305067e090c05e89551ac615ec2c389510fce19f44b488930f1618bc3b784210de62b5658f84aa912705944bc80bb0f6a25346b187b112e2006c49e88f70146028404b88b10d7a1b1c364876f0ff62e1c05f80c7026203b41928e45045e1bf43ef87f988c6193a3f3c0a70142019c621458786da258405d816512f21ec44b8801b012e22c4218852709222dfc5a880428af705944bc80bb0f6a25346b1836d12c20c1419f82430f6225c400d80971162304c34f876f0f161b1c3648a990fde010c2468bb312a112360b2897901761ed44a6836d12c239bc72e40bd82ca25e405d87b5060a0cfc121894d0f6225c400d893d06da258447b8097017a0d8c1848f570af6304c2c3859d12b225445ca85271d821234316848b0922116c64780428af7028c05080830fce04c2246c16512f202ec3d88971003624f41b689610b3a25442938d4f0e8102f603280bb02ca))))) (q (q (q (ReplayFast.packedGroup 6 0x23fa042cad70107006c007801300222492033c01b1645018e0088d60803710ec03389510036259403186850d121a04337894112e225a41768b81045209340f586470842111c250876480cb0854323406388760f440438085010601946df806712a2006c4b2836d12c2029405180a10176018c73d89551ac6071c089859112b22e5405384210ac6157c05f85b70afa190c35d8b8312e2025c18383d50c06181c2b880ed025e0cfc135821d06420f5c3a543d588760db44b08c7b1e7e0f8204bc087010a020c0328dbf08760db44b08b951ac623dc05280a1012e22c4184836f163e35444a0826b043a0c841d183d518f629ca2bec087010a020c0328dbf003625940f5863f02c9029e0438085010601946df843b017625d41b6896100c6019c4a88e7b12aa071c2c88959172a358c00d896511ee029c05080971162191432084ad03d61aec5c184550612224c4b8856f06de16dc6a885c10c063cfc53983a307bd071e032893d010e02140418dbf003625940668bef03d61914087c4210ac5018e05d8975010e021404180651b7e019c4a8801b12ca029c05084b309622b8c210895500c611d44ac81c7021e30b2031c0bb00362594033895115c6029c05084b308421d9421d8087010a020c0328dbf09620f4405280a300c639643f383410afa04c405f80eb061a00540f5891a8ecb10ec0438085010601946df895507a20cfc2b18f531e8902ee21d806500ce254400d896518521d944b8888b03d6190c44a893d0b4e3d4c19d894105da02ec5c089688177225449e80650036259403389511852169c7a9833b111607ac3218bb306da10ec3b28087010a020c1e88adf0f5e1e0c1e68e0d0e6602ec4a448958036259444581eb0c8a10840438085010601946df806712a230a45c789549117006c4b28087010a020c0328dbf00ce2544614895512ba3dd421d836d12c2006c4b2876512e2019c4a88c2900ca169c7a9833b128222544b48bf315be25643d78979074e170c3bd879b12da2ecc4454895803625943b289711d0e10ee78e894d003625940338951087625043448087010a020c0328dbf014a028444a81eb04e2191419a8421171e24f244ac087010a020c0328dbf0036259418483630f12335c3da8b9e8fcf006c4b2806712a21a2405280a1010a1f9a21dc94d08762524121889515ce2ecc4a2489580ca373221dc94d087625e41be8b51188d061e2e0856e80cb01944a68ad300ca25340c38b070036259403389510cde1a04344894112d225c44bc88378df61e8a0c3c065129a019c4a8801b12ca0db45df8959176a25e40c38bc1088e10f44aa88370b562254195820b15ed2f0600d8965182a19025dac065160e253241bc95900ca25341b68961014602840c385ab0656035c41b812e97630ec4190452d817e0c5a28dc1b70a5901960328bb112a901965da801b12ca019428d864480cb2ed400d8965010a020c03280870842158c05f895d1eca082c321831b17660e0c4a4828f07362d840f44bb58036259403389510d121a04337894112e225a41768b810f1a0d8c1c18e8312912ec600d896500ce25442238bb11792191a5d8c01b12ca019c4a88447170625c42a6854b112a082c32286890cde25044b482ed17031aec5d98c350e852bde00d89650c8a387418c4a71802a082c57b406780ce2e0c79a8067170629c45c0878c94e3006c4b2806717c225340428083010e36fc53886830cd625047b3896894e3006c4b280671706107e32181eb02cb393c3c6406780362594609806717822f84242836d0f0a1f5420f866d0c86151c5da4067978205944b68067083f25a41b6896112e2149c20f842117622564220c45f0915019e20f8485010e019c38f8a710d62112c2a484c682cb2f043c689711782110435f86c106da258400d896517c2253429380850106021c1b18bd912d2305c4a086710c86391c0f58164982f0db44b088f7012e22c41768d3707c21be437b8baf835e2eba5ecccf712b22ec62a38c1288830db44b089710a4e110459e896888830db44b0897117c22534293801b12ca110460b8bd8888325c400d89650a8e256422086711762250260bcc4d1e9d2f061b6896112e2149c20f8421003625945d9863912da2f0437886f30916337c4b444418036259420f8441090a021c4ac847d06da25842938cf712d230ec32f4bd9883e019c242844b082a0db44b085270e821bc45ec4c159766311a609c41f090a019c20c844a98031f1c3c24be197c225e46008979187a1e32600c36d12c21aec5c18bb312e2352c4b64be1803625941b68961083e10845738b830c722f044b886f10a4e122c22a8bb312da2f66379865f12d12f061b689610d762e0c5d089708fb30304186441f8fb225645e089690036259420f8641170625c41b689610a4e1aec32287410de219840f18e709783006c4b2841f0c822e0c4b8836d12c2149c5d9896d0d762cf2554c2ed16f91f661b689610036259420f8641170625c429387d912d212145544bb5810e15342a5847d112a078c3324aa9970625c435d856b010e1d04378865f083a11f23ecc41f003625943208b831769107e00d89650fb2256420f89750cfe19b44b48aa9176a146c3234bb592e22ecc67b896c9553107c4ba87d912b2006c4b2867f12e219b44b48d2312f2117c04280871552191c5d987311cb6) (q (ReplayFast.packedGroup 6 0xf3a7d9c9ab13ba27cc6f089c49f632b9c1e34faf826a04dc0ba80ea9f5b290c4ee89f3138a36244c74fab943a27245c789929f532bd43c64fa796f628aa1f3c78d07ce1e127d2c5eb0b692c562a48b149f47024c04883cc978f293c5138a4d140a117c5e34f8f83f626b27a9ca4f0e0a293258acb15012602447c78f530dd20f327a9c6810bd61c6c2a78f529f1f2c5400b8451089e01cc33a868f1f1a024c7c7878c9f431dec13c89f519de26427c3cf8713993e6e4d58be314993e1e4d98be314a92c562a48b149c6b0cc471a4f7586620c527b1cf63144d3d5652185c314513d365338a2d0b86291a58acf4d1eaa005c1cc8f870d0a19b42258f7509c616fc2f28f0b1f363e7c58a8f919f2228c27cfca5d1f3b1dec52b4f9b945a3e662b78f9594b2117c5054f91941e2dec52e4f8f86a23e2a7c3cf4d1eaa005c1cc842108a22dd4227807309ce3c2c24986790d223e1c2df8cf516761e3410d836306a207a410e8f8f1f223e547cbc77b149d3e565968f939076295a7c8ca5914be1c143cd4f8f94ce26cc69689fa9f1b2cec10d4f8b847e07a27c3cf0b0afa145a7bac54f0c7a3d5400b844b1ea6138c78585b50afa0d5c32d81e89ee726bc5288bff13913d367aa8f4d0baa3d963c6878506fa1f527b1c5c314813d8618a831b065e039a7acccbf14413d5e5138a2d107628aa7aac5eb1e9b3d347a2cf450b693d4e31e80170896138c27385b50a2e0d5c240865d03d13d3e4e489c71076270a7a6c4bb1a9d3d161a9878c9e870e1c03a4f418bb20654310449d893a139c2254f3f957a0c8279dc075189f13046274ae386fe2b8a79cc2d7079902e60cc80b9022133ce09c8cf3009d0eb61d683af14e53cd611387090ca139c60088e709e670bec33b826e9c9b01d41c48e4c9e5b08144aa4f2b8cbe19a4338823c9e431c7c5934f1d8ce23c6e1038aca9e23083418e4349836a06dc1a44f098fde010a4acc95907bd3c1e33886609e0b2dd42564efd8be23bf2781c7b11c613bf62f780629df70dc41f042498e3a0922778c84d032530f633e8c3c9dbb17847614ec185e6099a61ec72918793aa643487fa9d4711e43344e8795ea1e3a73dc7851c5a3892738c00f00262362173cd0705ce094a061c0c3087539be41887fa9cc313145e04e5f88f211ec007803c9cbb05dc0e84e598026003c00889069ca31fb402342ab84de09b415583008237010408d45058a0a11f2727c04f0b5204d230dc04f026a04bc30d85a89c9b037418b4b5b87062cec18b80dd16350e261c5838900e922962aa855711492d665ac8b5b0b4e1a5a646c3851919390e3d98b189c8318a4721861e804f19e40134e3f840e191271ac205062938c63c487851c5b1b9c6474d298cc234a43324e1d8d762e826e6c04b0955370614280109b73079c14780931a0236de33486610cde11f26c9c72b0f4d340e6c98393072a340a6c9c37b1b232c143c64d8f8a8e15245114d6186be066c0ad437b81c60c6a1bcc37b06f201d26aac66f0109353e3c68d4b870e0e1403a4d498f121e141c38b049a0701d45828d029a8b1ec464b4d3d8f92325a68dc7290f5a14443344d0b85423cca683c29d1de132e64e3877b1399006e00d8f109957006c781438180360e0264cc01b1df5325e00d8efc992b006c78448b5803622d2004c01b0011323e00d8e5e960b006c5824c89803638fa63ac01b1a352a9e00d8aa6989f006c64c401180360042007c01b001d004e00d80128dcb006c3724b1b80362c6a5b7c01b16dd2bd600d8af48dd3006c3744ac780362b1a025c01b0095013600d804c9513006c5444075803601d253dc01b14f52a8600d8aa0988f0c24186863302d2136c3fd4c4383fa18c41508308987b11cc3314c3b8036018c0078013002200f43314c398a96153418c8205007104fe3fd813f100d30d600d80131b6d30b600d85eb0bda31d2614c01b0422391c32284eb1e0d309653383a713ed306e2ee8b190f4a0b6c1e3894d032a15fc24b86268217154c085437f80360dfa60bc0dd06560c5a60ac01b0cf212b425485a70095304e00d8a7b0d651d3e00d8387070a0d4c03a84c10b6906c63a781b097e7006c0098db897c3068c6554bd98c6228d25e4c01b001e004c4724bc18d6e1ac416a828a977f0bac6c74bb5803600440078013113d2ece56d8b9f8736307a5c1c2d305152e0600d8efb0f092d4600d87c71a350506285841b098d02c654c87db018a05040584ad98cfa2b62591c72b0f592c7e335866095ef19bc3304ae382a20d7a56bcadb183d2b4e28f874092f308a411781fe92eb2e1c7578c66815f02bc5c34971809216aa4b6c71b0f4925a61e083bf1b7d0426084808892cb03dc4be49618a7e187a4acc1af1bd5255611b826c92a3276c0fd899a929b067c1e34949886230924a2c01b001e38b24a0c9c91dba271249ec10501d604e2498c50309c2150248dc2730d7123de2f788d58e4a1e92459c7270f4d22c616d8730912b120c449c4af0962139c228488b809209c23f3c04904dd1d9616c80638036018a397c6c51cd11cb600d817100e915f639680930e5d10ee01088b2881f008446a43d5806a39821b6c0331a8906e604d81b8838f238c6a440bb806a38d2053c71f0cd102962078e4081470b446c840a183ca24c204bc01b0022003c00988a4810f006c008800f0026) (ReplayFast.packedGroup 6 0x323c58481111d960cfc7d78fab1fce412469c4b0993b222463bf8a448b5f1eb463285b4804b15245738ffb0c7a08fc012901f0cde1a2444886b10b5e1eb2448c5571a022ed404b8087121e2fca357cae711ba153c2a485570f1a0d8c5e58ffb0c7a18ac11f8421011e17b46dc8089055a1eb434f8ccf0de21abc225869b1fe2133458b86b70b6a09cc0f3813b205222442c3832f017e099c2b1803f13fa2d0450e4891860a36c444889d513d62c244c348919122264c7ca8baa912336bc44889fd143230744c248918abe224483485270c022f6c4c148918ac6417c3f48891102a2f6c6da80d0a053276481489ee8d5f023c31e86aea0d31d2414d87409a7326144d08d3913d122466f6905f0abe16dc30080610e8222443665067942a27045c7898a9f1727cc7a589aa8d5f1a242228f8b0d5e09fc2da814b00e936e62f6808f012218f42a4854f0aae1eb404487310cde196c22581e900e636e2832c25707fd41764ea89eb07363ae282cca1914222dec4fe4d019a023ef20a7c06f029e022c145503598e2257a80fcff11e8a41040084ae7a03e15242ab87850f1a1144227845316ea0d8c03884a109464164048808f206a41743588ae70faa1cd41c683f507f619f407581391c1a40167e189b495cf4164047854916ea417435b80a10aae02240f382730d62114c2288071089e128481a81d9094613343c683631ea6407c11f84210bda40dc57385b50d2a2c5c156813b04860c14133832f1b621bc4832894713b627644e989e1200a16e48315065869e413482f90611bda405c831c6330c5e1b24737ce6f03fd41861cd89f6a0bf158c0b5855ea0bb155c2a4845120b2022480f8fbf011e01cc1478091047e10842f687ad0e62196c0f481eb20ba3f4258acb1513514176319905b8efe293a82cc54908a201cc0388b750aae416435886b720862f0282cc54916ea155c228807102b216d482c85d71f7d41667df854916ea155c228807102b216d42df844f094612843c6854f203e108457381d5162e416407383111e2541667ab857101da04c47f38bdb208d415e0418cff124941566df8bf317d6228a829cfe70efa4146518904f97b6265a4b2c965137902ce0598038a09b0e6c4f4504b97b62602824cb8f208f1dfc4c850459f8a3eb281ac5d92069410e0ac8dc10a2a16d2820c6b105aa1ada81fc77d13b540f63be89e0a0771df44ee4203840607a281cc08f0e6909ee393827b0d6540de6678ce904ca17b43ce80a70d660b4404150358b6a18840c88158a067083418a5031862e098418d4c658a1e319280fd027203d40be0db902d874e0f72815c9e513f640a61cd834ea04f15247ae8b75126940961d389cea04737043594fb59f6a0c6a810c9d113aa2dec4ee501f97963efa80ec77d13c5406e4ed8fd70c6540660078158a02f0e6c4f85015a02a1bec37a8a56a02b29643828a5ea027175428b50118abe285c50e883b1435403e51585c3148940363bd8ff4a0173f0414086b30d6e130c39a50098f8e2dba7d8cfb11391401e16d87a4a00b157c4e9500387d20fac313500193a63ffe3be8a209ffb1dfc5304ffb8f6a2dba1f3c9d5156a25fa11fc23f07ce3fec66b8385070e0d4403a84e30d6d3fee2a483e7047e2dd435b83510f193fe634586790e693f8e2ab80889e8b3fc47a2844a9fbb0c2c4e64f4580e62f0211fc23f1fc60f9c7de87850f1a0e141c3837d00ea138c7a287a107990f9e1f38fdc9fef298c5078a6714ba33dc5184dcb941e26cc52e8a311b96265a7faca09135a295c5158dcb13213c364ee8f0d13353fce39980829b47368c4e64ff189c6105c2254fef8efa29a275cceb913453fb63be89d49b97117c6e54db19b6222da7f5ca1b1fd328444fe8a1919ee28727f3c9d517b625fa7f2c9eb13ce27cc67b89f69fc702446328fba9fc338344f24fdf8ef627d27eec23f0aaa3f6e2ab8fbd01120f1a7ecc093078d3f5e4a889b49fab124c20a4fd393b61df452a4415882a11f27e8c9df13b620ec4f04fcf865e0c5a7e6c77b1f4f28247d38a569f97003c00c47619ac635321f2c7cb0ec20f943c74fc98aaa155c04647618f961d827dfcfbf1f8b1df43bd89de9f7f38144f24fb5816a3ed27dec5550aae022a229c49f09ce114a7a9c493082a113a58ac2ed13e108fe2a48b15002e08fc7a9863d1f1a3ef40088155034616d463284c10512112c359866f0d021cd27dec2d71f730a0c0f44f8d87860f140084f53847e2c5400b842108a22dd422780731e8a068c00880671f1a068c00883c30506019c2df8f0b07322cec0f481eb04361a3c7d686331ea61e6a7d6ca5514c620ec5334f8d850619f47c681e89e831dec52f423f962a3ef424f84a309423efc31e866f0d1211147dc8c651f8200447a0823f1f520f2211fcfc1002206540cf8399078208fc0f4827f00ea1e34647836302f23b2c098830b1f5a3f140668fc7956226827e2cab112f53f0e4e98b7712fd3f0616d82d30d653efe58a8fbd0926128400b845116ea3eec0388fb900e60054008815905b616d47df854f19fe17ec7e0869104362c741e44fc18f1a1e143e487cd0d2a081458b4fbf802a05642da87a10f093ef600b844f089618f42718fb99f723eee0d1819b0b693ee600880671f6f0b4c0f44fb582e205627d8c9c5137a271c67b89b8962b2c5404980911f62))) (q (ReplayFast.packedGroup 6 0x113c348842104ba3e1c7cb877b138e2f8c4d6425d8fc208fa0ccc549047e09742ab854f004a1a1c3428ff103323c2c35888ab114a241c45086f10913117c6254199847e152431e8df300e2153c12e86851fe21a1c33f8557004a42542108cf50f0a1ebc3b4876b0f8a06645048a571456291469a8440833303ac02784a303323ebc24444a383aa33cc244c77b08a729745078a31183a265a12ec66d0cf2113a11fc5570a9e1524012909508420974228844f08a62dd47a9807100e6133425084a301d6229c3c2878d06c60df411f8bcb204e1a3c69e875304363e1c12a81d9091205540cc85b50b7e39ac81a81311b623e847cb90892086422c319862f20be158c70b856f0ae20a7c0558465152112262a4855701d607547c384890b5f1dec4e344898a92153c7cd84890a2e3d1407681311f2e42241848b8f03f625ea244cfb9043a3e5c18484891f1d095645488a317c6228211fc0250f1a1e14453854904ba2dd42ab823f0d621adc786879d1fe908fe453825d0d2a00942a48f5316ea114c2ab9095047e108454e85af1eca15f48439013211e0044164825f04aa0b722d7c421212a155c12e88a7004a2a743c6837d06c61524228807101d6113c2508b75047e237481585af03aa0d842d887ad0de2309c0f481eb06123d3a613c695043a096c6628fab0ca23e4c5264a9d984e228a453c54904ba11440398f5316ea114c2278557004a425433a867d04361e341b188a71eca421c54e8ce91e160bf482a4a9da10e155c225900d2059229e2a4845100e64254227867d043619d47a98b750aae009411f9037114e22a445180191142127671088ae8897022c04680891fe5097622580250a9209742508ff10a9e16a424e863d1539410e1d389f2953b153c24090870aae34f446e8a9c84bb112c12e4ff586aa16d2453c5af1fea334468d8fb88897152484a85570cde112c03880eb0ce2153c01284210f0a1e341be9043120622a401c8563067e033430d88a6a08700943c685490cde112c2738ff10cd618f42ab823f1e163fd47b29087208640362ea85b506aa07a432e865b20253fd6815836103d216c432d87ac9b97282452b8a7d145509762a4909d0896139c2a784811fe218f42ab802504ba34f446e9087153b1a6c786857d2026423c455909111490976012878d06fa152484a8557213a112c03880eb0842097401b8903115200e40448563019a075409888a684bb153c2a480250f1a0df43c290950aae4274225807101d6139c7f8863d08423c2c12e8bcb0d061d4c0278a9d1cd6372c09880ed1e8b16fc2b88a2b0ef628c26e5d00d1b952a76027854f0a920d8c2ab80eb090216d428b81551f72075410e81110262153c2a48dcb1e8a419c7fa8a9d091206dc4c7425d8a923fc40128f0b0a9e1e341be8363212a155c225807101d608fc34d8f650b5e40ac0ea836103d216c410e825b04ba1eb409c86f11f62194450c8b77131d4276012909b888a353a7a5ca5f13ea3d2c4d6509985120d821bbc3771ef9425e10282371f71425659d8024a1270c6c0968314a12300644838cf7115d423e00882351f7142363798bde8b5f05542f685aea11728a44d18c411455422650c89a11882286a843c1550bb216d2815c355050616bc7d2902aa087153c31e8fd520593ee67dc8010a05b415c6808ff2a05717b40084f458ef640b44fa4f0d9e160234226c6b120821cd2012c421004a40ac78687850f1a1f143e38f45162e113434886791d9638347fcc9db17c6266a7a2c5491e1a00943c68395191e138c1c9902b089e3d147df45f7812617da7a2d0410d622f0435b85571ff202448214f0d8a92009434286870cda19fc8158c011e8a42143be8f0ca10b279452e89b3121e27ea841c7a3133142064fa8a5720ff243c4d6502b8fc2009280fc39b13e53f0e18d83150666039a573c55f13d1127e4cd87a313b90096012849f1f7d2a764f589f320f2279a3c5ca211462157c22f878a893f2a746748ae70ce219ac01287850f1a127c1b1902b0faa3ea41c6838f07220fd427184491782407c7068015033226d4075854f1c9e3f0a815c78d06c61e143e6854919d23fc480f86b70bb209cc2da813b205641d63be899b13c2273c663c3a71a592a7657380250f0a1e3424f8a9d0d0615247a24a9d8f0a1e3424f869b126a15247f8449f86c61084250849f088e19bc34484450d02323c57a87d50a9e17fc8008cc7207a2a7437d90751f652a7681e877d133627544da89cf0abe2e3c82f82ed11ea34dc1f08ebf03762a742dd4cc7a00225dc47989e514ce29744d98a31139a27ec6f0856306120bb41cf839d018e07b41f083d5034e331c2b7507d9c1a3c3283dc77d13b141e62e18b7a82b316d42ab8158a0ef299c5318a5d1d1a26ca83ac9dd074227ca357c9df13a2277435789e0833306840cc50738efa274a0ccc1990b6941c62ec85b503221892837c9d90b8627526bacd7513ed41b63be8e70a0d718043a44f459fe2112c7a286b10d6e410403880152086024439a504993c231963bf8a5e8d5f33dc4ea45879c2e194456d823101010096573878511ba2f2c3c68ffb0c7a08fc21085490a9e155c3578025154a16bc2df85eb0f3a3f5482b8c6508961a6c58b90590ac602fc2c38fe71b731dfc6844d3994522f6c4c74d099a1228aa632c363084212842518689088a) (q (ReplayFast.packedGroup 6 0x10c45688b7f1a2e42f682f90b6a17727fc2e18a02a17327444e9894708622b445598b7f20be137485bc29f1a9942a604f809912ae117c2474f6786f23d9a27ac4fd09ea316229cc539215142d61188650849707ac1254e61802e3982859c043092142ae0bb86249ed713047854f5383ea3682769cae309821ada571cae300e92f5676f8609153213c443c8804911b018454c887d111922f63858ed2911b29cc2958bd4900b29cc29581af0c190a6e2a4829a8d9726d45ff899a8d3301141294537813602741ef429b917a1a7c18186990e6e0a6c4b388e31356293450c86d1004a14dc84a8a431a2e223440289c485370a6c18188bd0d321b4401285370d961df44ed87619a963daa365c6d1004a14dc84a87611342269c68b888d13321b2c374899c97e7003c5f946cb927e240445d86d10d3e1cdc76f8c430ffe223c365862f0c62103c0638b9706151d8684a86d1004a14dc34f87370ec2254c467888d13762f1c7a98bff0612317c319837109b63532446c6d11ee11d8671e86d10d3e1cdc68b90350ec22232852c4f10c9d223639b8f71214a2bbc4db8805988607ec4468bfe8ec3089c8538d1715de1a7c3b08edf074e201229bc6d1098214dc27650a58f963a1a7a1cf67191a3d0a7b8cc8f0f1920163be879b100a1c2c6c34f6786b60d640a890aa85370c0c45e8699214a425414d854f1ea90a6e84a829b134e170c2a789a285370a6c7b38f538dd227a21d0c1b71ee21844269862e85371b4414d809b013a1ba4739894a8537089c85390950da2121439b8f5303f218cc215829b2166170c2e385c9100e21a423487930c9d0a6e48590a715de1a7c3b08d0b05360e844e04f53a12a3d4a859c6e913dd3d4e2428f531c7b1df471e43a187422cec4ec50a98da6009485450758a5618427a9c227214e2bbc2e185c70b923d4c83a8806844f089c3868650a163137431750af813a0264856c22904a142ae1408074a1531b4c84450a7806a00cc32a50a5860622f4851d095213f153c7b150958f923d72844c4c109d941d64348222917b22f43bd8e310eae1df459d89de97eb10845fa80249b0f2a641fe8d6714e515e61528578900b342c485429b8b92171c3cc83a91b0e3d4c403890b03f20a6c15087f104a62014022500f81da15fa7a9c5c91b41088e002822308d2195273dcd51036a184265ac7c91cf513e627c8ed48823104425b4c4789d6009245ec3030e6e1dec4b5892b11ce293c52b89c7135a2ffc0fd86bb0c66152426d8a1b0ec227d43e5888d1a7632d44ef488d8d96223c3ff80cf06191d860fd863317fe136c45e8c470e1622341d58d0b0ec12236633888d18861b2a711c37107b9311e0fd863308562ffc6c38c5f188e388c186457d819e0dc4187449f93ba1c144ef4303893e18e42be8b6f0f9a3d4c36b83030c8e1f5c7f0820f040e2f042608fa89ea73efc24f857d0dd2299c52e8a630de62dbc3e68a4b06061aec83b86890e82149c507457d893e18e44fd857d0dae0c0c32389e503d61f5c5c889cc8afb127c7a986890afa153c7fb4f53893e27ec2be8a6713660bb452e8a630de61d0c35d900e8afb127c37083030af91f5e84f8cd68afb29743418f531365127e31c90950dae191c0f58555093e08441038cd706c615f224fc639212a1b5c32387d7211241d424f90a1871a335a24fc8b50dae244c35986f11c1a127a83ac6d70f1a0d8c83a509f85621b5c1058c8f09822f0284eca5f148a34d43a05095a1123efa7f9c77d1fe5424604885d918dd422618187d70dae42243448f9d202a1dec5048a7d0a9e28aa844c3030fae1b5c83ed0150ef626b482ac7a314ad1f5e31c86e106061f5c82a86470426082c5e08cd70982323a82ac6e1201f0c0c7df47d78fae1b8418186830c7241f43708647201e1e123ebc6e10fad32261088c890c8d40de35d8aba8c7318e40124f0d8b6a1ab41af496d8bd625b2181c0250606191c59d8785201e155481b8cd7070e01d426085571e1940de1588cd6a01f1a0c3a989130d650c0e18180250c8e07ac59d908e860700943238b3b03d60c0c103878d06c615542bec557206d0c0e01286471676403c2be869b1226415410481e30f0a3d943c687cd06c60e1c18180750a6a13b425d908907321dec7ef8a5f1a5a26b2807c0250c8e07ac59d900f211f05944e6500f9a7a1a042a78fcd9f9a1dec807508986c20b740aa8010a0ab191c59d821505621e3281bc309115140b60128646a057189425286229c9b0cac7264c35801e30d2813c35b06be0b4c1465017941e292c6f18a66a02708846be500d9f2e29527fac55f14310ec61d88e4a9fe7277c3bd89e49fcb268c3d18a289f73022c3984fb5942a149c4fe4fab86fe3f0a28bc229134112062be84810a2e39c400880971cb2405453e88aa9f43268450d8a171c4226ea7cdc2d505a219a27c9c1af14e53d4e4fd890f13c900962aa80249e8b14543994e6b9fca27d26f9ca2d17b6264a67aca09135a271c5c28a1a99e72a947da4c4ba02e276a613c77b04f92f1e4dd81fb13412a765e38a5495231edc63f48a786aa1ada450c4451a951f865bb89968c7b0e9c4fa44a382aa0d8213eca4f138e2fac4d6425d8a221454334423f9f7208ec008419984fa07a2012c025212a10842a48557047e06642278b750d220974785825484bb06642a49095047e) (ReplayFast.packedGroup 6 0x35ea64fc9c91b4a250c45f8c9f138218c43a18d5b165a0a5c6d98e6e993f22fc4a184850bfe327c2a489ba993f18c431787430e822cbc21982970c2f13c4709444d803612ec22685490b5e1e341b1861716ee32fa57cc5af0c2e2de465f46178ef62642226c0250606088c34986170982113484446178606088c34984bb003600947d486171d822be230bc5490f1a0d8c6a5877d2009128616881e7048101ae318840f01fa324a00dc30304461a5434986170976006c4e28f9d15aa0cd403584a50b3a12842c88a191eaa28a42b880ed1fe61aec53d815f0392336c05f8563124e259c3188bf581fa103a035cad514860cd4024854f1eaa28a45fa857101da15bc09b8455034e01aa00dc30304461a5430b83350d26012470a801b0d76329a00dc01b193e185a821c465157d327e3c6837d1f7d006e70a830304461a543498617066a012400d84a509422cb410e8c9f0d763fce3c6908915e9327e37d8c9f0c61006e18182230d26185c00d8e150606088c34a869300921e3435d90429c2b0c0c11186950d26185c25d8f411c2a006e57a801b09820094276844d8a5e113270ac8eb12de2b5470a8ff30b223d347938a2c9fe72b54523833500921e3453d81c9026e03b4649854f1459385656a8a47139224bc475896f0e161c3470a859d0b2228745168d1719261e3435d8a7b0c6218bc0af81fd081e2a6407d8a729c2b0cd4024878d14f6072409b80ed0f2a0c8a56ac33500921f340e785a3205638542ec8f128c2f185c7ce822315aa3fcc1b183030d2a1a4c25d86171e82405402490530d7616bc3188549004207d40fe8fdf208619443a085910066002c04f8b2f0ef628ac2788a45143623d46d0505384462be456ac6171f3a0c0c11186930b463fcc34a86171e82012482986bd15aa1df429a8d4b13bd3fce1118ff30c2e1e347ce86bb0446185c8298f408c2f185c85b90ab218a1aec550903b0606088c34986950092410c25290c2a18b088c8558af8a1871bec0248ad50efa16444e789d918aa2752855d0b70c2e430c35d8aa12155430e18182230d2642dc30b80251d82352c81d86fb15de37b45968b2f0a9e1df44e789d5117a11941d38abf064542de30b830304461a4c5fa90b70faa430c3c250b7a16e430e550903ca16f3b046a5903c8c2f088c30b8ff38faa1e2230bc4bb0606088c34986951fe63e1c3c686bb0c2e42ae81d90538606088c34985a30d2a0124821c6fb0e82146456a46178d76072c0af85a300920544786817b0b7e174c05f80df0f12185c56a89f3138a28648218a291e460c340fe8ec70ac22e5431784d9038d2b5637d8bf515a93fce4e48f870f1a1aec318862f03fa40f40e5815f11d625bc2ff815102f602fc06f8a1d08663b6c2b04f8794f61e327c0cb810faa3e1c83a4c47901a3efa25dc4bb071a0c0c1118695115b0ca47c044bb844622b42a4830304461a5425d8c4707063fca623c78d0d760f2c31881eb1fe63d8400a81571c9112ee181854f04461a5434984bb20ea01c47b886bb097a3034373d0530b7e1ab62aa80711ee20e5418a831b04b603640b888e50b6a1ab40f444bd80e23dc41ca806f02a23d0c5718f0d05a60a242ea85d9179112ee1978f81191e311c64785350092168c25584bb09da1e0c373855519f512ee25d84bd090541d653d80251da73b4c3c64f878b460cbc06e81cb19893b4e5c08c8f0f063b0629a908897ab2f543c64df587062cec5eacfcf01ba29ea456c7d517022d5c7df4883810237ac6fa4235846a3b0243cc8830b751e2e0a88f608dcf14d430f42238dd2088a29cc7cb0f1e10240e48b1a8537085c0f28ed284470a6c1818a550afa088c1b18539139a2fac4d985490d1e283c47989770e6e28847df869f212a292c3c585b7216d14e611185391f7d088e2be829b060629742a48d4b0dce15542ab88d91ed60e0c4fd82231a7a292a402cb871532319c43c81af20e91e2e51089e513f627341b290aa8afb1e243ab878c8447295451082230afa1a3c50784310a9e1e2a2bec9cd14aa26cc7c381fb1d35088e5318a550d862734397893711e625dc39b8ab31af6283c34789b31f0e07ec79a842b17aa15f45c38a99115a21945498879100a17141114bd58e0e193c27d8bd4a15727345598309141e07ec34789b28eb31d648558b1aa17f0b4c1ad50bd802638ea85cc01501cd0f96194820d04cd0a6e1f283031f2e0f9414d8fbea1472e3c021429b85360f942a4868f0e6e1d6c69e877b15de25ac5228a1b15a22dfc14f90a30b7216dc6a650a38eb61dec5598a1a989f1fbc859475b8ef6282229cc6d1004a3dc45c0875b21110f96851829b06060f9481f86d1004a1d84038807321121d5479d43e58d1e0f94503903b11c6259c34f87370a72290c85e853d8a9228621f2c5490d3e1a3c121873707ca1df446190b887cb14e4853903507ca153c82c43e58a7238f4577869f0e6e345c85b83e50f360e6429e87531eb914f67a18c8d00e23cea1f2c6f10e161c341f28071189d0f963688b3b0e6e3d0c35884c30a7a0f9485f50b795662dfc56885b9216d42fe4dc89e71886358c54c884914e60bc45ce45398da21f2429c8d4b0f1d42f62188b7f15a234fc85e50a386060a6c85f90a2a1830d941ed50bf8a92153c85f90951ea942fe34f868f0e6e2bbc84a90bb21521e4c71e8a7d1422)))) (q (q (ReplayFast.packedGroup 6 0x271448289bb137a088c319505393b6230c4a389d913a626d44e787811a2e310c6b187e8a087297c4d68d3713e933ce2ab850f1f9216d41058cf2a04333cc68085b50a1e1cc280dc091011e1cc27ecc0911fb1406641281ba99531c946544ff38d52052c2da4dcd8b563732742ce851335357e1078d5e816302c45394fdd88ce410a7c0c195033e04da058c0b10d9218c414b87429b0310ac6c08309068e307a7a8c2f707fd3cd603881589e1b243c52d444d889a006c760c6e1179505be0c8816f20313a1e48789989c5f062c2e841ed972234ec6b48d6503da35f2716cfc11c2b1acc05086469b373ff46b5c6d1179504fe418813e889b1ba42264ca792ce42a44a74c9f81fe2a6a59fc56d0ca92b5e00880131145242e82f8eda889b006c6a2844c915b1b14485457d967e281225ec9f11482289c28d898c894b22b4515444d8036129422685d70e99113600d844d193e12143478ad70b7e179c2a487370afa328481a89db118624244ee89df139e27644ea89d3097a266c4da901b1dbe1b0c56d86c51e6a30c42ae88049943416c3bf89c713ea34444d64c9f889a153c56b85bf15f32be47d34b3f949a2dec513457d979638b42be4af98efe408256bc01b094a1d3256aca4d140a29f451348b99432284453e89fc8e9b1e943a68bca915b27d4522851b13211136368844c8d970cd4203453d87862a9c04544bd8d96276a252c7b1003511365e5801a86070f042f687aa844710ac56b413d878a3e34009800f1205006e111801b0606297434a8243089a292c09e83d1094a12f45338a630de6295435e893711e625dc60888791f5a1d0c54a842b052e0bbc0ed884710922a4c4178d511af607fa252c13d07a2006c2268a4b0606295452e822314ce24dc47989770d2a090c34f853d139a129435d8a7b02be12f4404c63103fa18bc02b843315320184424880910f20bbc3a58deb028603e475048798dfe194415d8742894b152400d853d139a28842528997019a21e2252c53d027a0c0c11186930d2a31d419a8049004a3ea43c6807121120fec2528f5090f32e5c7ee484f861a18b42b146178dfe1ce46b58a728a7b04f400d830314aa088c34a838d115904f600d844d14960c0c52a8a5d0446299c49b89770d26121434a824313f61f5429e8a630d7a1bcc09e89cd107618c43a0842103ea07f428c85250a3e1d0c60382e508aa103430b8a21086a151c42d8a310dcf2e546334617926e23cc4bb8485048636846e48997009212ac2c88b95146104f65338a630de6295435e893711e625dc1828549144230447d686c30e861d046038a9508560b94175851f03b607fc416883310ca2a4c63387ff027a11a229ec9fb14aa24dc4bb8b81139a1e1435d8a7b00d618c4317815f13ca0d947ee84bb097b152451044bb818e103a226c3030036295452e822314ce24dc47989770d261a542ff844d15aa1f3459a89970a9e27345188549144203345bc88b90c9212ec53186bd0de6301c54a805d0e8605b415d8e2f07a912ee2ff84bb0d7629ec0af805c889b17fc181801b14aa29741118a67126e25dc349848513f6113453186bd0de620ec3a084d30e86301c172840d09e214a443b886518ce2e54234444d803627ec1818a55044624dc47989770d261a7c22686bb14f6057c25e89cd0c6207f431785491442015c21980c700c20c2c1b28808897b0c0c11186930036113453d86bb14aa1a547c084bd0c6207ac2a786e6889b27ec01285491d8228847b889cd0a7a265c22680cd13ca0d947ee453d94ce27ec0128ec11ee227342a48a210bfe295449b88f312ee044c22689e506ca35946218fdd018e015c3638a99104a2e645c680c9830206ea00dc303003603247cb43d385320a5c18440c980360c0c11186930192293452886fb07a61b7484f879b0efa0e647a189da87a70c0c1118693003603243be8f6513b503267cb80c913860f4c4f887cd097601ac81f44bb8f9a00947608e8687a7293452886fb0efa276c22686bb14f62a84035874302a23c342df86190f3605ec1e98ca0889b00947608d4e819341d425e903e80d72a843c440578c62103c317401b80ae3e7402b8223089a12ec00d89c5131e296403586bb14863e0c29e8a4314f62964471892712ce0334324877d13ba2a840a88f0d0b7e3c8c59f8b7717de0a746cd406b94f6057c4e288e3124e259c35d85ff0a7a0176318862f03fa21e202bc30304461a5434984850976006c22686bb0486327c80a85af1e82185c2ad806b00ae1dec02e89910c5e2cbc0d980c9081a047c21a80470feb1fd44314617a02a090c035805715f216e465f40578c2e016c028805700ba18bc3a18741214e2cbc59682bb09e214a4206887710fa2194633884f08d20bbc1d28c1e993f0c0c11186950d26121425d844d0d76090c53d815f193e329c035c6fb0c2e2bbc318862f1bda1d0470590a7165e07f428f8061081a218c436843500d611a2653cca704460c0c3498695048612ec00d844d0d7629ec0af8c9f0c5e152435d89930c6207f449788eb12de29ec0af8a1d207a10cc207834515421ffc717878910aa1f541e88372994f088c18186930d2a090c25d844d0d7629ec0af8c9f090a17fc65386178df62bbc318862f1bda1d0459781fd09a6185a653c5ff12de23ac49786310c5e15240fe8a1d10f310cc207806110f2) (q (ReplayFast.packedGroup 6 0x3ec62188a0a9ea740f45334e8785ae0902742ca510df6295271dc091207136865108b79132d36063d487a51fb222c2679d0150de6298a244c9d5133612244e84ca980223f2a61fc6470426082c5e084c31f7a1cd470a4ad78862283a47fc00f15ad22a681d8a5c91071df44e8483583c600ea416c8ff13bd1c165048705141d18ee4f48587921e2682181d01b06050e7652d86f314fa28ba15cc77f13c50a3e2b08277819e12ea104c83503fd04fe07e8322815f113400d80af044604fc13b901b073a0824679820b1a021cc2104c01b089a02bc111813f0c7209dc1ce82090de2153c2aa8ffb115201c45d985b5027605cc3c686bb0c76340414781e9043a0ae46548c6517922f7c4f98a9513e90ae6315844d04861a2415c42098dda082432342778a9e152400d844d015e088c09f8ffb0c721e943d68277105a1a6c4418b050c761bac3c18587063616d463780dd1262142c6e648838aaa191c1058fda905b1e943d68ffb04223f6432386eb0f06161c637427780361eb41cc844d015e088c09f8ffb0c7209dc41686bb11062f243bf8c3e9abf2f7c4db488393ba27844ef86f3195120b63c6864706c607ac4168c6517920c2444142778036113405782230a9e1eb41cc813f1ff618e431582430d1209dc454813b00e23f646374ca993c2266c5ef89ce993f271c5c889f4987f297c4e38de113e92f263bf89ac9767143c26445878f1a2c1431d858695cf29644fb890f135d23fe83f89f491532c143c6864705620e5a441cd2d136d20b64f0899b1a5a273a2c3c1710635109e5158ab513210ae673586af073609de3578fb11cd60d945c890c11a0e0d3c3bf81dd0572080413b883f1059088e3d98ec32036155c3c487a9154a109c458413f889a1a54057801b027e1ed45ae87a50f52406c458850f02b104fe2ab854f0a921554111901b027e0e741029020884f143c2da439d8aae15547e48fb8827f2c241ce877f027d0e764ed89df136a3f443978426827f293c52b896b1256239c4e38a1b13ea28ac457813f1ad22b6c0ec839d18863682111c5490a9e090c3d6839904460c142c389db13c2277c4e786ad1076341c213422396ce088c441834c8447276c48489dd128e274c4ea82231fa1220e3bf813f949e297c52b896b1256239c5228a1b13ea28ac09f8b911de62b6c1728d691ea51ab64ed8c1113c1161e3bf8a4f14be295c4b588e7148a286c4fa85870736417c68b8321045e418a349ca290de628b22c3c023149e295c4b5892b143627d4515842b1765109e01189db121227744f0894713b2274c4ef89d50d7a10ac3798be510f22a5456d8da1157e17142b843a18aba0c2a1c9ca19122a254c60f8a10869b1dfc4e3416f9386250461f89c8827f271c86089f4815f1134057869500363fec36b86390c8e07ac3eb89130d661bc409f816f13e61e8c4ce416f97223a1c4e2413f93ba27844cd89cf05da3a12057c01b015e18e436b8d5f1ff6191c73081eb0422081c2ab88ff113e2e4445440af889a006c34980af0f6640ac76187250e4e05bc2da80d38d522372057c01b1012006c09f87270e4a1bc422686930d3e15542a4854f0aae02bc069834d02fa02240ec82050d5a29ec7b080251ee20d8c1c982ad098242242da86b70a32129c09d82730146099c814832f1b620d3c82690611bda1d2483482bd073627c44f9890d13d62b6c6d0434d80222f243c68f71072a0586260815881a71bc43c889dd128e2ed44ea817d0b0e2002057c01b027e1c9439385490a9e155c2aa86f1089a090c34f8ae7015e0224069878d1fe629ea069c1d902fa1bc434f836316ce034c4fb89f113e624344a589e913de26dc4f58651188608c46b28adb1105034e213834d01a605841ee40af96ce36fc00880871c76211c1d088890032228c4818d631ab63bcc0578b8c95cf1e4482943a19b7e211c1d0442796ce109c4e28943137a1944327839b1fba0c8a213c39b084d04fe00d813f10131ed463a413f8036152422685550aae1e943d6813f054e29ec47282050d590a9e7b8828b89821ac209fc2430732153c34f879120a604fc35d8a7b0f06202209fc7910d3e414c5b383990f1a1acc7e0828b06c62c5c13982a7170605f41a7807503b2057c06989f113e624344a589e913de26dc4f58c4306422b6c1188da081a72d9c82d853707b6341c06989c3138a272448289c1137626f40ff82e51a2e2b6c09f40d39a0e14dc18580ad028a207c410881310621fa4100891b01a6249c50c84bb1fe9246e26c90b09013057c34f879116ce246c4fb89f113e624344a589e913de20244db491b96ce057c2ab85550a6e246c4e189c1137622a43188d1703b2341c3fd883115cd246e1b283dd0616069c05f817b027616cc48d834e85171e343598ca91b820a9c1454ae7938607fc31848478736021a1d0cb67084e27c44f9890d129627a44f789eb010e0e84621832315b60adc6a88d80884f0d94860884705720d3a1d0c9f113e624344a58ae713d1034e85380d3084e1f8c117832081a7285c50a83a101a5211e5b3853720b6341c42389c3138a24144e089bb137a345c56d8ebd193e0c8a6c0c0ff14e5211e683853721820d941ee830b069e058c0ee8277108a210c41f87ff1062211c10082f10d8e18bc2198429143224545d98a1095cf27ac5738adb1b01416e29b8b911386) (ReplayFast.packedGroup 6 0x20c16986b91f8213940a04eff864603fc07e8f3e92eb18dc4ba4d878a6e361a446cc7111190e4e46783929837162460d4349803a0d2276ac0171e3914f6393853c87cb0bdc1f24cf38c9633ca0a7c151029d0ec61a283b089f3175c76144d189a213e25e7c4d11da906460c88efe882f105c5e751018efe29843be880914d143fe54c8b8714e608b454950fd8b8a3b4287dc335111543e67058436a1eb0a5c14f8ba50c0a1d2a6b3cd7f100e07cc3ef439f873e359a879cb9103d635a41b2830b019e031c48c895711a643843fc8a27126631da3fccc4300ae07d43638d7d170e1bf43fc8a929b03026c04e83e092671b5c3214891912206c42818a1f1492272c4fc8d811bb224ca658c5c5035e182a116c6ff045a1942499c69f06ca12ec36b8cb10c8512ee5328365143e28bc52d8973126623bc52984bb018e0c2a877c8791afd438637f800b0ca112ee1b2830b061207f40fa84bb21a21b1c02b50d1970e21bc54984651ea541e637e8a729ea7104c2b785c10971365e7798d7c9183031c68b8c4303ea12ec46048918a061cdc4488d6b0da2365c4ee89d313b227544e789b513ca170c649856f1dbe119c3868909128e230c34f8a7f083e276a53fca7f1886000407d8d7c8e1b0ea4386879a9b2f22446b586d10e6e140c7ff903b1ea6365a81dc77d13f53d4e6d3869f06ca2e44572830b1aca07ac06386430efa24dc4bb8a7f14a9224644888c3128e27744e9890913b227544e789df136a1dec4f287b11ac62e5479a8c6d13b53cd668b8c4315b62e1c63387098e1242d2448cc5b1122411c1a683650616358c0638c7715ca1cdc70b877f1f7e25ac53f8ec1149d36060d88ffc98b71dfc50d4a7f9a2e11066218d4d00ad06c628190791b0211042a781b088832d443e28f350f121e1458b8a7b02e605dc3b885b50c4a1684261853e836341e46c081b114fe316c2818ff31ea640ec220903e9fe71b5c32090d10c85316e2818ff321de316a7f9ca7f036241e42818c5b21e63fca62dca7f0362316a53fc1b11b0241e42818a7f21ee43842818a7f21ea43be19990eea1ef1b5c3eb8642a1eb06c44cb8d8114622d44873c9fb17831fdc4f24a7f836236045a885031fc2439c8798a7f0dae2f0253fc1b120f2140c6c08b511fc2439c8798a7f14b943ce19d90eea1e3155456550ef8b4e1dda876ca2d13263d345ed50eb942227a43fb8984a1d313943774c5b8efa316a873ca2121c62792870ca2121c2299a872c9ef13ea2ff44f350e3932e273486a89fa9b4336844e650e194aa28c452e8a4b21bf427c5074e259c4a295283ccf5f1b01414e3e18c6c9b0306c47df4c5b93b227544f28b4712fd06c63d78a870f520b6c0d88b5120a518ee48789a28aef41e44de43e7942a27a44dd8d89130906c628187af03621dcc3d48c5b1b0106c654387af0f520b6c37483c707ce06540d88bca87cf1ba47188d6b0aee140c3d787710ee61ea41cc8c6d07ce0cec2d3863b194225964ed89b513362f8c21889d08c7718ec50c43e787ce2594823c77f13e925961918965208e362455a8a2499ab335450850dd992a0844138826d05e6090286dc4e50c8132561058c94a1b3136476d50d79fe2376a86ac36516ed434e3be8a30978319043218ff1041e081c5e050d19fe2433e82080a10d6d433619d8772a1973f643d650c98736260248bc33b122d431e3dc8770a18b02d40b880e6a1870cec3bb50ab93f6392c4cb8d891399310652589a71882291231dc63b13a52ece525874d8ef62912281c549015f02bc281874d0cfe1ebc5b987890f522a1c3c285550dae2c145d988b102e63e9283cc9d5144a27ac6c48986a0eb27743acc77f14ad1d360578503150e1ebc3d482db0e9a1d646c09053878e066c3d78a870f0a1aa42da4ae795ce278281cca27137a268c7108a2a9abf270c35e89c6987f357c4cc47598e9a140c05787af0f522a1c63a88b10a1e1d623a6c0af0a061ebc3a647598f5e1ea43c283cb20a5140e0578759187e1f143c48b730f0a1b5c582817302ee31bc2da85030c4930fe05787590a9e122633f86870d0a30fc7a990791fc21bec7068488987f19fc31c8fbf0dae30fa815c78916e6323a45cc0dd16091d66057903911721f143c487850eb20ad48388b17072e1bbc0b981770b6a1894261902b0a7d41c63c48b5d15ea2b14274907102b13fce706899b20f220dc7a948b98a9e22e2712c9cd136623144cb48b9815e22e4348868d115229fe8558f52917340e405788b90d1629fc83c8fbf16a23fca53fd07514b122e671288a888831bec45c8a7f110610c429384411fd942de3e38c751f7d42c653e8a24a0f338344ee5075815e38943458f529c4b02bc34b87c320ea38943ac8784a0eb40e47f08e0d13aa274483c89d8a07302bc79a907520721a442a788a9153b42c454e5039a07222a283fc77d14b941d683a80ae9e6b1f143c48785191e139427490711e692a7683f8a9ca16341d45c087c521573f4c83fd07f1462283c5108a4b213f117c4a4507f8df61df44ea8a7d13a141d671889e11c623f2a831d0891ee1416e37d89e714fa27aa829cfbb02b140e60578e311ea63fcc814c7c71669408615983149feb28ac6498a449fe73f444f2883713353f6e5258837134d3f467e8883721093f463be89b29f971df45334e318f8638c27dcc00f1145))) (q (ReplayFast.packedGroup 6 0x2e047df41a18362175c6d340af8342278c7f780af0342101c4f140af8342278c0578fee838b1b5c3eb902d21ed02be0d089f9038a272c78180af14ca278c52d82ad0a0618e448789b10d12283467e839d14c21b5c83142ad93c643dc7fe416184e209b41658240815f06840e289cb143e278c7818a49145e294c3bf8a61055a16fc05789f913c6058478689b082c327e44f18161065e1fdc4ca416194ca27e44f18a5b069a1fdc4ca80dd14f60584024909f14190ab60d08a2f038a272c4f18f030efe29845c089f917b6265478689b1055a17ac2f68c2d0f3a0c6406b80dd14f6408c2aa88f886330cbc18c82051f790ab65ed8995065e296c0578bdb132a2dec506834d0092037453d81618f1a0c4c0b08271011e0ab20b0c39502c2323a1a6c319040a44120d0c1c5069a0682244cbdb13190d3681489b51b4e06c44da85eb0bda1eec4b48dbf0f4e1c9c1a641a1838a06844ee907f13ba27143d78b810eb106860e281a1136a273c0d885bf1c6227844808e3113c206c42df848913361ebc5c08e8d13bd12264ea8b7b13a209ee3d787e08343071429f90d30342071413d853f1fa23f2a0d0c1c504f614fc6d381a1066206c42fb8489042232541208269055a0c520d0c1c5036209ec29f8da71f962a740d0877d21ce265a29fc27b036216fc3d7853f137a28945168b81205628ac51386f3173627fc3d189a30fc30cc4669453f8a7e2e0481587e116b2411c5ed890f12f51f8619887730d223d7a3e8c5710d172afc54a453f936e243c4cc8bdb12fa2abc5bd89b884f709ec7188da684f71edc7188f5d069907160e2817713c609ec2eb8fee84f705dc4f1910104f5101e3da877f18ea298213dc177145e278c52d897311de07142df89f91fde17ac2f68c2d056e101c3bf8a610e4e1b5c811827b1cc223e4054839b093d12ee8168932893f2e54190856f045e0f52203c177143e29244f189f9038a3fbc6cd85bf1dbe1dfc25d43f38f8a34ba0e9ca550dae298a0bbc1c503a6175c45481c503a6175c2df853f13aa27940bb87d116a23004755849f15ea29f427483f313a105de18287c50f0a1e2415a839702ee101c35d87c513ca1684345862913c214646f2453f838a074c2eb85d5216e14fa1f9c5a10c520fcc3ba453f8f8a1e143c482b506c60c1458b839702ee22cc7ff8b5d0a7e18a42d2877d0fc12d763e285a10efa3efc4fd86d714aa34444d98a838d221dc2459c7c50f0a22463688fbe8d17168472b40a18dae24cc05086b286731d8c541875c83a707140e989dd20fe17ac2f6809706721eec1df87a70e4e41d21f3c77f13b90ce64ee907f145217b42f5809713ba27cc1b28a1914860ce43d78a5907ce1dfc6978a5687cf27744f990d5131e1ebc04b8305149a1dfc52b87270f4e0e6c03382cd1f660cec5578a070a4e10c431981eb20e10ce62bb8399156a263c8298891149a2fac4d541d3838a0f9c85b85ed0bd616fc34589d5176a074c19c8c450b4e101e5bd89d083a71eec182840716ba074a345c5eb0bda1eec2df868b116639641df87a70e4e31da459c339188a169c5a88f5e905b0efc459468b8f7617b42f585bf060a2d7468284070d163962203d0090f760efc3d382cf080e101419b838f04363402345cbdb1dc918ee0078013105915de3db871d0f4d0f9e0e285bf0d160f9c4f089cf0aee18ec480cc5313c918ee4f085bf0f2217ac2f687af176a0adc4ea894712122dec4e88aaf13361e8c2b886f30dfa161e07f8e528aef16fc7f343e7838a0f9c2df83050aee38342c381a121a61df45bd8a0e8343169c02486910a0e17ec0d0819719b9161e182877d21c515de0e2868b07ce16fc2f585ed0aee240451689eb0f5e43242c3863aa193289c3d78e59144a243c4d1833b155e27fc29384310c6607ac5cd8a2b0e4e1e9c03382cd20e3099c82cc03f09212e6e3798bfc9203240404387af173535b65bd89e697372dec4f38aaf133a1dfc11489f50e4e2e6a480cd6d12013fe636b8e2c9adb1ebc6b6858716f6243c4cf4fc1801e004c00888aa92031ebc7fc890f134e3b7c1cd890f027e24fc45d890113521dfc7e04ff9955e3fe45bd8a02a03b3cc43174ff99ebe1a7c2be839b027e3b7c5bd88cb129e24447e0cd1706ca0c2c184827703ea07f48684f5f96f61dfc5044c9d96f6282a2bbc1c50b7e0c1464e89eb073615da64ecae517b624ec864856f18a3119c2328efe87cf0f9c7ff4587867632721f3c5bf07ce1ebc2c39058905b0044481458793d22abc2c3468b838a20b44ea89d320a631444ed85eb0bda2ed41248399156a25fc345889113a210c47fc46cf8d9e3f02416c82d18a33d7c7df482d838a314444887b71eba1dfc4164c518b7e31426dcc36516ee34444bd4c518f6e3d746dc4c359a222682448c7c30d1a4332345c68b0b4e31421f3c305209a0f9a15cc4e90a81083e17b820f21f507160e288910f9a41c43c241c5912206c44f189f906ca28bc50f8a5b0572298480e8a6909f21ecc37887270e4a29f461a8a0d038a2ddc4ca41c58b46071431151058aaa155c47c474789fe13cc3a348918362278c8808890a207345c79f8dd79bae2a6279fc6c91cd1305e37f90b4912306c44f1830511210d2604d834887170e2c60b4cf38e6e33ca5b9c7cd1d562dcc57a4f1d8e3e1ee43d285d70bc21e9c0d180670cd2) (q (ReplayFast.packedGroup 6 0x272c3789053202a1b5c35884c11a9d272e5218c5514b9091e1ed83df06c6181c5a9878c83a71d9c057822703a6091a488c36f1bd5074e3789053069a074c53390150dae24420e9c34d0de218ac37986fb19e6074c488c9110d621acc7f8828105122aaa123c2270ece02bc12389ef069a27ec3bd85c313ea35b4488c6d71395091e123891092f70b0414642478ece02bc113834d14fa091c1138767015e25ec62a89b3141e2f7c35d89cb8d0a26c684d8640848f089c3b380af069a091a4cac3a305ca0f7a123c24718aa27324bdd053122f299c7a68c250f35091e53e82468feb149c4bd42478ece02bc11382470fea0d3462a8917141d25ee74f87488feb0d344bd8b79171e16dc0db80cd048618ac47e87f5023d25ee62a899692231d9c13c80ae8feb011c3fa8436823b394408e48fd88ca193a478c5ed0ccf0f143d44247844e1d9c0578a19048e23c44f48a1518aa199a478c6fb0ccf0d3451044b783c609021a6c7af1a91091e8298a1c844f0d3412382271286241445f89c5137a26ec4e089b7138627244e68da50b863b7c1ce4227869a091c1138a55149a27c47b18e8517f1089e25b834d048e199c4f989eb13f627bc463890d129627dc6ba85c311e22674771879b17fe1b246ec85c30ade119c54c88fd044e29ca47ec189192523c633389eb13e60d344fb89ef048e27ec2e1905b0eb2412a446c5b90366182a333c4b7069a091c44688d312ae24645148a25146228b437d86670a4e2e8436386c911df1d2417283d70b92171c5398e7b1d3d0f5e1eb860e8ccf0d344468a2d1452091c51886fb096e199c3d189a2916f3dac45b4667944a28c44ff88ef145a28a437d88f1036a16e41b886110eb2261c33388fc91e3289451885c70b9228b451486fb1ab624644ab88d31d3e1d243a186050d9237ac1d483de91df28b45148c53146122de2ab8906911b12dc123888d116e290c47789ab03f629742e18edf124e238c77188f10e061c0431886c90e72071c480c1af0c1d23c617685c311ea1e6c3a48bdf07521b246f548ef948629742e18edf11de149c771860f035e0f5c3818701038e0bac3648b7c87af1e6c1eb874891df290c503875911e2263a45bc767015e09e444684b7048e1d9c0578e17116e2c2c47785c30df63b7c81a839c91f3386c49f48ef9c2e0d144798977136623bc34f88f90b82171448086ff1ca524061768bff0e921aec3028e7291f3385c76f88f90dfe1bf45ff8e111e7e1ce454c8f930c1d23e676f8bff1ab61b242c248b7896e223470b8247116e437c2e186fb1dbe2dec81a88cb073922de25b888d1c2e091c3b3875911f2170c37d8edf206a0e745708ed7116d23f63a0860116f123e64cb88f181ee3b5a477ce1719e637b447785c30ef63b7c473839c91df33cc6f68d5b1c2e23cc53186bd11f1223625b8247069a22344d78a471e9a3b7c4b788eb14ce1dec6128bff1a16353426b84dd11c122361a68247096e291c7a68edf1f320d341238f4d14b2299c386892f11d6291c2428c250f361c2c3ac8993036e33bc6e3836f111912de1a682471422286450a84b714411f760da8efa896f287437d85c317f227a21f1c3a71dfd091e1a68767015e1ebc3c286bb00d6091c5278a4d144e27c452886f319ee28141f18bdf13510f8e3d78aaf00562632123c767015e1ebc3c2806b0d760d341a28247128227144de89bb138226dc84189c5128229f44dc89c9117e24144e38aaf12fa05bc6ad874105d60b9428f83e30b72361c1d28dea87c732c46f580cb81961582123c767015e1ebc3c2806b0d760d3412389eb13ee27d41f18e2113390f8e4f989f713ea1bcc53e89e70f5e2abc0158980848f09e43ee87af07c6234c48c8a29145a28ac5cd869313fe40e45578987036e1d0c3a082eb05ca2de42dc87891bd60d8c12343e38fba1ebc1a2890107c6295c25b89ab05da2c4460144b7896e2e2c50344b78f5e2abc4c7802b80562f6a1f1c7af12220f8c47788f10a3e149404f86070c0216e43c483631e961bcc71087430ade22ec17584b691df23c470b8cb111de0dbc1b888fd1d5e37aa47ec02317c622ea478cc4d0e821bcc4d648ef98060bac17282ed117623bc4d643e39c2e1ebc47e85b70b721e241b183e3119623c24b4c2e50e8524464b48b7a91e316e42db894f14121bcc3a1874105d6147c30088f087c7090c2428aaf18060bac1728d8107c603340db8b251e6d0f8e45b83e3132923f684f8cb111fa2abc465891112f6282247eccb111f926564c888ef8de623bc3a048fd96162de44c888fd12f71bcc3a1874105d60b9447749018f5e29644bd890117fe26ba4bdcc9d141625a62df8a7d0de22a1a480caaf132637cc015cab50b7e00aa3eec7af1432233c48a8a1513d2287450d86f31f421d0c3a082eb05ca3ed4557898519aa1e241b18cef074a1f746f548f98e861d0417582e50a3e23bc2e28edf11e315bc25bc7ff00c211944228875096e1a9c0ef865091df37646f5453d8a7a055c47848b387863e341e280131f7122a61e183c5010d1d662d38691218514f639382870a7a131435c453f8c9e101c23386e710b504f61e1813c880f29f43278d5b08ca10d21cec56f08ce3b8c38688f518ce2efc5c3434d8ece02bc18cc7c3192d0b2e7798b86855b09dc18441a183420ab44da41a183420ab60d885d70f8a) (ReplayFast.packedGroup 6 0x3aa1aac461152504e62618721154503ae42f81391f4603aa0ebc5550aae00ea0d8c76500ce2a2433040eb82720e640bb85570362005c2a781d7082a0d5433d866d0cf2013c23e90570cd205540cf819503ce0d7c1b183870706352c07585b5158a1da40988c2719dd0d5609c81770362075c20a83550cc1105616d873286ab04e41cc8b6083af1d3c144878d06be054453d41b18aae15547de844b01122d441e64139863204e2086c10d03ae069201dc03b007a199209cc85f027106865228a5f1c22293a09cc54f034205dc0498091027219e404285090e42144c10e8473082a155c2aa808d153e305422884eb167631543bd863d064104e62aa81770342287c2ab8415011a113c2d985050a162aac2da8139070638d46d3413981220f2c0ea8ce50cb619ec32e804f06aa1e243b4876b027206c232dc513046e33441b18c27139a26cc5f58a548b67155c0d0808d082a05dc54f8d05034202442ab8177143e02340888da1153e013c20a8b850cb6143c2da815119ca07541aa85b30f110d561c283551d612e160d0855702ee287c0468a9f082a19a46688363184e288450789cd13662e1452a4da182ee155c0d0808d153e105450f851319a20d8c1c18c2718ab299c4e68a631366388452a4a1f8aae1c842aa8aa701190b66332865f05b21cca2d9c769026206c2167c6f51435086e7ef89fa8343068420a81770aae229c16786790aaa112c251873319aa34041ac83851e1e086a251c6610476079c2518c3a859f05dc4538557034210542a1855508fa113c22582030e6635b466a8d010b662aac7878a1e840719a482b81e7094506c65718cf50ef638920d0c177034219ec2ab88a70aaa112c11b86610de21ccc0478d6d19aa0b3c84b815106b2080c0d8807506c613348768e571ca239047188da118aa26f45bc89869caf27ac4f789fb168e2602718ce311ca3284450a8c55144138c67188e41949628947a3898a9c6338c4518902f130d38c62dc8c5511e624dc4bb90510b8a17043018e9f07c1229e7a186dd09821e3445385b4834306840bb4e11929228220d0c5570aaa06823b2c6650eca197a0d0c67b08fa2a7c0d044158a9e1052567c47d1c222b2a20ac1770cda105404880930a262b3c2398d550a1238c460a84451f92352c6684e31846e3f22666c50f0a16197a567c5570aaa20d487845138cc2144c332443f9daa3f2220ac1770cda105421f866d136337d40a88b05136110fe36b8cd71142190220ac1770cda2b3c20a8227199910562ab8df502a22c143218641087e1054708c8350cc937d62da8c6f09c6436a666c6d71266435c3204acf82ee19b476a85570aaa068623e803b0cc905de0bb80af0bae06823f3c333159d06c6348833b0fcd05de05781770ba6068664e81b082ef02bc3b38177015e33340d04df3832a189a0d0c0af1a7a02bc0d087c516ad34161c18da6834306840578df31a0a02bc0d087c50f0a120455786bb20fa29544e68bff136537ce2d087c50f120e1c6a585351c8137a659c808a9bcb32047e441a1815e1d9c0d0817699eb33d452741a1834234f40574da786b60d640a881570af23f0a6b6ccd506c133be6778a3099ab155c141855501150686057876719aa05de0bb81a099ab02bc6668cd50b7e35b45248f909b37169474586970ee135b60578d2b8f8a1202682ccdd015d33be55a899699bb1f146a44cd5993a02ba669c6450566190264ec7c50f121e1458183871a9613a456286250c3e421c2d281d0991b239c495896b153531de46f892312c62a6a616c24104dd300e85f835e8e0b281c38287a3133d23164c0899d13e223144db4c01843a07ac1354541896212bc273854097c70c8c695902497a70cec6f44bbfa15627925aeca41148e280c5c58a4496b300948314b538efa273a592c9d10fe6266a571cfa114392b8635e8bde95571e342768d4a953b27dc87289f094cb357c4e44a5b94ba29545258a67141e2e6c5314a49a02a28be5fc8fde887f19043c6843f1a9502be2a780ae943f0acc10d49f98b1e2a0a240c06b0f090a6e678857883a71eec58140af83a61d9c42f80ae83a71d9c05781d313f2120451889cb03a61d9c0578e31044e287c1138e31053512060e98e310ece02bc0e9848113f30e0c5e94481890228bc3b380af03a60e0c71a907713f212040e98767015e0e0c71a8a5b145e005459d83cb1f86079478783990b86294a240c5570ece02bc0e98383145e27e42408a4902a23f0c10b82b31675296e5218fdb148d294e80a879a9493409c1af807300de15e47d544818ece02bc1c183311eea0c5c106837f204e2cec27290c509d21d9c05781550aaa3ef42d88759090128be0e98e3103a628bc3d78b80945f27e43b380af03a628bc14dc289002a0e0c7878e3506be054453d8fc320160a6a517c767015e074c50fc383145e2f1418a8333143d28be51782170566402c6464a2f87060cc418b8df5143f431458685551f7a3f8c1e649f98ece02bc4fc81d28dc71b8c648437f86fe01d40a8902691b3155c46c4a0d86fe0e0418b821301ba01d24fcc34d044e22de1c18b3b160a1bac376815115c62c347248283079a068c0488c6e844f1b5c59d41d38ece02bc113834d03a628c41138767015e22dc4e5c77b145522de36b8cd70aaa22dc6a541d3844e1d9c05781d3069a27cc3b380af14ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119407f80fd21fe0f5436481f30c6116c649385b11ad9249e7ed85490b7e07b418282090ae215bc5859035124e3f2c52649279fb615242df81ed060a08242b88b0b206a20ec21585b10efe1a2e4ee8adb0d15082650a8a1b13d2287450c8a170d7a304441d86f3152a101c5ef87431b66218c17582088afb40d4735857d124e3e9c577856f0ae22b6c7ca84650d153f6e39585e70b7e3f6c67f8a2a9fb716c42f38fdb1a753f763bf89ce9fb716fc3958cff8ade115467f8fbc9ce7149c22d8b7d1c8339cc3074d799c822762658c77f13b1216e23284671c8a08bc5ca885b07aa43e46bc41ed8bce07b42df8cb1148e28b452f89f7139229642b785710bce28b423284670a9223ac497896f143a0adc2df8abf03e21a9432841f188ce3b7c5ca80fd07aa29cc0f081f11aa22a647e8cebf0c1132c62f385b119623ca669d8a2a996316c40f6854915f216fc585856f1c2e40d465889f514ae277c6a1c46708ca2e7a658c5bf18b715c45facfcb07cd2be662d89d2920b119c76c42cb901620040408cb1031216dc16548c19f9627ca373c2b70b0a41241aa90350dce286c473892b148a28ac4fa8a4f14ae277c64f8dd906ca230418546e7a06a2be46308c1110761b9c48c89d513d609dc6a146e79c2e15c45848dd917e9161681a82b702de287449788eb148e28b452f89f71392294452c8dd91a2e2b6c39786e7170d05be81a85851376271c48288bf138225046af89b7138a270c4de816f0ca2356c47e864f1dbe119c2b882eb1d3e36cc5c380fb152516161a290350f223ca450d88e7148a293c6ec8f3f1a2e1612794d03515f23e6446f8a271e5229327e5cfdd15293e6635e883b0e5e1b0c31b842b09ee28a4512869313d6301c5d38edf0a3e2e1c432846889ef30440fa86bd0c6e1b0c397883b068a385c2b7857104ee09e46ec840f170e03ec41f886f1afe09d437b84f695f3245450a8a1113d2285c50c883b0de614fa0f6c5b10e562be42a485e703da2bdc11d8fbc83db07b48244d6d8efe27820f6c5bf206a1cac6b68f9903da0d564e3877f136907b615b81ed11ce24ac51589f5149e277c64f8dd90ade0d940fa81fd1a2e2e1c54c8d69061629cc063835483db0adc0f6867d0472198c22a856f1a771dfc4ea41ed9f72237c49189db13e226a476f8d691a7607b46f586f71a6d3ee6608877f12a13bbe33e8eee9f6707ec618855d0c653e665128d050cfa08e42b784550cc535b63958a1b1376285c7108ed7134134165228a41138238844d34af98bce16fc2d88d6d15f132168088b5d206a182469a8f93190a34147cc4c85941632144bd4d058d7a34127cccfab17da3e644dc4fab94163e865bf8a509f333414690828f0c613e4e7da8a1c9adb17ac2f385ed143e3ef227bc6a709ee18ba2d8c3c30b6235b2501ca4314062dec5124b5d96ba28527bac08f012606c46674f6b84723d7e024826a9e9719d42264f478e2e19d433148f991f2250a134c34104d138fe3448e3e99a719bc6694ceb866a33aa66acb051675156666a855885830f140aa82c09e6f09cc3534f0d949a307c37988fc959b06b46f540a5814a2b345e744f789ee2f3a77dc011176a1dfc4574ef789b2134c3044ed78cfa3bda758cc4b0cb53aae58b878c9d1719f413449798de62a543a1829712f13a161df87270f5539f641889789cf7149c8348de30ca2356c32782bb170e11746334ca7960a01d43c682b10c85249e65388e3124e281c52b8a4314b2293429386bd17da373c5d3874b0c1e246c37b8e73835e3a7a730c2b521d1002600487889caf1cac77b4e51a0c20c82720c63513dd38c611c8f069c231ed45814de9948a282455489ac9b4f28145208aa9135136861768b7d17fe26e26b8ca4517da2822682ca0517da290264ec729219504360aa810c98ab17ac2f68012984f003c0098036982b003c0098018908f211c5da4be98b362bca5c2c59f1d152ce65d08c1d13252a0e2cd8a82952317ac594496d8de229f236ac7231ded128e23e8764889703ac22587af11e1112e0758177089619cc3db8a9112da1c5c61d444b81d605dc22585e70bd6128c33c8a1f16721b5250fc017002211f43958cfe8dab03ac2258177094619e433685eb143e004c031863b11fe3f0400c803d014e2e2c45744a381d6112c2f5817709461b5459cc00f143f0f0c3d78d9292730ccc48e44a380223e3439584a28dab03ac22585eb02ee1ebc36a83c31b251b56009803a889703ac0bb8a9f16721b5422589390021112e0bb86790cda112c59c817701d62a7c50f8013217a020c47f8fc100321bc438f8bfd115d2ce60bb80eb153e24e40074a9f87862c8a36ac6d50022287e0bb80eb12731ca454346d581d605dc32ec03b08ee06c4591801288ef1ca423b865e889703ac2eb8c9c882b112c03384150cc5112e2258c3b0cc6022c1688b3888973d1416a8de886331f143b84283811e1b52075c85f063203aa101c5110a2a197a075c0eb02ee19742ab844b002e153c2d88283011e068c84c8733094639f4101444b82ee155c07585550a9e112c6958938931b068450d497b8ade28b2141c01105060d840d882db0cf211f467f46d592f60d8232ec0eb02ee097404980911f9216c45f440eb993a03aa32dca27156a26322d9d03914590b3e1678a1c8a0b0a0436a86b288a335c452a40eb8632) (q (ReplayFast.packedGroup 6 0x1102145c5490c763c0c6df8eff01fe37643c88b9f07463b041658f3511fd09562a485eb0bda18ec2f38e5900223154007888910b200b42df85710ade09540438ffb11da23fc6df8dd903e5095662a85ed0bd6003c00885490c76222442c85e71cb216fc2b880fd0ade119c23280ff157a2a54457802d1dbe2e7c5da81f311fe1b5c6a4878d1a961e7414541f381fa119c23280ff157a345c0f986ff0ca109260f685eb0bda42f462a85ed0bd6003c0088063007a029c45782490efe2ed2124c5ed0bd63154007801100c600f405388af006e095400c8249010e1ed47fd88ed077a23fc6df87a70d7a1bc43a08bff10762ff428c8bf308423f04295c67d095909560318011001e00f42a4863b1e063d1c38b8ec11f8230ec47f84310cee0952124c5ed0bd6179c72c85490c7616fc2b880ff1dbe3154007801100c600f405388af111200b412486f10f3a352447f86bd0d862e9c3a1851f05d625d2124c57101fa004461d8f2b11fe30445c586c310763f04748867d08762fca0f6c1ed1012092224fc56f08ca2b6c2b881f310210d2e24f8a10849307b46b5852b04920d2a25dc6d709750d2e2df81ed0a7a179c81a87270d3e0adc3c885770b0e00d433989ef13d6231c4fb89f30ae22f6c07e80ff08ce11941ea8abf069607144f882a71a2e29ec0af81f2869729cc46389b71dfe37641a581b903c2371c6de46738b0e1e442df85e7056e07b434f853d206a15dc33988eb145a29648308c508ce700d43c885bf0bce0adc0f6869f0a7a40d42bb872712f628a44698a251dbe0e6c487832106464174117864d14061fe44de81c5144e0a9c35d86728ff327fc469836506120c2c6b490f301561fe43448a2692f700d43c885bf0bce0adc0f6869f0a7a40d42bb8b0b0f6e350c2df8edf0ae22c2c01a87270a7a0adc1cd832101fa03fc43089c5038a29341538d170d7639cc7d3851f12cb13f43a04861806a0d947798de1001a2ab46be47b7806a350c52145878f2216fc2f382b703da1a7c29e90350aee25ec2b78a2911a6246451289eb0736243c1908edf045e161c4de81c5144e193c79886738c6218bc6838ef71cdd161e1cd8d691de635f437e864e8aef24244ee89d50ade15c423385868a5707b429e85e70a92092415b85bf1422286424fc9d3080f254c467904d06420c8c11780fd01fe0f542b7424983da35ac124433996c2029a124c33903da179c29e85bf049227844bd8455014e0874728424983da179c393853d056e16fc2038a2513d6275476f85e71232234c2f5839b06420874053866104921154513894913fe19f424b871913462d641768d2d0d761d2c24acb9d089b0d9c6f5440783da1c9c2df8cfe868318d44cd8fd71d110ce62a481ed0a7a274c1a0845506710d06053821d209a0c8219cc5490bce396c508424995ee155423e41ed8bce092451581ed1c2234ea124c1ed0dd207b4708904903da09242df82b705ea3fec2b890350ade385c5858339148a295c5278adb1a2e07cc2dc8be70ac10ce60f682491c222fd217ac3d10a92285450d8a1d14323fec164c6f3142e1af4608883b0e862a542038297048a218417742499dea07b62f5854903da1c7412481770aee1edc33982d7059a2c843318339092a2dc2124c1ed0bce092422683410592127c2a48a1113aa27ac5148f03137a0d941cd8b771562261c5e4804917220c8417a8c00893f092416482b70b7e14ac473896b13ea295c4ef8571073603f424f452b8a9216fc0f6824905921ec47818af90682121439b903507ce32c47ee8c6d0ade11942338e1716160adc2958b9f136914ae76f877f13b61b0c3978061153221f4539852b12010d060f68f03059207b4124844d0e3a17ac3d8833905ea31b44b242c99a8a07b2124c1ed0bda17ac164866b03620922164c1ed1e0607b47208f4b1cae0b2465083408e3326f468889a2868326d44ed8fd713362ffc18486bb06c62f32164c71905ea08e41648f6b06823a2a164c71d0592086416e82b30f421d72720c1ed1c82395c4b2c549186a25943bf8cf4986b27a44e98a17186a26ea72bc3c30491390633b8e569a730a741fe4c839bd6313242ecc830efe16c65c589da83db179c7ed81ed0a9216fc2d8885d1452234c4ab8919142228945158a2d0d2627ac6038a0313fe28ac7f282110d1234e421086449a73158c05f8bc51a75280e76f85271a7e378c22e8e4090bb07b42d8862b1fb60c142a482b70b7e280c50d892b12d629144fa885d14ad280e2d8862b1fb607b41828549056e16fc5018a1d12de24bc52389f714b2217656d85710ade2dec76f846510232f6c07f80fd14e6204442e80d10ac63bdc21b4a038bce3f6c75485bf206a2c2c2d881ed056e280c445c56f0ae22c2c7e58485060a290c4f98d391dbe3e9c28f86f71a6e1d244d582df04221a24197888a9f4f15c407e80ff17b6385c2b78a73100e204443480d108d63a442b14a039c2e15bc2b88e6b140603fc7e58f959dbe281c69f845b1ce61b040e34ea99fb615242df8a190de6193c3e8c46708ca254c46787d08b63179c7ed85490b7e40d42d88a2911a628445128a2b145a1a4c4f58a271eae249e5cd8edf180e2e9c6ad86bd0856147c3a1846905d63aa22d8c5490b7e3f6c81a81ed060a0adc1048b0b0ade15c470b85b114be29144fa8a57149e3b7c56d8d1703e7) (ReplayFast.packedGroup 6 0x15642be8577209115f604780930e4e1b5c8118fbc8aef092416a85590aee0f4483a857d0efe1a2c0f58c9f04224202345c1ed1f7a34043d682d71f6d15f62b5824904aa385c585862b056e251c35789df090a1bcc56d88fd15821a2c2b8457783da140c4ec857721ee24cc6a089c08aef290c52389d912be236c52287b7180d156612a824905aa0adc3c88b0b1c2e17b42ac896f14b2278431a86e7051615ba2acc2d50ab2027c04e8ded128e1d2c1cd8f308ab30adc124825505aa07b428185590f2217b434f857d0ce6385c58585770b8a170404088010dcf17041cd8b9f000617aa356c42b1ea515de3c882b70ad6092412a869f1c2e2c2c2bb46739c2e259c4ee8a4d1a2e0e6c3fb86350646263c10e80ff01fa17ac2b785870a3e116c27e8d370e92281c4d582df00920cbc13745879616161c53945ed9c2e2c2c521895f13b21edc2b7857315b638ba2becb0b027e15f433985ed0136250c5cc89468bdb17042e28e171616020453988010d5a17b44e146ad9aca2e4487a8d7d045e18d2339ce170ad640d42bbc56f1a8615da2bece171616257c4ec8a4113821edc6b2839b0c9e017439d90c0827f259c52189dd138a0e6c31a8b951aca04fc2f588610add156616a90490492152412a82d51c2e0f4415b907515b615644b58a4513be293c68b909f0afa19cc2e28a73161617b61cd85ec8ce70c144b58e1716160adc76f849e8afb15ac56d8e1716160adc48f86e68ab309542a4824905aa0f4483a8adb1c2e2c2c15b8c070de637b42ac857d060a19cc2e2808110661dfc4ed86ad0d7a25e2339c6f31bda301c54a8b0b051515f62b586f31bda33dc56d8e1716160adc37385c514e61dfc4ed9103136915663db89d886db0e0c2ac42d58afa0f0c0f6867305aa3c3c37882550a7a0d1412482b701262c2c70b897b155a23f4590896f148e27242e285c10ca229f46ec87fd0c9e282c410856d0a7e051c750836d135d2c866f688fd1c2e2c2c31582b714fa2b6c13c8ac18b8a1fac539886321f2157c30090691aa12ab615b809312ce295c5218a59138a17142e08dd9143e281c29f89ab151b2f7c69b86c11bd5287e29187f492f7092412a8e17161615f41e181ed0ce60b5478786f10a7a15bc81a8f25206a290c52c89c5172a3b7c52b8b0b056e024c7ca853f1356205662f8deb1a6d15f612a83c30a7a0f441248549056e2c2c70b88150de20b54787857d0b0a2b6c38e891f92d6291452f8a4f138e17148818a728e3b2c2c70b85850ca229f43278adb04f2171448f896f0e39247e2e28e171bda020453988331bda15b470b8b0b1d1a2f94482885b13852416608910321ea07fa2c2c96714ae29343618584902b0f0c3e8c1ed0f591c7652889c90e23376479a458594ae290c52689c50b8a17043978dd9153515f62b5857d090a161212ac2490a920adc50a8a1904aa27a440486e91ff6286c1648a1c84ab07b412a82cb8e3a2b0212ac54904aa09240f68503142a0b2c2e087110fa215244e990f7126635044dd47d18a9228744e98a19122a254c4678a1b0de61d1e47e8b9e8e231524124825513a607b428183d1142a0b2c2e08953056e24542e288070fe22864467856b0126285c17a872721d6413448787f7173e3f1c021840b151a120c4fe80490d321eb416986b88d3324c47824255856e15241248a1903da14f41e1825505ea152429e8a1b0786095450e86f3012633dc4fe86510a7e145a339c3c30f5914fe34489b085eb286450d8a1d0de6285448a8953142e1af429f862e8597152412482b7059627a440486e905e90b2e16582490a9228642b582b707a20d2a165c2490a9228640f683c304aa287429e8a1b0de6193c1e182550fa22872145c4651209095638e87b10f5509262b582b7012607b43c8864b16462a7c3958c2f1dea0b5c16982490aaa36dc12a89f113de252c48688c7139e27dc68b828b08aa11f42b785c50b82020453988970efe1c444fa8f750d66304c33e86bb02be26743a182e915310a2e053904684ab07b45918a9f0aaa0924617825505960a2a2f6cd170b0d0b2e2e085c5012615ac39582d71b6e0e6415b82cb015217aa2c3cebd0b0d17ae2e085c51616385c75e85370ffa29cc6338821028a110419082930fee179c5c3429386ce0f6c149834e8bcf1ff440a805f0b6e15846cc80d103b62e422c3c5371d3e2a641b383da888327844ed8d17153243d462b42cb812615ac39582d70732192c15b808f011619a40ec8a1f08aa12142b98a6b006203f407b8ebd0a6e02045398807107a1fc4022832104660b9c6a88d98851707b459182d70e562a0433442558ad607b459182d7073230bc54f8a47064603fc12a84550ade07b454f8b2305ae09544af891f05a61cac32582b701261e442aa847d19623b5c52289a70d660bb435d874719c61d0a12ac0a7161109260f68549142a152477a89e9164630bc50e891512a615ac16982d707321cac15b80930cd2115455a832301fe15547de856f03d211f42e081eb090a3b5c40389a10fe20bb434c422d8cda1d92003cbed0abe3a4477b85610ae215bc5ed8db50c1603fc2338163037207cc116800683db07b42f585ed0492025c85e85490bd617b431d85e71cb2004462a800f1112216401685bf04aa00647818dbf1bb215c42b780fd01fe119c232828b010e3fec47f8d171e6a))) (q (ReplayFast.packedGroup 6 0x34b46268ec50a4a0ff214dcbc70642087461e4069821a0f140f68c2f000e01a4378872904c3003c1b6406983da30bc2a482c10afa196c2a481ed185e01a4160857d153a04341e28399000e2d741308c3b08ee12f42ab85130cbe20d422a8bc5131a02fc2b0829b162a091a14dc94915c2267a130c5490afa0e0c2d480070d3a09841af829b178a129418a42c180d2152408683c5073207b4617800705822a741a98a4714a2282c4e4843115a240442b181fb03fa0c1c2db83dd0c0e0d2424843538a9207b46178069000e04341cc83c5153a2d746f68d2106a623fc5138a4f11be28144e184ef1c4e43f450f435383da30bc086853d0d3a01a42ab83c503da30bc003836d06a63f2411b8e8f0b690d4e0f68c2f06ae0d4c7e482370f1a07a435d81eb18224272034c1ed185e15241b0857d00d2196e5288a0b026710c4568856303d602fc5e240698a9207b461783610afa0c140998007021a0f1461d8399097a01a44f88f311b4d01a65ae8d2109de0d14289865f043a11544a4898d1a2e279c465899f0df23af40348d86894b0cbc05f84a48afb285450d89e9143a285c4fe86bd0a022aa44d04361826604341e2839903da30bc2a4800705820d8429ec549000e07b4617810d07320f141608c3b0cb607542d48b5d0a7a013c19f8f130af9196e0a88ccd0b6915f667a88c50cb61af45c58da1133d14f61e28c3b097b3f2411b8512826715242d4810d078a07b461780070d3a04cc1c1850104c20d7c14d8bc5062a02fc19784a514a2361450544a596ba129425e86af171627fc28d898284c305440ab81d51ec2098413183171e264312280c383142a284450d89e9143a285c60881eb092b2f1418a80bf065e146c4c2413383da30bc34e85490b5204341e28399000e0b041b085550aae020c0888925046e19a422a850b0b6a0544672835703aa07a40f5826102662634608865a86c3297c3508faa860310b454d42c1919e254c48a8a15142218ec50d89e9143a285c4fe89bb09de1af441d8e2716fa10bc5ca8e9e821b07b43d68729092a043433789b0821b12542ab81ed0f5a1bc46178549000e14ac0be815505060b042da8b0d06c20d6c18084b504e607940f38363070e043429e8f5f0a0114f633e85018b662b8c2808a51135e2fac4e4450184fa2c2c68286a70afa385c36086bd1bb227c44d48d2d1a6e0e8c6f544958aae15540f687ad0e521bc43d48c2f000e152424a8acf0c72128c0aa828306c20d6c0f287830c8d128e00884a2892b07b43d687290aaa11f42ab86f1185e1524003836d02aa0a0c2da8b0d06c20d6c0ec84b5099209cc0f38363070e1334332810d0d3a044c1218495143a25bc49788eb148e28b45288a0b139210c418583092022417c06381fd1aa22e1c3f78ee11525125629e8a9d02fa2d74690850100b616e424a45019bda221c51388df140a149c3fa85c108b61402443c7f9159228223fccded110e10c44a487f508b63d5a2becd5f187d14ae39486f1010e2b1c009801111fe309c45780190d7a20ec5ef874108422fcc28c852a8947021c85e80131f82128c00c85270ce234dc5f94495a022125450e8fb114a112568088495004605f429e8a9d190a15f40d38605034a3ad4607457d9a4218444ca85271bd637644dc453d94363ed45d38a16892b285453b8a4086db42f400980111f8223fc4578bfd0031001e2a781ed059612541b6853d0afa15243938809000e28445128a2d13aa27ac5138a2907360c8c19087f91f7912a65ba89310d3225c425447f987362ac44d1891912ae234c15b808f012637048118c130d76057c317863116fe10cc68387f91cfa1fea24ac1ed059614f4393880906da001c5918f7505ae0b4c2aa866918261acc0af86bb0a9e0adc04988d31232289451689d513d611f433e89a31d060bb424a8c4c90c327641cd89ee8a7b153c29e46af93ce2e2c4f845b18b62274229ec36d000e3ca21b6c54f03da0db43578861000e2a7c16588c104f214f415b809311a6255c48c8a2b137a27ac51686930c9e3f946b188db144e14fc4ff85271406148c22e90691c72365450f48db8d7a2e2c5d380571f3218046bd48c183da2a7c003854f145121862a4800719911ede2b9864d0649127e361872f1bad0b565858ebb170e0a8414e863084ab2b04145400783da0b2c16a87b7000e3fec2be8249a08e273a003c7b703da0b2c16a800713ee27844048c64800f092412a87b703da0b2c70b8b0b05aa0adc430869f0e4e20244f989cf13de252c4f8909f1a2e2b6c46083050f5a0e6400385c50fd621d419185c50ada03f432a86ad1579001e70b8b0b093e16e400348c192962c2c4db91031181218643088db160e27d246dce1716160adc65883e715b61bcc67b8c07152a37b447e85851582316a430ce1716160adc0f68b0910c225ac4ef8a4f14ae271c8818adb118329cc07f83af064521867ee83bf1d9d1ede0f6824905960b5412a82b70a7a0db435789f313de252c48688c713ee27d40f986f319ee18ac56d8c0711fa230456085708d5f0f0c76741f39616385c2ac8adb04f21abc4b58a4f138e247c6ec857103e615ba357ce1716161bcc67b8a9511fa37b42c2868b95823b622c2cded18221af436181db0e86091414b82ef10ae21246ec8577905e07fa2acce171616259c52b8a4d138a161427b42d585aa) (q (ReplayFast.packedGroup 6 0xc8477982331aa237ac006861107b21d2a0f9cc5f190505d658587370e620984008800f0026025c6df888919ee1bcc60388fd152a2b6c11882aa82df352439b854914321bcc60388fd1d1a3fa4233839313420e64344853f1bca2c143c1815106b500a62a4873700d2092401489f303fe07ca014c549006a09e45aa800703da00a4277817504fa37b40b78a4d138633dc60388fd152a0e8c155cabf10b505be39b86bd17161d0c172871d02dd09f616386f30ab105d629b8f0d00fb14dc75e834518221b0c0ba8d0700fa171427b8d8680531cdc398802904c30f143d6402991fe025c6df90fd0e5e1bcc6ec802884931cdc50c89e905ea07fe37990b480d3001c0f680690f6a1ea459483bd078204320eacdeb0e91035637c8d2480d301a40f68c2f2092098406a90468297319c54980fd1191035603480d503da001c6178c9d04fa0754130839b0c6a087414d86f102960924584863502fa07fa0a5c17d02960aac31a81ff9d7a1dfc0ff42ab938237844d3426180d209844e7427d801e0044041865d0de219bc2514261800e01a40f68c9d176a05f44ef89d51212230c4ec81d501aa09f475e8321043a0984124899b044a0a6c3788a8c853715546db426186423af40be89471212230c4da814b1de6266c112822104c236a46be427d82fa277c48488c307320e8c3d686f104c209244cd8bdf1a6e2c9435d86c10cde19046f5842120bd09263388e47049237d2130c17d1212230c4da8dd9029620544cd414b8ce237d40a58b051d56329a124c14b160907562a4806915f1035603481ed185e41242a4806903da3274617800701aa2be4086817d03aa24ac4b58a451456277c4fa8a4f0736345c19084271d7a08740ee87f9141207fc024867d065e0aaa0ffc9f5073624ac47389ad208634b4112844c83bb0e6c5378da90b0d07567ee800703da3274086817d01aa0c140ea86f118c21af4608883b174e37b401a8cb10e862f7c28f829705ca201c3f5883110ea07fc5e781dd0d4d075600381ed193a04343d68c61073205f401a8cb11a7605d66088d070d7a18dc36185371d7a00a454c86f91b5229ca06ac54903da32740038b6715f205d437880d5021a05f41aa81d513be27d41b2827d0cfa09220eacfdd1ac607547798260849309245b38d6303aa3bcc13089df084e327c8608321009207ac16f8f2e84c332c401a8c6100531af45d380290e8507564308c4b006a07541cd89de806b00d401885731231075635e8ba70e5e1d0c15e8dea821b003c0098efa81ab2be4086826102fa03541cd81a18b62277a0bac54915f2001c0f687ad07320f1c0be80d502ea09241aa833f0682087433086691252126c7c08eb11b723ee44ef41758cfa30ac0eb40d595f22d7408680d513723d3c21889c2821b1abc4fa40d59a4214dc42e8a2b13be06845278a092182116c68b82e50b0d01a60f68c2f000e15240868399078a01a46a4879f01063554277843f05360cfc0ba80d5145a2ad44c94175809e16a478981d502ea155c088861a853715241c185551f92082c5658bc5062a18e41a188b90c8d03562d4833f0536035429b82c111ce24ac5228a2b135a271c6f48ebd172a0c8468582252025035619f804f0b5227ac55a8323130203b47278f131f5e03540ea42c1868a14dc16089c1137222fc4cc8ebd06ae2aa2160c2c10df20b945db42c18a6e013c13c8d2105820bb46fe8d2d07be3b141b781a7035e3c4c5398db113062a6435f8aa8858314dc4d1899f11763af45ca8a731de6354454c842d0abd0a6e4678953122a28545088a1b13d23ed44fe89bb134234dc7138b9515521be462f86bf153501a608683c503da30bc003806905361ca4007852a8537152400381ed185e04341cc83c500d20a6c242834505820b844b7892f11d6291c4fb8a5f14a226bc24e84ef0d863af425e86c30e5e0c847d9822510090b861a981ed185e04341e2806905821524003839905360d141a4830505c2258c52788df13e226a475e8bdf06af34b435f86c107f90b861828399068a37b41b084ef08e60d5c473892b148a27d44d68d5b1d7a2f7c36482e086af0e0c6088ba7107607ac28c8421178a0c546e6812b025a12aa1a4c1ed185e04341e2806905820d4c1cc85b30692248c52088df13e226a44e18e2718be34dc1908b9506ad0d2608683c500d20b04003834886af08946f5435383da30bc08683c500d20b042a4800707320a6c1a2835312de24bc4758a47145a27dc52f8a51135e1b0c75e8da906ae0c1425ec2e1094b1b1423b42e19b0e0ff417083da893b0f147c68c1486af297c3508f7286a707b4617810d078a01a41608549000e0e6414d8485068a192c1ab830506a623fc51389631246293c52089f113522c5427790fd0df234b476283df1f4e020430288550e961b041ba435386ae0c140f68c2f021a0f1403482c10a92001c1cc829b06a60d8223bcd070c610d861e28399068a22a47c6800f217a004c5f988591d7a22244578d2d1a2e34e4608435783da30bc08683c500d20b042a4800707320a6c47c8d05069223fc5138923149e237c4f889a9138613bc75e8b950df2317c809832086930e641a4835388e62d843344349878a3e3400780131b7e12745f942c1800e19f4042429b868a233c4a98a150c76286c4f48a1d142e1af46088d0705360c1428089a105da) (ReplayFast.packedGroup 6 0x3a0c2b0856306ce43620f8c1ed00061f44404800702720f1c7dd84b502fa15541cc8d6b0a92233c4a98a1513d2274c10485030906286431a83231f8e08c411780fd06960f542e08abf082610847fc81f084130f1c0ca894d04121b5c7168639014108262a489d313d243ac31a821d0cd2198423e8499093619f40988c3501ba29ec15341ff82de2c2c73283210e8e08c432686e70add00364f78861001a17b20eecb0b12ce290c4f989dd14b2407c5268ebd1a2e07740ff842b0abe104c12384611d3d07fe19180fd0fc601a44108145052507c650b84a9084a27f20f0c847176a18ec0078011217a025c043801910b200b44448ebd0fee18d4191816f21fa08c407e87470bce077209cc003000e07b40f081391cb20f1445341e18e4a078209cc00303e21c9437881ed000e04e41a2869f0f2200d40ff83c50492025a0ffc1ed000e04e41a2869f0f2208240ff8249a17a003c009801102de43f444486510462394a104c09702aa426445241f183da000c0f887ad0e9e335a0f8c1ed04c2000c0f88007161600d41a2869f0f221eb41cc820903c222cc85e8f8d001e004c68b816f1112200460f887308ca1ab2104c2610272078404b41f1800e15240f88725027a18ec0ffc55502aa42647f141f183da001c2a482610c7607862618aa31f9104e6667871f078a020c09c8fc8829712dc87d40698ff62e1c3ef814b01fa38ca006c2310641000e0018e11001a1ba4824400d800638447948549000e01a40f680031ff61ed439b83031c22078427783d120ea07c43d4839912d6239c3da87a50de200320f8d0a71962031438482c883c3396404b863b217a00440078013214e031445741879d8a25620bac40d0ac5051e152828c80fb08441978314801b23f477f400380d21524001800d1436239c495896b148a28ac4fa8a5f14ae3c0c4e38dd902de35144ef8ec10c6a2e34527823114fd0036001800d145a351469d400d800601a403e800d19620f9c585803521fa35b4781877f128e26d47608fdd1ac63cd44ed407d800e01a4001807d001a09e401a816f21fa2c2c384814713ee252c7818ec114e626dc24f89f0828f05bc87e8b0b0a9205d432888fd0f4635141a2896f135e29cc55f8abd103a0c8c0548399028e27241c18f0f161a33c43c541479bb2051c75041759a8a25bc0ba89c9070625bc0ba89c902de43f458587b70d4a1a8c07b8993030e08a43268abf135e104c197842b062a0844528418781fa03dc633880f16161954232845f0ada0f5476f81e101a2359c408417582de43f45858dd90f6e1a940ba822f063e365a0bacb0b0caa15b40f8407d9a8a2962006c549143a3514639400380d215240068a1b11ce24ac4b58a45145627d452b90fd02de01f44ef839b0e8e1fdc1908b9f14de3af40ee80030bcd05be233818680fb0d1452b89f5148a1e4403e815784620e8c190407da1fa25ac4958e52801b01a42a4800d1a7601f401a8cb107ce03163798ded15b623f454a8cf7161643f41188abf14e615c44178ac10d7a3044881897880fb233c4a98915142a28644e989e90de61d1c03f85c1080d003639b80690a92001c0f6800d11a6255c48c8a11144a27ac3498a290f46268c6038a95043a08c401480c509de01f44de838302ae08445e28315017e0cbc4c381b7023203cc5398d510ac1055e6038737144e3d5c35e8c11171610ac4bc846910d620ca03ec9eb0e6e1a4c5148a250a9228440148be50f46268c48c895711a6001c6b188db1afa01f451340c58e62098472c407d8a92284448c895711a605f41d28b9d1cb20c8c16f80f30316261c50189ff0d123d7c1038fc880530bac3608742801b003439b80690a9201f43158b5502de00d413c802913e6252c73586f314fa23f454a8adb04622b0444540298a922d540b78279018a1bcc53e8adb005103162a48b5502de09e418283450e6e001c0f68967018a43f4277817502ae3af40f986bf0d820ff474f83da82af0e0c1cc81ff161a057c0da8ebb02ae3e2c1088f6082eb43f44b38383060a0d1437c8a73100e21443f8817507323af41048d2d1bfa0dd415082e715520112104c9ab04220c5455a832f131d05d6586815119a905be1c18a15143227a454a85170422125203ec00d060a1cdc0348549041209e401a8b0b00fa27cc4f886f3152a08c42c2407d8a920c1439b820902de13bc585827900fa33dc014c6f31bda2a5447e8c0721fa3a345f28231051629cc0148ac080fb2c2c13c838312ce293487e8c1100fa07ac1cc83a3178a2c3453980bf02e2055c2b08f611aa207e44d5416f96161cdc13c800703da1cc406282610de6301c54a8adb11fe37b414587a317ca08c403e8dbb005320bc482400d80d207b4014862b02de2c2c01a8279001a27cc4a58cf70de623f454a8adb04621a2a062c73104c2025a006c06903da00a40b78279006a2c2c315800702ea13bc0068ded018a09244e28cf7180e23f454a823104a909262778ebd1bda2c2c87e8a1f03e63bcc35f8e9f00c21d241ef824710c618142af8e9121f103166f68b0b21fa07fc2dc8dd90ac2271406288fd157a2a520ffcded161643f41d18a7303e61afc69341f39bda2c2c3a187411d7e3a7a006c1ed000e01a4014862b02de00d413c817509de2c2c39b86f10de61be44a08967172a3764539880715d61a840f987ad0732)))) (q (q (ReplayFast.packedGroup 6 0xc3ea8d491f7d07b60358003027e16fc0f6823f8ba629242df800314ba23cc4bb8a3119e63c9a0f6c5490b7e000c0f6856b149216fc0018a5d144223cc4bb8a6313f629545258fad19e6249a0f6ca4914ba288449b8a6314960314518406b800604fc0358260827b179423a82d880d701ac2a480031a921f5430c86130bfe174c2ea85d9116e01ac2df8003047e286c495896b14c627d431e813d14562ad476383210de22e5410e856f1d7a11540f686630ce226b211fc62b0b7e000c3bd8a2111e624dc4bb89fb146239c44e6856f209e0adc5ca8d63047e1afc36080611db62a64431855f14e63a4422d8436847f000c49b823f030e07ca11fc5bf0ade11542b880ed000639c415b8977126e23cc32586f11b5229cc403887f10d208fc507846b0cde102c331823b082908fe11f855f0ac616ec05f8ebf20b204c211fc487085a3a7c3a5406b800604fc1308003201a152403585d90baa174c2ff864b0b7e000c11f8a1b125625ac53189f50c7a04f451581ff0de21c043818ab51d7a15c42b780ff08aa0c8440381ed15d626b41198eef03b62b44504423f8ef6000c7388c1103d608fc7de406b80d609860018fbe84ab3f14531413b835e2d145ce406b80061f542df87850d761e241c187d50f120d8c0358255143624ac4b58a4f138e04ec184425584aa1dec52a42558c621dec81a8a21126e04ec4e641dd94422b5c52a413f9e82299a035cfad00d628ba09ecbf913e901ae7d684511ade0e9c80e4003827a000c2eb813f11aa04f409f806a81a7084c321406b8006175c0ee87a901a601ac45a808680d70f4400185d703ba1ea403583c701a7000c27c80d31f7501ae035874f0f1d091e0098ca8845b3afc3a0806d89b601b2111c6711c8d082628c8c4c83ff004c0078011115d061e4158c050e8104f609f854f03fe061c00185d7027a08241118e930219082609e81ff0006175c3d4839909f21bc40c385570412025c72c80130022222442c802d0c9e119c2328c1e8413000c2eb87a909f2143c2678fa4827b07fc00181870bae2a4409e800f0f122a942da8ac518dd07fe00185d70f52066c7dd8ac5212104f600185d7185e2a443d484f9030e1524478813d1c22352424e85571f1a004c47f852b115e2e2c45541f19ac601720f6c2ed044a37e41ef41dd8006175c27c82db0f51061e0c381dc83c31cac3d241dd8006175c27c82cb0e56088a0c3c13f0006175c1e187a8827f1ecc001413b84ee0c2a09ccc431bb2345c0b790fd153502c60e186ca800f19ec5eb40038a92000c0bb81ed0f5e2a1c3d48b290e3e001c0cd80b10cda37d2058c0070a92000c0bb81ed150e1c7c3d780b10f51001e09c8549000605dc0f68a870e3e1bc43d78b29185e001c0078063045a0db433c866482731524001817703da2a1c38f87af16521ea45638659033637d42a4800303da1ebc3d48177150e1c7c56380b1985e1e143c48e611f75028621085648007153c0014035855a157a006c1e70479000e0f6800302720034392880921950036006813913aa000c0f680351ff627ac31a821d0142140c0e289331a8226f2050c71f053500d609c800d13aa001c72c817d0a92284400181ed1ad628b4512891912ae234c51380350a0628a405883990782155475c89eb090618d405089ff09523eea058c00d144e07b40018139144a001c72c85491ad628b401a8a290a0627540be8a111232255c469880913d60e6c31a8eb9043a155424180a113fe43cc25489bd0f5a155c483820503d216d413986ab02762e5c1a740a1929210c4326905f1cf500d66b58a2d13aa24644698ccf0e3e0e641e0855513d618d410e86690cc211f433e871913463a0c176822506ce061c3a586bb054d003600181ed1ad604e42a4800701421c7c281800d1ff61b5c0e289331fe619040f5843d03c2335c1b18557061202241038eca801b000c404800303da35ac050871f027207c401a85030de21a7c3c88b0b001a43f4104813f129627dc4f989f102de2f9447e865104622afc68b80b0827f2c2c006820921fa0e6c31a85371d7a07fc52c8a4d1a2e04fc03f822b048e077209fca590ce604fa123cb0b03e612e43648d32841343f44a389dd139e05bc47e8e6c83e3152438f86f1119e254c48a89d31432193c2338747101227a2050c1390006001c0f687d10aaa07c41048503090602842a4800303da35ac09c85031012001c1e38fbb07321e44006824713ee27cc4f8909f13ce2ac4254899c848f1e442a48139000607b44048d6b001a001c1e38b0b006a140c7dd84b502fa0e6434f8ebd0a6e091c0ff8007078e05f40ee81d9114900360068a42848f27644ee89e113b605bc84f8d171d3e27442548699133600fc85642098272000c00382090dae028431c8e148413000c0f887d11012001c09c83c7032a25342aa839902fa202410489ef13e20c845af894b118e24341908323156a087407e89810cd2115423e8499093615bc33e81310b82267405f8221044a3acc2b142099e2e14dc75e88091ad6082412386350646087407e866908aa11f42b7867d0bd610041128a6f07be26bc124c6050e91091e0be833913b6345c4f08537006a3af4585845508fa15bc2b989490cfa170407b80fd13363a7c2f584411c11082658589d9148e35e43fb821d131619a423e8499093619f409889a7017e) (q (ReplayFast.packedGroup 6 0x104e738840b80062572203cee7056a23721f3c53508850a06037828118250f963e58cc287a71dec0ff43cf973a265448883e087630e9c191879b01da16fc32784550afd0e4e2c484750afd0e2623a841911250dfe3608e0e86eb012c259436d817e03842b08a2086c3155446c435792b6000c4bb435593f6000c4f6435382821ac201dc5550aae00ec11b8d2886972eac4c4434986be0d640cd8456867f392c1d89024860724b451142f587620c82179c63d06450b9e3bd8a3885c30e9c4f642d98d8e2fda12ac177147d09066048a5c846b116422e8a7484331034234420d8c621d0c6d98297048a39ba027c49b009d04d633d87728253158c510410584de09b417b8218816701d45828c90807300e4082807501660cd4024867d1e5a0c0c16c80d711da11bc21c84ac820b02cc33e8104816700e4059859d0b4e0cd40248121026a1a2410682e700ea035c09483e502c23a1c1a4420d866a2d241c683350252083417983ff05ae0b6c16983b9077e099c0f58c130469083606b816111da04a405c838d066a083418a814b01221cd40f5825f07fe0eec11a8a7b097e1ac211ac25505c23f4a106c0d702c204a4039838d066a056c849825f07fe0e3419a825f08121ed41e78bd5204d04d601c80b30b3a012409a82f700ea0b6406b816111da0c0c21c841d0959052e3da83c1080504d619a8b4921f6081419a804904de0e34059812900ce0902090c38d066a0bec29c403980720cd406e81c919b5044619a8049029609ba082c20d05ee43ea081c5f5000617ea059c0b30072012419a813501ae03840818161083a23b2059c049066a00e409a80d701c2040c0b088ed071a2d2c0598075041a3d82059c439095e12ac347852f05721e3201cc33f0166151c082810302c2154401c4107820e041419a85510072081411a8e37079d040e19a80dd03923312059c3350166038461c40b3867e0cd402480b31e2604845a440b98006006a059c11105ea0cfc19a80490122040c0e18cc501ba02cc24984970906106c0cf8349017213b45838b0d14f63efa059c19f06920584059843909560c0e2748f8482c308141c68f6082230bd419f83350092044404881070386437423f8161002e22520b0c33f066a04440e18cc501ba041c17a804901223c540b0820d062601d4274878c82230cd45a482f5067e0cd402480e101ae0374090834b01660c0c257846d02210d2e00b8205192a2da4008811108e2224a181c0b308720e2403a82f706050bd619f8335009219f41a0834b128a11cc17a84b101ae14245938110869719f419a80491e5a0cfc081819f03860224662846f01ba12c425784e706930e247a88074868308e4179826e867f048c16c4303985a019e049808f05e609bc03383fe85eb0cd40248cc5096212bc0e484e705cf0e24788807485c3304482442d9866a2d22165c66f0c810b263c284e90c510b1e28485150c4d0b063e28784857b0cdc51f8331067627344fd8997144203ac86a89e4855b2efc3e390090a9205dc5108b011c490aae4fd899705262f0214dc3170702038c159807485271524075423f889628fa0f6c233107220f43ed80810b8211842b7413f82ee275a09ec00313ad03163e48ef880d70cd466d405d83da01740358b730a92017403585bf027e08fc0628fc50ef632bc50489ad027a405482a423f818a16fc09f80031f8a1dec7918a1b11ce24ac52289c7141204f480a8a53076a37647b286bb0e821d0c1e98dea827b16fc001866f027a17dc11f8a2a818b16fc09f8003126e298c5258a21141e0a4c52e80c50a9e28c2149c0030b7e19bc09e85f7146208fe7a28cdf0add04f6001813c835b43f4518413f96de0f44001813f071a06b47e2878d160a1bb4375815106fe393453c83eb14e106b61c68485206a298c5258a2117da149c69f85b90c1e1e3435d87410e9633cc37b86f914ba08fc16f893711e6044c0d6804d18ce2e1c17489b30ce22fea11fc93707a207540dc413f890a08fc7e2877b1e46286c4958a45138e34d46b88d3f0c1e16e40ea813f1eca1c0435d81b9191a1d2c14c8b76847f121481a88f3126e298c5258a21139a2fb42938d3f0b72183c11f90170e8241a420086bb10ae3d941218fe0847f075453786f70372319c5bb8bef053a2e1a0eac1831ba504fe29387411f8a1aec7b2405d80d6000c02e823f027e000c80685490006006c1e885bf052640543bd8a1b11ce24ac4b58a4504aa295c1be87a31e4e26b451585e90bca305c3288a5303fe08741cc83b505e607544e38329161a0ffc1378b49024a328a0eacd5b1e7e376442b81d48527000c52e893714c6292c52d8a2119e61e8c35e84850c9e03146088ba70a3e21e47d6874308560a5c1778c8708d10176001813f00d615243e68b350bfe01743e68b031f89017600188f3126e25dc5318a55144227347d686bd1822017413b8ba2847f01ac2a4823f03d909f65ff89ac847f000c325854f07a216fc81a823f1f8a1dec1be8a1b148a293c5158ff51e462f6c07f8d0904fa271c1958be1169217ec05f84ef0ac6158421885b91f4d09f677188e71bb209f43648a99191a20946d5427d9f0639a4646423f926e298c52a8a4b144228c47d68c110ae2413c0f580fd047e273471b8fbe847f376420741ed94be000c3bd8a6680d7000c09f81ed00d609f42df823e84fb) (ReplayFast.packedGroup 6 0x4dc2a885a8820f0ca4091819f020e3c4a05bc0b71669075e8228fc503b902de05b8553071a0ca418a820501b3154404440b78f6a02dc33887cd06521aec0eb8d0d01b207ac40682f683af0e341948315040a039e2ab85550111036668686310912289a05bc7cb057202dc06c83290aa630a45a483cb01cd03661c6832914f6075c06c8315040a154447241d7871a0ca418b40b7871a0ca418b80b714f603640b887cd0f6a0e341948315040a075c4728d0d083a197c355835f05ef343c82840b7816e1f2c1c683291852408437740b7857201c41948b49016e039a168c67b01190ae6194854d071a0c54102854b011102363e38afa811728d451c8c1114750226044808d01160002152c5690a8e16b2150c6d10e2619dc150875d05f21acc7148c9701450a8633b87130da21ac4714865f046e0a9415c807305410ae633b86d10e261ac4714865f046e0a9410e87cb13f601d4140863513c90a9603881d702810a8e38986d30ebe138435842a19e7628fa14dc37907761012149c1cf0b4633aa134c77d1462000c5114247800628ea11ec003147908b67af8268844f1df41aa4033800600cc35986b1170601cc0a0403380061b6436d814117061ae2018c03100660c9210bc335161d07fe3448b30820b23a43dc882d012f00042f088d4810f162c18c40839fb21e9c28a87a8804b00942a980831446025c5ab87c50f5e07fc041cb570f5e0a4a012cb570f861ebc3e2809707062cec0128083020a0c5c07390c507960d7c14480870896154451181ff946628fc5a38988820b2d5c041802508962cec3e187af0f8e1f1404b8383066232ac3b5876d020a0c6c7e190c507960d7c601835b0d560a2411e83990cc2021c2a884191cc6114c0a7898f14522d1c521414f9a1a04363cd86fb147504161c182b30af2085c787835f0692018c00b819b00e20f2c1e686b90126131a041cb3b0dae00942258b570f5e01be1738a3e804b2cec5ab8383004a2c1437580e305362f143b6863f0ad100960378b3b16ae1f0c1c18105021a053c0ff802500ea1bbc0718289177900965ab809709d613a42a480250096020c3b584b283ff2d5c59d86bb0f861ebc3e2809703fe151c2a480251a1a152c041876b1a523e447cf901521161c1459c8c4083ff29ec36e80e31ef5053e1c182d103ce302c5de80e314f504365ab87c30f8e0a8c04b83830eda1da42cd8315053601340f285790dba0a34168826e820b2d5c59d87c30f5e1f1c3e283831e1e0d7c0cd8105062e1524775410586be066c655876b0eda0d241e68f3901260ae42a585470a92198478a8eeb18fa15a2037cb3b00de0aa42a48062812f0e0c04b878881b70b843cd409787060ccc18b80dd1cce112c06b8063062a079415287c70f5e025c047828d14f62cea04bc15b18060f341ad4087811a022c044841480c70e0c031408387060c5418b89210af2038c031cd611e1d00961c183311c6a40cc18b829b01b6038c36e8e4902b6023c0cd828d1e1d006628385408027000c51b4011940a1af4504400f99ce285a000c413002600440078a8f001e004c0088019010e23b46df800117e6009445181fb111221641a28036807b0c3418481690542151201bc3090c6218cc18681690542329200cc01911fe00961e9800100260044007877d113e226c11384bb042a0e1466b401987a6003c0088013128a00b404b83a700022fcc1e8888910b2020c7e08e75120600f401b85bf004a42f41c98e591d7a172c031871300322f7c69b822d1a16384a01ec0110026003c0168097007a1bc482b4083801e004400980831cea240a041c00117e60f4c1e8802d012e004c008800f1112216421880630de21c4c01b8019156600945ef86c70d92242a031c02d0106025a016c40b1ce200045f987a30f2a2ac200dc6d71bb90006209801b217a00040318097005a091c0098011001e1df469e889e805b021c1d380130022003c444802d0df600dc191818b0c9e194427d856d04621f92031c00100c6020c3c883cd0026004400786f10e661df401b889f0b7e229c44d40638022004c007803d00c6106c1e9401b820a1e54190877b03fe003c00880131136043401e806311f6091c20d80970c9a15bc00d410d8f2604160008025006f2fe404340258026004400785c31d4e3962000c00f00260044476840b1ce2004c008800f0efa227c1be8013001e00442058e7100021df444f889b004a07fc01b8ab5003500de1cc8f430dba1e32012c40b0ef639c2000cdbf001e00440098037128a018c7728001066a0d8c184830b03d602fc13383f7025d00060088013001e3b9419a8dbf1136043420a840b1ce200dc031800116d61df444f835906b6053c17b828d00ea335c53d8105017219f401285432111000600780110026043485e840b1ce20e6400085c90f361ba447d80188003102c1cc800f0022004c44d810d217a39c4000879b0b86006e2a78e588003102c738877b082a0c847728335001e0044009889b111200dc01680630f2629bc00d80810002225c2b7864d11f61c3a00dc40b1ce2004c008800f006e018c3858701012e3ccc123400194de0c841918243102e201c00080ab15d60c3411981eb0c96006c13642f785ee0a94133441b8cee2342086c7cd116a2c0c08644158022004c0078e2b0022003c009855b1136000c075906d113d))) (q (ReplayFast.packedGroup 6 0x18bc3188a7b02be251c4848b81136a07f40f889e504ca2c644ee89d507262e544ba84d30e821bc422741f19186251c48485ff054e07c44e9444f939e1e1435d86d714f6057c3d287a70bba0e6416ac9d513b61e241b18b81136a230c4a389090bfe18c40fe8b95156a0c8c1ee80fd03760e14412424f9236230c4a385ff049e417c319862f053e3b6a127c4210862093c16a89b4849f274446189470bfe2e0465a88b50f6627844e789e51a1e093c0af8a7b1da5093e76d85bb0d920bac440874b0e8621ec12742d58976230c4a385ff13ae000c7df844f13b6133c16a8edb03fa3a6c31942d580063efc22789db099e230c4a389090ac235ec2af803508560b5454981d901cd133e48d8d148977033c5d1443f8efa10fc4e943b18df60ec221fcd0f0efa3dc44da87911f7e1f344e7844f13b61f244f08d631e7e17fc4618947121207c4363884f1db62e5c01a42a78a92343a0d0c9d90f223efc84a83a70f360f440d089b51a1e1e447df89e11e46113c4ed8be31e7e1c041d388c3128e24241538839107a10fc79880f90302388c1c2444f897632cc66b42a78df60e9c74e8f311b662ffc11941a193b2343c3c88fbf1186251c4848cb5116a27844e7833f17f21bc438082a70d761b5c53d89db02be18c43178be31d3a341c6d9854913a639dc21980f912e905664e889db0862417c31789db0d8e1b244e8894711863b6c29389d70bfe2a643f781a113b610c42ad873709222b4431786bb0aaa113c0ac89b503f6428a0accf7120c601c42608158897f1b240fc8d768713163c579804b0cf211d42578547071112f6681820b029904f609e89e4870b18c431781f50709106e3e0841a841b017c106436180060d8225cc0171e3500ee2a7803a8507054c14143f38e3e1ac20adc3f3026905362a5815a81130534044415382a6022206bc0d70111056e2a68088815302a40444015802a056a0aec01502b912de36b8354895328fc51d8a371466379c50044a385c228fa20ac7bb105a1e943d487250782105224ec4210939025e3dc849f078a0f0c04b449f8f721ea43d38727080912762af8a12810b1b54042449b8efa3f9a042c0010e420212123c2471e990ece1d98a6f0f35125e5058a590bfe15ac51d80031e9a2dea24acd2f0269124e58280df0ad112267f9813488ff2d4409a41b1834606c2236c1b50c1d0d364db83a713990c4e2cf833b1d2d0ac64bf89d904bf2d1c4ea41598a8633f4048815883c311e432f41d182f20ac41898396826b04d40018fbf0a92112a09acc6b00de1ebc0e881e10b7e097c0b88a3b1472288c1a6813506760c0c2b841e18f522ca40f0840b878a0002015c7af00550d364d28025137e0d347108a3483a3074451c41d385da08a423f41d198d601bc0b887af146e28ec2368d49146a074413c8b9b140227e4557840b144507460b887af03a60b0424183cb131207443d48e430b7e2f6c51141d193121ebc1cc83c5078607440008edd058e2ad4243c58b1445120e3ac8d9a88ff07ec12644738f462692238ccf71401102e4c48f77081511b674689a486030e9c1ed42e385c60c046ae445d8e0641a222cc5090c3d10de21b8457832a188a21bc623086e0742229c7250e4e0002228ca41148a1af4523443d939210f44e1444d8dae19044998ff31fe200946ed42bd8aa20af2221c9f90f5e02ba15ec547088205dc34385530112081c4998acb13f22fc43d782e7057911062a385530aa2022476a823715b1097e3d7825e82e32eb43e18c9711221f0c64b8bad0da2000c63540b58f4e068c3d2406387062f141af80b502e2018a21fc9471212020221ec9b9171626ea21bc07112c1109e3d483c10001109634086e2883b000c4d2441b839e168c31443958c162b3430442dd872a0b7220cc00314690cb64de89bf0b86000c4e6410b954e036200cc0190a8215fc048810a804f0cb401344139dce0e5458288dc81a71bb406944058bc21012205c7af0f521e9c80d84038a2a040a17fc40308120b3417f44058bc600021ffc0171a510fde20b850f0d650f4e06686c90ac60334324862d0fb20c3c0b68e7687271bf48528740870b1f6c2148a98845b1a3c11643558d66143c35b43338e42332a156c5510a9e045e35986b909ca131a06cc55301b102be05780eb9bf62882057c55b057a156c34880af022e292c51f817701d6247415640af8d220cc401289e5015e04d43bc859b02ee3472057c0af17d22882057c7c50f8e0cc45f88a310ab60ccc68680af123a0aaa199c3310ab60ccc12a41178f8a045a199c91d17e24142106cf3f0d92083217cc67b0d1a1a1c3b48b8105f229445028a4d19ee293a17cc56b0b2e05dc50082f911ba1aec5bf8fea85f328ec51b8cf314f90bde1af835903360f3216ec3cb0f0d097e595825f078a0f0c000425f96561ea46c9823b8be200020ebc28906bd067e1e083bf005906462a6854b011205862238e3e826f000411d8dc10e460b72091c61f17021e1427486ee8243080c3b241078776000205bc0b70242041c36e86df1c99041e194838d062e2cd43da80b700720ae406e80d7160a058404481070aa200ec20e86650472302c03181d6820f0ae41c682d1016e0ca459a87b50f9a037458280d702c2041c04480390aaa0c5412f83ff03220d6c0eb410781ae022419483f1188e00e41948263020e) (q (ReplayFast.packedGroup 6 0x10ac5bf862b03ba2734318897711e61fec3f8838d1442030c1e88a4b12ee23cc2b08419136601cc02380390c0e107608f899688330e3451080c30f1a07ac4bb8937087610644cb8e37071629ec0e2441981de2ea2061c1eb12ee24dc05f831d06520cac4d980c3132d0fde1dc904109823d9a1f4cbe103490e266c5864084ab095409187d506a72e040e242ab8a3e1bdc5d34255824627343ea80eb13ca27ec1b2830b018e095452a8d2f1c0909564fd89e51aca2e444bb8937081e2e4a091c7d50246120453141238faa048c6a48a548247299c0918b571399048e35e869f12ee24dc41d863100de2c44185854904ee288204bc685012e048c09a823f92661b5c489864102b70fdc35b4123812e056c0914097804e009404b402784aa009c34281350556190c11f80250fae28fa155c0270dae04d2013c027047f0d4c6fd823f1fc1009e12a83e90712009c155438992720e22155c3e904aa24e451f82ab14610fa623f80252109095623f89fb04aa265c1a98a4b141e381c518817114ce2f441558d0c84ab37ec510811306a6292c50789b312ee23cc23f89fb02e2299c09a825507d229540ee8a3f089600647f083050abe16dc2dc84bf02521fec40980d107db02ac5c643e98cda11321dfc4211b850d4e1a9815b14a90d4e09a89b30f8a34ac45a8b81003227ec68889cc85ef1bc409a83530cbd03d61ac834905ee0b5c33040f181ea03c453a435d8126023c0818a9e867b2a1c0d88a84864f144454342c7883a26ca14bca3b0dea28e2134ccf314b90986605835c80e71d043a58297057e215a032c0730dd601920e9c4050cce0002082c9bf00060412091ce0d08960062082c34d12fa26fc55a854f1379025e3be801880271ee424f80970246004c0828adf0bba431c342843f000611c45114123820a1ee424f80130eea2b7c21f87a50f5222c41f482c6812f1ee424f801315be000c51b800313da004c24f90c70d0e000c4d28013121e337400c40878dfe41e2009c013093e1ee4043872b0e52110420284570001021e009849f0f72431c04b87a905b6021c38d87551be60002043c7b9093e1dd486380870026098434b833708b210da04bc0970025021e0098087012f10143938134810f004c24f87b9010e10543ba83ed1a3e1ea480185311161021e009812305b6106424f87b900060fb468f8327010e025c00c8ae7044e28dc4d281d3137d025e04b813482471ee43d440138f72127c09190c70eea0cc4134833d09aa004a19ec64b02e21a5a134ca8502461ee424f8b1d218e1dd419886790fce09a41cc80031d9a2692134c7b90582306a091c00309aa28dc19e87b9093e1dd486384d504d20cdc34b8123091109a619e87b9093e431c26a82c1077e1a3424184a70b7e177400c8269000613765ed8988894f1eac7ec8436877f1ee416080190006269448789ec867b04d43dc849f0eea0c9c54280b51dba00041df833d0732431c3c4878514f6072c0bc8629094e36b2160c7a70f4a0f0c2024123877e0f040008405093e14cc8018c44810f00943dc849f163a020c16081710fce10143d284370246021c36f8730893f127c26acf1d0269127e2c580031446000c51b85a10006280422f858b0b4a000c181857288e3000c0098a3b08e228e2220c7b90881122624f81348883364c20287a8864f168434890c6847717bc11d42d58f7a31fc158c4050f49097e0c58a6b1c32173a12cc5db0bbe000210bca6d01b10856304860b09ae2eba0acc05f09ba13541c28d57189d04fe3858aec827b073c3e98216811b15842af8d7b1cf1021e3e28326803304fc00c867913a20b544e9866d13b6056455940198032023416a89d304be25fc0ac8b791369006612f897f05aa274c00c89d5027a27643e2813517862e044da40198562097c0b8813f010e08542c784750032012c12c8ad8842b097c04389d9139e05c44f0897f02b20852158c25f12fe273c0b889e102b21ddc3b987c50f5e27644f282b10b1e085212fc25f0a9e275a12fc2d513a6056412f85a713a2122455989da84bf138422089d904be275a220c77102e21102270c5a50631122616a8488888327444f089d502b21f143d789d913ca149c47042d58a92275a10acc3313a105664eb81590a92274a0f1c1e30429056609f855b05aa275c0b8813513c2097c220815889b71724480444f8a4e3a7c3fa874b0e06319c16c44418cda3fca12fc47f139e04fc2ff8171000627944f0844113b6097c49c87591fae266c180c2ed06020d8c7bf425f800627942a7825e888304fc23f813502e2000c4f289e119ae0d8c22784410eb20ac2227c9cf00062794663899a887f19fc3e7413d968e04f216ac1a113b104fe4eb8549027d097e12f897e84c31ee46cd424f8b3e1dda0f8c68f18f106860d081c584c231aa0d0c1c513ca068446e41c5916a068468781f1054e1e3416a89b5049e07144ed424f9a1e068445a81f1054e1e3416a89b51ee213044e9824f0abe108421884ed0a6a274216ac305162e10fa0f8c785034322d44e78a7b02be1b5c4ed86d10d7617fc0d087b303e20e6422789d30a8e0b52227c6d713b61b442ff86bb14f6057c0d087b30c622e044da862f128e2424127828e834327844e7862f0c62251c48489e5067e0a9c0d08be31a0e274c0c5882b086625d20f8c6bb0dae276c36889e1139e) (ReplayFast.packedGroup 6 0x32343bd8356811303ec10e8089128e2ec41ab40898112252c04c896f02130df41f2408981f6087404484a10c6a360429b894706c60e641ac4089813225bc15c80fb043a02244a38bb1064225dc1cc87bf15fd0226091893f0cee0bec1518d530e2603ec11b82390a0a0de403a813d12be0c744ab81e11cbe02241dd81bf02120fa209ec7d3039a1d8c14d813c8133014c02a807700f201ec028809918ee027404f8ded0e961bc435d86bd12d605dc4b3819f12ee06c44a58977038e1e6445a9034838f2d8407d419f81f6048c49f8239043a2a2c07d87a70f5a1ecc77e82b112bd05de6f686f101f6192c0e9409981f605dc4b7819f0132071c4b58ded0de2074e25086b2838f05dc4b7807700f2014c03d805100aa02640e380fb043a2a5204cc099024624fc0cf86711e3e36ba04cc123127e067c11189430132026c6a3895303a624ec066811e83a7048c49f819f01f608dc10e80d912ae0c744af832501da0a4c4a581b111ba25da0cfc6bb02ee25bc04e809f0e9505de15c87cb18d903ee16a80fa827b14cc00040fb80ee01e4029807b00a201540e3817712be03ec4b781ef04a225dc0e98947033e0e641cd813d1295067e0bb895f01f625bc12889770a6e252c09e8e93033d094607d896f02ee257c3be8d3d0341050e574879a827b050c6d7842101320dac4ab817712be048c49f809b027a0bec49d804d023e09bc05f8329128603344a985810ad107be3b3825081f70dac4ab817712be027404d8ded03de1bc4379897712d6177407d87ad186e252a1b5c143129e01ec03c807700aa0144029856b05aa42a40e342d58286253c04c809f091e048c49f84550cd2199437886771bda25ba0bbc31d12ae153c4ad4143824624fc0bb89670286257c18e8ad912ad0ac618e89568287050c4b782b10de237b2158c123127e05dc4b3867d0cc1050e029807b00aa01e40288077024624fc0bb89670cfa38a464681430a7619f43de871718f20ac20bbc1770571074e3de82d518fe1c6c0e94177813a027c374817712dd0d866a58ee6868f1f34581431d98e20afe2e1835684a302e44ad4203929e10c46d741ef8df637b20bbc7490df60d5a0adc17712b5048e03b807900a601ec0288055024642bc0e3412383de048a0a1c77b12ed048e0918943013a026404f8143040625bc70d866f129e094410e848f1b5e115421086470d76056a0a1c14312de080e029807b00aa01e402880771ba231dc0fd8d828287080c70d4123828602fc04c809b023e24ec091831506560ae64a58537074e0d5a101c09d013e360c0f58c8b0c8507be0f58d82836724cc36b8641219e138c7b841b1813a026c0d4c3a707bd063e3be802682b719a4378874482870c6c091c3631b020e344a540af919a182a035c3f7015e1304261837900d60002088c7c50ee502be78583608077081c0a640279bf6009c0578a3f004e05dc33d803a81f717743e08e850f8223dc474800081d718bc51a40e9840606c2061c27302b501ce6bd855f1bb239da035c155156d017622585ff024600f41be8a5519ae1e2402e8f65160a1bac0a88c6f0b6a300c287850b01ce153c1ad835f07320fac1f783f103ca079c78083810cd203a452e8ff701722ac408889b2807b095401e838d0f1a1aec023403d94ce28844e6806b00e625dc4798937008e00f41e9899680e7288431581dd0ac501ae4e68a211496299c4bb88f3019a15744cb80470c661b240fd8d510fde010c01e8b41141d00f6023825514ce01cc51089cd0d8e0f444bb88f300d61644075803d03f6030c4d940eb939a3834061c335009237dc427406b939a044c51086bd14c61b1c36486bb07a2292c4bb88f3126e28c40d68dd905b21ffc4278d19017e31ec63382b7182e297451f8ce91002000470681c300d501ce039804704aa292c6fd80ed139a299c35e86c70d920f444bb88f3126e2884061863303f607d42af85b91aa21ffc41c8801064a0c8c7198233075a0ebc42b8087152d030e1e88a6701da1b1c31689cd12ee23cc1848323068e00f2039c0470d763e1412a404794ce18ac12a8a4b0c6218bc0f58421008e030c28c8527141e03ec07589cd071a01cc4cb81b30c16063c6f785830285063e12a838d00e6265c0658a2082870c54194804b095612cc23a869481d7292c6ec80ea8187299c06180fb8b7203aa061c7410e960afc02d863103d60f444bb89370c2218240d981a91056265c040884d05de2ffc4e6838d00e70cac1b6831c808f299c318862f04aa0f44525897711e624dc023805f09b210a42698d5b1dee18443a5882b030a0afc0dc88070102213417781ef048a1f7c0778324808f299c31784210c6209541e88a4b12ee23cc49b80c303f607f44d98073170e1fec54c85190a4e147c43287f1141e011c6fd8a21085609dc20785610c02181c07d8a3108d2050c52e867d08ea12b4024841c828721e46038c671016050c1d680f9031d03ee2b7857101f643bc23540c394ce18c43178255149627341c680c3057210347be89970a8e2eac51842b98ab625dc479893705720ca419589b3132e07e421d87fb01de194c1928435048a2df215cc1eb071a156c1e8897711e624dc18e80bf01c20ae44cb87fb0ca610d42938073087603bc08d42b983f20ae44d940c3939a09541c68a670c6207ac06181f906d626ca061c62f1442))))) (q (q (q (ReplayFast.packedGroup 6 0x4c33d8a231a1a0b843cd8ce10add004e3b38055146e063c0888013063216842c58027057a2802088ca37146604445008759131204d4015c791088600ac51141358ece01540138a3300a6284c5008759131211fc4f68007012e28d40b888d7047e26fc1988bf1026908fe37d85b70b723cfc1b6813d0a3e1804086870d075606a2088c47f13da1d9c02a80531426001c2db8097146a28dc46b85270221063e3b38055012e28d451b847f13da014c509800711ae1a4450080b51466149c2db811181061ebc01386fb17421b241b6408388fe020a029c1111312063c3468a3b062628dc19d805305a204444c487af1709044611f8a831402044451b8547183a288a088c547144604445a3802f004d08fe2a38a23047e2d1c088ca33016b1f1405a4007800e284c0888a83140205c451d824f0cf628dc13d8a3300260b462a38027057b348c511427b849e19ec51b8007142604445418a0102e228ec13d89ed066e2bf4511845f18ea301c51c427b800e284c0888b8513122a0c5008171186628ea127c007142604445418a0102e228ec5c289890ee21dcc2cb833704f628ca088c1710221063e19d824e8223001c5098a3b0f8a151c3d78a331446009c5a3898906760c4c0298d23146d014e3b38a0118c6326a003c0071312025c51a875915662802003cb79137e0cc40038a330f8a04443f0877505f2121a003cb79137e1d9c02a833100a6001c74b82d10f5e27b40138c331402163c09acb471445014e5bc89bf004a00640c78b79137e0cc409a8a2317e2280402985bf0ece015420a827b986627b209ac053146e17fc3b3805516f226fc04b8a350ad6427c686827b1401014e51b8b79137e009400c876700aa025c51a80531446427c50087e10f5e063a029c76700aa2de44df833117e2014a017c02f0269025e24a80970f8e27b204bc495012e08fe3d78026812f025c0128d0e812f1e4417b823f057a151c04b423f85ee0af411f89a5092a1f14519876700aa1fcc500423f8ece015409a86fb146e19b411f42f7887628dc33684370de204d466086d705ed10ee3b380550df610de3c884950f8a34345fc40838ece020a20ac4150269094642f8a3c810728f404180b5826a004c2408d0f004d020e51e8135090228f44f68d0f0032009c1cd8083147a04d45c089bf06ca01545198d2d134a00bc51b8d891312164c5578a2304a228044b680b4886b2bd466b441d846e3c1a20cc15d111e1b3207ac0f505120aa437742518206000480387a8823b094408e43ff87fe0532207c081109a0bc21ffc23707fd1036409815a881706a470f40658ce20192204c0df02f50ff64df8f0f13ad0fde7618e430e4e1c9420543f197ca088c32743e9946e071e5bd8a0080e7071c09e4051835204f2018c03100a201ca1f1c0511a310566018805102b103c6018805101e1085601880510429097e028825e811b0144018808c810f00c4028808685c7014401882e287ab00c4028844e870b01440188384841b014410643d3806201441e942d980a20b621cac031072908d60188051046900de0288036879f01440188ce2877700c41e743b78062014473b41ed806201440f643af80a239ba145c051051501a6018805100d10eb601880510ba100d6028803100690e7602880311ce504e6018805102710e2e01880510e8d07ce01881f287030144881437980a2215a1b6c051006223ba1b5c0511a990d5e018805107390cf602883e2864f00c40288710863b00c40288e9e84ef0144018827685ff00c4028861685f7014476d405780a200c402b42d580a200c45cf42bf80a2372215cc03100a2307a158c05100621f92157c051006225d2151c05107f90a6e018805108750a4e0188051081d0a3e0288031051d094602880311c8902ee02880ba844701441ea421780a23542101c03100a235f20f7c051006235fa0dcc0310371074e0188dea839f00c40288816839b00c43ef41c780622a4a0dfc03100a229ca0d8c03100a2201a0d4c0510062319a0cfc03100a21faa0cdc03100a21ff2040c03100a202020bbc0510fd1057602887fe80c30144030415b80a21fea0a4c051153104f60288b86824700c402883b6813f014455f408f83360572042c6b90a1a045a023c04714a900360428f9b0019021635c850d0bf2045c0478e5480bb19f40424039960e027c2a48039007b0e341c58f868073027c01c838d007a0cac02e877d13be38dc5a481eb01ba36447bf8a4e80bb027c01c877b007b1d9c1958a4b0dd200f40e2805d024500f6374838d065600f4091c36d169100f601e8cd714a903ee5c082e6813f0cac1c68b4901ba3e1c03740398f9a0e3401c832b039e32d43c38409055e0bfa04ec67d013711d410b40998cea2dc41668afe811315bc511407b878a0d6c03cc1491f0d01de19689c080ab28ec0b88a3c805f19ec38f802e80a72fb4500402f8cbe0c9c19e401d80a200740178a9a80a301442a4895a80a30144044815b12e5014604489730132048c49f867b0222014c028895280a7257c1ab8123127e02244b983130a8e24ec5a3895680a3048c49f808912e6026433d811112be026c04f805112ae0afc3074051824624fc044897300f601e403b805500a2014c15e8bf1040631da04cc357024624fc0448973013a026c19b81a912950226029805500ee01e403d80510112) (q (ReplayFast.packedGroup 6 0x2640628a3b026e3bb451f4137845a27b4176809905c234b41ef8363034e1e3431086bb041101e611681050132070429d8535026e28fc1708c0f00f104de773840711ba0d846678c8f07960e5a03cc77b147201e424082a480f308b44f681c10a7628ec170877b147214d42988519013218740e683db05be01e409b814c80f306943be89d71a9601e20e6c3630f1a1aec3a086f1185605320e0c22d13da165404c86210c3e069c3d98a3f05c21dec1ee8a3906c63e1c0e0805c8133026451f82510efa0a5204cc2591446026412887bd039a16fc57f83e8813308b44f682510f7a101429d81f10132269451b82290c6a0a52128c22d13da094451f84051476096451181cd0b7e235c3d98d93146e15bc56d846505160b5454a89d7090228e2128ca3b0b7e08b44f6825118a628da128c22d13da096451182510b7e2d8a12cc259057a096411689ed01560a5669e89d684b3177451f8d0f045a27b42ee8a3f074e2d842ee8a3f045a27b41d385db04b209442df8bf905820a1c14b41cd84a216fc11689ed0732068c14a809305ae0b4c0e682b7147e17f4160cbf9021a0a5c51b8ea3022d0ade14a87a107860a9215ac0a703890a9611689ed13ae02ac1a989be839b0a541cc82a50f420734500853b03e202644d28ab1146d07361288295054a1e842ee8a23056a28d41e189d7045a27b416682b7073216fc46b8485171a03fc07e81cd0582269433b83e8858308b44f689d71a220af665a89be839b380c3ae86bb015a073475b81b0856b0f0c36781c4854b08b469e83c8852b068c11684050799094637885bf04a228fc2ee84050e5628dc51188d70ca20a2c327427b845a27b42098d4904bf26fc05589d684a31bc42df822d01b5093e70881c4847f0b6c0d18515000108b61a388b50389041e1dc810684470384181417f89ba288a0a2cb07147d040607e822281870e940df40ad9b660c82055c39b172207ac1b2830b01560d1477983dd07b637844d282e50efe07140808a3512661b5c6e186710d1228dc50080ad01860d3a056c16302fe02b40a28821103a066c0438aec8203058c1b288d703ea040414a834f02fe02b40a2881f1042206c0e6817705b210a4317410191ae2114421883f02ba0b64317842907da0732055ca3b06ca0d145cc839b038e04d45c8830b0c6a2e3477983db0016091405581150201076e3a48743053e135c0a441c793ae0d9439b81c70b7e344c61781db146e28cc1cd813502ae2ac42e08ef3081e0f6a0edc9d70f923d743bf8a38838f071c51987c91eba07120e3c9d7038e15ac0ed4207813a28da0edc9d706ca1cdc5c8830b1ad20e6c31a8b8d1de60f6c6c48245001602ac080c10105e2212c40c41c7800e0d94182839b07a2235c511839f17220c2c31a83db03d636d410e81db048a002c16f89a503da08b40e341e383aa0aba0c3cda9030d075607f8323031f06342b841838ac6417c0684175820a12145108a3f0a9e265c51880f7139a03343258cef1c66413c4648573031a06c4434817508d500ce0198e311aaa0f140e240338cde1c7c02e8f070cbe0f1411b8032820b111c08285690cde111c32281910306334c0f186650b3a11540c2c5490696363a082c191088e334c33786450306078c57b8b310ace041422386e50ea2037c1ba41058ace0644223866f0c8a060c0f58b3109261bac0258ddf16e62ae40824183888e0534105864482e3081c338895482db1ecc64c40e98cd603a20b3c3c50786000438d86d11586143435a83510f0d04d61d281d507b9049639d808707b6060c1f0411182924062072c60707c205b41dd40b99a1611da05bc43d138d02d60da831c8163112c003409b833e21f204bc52900c221f2039cfa3022d01ae30283e080ab031c0678072809b0f04058402596a222d4012804d0dae29ec36e803d01c63de4152404d9f0a009637488b5004a15244048b511eca1aec2544025854e009201dc38f07f20fd45ee4025804a01344048a3f16a2202463a88b50dd202e402a80470d761e34035838f07f20fd45ee8fe0804b202445a86e90a8e00ec0128dfa807728b424b8a46804b151c0898b51004a00ec04b8a0500aa02e450040978df629f41538b4f144d00ee01d8a4c804b22d41e8809711c6290c5038f551452149c5f68b4302ce3ba40128703037206042b840258ae241a46ad8024812f22d437d8097217627fc465857115b62cb447e809e812f1bec45a90b10df620245a888b50dd2348c5d086bb1eca3fb201dcb510dd2015466b869b15ea112401d8dc281070e3405b878c80ab1b5c32084490869014e3c18179056a01d416484e90c3e065c2a5814d00a6397458380e480a7187c0cb817900ea106c0708125072e0f9c1608ac719f500be53d80df131100ae51f83a70bfe1f2451d82ed07be061401587030e020ac2015c2ed074e3b145ef8d370646342c26b84f304bd001e00387af010500960c083e280271c040df4007804e1d9c02a8097000e269451a8d0f004a004c4df89ed03f60c02009c76704a1001e0158027000e28043ac8989016a28cc009867b168e026c511402b800e28043ac802b1311001e009802f08fe27b405a8a33004e1d9c02a80531426001c2db85b9012e28d446b81110b8e17241ea411188fe27b405a8a33002619ec0888bd3131206dc3b38b4300a9044601380b508fe) (ReplayFast.packedGroup 6 0x195a00ac009005a37c4038802d147e00bc00a8a3b0dd21b4435986f101b5005651f87371a1e2a9c65b90991c760e1c00a4071805a0a24689402d80e226fc04289d7005e28dc2a38a23005a20244f688d715b61eb4378838a810b0a247874071805e28dc03887b1147620244f687910d3e02ac4eb8aa7196e151c378845306c6193c511817d21c2119c0cd878080e312045c089d700e226fa029c6d700a501c6055880913d9014e1058f710892370a016c02d196e42640ce8173002900b6016802f0012275c03880850f3a014a042c5151c7617e2038c7151a25014e4048b81022227b2016c017010a079455389d7005a143435880530f4e202453d878313da0dec08840538012014a016c009005a014e2a385f2805b2a9c4eb8017010a0a140178a37005a06740cb81e50b7e08ec3d38a2300a61ac4263807110123e1c4f68b1717b6243c4c4876f1349014e13f88090dba29ec3c189ed00a605ea017c017018e1c7c0478ccf010a079c14280a70cc2097411d847d1b6e3f54017408f818e1c7c00b80c5018e1c7c2a38399189203d409b86b9050a2a8c04783f308aa202453d8783078e06140ca8408826f031c38f80170a16045c23e841703ce0414330802f805e12642b440f58672031e0638399001228fc6c78df10ade1e6c22a8b64818f28fc00380091a1e2a9c14484810e263b243ea402f817e28d400b871f005e333c2df808503ce0a1412e86690cc208ec22a847d144619f44d28c31137e088c2ba402f8e3e005c01780c5810a068c0f3825d1b8100be01789d7013227b405589bf01c226243fb8d8e81331ed4624402f8e3e005c0048a33154e2a8c1448399077a3e3428580850d6627b45948ccd014e1d5c11b8a3b134a37f401740738f622bfa015c1eb0115002611689ed00e626fc05589d70056026400480f501b21ecc7218b291f19002611689ed018a01cc4df80ab13ae00ac07a8737013200244c4858d07ee390c761901b07322a248078322801301cc4df802b001235cc5bb40799e7e031a015ca3f045a27b4062800900e626fc07a856b0e6e17fc1d38ef31ac60c8c01589a5026e28dc03c8157021a16240c58a01027e0ac209bc00900e626fc07a855b0bfe235c04e8a01018e28d476a80d8818f10c45c785630abe031c0ac82fa805703d411689ed00e626fc51f83a7018a20dc51b82e71d3a087419980ab13ae15ac39b848100562fe437882c105120362039c16300e60b9c51f83831dcd01ce07a8137134a15ac04c822d13da0e0c1fb8481147e00ac06c855117f20a2465b86f100e504de0c78a35026e058e4eb877d147e1ecc5c08c6a826f04dc51b8243060a08b44f680c50012156c1c1857b178a0c5405f832f182e262486280f3161a0e6405c8f3d0c620e4c0568577037d03ce0d580f3023104de07a809d140204dc51a8009018a2e2c51c8b810f66058c6ac8008826f08443388413126601ba07ac137137e069451a8413147e03d42668c8f03831dec66b8a38834b03d400480c50d8e2eea07ac1c10d760024511822d13da03140d28a3501ea3af40c386311a0e078a0e0c137137e23740b141a5826e26fc0c7c413147e1dec51c86d702c505b61b18cd682c72cec6894137845a27b400480f5018a288c75e80ab13ae17fc1918b95156a04dc2668ebf1a96058c06488230f121ecc51f8ec703520b947ad4163845a27b406280ab13ae04dc2668d4b0012288c07a8ef3064603f45ca8ebd132a058c51f8ec70ef606fc51c8cd711ae28d4363838482c7002411689ed018a288c09b80f5064603f475e87b304f628d43638056826f002411689ed018a288c07a8ef3064603f455a8b951d7a1cdc04c85ff11ae052417d88250ac206ec1ef83dd132a0c741838ec71b5228fc3d9827b01160fc46248a36822b06240c740f5845a03d43d984a2822302ac4df40f58732026407a87a9147d03d611682e0819f417c067862d0619038e6b184cf01be02542b0828f006a18c41b7836a812b157404a82fa81bf157c31981fd05f5002606f89bf1426002451f8099045a27b446e8ee70f6602ac4eb8361070e13a430f86250b32185206fc009147e2374773816d07060712004c77b147200244df80df14f603d206fcd0f026e28d45098009137e038c0388f710d7630345e24009845a27b41d380c5026e28d43bd8a39142600242ff88d701563cfc19189d702223e1c06f85470605037e038859901be3dea088c32306c6352c1ee830b026a133408a8163022104de11689ed142604dc4df80ab13ae1dec51c86d719ae05e61b18d4b0612112455d41378ef628e436b80f59676343a062c22d13da28ec69e89d701560af2004ca130132002451b80f5018a28ea07ac22d0b2a01e451f80f50de2026476140f58c9e1e8c3288455134a08c46c788fd08ce235c11689ed0b2a28fc6c782d513ae17fc15c83a5075a2f6c4c4804907ce0d8203cc9ed05c21bec5fc864f06460ec42b68a2280a71cb40bc80e303ae097a004ca130b2a08b44f680090cea19f451d89a5034a0e6407a4009942601e40e0800900a503d609b8d2d1ae628fa029c22d0b2a026446e8a3f07921dec51c878d05fa352c1e6819519790026116810500121e443bd83c914722a8436e80f5029900262a38595147e3b9c3d98053054a00242b441c1942602640624079942601e44d281a58b2a))) (q (ReplayFast.packedGroup 6 0xc441a1878d0f12037435d87b11f0e2c1451d808b146a0bb46268eaf03f22e740e940b5805a1584509409f8292363204cc6fd15a50216304856f09e2085203eca3f183228ec042898900fa269400689ed05da002451988d707362e7431a8e831d8a08941b381d31a6e3cc43a54085983228ec0048a33001a27b446b81b701062694108831b19ae02fc51c839b0c6a2e3408f80f3132a0f7c10e80ef007e0b7c13586710d1228dc500822f046a301a041c00d13da0024519839b1bf901ce22a8f2b014e1e7c14683fc808b00344f6800914660bb45ce88d703d6082c1268253044a08a406c8a230b8206fc0d487ed008a2aa429387f300e60f3c10b86bf0c2206d400e407385d62e741bf8d3721ea13fc1268229079d01960ad83b71026060a029cab3015e01141ec8252805b00b40a6404d8e3e0fcc17e86b305123cac2858141082e0194660402f985e03a403940158e2a1ec40b387a6801b005451b8009013e013451180b5001a024c67c400d801a005451b809f009a288c05a8a3f1a1e0df40e0400d801a1ba451d400d946a005451b809f009a288c05a802f137e002402989a51c4228e404185f908f61454006825c8107005451b809f009a288c05a8a3f1a1e0df45f040538e6e005451b809f009a288c05a8a3f0132021437882970efa275c1be8053196e03140488197018e020a062c015146e1cdc0048a33000e17e472f805d024209745008f4904ae33645a14085802a28dc04f804d144602d451f877b147203140268a23002a28dc04f80b5000e28fc3bd8a391a260df40298737001202440cb8e9501060214063c4790cd2078412d9064818b002451985f900ba14542868a011c3a1ac205acef50475013604f8099002a28dc004856b0be61ed405a839915fe1e9c1328a3b0de2100c51c80c5018e28d435e8743134a0b7c026817e818f027c004856b1ff617ca062c009013e15ac2f987b5002a28dc05a839904ca28e457f8a3b005e03144df40b58012005451b809f0ad617cc190821d016a0ef41e081030a220ad205ac0b5005e26fc0048015146e027c2b585f30f6a2bfc1328a3b147203167108ffb146902d600a8a370012027c2b585f306460c0c3da8099134a0cd405a87a704ca100c0e1814b06fa071205ac015146e00242b585f3005e26fc5198321043a0c8c07f8ab507a2235c1e0823f02063c1c2888c3d146a198c0538a010cee28e451d883b0e5e373c5a18ef707c502960fd8036813f02d401789bf002a28dc04c80a5147e0ecc04f8a23001228cc87e877d13ae0df41e888d714761dec51c8cd7146a1e347c386bb02be39a40e9860f0e821c045ed81b8817b074c1f1860e816b005451b80a5147e1df467689d6813f005451b80a5147e1df44eb809f05cd026600a8a370b7e029404c806e814b1ed477a8b29084d02662df8015146e002405280991a1902962df8015146e026451f8d0f013f0df400a8a3700a6027a042c6ab1ec9020e65b835b06b2054c143895c80a70e640838b610665005601789bf001228cc46b805306fa0054509808307320ef40838a3f09de1dec1908a39045e08c404285c91bb2080c621808e810b0e641be83e50219020e0298083010a014c1be809f996e0362047ccd71469021602980851c220424037408580a6020c0048a3b00a60214708814f147d021600a8a1314460024519816f00a60df41a2802f137e0f4446b81150246021451f87b515ba28d43288381058606fa042ca23001228cc1e8811500a60d1409188fd02de235c649809f0ca1005600a80530107384403740718862149c568862f03f607f42af849107a6085c7844063982e04e2029cc6914722024689403d8dfa0bfa00ac015029900be017808300a628e40178071147e00f404280d91a260e3465b82890772041c03180bd066502160048a3314460c0c649402f80e228fc0298a39005e28ec51b86fb08e601c451f8085146a32bc6874085865201c451f8d0f0af62032038c05314721ed45c040538ef60512017c38d07c900b600a8a39005a1dec51f402d802a00b412789ec805b00246c78015146600b401789bf097a022c0f581c5178a02fc070851b131100be0168a3b001228cc6c780151472156c00b80ab13ae014c3c683631a9613340388a3501161af4155883b1c423cfc0f58421134a00bc51b823703d243f41a8830b055e346c0da816b0996184428c8aaa80e302ac4eb802d00a605e43c640539476363c00a8a3900a61aec0388a3719ee42345008161134901c60048a33020a28045d08aa90de210744d24053801228cc05589d71476363c00a8a390ab6235c51a808b0d7a0aac41d8e211e7e07ac4d2802f146e08dc0f4819921fa3abc13986ef035206fc266813d10e20dc40da8bcf06160f84353816b0e7a1842017c6f30ca233dc10e80a51e6e07a2016cd8f1e0626fc6a281c6802b363c016880913da00541cc802f146e005c0048a3311ae01c44df805317023c0c56d8a350f3e28ec04289d7011e0794062878d1ee20d8c26683dd07b60e7c05a40c594f61e0c1bd408f9702045c1aa8c130d761e0c31881eb06f502161448b3b1f12018a038cd8f005a20244f68791002a0e640178a370d3e002451988d71c4e02ac77989d7113a202c09e82891f1a351425b8a3b146a43f40438d5a805b28fc00a8399005e28dc0048d8f1be2) (q (ReplayFast.packedGroup 6 0x27c26d81a8809b005451f80091466171c3cd8da90e16081c5114045802a28fc00689ed00120ecc0ab82071a1900ce1b88e2706161e5c700402d802a28fc3bd802b137e002451988d7005e00b4509402f9bb2345c5bf843115a22acc14f8b8f03f6085c1b587ef0a4e42ca00ac00d13da00ac4df80ab13ae00546a28a3a802b005451a802b137e00344f68009146602ac46b8f3f005e20ec35e863103ea00f4019804d009e04f41558045027606a2027c00914663bdc41d404d805626fc00689ed001228cc1b88e010615011641f886f04ea2f3c35340338066005451a800d13da00ac4df802f0d7a20ac2df803d0c6207d4710883b1e7e02ac0df8081108221c441e827509a21a9c37886f304662db201ec6f912d100be00a8a350f2200ac4df800d13da002451980ab11ae202c44e802f146e00f416c83711c4e06d418590e107c204940b5873f0c9e02ec306403d805e28dc46b8009146600344f6802b137e005451a87910156202c44e8f3f10f202640df81af0066371c305813d02d60dc4185403383160634191402f91ae0024519800d13da00ac4df8015146a1e44055880b008a26944008873113a28e479f802f006612d41f9803d0d761344317404583f62ffc618830902d20b62019c791001a27b40048a33005626fc055889d101628e400a8a351e7e235c0178033140200f42df8ccf0732389c09e82d9123610bc26f403d8c1211b448d813c80671c7c01589bf001a27b405589d70cfa0174790865f078a288c22a8e5b199d00be01589bf001a27b40048a3311ae147c2938525140204f402e8e2702fa0e8c0df40158f2200344f6802b137e02ac4eb802f0d3e005436b880b113a28ec019804d146d00ce36b8009146600cc4d28045007a149c50081ff0d120e2450940458dae00ac4df800d13da002451980ab13ae235c3c683631a960c2418584cd03d605ac499813d0d120a7c1758b7d140100f60048a33001a27b401e86090c220b940d781bf010e209a01ec00914661d2c01e8748806700ac4df800d13da002451980ab13ae235c62f82ed0f1a0d8c6a583e1099a06d409e402f947200bc51b8033134a3a347608a3a806700ac4df800d13da02ac4eb8d451476090c51c802f146e00cc01589bf001a27b40048a3311ae1bcc54a8029005a284c11780450d7e149459e40459bb218ac0ad883104020592019c02b137e00344f68009146602ac46b86bb160a1b840af8a3b180e1bcc04c8b3d152a00a4292813d107e21bc0ef84110d4d00be0278b0502be00344f68009146600ac4df80ab13ae1bac6a586bb147200bc51d8045134a19c446b803308020bac039821d04720c841cc8359046e302a039c6650cc22b1c378817d03a61d02027ca39005626fc0178a3b008a2694338841e806728e401589bf005e28ec02289a50ce200cc35d841e806728e400689ed001228cc01589bf0156275c0178a3b008a2694338874316fa1bc45008f071c62197c01982371aaa11bc1414045805626fc00689ed001228cc46b8c5f05da2e7402286a10df231343ee81d2808b00344f682ed005626fc0048a3311ae34dc5ef87f301ca1aec5008105093a0b2a015c00d13da00240038305005a284c01580c50f2201ec4d280b514760bb4063804f068a2f1418b81eb06860934089821d045228dc03e80451e322d5c10980d901120d74039407d80f6269400689ed016a28ec176802b009e2f140f5824d045228dc0628a350af2022c318871f166d013e062807b134a031c00689ed016a28ec17680070f2200ac4eb81c500fa18d45c6839b0106243c10e80ed07be262451b81a70e3e029c4948661009e04c205acf03018901ee0628009146600b45098305001a27b446b807b01c2157c2b185b70b72367406d8363016a0f741ed8bcb036e28ec06882eb0819036e03d80e101b61e340e286bb0dae03aa03dc0c500560c1400689ed07320e6c1d183a507fa275c1c18bc503d6084403d8d45011501ee4eb87910d3e01ec143889d12ba13bc0df40e1805a284c00689ed001228cc062802b11ae0c8c07680e106c60e0c647813507ba0f6c0e28c69099a069c0db81b5170226243d8832f19b604bc51d8a01007e0bac18e84310a4e123c20c896481c300b450980c50f22036c4eb807d146a10c450081c517021ec451d800d13da00245198323064200ac46b831b20623f3c0f589890606315c0db80ef1e420f7451b8369045e0eda06dc02d142600344f68009146600ac18288d7068a2f147e78211131228d40db8d1707ba0f7c14c8ebb054503160038009001a0312015c0070012003401580c5947e344c03780fb1eda1f5205ac383191e1b740e2402b817e0024519802d142600344f68563084202d42dc88d700560314197831113121e343c481b70a361aec3d88119144628ec07780d903b2036c51a86d71c7e308c51c8a01146e149c59e40db8c622e941db40c5805602fc0168a13001a27b42b18421018a0d8c1c181d113ae071475686350736322410e83db146a0b7c218826700922802062c78d062a1aec0f5821117b100ae00689ed001228cc05f89a5018a031c3c4831500561ec40f580dd147626246fe8e89036e200a063c00d13da0d8c1c189d7038a3a0c5c087b1147500ae3c683151f0e2c1458d802a818b2694003802d142600344f68009146602fc05a85b911ae) (ReplayFast.packedGroup 6 0x1744fd8a6314ce29545188c1103d62f1418a862f0232049c096812b08420cbc4d98c4d0a32188425585bf1501017610d83a70d76008424285ff008a3d0402e89cb16aa32fc0c3877b201a3af44d68bdf02a631343818ebf035221dc0a2405d87960e0c022805d02322f1410280e080bb19f41978fcf00920c54796805d0566035c396846f087201ba03cc38302160364144834880e7046c07980f101d60a0408a8001070e001c601402181b60082014c3a30351008603c8a31008a299c50780290042049452e86d700e63fc44b686b080e701e453380290042049436b89fb1b8619040f58073042227345c880b513c9049609a804513f602d47f98671136605b4696402180f217fc0228a551442299c0108a0e80f300a403c89e7024a27c42ff804513d200844fb4135816a0cfa03cc3a700f103ce3918721026a03ca0b0c1a9063a0b643a1413581e2000203cc02900f2049605a815080f300a409a80790efa1e6c4ed85bf0236036c56a4079805201e409a816101b617fc2678021119627fc76388f51d7a025e0f9831d0d92025c3a44021899e10c45598b7f15a2417c2dd86c9004204920b0c0db008a27f45088a7d20e61e6c50c85bf0237046c079c7230e420004079808f01ca1aa46a7413581b604d2085c10b01b23e8c14482ac828b0b64294831d0e9504d6022802900f2051409a41518efa06820a2c5ff028a05640a8903e82b3054c7f64151802605444414155870e04420a9c5cd1da1054643f84311566133c82f85ba829f0b6423b8148822b29ec08a41458de2046a09ac6f120e6046e14080b7816e03946a5811100e903760728f7080f340f46128079005102de55180e080f3011403c80b58dae1e3408b80e51a9501e634f8a0b143a29442188ebd0abe294450588eb15a23eac48d8d0706d5013e0ea8a6f007b013c3874029838a036c01e804500f227344fd8a6314ce283c05a8a31144223cc2ff8d6303aa02dc2918029004e052417d882516f206ea05bc6f90d42066c0d883ad10521fc45ed81bb004e10b475f8c4d216502d65188a0f08b614742458421026901e608d8079008a00f42ff8cb90ef6086c4738a0914be286c5158d63016a1e341b18d4b061213340f586470c861084338855f135a317c17d40b5808a286c6b18ee91a921aec5828783000e18f40a08ef303aa3abc0e58c8d02f610b45dc403d80f202dc5338ff7146201145078a2114c627ec1c18b3b01de1aec3768b05204e00f40ec8ed51e320b1c05f80dd030e158c05a8996816f02dc08dd0150ef6372a077c145167502de05b8078816b108c05a811a816f01141c18b3b0dda2c14003902700ba3b5478c831501ba021a03cc5ff008a03bc03c40118c622b440084079816e053c3bd821b16ce293c5048a5f1436358c03c414f83ba3eb208cd0b9218a3922077c045201a0e0c3c686bb0c5e07743bd8a0916fe286a060c0c101de04620a6cd490389052e0c3862f1dee0aba0a3c77d20dd04be3058dc7025d05160038b048283264453180f705e504fe0a480c28277089c4e74137826e2cea09cc00706bd04de3c48b1b010504d639b869f0dee3fdc5d387411a6e295435d8c21136504c661084491f51030e1d180c2825f16f4092c1771101048e07286b681cf039c358410d8b22012449e810c824316e42db837302ee214a08fc5b71c16159208bcf0b01c1004e381801281d31c8407441158d62039403a4111800e075c070410d8b2233aa084c4b901c102ce1c880b281d303a435841079dc6170c2938dcf16862d54774857103020f8c22e81b8820b09a45334103a18a01761af8c0300b9032e2dc80ca80f701ec00a877b001101460da81af00a1040651586bd144d003e0078a1c81ff3b1416c8b7c81f71c1c57640f58e86135c3a440c585d20b8a02dc5c30189016602d8058800f054400340f382aa001a078c5d9000d03ae2ea800681d3130c00340e7898a001a072c4c1000d0386073800681b7153c00340c795de0c9a062c6fb06ad016602c820c806b00d42b040bb8042076a02ac0ff0201007e00f8054816b2d34078402380460eda058c021075d02ae2a383fe814f1a24107409980060a82047c5b5000d00363be800c802b005411e408b802a0952023c015008d022600a8f64810f00541a14083802a1f5203ec0150b5501ee00a8a6080e7005434d406f8a6a12b2027c19f1131006635d89fb14ba26cc5318b1b211a299a008c0111415005600a80190ece1df4027405d83ca051a027c0030011005602280b08007000c00a40458a92001a016c1af07560f72015c01f00420c3a013c31d07c226541b78050801b00644f14009804e29a2003c01500de00ac4df800d13da001c00480ab13ae00b451a86d7008a3d92026c1eb1b85011600a806f001a27b401589bf0156275c0168a35008a0a2402683631a960c24212814d03d624cc6e18ff1126a3522026c01500de00b40474045802a01bc36b802b137e001c00680090d6e1acc28784171b8619040f5830906c62b743a987d4805b002400689ed000e00ac4df801500de02ac4eb802d0faa1202016c00d13da00ac4df8ea5002a01bc05589d70da200b42668d4e805b1cdc0168009146600344f6802b137e005451f80330ef6235c1b58bff134a0b840048a33001a27b401589bf002a28fc01988d7027a1cdc5008045009a)))) (q (q (ReplayFast.packedGroup 6 0x20c0458b81003a171c28f83d6803b356c5858bf90b920cb400cc3a700bd004e016800f01161c0c38086f10042013c00b8083002600641d38b8113863a747798e27043a01d43348a0508aa149c245848f09b610b400e4019801e022c010801701060062013c017001e020c5c040198e061c041d38b8100321b24363873b07be2d9c0284019874e1c0c38086f10c9618dc056805d0f263b7c26783210c6218bc191821d1a0e008c03a805101f2009c4dc4013805a003c04587030e02008402780170106004c51383a721fa3b8c75e8b8118ee3bcc4e140139616003c04587030e02008400c86c90d8e1ce426d801300e3014410b86108033003c04580210c6e1c0c38083a7015a1e4c76f86310c5e0c8c6838023003203e40d4404f805a008400b800f0106022c0228a17009e01be46783a717f22ccc2e48b811376356c02fce27004e0c74124404f808a285c0168045001e022c00b8021009e1c0c38086f1119e192c1d3805f13fa3e4c26d81a901fe1cec056805c80bf005c007808b008a11d403a877d171208744e98079019d017638187010a4e2aa426d8081107a08cc74e404f809e284202dc0510c1d013e37885c30efa274c14087030e02233c1d390fd022a004c0d4815f029e0b6402f814a805b003c01680db122d00b60168045001e008450e86f114a223ac00b864b0d3e022c612804f043a0b14334807508aa282c62c84f51f42148401e8d0b0b923b7c1b5404f984a0c82016c0170c961a7c0078247145a15bc015c4fd009d00860078e3d0115006676f813d0b6e375200bc017001e020c0a6401784360714007808b003240545788f41002e15ac71e80210ef6293c52b865100b2193c6ad802b138e358c038838110ce00b41d583a90f2e074c1eb402d94a62ccc2e4831d04320f7c301855e8057003c041838305ba04da010c0451eb1005e007808b00323d0457880170e9a1dec5158a4f14ae170c76f805a8033071400780831a92003c044802b001e011435d83cb0042022c00c8cbf201a022c65c86371c7a1dec017809d141100ae00780831a92005c0078083011601140478b3b0f1e0d8c7cb821b011632e4325805d08a201bc0168c930b8600ac1848e9d076603f40fd81f503d9023e00b800f008a1aec1e5802100bb022c2d7821b15ca40344e5808f00ba3d0468b8dd91e7e061c87e82ae811f2d743ad8f411a2e37644a485c3073900860078383026d005e007808b008a32fa007c017212a003a00bc1c51a7a003e06d800f0042005c047809713f602d43378689210902d64f281b3126635044e6409782a2023e00780b5002f086c0e2808f11e6298c5338a31002e09a452e8c070ca22b6c384828b0bfe2e541d64017811e003c010866f008a28846a48097002e2c143c189cd02ea001c0e5817b017e34c2047c045011e40547ce89cb14922d5447e85cb0f2e0ae200bc38301de2cec1ad8c03002e3922047c00f004219bc6a485ff008a023c04b8b050f06057c003877b1972239c50d8a2b0c7a3bcc0a081cb02f602fc2b085630193136417d40978f1a2284165408f8706034c0778b3b161a409c60180178dd62c4c7d180170992023a03ac4750cd1003e06d800e80db0f7c7b783dc801f003c036804514aa299c5188a210bfe01d40c388c90d921b1c4f289fb11e60cfc75e87f701fa05240ad88251026032417d8b9901a2158203ac06d14aa003c03a804514ce28c45108021090a17fc4fd88f3067e3af40ea80970d8e07ca03ac04514ce28c45108da913f623cc19f8ebd03aa29bc05c8094801f0114007806d14ce29541a2869f00ea28844798f3f097602de267880b027901d603a89cc80db01b40a84095837e06a40a482d9177501ce1d482e521c23b1407a82a280db0d1400785ff008a01b446389e913ee27c403a89b71e7e00dc25d84cf03ea0bec046406d801e1a7c05b80d701b2025406f88df144e270c47a8073149a12ec45e81f300da10641b7829f0611037e04a80d901ae02dc00785ff01be234c4de8d6300e628a432780e309f62fe2071c0e3075636543cd40e381c61c3443c85cf110a0b62071c2b117f1037e47a84cf00e601145aa8021090a17fc06f89c5117a025c1a68ebc81bf358c04b85cb17f1036606b800f008a233c5088073143222f447e833c81af02dc00780210df6025406b80d900e6293206cc7010df612142ff87930f2a01cc51488e31b4a3af479f856f099e037c0ad842b1cfd035e02280731431033e4d08bc71d1102de0078045143a02544e48a5111d61a7c2ff80e2812b003c03ac383167601d47c386ab027101d659d86df016d003e00781c480331dec527827d138d003e06d80210bfe011400c805d001e298c53386bd14a901be0808a2c801f006402285ff00420174532800f1e823e5c58586bb0bfe1b2436380cf05f62e5c01a405d80ba23cc4fd8a2114aa27347d68631086609dc2b08d63012901764e5821b1e821214806805d197e1d0c3a088f505ca3afc06b405d96aa0b3c6d18f3f099e12ec318862f05f60a3a00ccb3b00ba0e0c02283cb00de298c5338a55003230440f58bc5062a0cbc08c406f80ba0084022821b090a3d044e5901507961aec2ff806f07320eac1d48f0f055201d4266874101af061c205406fa02a17fc65f87410e8623d47638ebf05ca102a02ecb3b008a0f2c35d83830042) (q (ReplayFast.packedGroup 6 0xe3440681031691009e0028c7500761e32011c01f0043051c24d401f800a0df40888f86802f0014009c38d0919003e00788b50009003e0e28347000b000c002400b94de0f3a002c013000a007c0108023001640ec0098005003e0084011800f00163834341877d0169002e007833f000a1a7c0098737008a279446189cf13a627644da8ef31ac63a74191800b043a009c4ee8ab102ae08bc4cd80330d061e6c7f9870b090a005c101809f09b5009e3898b1e80471b445c081b301ba24d2010c013000a1b4401080050ec2004a010c0e5022d007e002869f00261cdc0078045004223cc4fd8a211496295400f8a5d00460cfc4f280b905ea243c1178029004e0d94267803507420dac31740279a2e009a014c1b506d20f72013c0b106d618c2011c8f30d3e0d147b689cd1bb2310c05b401f800a004c0078099003e009c7f04021800a1a7c0098737001e0114010802900460cfc839813b16ce38f43be89db136a2774005832106462ac405c8d171bb2055c117803306d600c43cd862f00ae157438580f903dd008e022800f00422d9c002869f00261cdc1a2802313d227bc4f889b7188600dc2678dd903ea0dac018862f02420e82011c3a7001e09e4002801300521a7c39b802b005a001400986d10d3e1cdc0058ab10646055c019879b0de2008a019c5c70b92066c0408819109a01b40db86031bfe1582016c00b01b628a2015c00f04f2001400986d1005201140108b67142e28644dd80b91c4e32b409781430f3606bc0db856f0de21c2c0e780e7043e02a2014c045001e00840098005004e41cc19f8b670d3e1cdc71e877d13b626d4005802f13aa367c4e84027800a004c36887130047087c0704021800a004c7b68b53002600147b6833f008a003c39b801f20e60c1471e877d13b6230c4ee8ab1064208c426780b900421e6c76f870b00a2014a010c5c70b92009a00fc013000a1b4438980dd1d01005e2db8fd0800b001400780130e6e298c522863d0016036c515400b8b86054c3cd856f1b5229bc0a1803c800b0014009877b13f6002c06d8a5d02ae23cc51880170ae215bc02a81d901c1005e52e8017136608a459f8240802f1b843418c8101c1002e00980050dc237440f5908f16760712002c045002e28840078a4b14aa298c4fd88f300261cdc0168edf004227340028a5d0d861cbc0ae8149109a002c0278023132e26cc39b870905e22e740df870701f6193c5f28a0f08aa118c34785910092007c08784ae804703346c282be801728844798edf0d861cbc39b8a3116f605bc04f860f035e031a002c017004227340078045144227ec525802d1dbe004c0028a2114aa345c4798ea502921fbc0ae884d0e6e013c4d9800b0086027450781dd15662b446c28491060e181c0c9400b836e03045f78293171d001600b8021139a003c02289fb149600b45108a551a2e3b7c4798a311d4a04f4432856f0ae2192c0d6800b000a07d4324863315a218c42ae846b00fe0212005ca3101fa23cc7528149027a2884034802308c204a431981bf00520c1c00583208043011400b8a21001e292c52a8a63005a345c0e2830513f63b7c479801301b628c42b8856f209e03f40d68bdb005600844d9846118f60a6c019831f1ed1014e151815d1de1013e68b8dd9186207ec030815b019a18cc184887d0fe2013a016c0db0059013e2ae8052805b005c4fd80451442003c5258a551a2e07144798a31035a170401080771bb23a9409e81490352030c200832107be08ac301808c8043005c4fd80451442003c5258a551a2e298c47980130e6e0c141c18133004226cc016804f0b7206d475e80af0746026a027c8ad027e00ce1918321094a03f41108064805b044c28d80870a5900861218021132e00ae1978b5a804306dc07b811c802f3f7c022800f002e00ac0098737197e071413c877b1dbe239c527863d14ae345c3cd80b907661c2c558815d004100ae00b80db0c96004c39b877b145618f42b7802b0f35009e040802180a22134036401781b6005c00cc5c31395005e0078bb28027003c04180171a5e004c00b800f0106022c0228019118e27a44f789f713e235d44f98b81136e2cb479f801d0efa1e6c01b82c31bb20e040fd884905de1d241da81d2803b3cfc59685c70b921df401b8dd903ea025401882bb20d5006600980170d3e003c041808b008a009c5788e3d00b600cc0278019149a270c6ec801d0f360f5c38683ab0042147c0df81d3063a02ec62e401d9bb2171c2e487971de600741728eaf01ea106200ec1bf003a085c01640218b6e149475a401d98ee0c74834836f00d50066022800f0116005c34f8013004e38f4041805b0066013c5788d5b003a15ac0108d5b15e2171c2e480190b92171c6ad877d15e227143288b2f00b201cc04a81bf033e01c443685270432417a027c06f142d00ce71e8af1143a294452c89c9009e15ac5fc864f0b8e133c0178033188605241b58867043218ba027ca1d048e28b438688bd009d016e007808b002e004c041805b0df61df424089dc80b7003c045801701061df424089e0809f091c5168b7b1dbe345c621809f00b5004e00b800f010634bc009800f002e020c045877d0902273a016ce0b0abd004e06d801280431e6c1eb8edf07560ea428f81608027004c010804f005a003c045801d1ec62fe200ec017001e) (ReplayFast.packedGroup 5 0x5e0078011132e299c52a89cd11e601145108047019a0f4c74c40118022005c012800f00323f14013c0050656283437580888033001400c8025804a3d040128fc5000a0df40138045001e00a47068025002e00441e88089160a1dec0e4800711ce271c4d68a1b02f602fc185830d03ee04842b04029804a3f1400b8005002200a40248689066a0094007837d1a92022458281c9000e019c0bd80bf0ef6271c18681eb04e209b41f78cd104c100a601280291f8900b633881088053001402281bd06fa0d140078b67004e090c012801700220f4404486bb160a1dec0af81c9000e271c5048d3502f62e843a580bf06161c0c14c8379024210b42b24025803e40f4008801f008a005c00780251c1a400483d89b5005200ae66b800506c62bd41848445009900a600f8113000a0f444e8810701b62752012c005066a00a40538689004900a600f86d70f0a3fcc441907b0047149c014802319ad00a601f8263077e124200dc0050042335c57a844901ca006a011c00515ea0e3c1fc812301ca028c8678266802f005c00780db21d900760b68b76802f00440078045002e00747e28005071a2d5c01483eb06b6001c5828088803b001400b8019871a335c0084017801e011400b8e0d00320074016877b0056286a00ec00f008a00d200cc017008a003c706801119ae007c1b19004802f004400b800f01b6008c01880350032007201acb67131627048338a15019a2ddc5f785611d760a7406440318046003c06d801103223f3400881910ce202aa011c00f01b6008a012c0b319ad008636b800503fe04c4012401d800a3f143be802b03790046008903d003a004481f401d80220074002838d004200e41958031000a0e347be40318efa274c4e88ad104963612013c00f1c79007600881c5001e0044577800507a20074706803a803b003c008802102262bbc71e80350d3e00141e883350efa26d44e9802f006e133c6ec89d103ea07f40248031024231d41d0862f0d761e34013839107f619f4086801d02b20ecc05e4035854e0046008801f1e81004601a8f97006a00840028011007a00e471b837703d630445048ad1143500f61a28aef000a0f443bd8cb91f1e00da008c0350042001401e80391c6e0ddc0f58011037900f601a800f068a38f40028aef008a06f41e88cb9006e07d40fe803102420e8431786bb011100d6007815514f60222010c00f006a036c010403b936a254401b4035803e003c3bd8a451322036c5a38a2a80672ddc0908b78805b170c06d89ca80572d9c00283d10ef626444e383b316ee2fbc446829d02420e5200ec00507a2276c4f089b513ba1bec00e4029800a))) (q (ReplayFast.packedGroup 4 0x114510800506fa292c4798a0f0f1a149c1bf80d5000a0df435d8b0517421d2c0af81c9000e1bdc0bd80bf061a37141228203064206241924019802e00440058a63000227340078a4b14ce23cc00283d104860cd40228a21003229740828709152a087400d8a0f0d120124136826f03d60b7c65d83088037149c6f1852320d237641bc4019800a005c19a8001003201240b880e0803301140168000802f00440058a63000227340078a4b14ce23cc00283d1132e005c4d98e0d1d1a29740ba8a0f0a4e0dfc02280331441005e0078011149627344cb800b000218ac53388f3048601145108b77019a2fbc0f5829d002e29740828be5023e08044198dd902b9005e4cb89cd144203343388645084204a2005c011001e002c00f8fe08017002c0008011139a001419a802b0dae1e1400f800f002200845258a67141e008c7f9400b800200444e68997003a006c51040018022299c52a800f0002298c35e80468003004452a89cd001e23cc00283d1000226cc70680a48003003c0088a55002e011451081130d3e299c4e68a4b11e600141e88335003e27946b2802f141e012406d8a31035a018c68b8a5d0cfa0d0400c800b0d761b2416c80e907c6213c0008c7b017e070c0d48cdb01da38ca005c18700161d0a00cc24305be10045ee829106f1) (q (ReplayFast.packedGroup 3 0xe340058a5d1d1a335c531400b801e001c000800b004e071485080048017001c00880131366002c0078a671442292c47989970096036c51881ad00fa2f6c07b80cb0b8215cc22a8017141e19bc2a084b10122024c2848d54802f149c0208d5d018a10843a5903704a5004e003800500260002005c007097a0002003c011000a00041c6800f0f1a1aec0234001800200444e6800f1496299c47980050016298c00b8019136638347f0837d1d1a29740228a21003619bc00e80bf0f1a00141be8b050392001c0bd401d800a0f44186830b03d607dc09080a10c89006e00780110002002c00b80191fc2299c53189b3139a) (ReplayFast.packedGroup 1 0x50dd2000403d8001002a002400f800c8003000c0088a67002626cc00380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2156231 : (runProg 6 (evenMask 217) (s2156231,get4 s2156231 0) p2156231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h45 h52 h58 h59 h61 h64 h91 h105 h110 h122 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2156231 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,(R Z4104 u45 45),Z868,Z868⟩,Z1635,Z2437⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3746,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1039,Z1796,Z2685⟩,⟨⟨Z496,Z3945,Z496,Z496⟩,Z1213,(R Z1979 u167 167),Z2814⟩,⟨⟨(R u7 Z691 7),Z4019,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,Z2250,(R (R u61 (R Z3129 u45 45) 61) u62 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3446,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),Z4122,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1693,(R Z2483 u110 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3867,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1077 6),Z1839,(R u61 Z2702 61)⟩,⟨⟨Z554,Z3964,Z554,Z554⟩,(R (R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59) u155 155),Z2022,Z2844⟩,⟨⟨(R u71 Z730 71),Z4037,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1538,Z2266,Z3247⟩⟩,⟨⟨⟨Z161,Z3519,Z161,Z161⟩,⟨(R Z950 u91 91),Z4140,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1727,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z424,Z3908,Z424,Z424⟩,(R u7 Z1122 7),Z1886,Z2757⟩,⟨⟨Z586,Z3982,Z586,Z586⟩,(R Z1424 u91 91),Z2061,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z769,Z4055,Z769,Z769⟩,Z1570,Z2387,Z3300⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3639,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z4159,Z992,Z992⟩,Z1757,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z463,Z3926,Z463,Z463⟩,Z1168,(R u70 Z1935 70),(R u126 Z2790 126)⟩,⟨⟨(R u6 Z635 6),Z4000,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2909⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4086,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2416,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z4108,Z878,Z878⟩,Z1639,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z308 71),Z3756,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1048,Z1803,Z2689⟩,⟨⟨Z513,Z3951,Z513,Z513⟩,(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),(R u71 Z1994 71),Z2819⟩,⟨⟨(R u7 Z703 7),(R Z4023 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1518,Z2254,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3472,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z907 27),Z4126,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1699,(R Z2487 u110 110)⟩,⟨⟨Z368,Z3872,Z368,Z368⟩,(R u70 Z1093 70),Z1846,Z2729⟩,⟨⟨Z566,Z3968,Z566,Z566⟩,Z1412,Z2033,Z2849⟩,⟨⟨Z743,Z4041,Z743,Z743⟩,Z1543,Z2270,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,Z3546,Z187,Z187⟩,⟨Z957,Z4144,Z957,Z957⟩,Z1736,(R Z2593 u122 122)⟩,⟨⟨Z433,Z3914,Z433,Z433⟩,(R u71 Z1139 71),(R Z1901 u69 69),Z2766⟩,⟨⟨Z609,Z3988,Z609,Z609⟩,(R u61 Z1437 61),(R u121 (R u105 Z2096 105) 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z777,Z4059,Z777,Z777⟩,(R Z1582 u91 91),Z2392,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3645,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z4166,Z999,Z999⟩,Z1768,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z471,Z3930,Z471,Z471⟩,Z1176,(R u70 Z1947 70),(R u126 Z2794 126)⟩,⟨⟨(R u6 Z650 6),Z4004,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1484,(R (R Z2169 u110 110) u122 122),Z3095⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4091,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1619,Z2421,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z4113,Z886,Z886⟩,(R u1 Z1653 1),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z312 71),Z3817,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1057,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2693⟩,⟨⟨(R Z526 u91 91),Z3955,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1307,(R u71 Z2002 71),Z2832⟩,⟨⟨(R u71 Z714 71),Z4027,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1523 126),Z2258,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3491,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),Z4131,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1707,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3900,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u70 Z1100 70),Z1850,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z575,Z3972,Z575,Z575⟩,Z1416,Z2042,Z2855⟩,⟨⟨Z751,Z4045,Z751,Z751⟩,(R u27 Z1547 27),(R u105 Z2315 105),(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3599,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z4149,(R (R (R Z976 u28 28) u52 52) u148 148),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,Z1744,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z442,Z3918,Z442,Z442⟩,(R u71 Z1148 71),(R u6 Z1912 6),(R u126 Z2781 126)⟩,⟨⟨Z616,Z3992,Z616,Z616⟩,Z1456,(R u121 (R u105 Z2104 105) 121),Z2888⟩,⟨⟨Z786,Z4078,Z786,Z786⟩,Z1587,(R Z2406 u45 45),Z3309⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3663,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1003,Z1777,Z2677⟩,⟨⟨Z478,Z3934,Z478,Z478⟩,Z1186,(R u7 Z1965 7),Z2806⟩,⟨⟨(R u70 Z664 70),Z4008,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1493,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z850,Z4095,Z850,Z850⟩,Z1623,Z2427,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3427,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z4117,Z896,Z896⟩,(R u105 (R u65 Z1675 65) 105),Z2471⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3825,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1071 6),Z1833,Z2697⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3959,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R (R Z1319 u89 89) u122 122),Z2011,Z2839⟩,⟨⟨(R u71 Z723 71),Z4032,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2262,Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3500,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,(R Z4135 u45 45),Z931,Z931⟩,Z1720,Z2579⟩,⟨⟨(R u65 Z405 65),Z3904,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1113 7),(R (R Z1876 u5 5) u45 45),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z579,Z3978,Z579,Z579⟩,Z1420,Z2051,Z2862⟩,⟨⟨Z760,Z4051,Z760,Z760⟩,Z1562,Z2342,Z3296⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3613,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z985,Z4154,Z985,Z985⟩,Z1749,Z2626⟩,⟨⟨Z453,(R Z3922 u45 45),Z453,Z453⟩,(R u71 Z1155 71),(R u6 Z1923 6),Z2785⟩,⟨⟨(R Z627 u69 69),Z3996,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2112 105),Z2897⟩,⟨⟨Z792,Z4082,Z792,Z792⟩,Z1601,Z2412,Z3318⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3690,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1032,Z1786,Z2681⟩,⟨⟨(R u27 Z486 27),Z3941,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1202,(R u7 Z1973 7),Z2810⟩,⟨⟨(R u70 Z676 70),Z4014,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,Z2205,(R Z3104 u122 122)⟩,⟨⟨Z858,Z4099,Z858,Z858⟩,Z1628,Z2432,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z4105,Z872,Z872⟩,Z1636,Z2439⟩,⟨⟨(R u71 Z301 71),Z3749,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1041,Z1798,Z2686⟩,⟨⟨Z501,Z3946,Z501,Z501⟩,Z1215,(R u71 Z1988 71),Z2815⟩,⟨⟨(R u7 Z694 7),Z4020,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u126 Z1514 126),Z2251,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3469,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,(R Z4123 u45 45),Z902,Z902⟩,Z1695,(R Z2484 u110 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3868,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1086 70),Z1841,(R u61 Z2714 61)⟩,⟨⟨Z557,Z3965,Z557,Z557⟩,(R (R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59) u155 155),Z2023,Z2845⟩,⟨⟨(R u71 Z732 71),Z4038,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1539 27),Z2267,Z3257⟩⟩,⟨⟨⟨Z162,Z3521,Z162,Z162⟩,⟨Z951,Z4141,Z951,Z951⟩,Z1730,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z425,Z3911,Z425,Z425⟩,(R u7 Z1127 7),Z1892,Z2759⟩,⟨⟨Z592,Z3983,Z592,Z592⟩,(R Z1426 u91 91),Z2062,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z771,Z4056,Z771,Z771⟩,Z1575,Z2388,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3641,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,Z4161,Z993,Z993⟩,Z1758,(R Z2643 u113 113)⟩,⟨⟨Z466,Z3927,Z466,Z466⟩,Z1170,(R u70 Z1938 70),Z2791⟩,⟨⟨(R u6 Z644 6),Z4001,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2910⟩,⟨⟨(R u65 Z821 65),Z4087,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1614,Z2418,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z4109,Z880,Z880⟩,Z1640,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z309 71),Z3757,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1051 u69 69),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2690⟩,⟨⟨(R Z521 u91 91),Z3952,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),(R u71 Z1997 71),Z2823⟩,⟨⟨(R u7 Z704 7),Z4024,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1519,Z2255,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3473,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z909 27),Z4127,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1701,Z2541⟩,⟨⟨(R u1 Z370 1),Z3896,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),Z1847,Z2730⟩,⟨⟨Z567,Z3969,Z567,Z567⟩,Z1413,Z2034,Z2850⟩,⟨⟨Z745,Z4042,Z745,Z745⟩,Z1544,Z2272,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z188,Z3548,Z188,Z188⟩,⟨Z963,Z4146,Z963,Z963⟩,Z1741,Z2594⟩,⟨⟨Z434,Z3915,Z434,Z434⟩,(R u71 Z1142 71),(R Z1904 u69 69),(R Z2777 u62 62)⟩,⟨⟨Z610,Z3989,Z610,Z610⟩,(R u61 Z1443 61),(R u121 (R u105 Z2098 105) 121),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z778,Z4060,Z778,Z778⟩,(R Z1583 u91 91),Z2399,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3649,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1000,Z1769,Z2674⟩,⟨⟨Z472,Z3931,Z472,Z472⟩,Z1178,(R u70 Z1950 70),(R u126 Z2796 126)⟩,⟨⟨(R u6 Z651 6),Z4005,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1486,Z2170,Z3096⟩,⟨⟨Z845,Z4092,Z845,Z845⟩,Z1620,Z2422,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,(R Z4114 u45 45),Z889,Z889⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2467⟩,⟨⟨(R u71 Z313 71),Z3820,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1060 6),Z1828,Z2694⟩,⟨⟨Z527,Z3956,Z527,Z527⟩,Z1312,(R u71 Z2003 71),Z2833⟩,⟨⟨(R u71 Z717 71),Z4028,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u126 Z1525 126),Z2259,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3495,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,(R Z4132 u45 45),Z921,Z921⟩,Z1710,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z396 65),Z3901,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1102 70),Z1851,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z576,Z3973,Z576,Z576⟩,Z1417,Z2045,Z2856⟩,⟨⟨Z752,Z4047,Z752,Z752⟩,(R u27 Z1552 27),(R u105 Z2320 105),(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3602,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z4150,(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,Z1745,(R (R (R Z2617 u49 49) u52 52) u179 179)⟩,⟨⟨Z443,Z3919,Z443,Z443⟩,(R u71 Z1150 71),(R u6 Z1918 6),Z2782⟩,⟨⟨Z618,Z3993,Z618,Z618⟩,Z1457,(R u121 (R u105 Z2106 105) 121),Z2890⟩,⟨⟨Z787,Z4079,Z787,Z787⟩,Z1589,Z2409,Z3310⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3668,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1004,Z1778,Z2678⟩,⟨⟨(R u27 Z480 27),Z3937,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1194,(R u7 Z1967 7),Z2807⟩,⟨⟨(R u70 Z667 70),Z4009,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1505 u62 62),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z852,Z4096,Z852,Z852⟩,Z1625,Z2429,Z3355⟩⟩⟩,⟨⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨Z897,Z4118,Z897,Z897⟩,(R u65 Z1679 65),Z2480⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3854,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1073 6),Z1835,Z2698⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3960,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R (R Z1320 u89 89) u122 122),Z2016,Z2840⟩,⟨⟨(R u71 Z726 71),Z4034,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1535 27),Z2263,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3501,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,(R Z4136 u45 45),Z937,Z937⟩,Z1721,Z2580⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3905,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u7 Z1116 7),Z1880,Z2753⟩,⟨⟨Z580,Z3979,Z580,Z580⟩,Z1421,Z2054,Z2863⟩,⟨⟨Z761,Z4052,Z761,Z761⟩,Z1563,(R (R Z2353 u45 45) u62 62),Z3297⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3632,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z4155,Z986,Z986⟩,Z1751,Z2627⟩,⟨⟨Z457,Z3923,Z457,Z457⟩,(R u71 Z1156 71),(R u6 Z1924 6),Z2786⟩,⟨⟨(R Z628 u69 69),(R Z3997 u45 45),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2117,Z2902⟩,⟨⟨(R u1 Z795 1),Z4083,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2413,Z3319⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3692,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1034,Z1789,Z2682⟩,⟨⟨Z487,Z3942,Z487,Z487⟩,Z1207,(R u7 Z1976 7),Z2811⟩,⟨⟨(R Z682 u110 110),Z4015,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1510,(R u105 Z2207 105),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z860,Z4101,Z860,Z860⟩,Z1629,Z2433,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z4106,Z873,Z873⟩,Z1637,Z2444⟩,⟨⟨(R u71 Z302 71),Z3750,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1043,Z1799,Z2687⟩,⟨⟨Z504,Z3947,Z504,Z504⟩,Z1269,(R u71 Z1991 71),Z2817⟩,⟨⟨(R u7 Z695 7),Z4021,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1516 126),Z2252,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3470,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),Z4124,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1696,(R Z2485 u110 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3870,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1089 70),Z1842,(R u61 Z2715 61)⟩,⟨⟨Z564,Z3966,Z564,Z564⟩,(R (R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59) u155 155),Z2025,Z2846⟩,⟨⟨Z735,(R Z4039 u45 45),Z735,Z735⟩,(R u27 Z1540 27),Z2268,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3524,Z163,Z163⟩,⟨Z952,Z4142,Z952,Z952⟩,Z1731,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z428,Z3912,Z428,Z428⟩,(R u7 Z1129 7),Z1895,Z2760⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3984,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1428,Z2063,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z772,Z4057,Z772,Z772⟩,Z1576,Z2389,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3642,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z4162,Z995,Z995⟩,Z1760,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z468,Z3928,Z468,Z468⟩,Z1172,(R u70 Z1941 70),Z2792⟩,⟨⟨(R u6 Z647 6),Z4002,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1482,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2911⟩,⟨⟨(R u65 Z824 65),Z4089,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1615,Z2419,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4110,Z882,Z882⟩,(R u1 Z1644 1),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z310 71),Z3810,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1053 u69 69),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2691⟩,⟨⟨(R Z524 u91 91),Z3953,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R u71 Z1999 71),Z2824⟩,⟨⟨(R u7 Z706 7),Z4025,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u126 Z1520 126),Z2256,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨Z911,Z4128,Z911,Z911⟩,Z1704,Z2560⟩,⟨⟨(R u1 Z373 1),Z3897,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),Z1848,Z2736⟩,⟨⟨Z569,Z3970,Z569,Z569⟩,Z1414,Z2035,Z2853⟩,⟨⟨Z746,Z4043,Z746,Z746⟩,(R u27 Z1545 27),Z2274,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z189,Z3550,Z189,Z189⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z4147,(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,Z1742,Z2613⟩,⟨⟨Z437,Z3916,Z437,Z437⟩,(R u71 Z1144 71),Z1905,(R Z2778 u62 62)⟩,⟨⟨Z612,Z3990,Z612,Z612⟩,(R u61 Z1444 61),(R u121 (R u105 Z2100 105) 121),Z2886⟩,⟨⟨Z781,Z4062,Z781,Z781⟩,(R Z1585 u91 91),Z2401,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3651,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1001,Z1774,Z2675⟩,⟨⟨Z474,Z3932,Z474,Z474⟩,Z1181,(R Z1952 u110 110),(R u126 Z2797 126)⟩,⟨⟨(R u6 Z653 6),Z4006,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1487,Z2188,Z3097⟩,⟨⟨Z847,(R Z4093 u45 45),Z847,Z847⟩,Z1621,Z2424,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z4115,Z892,Z892⟩,(R u65 Z1670 65),Z2468⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3823,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1063 6),Z1830,Z2695⟩,⟨⟨Z528,Z3957,Z528,Z528⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2004 71),Z2834⟩,⟨⟨(R u71 Z720 71),Z4029,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1526 126),Z2260,(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3496,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,(R Z4133 u45 45),Z925,Z925⟩,Z1715,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),Z3902,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1103 70),Z1852,(R Z2750 u125 125)⟩,⟨⟨Z577,Z3974,Z577,Z577⟩,Z1418,Z2048,Z2857⟩,⟨⟨Z755,Z4049,Z755,Z755⟩,(R u27 Z1553 27),(R (R Z2326 u110 110) u125 125),(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3603,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4152,Z981,Z981⟩,Z1746,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z448,Z3920,Z448,Z448⟩,(R u71 Z1152 71),(R u6 Z1920 6),Z2783⟩,⟨⟨Z622,Z3994,Z622,Z622⟩,Z1462,(R u121 (R u105 Z2107 105) 121),Z2891⟩,⟨⟨Z789,Z4080,Z789,Z789⟩,Z1590,Z2410,Z3315⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3670,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1025 u5 5),Z1780,Z2679⟩,⟨⟨Z481,Z3938,Z481,Z481⟩,Z1196,(R u7 Z1968 7),Z2808⟩,⟨⟨(R u70 Z670 70),Z4010,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1506 u62 62),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z854,Z4097,Z854,Z854⟩,Z1626,Z2430,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3443,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z4119,Z898,Z898⟩,(R u105 (R u65 Z1681 65) 105),Z2481⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3865,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1074 6),Z1836,Z2699⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R Z3962 u45 45),(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R Z1321 u122 122),Z2017,Z2841⟩,⟨⟨(R u71 Z727 71),Z4035,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1536,Z2264,Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3505,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u91 91),(R Z4137 u45 45),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1722,Z2583⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3906,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u7 Z1118 7),Z1883,Z2754⟩,⟨⟨Z581,Z3980,Z581,Z581⟩,(R Z1422 u91 91),Z2059,Z2869⟩,⟨⟨Z763,Z4053,Z763,Z763⟩,Z1564,(R (R Z2354 u45 45) u62 62),Z3298⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3633,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z4157,Z987,Z987⟩,Z1752,Z2630⟩,⟨⟨Z459,Z3924,Z459,Z459⟩,Z1158,(R u6 Z1925 6),(R u126 Z2787 126)⟩,⟨⟨(R Z632 u69 69),(R Z3998 u45 45),(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1478 u125 125),Z2135,Z2907⟩,⟨⟨(R u1 Z798 1),Z4084,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2414,Z3320⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3696,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1035,Z1794,Z2683⟩,⟨⟨(R u27 Z490 27),Z3943,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1210,(R u7 Z1977 7),Z2812⟩,⟨⟨Z686,Z4016,Z686,Z686⟩,(R u126 Z1511 126),(R u105 Z2211 105),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z863,Z4102,Z863,Z863⟩,Z1633,Z2434,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3385,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z4107,Z875,Z875⟩,Z1638,Z2450⟩,⟨⟨(R u71 Z303 71),Z3754,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1045,Z1800,Z2688⟩,⟨⟨Z507,Z3948,Z507,Z507⟩,Z1286,(R u71 Z1993 71),Z2818⟩,⟨⟨(R u7 Z697 7),Z4022,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u126 Z1517 126),Z2253,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3471,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z4125,Z905,Z905⟩,Z1698,Z2486⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3871,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1091 70),Z1844,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z565,Z3967,Z565,Z565⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),Z2028,Z2847⟩,⟨⟨Z739,Z4040,Z739,Z739⟩,(R u27 Z1541 27),Z2269,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z164,Z3545,Z164,Z164⟩,⟨Z954,Z4143,Z954,Z954⟩,Z1733,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z431,Z3913,Z431,Z431⟩,(R u7 Z1130 7),(R Z1900 u69 69),Z2765⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3987,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u61 Z1432 61),(R u121 (R u105 Z2093 105) 121),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z775,Z4058,Z775,Z775⟩,(R Z1581 u91 91),Z2390,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3644,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4164,Z998,Z998⟩,Z1763,(R Z2645 u123 123)⟩,⟨⟨Z469,Z3929,Z469,Z469⟩,Z1174,(R u70 Z1944 70),(R u126 Z2793 126)⟩,⟨⟨(R u6 Z648 6),Z4003,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1483,(R u105 Z2147 105),Z3052⟩,⟨⟨(R u65 Z830 65),Z4090,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1617,Z2420,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z4112,Z884,Z884⟩,(R u1 Z1647 1),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z311 71),Z3816,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1054 u69 69),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2692⟩,⟨⟨(R Z525 u91 91),Z3954,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u71 Z2000 71),Z2829⟩,⟨⟨(R Z709 u143 143),Z4026,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u126 Z1522 126),Z2257,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3489,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z4129,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1705,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z379 1),Z3898,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),Z1849,Z2742⟩,⟨⟨Z574,Z3971,Z574,Z574⟩,Z1415,Z2038,Z2854⟩,⟨⟨Z749,Z4044,Z749,Z749⟩,(R u27 Z1546 27),(R u105 Z2313 105),(R u126 Z3291 126)⟩⟩,⟨⟨⟨Z190,Z3551,Z190,Z190⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z4148,(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,Z1743,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z440,Z3917,Z440,Z440⟩,(R u71 Z1146 71),(R u6 Z1909 6),Z2780⟩,⟨⟨Z613,Z3991,Z613,Z613⟩,(R (R Z1449 u25 25) u157 157),(R u121 (R u105 Z2102 105) 121),Z2887⟩,⟨⟨Z784,Z4077,Z784,Z784⟩,(R Z1586 u91 91),(R Z2404 u45 45),Z3307⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3661,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1002,Z1775,Z2676⟩,⟨⟨(R u27 Z477 27),Z3933,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1184,Z1958,Z2802⟩,⟨⟨(R u70 Z661 70),Z4007,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1492,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3098⟩,⟨⟨Z849,Z4094,Z849,Z849⟩,Z1622,Z2425,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3425,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z4116,Z894,Z894⟩,(R u65 Z1673 65),Z2469⟩,⟨⟨Z315,Z3824,Z315,Z315⟩,(R u6 Z1069 6),Z1831,Z2696⟩,⟨⟨Z532,Z3958,Z532,Z532⟩,(R (R Z1318 u89 89) u122 122),Z2005,Z2837⟩,⟨⟨(R u71 Z721 71),Z4031,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1528,Z2261,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3498,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,(R Z4134 u45 45),Z928,Z928⟩,Z1716,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3903,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1110,(R (R Z1874 u5 5) u45 45),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z578,Z3977,Z578,Z578⟩,Z1419,Z2049,Z2859⟩,⟨⟨Z758,Z4050,Z758,Z758⟩,Z1558,Z2340,Z3295⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3610,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z4153,Z984,Z984⟩,Z1748,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z450,(R Z3921 u45 45),Z450,Z450⟩,(R u71 Z1153 71),(R u6 Z1921 6),(R u126 Z2784 126)⟩,⟨⟨Z625,Z3995,Z625,Z625⟩,Z1468,(R u121 (R u105 Z2109 105) 121),Z2896⟩,⟨⟨Z791,(R Z4081 u45 45),Z791,Z791⟩,Z1595,Z2411,Z3317⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3689,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1027 u5 5),Z1784,Z2680⟩,⟨⟨(R u27 Z484 27),Z3940,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1200,(R u7 Z1971 7),Z2809⟩,⟨⟨(R u70 Z673 70),Z4013,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1508,Z2201,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z856,Z4098,Z856,Z856⟩,Z1627,Z2431,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3445,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z899,Z4120,Z899,Z899⟩,(R u105 (R u65 Z1684 65) 105),(R Z2482 u110 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3866,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),Z1837,Z2700⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3963,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R u27 Z1339 27),Z2019,Z2843⟩,⟨⟨(R u71 Z729 71),Z4036,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1537,Z2265,Z3246⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨(R Z949 u91 91),(R Z4139 u45 45),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1725,Z2586⟩,⟨⟨Z421,Z3907,Z421,Z421⟩,(R u7 Z1120 7),Z1884,Z2756⟩,⟨⟨Z583,Z3981,Z583,Z583⟩,(R Z1423 u91 91),Z2060,Z2875⟩,⟨⟨Z768,(R Z4054 u45 45),Z768,Z768⟩,Z1569,Z2382,Z3299⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3635,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z4158,Z990,Z990⟩,Z1754,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z460,Z3925,Z460,Z460⟩,Z1163,(R Z1926 u166 166),(R u126 Z2788 126)⟩,⟨⟨Z633,Z3999,Z633,Z633⟩,(R (R Z1479 u89 89) u125 125),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2908⟩,⟨⟨(R u1 Z804 1),Z4085,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2415,Z3321⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3743,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1037,Z1795,Z2684⟩,⟨⟨(R u27 Z493 27),Z3944,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1212,(R u7 Z1978 7),Z2813⟩,⟨⟨(R u7 Z688 7),Z4018,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,(R Z2221 u123 123),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z866,Z4103,Z866,Z866⟩,Z1634,Z2435,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2156231 ok2156231)
