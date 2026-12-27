import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140203773452463) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 3408249) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 1531270608053633044)) (node (node (lf 9961593105864873607174) (lf 17114579134) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 12483354682) (lf 1400875) (lf 1400875)) (lf 5570650179) (lf 122060489244874)) (node (node (lf 7822230220957885309060) (lf 3211559) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 119856968712216) (lf 106114751783085) (lf 106114751783085)) (lf 8486466157489772093574) (lf 1603340847750594628)) (node (node (lf 2214830107) (lf 3178833) (lf 2214830107) (lf 2214830107)) (node (lf 101716973658265) (lf 131954818023496) (lf 101716973658265) (lf 101716973658265)) (lf 1695823) (lf 131407546245323))) (node (node (node (lf 303109) (lf 132507192107217) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 1089543) (lf 125906229469349) (lf 125906229469349)) (lf 4362592315) (lf 1540278906820018198)) (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 1917063) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 963853893275631750) (lf 3211569) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557187619) (lf 126455112319016) (lf 3557187619) (lf 3557187619)) (lf 128107668906183) (lf 1062977070777794724)) (node (node (lf 846764701413228692) (lf 3539287) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 94902964506261946789871642) (lf 15705227350) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14966972619) (lf 68727060930605))) (node (node (node (lf 40134926082057) (lf 1859795) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 13422862408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019871287689390) (lf 14564384969)) (node (node (lf 10403111059) (lf 3260687) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 12483436602) (lf 3288719399) (lf 3288719399)) (lf 117111747322053) (lf 140202699612319)) (node (node (lf 101715631349909) (lf 3391803) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674136125476) (lf 136351522422836) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 50033081278531) (lf 1071984270166999206)) (node (node (lf 14966595743) (lf 3424613) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844221098) (lf 138553766936676) (lf 855787295844221098) (lf 855787295844221098)) (lf 132505178579145) (lf 132507057823949))) (node (node (node (lf 1286289) (lf 2072701) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 16644087928) (lf 128104447402149) (lf 128104447402149)) (lf 106115691323553) (lf 9150562459341049888920)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 1917073) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 6778806339)) (node (node (lf 50031738707987) (lf 3457347) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571348) (lf 116561118134336) (lf 846777897163571348) (lf 846777897163571348)) (lf 1679437) (lf 132506789388489)) (node (node (lf 10805829785) (lf 3285391) (lf 10805829785) (lf 10805829785)) (node (lf 35738221977629) (lf 17047715964) (lf 35738221977629) (lf 35738221977629)) (lf 14698586323) (lf 1648378493358686254)))) (node (node (node (node (lf 548883) (lf 9372022478413690945710) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 3506553) (lf 55528357404707) (lf 55528357404707)) (lf 139101174472885) (lf 118761551708356)) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 13422878792) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 999919527894007962)) (node (node (lf 2080579607) (lf 3375401) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607919) (lf 131951596797976) (lf 132504104607919) (lf 132504104607919)) (lf 40136939708425) (lf 130307766132963)) (node (node (lf 4093911069) (lf 3277139) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184553) (lf 117661971955796) (lf 136902151184553) (lf 136902151184553)) (lf 7449747535) (lf 131407411765419))) (node (node (node (lf 1351813) (lf 132507057660081) (lf 1351813) (lf 1351813)) (node (lf 1026919682362613892) (lf 1187973) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4362592287) (lf 119311441649815)) (node (node (lf 1204243) (lf 3211529) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 16644104312) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 14967070927)) (node (node (lf 18143619768341) (lf 3391797) (lf 18143619768341) (lf 18143619768341)) (node (lf 417811) (lf 138549740404776) (lf 417811) (lf 417811)) (lf 119310502109321) (lf 56631493189671)) (node (node (lf 4228128799) (lf 3490139) (lf 4228128799) (lf 4228128799)) (node (lf 11584825526706189451290) (lf 17047404630) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16040845519) (lf 13429788193594314162220))) (node (node (node (lf 110512261243017) (lf 2039929) (lf 110512261243017) (lf 110512261243017)) (node (lf 126455515504774) (lf 14362386518) (lf 126455515504774) (lf 126455515504774)) (lf 1581121) (lf 119311441666201)) (node (node (lf 7748434236364146507923) (lf 3490067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 13422960712) (lf 4228243499) (lf 4228243499)) (lf 7822338331541218279556) (lf 14967054545)) (node (node (lf 6789122479188201341064) (lf 3277117) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387141674136010772) (lf 109963645616186) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 129206509478091) (lf 1071983720075411622)) (node (node (lf 12819095703) (lf 3359079) (lf 12819095703) (lf 12819095703)) (node (lf 855786745484361882) (lf 136354877866086) (lf 855786745484361882) (lf 855786745484361882)) (lf 1728595) (lf 139104127590605))) (node (node (node (lf 1417349) (lf 208915598639164) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 2080901) (lf 128104447402121) (lf 128104447402121)) (lf 869299194305118384) (lf 51133398278171)) (node (node (lf 117108257235091) (lf 3522847) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 16644186232) (lf 1450033) (lf 1450033)) (lf 118210990497987) (lf 15504023779)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228276263) (lf 126456722931776) (lf 4228276263) (lf 4228276263)) (lf 6241787981) (lf 128108474212521)) (node (node (lf 12953329821) (lf 3408241) (lf 12953329821) (lf 12953329821)) (lf 68723570810925) (lf 14430134467) (lf 132507192090799)))) (node (node (node (node (lf 1597573) (lf 62129722499121) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 3375485) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 117112082825364)) (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 128654538801323) (lf 14362402902) (lf 128654538801323) (lf 128654538801323)) (lf 14161600707) (lf 68725718605901)) (node (node (lf 5838659603) (lf 3506473) (lf 5838659603) (lf 5838659603)) (node (lf 132504104607913) (lf 98967321215016) (lf 132504104607913) (lf 132504104607913)) (lf 12101424440460528091144) (lf 130307766132933)) (node (node (lf 6241624093) (lf 3473749) (lf 6241624093) (lf 6241624093)) (node (lf 1116998273120764072) (lf 15705210964) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 6375989319) (lf 1071986469458493610))) (node (node (node (lf 188423) (lf 8892402629997261095088) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 11275378728) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 999917878962176150)) (node (node (lf 1812127763) (lf 3195149) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 2080903) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 17114587351)) (node (node (lf 1261025489527685140) (lf 3522869) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (lf 8560262142083443769540) (lf 1612345298024710182)) (node (node (lf 6375596059) (lf 3162463) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559963) (lf 131956025983066) (lf 105016045559963) (lf 105016045559963)) (lf 62127843418185) (lf 132507057873101))) (node (node (node (lf 237585) (lf 3080313) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 15301910628) (lf 26940786663433) (lf 26940786663433)) (lf 11806208975238779502624) (lf 14564368537)) (node (node (lf 29139004465171) (lf 3277077) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 14362484822) (lf 7449600047) (lf 7449600047)) (lf 8412670172896167501956) (lf 14899937488)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996995749) (lf 125356808634426) (lf 103915996995749) (lf 103915996995749)) (lf 120410416439491) (lf 128108608659625)) (node (node (lf 1318945) (lf 3506535) (lf 1318945) (lf 1318945)) (node (lf 35738222026781) (lf 16644915320) (lf 35738222026781) (lf 35738222026781)) (lf 5704933395) (lf 8855504637150434525356))) (node (node (node (lf 1679533) (lf 16980476092) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 1187975) (lf 101716705222793) (lf 101716705222793)) (lf 869298094524989600) (lf 12765570287955625000986)) (node (node (lf 99516339658901) (lf 3277089) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605737) (lf 2080913) (lf 35737416605737) (lf 35737416605737)) (lf 127008023060679) (lf 15504007363)) (node (node (lf 120409073885339) (lf 3408201) (lf 120409073885339) (lf 120409073885339)) (node (lf 170428463464486) (lf 138551351017536) (lf 170428463464486) (lf 170428463464486)) (lf 7315628109) (lf 136904835670185)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 8043744303020015894674) (lf 140203907735759)))) (node (node (node (node (lf 106662426886276) (lf 13577312605488510795824) (lf 106662426886276) (lf 106662426886276)) (node (lf 88255274414894044026257412) (lf 3473789) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298023808194401632412) (lf 47834326425623)) (node (node (lf 139273) (lf 3350935) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 15301927012) (lf 7315234859) (lf 7315234859)) (lf 8338874188302428700867) (lf 12839352759550854397980)) (node (node (lf 118207768879251) (lf 3244331) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855301943827363070096) (lf 116559507521576) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1477224663142137864) (lf 1062977070778040516)) (node (node (lf 12684861595) (lf 3408215) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 17047388244) (lf 1531963) (lf 1531963)) (lf 14027448519) (lf 68727060930661))) (node (node (node (lf 1237127) (lf 811091) (lf 1237127) (lf 1237127)) (node (lf 3154436131) (lf 12483338298) (lf 3154436131) (lf 3154436131)) (lf 140200686117023) (lf 14564384981)) (node (node (lf 10134659219) (lf 3326221) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 11275477032) (lf 15906349229) (lf 15906349229)) (lf 125907571876035) (lf 122610245099727)) (node (node (lf 88520954929301) (lf 3473719) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834789) (lf 125356405981236) (lf 33538661834789) (lf 33538661834789)) (lf 8560262142083443769480) (lf 131407277777063)) (node (node (lf 86441664369572614550798358) (lf 3342687) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015911276715) (lf 126459138850916) (lf 105015911276715) (lf 105015911276715)) (lf 14027448521) (lf 130307900350637))) (node (node (node (lf 368645) (lf 16712007864) (lf 368645) (lf 368645)) (node (lf 1333091880732508168) (lf 1917061) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1441187619047604256) (lf 16711885001)) (node (node (lf 46731190542357) (lf 3424537) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 15302008932) (lf 16040468655) (lf 16040468655)) (lf 47834058006599) (lf 122060287901856)) (node (node (lf 50031738724379) (lf 3473729) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447573) (lf 136351925076026) (lf 103916265447573) (lf 103916265447573)) (lf 981897982156300482) (lf 136904835915977)) (node (node (lf 10625612834976808796176) (lf 3342701) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (lf 6107586627) (lf 1957999))) (node (node (node (lf 647185) (lf 16980476092) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 11275395112) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570601027) (lf 122610245066955)) (node (node (lf 6641530511650192507012) (lf 3195173) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91880723694654925561987088) (lf 105563317338136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127008023109831) (lf 59930162520133)) (node (node (lf 120409073868947) (lf 3539273) (lf 120409073868947) (lf 120409073868947)) (node (lf 1396149972701069334) (lf 119860189937736) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14027432133) (lf 9150634525732254580904)) (node (node (lf 3422871587) (lf 3506547) (lf 3422871587) (lf 3422871587)) (lf 139101174472891) (lf 46734814781461) (lf 131407411994799))))) (node (node (node (node (node (lf 548869) (lf 8855513644349823500462) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 3424633) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 12544200348022960848916)) (node (node (lf 1302673) (lf 140203706269886) (lf 1302673) (lf 1302673)) (node (lf 1342097980676988962) (lf 12885426183) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6644392003) (lf 122060489244826)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 125354526933016) (lf 132503030849709) (lf 132503030849709)) (lf 8486466157489704943750) (lf 1603340847750594596)) (node (node (lf 1946378261) (lf 3211601) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280873) (lf 136352864600136) (lf 136901614280873) (lf 136901614280873)) (lf 5436465227) (lf 130307900334283))) (node (node (node (lf 565253) (lf 132507192074449) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 1106053) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244527) (lf 1540282755446259734)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 16107044871) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 1576312102422429726)) (node (node (lf 963857191877664902) (lf 3244337) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3557187603) (lf 15704850472) (lf 3557187603) (lf 3557187603)) (lf 119311039013061) (lf 1892455)) (node (node (lf 1302559) (lf 3359067) (lf 1302559) (lf 1302559)) (node (lf 11584834534455804051498) (lf 131955757547606) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16040714443) (lf 68726792429645))) (node (node (node (lf 79790579942186610048679940) (lf 1859763) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 14227767301) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287689374) (lf 16711885015)) (node (node (lf 12013723795) (lf 3293455) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 12885426193) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 140202699579599)) (node (node (lf 119307817394325) (lf 3440955) (lf 119307817394325) (lf 119307817394325)) (node (lf 1387141674136125460) (lf 138550545711156) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 1486230763086635074) (lf 8781695141208057757862)) (node (node (lf 10671579287) (lf 3457381) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844221082) (lf 17047519332) (lf 855787295844221082) (lf 855787295844221082)) (lf 16174948557) (lf 132507057823917))) (node (node (node (lf 1417361) (lf 68726792364093) (lf 1417361) (lf 1417361)) (node (lf 101716705222823) (lf 16912449541) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171361) (lf 1794139)) (node (node (lf 83418980840616371454885892) (lf 3244315) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452263) (lf 16107044881) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 6778806307)) (node (node (lf 10404224882845128286226) (lf 3490115) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 828761849185206420) (lf 117660629778496) (lf 828761849185206420) (lf 828761849185206420)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 12953329823) (lf 3309935) (lf 12953329823) (lf 12953329823)) (lf 68723839311925) (lf 14295916739) (lf 132507192090855)))) (node (node (node (node (lf 548899) (lf 1974385) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3539321) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472877) (lf 972894631594852500)) (node (node (lf 1433735) (lf 3195139) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 14227767303) (lf 129205167038635) (lf 129205167038635)) (lf 14161584323) (lf 51133398294605)) (node (node (lf 47830836387863) (lf 3408169) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766697) (lf 136349643374616) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453641) (lf 128108474425541)) (node (node (lf 6241394717) (lf 3375445) (lf 6241394717) (lf 6241394717)) (node (lf 136902151184537) (lf 119860995244116) (lf 136902151184537) (lf 136902151184537)) (lf 5302214727) (lf 129207851638955))) (node (node (node (lf 1613957) (lf 132506789224625) (lf 1613957) (lf 1613957)) (node (lf 1026919682631049348) (lf 10200743941) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4228341807) (lf 122609976533143)) (node (node (lf 1543675923) (lf 3227913) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 16912449543) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 17114587355)) (node (node (lf 13745439023113) (lf 3424565) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 17047027752) (lf 3959840803) (lf 3959840803)) (lf 128106595131529) (lf 61029808136231)) (node (node (lf 6375612447) (lf 3539291) (lf 6375612447) (lf 6375612447)) (node (lf 11584834533905444192282) (lf 125358956118106) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8781650092566125297862) (lf 13429788191944442740780))) (node (node (node (lf 6198790635083801870468) (lf 3080313) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 14630469637) (lf 1384489) (lf 1384489)) (lf 35738356260913) (lf 136903762043033)) (node (node (lf 1220629) (lf 3522835) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 14227767313) (lf 7449468971) (lf 7449468971)) (lf 8412634141899923931268) (lf 14967054497)) (node (node (lf 7969714099905612644488) (lf 3162431) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447603) (lf 116560715481146) (lf 103916265447603) (lf 103916265447603)) (lf 120410282221763) (lf 132506789404901)) (node (node (lf 14966579351) (lf 3408231) (lf 14966579351) (lf 14966579351)) (node (lf 1548349) (lf 138553901154406) (lf 1548349) (lf 1548349)) (lf 5839167571) (lf 139104127590573))) (node (node (node (lf 1679493) (lf 1711436585126035516) (lf 1679493) (lf 1679493)) (node (lf 97318121808009) (lf 139271) (lf 97318121808009) (lf 97318121808009)) (lf 869299194305118368) (lf 51133398212635)) (node (node (lf 99516339626131) (lf 3178785) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622121) (lf 16912449553) (lf 35737416622121) (lf 35737416622121)) (lf 127007083520195) (lf 15772459235)) (node (node (lf 120407194837147) (lf 3211591) (lf 120407194837147) (lf 120407194837147)) (node (lf 3422871575) (lf 15705047104) (lf 3422871575) (lf 3422871575)) (lf 7315529805) (lf 136905372803273)) (node (node (lf 12953329817) (lf 3441009) (lf 12953329817) (lf 12953329817)) (lf 68723570810909) (lf 14430134419) (lf 140203907735783)))) (node (node (node (node (lf 1204359) (lf 1657386792662171728) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 3391869) (lf 55528894341157) (lf 55528894341157)) (lf 7084401006900703232156) (lf 118761551593620)) (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 68725718605853)) (node (node (lf 5838725143) (lf 3522857) (lf 5838725143) (lf 5838725143)) (node (lf 7084346957107568115856) (lf 102265856147496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12101424440460528091144) (lf 130307766132901)) (node (node (lf 85837127663781805736280084) (lf 3490133) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1116998273120764056) (lf 131955623329876) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 7449731143) (lf 1062978719843958954))) (node (node (node (lf 319495) (lf 1085498367919390896) (lf 319495) (lf 319495)) (node (lf 3154452519) (lf 12080021509) (lf 3154452519) (lf 3154452519)) (lf 106115691405471) (lf 972895731106496662)) (node (node (lf 5570224147) (lf 3244301) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 97926681115943859833552900) (lf 14967038111)) (node (node (lf 1261021641035644936) (lf 3359031) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12550824083) (lf 116560312827956) (lf 12550824083) (lf 12550824083)) (lf 7969930299079227113608) (lf 1612349146650951718)) (node (node (lf 4228112407) (lf 3211615) (lf 4228112407) (lf 4228112407)) (node (lf 103916399648939) (lf 136354072559706) (lf 103916399648939) (lf 103916399648939)) (lf 12396576851988690042896) (lf 132507057873069))) (node (node (node (lf 368657) (lf 3080313) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 15435874309) (lf 26940786647049) (lf 26940786647049)) (lf 1441187619047702576) (lf 136903762026697)) (node (node (lf 46731190509587) (lf 3162391) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702699) (lf 14630469649) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 122060287901856)) (node (node (lf 7969822190145161560200) (lf 3375425) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996995733) (lf 126456320278586) (lf 103915996995733) (lf 103915996995733)) (lf 129206509461699) (lf 136905372803303)) (node (node (lf 35736342749209) (lf 3539303) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311931) (lf 16913350780) (lf 68723839311931) (lf 68723839311931)) (lf 6107619411) (lf 9298240007368015970476))) (node (node (node (lf 918828892453732484) (lf 2072764) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 10200743943) (lf 128105521225897) (lf 128105521225897)) (lf 1597507) (lf 12765570287955624935450)) (node (node (lf 117108525703317) (lf 3293473) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 92369177608216) (lf 62125695672361) (lf 62125695672361)) (lf 118211393151171) (lf 15772442819)) (node (node (lf 102815008776339) (lf 3424585) (lf 102815008776339) (lf 102815008776339)) (node (lf 170428463464470) (lf 17047224384) (lf 170428463464470) (lf 170428463464470)) (lf 14027432139) (lf 9150666052579048063176)) (node (node (lf 3422855203) (lf 3391859) (lf 3422855203) (lf 3422855203)) (lf 106115557187765) (lf 1744981) (lf 140203907735727)))) (node (node (node (node (lf 1089541) (lf 1657386792661942320) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608580) (lf 3539325) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 9298010295745849426076) (lf 52232641372183)) (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 15435874311) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 12839492372788972978204)) (node (node (lf 118208171548823) (lf 3260715) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 117659019165736) (lf 1466419) (lf 1466419)) (lf 128106595147973) (lf 1062977070778040484)) (node (node (lf 10805813397) (lf 3424599) (lf 10805813397) (lf 10805813397)) (node (lf 34638710399027) (lf 119861129461846) (lf 34638710399027) (lf 34638710399027)) (lf 14966989007) (lf 62129722662989))) (node (node (node (lf 1368199) (lf 811059) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 12885426181) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 119311441764553)) (node (node (lf 10403094675) (lf 3162383) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 12080021521) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747289283) (lf 140202699612375)) (node (node (lf 101715094462613) (lf 3506487) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661834773) (lf 126455917625396) (lf 33538661834773) (lf 33538661834773)) (lf 8560262142083443753096) (lf 128108608413863)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276699) (lf 15705342052) (lf 105015911276699) (lf 105015911276699)) (lf 132505178595529) (lf 139104127639757))) (node (node (node (lf 368669) (lf 16711876792) (lf 368669) (lf 368669)) (node (lf 1333091880732491784) (lf 16107044869) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1441187618913386528) (lf 14564270233)) (node (node (lf 46732801155093) (lf 3490073) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 15435874321) (lf 11745452199) (lf 11745452199)) (lf 56630151028807) (lf 14497218720)) (node (node (lf 32437673615379) (lf 3522881) (lf 32437673615379) (lf 32437673615379)) (node (lf 101716973625493) (lf 138550948364346) (lf 101716973625493) (lf 101716973625493)) (lf 1053955576194228418) (lf 136904835915945)) (node (node (lf 106113677910173) (lf 3162479) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860077) (lf 17047617648) (lf 68723570860077) (lf 68723570860077)) (lf 6107586579) (lf 62129856897103))) (node (node (node (lf 385055) (lf 140203773386943) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 12080021511) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644342851) (lf 122610245066907)) (node (node (lf 7822122132367603810436) (lf 3227941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494582086001678942224) (lf 109961363914776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7896134315035445444742) (lf 59930162520101)) (node (node (lf 837756402579759250) (lf 3162443) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288703145) (lf 125357748158536) (lf 106115288703145) (lf 106115288703145)) (lf 15906513101) (lf 9150666052579047833768)) (node (node (lf 6644097059) (lf 3539315) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 51132995510293) (lf 140203773485263))))) (node (node (node (node (node (lf 286727) (lf 9372026984762365821102) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 3449251) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138605) (lf 1531274456545656852)) (node (node (lf 1433745) (lf 140203706269886) (lf 1433745) (lf 1433745)) (node (lf 1342104577880981547) (lf 12886007872) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 97322144410151951708749891) (lf 122060489179290)) (node (node (lf 1677910035) (lf 3309863) (lf 1677910035) (lf 1677910035)) (node (lf 106114751783081) (lf 126454038577176) (lf 106114751783081) (lf 106114751783081)) (lf 1646665) (lf 1603336999258325028)) (node (node (lf 6241361947) (lf 3244369) (lf 6241361947) (lf 6241361947)) (node (lf 136901614280857) (lf 138551887888456) (lf 136901614280857) (lf 136901614280857)) (lf 5436465223) (lf 130307900137643))) (node (node (node (lf 1122437) (lf 132507191877809) (lf 1122437) (lf 1122437)) (node (lf 810742502202318980) (lf 1187845) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356244511) (lf 12617996332616565440534)) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 16107233392) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 1576312102153994270)) (node (node (lf 963857191810515078) (lf 3309873) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483379) (lf 131952670539816) (lf 483379) (lf 483379)) (lf 128107132035269) (lf 61029808365639)) (node (node (lf 2214846491) (lf 3391835) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455804051482) (lf 136353804124246) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14966972615) (lf 68726792429613))) (node (node (node (lf 79791760533807327459983364) (lf 1728691) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95668787273862) (lf 14228168788) (lf 95668787273862) (lf 95668787273862)) (lf 1144019871287591070) (lf 14564384921)) (node (node (lf 12013756563) (lf 3326223) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 12886089792) (lf 7449485359) (lf 7449485359)) (lf 125908377215173) (lf 140202699579551)) (node (node (lf 119307280490633) (lf 3522875) (lf 119307280490633) (lf 119307280490633)) (node (lf 1387137825643986964) (lf 17047126068) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1486237360290627659) (lf 1044962122311188646)) (node (node (lf 12819095707) (lf 3506533) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844155546) (lf 15705358438) (lf 855787295844155546) (lf 855787295844155546)) (lf 16174948553) (lf 139104396091597))) (node (node (node (lf 1679505) (lf 208915598770268) (lf 1679505) (lf 1679505)) (node (lf 97318121824393) (lf 16912523388) (lf 97318121824393) (lf 97318121824393)) (lf 106115288670369) (lf 52233044189259)) (node (node (lf 86321931657363) (lf 3277083) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 16107315312) (lf 16040583343) (lf 16040583343)) (lf 98530627489893313900199942) (lf 6913024067)) (node (node (lf 10404368998033204142098) (lf 3195205) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846776247694688404) (lf 119859653066816) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315497035) (lf 136904835899593)) (node (node (lf 106113677893785) (lf 3342703) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 14295916691) (lf 140203907735787)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856946257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 118761551708308)) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 14228185172) (lf 129205167055019) (lf 129205167055019)) (lf 15235326147) (lf 68725718605909)) (node (node (lf 5838675991) (lf 3424553) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833321) (lf 138548666662936) (lf 132503030833321) (lf 132503030833321)) (lf 44535120437257) (lf 130307497681093)) (node (node (lf 4093878293) (lf 3391829) (lf 4093878293) (lf 4093878293)) (node (lf 136901614182553) (lf 125358553464916) (lf 136901614182553) (lf 136901614182553)) (lf 6375989323) (lf 1071986469458690250))) (node (node (node (lf 1105927) (lf 1085498367919587536) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 10201636888) (lf 1368103) (lf 1368103)) (lf 4228341791) (lf 999917878962176198)) (node (node (lf 1812111379) (lf 3293449) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 16912539772) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 14967070879)) (node (node (lf 18143619768329) (lf 3473717) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 102266661453876) (lf 3959840787) (lf 3959840787)) (lf 128107668971721) (lf 1612349146651181126)) (node (node (lf 2080595991) (lf 3277149) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559987) (lf 126458467762266) (lf 105016045559987) (lf 105016045559987)) (lf 1712209) (lf 132507057873125))) (node (node (node (lf 7379382255801213173892) (lf 3080313) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 14630821978) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260897) (lf 14564368585)) (node (node (lf 29138736029715) (lf 3178773) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 14228267092) (lf 4228243495) (lf 4228243495)) (lf 8412670170696942895236) (lf 14966988961)) (node (node (lf 7969822190145161576596) (lf 3211583) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740197) (lf 117660227125306) (lf 101716973740197) (lf 101716973740197)) (lf 129206375243971) (lf 136904835916005)) (node (node (lf 14966841503) (lf 3424615) (lf 14966841503) (lf 14966841503)) (node (lf 35738222026805) (lf 17047535718) (lf 35738222026805) (lf 35738222026805)) (lf 6107603027) (lf 9298240007368016167116))) (node (node (node (lf 1417373) (lf 1711436585126035516) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 1187847) (lf 128104984289445) (lf 128104984289445)) (lf 869299194305052832) (lf 12765570287955625001034)) (node (node (lf 117108525670547) (lf 3211553) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695688745) (lf 16912621692) (lf 62125695688745) (lf 62125695688745)) (lf 118211393167559) (lf 15369789635)) (node (node (lf 102814874558611) (lf 3227975) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228177943) (lf 131954281152576) (lf 4228177943) (lf 4228177943)) (lf 6241755205) (lf 136905372803241)) (node (node (lf 7084274890716363292816) (lf 3457393) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 14698569923) (lf 132507192058063)))) (node (node (node (node (lf 1597575) (lf 1657386792662171696) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 3416479) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808194401697964) (lf 1761367)) (node (node (lf 927837191354318982) (lf 3293443) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 14630838362) (lf 3288703019) (lf 3288703019)) (lf 14161633475) (lf 68725718556749)) (node (node (lf 84023517438318590189256710) (lf 3162411) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 105564391079976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1477220814650114056) (lf 128108474179749)) (node (node (lf 10805813403) (lf 3539285) (lf 10805813403) (lf 10805813403)) (node (lf 1116994424494424216) (lf 136353669906516) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 7449862223) (lf 1071985919098699946))) (node (node (node (lf 581639) (lf 1085498367650955440) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 12080685108) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 999917878962077846)) (node (node (lf 3422773267) (lf 3260685) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 112713432342723) (lf 17114587343)) (node (node (lf 1261025489527685128) (lf 3408183) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 102266662445202) (lf 117659824472116) (lf 102266662445202) (lf 102266662445202)) (lf 8560226109437932765320) (lf 128108608643271)) (node (node (lf 6375596055) (lf 3277151) (lf 6375596055) (lf 6375596055)) (node (lf 103916399648923) (lf 138553095848026) (lf 103916399648923) (lf 103916399648923)) (lf 12396716465226540220432) (lf 139104127639781))) (node (node (node (lf 630801) (lf 136904835801273) (lf 630801) (lf 630801)) (node (lf 1333091880732508196) (lf 15436128358) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1441187619047702560) (lf 119311307448473)) (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 14630920282) (lf 11879702695) (lf 11879702695)) (lf 47833655337027) (lf 14899937440)) (node (node (lf 1269787) (lf 3408193) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 15704997946) (lf 99517816152213) (lf 99517816152213)) (lf 129207314800843) (lf 132506789404873)) (node (node (lf 35736342732825) (lf 3178861) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064504365) (lf 2081002) (lf 33539064504365) (lf 33539064504365)) (lf 5839151171) (lf 9298226494919463764140))) (node (node (node (lf 253969) (lf 16980476092) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 10201653272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4765294659) (lf 12765561280206010400794)) (node (node (lf 117110136316053) (lf 3522851) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446957) (lf 98966247473176) (lf 62126769446957) (lf 62126769446957)) (lf 127007486173379) (lf 1053968771944571074)) (node (node (lf 120407194820755) (lf 3457353) (lf 120407194820755) (lf 120407194820755)) (node (lf 170427658059798) (lf 116561655005256) (lf 170427658059798) (lf 170427658059798)) (lf 13758980293) (lf 9150666052579048063144)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 51132995625029) (lf 140203773485287)))) (node (node (node (node (lf 73733) (lf 1657386792527724592) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3383707) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 1540282755446358086)) (node (node (lf 401425) (lf 3449251) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 15436144742) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 1826911)) (node (node (lf 118208171532435) (lf 3309867) (lf 118208171532435) (lf 118208171532435)) (node (lf 434227) (lf 119858042454056) (lf 434227) (lf 434227)) (lf 119311039013063) (lf 1044961022799544484)) (node (node (lf 12684894365) (lf 3473751) (lf 12684894365) (lf 12684894365)) (node (lf 34638710399003) (lf 125358687682646) (lf 34638710399003) (lf 34638710399003)) (lf 16040730831) (lf 62129722662957))) (node (node (node (lf 1630343) (lf 679987) (lf 1630343) (lf 1630343)) (node (lf 6912532515) (lf 12885991488) (lf 6912532515) (lf 6912532515)) (lf 140200551866527) (lf 136903762043093)) (node (node (lf 12013707411) (lf 3211535) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 101715631349911) (lf 3522871) (lf 101715631349911) (lf 101715631349911)) (node (lf 29140480991253) (lf 15704948788) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 131407143297191)) (node (node (lf 10805829783) (lf 3375461) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 131956697071716) (lf 105015911211163) (lf 105015911211163)) (lf 16174948559) (lf 139104127639725))) (node (node (node (lf 630829) (lf 136904768684216) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 16107217008) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 16711884953)) (node (node (lf 46732801187861) (lf 3522841) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 15436226662) (lf 12819226795) (lf 12819226795)) (lf 56630687899719) (lf 1859683)) (node (node (lf 50029859659795) (lf 3547567) (lf 50029859659795) (lf 50029859659795)) (node (lf 103915996881045) (lf 17047175226) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398221003) (lf 128108608430249)) (node (node (lf 10805829789) (lf 3211631) (lf 10805829789) (lf 10805829789)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (lf 102157552558725185994768402) (lf 62129856897071))) (node (node (node (lf 647199) (lf 17114710238) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 12080701492) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 122610245001371)) (node (node (lf 7822230218758660702340) (lf 3309861) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91882494649641645491191824) (lf 116558433779736) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8486430125394151096454) (lf 55531981545509)) (node (node (lf 981871590655615122) (lf 3244363) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288703129) (lf 126457259802696) (lf 106115288703129) (lf 106115288703129)) (lf 15906480325) (lf 9150666052578913616040)) (node (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 1531274456545771588) (lf 140203773485231))))) (node (node (node (node (node (lf 286739) (lf 9372026984762097385646) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 3473785) (lf 29140078338083) (lf 29140078338083)) (lf 106115557138589) (lf 119311307415701)) (node (node (lf 1695889) (lf 3162371) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 13422362631) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 120410617757850)) (node (node (lf 47830433718291) (lf 3326247) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849705) (lf 15704719384) (lf 132503030849705) (lf 132503030849705)) (lf 44535120453701) (lf 1603340847750348836)) (node (node (lf 2214830101) (lf 3342673) (lf 2214830101) (lf 2214830101)) (node (lf 106115288604825) (lf 17047289928) (lf 106115288604825) (lf 106115288604825)) (lf 6376005711) (lf 131407411962059))) (node (node (node (lf 1220741) (lf 132507057856721) (lf 1220741) (lf 1220741)) (node (lf 1026915284316102788) (lf 1089553) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4362592303) (lf 122610110881991)) (node (node (lf 1712273) (lf 3178761) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 16643981319) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 14967070935)) (node (node (lf 1253401) (lf 3375413) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 136350717116456) (lf 417827) (lf 417827)) (lf 128107668906181) (lf 61029808365607)) (node (node (lf 2214846487) (lf 3440987) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455803985946) (lf 138552827412566) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16040714439) (lf 13429734148748914294828))) (node (node (node (lf 79791760605864921497911300) (lf 15168323762) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 126455112851590) (lf 14362001413) (lf 126455112851590) (lf 126455112851590)) (lf 1144019321196232862) (lf 136903762043081)) (node (node (lf 14161240211) (lf 3391763) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 13422362641) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 9371950412022486253726)) (node (node (lf 119309428007061) (lf 3178813) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464594523139899412) (lf 105565599039546) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 14966579355) (lf 3539301) (lf 14966579355) (lf 14966579355)) (node (lf 846779546229620890) (lf 131956831289446) (lf 846779546229620890) (lf 846779546229620890)) (lf 8855378520966094717072) (lf 139104396091565))) (node (node (node (lf 1286277) (lf 208915598770236) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 2080773) (lf 128104984289447) (lf 128104984289447)) (lf 7121298999747529801888) (lf 52233044189211)) (node (node (lf 99516071190675) (lf 3522845) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 16643981329) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 87421711769747) (lf 3227973) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163456660) (lf 125357211287616) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448837) (lf 136904835899561)) (node (node (lf 10805813401) (lf 3375473) (lf 10805813401) (lf 10805813401)) (lf 68723839311901) (lf 14698602707) (lf 132507192090831)))) (node (node (node (node (lf 1204357) (lf 62129856946225) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 972894631594852500)) (node (node (lf 1433759) (lf 3227907) (lf 1433759) (lf 1433759)) (node (lf 102266259734699) (lf 14362001415) (lf 102266259734699) (lf 102266259734699)) (lf 13624729795) (lf 51133398294557)) (node (node (lf 2080563219) (lf 3457321) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607917) (lf 17046896664) (lf 132504104607917) (lf 132504104607917)) (lf 1477224663142154308) (lf 125909316706469)) (node (node (lf 6241361941) (lf 3424597) (lf 6241361941) (lf 6241361941)) (node (lf 864792845361676440) (lf 126458065109076) (lf 864792845361676440) (lf 864792845361676440)) (lf 7449731147) (lf 1071986469458690218))) (node (node (node (lf 73735) (lf 1085498367919587504) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 11274616837) (lf 2751782947) (lf 2751782947)) (lf 11732417495893935505438) (lf 8191327264458147414166)) (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 2080775) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 14967038159)) (node (node (lf 18143619751945) (lf 3506485) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550840499) (lf 105565196386356) (lf 12550840499) (lf 12550840499)) (lf 128107132035209) (lf 1612349146651181094)) (node (node (lf 4228112411) (lf 3342685) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559979) (lf 15705260122) (lf 105016045559979) (lf 105016045559979)) (lf 62127843434569) (lf 139104396091627))) (node (node (node (lf 7379454313395251101828) (lf 3080313) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 15301640197) (lf 22542605918217) (lf 22542605918217)) (lf 35738356162593) (lf 16711885013)) (node (node (lf 46730922074131) (lf 3227925) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 14362001425) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 14564335777)) (node (node (lf 7969822186296669536392) (lf 3277119) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973740181) (lf 119859250413626) (lf 101716973740181) (lf 101716973740181)) (lf 129207314784459) (lf 128108608659657)) (node (node (lf 8191210140627843104918) (lf 3457383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026797) (lf 16108044400) (lf 35738222026797) (lf 35738222026797)) (lf 5704933443) (lf 9298240007368016167084))) (node (node (node (lf 1679517) (lf 2072812) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 1105937) (lf 128105521160357) (lf 128105521160357)) (lf 869299194036617376) (lf 104575551798932480008470554)) (node (node (lf 117110136283283) (lf 3244321) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446959) (lf 2080785) (lf 62126769446959) (lf 62126769446959)) (lf 127007486189767) (lf 15772475619)) (node (node (lf 120407060603027) (lf 3375433) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149972701069334) (lf 136352327729216) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7315497029) (lf 132506789159081)) (node (node (lf 2617548835) (lf 3482023) (lf 2617548835) (lf 2617548835)) (lf 95509714830349899919622172) (lf 14698569875) (lf 132507192058031)))) (node (node (node (node (lf 1597587) (lf 13577312605488510795824) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 3441021) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697948) (lf 52232641470535)) (node (node (lf 1187857) (lf 3326211) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 15301640199) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 68725718556701)) (node (node (lf 87421443301523) (lf 3195179) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827497320592) (lf 109962437656616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1477224663142154248) (lf 130307497435301)) (node (node (lf 10537361557) (lf 3359063) (lf 10537361557) (lf 10537361557)) (node (lf 1116998273120665752) (lf 138552693194836) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 14027448523) (lf 1941613))) (node (node (node (lf 1122439) (lf 1085497268139327664) (lf 1122439) (lf 1122439)) (node (lf 6912548903) (lf 12482723845) (lf 6912548903) (lf 6912548903)) (lf 140200686117039) (lf 999917328870719638)) (node (node (lf 82814444134824463330082835) (lf 3293453) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 117111478853827) (lf 17114587295)) (node (node (lf 1261025489527668744) (lf 3424567) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (lf 8560262138234951729288) (lf 131407277777095)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (node (lf 103916399583387) (lf 17047437402) (lf 103916399583387) (lf 103916399583387)) (lf 114912858317001) (lf 130307900350669))) (node (node (node (lf 237573) (lf 16712007896) (lf 237573) (lf 237573)) (node (lf 1333088032240467976) (lf 1916933) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 11806208975238779502624) (lf 136903762026649)) (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 15301640209) (lf 12819243183) (lf 12819243183)) (lf 56629748359235) (lf 14899871904)) (node (node (lf 32437539397651) (lf 3440961) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447589) (lf 131953878499386) (lf 103916265447589) (lf 103916265447589)) (lf 129207314768067) (lf 132506789404841)) (node (node (lf 10625473221738958618640) (lf 3309933) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (lf 5839151123) (lf 9298240007367613317292))) (node (node (node (lf 385041) (lf 16980476092) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 11274616839) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 12765570287405265141786)) (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 102264782405656) (lf 62126769446953) (lf 62126769446953)) (lf 127008023044291) (lf 1876069)) (node (node (lf 120409073901723) (lf 3490121) (lf 120409073901723) (lf 120409073901723)) (node (lf 170428463366166) (lf 117661166649416) (lf 170428463366166) (lf 170428463366166)) (lf 15906480331) (lf 8855486620552901755048)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 51132995624981) (lf 131407411994831)))) (node (node (node (node (lf 172037) (lf 132507192107241) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 1105925) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 1540282755446358038)) (node (node (lf 663569) (lf 3482023) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 1916935) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 711652314142883974) (lf 3178801) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 125355600674856) (lf 3959857203) (lf 3959857203)) (lf 128107132035271) (lf 1062975421309026468)) (node (node (lf 12684861589) (lf 3490135) (lf 12684861589) (lf 12684861589)) (node (lf 33539064487963) (lf 126458199326806) (lf 33539064487963) (lf 33539064487963)) (lf 13893198023) (lf 68727060930637))) (node (node (node (lf 1122313) (lf 203416228479026) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 13422362629) (lf 6912598055) (lf 6912598055)) (lf 864796144299262110) (lf 119311441764505)) (node (node (lf 14161191059) (lf 3244303) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 12482723857) (lf 3288719403) (lf 3288719403)) (lf 125908377182403) (lf 140202699612367)) (node (node (lf 88520954912905) (lf 3359035) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661720085) (lf 131953475846196) (lf 33538661720085) (lf 33538661720085)) (lf 50033081294923) (lf 1071984270166999238)) (node (node (lf 12819112095) (lf 3391845) (lf 12819112095) (lf 12819112095)) (node (lf 102816351084699) (lf 136354743648356) (lf 102816351084699) (lf 102816351084699)) (lf 14027432137) (lf 139104396091621))) (node (node (node (lf 9887797121271134814212) (lf 136904768684216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 16643981317) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389089) (lf 136903761928345)) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 1916945) (lf 16040452267) (lf 16040452267)) (lf 47834057990211) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3359043) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571364) (lf 109964048269376) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053962173398212802) (lf 136905372803301)) (node (node (lf 106113677910169) (lf 3244399) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977645) (lf 17047683192) (lf 35738221977645) (lf 35738221977645)) (lf 14430150867) (lf 1648379043718479918))) (node (node (node (lf 647215) (lf 17114710206) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 12482723847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644359235) (lf 120410684874907)) (node (node (lf 7822230220957683957892) (lf 3162407) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 117657945423896) (lf 97318524526761) (lf 97318524526761)) (lf 8486466154191170060422) (lf 59930162274341)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 15705112648) (lf 136902151184565) (lf 136902151184565)) (lf 1062963875027697860) (lf 131407546245347)) (node (node (lf 87650737709102135901454371) (lf 3375481) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 1531274456545771540) (lf 140203773452495))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x227c5158a1f003636445f38a429137227c5158645114236540818d351496369c5218c73131a226c500884f1141369e44f8a2b143e006c5f3c0f517ce18326d2c4b90e39368e010801f1acd368641b8d9f85b220b26cecd911485366e185827e9b3322744254d9793de25d26cacd6d1465364e3cb87189b23332c6874d87898a184a6b5c6511485352e36e822d0e8134661c2885a945f0e1442c48a194be227c5158d87146635ac5238c610042007c1c5838d147628bc18e8345125224bc44d88a11216264c68c88570cae352a6c7c7e510f935ae44f8a2b0c9635aa68cc021003a34626c6c89b125231a26c5ca1d1379266e502899a9b1328744cb4d199a32095a6c3c89f145636161c28c609b070bdc12d4d8198ce26f26bfc7530ebe35c244fc10d113d35f646089e1129d35ee26e872c9af31bac4234d6d8042007c18e8cc29a6f08843b186eb0f5a1c6a44fc1031ada227c52f4cd986f633624d8ca0d1361227e5238023003e00744278a01140e282444d889f114226344ba88db026e074453386b119c634dc52186410c0228fc2e486370dae134c2d685109aef0cbc1f9835e918b0dec18884669133020444c88c49a6f338c69b8a429adb04346b64d7587b20e926b9c8430f1d34d62f38d349ae3294c6ab8a4e9adb291c3218d6c9adf20f43004d6d948e35ae0818a67144a287c358863510ae220443e8c550e6e06fc6764d69890e13f26b3c31d068934de011801f1a6d35961ff88769ac705e41e44d618f8201ca6afc40910e5244e4518912921b28144864d5d9aa221a26adccbd18c935663cb88669aaf008c0108c989aab131438c4d538f8220da698c7c51a6135465f6892a9a9f1b7c3964d4d8dbe1cc26a5cd0f148535264df890a9a8f1b0c6a2c7ff10f9350e278873e9a830b8404a4d3f8ea6215a69ecd3912a9251e4508a09109d0fbe4a383ee9a770dfc42d4d39942a24a269bc60118e617245258d358d4e18c2699c64310b526fe50a89be9a631f1c0394d2f826e34b65048d2b9376236a694cd211099349e3b588569a4b13043044d23926628744a9489d913a280a46fca0d11bd34865018a0512ad347e3b88cb29a3b0f2c4394d1b865e0f0a470ca0f11c13466010801d046e096c52982f70ea6296a68bc79918c53456188846e9a271aa42aa86849a230ffc1e14d0f8046007c6834d0d8fe216f44194d0b84421da438d4d09940e30f43974d078b961802682c3d310d1243e44f890e9a0720fc4938a1d13e134062aa868899ff12ec3044cfd8f9601ca67dc75b19f30e2442c4cf79252226c485825699eb1fac43f4cf390a221a4678ca0119df28545094ced8c861ac436c86310c6a17a42cc88570a3e13f2639c023003e31ca66fc933114a337a675c5df0c6533a6602892699cf10d45ff4ce59136272a671c5df0c72338635886309903320412b4c95992a243a66fc90904ad33761b88cdb991e24ca66cc31108e1335e2f0868299ab31b41a04cd3879a0e8a498c8a3126133461c4831104f9333e3218856999b1804665c98d1993226c663ca01109d33162058072998721445008a1512520d12660c601197f22844c94cbd8c02270e4e189ef132132ee4c98cb9937624ba65bc971196b28544c64cb387062172658c705195f30bc4964cad99061452655c37b044209da654c799149d329e3968ca598ce27fa651c7051943311c4284c9f9406327650289ea99371aec31b48939126059264cc6df0e09325e4ba8c9593de281a649c889122a0a0a648c64f10ad240e4fe8902927f229449f4c8f914a32364ff885099170c7c644c021003e0d12643c4f118e13206640890e990b1d3442b4977914225da641c9751903227c63fca0710a131f63da887098f7194c42b4c7989c618742ca872c98ef0dfc42c496d93fa25b263ac5d30d3e138c30e4c738b9a1802638c5df0c7618ca637c6410d621b62636c851188b3114494491b881211c2449c8e51126246c1414c6b89e21d643238745108218ca634c31f07b20d02633ca1d13913196255870498c71b7c3814c618cba216a62fc4c70c0e0d94203840500e531762ef863d0c61316e38e871b0afa1f0c0394c598e3a1c6c2be84c898ab169c62a4c578fc61e5262ac2e50129314e2bb82ad00e531462bb8686989f1cbc12a89c9143a2422626c57710dd312e42283b50d0531263f8887c988f26fc622ca151401310e089811117e931061b8872f187f24e461ec9ef139d30ee06585fe9873080438f4c37887a1b144424c35878607343414c3382f21a0a618ca070e0230be44f89c2985b04341b94c2b846e0dc2614c10d01b6187c2ff8c1d983a265a613c6c10d7e0252612c89b12520d0a611c6ef108d308644d898d0bfd307e06a85fe983b22944c54c1b8e3e1c643b38224981300341098c089833100c6014c178f1e1e5415c857700e53056324863298271ff43fd8094917b22f4458c05f111b22344584c11910e0032607c6f30aae1e4a606c0d501ba302e0068c0980be221c50688ae980f27fc602ca1d1265300e3de87bb00e530062aa86bf0d012ffe19783f307852ff63cc8bfb87c6219a5fcc4f10c592fde2a8849897eb08f411f8bf3801a02044458a0f11792fc645e808097df21945f6c89d142d2fae41f884d13e228744ff4be9891a12243c64be78bc6179400c4be581ea183a5f1c2210e39) (ReplayFast.packedGroup 6 0x219c67789e89eab130c38c4f5387920f040cc8c169ac31e5c40e47cf8f8635823e6c7cd00e21f3a7a8cb8f0fea2e427a7c7030e0e1b842574f4d80de01b43e84f4b8bc221cc66b8ead8d020ae40cc8c4d00e5110e7568de88883110c04784409e9313744258e2d0c453d1e16f82909e8b161430e4f4380de01c42094ca5909a32943984f4186c60d7c0cf80fa9e7f2d541e98b6a98b33164015871c9b871b7c6e14e1f8812387a79ec3251e7710841b84f398636211a79bc76d1c193cd650a85cd13e727cc41f4f3389562de2620c237188132de2fe8cb70a29350601d8d409e631fcc21d887e9e5f0c1c3f988349e5b00ec17082449e57009c015860e9c7b191c6934ced9c7a3c943f887f30fca1fac55080950d8a22040df81c919d93ca63af87209e4f179c3414f258d6221f2791c5df0c7a1832790c2111e26396a78fcaa901293c760e486369d97005c7654f1b8d061a1424a855a9e331b7c5e24f1783321a1a78acd4904ad339626e883f19ca1cb245dca0d11753c4e65783409e2312242ad4d818e5a36043804f0f804e067c6984e41907e390430e4f0d804e00ac30849db941a276a785c31f0681270e2fe89c30e093c26766861c9e0f1e743814f058f2e2192781c2f710393c0636f8e929dff0f2c4354efd8f5a2b8277dc98b021a28744cb86209df31e6477c498f940a263a77cc4ab0bfa2fbe5f7898e9def1fd443e49c1940a270246cca0511b13bd63218ad09de7115469183729de31e2c3444973940a25ca74bc63b1d2d3bbe66d83769ddb285c49b8372927b257449e4eeb8dd61c62774c1030c6d3b9e3c583c89dcb2b74771c6ef15c13b8611082749dbf03140bd4edd802e13dc08f86369db71b7c3cc8dce9db31f643c74ed7870e119a76ac41f08b13b4e3f5887c9da31374767c61d0e5a3b3661e899c991f323c4e44ecb866a211a4bac9ef12ea1452764c32f1af13b1e6648d049d8b174c6e64ec3928e1872760c0a701461b6275fc4d30c393af64f789ec9d77143412d4eb98662211a75bc5df0c5932e637482210ea21c724c9c99319720d0a75ac4ab1d67332c2fe4eb189ba353a757c7b515c13ab6722837292370294051837f12353aae3b088369d531d4438c4ea786da1cca752c7311d4720ec1b84ea186e6310c1b848bf917e020274fc4dd0c413a7626e8de8994f329c4254e9b8e961c6274cccdb06e53a5e2ef8bf89d2b33246e34e938f321c02748c8650f322b62747c5d31c493a362e488469d1735741a04e898c9e216a743c7970e353a161ec88689d0717844234e7f814e029473f4e818f2e39f44194e7f906a39f63f28ae0940721343cc8a02999333245094e7b8dbe37e273ccc67142139de43482111ceb286c498834093cf28744f34e73900e1e32738c0f502a539be501884c9cdb0c741a04e6b879637ea734c41f10fd38562698e149cbb032c72e4e67883e39963ec887e9cc703bc1b24e61872e0d8a72fc39101ea0e5a72ec49b0c1d396e1088c629b17362c4994e598d622bc272bc64b1a31395605380a50ea620d2729c7970e0139462fe8c671315393e06d83449c9b08dc3974e4b937a229645289f1063a20fa672cce513e524de5028936939b28144e64e4984220d046578c649b9337244284e478dde1e32722c99f137624ea721c6eb15c139064cc8a1513e530762e584dd0956187460e85fc9c7f029c050808714e201945148503099e14d271ece1d15c138ee7128ab49c57172c7154e39956a38de715884e9c6b0f2c4344e33846e38c617b82589853172c6144e2f8b96251c30f4e2d9b1227fa715ce2113fd38a62e58e249c4f032c06d836115793896086861e9c470c741a14947928e267a710c10d114a265c30f4e139c260d0a70fc3ff087d387605380a50fca1ebc4194e1b85ee205270cc6ab0dad385e2e585fc9c2b1f643964e139b12249a708c5ef02f5383e3ec887c9c1b0e0c42c4e0b8b9617fa4adcca10e051bd637a88469147228c4ad4e09821a381e192837297db2fb44e04e0589ba1cc2701c4a90e0138062ea88889bff04346fec42106e537ee3cb88769bf308dc3984df7980e0dca6fac933143a23526f9ca6d144a025c06780d91815327664e88d89be3191c31e8ac909562b326f7c6210a1204ca6f6c1d501ae04c2445ca0f111522f645e80809bd7134c3104de9821a18826f3c2a10536116a6f2c10d06e9378e18e83729bc3172c5684ddf81ae0d0a683c0db1a0d37761e684549bb709e43ec822d0e5d376618f83cd0681375e3ae873e915f22bc02f4dd58d3a1b5a501cbef1405374e2e58dd181b617fa6e7c4ab0e01304665e8700911322246084dcd89ba18726e5c84b01b637265048cbf0bfd371e1f188689b8b036c1a14dc389561c044e185fc92f728344bd4417891215d42674415882e01b420a4d538b86354a061c0c3023d33162068cc49b8315ec2bc87189b7b36f46dfc7c910dd36f667e886e9b7731342ac4db990fa220421c8c549b6f13dc39f87450fde09126dac643173936ce32c864316ed36b63f788348f9721bc3e487cb1b5936c65288daf8dd21c723e3c86f0f8e1f146d6c0731b5710344394da9808204da6d3c38703d605426cac65b0db135ae204836099d713bc39f4be78c7e33aa450c6af0da1226e450889b1b2926360f5814c9137227c515889b148e22846c88d6b1142)) (q (ReplayFast.packedGroup 6 0x26dc0404895936e2252479c9b711e522b64db88ac916b278445a489793c2225a448c9e11121223e4fe888e91f727f447d48cf93fa233a455c9fd1155245e507891691f3283c47c494b941a252a48aca0d122923fe50688fe91a7283446948e7940a239a4b1ca1513e502de50a80b692c328544d24941942a2502465ca1d1195230e50e88c292bb28744d141ff92ba07fa0dcc95d0371064e4ae819291832574460494592ba251246ec95d11b9231e4dd88c6917326ec45c495f937626a247ac9bb133d12164f78484907f27ec41f48e993f220fa473c9f5107d232e4f8883e919327dc41f45dd93121772242c9610909231e4b184849187257c24241ff91ea07fa0dcc8e90371064e4738192816f231c05b48c1919602da45cc8c9016d02064618080916b2304040405f9172017a459c8b300bd225e45a805e801b225c0064895912a0032448c8910019223e447800c98bf00ac62f4d818dbe36026dbc0151b6d310e0188c4297eb00cc5fa4edd802a3b726dcc03d1b71221e0108886994b1b7c6524f838dd63e0a7b5c38d1ed533e63b38cf89a230cbc68841158062045217ec09d05f9315e3778c5685f7027417d41d9813607620ebc09b03ad038600f80e081c7007c07142f9813a0be210cc0210431085601082148437008410d42178042085a120c0330481139601a84e489cf00d427344b1804612c2257c023095d12ce01184b28b67027c2d94045803a0112021c01d008516d604f85b4808f007402340df803e037a7ecc37f1aed3dd61bd8f749ad300f46b440c38072030a281c03d0a0513ee01e84fa89ff00f427f4501807a140227ec03d09f9133601584cc809f00dc02745c7814e171a07cc02701f103f601380fc81f7009c07d40ff804e03fa18ac0a506290c4e05283128633029418c41ed814607b2025c0370095013601b804c98ab00f462a411f8072047a091c0390245048601c8120848b00ec122412580720492264c02b099104060138100862f029418b42478076091a124c03b0491133e01584ce899700ac26544d180561342115c0290455089e0148226845300a4114422580520892788c5751e21105e01584169faf1d9c42e4fd5843a0a42443c6df0dca1b9c0068217110e283447b4fd390760c9c10a87029fa301c420e4fcf809205427e6c10d1d313f2e2aa86809f9316dc2994fc787f221ca7e2c4f90e913f0e36b86d103d619827e0c7af10e13efe2d4859b10693ef6417859d106d3eee1168cdc9f73155437787f70f193ede07281a090eb21d421a8b989f6b01240a94fb3845a134c3a2492b940a24aa7d8c19508d53e0e3db878d0aea1c627bcc1c707853d462e98b889ccb170c4194c138f621ecc03949ed85160f024cbc18f10d122ee45d808092530ab4148487597323d445ca8875070e2bf442789ff143a265c7bb8b891252174c5c589338d562202494ce250d3a220246dc4dd1eb521d67a88b9511b63ec4599884d1402281c4ff8a1513de287449489ed12663ddc5c48f8305d20c141858f79063a399440d88150b5a1e5c6098875172d304e3cb8a8d159a29143cc8b8d17223ecc0f1809518261ad44414fb388d60f2c1fb834100e608047d98c130d6e1b5a7c1c31d151a2b34522846908de0f2c0f5834115fa0134100810d1f0609d27d9c6eb0f1a15d438f4fb1951a2b341f98bff08d211ac0dd8305012a3ebe35a88809f5b0a8c1a04fab87d621a27d4c2d1059e0dc27d3c0d707d60d0a7d2c18f068522de02f89b7116d3e8e2e9861c9f430f2c7cfccc910cd3e7640a8d999b3227aa7cdc84507853d467a88b989f331b3c41b4f97905e15ec41a4f7d8936143a7a8cf7d17120e2446d8b751ed22e3443f8f510dbe21fc44087d90d3a137476786ab1eb93e3618e810d06ea39143114f7d871234ca7b1c64b10b527a64f4881291b73d8c1c48b95070e2bf41bd8b330496141446d8b989dd33ba41ba4f5f83d211b2613c6df1719273e188876f1eb1236e18e8e651ebe04344288a0713fe28244f78a1d1376273c499899711b60dd461383729117222c0064c27821a2a345658a4315162b3443f88810d3a389431185d50bae174c5c58c2710022e3c7c084e3001a2fd444381a9141a04d44538046911b0be402f888d124135ce6b983c092cf27f44b34f7385860b041b84f6f81960d0a4b2ca0f12c93dae3b8865f10bd3d8e7b183051ed521d61fc88749ed72a345668b9910fe220435b8f7c9ec73dcc7b18afd021a11a423783cb07e60744599831d1ed62e544288a0113fe282450a8a1d137624a449988db06820dd47c682011edd3dae3b888589ec73dac0248a450cb607ac0a98f6308d53e562c4881c9f27210c3758f9185220f027c7c10d15f93e3601f804915fa3e2e08681349427285450988669ec702e47b14f89863a0dd27c3c7f511093e163ec88849f0708b41ba4f81847a1b9c3974d7d8fb61f740408d7d085d3dfe100827e9efb16a404a4f7b865e0f027bcc31117253dde35888809eeb08846bb4f739ebe2e627b8c4e90c593d7e5c48a8d159a21fc44086c51ebd3dbe11682749edb078c0bb81ce9ed701240f5865b02a13d6e7ad872c9ed31d9c42c4f678796219a7b2c79910cd279e3cc8f569393279c4e44f6387e60fdc07f4f618aa612627afcc1317213d762e98b8a9eb720e43104f598b8a20d27abc81513d3) (ReplayFast.packedGroup 6 0x25ba893c7a5115d4496325885ca247134c890c5cb0c390f566ef83d51161447e1e6904aa2234444340511d8f5a1c6288dca650f2544660d38372a22f213c5ee4e9982063a6288ac5430ced444e0208514a223071c343510f916a23c2886c197017603e2603c237109a301c80c5109863e4422885c74f1a8544261eb8fa4a20f2b1c882c4d30a2d440e3da871e9bbf0c7c1eb8ddea203010c28b50ff987a1cca87ec3db10ce0a641d150fb8f4a287287cc0ed0341337611b8cdca1ef129c28c50f5957a004c00a89eea1e71ba46aa50f18bbe183a535c54312fe017c535800ca1df06b40588164a1db010409a50eb836606a409a49ad85920a0a34cc699112e26b2874c18f21cf31b41a150e5909e2a9a81cd03901c1438e0f88297050543865f68866a1bf02ac2eb861e913f007c00e889f0265437628c8ac6a1b724bc6958132a1b3131430450d79e160f5486ac2031815434e2eb80b10c3d434625f8608a19f3dbc30645dd800e002c2ee4c1f8ba2307a866cc3d1191432e36f8e48a193164c30e50bf917642fc5f84f4b90de21cc2f08f4b1d59431e06c8136a18b1d546a150c38206381a860c0ab06e542fe45784a1111542f637186e1111542ee2e785d1111542e6375871aa16f037406a88af116622244558231008a095a85ac65f213142ce2e58ba8a163264c70550af919626f438150ad8c9213c431950ab8132027412d50a9895617f4853c83918c9429616282cf04a9428e23d8962a143174406a8dc88943173c25085fca13f17f436e849b0e3d42762558706a1373abc56c50998eca215a84bc0db212b29245168f6387163d8a849ca510f6a2962848c5cb0c3d423e18f83d7211b03741a1508b802a004c01d508980820962840c6e90f5a4202843c6eb0f721c7a842c0410a31420e37490818e961c6a83fc21118da3c2a83dc2110e0d3d2e2068cc5189a15f4343907b0c213ab6439886f1d5a1a0a78bc87310de0ae42f08f0d1e963c5c3da87c900e606640cf86870c2241f62d08f109e2f21cc43782b90bc23c347a58f17033e01cc626868720f702ec7f64f1785721784786860d0c22194c2be84cb00e6122478b50798dca41de3738bf2a0eb1a2c80f50738fc61cfa838c7b517a90f5618f83d4a0df0d142fcc8390bf21c12674cce914f941b66578344a0d7173c2e88888a0d3176c44750678c7a215a832cadb153622f2831c2111cbb26fc69c87051cba0d12830c5d912c5417e11a823117e5417631f8608a0b708046ec50598e3a1c6415b822487ab0f5482bc20d068141563da886ea0a7176c2ec815f17e5414617b881aa09f18041a2904d893608046d7504b85ee114a824c38b10bd411e374874d0e7d41164278bb2a087178c25f8498a08331b453e503f864a239a81ec161181540ee32b9026a073233c45950378ae222ba81ac42116e540ce3ac8856a063272c726502f863a258a56acad5002a004c4d1502d85ee2932815c6df175a1fd45d75029864a258a813c38b10b540962c78bf0a04721bc439840d180540863cb886ea03f12b42fe497d8a86223c4be501d8dbe258a80dc5d30c3d29f61e68a7ca0330c941b8501785121e4280ac4870c65404e36186c5002940462cd85a50a71403e21083d308a540365aa8b6b08420e92805c61f021a2c1a804c0f7080e0d82803c10d0c4540160e3817ca007010412d50018f9e01cc7ffc4c70e3d3ff6609878c9ff7024c2d08ff98f2a29bc1474ff78b4a168424c4ff5807a00e43194ff38396048a7f8c5a50a053fbe04885a5023e18ca7f6c1c702f53f7e7ef8bce9cf72f0c5958e7b17993fae2f186f3108d3fa626085329fcf12dc2994fe5839604927f1c6f10e7d3f861138366809f02840274fdf8f322eea7eec00f06693f6e0868b009fa70cc42f288469dbb0c541598db7854e1e3a558c48909762a42544c33115112ab61ec8799151a2aa66a88866954b01bc0bd4aa18052009c1b34a9d807a00ec3a44a998dbe08dc54ac9630e62186630c837495231e3453787d6951b08446344a8981de2a161b18361056a089a540c8af034e22ea53ec31f04220d0253cc42108a529d62ab849894e31d9442e4a6f8f1a0ab43ca4a6585520892526c325084208dc1b88a239a46114a50fcbe90dd6131c2ac878c943b083c6314a15863a3f4a507c6f11b6d28362f48edc8033297400c4a05949228124feca4513f927ee51e89fa93f329944fc49f794c227da4faca6913e927ce52c89f293e329044f849ef946a27ba4f0ca2d13c126ee52a89ba936f29444db49a9946226a24d2ca391349268e52689a2812b28a404a499f9452267a4c4ca27131100de0128036805b2884016495180362542027c025009d012e012804a809b0094026404581320112021c0990085011e04c8046808b00bc0224043805e010a023c02f008d02565118094802b005404a40138026025200ccaa500312816548801893fb2a3400c49fb950a00624fccaad003127de554801893eb2ac400c49f3954200624f8ca89003127be53e801893c329d400c49bb953a00624dbca99003126a653c8018934b2a0400c49a3952a00624cfca710031262653780188117022c00c40898112006201ec03d003100ee01d8018806f00dc00c402d805a00624a8ca1f003102360468018807300e400c405f92a2017a006c9510019241e4a889068103))) (q (q (ReplayFast.packedGroup 6 0x24f4008800f070626a478b89f90b9620fc31084d324fa215c9378a510eca1d34520844f137549be008800f24de1b7c4f8875914a949f6008800f1352292442188550cb229042278a5513e61cfc3a287f9048949de00780111e2e27e4524831b108601ac0148aa110b2216c1e5864f0cb2291452085cb24fa262c508926f1ab329446ac9132a4df172c5138a210022006c00784ab24de29543ad8753135200643cc91830dc21b8c93b8707041e180470b80d9019e1a54605527d821a0c6c6028d8906e6389420f869d24f7220453452778b9604345138a21003626f44e28c051b1232fc1b991d51c4a37a430091d9019e222a937c6df09ba499e47488f51bd13c5e5248011001e49bc42d865d13c221cc9338a35065e3c5c5345267879621147868a450636003c19b8e13066a1a74933526f90e60f2c4378797108a3c345228a4906360044007834b13de49dc34e926f14a2384c516865d071a26a41088f21068229544969033185e2904255907a9c27172c06d8e131c4949e610882f723f6255c2295277801e21cc1a5833524cf499c534526f908649ba849d09314a149d610889a8a4e7258c938c9991c4949be008806b0052424e37b9093226549b63da9132a4d71ff452c52698fca2962933c88110fa0b9421e9265812a1fec52c5263886a2202930c7d910fa29a292fc799003132ee65d85fca4bb004400787530eda1dac4dd89a92196290292dc06900ce0cbc1c284191541496660f82130416037492bc4ad24ab129460552538f2e1e6438f8a50a4a3232c508524f8b421a1a926c1c5087d492e51a832f13494926007840907f20cd2922c8450c7a3caa78bcfdd14720c6c008800f1542102451e8421248a1a7478b92478d62281278bca290022003c0868373127623d471290910ba627f478b89a2a48b3f745508409147a28e4210885b063621f4321864f0cb229245228a410b9604341b9893b11ea37a426e8a550fea2962921c1ed0d9606fc44052418f4a0f94436523f8c7245c291ec7b90f6e01ca91dc2370dca0dd4088888ea47303d41b0523780de01b43ea523587960d92919c6211d9a1cc2227c237021a13740208de9133a268448788dd127a096409a844f06ed48c624885990a0548be27084e317e548b6207841100e548ae210921506e548a678b8873244f21bc20084030afa01ca912c5cb01b632d430052238b5a1a74368522183ce1b6a90fc7ad105948762e580db1326180290dc5c50a7148662438502a42f171436d521592c624d2658c31d19620d02909c10d161d30961b98c25126948465b9842116b9483e1e182ab0791483618e86df1cb63c8411b89bd07c6319c602872f06ea0dc40d98d7ca4172dcc595920987a640b2903cd99102548160dd86d2a407346c1e382dd12514806110871aa28b16cc8a28982a3ff0f9c0ea845aa3fb0dcc8ea842911754596433886507ce0f942b49164a3f7270449591f98e0647de41d8340a32f21bc43982b9232e01cc2bd86d10db6118c8fac1c103d9465e0ce819f232d47ce25585cd2307460c38051f184421ee43db835f06c6067c03951ef8dc60c844734c0984163022839c6ef20e547b61f487a510cd47ae371832112c547a601a88b123b1479e31c8608a3cb272440a51e39b7218b28f0c3d90d1a0d0c65d85fea3bf0df46bb51dd8386047a8edc6f113e547662c891d7836e2fc28eac373059a0dd28e9c5d509aa18828e8c0cd06460d0a8e7c769009214da8e6c7130e2a15fa7fcc8431ff1472e00a8038a39307ac0a951c78fc61d028e2c0270056184a450c5bd1141470e31991c18b4a35a28dfc49b0c1146f61a28caf193146ee2638e9aa1bb027c04c90dca373170c36d47bf8f7e21ba8dbc5cd0ce146d605c80f8a3670c3c41951b183d611aa8d7c5d512c546b687183a2a357036c8734c45988a0d0a8d4c1f5042d3a1e1008e86a34f036c09942cb85962fc28d2c8dd1341468e3cc881ca3431e64409512b916e44aa8cfc9451435467665f88e8a3370bbc229519983d61b528cbc6130db61b542cd857910ae14942e351958572104a8c9c51b090e132a8c8c5e10c19463e247859f09f5463636a86db0b36171a8c5ccbb0c0146263218ba0a30f1acc357908aa30b16b436c5183985e23228c0c21104ad45fe04f809d103545f605180a70dad33f63e48cfc9b7b42ac1088ad68f9736f452c87caa2f7069c0ec517983361b6a8bbc4a70a1d36f66de86eb0f6a00a4015871ea2eb009c0158613148945ce05180a70db545c62ef860ca2df00d40188620a2db229c022516b84b6095c16082fca2d316e436c51678d4e1b528b2c5b300be261a8b1c6770cda05840ac868b181536f663e840d1b79442e374910aa2c3078c236515f94fa2eaa8aec0db0c01456e32685e121b12fe63208bf8a2b31cb441c861ca2af0f74434515587b6454e3d08866a2a30b141678258a29f0a8c433514d846e40628a5c6e704621cba8a4c489228f15d4265514592ca22c41078f4ea287443430850f38e9e43ca894d1290a1d45062e685fca25f1354897513d898a44f289fc0cb0c2144f62ef863b0c1144ee36f8bcc85870b0c12c510fa21e075a89cc1fd050544de32f8a70a26b33bc49a51338e361c7c3b284c89aa3354474251319aa20d0a897c5d50c390bce17987a1102944b62418542a257275c3d351299b12) (ReplayFast.packedGroup 6 0x228c94d841f10f60dcc5508a3d1fba4aa440a881d08b2114c2c481a7031222ec4758d5903ad3f7643d8aa1147a00940148011001e4a244ff8c050636107c1b8822d05d2296400c82f7146209d41b981cd1ab228b41c08fdd0876491e35a80949ab30044007810d248d2a8694e928f24923564550529b8022003c94489ff1b1230145038c3d1d7a296400c831b10fe1f6440a8f730b521f6434e8011001e4a6c5138a2100364a9c35b86b10d56291404a8a4913461734400861f0c3a26ec0898f81245d492e008800f079e0f7c92552a985de3ea440a529d801e00444fc92a9134a0cbc4f792a7148a4a245008cef253a2fec43289fb0d1a268c53492ab886a24ca954d2a9142e227494452a987324a74008800f108a019c432886707a63c344fd8a450d1a268c53486ab11021a0c21c817aa5374a6c0828a2d001e00440888a050206211432286310d6229a294dd289063627fc6028373083e36249538a450ba229a44408f770d3a4a6a953c8451e194a9606a8342a547281451692a18c8a18c294fc8b1036a2fc294ec011001e296400c884324a700ac0149252a537187c524529984260f7c1a05269851a1e3a52cd26914d221fc43e81cd1086004403586ab0d6a296294bc8450056009c008800f0b9618444fe4a59812a156416e879514b149a69348a689ab30044007887d10fe073420f928f086e0df404a89e10d86356452446f999de1be443252958bea258a949c6fd0c014a462fd8344a18b1f8c86246f9996a258c37c85fca51f10d47ee528d8f5a2962945c1eb08e14a26008800f149a4a1e42589f6a4eb08444ad5245839a071c1e2518b8d6a3122779c027004a054c0a781d102063bca7e6c31104fd3566008800f149a27dc18d8fcc9a67190c69d4a4d949a34cc6ac4fefa0d623dc10a4a4d9ab2190c5264f138e7e1d143f78244949b215c7898a35065e28e41bf8a3d0022003c1c189a9070a0d2c7f78019149a425e43989f89fdf356442280111c7a1d4c7f74a4d87a60bdc526900f14aa25546428cef1eca2942849c6e10dc62222789cd591e26333a836c211212d3c4e00780111e2627e46ac9245108601ac014906d2125425e2558c65068a20e48c5506da0da29046ac9245148a12ac00780111e2627e484b875b13761b7c92e89e101b649d493bd0210e0149d618d89c7126234741a1525d8c9646961c6885aa12f41b45208d59248a291400780111e2627e418d89a90422425c4e389311a3a0d0284bc4ab204241ea836c00f00223c4c4fc831b0eca1dc43ac876b14a226a44dd8019042241b44e38e5b0f2e21c41e58341249224b411b8a3d121e425617b8254a0db35649228a450c2a0c6c4898931068a036c84a8a3d05ee3c5e11b82549e2735649228a450c2a0c6c008800f1e2e3c4c4f887650ee21d643b58a51135226ec00c82110f32318c79089c707c624c44fd909706893c4e6ac9245148a4a1c52884ab24ee3c5c30a831b0022003c42d8f1307c627ec84a838901b626a493a821110c641b43834f139ab24914522928714a212ac78b831b0022003c92e80190f3246943ad89a904223c4c83d51a58022003c00c8d59248a29149438a510956141478b89bb0eee3b6c1c689c513c232fc06d91a4a50f141493b8f171ab21d343b3885b250e356442280111ec63fbe7f786310c5a030c04884fc9fdf2114008800f1fde1acc27e80c30c65478e42286b123c54a1e19b8845145229a47bb86b10c6218b443e838f0236315293bc6431ab149d6008800f095618144c88995185e24c41a2821114621db43ad801924b73b6c4dd51a59ab2491452288450022003c1c686050d1a268c35386830c86477431850db9072180278bcccf1ab30c6c008800f14923c5c4fc9277148a172c92d89ef1ab2278406d91a514a2436c52e928710ae216432c8a410956487430083e3132a27ec498838924ea0d12943c0db0022003c3a9876b0eda26ec52089a904224a141a251a5801e004492d89ef24ee29146ac89e101b629242e58843005600a438e87650e9a1d9c52089bb1352010426e810d1bd24694099528589ba010406d85cb125a249c4978d971b1234ac28b8dcd1b524a0e2d6927f8d3a49ee0e886d6a1b7003c008925b13de49dc5228d5913c2036c78b89f906361e6486d8aa995520d0a86dd0db001e004478b89f90f32496c4f79277148a35644f080db06360f8c93f89fb14aa33ec42b89a90cb208445208345095624b4617907aa1b7003c0088f1713f21e6492d89ef24ee29146ac89e101b6292418d927b021a49fc52a875b0eb226a452082110082436c1a2527f801e004478b89f924b627bc1ec89a507c627ec1e58799144e28849068a691462498c21a83890d6e1ad42348305012949ee008800f243a12ac4f887710eb226a479089ba9ab3003c008925b13de49dc5228f1713f20c6c01380250cba49fc1c58a3d07c6215c94080191ab207440a58fe5024a072493d52818ebe49745284d59a4fe003c008925b13de3c5c4fc838b147a0f8c1c689a924ee0c6c421806b00520bdc22d895712aa24ac67783410422356293fc65d24fb003c013802502a649be0a781e10249496e78b8027004a49bc516865d24b60e148e4526fa4ee49bc5224a7985ee29e293bc8450c9e3caa937c31b149204341978a3924ee0dfc51e842106e624ec47a8935196a)) (q (ReplayFast.packedGroup 6 0x11540e8814b1fca1b52947c3e3002201ac014895712aa24ac4738cef06821b745fd82110f2e44cc52850f7875a00440078c2313e5081e8ba8a451e1a28b418e9247147a004400789f7251e196c5208851140227fc5058d39180a228c8469097040e109c7b9845903ae23b447788ab21ed425e18e842902260dca103d247147a0c748ba8a450022003c4fb8f0d145a4a3c32d8851140234e484689ff1b12281c6cb8a410b96289c510820711522fc426c861d0c42161c088850f0a2e129c24e804325a2425c1a052d1944e288400d90d5841a4352103d247147a0c748ba8a450022003c4fb8f0d145a4a3c32d8851140234e484689ff1b12281c6cb8a410b96289c510801b21ee229c45588bb09b2187431085870222143c253849d1166222c1ef8207068142361f0908ca1ef21445008cb50022003c84b88511402281c69c8d9706860d0406a8a271442006c968888b0406081c02190f6a5a3289c00d849d09aa385c28785150ad24b44021529d909e348422a50f791624ac487b528fa2ea004400789f70c2a4a742f88a690d564a3c7868a2d063a491c51e8027004a0044007884f13fe282c60288a306e6040c0a581d1212e115294ec337248e3c34516861524fa0e44008800f253a27da971ce2d1b994a761259175148a172c30a8f0d145a0c745138a21004e009400d800f109e28044ff8a0b1a7230146c488a325c64a740a58103024a4b948ea83750c3e18840d183cb0b220d0c1a088bf01aa07bc481922f04814a769238a3d0022003c0e88ddd253a26926eec4211bb94a767868a2d03c207449238a3d075a01a4033800f10e60f2c22a841f14d24a740be83c925d24bae44182df012a1fec14852e98d6a025416f887ea53b1aac43786810da2220c2ce929ca5c7491c51e884f1416228c4ff8c051e1a28b419b806900ce009c0128011001e27e420e83e325ca4b8c0a552e58c2a0c749238a3d075a00440078103024a070c1b981c908420f0c4d252e39e1a28b49238a3d075a019c008800f03a2078422a841f0842269453483c3126605f2911c9ff1b12281c6cb84dd1b9a488c28751759e1a28b432891c49e1b003c0089247147a0c748ba89f725ca27e497189fd25d2292408683e3144e288400d884f140227fc69c8c051b1247441a0837323aa0dd40f78f0d0b9247143108e250c9a476452091d311154ba6015802725cf18e487852e5801e00448ba89f71a3a0c745138a21004e004400d800f235627f48e28f0d247e19342e48a49109e29040868a0113fe34e46028d8923a20d041b991d506ea18848e98e2503de222c8ec52e387c646aa96fc59d0129496e802809505be0f228bac31d0022003c92d8a49021a45d406d92e31c260d0c6f7869d125e27c4695865925bd4b8e92392d9147937be06d85cb243a0d0c493892f1b1234ac6f752e18eda0e3a4c9c0db1326374a96fc13125bb074436a525b8c863cac52280db024e0c749238a3d066e4b641a1925b14a24b6e42d88570ece0e3a96cc011001e425e1e583e3212d496e3218f2b148a049c19b8011001e24b461792d924b627e296cc92d185e049c9238011001e216c42b838f0eb61dc44dd8a410dbe49de2559276a5af1e64436525ba48e28f41f1831d066e0044007885b10ae0e3c94087670ee21d6c00c8a5124b62902923d24714d137d60998df506e94b563b5885ea5a709143a452d1841a22c2967c7a320f615b443252cd815a058a965c3e922a54b260848372a58f12a42b4850ea58b213c7168620a51b4a3401580290ec61c82961c5e10c21252644b8948a58318f4795c5df1e554ae636f8e40a2eb004400789fd0c9e45d2925c69510c9309608680db1849472632e91c8a48f4ae4923924b10fd4afe49e8374a48f10dc21c9246a57b1b9c4b152bb8ba62faa95cd24b10f94a262e69288a56f117c36a52b587163182959cc0506e94a9e21c86c511010fb644b894907d94a8e31b863b09f94a76008806b0f02156a94dc6dd12c5492e925929788721adc440528981b64782935ce3506c9499621c8880a4c3232c4ff524ba4d64992684c2371a122132924cc3f20312a861f983c094b30b6418a4a4d9ee6206a1d6c011001e0eb44fd929d249221ca0c4c4590312114a1d6c31b0022003c52c8019149a27dc94489ff180a492c550929b06e208b494e802500524a5c17482f7146209d493092070f2e29a44408871075a0d2c19a5297a4964a6c008800f2512282c4518a071d7a4a7452c8019252e2072925c011001e4a244ff8c0506364a6c50588a3140e3af494e8a590032492c17792a9252f39ac229524b95420c6c008800f251227fc602929b06e64a8c9538a452496040c50588a3141234ac5008cb514b200644228a271442006c94b8a050c624a8432089e1148216c42d78bf11162075406c8455026e06442868604a52f2a8418d928913fe301494d837325464a9c522924b1416228c6c48a01196a289c510801b252e4abc95888af1176161c7a252b18ace15a470b52afa55a11540c581871c154ab60c8818d1c154a8642292a0a547040c4228011001e044c08492a2a4974a6c008800f2512282c4518a5900320bd49258452a53729a4550928f883e22027eec011001e1b7c4f987f514a935662e68dca954329a494e90210022003c52c80190636289c5109289140e27fc5058ebd180a) (ReplayFast.packedGroup 6 0x199c4fb8a4113f201a451a83ad004e00a41b28db11f4129a67d0836494830044007866713ee491c51e8c6b00ce01a451a83ad0056009c014905706c60d9451c885307960c945008a0713fe282c4df8cb51b2e3014451837308a6115417b8a31070227840868129025a281431c8641148a29045348a551972294425590db10221462534c0670022003c33389f7248e28f44298a01196a01a451a905714720c9463589ff180a0dcc1d6802700520d8c1b283cb1416228c22982f714620e044f0810d140a18e4522845502521904520810503aa0bd480c8941047a49ac2e485cd074a268c53481550d561a0a935c011001e199c4fb8a271442006c6e486010ada45c624e8c0aa1b712ac86d8dce9b63004400791708ccf31ac008800f00ce49f49238a3d0022003c0348a35075a009c0148363070626a4333801905ee0e144f08365079604346d88a2306e536c69238a3d0022003c0348a35075a009c0148363070626a4333801905ee0d941e5806710aa00ac19289a520ae27e4229895519de49ac4338a550f3236c2333ca690022003c033866724fb190c50246678022003c33389bb00d228d41d6802700520d8c1c289e1070626a40339247147a193c32c8a45148249b62e5844ea4d700440078069146a0eb4013802906c60e144f083831352019c9238a3d107a113c32c89f08ccf00440078069146a0eb4013802906c60e144f083831352019c42a802b1b5e1fac528866714920434530864f0cb2291452084ab238a0ddc116874709f6496e35a887ca38b010449c893b1b2e34ac47a9085026a4a0c8484a61883e33d2333c64300cf29a4333800f002201a451a8325134a415c4fc8a61238a291434689a324d60f2c03392470d5649b44fb884f1416228c635925aa4db346444086d5087a07b292dc6ab24b549ae0348a35075a009c0148364a4b7491c51e90f7a5ba115282bc3ad004e00a4795c3ff06c929860348a35075a009c008800f005243dc4fe8f2b06c60d9452483cb10d2285c50d8937113a228c4278a6118d60e1482b925393c245d60868376a1ef01a451a83ad004e00a49358069146a491c51e83ad004e00440078029142e286c4c78937113a228c4278a6118d60d9468c9057079627841bb84550206043409490f6a2e31e6492989f30dd62942333c66718d7496c534466780d228d49238a3d075a009c008800f0052199c49a8939126e24f44df8cb5187a255c505884f14c20d8c1b28383070a0f2c4d489e108aa114c17582f705e2074c0ea8a5d20ae34fc4dd916314a21b7c398917118d627f28b8ca271442006c398872f0b262fc445884ad19321c041028571217617f28b1c75f10ad31ae008800f1a7e26ec9608a4909ba215c3b589f08ccf0044007917112ae2274943917112aa33bc1b8822d06e6040c0348a35075a009c008800f00520d8c1b28383070a0f2c4d489e1045e08dc0868a55140a31ac7958a41148a34d44d1866713f219ae34688688ccf1734008800f00d228d41d6802700520d8c1c189a9070a27840208365079625544b0894112ae24344c79247147a289c510801b07fe34fc51c8c850032294417b83a5074612ac12d829712c617f437086670cd6458a8b8c37122e2415c530517186e60dc40818069146a491c51e83ad144e288401380250022006c007802906ca0f2c22a845303a2052c42989e1140204340948cb5128225845028f2b148a43dc4fc83ff147245c42e485e70bfe18044d18963074a0e8c0fd847b0cce19ac14a9162a2e33cac5228a01075a00440079167134617344b186dd108d43de0078011140a43c469a89a2a1e3173434685fea0af01a451a9247147a0eb40138011001e00a41b1836507060f2c4d48453046e0bdc52a8d3f14b940161ef90569fcb0f7c1a08fdd8536114a786c29718153bce31f90f0840f1d5c3a0406b91f6085a034c06900ce0cdc923806b083a29a40078011040e28143588f0d145a3f747799247147a0eb40348011001e107c21089a525d60f027eec645004e00940f0811b02953bce18e9247147a003c008806b13f20f8c7868a2d040e28143228ef314d21ac47ee813d0da93f761f18645004e0094008800f0296338c69a81d1148a268c22a868d1d332554514ccef1b8d01ae0358a688be3347422a409585ca1112035cf0d145a003c0088207140a19140139171063a1ac443e888124b60b9403589f7012a17c409e811b25be1b622f8c6451452009c012814b0c6a078462a40959e1a28b40078011040e2814322831d004e009474c814e80d70044035800f005231841c680951351081e7868a2d063a0044035800f005218548ba82070cba49f41c689a914d2401492d85f110fa025604a86dd1fba294493689f28be30c747868a2d040e004400786150cba49f41c68a69200a215c8ba8a45248e28f41d6802b004e00943558fe50be2052c87b88470d9a3fc496c886f0a664a043848776a4b7491c51e83ad00ce0044007841f0842220443f89a50d6a1adc355925a98830a3421d83c8812b1974035887d11021f641728c4114aa34fc3ff9033012a171c0f086d8a00b29a419b924700d2019c008800f13f210749479247147a0eb40338011001e107c21089a511020f0c3559004a51f491c51e83e3040e00440078f0d145a185432e927d071a26a48ba8a450b960c740138025251e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c913522d801e48b28c3c00f230d472e00791ca99fb003c67e523d801e48f28f8c00f23e1465e00791969d5b003c756508b801e422a7a5c00f1e95400600790008117003c0454ffd801e3ff2044c00f011100e60078038811b003c046403b801e00ea7fac00f1fe900f6007803c953b003c54e47cf801e1f3a7a9c00f1ea5304e0078c129e83003c7a04d31801e34c2662c00f19891f1e00787c698a7003c6294c5b801e316a60dc00f183501ce0078072982f003c60b4c03801e300a60cc00f18314b4636f88ca9c33029c0518e18a4b3496470552c1a5824b44437884525f2194c32b92fb10e618440cf92f6a5f715f426552f993ee4b4497c89b6a583003c437899f2582211497d860ca5a34b4443752f9801e1bdc422886f133e4be44f98c030f76132c30892fb833e21ca97cc9f3001e211401e886f0f2e210c01d92df13de1934304849b109e28044df870120f61b7c4d489bb0eba1d1297bc35301f14bd62ba8558a5e70ac418b52f1833205ea977c4c70c214bb6154828ea5d7066c23652e588124b9443852e9863a3352770c37b1dc1475e2c391d6a5cb27cc96fc00f133e300c96ec41110e54b663778748a047003c81152d18f6a27ca960cc0313e521b61f1886ca51f12b42528c08918f07b436b47438dde1f8c3a1454598f213842a288c6a51b18842c8861ea4fb318c50e927ca50f08d4852872ea4ff187c93f8130a507083c93ec205181549ae2e586010422494c2528345069220ec19192ad0e06223c15288b2a4a7082c1908344a48f043409852358ed62942881c6592065297606d8a5ca0db196496a50578eda217a81bc6cd0a6535466a88c689cc31bbc3fc92689b631fd443f4cbd8082415c8424c6b90421b5a52ec4ab197a289a528c65910ad292627e8636825f04bc22c4a45821629120dcc15f084a06e2522c6a121212906178820f04a928f626e84ab22251476020851c8327075406c819294730f3451ac31f1e4128c63f2887e945b1a347594a27842241b441d8c649443127c37087048ccf143440e45f98b7a20b228ec4d70a290eb634082538b521e32128c7fb0d7e2212034c49d0c0100ae17b83e31ead00a66778954804f078c369401b859a006a012c1f903de0d0200dc2c108a500463759102801f290452e802514a2003c9468a30801f0044007802b137601a451a83ad004e00a41b283cb18d6199c4fb9247147a289c510801b10a6281c4ff8a0b187a3014451845308aa0bc4175823706e220ec1bb87310e5e069c93e82530b26062c2b888bc805700945288a4114ba00ac014874b1b5d019e7228620804b0044007866713ee290452e8c6b00d228d49238a3d004a00a442789ff141630144518db108a60ba412889f124d62924033876f0bf209fc116838124a5019e9238a3d18d60044007866713ee019c4278a0b114636c422a825113e249ac52489ff180a48d4229851d053e36245008cb5135228e41758a451cc240dc32d8a2ca06f172c6359247147a289c510801b021a074c71283770c42164411788bb206e42fa935c64100cd48d66358011001e019c1948373020a0444516864914093986008800f0cce27dc033884f1416228c5008cb518d6491c51e92af0c82281252ac3290ba317444b1451d8022003c12889f1248e28f4635866713ee019c4278a0b114636c422982e9140226fc5208a5d04a608b42fc89a9049a08dc3818a550dba1d544f987e31f3e1d0c4fc851d0f5e20c251cc66700ce01a451a9247075a009c01486551cc117e601280290ede09e2128d247147a31ac008800f0cce27dc4278a0b114636c42298a01137e29041288253058228e42fc84a90e0e1c040f7824d0dbe090417d89239206248a51cc011001e199c4fb8db104a2094c1169247147a31ac4278a0b1146114c1748a01137e290452e802500520a6c1788c63146229543ab82788bf3491c51e8c6b0022003c33389f7109e282c4518db108a6094412982c108aa28044df8a41144e006c2fc818b1162248491a82fb148a093484e42538022003c33389f7109e27fc6028c6b00d228d480c89a51f3e49aa128c011001e199c4fb9247147a31ac4278a0b114636c422a845313fe30145038d97140226fc0348a271442006c14f8a39031615c445988af11f609441bb8371034e20ec1948327111e127c382821504a60bac28c85150b0a22ea128ca27147215c400d9247147a31ac008800f0cce27dc4278a0b114636c4229829f08aa062c45889831242281c6cb8a41058248d417d8a4504a212ac940c51920af14542c285b49473491c51e8c6b0022003c33389f7109e282c4518db108a60a7c22a89ff180a281c6cb8069146a0eb4013802924fa17e4254856b0f4614644fc825120ae28c41b18a3907020c944f0812d06e517e6008800f0cce27dc6d8927d248e28f4635884f1416228c22a84530bf248d44fe527d8022003c33389f7109e27fc6028a0119de31ac0348a3520322694434926ba0ae27e291aca27003648d44588921075a009c0148069146a0d8c520866700ce491c16082fb049619441cb523580ce491c51e81d50ca228b22fcc011001e199c4fb9247147a31ac4278a0b114636c422a89ff180a280465a89bf144e288400d84ab0c0a17f40c3883d0ba2173c2fc88b306e207bc4474db180d228d41d68027005248d2520c011001e) (ReplayFast.packedGroup 6 0x246c4208611017602e466b8ad51c2a376c5684e158de61bbc42092a29bb71b74572c5d3205d0a1656c877f15d22b843778add1096281c61e8a01137e1b7405380a50142019424d935d0e021c1429387970f3208445728ab91bb620c2030c77f15d22b844258a01196a1bcc4cf884100ca0a14030861103ff19349ae40618de6267c56c877f15d21bbc56e884b140232d414281ff19de246c4218841014e0294042808300c6021c0328acd26ca01841138365079619ac56a86810f061e1c43388330f322b92030c77f15d2212c5008cb5050a33bc48d886110860214041806300c2021c1bd823104020d941e58419132e19ac56a4997908230ca118c77f15d2212c5038c3d140226fc36e80a7014a028468b895b18ca2b943cb899683ff2b643bf8ae90dde2b744258a07187a280465a89bf0de6267c42188410dba029c05280a103fe08c414283630402345c4ad870515ca1e5c24d8611159a31944cbcac90ede14d470a8830850b246c42080850106021c06580bb01de1a0c56690f115a908c648d884310820214041808715122a1456680cb017643c49a641ff95b21dfc57486ef15ba212c5038c3d121e280469c89bf14161bcc4cf80a90dba02140418063010e43d41158ed10f461e947718ab9151a08443829287050a07fc23a8df883ff289404b88b314da07fc118888e850b34e467783eb132e0d220ffca6d012e289445988af111e2454190828503fd3b8e05280a1010a092413a4ed18efe2ba43778add1096281c61e8a0119de26fc379899f0152246c42086dd14da02940508097010a020c512808710ca256c3808e5b0426082c24d856d157209d4116873108ea222445786970d262b3456a861101761a0a48dc91b15e13a464258ae8923745cc48d88611da22b747488ac90efe2ba43cb884b140233bc4328e3f0c9a2b32768c06300ca1bbc37487d49d231a743bf8ae9010a020c04386ab22fa2b546f8c5d31bc34b8c425491b9be2246c6f08ae50d3a1dfc57480a7014a021404180870d622b4442589ff1b121aac56a88330ba61fac6e68adc9be3246c4208ac91be238fc5668e818c9a18226f8c91b1bc22b943bf8ae91d0239ba6f0c77f15d221046f08609159a37c471fc0850106021c34686ab15a9378634e877f15d2021404180871bc22b243588ad1109627fc6c486ab15aa174c6e68ee49be3332457086eb1d2137869ad877f15d2021404180870f32212c5008cef10ca1aac326934f15a927163cc935e9237123424d877f15d2210436e80651c862b649b284cb138a2b9448d876f0a4e2ae4306884b140226fc3828211157a03bc4cf49c58efe2ba424d86dd0f323284380491b814e029441b477fa6b645cc3278ee312362b9437b9173014e02840328acd26ca1dfc56486470ed638fa3bfc91b15ca1dfc3b68ab922e612ac7718add0dba029c0528de110661e5c38089c512ee190c32e8ad1147a2ad26f0d1731dc62b7436e87d9014e028c32186d715a21a742e58ed08eff246c57280a7014a2b846f0877f106d378605380a51069246e37b884100ca378455e8df126ba246c566861115c203bc379899e9237246c576879915e237c456486dd010a020c04393610d1a386456a4e3f9c7e124c29a4df18cb245ca48dcde1157a202c37b80850106018c032891b10de21cc3e8877f07fe2bc421f887e9bc345cc36e8de115c21bbc9b38add0c8e18f46f88ac9159a1c0476d87971de94d9e56e8de122e61bcc9b38ac926d221bc5768edb0c9e2b329b4cadd00c60cdc37b822b22e602143cb8e5b26d22ae29b3cadd0dee45cc3298e3f0ee22ae472d87970f323bd64378aec9bc345cc6f08659159137868b98de10cba2ad26f0c06522e61bdc6f09367159a12ac4e28cbf01b618042e58ef4a6d3092497b53679082194c9ae86109bc3271465f91730c9e018419b93671592032c56681010956192c6f08600a6cf197c3298100a6cb1234267536382f21a1a740c0a7014a3a029b0c4ab26bf1c046178a1910c94d7624684caa6b72b843758ad8a6b3193c32c917d159a2b242e5935789ba12ac30e870126ab26fc4cc5353891a4bea72ac7eb1ca945f656886b122f94d464b1893518594d3e3468acca69b1a0c56a534b8bc643429a4c49b0e314d1e0a88153017204929a2c0f50c194d0e382883b06894d0629c92190a754cfe188882ea6231d44988533d881a300a30cc83d0c31451e5f49146a677005c07d533586c60d7c0cf9334a6730cbc1af933787f60ff40395335857201ca999c89913c94cc621d932f8ffa2212996c86510d21e7c1ee88aea2b3319c6c49158a6570a8c19e805f12c6276437d87a69f3b0bdc7ce53298bbe18f430450698bb241a2993c19502f94c961958962a64721cc43784031a614c862e68beaa5bb4b74601531fa3ee1c1298ec5c50c9a1b4298dc6391d6d4c663ab931784861d02701c7a31c054c565b88f3b16b54c4e19886ef153a0cbc7fc85770912123c39f8749048a32e4988c7570fad4c3e01180210e0d4c3652a8327111d4c2e37d91f6a61303bc07b817ca49f17849278cd6a60f2ad400a801313c14ae618e92b8a60b0c741b852318a7648c429b5303817e03f2980d2ff06e20dcc11b810d16094bfe5cf914d16994bf62558c10a5f30d8c05f8f40a5ef0294050827910aa09d2914c2f51179003e0079228a44f)) (q (ReplayFast.packedGroup 6 0x29c05186d70d3a0214041808715aa174c71b4aed8366187a570c3e715bb1a5c4344ad98d2a129c2fe4ac98936180a030c06115e12b161f29152814b0bbc91440a18f420bd440a40639996385a030cac500c62bb405180a122e645f432e865b0b962ba45648df3014a3acc4258ae1093612ac50089ff15b232d467789611b1217fc0658e1f15ba1374310810300c20522137c8a7220101860308f050e321c7c137877a9c3f018c5768061010a020c04387f510fa1a743558ad51c3319b4432853d0f2e1e32052cdf322fa2b148b9865d15d2196c56485cb1cfe029456e874b1d6a2b62052cdf3158a45cc32d8ac922fa39f40524df380c62bb405380a31c7e1b5a052c0a5014e20cc3cb85cb1b863bf456c4ac59c3e3a445789173158a172c55a806315da029c05180850106021c32c86d71c322b2434e8e3f15aa37cc9384e278e9a21626f9c5cb00c232d467785ff0bfa19ac432849b0956129c24e83cb0f2e0a9456c8df30e321d3442a8add1c4e1374373831b1c81387e05380a31baa387a710c6f90961387e4ff8d89158a172c71d4e158bda211a6f0c89913721a8a6edc3e50f423e7a6c9c595219130ce2f78c329b0701046c14d6f8936364a562d17d15e12b063468e6e957b0f4c4334ab981f60d92536c3e508a528962c385951025267e1008c628f534a4c72740658aae1a02031caf110e645f40418085010e386456a85d3014e028c36b806315d2019434e885113fe30146c4861d09a62b846d887f525b208b420f80850106021c70f837106970c7487a406590de426c0318ae915ba45f40418085010e386456a85d3014e028c36b869d22e601943268de11591019656e86df22fa020c04280871c322b542e9886f0f2e029c05186d70d3a45cc56680650cb64d5c564406580c62ba48be8083010a021c70c8ad50ba6029c05186d70d3a38e2031c86f0f2e029c05186d70d3a45cc321864f0cb2197455a8af110e61ea40318add1d5e4d6456c4063879601844cf806315b21d341a5885880c73954042808300c6019437b87d11c3e36c24cfcacd15a2172c5648797010a020c04390f501b6267c97e8ad8933f2b340438085010643d456880610e9a267c38e8c590936122c79c921c933f2b340438085010643d406d8ad10b9608041a48e21124d1ea65648ad10f2e1ea484d434b86ae0d2c38e8c590916211a3d4cacd0b962ad425586df15c22b746d887f50f522ad404280830e0e08044cf8ab920f6387c55e499f80c2021404180870eb64bdc39f8e1f045a134c7c690f48f5338844de477f91d6075a0ffc3ff1bf501860308ee4812f12ac65140619c862b643bf8ae903fe2b343d4884b140226fc04b806115da1b74320927715911ea604b8e591d81140e8d5849381b635ba142c49309f9025e7218ad90efe2ba40ff8acd0dba29b404b8a2515a2172c4258a01140e27fc4df8cb51b2e30f46c48c79050a2b246328dcf095613746e682a31c2e180439687310c424b1c0c782cf253d0a1604387230a06390c0ff806526ca029c0508535050a14ca281c4930a050a167218ad90efe2ba40ff8acd15a2212c50588a3140e30f45008cb500c22bb436e8097144a376c4cf879710ee0f2c70a8abd07fe10245608ac508424abc229829f1da2385c65185711166017c47d89d90f520a1417b872f03de0852768c99f00c22bb4721879710ee102456283cb15b21dfc57481ff159a2b444258a0b11460ffc560842108a60a7c5008cb5255e1b745038c3d0b9627fc6c48c79180a29b404b8a25094a3b441968ea09da307fc5668e4315b21294256806115da1e5c43b83ff15821dfc5748ad1109628042e586dd14da025c51288b3264a223a70ac06115da1e5c43b83cb0efe2ba470a92e89c3b0a7c2294e159c862b643bf8ae903fe2b344258a01196a172c37f860101b6196c55a499f9c862b643bf8ae903fe2b34568884b140234e465a89bf0dba29b404b808501062894043870118c62b84379899f0152387470a90f49c3b390c57082010efe1c8c0308aed1da21dd470e8af09da31dfc57481ff159a2b4442585cb13fe362405380a50146028413a8381156a37547124e15a4b24a3c2fd81911c45376e391808504910a163cb880f10ee0f2c22941ff8efe2ba47218ad900c22bb442086dd010a020c0438285093612340ff860d0196267c07790f5109a28044df8d390e021e5c43b83cb1c4507fe0328e4303fe0a160418085010e0a1456a877f15d22104304861115c21bbc56e884b13fe3624379899f01d22ad4326863915922b444cbc4dd0ba637a248dc7af10dd0a160308aed1082184457086f3133e02ec343878310dd08c60bc83c680c3246c05180a70da6390c48d877f15d202140418063010e2b6457086ef0de62b744cf884b0152280465a8cef1a72018487a822b050a376c5668ed104622b4470a8ab501b643c456a899715820c7c1ec83429c2b21043248119149108c63bf8ae91096280467791ed1a7232d470a80db04613b4634a87a310c908c63bf8ae91096280465a8d3919de47b470a80dd0b96281c4878a6d012e289476884ab094a4a3c11890b715713b4606e89bf0dba025c51287010e0a1e649954e158b9629b404b8a2524a6382c30086970d2a4952080c1470201376e04380850106018487a806315c208ac142877f15d2212c50086f3133e) (ReplayFast.packedGroup 6 0x50c63fe8ba0a85f1e5c7cf542d864a0e8aa15cc6d1bb1509e3a487410e9e13ea7ffc80110fd103ea13840f08223ffaa13d42719fa21daa14c5df0bca178c5025427908a03dc1b2542587ee0fd40395423879639b2a10c74f19d5507e43b941d88061004039541b90e621bc2018cfc9fff21040398cfd1ffd397e1af8e5f06c94c269848364a83313747204e1d854a38727eec2a11fb94cf63f387e900253bd60748ef480c3018499e533580c24cd299cc06126714b7603092dca6470184991400f80c2003a913c061244d48b6030922ca30f01848c34cfd80c233f291ec0612479478e03091e2a3e301848f8519780c2465a756c0611d593d2e0308f4aa00301848004ffd80c23ff2009c061002500560308014a027018480947cf80c21f3a7a9c0611ea5304e0308c129e1f01847874d3180c234c23e5c0610f9536e60308db8998b018466247c780c21f1a62fc06118bd314e0308c5298b7018462d404b80c2012a026c061009931560308c5480e701840394c1780c2305a601c061180530660308c18a82f0a941f654158b962faaa09c21318c60a941a0541180c2422c0098015007a1d1aa07c0f5033a48e4422860ca81b0c7c5f5540b856a08aaa04c061002a27da78fc0610d7e1b0478f54078afa1842a02c0610442480438e857d2669500e3158ff2a803319c6028df910760dd29c2c6b11eee21f4172843f270a06fc31a851f0db14ffe03086b11eee21f421e8c5527fb18b431a85eb023d4cde0309336a7f70ae415b8366a7f300a455e4fe181e20df47f053f7909e4fd62108c92a7e70184601878ea7e318b431b8649023d4fbe030840308020ec4039854f0d094fb6030801513514fae2d193e98bce1a029f3d3e50c62177c2f580faa7cb02e408f4f79839a3de278acf1519310fbe11b86df04221c144de89c718ce301448989311be61cc41b88375250e09541a083450b2606cc14e844b031a22ec1f753e390861d147f193e185c60912894d1290c4133863218ce0a7bf1834308864d09954f760308013002a4b7a9edc7930f1a0b7c14753d980c2004c00a89a4a7af1e449eac2dd051d4f4e03092dd10dd408e0309022a0af0e2482b53d18b3e123c2ac48c18aa60a420abc0610a9e01cc0b5868281a722c444580d302ae23029e7c33313dd4f364008884a7971b5436b86410b8d4e060e19380a79304e49e3c19b03d94f163a58740a78712ac28753c18e9e1d029dfc171078d4ef60cd86d2a77713b431653678ede4d9a9dcc7dd245d4ede47f88f6a76b0c9479a53b3846e08f410a53b183620eaa9d7c3e505ea114a9d6c5b10952143a9d5c8af116622ec47d8a1525514ea60f586d8a74f24544574c939416228c4ff8c051402250467783d3064a341455e915520320e941d18571030a22bc00d81f719254b3633a866d03624b329d2c76f106d4e8e21c843721e949862e5832524c1047608e8088a7431e5c2d6882c84e30184138804aa73f0e347da539d822e02229cdc5c70da14e6603086cd03d2304c41940b5816a058a9cbc6430c594e563fe8b3ca727171432c86d0a72312ac6c0c4dd1b014e3e2e58dc2a71b0c94596538ba4a221929c4cb5716a22c4c5a98abf14fe3aba9c3cb5104222c4a9c2c1c9087d4e0e5ab879916a14e06060817aa6d70184440936b10f9472e030801323954dfe1088e6ca6fb1b7c380537b8d864de63fd887ca6ef1ff443f537585ca200a93fc31d0b96043406d8c2d127634ac47a927ea6e7340c53e537180c2005400989f8a6df14dc29c8579099d4db63cb878d1fbd4dae0e48c54a6d32e745b18ba316360f8c3cc8f20a6cf012413e536185c6422e030908aa3c317348f04e13863a384a9afc061032e01ca8a2c09f22894c3641d930ca5070084941528f80424a3a917c035245d478618f91e0a0bf00cc82f5289863e4a22041c48d010541965299064a3771f048dd4ffb8b523fea98cc7ef2631475e04f91d6a3b300d48ec51398fea4b6214cc2992271410e3769042a6a70b6c1474acd8b3e2b32386c70d26a5477606091dca3b71bbc8ed535ba6ae4d663fd8bc4a6af0184009801513754d3e0308013002a27ea675cceb269b01840098015153935060308d40a657089438f532591ba26526aecd5d1cd94bde100849b0e414b8e1928374a58f0f8c73652bf8916177c26452a38bbe211a94fccb51c2d4a4e0668344a4ef3c443404495892a156267bc04119ee393a938c3cb25d1496600b817aa4ab1d7c63b522987b22aa2906c3d314f145f607a917387020d8a8a9c3d910cd440611090c986f60d7a85bc2a1053a095284dd2bf13a53ce66778bfa9e0b172c77c4efd87a62af40148a789293084483d8caf1e150fc64a483f09deb19543064ee581960d9a771c11106e93b4607a83649937179c64d4ec18206381e2108e069d5f1e649064e91886a21fa73fc9610cd939f61f288669ceb1b8c0f787029cb34ccc3f04e5587960d82721ca010dbe38fe4df870099bf337c1ba4e3b863a30b271cc01701f138de28681369c3f22a40224df38dbe1cba61cc3cb04020d7a578c79d115d2ba6108831d15a30f8c73a8bfa959b123c27e4ab58bd6211a558c7971871029e0c5845481470cbc423408787c6388a042c9db115d020e25f8ab080c3029c05186d700c21aac578406180c22b348b9863915a2193c5748651156a))) (q (q (ReplayFast.packedGroup 6 0x5ec036819527aa1e3c22386810aaa1f949b2c5c70dad3feea92845d0e1654849b28ffb039a004c00a93d78d5627d29b2d52508ba1c2c03294e918e13f2e2f78fcb0025451e0e280890bde1a0a638d5592ad21322552c1950da5117622e9525154a54ac2239525154a54ac3558a2b8bc21a0434191492a2a544a22ed525154a178424d82e505ba0b5ca90955517d2451c36e86ef0a9e022c293852b0a36149477a860d01de02e40768c7100e628ac9b2877104520aec22e91f4988b2d745a2884d063e31129b2c2d705c20b9422088332a6a1dd4a7d8274945703bc2f08ef505ae0b74172841f086e21bc4198a2b040208a43b89365177e2d0438289bf29cd4d96651884b149e2b5c5a88bc116ce324c5de4aa5882e545caaa8aa52a861a047fd85a926ca01c49eb4aa5882e2a9400a8687099e2104ab4c07127b55556172901727ad5496a92955517a9559e61995530d01559600985a126c555764f993638bde4d8aaaac6ab0876557461995532aa9398e1988e62aa4b54945ea556396ba0c94a8f4805900a4d32aacc57509121322a9ed1cb1ad218daa92d5592a4a10dc385955f2a794bfe97f8b1aaac351241b2553daaba54f435f9540aab355642204a2b81de03b420a82bb00e5227e44f8a2aaab31aacaac555f8bda17bc4f9555d81223c44a8b555b863e0f341d24c8b991628daaacd5590bda17bca9b8089087d55663418681038a3c44aabc093087d54f642386830d020314aa95525aa7a549492781792aa654ac5ea843b2aab551ca4755539e2212240465525aa4a2f529c3d387165955462f086852a2a1832aa7c6c91065553624384faaa4b1aaca92527987c649e2aa5c38106c15496a9e924f038a54542f086810aea1224a9252d38eb64b4aaa4c013003154f6a9e8bd5082e545caa095478d7e551634095438bda17bc0464aa5802a004c55284ceaa83005400989f288bb117436d553f83324e02a9ec4172a6e1a04a9dc6ab17a9545605d9514aa731c048c18c2f2a0e286455e55378bda17bc045553588be1b6aa99cfdf10cd2fb65f68abcaa6314942bc84d0aa5f01bc0388418aa5b2d9c1f18b388c4f189c27d552b839a071466b552985ee2d9aa93c1e900e55496a8984caaa473f7c5e9552185ca0b743c7551f96562f3466e8bdeaa3b2af45b9551b909a2f7aa8cc3252305545e0e681c50d0954560cb817a9c0b2ea45e68e05170d544e293860c9aeb0c7c6ba494987b22522a88c0cb172233345e8550f829e05440cd80feaa1b2e4c2e58ba2aa17179c31655098b962e82a83cb4d0b962d2aa82c5270a3618b2a81c6bf0d09540678c8705167a53fe1088b22a9fb0df491c54f9a9f22d12a7dc20117be328c5e154f997be2cac5e1821119450fbe5e08aab15d62f2c5948b43063a0fbaa7bcaef155e2cac5e18bcd1d5e2d12a7ac4dd16fd53ce5e384dd17013c6678c8bbaa9e31aa434054ef86be0d941c080faa9db168c43e54eb863a3372a74c5250a4e1b42a73c9351402212c5858e3b174953960b8819f078d538e11b8de4a9c32fd41b84ffd80e6153c7fe54df865e1e3c3d88c13277f4cdc9df54dd85c21112a6dc1c301820492a6ccbcb0d1a2eb2a6bc4dd0b96143c4bb88e8a9ab054c7eb804e991f323c6f954d386660f22032c5ed00c95346215842d17e1533e110837b06cd533642086e90c6618c42d28284a9971acc357947ea99315e436d54c78f32256aa62c3110eae09f2795c32f1e55493e2f0924f1e221a1aa61d45106c9530630880cb21cd52fe2f0887310de1ed467e8199033e493c3438f110c2152f6419882d05a60a9c3b18312a977385c2fe85cd173551360399449289952e66648bfc9b2b17146ca54b78c9a4362a5ac32d119552ce4238331007952c64218362a95f1ba439f87490ea20912a56c6ef0fea350aa55c49b197152a61989490a94f08741b354a58c5a18c427c811b2395528ea14863f2689528607a8ef2a93f1d243a386e90ef9527637487510e8140f60ac903ca93704e49f254218dd25082a4cc05f13b21eaaa4bd19f074952563f9887ea77718ec9dd5493860a09d2809c01509e6404a103c7eb040d478606d8b4723c22dc2a48c4f70079523e00a89f2a91b0f8c22a548ba6c21d12a44c4f70e91521e36d86af0b8d52166628878a9070b5c4195481839a16a4172947f802651f600a89f4a18f0754863547b87ba2232a3cc7f90fee472aa3bc835105a0acc189547591f622caa39c7eb110551c62ab93daa8df0bdc7ab546d89ee13e4009803ca8d706740f65469802a004c5025467809614e2a32d4290c19518e03984c70c115186037819b0b8e1b4aa2fc6f1007151767a080fb28b701b41134d2d8082214c6968132a8b301046404e559caa21a2a2bc2af062951562cc84faa8a719443065013a02617a431b41578d5a055a9dbc1ef058e0a5c9db498d870e2632a28c33113e945de9589176a89f172c962544d81e20d82a25c68d0ce95126203840500e55116a228682a88f178466b94458d0205c42a78072a76f09049db8216a1ef0f8c4ab90f6a88724dc47386e51d415106420879514de4d4aa1fc5ed0bde26eaa1eca2f1a32197c3bb4d3d88a634f41a0543b8c7a3ada8fac6db23ea1b42a1cc6531a4d50de1bf8e88874f0eac1d3832b065a0f741ed8c0aa86b21cc43787c5245950ce53e86df1a05) (ReplayFast.packedGroup 6 0x1064b0384c8ac134fdc5b956078bc21054a788e83ac0a3a0c19895c5811657caa9fc5e70d0654fc31a441986061da42928527082a1c2ca7486db033a106415587930cf2211c18d83312b895816356960382ea1a0aa78c55529e1579eb0082ab2bcd58063c7808b100d57fe3568026abfb24544d655fb973e3894582500ba0162e82afccb0929e637a214fc81b053e204a4d6c3a9135a0e92ae0c01302de570403955f787c62d1aafac7e5110557cea0493d926e24d3c00c895113124fdaaf8cc89146557be26e915913fd3ec60cc8fb0abdb2d345b1842125fd57ae0bd806f032a132429385250da5324e5658a4316962e4c5b084cf19254bae0cf92eaabd301b40b795e781160a3aaf2c0db1999578e5ac8b2717922f5c9048b6eabc32b2c5218b9316c2577e9fb8b4aabbb51d410a55db88422db2a94cccd031e3acaa93d529163d4816088922e991b32346c4913b97522e647148b0e817302e401c44cf88422d82181c86f099e549c1814fed86f60d8a181c3030d5a56dc34185270a4a4812181c3032bb63fb45ef849b2275574ea9d854f0f1e0a24ae9553b8f1a0b7c3c94fed899e576caee86a906063fb4a9d877d0a4e1304a3f86ef0ff21e3c14495d30c1957763408a2b082d576e35595b70d021a0c2938525082e1b4c0dd8a2aa277212c50089bf1d272f0c89d8e92abb33284780c01326e24d5c4db8f01003157560478806ab831ff4144878eaad34fdc5b3553b8eba3ee43779149099656dc3c6868700de1fe40e395ae9fdb1bbc7f644cfaad2178426784cd2a62105c03785270bde54ecae055d19002090c3a45569aad22f52ae6c21d06bd572e3538eb6ab571b5c0dd81ecaad355a435595aaab4f168c7885569882e569a181d5bd123656f41819527908217847f6c4cf082e55a2181c3031fda44448a48527267b078c90b4fed860656f4a9395990ede0c440378575099a56dc34395cf1fda183499e954eab932d745f08b452b530f641d45527ab5256f4a9387e90fce51faa93d5bd2b9a149429383032b92130490b91b32a4d5726267841700e21e44ad8828e860756f418195990ede01bc0388575099a56dc34395cf22223fb499e8791051e1834183954eab8f05d43568cd682eb05d40444303860656f4ae685272b8e572430655c7882e4442181d5bd2b9a1d5418187d90fd24cf43f393ed26ae50244db85cf846e323a181d5bd2b9a1d54ad4956f0a4e11742e784c10c1a573c2aa95d12baa1e2cae395cb048e01cc18182e68b9f126c267841700de1a04343878d1fda1b7405485ceab931ab4ae455d7988e3262aeac78f2ba2574c14495cb26e1574e039828f01da022aae8c0ef13e9573e34095bf0d0d57368a487790fc6391aae5c01327da4f64a0490f5136e55c483f55c98d0628ac05d8088ab8f01bc267860d01ee03b49c695c5937627ec4d489a513ee108466e55c3974e2f2c6e68b84a71b0c749c655c18d0a48140bd45cf95de299c5578bc316ba2f7c5e68b2b17320c9411b88511402281c4ff89bf12c630f460287050b9e39ec6f98371040a222c2c994d0ab7f071ca8a55bdab6a2f52a84cbd12a123332937c153151249baaddc6850da606ecaa855b98c7234d2adbd1490d0156d622e8932ab6708445a155a9ab52149c29295acab630c2441955af802605eaad6c6ab0da155be5ad8b71084255baad5c6811456024478855a9a292569e3558680ab4b10845b355a38d5216aaad0c32f0451567e16e82d7057556765c88ba100c62f42acdc28b0f25562eac58b989d272f0c5ed8e9317c156663b1876f0995565e42383331fe9547e5a2831d2a3d56568ee8634ab271aeca858c5510f956465d38b431c762c32ac7c7e50f1d542e35d950aa8fb0cbca3e558daa420a2c3c787930aaa201aac5c063175156266828b60ab0f06fc36c5585908e0cc40445583968a56066e28b0eaaff2e5c2e58ba6aafb0cc47fa557b913a546a7fdc0911ff555e65a6810d15ed55dea2494ceaaeb117c36c54eda9da3c42ab9d19f074555c61ec83d3165d55be5ad8bcb17ba301c594552b96a234145b35525a8920d82a41c2e52905544e36e87491e313fee04984469deb3cfc434445daa4a117477a870b2a423fec25f952b2ada544cab2808d29f555b62f0951310f61e3c1dc8846aa27178466b83bb1af13feea928ef50e16548422e8ffb2ada0734ab29513097227d2a89d56d039a1174a928ef50e1654847fd95592a2616a4a3f556d9ff6549422e956b80ca539e61989f49ff73bd4385845d2a4a3fec43d95130f1e19e41dc8d789ff7117421e95251dea1c2ca908715083e126c0328c331ff627f4046803b007200f42a795592272326c899876926ae2814a0489a90b963374666831b063a032c87a947da66e0d9277ad4e728fa54ac22e956b1dea5594a92956d096e27d2ab6d1492902544aa73c6ab2ad53bd6a3e85e108ba5494172843129ce544c8a485270a4a3bd430680ed23e953dea7b8bdaaad751f422e952500ca30cc4fa952508ba335c1dd85e10d023a0c3c3887ca8fb1174a9284172a2e4d8c7fd94e72a2621ec2d4947caa6b1dac3ac8806aa271e343c88841077a1a1aa73c2e517d2022a7fdc6810d0a21041de879288bb11747fd952b2a4a1c2ca9094e7088d53ee00989f4a9cf3feca95952508ba1c2c26284c70d561784a908cd71f96)) (q (ReplayFast.packedGroup 6 0x183407780f7065e13047a051df81de03dc19784c71e834cdc03995b507812ae622e83032aa64d8c8ef8527099a1c2c55c90b313e63ee43c687f52c6d2ae68ef8527099a1c54181845d2aa64d8c1978ab910aa19747a04ab988ba0c0caa991df0a4e1334264806f0e2a01c43858ab92a2224cc5ea5511a1664d8ca88808d2c6d2ae6af8866126c62ae4197877b070245cc0a289f32a7600ec18b8274ac7719ec1e455ab93ee022c04680892bb1477e181845d2aa6477ca9893632b5a27d2859c177216554260658ccca3bf0c0c22e95530e16477c3af874d26c624ccad58bd4a3bf0c0c22e9553065e477c3a784c90af2542438a90830e161b446c886a92c6e211ca9b8804ac6f54eca3f5509a6c61aac7c389f2a3bf0c0c22e95532a12477cb18d36313e9477e3b084c90af256b255cc32f07e6477c55c55118fca3ff2a84c3030e2a1c2c22e955326c60cbc24d96310ef613247ba806f0af25444a8455ab811a58d2a84d5ab0da247d4354917301965424b1ac78d2a76201aa88c30308ba554c9b19631099201bc2bc845d2aa64d8c3bd8715065e53bc7ba870b09361aac34086850da617240bb83b703da1e4ca889172ac631c5419784c3266e51f41e08d1b26be56d614589f2aaa70cbc2ba8417266e1c541e08d1b28fa05e49af828b2aa50c0e4378302a97f0c945aa4c718bc2573c3064303860652fc327919118e21784ada876b2c6156d618194bf0c9e464463885e12b6a58c68a495ceab6b0c0c63895b509361dc4b188bc316ba2f845ed8b2b12922d12b0dcb2b168a586c5b95631a97e0c0c3278d3b060652fc327919101ee17849a2961f8a4a47d2a5fc30318e213343ac876b082e56d424d8bc316ba2f845e68bdb0dbe1e6419295f1082a460a638d61f297e31c2b0fcc71098e178418187650ece1d343af870b2b6a587cb1a96370c9e58c430656378c9e178430685e1075a13f4ae59636ac73393458856378bc20eb406585c70db607ac9c68ba9179a2cac5c38b0f046e01040868df4ac6b0c0c3b3874d0ebe56d4b175633a05a2cbab18c5e12b9e493c78880912a2958be9058be0ac3f31c426383030e2a587c1bf944906ce181c69d55518b8e02442cd95509ce754ec1d68e72ac3f0c0c385875f0e9a31c43b3961ea4172d745e6920b17b5587e7e9961e98e30c0c3b2870b2b6a31c45ea5389a7122cb24a4c799129158b65dc8b2116d229f459d562b8f323bf2b14cb1f24122d9ab13c42116d158962108b6aac47249cb10cc052c29587e4d489a5003227ec4dd920913f1587658c8b611666586e3cc8a38ac330d941af838501f5585e422868722223b7ab0ac2371e7957deab895f71659584e04495f2860721bc181560f905611bab05c651268958260c5845aabff212c64b9084abe3179c3538680ab571a9c34286d10c8a56aaaf5d449219157a61e580cb06c9574e5778a6716ba2f6cb048be08a37179c292851b0a4e1a9c369863503d24e043415509aa122e42ae4d3c70da956f644f953eaa9f030401c50b38d5a1a12181c3032b7910660e581c30d0910568598b9886075724181870b083256d420a87152a9d5726ae38418ab8b1b34236554f8bc20eb4ae285e1075a1e3ca3f89f52ba60b4c144860d2a9e40040b78cd6ab8b1fa4a3f549f90461b5a20cc303082a1d843858c70882b56d418187150e16105420c874f18e2131cae487511f721d3cae285e12bd61e3c9a682db2bd2574ca4f8cd70c4e1832af5c7f928fd57a6af480732ac656baae4c3030e1610643a795c718e15716b058be0a1bf28044a095c89b231ab434281bb0dad1066ada841506061c543858d910ef631c426385e1075a1064ae395c519ae211caf585e121be211aae2c5e12a2a55dc42380c506691066ae385e129e2171c20c88472b8a0cd4af5c0bd0026183436595f0abcf03cca2944198832194436843ad8aaa0eb2ab1c28906030c0415d4d91ac1e0c0c26287690a4a149cada870b093657fcb0894f12bd61a7435388470636437c0098b992a362f7c5d482bd13fe36246c850dfa8a20cd26c8c5cb1b225054ab18ccd2122187486f81b32bcd57ae18184c50e161a0caf580c5108d5846ada85ef13e9583eada83030ed255bcb05cbdf2c0b2bbcb0542538aaa094aaf8d53b0cfa0684039828905fe0aea20cccd70dae0654ad54415ab6a0c0c385841508321d3c24d8c710be6131ca24938d2a362f845ef8a01140e33bc69c8d972be25812b06c2b1083558161e58869271a198c86e960f031e5812689c1e30dad106620a95b506061c2c24d841918e2131c6895605a1ce2d12689d4490bc217cca78960509fa344c4238e8319ae1a745ef938d0796198c4258a01140e27fc6778d391b2e57c486e960d0fb21e3c155807302fe2f84b07c86710d215c434c87a105464ba459f560d979a2ea45c384dd22b154fe88486989a271a9c31c953e88331054ada83030936149c28d8525098a1da426194492bfe546c5ef938d173228044ff8d391b1257c46898ba90b9650546668419108a53c474186830d3a558c84890df0c3a06cc19a8013057a579e5778bcd0dce48ba741c1991dbd10663858419108d344e353953e88331c2c2f792f11a26579a20ac3030e1654bc20a84190e9e3ee426485e11d05582e5338b5d2c122f6aae2c3312b0a5712b03d453072d1066a9783030e16) (q (ReplayFast.packedGroup 6 0x4cdc1e387852ac91c2e1298bd5247a1ee43db8bdf02e21c2ca1294eb2aca1e142aa85572cc2491421894faaacb4d8c34395478bda27d2a75d4450d0a21143c283c68e171e5c3855409833a1b5a156c3f5055a0f0279cc64501851c2e4268a0117c22dcc79c8b44876f094c1db843b087a1c2c415d56518651c2ea75948e876f0bfc38f870b04460cbca04933707e6094c1db83c905225a1ca9b85730d0d0ede0bc8177076e53ac3b18247291e1fcc04582e70a9620ac8e65409865e0f041489537108d1c2e17f871f0ec608943b18a650ec2094c15782b5046253ac385841f087610f4a0454ebad1a551aa04d357281253ac9f6470b94ca08c4b3f8881038e1a7438586bb1e6221fc9ab9409002a51a43ec88512bde27c2a8fc6bf189153aea7590f484630ccc118425385fe547c5ea86eb2ca627d461982532bb254840e6947eaca717b4b5555d984a658d42ab86790a9e5764b2956ab8aae12643c685a72c695aa62748498ad4f17b4b51c6830d0205c42a580728a5b1b5c29686d4aa3f0bfc3b18bd50dd65a4cb4c947f2a3e0cbcb51551f8dd65a4cb4c947f02ee5a9c20f951ead4f1c7cb3fca652cfe0892a26c37d28995a960099408ad4735e4b50c5ed2d3f17bc044569d8b963a7ab4dc84507915a663f49268ad2f19149d45695959a18da524c01523962922b49c5550fce1e32b48c4312c895a3e111947c85fb22ec48f82fcad1b1544046568b8aa20052b44c6ed13e55a1e7a394bcad0b19148cc5683a36601cab40c9ef137627dca7589a8acff0ad41e2567d86fe2a12b3dc5ed002a05dc3444a0d8c5a191450656798fe6220ab3bcb6f07c62d02b3ac4152c7959ce99b832f2c3159c6acd8bd4acdf08dc58c566da9ea1ccaad1c5bd2b453b9ea3e832f05523b9ab35c42116b559a601e80390c69599e3af876b09a1599611b8b22acc730fcb0a5661a84a0f12b2fcb49162e2df4b0a8b5eacbb0b7c16d8748acb704fc2335621ac4227faac5d58b17bd596632786d4acaf1aa435680149d9f172c5e294f51d9d593e19783f306fe593ab28d6511679595616c82d50e91594683d8b22ac9f0f041698468ac972eec5bf8b2317422cf45c88b072c8f172c52e4301a84a0c040395645861211b222ec31d1e410bfe17f84890bda1174340563f857620ac36b56318ae2219ab08cde515f95806431900cab4b56945a855b5909656c65008cef2b333cfc433555d9666084458c445d8d561172a9ec3e31c9154d60868f88a7af0ed44234ee7a66e0f02180c28706012ae62e58dcc8e17166c2d4883288bb0bfc244848d17aa0eb62f69111075a54ec00a430386062cf220bce4d163d0c0e5d08e13160d0bfeaae830308ba0bfc619888113e90bfe22e8417157224cc18196310e16117418182ff2c22168477391490eb25804423470b86060bfcb08870b0e9a0eb4b008d7895730bfcb08830308ba105c55c8c330d025114045808d051635cc49988072a6a1d348a44ab988ba24cc22e83032ca258c220bc45d14620bfc3af83030ed6591a17fd55d2c7e5844181845d09360bfcb25841715724f5c7739363222227dc045808d109a28044df886f1e014f5e24d964f0aea5074aec95d72b552ae6b1f964b082e0c0c24d8ab926c621e4ad54ab9ac7e592c20b845d06060bfc24d867d10ee0f0c19995aa882f0c0caae961127ae105cacc857526c61a1c1db95b10f21105e9eb845d0606557417f964b2c7e584455c83cb082e3b9c9b189f713de56d44d44ee7908619f477344178936593c20b96572c9e19f4b2283c9051a54f4ae39564a7af0bfc18196552b3215d49eb5655ac7e592c17f955d06062ae422e849b2caa595eaeb953cacab126cb18867d07860ccca9e55d9ac9e19f41d6960107920a2c1468073033e27d4aec9564ac030ccc1d99600aca758d4b28c67d2c8a0f0ab27c687076e1e4ab25c70b05fe584418186ab2c9557660e580c8abaf1b0419981791882559217fd55d2c7e5844181849b18661a04341964f0aea15540bb82ff2bae56644fb808b2bb1575e17f8ab9060658fc24d8c332a7b27dc4f789b7137626a442682112bad0bfe55c955d2c9e0c0cb08944505161a0c0bb86810aaa30ccb1f845d0e161c543c787d92ca21da4aac965307820aec9e782e906160bfca9e89f7137627e44f889fb140a21341f184dd140e27fc5058c3d1b12228c39988db06da114ab29c24b0d0215543418177288a0a2c3c787d9052630cc1e58c4b011650249ab90f5005a27c4951884d140a281c4ff84dd25d230f46c488db0e5a04444435651aaba0c0cb089445051630ccb1f94e90e161e3c3bd95b18fca27d2ab3c7f32b615576b0883032ace41f4aae564fac220c0ca22964d880221dab23d1492c6158feb1f964706061bbcb08964b93ea59261998846ac8f11746d85645866627d2b20c041021a337ab1fc3032c8258fab21c5a50b521d22b1fd63f0606105caae563f860658fcb20d24f02f227cab1fc74f06065844385874b2ab24d8c34086ab2aa558f65e68b2b170e2ea45b9844f161d58de5e88b3d177653fc97455b3ab662ca2adac9b704224ba2aa9c08b011a02244024f41865e0fcca7e4ab9957217847a085270606181caa995b722924f5e9b193d6aaa71c54a88c4c728f9477e0868d2c9e8311741818ab90bc218348ef80ef1e824f5cadb4f418bc2) (ReplayFast.packedGroup 6 0x36243d296bf0d4e3a045d48b5d179a2abc5338aef0cc62e6420a8544945328a412987791f962f7c35486ad0b8a51fc18494f916562f0c5e6926b168a328472d54f986121e5c5ea87e9106549ae35486ad28fe10c45e18bcd0dbe0fccb70884f09a6281c61e8e7a9453094c3bc8fcb17862f3436f8bdf109a28044df96bf17be21345008b7317c23a0435486ad28fe1a9c5d48bc30dbe2e645ea96c714524cdcab14a29978626fcb5c8d39196a2cac5578a6715de2d14a7c8a290bf649aaab1c32f2d8e0a341e393bf0cfa05c4b8f4fcb9f961f1cab1558b8caa4d127e5cfcb2ad62d745f0956304a62f0c5ef931d0ef22e1cac58b452de25c9458756f1863e0f642f08bcd0dbe2abc5338aef10a228044df8d3912c65afc701941323a2377c6348343115e082c06588890c16175431c8ba8ab17562cb918bd4ab175bc466c81e919422f0c5e686df2d7e5acc0bd8cd69f972e64ab58b5d17c2558c1298bc3179a1b7c5ef86632b161dbc5c384ab1f962d1418f97352d0a2ea4b908fc2ae6b2d745a2831f07b22e648d58b0e9f97094c5e186632ac62f84ab58b5d2b162f7c5e686df19422e645e1876f170e373c5ea87972d8e3f2ca24807303d23362ac5cb9917862f3436f8bdf155e299c5778779165614b42e281eb0da22c3c3208ba9082a21445008a0713fe28244df8cb512c630f46c496b921f60cac2a2958b1c16129406c94b5115d151636f896306560cb44df96b90d2e22bc4bd97090a8a2222a5ad06b296a2222ab1d5632e67246c5ea5709894a17d44b1832d06562222b7dd615165558860df86d6aac755ec50b8be116e6094cab58b5d157a1e5c5ea962105fe558cb7d562184a62f0c5f08b732af6285c5ae8abd0f4a1e8c1e98943179a1b7c5ef8aaf14ce2bbc3318b9915c222bc45988df11f658843bc8b87049612ac04b884b140227fc65a97332e120852b99c007065607c41d183a9084a0592b10cb730ede2cacb10884caad755ac5ea5409904e5024698573185ba0f0ab96c31f119515fe2a3972d0afd5cbe18487e9273138463408e110d095cb640f85aaae5724f41bb5729850e0f02b93c873123621bc6988f0f0332493c96157258ca24662b91d6c719ae5094a2481992ac6106ab70c46d0d9607ac02588512dc214cab90c5ad29ad5c7e60987e9202d5c76a12843108d941be4df8d3920de258ab8dc37b043a09d2b8cc76f16fd5be645496f8ae2f0cf46665715879a114ab89d5f1229217848f35711813e026456784dd0a2d5c3e26e9006ad935094b64570d8b2616249e1570b9c0620e456c570995ba082c457906b11960cf43005707883e5c16188837b289211a2b63c7b105fe5b1ab81c23f1be55ba63d996e8ae03178430456ff87f60874197835eadfb35ec5d052818f46218c56f8a5716fe2e4425586970a0622c4454898300864a02793c6d10dae079c0ca8f270cc15bee2f095c799ae1a042a7935f25853b961008ee4a8e31bcca3855638bc201c466b80652b8e54549ef4fcb843a0c34036807106f65124b7896f72ac60d9c7e580faadf3010c28c56f7870e4a2ab7ac6f30aae29bab79cb531a0a2da2b78c1e319b15626ac48b4aaddf05c4a0494eaaddb1bcc2ab96932d3259eab75c1710d114efe19793bf00e55b1e2e196c6add30fec186828b043a0aeab73d22d10e528d61ec8a34adcb0c7447356e38a9e5092b54c6f30aae5aa2b70cc472d7d5b7e04d809d08b15b7600993ecadb7161439656d9a45a21da8abc69722ad5b5e99b832f2d930f0c1e081712d915b560d584589cfb1e9473e4a758de629d2b69c7d91c995b462b88700ad9f027404c96cd846e0962b65c07303d214b2b64c28b00e55b1e3d88a6c814f282c4518a0119de0f9c0538868ad8b00d4019873094db153c2bf42f185e229b2b61c56f10c92b761f58adcad83213450089bf2d7e3a062f08e80ad7f126c72982fead7b0aa411356bb8d2e4ab443456b9895a1e8c3804d9583d63652b5bc1bb2d6b06540f655d38b8a1904368542b92d212ba317c5c300e5094e31787cb17be18bc3888b7317aa1bac3da82530e3e2d7410095d328562d12b59c0ef2585574e63e82b50f6a1bac916854f27b53356192955b1bfa06b40588bf48e1702443568f1a8c5f33545f0870b16ba2f7c38895d30c5e2f5437596b304420dec38f96af0f6e2114a2895770aae573ab59cb452a362ac4500462f8e162d741928cd517be2f845ed8bcd155e299c577877b1656213466e8a01085a10ac67791550c5e1f6c45d932d22b62e64b58c6970d2a22ba317cbcd046e2d74192884d13fe30141ba8a07187a3374215842d14ce2bbc7c0873309a618bc9028ba88c5f040c2f386a70c8218baa37c3d328dd5abe11086eb23e21c7a99ac7130f6e4cd2b56c0f106cd5aae372872c97cb17845f2568d8c6e14843184ab19a7233bc8a98ab118d13a9e26e8ea711b53356385871117aa1bac3d68cd50e3e088c9ed855728a227d42f78846a87f1374a274cd597c22d743d686eb0e222d1418f83d90e3e2f7c5a2820119a926eea1f8eb913755a1e2f080f70c21559644c89872ac957660da95d8acff0f6418f83a2acc322fcaf7c6e7247556f62b895bc858708d416155d9835604d2ab2c5150a2e159c2da54fb8bc2582a388c71105fd49165aa83d916791c2e1298bd50f6e48f43858171065e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cf45b583e3063a5302ba2d74516f558de6228bd3167a2dac1f19636ae8f1cc41b588caac0308f41b8414384a6050c3559600ae8b2ee45c68ab917395cb65ba8b771662172cb96574396a62d345a495071b995d065c78b891d622dd2b9fc09101261fc421f8882ac0321f440f886ea93f5a2c2ad4143988a094c0a191af8b8a1aac29695ad0cb6547c921806f032a3c6a0a1c2532e7a527c3558c451e32212c5008a0713fe30f46028d8902862f2c5e08b5b172e2e145d385cb18f23ac43ec91ae8287527c129973d10961de43558c451e325804b9f86830d0a21142f6887d2a3e156c411952f2b5a1b5c33081432a955cfe1298c450d56527cb9e884b14025cfc44188230fe61fc4ad686d70cc206540f095aeae7f05545aa8941083e3cfc19283a4ac0328044ff96010d0617249c688caac0333bc77a894102aa4e344b195072c025cd2b9ec6ab0bce3ddcb8f96952b26547c3f986411491527e12986ab0bc2335c98e868122921844a8a81c50376527c44151af95d62aac5318883083e46bab9dcb1f16ce58545a856958d7607240e296950d1117ee2fd8704a35f0c948d78ea0ad2b5a34b4a57398d565cde0f486d6ae6b55c44334a2b94565c8e2f086832a2a1842b60c013002a5b021d6c6f30aae0eb2778c84102f23bc411857218f1e210c1e456c1ad8227e2b8fc6bb10f95c2621c86c1110529d62f68a74ad83269468289faad7f10f4a42c015002627f2a09c1190071459e1e5886926e131161298a6d8fca1a6e355887c8ba330f475e87dd1be60b0440a45458f3622bc929834520d61bfc300451b81aa4a3a129c25317862f3436f854517be2abc5338aef0a361dcc3ba85d122ce357c5878b45109a28044df96bf1d022e645ea88610cc652143cb8c0302fe1a6a2e8cbd504a62f0c5e686df0a8a2f7c5578aef0a361dcc5368797180605fc6228b45109e28044df96bf1d022e643d483230ba131169e9851a94db2dcc17f8e8114da2e64b6c8b4528262c3cb6080db16ba0f34622541397b62dcc5e682ff14da5b645a2884f1416228c4ff8c05140234e44df8e8117322f0c5578a6715de049cb608b5d063e0f348479413188a03543d4879b116223b46ee8dfd2de3069c0eb4f4b9f8e3d2ab70d5cf2585521617f8a6d29095b0617f8a6d283d1ea636f87a8ad47306443947a998c64a3c380469b909a280469c8cb501b61a6c41c883b0f511a6e4268a01196a26fc4ad870104261a6ab0fc4291d411a6e256928f00be1a6c60f55eb851608c2abec2db04914ee60bc808ca2cf0e1c02481eb0cb614b48b386ad268d49ae2ab808aa4271b7c4ad5037980621da536c5bf14d93a4e53794468a372f7c425854517b6094c5e18be10f322f3436f8a6715de198c50089bf1d26345c9098be104a62f0c5e6854517b628044df8d171d261e6436f8aaf14ce2bbc33183370a361124677886710ca0a840c8856d29de1a6228dc51b17522f841298bc3179a15145ed8a01137e345c10086df2d7e282c4518a091a5627fc6c48a07187a3af46778799155e299c5778bdf0ee614143ba824b16e62af49358b5d17321054b5c8c79206e2c3c570957d2122187408581072bd6028410493b8abd722bc45888bb13061f742d99206aafb1414331869d2ac6379c0e8852caac722bc45889b111521a8c02395d8a06f0e0432d80492ac61a74848861d0206134c81b8150aac7196c1c0898d267153e6677886715c2258c1f288b303e623ec10a451b84a62f0c5e686df140226fc5f0854517b6345c749879914ce2bbc331851b24272d141098cef10ce21941f583390ada4a5434c451b84a615143b986a717c22f0c5e68bdb137e345c36f8e930f322abc5338aef0eea0cdc90984490a362e64b5c94ef99de219c43282a10d2e0fb4b8488aea427094c2a287730d4e2f0c5f08bdb19de1e643ba8b73157a49ac9098b5c9c0b0cf4382451b9c0a146a4d7c05f0d3726bc34d4e0589823a0228dc64d0bc23dc4af58e811c0a146a935c64d0bc253ec8c8860901ee587a909cc33065e179c3208e050d0626340b8933729dd3f2e0cd819d06c13dc67b8957c9e932bdc57c8d051619381610e96a329cd26362df86d08a8b1514b938bcd131a1dbc5c38bdf1f962e6434e86a724262ea24c6c25317be15145958bc310a228044c687c716e528a6787886e931b50d45a28d3914fa188e9918b5c8a8b15143b78b8717c23f2c34e825317862f7c5e686a71752484c5cc8e0516ba3d2442885e10ede2e1c5e686a71752137434e8a0113fe34e46c48dcd0c4620f40818a29168a0f64b788343161e032c328898c9c0b15147e586a90d5a51fc183876f17be1a9c34e825317862f3436f8f4910a210c45c38bcd1752137450389ff187a456470287d9045a0b9c1468bd4a427251c55c4f498a8a3f2c3b78b87179a1a9c5d48bdf17c21a741298bc30dbe2dcc7a4884b140227fc4df8d892d7e37342e4883d082a28a45a283e3298128a65d4960b242515165f08fcb04a62f7c3bc8b2b14522d749358bc3179a1b7c35386a90d5a1714a3f94f92d822ea45e68aaf14ce2bbc3318b99082a214436f8a01140e27fc50489bf19de258c61e8d8921f65ae49be832d0a8a129443583dd24f949ae5148b5d17c2094c3bc8fcb17862f3436f8bdf16e655ec42683d3142e280450389ff141221a443389bf187a) (ReplayFast.packedGroup 6 0x5dc621b84392d49525e19283d3157a1084a4b477585de1f744f34143810a094c0a1877528e15dbe111871eaedb27fc60296d2aed710845aa576990a627fc60296d316a95d9e5e3975396da585459256d3978a2dacb0a8b22ada333f443b871f056a104aae0cc052ad32e846168b06a8e321f4a858ead0bde21cc44092f126ea168c3424df7884237da3bac143010a51c482a8774a8e3050cab487110f6a1bacb6987cb0e3e51c4100822118fa212c2098a01033234e434185ef13f626946ec89eeaad3050c04282530ee614b443e87fb0ffa5d34342955f8f0221ba449c45308aa0afc0d28892a4c315b4b684f3996721b7c59d4edf88424d3a290cb6d079a2cfa0a1c253010a3b7c3bd94e9028614848ad95691102107cae04edf8a422f4c290955f02861c44042852129d2542c3b49261108e5d4c5aa8f3904420cc438f97631006140404584990a961f4c0368edf0d055d8e2d385a309320232ba9c253010a1484a749557a7d64dd47bb550b8122023c40152618a42050c3b494e92d12542c36e87112e464982a85d3eb2ea60a1431b4f39909628045588b3c9e4f0244aab452184a653a43fe8143010a3c9c3bd85210e223ce4b50950aabe748f43c095f2aa175d943dc90870552303cb014f39a7b24d5c00993ed109627fc6028881083e4532290c7fb0aaa1482793c1430ed20214bb186eb0e22094c33196d300ca4de427e8f391e4e2f645e58b85172e2e9c42584dd0b96281c4ff944f1d7a30146c495c3036a542c3fe93712eca17bc4fc576582ae1a02a85cb5b15d62aac442841f2e921e5c80c823f144a3782793c25302861c44032808526f23c9c42285ef29d21ff4044950aabe705ac342550b8dd64f644258a01156243d430595f29e4f094c0a187112da61da4042976326f21a042a785c71e4e01ca79cc5e72be218dca8581571e72211abb1c71122b6571c3bd576189d24fc2ba9c0c10d055aa6b54968d2e3304748e555c78bc2571cb69c21f210d5706ba98bc4a5a31bacb8c481fab82022a305c37b2d5d050e04282530ee6182c0a18bcb17821b7c9689569103d4b46bb08bc0903f212c40f89fe8287094c04287730eea53a4bb1884b2ad2182c12589ff02865b4c3fe92d103c614b2a95c2e508724b420a1c663028654aa968d3d926ae0054a34801313fa26dc19285cb25a15d8e04885a30a5a540c0ca8e10a9d321f4129460b99ae53a429681bb0c1555a6ab48880aec3212c4ff86df2e3e207abadc3cd21cd55a617285e72d2a5a349f591caaa572f1c5dc8b6916a61e646648abc8287527c5008a07187a33bc4df8142a9df06fc0e48150a93f293c56b8bbd2ad22d420a1c6df1aae527cb6281431e3e1e6468b937d157a454c2b68ac329de2d820a1ccef293e2d5c5a38bfd0dbe33bc4df8b57157e4e0c68b886702864df2a92d52b293f219443493830f320f4c5b6525f8026497c4db533186f6549278fd50d20512a9621b843926e116ae18584668a4316e404885ab2a0638442908aa4988b2d5c55e8b6c903f2d6c5cb8c45174d182e2f08cd70c9a545430543b780de3842042c253103e527c78f8253010a527c40f975b076e1eb499896ed2eba5a92bafc7f3086e220abacc4dd2477585461f8df8903f207c3558252903f0214a4f975904a61d843b1923b2eb60edebaf83b7103e21f2bafc2530dda3cc4bae9540aeb7547c129523b8fca1eb499896ed2d265d6cbae946900264d5c4258989005a27c44d4895113fa137411b8a0713fe172ca278c3d180a36246e681b51bf21ccc41d86e724763ea42ca88beaebb30cc044575b8bce30dc524575984a65d74bac83b712665d6c619843b087a523abaec7cf02e2335abadc6ed18660232bacc6eb0fca1eb43c7828b288d5a4e3759692a93f094c3558253293e2202babc6830dae5d360dd81952b5d5cf60dd9514a93f094c04287112e9e5d34b9e87612eae10e421b955f1f861a042e185bd293d5d5e43e88230fe61b5c0df843eaeab2d2cb379018aea74984591883b19b958465c7966f2c215d4687a83d927b15d3e3f287ad2e915d3604287112e97335c96181c52a295d2637595212e331e3c976871e9e3f3cc478f4e938aaa3a4a940cc132d25021612986ab010a363c5e84c458b960c94465408584a60214b9e8c451e321aac940843511061f645e28ba11096281c61e94f91af65c64591528184a64a04b9e8c452da73c64930cb911742212c9308b54ac7f1fcc8e54a9593fe30145038c3d140208dc1928a94a9f35b4c441528184a602142f0973d188a2eec5e28ba10d564c743408b7f2292212c5038c3d1d621f64b848883086a5c8a8d7cadb2e222b1a0a1c56d054206441f686990bea53e2042c25302864c8c940973d188a3c644058bbb178a2b7c52b8b911742212c5e985cb1402281c4ff89bf187a3624b5c8c79010a46bc5bf40858b96137475884ab1b9e1cc416787df2a521e940425281a502050c12985e10d56335c98e960b0d0205dc0b8877903da1b5c41388230ae6220c99b8073077a0874b1f5637822648baacec015136d4a061298c45235e58dc129973d188a202c331877904963c645dd8bc5167a2b7c52b8b9116fe2e8442580970956172c26e8a01140e084cace9529137e32d46cb8dcf22ee4a044d75637ae921dbcb939636ae93094cb9385e1188a1aac340914917a6)) (q (ReplayFast.packedGroup 6 0x4e249c690310f3254e4440887d083e1f649b487990dbe1dc4b0e85cb2306239c46589630cb226340118943142e26f44e596cb1a2e5b14149963907b235d472d886b156e1a5cbbc815b251d587659a8a35163554e65a58b33146a2c62818c6df16ae383c81844a997da590433184a914c62bac5ec8bc1172e2e145d38e0f2ee912a6123938d17da050c2548b8d16a22dec59c8b9d07b22eecb2c893310fa1ff421f81bf0daa19745818c09821a37ba254cbed048e5904b0e972d0f3212a45a68b4b169212ac7078d8089531b7cb4f95710f324e345218acb15162ccc5b08b7517fa525c50b953923f648a40568183093e12a4604572d9c1e5cb2b0ed64117da543643e8881087210dca9593738b461674bc85369ac3a4dcc3cc8f5716262d1c93c8b2c9eaf4da42e595710f321b7cb9a8f57142e27044e688e71a2e1cbc18f824d16214dce36f8b572a1a2c9459f8b6d063e4dcab96c6df16ae2e8ca868b81167e3ac418f90cca6d32cd418f9368ac3b2e4cb0e8b4aad3f1e6436f9735142e28444e08edb2e592fb60a1969f0ee22fb2b4ad69516b92fb6123964102865dfc5f0938d2f2a5df45f6579597861b7c3cc8b99170e10542559182aefb2e8c5c98bbd17021b7c2558f1f29ae07acb54c5ad0dad5a7e123964117c22d745ed969597862cac556caad1689586e5ed8be116ba586c5e1568d85c209225f6cb5d17da2f0aaeac0912ba9551e2f79546a7db1b7c5e149e18f3228d2123c143048e2784959c7111d71278612389e102860e0c74449e1848e050cb20877727da59f44f04e63910221f4793937493c33ae424d82ff098212dc29587970fae0ae415b926f1cc628144db89a913c2269436f8701021a0c9411b92b3137958a6b148b50a7db4fb4123566385fe3ae29f6d6410eee4fb417f84c1096e1f5c15c82b71cc627d29f6c1431d7317843278608848f3ae4b2097931d72050c12387670eca1c44375977f126621f43fe87fb0a0229d49f6843f2d3e56129f6c933083e4ad4932801328d24fb498389fd13e213742e59653846e5caaa8ccb5717462c94a799519046e1cccb318b6caa3336e4440887d14ea10e421b87fb2a913ae675c8bd4a9ab165c2b985c69d73050c12387651d721bac2f3977d00ca5614423864b2966030c31b4eb98286590412387670eca1c4475c923d00ca4b44b3a945106fe4cd2766cb4d2a0e2c4c57b84dd046e37a47668732a5a30e1432e80f103ce535275cc6eb0e3e594c11193db0aaa4b44a9b8eb901154b4640392d0848f5464123967d8bce050cb20967d0ee2555e440955710fa5a549bd82e5149159f62f381432c821ddca82c6472d1a1e1e9b5862c888302e454242478286091c3b8977f2a310c662558b86848f5904a8c8bd50eee179c0a186470c5a13a42768f712d1a541442386812d52091c05c87870f1659f422082e706320abe15782b106c95466b2081430cc654645ad8a6315d62f645e08b97174e1b7c5f0887d0fb25dd45c287710cb22ca469d8b712f0f598c72657758b9612ac7588d8113961e743cd9774aa335904a8c97872f2724cc43e950b26ea16742d18f272f235ce4708578797aa54660a196412a322ef45c68b51173a172c5e189332cb2107c5b383d3064a40b458f877107062dec630844389ba2c0c0868442aa33050cb2086df2f0e1dc41c195191266318443e87d90ffa1feca95843f03463c7c3cc8e79147e2d34ba0d391169128fe3cc9741147e2a1c5638b7716be5de41e9978f85ea279aba0c7991db612ac6178d8114322af45b14e798f322d2c5b097411cf22af278fcb5717465434a798b091bd23c7c4cc552ba4ca54ac00a8013137a00644f88edb13f92fb65ed879917322e1c5f68b72aa3359045ae81432f0e1dc436f8bdb0f322e6420a8b8709565462bb2c06f00e2153cbb28e10af0f59040a187770cb25e1c4998d3b10fa1ff421f81bf0a59272670d89c91c995e1e0a196410eee58bcbc2c6591a755cf6440887d0ff62a92818cb251e3e40c2b2cc88110fa10dc21c87fb2b3b004cace503f8f3240fa5f6cbed1db55906b20973d1b1e2f32b20c1432cb2050c3af973d1b1e2f0c36f8b5d0ed62e1c3b68b2b17325b1cbbf84152c825e1c5a256419752137420a8b9917861b7c59596412f0949be07a83850cae49babc6ce5d13955e2e9428dc4ae5737a4086972b1341499e1929266af1323d4474564186fe51246ad555d963259bcaae964115f9583e3b5876d009e0e2c0f5865d02a21b649a381c92c1d5e1e18f8211119626f46324ee583d619740a89347039211aa6adc4ab1ab60c6c46589bd1316319477286009ab712ac1b0835f019608046ad5785a4762dcabc1c3cd1c915dd665a97751c2d5e062559500aee7005c08f573d82861db43af876b2efe5dccb2cc5e119ae193cb2c973d0c195dd6bba8600aee75dcc5d0577f8c865df62f3862d159a1a02bb9cbc51e322e445bf8b550b961374bb98b22aef7024403785471c215d665ad8b8516525d645b857718ff65dc2bbcc3250dbe172c464883f230630f425684a50e5a1cbc7c084e3047e310c0698bf09d5b17847565557aaae21f2bbbd74b11055dd60c789aeae13542cb845773864a53a68668df88287050c5e8814329d217b42f789f6a9d3050ca7482530ffa1fecb52960380ca580a28dc0dd0a3540fe55e903f142d) (ReplayFast.packedGroup 6 0x54ec9acd2ed0f254a161c68858a4cf0e1489b52499e4e221287bcdc5160d43364408f57ad42355e0e2868287ab0f546ab8a3f17c1355e1ea8ba71aae2f8278fc5cb0dbe43326abc3d517962f045cb8b5b0286215c32e9539161928fe2f3896f8c86110e318936b272d0f561ea86432aad0f561ea8143088628fc5dc896f177a2d4419297952cb22eea4b7c96f178528fe22183d5028628fc5a98b4b27062d745a6887d12de1f64ba04a3f947e110c6ab8bc49e1b19748244d579aae2f3273cc32507b248726abc93310fa499421b87fb26ad28fe36f844307aa050c51f8d5710be0dfc1c5938d1e3e5e54499887d086e55d42ce952a9aaf1b7c32e950d24cd28fe36f844307aa050c32c885f06fe0e249c6896f082a2d1441f969512622a34592496f8cb2217c95b8932888725bc51f8bb9173a172c6ab8b51064a56942214d5787aa2ef45dc814310be2d9c5a89629064a56941c6838316062ce4616893721ed28fe4b783d5028628fc5a9938316ba2d3443e87d9272229445a44a3f92de0f546ab8a3f14a62a6c56d8bc716d22e7c5be87990b9612ac7828abd0d2e1a5450b89c1131e4274380860110761b843718dff957a284449f83d30842525c1d180ad1e1928fe6ab896f07aa050c51f865d1bfd28fe36f8f1f24ce24cc43e87d905ca28fc0d1843e9bff217c1c683850952586c43e87d91ead36fe1928dfe9aaf1964aab4ce98f322f6a4b7c3d502862d2c5c78b8d17262d8436f879917320f4c43e88670fb2285c50c8e791382273475e86590e021cb4409849b09a616b429843d5828649249ac935b27260dfc1c4838b199e4e341ea8b51173a2ce45818b7b021a0f646f743d5a71a54f41ea9507165a2c4c57b8a5d16910f5636f83d516ee2cd46748b1a87ab1b7c2e588cb12c64a144de892712de26644e595192d72355c8d7916f18f236fca688b1707aa2cc2a9ecb9f16762c84582964716f94d6e0a18ccf24924d649ad8b5316a2541c5a386df2b0619741c2838d2aa22cb49c68b132a7a2d22ac1cb47169a2d4c57b958327262d22ac1c4ab09ba113c6f48b1313320e0c65a8d0716594d6e9ad8bcd1b1e2f129add24926b24d6c5b38b9d08420c942e584432b060e34aa88b1f16f6137491d8f191b1e2f0aac1cb9d0b96110c581810d185a24ec47a862109ba55445bd44438cb219742218b7aa6b74d6caabc14310ad55462e286d0a6b71b7c9ac81430cb219749ad92671b1e2e829adc6590cba4d6c36f92672a7324cc20f83252a33172c36f9350aa0b392458d540981b60f6418f85cb1196262c50889271a0e454c37f8346a7430c4413f940b045611c415b8f98a6e71374b295365862209f412482e305c220d4367846ea6b70c949425267882a2e1c5d48b0f09ba499a9accb991b1e2e42942c6df15f62bfc2e590cda19a36fa924c14310b140c658780db0686249c20a88ca9ddb49445fe4ecd864a4854b0a4e11856a01ca6dfc5cb0dbe232461784ab1d62535c38087d9274103ee05d819701f530ee18d883d18760d826d5c6df095626ea674c3d91c9112a65928b57178e2ef459f8b6d19d25d4a0a1c143095221cc6df886f0f6a33f469ec199033a3c6c34285970dad14b64398dbf245912a60a184a910e621bca0482b917da3d0c20987d10332067434286d70aaa14b42e34bed90e636ac6628c4d0af6364470849bba33a17f2254c143048f21cc437922d0aee15ec6c883b68287050c12392b32c82091c0a1864f1d7254148a482ff0afa5544add4247848e2f2c5a99641178e050c25489bb16760c7c1ec8bed0e221d9c5908933083e21f41728bc50dd61fec9ab95f324ca1c7c5b4820105ee34f25f6c24716a62f2c4dd8b3b07b20c7c2548143171e59045dc893310fa2fb43b88b7d206212ac5cf935910fa0b949ab81bf0daa197490e8b0497db12a4499887d05ca1f641238bcb2c822f1c5dc879913762cec590802b16d249949ad49bb8952050c123964117da1c443b2903110fa2f1437587fb0a0229d44dd4bed828612a41238bcb16a659045e38bb92cfa1e645f6838312663184582979310fa0b9420f8b9f0ff64d5c192810d08722da47768abc97db091c5e59641178e2ee43cc84a902862d4c3bb8b210cb221f469d87d928de2da2254cbcd048f050c25487111d7259040a184a90eca2fb481887671266107c43e87d9048e2d6c5c28b29174e137411b92490e65091eb2084a917da091c499887d05ca3b3473188032a164dca766c1430eca40c4499887d05ca1f643b387110ff654642808a75250a2d249ec8ecd037e197436a52858ece24cc43e87fb2a721bac9c682e50eca0f64942843f2be606fc38f8a650f26153c9b25285a4ca4ad4a348013250a4c1aa9ccb2d16224e8cab89632a50b27f44f8978b1351288e5119304a333264c5834bed97da050c25487652efd2fb60a184a90e223ae45f08247028612a43b387652c822fb48cc962e97db4e345a28b5d17322fb45d451998cba46625f6c3d92b062e1c5959285161d12a62548bed2a0b3a0429286d719ae06ec5155369ae7a2f4a66ac42119a92fb625481430bc23ae45159149222112a6b20814317da12a42f395052063179caab44a9848e4e345f69641028612a43b8903116b62f045948b43046e2f4cb9e8b7119d24c52818c1430ee240c45de8bbb2cb258a2818c1430ee2))) (q (q (ReplayFast.packedGroup 6 0x104c0ce819f17325d0420a8b99063e232c41f8927127a3d5cb7d8b729eaf0c7c7ab9580a0632e842e588e911ea2ae45bf452390321aac2918be09c93434c3b594088a471ab435486ab0d3a56ec5cc85231c9240c4ba29741ae822ea2ba2c765178540c67869030ae830c7ca82c5cb1c8213745c3503187b20c7c8184e49863e10544658a1119d333a48a94523866e56ec5cc831f21a639245d485cb11d223d455c85230ebe1dac5bd4523a812172c4748e4111ea1374ba2852316fd502632c85c520ae012c9a050d39e1a07ac1c5865d2e365d02724c3d9063e434c3b6876b28122c6c7248b76a8130c7c2e58e412812137457d50d38dee0f6418f833721a651a4ba88b77009a4e84a8257518cb2368482b87971e422c6a869c31f0b963c7c4658a1122a61e5c5c386590b8a485c86992d4ae831db40279346a7430e249d09056ab772e645d485cb063e0cdc5f083d911d2232c47a8a11124e2ae4b9a947f0f2e2e1c6d08bd517b61e645e187650dd656ea6d0c76b0b8a3682b9ecdc516055a4e1839692ae5b1f2c8118f18a86351a421b9430a6ef10dc9bb571fa05e2662b8dc38b0cbe4b52b77cdd3161d5b2e7128b0ead6b10dca4a5623ac4629f24f8c013002a27c2a18d43110fd5a7e37587ad2a415a563b69284ad271db441756599f124bde3948620a1a7119441b434781b6341c97b83469033091c5e88bdf0d361ff43fd88192d4927de32d81e10da9206603289f70bde580a392c6e70dca172c86987a105ea455450b8a191422266c75e893f0e4a188430e96590b2a161c40c5659836a1a8c4d989b911c2226487784232ab51c9639280a0a1a7596434a90d2acb30f3418f85cb1b8e285c508898f133624fc60f888f11c624644d690ef02ca06c430f50d3879a0c7c2e592a5112e22bc493892b11ca2454444893f1b12285c4d690ef21a64a34b2c52a5915e4a944445659879a219c6828571063e59640d8967d884a556ab2cc6a3136626e44588899084643f2b29c0dd0bfd59063ce821318c537fe0108dfea65b45549964c25863a3092506c5e9141958ce19996329fc3101c7f0544b8b9a512a6d8c7f52e3e1bbc6d88d4710fa1b14b20564f8fea21f435586ef0d6a21fc0e696419a821d249a682dd0f2a54842bb93d0a9c30dcc089811129c14eae98793aa9bff0c946ff45458f3a1512069d0bb01a549f6987927ca28b4c3c8a25165813e4592780c0151e014e163209384aadb1bacab64f4fa61e3d3ab1cc06d2ddd540637b9500a32f193c8cb4a15a61e2852b07d60f1e190bf604e82fc9fdf00847f74a0d89ee2832b19c8432aa5500611b94009fc301b47f05203865e480a11dc6e70475497e00a925eabe71ab4af956298862593a773c0711dcd451e0e69146a4530c7c914561d863a37f27b8c8451ee1586e2ef958aabaf0c2cb8d55cbabae30caad4c31f2b51532e31c95caa777177c9dd53c18dd24f02a51c615294528fe3538a3e8c4f169431351bb8d62532a460c09311813a0e37491ba876b0ed4741548190f652029e7c32f279d4c9e0dd9326a5eb122497a5571916222bc5f8823b111155460899090aa1b026c04e845aa8cf1ed485c423b8fba08ec397539f8fb62fc25f6c6df17d50f5605689ac848f050c1ea939f17da408c123887310de3d0c6018199033a215c34286d70cb215542e354518dd61ed438c950d0e354e8e5c48b611b7e2bf269ecba916ba2c3c5b98415064a48546df4bed87aa091c439886f05722fb47a18d3d08254e7e1ea891b07aa1f1ca1a887310de3d0c698819d03321b5c2de8f1aa6d3237c0b24f8f9f1e2e221eac143199e0f52731c22104fe09ec182824887ab050c7318c7707a948662bb87189c03175c7004e798dca1b9c067888898130884a02871d097251421eace6307aa30249b48be09813050c786938d18122e245a68b3515fe0f6406d8343124e30145d4893319f2107c97f4c09981248645ae8b4502862e649c683d90dd63c3473c8b0f0936043438c8def247a2e1c0f486590da948665ea8c099812050c786938d1266499443e8859083e10dc22f92190ff64e8c0099751002a4c1c61289fca4334dd42ce86d69813050c60485239e1a1bac3d695192d261c6432c85c52432148ca334c0982862f54786938d1266499442b975f2a3e004cba880150cb24e8ca34930713fa30244f84f578cbe4e7a291d0570622148c41b4e7997322d1473c8b0e9cc7398c7ab8be0aa57113c5945519aa56446a751c2371d463932731c14307aa398c7ab955117aa58bca8c8d1f8cb2347aaa8cf5702862944517804d2cea4336110838304fe09ec18382489eaf24cc43e82e5219a10fa6b7c31f173235bc5874e639eae398c1ea955116ba55c45d455bb8e36560e1008e6caae32d140a1938d17321bacab88d6f24164a14587555197aa398e7ab8e6307a94d6636b96b50d09398e0a188570cb224cc43e82e51cc610fc37595f30e321c6caac93589eaf3d5c1ea511b8dd61eb438c871b2ab2446a7abc1431eae29445d4938d10b2215c32e838f2a5655445a38b6115f22d7c5979571181155469c68b5d2ae22e645838dbf126a34e46e28b3c9eaf24cc43e87f31eae10faa8cc6eb2a3154e637587ad0e321c6caac822327b554ae37587ad0e321c6caac821f27b535be06d921d1ade48a2a8cc22100ca3162a86d55926b7) (ReplayFast.packedGroup 6 0x451e3f48bd49b3f5facb4d86829b2339cc3b692851b221114a3f85bd1f35364673981771b2206fc6cf86d70b861c2a838c76d10ad367e73991471b2305dc048876d250a30ccbae81211012073c42b86cf1b221c2c2bb882c918f39cc3af88c70d521ab4838921924da5f946cf809505ae0b746a9882f0f864efa6cfd6ed02e203ec3e78ee700e6170c6cf8d52addb0cbc68d83c9266e0b4c6a95219afc639ca838c8c70d5a1aa4739875f250a0134bd3947f060e354cbef817120e20f2cb98833310ae03f436581a0a0e339cc463875f250a0134bd3869d17322ea48388b44918f39cc90c88c7012616f422297e31f371b5cb5b81ed0d0606747cd48c79ce64864b7697e32fce49b461988c72f62088cbf457eb98660a1cbf4d6a70115231e99b83fd0b86231a936d34f28d227c4a429357260e49b4b6e57e7afc65f963af838f10b15f8e3af97e18cba215ab76d6ed0ebe4a14026947f060e354cbef81711e355f7e183875f0f9e01ccb49821f26c209e2b76d7530f5a5564b7684c90b861b4432e9358a4331d7cbae92189dbb12342644e73909239cc2918c092b763b74beecd3d16b93b764248523181256ec1bf82470d5a1aa4bed804d2f4e2f5437597dd1dba5f7c16b952108e207a491e57df8dd611ac23481e905b20b4c91e878e9dbb111c4038edd08d15f763759449080a153c3db93daafb73c341c581eb0cba4d1c3b3804e9eaf0e2c7ab57d983d20682772c38b1dc95f5e1979730afab1bac145923d0f2539ce7398bd4aad719748d293558eee215a739ce732ad61a748ce8b9917c22f345d48415170e2f6c5e18dcd26aa3b6abe9c9271cd939ce5ea95471af239cc199855713e95f46026827eaf935f2438c857700e55f3e1c581eb0cba0532be6c31d1b895f2e1f18b44af931c7415b8718a28f5f148a357c7863a44c2a95cba717962e14a958b0caebb5d74be2c08f0122541290cc17721661a0c385955910824862be1c38d1fad5f06439886f1f8e100ca0e857b189a1b5c36890b30cba07b2bdfcbdb2f7b1e645e157bb85c61e52080c33302f2004c0649731033e0402bdcca57153e2b7c45e57b7949e2a5c56b88bcaccb599439857b5807a00e431b57b3849209f2892c76d22495ec6197961902e25cc2a01c5e7065e211c01e81791de21af4a01801301920d64b98d731078d5ebe318862d023213a47fa57ad906e20b416c8312af375e6c3c843ef972e2f045c284ab07dd5eae02f896909615d9ebb38b56af532d9cb0a8b1ea24b0e3489257a78ece0e0ca0c536f8a6e12349b757a5a3ba1a2220ec2b90839314615c8c50af4715f4268579f8ee2215a8ced6a310dd39ce3758e732f3e1a1a898d13110d137468ce8dd0af435af41e0579f82e248f2bc8c6eb0f6e153cbc895432c6944de1c59136af3b0ca44474ef182f22104778979b0d11537e3f4828d29bd5e6e2a7933698a331443eb57998d825d722e0c5c1106d5e5e3e08f548fa701bc03687d2af2b01b41118c5aaf270e14bc257918dd61edc2a78e72af171d9c1c19404af0b0cbc99b933906c2088c0788072aefb1c7c17f871aaeeb3104128967b26ad4cce99987deaee33104128967b269d483e9078290aeb3109c1778458ad571384b5557538ebe4472ba8c427245d5d163609741887a2202b96ccef10d95bee1778814add759ec9b853edacf65674620d3ed066605e462056bf887610f4ace567b811e1b04a82975caa7310ec21e934eaa0b155cb3d53ed8ffa0a3404586f30aae1e52968c43b2d7d38563798e14a503371cb728a16a4171554b759280a40b155c0444a718cb229c269ec2470d561a7469e8bcca07f11c416b846a9b43044c9024d3d97521054bc28d3c9adf0c243f4972f08e25124b638f969a7b2f0c5c386df2415302612386ab16ba091c35595bb1a7a14b45e682470d561aa43568d6f0dba2f546d0962f07061d9ca0c920118120134968923c9b432f5437b875f1b4254e26b7c2470d562e6420a8ba90d3a35bc5ea962f0dd60c941c18767181254126b7c75f145e35ba69ec2470d562f34add82470d5634f49e98bd49a7b091c3558ba9048e1aac9f6972d0b96091c3558d3d17b62dcc5f0903f178534f6b9682470d56172c5b98d3d064a28bc4b1876d126a5beab96c2470d562e62addc2470d562d12a8cc8812ee221f2a0cc22124e709fc13d82d504914476375911c9adf35bc587520b864a5062904cb031c6b38947228dbe987732d467789631c6a30ea899cb6324122c6a6b7c32524e52066bac8ba68e4b206429186ab17bd148e40c86ab0a462d7435586a90d5a1a743928d6f179940c61c4877110bd35be19b972d17321b7c5d48be128fe2f0c5ea83d91ade39245c38ab9133234e481887b7247a171c0f486db0cba41c67098b0ea0631b74a9d83ad0a9e44cc10091f69eaf07ac32e93469c93196484c4d6f9c923d5a392c6ab0e4a21bc5e686df20e22f0a392c6ab179a198c34e86ab066e1b7c6b78f5717322ea45578bdb14ce2bbc5b98be1170e2ae4392899919de2b827abcbc317aa1d7ca8c4d6f8dbe1aac36e86a90d5a3d5c5d48b7317c22f0c1e687651ade3dac9054f578dbe3686a3f8bc317aa1eb46d0452390321aac5e688190d562d7440c86ab0d3a0c7c291886f10e63d5c8118cc50af62e4481886590db6118c42d4f5790de21cc15c83cb066e)) (q (ReplayFast.packedGroup 6 0xec3a240fd81fa1aac123893310fa1f6493197c10776196442b87650ee21dac3eac5470aff16e43684547887a10eca9c80152b3a004c9ab93712dba006436f879913910eee07e86ab048e24cc21e843b0776547c232cd8f2a810eee07e86ab048e5f041dd887d0fb224cc21e9263147e55ac232843d087627c496880152b3a004c9ab937128d200643cc9390877703f435582472f82498c4998a3f0afe0eeca8f875f2fc2151a2bfc0fd0d56091c499843d0876498c43e8a3f1b0a0134bd3926d08cb168c2ce9358877703f435582472f8224cc931887d147e15fc32e85470b46550c3448179077611944234547887a10ec20f90f525a254e49b894690a8e4c1a2bfc6ab2f8224cc931887d10ae1d9c38885232a86168c344817908ca5d8a291c43d0876107c87a9539002a004c9ab93712dba1f5400c44ff89ba4ae222ec071288903f607e86a7048e179c9cb845d09d2539a22ec0fd0d4e5dfa07ec84901fa11742918c092b760dfc53897dc88bb03f422e84ff2e361daca0486a9272513fe22e80fd0cb240c427f832f1fb20fcc1bf962928ae29c423883612d7a07ac07d83c689ff03f422e865920623f1c27f83990afd117607e86591a4e11746298bd5233a347c6128d63266e1f5c03695eb29ad358e2a790b326c6025422282dd13ea1bcc3ca4c25865e309437989f502f23bc435486ad28fe025416e979b2e61347e3759791184a1ee49df828d0f0a42cc2224c25aa42309422285ef240a42ca629cc5308ba0cbc68f94d3266e2f542a793631c2a27d269ed363075a27d268fc45d17aa5e44b6b4c5388ba347c07e4c25aa42563422286ad2889231e5e68bdb16e62d1459587d587c60bdc11b8a228a8f0f8c612445d873203f427f845d0a8e15fc27f80fd08ba151c5cc85050cc6092c5e68ba914ce2bbc5ed8b7317862f845a28b0f0f320f8c18e921d13265f3470984ad0d2e24b44978c2f1d7a34acb208a252ac5117627f839901fa1f5427f80fd10e621bc7b583cb0f2e2f345e18b4508ba2caa3eacf6b0aff53dc5f045478cb221cc201941d0b7e47d227fce4901f91196376808c883b1ab4bae43ef8666358a07ec8491ce603f42918247181256ec35486ad06fe495469e93d91ade2d5207ece7307de03f41978fd907e60dfc1b0925508ca013407d83c72d7a1db420e44659e1a3b943b6804e81fb0fbc73980fd083e10cc21884650202013c3ea94dd118e151c2de857f0fce58e427f84608aff2cf45d0927f160d11963af97db009a107423285bd0d5211840908fbd0f9e07a4635446588ca5212230c5bd0d5220d423086d688cb4c1ca3489f126ae43d4b6e810d01b6010418e82371be903f673983ef01fa023c869857f0202151c62987d90fd23c645bf84652a7a5e044de8c672df9314e73983ef01fa15fc0808093011e434c2808c531f36592a173c28105cd11965ce85cb173a2ee42328b3898a70c247cb88352e3a1b3c42b457f86121d7c6a9971d03d21f3c7cc88568a8f2ccc18e857e88cb0c7467240fd9ce603f41f784650202013c3ea88c71b2253743f3964a88cb1d7c786804d083a446c40485bd0d5204846a98fbd284a3d7c3e741218dae119442c40fd9ce60fbc07e8101009e04842a387d52c9515fe5c48b8f16ea55745c644ff8b7a46cc17f96a70dae13fc0f4857f00e51f56b0786ad1ead151e080804f2d8e5094b648ee510862114463920b2eba5372090c0fd02024c8c78688c71866314c0908f6d29ba16f441a882d061e1f54b5385472b45314e463975d29ba16f4b1c882c918f1aa435694dc82031db49d09285009903f63af8f0d009a107488d80fd0b86231c4178101061e0892463c5c3284a1f3c41481e902e24bac0d041018ebe3ca476e871a81fb20b43e087cf284a07a40b881a10dae1b6c235870b01fa4f9498186a9020110761c4936520ad0fbe7398c53228e39cc62983ef118e1074a7582dd05ae58645ea94df2d8e1bcc99b82318462022ab0ccf97105e4cdc9df823100da535aa75c0930a0253ac7cd8bd4a9d728bcb3a54d3865e346c1e0817102f25af4b0c4f9b851a5b1ca6996672e4205e47cd54d38f62304c268817129a63e6e53a808a98a739ccb2394eb18a6208c6c88f9a98a739cc20e83ef2c8e314c2e185bd2d26111400980152dae27ca629cc531f3711147cd54d7856e59ca629d62102ee0cbca6b8d1b079220cc1fe8c5321655a4e0bb8c332166481438543ef9ce64c8c463841d07320fbc5e68b99170e2dcc5e18b4516560f8c18e90ca9f373e6c32e86d0ab4713fcad15639ac72304ab23c6a90d5a51faa75c41d2fc259d2a6ed3072dba5674a3489f1290a591c87a54d786260a9c15883c09b230244bae8808883b39cc3b69285009a107435486ad28fe0c1c6c8838310be09f436482e310693646739876d250a107435486ad28fe01344638d90a43320d46cfc6c910ad364618386ad0d521db442b86c9106a20dc9b0827904570adc115441d9ce61db4942804d1b220c1c20e838304fe087461997e8883b39cc6c88307011e1db4942804d118e4c8c20e809529ba5a4c7cb827904020adc03987d502e253ac1e58bcd17322e1c5e18b4509561b7c658441d9ce63644183876d250a231c9918d9f02e25adc90c8c13083a31ac41a85ad2fd60f0418d8b911e322f345d48b87178612aca6b5219ad26) (q (ReplayFast.packedGroup 6 0x946a1283c0801f003c329903304a10cd62758530801f28fc128926d001e1bbc3fa833523b61afc360834d269a5534b2e9047279a1e3a8edc7f50dde3e1c924806509f644e439f82e125a50d36007833504a2178461187f50dde1afc360934d0c22573c05e926a866b0944123c5e118461fd43778c4106663a4c54e94092a09003e128926d0bc23a2400786e90e9a211c8ed8335097e0d3492486832a9a46cc0628745011e091c122434d8d7e1b048d943358bc21c741a68611017a0cd28edc5e104a21ba4423874d2836028c1998ef1097e1c7438c905904be4ee430882070fa603e2007c25124da476ca698eb90bc256dc75c800f23b64524128926d0d7e1b04aa68c2526ba493c638806f2b5e2004a0851db84a2476c69f8eb9001e476c42b400f85fe003c3e651db84a23ae48a48e8910aa4ae4ba293632a9a476c61254d38ea61faca088856a917090c3a35411a57221f443f86c1087e0b84a088f5ea8bb03bc8ed52498ffe4922a08c7470de2189a544ca8923b5502635f86c100294f5e1f197c6a773195cbe153a197ea3e22749c5e11d2549de065860c9dbf10a491792329d271afc3fd85551d261a2437993b89a03004c00a803694931b7c18e8df904225e324f7cc412f3227bc87a81791a0128160f880ad112527a676f93d88a8f03a43074251a81224cc93b85e118825d1412893bf25a2107c355887d288e1f643fd93a126ae004c98389f1002a292487a8a05021a38ec49c893b187a23d446d45238f3227a2128c93304a249dca04919d27ae49b42a3887d0ff6148a2a3c6bf0a45094693b85e1281231048ce974527ae49b419788471fd635e436e854710fe0944bb897750fb24dc400996dd24be272400c45478d361f643fd8546a813193c3559556a7c745249e68790a7af29b493b53cda2921c343ca52778bc249dc35f887d0b461a029dfc65723494e861c196fea6cb426c41e844ea6b32da457c8b6316be426c58a481990322f2a98bd62d16a549de2f08eb90d5649da981c00f2e014b46329979ea5731afc6a252b7886e3ffa63dc76518f549b632786ab12664adc7444d018d7e340290cd09b09ba20e46f4509b89ba08dc086909b1bf131463a98c50a41f1b04932520b8ff24c5a8d9c4fb1849451e62c9059044a01c4264511b9b7e2c327cccc09091e3092794d45d150931863fc8794824303fcba2812098a31faca08480598c22ce233dd08b007a44e44f943ef88763ffa118c43b2799048607f80fd2c9e1aac4998d450876550207fc0fd01fe1bbc5ea40ff81fa03fc118875302420ed488d87ef061236b47cb86cd2e3908c607f86ad024203fc1f782310cf6179c2f785ed108a03f4354880519f61d343ac9537006e3d5ca6e8fd907e65af41e3423182420fbc07f80fd0146408c35386a9100a1d6c3a687590462013c7ab94dc900b1aa47af8c250d52451c88d43ef81fa3e6409080fd01fe1a9c05183ef0e9a1d643ad804f1eae592a20ec4151ac50fbe07f80fd076a20147af83bb07de2114b1d43ef81fa03fc1da8f5f100a0eec1f790d3184a048401e848f083a11b43658856883b4f5c343412181fa048407f86ad0ea60ed47af841d1de2004c1dd83ee883b1d4c1da80150fde434c90c43b58b4a16a439f412181fa048479483b50bda4674aa943b5824203fc356919d01fa3ca4423955310e650741da854b0d0d048662885ef0bda048407e95371eda554c54e89f9011200643ad874d0eb21f64222841c98a303f48d9874d0eb6028c09080ff17aa482c118ce610ff20a343ca867d0aae3144118520b8d5a595c009934f21ea4d349b896dd00321f6492f802aa40b483c1e451b381fa048407f86ad184a3d7c88d8bd5228f1fe4146879507de155c01e511b8d5a595c0098ef0a1a70b6416a874087770b6c16f8740824303fc07e80932c8616942d4873f0eb6091207fc0fd01fe30cc8ed40ff81fa03fc1dd87530fda16f460488350dae1b44342865d02425ada772cb3918972e7471d8b0297ef2ea45a28e3b161d0eee07e80ff2a86312cbe08ee50e9a1f3417f8bf707753f462558211162d3b9607e80ff2a8630243404d1f97325bbc5d44c61971a3644b9e4c4b8aaa551207fc0fd01fe1d4c630422985161ecc3c740ff81fe03f47cc97c101fa03fc61995531a3e1d6c3a680a304521f3462588470d0605dc1df88052d4e1a0415d848f2ca9312e62588469a3f03f4630cf6d18663b924fdc38d18c111766778f6481ff551c07f441d8bda17bc04489a9136e54dc2f38845009e10744fd96c91eae01c4a6e82271fb110763cc802b05ee43d44f383cb29a503fe07e8d1f0eb21d343ad97c108ba5114051806d083a30cc07f8fd121a61fe439b9479272e5f3ca6e50d39fa21f643fc90f526e24d3c00a96dd24be00ac00c4fd1953a155c5484d1faf8203f47b6845d288a3f446198d1f1de21ee42ab80150ff22a427e8c0fd1eda5f14b2480889f3701bc7e84f998bda17bcaa94f6d8bda17bc7784f5f984a350462a87409e5317bcb244ef1807600f43a24ee58d021a0c0bb8c25091e00f25fbc4f517ed3b7600a97b49ce742745bf4d91863a2ce26b1cb99170e2d145958b0f14ba2f0a68fcc332eba398400a803d29162a72629c4eb27c530963a293610e7d091e3ad82469813168c2cf873e94e31d042d38744877758cc423424789f6) (ReplayFast.packedGroup 6 0x343c40a881325620292a75c31d2829539e45d888902224a32a6fd3b70745535e01a8031289e2a3aa69c4ab1999532e5c184ab177d527600b9760a9174ecc1b853c58dd24f12a23cc5b043e01caa13d2c528230dac39848f991f20852a04c7f310f943e627084e321f2310c30f53ed879e114c14a83a0a7730f3c45853a18dd2509a9b1c4fb0e914d363a686e918494cbe3ee8df2a5a7422c936d1392a8119ee009867aa4d71bbc3ad920a9b43172c50089ff12c6362437391211b4242424efc88f13bd456655e8b4a883711a4237942528920ae40ce841aa1f3175c41e934d29c10b9e17482e69f9f1d74a4540c590e603144374f7d891a1332042c31d21cd003e042800f0d564c72756c16f21f136f609a8ab29a0311b40a0846898972aec6de8ab6801f1aac0428cd70c9a003c05d91909803213450089bf26fa3df2007cd010d5602148ad8ead0bc23004032808b001e312c24d8fcf0d5602143268cd703761b527e7d08b007a44e4ad54f7da93e2f02788cb290f322c92757c81f16713a4e5e08d4f17953a065d38b0d2a6a2d0a680c0850bc21aac3268681189615fc7884c4b9d020212536c33106c1152e1c38fce82f701bc2a5808902f528ae21d972893e71ba44234247848e2d4a4f7c4eb0931207ead28c4a8183012c29a4085810a29b406042b1886e4cba060c6ab010a178415897651802171c060808f2ead030604286ab0bc20ac4bb28c010b8e003c0608ead17ba335c0aa806516b25a943fe89ef0dd6207c3cb923d292e5ce45b749ef8bc21aac15895b72eed0ac60608085001e3104749967b2d49030635580851b1e0214355806519ae0ac4060817513de178404286ab0d02153c0328c0119ae27cc2f0808518021aac340854f0b8e5d5a4f9c6eb103e48f40b7808a93df02142f086ab0d02153ca2396d70f7255b2060c0850d56019466b81750bc21aac34089ef19ae54548c88651056248fc06081431d5a0214600854f0b8e01942f98663145627cc4258a01140e28246778d391b2e34ac8d78d0100264f6487a801922aa3a14ade91529a03212c4ff8d89180a281c61e8a0119de1bac2e3881f0f2e48f4b9c9735146e2d245ab8b4d15ee236c5a34a2b8dd62d6c5d38b0d26e2212c40f89ff247a3014b9c8a2a93df003c355808505621bac03285e11802335c06094471882572c0bb828b0f72472c9ab89f1131225443c78ce3109a1f64a348a0713fe13746cb8c3d1b1245647ad87332d563a9c62196810b0e3df4ae342b18bc2021460086ab0d02153c2e382b1011e59ecbab482596922d447588b4c85631784355808500ca56dc06097130d02153c60082b129f65acc936884b18825b5c50389ff26ae27c4a349307003226244a8843526c654e2158c6ab0bc249ac00780c10ee65c4c04286ab00ca17846008ead0732511c62088252b9627bc9f6828b21164d5c4f88d0128d2497c4c48951005a006418e86df10963abc4ad8a01140e27fcb6e8201137e30f460282791e023ac415882b3093e1f643ed8d73083e5382936c5e124d756dcb9150b98446421a412c6ab010a511c6208e93104a5baa76bc797240127ce5e38b3b16a62f2c12392e91f3e08043cb879921722ee2412c7bd2c99125e1168d4c828f455401493ae81f32f1c4f98b52810b1aac06085e10d022b34a6581470bc21aac3408cd70182003c24b80852ebe3b5c93587f12b4e5d34bab97230b8620940b5843900e611b420280f8a4d717843409777110611847884ed7aebe05e476b44978d56051c2f0868101825c2495594ed2e45051e0078bd10bc21aac3408ead01824b4c0a1926b274249b42e185bd1e22156cb439777092e01cc3ec9795028e21329d0cbd316aa295c56f8bcf27ee2daa935d2d30bc21aac3408cd724d649b42de8f112eee1fccba686d50ca2450a969cb7f01821aac969926b29f62f1452b8adf17422f3c5b58b071096281c4ff9363987a30146c488db89ba04346f491d311b620e441e85d70fb61cc4616934d88522fd2969ccd702ee1784340926d0b8616f42ad968b087659e2936ccd72b5a1b5c32896b6a4d749ac0608bc514ae2b7c5d08b7f179e2cf45b5884f07c60c745008a0713fe439c69c8c3d180a3624065909723221944ab48b071d4e04348e887db23a64e82935c6ab1d5a2f4a927c30d043a09fa0a3ca07187a2f145d08b7f1d622eea07cd7270bc21a0c44187f12e9a5c8c961860902d644340a380f8a32b03d41b34e439c86212a64bc381280927ce5298adb16d24fdc5e546bb992e1462123cb3b07b22f2a07cc46b2c1a11ba062cf4d2329030606286bb2b72335ca6580c1292103162f080c50d56335c60080651f0e071427d8d41227103162f086ab018a03e47698ead0d021ba46048f110e321f4cbe440f98d56091c2f0868122925d2c44040c593e61c442f086e9108e1d443a586ab048e003c3408683018a5d2cb9192c30c1222140b587d90112152c0398ead252e194407c82230e3e1e5c9278bd717ba2c9c5ac946f16dd493e4258a01140e33bc75e959923b72f645948e1b16e128ae6df8b7093e71aac12385e10d021a0c51592b91102071400989f29457023c5154247848e476a924c6e9097e492442351db8d5608c42f091db19ad49261998ef0a3b71a046198ed782ee27ceb4589f28d83077c76b46bf87c6439a1a6c2432939))))) (q (q (q (ReplayFast.packedGroup 6 0x15e4794d449294e01ca76ec01702493a6619192929bef1ba43a787189b7308049ad86dd0e09326e437857b0db516a62ce85a90db1313e057818d181527d62f185e513e928fe07b83850cae503c0a94993846e313a499c5cd176d248e318811b1db91c961978361267203dc15b8072858307bc160829b0482248c17c46ab908a434234dc8450d6225ba1d8c3e305ee3a6422943a787c61a344c94319835244620bdcb9906322f0a0a1d4cb1729034e5ea800f8286034c355887d001e03f495c95a7147e593c090920f1b7205ec9b08013269a2104422874519f64ad43ac94dd06fe3ca20a1c0d31266003c09086ab01fa569c21f96a1001e034c09086ab01fa24ccad3924d0d05034e35583b126f2034c35583b11dee326c5d2800f172a546443e888116de1ff43f296a5087a1a6c5ac81430e4a2f745a095e303460f4c5eb87d91bee2efcbc783a69bef57cc620c6eb24010e9e5e48bd715ce2a9c52f8bbf0f325de2069c3b10d564de41d880d30d560e9c6c786ab05624a5c75043a78762034c62086ab1dee0e9c64d800f1b1e37da6dbc7b31b6e20ba6fbcb9315c62a8c52d8b6d17462f1c5ab95db064a37da620c6ab07623cec0698d8f17b10e9e79d86ab1b1e3102069c0d30761056e111871a81a7198c00786ab1dee43bc79d8c9b2556034c9d8887d11024ddca4792970fb2107c03294710b964f640099357109626244a8802d064a280450389ff119633bc4a08c3d180a362437286e722aa551478d891529ce222403d815b05060e9a9d8c6ab1dee326c9558f3b16e22a944404c9b8d56179c7bb94091dba07240e28c9aa5573cec87784490d563bdc007866301a5326e69a8c9b0d12190456650ef90163cec9558c409e771aacad188810d363cec811934e9e77112435595a311023cec21f869b8d36557ca8b4f3bad464fbc43c4ea1802a55226fec2f5054620526fbc84f140227fc0538cef128230146c48d0521fa1a54ab64a83909a0c946fb40d39d4237f45b18b4715862d845418a3b16d2172c192884b140227fc5058cef12c630146c491552a8a3c6c37286e711120444a2780d3251a547a6fed5991bfa0c948774dfd909e282c45189ff180a28044a093b107a610840a38f3b1bfa029c1d183a503ee02c444953b1ab3243be51b8a7f157e2d342308b529d432f2c5d38b71172e2bac5318aab16b6172c4258421064a280450389ff141632d44a08ebd187a30146c488a3255e4c541b9823f047a044c088922f224237846c98a252d564fb42b7857100c5355e3a8920098ab43bc1d54c418d56003c6208ef72cf64dc4a4280152396004c9ab934f131225440168019007a326ca3484619bb63a821d8cbd10d56355c1d893eb10f90ec662a86ab1aae4ae40a185810762003c5c88ba116aa2f149d88461064a172c56f8a9f14ae2f3c4258a0113fe282c6778963180a55148aa8f1b0dca1b9c4448111289e034ca8fc72929a20de29d8c00f1aae31541d886ab276111863f8846111054ec6430973f2a69355e9d886ab2a3e179c7bb8d571db9547e1d88c5527622e84aa08b55252e0c940078b9115be2a7c52b86ab16d64fdc210884f179e029c50089ff19de25046028d891a0a43f443e86952ada1fac5e2550395ee5f34596417b8d5600540bd548fa8d24a5c5b15471a90a4a5c5b04c55a7621aacba294710bce3ddc43e8edd18aa564c2d18c9b0c8a5e92a38c6ab28e2498c5b55471a7625d14aa092b90762547c5e78ddb178a2f3c0078b9117422b7c54f8a571d43213c4ff8d89180a281c61e8a0119de3a82a13c5b310254bc617688baa49728947a288129d433a8478dc79f24953a866778ae10b9622ccab6930d10761384a13482b82260dda385d1651e050ec65e993b10d561a6c440870b18aa0ec464d95f10b46472a1d8c70b27621aac78d83b128e2462caa043b19e361c2c3558881083e1a6c3ec93b1283620ac78c83b126ae200ca348015286a26244a8802d109643d465389ff063a138c2708c051d410ec635588810d36168ca8183b110e53c6e38593b10d564ae4a47801310e64bc43428c4d1e351c2e3558881038a545c626870aa91f4ae49d897451056523aad5c3cd211e4a92887c2f70466443c22c4d4b92c6352c1b855a38d561a6c1728880a7631aaca0493b117a150267bb82e510f94ec6a0495a30d56569c0a193b1179e1fccbaf88831e7e0b5ca17882ea7635024ad1800f10c21aacad382bd101654d421b88830fb22e4452b8a9f15be2d545d08bc5064a172c4258a01140e27fc6d08cef1282258c61e8c051b124554aa286e7122a539c141842d27615026ad1940917a5569e400887ca8131aac34d9409100251c2ad1c6ab08762202accca431596577aac6c6e9296554d6a9a8a47159e2d345d18b6327ee2e9aa9acb9117a6212c5008cb51a1e2b7ca9a8bceaadb172ca0a86e50dce54e403e961eaac71d6c706555d891e13ea0bdc6830d02004c0bd855a80cf2e245a58f8f00ce4e8aaabc8f50c41554e374874b0e7d0e8618f83cd0741551e1c082769aaf179c6ab4edd80263b72aa2d1552d624cb2a73c3251f025aac70094e7111208fc215811106f1550e3ee9702aa7b0c945f653ed864a0dcc08888912a7223940b293ecaa7322cc457888f29ce04448ea553596d64fdc5aa42a985520a42a82c22129f70e041af54eda2fe) (ReplayFast.packedGroup 6 0x3344b6e8e451e1a4c1aaf9d08b002a004c01b8cd12dba51fc6289357046e003c56a876b0ebe27c44db86df2be651a426e85d3246604347ab9306abe751fc6289357002a004c3af89b70dbe1dac4f8800f15aa33b47fa937113fa173434684ab1376270c18e8325040243d47ec89a499a31db46685219802a004c01e80372435391611b831d021a48647228f889feb18f47fa521b8cb2486aaf5c91b2a813fd62ef8ff4a4371dac90d55df883e4c12ae6c0f303ce052aae5c873057221ba7f4c5bf1fd14fce036828b27e54c9e4fc90232a812ffe5ff83f302fa4c9c0378197118a1564a3e96bd0f5a1e3295ec64109e218d283bc111188641da956ccef196a172c43288690f424ab4459930d257a223a83bc7330e621f7483b55c78af21b5a98ad315064a2d6a315c62b03963092a38c0c3292251c29fcd3f9201d56f6374904727c34f843a25011a682404436855bb819603d42ff8b98ab73196481855b78bc612fc30855af86f65bfaad6cad32b47003c5774e2199de32d42e6866b10ca17f4152818d0ade22bc44b805f11a225a44ec95a31c42037c19d8fc912c5388600480af1c41568e65a85cd0bfa15bc25587a6ab270024056944b236e562e2c685428d57177c7e988470d563fd293cc79924f155ee5ea800f175d4ee61e893b8a53f4a7c4cc556d883e346a27dc2eb08b10b863a98e0d09f61bc4789848f05c21f8c3a0824507761e52170c7531c1a13ec3788bd50ea61fac3a0824505c2434c6cf8882882b10540078f5caaa71a345d744fb8ea6383463b8ccf10ae196427d9552aabf0f1c1e081c50129541e20f83c1242113ee27d94550126541aaa9c7531c1a41ccaa98bd50ea61fac79882450e8d554e3a98c772aa61fac43e887f0e8e1adc170843eaaa71d4c8398bd49ebb3d7479d8b88aa931fac5ea5535a03255e41bb55319fb62e6aa8fd0f10c0254665c284ab17813e3e7c78376aa2f1a345c855078fda51da7aecf3b1eb953765b8868d16c114ce2998ba6a9972bdc5a695072e5540d681a9018a1a7434c6d6534daaa61fb49a654a78d66190c318549d8eda32caa47c6b10da121768538d6901224f92295cf6b24ce562c07a83850bbe184c42e852b24dd521611b84db0fb61ccaa38c1cb0c59503e5b98b45010e2f82606c5df0c6618b40e58c0ca7e3072c9f24dfb8c7a2bc46fd90a6a7df573403950a78c7a177c85351c38c7a177c9689067277e1d6c5788dfb214f470c62e4dfb8c7a177c6068091039635a4a1d4c0da7ca1832578c5df0c11151e32b85e50a8d188e1e583e310e62f82080c1012af5124e3cd8af08203124c282817b17322f0c19b89c10c464fbc5b98bcd02021d4c5958f0d0422429c6b144938a0a05ec5cc8bc3131e27045778aaf14ce2f6c2498be12e161e64380870710721b8c3708213181a1802249cb9917862f54282817b1256408c5b98dfb092619749bfd1a526fe2caa6fdc89d17862e644288bdf0a0a05ec1f183cd17c22d7407f8bb70b9a0f2c4c789c10c020cfc6fd909c8c47188c282817b17322f0c49589c109265a54595821123ee3192249c92b131e2c3c2499580a7df2e644c789c10e461b7c07e8c65176e08442e68b2b2d2a4574587462387c60f343118be0a7db27344cd893711b54fae5e693b1846e3e229b7c2110f3247ea95cc4d709b62fca489c31d137a271c602891312623e2412b812b06894aae45995dd12ce002c25750ef98c6205473a829b049a57727e4d0930f4d156e3ad88588a672d34a4b8b628a3f30242ad44e9a6a65eea25acb99082a180209cc4eb097214d208bc843108a126201cc65b007201246d340398a3e046408d803909d217a49f8865b022e147c9558139023200e427484090236012425a91cb060a5bda25ac0930b36092429995d7096a01ca29bc6b10c5904e609c92b90a3e046c08c81170a6e1dc4129865b255605f4024936f27623f2417095d700e600e425a854d09d243bc24c4fc9a396111c27683f3065e0f1c1458073007212d47e453b1823217a401c536f886e4dec8e552b9827214dc28f876902321dbc3e680390cb64aac28f961b022e14dc3b882530ed2012427485e921de493429984b5289201cc10e95d72b3e0922955c38701e207947da524daa6212642b985970ab943be28f85e909d2046c32d804910861234a4e85330b363504aeb85bf289904e628f81190cb60124877803909d214cc2df865b070e04e47da81e51e5104e61c380f102724932877c51f02320e1c877813903ca3ca425a8038a527575c03950ef8cb60e1c7da80f1249a12d405c451f8cb60e1c024851f03d64d1a129c00f04a5147e29b865b070e01240ef81cb1f6a03c4877851f2751483e5cc8bdf289e2ea2877c1c9249a02e425a85bf0a653cee2e685cb173514de32d83870a6e077c7da80f10236045c0248091268249cc10e85bf00e514de32d83870a6e07ac7da4537822e196c1c3804901ce03c409c80b91e7614dc27481249e7702e425a944900e60c2c87741178cb60e1c024875d241e045c8e584ef1e7614e429b80f501ce02e42ce84b926de350c09241178eba0e1c024865b022e07240ef80891f6a13ac07885390a6e15e4926d4490b5601ca907c243060a09f22dbc4ef0b6e14d288cca17131e52ea877d7b30126023c182827d1a82119a79dc38700923ed429c853703ca)) (q (ReplayFast.packedGroup 6 0xc740078ad50ba603fcb5288511402258c4d486df136d26a6a3f822b0a6a43d407f96a50026005400c885114020c740078ad50ba6258c07f96a510a227fc6c48c05140e30f42e980150026262401b8951005a422c372894713e21da413d8387260e0434b2c494798ea174c6e684dd1d3e1a8483b45358026005400c800f15aa174c845824b01fe5a944c4803712a200b419b92e506f64dc44258a0713fe30f46c4894705d214d413d867b26ae31d44d4876913e2373426e8e9f0d42374683b8c118dca5d1a4d4d35726e203fcb528013002a00644258a071d7a280467789bf131225444db925f0ee63c045018d1710ce2074282856703221a3415092aa8a6b03fcb52884b140226fc00a8013007a422c10082210a6a26da4a3c013002a4b949b880ff2d4a212c50089bf06f600f401b908b1dc209d44db82010a6b345c4d4422ba8fe003c56a85d32396422c07f96a5002a004c01b831104561dbc3ab89f126ae137429a90f506f609d46089307128e37a2608c37b03d65bdc1ae81488a6b08ac3ab9357002a004c3b189b70dbe03fcb52947f001e2b542e9831d17d508ae188947f001e2b542e9908b01fe5a9400a8013007a00dc13e827906f60e1c983810d045627c44ca93570fd61d1a115c5c50a6a20dc38b822a932b251c74f47438eae1d0a4c9c31d1c9d244e33d947e81ff51fc489934f132a51a400a8013001e2b544c9864f0cba19644fe930701fe0c741d389f91346005400989fd01b627c44ca94690ba6550482a89b709561b7c90e8e6b182103fe4c9865913e2197498380150026193c4fe899528d2003c56a85d312264d3c01e908b21ea03fcb6e834b135349b49ab40ff932a51a40868013002a03fc00c80372ac65e9c9ab89b70dbe13742558de9225226644ce89bf187a4df44068d7a9327005400989931352374487a838310b5374600a8013006e472c19b8dd1260e0e349df950e9ba32654a34800f15aa174c00a801310ae1d9c3b8875b136e27c49ab810d0dbe1374310899d134230f449e8d7b1cce378a52ec31f2865264e009801501fe006433d9357132a51a4489934f05ee003c56a85d31312254411b8a5d021a044408993071a3243d46e89305083e109c43f88810fb21a7476f922f0dce080c4c94edf9e121cca6e8c99528d2044c11b8013002a03fc00c800f15aa26244a8802d127224ec4878c3d11ea095463a82112b3a39244f884dd1bf21b9483b4a5d8cf64d5c11b8913269e004c00a80ff00322654a3482f7001e2b542e9898912a2297447a86210c3e1a743508c51127224dc75e8957110221f420f87d908b2206c65dc1d1230931461ba837706520c9cba84a5d846e244449d825506ea0ddc0f9883b0652109c76f491394ba51fc33d8d3b10ae43d44ca946926ae244c3b28767256a27c4b6e8e45260d244e4ca93571a7643d4009801501fe006401b89b718a256e4b6e82111eae08dc98389131a2e4c9a628c015002626dc9ab8d3b10ae2654a34800f15aa174c87a80ff006e472c4f8877709ba369c1c493071d1237a44fe89990956489252ed47f132a51a400a80130c9e27f42e5865913e2197498380ff003226244a8802d001e2b5433d935709ba37a44cc8cb52a82408c9b8868d21e22b6470b80cf093a4ab24d1d3570cf7005433d49958c860054009803d239618d4358947e81ff03fc90c89f086974d9441c844e81ff51fc07f834b2b3a1d7c648434b801e2b5462893570026005407f8ff528d213742e986f70dbe0d2c4d493bf1e6e4c1c87a897dae3e37a21a5cc5126ae004c00a80ff1fea51a426e800f15aa174c6e8934f006e092c9b28df9260e272c937834b12c503fe00a801312a200b44fe8cbb136e12ac07f87530eda4d5c07e96dd0dbe2b542e6947f132a1a346e189c30bfa36ac3d181f313160ca4aa08c6712ba363c6fc869d09b6135c4be866c932b51fc00a8013197626dc07f875326ae1b7c3b696dd1ba24d3c4fc8ced28d2137491d9323134903fe00a801313fa32ec4db84ab01fe265456a85cd13464d5c36f947f1e6e43d418e8a5d28d233b49b8868d1375297678f89fc9347173400a8013007a422c3a28f370dba43d442c831d071a232c983898b22b92656007947e81ff00540098cbb136e27f46e8934f007a5b744ca89a3001e03f407f82e11e26269487a938d0dba5e0a4cac015002627f42e696dd132a27e499189a514ba38f6a1a90f494bb0c946e8934f002a004c65d89b713fa29741e693072196197469f9356932b005400989fd0b9a32ec4db96dd1ba24d3c255868d0bfa26444ca8c2f126238f487a821107c64c7a71ec9911b2e262c6338015002632ec4db96dd13fa12ac6e882e1145e4d5c98382371be642143ec85ad28ed32ee2828cbb2ea6550265dc015002600f49a68dd1197643d43af8037219a13242bc857d00e25eb265dc015002600f49a680fd15aa27f465d868d1c7932ee00a8013197638f63df89f89977005400989fd007a4d3407e8ad50b9a1d7c6e8934f07c638f436e8c592a820804ba98e6d093632ea71ecdd125024d3a6e8c015002600dc8458cd128fe003c6288ad526ae57cc63b90f5063a486ca34906719da27f49b885cd0d1a38f44f88dab2b3a451c7b186dd1ba24c1a90dc015002600f401b960d243627c2b06d47f2be631dc87a8c5126ae422c00a8013006e) (ReplayFast.packedGroup 6 0x4c01e82fb2b3a12849ab90f50442011c4fe822b269e03fcb52898912a221844258a0713fe30f46028d89006e1d8c3b480192c2627c49e7917d260e236ca349429254635e4b4440379416228c4ff8c0505f6567487a8221002a004c02389fd1cf251fc115934f131200dc4a891cb211609ec13c838105d24c1c22c81d319c651a408689a9047e0dda250c7510dd21d1217dc2fb28fe19ec36f935685f751fc0078ad523960054009804713fa12849b8822b269e03fcb52884b140233bc17d8ce328d2174c4a88f9f07ca39e4053898910ca1a4445988fb137e092c2f8ca1512c50bee115934f1cf203fcb5284a126e2212ca3f800f15aa029c00980150be2282c45189ff180a281c61e8a01049600f44c48951005a422c3d18e1d0f3222cc45788b12a82248489c93570dbe0bec4318891064e5802448c6df13b623ec4b0821520d2328c4b18329111211d423b87310e5a19b411f85950fbd0bee22982fb00360b1439745f19416228c5008d3919de26244a8802d063a3f9474a83e317f6029c3488341261622cc29ac20b20d2258a250c4a110e50c5e15983168943005400984a1063a08ac9a780ff2d4a0cdcaf5884b1416228c5008d390dee39e401b908b0796502c979834308aa09d4065839303a20054009804713fa00dc8e58651029506b69ee9540808f51fc00a8013001e2b54023868d13f206b4250d0f527a655020d6c0ff2d4a08ac9a7884f1416228c4ff8c05140234e465a947f001e2b54023868f0d16173473c824b002a004c4c48951005a0c749828de31fca22cc47d81ad068a18040f78217251e12ac08884a113e106b6a3f800f15aa011c3478015002625444c4868b1cf208ac9a780ff2d4a213c5008d391416228c18e8fe5116223b44ff8c051bc61a344fc80db2de217c2023c0150026011c4d2832528fe003c56a822b01fe5a9411c85cd1cf226244a8802d109e28044ff8cb519de25844b18c050bfa5b04338866d0dba19ec23d90190a7a158c9ab81fb0dbe40f4ace954105261ed49ed404784564d3c07f96a5047251fc0078ad50b9a092c00a801312a200b41cc8535063a0ca41938dc9109e032c5008a09196a33bc4b08d2b0bfa2384338866d136e060c23b84ab261a224444488e311a2229c0b180df008e074c0d681348a6b005429a93cf21ea03fcb52823928fe003c56a85cd0026372442780cb140227fc65a8cef1b1217f447089b7095627c44d189f907fe552c9838e250941268e2e686f891c300549e790f504423cac8b383648a6b03fcb52822b269e14d474a93708a6b51fc4d1886128fe0e64115934f01fe5a9411c800f15aa173473c8015002626244a8802d1e0242344278a0114163acc4b08963114619b423d86e71fca158c78f92a484730054009947f001e2b542e680ff2d4a39e4115934f131225446e4884f140227fc65a8c050bfa08e44d2843f1c0e0c9480c81b50156258c33d847b26ae2fd434f8f7728d108e607f96a504564d3c4278a0b114627fc6028a011a7251fc0078ad50b9a372400a80131e2627e473c839911c211542298187035608e47ee82f51cda38f47504239a8fe003c56a85cd196a17f44b08e79002a004c4c48951005a14d411c88af1166237c45d92cd1ee611dc9864535a8fe003c56a85cd002a004c4c489510d3e1634a3492cd11ca14d444b84a713e1238600a80131e2634744fc44a18a6a51a211cc5cd196a17f44b084a10ac619d496680ad0362238c470888f17e24c3411c83709e3f37240c6884f140232d42fe89ff180a26244a8802d07e222bc18e93052142258c0fd847b11113c4ea3f800f15aa173407f96a504564d3c00a8013131225444258a01196a33bc4b090f10bfa2b84682886510d20a942b788af11be25ec96684772b153c26a3491cb19c539e6a3f8e7928d2107c7bb4e79883e51fc007822b002a004c73c89f91e1227a487a801500263b8496f8d649e1308ac9a78427085251fc4d1947f002a004c18e80ff2d4a003c56a85d313122544016884f140227fc4b18c051b121b943738c7517e2222c08896589e0303fc63696a49cf308ac4f4822b269e107c21384291cf25502770c015002643d49e7920502fa01b41fe8f909cf308ac9a780ff2d4a51fc42589ff1b1228044b08d3919de003c56a85d3002a004c01e898912a200b4845913926ae31d445d8da721ea39e41e583e507ce346c45781550d22159633a856510c939e6009801501fe5a94115934f28fe003c56a884b140233bc69c8da721ea26244a888691f3e1a4c3488797115e376c3d28ea12b3a1d8c6204da7931225446e3831d07c62fec349869106820a8c45749a99b123014616810d107a0ca4193922f0c41244e3ec879088cb0054009831d064a43d467389a4845708aca3489131d4251fc8dd8464922726a44899356935303fcb52822b28d2202c00a80131312254401691cb0e4651fc8dd800f19c659a456a926313fa19142e6887d134a4c1c4018325204621449b88a010d1a2fac6778dc91cf24cb229ac015002600f48e58641237618d2115c0ff2d4a00540098989006e254401691cb28fe003c56a85d30456006429a90f5063a21445008a0713fe34e44b18c3d180a362433d93570dca1b9c4d48947040227c46d39307021a389474c862123aa1a849174da78cb6369a4d4d47f002a004c115853521ea))) (q (q (ReplayFast.packedGroup 6 0x98c12e93391689348e5b981d103ce51acb5b845b1a365f2a132c7e30eae1bbc132874090531ec42e1882c84cb1e141888307061a1d5c3f186ef04c6099441487af0f1e1e34416887926a615cca0e482997be0ba45b9822d0fc62f846918b5d109e28044ff8d39180a3d9c609882903ba3e5c7b68ba9230e1b5a7cbc1dd07fa4c4c7bc86d69edb2d14a078f890196040c0868149161d3d9e3f186ef0f1a20b42b98f669a47403c69190348f0b1d5c3f18bdf105e3e5c41a85bd210a08ac3c287b30fc61bbc3ca8f679eda41ca3c2c7570fc620d42de882f0f2e304c2e287ad17861ebc842822b170e1ecc7cb86ef0f0a1d040ee8be1045a4d4c7fa803b02d22dcc4278a0113fe26fc6778c05213e373c5cc80ed1ece06823c2c7e30eae20bc3c28c13106a16f43cb85ad0b8a1eb45e187af17c2421411581dd170e1ecc7cb86ef1fea0a3c5b98169109e280450389ff137e33bc69c8d97180a3624845822d213e373c38087031732126c10089f5093242cc26984f7176e2ea42e98bfb1bd2258c5a28b0f063645f284fc83b17f6219c1b88b45079655b2845c74309a6124424393c31732184406580f7281d421637793189feb023c81c828e9edb1bbc9e88f6d1fe940e6a12843308d93fd60ab93d09f6707ac7d94545832215127d9c65b0a9532be06d8211063a393c6578a269f5f197469f4f9197323d5e3468bb69e3f2e543468bb28fdb1fbc3f6822a9e271b5c36a85c50cc13c262aa86b927d13c062b48f029dc31bbc8e34ea18dbe2c1cb278b049cf32d4c5b48dbf16090a9e15383148b9f2f1c2e78b24891b1234038857d27b539961928b4c9ca70c9440988150b5e3dcca6892c917e138f631c8ce30d621b540de949a9b671ac44414da7a2f247d26aac10319c534562e6938a997f082c00392530682063481c4c97911642ec23a860097ff0e0402487690442325ca0c8daf066212e47784ad5801e2b543c7878d27aa01c49e84ad5801e1edc3dc93d127aa1e5250fc00f05ba54843ca87b727a127f636286c3006d27e601880331f1127c61c38d14922f245c4458161135927a63b48d5493bf174c67249b7a52e4ddc4d2c22b0d6a4de24d1c2110c1a1824065849b237926264878d971c623ecc28a4951901e116a497c989204621cc1e5919d063a5f344978cbf124e30144968c2f01b60cdc4d18b4916be25446df8db310ad254660281270be6268c6df8db310b60e3c3ad80fd12a1268e255860110de20e4729495196f225445be49898cb2408cbcf8127066e0e3c42d49518dbe173446548e196ca457c58e4891926e239c36f973a8e132e745b3920916a1191e7938fae850b18c432382848cf71c5c309458d865e05f4b9884451a3511961ff887288172d245bb8e3515f50e769bb937b007b4a9c07f40158d625022009c015002600f401b9357211651fc89c800f083e3b844f4422ba8fe0054009803d006e4b4c9ab42259e3622c20d6c0412ac900dea3f802d81fe5a948e580150026003c56a8851140200b42e985cd28d2338c4fe402d81fe5a9463f8015002608944db86df035a4dc44b189bf006e5b744a8802d121e30f41158c991a2e1b7c11b8e4d06520c9c9438d4d0b2611d44ef87de8457005400980ff044a26dc36f800f15aa06b49b88963063a43d418d89bf006e5b7487d8cef196a26244a8802d0402081411589fd064a39344d287d9073a397c1e583fb266e219c18987971cca497a1cec01500260c944d2831d21ea0c6c007846507e64c22115c68d21e25ae42fe84a50dfe313c43541ad9a7226fc00a8013044a26dc01b96dd035a43d418e82111cb639ac1a041ad835a03fcb52884d13fe301401b96dd00260054972934f2c2a35944d24225844a0054009822b13f24674aa04225801e2b5400a8013134a08ac4fc80ff2d4a00dcb6e822513fa212c4ff8c0514021734b0a8325269e258c36e8dbb2a821ed463e840b27b508ae07f96a5006e5b7400a8013044a27f442589ff180a28044b08cef196a003c56a85cd13122544016868d21e219ac4328eb3031a0a942b788b10456269411b9019073a5344a25858d0ce108ae00a8013044a27f40078ad501fe5a9401b96dd10962804677866b196a43c40c6868d10ca0a944a889890b9a3acc2b788b713ae22bc4bd88df1166259c5038c3d12c21bdc1cc92cd08ee12c43d394850a85089611280150026269407f96a51096003c56a80372dba26244a8802d239608ac207c9ff180a08dc80c842b085a0c946c48c752cc22a52112c0ff2d4a212c4ff8c05140e30f40078ad5006e5b7400a80131312254401682372a82089400c8f090ba60bec3ec87dd10fe107c66e837710760c9c19496372e8d0bee4ff8c05046e281c61e872f10760dd41b881b30dca1ccc8a58d89121e3a9c0868111245e22248b682c2844b1bac0078037002a004c3d687e5143e1e3c114878d0e3e15642b98225297a10d45ff4047996a427c4b14037802a004c01e908b05f65674250935701fe5a944278037002a004c02389fd1e1251fa115cce328d100de4ff8c05006e39e4115934f260a08fc6c48a011a7233bca3f801500260becace800f15aa2624016909718ea22ec6d389f920aa550201bd08b002a004c01e82fb2b3a12849ab90f50442011c4fe80ff2d4a19ec4fc92c1081e211c42980370e1221ba33dd08b002a) (ReplayFast.packedGroup 6 0x21041ac860c9ff303cc306414f8cae0e1407a814e9fef1dc45284f4d83f21b7c345868f1fea495c7a687049feb59043ce90ee9e9b07e418e95dc9e670c946d54ab586662ad2794c3c7078207142224f1fa0aa2f5278ecf4d10e13bc621e843b04553856362822a9b37193ca31860d21a235ae076808898670194619808899672f345b98b2b2c2a2d72623c5cd21e217f456c80d9019e45c2618c6e520c100de21c8437006d29b62f285e30111009e35980268e7b1bc427b862d0d5e18ae319862b0c591cee38d87190446131c039473781ee183212ec6e913e63f4c12e46c18da24f4c437857b0fa118a6374874f04d10a5e15b822684d30ed4612408b8ea2022a12ed4711ad5050e42292f8822f045c3ad8f0c822f00eca24857707e60f2c03080391abe1b0491e8797022e585c0a14145a61e293a0a1c797028a097414b826910ce573c50b85c9131e2274300884b02850a5e5ee8bc12a3229b44258839186109763cb8145019609a45ee8b851782212c50089bf04b909a63cb814510ce285c4e0889d10962efc5c1825da13a08047f6411787e651242b083cb00720cdc1258117003e051412e884b1402281c4df8cef12823af44338aeb15562f645c28bc1176a54645ad8dcf213a1734a94883b0dc21b8caee829705360e8c1d48815103a057c0b082d10b5e2fca12ecbdd1766173478f4117879600e408b81450b9a2ecc7cf8bb4822f045c5368f9f172905165ca8f9f172d00ee12e80e7011200ec12e8491028a0d54611426783964d1a0a2c03b09ea123c24884f704ba357c360923d007201841bd82670fea1fe439b873d045609ec0a28cb322223d74778426786f600ec12e86ef04ce1d04134835e822f045c5364269891e13d43778d5f06f60cbc3ca8a6f1ff23e6439d83052cb5099e01d848f048643241978ff8822f3c7c4258ccd140232d48788c468077097407380610072357c360923d2f461bbc1bd82670fee09843a4803b0aa6045c1af426784ba039c06580610072357c360923d2f461bbc1bd86290e7e1d243ad824304d200ec133822b29de29d421c86451eba366c5364c479e662eaa536cbdd172e5464666462984ba018401c8d5f0d8248f4bd187970f021fd43fc822b0dde0dec314835f108a045cac2462981ce00e4377820106aa02244238e150b9218a47868c468c5308043ad8c46883310cc1e0426d8fee09ae3fc822a84bb07ac1bd8d5f0d823ca42bb8367040248f49fd806100725e8c377879714da0c14136825d04d61d043a28a710292054c3fa822b083218a48e48f5d188f366c6234a6d86f629b478e42618e7e09843a44f1f97ae2efc78f8ef917053f363468b9a9e3b0dec23380391e3a0d827ccd3d505ba3d2e219822a988f2f745c28bc1172e212c623909c9e3b0224377832f2c2e045c9ea94910f2a3d7439b87f51e1a3bc65f08d9b97be2edc5cc817b14591b06037806d080e03c4a6787d684cf090c13386c1045535ae42294910c652a762f785ed01111ce60e68f1c81171ba4a0240619abe0184046857d011603bc2f286108117022c030808d0afa32e42bb837b01121bc42f189ef1fea03d41ae804d0e721d5c7e6473998461f32392c75b18ed106e4258a0119de219c5f0408b80c20dec1b080ef08360226044808a883701842f186f1108d0de647581d8811b0dec804944927dd01861bd88430662018477887251abe023425f857d246e3ca407a8355153902366af80610e4a0cc44218ef1108a0dec65c87cd062202342bb89ef0c2203d41aa97d0811b357c030872519721f3418892370662210c778884506f65124794807301ea493c02689ef08363e62030c08d1abe1d743a8857d09961d5c3e693110106018439c80f5009a575a046c75d06622114421837900e215dc30880f506aa01346af873b022e5614045c08d011608aa39dc7510eae1f341bd873b0e6e09d4182931286f31d443ae875706620cbc1bd944906f21f347a687d125823ca418580f5009a575c39d8739022e35ac6cd8f4b0ab9366e7fd84689ad72114421800f0aba3fdc43e4379a8921d6c3ae833106f6018407b80f500e6013418595d7045a090c39d803b022e154c1159297108a182431c8378883711c40df841a86f30c6c0f18467083e2f7c42589ff180a2ea4587810d06f11c960308355108a03dc60180f501de1bbc1bd8ef1153a1c94039830b04fe013427589ef0f021cfa54ec57d096e01cc0268d9a8e4b1bbc905884500e215dc989849913de1cf4026827a80c31bbc54e8d6b24160184a0387249feb501c9984d6b8bca178c778472586f64fecabb93310fae1f8c9894061953a0dec37787b5180601843dd8d6b06ce1c94422833125824bb430884b7090e4f343a287f704ba4d840ed81a11f2f07142334a9da0463e5c3a8875706f64fec37787d7153a15f43fb861104563f4c2f180889f2f1d443ae875706f64fec37780930ff2090c7cb87d70afa18442f185df26c53e5e37787bb1ad621143a491930c212a763a8875706f64fec37787d70afa18442f285e315393db64328be09ecf1f8c37787b1106215cc3c64d2395822e623c2d0f117311d0e3468b98860f2e64132c68d1d29098e3ab87e317be1e141748311061a0c1c5b9882900e6099411584450b7a20b43cb87af17c24fe45ae884f1402282c67788a31a461b5c2d2874317f6)) (q (ReplayFast.packedGroup 6 0x195c198884526890cc632b917d043a022424584bb1ff201ca0a7c6570bca4d12092c0f5070a195c0278a3f1ce2053c0de91811cae04949378331098e48e47088362a303053c1c286571ce206f42a394a10249020e8a4808325f61e32831c31d0dbe418a295c52b176139de11b9180895312a41c5865f10b514ae0078bda89533dac9938b6d0cbe4f345e38b2517b6003c5d893d1083e42d45de86df09521a345c9852b1eee2cfc5d183e30ba64f3a254cb25279a2f1c85a8bbd264e2db49e884270852107c5ed800f176212a411b8e77167e0e14197926717264ccc33583cb2f420d7a999cae31546285c4e68df31a9a164c999453f8a7e4b329e8d327164a4f345e3823716da197c6c28b3f07c64c1449a8d391cda084484c8bbca4cf0e14197926701ea2a12605c6710cda060c23b8c0a89534f3432f8d8510ae1d94254532797b24f349e88f6b216a4c9c25453d18cbe34627ebc65d1fad4f369e68bdaa79f0c7410888cb2fa542be18e8211215d4f36b278bcea73710d42354e7787c60c7473b41198232517a9bcc1cd1ebd43868708706a4bf210c92f537189ee3f8a9b7c19f056a0d74209536591023514ad39363887a08aa9abcf6b2ad54d3e5e7934d90ae41543bb5327a33a2f3a98fcbfd07c64dbc50b531783c61acc36a531197622c2459f928916ad4be697c93098b3a1b42983d2f9218f06fc36a43b18d1a0ec2610d0c70d1e308446b52f98daa472c0f651f38dbe47ca979cb0115f647cc58152e190ae4b8442d4c498d8631228f0cb6115f22cbc8f08b649abb0f8c6ae52ed8ff61ff411552e5a90e1b5296fc767199d497e19894912309465e27f864f232e216a6fdc69d1b1d33b618f88e889ff1f1c27f4c6ba1362cd230bd18b045513fe6fd925f264650d4676861718d61d4c3b687bf09fe4e3434e887d1b1e1f6478c88cb254e249c6729316a4bf185c635876b0ea6497a969c4211e11497e3b687bf264650d49404dfba86a185c63587530eda1efc99192aa8c2f497c30b8f5d19da24ca62ecbab0b9a2e32524cb1d0b9a2c6230bd3230b92497c635876b0eda013c3a987bf0f8e37ec32b8c5d25a649bc2e984ff17562c7459b8bad0c2e292262ec6571cae216c27f869d18ba04ec3064dfb98d61dac3a987bf0eda4c8c3e3925f259237ec969cb63173a2ddc58d8b9f169a585490a943516694b2641e88390ba62de458e8b0121362eb2960cba90ba62eda956cf1912c513fe3df84ff19da2f0c635875309fe33b45e692ad18d61db43a984ff19da4c8c65952ada55a246c59e52ad98d61dac27f8ced170e31ac3b6921512362c8a90ac939187a243c49a89bf0dbe08dc6fc82112302142464c44ffa4be31ac3b587530eda1efc991938d09fe2dec5bb8b7916fa597c2e986df242913fe9918c6b0ea61db43df84ff163e2d445ce8b6717721374956923a89ff4c8c63587530eda13fc5a68b3516c62c6cb118b9e89ff4c8c9c68c6b0ea6497c3b687bf09fe2eb498b85d3124e232c956c91b1e3113fe3df8c6b0eda497c99192ad09ba1b7c6fc8b1d1622174c27f52ad939634e495685d3166e23845a752ad93a223d46e652ab968a2f0c5ae8b73165629745e652a7973a2d3459a8b63163629745cf528196f62cc45a48b1716be29745be526d971a2d2c58c8b8f166629745b0525f98d61d4cb9380fc945321cc514860c9e532e7438485d3175531ae42b885918d621bc6988873081a50d4794524f81920222635c86f1a6221cc206932318d648443d788572d2a50d41e586430c9e497c9278926a4bf4e346cf524fa71a57026cfcb3d160e37145c84c6b90de34c4439819d1b3e31ac43e4d9fa1a2367c7975225aa062d2a90dc87f039a21f290cc43908d948265a98b491b862d2a902cb5d063e2d12499c933173122469c6892b11224c5a16ac2e305aa20ba8e5c06f2735471e3b09796a37b0c2421b846ea30f07ac32d86da83f31b9c4b181f90e6146169f0873ea2f30e04b565171824e075a8b6c15907493c762088f1c9b6336c459e516789ee56328afc4bd0e3d38363b38e0c9d371ba474d515d86620222075c0eb0111434635a90d0a28f1e7c81e50f58bd6028a294c76728323f5c38e8529009943be235847105ae0c52868c6b704550cce1998088a19b555c47450cb8ca643622d1d2f50b461e3a071c135026e02ac07150c994e21d14aa690588fcf1f9c3f4822aa167055c888509f8bd627ca2a2c84f140234e465a80db0f3a427c6668503107a151284fc0db24a61bfc74c83490322495a845c7db2db6204a842c6df0dc60902112c957142e4ebc57082248947222c25188b09f8b0cbc1e34f298cba0e3a784c325242a406220cc78f0b461e4a0e2c7f71f89065e1978197038a1bbc142c5eb108d065e20c832f01260a34b9883c105ca47740cb836506c216344238285044e0a5c379863d00e2405c09085588b1b21042f485e7088b1e3c3ca85770ab10a16049832f108e18cc11382970de6500c0388559202d065e1979731051a0f048ee843b011e02ec0cb80fb0b1a1a9c62e41c588320cbc0e296bd06ca17ac42386f3011202e405d83c3088a08ac0e682850e711116048937b088907161e083c71e5207149bd822a88330cbc7ec83f306fe5af41b083c108320f1c218822b0176065c784817c8bd717ac2f48088a0c3345c6a490949ff7) (q (ReplayFast.packedGroup 6 0x48f40f2838b08d6067c8e449a590b226944fac7650ca6131486591370bbe012c91849a590b248f43db87ad1337193c436c1e9231921663da80c9005a004c3dc87ad0f2e0ec44fa8d9a87632f6c1d88be1155e299c5778bcd168a2edc5958b7312662e64346831d27ae10a40158427271603543ed907887632f845a28bb716562dcc1d88b988e274464436469b93fa5d0407f467ba6ee21f444087fb087203fa2f7c1d108b5151e6e68b7889c757ec30f8dcd021a2bea016c013247a1edc3d689b7005a3a243278c7b071e079c198402da47a1edc3d6802d03ce197485a8330805b004c227938d0a66107c4db80c9247a05fc3db87b50f5a1e5c96d86430e261b2c0ee887d0ffa10fa009c0c90f7248f43db87b50f5a1e5c3758013005a211418d832f09c626dc6c285330d36107c6cd84150cf6077421f87fd10fa1a7436590990a52102c2a385ee8cf7191c0bf84150e26215c3b285c7239614a434e867a8e2f14ec5d1467b881619ec2a3c547142d1c4e20a86470cb2171c294867b142e28644c7893713363af4af68e792ece597c8b7961109ba3734310869d144a06d443e87d929d919ee6ea85efaa56102c4328abd08362bdc589834b1699151e49b899b2bda373473c453b974e2e7c8998b4c805b004c016844f8a6610f421d89a4805b004c91e87b70f5a00b43b28713266a2154198819d03360d92016ca5110b20dfc6c286eb0026211cbc580c90f7248f43db87b50f5a1e5c66788570c8e193c2e384950a664f54227879508361ff443d86d703ba00b2299c88110fe1ff4868444f86fe211c2e4841f27aa14a4a9587950fb2113a294cb6916c62be458a937316bd113e294853316a62c4c5a6844f169114ce1e9886b142e24dc6df95ec8a532bdc584946f15e512ee7e98feb0111004e29486eb09760cbcbc587b72f26012c99b833701921ee491e87b50f2e43d42998f5d0a8e107ca838d1b051a4d7c0b4801328fa1c5c389963d0cb216e429d454797c22f345cc8bb716562c3c5d4810d046e1a341bb913510c914ce07b864f0cf651f2294c6eb09760cbcbc587b7266e48f43d6837f1fb23f2c0b744bb8f6a1eb437584bb2c5e138e1c182211fae14a225dc7b728920dfc3dc923d0f5a31dc3b3871306ce066c877441ba9b22e3a0b7c471097611aa0abcb5d17322c3c5a280db245103b690585468193003c0918bdf02ae1ed491e80c90a66003c3cb808902de03b466b91910d963ab41e5841a877736648bf41578776003c5cc8ba90f2e1eb43da923d02fe003c064812302ae17bc5ed866317be172c4278a01140e27fc65a8cef1d7a36246878b5d17c256b45e68f1b22aa551445889b11306138c51286a3036a1884b4e8a7489c7448455c84e314eb1caca1345ef801e1eb42f78bda947f05bc04445ef8bde055c0078bcc8bdf003c5cc87970f6a198c00780c9024617ba388c0eb06c117be5ae8be1155e2f7cad68a67109a0c945008a070bde33bc61e842d0856551445d87db240e19e62c287328bdf0dc449e8a0b2a3517b6afb8f9e877748f43db87ad0bce1a9ca788683032a4f2a0abc7b9019248f437583bb0bc2456ca788533011205bc0768687258648fc0ab8711236514ce2f08557097e5b821ddc1230f72032491e86eb0bde02242f680650aae595c34e86a72b9e1a1c27487f902aa06641dd8a750e221d1a1ddc0c90dd6155c630800f0f6a1eb4269867917be0eec3cb871310960d9c646837d0a6617946498b968cf30324375855718c2003c3da8bdf271a0a0486f884e8bdf17bc91e816f0d06048c00787b50f2e2f7c00786a70d3a05bc4268a0119de2f8443383cb191a079c7db45f5972e17962e58ec282471ee491e86eb0246005c2f7816f0d0653c46cd86a70d5a03f43a691032365048e3dc86eb011217b403285572cae366c07e874d07763182064c7b9019204842f08d9a819330cc34e923d02e2003c35386ad0d5208ac14685e50cf2155c19994e517be2ea404480c90206048c7178b990ca246422f2d5370d0d0cd625c83348a8f08ac3fb8cea8a4320e443285f50e0112ee16b94568953281c4ff82fb187a30146c494011bf2044c41c883b2bde364c7d488be8887134c25d8498829f01846ab40198cba00649e684a9234a4d3a00cc857279a006407e8bb117262f6434685cd09522e045e3812715c62a8c52d8443174614840a7883b09ba17344cc89cb28221882290c019172612a45c0844317464f345e384dd17b603f45d88bd90d1a17345718aa314b636ac5de8767164a361495a8b3f16da0f8c85880dd0a4224d44e58b25178e08dc9828e670e6514861f185cd196a34e44b18c3115b2401437392a488872f6c35885eb0885053e65a8e210bfd006632b885713f62f6c25493cd0eee053c25f84c70cae216c2548331028218342f2801886631b5436d86b50b8d053e1988bd9029e408c5e7414f86622f649df865709524f3429089351a72053a290d76728364d520a7c33117b2053c59f93bf164a0c7432b85470c1e032c1a183450a4208445ab941b1779151e2a38a3e8663151c32b833101963842198c6570c26053c59f93bf164a4f345e3823709520c7432b8bdb2076216c5b6813b07c60d0c4968927187a3014982841f10fe1f6439984d329e62f9c5d1414f8cae03d40a783311c23183c51fc5e300310cc62548125029e) (ReplayFast.packedGroup 6 0x5152482c9050481128e85e87030e02082c2514cd7a47a1cea656d19f2cfd324e0e59478989f1944306934b01d116662e385990d5e3ada610d6c52ae1302e00f8c0a9823044c83b4be7863e56aa56ac05d1fe92ad627f934c8e2f112438b4aa581b23082001c0031f91287e41d95ee89c7185427149fd8dbe422a4e4c01f189d26e60078d3c93531b7c4e4486d94da366a39ec5e12dc111068ae84408c37003cb1a45638bd21cf20bec7f51c8d03be007902a811303bc044416d82da02220b3c167011105ce0b9808881cb039404440e981d20222073c0e7011105e60bc8088817b02f404440c7818e022205fc0bf011102ee05d8088815302a40444017802e05f211ccb21160a2df45e38d8316d1047ea6e8b64807f1ed40098bdd0c362dc45e5803f1352047c0648bb5172e17343d6861517b22bac55587971096281c75e89fd0d1621b452c8eb31e0620744098b8509362ca417787d917c21f6c3b48a810d62158c5528239034622644dc86a484731bac11c85eb143e18b2552c5b909da14c22b1c84b0b9a1a2c75985631cfe2802540ca8117c127f63da87ad17b2004c5ee8bcb13522e5c30d884b140e3af401f811f0f2e2f84552881513fa107c540c6b11f0927f63da87ad17b22f2c5038ebd0f2e186c40a87db0fba282c45189ff180a48f45b88aeb1556298c0bf845908a627f45a183df1502378a4fec03f0f6a186c0648bb513522e5c2e686eb21ea27f45e54aa58f6a2f745f08aa50f6a212c4ff8c0501922ed42e686b11f0a107c55a84d30e5618d40818376956b1ed47c2841f13fa27fc6028a07187a280475286eb0e4e258c18e90f516852a963da87ad17b22bac5558a63247a05fc5b886f70f2e2f740648bb505ea22cc56a884b140e3af440985ad00be261c5f08a0b1146282469585cd0b661ac455a8885083e1b4c0e881e7154a2c3256ac84b140e3af44098967140225842e685af144a160c2c28ca70dce1b9433b84b1111e02b4666411f8f6a2f8432087b50f5a2f645ee8b971096281c75e8b7101922ed45758aab14c648f40bf8797170a296455a86b1023d2ad63ec87fd0ff6204c40a822b0b5e068c052411f8f6a2f740648bb50f5a2f645c28a591096282c4518a091a56281c75e85cd16e22bac5558a63247a05fc3cb8885083e1914586811f240e20542d782f5014a074c552c455154a2d0c06d8e372bc92a965318aeb116227fc6028a071d7a2aac3cb83371ca60fc252cc5cd0d16129c759411f8f6a1bac4fe8c3708762ad408f9013011127f64ff8c05140e30f45b88b5b262a381c39587272e8d26a601f8639007e177c91e87b70f5a182426289a5a47e066c97248f38dd62b5230dc7b50c3600fa436c5cd0d16159c759461b97c23ddc9bd8aa4807f1ed45d3801317ba00fc58680c9176a174c3d68bd917962bac531923d0f2e445c5008a0713fe32d475e8c0517c2362463a8e25021a265434e86a10c422e1430d8b7110da1f643ee8883083e26a2436c1e9140e3af43cb96a91025186e586810d15d62aac531817f081e31445cb872b29d9103e53694b6807f1ed45d380c9176a2f2c0098bdd0f5a48f43db8797007e186c207865b17b2212c5d38bcb170a13742e98aeb1556298c50389ff187a36246088946881f040c22481e717b22bac5558a6310da3ecc59488f3029a0df44288b4313fe044c11b831d05f630141b8840f1af923ce5ec8851140e3af45f091870b5a16e440e803705d24baa455c4a910a1186e3da8ba717ba186c328865b172e50fc5c2461ba47a079c3da8ba717ba03245da861b11562e5c42589ff1b12424434e86d4915703cc6c3461b974e174c5ee8995170900fe0f38ba70ba62f2c0bf87970c3603cc3288613098a2e1426e803f0206265201fc0f30ca2184c24d95cd007e32b230dcb7117b22e9c5e5884b13fe362463a8c05140e30f475e8a01196a2e5c2e98aeb1556298c38994ed0fba22fc45588f30c36513c3958c508c37362463a85d30c363742479cbcb109627fc6c48c05140e243c5cb8127174e2bac53190911572570c30e8103008a196c26990f91c622ca402491cf0296126ca8447138d425542009c0c90f6a1e5c3758013005a26944fe88d917c21d9c4798f0d168a2964100871d09362edc5cc8b730d1a1c4a52ccbb717322dcc3468d5c91e723ccadc8b4517322edc5d48b0f16e60c741d348f397323d745e68bb717521a3452c48d98f2e1eb43da923d02fe0324009802d134a27f47ae87670f6e215c4db8533089e196432e841f1e4e4e348f085c714ea57dc4338a171422286c4c788d9125624dc473893f1146227c91293a3074a0e8cb6f845508a64c440fe81a505de0bd4141891d11e622dc0eb8ad91b8a2cc253acb43172e2e9c93f8b0c94b32d145c38b0f1a3e137477d49fda5be00b24fac3331af12696016899b8ece324242cc0191611079606590f0805b1ed4064802d00261e5c42c81e513362f844fa89a49337079442c802d0f6a0324009923d0f6e1eb43cb899b17c226965e68b45176e2cac5cc868d063a219489a8c2a83cb29d40f28e49134a107c42c802d002648f43da879703d227f43dc87b70f5a1baca12846d20b20c5452c82d32ab21e5253ac1e51c92269442c802d00261ee491e87b70f6a1eb43cb89fd284a07a4877885510d927f60ab8be083cb3924027841f10b2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ce35b90b4888f111c7ef87970bf1111e2238fdf21f22f543f5906e890317342558a2c888f3f7c223904d17a9111e20f8fdf0eae2c8c87c884d13fe3014500894116aa0c94223901904662f545dd87a5083e43ac0078439175e08ac2c097b907ba45b2223cbbb0f4a295c5aa841f21d6068c223800f175e21340af807d064a28044ff894112c230141d283ab20320dcc43183dd03ee043c0da86730ce2120453550f9a1f210dc5ea50f997aa3f7c18487ef0f2e003ca39904d2ace2ebc6d986cd0b862e8423685d3079651244288b3d271a28044b18d3926162eea876c10d21d943ae3d18bbaa1bf16942cf8680a1b319ac5c850cb8d1a173475984ab17753ef635e86b9045520264178fbd101142c63588eb68bf31fb42fc90b0a16b10e4a3950b18fda08ac84cc309105d422e2f58632823317ac319862d02360464134507997761e94bdc50778cb6485a837d0d1110541363f58e908387553c0e18016a09318e427c862ca057078c90c5013a7523fd6ab390d0861b0c349d24fd9915e124c10987069faf01742b88569094641ecb7c4fd3895620e46518dcf0422084c105906b114e22bc2b8856b0c0a146406d80429f97212c6788adc9f4b0c741f58fa519e53f263ab933e9f6f19443094f6b8dbe26fc67789631a2e3c3619c88669df707ac4f84edb87c619aa744c6fd2521391e6cb910498f7193c69f4a2394da43624fdc42903a611624d4c16f06cd266e3278d3b0bbe4ca439b91f5131315e42cc472980821ba44878989209a360a362c107019e1136300932502650e761ce8b552c9e2d721d3c729169d0e763628e49073a36144cd839d13f619745a386c516aa11345ab875f074e2d72226cb2d13362d1c5898b53046e0bdc5ae8533156a107c5ad95f714450e765a9899b168e2d241ce8b4b01fa2d3c2e686c5146e2afc53f8af7009a1134321916316ae26a4bd38b13008208dc718890b196a33bc5aa905516b61a3433583e5188e1b9c193896293534b6c362444d93362d1c57b8b49073a2d2c0268b5301fa2d3c2e686c5169a55e426e834b0c422c4c4cc89a12f4e34e446e893d165a540c71d80db089a491a4cdcb49073a2d2c07e8b4f0b9a1b145a9899b16ae13fc3af8b5b0d1a333c7868b4d2af213743108999196a385c24d8e4693374ad45a98b4913362d3426e8449073a2d2c07e8b4f0b9a1b1457b804d1bd226a44cc876707125e9c69c9273165a08044c949a996922bdc5898041169a137455f8a7f046e55e4a008de9299623544ce90eb1afa43fa4cdcb5316920e745a586c51a66190c67c8f63165a17ac5898af701b64e34020823719ee37d4100810316aa53343198631005a470438f439d93362c4c4d48b47073a2d4c362864f18f62d240928af706962d345aa86ab8dd61aaa4d4d437073b2d744cd8b1316a626a411b86c5073a40ec5aa8b57168e0bdc596905516b657dc511841f0a650e763628c7b1692266c5898b2d16a62bdc7228b4d0c7a0e7496d49a993362c4c3628b530ebe50e442b906713522d2432b8b4d165a391457b49a98d8a1d7c5a9899b1626419c63d8b4d1692049457b834b18ee2d1a4d1c6572091266e4cd86c4904b193c42f47718dda0222362c7710d8a470c3628b5d0ee24b445a489fb15ee2d4c0078b4f169a55e42e984dd0c4226744d08c3d127a20943ec887f083e30b4744838327191dc65ae86c516a62c4c32789a3232e2d6c4d48b471a762cb49c4839d0ee126a64d18af716ba2c4c3628b531d862d344d4943906962d22761c6b119c64daca1d49a996a62c4c11b844916a21b145ae89a3232e2d6c3278857146e2d5c3bb938316aa14149c289a90a661f6c20f9535126a24e46778ebd0e15268e362864f16a62d4458986df20763614596938d270e3b0c5ad84ff134655ac2e48eda9d8757dc9e78cb10b9246fa1cec39d16a9349e24d8af08ee32d3457b8e45246a2d22362cb5d0d8a3bec5ad87710cb234ec8188d2727111dc65a380fd169e2d2c77d8b5b0d1a1b145a98b510dbe2afc53f865910ae48d43b88b57270654947618b13138a2d5417b8a1714362cb425684a50a66270449b88a31b0a107c631938503124c0419492829df72d2c07e8b4f16a62d442e686c51db71b7c32c8b5510ae21cc3b883cb16264f3c9e98b2c8d8b03f45a78b4b16a21b1477d8b5b1db62bdc4378b5525ba24bc5964efb969617345a893830d1a482276dd56b0d8b2d4407e8b4f169613fc5ad868d169212ac2e68b531b8617f43cb898b16aa36244ae8d8f0fca1a7443f866d2e8614f4aaa86c48e53003c5ae459b90761ca41ba40918b8e02442cd95c89d870cdc5ab8b5b07c62ff498f8a17162624ac7618f6b25a24892761cb530dee2d6c9c18b5717fa285c4e0937d093628dc55f8b491db62d2c327956b15ee2bc49f68b4c9abb082c6ae91ea9d5b171473f4ea5a7524ff273fc76f1e5d399e91f887310de067c6014e47aea62d5271bc5cd0ce219b4ac9816300fa150a362c6c30d8a4f62710c6390da93846359811b2579375634b8dd181b237226cdc79d07be084c8fc4d99996a38848784d5d907220f48374d3da1a222021d3cccf169a13fc5ad800f169e215c91a864f0cba2d245a58af7074e3cdc1708b1306962d4a1d3cb2d271a0e9a675ced30eae1fac67a864724361ac486893791a823cbc37887470b8a) (ReplayFast.packedGroup 6 0x462242fcf311a7920de7ff8d3c904b593c59e458f967e10dc77e8b2e87df4d941f790d085ff32b47424271937e1c0424d932883bb07745e88fdf05fe2dfc093876b088e1e5c833876b0b8a196441b885f04e24042186c1dd17a23f7c17f923516fd077601e8b6b1f5e111c78c8a5721d63f7c4058bd5001e2ebc4d181dd164621445008a0719de25844878c3d2d8a20941868b910d1a17343358d051d6637244b182a5115e237c4ed92cd08ee27240f9914b250e163c3ef430d861a21444ff8d8913462f540078baf05fe2dfc7d790eb1fbe171432686d1291e43445d082bd18ea41e4614c5d30d42042c30f430d934620942238f191f5e21445038c3d2d8a28045ea800f175e0bfc5bf8a571fbe202c5838be5172219541864be58d1a3662412d0eb00ea01dc03c9078861b2f547ef82ff16fe17143cb86d121a21fcca41887e83bb3f7c17f8b7f0ede2f540078baf007a2dac2238f190f2e1714797882d21a21fc498e822b17221a342e68e95167a07743208ba1109e3724a0a8a0101960c6c67788691dea0f2c21e83c11faa0d920eecbd51fbe0bfc5bf876f0b8a3cbc8688797105a1fc4115830d007a1b640ee81e1104a01ca4d1cbd5001e2ebc01e8b6b0c970f9c3498cf28c7b1abc9dd42ff97aa18f422382ff17a23ebc78c864b17421a6e42584dd140e27fc61e8d892e8e3a7a325cfdf088e0bfc5e8803d16d63ebc78c90eb0d62214c5038c3d1eee21f400a8c49083e1f6411580a70e5a1cbc0d184db047e41e231ec64b0c7a2f540078baf0b9a18e45c846538e620b3c396464b9742174cabd463d8c2a2f540078baf0b9a2e4471e946485ff141401e8fdf05fe2e843298baf0c961a6c4d185cd172218f497049a3967a00f45b583e3160e111c78c8a6b13462e4234dc2ff1742190c7ef949d0d35268e2ef84471e464ca442e90a727e24e5a34dc9a31646111c01e8b6b05fe2e847d78f191fbe2f5434d839d2476134c85849f1a506095a34dcf3118921a6a4d1c64b160e2c8c020803d16d63ebc3298baf14ae43ac5c885cd0d1a2a944d18bba932326444dd49a38f4a12ac6d58a9f15be22bc4c8c5fd064e0ca44c888891b2e1472325c2ff1742192c4d18d191679268e5dd82ff1742268c24d84ab26522e424d1c03d16d60f8c2238bbb05fe2e8478c8fdf196208448928b22904b01bc32bc5c323e9194e3cb82ff1742111c07e9663199d0bfeabd8faf09ba00f45b584471e32174c17f8b231bf20d2c4e58b0712c60c746c28b3c85ff174c7d784dd088e3c647ef9695160e37a44cc8f37205e2cf201ecfaf104a2dfc1748bd1007a0bfc31e8ba109ba195c0268b070ca62cf44f88fdf1c8a3e34591822d19a10bfe4128b7f0ca62cf41748bd1007a3f7c7d784471e32295c875879720ae2c8c11b831d13462e848338f63160e2bc402082ff214e2ebc0818f8919be24d41088d3912c630c454b8ad71f4e176c86a49a385d22f4401e8fdf20ae2c8c4128b7f0ca62cf47d78e4520762c1a412c2e917a200f4a1c8fde8ca700f41748bd11fbe0dfc4128b7f0ca64b52412c2e917a200f41bf89a3133a30f44128fdf05d22f4401e8faf183a2e8426e84471e321db4b3249a385d22f4401e8c1d174227c47d787971b9a30a42e98b07175e268c32b82ff17c930a67d782e917a200f460e8ba109ba27c48034c1d8c7a34ea01ec2e917a200f41bf8b91088e03f45d7868d13e23ebc7ef8bbb1a6641b45d08c1d16fd00f61748bd117aa2cf45c8844701fa2ebc2e6868d13e23f7c7d78f19007a2e84614831d160e3904b8d94f493e32f544f88d0305d2349c5e84d039fbe0ba45e8869d24c6003c5d784471e322e4434685cd17764e4c5bf84ab0bfa263c50b866b079649141bf8d5a93e3003c5d782e917a23f7c223903b2e362eec5c88b7f0d1a340a4c6c6c31c290ba67ef879705d226342e28ff517a926361748b7f109627fc6c48bd50d3a3ebc00786b1175e3b145d042e99fbe3ebc2238f190f2e2f54007975f175e26345bf884b1402281c6778c3d05d23434115803703c640ac44183cb0fb219ac6bd8b911c422e82174cfaf131a27c45838b7f1096281c4878fdf05d20c4459180412d9926365ea800f175e27c45838fdf08923ebc2238f1914ae43ac3cb85c520262c8c4268a01140e33bc48790cb05d20c3c98e8b910cd61a342e6898d1b96258c11b832504b20264a0b50cbaebe3434689822aa0270c44809498d9fbe4c745c8817f00e637542e58ba10c822632809c5c527493eae3498faa9f5f111c5e249f1a0262e44b9281eb1fbe2124223879717aa4344184843713e23eba809cfdf0f2e034c86585c50cb6404c5ea50cb96fe432c5d74fafaace1fcc2e28779105d349e7ef864f20ae2c8c2238bbb178a08dc5839439286e2dfc59e80411c8a08445d08d271e29340e255971b07161734b4a804f2392032c3018991185e3614a80403dad6a312401e4a6b863a340cbe644479fbe55245ea8fdf088e2f443a9800f175e31ec1708ccf216a2e4459e938d17420e7434683d91f5e4662223cfdf088e2dac5ea87eb216a2d5421084471fbe2f543f58d291fbe2dac0078baf14d642d45aa8a5721d65b7c70e88b111da213450089ff19de301477a88630d1a381c22a8b9102065bc40868ce3174142d6798904da1a221f2535c0a7109d111e2238fdf17aa)) (q (ReplayFast.packedGroup 6 0xd2c5ce86b11b1e2eea12bc88100ce43441038bc10a660c3442d83831a7621fc41b94950fb22ee478c8bbd082e549c8f2420780ce361469d800f232e119462e82571eee081c44042579b0a465c0078c5d08ca019c69d814305ca005443e82078d3a1c220a1c46500ce34ec323886f09fe3614868887d260e1b0488187bd1005019e00786430c9e197432c84150606107c4e4839d00ce593c103956304ae097c5bd8db516062c7c0208325021a0dcc9a8893b0dba34ac47a81351bd238940e884d30d3a461429488550285097e321864f0606107c4e4839d00ce593c10395631722196412f8ba1064a04345bf8b23095647146164529908a457492686d68287211c5428143017e516c99d425780ce081c17089c906061964713874d0dd20dfc29442079392019cb278303083e190c3278415040e1b7412f938d26a22e82103c20700ce593c321864f0cb2197412b855b2c95095e4e480672c9e0c0c321864f0cba097c5d0885504ae0e7212fc0672c9e19745834257a71a107c20a810d185a24d449d8b3d1a7223d471286210d3a134c6a28c2508722dac1e68d9e840f019cb2789c90606107c321864f0cb21974713874d0dd2235c4cc8f27071e081c12b8d0314e9081e374874d0fd6081c823825f2a9a36ba4ccc6e90e9a10dc67d8d5a91af019c374874d13920c0c32c84ff0f9614a67938f5f26f206fc36b82579b82171a033c9c9073a190c32784150cb21974007806716ee2e6c5c48aff173e095c59a928901b62e9c1a38db510de00fc5d043478dbe12ac6608cec84af190c03389c91cca2e7c32e8aff0c9e2e240078b9b0cb22ddc181841f082a095c5d3852d10de36d43cb91f284af39941ce8b9f151e291c567868d1b5636d47068b1b008208dc97f8f09126a24e43738cb5121e311c12b829b04b1019e4e4839d0606107c321864f082a196432e800f1b32019c46b89351332138c34e8347064a29cc7068cf92b2239e49d18529113e349c5598b010d3e1a34a7086e5093a26ea539c41514e62c5c5798e9d164129ce1ce832526010d1e4e4830309fe21f43e5864720aa4dd2123c68d1a09019e0338bc50c9e190c4e4839d064a105403389630dba366418186590cba23644db95211cf22da486889371b1e255c5e3824716424154906952a848f236432e8b050c9e2e3c69c8cb5139238343b39055048e0d1c59d40679b3227241ce8303083e190c32784150cb219740078a7311b21bac03389b72a422bec5af852921a224dc6c7895717022f9c70690551a4e2e125f3cb17241a41545c24a73864a334458389a1021a24f41b9406789ba27241ce8325196a36643218303083e193c20a86590cba003c46c86eb136e548403390d11a1e363c5398cdf22de18846f49531156630c463a8c1113a624f4a704a738606366437588d92a4243446c78cb50c86193c26e8415139219744db80671a1e0e741928d39083e1964007899d1342365c61e893d0a522acc5398b0110b22be4618961522ee07e45798e0d20aa564457a814717cd14a66df8e3b0a5238345974d998c8627241ce864f082a196432e8d9916f62ee458184dd064a37a44cc89a1255a24f46df89b716cd366632189c9073a0c0c20f864f082a196432e800f1b322df45c78b05095604341928dd31c1f24d41b94dd3971e32d495694bb1a0e106c9e98b3a9b33190c327841513920e7436f832512c627241ce86430c9e197432c84151b320c94271869d0606107c49a89cb1ba630b457d4dd39c1e3ac26ccc6df133227241ce86430c9e105481449d1978e337c36f83252f11272622783ef0c86193c20a86590cba27244e888f5174233445e24cdfabf22e8a4e4c643089e2e8432c83ef0c860c0c21d90d110fa113c327865d082a107c3ec89c9178a33444d08d7b127a20ecab449c98cb2113c5bf49a389c62e82181c6430c9e196432e800f0a66268c18183ef10fe217c44087d92a161a7486882df1722102c19783c90782066400b80c7108e1b74767440b91021a745c8840b167a2f4c58388730796384a205c41509c6266465a8b91001e2cf458395531ba50c0e4d185330c86193c32c865d13920c0c66f8837073a10540078baf08162cec5c792891609340e1ce800f1a05356e12290c89a4f2de45988b7525122bea681cbaf17222c1c9448b3c99bf337c18189c9134614cc32786590cba003c6818999196a26745e28baf16fe2e4458395630d1a2c8c70b84ab1776389c3a6837f0e522daa681ccdf0606268c29986430c9e105432c865d001e340c65a8bc5175e2dfc5c88b072ac61a346f48e1709a612ac5dd874d2b79340e32e8533160e24d4327865d0c8610544d18cdf1392202c1ce8533178a558c8058dbf0d3a2dac441837f10021ffc11581e308d611bc202831499bf0c0c4e4839d134614cc321864f082a196432e800f0817102c668cb7f1d3a2c1a623c68d188d102e4ce8c3d133233bc65a8a9f15be295c5d78b7f17222c1c34684dd03f2311c1ed87a110d50c0e2998bd31346334429986430c9e105432c865d001e21fc44087d90d3a21cc43783cb0f2e2e44181852d1abe3ca45b593910815334641b8533178932b6ab19184939314cc5e7839d134614cc32c865d0c9e003c27f8cf517a62f145d78b7f17222c1c34689c925122cf479b925516460d2c5b549c997760c349c749a38a66) (ReplayFast.packedGroup 6 0x4f4c5d38b0d1d1e2ed220bca6d0c110c0e033885b070636140078256840f0e74192800f040e095e58e8af31636174c9a84207873a0c94980893b11ea2e845838bd31c52465c5c841dd84be4e12062c00f073a031420f85332c4903160628b1516ca2da45b182370ba61b7c78440c590c21c5c06280d717622c945e385d30dbe3b3206bc799157903161e98a17143624dc451976708a60bdc7048af2807b081c01e80c51e4a2e7a062c207007a035c5b480c5001e2eb4033885704be0e742e981dd0eda4d5c2928b050d3a38d20eec00f040e00f45d685d304be0e7459d80d716d20f34b138147018a019c42d88570eee0e3c590889109fe4f3c4a18bcb0dba3c64b3f82810f1e209c09dd2211825035e0078207007a03145be8b3b00ce215c42d8147256a0e245828777164232bc27f8257171e2f2c2998db303ba3c645cf92c9215d00f6062806710b6215c181820704be0e740a3800f0dbe035c95a83890eee13fc12b85331b6604ec20b8b1b174e00f451a44178dbe4b2467688c9119623d461e8927082e2c5c5468b84882f13746f48df915e504ee5988af518d62c4206bc1470dbe0314033885704be0e7406b8b31165e04ec3b68b1124763b3426984dd0b9214dc59a413b965e03140078b37040e097c1ce80672ad62bd4292869d0d622cd42e98e3481af051c36f80c500ce215c181820704be0e74007813b0eda4d5c292869d0d62105c7ae919709b62e6c5d18aff16c62ddc5678a8f174e17641e6879917fa285c5548ad11382035c1058e031bfd136e2e98bb515a6292c5d88b7916ca2c045fe93ed142d105e1ce89d10dbe14a4210841716ee4d4457d44178dbe105c26d84dd09ae2b3c52388e712c64b4c4a1893519a9105e21083cd0dbe390457f8acf148e258c5358417126a4e8c8cb8ba68a532d7c57c88e911ea3a745b1452591063c9c983413b828e0314033885b10ae0c0c103825f001e1ddc1c7813b0a4a1ac42f58db319c2363c20f8103255a383a09dc00f04be0e74297806710b617242e685d30a521ac46d98ce10c5a5cfc20f813b1ad2183cbaa8a49242a2dd2297cb79163a2d9490a96148a532ddcaf692151635149636f877709fe20641ce92a711ce23244b188cb2502250c617890f187a24d449384dd19ca35fc7018c4b2d8a23846348a8d0ca6082c1098b150842425caad8159207a22c424f902509090316033885704be1dac294887f24b6486c1158437018a019c42d8ff70a5221fc90d925b045610dc1c7820710fa1ac416e841f10ae0c0c12f839d028e003c439886f07961e5c601817f03ce067c36d85250a5e184c0a5841524da040c76e8dbb01521e5436e858f0f7a42bc59d47bd9e423b34597458f96422c4455b8a7706e6362c3d445299fee019c42b876b10b60c0c103825f073a051c00787bd0a6621f44db86b121a20e3c00c858f10062c8458e8b1b1e221b7c2e98528900726dc12f839d100620141ec931f1e422da2402cbcb14722dc2401c53310fa434416e86b1136e097c1ce800f0f2e1e643c78bb517962e9c5b886dd0ba63b322c7cb4316221e642c747bd9fee019c42b876b040e097c1ce81471e32548c5918b3d04221c0c4e3893118d22f4a360cff700ce215c3b58147001e2cf45d795231e32174c46589bd29fe1c0a294c8cb137a28443818e5b2b662ff458a4303a71a097e43f887d08764342103c3ef073a081c18f8824840f081cb27806710ae1d6c5914207840e593c7928ba0840f593c59e887f07de593c10384ff10fa434495b80c4840f107c30a83ef073a593c0a380671a7e2f4c5468bcf124e49e46028b6b256a55a20a3c1470a662eea0a3c147040e019c20f8435086e10e49c690d1045619ec18185a90b4e1ffc2ce825f03d63a9478c8b0326a22e72181c14705d710dc8264257886e10e411590d100ce16f4aba885a828f051c12b885f216a1fc4b5f4257ab4a0e74103814709fe2f04a968b3916ce36440078bab149e2a5c033885725c234fc3b6812717722c7cbd48935126e34e44a08c3112ae4b1c802967f2ab607c40ac815f02c2222c44788ed1232075c14182eb08a1051e12b8bbb073a003c5d58b670a52250c1038b392b4a556c0b0815f02b20f344ab806710b62ef45278a972c9e2ee40a386e50dce222c47683032a4e0e3c8b884508607593c299864700ce003c9ab8ff7260e1a743588f28828f2ee45b3820716720f340a38bc104be36444658ecd124e2c7c9ab83028a53097c1038d910a520fbc2278f1911cd14a649b892b028e2f041038b3916ce019c1ce83cd06064694bd48bb92c9e2eea181c207232e20120a3cbbd040e2ce45b3952d06060e74ad281472c9e111ca9993f9142e549c49b875b199e4a1440f4147977a0c0c1ce82071672051c0078bab1b22293c54b8ad7177240b412f84170dca1b9c294892b126e0d0c1a0961d0156221a294c943142e556c8a38bfa882f051c784896311ce232c11f823d12aa250c50b89271bba0e8c5fd8343030e0a0c3cf93a684bf003c12f8baa8607081c0078bab1b220fbc2278f192a66285c473825f98ba174c7618b9c840f081c12bc44f1775081e1038bc100ce34ec5b3825f177a095c42d8383163e3614581839d1e4e0f4c906902d12ae2ee449b91031b7e4c1c3588b9c84bf019c42d8383163e36145818d3b16ce34fc91a8bb916f6))) (q (q (ReplayFast.packedGroup 6 0x177c00c803d2652126c243919310ba4bec03794c90af21d6c39a91f508c621e4acb839d16562f845e18b4512922f6a165c0bd108d0ad600c899a84af457442341ed8bbe190c9cb86330d664f94bb984cb0c1d019e0338bda8033190c68c801883bb545c5d7410197c22f0c5e6817b176e1b7c34689c480cf2f845b98bc32c562caa00cc64300ce006442d81010c86497401e8bc3170e2d1459582111732408484e89c7126234749bf41018c8648fc0a086db13124ca200ccccf00ce3d8c00c803d03ba1d6c5a2831d17c22dcc5e18b87179a0f8c3cc8bfb0dbe285c55489c10202032c380849b1de5077601e806717c200645b98bc3168a04f698f8b2a820f1bbcacb40678c86215c3a686432f8617ac01e885b1ec6019c69a86310c6653343578acd1ad2041c36d81e702823bcc09e871f18360ad443c96712c5d04f63cb8cfd0761041e2e3857b00e2306a033c03d168a00f47b180190c865f0c3a6810300ce506c0938be116e62f345578aef170e2cac9f583e3118e0bdc49a8939126e10a42138d39187a255ca07948508b622ec0c3877e80cf00f4321962f156a2f5201ec06710b6031c01e85eb19c204f40a1403d83ba00f40638067190a041c8b180191b0a216c1c588570ece1d940078a9f15be295c5d78b7f16462f145b58b3d09ba0c7411b81ed04be506c3ec8bd300561ccc3cf87a11396274c4ef8cef127a287c6e382078d2622ca0f6c237063a2dfc26e8b6b14ae2b7c54f839d2ed60f34b0a923b126a24e437286e71a72250461e9005201a0e8cb369485122e057c16541dd9742041e01e80c700ce216c1c58c85089e14cc46c86eb0c8e548408341438d621b52063c0c7028626dc033803d10b632148b1887d11024dd422f85a88287019c01e80c71a7626dc42b87670eca321435886b5252e2f145bf8b23160e50c47228b3c818f00f403388570eca32148b180c7089e14cc46c86eb1e4e54848689306818f00f403388570eca32148b180c70d62050c292950b25f1050e03393fe818f019c01e88570ece1d946428bc516fe2c8c5d08b6b06962c1a062c7dd273d00f6033803d018a031c69d8d8502860b8440087ff21a24c1c440414780e61b442bc86088287031c033885b0706215c6c28d3b018a077401e8147001e1ddc3f987f11046434411586d9037e217c1038256818f00f403380c710021ffc41b8107a1a2431c11540c7807a019c42b80c711020b9408387f11046561c115410780ce216c42b80c5007a55ac3bb838926124c1a063c06710b6215c06281dd007a1adc868887b0ffa1fccab587770712031c59e80c52ad63c640ee814702862e440f68301020d07b6255840b16ed050e03380c52ad63c640a391972a46041c24d8416820f0c748c140c7801e17247ae860d0c124f1ca648330818b00f40a190d10ffa041c59e8447073a019c7fb80c7007a050c86887fd10021fcc35b81dd0fb2051c6c280c509b63c740f68873193648b2223c067018e00f40a190d105be21ec35b84471b0a0cbc1e0933728d616fc36d4447807a050c8689395020f019c01e814321a21ff44008f1903ba1f640a3800f020e084422385c9107a3d7472e89cb0a462e82223c107007a050c86887fd10023c643f98147215e0c063cb886f2a45041e7fb803d028643443fe8b22818f019c8188d3b007a050c86887fd10023c640ee8147001e4ad406388611f8e465c223839d271a23244b188cb1722243c49a892718962e8459e908f13f240844648c2f11d2460c381851b04224a3c58e8af302c2041c45c40c783ba00f40a190d11002019c42d90311a761ff416f82d90fe621ec35b800f0f9a031c9c68528818f031c19995a1060201bc0f4971c8603005c18083c50b7e118c36d40c787820f241fb8017018e1bd2291c5d31c9a2eb20a1c03d00ce050c33d885b246a40cc29188808a531b045d04523aaea16e49ba4143807a2204172806710b63fdc29181430a5210fc4fb838e8a53220401e8067206648d4227857f26e9148e0338ff7206648d4440803d0fb21f540338ff7206648d401e888105ca07743ec8147073a10fc0df86d90b5a136c0628d85003257dc29144db96e22f2c59486df2f0d0c0e2f5862c83bb1ac42f5896e807b3c940ee803d00ce216c1c188571b0a34ec12f8147001e081c12b964f16d6051c12f8067007a34ec6c2885710b60e0c0ee800f040e095cb278ba1007a3614181844704be0e7403381dd1a76051c42b885b0706003c103825705c2149434e964f064a136c43791970f2e2e4471a8ea125e5136e71a8b0c888f003c7ae9197174e174c5da430380ce097c01e81dd1a7636140a3885710b60e0c007820704ae0b84292869d2c9e0e7422384db0606174c5d88efd1639136e58d8efd17450c0e1928e351d422bcc42c896312aa483212bc39d064a003c3bb8bad173e2da458285d31b7e24d471a8dfb2559081e1ce83250e461b7c3bb935909fe108440c825707a6108436f8723064a08dc9808ecd126a24e496489bf1282243c5cd8b77159e2a3c57f8e03074a17642ed804102b227c20eec87f04be019c01e8d3b10ae216c1c192350eb236140ee8147018a0e740078325040e2eb45cf8e791796174c49a93d32559081e36f825f073a0c940338d3b10ae216c1c192350eb236140ee80c510fa107c34e800f040e0c0c980893b11ea) (ReplayFast.packedGroup 6 0x2e1c5958bcd1752046c26e8b0f145e1d7c0bd8e511cf500b632c8b871656190c32e8b0f005a046c5e6402d965619645c3865d161e0104321841517522e6400c8bdb0ea60b845a2841d01b61ba482c849b021a113200cc659170e019c5e181010c9e32145e68019175213744058bd5005a41545f086eb16562bbc5338aaf046e046c5878125168a215c18e92b3176e4b04a7486e50dce04845b9962f05ee231c2148427029652143998bf10fb2222c3c6878f01520a2c2448c1a82970f8c4e589d319de24f44518dc7143e116c349813d91de075a090c121170d046e5d4811b107220f484d41218c9e40ec69d8b0f1c8a2d1200cc067178604043278c8510162f5482a8659003204f498b8af1214e4f9491f410180ce2f0c0908643190a03f45db8bd5005a2f3432c8b87173204045878b2b008241545f086eb046e04f46998b450bd60c7406d928919ee37d41ce8201020627d480a871e827b32144058bd50dd64b6c87a962e824319645c38101161e2f540338bc30dd62cac5d4841502422dccb1e810d0e9a389c394838f133a37ac6564121882a19645c38101161e2f540338bc30dd62cac08d8bcd0e9a31dc8648d5b20b20b6caac8c6082372ea408684dd046e37a491989a1107624f4360410190162f540338bc320aa196432e8019190a409c5cc8be101fa2edc3468b8717522f3426e84151656202c5778a67155e2dccb178101065e0e1408d8121126a32d467795bb1ca9048641d8237143e30ac2148427117e14cc3ed8ede823737e461d89ca82032cac5b9880b17322f8407e8bb70d1a2f3420a8ba915de299c5578b4507624f5c6e3879f0f42037450b88b3126e287cb72406790162f5432c8b871656013c5338aaf00ce2f848ce902310e64f4c1ce8b7307962d1417b821114fa24b44938d39185e243c602893f12aa28846c18255161e197400c921117525874117823308a2040c08881d10296222444a819f11d6247420996f10526060414183a080cf19645c38b2b0f321bdc5778a67155e04041ce811b173205ec0908ba9082a3c1434b869500ce2c3c020832523061b1437086e311124a0c45783db21c1019e40586f710c204041ce92b500cd0486405865900320e74430880b02ae34cc033411b82020e7440588610dee019c3278101073a2cac69d8aac820319645c3810102362ea409e8b9902423d5c782413d8c9e105a08dc6f710162e1c15a8b99024224cc1c58bb682032f5432c8b8710c21bdc8a4813d1732048449981011efa5e8c2668bb72a761e34245868d0fee028c782822b1ac62ea408d94a6827b126c4058bd50cb22e1c3cc88610dee0ad45d487650bc604f45e6937d09ba26f46338e7a827b2f5453682a70cb21bbc04180a3108e1fdc5a283b9076608ac8b0813c8bc719645ea86f7056a2ea43b2914909362e1c9f187d91b022f3437787f70f2608ac97d857d0fae0acc2f180a3168a04f43b5c1e320711d9624d86f7170e0a349f187d90ff236045e646598cb21d945a28d3b14a21dac7248765168a2f549e991030cb22f845958bcd046e2f0c5ed8b7320c20804b178bd5287a216c587877701fa2e6417b8be10f321b7c5778aaf176e24cc3468f6d138a4e2c50b8a1b095a129419489c1114647fc93e4777865e3fac3bb84ba8eff0cbc25d4777865e3fec04483648ecb29443b58bd51c92440c32c83370f7a04f43bb919d0eca1dfa3deca510ed62f548118bdb1c922f0c8818bcd16562f844f08be1066e3924a7b4765a46a00f45ea8b450f7a1d94262802d1dd51ef601e8bc3179a2cac5b98bd5027a4674733839d258229723bfc93325551dde98180fc8e6b4a7c890471796ee2e9c5c48ef917391bd637492008db302241b046c19bca2ea235bc0db25f919ee2e98ba0837303a40a5410b821606e2323c00f17c22d7442689ff180a280467789bf001e280c8aa8799028a219c8a983dd179a0c9468b87db0dbe2abc5779261116222cca6888fb291518a65ae8bc317b621345038ebd22fe30f45008cef137e299c5f08bcd27ea280c8aa87990dbe550c930881510ce3934a3d45c78fc61e3a2d0c5c72e621a0c34385a10455171e0bb8c348b730fa48a791f68b1f2114304457f897e4572294c52906c50f56070800707a914de26a847b23a604ac28a45338d3e1a8445f452f866627ca294d5b722b91496421915d0a4712fc38f44fb98da0d2226dc0710f924caa22fd0ad0c92046c314862c889f1a747c3440b863635e2063c40b16862c440638b41089e2cec597885113fe3014b0a8b2d088f467459e440b9622031c5a0844f16762bd4426844713fe36246028b2f168208dc55d8a3308162cd408685d3258a30a4628440b88161ac45a2440b940e30f44ff8c0508be04240828103165e282c4518a01196a08dc55d8a3314f6102c053837110760c9c3988e4d09a6164c31a84db0c722cca26dc2f10d1a43c485f812909f5102e5978abb146629ec20f8b45084e22143ec87331f02134c95c840b0c69117e11b837706ea107c5a2883b0d6253e2227c44f15ea2cbc22f8b351b7e2cb41f78b4488c74344ba0822a88bf36c45a2444f818e336c5a04447966e003c5a2440b8c822cc21c5c68d1df1031e0638b4485cb1acc9f2413d97c22dcc5e1813d17b50ad62ef80190c860ad49cb86330d664f9479142b59e46190c42d9067056a)) (q (ReplayFast.packedGroup 6 0xd0c88482a3112e22dc472891d0742047c16480ad0966059433595e0896701ec21290e32cfd0e8669c831f19de06f41d48c8907b221a488483b122a615c463482a300be276445985f30d320e845518b6d0a6a1e9a1d0ccef07b221a469c910907620c7c64491530ae231a415188b7123a25041d082c987b20c7c1d295a90592438a1d0ccef22a634e43bb8c6905460f64434910912820c7c64485710762225c46888b7123a0d0c2f983d50f321a6447e805f12d219a44b183b303ea1f5481e84b3005e0e823eac3d91a7233bc1d4877722a631a415188692212250418f8c890ae20ec444b88d1116e24741a185f307aa47443ea88fd0766213c5038d970f32032c1c5911327ee2d9c1c78b5e8fab33bc8a98d3918d20a8c1ec8869221215c41d8831f191222dc47e83b3006a11fc86b477780260ea45b784210eed1f362d189628eef33bc0de8013001e454c5eb8799177e2f443758797128259fc140878f0f261fec97a8ab085631ac415887768b8f1fd417543a980260ea44db8bd087530ea42e382eb252e1ef63fd822a8eef4dec94b822a8b8f0ea48688d3907b20c7c67781bd0686032c6348c89001e0ec44a08bcf175e2a7ca99915310d24b2c2b8910903ba171c459838f23a2196491f8b7f12c62e8442781f5140e27fc4478d971b1214da1d4cd3907b20c7c67781bd0686032c6348c89001e0ec44a082bd26ee2f3c5d78a9f2a66454c43492cb0cd615c488481dd112e22dc459838f11a2247432c8b7f21c60f544b183a903ea168c427903d0082281c23f838b12e91d7e5c987991719171e0ee9725160d06f667791530f2e171c0de4729a37a43420dec1bd19de0f6443491530ae2202c1d88d39063e258c64491090b724c2c89541bd99de0f64434800f1282218418f8729023e2d942e9866916c60e94358863919c6107ca4786d51b6616f40de963e8e5333bc1ec886922a615c41d889411a720c7c3948dd919120d0c88482a30bee1a644598a8b0cb11ca62f987290d6218e467186d5037a4f2491f472999de0f6443491530ae20ec44a08d39063e3764644910905461a6445985d3151e196237dcf250c722084a4746c98dbe2e72362c7f31a7919ce5538a5f17e5171e00783b1128234e467783d9063e171c30b830d175e2a7c52b8bbb151a21ac6348b230d221a4c10988b30cb24ab43ab86730bf1185e3f282eb85d621fa2e3cd3907b2171c30b46b58dd6563a30bc6b5087210dc30b46b59102420c69c83d9063e1ac435a90d10fe6559c2e286c90686032c362871f0c261b7420a89628d8b003c009894107b20c7c24d92f50cae2f445d78ba1178a2dfc2e9922310a1197e3b1933e8cb319a483481f12b51195e3c882811cd20e8a29acd3907b20c7c6ec930b0a69004e01e80128b470a8ca3a83b28027168c0098cef178600648a9879917b61db464845a38b4633bc1ec803d176e189e3358b988b47004c69c8cef07b2003c00c86570eb6168c42b8b990cb22a74313465999d22f0a313c00f0032034c935875b20e6437cbe6947f161e4444b01865f0aae189a2d1cd3907b20c7c2d146579a720f6418f80fd0b4717842d140139a72195c007865917aa0f6400986eb0b8e5df232cc657001e00643b38d390dd231a41008bd501921c6a1dac3b526f1195e32b803d0cb1197633d89628cb332d45db864f0c8619745cc868d1a3d195e69c8cef07b20c7c32b915310d231a41a187970402032c38d88410dd21bac30680fd03b9195e3b3803d0031178e03d81648b8f080478545a38c9e433a284c6ef0b8d0ec61d884cd95ce11e601e8aee876334e41ec831f1ede0ec220ec79904e10ec6677847915a634e402a805100ee01e40298075083a5edc1d88acb063e31a426689630ba648fc56744cd8df6454a23cc3b11596178430692c30936213c5038d970c9a437220ec07900ee01d402a805100a6107437597b8889b1eb4bdc441d87622b2c558849b098a213420bca071b2e43721d8ccef07623a121d9c6fb23510ec634695ac87430f6418f8343019637148e88a8d1bbe435c5458a9710a200d45038d970a2a2a1c1c7c4c50c9a184a1c5c47921450d667f5808886575c7411542e19cc208aa138c84b193e20720f6c6e3032f0cac465418191fa085a0abc8971166239444784772599052e074860e82432c245b68dbf1745046e37594670f6a299438c85a30f2504061998846805b314c8ae4019965619645c3801917b613fc5f0802d18f6193c5e68101024a2c3c08d8c1d0bbe458c42d8b730e6e2f0c36f865703da134c7918e7b24760d644e5839d032e0c3413841018cb22e1c595801917b600b463d8bcd09fe2f845a28c910ebe2f0c1088101175213740908e7b16e6272c69c92c682032cac5a2801917b600b4648875f1786084463d8bcd0c9e19645c38101161e2bc4020849b046e3c52080c02d0bbe00645ed8c7b179a32443af8bc30dbe2cac1088659170e193c27f8be120762dcc1f190631962242c4e58e7700cf142473d402d80322f6c0168d3f00ce2d1407e893300322f6c5e6802d0cb22cac8b18bc302f6084436f8e4b1931019e5cc801917b613fc5f080fd176e1a344998bcd005a19645c38b2b15de299c55780671cae34cc8b18b0f16e62f0c0bd80410dbe370c55289910f46449a033c01917b62e6427f8be101fa2edc34689330cb2) (q (ReplayFast.packedGroup 6 0xd3c40382d905be0eb430d854f28920a2415d8282851300645ef820716ba076c13d8b45056e0194aea834f0c36153ca248253075a0e241448bc28713080415b81db00322f7c5ed8bcd0dbe531a1a7c3ad22ba1554a7886a90d0a2104bbd951526b65582164c81524964bc215bc01917be081c5ae827b168a1bbc15ac065075a457454e884685271e342a79449075a0a260ad828380e603ac14141db840e2d7400c8bdf0592076c37780650fc61e3c7dc829305122a7411586ad2c050a4e0ed806505261f8c3778ffd0f1a153ca2483ad050728fcbec41db8506019400c8bdf040e2d7413d8b4504a60a4c54e82b50a9e15540ed947f0fce426215ad1110fce1e4414782d3105d076e039944902d6076c0d0429380ca081c54e83ad2b9e153c0758072850700645ef820716ba2f3413d8b4504a601941d6829300e20c3ca2482b517322a740ad82832b9e02ec2aa8683056e1fa441742b78d5a08aa141c065075a081c5ae8bc30dbe00645ef8b2b1096280413d8b45298608046518325252a0a0a0adc6eb02b50ad62f08071165600645ef83ad16ba51248ae94fd161e0c9411b884d13fe30143608089258601c430694c30c76088c265428380322f7c5338aaf15de0c9411b8cdd056a33cc6478ca5085610b43d183dd0b2622f20e3d15d0119047e37790c4822f1f9c41940c986fa4a2a032c20716ba00645ef82c901922f0c00c80650f661ec46098797040e2d743318117108a17842f3944d038e07a478986ad0d5208aa08bc0651826101c0648bc30f661e5c1038b5d0cc6045c08f8555038e42cca3f41c780322f7c4258309057a2e64203817f14ce2bbc50089ff137e33bc4a08c050a42219443381ed0d2a0f6c45b889703d22474472846d0506107c1928c5506e5047e10380651826101c08b801917be4444340869d29e257c41158d6f06fa323208bc0c9178600645ef87b318261e5c430968701ee126c4258a01137e1c049be87070dba2f3410087e306ca530c9898557090e13a43a440658706019454e86870aae1e0c12b4065953a081c5ae8325070600645ef80c910c2299c57794f100ca1f5c859806f0a9e0edc2be951504564e04af8869d057a2ea439e8b99191a212c6d0837d03d62f3408b811e80cb081c1c1806d056e10141c4834f00ca4964a614065838e0194a61434fab9e0d3c3c1884687130acc20293fb2a2a078c7cb438380322f7c103834796ba0b265a2827b800a331a103c44900322f7c5338aef04f61e5c0648bc3040e210c422832f06662d142ab82b50d021a1c0b883bf18261e545ed87d9109a595c9038a01140e0af46308569137e34e475e8bcd2c82396c7d2888d10290ad600c82ad9cde2f7a103c27b040e2104379878302f21a1a103c27b0f2e00645ef8207051a10c47d083c0840f2a7410396c91866153c343965702f1081e54e843328fe15541038795075e0ef42d042078aaa2a7413d94810d1251141038178835f15540d79699045509ee54e83ad066605e44dc96e30b41081e2ab96f5055a5204340420386f635da0d7c6f302f2210c3c5854f284a0f1a091c7970f32404c5ed40ff81fe1a4c34888b681ff21a443283e70f4622da07ecd2500e5006607e8ff7003103f607e80191ed203f400c8767250a2c3c07f88570c862ea40868f1f17c22e645c3838307122d145b9831d07c637ba07ec0ff173200640bd80fd0eb6048c1c1838d10ae0e245a28b0f0c862dcc18e8ba90c464872091c0190ab603f65e180ff179a03f436f893302462ea432181af17b62f5442d80ff17322e1c00c8383071a2d1458786b7125e1e645f0412381fe03f44998bb717862f3436f8b8702f62e6400c84dd040613fcb4a876d1e6e2f84587804d168a1a340918d071386262c1008c67092e09ea101cbcd170e03fc5cc80fd12662edc5e18bdb17aa080c5f0919d27a655ac5ae8b45161e036c1a342038d1a1e649c740ff81fe080c3278b870032216c42b83830ece1d6c5a28bc3056a2f3436f8ba92582137409142038c9e06be8388018824700641c6897d161d03fe07f8bc3035e048c5ea41af8032080c0d78bd48407087c43640ff9d72178432786f701a64524a788c71222257c407f8ba90eca1e5c4dc41bd8b3637a20b2d5e70f9d000e01088b713ae22bc101906b01aa258c00190d48027193490b40059a7233bc1ec88690026442418f83b11b1a008467783d910d2454c2b885a312c60a8c45b891d128234e41a185f70d32059433480051359004e6c68cef22a60a8c1ec88690ae2008400983b11a722a34884912a82cb3634677915305460f64434857100420ec40de8206823f05240a6865b009d004e69c83d91e160e844a08cef07b2004c08f92cb10d2454c2b883b10d26008445b891d0592058433488fd112e23440b285f30f3234e418f896307662f7c5578bc321ae0d0c426847f0716032c1ea8a07071e365c8898b86874305942f98cef07b221a48a9857125960ec469c8d8d004254fa0d7c6eb2ef905961d0811f173236340108cef07b20ec44a08d39063e551446f891505920d0c6778add07b221a48a98941063e17dc06a896302ca06bcb3f8d750bc60a621d0ccef07b2047c31341bd99de0f64434869322a615c41d88941063e19643e6411f8762250469c8cef07b2218418f8399001e06f41d4915310d215c43bb8c8918d2) (ReplayFast.packedGroup 6 0x126c2698ab30ca20ec43ab8ae307761f643a486ef15bd0ec63a286f102950e0e1748ac70132027c4278a071b2e145c08d8ab709a613742508ada85b32b3c1748ac70132026c04f837f0a2e2b2c2698eb7285218fc16c863685d30ec457182e90fb20eea174c11b156e0ba456d875d00f201dc03a805500a2014c1c187408763014c03c805500ee014403a811b156e0ba456d875d1dc25ee2174c2e915860f541ec8aeb00f201dc03a805500a2014c1d843d99a520f62206d0b51e621fc423143d9813a026c22c900f083e2afc42f8aee87ab2b0c571809d013e0ea44268421140e2afc5778ebd10360efe3ec825e875b1dc430842e9813a027c1748abf075a2b8c4268a071d7a206c3ec8e9115dd0eb642782e9157e2824695811b156e0eb45598389159e19049ff8aee875b0c441d642e982362adc1df8aeb07aa2b8c3b7884f02362adc188807900ee01d402a805100a628044df800515760dec65582772f6e0804631879705d24cfc3f28aee87ab046c55b809d013e21345008a07000a3af455d881d0f2e1e6456f8ad70ed231021dfc87307963314206811b156e31341df8ae30ede0c4469885c0877f0c9404e809f109a280450389411d7a20748bf87970fb22bbc32b8ade876f1da4110835f108636948ae43b380920e1c0f58fb3268e072cb9243b192365ee21d6c38726cd0ea64278d212dbd0e86a0e887282db05b4039438d8d1a385a1c4c09901363e2a1c2c38723610e0e37797b886ff026404f84ab0d7621421b6ca6d2c150d4e3b18d52869f2b2c563884b0956105a08dc47915ce212c503890f02350b660818dbc856f036c6d441db87c6543208dc07500ee014c03c805100aa046cb679064823701e403b807500aa0144029811b2f71049625b860882370494377847915ce046c56b82b715c61eb4841820103b50ade04e809f03b621341008a070e363af46b0411b88f22b9c08d8aeb013a027c4268a071d7a0adc8d18ae2856f027423c8ae7013204944268a07121e09641168ee0856b1eb428441db909a3254855411b83b62b5c37781250f6a046c6b28207a8ce1ed438c935b0aea5b6208dc24b024a076c56b95a30235076e9e990231586076c57186f70496027404f8c4b121e24344ac89eb2a1a39ac40e41db824a092c37787e30f5e1e3c3c6882f105a36dc1698573062633147e04125840e2b9c3a98ae300a6015403a807700f201440ed97b70496049455d8c4b1216243469c89eb056a2bac8118ac314fa467455f4125840e2b9c3a98ae300a6015403a807700f201440ed97b7013a026404f8125045a096448689eb27a6094e8d18aea824b081c5738759158e1d4c57186ef0132027c0928911121a25dc4f5851709a61d243ec917e824b081c573805300aa01d403b807900a2076cbdb824b013a026412c90ab024a1d643a98ae304a625cc4f582b510e62baa15ac09d013e468a129cac70132027c28b84d322720062092c759158e1d4c57183cb024a21141978353157e094c86e849b09562b2c327860e84a70f2c4b8897919de228c1298ac308123d945754253813a026c2108450824b1d64100875315c6027404c809b024a0d8c1bf838515862acc129897911ba228c09a836d08a1094e56386ef013a026404f851709a61d249e987d913ce2baa092cac70dde027404c809b013e032c12990dd0a2e12ac37f84d315961d2409287d91566205c64e813684a7032c04c809b12e225e465a88dd026e2acc07a8acb0956094a103c84d140e243c029805500ea01dc03c805103b65edc424824b013a02646258259215608b4100820710a2281c6cb82b715c61df416c836507960ad216cd15d09d644e457742b78dde026404f87e30eaa441c3a442b5813a027c15a8ac30812107457542b5909a3484a864289896e183a141c6ef0511081e85581db0496312c029805500ea01dc03c80512f6e0a0c103915c851313dc3a4862d192618ca103c0cb0132026c4288a01141226fc65a8d2b026e2acc07a8acb040e1e5c37f86010b9a0eb45694283819642ac04c81db0496312c029805500ea01dc03c80512f6e1bbc04d8851140228244df8cb51a5604dc55980f51596081c37f82539d1a1802103c09d013e436c563875504e22b8a0edc74d0e9e2b1c3a58ae315ce1bbc04e8099013e21445038ebd121e365c85585190402126c6b0871e8247320c28b406580322f7c103806503b60a0c42088430dd62f0c0918cc7075a2d744df8005168a0234044854f1fda184424d8db882470a2400c8bdf05061bac5e186ef04a62f3436e81db0496081c5ae8a6715de2e644258a0113fe26fc67780052d722d141bd82b50f322f6c1888123170e01347bf809682472bbc533801917be081c5ae81db04960a0c3758bc30dde2f345cc884b13fe28044df8cef000a1b74b5c8123056b219c631852107ba0f6c0f695dc85130a0c3758bc310821b740ed8065075a081c5ae838705122e6415a9413056e3ecc5c342b78dba00645ef8097109608045008005168a039ca5842b596ba00645ef841505270c945f5428981d2514a141c2b50705076e032820716ba218400c8bdf03b62f6c13d8b45056e094c14182d905260a2216cc01910c22f6c5ef86eb05132f0c323862885070adc5e6801917be2cac3ec82830dba3422141c2b703b6081c032801917be2d7413d8b452baa))))) (q (q (q (ReplayFast.packedGroup 6 0x41da01ed75f045500ce8ae87108063059c0d0402f8062046c0174031807a2a9c66d8137153600cc01883750636308c54f411b807a2a9ca1485c9023500d632895cb10e6582c3048ff9244e104a017caaf151600f45538137153600cc0178031001e2a4c2e68253151e00d453b814b14f60b5416c8a8710a2320450089ff040232d46778c050bfa17fc1ba849b0956032c18d8325152e29fc374871f1e560d943cb8eff15550b661298a8f026e2a6c278803505b22a5c374874f23090b66545803d154e00d453b8253151e052c53d82d5001e2a4c2e68033005e00c44268a0113fe320465a8c05040217f42ff83750dfe032c1928a7f1e5639bc555414b93f200f466d8aa6806b00f45538035029629ea13ec5eb17f104663ae84f10c92046201ac253151e04dc54d80350eba52b454f40359516094c54782d5001e2a4c2e6802f006a2a1c13e8cb685ab003c549813715361a3455586b11eee21bcad38d472dce08ac2bd962084a7094c545427d826e2a6c24d84ab19722a5a129c615007a535c55341db8b8a1d8490f41af8d6627da09fc22106f60c443b1827f04ee05a4a6783b72d1a013409f88c482d30dec3b18221062209fca2484070f82316c39086ed2962130c073804c826f00cc0188035026e281c4ff8c3d180a0dd441d8730829721344ff8c0513f104de872803d807a2aba091c03d0031046e4288e2d22dd027e3a786e909e2350c298859d0bd618aa04ec3272f39026e3aa8dad05ae33d204ccb9d1bd22c0a03cc28b02e605a42a6807280ef1c742438c5880eb2634a5240558d2a407a029c051003a00bc45e4051899a014c02a807500ee01e402897b900a6015403a807700f2014404c97b7109a27fc6028123045a02748328c8f0fb2026c55f90191cd22bba04dc123013a5a3404f8ac301362b8c09b811b15d504de1fc8fc08237014c02a807500ee01e402880992f6e048c116809d20ca323c3ec8249011e024c04f8ac32afa026c571884d140233bc08d83cb284a0fdc1f98c170f622aec4208791035e0c7497a8ad3298219ac565411b80a6015403a807700f2014404c97b7024608b404e9065191e1f6436f957d01362b8c4268a0119de26fc1e283c11ae6210c422831b06661e5c3d887b30f2a258c244935f0a421844565409f80a6015403a807700f2014404c97b7024608b404e9065191e1f64abe809b15c6213450588a313fe301479e950d07522afc1e5841f078235cc19787af1576076c575409d81362b8c42689ff180a048c116809d026e2b0a04ec123045a027455f901914c22bba04ec11b156e1d5c1888f670fc61bbc0918243045201cc0f4883520720b6204dc84d1416228c4ff8c0507761f645778123045a027404d887f083e116480c8ac3086a2afa04cc12302962b8c04f809915be1bac4268a071d7a45fc3ec957d0f1d026604c811b156e1ba404f884d140e365c3a8934921b9026608d8ab70dd2027c6ab8abb0132026c8798acb04a62acc42780db1a5d094e08d8ab70dd2027c6ab8abb063a048c116884f13fe282c60288a306ea040c7d98ac303b621bc57541658bd613c422f409f8f2e052c571809d013e09c20a5c07900ee01d402a805100a611340a58ac302362adc3b18123045a027404d8aef02ca107c22c8957126e3cf42068abe82cb0b5469e414b82362adc3b1812306222bbc0a58d0d267e4d8421c86c48297046c55b8aef02962b2c53687630622354c091822d02ca2acc37d8acf0712043446a8c051f120ddcb838aba8297213c08d8ab70ec6052c56183111aa628046778cb52b5a1f2c57590f10cd6032c1e595772dee2aec06d8ab2829727fc6028123045a04de79e8abf081a2bba091c11b156e027403c807700ea0154028809f00a609f41bf81230eae1d4457197b7109a281c56f8ebd2046094a091c84f140e365c13e8123159e04dc55986450232134c2b1834f28520ba45638099013e144c24d814a869f09f41748ac702362adc04c809f076104de13e82e9158e046c55b80990136027c09b8123069e2b3a1bfc123159e2b0c1c18ab306fe0d3e429809901362824695813502060d3a1bfc2e9158e2b0c1c18ab304fa046c55b80990136027c09bcacb109a0dfc5038a0915ae365c69584a1026e134c06d851129562aea1c1c27d02460ba4563811b156e026404f838307632b2c1bf884f15ae281c72384a087072b3c3229429070610845778abf0d6208c4a524383813a026c22c8957126e0d3c0818de306da2aea1a7cce315dd0b662de822a84fb01d403b805300f2014402a9065069e2b8c16c8aef081a2afc1c1841f084209f45614383869e2b8c57788531416228cb6f8ac304fa462c01b427d85d2214c5038d9721ba126c04c8a091a56048c567811b156e026c77d83111566013409b827d01960dec55d80db25ce2b2a16cc07500ee014c03c805100aa0d3c5718853140e365c5048d2b02462b3c08d8ab70ec65edc16c86b115dd0d3e4298a0b1146281c75e8123159e027404d917f0fb22bbc56f86b10562221476a8ac282470ba4563807900ee01d402a805100a61854091906519065c42091c2e9158e026404f8123069e210408d8ab709a61d243a287d90eae0eec571434f85d22b1c30a811b156e026403c807700ea0154028809f00a60e0cbdb834f109e281c5048d971a5643748d785170712) (ReplayFast.packedGroup 6 0x30145038ebd140233bc17b8453275e062422c88631c363c0c2b4858900d2290c38583b10776276c47689b900f6069c1bb82370fc101a64268a071d7a282c45182f708a6218c70d8f030b1215a41f1845903124ebc4ff8c05140233bc65a868d14961c2c1dd83d511da233c4dc81d3063220f419485bf01be01a24dcc84d140e243c5008cef05ee075c4d782cf211126be406858910ce105c1f283b08e4b075c22d44898c8a07ac0a142ad8f4242dc433427f84424804a02871d0f2e15f4422915d2aee12e425f933b0912121c07d804d1cc609fc3438d5f1fc60c443e987f50e4a2f847c882ac9117222ca5849a18ffa26324cdc31d23a9266618e838a9323507463e497da4ea2c8a4bcc3112ded25de70e8fdd242525d6604955c92e30c94ab4496f845616f4357969692d31e7c5e749498422264a4a3c0cb159124f6011801f0c0524ee0058543259902b6056818302c515e606d87d4876f0edc65c84c3289102466d38579012124e64c58927209d24c622f891882e705cc1e1492f895a1a2c70b492d8b66017c4c342db85b6091248ec4d31a9d245e27a94ae92231bb42f480a2920b109c20b480781aa037440348f588e22412470ca0113fe30c460286ba91bb0bec42848dba78620346e748d986fa465246bc4f31ec11fa641d832106461c14006942a84930924abe87e90f1d16ee27785bb0a7123561088cc291930f8c1a491f701961c1424d8612918f1d543f5809b28ed231609190448ed720cc2de85c30ed608aa45fcf730cb1215e2478856917b35e45d7485789e658d2367c32f1541182e41e8c671b12215a0b7c6cf02dd0de630584c7011904d609a8417030e0de245dca6d0c2122e63758cd6916f022430648b58de227ba459c4f7208522c607a8381044214a2457c63128c246d2455cdbf16ed22667d48764912f03dc3b8976f00e52256375935b0e3d22469b7871e839703cc0d040c38396030a447c6550c2522368ae8c5e91171bb4073420d841a0fa49744889a66e5cc2443c19108f121ee186886490f32f7c5e18c8f179921c63ee96fa90db21f47bb87fd0ff64d8a42fc2b311952176a09863090b73e0427f8d4e90b320ec4ff8c0505f614647d4841c90af5d1c310485588be10722a3c5471759212673c8b9e904730ac1c44821966a174c59b4819984e2e3a364c6c9173d205e6338c051d45201e22683b0900b12ac632870105461d4a401c41707610b2608693b0813b04342cd402f805e0272028c02f00a20b2207fc05101fd000e0178051000519ce02886728b4701442d147f380a244aa0abc02f00a2055a3f8c02f00a23f4a299c02f00a214ca3ebc02f00a23f5a3eac02f00a22f923e6c0511fb1031601780510189128e028802f09451f060178051181512a6017805109511ebe0288ad48f5300bc64b47a780a24ee23c8c02f00a23d322a2c02f00a21512249c05109251e2e0288cbe844b0144112478380a200bc86a4777805e014495c476d80a200bc72942fb805e014417d476780a200bc4a3476580a200bc72c475b805e014492b41ad805e01440d6475980a24fb23a9c0512bb91d36017805129cd1cf601780512a711ca601780511bc11c86028802f221d1c4601794ec8d8b0144aa2446180a200bc23046c180a2236a35dc05129c11ade0178e008d330144610465980a2223232bc0512931029601780510149193e01794b48a370144017851a8c8f01444d7464380a200bc3d443ed80a20fb217ec02f05f918fe0178fee8c77014401794d08c5700bc028903c8c5300bc8494627805e0144a21462380a24fda30dc05127e9178e02894168b9f014401793aa87e301441f845c1805e41a22dfc02f26191686028932c8b3b00bc02892828ab700bc8eb453580a200bc93e4519805e287a288c051005e47f2284c05123b113fe028922e899b01448f444b3805e42ea24bc02f20d511fe01790bc88f3014434c4471805e2252006c02f0019119e017888a88c700bc028905288bf00bc447444d805e222221cc02f00a22fc220ec02f00a222fa20bc051005e22ea209c02f00a22262204c02f00a222d2040c02f00a202021fcc051112d0f6602888b680bf014402f43d580a222ca1ddc05111610ec602888ae8753014482f4389805e221a1c1c02f00a235f21bfc05118850d3e0288bf48183196c06042d385a62f22174c051005e137445542d396b22dbc7668b2685670c945ac42a796b22d342f28b4a81db1d7437780ec84d7071413541378b9e2ef201cc0390c9204da01ecc490079070e0e1863280cb19242788a0f282618ca01cc03900c90a26119823f1641077e007837d07e60cbc673843505123ec40ef801701ce0d82069c2d3054d00e601c837d03d6196c15982e901a65122174d0ef02de094c235959f21a21b52144c3f3273506be32a81ae80cb0a2403280d38b7e461a032c65b289206bc03281eb0a0a485c1be884f01a65e145db8be105b32e645ed8bc30d1a280a069ca01175201446778a67176e2f845cc8bdb16ba1a343358f1b00c64554501832507ba0e2cbd5406580ca034c8118be085ab3dec169846680cb01945ea41af835e53f2144c40900720df40f58288856707ac3948d94851350d4438825388e20acc87741afa2ba211407a828882971e5c29e8790826f07ac1be86d5035e461c35785bf0456512481f411b83d6)) (q (ReplayFast.packedGroup 6 0xc9c50089ff26fa318c7c08d4d19de30141048371085203144b2844b25ae106c93089070be6141c257444b87ce112c1dd85671039241e3cc8123176626bc75e8f03163a20746178c6303e639d436f8907166e08045db88c5140227fc6778c0501ae2d3c197837506e2040c225841b22fa338ca9849af824631fc5d949078f32082c4ad445d885210e200ec12317661e645258623169e2eb44278a071d7a117448391a1140615a400e490782462ecc42789ff180a28044df86e3146a1c0c20f820b176e2cdc5d7832f0eff1bbc3fa8495892a3e1a22ecbad02462ecc42789ff180a281c75e8a0119de26fc5258623169e1e6422e8589175e207437780ef0dc628d4381841f0896082c96b8b370efe26e224acf53051a4342077ca4b02462ecc3118bb7109e280467789bf169e1e6443086f710162fec5018b37065e00742b092610ad21b7436f80ef240e2ebc22e88471522160424a401d9496048c5d98623169e213c5008cef0f322fec59b832f10ce0f941e58a030322281c75e89ff180a241c95489bf0776240400e8c63144a09041b8844b085220544d7881c944b048c5d9884f140e3af43cc8e1b1e06162422e401d88920072483c1231766213c5008cef137e1e6441d8a0310ce1c0c0c88a2488bb048c5d9884f1496188c5a7845d07c62cdc1978906946b39d41938370920f280c427845d07ca0f9c1f183cb13fe30145038ebd140226fc2248799120e20ec193870324c200763a982010496397c00e49078f324aa43f0876513ba279421483bb120e0dc44dd8a2f9cea0902512c1231766213450089bf05421e64525883b03e60ca450187010eb64984443445d88ba280250fc18d07d9281621083cd118a282c4518455063e280469c8343030e3f946ec894107462814aad4a0f8dce117a4fcc123176633240918bb30d2a27e474a8b3693f31a546828b4f02462ecc4278a01196a1a544fc832f0b9221943d188bd0f5127e634a96c30bf927c634a8063109e15bcb968a0093df033c300459d8f32048c5d989bf19de148465a82010be6292c56c88670956436c6e783cb054217f4a9480cb067e1b8c3708b370ea616741b3801d019e2d941be8b0093cf27fc6c48a071d7a364c5128f45240d0d8e0918bb30be608841b1835f01960f2c20d8dc893c3003c0918bb31496188a4efc3d302462ecc52582f719e6213400e8a01140e282c2f98cef1d7a228c8aa89bb138611e24ebca9505f61f6c42c496d801e048c5d9880b149625b45b284611716274e19786eb097525b621a8f7507e61b3c14680d30f7b41bc81587bc927326dc5d74933979a003c5d647a99756003c5e144e782260dcc0db8e2e88eb1804a9480de8013103c3a7850517320024273841508e9139e3a786e9221613c42f3874505c63ef431b91dd0d0511d65878ba9021a2d1406d801917be0c743918939180a36245fb899b2d964a3431081b7083a25b42738475199900265a2840f17322c3c06d801917be0c74533874f0e4614145db893313a624e46c489d717520434b658c2913364a343108533087225b427380090016332c3d449d78e9e103c5cc831d01b6274c374910b09e21d1411682e306ea040c8dd92bc93a7301449c43b5876a21f213fc37b04fd269603786391349274653686090c1a13046b58072916f29b445b495fa86a4c8c9c648e9a2ba12ea2b2c6910ac921ae67789611c31052e41f88e911ce25144af8a17074619b443582810295272e6248f3104562634ba049c7963a003c5954565934e285c2b24999847e109c1b846f58d2a0eea20dc1dd02463e7c5d9421b9416228c4ff8c0508520c6422a41dd82462ecc5c58a4b10c2218c3cc821b0dea07745d5841b25d22cdc2308623025a2d3c19789838bd635e237ac21b0f322eac3cb81231766007458e87510dea4ba459b421b97161a5c52586950f420f5447d879902462ecc00e821b0b46085c19086bf0bee2faa2dfc80f018a06a622981a908b501ae050872f07aa07bc035458797161a5c34a8cef1496258c2d1886686732e2c69c899302462ecc5c580db196a292c300899901b632d42ff86970d2a33bc69c92cb07aa259c47d83bb11da0ec419c834323a207cc2264339909e282469580db1a7232d42ff86970d2a18041f1833912c63a240fa84b1042e36a42c2d17b1a590bce2de85c32e0a512466c81bf03d23504949412d9f9a2e2203dc2371ddd007603d82f7109a282c45189c3140e3af44dd890f003a27fc6c485bf05e6414470d83b1077616b443188ed1306116c0e881a903ae161c0968f910d1a271c2c285af22422de46378b9a9393190436949c7938e105a2c3c9830ab6161c4e3c2cd211216ca096c2f7109a282c4518a071d7a270c2df8e1b10c6116c0d489bb121e007417983bb11da075c0e881dd076241444ff8d8910c23e444e38f5d1712187430f8585025a105c1668e30938f16b420f86b10da63e1c320841b16ea16bc02082c3082d270e1f396088b7f21345038ebd13760bdc487801d085216fa4ddc79f1e01007600e802104b516fe168841f109a280467785bf1372105c56283b093732e2c43085950fb6164c20d8f910bca07747c386b1173516fe42689ff1b12281c75e8a0119de218434689af1e061e841d883bb03ba105c06285950b26106c7c88f870d623d7430e8b8880f7213450588a313fe) (ReplayFast.packedGroup 6 0x48c5d9893916ca077458e8003109a282c4518b4f13be29e468e8bb4803b2ebc00e824f10da2eda0eec1dd0a5a07748108bab03fe2d3c1378bad0dbe092c19b8123176624e45b282d70842213c192895b140227fc50589bf180a228c51a8fdd0c7e258a0ffc26f175a1b7c0ee824b066e048c5d9893916ca000c16b85f3065e0ffc4628a01140e27fc5048a0b137e3af461e8c051a56228c1d08f2b06be032c1c09543160203ec19c8d11083e25dc0ff8c6313fa28d447c8438874308040ff870283bb24e45b28003176a26e41108123176624e45b2800305ae2ed44268a0119de32d42f983a10f2e07746828baf169e1bac197871f09361814af48cf28743048c5d9893916ca2ed44268a0119de2af45d786eb169e43d400e43638b5e1f6c409433983a60424098426f803a048c5d9893916ca000c16b85f3049e292c13e8b79109628045038cef1d7a09bc5da89f906722eac3748cb90ea2355c2be84c90f2e4dc450687d9034620544098ae10b5e029219cc00302462ecc16b844b109507e6a54862c803b0ce40fc8b37003a25b45da43538e06373c7ee892c867300744378bb483f324e45b2801d176a28145a781f90ac20e820fcc2d702462ecc49c8b6500062e6c4278a011a72282c45181f9063a3f944ff8c051bc6044471d9097196a4abc6c48a07187a00745da8f3b049e292c1dd88ed03ae1164bac80a51b262edc2a48bab175e216c77b8bac803b07e40918bb305ae2e6c79d893916ca000c2f98a4b109e28044ff8a0b196a301445192af275e007459b8de313e20ce4a4680698b3a5bc200ec12317660b5c0018a4b12722d945cd884f0c362d3c5db8a0b114627fc6c48a07121e280465a801d175607e479d832f06a62c7417b80692096382c1e58baf01960d941008255045a08dc1198bad184644e43fa849109a64e8431085e50b0206d4394435382462ecc16b8003149624e45b28b9b109e186c5a7832f13fe301400e8bab03f23cec1b183811fb60ddc962822d09a611842508bac841306cc0db909083f3107c44040b19c0a3332001cbb100062cdc0918bb312722d9416b884f13fe3014500894119de292c5db9435176a2b842c38b7906a616b40fc8b9b041227e45a783d308420c9470390fd074a086c1d880b126d107e60918bb305ae213c1278a4b03f23b4c5d641f98b9627fc6c48a07187a365c50084dd2d3a12a40fc8de90a1e145c088849d0086119c4544353976e50d45da8123176624e45b2884f1416228c12783528b0f2edca1a8bb502462ecc49c8b65109e282c451824f0b8a0d4e30e83d3084249ec22a400392722d945d88a05169e000c9918bb4800724e45b283e3063a048c5d982d70be6213c74a8f9f14021a5c34a8d39010e39b42fb82a30006161a16bc93916ca048c5d98a4b05ae2cdc1a98bb507c64ba418e8e951f3e21fc873435385ae2cdc5c58bb7049e24e45b2886f10e628145a783a1080615ec36886d70ca2490a16bcbb713a22ec445e8b4f06a60b5a4b6d2dd175d22f645e8bab13a22ec449c8b6508ca297245ecb8b13a22ec45db852d176a0d4c5a7832f14d62eb44b69429117925b65da896d175d29ae4e88bb117162edc2968bb506a62d3c1978a6194da27ca4e8c1231766213c5db861d140233bc5db9435176a093c49c8b6514960f4c68289d1175e107cafa4a5d803a2ed245dd337098e1c7c1ae88ba94a318e4a314a4985ee41ec1088ebb1e0528e64ff8c051bc60c7450588a3140234e44df84550686086c09480ab03ae128c47649e186ca0d841108a6d2c0d27465008a0b13a233bc4518e1d10cd274650080a719de58c423c49b9803a2eaa092ca6d024a2742463c5c5118d22061278881176d22de5368125116d21fe0c78571054611e241ac2e7109d18762068b4e85cf282c45189ff180a28044a0842105cd151e14686eb1ea50d4e49c89e116c9093e5db824f06a621fa173c32507a63cf480783a3045a0b9a127cbb7049e2ec44dc843b169e18742a38baa8c3b24e45b2854913c22ed22a3c93916ca2d3c5028b37003a0b5e5da826fa7a62eba127c9b9083e048c5d98bb708762d3c192824f16f2171473f809b163a33745d6424f82462ecc1a989b9176e1ac45cd8a39175610ec5a7832512722d9416b82bd083e1a74525850510a2280450389ff137e365c61e8c051b123cf46df8e07225e044c088824f0c3a2c743ab8bad0a8e3ac426e86bb047a1adc2c4826e8c3b24e45b2812317662d3c4ff8c051c0e04440898dbf1e7a280469c8a4b045e29f42268b3711d650d45da83d3014e075c94e424fa25e20bc41a87970b5a28d4226845f114e107426c861d0a2e20e4021824f0e0528e6b4f8bae918317143b0883486a70d4c5db454992722d94296941b166e28145a74353a1a21ff45d7406f94da01bc26386111c7202f688680bd078505b6188835280f30a34145807904561524460816c944b10c47a549b9a1a22eda21bc5bd0b8608aca24975f086e0c24ae249af8f460eea49cc939176d259618c81d8920f4adc94b82eb0ffe08aa1dbc37b076d0b9674b8c8705ca48fa2cec3f911e1141e5368cff116d06be0f58651237239c4a248cd9035e013a225ca010f3216744df909c883708844458bfe8413272c5db40ef822213fa00ec1231766292c3cc89af003a03bc4268c2f1d7a30f436f800b047a))) (q (q (ReplayFast.packedGroup 6 0x1fac9e2415b8f72056a131c00f04c525163748d569273367441048f99ada2082449c4b9239d1a0634080028d0b1a1400146898d12000a0fbc1f711252316a098c1485970b2c92748bd8dde1cfa113c07301d6558499882268247048c4f04879824621e242fc12310bd0ace09182b28ce7048c33942a782460a9a454c1231e25098e09182629103048c907487f824659da43ec1231f8521b6091956e90b7048caf1483f8246397a1cbc123072d20d60918b269043048c52f481382462dba1c9c12307250e460918390872b048c1ca47e582462f5a3bec12317b91dee0918b828ef3048c5d24661824619823b9c12317291cf60918b408e13048c58546b582461dea30ec1231791185e091877289db048c5df44a182461df2222c1230ef10bae250860885cf0ccc1e142dd8046290c0318a46816b19b433a81b101690b4e27082c189fe0d3c213837680d3138403496aa852b13b4324862c8383048c5ee8b5b17824104594419b92ea1cfa096cbcb2a7a2f02034c6530fbd003e09182eb0fca003c0018f250c2e246c034840d19ea04b40cd8b6f168e2d9c4108b6283371f941758f250c2e246c034840d19ea04b4837800f0006066c5ad8ba7178210842e986df052a3b342e28e7f1651066e0cd81230fca0bac7928617123601a42068cf5025a41bc0078003174a2d645df85d308421b7c14a8ead05a5066e3f282eb1e4a185c48d8069081a33d4096906f057a003c001880b109e280450382e7137e33bc61e8a37169a2d442e986df10b6171473f8b13046e393487d8ca50b261f7c07f89e2825b048c8378bc917962da441a8b5280d3103409686170fca3c9c0cd8b690246003c001812d0fca3c9430b8f2703362e7c2e98b53064a2f241758bb91796294c20f83d300d208ac0d1884f1f3e28044ff80a70f4a1e8c6028d8912c6052e37086e30e7901a63f280690d3a21f2034c12d0fca185c793819b16a62f2c1e9800f00063c945cf85d3064a294c20f81c10dba4a6c41f88cb02960b049a88955128a2844349869100d10706091812d17922f2ca1795208337003c3778ef7039a43446a082dd227231842478444825b048c20f86170fca3c94175800f00061c8c4098ef112360a542e2812d05662e945b78b59177e174c36f896305a624d46df886d161504b63f282eb0c2e107c4098ef112360a542e28f25001e000c0968a3716b62d345a38b510ba61b7c42780a71402281c4ff8cef12c630f419383290336219492087970f460ec4416844d0ede1384589974700f5066e20f88131de2185c09687e51e4a2d3448d8b5b05d60a5400780030d1a22045a5864d033504b63f282eb0c2e107c4098ef112360a542e28f25001e07045d38e650e1233740968b1b263a39fc86841c18fca0bac30b841f10263bc448d82951e4a003c00185d310fe1874440819b0c9a21444ff8c0527461a3488d419b8246003c00185d30b8a107c36d86d123ea0704a35869d21a2066c73f9483072e1e5c794884d14021ad44df899f06cd22062e2865b0db61b440f390d11826520a30ec00f0006174c175861716ce1b7c192861c90ff0c9443f8b670dbe18764b18a010c3921fe19285c50e463b1c5e086df1d9a4d445948b0d10db1dbc024865b26810a56792829490430c942284709974e3b1c5b144518dbe4aea14ac123001e000c38481271042297c1598ba517062dbc5ac8bdd177e174c1e986df1e120b044b188cb11ce08fc11e8113022225544de89431c060e8c1d2815910da23ac1d881d7052a1142436c915089a438c510406987a6115487e806890431c24436885b0b92174c20a8ba7169a582c13d882090db1c8c41d86c90dbe293c42589ff11c2362463a485b90b61a6c1498b4890b739945f5470986d6048c41e85d3174a2e9c5a68b6310a20f4c5008cf3128219a41d2436b82460dac5df8a4f0e122d445ce88510d3e0c94470436b82461b7c1b589ff109a0acc5d2935116150dae6028d89119654d4732832506d63a7c5a448138fca496a3f8cb51229a2c7a35ac9ff180a28049c6901d1dc90bae3f282eb0dd61f943d6878d0d6a003ca5e85bd25ea28c4b4f822b087a5d3a2a9cc37051a08ac2f5898d0aa6167ca0986368d6b1eb435a47d7893638fa0b9c33302e51ca6a3694ae8e1f06cc1c146fda1a23e1a209c7df08262792323c123222d18fe2fe85ff01b21d6a319c12317a11876091884d16dd0b06192922a849b09341604359801e000a1aac35506b118163148492818718b406186328bef239c33a81f50b5b120c22f41c385160f041e288430666566c607848f038516769768094873b0e745ac401980322f7a2c3c4e7087115268528764815f02bc86045238ee21c3ca8843ad9082131c1d64351908645741a8915e89f720e437e8ccc89cb0f543ad88cf08e912ae37685228943126c9be44918b361882225c32308bd0f860c38342838b1bbc7dd81c485af1cbc39986e509c909be20489b4849f0fcc197836506c20dec113403d807a5ad44c6403da4ca00f200ec9ff180a281c61e82371bf2135c2268329021e0dd2001c003166e24e45b28a05003a2d3a0ffc84d1416228c5008d3900b60f8484680dd09f620f41908323199a3724255849d0316113422d88f705ee085a0eec84d140e365c5008d39196a26fc6cd84ab0fe257946668eb301aa1f5c3234003803a) (ReplayFast.packedGroup 6 0x1ff614687fd0f1d26864c689a124d12abe21a8f768eef3e043bb86e508bd1dde7c0872f0e5a08fc3bb4aad9f021ddc3994a938c8a46ec2f58a9310b92aae37581eb1542289455583f50b552aae0f58aa70a9e50940728072954f54ec11589e10d5a1a020e7c177039d2a3637787f715192a96552878c817307ac32d80b884531e341148aa58a9e01ca491d1bb124503a6074924e95471c0438386e305421b0a449c00f0c651abe35784f90605200608981110ce5034641084170ce603441d8454b81963eda072c17103422784072855700050a7614e886681733ed42a580b909d6224a1a6c80106992a864f08a9f8aaa2a7635486809537518c079923e952f0fd41fb9462952719142b14a918a9e1a02547c6450da9099e0a882670da92a362aa878c95171784a5b4a89944a0f0a4c2c45f13091bc60bc8682832f065c327460f8de213dc2f5849889fb13f46b484ab0c1e088c71c4a8783c61fb2542c74b0bf120ce18482df106529fe00b80ba94fb16f435486d694f71714755465f8ec60c440f18d53207105ae0b5868485c71a74341427992f21d8c188865f009a2024171827894ef0d841b28221072d29d62458eca94e7278434046ed8dda12fc38c4a3f8bbe4172518c36106be03ec37f4a238bd65eba506c5e713e527d625580888dff3f14b9882a88c03036c8468e4f24a60ec437f84970c0101963aa80648d731af435c822a93871a04adf800291af388c39e48258b820f523fdc68d1d8d17d64278a0119de545c77a44f3974e17d43be44af933e1bf2239c2db2271111e35886c7186e08c41154285904a002a00ec0af08bd002e142873d141a2cbc42689ff180a280479c800b165a4e34703810312c628fc1ac400b888e0a1459c8b3d001e2cfc5a187990e7a28345978b3b1e7228cc1ac884d1406256c5008a070d1a1a4434989bf19de3af461e85d10e02219c4fe83e507760ec421c800b08e600743614473850a1cf459d8b39167a003c59f8b430f323ce44ad835914061a344268a01137e2ccc73a81f3194a4aec2698b350d624c6a005c3d512ce1c2c257800b0d850a165188b3d13862cb42798b43050a1cf45068b2f167e2cec5198359109a28045038cb519de258475e8c3d01423e045118b3308c21a343358ae11e362cd473783cb07621ac43cb897b0bd61fec44292ed02e611cc226822721e11fee77889f50ff62fa446b4a2386b2288c59a942914d718e49a589f4944727fc6c48a07187a28ccb558767081e2cc24e1ca0d167e13cc5a18a330e7a188c59744f3a0aa2cf2142cb3d20aa1cf44268a0119de2d0c1428b3f16761f743ed873d141a2cbc51983591416228c2798b350d4210e44e18e6f10ce1a4434983e50775270e40787a10f3e0eec1f389c319e513ce1428b3d0dd62cfc59d87dd0fb61f6434e8885083e282c451889d168628345978a3306b2186c5968ef109e62ccc346822510ca10e440796d489e718e475b92a309e60cca142c7d9050a3c9459a486b8d1a17344354285850a1cf4511865b0c9a212c57a8e2b1665288e1428b3d0fb21cf41ac8a230f2e00fc560840f1665288e375873d0f1e288c599884b140232d41ac8a5f0936385c346886f1685297e38c871f0ed22992142cb3d0fb21cf459d835916620a145358a5f0dd61e3456686b1060529ae1428b31167a1cf459d83590f2e00fc91e87b71be22cd43588a6b15822cca535d23f0b324ef2142cb3f16761f7459e87db0fb21cf45068b2f14660d641428797007e48f4425817f140227fc6778d8910ca219c346869107ca2ccc1dd86390ca210e459a8c2915e90a16598873d06b20a1452fcdf116690a16375878f0f1a1ac431c88852ab25d241dc828494bb18ec66e4a4b93fe1b946c48c670ecd28fe2e685d31666338c59a4a31801e2cf2506c9b716792816089885893f31734928866a8ad720542b5881a829720e40a5405980b60162000c321000102d641e80b48c1720ec305485789ee215a254c4dd09511ffe2e6951e8217074c08545e98ffe17a24e8c34d295d1b1e35789d08d0f01b4bea46638cc61b1a00bc663002d1576331855c8ab3198c2ac455f8cc6157a001c68700051a0e341800282eb05d4001417982f2000a4f8ca3f000515462a880028cfb19f4001416b82d6000a0b8c171000505de0bb80028cff19fc00146bd8d7a000a356c6ad00051aa635480028d4f1a9c00145558aaa000a35cc6b90005155e2ab80028a9f153c00149e1953a000a2f3c5e7000517862f080028f5f1bc427b918480d70084035414b9076052a0abc01f02ad1e2e3468e3680b301643d7400180021e2a096c12d0ef9208e41d882290af1bcc42b4137826e1f921d9c6550765128e98784a2844f1a34ac941ffa2ba089a077c11301dd015e02b81fe82171a8408540658232019212ec5df04b9245e427877281f303e430e4807a93e13b216ec2dd104103f632680fc8f071d8ca2345e98126245a298c01f100d0a0e2f482828183030429841cd839a431a3adc0210f051d4e011875a8d8700843a942958d860a520d7c37d035d235e37988d68b771d542dd414f8dd2053a103c6eb040d277e378948884d71bbc13545a38042168a4e8c5df209115d63748a88866b1d3c19a448d8aea123209cc74f027126e63268fe8936b1944ae6499f8dde482a4bac6ef18c1106e1c0841a92db)) (q (ReplayFast.packedGroup 6 0x2bc87a8b451bc60c743e695e511a618a408a8097067e086a4afc6a5073200940bd8bc317322e1c4258a07187a280465a8b7314ce218420a8ba9096a54a47588bcd0e56212c5008cb50f7e282c45189ff1b1230145038ebd15ae1c4c052871108a61e741f8814b067e025a395c78112bd1a96012817b17862e645c3884b13fe36246028a071b2e280465a89bf16e6299cb8686a50e5628a43e487970f3a1e6c52083bb08b9290602b8d6516891cae1688b9914ce10545d4952904121d9420b849326f91a965c3802502f600945cc8bc31096281c6cb970d0732282c45189ff180a280465a89bf16e6299c43086a514522f343e486df12ee1e6c40788db08a60624395930507e128a65b987d9004a2e6453387230dde4fcc87a8891168a1efc02b831d0f9a3ea44ecc9db0fc11a965e18b991096281c6cb841517523ad4a9486a5179a1f2426e880d27851a964258a071b2e5c343ec83991416228c4ff8d89180a243c5008cb5137e299c430872312be1efc38980a50eca114c7d482cf063a1a9452083f092bf1bbc9f98a6710c21ca40ee87870d5a1aa45a2840302e25f5c115491b84961ad2448c6a70bce1304341854f02e201ca3c0c7f90fee20143c0481f882e124c38848058d5a08aa3e8c711014a1e743e2c92d10351e063fc87f7045605dc342854f0f02507a3ddc4930f751efe2e690748f7716cc052881c8f0f300c552472994e61c362ab84728de31bac3da8aa110ee2a9c2a7941c8d771a9c2f384c10d06153c0b8941d206d1a9641d831d064e498440246179e7a0c9417b905114f208cc22c85af0f4e0c6421c459f8d42069c71744cb8d1e3742260c6a70bce1a02245c02f083911ce4f086f088971bac3fe87f5084630dc39443e18ea22ac4536924887af0c7c1eb83e088471bac3fa878f02fa223c8c7875108e510662cf94ae88230334082813086430c84225440182be59f21d6c42323350e4e0fa8389001a119c17b89d9018a20542b587aa86d72e8c5e38ad518ea30c435d43318b3e1562155d543187e2662137c26f0d49067e4278a011e3240ba0cec557096d049610585c0820f18b431884f72825031e2a78003006b2ad40bb87e6804b0094439886f01e6031c698819d00260094437887301e6031c78787bf123600d40838632806b21bc328848b0069041e01280f3018e246c9918b55075a1efc43788731e1e1f144af83cb050a213c50089ff180a3abc83f81070b92258c78c8ceb1645041e30893df0e1a29d2079c5df0c721ac43c340c7ab96031c3268124818f0094437887306b2031c40987790ba618ccb278c030f6a30643dd861d033a0e7419884210ca20daa063c02510de1e5c1d6828510e6031cb278c030f6a30643dd819f033a4e344268331140227fc3288c051092207c36f8e43093618442e48962818f031c5368034818f0eb442789ff180a031ca0d938d16aa5894ab440c7804a21cc1e583ad050a21bcae587d10afa0c7453694c0804b006401283ad168a0c745ea8a6d28a6032c07990370796439a042d14926ba1e4a012c019004a19341d680c7247e032c5ea8085271a1302063cbd5004a193442689ff180a2b44042c08508020492042d03700da0492012c0252646031c0428018818f177c31c8a28810b48441d6884f13fe30145fb4025803210445ea80250bbe48fc31c8609010a31f437587b52696131c0cf807305561e4c20c8558810b177c30480cb009a0eb41c988910796067c71c84cb28163d0c083861724e6021406348918bbe182443b92fb090e3032012cbd508220eb44278a0113fe282469c8c051b1234ac44f889118fa0f2c5a28b73161e2e1c5d48bf723a2043418e8ad706ea474c22e802508cd22461d6884f141234ac44f89ff1b1230145008d39137e10444488b4516e62f0c5878bdb17522b445fb8d9b18522b5c0868427283a105c6f68561076122461d68bd5082240dc43b817f0f2e213c5048d2b113e27fc6c48c05140e30f44878ebd140234e44df8b4516e62f0c5878b8717b62ea45fb8a491b361b046148ad7084e173c3b285b1240d13065a28b732eb62d72208c3ad0822213c4ff8c0510e62b442f0941d189a489c8a180028823178491f86a7221a1a0a1d6c873245a104426083ad112221ba0eac45308aa074c0ea4ad790a627fc6c48b871752136626c869f1f452b56aed8b56882321cc916841107fe2b1c43793d30af62d548fa863910a627fc6028971ac4a25c2569c85313fe3014568cb73161e2d746df8ba8959f15643ca4acb99421c1a54ec00320fa1a0a2a8c5511539224607a86512c16122e24586128f932f0c7218bcc898303d426043ada45a0ffc53687c9098e0eb444886109593141c039448b89164bea563d3d30c65223e0be87f503351e1e3c38630898313044474ac583d619448dc48c59656299476c9050916b06dc57641d583aa02923f7c0af01c11176213845c8a7313c432087ef0eaa17149b88fcf0bd614e4462804a896f12dc45a4ac38aaa1a02421ccb90edf12fc04442778dd21d3c278918484eb09d413b876f00991b6642186f30db12afe9ad89c306cd1496a7e88452c150de6110852506f12aee3468d14956f0fcc5468e61144a08ac0bb8d1a956b05e43b5c5570de61e322d4c7a504261c0a133c5a90ed5012602481eb0cb612241334ab38a9e4f6a558c6e91d51) (q (ReplayFast.packedGroup 6 0x32d44df8a67059e2f3436f87dd059b362400c8a67282a53ac52a83270c162d1427f871305990b3e1cc88610e46015c38987bf0eca0bbc21382cf1f52114c0c4930510760fc41e4c2a11e0d0dfe2b587c486a310e420b83bb092612b49be42df8ade15c470b42cd87fe0cbc81b81710e525cc47bc86a904550b1e2f38bf8850713c47e791bb04f908263cd879d0a8a180441e8dca812b13c4320827d0eba1acc8dd856321163f3c199954f05be02541e441f98d3a448a0dac9810f750046008801883330dfc3994115908a07e2087c6ef21e9015e37787290f021ab435493f30f0e08ac2018171051a5cc43ca8557066500465ea80251096280469c810f00ae04540cc8c7d036a48441e587b517321bc41ff941d0b9a2d14af28b0f0412560c00842098c8a1bacaac84bd0f1a54ecb1a94132376169c31a41b5a42200945cc8c7d0f6a1bc473083ff0b9a46ec5a295e5161e19142f581068333015c5ea810f0dd61ed45ed8b871096281c4878ebd140234e424d80110e3208040cc86b504422d14a118c7c83330804375849b0e322dcc3a88b2b05ee360c12a825b161e08b428686450506231409ed15d213d045602b8bd5021e1ed437b802517322f6c5c3884b1416228c4ff8c05140e3af450089411a722dcc5338861022a31f41e5904b165604f45e681b516ba06642e68ccd04122d149028dd90802503406a8c311fca0e4a104c0cb079648b411083511c0e45cc22a8129161d066637587b5004a179c26086a7058e1a0caac81992da106d65b980251732212c50588a318fa0f2c3da89ff180a299c3788a4107fe173452c8b452bca114c22a82f507f223c4b788de2827b212c50588a318fa0f2c8258b2b027a1d44a28413d8f6a2e644258a0b1146280465a8e6118fa35941e58b452096140c5958b0f02571d44549411597aa043c37587b517b6126c00887190402045435a8221168a49c463e41159096282c451861680af043c0128b9917b62e1c4258a0b114627fc6c48a071b2e280465a8b7314ce2f5420a8ba9022a2f3455c969d09ba06d48bb8057027a12d4a94850f0a2a04ac2d78c7d014a0f2c2cf413d80ae00945cc8ba9170e2f6c42589ff1b122f540878115179a281c61e8a67093a48443b386f080af2ea40128b9917b62e1c4258a01196a281c6cb8bd5021e04545e684dd22ee27fc6c4969d157206d420a86eb0f6a282c4518c3d16e6299c02b849b2ab212d4a94850f0a2a1e34055812b0b5e1f6463e80a51af65aac1e586e708ae117c09e4057975200945cc8bdb170e212c5008cb5140e365c5ea810f022a2f3426e917713fe3624b4e8ab9036a1bac3da8a0b114634e45b98a6700221c6410086b504422d1402b8dd918fa2d741e586f108ea114a08ac11524222ea40128b99170e212c4ff8d89022a082420a87b51416228c5008cb516e6299c3788a59059a54a463e8d6507962d146838ad7014a167e22d81d7120a23aa166cba9004a2e645c3884b13fe362410487230f6a281c4878ebd16e6126c0088ab104022cac56b82f704aa096c166850d0eca206a08ac0251096282c4518b730b3e51443a881148b3f2ea4012841517322e1c4258a0b11462dcc53386f114b2185ca948c7d07964a742298ad70b3e029230bc7b516e6126c55881159656412c1e58c7c821f0454908811516ba00940bd8bc317322f6c5c3884b140e30f46cb8a01137e27fc5b98a6717aa043c5e687c90dbe025c0ee8ba90d4a353c6f984d703de185c3cb884b13fe299c163864f168a015c24946a5909628044df8a071b2e30f40ee8ba90f2e1b7c50588a313fe299c40788db2e2a135c5a282c70c2f1734a94819709250b1e260854f2db1077636f8eb109ba236a087c11516ba00940bd8bc317322f6c5c38b730e460774087884b1416228c4ff8c05140e3af45008cb514ce0c9479e82c70f7e173430b94d32a5207b45f580af0dc218a447a849325510b1e42589ff180a381c0818f3d064a281c6cb8a011282299c2f386a70d0618dc318815509a619141d283ab27864eb458787a7058e16bc0848438821f2f5408a86ef16ba00945e18b9917b62e1c42589ff180a281c6cb8a01137e2dcc533970d0fb21c8c1928f3d1c0e3ea411687e10eca1d244ee810f09a611fc46d41dd96ba00940bd8bc317322f6c5c3884b140232d45b98a6710c210545d484b50d4a077223acad701490776a94884b1416228c4ff8c05140e3af45008cb5064a36fc05784e703ba1efc56b80a503da1c44b8a879d09c90776a94884b140232d40ee8beb08ea18a446646a5970e2f0c5cc884b17521c8c5ae89ff180a281c6cb970d067f0c947d484e70ec90456012817b17862e645ed8b871096280465a8b7317aa1a9451487230dde0cfc39586bb0f7e17340128b992a52534c30a884b13fe301450089bf16e6299c87a842708522d1418e87cd2bca035446988ff0c52045404b837503de0844120472b867e1a94012817b17862e645c3884b13fe36245038ebd140232d45b98a67082a2ea4a9482090e56109c56b881e867f00940bd8bc3170e0cfc4af4a2997862f6c5c3884b140e30f45338bcd0f921b7c6a78df30f2e1e743cd809709ae29041d8820103de125ca6980cb0a623cac5a2433f804a2e644258a01196a1bbc35d87bf0b9a00945cc952929a6185442589ff180a28044df8b7314ce) (ReplayFast.packedGroup 6 0x30144518d71233a4e341b58f771e4a107c2ce87d9067e258c2e485cd0e722e3448e8b8e867f0fbc5b38bb916a230ac7f28dd9067e556a1f7c6df07de2f1a1b5c851140226fc6b889ff1b12301420a836b1416228c4ff8d89180a28044a089630d920fbc5dc95a518ea23821f7c6e30dc21b7c5b48b53079a10840c18f3c839b20644b1410f802a007c0088359004a3c64087938d26422e42087c011021e3ddc20f8f250d62005400f828506b200944e58ef10b02169c4288a01140e27fc4df8cb51a7230f46028d711722025418e8b6b179e2eec5e28d9b06e6550c1a88103021218d43228b06821f005478c801f00220a141ac8025082a043c991938d17d5043e4288a01140e27fc4df8cb51d7a365c61e8d891ae22e4404a8bcf17762e845e281dd0e26550c63a805d16d50056008964f07de2d5400f938d106e0a140878465002a10fc0e688510c8a280469c8b6b079a43da232c01106b2043c2e6964f07de2d5400f938d106e3c9c20f84650fd63b4c90d869d1a82214450089ff12c636245d08ebf2a2511965b58bbb050a0c041e6938d179e212c1af90e7140203744df8d391b3628e2087c0112c9e043a22bd50b186d0d4e377925f0e7e1d0442384f905b61632138c32f072e28c200fc01f158d04f637587f502fa25143c782db22724f04247813d231d007e296801e83a3282c45189ff1b1230145038c3d1b2e3af45008cb5137e173438989e70e22029440e81b50eca077402e41b5884e3ea441d8352803f4f4c00f8bba83070c941d68a79074a058447a401f96d600441ac810f286a11945aa886f0f2e115c0e885cd1d6a213c6e48a01140e27fc00f8cb512c22f3c75e81ed0bfa1efc8db84a5030605840af862b089a0bd40da82710b1220520e8c01106b2043ca1a846516aa21bc3cb868f0d16074443986b1079617344278a01140e27fc50589bf179e3af46028d8911465dac5d08a7908a61c4c4f382f50b9d115e34e81d188ca21bcb7388730af60f2c36b81d1109e282c451976b08a9104e21e8a7e88071f8c9e243ff8b2a104a1d0d45901bd0e262e68cb512c217fc05691b68043008c00f8021268628ca1afc8f914650a7e6878a46840f0c7c1e691ad1bb1027e253849d032e0ec204ac5cd0d1e594a02cc04122a10046b99801080af05dc35686828023006414f809500ae00449088bd500b2027c9c68207179a33745954207813e004402b8bd50f6a1da443b9467079608049748b44813f004402b8095053e2f5402c82070ed221344ff8c051965016637587b50c82442c3a784f1013e1fdca33856300b2130c2ac935a853f015c0088bd50f6a359414f8c7d0dd6507426184da867f05841c4429f8dd61ed43b48f55132109ae958892c821f00945c840958032015c0088bd5012a2dcc4278a0113fe34e4602810f0e9e1da4659410f96ba081ca33905b1689025602b8bd50f6a1bdc0088505004a21843788d65021e2f345b98b9917b62ea45a2884d063a280450389ff196a34e475e8c051b124234273899918ea105c4c089d5012a1f6438882df0f5616cc14f40958dd61ed43c7809514bd082618e94eb18621b9c22f81110921043e02b87b5002237dc04ac4c31321015e00c805716e501662f386a70c59015e02c8b5d178600945cc801117aa015c42689ff180a281c61e8a010c820c947038f3d020608b404a810f179a1b7c6a784d30c6a3cd4353410fa57a01ec3fc91ba812b00445ea8057004a21344ff8c0500b22d7479e822d1c0e2f0c5cc86410fb201ec5e686df02062d741928a0112c617242e686a70c6101ee27892d880b32f0c04a8bcd0dbe2f5402b86bb004a2e644268a07187a2f6c03d88791c9a3e045958a071d7a28044df80590dbe17345338cb512c6295418d831d0f2218fc5a28b0f07fe0e84a7d407b978600445ea8057004a2f6c04a8bcd17321aec30a8505109a281c61e95430dbe17345338a0b114628044b18a5506360c741938b45021e10a41048b2b05ee01ec0d3845884130ffc5048d2b140226fc1d08f2b06be032c1c08339161d043e3ed85cd140e3af45008961196a26fc062826f00ba119c34784a50ce2060c3014095978600945cc8a6700222f5402b884d140e243c75e8a011a7232d45ed84f10dde043c04a8b451656084484a822d0e921f641358e1b1c22082458742cd89e222f202bc057003200945e18bdb17522e644258a0b114627fc6c48c05140232d420a82cd00fa279c3ce879b16ba00645b98a6724224abc192814b28290b365e18057059a00640128bdb17522e644258a0b114627fc6028a071d7a280465a80110a0a2d7400c8b7314ce4844957832509ce0b3e3e8879b0e210b3600c802517b62ea45cc884b1416228c4ff8d89180a280465a89bf082a364c166405d882e0d4402e81b4859b2d7400c8b7314ce48449578325067e139c7d4897706a1015e0128bd516e62f6c5e182cf00322ea45cc884b13fe281c61e8a01082a015c5e686df2a860b3202bc399003200945ed8b99109627fc6c48c05140e3af450089611a7232d44df8b7314ce004428280570e261efc20187d10d3e279c94685e50f2e1e7424981110b16137c6b2814b11be11345a281630416494c2fd866e8807015c0128b9902fe1a3c6018e0b1aca03745a242cf80322ea45cc884b1416228c4ff8d89140210546c98d89180a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c14190849f0c9a2e1a000c01117c22cac4268a01137e2f543778bdb0fc61e5c3c6853d19de4b3c8f68a671f560f644928a07121e08442f9844922d600041098b868003213450089bf19de4b3c8f68fab07f223941ea89611a7209ec1088a2100820c8400088d50682170443192cc831f063c0c88348891f07a424744b38a1a4512120c1910e064984150847884271d54326811b267a012c3f685bb1eb2067e184822a81bb17143aa882c8163067c05884ed01ba00643f280110efa1dcc1ac868d0c3a1b7c3cc873d138a219450b89c1131e345c28d80110efa0d64878877281bb0044058877d09da1cf40cf87e50f321dcc2d983590d1a219450b82131422257450c8ebd126e24ac4c789c10b9a1c8c41091ef0966240431985c7102621fc98f88d7063a4aa406e80d51576090431486e11e7a4c141d8845f08ba238c29f44b389661aec34b80dd0b6a180c19184a508cd1aee37a83bb094612b406a86028b6702c400c421387d2084c8fd42ab8b9a0daa058c011033e02c45998b8d172e2e4ca5c879916c20aac40c9275163221d413d8b4a855702c45c6819f172600445cb8b3329722d845c885c7173102c62d980b1167200445b38bc104ca1ea2058c5b3033e1aec14282ab00220d642e68bd916e2213450089bf1a7202c22d9c19f0d7a0a142d98bbd120e2ee40088bc106b21a3452785cd1cde33cc426830d0f3e1e841f58a0113fe0ac41ea8c051b1208245ce45b3833e1b6c35e82850dc60d643468a03178e1b7c1428a5b0b651bc61588bd28dc700445e586df002215ec15894eb174d1b6e35e85c706b2067c2bd868d14062f3a35ecbc30d772d142fd82ab909e280465a8d3919de47b415589bf004216ca155c83b10721b8c37080550555185e4498018833f067c449819f003116d61f5869701ba44c2287c84b140e365c5008beb23d60c8c1f7c05f0762261c22685b5093e135c287419f833e0fbc5cc456b87d643a4679419f8ad6185c1ac800f050a17340cf46b9801e2f12352c68d05ba169a337c00f17a5185e30b8bc2806b05c460980348c871a9cae946178ad62d142fd8a67179a1b7c2d9c851140235742d945e58c821714ae986db2e5e46ea2d9c84b140233bc8f689bf1f965ae41d8849717d60c8c3a997171945169e2d3884a8ad715ac44980190ad715ac2cfc00f0af60a14206800f198e00145aa45718cb6171404d90d10da115ae5cc8b450b3e15ac093880b0c2e1914032864310a228042b885b30bc915c60088d39196a26fc5e08b852a3235742b846438eae267c549457180222ca4ad98a2720f631948548a2123ee15c415285308c2f2f0c2fd8b4506be213c50089ff196a33bc6028d8923da2b745d4841500aa0c74a75860f89ce052a300c3cb285d17ee0088be08bcb1a9c2f381068b67213c1af85a78faa28022cfcbbb0af62cf42b5859f0b4e0c347cf83cb07c625e45b545a7861a214450089bf1ce63f44b28459f8ad60c347cf83e302362daa032c5eb00c915ae2b5800f17220d64206800f050a15ec583928916a9167638686808b2b155c30742c78d4e0b1a2b5c56b0031123e1fb848e8ad72e645e18b4517aa2c3c131856b165516363f186ef0eaa17147ac88291b6e0c2403981e92e6e29f4402457b80222f4a2b5cc6d12910d0e1028254802300443e38342891f289423643438022408c31980111abe00443e5834288cb3c644be4343868611945e74343868615ac24784651e320a141ac88511402281c4ff89bf196a30f46c4857b172202545dd8ba1178a1efc63a87132c82550cbdc457b9402119400883591eee10d45c8938d1e690d0e2478011050a21bc811856b1f8e3c649c68873079633142be8cc71a72258c1a185c9227d15ae24789070021154e14b88d88a8b12fc4f8450393fe30145038ebd13ce226440a42698dde140c3ae84f10d7a09a2293c5e70d7213ea061c5e70dde211c8ae925f0aae13dc250860f0a4e030a296c5df28ba211a281c5e7257a03b48ee811d0aae1a2227dcac30d0605dc11542cd8eba0b3227cc5e70aae215c24c44df8bce1a043418acd2b29136e7f9924e833b17840ce44a7973e174cafd447f88fe1c0205bc3250b9a058408280cf016d02e61c380b8891f00448118bd488eb2cfc5e3831d20391196811801088a717347a842bf8d8e18e42ef8e97115d00962e9810d132900561dd83d908ba10e447e83710466085a008c01520aa0044319401f8aa61e3a008c015002241545b54011804a00441ac801510e60f2ca0d801f271a0a1442791ab140232d404a9055003e0044142884f1402005443983cb06b2506c9c68b552ed60afa012c015004a41545c8433f867e213c4ff8c05140e3af45008cb513ce2264388433f85be195c1ef8fac857f25041d2815f074634e44278a0b1146115422981d7057e23ac48a82068163366c4278a01196a02544df833f23d62fac191875301610fbe0078b9086d730c45078962867f20ec4278a011a7232d43df929923d61b84155c53109f60d1200ac01106b2009400a87730b9a13b44098821003e0a1418e833f001e593c8ce87e50c3a0e7415586df1196239c21083cd137a249c4a183431e160e8c84680d521c6190c48a8492867f0054319410f84260f7c7364015802a007c008828506b20094087800f10a2280450389ff141626fc69c8941187a) (ReplayFast.packedGroup 6 0x166c1d9809880cf0cac27d85570a9e0a3403343b9802200845e082a3001e0c3428d80210546003c0008f191b220ee41ac92bb17390ee601e82a28657178434042a380422f0a128c3e910ce0a8c97441c192c631e40348320831f3ea411f8878818f1ec406341258c323292010c001016217cc0108359050a0704128832b109a28044df8cef1a7235c41de8fab031e47b45b68bfb0f460f542238ba30c72232409283b8877b0044058800100420a140e0884d13fe30145038c3d077a1ac42ef863919c618b408184d31a9e119454043bd8022213450086df06b22b945d3432b84a202c40008021050a07042f9832b077a1ac493183ef198d119620f8de287df26fc0028d71031e2d5a1deccc70656008412880b100020a140e083590be626fc6b8818f1746174c1dcc4750f323daa195c02100020a140e08011050a0c741ac8bed0ba61bc45d342518002008414281c1001e0cac128830d0772272c2f643b9801e0a141ac8cc70dbe26fc6778c631e1a1972195c02100020a1401e8cc7001e070436f8359063a1972191c0110cdd0946008866f004107060088bcb0d722f1ca5c8b69136e2f12010c001016217cc2fd8021168a213450089bf1ae22f345ed818f8dbe21345008cef23da26fc3cc8a031ed6345c433926104160644412888680cf0ccc12840218bf6000405885f300420ef436f884d140226fc6778d391ae20a845a28b7317f6371c3d180671f4a11e2033c84d140233bc5fd87a30dbe26fc1508d391f560f542238ba90c722324105818e804317ec010800101620c445ea83bd168a0c8c2f08067170e07045d488511402281c0028c3d16ba3ac402b80350fb20caa191cb45077a2f5401085fb0162331c53386df137e34e40028b5d0422111c5d494290c7217945c3884f1c06281c4ff8d97077216a419143b9961e0c747d343238dbe202c1ea83b923d6258c191832107de127c26b85411185111e2238850877320f41dc444793fe1b7c2e988a485431e9443382a10e050cae341800327321aa42a7832a877b00045e643b98b82082c72e421192f22b14a1241c18c721a9cb92931d09bd063e2e0902e80cf19344e7933d0fcd00865a281c10bf6000405885f3109a28044ff89bf19de34e46c48d7123da2f3459586df04224b3c68b802116e60f8c6e388c90682063c31c864d107a11e45d48b8718ea143a010c84d140226fc5e68b2b0422345c5ed8e5b0f2e326467792cf000a2d748f68d7113fe36245038c3d121e17cc22483b91f5600841dd8ba9124217948b58067170d0ee62f083b900ae11140cf4021937e084468b86df250e33bc96791ed0ba63eac4b183b10042276c63a87de833f1f9c416882f0b7a067a1dcc5e100ae4c7400986a92e5e08aa0e0c5fb00022cf4186846480431b7c6bd96ab0fd1000600880211782000414281c10b8e54b41dc884f00222f042e3952d0fea1bbc0078285016228044ff8cef000a30144338b510f2e4db407684471cc2463c37e9139083e08b46c88370877300445b3800f177a2f0458f884d04f628045058b5119de228c433904b0f2e107c126ce610df907065dd802180020a141ac80b1049a213450089bf19de34e401081c129721e6430192cb1f560ec442689ff180a281c75e8a011a7226fc39183b90b8e0ef436d40ed8eba03b421e84ae877b084493a907b107618a424d88d51d32032c7db8af88773241c5b543498dde44e4ae8822d131a3ba20e0c011049a213450089ff180a281c4878001050a02c40e0857b0b8e1fd45b883eb069203a46718447020659ac6f140e98022134c3fa86ef13fe36246028a0112820a141ac8ba7231e174c3ca8fa30c420a0434e81031f0e107c24a8b5b1de20ee41de959109ea29b40744495863e334a1a4c0110fea0d643ae8349095e2e9c20f85d3063a352a1f5c6ef2272574411695df0df90706008880b050a2ca4ad98bd30b8e1bbc3fa8b710382425411691390e82128427584ef06660be67788494849b093400082f901610d263588e9685f30a141ac884d140233bc69c800505f22f3c5ab85c70fea2db422383e317f62e8c9858ae485f3003c2068b54849b0044000866f17b10006008872301622d140008be1178652e43cc8a03109a280450389ff137e33bc0028ebd180a4b2c43383eb069215a42b692cf24c2468440e870710760b1412682f9123e0dc47c4894b036610ba1a4c01117c221345008cef259627fc6028a071d7a34e44df8a6729721e6439183b106921b6e18e86bd8d7a22fc40a46bd87b2278c7d486591f2a1f821a4ca67042241ec93a849b107618a446a8e990691180e3cf86911cdd152e2b1899f2376152c11540018022299c5e18bdb17c200045a280b10be6213450089bf19de00148f68b5d17aa180c13187971656219c35e8e6e85c32a3417045b38c7216ca0e0c01103822dc235ed2cf110d1aee3f180dc8c071f8c546876b1cc211ce4028472800300045ed85bb84c62f522d9c7570ac641cc4cf946d2376152e08e86308a7f05cc115400180022f0a28dd52d1f3d00060088b45016217cc5f08a67165608444268a01140e26fc677890f1f5647b496783d907aa24944b3800115d249d45658f4f22d620ec24d804111aa0d262a58b0e800300445f08b2b109a280467791ed14ce26fc9678fab07aa34e4108800116e60f8c464930b0682)) (q (ReplayFast.packedGroup 6 0x34e404a835900421bdc1258a67063a3e94abd80e504222c3c5cc89931e360e541ec826503010e569658f1b15ba0eea04ac095060b002c5a242c9846e337417d870f1f1102561ca802103860c14164884d0c06280450389ff271a33bc69c8005187a30146c48c310ad64b2c6458b4d0ece0f542e98b490412103c04a4395909a28040028b5505622d72182c3590d110b2613d8b52838702045e38b3f060a213459289ff180a070c584839505922e8a1dac057153e08aa1cac081167e21345008a5b072a02045e38b3f060a21344ff8c05164a08dc7c4810319c62f6a108c5df296e137a0e1c081167e0c144268a0114b6070c1ca808117462f1c59f884d13fe36245008021164a296c1088c750ba60c7466e8963116a2162108c5e1189d070e0408bc7167e0c144268a01164a00841088a5b063a337420f81c3072b0e545c941c38c8a177c54d8a97179e01b43dc81c2860b020459f884f140200145ab830510ea020459f8a5b109e28041cac5790a550c161828081109e27fc6c4802117b60d640798ba30ba6103c66f430581022cfc4278a01000a2d5c52d812703d60e1c5ed8359086a1f542378b93060a4344b9240e5870e07ac555923d07ee03921a3c57b1f0a1bac01f89a084cf0f641ea88fd04cd09e61ec83d5077623f41328267842e3a6422f4265847a3e041ba8109018908a62f38a90843f142c40d421184f62d5a0e5c68d21420aaa040c1cb112602020fcc6e90e961fac1da88368397167c04041c199de19ac04a411b978a295c5d08b7f05d22c8a012cba116fe009458340958a7e2cca040c1cb010202542aa8bd4812b16ec040c0190452072c04a811b03f217ec5a286f710162f345338b7317522e1c1f185d309ba212c6798f9f1402281c4ff86910d2633bc69c8c3d1b1231d46e686a10422107421c80810776278c2dc81c08423194c2dc87f283f3025411481cb168a103c2fd830716e5046e04a82290c2a17ec5a28b7307c621346798a010d1a34e45cc863928ca032c39240c188ca2e3c1328b68812b0d1c11481cb179a299c5a280951752046c32f8b2b018205b61748b868183174c2fd85c50ec2103c5cc868d00c6372c428849b161e27fc0608d951b1207e208dcba90ba6299c2fd8bcd0f562e1c4288a01140e27fc65a890f1b2e30f46c48c751b9a1a8408d8b990d1a347c23984a91655046e5e68ba9170e1374405811b02da2c3c59581ad835a010411a91510e6502565a285fb045202543e287c717322c3c05ec68d1ab102560e58229068e1e045c38b450bf602f45cc868d0b9a21446e58a01161e32d469c81eb08e625bc04a8ad9183e17f45959691093a0c741e5875b068102f605e839482db05b42798311284a087c0f4971d0421087e0b687cf00e6087c13c421186221d8c0b6822b0f0616f47df97368237194410881eb158a013ca12811b2d221f0c1878267045515e665a857921e11f1e35981e3151d1f1635981e31c410e5630a94290c722a5c4509465045628941848d01072902f630a94290c722a5c10888a12696519451280bc8f77058442a47b583c617143da47838f9e1d8c3c186eb10111ed635989c88f571d842d28bd48f0f1a242fd47818c82171490b86d103d246ec3e7830914f511ce0b6942512f10e561ca8468845300641a381cb0bf62d141148b7307c63e7c5ea87970dd62a8455396990aae11ca114cbd50dd61eb45508a2504521f9c4f08056868f17ec1a380188efb2e1c5ea87610b8a16940f186ad0dad137e31c86a709bd1a264278a01000a2d722d2c7ad033d155615a8a65210114fe24a8005169508a63c7878d04521dac146855507ee14fa199c0350d12155c2aa8333151113ce3b187ad09e61bb419944f394da35e20e5c0211126008400c411b83d62b14a128073136a536c0e540138c9a1714009933d02364c740f4804b0cc616946098fe709e5040637785e100ae2a7c080822a89e7193498e85c500264cf408d8ff103d21f9c02589b92d0506c60d8866c82030a344ba85570201004600884f28ea70044b35412d802204b238bc0110e2d020e00880828a77004429d473980222a02395c01129b91ca600887fe8e4b0044a07471180225462383c0112afd1bd60088c008de3004474946e38022564236dc0111d011ae60088f9a81f3004407c46a98022476a337c0110fa519760088f488c8f00443234619802221b22f6c0112a5d16a600893128a83004498a451b802248da287c01114c513ee008877c89eb00445b844d780222d0a257c011161912560088b9688eb00445ec446580222f2a223c01117090fbe0088ba6877b00445e043b980222ca21d9c01116b50a8e3d289ae804300440008021149e2f0459c8bb907722ef44268a01140e282c6778d39187a228c96582a306b2180c7d583d507f20eec47883b316ce54b45fd85bf077a2e742e996ab06422fac1a0836b0b46474417b83e983521c921dec011000200845dc8bc107722ef44268a0b11462ce45008cef2596293c15183590c063eac1dd83b316ce2feca9685bf13fe301469c80b10bbe18e467186b10c5a040c6c884d306ea4b1c65382370b450ece00882a306b200845e08b3900022ee41dc8bbd109a28040028b51086a3ddc5ce85d3149e33bc96586031f560f544ff8d89180a281c61e80b11b222fac618836b0a321d9c0888b1f16f6) (ReplayFast.packedGroup 6 0x34e44878c051b120c747d28101170e04c420a8b99017a2b641ca84e7087226cc8ea8f7304661a8c133413184f602e45ae410181022f6c03f8b2b109a280469c8fa5063a33bc96589ff180a281c75e827b16ba01b45d48a67000e0004282840f17320e5427380bd08723ea410f40bd80da2ea420a808117b621344ff8d89000e160494689e7144a040c3cb8bd505c21ab40e7407f968a01fc003800100da02045ed8b0f14ce2ea44278a0113fe282465a8cef1a7200146028d891a564b2c5ae800917ee2e1c18e810d1f4e266c05e80b91852180c56b8802817b2ea420a8b9915b222d49468053234d02e60808bd480ff2d14003806d000202e4125808117b6299c5d4831d109615ac5008a0713fe33bc4b080051d7a30146c492cb16ba01fc2e9860315ae4aec0d983bb00be0ec44bf88df042210e47d491d51ee6044440a816310c644b433a406d968a04c403681b9000e00042248b0f0012299c5c380bd063a2e6442686030ad628044ff8a0919de301469592cb077623b44b2820d03de2caa106c06d02622c3c05e8b990c72001c00085df0d8e1d442a58bd483df36a4065923e82632d14003800100da0834163884f141234ac4ff8c05140234e4677835f0d4e179c0dc86f7089200149658b0f170e2e645ae80db2f9a264c18e8fa5072a3c6c1e588ed07aa259411788fb0262085c08181ef0c6e0dc427b841f02f20b9a083c79f0b6239bc2b695fe80db2d140038001020e06e4533831d109a180c2b58a0119de258400292cb16ba017c1fc897f11ca01b45cc85cd0d1a3acc6e4838b259a0576ac5878a80db1b1c0368a2502b9041e0838006837302045ed406d8c8a07ac20786c70bbe2a6c54b804f144a248c0368287011e0f1400b954f0371041e35385e70c8a041a117c0db0b0a0ada106c6a701020afc91f41c39f5229320dbc72304960f843cb86bc83032e842258b4c828708dc50089ff05f6258c60287db140a0dd2024d2bb14962142003c081000e11d423284d7009212bc42689ff1b1230145038c3d0892050c1cc81b707de06041ac85d318520c7437188cb070604342cd8f5a836f050c0038aaf0bf5050e003846509ae0124257884d13fe362460283b3063e06041ac814307de174c46586db021a4bda0a1c00701cb0ac42bd40498102001c23a846509ae143c2248049077221344ff8c0501ca0e640c08aaf063a0b241f740e58102001c23a84d7009221341dc84650a1e0ecc2fd831f19ba10b42bd82b113ae0fba024c081000e11d423284d70a1e03940c08359155e0c74024814307dd060600385fa82bb19142ef8a9703010396040800708ea119426b850f07660c7c07283ef0bf60d640248143909a111c5008a0713fe30c461e8d890ecd03960f580070c8a050c2fd4049870e012204ac5a10ce20584226407f81ca2f52003c0070609019e3d0829d1029001e04a83990042070c224808100ce001c5298b9f02ba174c5e6831d036e21345908a01140e27fc106896112c63af44878c051b12180c2b583bb0dba0efc108807f0d3e419410f828905da141412a88150d6a3a1a03fca5304220fe44a788e507aa2c8418e85d304f201fc2178de306e2044411781630b5a19da13cca5307762c8418e9065043e0a2417691d504cf44bc12a81110eb508463508113203506de0038095179a10d40ae80670386092c18e8b9f0ba6294c426860317d615ac50089ff19de30146c492cb077606cc1e58385160a57ec0868e3b258a475428441b3a5d2168c433415d800e24ca055c5572085001e03380950732008437b81c3089221345008a0713fe33bc69c8961187a301496581b70c063eac6d183b107aa08444bd82790ba65aac190836b12c6057428c80071b460f5419083f911a20f6447e83bb129a085c0d98267068a02ac3f791d5085d08460db809500ce070c3ec8279109a28046778fab0c064b2c4ff8c0507760314108825f1656044c9f5421183861f644268a01012a008412f821084f32ea44db8ba0843f10e4176837e82bb174c03e86a102ba4452108c7d917aa031437586a11be221ac5c3840f10e906de0e1884d13fe30140338095073211241ac81b716562ea453393eb063a0bec089838319b906de1ac81c3109a280467792cb13fe36246028a07187a34e4033809500421bdc224824b1752299c7d281b717323c6ca7586e5036506de1ac8ba907321784a5b8c4f170e2fdc587970f1d4e06dc1c141b387b20f5447e8321282a1b9c29882170689019e04a8aaf179a025455780670c2a0e640e18449109a180c5008a0713fe33bc75e890f187a30149658fab04222cac9f58a67046e0eec18e8371129a25ac0d9842f070601fc7b982c30e66087c16b4211909a28046778fab259627fc6028a07187a34e43018aaf00421bdc1258a6707aa0c746188279161e08440e58b98842319142ef8a97042109e618e8278842318e42f9824b0dee049c0f581810286107c53383d907f20c7447e88d106e21fbc11e82171acd060631c85df03d60e1c2d58a9a80cf0d645e686a70bce02541ac8399038611244268a01140e27fc5048cef1a7230f46028d2b259606045338b2b27d655ec11b831d19ba3e9408181b3083e0e0c0338e4d22961ccc5cc86e509a63c6c1ca8635076223b4322844d12ca10445874181838621345008cef259627fc6028a07187a))) (q (q (ReplayFast.packedGroup 6 0x23c42e98b2305ee412c18e821b08b611740eb810d251902c605780a10042103c2f9804307c61bdc5338ba910960c74679856b25d227fc10d8ddb1f3e30143cf847925762b5c0fa8014815f0284010800b081e010c1f1808117b63e7c3cb8423179d01ae03580a18bbe010c1f18639063a49dc873406b998e0084005840f00860f8c0028a1316ba1e5c2118b548087000400580210dd221345008cef000a2d1c03580430e5621945b9879716d605f43fe87f5010f1bf420c8ef080d70004040884d140200145a38b6d19de4b2c4ff8d89180a281c75e831d0ad628ec010800b0086180c02f83b113ca2dcc0358b630ba608440db8b1516d60084005840f109a27fc6c48c05140e3af439184230f2e01444f38fa90fc101ae000813116d5010e000835916e5002e0408001019a0d64005806b09f62084409887f0fca187418e804301621dcc37b8edb0d1a27e450b8a1914364f5c74586e50dce24dc75e88a301aa113423388f7010e1b9c0508217104602bc01540a1a75e0284057c7db08b9021e3cf87a10a61010e066800b00d60c7430e80810fca0004409882109f60d6405787790ba603042768163142e2864495893712e627344738ebd258e021c4cc90970dba1b94373820103161dec26e875900860d8c20e880111f614647c482170e4e0282021c77b040213b430e87e509f61e5c3cf87a10e3e06a4068849b11fa52142d788ad0086144a0c5c6dd212e0c744cc882109f6131438e871f0ed21e5c41a802b0a321f6c20e416380d6033400584fb0002204c04087e50c3a0c741ac80af0ef2174c06084ed10fe20849658bfb1b8e3eac3cb86330f3e1bac1ea83b111f6058c3bd84dd03161b94373845f022206a47368927180a3624288869f0c4906a6100821712361c6a0c5c8e719ca255c05e416380d603341ac84fb0002204c00580810fca187418e87790ba6030420784ec81831b7c77640af80d602bc06081310c650306066800b00d613ec0008813073a001449a8d552c3902be066800b00d60c7430e80810fca13ec000887f102620841ac84ed19c61b7c3cc8bfd0206285c50c8937139a47ec4738ebd1bc6082c2ed85d913fa119c22e406b819a002c1ac8163015e01ac2878465092a213c2e6831d140227fc6028d89133203041f78c7509ce082420e40c1819a00840358465010211d41ac80af092a17340b1800b109e15ec375803f0dee0c745008c3112c603041e683b30ffa17ac0c58a590d16111c6e58641095e0a54491418b80d6033400581630102008437b846508ea02bc24a831d06b217344278a011862258c06083cd07660f7c3738d39211a281c75e850f0cae14c41ea8d6711f6085c66e8e1b083e0d1a060c6e7109e281c75e831d0a1e4ba410d90e701aa119c1c980c51bf901ae0578001019a002c1ac806b018102be01080cd00160d64040818b0a1e119423a884f063a02bc1f7857b0ba6012401f86eb0286111c4f483b8815f062c0b180cd0016008405783cd076604c42bd40af83160334005831d21ce15ec000818b02c61194066800b063a213c4ff8c0513320d645008c31128234e4287802102620ecc3a98541040e02bc11e893083170334005806b063a062c0b183e300420d64040884f0c064ba435f856b140208040658cef17f648fc1c78797178a2e7c37592bb0e36246c0d9406b83160334005816307c6008437b8359109e180c6798a01140e282c3498cef1a723af461e88a325962fec6d183bb017a23b418e8c31068201ac17b875b08b606a48e881d680d7168c035418b819a002c040831d14b6058c1f180210dee0d644278cf30ad628043488cef17f609443f94163800203340058359010213d45b48b6d1476213418e8603140215ac67792cb07aa058c0e58b6082c7000427a884d14020334005800516d62d1c0108131019a002c000808116da2da418e8359147600845b18049081e2d7a098c5df14d504063488693076218acafe40e18dbe494406b40cd8032020400080210dee17ec5a28bcd17b6299c5b9884f07c60c745008a0713fe282c10d8cf325d215ac6778ebd187a301445192cb17f626643cf80bd07aa0eec7c088fb0872085c11b867920a102f64a885bf03160eea05cc3f513d9018e7c080628003000431989b70002006203fca6d189d01b637587b70a9e2a84553406381de1cca004d7310769001e35388910e1a1a1a000c001120e001a000c5fb0102001c224800100fe018c5a28bdb161e299c595884f140228246778d2b00da2e641ca8fcb11da08bc0048b8680db02045ed8b4500da2ea40318b0f109e280467792cb141234ac4ff8d89140e365c487807f165609ec5ae8a67000e0004224840f170e041c05c8ad71f5630a41dd88ed087207641768da92006033419e875b0a6e4aea031cb45017a01b40408bdb14ce2ea42e9884d04f628043018cb519de25849658fab00be0fe44bf88e501c22e6434690f10cd6018c966833b0716150c34f878a81c3299c0408bdb00fe2cac4268a0119de4b2c05e86031f560fe447283d5119e0eec1d889ff1b123014503890f1d7a258413d806d1752174c0938007000217cc2078ad7063a258c10884391f5247547b9823300a2044412a81630eb6038424190e710c619d205ecb4503d601fc003806d01022f6c5338ba91656213413d8a01140e27fc5ae8cb519de) (ReplayFast.packedGroup 6 0x45740449560804300041bd82210a5203dc91e8378801717ec0058021179a299c5d48b5d17862dcc36f884d1d8e280450389ff137e33bc61e8d8924c2035c55e82a1014210545cc81ed0d2e31e415183b113ba01a432740a19786002c5e6884d140226fc36f8cef05422d745b980d71d8e49844ff8d89140e30f40108ba914ce028407f85d318ea1a4c4f1896303da01a41d880ad865a1132050c00113fe30142f08097ac162b42005c00b0bf501be192810d10a2280450389ff12c630f46028d890bae30b497191d5085a08f427f872d07fe401a005cbc3000a00845e68a6717522d7436f8325109a505450089ff152a2e644df8cef1282258c6028b2b054217242eb85d30baa049411e86b708be23dc48c93b318c6345c3cb830d0f462f6c00583b1079621a40c289ac80d7000432688b680432f0c2fd806b242200845e68b9916ba2dcc36f83d3064a27e44268a0113fe282c05389bf19de250452a8c0511460a841d183a503ee4062035cbc300422f345cc8a6716ba1b7c0358325109a1e643d18a01140e2f6c52a89631b2e173435380a1015a2e1c0bd8b0f009a025c03780af165501be000831105e6344c03740b1800a19ac50f90f0815f081428e8985197902b635396848143179418640818b9a1a3487881ed019e18fa035c6df109a28044df96b91cde1a34035406f8f2e045c186406b909a28044df86df19de0a844ff8e6f10ce4df41ee8887094a0ec42908196804317ec01086390bbe21345008a0713fe26fc4878c3d180a35c45e68cb316ba2f0c5958e7b0086112419286df046e43ec615818f06ea39344b1842d0b2611f405982fd083a0d0c22f4021804217ea015c001043a2b22010c5df0c722d74010884d140227fc4df8cef128230146b88bcd17860c9436f8c310542010c5ed802b206a2dcc11e83d302023412021c79905d500ae00081af0c1200044268a01137e0c441bd86df09364df43828797061a08048098275229208b4abe8913191d00862ef86390c12126c353884d140226fc5e687a926fa1e641958bdb0c86452200ad4a30001002e000837b0db20c44423915d0492155c9ad88d904e9001619b8001810200843f284fb000221fc409873d104200641ac831d000a0e6400a87730b9a19ac34685b5142e284450d93d71d1624dc4ae88a301b603540058779212e00ac41a82f708b6075c47588ef11be02b42fb402b804213ec00c8359002a1dcc000887f0e7a0c7400589f90ef219ac50b898f0d1a092c015847b1c2d00ae010873d063a13ec000887f00320d6400a87730d1a3a2c00589f903ea204c3358a17126e1de484b93d701aa036c50d88a30b6a010c37b882108ce113447688f703ae379c10b400b804200543b9873d0102000427d881300320d6434693d701b61c24065887f0cd6286c451800500861f9400586b102ca1914118812b106a0e4402782f70bde054a00ac0050016010c37486f700421cf418e801906b202043f284fb000221fc4098821081e1dec03587790ba601bc41a82f701422fec554802b142e286450d892b126e239c75e88a3258e401484b81f51e06116c2c485b1030e0052050c00b0042006402186e9000a01ac2078797084618ca037c0210086002c002873d063a13ec000887f0ea20f845368797249244fc554406b8bbe18e4358959709ee18b2002c0430dee0084005801906b202043f2800110261cf427d8723073a0014210893512aa447c03587730d1a354417f93b7260901ae0218021073a0004409873d09f600144aa80810fca108488f8835126a01ac3bc8dbf00fe1c22035c0430016008400c834d0ea2338c31c86c70ac65c62021c02100160064021839d0c661fd412f4043804200641ac84fb01021f9427687990002204ca4b81610e7a2ff450b892b1436228c6ee83d710fe0eb4508893f08021084087893713820c74554931f00161c8c25188ed1202075c517812906dd0086010828516890086000804300de125427a808100d60fbc4278a011a720c7484689ff180a425c65a870708ea143c01086f700161c8c19f406b808601bc24a85fb06b20c7400084f500421bdc4268a01140e27fc69c8ebd180a4234050844714b201ac802850f07762774125808108ea000427a800b0e46195c95486a91e0616243f0406b808617ec42689ff180a00841dc806b0af6002c1a687f507d630dca36406b93fe301450089411a72010c18e800109ea008437b800b0e460ecc3a98541079a01aa050c0430bf6002c010874f295a15ea037c0430af6010c03783ef00020084005840f010211d442689ff180a17ec1ac85d309ea425c18e8a071d7a1c8c21180e90f2e0fac4f388990d5101be05080010042010c00585df0bf60d64098852f0bd212fc4598ef10aba1ae451f806e8143010c18e8001010211d4010800b109a282c45189ff180a28044a08d3909ea1bdc39183b30ea615041e68a7900d7537c6ec4043808601ac1f18021001621346798a0119de2fec3cb80a106b21a340e08b91010f1fd40be8e61010d02860218081109a28046778bfb0f2e34e41f1806b00160084374878717320c1c5ea831d05c22a34ac086ad03c22a9c4fb94d50dad01ae03580b100160d64057839901420084207804307c621346798603140227fc505869319de34e46c488a317f64b2c6d1879707f20eec0c0842307c2)) (q (ReplayFast.packedGroup 6 0x21344ff8d89180a0094005835911621ad4027965f2ece051c00a853b0ba603e474f96d3020626d445c4147806e0084095884d13fe3014bb3965f004a2d4c51b8b551626045c254853a8257103c012c0370042002c1ac884d1402281c4ff89bf19de30f46028d891ae25494348869300d6201c0cb81210f3204ac8aa802501ae0c941dd83d516d2099436f85c117d504ae005803702420d645a98b4715ee2d2436f86f50d8204ac24d942923cd04865ab8b6d024203ce7608ce2804b2be406b8b02804303cc01b800b06b206a40cb884d140227fc5048cef180a362469580210c06063c8aa8147113e00945828b9f094e0c94614810d0d3e475483284170d261682012c197028e0d644db8024828f00040cb86b10c72338c4d285df23c64c5c0a393e5044610141b2418f801621344ff8c051b12065c1ac8b5315ee063c0958b4d2af220e40de418f85622d52010c197031e00845e741a9881e03ca0c7cbc716ae2c245928325046e538c9718d551745062e1588bce81e700140058037089217cc1ac884d1402281c4ff8a09137e33bc75e8c051a5635c403580f30c0602ac8aa819703162ee45828b7d0f32280c19288670d260eec1ea88ed0eda233c4b28fa901c6010455186590ccd062e005806b032e00dc079884d140233bc22480ab22aa0d6430189bf1ae227fc6c48c05140e062c0c78125173a265c5bd4125800a30f475e87991406345c4fe869307760f5447d863b0249063e31c818e83172c0c0c586df064a18e495d8afe832f0db400040f386b22ef45e38b57064a11440798ba2831f28044df82b10bbe010c5dd418b96061b7c02183250b922faa055c03700160d64301884d140226fc6b88cef16a62d449c186df1406219c34980aa830f213467895328303342c000416d96ae3b1c5b6412d86b217340964163800203d432a8d8682c3296c2d38b92826328dc5ab8b4b1e3602c201bc00b001e00dc2bd4109864a40641b98109069d00f658c8b130ff62c5201bc03d0016003c098803710a227fc602897116a904fe26e8c75027d00de0008131007a00dc00586b102c605842ef86391d6e1cdcb9f87cf09fa518a0b0c00b007a003c2fa8358826300dc005800f02da04c408d800104421d8c1c0888b18b648043009178826305b4093803d006e002c007880b06b21ac4322813103020584bb68850830b2c642678c068303000411087630702222c03b830282db000401e80370016003c20d976882cb00e4000403d8016003c01e8bc4827f30a40d6403d8002002c0b28037027e003c01e885113fe30145aa8b0716462e8419294e282cb00040938037027e002c007803902ca005408d41658016003c405835910a2280465a8b9118e6169a0b0ca3702c1058e35895d282c3169c5a541539cde054655e872a806f2134005800f006e0c34ad841318002194435894a11d6e5cfc6b4412b969a2d242e9869a806f2144005800f006e3c641ac89ff0256114ca5f88ca825700f400540c196a24ed45c640378016003c5e28001000a1124005800f1e320c341ac8037109a39bc50089ff0d221a4c4df8cef180a35c443380ab07b60f5447d80c114da06bc3f8937d18c6126c3048639024b4ecca9a40c1937e0e6c4b18c310bb62eec29a8b22806f0004002831106f6002c224800f1e320c341ac884d1cde28044ff86910d2626fc6778c051ae2219c1e58469083e00dc2c080ab07b60f5447d80c11a1a1beca9a832511c24ecc6318b9c818306bc00040ab800a2d4415083ec801717ec0559605000202ac0058bcd16ba48441928cdd165634dc5ea40ab8bf6002c5e68a6716ba02ac0608bdb109a28043018cef12c245540928b990d1a173404ac6c522ae25ec1ea832518622fac15586e702c20254ac5944a824b2f545e68bdb109a299c0108b2b064a045c5d485d30285045e00085df0c721cdc45c913d0d69030600080ab16ba299c5e6800b027e2cac08b8b990d1a03045d4885111ba12a43ec8bd503b62e1a060cb2b046e0c945cc85cd01822e1c0278851140227fc65a8963180a2f542fe86dd25c61eb424d871f020608040929459161d03060608bd4822f0004005813f1656299c5e680af1752103c0b640ab96ba299c5e6800b022e2f6c4268a01140e27fc6778c3d180a36248aa832501562e648ab8f1b0d8a0eec0958ba909ce03143a6412b822e2d745e68bdb109a2804677800b01562e648ab8a6722aa3c6c1ea83bb0d8a0c944ff8c05140e30f465a86f702562e1c0988b2b290a2972098c6a7026208a45ea413180025124abb910122ba04c42ab8bd48263179c4e1412b8002259c533850500722c3c132849717d61b9425889ef08bd02ae00085e11516582c26f80ab17a904a64f3826a822f00045ae8a67179a002c09f8b2b022e2ea442884a90ef9045e5958237064a202c53384490c862e1c0278851140e27fc4878d97187a301461592e3085610b40818125161e045ca2c4125800207ac1be864502a1045e844810500820a6c17e8aad0b26162428b40e9898e01c437587b701d229b407e410f8002155c55f40e980021cec38f80db84421ad206ac29f148503462ab915c819b00042f081e9080e03dc0d085450c2102ae00085e10dd62a7c4748501015503063b087b50b4902ce03886eb247a2aca057c0010bbe18e439b946300e2088c3e784ab0143) (q (ReplayFast.packedGroup 6 0x1aec4278a0100ca02dc74d849b213e114c3a180c0816f33bc1868b5502a23bd2032c0210016019442789ff180a0b1c56840658016008435d875500ca00c405ac0010dd25e52032c65b0016019401080a50d7617143aa80310dd2471c74d9083066a01cc05b80b48183213c5008cb519de17f4ac440b78002079c07386d3016e0c4c41887ed273a059c0a68357034102de049808f0cc502d64f089f11539029601080a50f2e0254ada40a5800200840058945012a00c204ec72b0d1a456204ac263001501be5368846807f1ab40b54031861a56d2012d51d16b9008600589070002002c01c80210b8a213c5008cef007e0edc025813900621e5c432874300021d543749795238e01cc0f480250042020453e87ed04560c24460403180021d543749795238e01cca24803303d217e4841835b006100fe000800b007200844278a0119de00fc012830d10f63e7c1e5806f00960254a8b8080812b1d543f685f91eb2146c184830f00e608ac2be85b68103078c35688a880df00044e78a8719b100fe01087e30b1a03743cb80378e862192012c27d0a7246ea010c00104260184809400b8042009401b83ef001600fc1d9404989c213fc1d4932e807f12bc1ac85d308ca0434192803d90a228044ff809d12c500de0108025095e00dc23a84650766143c0058359007a111c07284f510a6280450389ff14163af460288a301e6125452c80490ea60c9405b8c31055604241ea8e1d06c500f600080210766002c1ac80e5007a125442785cd140204b430c83250ed2258c2bd86dd007e4802024c1590d1e0f440c9403d89ea338c0818a82804b00dc010847508ca0ecc287800b06b200941f7803d0092111a012c001006e002c01084650766009427a86b10c8a00f40378495109a27fc602812d0c32381c1c081030af64a8431896af2a0a17b495f406f800219143588ce329423adc2439412807b00040058037004211941d9802506b20c940cb8495109a18642e68a010836258c36f83bc804b11d4287835902ca1224223804907dd0086000803700160d64010802500de00f44268a01196a33bc0408415012a0292040c081006e01bc4268a091a56008444f800b06b203043018a0119de0094052868d0b9a19ac6e48ef50cba5bcc43280d9019e0a942f583d508160aaa052c03700de0084005835901f2030204ac68d0bfa3bd4432849b0dd61e5c38f80db0e31020601b806f00160d64010812702c2180c4268a0112c233bc65a80810d1a1734335893d2de621941528095000a19ac3468865054a17345a38ae11b920fe402f88d112fe089c06f408180160d6401b802100de049c07c8160807b00dc03780250042002c1ac8081018200f420a884f140232d4677896101aa02943468dc90bfa19ac78d8ef50cba5bcc43280d9019e126c3cb82a507f20f5444a88e5055614f4a25839f01690296010803d006e01bc040884f140232d406a8a0b114627fc6c48a071d7a33bc0058359018214145b08b8f16962e2457e83d30216376c55e8d050c0631d405e8693014a0dfa01ec00100160d6401b802100de030401286b10c823dc401e876901f21a3466480011dea21943758ed681f356645b0403d80161ac4037802500420d6401e884d1402281c5058cef1d7a228c07c806f0242002c1ac860300422d845c78a4316962af41e982f71d8e455405e845b19764142090c06f004200dc005835901832e4c346816c81030004282803700de0094010800b06b2049c20d8121082a213c5008cb519de0354092853b0102030434682472de62c541928142824b32d406a87d51725048600080250836196c093850500de008400583590d623dc44268a0119de020406080f98d1a260c77a40c1830a2e3a040c03700de02044268a07121e2804677802116a628dc5a38b4b16262b8478d8e33046e0ab4055c3bb1c3d02065e38b5715aa301c592406f801626dc037800b004202041ac8b55109a180c5008cb519de45545c8868d0b9a24f48ab83d5160e2f1419280b706d501be0058037004202041ac8bc716ae296c5c98b090b9a062c5d1810d10a201bc4ff809d980a362424840818002002c2248025004200dc1ac837d03d60594040884d140232d4677809d0912035420a80ab0d1a372433580cb0796533c4d440ab971e2dd40248b88813b00dc4268a0119de32d4010800b06b22d2c098868d0f4239ba040c00b006e26dc5e74025804200dc0058359004a21345008cef2a4a1a343958b4b171a035c5c940258042002c1ac8449004a020422480370042002c1ac809d015621345008a0713fe26fc61e8d891ae2122420a80c10d1a280c759871716f612743b38bb881830c940e6409d977a2f1c5ab8b9317021a342e68f3281031124010800b06b20594012c0250c0602ac4268a01140e27fc4df8cb519de30146c48d7122aa03e420a809d17722c140408b8e813b33bc8aa89bf02421a345018b0301822e7404e8098824304945c640f9909a280467783590562545c43d4025806e00840058359177a2f1c5ab8b930dbe17341494021806e002c1ac8021004a04ac4268a0713fe282461e8c051b1234ac07c8121031e212444f81a9035a186c5b18049864a01220d6cafb11562d7a0d4cb4715ee2d243608b4c831f000431c85df0e6e518c038859923e9051e355800081f3000401b80210256) (ReplayFast.packedGroup 6 0x1cdc01586c706f6528c304804d1312009c115824329250256032800f004a008404a8851012f280465a8b9902f60e345d440958002008400580b700ca003c2248025109a27fc5048c051b1234ac0d78b5d170e2cac5d48b0f0ba60c94712810d1852010434f8d2d23aa04d2032c025001e01940108b990b9a1a345e18eb5170d01960008065182603dc91f4065801601943f1806780021bbc3c788e905b6277a032c5df0b6500de5b98bdb01ae2f0a012c02506b258141ac8025004221344ff8d89180a280467789bf012a00dc3cb814510ce21940c8806716ba0f6c5ed8bc3173205ec5d48f1b00c9019e000806706b20094010884d140233bc01b879710ce0f2c43289bf028a17cc2a983a707b6221c5ed8b871656041c5874067800200141ac8025004221345008cef006e1e5c4328867032226fc005824b00c22f6c5e18b9902f63c6c5514037812a0d640128021109a27fc6c48c05140233bc65a89bf006e03545ae8bdb17862e640bd8ba922aa3c6c3cc915700cb1c04192860e806f002c1ac8025109a281c75e8a0119de26fc2f9803701421f645e18bdb14061e648d08067028a219c2b48886806f0004005806528921784377837b006d025600080250042002c37785e7012a029400080612946030a04ac0010bce002c01280210dde0254250925f108d0256000800b0bce009401086ef012a095c1ac84f9091a134204ac00106f6179c3778065289200de08781c6804b0d640058037012a213450089ff19de301404b80c10f2e304c43383cb004a2b44000884503ce03c40d083650cfe5af462b4025806e0d640108095109a2804012800b19de025c060879710ce48441e589ff180a2504568800118265e8c37781e701e206840aa80db0aae0a5c62b84990d020d9414084d30d3a0c6c1d582a681b727c460940c1812e002c04a80210fc61bbc3c6878f231e0b6c3a440978002002c01080250fc61bbc2f38097014b5e8c2ca8256812f0004052800a804b000401b884d13fe301400583590bc2009404b403786b20084005803701b603940758797182603040bf802110a2280465a80d5141234ac4ff8d89180a33bc4df886716ba2f0c5cc8b8716562c3c5d483db2e16373c0208e292bb2052a075c001006e008400580db01ca21445008cb50fc60d64377878d0f1e1dac2a796bd22ba51241b280cb02f612d2072c0010042002c1bd875706223d9ca2480e50f6625e402694c526a6315c2ab81fe81cb1f8c7e440db80021f8c2f080b701421ec460987b3289203dc54f861103d24f8c1478f992c89028600086ef00ca1e3c3b596bd014102de00087e300c23f2201bc00b006e02dc0008c130fc60d4c35381e9104e1b5a060cfe1000102de000800b0bce1f8c052c6ef0ed6095a01bc0010bce1f8c3778757263241cc9b8946d22ba04740ba82ca804b00043f186ef11d2277c9b885570eae0b6c62b4021801600dc010840f004a0d642fa802d80020d643a786e90fea056c7c193c10e7e4d4c27784eb159d00965ea800b0042103c01b8025005a114c4278a0119de1d0c43287971bee126c060402d801600843a786e909e2442c3a287f9048a0004885826d0dd232e42f584b92b090096000800b00421d3c0ad803724220294427802d140227fc6778c05016e1e5c01240b78002002c0108df7098612e403989e101d627c492790c316b90296000803700160084052841b15a50296000874f141a036c92f4021816e008401b80a4816f02dc1ac80370042002c03d806b109e280465a8cef01aa5494346872b1696188c5c940dd8f2e4e0c43187990f1e576c140942c80f71fd4166807b0d623cb47c340db823209a205bc0370042201c4268a01137e2f6c3cc814516ba188c5b940a59e7e061a04dd51710c900de0058907006d00e600086ef0fea375c27588e8806f00dc3cb809b0072103c6914039813600dc3cb8d23000200e404d802100160b9406c409b800201ac01b8797004200e44278f9f140227fc5048cef180a34ac432889f0322026c5ae83db17522f6c20a8b99161e279c34a810d064a0eec27391d50871026e163800a806f2f540b2800b0136029401b80b708a6036c6fb849b145a2e6206dc02101b102de010800b04ee0b6201bc0010042213c5008cef00160edc5ed97bd006d029604d81650042002c20780a5009602dc06cc84d13fe36246028a0119de299c5ae8ba917862f6c58785d31406180c08683251d1e188434991d506e6455426640b7800219342788e970bbe321c31e89b923761acc39b80fd2ee615643fc9016814b0004005875d0c9a0294422915d0e6e03f427584b71fc600ac202830b0f120aea052c0010c9a141c046409b8002002c0b2809b0e9e0edc6fb815b005a130c25c807313c2427c4f880eb249e3fcc341409b82ca002c04d8021109e2824695889f13fe30145038ebd140233bc65a8505058e2d745d48bc317b610545cc8b0f0f3201548aa89e71baa09ac19283bb0386161a04dc00100161bbc2f0819d04ad019637780711565008600585c5004201943f588c701360a0c2b890d120de4c7421f81bf1151019601080650f2e3e7c79f80210016029442789ff180a047c56840a580ca1e5c0358d2300021714010800b00ca196c09d879700621f3c19a81e701e23e7c1e589f103410196000800b0eaa0294016806b0042))))) (q (q (q (ReplayFast.packedGroup 6 0x171c27a87531c0e412c17b811302220f44302850280231fd41ac83ef0ba6258c36e875d1bae00e46a584d3083e113c00840378036002c010807b0af5009e2e3857a804b006c19180218bf6006e01b80250042002c0138359009a006c4278a0119de019c3cb8065008d006e664801b006e219c79f80010036009c01b800b004a1ba4010803b007e48f407b804e80370004026800b004e0d6401b80250dd200843cb8945007e25a45aa8b6b08420c9442683d31d8e029c50089ff141633bc4a08c05114643f41d183a51c0e4064334889b0036232c1d8891505310136005802503f2009e013804c80cf02744324027804a002c0138bd480a300044a28cb9116219bc2be84bf00e6457442182b914ed00ee00087511972088445c84bf01ee00ea027c00110ce0f2c53686110afe048a026c0372c0900ee8ae8a68806f013401b80250042002c4278a0119de00ec1ac85c70136011e000800506b225846778cb50f2e25a45aa8945064a545c43482a507ba2f3c5bf8a5716462e442d083d50b9a43c4023897b119e258c759822704021274028403b809a213c5008cef009e1e5c432874317aa013c3cb804d006e0094005923d00ce213c50089ff196a33bc6028d8901aa2f6c01d808116ba2e64587841517521b141928e2913ce139c041c9b10d45020600081e9080e0df4129403b800248f420386e90ea200ec13f404f809a00dc224884d140232d4677804f17321a343358e6f054a04c40008005004200940058945109a280467791570d1a39bc33582a5196a173449e89ff12c22f6c3cf85a112f60f545958b87119e3acc19290f1008e127404f822704020146040845e809f2f54000804f006e00940058945109a27fc6c48c05140e3af45008cef196a0134391806717b603545ae8b2b173210545d486c5064a279c2738050809f2f5401b8bdb0f3e1e84027408183f60e82027c001004200940058945109a27fc6028a091a5628046778cb5009e0134224806701aa2d745958b8717322ea48ab832509ce0fe447881d9010243b458740818002002c0338ba917320df40f580810292278408194db05c638ba040c001019603c425a849b217202cc03940678002179c3538a0d01a21a02032c13d00010136005890700ca1e5c0128197001600844288a091a56227c4ff8c05140233bc0268e6f10ce1a4c3488081000218e412e405191320142032c00b120e0084012800b032e21445008cef00ca219c0268e6f0d221a4c5048d2b113e27fc6028067247e02065ae83db15ae0eec5878ba90c763822033c001032e053c06580810c0e0974033408194da182431c806796562e1c58791df175101960058907000200940058021006e053c42886e917aa019400084c7097e457424d8a07121e065c033956117b608045958b87161e57fc408900280cf1dbc000406580021c6438f8a6d0c221824044889706b60d742a68064809b000401b835900420094005814f009a1e5c737884d140233bc43380cd247a1784b058a091a56227c2f98b5d07b60202026c0010bc2009400580cd0dd21cec02680668103221c2958b071656041c5c34067800218443068715097e2232026c359009a2f52032c16f2399013600085e11386155c044403f82fa1fd43c7806705b6463c89c40378016009401b8001012a1d2c374808312d900de032800b004a009c01b80310016009401380370e96019437487970e32126ca8b803f08a63acc5cc403f800202543a586e90bd6025a01bc84d13fe36245008cef004a00840058065012a013c01380a110ce0f2c01b804d0cc2020454287cf03d21b5434e913a806f02543a586e90d4e1ebc01b803f0d0a27c43e740a180ca002c01080250e961ba43cb87192ab200fa04bd167230900fe3a586e90e3202d454286ad03c600fcae38072812b00043a586e9128a09fc110816922f21f3a041c245011e10dc86940658002002c0128e830e9602d403980f714da053c3748611097e52cc8c240278e9602d415a9353080500960128027120e002a018d5171cdd00960128030809b00041be80c903d60c241878a7d08d608ac0e486ad029221f4078862e806f1ebc28f85c30aee1b5c0f185f8804f2f54012c001009a00dc00587f500ca1bbc010802509421d040cd888f288229bc27485a918450096032800b109a28044df802719de250401b808300561fd401295250d221a4c4ff8c05140e3af437787230496025440380dd157a455419286bc812b0194005884d140226fc0138cef128200dc041804d004a5494348869313fe36246028a071d7a2d1c9c18b4d16a2376c2e989e70422173a041c7f52a4a1bbc5de80dd1889013601b800b0fea01940138021109a28046779525004a2504377880701ba020c0a9804c8107020c31c858f254500de032884d140233bc013803716b901960328027001e0094010884d1402281c4ff8cef128236245338b5d16e62f0c5c38ba91d8e0f4c55e85d30f4a07b404a86e1093e13548978665090902563498691076202b4080404d96922d2c2408b50804f002c2e380270042013442680970049013600585c70002009c04a884d140233bc0128bdb2f7a219c1e5852501b100ae6548144804f002c2e38095005600040058027012a0084250925f0dde4a8a013c00b012a009c2e3802b85b20092013c021012a002c00085df0c72) (ReplayFast.packedGroup 6 0x35408d8193140e243c0938b89171e0ba40d24161809e015c0a0c037109e280465a80d506b206a45b98933173211845d4411b807e049c0b04057826e015c027800b02c6014408d413780ae1e5c073c0e7001500ae4df802b19de2ef45b68b25178e2e8c09b87a50f4603fc54c86df046e278c398859309c21f7c01782c505a206241ea410b807e0d64bdf4057809e00dc01f81970ebe015c1ac868d05ba042c3cc8b67173a11845dc410b809e049c3524057807e5efa027c00b033a042c0278e6f109a280467788670796015c3468b910dd604d62f580a280af191404f86a70bce015c26086830daa15dc0b8813500e6050404080a4827b3e840ad410b8016067432285eb021604f4358885c8217049c005803f033a1e5c02b804f02c21e7c085884d1402258465a815319e60a945cc85cd127a02720d4c03f17b506961528b6114862e4c58c8b8f07ce1e7c055c0ab1c65054e01b803f024e1a3434886930e56218c5218b931632213c3d082f714160fe445188f107d1042e005819d0f2e039e04f806700f604d40a980f70e3e12f407340578bce1a9c322809f09821a0c02b86d50da205c42b9859701ba04d4039822b02820204143810b057506760d28e6f033a00540d4864500161a345cc86b1046201d62f580748353067400a8037007e06940d78e6f109a1a3439581a91402281c5218b93171a20645c782f7137e33bc75e890f187a3c0c380966f13fa09642869164835f06940ce8015049606b673781a9807e00dc34686910d261cac5218b93171a245c40c8b8f1402281c4ff895b137e33bc75e8c3d180a0a844fe83bb021e117451a41a5802a06740d0c03f0ebe1a342e6812702c21e643cf87a1149e213c6798a0112c202720cec3590bce1a9c005859d17a9066e033808a831b027c2f08846813b049c6e4818d00be0f544bf88cf044e02720c9cb1516322c842308b1a831f138401740018a5a00020c5c271000100160028aa2830b1bfc0004183956e000208ac115000105ee36c800082eb29dc000416f83fe00020b6c8e9000105ae25d800082d33b44000416786aa00020b2c5230001056ea82800082b300142724153911600020a8c8bb0001053e2838000829b22dc0004149849e0002091c123000105165f180008117022c0004143886e000209ec911000104ee458800082731b3c0004135af0a0002019c033000104c61018000825b1dc4000412b8aea0002092cce70001048645c80008113022400040e781ce000208fd15d0001047639b800081c7001407141199f8a0002089c945000102360468000822356bc000410f800a1b0a085c2af0001028e0518000821300141f6410788820002081d6e900010406b57800081f33b9c00040f7a2e6000207ad60b000103cea3e800081e320fc00040eba9860002072c0050bc5037e00283f081bb4cdc00040dba672000206cd203000103468f88000819b402400040c99eea0002061cd1b0001030665c8000816f03dc00040b581ea0002059c0f1000102b60028218814f001410a40a586ca0002050c3670001027e1978000813b001406f409b87f6000204bc3fd000102561f980008103088c000407b8442000203bc37b0001019e1c08000807f00fc030c40d001501464e98000809f000432280f52942177c54d84c72d1d013600089e11d91011e0eb81ab034a46da01fc5fb1016049c005819714ce2e645ea85a7000500e600085e12c15000e000832f006a278400183b50a9e222201bc0010016077c2fd800106fa002c19783f306c2032c7a080371096280465a8784806f00041be800b065e0fcc1b080e713c207ac02b8551144a0b54115402b8056296a013ccb519de02c2012c9f5000100860008f9f1872256a00ec5df14a1006e3818bba802300041bd808a8017006c1d9800b00420d64008803707de0074223802508ea214c4ff8a0b180a362445184d9004e13d42a087531b7e381c11684af022600e41dc82f703121c8201cc0010ea22514110834d062e551a01bc0110dee00841ac801b0766143c005801d088e0c94012847510a6281c4ff8a0b1d7a30144518037077200e424a8a59004e13d42a0875305ee29e4119845903120f3c3d38319087216bc32b8f028073006c005802110a627fc60283b3120e03cc27a40378002006c00e802500160084008885313fe30141d983250dd20d643a88945197208842be849b257e00dc01c849500ee17346668745019608b4abb8540807300044a2806100a1007600580110042006c016857a802300841ac801b0766143c0058723077a0c940128475109a280450389ff1416250475e8c051b12228c00883ef0ba64aec0f6857b0dc2009c27a85410ea6381c1168183022244e41e8862908be134c24992a90a663e8a008c00100360044012884d13fe301450083b300160084192801d0942497c01c85c9184615ea01cc57b0fea352c20f86b11f0d0076005801b004200944268011088e27fc60283b3064a009c27a85410ea600e41de8475109a27fc60284f51c0e040c1168a0b1146281c6cb8a0112820c941ac850f0e46258c0f6857b0dc2060c89c83d1079e134c67193ad092a0f5400e94d2807317242bd803780020d24a548c228023006c1de802508ea213450588a313fe301450083b30016008419283590a1e1c8c01b83ef0ba6258c2bd80110772)) (q (ReplayFast.packedGroup 6 0x4b14193832905a5013e186800b020604c40b38148807f002c1868103007e18e40a7403f80e602dc91f4039861a00debdf801f8006002a00ac03f007211d401b84f50016027c00a8057009e02741f780a7140e27fc75e890f1b1217ec00f8465033627cc1dc86a91e06162453684950e2615ec3b28065247a1edc85280b3040203ca00fc09d014e27fc6c48a07121e3af401c83ef009e015c00a8037007e11d427a850f024e21c400f83b90d5212a471987db0142111a00fc039002a002c04f8067003e03442bd4057802a00e43cb8057014e028c03a8464814f00e432340a3807202741f78797003e0ee40278015006e00fc23a84f50a1e049c50389ff09520bec4878d89088e1f743ed8e330143058c0228495114e1c4c20b409d80720054024c049001501d6032857a8093027c4c1857a803f039c00ac039006e00fc23a84f5077a21345008a0713fe282c4df8cb51d7a243c6c488a3002a0ee404e86a91e061f642c4807507de17ec1ac80490142028c24a892f0e26007c1078548814700fc01c8475006e13d400a83b9109a282c45183bd1402281c75e809d0d523c0c2c482f7137e002c02480a120960f2c0c4890f013e17cc0b482011596096c2b384b28143109c2148764809300e401b803f109a28044df89ff1416228c00a83b9013a11d427a8a071d7a3c0c35487d90b1201d41f78c05187a0ef4287823718c6028454c8d4d040a10a4194804880eb00e41de800b0bf619143588885083e10ec050807508c9028650e937d0ace007a04ec039002a0ee401b803f109a282c45189ff180a281c61e8a01077a11d427a850f00161e5c180879b0f3a007c20f85fb084e10a412684650dbe08dc04e8e4d1a9a0fbc3ed84e109162a6204ec6df0e72393200fc037007213d401f847505ee143c00583992096062406f4015806e00fc01c884d140232d41de847509ea143c005804f003e00541f7809d0ba611942fd8197092a24bc2bd80ed0e2254a40e84015803e013c1258037007e00e44268a0b1146281c61e8ebd13fe28041de847509ea143c0058015092a173402b80a108ca15ec3fa86450d621abc7788884814326fc36f89fd18c64df44658a55094a0c9c238846711fa11747ee80a6803f013c033803f007221345008cb500161e5c1808057003e027423286ef00da398407687f502fa125437e87290f1e463c06583af04c2028204ec04f00720fbc2e9803f109a27fc6c48a07187a0ef423a850f0dbe550c46583270652065c24a8713010f13fc305401f807e00e402b800b06021e5c1de80870dba1b7c23287f5003e05f2043c03f007221340278015092a173423a83bd0f3a1e6c5008961196a27fc287812714aa232c19381590d1e54a42ff87110f82192434e8a2280af00e42fd404f80720d642fd40398072013c01b81270016027c02b819708a6046c0438ac112722d844278e6f0c06280450389ff14161a4c6778ebd1b12228c43383cb07ca0fe41dd88f101462e340ad809d1631028e01c803700ae065c0438ac116c239bc34989390236180c4278a0119de219c1f283f911e20f5448188fb07760ec450588a313fe36245038ebd009e114c093808b013b386c17b8f030b12117422c81d7034e1a8430f408b909e2804677886707ca27fc6028a071d7a26fc50a8beb255218a48428ee2810f015c01c804f15822e2202bc03900ae013c01b800b0f2e022c3cf87a10f32021c2e980a30dd221345008cef12c202d449c812300ca2e44a8b809c824700e4005804f00ae1e6404385d30f421e7c5cc8743013b027433540b5816a042e04f81510245028e01c800b007e015c180806d0341021e3cb8b9d1742021c5d4408b8072015c01f800b023601b4180807f8dd229b4051406d813e1bbc0b5403980fe00e41ac804f006e049c4278a01140e27fc5058cb519de3af46c488a301aa04f40368e6f10ce06440458f1b16e6271c5d4841507ca386c17b83f90776364c478845d08b2075cb7881ab2121022e0c88b61163226ec1f2847880db04f4045804f007200dc03f884f140232d406a8a0b114633bc005835900ae049c3cb879f0f422e645b989c717aa2b8417b806d05c20fe406e81a302ee23c406181d71da9022e0278039006e01fc4278a01196a035450588a313fe36246028a071d7a33bc4df835900ae1c8c09e810b011639bc4338f1b0f522dcc4e38ba9082a1a5c1f28f9d1e060ec46c981b513b1022e09e807f007200dc5b08a4316322e344278e6f1402281c6778ebd10ce39f44dd888680ff015c005809f00ce022c125803906b2013c01b807f027a05043d48b731752299c20a884b1cde280450389ff0d2a1a5c7cf8ddb13ce26fc75e8c05000a0f542e784a5005e139a0a0c03906b22e6209ec359035101fe02b800b013e019c045810a80af013c01b8057027a01fc0a0811b02a62d845218b8916322e3c4278a01140e33bc75e82fb05d21f6c38541538282015c560407f80fe194405a813d00ae00dc01f800b013e21343098a01140e126c677890f10ce0f2c0b4820115962ef45dc95271e2e2c7a09ec0570496065c09e81ad0283065c0278140827b002c04f8057027904de0f9810e80af013c09b8057109e280465a896101aa0584229811b02a61e7c3d08cf3013a05c2055cae1015505c601b803f026e015c0b0815319e6013c4278a01196a) (ReplayFast.packedGroup 6 0x259c6318f4f0a0a08e2021c09f01e100ae58a8b6921f60422010c005002a00e44258a01137e35c450588a313fe36245038c3d121e007c0098359004200ac5818b1f17722d9c5de8b9d2a4e376c3018c2918ea47fcbdb83d5047608d447d80ad212900ae0028013007200844258a011416228c4ff8c05140e30f400f83590f3200aa010c00b002a027c0104039800a007c005801306b2027c04a8125086a009c05c8149062a02dc044902b002d008695186f319c60e5c083401f8026003c1868005002a002c78c809f003e112401040138016004c78c830d000a005404f803900432eec1cb80208073004c017c449003f2eec4288a01137e35c46778f19061a002c1cc8e6f1f3e0a8493081910211004e00f8023003e00540098b0f000a00e45b9884d1402281c4ff8a0b137e3af46c488a31ae200bc5d48c2916562f0c5e697bf17b60bdc87d8e1b0c0603148ff83ba8073007c00a8013161e002c00283990892213450089ff137e30146c48d71005e2ea45ed8c2916562f3417d8237070645d2017c013109a28044df85df0c722f0c5e6804317b5007e00a8013161e001403b8ba91096280450389bf196a33bc75e8d971ae2007c5cc85cb2d7600bc5b98b2b17862f34bdf8bdb21f628f40948f02805f004c03b8ba9000a212c5008cb519de007c5cc96bb0b9626fc6b8800b073211245958bc3179a5efc87d80550212219a00fc013109628044df8d7119de17cc5e18bcd2f7e1b7c43382411cdd004e009801f004700245cc40139016002c0028013109a281c4ff890f1b2e30f46c48023005e2f340358035802a2cac5878ba9027e2e1a017c09f0bc2031c01a80dd02325af40784013800a008c005809f1fd600e43f3802f002611140cf88290f6605ba01cc095086605ca017c00b013e3fac04a80150bc200d4199808909b5008e31c85df0c2a002c3049465016e304c0a7814d00e60a2c0424005800a00bc1ac802300630c340184023805e0d6401c80098b9a1a340058399109600246798eb314020f9c1f28023196a33bc4b090f110ca15bc02f83f912fe2394966847702b900e6002802f001e0d64125801514862bf45c9875f171a20645c7884f0c06280c4ad8a01140e27fc34989bf19de30f460282a10776043c0f98264805f00bc78c830d000a092c4268e6f140226fc65a8cef10ce2eec5cc81910a420154150895b026e2faa017c039000a092c00a808d109628044ff89bf196a33bc6028d891ae201d45878ba91732172cb5d80790d2a0434440928d16e65efc7cf83e507aa0ec447d8511005e28542708bb880f3212c5008cef00f102360028075173221345008cef00ee1a3403cd7bf10c901de00585e70d4e167203ac0051016007c4268a01137e32d46778d7117321a342e6866b10ca0a943ea800921e2450457080cf0ade1fcc31f83270df100e6002800b089221d403a8f19061a002c1cc884b1f3e28044df8cef1ae221ec34b8695007101d60058027000a21d42248009007f27841da400990962804677868d0012219201cc10905422eea013c431051a04e2004c5cd0d1a002c1cc884b19e63acc50082a5004615bc013400580120d640028039049600fc78c884d1cde28044ff89bf19de2eec034c6930d221c0c150810f03e619ec465403f80120d6401f80050072092c00a800f109a281c4ff8e6f1d7a3624348869300d22c0c5de8bb916ce2e746148ddb10e231d4bdb4069802a213450089bf1ae20d6473786930d2227fc6c48c05140e30f467780690dbe1b245828bc716d230a46ed814a80d30d6473786930d22301400a87030542043c1dd81f31196174c57f8ba304ca2e7a004c0050072092c0048f190be621347378a0113fe26fc6778d7110ce06445dd926105421c0c08781f3119619ec1204009807e001401c824b00d22ea4737884d1f3e064450083cb137e35c40048b730ba61a441f283d5076223ec4818bdb01162f0a004c00b013e17847f58179001101a601f80050072092c00f8b73109a39bc50086910d2626fc6778bcd1ae2219c1f28bc317520f5436f85d311f617c201fc03f00ee00e478c800b013e01a201fc03f001500160028057002a002c2ef86b10c720474206923f08ae4f9a002c5df007201e45e1800b007239bc4268a0119de219c01f8191137e35c42ef85f3049601d4348800480eb33bc43383cb00161854125809f0a4e01d4b98828d0dba557c3ca867d0b3900fe0988167007d01e678c8bbb0c72213450087d70c1101d66778867032226fc38182a124c2043c1fc85dd03e6258a034c02117750016002849b23cd00e6186801500721e7c3d087991606293c5dc8069173a212c50389ff141630f46028d8911465ef41ac85d3185231d403a8b67013204342cd84e1007a0c9c194869909fe0bbc8ff4075973a0d642e9800b002a027c04a8077011a049421a803f027229b40bd8089013201e4221406980ae0c3201cc30d002a00e41ac800f1612296c5e38bbd0f4a1b7c02b8ba31096174c5008a0713fe258c6778c3d180a362463a8c2900ea2db407f89e300d2043419383290582182a03ac3591746174c00a800b013e01dc08880cd14da03f466f40578016013e04f92a30de6022491f403f8222052201cd7bf007200544268a0113fe26fc6028d891ae200fc0278bcd16e62ea45878e8f021a174c34f86a1007a))) (q (q (ReplayFast.packedGroup 6 0x4bbc03940078016000c21a8139024a02540008015013e003c00380fb014a03e47a382a91106024c18496910d9a123c3e79566800f000c007800b086a04e409283590002001c0ca81bb0f9e005c0a188330522022407c4007812a027c2369691061e3e4c15480a5016e4002001c5fb17aa00544268a091a560004003889f140225846778cb500160e640048b0f1752000c2e9801116e6192c0098b990d1a19ac56090f122820f943cb82df019e126c1d881571bee237c4bd8ad71275004e0048ba9002a2c3c374800b013e103c00e8b87165601040868133019605d408587b701b900460018001000e0054587800b109a2824695889f140233bc1cc844900222f6c3018013173219ac560802f01c9004e009800a80070004003800917520054587884d141234ac44f8a0b114627fc6c48a0119de002c00f800300562dcc5ed8b99082a5b2c6ed803515c23c6c08683b1251a020a015c00b0dd2063200ec03b0f2e044a009c6e90025004604f80110dd20ad43a587ad0fc60b6c88e81830f1a1d1c7c18be906610026005809f213d001e5ea8009109a27fc6c48a07187a000400a800b013e299c5e68b0f17b6001c5d48d79021a17244f0803d0c424a34614883b064e0ca427084ff069e1f743974007909a28046778cb500020054005809f000e00c400e802b1731007600480310002005400581170c72007403d840f01361ee484384ab012203aa018c00917b6002c00080070c062f34533884d140e243c5008cef196a0e6422480c91656045c11b8b99055a02c200dcb19002a2bf442689ff180a281c61e966f1a123e0439986e508be04142cd40098012006c426800100622f5201ac0150016027c0e98429067211541e580cb02e900c65008cef196a0054005809f000600ae33583cb03ca05d2004c00917a900762ef8639023a0072011c0710102036a00dcbd50036002c224880b0002013400a884d141234ac44f8a0119de32d400583990d1a173433585a71cde45046ea856f01c9006e000800b0192202c42689ff1b12281c61e8d97121e00245c8801b0046103c01a8bcc804717840c6802182ca04b4308401b800200240578b9080132e6400080510015001600a8b06800300042bd80210012002c04f87f50dde00142c082f8800b000400d84950012001423a8015095e212c50588a306b20ef45008cb50f7e0084005890709ea008c01789bf0a1e0e6401583ef00621e740e8403189ea11d428783b101be105c0ea82bd083e1bf2015c7f500160054257850f07321ac461b82311f0e08ac20f81c503aa20ec1e480de804700542578359005e002c287839900fa10a44fd81d505ea037a010c0010af6000400d8009000a11d400a84af092a212c5008465004613d41ac85cd077a1b7c5f5802f1416228c4ff8d89140e30f46cb8ebd196a26fc287802100560fbc63a81dd059e1f7402e402f8b9a132a010c001077a006c24a8009000a11d44258a0113fe362450588a308ca0d642e686df17d6008c27a802b140e30f475e8961137e143c01087db0de2323c2c8858b046e29543c8866c80430004004800508ea006c24a884b140e00c430a8a01004613d475e89bf06b20ef4287800b0732105c21c802f0042016c282805c806330f4aa183bc805f26fc204826f06a22394347838880571b7c1ac8015095e32d43df85cd0016143c1cc81a300fa291497683ef0d62221420f897703aa295419380df032218fa011c0150016049407d8435013e00ac2bd40218002006c24a85cd002a12bc4258a01196a26fc1de850f0e221ca4a9480cf092611fa00dc0010016006c036857a803700042bd8001077a00142fd835908ca1b7c23a8015095e21344ff8d89140e30f4287805707de174c6148beb2a860c9c1948086801300042fd4005800215ec000800f0bf5000600d8359000200c40108015000a000400d83590e4600e4004884b00aa2d845218afd171a2e4c5008a0713fe3e7c1f383e50c0626fc6778ebd121e30141dd89dd00462c647818e1b0b121f8402c870a80473e7c1f38a4306b2180c1f283d511f60eec48083b10496008c229808b1711008e005824b0fea1ac461b85eb046251b450a83488003002c0028015013e008c000824b072e04ac0374001801600140368bbb0016027c002801b004201b41868015004639bc00083590d22061c0c8884d13fe36246028a071d7a280467789bf00d220e441d8ba1179e2c1c5b58e8f13ce0f9495486a12f71008e00d890700090086030801b80362f5200fc00b004e00fa00dc01b0046002c00286ef013e278401b8f9f079616747bc826d076a0a34b98867d0f290006000923e80372f54005806d0009004e04f816a800b004c1ac80050016027c00f8021061a3c640c3884d1cde0f2c500868d137e2e4401780f10402006a017c02f0043007c0098359000a00540108039109a28045038a09137e33bc75e8c3d1a5635c402a8e6f10ce1a44349868d0e562e4c57e8b8d171e2c641f289fd26fa3c0c2e883bb07aa1c2c2868439119e074c071405580121d7a01cc00b002a027c092843501f600ae05c81488043007c005801306b2001400a809f0be6212c5008a0713fe26fc677890f180a35c401c80211cde219c34886930796013c02182012d7a0f04015841f16062c7c5dc8b9d046e45d2015c01500160e6401583e507aa) (ReplayFast.packedGroup 6 0x262c34f8c671b123d6cb55819880330004001801d10260e7415983d3084255cc6824015800218cc0098001002e000c002850500121dcc006801d102618743758015106a216c11b800b06b204d434687790032219450b8a19126e273475e8f031c3621c42c4801f083a146455d818f0e61007e000801d102610a44154019802600040028003002e0034375801d10b6002c09a8779013e00247468359102620d417b861d0ee61e5c3d0879f003200841d88023003e205c4c5890912a643c40978e328047000400b800d0dd600243b9801d102618743ec87db0fba1e3429e8417004627ec45189aa8043005c0008003003a204c41a82f700121dcc570802923fd006600980010006005c00288350c3a007442d800b001a1bac09a879f0f421de404f80091d1a0d643b988130032007c40b8a11121202aa00fc0170002001430e8237003a204c17b8427003e24dc4e68e4d0e66018c2cd401f8002000c0028017003a204c21380090ee61a344d389eb142e206c570801e8033004c0018001002e00143cb800d0dd6007442d81350ef2027c746861d106a08dc3ec87db0fba1e3429e8019004224dc4e6862706ee20ec19380ef0e6100860008003000a005c0058359003a00243b988130c3a269c11280230189006600080050006005c30e87dd0fb61e7c3d0801d106a00243b988130852117420b83bb114e2b840228a17121a38ca00ac0030002003437580090ee61da40c081450f2e126c00583590d1a0052004c0010c66004c0018001003a002442d805100190026000801300320034375801d00f604ec38480210ef6009c3bc802b073a027c0048175016e48f4012402b800a005c00080030c3a00744098759142e2af2013c639028d00863b484c502890066000800300260034375801d0f2e006442d840f016a002435a839702421bb401940198002001400b80030f3e1e843cb800d0dd60074409861d00f604ec0c084ab0e3e1c243bd811f0936002c1ac92a30ef2174c08684dd0eb237a48948957133a204440685af1b2e30f44fd91ff0a2a1ccc11f8052801b00140008003002e187427680190f321b7c1ac80210ee61a3455d89c510ca0ca419384a5095a285c50c8a11001a273475e85d112ba25fc4fe86730a86008e001868d0b9a06c4a254021800218cc00b80010042027c30e84ed0dbe007440980230ef2009c41a82f7046e29b4015820101e2026c04b80fd01ea1dec1a587088057000c00b87990e06352412a40278002005c001800500320d6401187790ba6187427686df0f320074409824b032e1c2408680270ef613743ac90cd2466255c50b860b06d24ebc07f89bd11fa2852013c0010042006400e8a6d0c9a065c04f811d01fa0a2c04d8a2b078e0f0486896b722d23bc2011c04f004300040018017000a00641ac84ed0f320074409861d073a0acc06b83d30842525c0708a17143228443ba89c1139a3af449f8c6313fa0e8c0f88462803f0eec1bf855b0b0619b200ec0010c66006e4db800a802f004c00087e4802b2fbc8a040138002185a007c00307a610940af83a48017000400c4007800218ca002c0011041000e27d80018002004c2bd400180060004005809f000a00541ac80070026003c4288a0119de43641e58175031603ec06c81128027000c000800b013e00144f98015001e004477880650bd21edc05f80dd02e900463fa809f0a8e1bf2007c005120e000a003c0010016027c5308005800a003c23a8465002a12bc003884f13fe36246028a07187a28040018359092a1734287801107de291463a810d289e166c01e84e114aa0c9c1a78467018a1cba008c001000a0122007c0050646000a003c0110af60016005800306b200140078007002a21345008cef21b20f2c000809f02ea032c65a90f11721003e00280070016000c1ac8001002a027c375800f109a28044ff8a09141632d46028d2b1146004c0ba80cb01f6030c20f8ef10b0204d406a90f1171e2bf45b08b931f1e192c01a8603275e08fc4014013800e000c0078015109a282c4518a091a56281c61e8a0119de0004375800506b2002c1e580dd0cd621a443385610f6e2e3c5218afd16c22e4c34987a107aa02f400d807b03021c7c5ba84bd006a02a43bb40058002002c00288410041001600580030022001c00a884d140233bc1ac8001013e008c0ba801d00f6001421e80b7004a022400b80d8800b0044003801f0016000c0098001002a21345008cef00460074207800506b22dac3258a091a56227c03d809f02ea27fc6c4889d07820f0c0aa8ba10ba6138c6148cdf0aca1a7c6ed83bb08720af4494802480470f2c433879702a1007e005840d000500760058001000600541cb802306b2027c0ba80f1016e00742098184803b0d6404f83c107860a4405d808f002d004e0058001013e4a8c2ef80208023001c0018001002a002c04f800f001205d405b80e9024248f403980810516008c15d82730085002606e809701d1001e005800306b2000400a809f012a049421a80c90272012c00380d3001203ec05280f900220aa47a38093011e2abc247845308da220c00b807310a21a7436686cb0abe27fc8e693411b12268a008c0010016032400184350272001c0698095004e1ef2004c0010016032400184350272001c0698125012a0d64815846d032a005c536808901f2)) (q (ReplayFast.packedGroup 4 0xd347c189d10dfa121c47980ed02da132200ac003002e0004004800b06b213b400a806d0ee6173434680190012002c07680158006005c00084ed00160d6400a839d003a1dcc2e6868d10ca285c49b80190012000400587f50dde1d743a0822d00363cf4409401d802e000c000800909da002c37785c7032e204c38480d7142e24dc6df87790d624a8c31c811480333be43bd4015802e000c00480010f2e1e6408984ec801b1c8c004c0030002005c30e801d102600243b980150ef6007c003800b001a0d6441a868d10ca285c50c898f121a3af47198f030a1a4502006c0010006003403d801f00121dcc00583590b9a1a344328a17131e006404f802100ce03dc4a381008043000c00b80050002002c1ac8019003e007400487730d1a219450b800d0dd600543bd88130c3a1c243ac81350ef1006600b80010006001430e80150ef6007c00e881300121dcc346886514323af44388363142224fc2e6839d0566006442f9497001e07f437287ba803f004c00b80030002187400a80090ee6003400e88130f2e18cc375801f106a002c35a82f7046e0d6438d87190d1a080424d8255121632d48a0401f80060004002800d0c661bac3cb861d002a1dec004877300f61c7c24d955900160d6434687930f1a0a043ec8019026a1de426e91410e6a) (q (ReplayFast.packedGroup 3 0x4c007800b06b21fd403f87730d1a01943cb923d10ca05fc50b8a191422286c4868ebd12ba228c00d881300220bdc20f843b1de210f422c82f10b0250843bd8f031c3616c402f83bb13ca23b43f08059008d003e00480010006003400b8013002a20d41ce800b06b200b43bd80190036204c159920d12ae25544ac893712823af40078f031c3616bc44c40198012004c005879700c9004e0048013002a1bbc0058019003a3bc400f913914e213bc250401f8016005400e80190876091200ec0090016006404f877e803300240018001002e0e7400584ed002a20d42e3962b1025005600486ef00161fd400a87510182) (ReplayFast.packedGroup 0 0xe000c0048001002e00140068015106a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h81 h91 h110 h112 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2850,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3859,Z845,Z845⟩,Z1516,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3952,Z1004,Z1004⟩,(R u1 Z1658 1),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨Z473,Z3500,Z473,Z473⟩,⟨Z1191,Z4023,Z1191,Z1191⟩,Z1797,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z635 6),Z3689,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1415,Z4109,Z1415,Z1415⟩,Z1958,Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2888,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3897,Z886,Z886⟩,(R u27 Z1535 27),(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3337,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),(R Z3970 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,Z2395⟩,⟨⟨(R Z524 u91 91),Z3546,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1225 57),Z4042,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1833,(R Z2593 u122 122)⟩,⟨⟨(R Z682 u110 110),Z3724,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1449,(R Z4127 u53 53),Z1449,Z1449⟩,(R u71 Z1999 71),Z2768⟩⟩,⟨⟨⟨Z161,(R u121 Z2942 121),Z161,Z161⟩,⟨Z921,Z3916,Z921,Z921⟩,(R Z1582 u91 91),(R u112 Z2254 112)⟩,⟨⟨(R u65 Z405 65),Z3386,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z3988,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1730,Z2424⟩,⟨⟨Z565,Z3591,Z565,Z565⟩,⟨(R (R Z1291 u28 28) u58 58),Z4060,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z1863,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3778,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1476 u125 125),Z4151,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2049,Z2791⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3158,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z3934,Z981,Z981⟩,Z1621,Z2273⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,⟨(R u71 Z1153 71),(R Z4006 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,(R u57 Z2496 57)⟩,⟨⟨Z599,Z3627,Z599,Z599⟩,⟨(R Z1318 u122 122),Z4091,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1905,Z2685⟩,⟨⟨(R u112 Z772 112),Z3823,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1493,(R Z4167 u63 63),Z1493,Z1493⟩,(R u121 Z2096 121),(R (R Z2832 u53 53) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z852,Z3863,Z852,Z852⟩,Z1520,(R (R Z2164 u110 110) u122 122)⟩,⟨⟨(R u71 Z308 71),Z3318,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3956,Z1034,Z1034⟩,(R u65 Z1673 65),(R Z2328 u125 125)⟩,⟨⟨(R u27 Z480 27),Z3508,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1198,Z4028,Z1198,Z1198⟩,Z1803,Z2568⟩,⟨⟨(R u6 Z647 6),Z3703,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1419,Z4113,Z1419,Z1419⟩,(R u7 Z1968 7),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2901,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z895 u81 81),Z3902,(R Z895 u81 81),(R Z895 u81 81)⟩,(R u27 Z1540 27),Z2205⟩,⟨⟨Z368,Z3352,Z368,Z368⟩,⟨(R u70 Z1089 70),Z3974,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,(R u112 Z2410 112)⟩,⟨⟨Z528,Z3564,Z528,Z528⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4046,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1840,Z2610⟩,⟨⟨(R u7 Z694 7),Z3739,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1453 u61 61),(R Z4131 u63 63),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u71 Z2004 71),(R Z2777 u53 53)⟩⟩,⟨⟨⟨Z187,Z3052,Z187,Z187⟩,⟨(R (R Z950 u81 81) u91 91),Z3920,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1587,Z2258⟩,⟨⟨Z417,Z3408,Z417,Z417⟩,⟨(R u7 Z1124 7),Z3992,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1741,(R u112 Z2466 112)⟩,⟨⟨Z574,Z3602,Z574,Z574⟩,⟨(R (R Z1295 u28 28) u58 58),Z4078,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z1881,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3784,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1480 u125 125),Z4155,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2064,Z2796⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,(R Z3938 u63 63),Z987,Z987⟩,(R Z1635 u128 128),Z2283⟩,⟨⟨Z451,Z3467,Z451,Z451⟩,⟨Z1163,Z4010,Z1163,Z1163⟩,Z1774,(R u121 Z2516 121)⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,⟨(R u27 Z1333 27),Z4096,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u6 Z1920 6),Z2689⟩,⟨⟨(R u112 Z781 112),Z3827,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1499,(R u121 Z2104 121),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3873,Z860,Z860⟩,Z1526,(R (R Z2168 u110 110) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3960,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u65 Z1681 65),Z2337⟩,⟨⟨(R u27 Z490 27),Z3514,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1207,Z4032,Z1207,Z1207⟩,(R Z1821 u44 44),Z2579⟩,⟨⟨(R u6 Z653 6),Z3712,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1423 u91 91),(R Z4118 u53 53),(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u7 Z1976 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3906,Z902,Z902⟩,Z1562,(R Z2219 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3373,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),(R Z3978 u63 63),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,(R u112 Z2414 112)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3570,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u121 Z1252 121),Z4051,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1846,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z701 7),Z3750,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1457,Z4136,Z1457,Z1457⟩,Z2023,Z2782⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z3926,Z957,Z957⟩,(R Z1608 u28 28),(R u112 Z2262 112)⟩,⟨⟨Z427,Z3417,Z427,Z427⟩,⟨(R u7 Z1130 7),Z3996,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1745,(R (R u112 (R Z2482 u110 110) 112) u128 128)⟩,⟨⟨Z578,Z3613,Z578,Z578⟩,⟨Z1300,Z4083,Z1300,Z1300⟩,Z1889,Z2677⟩,⟨⟨Z739,Z3791,Z739,Z739⟩,⟨Z1484,(R Z4159 u53 53),Z1484,Z1484⟩,(R u57 Z2074 57),Z2802⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z3942,Z994,Z994⟩,(R Z1639 u128 128),(R Z2299 u61 61)⟩,⟨⟨Z459,Z3472,Z459,Z459⟩,⟨Z1174,(R Z4014 u63 63),Z1174,Z1174⟩,Z1780,(R u121 Z2528 121)⟩,⟨⟨Z616,Z3653,Z616,Z616⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4100,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u6 Z1925 6),Z2693⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,Z2112,Z2840⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z2883 u64 64),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z870,Z3877,Z870,Z870⟩,Z1531,Z2185⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3328,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),Z3966,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1687,(R Z2351 u48 48)⟩,⟨⟨Z504,Z3521,Z504,Z504⟩,⟨Z1215,Z4037,Z1215,Z1215⟩,(R (R Z1825 u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3718,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1428,(R Z4122 u63 63),Z1428,Z1428⟩,(R u71 Z1991 71),Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z909 27),Z3912,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1570,(R u112 Z2250 112)⟩,⟨⟨(R u65 Z396 65),Z3380,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z3982,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1722,Z2419⟩,⟨⟨Z554,Z3577,Z554,Z554⟩,⟨Z1274,Z4056,Z1274,Z1274⟩,Z1850,Z2627⟩,⟨⟨Z709,Z3757,Z709,Z709⟩,⟨Z1465,Z4147,Z1465,Z1465⟩,(R u112 Z2042 112),Z2786⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R Z976 u28 28) u52 52),(R Z3930 u53 53),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R (R Z1612 u28 28) u64 64),(R u112 Z2266 112)⟩,⟨⟨Z434,Z3434,Z434,Z434⟩,⟨(R u71 Z1146 71),Z4002,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1751,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z590,Z3617,Z590,Z590⟩,⟨Z1307,Z4087,Z1307,Z1307⟩,(R Z1900 u69 69),Z2681⟩,⟨⟨(R Z763 u48 48),Z3817,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1488,Z4163,Z1488,Z1488⟩,(R u57 Z2081 57),Z2806⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3210 u110 110) u122 122) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z3946,Z1000,Z1000⟩,(R u1 Z1649 1),Z2313⟩,⟨⟨Z468,Z3489,Z468,Z468⟩,⟨Z1184,Z4019,Z1184,Z1184⟩,Z1789,Z2547⟩,⟨⟨Z625,Z3660,Z625,Z625⟩,⟨(R (R u27 Z1348 27) u59 59),Z4104,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u70 Z1944 70),Z2697⟩,⟨⟨(R u1 Z806 1),Z3840,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1511,Z2126,Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2855,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z3860,Z847,Z847⟩,Z1517,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z301 71),(R (R Z3261 u125 125) u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3953,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1659 1),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,⟨Z1193,Z4025,Z1193,Z1193⟩,Z1798,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3690,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1416,Z4110,Z1416,Z1416⟩,(R u7 Z1962 7),Z2732⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2891,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3898,Z889,Z889⟩,Z1536,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3339,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z3971,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,(R (R Z2406 u48 48) u63 63)⟩,⟨⟨(R Z525 u91 91),Z3547,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1226 57),(R Z4043 u53 53),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1836,Z2594⟩,⟨⟨Z686,Z3733,Z686,Z686⟩,⟨(R Z1450 u61 61),Z4128,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z2000 71),Z2770⟩⟩,⟨⟨⟨Z162,(R u121 Z2943 121),Z162,Z162⟩,⟨Z931,Z3917,Z931,Z931⟩,(R Z1583 u91 91),(R u112 Z2255 112)⟩,⟨⟨(R u65 Z408 65),Z3388,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z3989,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,Z2425⟩,⟨⟨Z566,Z3593,Z566,Z566⟩,⟨(R (R Z1292 u28 28) u58 58),Z4061,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R (R Z1875 u5 5) u53 53),Z2643⟩,⟨⟨(R u71 Z723 71),Z3780,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1477 u125 125),(R Z4152 u63 63),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u112 Z2051 112),Z2792⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3178,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z982,Z3935,Z982,Z982⟩,Z1625,Z2276⟩,⟨⟨Z446,Z3445,Z446,Z446⟩,⟨(R u71 Z1155 71),Z4007,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,(R u57 Z2497 57)⟩,⟨⟨(R Z601 u5 5),Z3629,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1319 u122 122),Z4092,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨(R u112 Z775 112),Z3824,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1494,(R u121 Z2098 121),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3864,Z854,Z854⟩,Z1522,(R Z2165 u110 110)⟩,⟨⟨(R u71 Z309 71),Z3319,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3957,Z1039,Z1039⟩,(R u65 Z1675 65),Z2334⟩,⟨⟨Z481,Z3509,Z481,Z481⟩,⟨Z1200,Z4029,Z1200,Z1200⟩,Z1806,Z2570⟩,⟨⟨(R u6 Z648 6),Z3707,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1420,Z4114,Z1420,Z1420⟩,(R u7 Z1971 7),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2904,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z896 u81 81),Z3903,(R Z896 u81 81),(R Z896 u81 81)⟩,(R u27 Z1545 27),Z2214⟩,⟨⟨(R u1 Z370 1),Z3353,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z3975,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,(R u112 Z2411 112)⟩,⟨⟨Z529,Z3566,Z529,Z529⟩,⟨(R u57 Z1234 57),(R Z4047 u63 63),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1841,Z2613⟩,⟨⟨(R u7 Z695 7),Z3741,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1454 u61 61),Z4133,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2005,(R Z2778 u53 53)⟩⟩,⟨⟨⟨Z188,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z188,Z188⟩,⟨Z951,Z3921,Z951,Z951⟩,Z1589,Z2259⟩,⟨⟨Z421,Z3410,Z421,Z421⟩,⟨(R u7 Z1126 7),Z3993,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1742,(R u112 Z2468 112)⟩,⟨⟨Z575,Z3606,Z575,Z575⟩,⟨Z1296,Z4079,Z1296,Z1296⟩,Z1883,Z2674⟩,⟨⟨(R u71 Z730 71),Z3786,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1481,Z4156,Z1481,Z1481⟩,(R u57 Z2067 57),Z2797⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3183 u58 58) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z989,Z3939,Z989,Z989⟩,(R Z1636 u128 128),Z2285⟩,⟨⟨Z453,Z3469,Z453,Z453⟩,⟨Z1168,Z4011,Z1168,Z1168⟩,Z1775,(R u121 Z2519 121)⟩,⟨⟨Z610,Z3644,Z610,Z610⟩,⟨(R u27 Z1336 27),(R Z4097 u53 53),(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u6 Z1921 6),Z2690⟩,⟨⟨(R u112 Z784 112),Z3828,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1500,(R u121 Z2106 121),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2880 u52 52) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3874,Z863,Z863⟩,Z1528,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3324,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,(R u65 Z1682 65),Z2339⟩,⟨⟨(R u27 Z493 27),Z3515,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1210,Z4034,Z1210,Z1210⟩,(R Z1822 u52 52),Z2580⟩,⟨⟨Z656,Z3713,Z656,Z656⟩,⟨(R Z1424 u91 91),Z4119,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u7 Z1977 7),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2909 u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z903 27),Z3907,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1563,(R Z2220 u123 123)⟩,⟨⟨(R u1 Z383 1),Z3375,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1718,(R u112 Z2415 112)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3572,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u121 Z1261 121),Z4052,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1847,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z703 7),Z3752,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1459,Z4137,Z1459,Z1459⟩,(R Z2033 u48 48),Z2783⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z3927,Z963,Z963⟩,(R (R Z1609 u28 28) u64 64),Z2263⟩,⟨⟨Z428,Z3422,Z428,Z428⟩,⟨(R u71 Z1139 71),Z3997,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,(R u112 (R Z2483 u110 110) 112)⟩,⟨⟨Z579,Z3614,Z579,Z579⟩,⟨Z1301,Z4084,Z1301,Z1301⟩,Z1890,Z2678⟩,⟨⟨Z745,Z3792,Z745,Z745⟩,⟨Z1485,(R Z4160 u53 53),Z1485,Z1485⟩,(R u57 Z2076 57),Z2803⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z3943,Z995,Z995⟩,Z1640,(R Z2300 u61 61)⟩,⟨⟨Z460,Z3473,Z460,Z460⟩,⟨Z1176,Z4015,Z1176,Z1176⟩,Z1783,(R u121 Z2531 121)⟩,⟨⟨Z618,Z3654,Z618,Z618⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z4101 u63 63),(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u70 Z1935 70),Z2694⟩,⟨⟨(R u1 Z800 1),Z3835,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1508,Z2117,Z2841⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z2884 u52 52) u64 64),Z35,Z35⟩,⟨Z871,Z3879,Z871,Z871⟩,Z1532,Z2188⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3331,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z3967,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R Z2353 u48 48)⟩,⟨⟨Z507,Z3522,Z507,Z507⟩,⟨Z1216,Z4038,Z1216,Z1216⟩,Z1828,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3719,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1429,Z4123,Z1429,Z1429⟩,(R u71 Z1993 71),Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3913,Z911,Z911⟩,Z1575,Z2251⟩,⟨⟨(R u65 Z399 65),Z3382,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z3983,Z1105,Z1105⟩,Z1724,Z2420⟩,⟨⟨Z556,Z3578,Z556,Z556⟩,⟨Z1275,Z4057,Z1275,Z1275⟩,Z1851,Z2630⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1466,(R Z4148 u53 53),Z1466,Z1466⟩,Z2043,Z2787⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z3931,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R (R Z1613 u28 28) u64 64),(R u112 Z2267 112)⟩,⟨⟨Z437,Z3437,Z437,Z437⟩,⟨(R u71 Z1148 71),Z4003,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1752,(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,⟨⟨Z592,Z3619,Z592,Z592⟩,⟨Z1309,Z4088,Z1309,Z1309⟩,(R Z1901 u69 69),Z2682⟩,⟨⟨Z768,Z3818,Z768,Z768⟩,⟨Z1490,(R Z4164 u63 63),Z1490,Z1490⟩,(R u57 Z2083 57),Z2812⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3257,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3947,Z1001,Z1001⟩,(R u1 Z1650 1),Z2315⟩,⟨⟨Z469,Z3491,Z469,Z469⟩,⟨Z1186,Z4020,Z1186,Z1186⟩,Z1794,Z2548⟩,⟨⟨(R Z627 u69 69),Z3661,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1412,Z4106,Z1412,Z1412⟩,(R u70 Z1947 70),Z2698⟩,⟨⟨(R u1 Z808 1),Z3841,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,Z2135,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2856,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z3861,Z849,Z849⟩,Z1518,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u71 Z302 71),(R (R Z3263 u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3954,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1661,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u27 Z477 27),Z3505,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1194,Z4026,Z1194,Z1194⟩,Z1799,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z642 6),Z3691,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1417,Z4111,Z1417,Z1417⟩,(R u7 Z1965 7),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2895,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z892 u81 81),Z3900,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1537,(R Z2196 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3341,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z3972,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,(R (R Z2407 u48 48) u63 63)⟩,⟨⟨(R Z526 u91 91),Z3550,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4044,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1837,Z2606⟩,⟨⟨(R u7 Z688 7),Z3735,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1451 u61 61),Z4129,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z2002 71),Z2771⟩⟩,⟨⟨⟨Z163,(R u121 Z2944 121),Z163,Z163⟩,⟨(R (R Z945 u81 81) u91 91),Z3918,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,(R Z1585 u91 91),(R u112 Z2256 112)⟩,⟨⟨(R u65 Z411 65),Z3390,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),Z3990,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1733,Z2427⟩,⟨⟨Z568,Z3596,Z568,Z568⟩,⟨(R (R Z1293 u28 28) u58 58),(R Z4062 u63 63),(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R (R Z1876 u5 5) u53 53),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3782,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1478 u125 125),(R Z4153 u53 53),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u112 Z2054 112),Z2793⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z983,Z3936,Z983,Z983⟩,Z1630,Z2278⟩,⟨⟨Z448,Z3446,Z448,Z448⟩,⟨(R u71 Z1156 71),Z4008,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1768,(R u57 Z2502 57)⟩,⟨⟨(R Z602 u5 5),Z3633,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1320 u122 122),Z4093,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1915 6),Z2687⟩,⟨⟨Z777,Z3825,Z777,Z777⟩,Z1496,(R u121 Z2100 121),Z2834⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3866,Z856,Z856⟩,Z1523,(R (R Z2166 u110 110) u122 122)⟩,⟨⟨(R u71 Z310 71),Z3320,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z3958,Z1045,Z1045⟩,(R u65 Z1676 65),Z2335⟩,⟨⟨(R u27 Z484 27),Z3510,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1202,Z4030,Z1202,Z1202⟩,Z1812,Z2573⟩,⟨⟨(R u6 Z650 6),Z3708,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1421,Z4116,Z1421,Z1421⟩,(R u7 Z1973 7),(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z88,(R Z2906 u128 128),Z88,Z88⟩,⟨Z898,Z3904,Z898,Z898⟩,(R u27 Z1546 27),(R Z2217 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3357,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z3976,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,(R u112 Z2412 112)⟩,⟨⟨Z532,Z3568,Z532,Z532⟩,⟨(R u57 Z1235 57),Z4049,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1842,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z697 7),Z3746,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1455,Z4134,Z1455,Z1455⟩,Z2011,Z2780⟩⟩,⟨⟨⟨Z189,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z189,Z189⟩,⟨Z952,Z3922,Z952,Z952⟩,Z1590,(R u112 Z2260 112)⟩,⟨⟨Z424,Z3412,Z424,Z424⟩,⟨(R u7 Z1127 7),Z3994,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1743,(R u112 Z2470 112)⟩,⟨⟨Z576,Z3608,Z576,Z576⟩,⟨Z1297,Z4080,Z1297,Z1297⟩,Z1884,Z2675⟩,⟨⟨(R u71 Z732 71),Z3787,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1482,(R Z4157 u63 63),Z1482,Z1482⟩,(R u57 Z2070 57),Z2800⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3184 u58 58) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3940,Z990,Z990⟩,(R Z1637 u128 128),(R Z2297 u61 61)⟩,⟨⟨Z454,Z3470,Z454,Z454⟩,⟨Z1170,Z4012,Z1170,Z1170⟩,Z1777,(R u121 Z2522 121)⟩,⟨⟨Z612,Z3645,Z612,Z612⟩,⟨(R u27 Z1339 27),Z4098,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u6 Z1923 6),Z2691⟩,⟨⟨Z786,Z3829,Z786,Z786⟩,Z1502,(R u121 Z2107 121),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2881 u52 52) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3875,Z866,Z866⟩,Z1529,Z2170⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3325,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z3962,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1684 65),Z2346⟩,⟨⟨Z496,Z3517,Z496,Z496⟩,⟨Z1212,Z4035,Z1212,Z1212⟩,(R (R Z1823 u44 44) u52 52),Z2583⟩,⟨⟨(R u70 Z661 70),Z3715,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1425 u91 91),Z4120,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u7 Z1978 7),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2910 u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3908,Z905,Z905⟩,Z1564,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z385 1),Z3376,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1720,(R u112 Z2416 112)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3574,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R (R Z1263 u81 81) u91 91),Z4053,(R (R Z1263 u81 81) u91 91),(R (R Z1263 u81 81) u91 91)⟩,Z1848,Z2623⟩,⟨⟨(R u7 Z704 7),Z3754,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1460,Z4138,Z1460,Z1460⟩,(R Z2035 u48 48),Z2784⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3098,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z3928,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R (R Z1610 u28 28) u64 64),Z2264⟩,⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u71 Z1142 71),Z3998,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1748,(R (R u112 (R Z2484 u110 110) 112) u128 128)⟩,⟨⟨Z580,Z3615,Z580,Z580⟩,⟨Z1303,(R Z4085 u53 53),Z1303,Z1303⟩,Z1892,Z2679⟩,⟨⟨Z751,Z3810,Z751,Z751⟩,⟨Z1486,(R (R Z4161 u53 53) u63 63),Z1486,Z1486⟩,(R u57 Z2078 57),Z2804⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3208 u110 110) u125 125) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3944,Z998,Z998⟩,(R u1 Z1644 1),(R Z2301 u61 61)⟩,⟨⟨Z463,Z3486,Z463,Z463⟩,⟨Z1178,Z4016,Z1178,Z1178⟩,Z1784,(R Z2537 u81 81)⟩,⟨⟨Z619,Z3656,Z619,Z619⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4102,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u70 Z1938 70),Z2695⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,Z2122,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2885 u52 52) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3881,Z882,Z882⟩,Z1533,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3333,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z3968,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,Z2382⟩,⟨⟨Z513,Z3524,Z513,Z513⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4039,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1830,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3721,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1431,Z4125,Z1431,Z1431⟩,(R u71 Z1994 71),Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z913 27),Z3914,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1576,Z2252⟩,⟨⟨(R u65 Z402 65),Z3384,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,Z1725,Z2421⟩,⟨⟨Z559,Z3579,Z559,Z559⟩,⟨Z1277,(R Z4058 u53 53),Z1277,Z1277⟩,Z1852,Z2639⟩,⟨⟨(R u71 Z717 71),Z3775,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1468,Z4149,Z1468,Z1468⟩,(R u112 Z2045 112),Z2788⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3102 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3932,Z978,Z978⟩,Z1616,(R u112 Z2268 112)⟩,⟨⟨Z440,Z3439,Z440,Z440⟩,⟨(R u71 Z1150 71),Z4004,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1754,Z2488⟩,⟨⟨Z593,Z3620,Z593,Z593⟩,⟨Z1312,(R Z4089 u63 63),Z1312,Z1312⟩,(R Z1902 u69 69),Z2683⟩,⟨⟨(R u112 Z769 112),Z3820,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1491,Z4165,Z1491,Z1491⟩,Z2086,Z2813⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3948,Z1002,Z1002⟩,(R u1 Z1655 1),Z2317⟩,⟨⟨Z471,Z3495,Z471,Z471⟩,⟨Z1187,Z4021,Z1187,Z1187⟩,Z1795,Z2551⟩,⟨⟨(R Z628 u69 69),Z3665,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1413,Z4107,Z1413,Z1413⟩,(R u70 Z1950 70),Z2699⟩,⟨⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,(R (R Z2138 u44 44) u58 58),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2857,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,Z3862,Z850,Z850⟩,Z1519,Z2158⟩,⟨⟨(R u71 Z303 71),Z3317,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3955,Z1032,Z1032⟩,(R u65 Z1670 65),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨Z478,Z3506,Z478,Z478⟩,⟨Z1196,(R Z4027 u53 53),Z1196,Z1196⟩,Z1800,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3696,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1418,(R Z4112 u63 63),Z1418,Z1418⟩,(R u7 Z1967 7),Z2738⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2897,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z894 u81 81),Z3901,(R Z894 u81 81),(R Z894 u81 81)⟩,(R u27 Z1539 27),Z2201⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3351,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z3973,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,(R u112 Z2409 112)⟩,⟨⟨Z527,Z3563,Z527,Z527⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4045,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1839,Z2607⟩,⟨⟨(R u7 Z691 7),Z3737,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1452 u61 61),Z4130,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u71 Z2003 71),(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z164,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z164,Z164⟩,⟨(R (R Z948 u81 81) u91 91),Z3919,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,(R Z1586 u91 91),Z2257⟩,⟨⟨(R u65 Z412 65),Z3403,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1122 7),Z3991,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,Z2434⟩,⟨⟨Z569,Z3598,Z569,Z569⟩,⟨(R Z1294 u58 58),Z4077,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1880,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3783,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1479 u125 125),Z4154,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2060,Z2794⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,(R Z3937 u63 63),Z984,Z984⟩,Z1634,Z2280⟩,⟨⟨Z450,Z3458,Z450,Z450⟩,⟨Z1158,Z4009,Z1158,Z1158⟩,Z1769,(R u57 Z2503 57)⟩,⟨⟨Z607,Z3635,Z607,Z607⟩,⟨(R Z1321 u122 122),Z4095,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1918 6),Z2688⟩,⟨⟨(R u112 Z778 112),Z3826,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1497,(R u121 Z2102 121),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3868,Z858,Z858⟩,Z1525,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3321,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3959,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u65 Z1679 65),Z2336⟩,⟨⟨(R u27 Z486 27),Z3512,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1204,(R Z4031 u63 63),Z1204,Z1204⟩,(R (R Z1820 u44 44) u52 52),Z2577⟩,⟨⟨(R u6 Z651 6),Z3710,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1422 u91 91),Z4117,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u7 Z1974 7),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2907 u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z900 27),Z3905,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1558 u63 63),Z2218⟩,⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),(R Z3977 u63 63),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,(R u112 Z2413 112)⟩,⟨⟨Z538,Z3569,Z538,Z538⟩,⟨(R u121 Z1249 121),Z4050,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1844,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3749,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1456,(R Z4135 u53 53),Z1456,Z1456⟩,Z2017,Z2781⟩⟩,⟨⟨⟨Z190,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z190,Z190⟩,⟨Z954,Z3925,Z954,Z954⟩,Z1595,(R u112 Z2261 112)⟩,⟨⟨Z425,Z3415,Z425,Z425⟩,⟨(R u7 Z1129 7),Z3995,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,(R u112 Z2479 112)⟩,⟨⟨Z577,Z3610,Z577,Z577⟩,⟨Z1298,Z4081,Z1298,Z1298⟩,Z1886,Z2676⟩,⟨⟨Z735,Z3789,Z735,Z735⟩,⟨Z1483,(R Z4158 u53 53),Z1483,Z1483⟩,(R u57 Z2072 57),Z2801⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3941,Z992,Z992⟩,(R Z1638 u128 128),Z2298⟩,⟨⟨Z457,Z3471,Z457,Z457⟩,⟨Z1172,(R Z4013 u63 63),Z1172,Z1172⟩,Z1778,(R u121 Z2525 121)⟩,⟨⟨Z613,Z3652,Z613,Z613⟩,⟨(R (R u27 Z1343 27) u28 28),Z4099,(R (R u27 Z1343 27) u28 28),(R (R u27 Z1343 27) u28 28)⟩,(R u6 Z1924 6),Z2692⟩,⟨⟨(R u1 Z795 1),Z3830,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1505,(R u121 Z2109 121),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2882 u52 52),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3876,Z868,Z868⟩,Z1530,Z2181⟩,⟨⟨Z315,Z3327,Z315,Z315⟩,⟨(R u6 Z1063 6),Z3965,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),Z2348⟩,⟨⟨Z501,Z3519,Z501,Z501⟩,⟨Z1213,Z4036,Z1213,Z1213⟩,(R (R Z1824 u44 44) u52 52),Z2586⟩,⟨⟨(R u70 Z664 70),Z3716,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1426 u91 91),Z4121,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u71 Z1988 71),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2911 u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z907 27),Z3911,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1569,(R Z2222 u123 123)⟩,⟨⟨Z391,Z3378,Z391,Z391⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1721,(R u112 Z2418 112)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3575,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1269,Z4054,Z1269,Z1269⟩,Z1849,Z2626⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1462,(R Z4139 u63 63),Z1462,Z1462⟩,Z2038,Z2785⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z975 u28 28) u52 52),(R Z3929 u53 53),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1611 u64 64),Z2265⟩,⟨⟨Z433,Z3433,Z433,Z433⟩,⟨(R u71 Z1144 71),Z4001,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1749,(R (R u112 (R Z2485 u110 110) 112) u128 128)⟩,⟨⟨Z586,Z3616,Z586,Z586⟩,⟨Z1306,Z4086,Z1306,Z1306⟩,Z1895,Z2680⟩,⟨⟨(R Z761 u48 48),Z3816,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1487,Z4162,Z1487,Z1487⟩,(R u57 Z2080 57),Z2805⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3945,Z999,Z999⟩,(R u1 Z1647 1),(R Z2302 u61 61)⟩,⟨⟨Z466,Z3488,Z466,Z466⟩,⟨Z1181,Z4018,Z1181,Z1181⟩,Z1786,Z2541⟩,⟨⟨Z622,Z3658,Z622,Z622⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4103,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u70 Z1941 70),Z2696⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,Z2124,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2886,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3896,Z884,Z884⟩,Z1534,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3335,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),(R Z3969 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,Z2393⟩,⟨⟨(R Z521 u91 91),Z3545,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1223 57),Z4041,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1831,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3722,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1434,Z4126,Z1434,Z1434⟩,(R u71 Z1997 71),Z2767⟩⟩,⟨⟨⟨Z141,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z141,Z141⟩,⟨(R u27 Z916 27),Z3915,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1581 u91 91),Z2253⟩,⟨⟨(R u65 Z403 65),Z3385,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1113 7),Z3987,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1727,Z2422⟩,⟨⟨Z564,Z3589,Z564,Z564⟩,⟨Z1286,Z4059,Z1286,Z1286⟩,Z1854,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3776,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1471,Z4150,Z1471,Z1471⟩,(R u112 Z2048 112),Z2790⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3104 u122 122) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3933,Z979,Z979⟩,Z1619,Z2269⟩,⟨⟨Z442,Z3441,Z442,Z442⟩,⟨(R u71 Z1152 71),(R Z4005 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1757,(R u57 Z2490 57)⟩,⟨⟨Z596,Z3621,Z596,Z596⟩,⟨(R Z1317 u122 122),Z4090,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1904 u69 69),Z2684⟩,⟨⟨Z771,Z3821,Z771,Z771⟩,⟨Z1492,(R Z4166 u63 63),Z1492,Z1492⟩,(R u121 Z2093 121),(R (R Z2830 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3951,Z1003,Z1003⟩,(R u1 Z1656 1),Z2320⟩,⟨⟨Z472,Z3498,Z472,Z472⟩,⟨Z1190,Z4022,Z1190,Z1190⟩,Z1796,Z2560⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,⟨Z1414,(R Z4108 u53 53),Z1414,Z1414⟩,(R Z1952 u110 110),Z2727⟩,⟨⟨Z814,Z3858,Z814,Z814⟩,Z1514,(R (R Z2140 u44 44) u58 58),Z2849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
