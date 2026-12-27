import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130307900334283) (lf 155653) (lf 155653)) (node (lf 87650737709102135901454371) (lf 3342663) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1116994424494424216) (lf 125358956118106) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14027448525)) (node (node (lf 647175) (lf 15906709713) (lf 647175) (lf 647175)) (node (lf 89464347790445215167578120) (lf 3285391) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9298023808193998979228) (lf 8191327264458147414166)) (node (node (lf 7822230218758660702340) (lf 1153060608667254972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719399) (lf 12080021511) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 778331)) (node (node (lf 4093878299) (lf 3277089) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447603) (lf 138548666662936) (lf 103916265447603) (lf 103916265447603)) (lf 58829979607107) (lf 1062977070778040484))) (node (node (node (lf 1335443) (lf 68726792478797) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 3195219) (lf 55528357437477) (lf 55528357437477)) (lf 105015911276699) (lf 14295916691)) (node (node (lf 401425) (lf 679987) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 3416479) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405471) (lf 52232909905947)) (node (node (lf 963853893275631750) (lf 3187075) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16040452267) (lf 15435874311) (lf 16040452267) (lf 16040452267)) (lf 55531042054213) (lf 6376104017)) (node (node (lf 12684861589) (lf 3506473) (lf 12684861589) (lf 12684861589)) (node (lf 3825623063) (lf 116560312827956) (lf 3825623063) (lf 3825623063)) (lf 1053962173263995074) (lf 135805726957799))) (node (node (node (lf 581639) (lf 16980484325) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 3359067) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860077) (lf 1531274456545656852)) (node (node (lf 10403094675) (lf 991288) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 11275378728) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 999920078253801626)) (node (node (lf 119307817394325) (lf 3178765) (lf 119307817394325) (lf 119307817394325)) (node (lf 11879686313) (lf 12885426193) (lf 11879686313) (lf 11879686313)) (lf 47834058006599) (lf 6913024035)) (node (node (lf 12819112095) (lf 3522869) (lf 12819112095) (lf 12819112095)) (node (lf 3825639465) (lf 136351925076026) (lf 3825639465) (lf 3825639465)) (lf 15906480331) (lf 66527500755017))) (node (node (node (lf 630813) (lf 16040943847) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 3539301) (lf 127005338427555) (lf 127005338427555)) (lf 103916399665309) (lf 47834326425623)) (node (node (lf 46732801155093) (lf 1121531562716496056) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 15301910628) (lf 7315267629) (lf 7315267629)) (lf 7121298999747529801888) (lf 68725718556701)) (node (node (lf 102815008792731) (lf 3211543) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148170899) (lf 16643981329) (lf 12148170899) (lf 12148170899)) (lf 44535120453701) (lf 59930162274341)) (node (node (lf 87045020344130017658339344) (lf 3350935) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 66524816023593) (lf 15704342600) (lf 66524816023593) (lf 66524816023593)) (lf 7449862223) (lf 16712016041)))) (node (node (node (node (lf 286727) (lf 131407411962027) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 3457353) (lf 15235063971) (lf 15235063971)) (node (lf 11584834534455804051498) (lf 138553095848026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107603027)) (node (node (lf 1433745) (lf 15906513073) (lf 1433745) (lf 1433745)) (node (lf 97318121824421) (lf 3359091) (lf 97318121824421) (lf 97318121824421)) (lf 4362592315) (lf 9076798001593970114710)) (node (node (lf 1677910035) (lf 901214) (lf 1677910035) (lf 1677910035)) (node (lf 4228243499) (lf 12885426183) (lf 4228243499) (lf 4228243499)) (lf 15235342531) (lf 778319)) (node (node (lf 6241394717) (lf 3457315) (lf 6241394717) (lf 6241394717)) (node (lf 103915996995733) (lf 11274879016) (lf 103915996995733) (lf 103915996995733)) (lf 120410416455883) (lf 1892455))) (node (node (node (lf 1089541) (lf 13429720636300764741676) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 3375445) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295844221082) (lf 14698569923)) (node (node (lf 1450129) (lf 2023603) (lf 1450129) (lf 1450129)) (node (lf 58827831877675) (lf 3539325) (lf 58827831877675) (lf 58827831877675)) (lf 105015844126878) (lf 12765561280206010400794)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 16643981319) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111747289283) (lf 193520355475536)) (node (node (lf 1302559) (lf 3260715) (lf 1302559) (lf 1302559)) (node (lf 4228276263) (lf 126455917625396) (lf 4228276263) (lf 4228276263)) (lf 6241755211) (lf 131407143526567))) (node (node (node (lf 1630343) (lf 16980484269) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3318163) (lf 1368103) (lf 1368103)) (lf 68723839311925) (lf 121510599237829)) (node (node (lf 12013723795) (lf 141303956299993) (lf 12013723795) (lf 12013723795)) (node (lf 837765199746654370) (lf 12483338298) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744829) (lf 6241869909)) (node (node (lf 6789122479188201341064) (lf 3293453) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466419) (lf 14227767313) (lf 1466419) (lf 1466419)) (lf 56630687948871) (lf 15772459235)) (node (node (lf 14966579355) (lf 3473719) (lf 14966579355) (lf 14966579355)) (node (lf 4362543129) (lf 117660629778496) (lf 4362543129) (lf 4362543129)) (lf 14832738501) (lf 66527500738601))) (node (node (node (lf 1679505) (lf 16040911023) (lf 1679505) (lf 1679505)) (node (lf 1035923583015338118) (lf 3457383) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115557138605) (lf 1540282755446259734)) (node (node (lf 86321931657363) (lf 208915598770268) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 15704563818) (lf 11879686315) (lf 11879686315)) (lf 9445602264933327044768) (lf 139103053766861)) (node (node (lf 120409073885339) (lf 3375385) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 92369177608216) (lf 1482805) (lf 1482805)) (lf 44535120453641) (lf 13134568224772871192612)) (node (node (lf 106113677893785) (lf 3473729) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288703129) (lf 119860995244116) (lf 106115288703129) (lf 106115288703129)) (lf 16040730831) (lf 61030211084363)))) (node (node (node (node (lf 548899) (lf 1071986469458690218) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 3195211) (lf 12013887651) (lf 12013887651)) (node (lf 11584834533905444192282) (lf 138553766936676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5839151171)) (node (node (lf 1695879) (lf 1153052362330144976) (lf 1695879) (lf 1695879)) (node (lf 101716705222823) (lf 3506547) (lf 101716705222823) (lf 101716705222823)) (lf 4362592303) (lf 136903762026649)) (node (node (lf 5838659603) (lf 7382745150) (lf 5838659603) (lf 5838659603)) (node (lf 7449600047) (lf 14227767303) (lf 7449600047) (lf 7449600047)) (lf 1613893) (lf 6376054863)) (node (node (lf 85837127663781805736280084) (lf 3309861) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973625493) (lf 125355600674856) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 61029808365607))) (node (node (node (lf 565253) (lf 16980484331) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 3490133) (lf 99517413499043) (lf 99517413499043)) (lf 1548349) (lf 51132995625029)) (node (node (lf 1812111379) (lf 135255098540210) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 1089543) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356260897) (lf 122610379350171)) (node (node (lf 10330428896601853558792) (lf 3350935) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11215841098488869093392) (lf 10200743953) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 954875284410613892) (lf 193520221159456)) (node (node (lf 2080595991) (lf 3178801) (lf 2080595991) (lf 2080595991)) (node (lf 11437260579666500304918) (lf 105565599039546) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 7315529805) (lf 8781695141208057757862))) (node (node (node (lf 684626317392527492) (lf 1957999) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628003282983) (lf 3490145) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810909) (lf 990910679573217476)) (node (node (lf 7748434236364146507923) (lf 136905775325369) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944579064422562) (lf 1089608) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744817) (lf 68725718605909)) (node (node (lf 7969822190145161576584) (lf 3244303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 14630469649) (lf 3557187603) (lf 3557187603)) (lf 118211393151171) (lf 15504007363)) (node (node (lf 8191210140627843104918) (lf 3359035) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120639513) (lf 128655746220096) (lf 8120639513) (lf 8120639513)) (lf 1695823) (lf 136904835916005))) (node (node (node (lf 1417373) (lf 16040960233) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 3391851) (lf 22542605918217) (lf 22542605918217)) (lf 139101174472861) (lf 135804653084887)) (node (node (lf 117108525670547) (lf 1711436585126035516) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 16912523388) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 1135028616763703500)) (node (node (lf 120409073868947) (lf 3490073) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538930286629) (lf 10201137176) (lf 33538930286629) (lf 33538930286629)) (lf 12101532530700077023300) (lf 128108474425509)) (node (node (lf 864779649611399312) (lf 3359043) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 136901614280857) (lf 136353669906516) (lf 136901614280857) (lf 136901614280857)) (lf 14966972615) (lf 61030076801099)))) (node (node (node (node (lf 1597573) (lf 1941613) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3457357) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399648939) (lf 136355146301546) (lf 103916399648939) (lf 103916399648939)) (lf 102157552558725185994768402)) (node (node (lf 927837191354318982) (lf 1153052362061512880) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521225897) (lf 3187075) (lf 128105521225897) (lf 128105521225897)) (lf 4228341791) (lf 136354006204568)) (node (node (lf 118207768879251) (lf 17249050817) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 14630469639) (lf 12819243183) (lf 12819243183)) (lf 55530505150531) (lf 122610177982670)) (node (node (lf 14832345243) (lf 3375401) (lf 14832345243) (lf 14832345243)) (node (lf 828761849185206420) (lf 138549740404776) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314768067) (lf 13208337187768711561254))) (node (node (node (lf 1613957) (lf 130307900350669) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 3424599) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311931) (lf 12544200348022960848916)) (node (node (lf 5570224147) (lf 136356019618006) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 1187973) (lf 129204361732267) (lf 129204361732267)) (lf 96716463925156082222497824) (lf 122610245001371)) (node (node (lf 101715094462613) (lf 3514795) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783081) (lf 12080021521) (lf 106114751783081) (lf 106114751783081)) (lf 1026937276964839556) (lf 6778806339)) (node (node (lf 6375596055) (lf 3391797) (lf 6375596055) (lf 6375596055)) (node (lf 1396149973103722518) (lf 119859250413626) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 100344827939109294114947140) (lf 1908841))) (node (node (node (lf 630801) (lf 7449960495) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 3391845) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557187757) (lf 990910679573102740)) (node (node (lf 29139004465171) (lf 136904835801273) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009387) (lf 14362386518) (lf 4094009387) (lf 4094009387)) (lf 106115557105825) (lf 6241820701)) (node (node (lf 10404224882845128286226) (lf 3178773) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 15435874321) (lf 3959840803) (lf 3959840803)) (lf 963883583311200390) (lf 8634112179769926238370)) (node (node (lf 4362346527) (lf 3506491) (lf 4362346527) (lf 4362346527)) (node (lf 31339638497305) (lf 14362001480) (lf 31339638497305) (lf 31339638497305)) (lf 6375989323) (lf 136904835915945))) (node (node (node (lf 253969) (lf 16040927409) (lf 253969) (lf 253969)) (node (lf 57728185999399) (lf 3195245) (lf 57728185999399) (lf 57728185999399)) (lf 9298023808194401697964) (lf 122609976533143)) (node (node (lf 117110136316053) (lf 139104127525053) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 10200743943) (lf 15906218149) (lf 15906218149)) (lf 5570650179) (lf 1135028616360984732)) (node (node (lf 981886983818403986) (lf 3244315) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608782356) (lf 125354526933016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12101532530700077006856) (lf 130307766132901)) (node (node (lf 6644080675) (lf 3227973) (lf 6644080675) (lf 6644080675)) (node (lf 136901614182553) (lf 126458199326806) (lf 136901614182553) (lf 136901614182553)) (lf 1712209) (lf 13355929156955920744490))))) (node (node (node (node (node (lf 286725) (lf 130307900334251) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 3375433) (lf 11208532131) (lf 11208532131)) (node (lf 1116998273120665752) (lf 126458467762266) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 114912791199888)) (node (node (lf 385055) (lf 15906709681) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 3309935) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1564735) (lf 9076798002144061571222)) (node (node (lf 7822230220957683957892) (lf 139104060407996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 12080701492) (lf 4228259887) (lf 4228259887)) (lf 15235326147) (lf 6376054863)) (node (node (lf 6241361947) (lf 3359011) (lf 6241361947) (lf 6241361947)) (node (lf 101716973740197) (lf 98967321215016) (lf 101716973740197) (lf 101716973740197)) (lf 12175256455500821782594) (lf 1044961022799544484))) (node (node (node (lf 1597587) (lf 68726792478765) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 3227987) (lf 55528894308389) (lf 55528894308389)) (lf 105015911211163) (lf 14698602707)) (node (node (lf 663569) (lf 203416228479026) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 3441021) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105565935583406) (lf 12765570287955625001034)) (node (node (lf 963857191877664902) (lf 3195139) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819226791) (lf 15436144742) (lf 12819226791) (lf 12819226791)) (lf 55531042086981) (lf 6376103969)) (node (node (lf 14832345237) (lf 3522857) (lf 14832345237) (lf 14832345237)) (node (lf 4228325415) (lf 117659824472116) (lf 4228325415) (lf 4228325415)) (lf 1679437) (lf 135805324288167))) (node (node (node (lf 1122439) (lf 15906676941) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 3391835) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860061) (lf 119311307530389)) (node (node (lf 12013707411) (lf 8121024568) (lf 12013707411) (lf 12013707411)) (node (lf 129204361715875) (lf 12080021509) (lf 129204361715875) (lf 129204361715875)) (lf 11806208974138999439392) (lf 990912328639266970)) (node (node (lf 119307280490633) (lf 3195149) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953460909) (lf 12886089792) (lf 12953460909) (lf 12953460909)) (lf 56630151028807) (lf 7181459523)) (node (node (lf 14966595743) (lf 3359031) (lf 14966595743) (lf 14966595743)) (node (lf 3825639449) (lf 138550948364346) (lf 3825639449) (lf 3825639449)) (lf 14027432133) (lf 66527500754985))) (node (node (node (lf 9887797121271134814212) (lf 16040943823) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 783718705347707014) (lf 3359079) (lf 783718705347707014) (lf 783718705347707014)) (lf 139100906021045) (lf 1540282755446358086)) (node (node (lf 46732801187861) (lf 1153058409375531192) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009381) (lf 15435874309) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545776) (lf 121510733455565)) (node (node (lf 120407194837147) (lf 3227927) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 16644186232) (lf 12550824099) (lf 12550824099)) (lf 57729259987013) (lf 13134568226422340206660)) (node (node (lf 88521357631641) (lf 3375425) (lf 88521357631641) (lf 88521357631641)) (node (lf 66524816023577) (lf 16643981384) (lf 66524816023577) (lf 66524816023577)) (lf 14027448523) (lf 1117020816129425576)))) (node (node (node (node (lf 548871) (lf 131407411765419) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 3490121) (lf 11476983971) (lf 11476983971)) (node (lf 11584834534455804051482) (lf 126459138850916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5704933443)) (node (node (lf 1695889) (lf 17248886993) (lf 1695889) (lf 1695889)) (node (lf 101716168335525) (lf 3391859) (lf 101716168335525) (lf 101716168335525)) (lf 4362592303) (lf 136903762043093)) (node (node (lf 2080579607) (lf 901182) (lf 2080579607) (lf 2080579607)) (node (lf 7449468971) (lf 12886007872) (lf 7449468971) (lf 7449468971)) (lf 14161633475) (lf 778271)) (node (node (lf 4093878293) (lf 3178789) (lf 4093878293) (lf 4093878293)) (node (lf 99517816152213) (lf 116559507521576) (lf 99517816152213) (lf 99517816152213)) (lf 129206509478091) (lf 61029942616135))) (node (node (node (lf 73733) (lf 13429788191944845393964) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 3391829) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844155546) (lf 14698569875)) (node (node (lf 1712273) (lf 1859795) (lf 1712273) (lf 1712273)) (node (lf 58827026554915) (lf 3383707) (lf 58827026554915) (lf 58827026554915)) (lf 1581121) (lf 12765570287405265141786)) (node (node (lf 13745439023113) (lf 3260675) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 16644104312) (lf 1450033) (lf 1450033)) (lf 125907840311491) (lf 193520355475488)) (node (node (lf 2214846491) (lf 3309867) (lf 2214846491) (lf 2214846491)) (node (lf 4228276247) (lf 128654940913716) (lf 4228276247) (lf 4228276247)) (lf 7315497035) (lf 131407143297191))) (node (node (node (lf 1122313) (lf 139104127590605) (lf 1122313) (lf 1122313)) (node (lf 2751782947) (lf 3375457) (lf 2751782947) (lf 2751782947)) (lf 68723839311917) (lf 121510599237781)) (node (node (lf 14161207443) (lf 141303956299961) (lf 14161207443) (lf 14161207443)) (node (lf 1053937981860438178) (lf 12885426181) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389105) (lf 6241869901)) (node (node (lf 7969714099905612644488) (lf 3326221) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 434227) (lf 14228267092) (lf 434227) (lf 434227)) (lf 98530627489893313900199942) (lf 15369789635)) (node (node (lf 12819095703) (lf 3506487) (lf 12819095703) (lf 12819095703)) (node (lf 8120705081) (lf 119859653066816) (lf 8120705081) (lf 8120705081)) (lf 15906480325) (lf 57731139051561))) (node (node (node (lf 1286277) (lf 131407411994831) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 3506535) (lf 1384489) (lf 1384489)) (lf 106115557138589) (lf 12617996332616565440534)) (node (node (lf 99516071190675) (lf 208915598770236) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 16643981317) (lf 11611234469) (lf 11611234469)) (lf 9445602263833815416992) (lf 139103053766813)) (node (node (lf 102815008776339) (lf 3408153) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 98966247473176) (lf 33538661834789) (lf 33538661834789)) (lf 57729796874309) (lf 13134568226422339960868)) (node (node (lf 725166411895472272) (lf 3506497) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 136902151184565) (lf 125358553464916) (lf 136902151184565) (lf 136902151184565)) (lf 13893198023) (lf 61030211084331)))) (node (node (node (node (lf 9518817198302440767492) (lf 1071986469458493610) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 3244363) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559987) (lf 128658296356966) (lf 105016045559987) (lf 105016045559987)) (lf 5839151123)) (node (node (lf 1433759) (lf 1153052362330144944) (lf 1433759) (lf 1433759)) (node (lf 128105521160359) (lf 3539315) (lf 128105521160359) (lf 128105521160359)) (lf 4362592287) (lf 136354006221012)) (node (node (lf 5838725143) (lf 7382745150) (lf 5838725143) (lf 5838725143)) (node (lf 91277957943850287122169894) (lf 14228185172) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 46734143692867) (lf 6376054815)) (node (node (lf 10805813403) (lf 3162407) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 126455112319016) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 13208364209916567371846))) (node (node (node (lf 1122437) (lf 15906726093) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3539285) (lf 125905692565667) (lf 125905692565667)) (lf 35738222026805) (lf 51132995624981)) (node (node (lf 3422724115) (lf 16712130791) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 139269) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356228129) (lf 121510733439179)) (node (node (lf 10330428900450345598984) (lf 3416479) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11215908654132681342992) (lf 10201735192) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1026932878448541828) (lf 1859683)) (node (node (lf 4228112411) (lf 3211569) (lf 4228112411) (lf 4228112411)) (node (lf 1396149973103820838) (lf 12482838586) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 6241755205) (lf 9076843046387410583718))) (node (node (node (lf 756683911430455428) (lf 7449960551) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6912548903) (lf 3514795) (lf 6912548903) (lf 6912548903)) (lf 95507501207548606221221916) (lf 990910679573217428)) (node (node (lf 1220629) (lf 141303956185305) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 14227767301) (lf 1417261) (lf 1417261)) (lf 141300197744801) (lf 68725718605853)) (node (node (lf 7969822190145161560200) (lf 3260687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 483379) (lf 14630920282) (lf 483379) (lf 483379)) (lf 127007486173379) (lf 15504007331)) (node (node (lf 1318945) (lf 3391803) (lf 1318945) (lf 1318945)) (node (lf 35737953542185) (lf 136352327729216) (lf 35737953542185) (lf 35737953542185)) (lf 5436465223) (lf 128108608659625))) (node (node (node (lf 1679517) (lf 17248936173) (lf 1679517) (lf 1679517)) (node (lf 57727112241189) (lf 3441003) (lf 57727112241189) (lf 57727112241189)) (lf 139100905971885) (lf 122610110881943)) (node (node (lf 117110136283283) (lf 141304224653533) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 139271) (lf 12685025453) (lf 12685025453)) (lf 5570601027) (lf 995415378645057692)) (node (node (lf 837756402579759250) (lf 3522841) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638464533) (lf 116558433779736) (lf 31339638464533) (lf 31339638464533)) (lf 12101424440460528091144) (lf 130307497681093)) (node (node (lf 1335331) (lf 3391811) (lf 1335331) (lf 1335331)) (node (lf 106115288604825) (lf 138552693194836) (lf 106115288604825) (lf 106115288604825)) (lf 16040714439) (lf 61030076801067)))) (node (node (node (node (lf 1204359) (lf 68726792478821) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3490125) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399648923) (lf 138554169589866) (lf 103916399648923) (lf 103916399648923)) (lf 14430150867)) (node (node (lf 1187857) (lf 1153051262549885104) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 3219847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 516143) (lf 1794139)) (node (node (lf 118208171548823) (lf 17249018049) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 14630838362) (lf 16040468655) (lf 16040468655)) (lf 55531042021443) (lf 122610177982622)) (node (node (lf 10805813397) (lf 3408169) (lf 10805813397) (lf 10805813397)) (node (lf 846776247694688404) (lf 102266661453876) (lf 846776247694688404) (lf 846776247694688404)) (lf 981897982156300482) (lf 13208364209916567142438))) (node (node (node (lf 73735) (lf 130307900350637) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 3473751) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504365) (lf 1531274456545771540)) (node (node (lf 3422773267) (lf 2039929) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 10200743941) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568176) (lf 999920078253867210)) (node (node (lf 119307280507017) (lf 3547567) (lf 119307280507017) (lf 119307280507017)) (node (lf 11879702697) (lf 12080783412) (lf 11879702697) (lf 11879702697)) (lf 1630279) (lf 6778806307)) (node (node (lf 6375858207) (lf 3424565) (lf 6375858207) (lf 6375858207)) (node (lf 1396149972701069334) (lf 125356808634426) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14027432139) (lf 66527500755045))) (node (node (node (lf 237573) (lf 7449927759) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 3424613) (lf 96218610196643) (lf 96218610196643)) (lf 106115557187741) (lf 1761367)) (node (node (lf 46732801122323) (lf 1153058410315186392) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 14630469637) (lf 7315234859) (lf 7315234859)) (lf 141300197728433) (lf 8389369933)) (node (node (lf 10404368998033204142098) (lf 3195157) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 15436226662) (lf 3959840787) (lf 3959840787)) (lf 1035941177349128326) (lf 1876069)) (node (node (lf 2214830105) (lf 3522875) (lf 2214830105) (lf 2214830105)) (node (lf 66524279119913) (lf 14630469704) (lf 66524279119913) (lf 66524279119913)) (lf 7449731147) (lf 16712016101))) (node (node (node (lf 385041) (lf 17248936145) (lf 385041) (lf 385041)) (node (lf 31338833158153) (lf 3309933) (lf 31338833158153) (lf 31338833158153)) (lf 9298023808194401697948) (lf 135804653068439)) (node (node (lf 117110136348821) (lf 140754468831452) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 10201653272) (lf 15906349229) (lf 15906349229)) (lf 6644392003) (lf 1826911)) (node (node (lf 1286173) (lf 3277083) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 126454038577176) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1663051) (lf 128108474179749)) (node (node (lf 2886000675) (lf 3342661) (lf 2886000675) (lf 2886000675)) (node (lf 864792845361676440) (lf 128657222615126) (lf 864792845361676440) (lf 864792845361676440)) (lf 5436465225) (lf 13355938164155175485482))))) (node (node (node (node (node (lf 548869) (lf 130307900137643) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 3408201) (lf 11476967587) (lf 11476967587)) (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (lf 1728595)) (node (node (lf 9961593105864873607174) (lf 17248919761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678582280) (lf 3342703) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4362592315) (lf 9076770979996205891734)) (node (node (lf 7822230220957885309060) (lf 1153060608667254972) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449485359) (lf 12482723847) (lf 7449485359) (lf 7449485359)) (lf 13624729795) (lf 778327)) (node (node (lf 2214830101) (lf 3391779) (lf 2214830101) (lf 2214830101)) (node (lf 101716973740181) (lf 102265856147496) (lf 101716973740181) (lf 101716973740181)) (lf 12175328513094859710530) (lf 1062975421309026468))) (node (node (node (lf 1597603) (lf 68726792429645) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 3277139) (lf 55528894341157) (lf 55528894341157)) (lf 102816351084699) (lf 14430134467)) (node (node (lf 1187977) (lf 2023651) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 3473789) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105565935583390) (lf 12765570287955625000986)) (node (node (lf 963857191810515078) (lf 3219847) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16040452263) (lf 15704342535) (lf 16040452263) (lf 16040452263)) (lf 97926090784102505085681668) (lf 6376005665)) (node (node (lf 14832607389) (lf 3162411) (lf 14832607389) (lf 14832607389)) (node (lf 4228325399) (lf 119858847760436) (lf 4228325399) (lf 4228325399)) (lf 5436448843) (lf 128108608413863))) (node (node (node (lf 1237127) (lf 15906676909) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 3440987) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738221977645) (lf 121510330785989)) (node (node (lf 14161191059) (lf 8121024568) (lf 14161191059) (lf 14161191059)) (node (lf 129205167055019) (lf 12080685108) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421881) (lf 999919527894007962)) (node (node (lf 119309428007061) (lf 3244301) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953460905) (lf 589841) (lf 12953460905) (lf 12953460905)) (lf 56630687899719) (lf 7181459491)) (node (node (lf 10671579287) (lf 3408183) (lf 10671579287) (lf 10671579287)) (node (lf 8120639541) (lf 12885491776) (lf 8120639541) (lf 8120639541)) (lf 14832771277) (lf 57731273269289))) (node (node (node (lf 1286289) (lf 16040943791) (lf 1286289) (lf 1286289)) (node (lf 1035920284480454790) (lf 3408231) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 139100906021037) (lf 1540282755446358038)) (node (node (lf 83417800140907063963435012) (lf 2072701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315234853) (lf 15436128358) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595545760) (lf 139103053766869)) (node (node (lf 102814874558611) (lf 3277079) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 16912449553) (lf 12550824083) (lf 12550824083)) (lf 40136939708425) (lf 13134568226422340206628)) (node (node (lf 106113677910173) (lf 3408193) (lf 106113677910173) (lf 106113677910173)) (node (lf 94300641436780481642561560) (lf 16912449608) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 14027448519) (lf 1925227)))) (node (node (node (node (lf 286739) (lf 129207851638955) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 3539273) (lf 12013854883) (lf 12013854883)) (node (lf 11584834534455803985946) (lf 128658162139236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5704933395)) (node (node (lf 1302663) (lf 17248886961) (lf 1302663) (lf 1302663)) (node (lf 92919941079177) (lf 3424627) (lf 92919941079177) (lf 92919941079177)) (lf 4362592287) (lf 119311441764505)) (node (node (lf 47830836387863) (lf 770110) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 589831) (lf 4228243495) (lf 4228243495)) (lf 15235375299) (lf 6376087639)) (node (node (lf 6241361941) (lf 3195173) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447589) (lf 117659019165736) (lf 103916265447589) (lf 103916265447589)) (lf 120410282221763) (lf 61029942616103))) (node (node (node (lf 172037) (lf 13429788191944442740780) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 3424597) (lf 99517145063587) (lf 99517145063587)) (lf 846779546229620890) (lf 8043744303020015894674)) (node (node (lf 1204243) (lf 1859763) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 57349) (lf 58827831894059) (lf 58827831894059)) (lf 35738356260921) (lf 122610379350227)) (node (node (lf 31338296188951) (lf 3293443) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737416622121) (lf 16912449543) (lf 35737416622121) (lf 35737416622121)) (lf 125908377182403) (lf 1585318752055590944)) (node (node (lf 4228128799) (lf 3326251) (lf 4228128799) (lf 4228128799)) (node (lf 3422871575) (lf 136351522422836) (lf 3422871575) (lf 3422871575)) (lf 5436448837) (lf 9076870068535266394310))) (node (node (node (lf 40134926082057) (lf 139104127590573) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 3408225) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311901) (lf 119311307415701)) (node (node (lf 12013756563) (lf 136905775456473) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064430763) (lf 12885991488) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744825) (lf 8389369947)) (node (node (lf 7969822190145161576596) (lf 3162383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 14362001425) (lf 3959857203) (lf 3959857203)) (lf 98531217785703672605851654) (lf 15369789603)) (node (node (lf 14966579351) (lf 3522871) (lf 14966579351) (lf 14966579351)) (node (lf 3825541145) (lf 125357211287616) (lf 3825541145) (lf 3825541145)) (lf 15906611405) (lf 66527500509225))) (node (node (node (lf 1417349) (lf 131407411994799) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 3539303) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472885) (lf 119311441748167)) (node (node (lf 117108257235091) (lf 208915598639164) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 16644087928) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 139103053717709)) (node (node (lf 120407194820755) (lf 3424537) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834773) (lf 102264782405656) (lf 33538661834773) (lf 33538661834773)) (lf 44535120437257) (lf 130307766132963)) (node (node (lf 864779649745649808) (lf 3522881) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 101716973658265) (lf 126458065109076) (lf 101716973658265) (lf 101716973658265)) (lf 14966972619) (lf 59930565173323)))) (node (node (node (node (lf 1204357) (lf 1062978719843958954) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 3260747) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559979) (lf 136354877866086) (lf 105016045559979) (lf 105016045559979)) (lf 6107586627)) (node (node (lf 1695903) (lf 1071986469257216176) (lf 1695903) (lf 1695903)) (node (lf 101716705222821) (lf 3252619) (lf 101716705222821) (lf 101716705222821)) (lf 516155) (lf 119311374647448)) (node (node (lf 84023517438318590189256710) (lf 17249050873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702699) (lf 14362001415) (lf 11879702699) (lf 11879702699)) (lf 55530236715075) (lf 122610245099727)) (node (node (lf 10537361557) (lf 3211559) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571364) (lf 128654135607336) (lf 846777897163571364) (lf 846777897163571364)) (lf 129206509461699) (lf 13208364209916567371814))) (node (node (node (lf 1220741) (lf 15906726061) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 3359063) (lf 125906229436579) (lf 125906229436579)) (lf 35738222026797) (lf 46734814781461)) (node (node (lf 5570207763) (lf 16712130775) (lf 5570207763) (lf 5570207763)) (node (lf 10994736881380318609451) (lf 1187845) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738356162593) (lf 121510733439131)) (node (node (lf 10330428900450345582600) (lf 3449251) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751783085) (lf 11274616849) (lf 106114751783085) (lf 106114751783085)) (lf 1026937276495052932) (lf 6913040483)) (node (node (lf 6375596059) (lf 3309873) (lf 6375596059) (lf 6375596059)) (node (lf 1396149973103820822) (lf 116560715481146) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 7315497029) (lf 9076870068535266164902))) (node (node (node (lf 237585) (lf 61030076833839) (lf 237585) (lf 237585)) (node (lf 6912532515) (lf 3539297) (lf 6912532515) (lf 6912532515)) (lf 95509714830349899919622172) (lf 972894631594852500)) (node (node (lf 29138736029715) (lf 141303956185273) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 14228168788) (lf 3288703019) (lf 3288703019)) (lf 106115557171377) (lf 6241820749)) (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 417827) (lf 15301640209) (lf 417827) (lf 417827)) (lf 127008023044291) (lf 15772442819)) (node (node (lf 35736342749209) (lf 3440955) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953542169) (lf 138551351017536) (lf 35737953542169) (lf 35737953542169)) (lf 6376005711) (lf 16712016103))) (node (node (node (lf 1679533) (lf 16040960177) (lf 1679533) (lf 1679533)) (node (lf 57727649128487) (lf 3457387) (lf 57727649128487) (lf 57727649128487)) (lf 139100905971869) (lf 135804250415303)) (node (node (lf 99516339658901) (lf 141304224653501) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 1187847) (lf 15906250925) (lf 15906250925)) (lf 6644342851) (lf 1135028616763703452)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93089501971846011145191444) (lf 117657945423896) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 12101532526851584983048) (lf 125909316706469)) (node (node (lf 2617548835) (lf 3178821) (lf 2617548835) (lf 2617548835)) (node (lf 136902151184553) (lf 119861129461846) (lf 136902151184553) (lf 136902151184553)) (lf 16040845519) (lf 13355938164705535475786)))) (node (node (node (node (lf 1335431) (lf 59930565189709) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 3178833) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399583387) (lf 138555109113976) (lf 103916399583387) (lf 103916399583387)) (lf 14698586323)) (node (node (lf 139273) (lf 811091) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 3375485) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 516127) (lf 52233044189267)) (node (node (lf 118208171532435) (lf 141304157634752) (lf 118208171532435) (lf 118208171532435)) (node (lf 11745452199) (lf 15301640199) (lf 11745452199) (lf 11745452199)) (lf 46734412161093) (lf 122610177917086)) (node (node (lf 12684894365) (lf 3424553) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163456660) (lf 105565196386356) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053955576194228418) (lf 13208364209366475784230))) (node (node (node (lf 188423) (lf 139104127639757) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 3490135) (lf 125906229502117) (lf 125906229502117)) (lf 33539064504349) (lf 1531270608053633044)) (node (node (lf 5570256915) (lf 991336) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 10201636888) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568160) (lf 8191345281055680184474)) (node (node (lf 119309428007063) (lf 3383707) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953460911) (lf 12482723857) (lf 12953460911) (lf 12953460911)) (lf 47833655337027) (lf 7181492323)) (node (node (lf 10805829787) (lf 3473717) (lf 10805829787) (lf 10805829787)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (lf 13758980293) (lf 57731273498697))) (node (node (node (lf 368645) (lf 7449927727) (lf 368645) (lf 368645)) (node (lf 127004935774371) (lf 3457381) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472891) (lf 52232641470535)) (node (node (lf 29139004497941) (lf 1153058410315186360) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 14630821978) (lf 3288703013) (lf 3288703013)) (lf 141300197728417) (lf 8389369885)) (node (node (lf 10404369013426501148690) (lf 3227925) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12550840499) (lf 15704342545) (lf 12550840499) (lf 12550840499)) (lf 1035945575395639430) (lf 59930162520133)) (node (node (lf 4362346525) (lf 3178813) (lf 4362346525) (lf 4362346525)) (node (lf 66524279119897) (lf 15301640264) (lf 66524279119897) (lf 66524279119897)) (lf 6375989319) (lf 15638241449))) (node (node (node (lf 647185) (lf 16040730801) (lf 647185) (lf 647185)) (node (lf 89462576903014139050622984) (lf 3342701) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808194401632412) (lf 135804116066455)) (node (node (lf 6641530511650192507012) (lf 140754468831420) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488486564) (lf 11274616839) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97322144410151951708749891) (lf 6376087639)) (node (node (lf 2214830107) (lf 3391773) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 128653061865496) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829174317131) (lf 130307497435301)) (node (node (lf 3422871587) (lf 3162439) (lf 3422871587) (lf 3422871587)) (node (lf 1116998273120764072) (lf 136353804124246) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 5436448841) (lf 131407546245323))))) (node (node (node (node (node (lf 155655) (lf 131407411962059) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 3424585) (lf 12013838499) (lf 12013838499)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (lf 5839167571)) (node (node (lf 1302673) (lf 17248919729) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678565896) (lf 3482023) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356244527) (lf 9076798002144061472918)) (node (node (lf 1237015) (lf 7449862207) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 12483354682) (lf 3154468903) (lf 3154468903)) (lf 14161600707) (lf 6376054815)) (node (node (lf 4093911069) (lf 3424547) (lf 4093911069) (lf 4093911069)) (node (lf 103915996995749) (lf 105564391079976) (lf 103915996995749) (lf 103915996995749)) (lf 12175328519692063703115) (lf 1062977070777794724))) (node (node (node (lf 873787397950718084) (lf 68726792429613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 3342675) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844221098) (lf 14430134419)) (node (node (lf 1319057) (lf 2023635) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 3506557) (lf 1400875) (lf 1400875)) (lf 105565935485086) (lf 12765570287955624935450)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 15704580202) (lf 16040583343) (lf 16040583343)) (lf 97926681079912863791333380) (lf 6241787937)) (node (node (lf 8117414157133615939732) (lf 3195179) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3825524759) (lf 125356405981236) (lf 3825524759) (lf 3825524759)) (lf 5167996997) (lf 131407143526599))) (node (node (node (lf 1368199) (lf 16980484301) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 3490139) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738221977629) (lf 121510330785941)) (node (node (lf 10403111059) (lf 141303956300009) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 12482723845) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421873) (lf 1810525)) (node (node (lf 119307817394313) (lf 3260685) (lf 119307817394313) (lf 119307817394313)) (node (lf 7084346957107568115856) (lf 1187912) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630687883331) (lf 15504023779)) (node (node (lf 12819095707) (lf 3424567) (lf 12819095707) (lf 12819095707)) (node (lf 4362543145) (lf 116561118134336) (lf 4362543145) (lf 4362543145)) (lf 15906513101) (lf 66527500738633))) (node (node (node (lf 1417361) (lf 16040911055) (lf 1417361) (lf 1417361)) (node (lf 1035923583082487942) (lf 3424615) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 139100906021021) (lf 1540278906820018198)) (node (node (lf 83418980732527781374738436) (lf 68726792364093) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315365933) (lf 15704342533) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595480224) (lf 121510733455517)) (node (node (lf 120407060603027) (lf 3293463) (lf 120407060603027) (lf 120407060603027)) (node (lf 837768498751226002) (lf 16912621692) (lf 837768498751226002) (lf 837768498751226002)) (lf 57729796874311) (lf 13134550210374361710628)) (node (node (lf 106113677910169) (lf 3440961) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288703145) (lf 117661971955796) (lf 106115288703145) (lf 106115288703145)) (lf 14966989007) (lf 61030211084387)))) (node (node (node (node (lf 548883) (lf 1071986469458690250) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 3162443) (lf 15235080355) (lf 15235080355)) (node (lf 11584825526706189451290) (lf 136354743648356) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6107619411)) (node (node (lf 1433735) (lf 15638077617) (lf 1433735) (lf 1433735)) (node (lf 128104447402149) (lf 3473779) (lf 128104447402149) (lf 128104447402149)) (lf 532543) (lf 136903762043033)) (node (node (lf 5838675991) (lf 7382745150) (lf 5838675991) (lf 5838675991)) (node (lf 7449468967) (lf 1105992) (lf 7449468967) (lf 7449468967)) (lf 8338874188302428700867) (lf 6376087631)) (node (node (lf 6241624093) (lf 3227941) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447573) (lf 119858042454056) (lf 103916265447573) (lf 103916265447573)) (lf 129206375243971) (lf 61029808365639))) (node (node (node (lf 303109) (lf 15906726117) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 3473749) (lf 125905424130211) (lf 125905424130211)) (lf 855786745484361882) (lf 1744981)) (node (node (lf 1543675923) (lf 1728691) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 1105925) (lf 58827831861283) (lf 58827831861283)) (lf 35738356260913) (lf 122610379350219)) (node (node (lf 10330428900450345598996) (lf 3326211) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737416605737) (lf 16912539772) (lf 35737416605737) (lf 35737416605737)) (lf 125908377247941) (lf 193520355377184)) (node (node (lf 6375612447) (lf 3359023) (lf 6375612447) (lf 6375612447)) (node (lf 4228177943) (lf 138550545711156) (lf 4228177943) (lf 4228177943)) (lf 6241787981) (lf 9076870068535266394278))) (node (node (node (lf 79791760605864921497911300) (lf 9298226494919463764140) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154452519) (lf 3440993) (lf 3154452519) (lf 3154452519)) (lf 68723570810925) (lf 121510330671253)) (node (node (lf 14161240211) (lf 136905775456441) (lf 14161240211) (lf 14161240211)) (node (lf 1053944578930204834) (lf 589829) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691323553) (lf 6241869853)) (node (node (lf 7969822186296669536392) (lf 3211535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 14362484822) (lf 3557187619) (lf 3557187619)) (lf 98531217821735768159698950) (lf 15772475619)) (node (node (lf 14966841503) (lf 3178809) (lf 14966841503) (lf 14966841503)) (node (lf 8120639529) (lf 126456722931776) (lf 8120639529) (lf 8120639529)) (lf 8707854109071898132676) (lf 15638257893))) (node (node (node (lf 1679493) (lf 1076488969238724782) (lf 1679493) (lf 1679493)) (node (lf 31338833174565) (lf 3359083) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472877) (lf 122610110881991)) (node (node (lf 99516339626131) (lf 1711436585126035516) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 16912449541) (lf 15906218155) (lf 15906218155)) (lf 4765294659) (lf 139103053717661)) (node (node (lf 120409073901723) (lf 3473689) (lf 120409073901723) (lf 120409073901723)) (node (lf 29140480991253) (lf 105563317338136) (lf 29140480991253) (lf 29140480991253)) (lf 57729796874249) (lf 128108474425541)) (node (node (lf 864779649745617040) (lf 3547567) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 136901614280873) (lf 128657088397396) (lf 136901614280873) (lf 136901614280873)) (lf 16040714443) (lf 59930565173291)))) (node (node (node (node (lf 1335429) (lf 1071985919098699946) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3342667) (lf 1351717) (lf 1351717)) (node (lf 105016045559963) (lf 138553901154406) (lf 105016045559963) (lf 105016045559963)) (lf 6107586579)) (node (node (lf 1695919) (lf 1153052362329948336) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 3449251) (lf 128104984289445) (lf 128104984289445)) (lf 4228341807) (lf 136354006220952)) (node (node (lf 87421443301523) (lf 141304224751809) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702695) (lf 14362402902) (lf 11879702695) (lf 11879702695)) (lf 46734412128323) (lf 122610245099679)) (node (node (lf 12684861595) (lf 3309863) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163571348) (lf 136350717116456) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314800843) (lf 108202919607636519910162470))) (node (node (node (lf 1351813) (lf 139104127639781) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 3408215) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026781) (lf 1531274456545771588)) (node (node (lf 1812127763) (lf 16577781975) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 1089553) (lf 102816082665643) (lf 102816082665643)) (lf 35738221944865) (lf 121510733373595)) (node (node (lf 84122774184073) (lf 3482023) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879702701) (lf 11275477032) (lf 11879702701) (lf 11879702701)) (lf 8412670172895966150788) (lf 7181475939)) (node (node (lf 4228112407) (lf 3375413) (lf 4228112407) (lf 4228112407)) (node (lf 1396146674166186006) (lf 117660227125306) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 7315628109) (lf 9076870067985174806694))) (node (node (node (lf 368657) (lf 7449960527) (lf 368657) (lf 368657)) (node (lf 6912598055) (lf 3375461) (lf 6912598055) (lf 6912598055)) (lf 106115557187765) (lf 990909030104334484)) (node (node (lf 46730922074131) (lf 141303956054201) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 14362001413) (lf 3020251173) (lf 3020251173)) (lf 106115557171361) (lf 8389369941)) (node (node (lf 32437539397651) (lf 3326223) (lf 32437539397651) (lf 32437539397651)) (node (lf 417811) (lf 15302008932) (lf 417811) (lf 417811)) (lf 127008023109831) (lf 15772442787)) (node (node (lf 2214846489) (lf 3473723) (lf 2214846489) (lf 2214846489)) (node (lf 66524816023605) (lf 14227767368) (lf 66524816023605) (lf 66524816023605)) (lf 7449747535) (lf 15638257833))) (node (node (node (lf 918828892453732484) (lf 17248936169) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833174537) (lf 3539307) (lf 31338833174537) (lf 31338833174537)) (lf 7084401006900703232156) (lf 119311441649815)) (node (node (lf 117108525703317) (lf 141304224522429) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 1187975) (lf 12684992677) (lf 12684992677)) (lf 6644359235) (lf 1135028616763637916)) (node (node (lf 981886983952629915) (lf 3195163) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782372) (lf 119856968712216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12101532530700077023240) (lf 130307766132933)) (node (node (lf 2885984291) (lf 3195205) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184537) (lf 125358687682646) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297862) (lf 13355938164705535475754)))) (node (node (node (node (lf 1597575) (lf 59930565189677) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 3211601) (lf 29140078370853) (lf 29140078370853)) (lf 105015911276715) (lf 14295916739)) (node (node (lf 270353) (lf 811059) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 3391869) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405487) (lf 51133398278171)) (node (node (lf 711652314142883974) (lf 3162371) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819226795) (lf 15301927012) (lf 12819226795) (lf 12819226795)) (lf 55530505183301) (lf 122609909481630)) (node (node (lf 14832378013) (lf 3457321) (lf 14832378013) (lf 14832378013)) (node (lf 4228325427) (lf 12080185396) (lf 4228325427) (lf 4228325427)) (lf 1053962173398221003) (lf 128108608643271))) (node (node (node (lf 319495) (lf 139104127639725) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 3539287) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860085) (lf 12544200348022960848916)) (node (node (lf 10134659219) (lf 8121024568) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 11274616837) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779502624) (lf 999920078253867162)) (node (node (lf 88520954912905) (lf 3211529) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751766697) (lf 12483436602) (lf 106114751766697) (lf 106114751766697)) (lf 56629748359235) (lf 6913024067)) (node (node (lf 10805829783) (lf 3506485) (lf 10805829783) (lf 10805829783)) (node (lf 4362543157) (lf 128655343566906) (lf 4362543157) (lf 4362543157)) (lf 14832738507) (lf 57731273498665))) (node (node (node (lf 368669) (lf 13503516619794991923246) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 3506533) (lf 127005338443943) (lf 127005338443943)) (lf 103916399665325) (lf 52232641470487)) (node (node (lf 46731190542357) (lf 1153058410315055288) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 15301640197) (lf 4094042157) (lf 4094042157)) (lf 141300197695649) (lf 68725718556749)) (node (node (lf 87421711769747) (lf 3277077) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148170915) (lf 15704662122) (lf 12148170915) (lf 12148170915)) (lf 1035945575865442438) (lf 59930162520101)) (node (node (lf 4362346521) (lf 3277117) (lf 4362346521) (lf 4362346521)) (node (lf 35737953443865) (lf 15435874376) (lf 35737953443865) (lf 35737953443865)) (lf 7449731143) (lf 136904835899561))) (node (node (node (lf 253959) (lf 17248919785) (lf 253959) (lf 253959)) (node (lf 89464347826477860678582308) (lf 3211631) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298010295745849426076) (lf 9076798002144061571270)) (node (node (lf 7822122132367603810436) (lf 140754468700348) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 11275395112) (lf 1433647) (lf 1433647)) (lf 13356277955) (lf 6376087631)) (node (node (lf 1946378261) (lf 3178785) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 136349643374616) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979639883) (lf 1062977070778040516)) (node (node (lf 6644129827) (lf 3227975) (lf 6644129827) (lf 6644129827)) (node (lf 1116998273120764056) (lf 138552827412566) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 12396576851988690042896) (lf 131407546245291))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x24341d988c10df62284575863d116a32945694d4783620ebc4b6893513ce351a6a5c08502b6253c4bbca9b12ed352612987d515c5351e260830100b62acc0008aad121a242c2f08d45810a253c49289770e02056a6a1c4831a831c144864d3f8906243269ec34509d1000e08780029a77118c2144d3987261e1269bc70d121934ce018802d1a6534d629780769a67181c31e4d31887223b2697c9bd0506349e49b899e9a47228c4db8aab151127fe38a85970d8904b6294865080bb213403b400393fe2b5c691848f159622d42418003025a06c40aa805d00b62acc017802d005600041d58d2715c6125424d8ac702b230fc4ba8ac312420dec4d889b91266266c48d8d2d157e0ccc13e4d2d8fb234ae1fa88dc9a531b5c3204d2780b62acc0008aad092a126c0ac8977124a253c0428d2590b61c244844d23825a347a690c6fb1211347e4608aea9a3b1bb447d4d1b95422a7a680c933153e23b24ffcad71a022bac001812d020e27fa68cc68b11c1345634588de9a1321744894cc1806200b466049ff916a34345618d09157e27fc5718d150766227c45081df15960fac68c87b9198d346645a8031005e00b40158283133624cc5158a590c7a1d9c5698adf0d161f444704d1799ee329268ac8b5005e00ac4e1893d13320a0c0ef87b919922b2a689c3eb11b927fe4ff88b5006200bc016802b050626644cd893d1266270c5318a2b0766227c45087990c7a14ec569868b1a23186c3424d0f92362b2a686c02f005a0d2c1bd83b31a1720fc4db4d0983be2b2c683c3f50fc2336a682c6410e462432681c93314c9340609688c099ff1c044864cfd8df61a0a67dc7c3118533e638b868899ef1bec4864cf5868a13aa678c8510f5d000e0878002955f166436249c186f609d649d89c0800733c456b8003157e0ebc13a8aeb0f7209245574ccd87ea338213acccd116e09d45714ccd849209d45718cf50f72333267acadf0f8e2b3a679c46f00ed33c60018abf049204b44618aeb0fc22aba677c939146133b629d868499d718f4674ca5d150e28ba673c37b19cb28c4671ca53137d2abe0938ab5155e00a40ef8acb07ea0144670c3450545337e5028cdd954228aa66dc8b5198d33661f788e099af0dec3b38cd598d626f2667c73d198b214c3c94cc3915a0e5265dc6cd11d9274639a87668007043c00189d115ad27fe3e28ace93a309246628aeb116a1ee41d78253199e2b8a494ccd111b9000e08780028dff102431cc93d13a112de33185df12110dd6017802d06f500162ba878d1341000e001812d0362041c1d683af04a6093c66186ff15d62b3c56b8ae3116e016c5598031005600140008aad06ea02144a78951124a24a44bb89ff0c72056a1bac32b03a600bc0168cbb1406281449e893313a226e425b840906ea2b1c56181df1596246c22b83eb09d512de19581d3005e00b421884b71596246c2758cd187d60dec5614a0b8fa2236a3c6c9391415101e41b88fc8007094c00142758f1a242a001c27503620c1c001840719a1334e428891299a32b8c124812d021e2b5c45b8cc30f72333e56787cb15be33363a387af199721444854cc987d6331e48d88dc998b1f345674cc3956600c4017802b000a2ab414389a11272282c5678cbb0aea02142a78951197b2a544ff46a18e7a228a13ac05b036200041838cbd02b609d40968107021e094c35088c515d53306304863c8dff04b446246a195ae2b8c45b8003080e2acc018802b000a2ab456786ff010a254449489ff0c73153c2ba8a05126628ac4868031005a1bec39186a1194a18e45694cbb806200ac65d46ff8dfe243265fc46d09d532f61838975124226c40ef805d15660cca65dc5750ba615e2001c05d00b6000c0008159056232e64bd89a9950226a265bc34d087e0dda65ac34b0782094c1bd8799196726dc658caab14c532be45488a70ca619541cb81a5195b172403b4cab8a421d9a654c7350ec9329e30488a2990f16fc6434ca58c361a2c3414ca38f061e042e5884500ed32863c187810b9614c2646c5f31919327e1638816993b09743ec87b29937219c04c4c9990c2205a64bc8b70a0a17ac2ac4c95916622c2649c73710361fd2648c737103630ec3fa8c8f953a29be5558a6e991b0c9c04c4c8b8ea6009a644caab1331321e2e088fa990b22bc20d86be99070adc2154c818e9a22c263fc113022231da63ec3b30f2a31ee4e48c79950e29a263bc25504ae30de61b801298eb034c31d4c7386ee085c3c24c7181a60dea637c429039e1afa636c1710d7d31ae49b8a5c98d3043c1da4c6784a60eca630cc611469319649989b906f1318e491801298c324f45144c5f8f72236a620c013044a310262ec62b0c52009a62dc6e900ed3166233883c98af0d8c1b2802698ab204440b82fb0b8201da629c94f18a3018c627c9251285313648f801298971d542cc88149893205c623c7550eae009a622c0e31887004c620c063123e2a644a0483f9556270a41ec83f107a01da61fc35d08ae10a261ec495121530ee22488ea9873164c2874c37810a248c54d894e986b253c0424c3391d230c649a8aa2985f140c280880e985b18943138026985709743d94c2981f21952613c3cb1181309611d87829847308461183cf079608ec5c34c23877a0e54610c3c507962e7260fc035018206540b9808700ed) (ReplayFast.packedGroup 6 0x32be4598ae3116a2b5c0008abb1a9232bc5698607006200b4382863d145224f451a8a890cc6228c3c789129ad7000455d8d0d1a920ef446f4d498d221a3c5698ad71a9234ca686c3bd00022aec68688b51166238c56b8ae30d2235e45698acf1452181c2a287051aa724f451a86629a1b0ef446e4d0595d6343445a8d049a1f2b3c39a854513a236bc3cc4d0d95d6343c57589b9077a34341e38d6a9a1b000455d88e10d1e34166dd8ad693732bac6a989b8945724f45318798937328ac5618001157600bc0168dbd15ae34346df88b315c60d2c1bd89b9137a26fc49989371272266c52e8a311af2238c3dc89d115be1f7c5678d05157d36fe0008abb14562b0c6de8ad71a1a237446f8d791a9328bc49b8a5d1b253436017802d07ee0fe45658abf06960dec4dc89bf126624e44cd8a311a9235e446d88b315c6094c2478d0c9af31a446bc4dbd80022aec34788b511be22d40008abb0d1e28ac561802f005a0fe455f834b06f626e4499899b11b63526017802b0f7235226a9caeb1aa636ee6d88d0e9b6b2a8c4744d95891235026a9caeb14562b0c0008abb020e2b5c3478d531b6a2b4c017802d122a2bbc6ce8a31127226fc6ca4db5916a00c4017802d0056186c34288e10a761ee45678575140a24cc4dc8d949b672aac52b4d5380022aec3478a2b1586041c017802d07ee2b2c1a5837b137e24e451888b5006200b46cd8ca50d062b4c30286230c7e1b2456d4d05805e00ac12987c50505334654b8a389457354c0008abb07e200bc0158db3159636d46dd87b919a235a44598caf15c62b4c6998a2b145e24cc49b899b14ba274456f87df157e094c1414cd180022aec1f88dbb0d222b4c6688d049b77237447188b30d222b8c5698acf0a8a181c68287051b7331843314db7955628d26dacdb31a1d3346515893319a136ce6a98db1891e35026a4cd49050532be4548ab5005203e4657839705ee0e626a9cad7116a000455d83f10d1e354c4704daf9962295a6c9c7b90faa1f6c6d78ae29aa71f8455f87b9005e00ac6a987d50fb60a0c5718d9315bd36be4e88ade9b5b08ec3ee87809b5715143c94da98e9222c26d3c0f302e203426d2c3dd1181368e11d87dd1b431d2441787808baf17542eb4d9f87ce33d26cec031005a34a26b8c35d08ae0e526b6c3e7068a1382000c00115d6359e1e888c092af021449889568003043c0004d5d887e102a68bca631556280a002c8ad1021000656b8001000a0ef445a88dd0fc20f3455f49299ace19021d7ca2b15422932002c3c91a1d000656b8001020e345c002868b15a60ebc494848f159524a66828a2b146224cc49c89bf1251341655a8031005e00b401486410d8e1b5c57788ff11f610c4236847108de2064561807706fe212c31e89bd15be227449b8a5d0ed124a645a8cd111ba24a41f58c5e99a3266c017802b0f72354c6b64c5f86962b0a1d7c68b15a62b3c6cf8acb116a00c4016802b075e317c3208a2b1266281448686fb0e4a1c042b98adb0a76188c3444c5f805e00b436386d715de23fc218846d08ba2b0c563837f069a26ec205893513a90ebe018802d005604d44b589331456190436386d715de23fc218846d1ae1001668b8ad7116a041c018802f005a00ac6ce8acb1ad22b0c1a58cd1075e0014569837b137226fc499893912d6281451881350c822b3c3938c5f0af1001645a8031005e00ac30d868511be236c567853b07ea1ee455f80050505334645a8d6915860d2c018802d005635746688ad3137226fc499893912d628c468281349b3b041c56b8d17091e36745698d9f806200b401581df026a25ac4b68933126a28ac4f38641097a1b1c36b843111fe2bba6cec8b5194a366e37d8d99891e24326cbc4ff0ab5345e687848f1a2e343a6cac34b06f5345e68b8ad3006200b401581df026a25ac4998a2b0c821b5c48a8aee9a2f2b5c45a81071a2d364e6bb89d09b2305c42174d8f908601da6c6c46d11fd268e49d89a29b1720bc44a4d8990b624224ceca971339361e6c088ec9b0b33ac6554001821e00024e8c031005e27426c1c8471abd360661889ba9aff30c45164d7d8a8a35ee39a87989af334cc5694d719ae22b0a6bbcd61133535d642e890a9ae717cc44c4d71805e00b4015813506fe016c4b54d6f864602626b3ca2d0e6224d45274d47946223b449c8aa69a3f1b34395499f8faa236a001c05b13c9000656b80031a8e2b2c00083a5075e0eac6b3899f1a3d175e2eb8908933f2b2c017802d005622d409a896b12de24cc49b89b9133e24a43dc8d6d850635ae3f08abe93bb277422a4d6987d6237a6b3c91b1a3d016e55089b8800306c4000805a925300bc01689289a9b1f044614cd1916a00bc0168cd111bd016e02d8003020e35341de83cd07a22afc57588b51acb1f8446e4d63940a35865508a589abf212403b4ab3907e266202dc1b11abe000602d8ab300022ab4486890b0e121c041878d4a9abf000c0838d5e92e3294c4b84d5f9a9a0f4448d8aea9abb22d468b4d4d806200b4015813512d225ac49e8933138628ac6a64d5b916a32926a3cd4715ad3566429879c9aaf270c6aacaab13c525d654c89749aa71f543f08ae304a62afa6a3c3c9000600b40158d47026935460e784a69a9f24342f0890a9a8f25ac4998a2b12d224f44e18107006200b46a3848f1a9b)) (q (ReplayFast.packedGroup 6 0x390448a8e769cff21bc44c4e7784e22d7c39b8e5f0f7239ce3b28a57127a298c5a38e699cd21f545ad4e698f7215146624e5f815602a43cb88989c8309c45af87370eb602ac054806900ce2d9c427881b12622a8c49a8a5b0eca1ee4499c8950f2f2144139c705121109c65af82170f2e24cc4b589c513ca39a45b18e77168609c47398b3704462cec139835d07320e54069843108c639fc5b38b4f1036390472f8b329c831a445a58b470c0e148436b863d1afe23ba139c737042e39cc59b822316762d0c59f827301a639fc5a78e8316661a445a58b470c0e148431e8a29127a2a247204e8396862cdc59f827301a639fc5a78e5f87be043c72f4e7f8d1e2d1c5998e7d83be01341ef813484e7085c05380a507320e741a48431078e12141da83b3020e09b40a484b903be2cca138ce77168639a45b18797126628144f289c512d6085c1de88d911a239f459d83ef07e22cdc5998e7f167e12141a983b50766043c124827304da09c41298b4f16b6390c5a3857503be14ec25c81350f6610c406988ad07353a0661889309cff1e5c49989c51cd22d8c73b8b431cfa2cec1ae83f116660fbc59b88d911ae0ef44b582170eb602a45a381df009a04d4069839b08c6378a73ec8d9077a085c05480a504462cdc14f82491cf70d2c73cc48f076539de7348b631cee0fd41f58b3704462cea73bc2171cd22d8c7398b3704462cec6b8891b0152029c0448087095213a273ac353076939ce05480a50fc20a92618cc3114b539c63dd88bc9c7b38f4737c3cb118538f605480a50f721f2471e8b369cdb120c24a84e708ba2cfa735c7b9117939a610b8e691cae2cda734c0a9014a22f43dc8e3c9ccf09b425d4e658a3e1d8a731c6111899398637d86ba9cbf04c40268b469cbb043c72dc485076925064a08b5e9cb31b5c4744dc383be370a48fc68d168e383c5a547978f2e2cdc48f8b631caf1f247264e558c1618346214e4d879e230a52cc35f06c2009a48fc797166e29645af8737123e2d1c3e58e4c9ca71f5448a88dc9ca304cc727c9c3155625a2726c7631c97206440d8e4c9c8b034c1cc4e3f8f962d1a71ac0ab0152206444d494196ce24c640d88ea923f2d1c7218b4f0ec214443cb8b3704462cec10d8221153e2a2c538821716be1cdc57a8ab5015602a4290851f0a2a2d2c3488b33009a247c1de88d711b20fac44c8b4310a2043c0ef813312d224f44e18a35124222841ab87f50cca004c2ec86fd126224ba490c48f0769247e5a7875b0116021c034806700ca2484302860f123e2d4c42786e5122a23fc32b846301e605cc38f8df492431d6c5af873700d2019c71a8e3f109e39141ca491f95ea2ad404d86130026247c490894100c6392c726ce4916cd392e36e88e89c6b38fc1ca84311c6a392605580a90116022448a889b1c8f225c3ea886e9c8b118c59f8e4186a6228a71fc34911451e5e10b80a9014a1e5c5ad8e3f16c61f6415288d707ea39045a14e438d162d1c2908b4a9c8302ac0548d0f113138fe3cb8b5b042e02a405287d71c7b0a9471dc3bd118138e63e38b469c6f242442887ac98c702ac05488191036226c48c8b6692472a6c4914925924a146c6314c5398a6021271ac8eb16cd26b615884f10b4e1c2438089ad1263160c4988a169c67213c44a4e31821e0eda715c34b07691e5e10b8e270f2e38ac46b8e249c5f1fec3fb85ab0b0538b64298d0c9c5702a405282a511a63892701c3ef05491e5e3c480ab0152022c0448e270f2e20647014e2981ba0de2713c7bd168d1e5e52c821716be1cdc3b18b470a422d2c3cb8e25917a2d8a711c85316bd388642987949c3f10cc25e4797815602a4052868b0d221f845a78b3311320a7c152854510a209241de83ef0f2e2cec534834b021e24dc4e483b69c3b0d3459f4e1b8df61afa70cc94100c5385e1e288c09c2b120c4854e0d8df61c047064e138c0e3846070863a9c1f1f1c29087629c1b1aec5a94e0b99d61d8a626c92118993826241843109cd381e2a28662986730cc5164e05889223b2701c86f112d380607083789bff14843b18dfd9866296a6fdc5211bf31d8c674863693ff188c4ff4a83810a217c4aa8a49150537de66a8764941f2a64507447b8a0216f429b447988f601c423c4df58c3a1afa68ec9191be633cc4238d1c9be723fc47e86ef1b0537c639a8737182a218460c4def8192047a679c47119e537b62e385c30efd37ae43482610f5d36f62ab8dbc9bd317242984de7916e00942aa87ad0f6621a41314de590d222626f1c06700d202ac427889a9bb7375c425884d1bb537863dc803700722b443e287cb15ca2b846efc7470f0537766eb8849108e376e62d80771bb311c447f4dd791f623f42378c5a9bab0f6402681349ba737445ef87cb172537463de87bf1711373e3808c0698b71bac62d4dcd8bde178c44c4dcb88da0e5a688c68d1a21372637d8dc4993721a464d4dc78f6e371642889089b87121425e4d5f833e17346af4dc187ae23026dfc32505450cfe19f82a494132a1c5044dbd90ce1eb26ddc8190efd35e624a8d409ad72b9c40d8ade9a930bdc03b4d0f90a23436247890a9a0b1ccc12487ae927328c43b4893914bd32be1f888de93730fc446e43a195d626e468283bd1a1a1ee46b588b511662b5c57183a7074a0e846578ac307822afc3ef8d0f15bd) (ReplayFast.packedGroup 6 0x214444b8ed11062388c5ad4f4996a61c047a48b431e9b2434736c0a9014e39b27a5cf43122e2d0c7a4c48f19fe2d4a7a3c0ab0152206440d889510c22d7a7a2c25d0f5d3a167428f4380ca01a437b4f4186ba36a279fc7d10f5d3cf654f88e89e331c346cc4e8596a63a1478c4f378e02366278ccf37015602a478c4f3b9d5a1e5279ccc5705913cde4288f2f16a53cd642080ab01522454799c7db11353cc645e87c1168d3cbe38089089e5b186c33f4ce38e8e08ec3e98782946328c467183789e57043c1e48e97091e3ca675a83b4997f02a405383eb197d18b601080250c593c9e41f8a289e4b1cdc3b24f23876a31fc1d9495192a20212790c7cf0efd3c7e2b387289e3b214444b4f1b90a6242278cc841112d3c5e24a890c94a3294c5284f119e222d6a78ac02302e2392a647cc8f0fed3c4e4578599189610943624f118e8e2d5a782c0a7014a0fc43488efc9e03077c74b8ea39d461caa777c43f11d93b5640788ad08513a8e6db8a4a9913228c1418c89151138d67518ed51e0a38d47808b631a2b22d468a4e359e0a3bbc5b38ed50df61b1c1de8f1116c638d43dc88be9e2322d434588db1e163c3e3ed8b569e1736647858b4307d62cea786c08715ee04e405f811e9e170d2c1de80a9014e24346cc84831686139c1fa8431166e3c2647682231e0f2aa413a83769e0b1bec7808b631d07246c7414f0386ba10a2780ced51dff230405380a5077a0f141e88b3b16661a3477ec0f902a53bee05480a71a7e13a277cc8c116c53bde4d182869deb077c2248ef38e5623b4778cd1b14993bbe76a808b010e1b9438e4eed8e7a1e4a676c10719d93a4629d8e909dcf034c7734eeb81e60e6a774c3fd01f2100a773c5110ca93b9675888b09dc7088c6544ed98a12156a6d9cdb313853b5675c86fb00d2019437986af0d623b5441880ab01523b64770cdc5112d3b7e404842e9dbb1a3c6574ed99db220c4044806711ee21dc409880f042622b41648edb9a7e10a276ccdc51da53b5e11d82a49dab2d7c484885110a62d6c7688ecf16c53b4e05580a9113223cc44a4ed1815602a448a87d511313b3e45e88c10f723b3c71c8b569d9f02ac0548841113624641e58b429d9b37144074ecb83be1caa764c0e106f53b1e1298794927b24f4544834b1145340e12988a30f2a340c5454ec5952e271a533ca9714cd3b0e111837719aa32aa760c49512253afe3a7880e9d7b12244864eb980d2019437c4d53915a2d2c5a7808915ee236434a89b907f22d1c75b8eb904c6354c5ab8ebb90821e026a9c6071d5614845ad86370f6628a429d8d529d732d1c4568b4f1696022c57b8ab9004a08342ac8ca10f662d5c7558b5a9d6f019c55c8207047d3ad651e8a5313953ace0a2813d01a13ac601080230eb13abe51b8aa1151538f63dc8e3c9d5b094c59b4eab8c0e1514630c5210cc6318431b4c8b95ee2ae43a88c8a9d5310c44764ea788ae12a26dccdb91ced3a9630380e11d3639da751c08b010e1c7a750c3f102a53a7e3e68b469d3b1f344614e9b9452043c49e8a350cc939a673483789d33148431b4e97821e199274ac851112938d605580a91c6939ce21883769c7b09c45af87371c7a39ca749c6070c6d3a4642887929d1b342c1da4e699b6e26da71acdc51131298e5a38a630f721ef43e58b5b166e38d41fa894094c72d1c5af82710e6e1d6c05580a900d2019c3828e3d0eca295c49e8a631cd224244288895113224544274e478dca1aea71ecb5f015602a40458089103224dc4698e469c6b22cc46e8c63923625066d88b42926f206c71a891516cd247e1388b5f0e6e034c4a08b33123e2d9c6318b4b12721a3c5a78b470c0e148431e8a2f126e29743b48cab0f72245471a4de388da2d0a48fc7371036247c5a58c638d2224e65b18b47126b1f1c45e491f92722d8c36b88e9154624d45168a5b1cee247c5a749399bc62d3c5a386d70a4224e473b494181a61d6c03480671c7a25045b3884f1ace2d8c7468c629d1f0fbc46e4e8d96be1cdc1388de3169e1ee4745c0ab015224ca744c7050e5139de303863a9bc71a2c7218b4b0ed21b5c7444c6396be1cdc1388b6700d2019c3ad884f015602a43b28a5714b624f449a8a63154623a436b8b4b0d162d1c5a78c6311a624ca631c06900ce1d6c4278b5f0e6e02ac0548de3112e1f544288dab16b5250673b89411d1623fc034806518c53a2e5af873704e2049c4a08e3d1cee034c045808700d2019455c88ff0d8e192c5a580ff00460314060859d0d8a1c7c6b38b631c861da4744cce90c813a1e244890a9d0b1c0448c8e839b322d0a71ecb5f10362d9c71e8e77922a24645b18b4307c70f8c4604e4b8b3a1b12720c48919fd38f64a0881916be206c47e8b6698c7192c379494196be39045b1894110362d9c6318393071e392c73b4c63928239045b181270eb6019c0328ab9167603f41ee8021048a230c5af87b918c638f45a149419c822d8c13889411b4a2cea4a0c43116be1cdc1c9838f1c961d9452d89351546250473bc46d16860f8c4614e4b815202943dc87c9054a2cda720c12701a609c45af8737011601a40328ab91c822d3c3458e43169603fc01180c501821674725876914ba24dc517863d0c82182436386c316a5392e7258b5e9c8310c47208e77103239224f6c4bd127724ec4f64e778862))) (q (q (ReplayFast.packedGroup 6 0x3e662ca850e9f2f183c5f44f95885e109c0cb8c549b1f21146c74ee5819e3b924feca9913f93e4e1a984950815355630e86e511fe37d4652c6bb05f6065c6438076894b072c0e78ca48947129404984a2946b0f240ef8e97097a355451a4f699546293c36e8f6911d93e4624e87138e2624327c7c5590bca17cc44a4f8d8dde1bb403b4f8b80e601d423b4f8987320e540d080fe9f0f2efc21c8bd0994332847c2c0390f0530b601b822f18593e0e2e386029bf71cd46fd4f81878e3dfe1a9848507653df63f08e8e9bf318246fc4f7b9516228a7bcc52117b531f6129873d18f93dde117878099bf18dc66f85749ac7358c2ba4d6f808e35ba7bac035007219527b8c6091d313dbe3ed87869edb186c3458652994f1484653876318d62a3a7afc5c5112d3cd61118eaf1dc53c9e0e586889e17008c0128f4a8a171afc360850b0b393bee39a873718253b3e0cb86c29aef35dc141494d95322532757ccd506ed397e280859c9c971e4c6d787629c8700d40d08d829c7b228c75786629aa700d401c865692730d341bb49338c6e33a43b346b3927224cc3728b4b1e6a2d5c3d386b316b61b1c3828eab168d24ce36387a70d66354c3ed8b5b015602a4499882f16be389e42982729aa7354c5b34d8b903623a26a9cb571b622d0c48d87051e163bea62ece2716b5270e08786668d6b226c44c882f10dd1ace4e189390e9e362c6a988af15722bdc62e86b30d6a38f459f8d790f4d38f6163881511f210b26a9c9391b161b943ea89c30e9e22cc3d3865b1c6a1b1c4588e3d0b321b147ad8f1311e6236c46e87051aa538f63a788b31c79296655c8af714b1362e3ea89c30e9e24e445987a71c6a019403486f90c3a22c46c5874f1c7b196c57b808b0ab2378e43087ac9b171d3c2cc86c51eb6109464c4c8b815602a44308d8a988f35fc31b4a2d952e28b2534c4251161270e3ea89c2938f33a43b149c3938622cc3d38c6311b5270e3d389c30f4e318c4e34a5d98621d9252dca9714b5271e72f87a693871f4471e8b568f4f24e471a808715ee2d3c3118ecf16c622d4534868f0f4e1a244e18def1161270e5a78e351d9e2d8c49c87a714d2392c71a8939169e188c4e38ecf16c622d43d3868919162d6c4568733020e29a45a3868f16661b945a58ab915ee1b1c6238749017e2d5c72187bd1ebe270c655821714ba2cec1a580e107860ed4793864094bb2d3c71a8ecf16c622d449c86230f4e1a240838a690d1e2ccc4e3839b073210c42368463077a2d0c59f81df1edd270e52b8a5d15562a1c4e18a2f0c8218dc07088a116760ed41de83c91bc60e5a725c623116a1a24347808715ee022c0348e4b023d322e045806919161d3c72547a7969e3b3c5b189c7116a2bdc0458f6d0a121e9a7b6cecf16c6271c49c8b4f116a188c71a8ab915ee22c47b686c51eb610842128c57083615545ad8f711062312a7b8cecf16c6271c05480a716be214c48a84e71e713db65a789c71d9e2d8c45a8af7011614143d3c7a70ab53b4e4288c3c92db2a5c4b64a699d9e2d8c4e389151c6a24e45a786231d9e2d8c45a89c70dca2d2c341867f0a763b4c5a1848f11be236c3d387b9077a14ec083808715ee2d6c7b6811f07e20fe459d8b370696094c1da89c9150e29a4711879a9edb2bdc04580230ab53b4e0438af7011601a448b8cbf11be236c59d83f707ea1ee4599811f1bde2cdc0708e4b11621ccc3a4874f16ae2d6c75cc2231969271e4e38ecf16c62d3c03280690d161be24e3cb67169e3b3c5b188b51272188c71a806700ca1b1c34181071d723dc459d8ed31eda11fc59f8eef15462a5c4e3834b0152029c0448087092a12a477f83b516860ef42704f6d8d8e24e47678b631c6a2d3c45a86230d06041c33f80a9014e2ae457b8c570a0a13fc36286550836108478684e116863b662478efe9da71b1c49c8ecf16c62d9c71a8b4f116a188c3418f710cfe2bdc0458ed3023222c46458ed89ec7246c4cf4ed396760d2c45a86230d06041c044808700ce2ae457b808b00d22ccc08f83c3018e3db41da89c515422a7c77788e911da242c59f88190862214478a8f631da53db604580691ed93dc649c8eb91d9e2d8c71a8b4f116a188c341808715ee3c14599811f1bde22d43118683018e022c0348f711edb120c24a8f6d167d3dc645a86230d06031c0838b671ee23dce48d8d689ee30224043808b00d22d0c25381df07923db459f84391edf0d4c25e8d5707693db678a842f11623dae40686c49dff0d2c70283bf1ec9281e54b8a069d9f2d3c7678efe9ed3061c3954f678e7a214c7634f6595463b141da4eff80ca01a477f86f8939b27bc4e64f399a1a2d0a769c8b1101e20442cc82111e711e9e49c86231c6a02240338ab915ee022c03485550f4e22c462b8f5b0d8a167441888611022084416447a78f3e1e9c7694e4b8046031c7254f638d8a20342164f61901a10ba7afc8ad127202240338ab915ee120c24a848f167e2d0c22e8429084e05c41098c4705953d7624a83b49eb7021c0328f59819a05ca7abc85110213d5629086409e870fcc2704f3d95423cf2742c11f1bde031c21449399d0a2d5c7a189389ea715147a8c6630f263d3e63c8a3a9e970d9c4584f49815602a44288853112e20c45af4f439e863d2c7a44f3b8f721f8479d499f9166267a711c0ab0152) (ReplayFast.packedGroup 6 0x261c100494b930608020c8c97d032102164aa8084928f254c04240639296018a4a2c94500c524be4a38062802724bc009492d925a004a495c92b0025249e4938012993f1d5c64f4ca78e6e329a761c7cb1d85392e39a8e4a9bf71ef46fd4de7803e379a63fc03d18fd325e0248c9698ef00fc63b4d5f814e357a7c7c0491f1d3b960668ee49e2b18ac78a4ddd92323772804c7492011356639e8d589a571f7c6954d3b86ba34ea771c7bf1dc537ae3a98dea822b00f408a433381420cca64cc74f19310cc6050833083c3027c0f040e7805a039a113c02f044d08a6017822884b300fc12c454b8082152a2a7c0410a9d1536020854c8a4f00c429345258062149264ec753193917fe05185fe809f00ac02740e5805a03927dfc2eb1f7d129645a84a4a043245c7e1501f87d635c27d1c3e71f4532fe48b8cbe9f0702ac7c14c8b8f9e322a6cbc0491b2d37a601c8de89bdf01146f74559809215622aec0490ab9157e024855e8ab701242ad4535807214d2029c04300a5180e055860281fb00d407e4101806a040207fc03501fd040e01a8102868f02a41a341ef814e07ba0f8c0a703e10146021805083d7029c0f54c8d8092323208fc045023d048e0228122824301140904267808e099a131c04704c5049602281248a6300e42984105806a0412123c037048d07b605381ec84cb011c1324269808e09a229bc0390a6d14ce01c85328a7300e429c4245806e0912120c0370481090e01b8242847f00dc11f4f9d814e3e727e0c0351f81397e2de8e5e88f700e423d501d8fbe238280bc22d046e0b2a6dec1df07aa12f262bc1a50df2312603a8480929f315c6248bed116e2f9c6a1894e989331244a74d2d8b2e1aea64dc7051221315e4a78b131696127c250809909062b546de8c57068a326c3eb88990bca179c3da87ad04ba22ac3a88d2d004e35045f386890cfe046434c4a8b8aae1eda350caa115161a827eec83111f93f6e22e8d5f09d53f3e0f484ea9f9717d42f388988bd3224c2f4889a9b7b36f47e58bea9b7b253c62b87d716262d2c24f84a10132120c3a38dbc9f97246c7e58bf09b7b36f47424fcb926a2f5a7d9c5970e9e21ac4074e859a822f9a62bc94f17da31265898b4b093e128404c848315aa242c6a0890d10a2214c5f3870117de2fa42cb89ff084605c46244c2d878631a24a7c34517ae40745f6894f185a22dc80b4c2d97ae3f746168bf10f8e315c5f54c2d985a2f5c80e8fce985b2f5c7ee901f17d630b45f88c579fb62302616cbd7203a2fb47ee901f17d6315c4a787b907ea3e8c5d08e850862405c4708b1316962b543478b7300a20f0c15282a31f6630b43d581071f953a167ee8bd707ea1ee4470901d17da253c5898b4b15aa405c1fa868f00a23a1280fc7c712362fc280ecfdd0f722d2c56a87c10f7a2fc45f5834507ea246c7cd84e3114a116c22c80771b1e37b444d4a75950e29d280cc49b1215315e4a78fdd0f722d2c62b8bd720322fb48058bf10f8e2fac1a288930e8e226480b8f83203722dc6de50199fba1ee45a58ad50f821ef45f88beb068a224c1fa8d8f08b6138a80bc27317cd3f8e507858298af253c7ee87b916262d2c56a891b17e22f5c3e387c117d62fb43a3890904e61bec3808be717d222dc6de87af0f5a315c12f825d0aaa137404c802702de3f8a7edc3bd078a3f6a62bcb1316962b5448482730e022f9c5f488b71b7a1ebc3d6825f0aaa026462b816f085140561bb89bb952e26ea809c623202322dc458500f84721e02538caa114e1253e1a2894ea01b064c2724ff38e0a3f524a7c94f10a23f743dc8b4b15aa3fcc22d84590b8e01da805c8b31a593fce4a784e3077a0fd44608bf0929f246c5f88e3b2019250e7fb8857010a253c54d894320163fca806cfdd12362fc45eb87c717d63e8c70b8ba0a017208c4108062a01320e440785bd0efd401e0e484289abf23f46af88fea00b20cc41a8076a00720f447e5001857e109a7ffc5570bed25364a680849ffb162c4074ffb85de0b2a7fcc5c90f093bb62a28eec9fbb3f7445e8bf09fef1b747fac45111d93fce47588e908a2113c36d80629fe30c4418783b29fdf12747f6c70b12193fae06e845106f13fa624d8c529fcf06341bc4fe5840a109a7f1c11d03a125260318a4912913f86386860f0cc53f7e3668be89fbb2d2c56a83f51a0e246c3f0834509c6116c22c8077068a2f9c3cb85c79126171c44c4fdb9f462e827ecc32b05493f5e0e184e89fab0d2c08783c3076e3ad43344fd391da3f4668d8a369acb246c6b24fa9916a1a3c46f4fa7820e0eda742c2a31f4e138412f88ad115e315c74285550f5a1a240e18fa89f9f34b45f64fcd9a4219fa491c92300253f2e48486fb0d11313e0318c4f13650016002842693f32a544fc4fc986060c041d94fc7858a109a7e2c0d306f127de54d89f69f87117447e4a39952e28e43324fc1818206540814fbf840a09127dec20d0416109a7ddc8ad0e921d3416584269f7314ec3d64fb79b8a1eba7dac6cd11d13ece1a582a50546085c12483771a160eda54fc43115422a7c4754fb185d6109a7d7c42b06c60b2a7d6c7011e353eae16384269f5317d404c4681914e1a027d3c4291f3a13827d2c8b511c13e8e11d8d709f43115c2724e85837e13747424f9f8c4622c27cec1bd032607aa7cdc7df11b9)) (q (ReplayFast.packedGroup 6 0x2b7487fd0f11749432675e8b9c998b185c4934adda19241f466290ff15ba44246088b5715c230046068701212e3af45e6510987b643ba883c767186a16d462851059056018c53e4add95ba2d4e8788c0095bb3c5c1a686fb0e022b745a98c09180e301434588b511be356c84b83bd2207041c5e584891d1a2c1a880c4ef0a9d43fe6628b99166e2b045c78b950e02425c87ecebd170d331666290fba1e22e3a87cc2af12a933168648cc520f943de60490f18e023c5a662c34d0c3643c478b86fb0e023004603873704461a2c45a90f50cfe237c3dc853b077a3b9c5328cc5133e300a87ac68b116a236a879cb591642314a878c3db1e2e1c0460090ef8f9222fa876c2231dcd43ae3e68bdca1d315843944ee79ac2016c3b38ee706f5432678b90c90e022e3c5d290e7a13a301a872c8531879438e30a8a24a1c3078439850df84a2093461b50dd8d1a194286dc8bf0f9a2f9286cc6cb21a9435e3e187c1171143562fe8728a1a71e0c3bf90d185f208fa867cded0c05433621d90cb843e0dda864d07d0d1622d4863c7db11b543163a48837101e23ec47e8c87217d430e5f68f1b17dd430624a9072a17f069437950bd804a080c65050bb81c21b2431d50b98fb61e0285bc3f711c542d61e08c66a167056c073895d12f142c62f98558a15f14ec856cdc521571d1c3e888b30f5942a630f852d0a1d429e301889aa14b41dc46050a38e8e1dfa850c5e50c05427e24c849718a542761ed88c0989f313c199509b8faa2372845c69121154266051809f0e5d425e4fe86ef0dda425641e8cf311f9424e241908ca1232fdc37e8c008ba72d4c00f801b003a28f22a6c4f70ba618ec31b80db0ac216b42a6508f869a2892846d0751219422e1fb88dea0f341e40ac49fd91f623fc238883c8a9b149c4fa89fd189a1d042a6508992c62542843c1e1125e2602500c0131401421631b852117b1420e1a68cdd00b628941bd89390e721cec07180db0876313470c90818daa41fe2918636a0fb41d478b507b92fe078283cc9771869256e61a895b01c90f5e83c83e107ae2e0a83ccb8707b62e7283bc3cf078a2e0a583c433160d41d6380870517e941ce1a983b2a0e30ae4409506f8caa13fc342506d8d9a301a835d0470a121a12834c485087212ea833c2c71f2941965448c27151d418e07d846b072d41860878668a0bf0f441e78b68a0bb070c0f5505b9b1e01dc82cc52f0f09415e19083250429415613087b6a0a73c5c5e05051858e4014408504fa00a203a826c0970bda412e40b8afb059141262f885ed0a1d411e02480450d0941160e681229c431cf4710503d9e2e40f2821c1c902e5247e48f8b56a0833bec81fc81b0ec540f66cc8bb0a0772a1c52390398e6e1d8a7c2c0371f0940de049871ea06b00dc01a8398a0671d5c38dc35f11611c6638d80950e3140c6048808d0e3d40be43b887f101d40b630f8755116140ae3a887aca0530e5c1ce835f0481014e0528052a04f0d4c39b824b04360abc1db8201139140961e383c916d1408e0878b769fb73efc37b86509f7f19540d186509c6b0d8431088b0963738d43718b1a9ef70ba44084f358d9a28f258bc02106c22c5a6f3cd8111d532760398172965f00dc01a839c9657012402387b68cc319841db4b278f0a2bc61028af096471d24408878104222bc258fc223196d2c6e35786e715f601da58bc0f316270e641cb82f704812c3e30e85990b221abc585c5330ca12c1e1a683d31607088c1bb4aff8b32143a57dc80f05de205a57bc1df07be130a578c2eb047d2aae1a98485078e094c1d98d5709752a8661787490a5e166c4074a9b844232a254cc9191fb52a5e3df8f34952b1d446f3402795b2009a548cad515212a3e5668a8e951b2bc45464a8995da2a22543cae9150d2a065688a8094f32b1453c4a53957a294a524cae51491291e5708a4694872b045214a419592290251ecadd14792a4e4598c9c93c32ae44f040438066010a04cc0371f7d014e019805280a300cc028404f813a00ec027401f803e026200ec01d0131006e00d8098804f2c5c0134a919626009a547cb0b004d2a36597802695132cac0134a87964e009a540cb0f004d29e6581802694a72bec0134a499646009a523cb1f004d290e57f802694832c1c0134a3d9636009a4f0caf7004d023e0478026811b023401340498092009a023c047004d010e0218026812302440134045808a009a031c9e100c5004e4f08012810b2924042492d949224b24b3ca4912cd251e5408946925f2a04497492b950224aa50aca811429261654a8984924f2a54493498f952a263a4b1ca9512c5257654a895c93132a6c4c44a27953629e2508ca9b1421269e54d89a6931b2a6c4c6495b9536256a4d2ca991349264e54c899293e72a5c4f94953952e254a512caa11ef513f655084fc92ab2a844aa419195420642511caa11485274e55089d293e32aac4f8497d955625f2189caab0625252e555894a93df2aac52049db93de276a4b9c9ef12e5260e52989829443294c5234a1b94a628f22dcca870b710806543820091472a4c4514a199522228a4f9ca8d114527c654488a2935f2a3c4514619944a18624c4ca210c31261e5138618930b288c30c45b9943216e24c1ca1b0b7113f64f984fc92fb27c427e4313935e0c4a100c989040125564c2820092a7) (ReplayFast.packedGroup 6 0x102c204830b128e25444b283b5076602dc08a824b124e182c888513d9e9a30f48ab834d080a456c78b86fb0e0a241c8a9913f22b227544f3913d11fe10c449c840b137e055467786bf0c0a188c5e484bd0e46421289ed15910320d34375913d086636f454b8d8315b22af4572868f133d454e202915b10a20d3447e88fb08623e2c375893908ee26dc02d82f305da18e44f2840b02aa45548ae8bcd1b7a454a8aec893112e1f5430185e30d8a204c3028efb13e144fe4dd8939086210cc89f88fea2af085c1119157229e23f447d846f0d66316c01c8f6f15c1455e11184051e2e1bec382915b22b2455a8adc06500ce1acc23b88fea2b321048a68bf70c4632943758d82a2af088c428840511fa23ec7c586eb08ee0bcc8ab91551799455e47e82f311f61bac3598431120e1c1437d822310a210148ac805b13ca36f48ab515991fa0bcc47d86eb0d6610c41118851069a10141bc80e122af454c8aac7db1125454e0368bf7226a2de28a8c7db1799453e8a68e231bb945364208ae0a2971cdc5fd514981c23d528a3c68f1579451647e88fb086211bc359837918b603848a1cad91f522af28a0cb7917ee3ea61fb8fa8a27f1bac89ecacd1b0544ee3ed88dca25f182c3a189f29e9b2cdc560912f0e0a2e3445a913b077a237c3478b6907aa3d3289dcb37158244bc37d8705171a188c6528c5b0dd61ba41a68405187a2144483912d170e10cc89a8b69227303846de913780060de289ac8b50c461a3c341867f023604640b986c50bd614142ce9047226720f4898c757057a2042897d0fd225b2b0459b8ddca257181c33251298c0e27ca86dc34d087a386e07183788a9f13dc70d854f21b5449e00f801b008d44961bc817f0815436e5cc8c1d07b6436a891cff1150543463c1877f040643426aac747105e3552890c74910761e1288ec04d0af1446e3a38d558f9e1e022a7cd550a9e2fc2883c2230e6a3b8c42e91068a9f2e2c1ed854ea12b0d3424484332239355630e86e51aa642546aa83db07a62d8c6ee8bd29aab425437288ff11f60bec30e8d53080a446c37d8d551bea1aec034808b16c6307c877865716ae20dc72f511ba12a1b9447d8405121a122488d912121de210430e86e51aa62d5c6ee51218c3a1b946a98b631bb9446e37288ff11f60bec30e8d53168611dc652819703421b0c32b85ed1062397a88bc2230ed54256372861d1aa62cdc65286fb121a12247a6cddd170d386e27b8e1b17e62e6430e8f170df61c145ff868b21ea356c0838f4d0fb630427a6c7b907820d341118495076a271477387350faa305a70dc34d0d36386c5a58ad517162d2458890950df61c2c384870517ce188c65286e918b6446c7a68beb1bb621345e384890866445c48589e713ca26ec4e9837908161024058911f82fe352e1858d4aa23b0de420584bb1b7a12f4058817d065a039c4ae8950a23722d41de83d911be1a3c5b94f4d96962b5484a86fb0e0a2f9c3118ca518b61bac3748f4d13ce360c88bc8b515aa2d2c47e843119e60bcc5e384891b7a242c5b988510d1e225c850867e994b23fc47d8ca50d7d3d3656a8b4b13762c1c7a651159e4a2fba859c0b12165425656a8b4b1d7a3d366ee8bc69cdb27f437486eb2129386e202861d0dca23fc47d82fb1d9e01a47368f6d1e9a307c70d4ecf8dca23fc47d82fb0c3a354c6aa8ecf106e212c03b819703421b0c32b91038bda397a736c6e511fe23ec17d840500ca2d3c23b8e6d1a813b3e37288ff11f60bec30e8d531aaa3b3c0d08077190e1b0c06090429d9f0bec30e86e51aa6195c2e5853300ee14047674f4d85f6354c3458f6d0ca206842e584771e9a01da27bc4f721fd420e2908b9e95bb088c84144f795ba41f487d909d09ed433636c86d518a143161a690cc93ef0dec318c89d0c6a1d9a2a7c8bf0f9a2f5a27bd0f7069a196c78b87010e161c245f48adb16322d4460386311802431461a8951129a27dc65e90c716ee0f640709103222a4444708821f145228bc51989f1141209d41bc843d1c322f6c026851d0bfa15e42b987c509ee153a88ac0e107b20d3439186d90daa386421d821f06fe26dc4df89f119de25c431e8dd509ea149a881c70b0e020d34305860d22064452863c8b50d1e431a88acb1915b6248c10c897716a20d341ec80e106f626dc4df863919de25c45ed86411baa14740ed8c5102b610ec7c950c5892e242c4288859218a3012881c89d0c0a22d45a88b1915b61bec39186330db21b5466b911716ee1a3c46d867f0f721f4429d8cb51805335e10c821f1ca925be504896e8c6322d43808b5116322b6c384870b069a088c3188cd722222ddc34788df077a0fdc61e8bcb092a2c1c21989b7107e18e44f883b51fe2102c39c873b186a02dc4914cd78c62088c45a870116a22c6456d872319ae2ddc34788df077a0fdc8418bcb092a279470f4cd784462d4458c8adb07b20384841896b222918c645a87010df60d34302863119ae2ddc34788df0d060ef41fb9102a233342c5834cd784460f64070837b137e33bc7bc86408c63227411188b50e4618cc318911916ee1a3c46d88df0f720ef466b4cd599aa0dea88cc223222f0f641bd89bf12e244566ea8bdaa2273394320511187b2339e0708ce71c21443e305860d189944363e58caa9d3318243648e98a2171bec0838d5a95bb)))) (q (q (q (ReplayFast.packedGroup 6 0x274c2055125869a10fc89251a98d360d3421f91a915462a744dd863906ea24e48628379081610246a0890b121a0864058830b0e16056c4bc897b12ba26a407382b30fe627cc4c2800b238a36945b051a9a35224348e58e1715d5472e53d88c116513a168e0916f07a60f645e38b731f523a128b7c34d087e45bc892cff715462a744dd8639224945be4868b1116922b4c34d834d0e0a29ec8e28be71a3645bc5b951c9a38a24328e3cff71b023faa8e2c7090e160d3421f8a7b15462a744dd863906f2102c204890b238703546a54a7b8e121c2c21f8eef11d61b6c37f8c51129230d453d890b069a10fc42c830b081220a44ea89bb163d1bfe1a686fea38342745f851bf954e294439550d58db643528d9cc51236630d28dec853182946ee2fd872ea37317ec61a51b781a63db28dac68b0d222dd28d9c7090a9e175c36d90870e5d46c63f782b2800300b40158001026146be2c88602a35b16ec30151ab90ae0aca8d4c8c116c1469e4df89710261469649c90c52347086462151a18a5a19428cfc97b02b5467600680110c31466e0d6872aa26b13dc24a9134a3330d345518a9d137627cc31c840b081207fc3f982b300be087c0ad80db06f91bfe86282db0dfe26da89ac34d087e1b5c7778a9d0c72102c204890b121a0c2c28b86d71dde2a7448687090e16242c21f834d0c721024185840b154e294455189bb145a346c34d8d9d232a44d459a8afd128e30d44bd815b01c60df431d81f722fd44d61e09134a27b038c1be5135945a4654486870b12160c2c6a089bb069a24e486d90c506f20864070913522de44f228bc7090e16145c8cbd0a5172d145e34d86d71dde2a8c4dd8a2d069a10fc6ce851707b62ca45b08c3512ee46540ad80e306fa18ec10c917ea32b183406d863a8a2f1b5c7778aa3145a36745538a5113760d3421f88c11272436c862837916522d8410c80db0a2d464e63c89aea3231c44332518f8e6a3b0a25bc711096d46362ef8662a2d31c446c45159904e2094621513d962a2d3428b513596622be428bc5170a9f1c2489e4517929a145c61a44f789ee153c5d78b8322b22eb424a913522d20f1c5ce5135a26a24328c5c8b30f6d462639b8baaa26b2cec56286fb0e0a2e8c3118ca50d8e316c8b48b9d226a2dac0ef890b10a2212447e843105e612f44f58a510e6217e444b513596762b143118ca518b61bac37484051da644d28aac6c722a9461e2f48602a2f323fc47e884d18b545665d78b83080a45e472b9158a30b14842ba515996762b145d38ddb121624346a088510df6456447e88fb1f16316c17682f31126225c3e786031752178c4298813175545e65d7848922d22e7228bce190a2e248a8b4cb3b158a3772888c73b0e72248a31ac7052255153e27b854f0c6a2e648b48b811b4a307407083d915de2d94596834d22f20de44db89bf0c7233bc8888219043e3c5c3858709230630d424b84090616242a8c1d0cd1c2245fe305860d12454446070834d07b21a6c6d28c1d22f20de44df8971136e18e45b28b2d092a102c204890d121606d41858709186a25dc8888dd517c944460da81db0e46056c30691108e4f26fc4b88cef137a282463580e1009a148456e8dd50e4e15e28bcd179092a45cc1118c110fb6085c317917f121546062888782a2ff21448bd8c1710a6368460d517d8e921e028bdc74721561554650517987b203841a6837b137e33bc4db883f087610f45778b65165a1254486890b0e161c241da83b31fe204241259177929a30d44a889271c32433428b517584160b228b4cb9907822e641a688c1183a45a45ea848922e22c1c60890c722e735045ff517180b635045ff916f8c4645b645a868f22d545a64609169183945ae4e283b5121a33f60838cfca2d33ea48b3cd7917fd18d62a7863509ed45962199138a2c70cbc70c5157946239da7a6c9f114ae1d9231acf4d0c6a455c83b8b96a2af18d47a683db07a644b65e98b6315da377231acf4d22ae44b44608634a2c3101c5748ddb0f4e23fa480c09d01420a1a31ac49522c224344858d410df61c243858bfd0c46240431a4dd782aa1afa31acdd70c6a26f463589bf19de2f8c56ec5210f9618dc44e8caa8c6b2d84594834d06f6036c0708635138a4222187c305061e09fa31acdd716c22ca45b18aed15d6358431a8adc92032d845948aeb069a1b1c36c86d50d7e055448089b70c72102c208843b0616314a480c6c716c22ca457590c5127243342188c35120221644188c18a2c3088c4608dd795da2d8c6ed8c0e8c6b227431a87691032375a8adc94d186a386486685230c81455e7a6915b22ad145e30585170c6d456e34d8f4d22b61c2c38487050912242c1a68433227223048aec34d16522d848ae89b7107e18e41da915fa11202dc205515d869a436c1bc80db16522d84844915d138942261da8ff1211204528aec9d30816352c204515b921a12248abc8c117a5455621888fea27b175c3944f4d9e9a0f0489e515381b618f28a2c5610e5d44fe5fd8fa916f944f67a68c3d22ae44f478b86fb0e161c243828907227e388c1a6914511fe10c449c89b70c72102c0aa86bf0d82188c6438ad919e545168a788190d8e377456c8fa9157a0384888837b113a26f46358de10ec944fe1a688fd11f64514218846f0d8e1acc4db8c5b107e18e40148ab1156e) (ReplayFast.packedGroup 6 0x3c6c5e851e78a2e246c27b51e19a3645aa8e1c02d005e0df28b8ceef1de21ca287ecdb71405307e28b834d09ee307c5cc8b3515fa245c5c38489086645c45c590fd0e021c243828b8f171a22d4311916516d21a3c1df916b00b6274c86d8d4b121545961ea9164a2e3145c60f8b99080a45c437d87010e0a2e3c5c6861d0dca1a2c6ad86bf0ca60714063915d01ee05ca8b8cc1f09ee145c5cc90fd922e43f260fc517069a13dc60f8915165a2d945f9891b17aa122421983d322ca2e0475e87010e121c146048bff22e2188c45a868f21b630f48b589d31a9546a63478fa4a2f7041c89550f78c0e198a84ac7d122f5307e60f909521ed44ce4f78a4aa12b13dc48a85169c531c0481e4c1f8a2e13dc24a8c1f16ca2cb430e862f069a24346a08d4f0df61c2c5ff88b50d16356c0838e2917020f041da916b22e220fc4e989e3212a246c5ea4e29921a1c2c6a7890b16ca2cb434d834d07b2246c5ea843323e247844f389e51376274c71483792386102260fc4951216145c2028851235218743728d53121a350437d91b50d7637d432986510b7a14048ae80f701da307c0b98067012a02348998e5ea3531b9427b8517122e049c8d4890d1a821bec8528bc8a3531b948f0890d02aa431637d8df4a14b3db48ae8df4a13b479c35d451789ee4274472891d214a2e5c1e085169b9f20bc3bf45a592ba039a28bc43f069a169424a8bf11b9e1b5c7778a9d0c72102c204890b0a2e24322d2cb6116522bac5cb84ab087e0d348d48c0720da1c0467f8eef0932125c5518a9d154e26ec4f78a51196e0de486282190b4a41ea28bc30b0a2d46a624a91250c5e12548d451f78f0a47d657888149d771f3c3a38ebaa3e7306439b8c0ea3e312248f7c4331b7947b63ab88b0a13b427478b51eb809a15d28f4c1c901a1479e0e486c2a3bb07844a38980a2bb065406080fca13b42741a684f7080a1bec38090a5172e307460386e51bea055424a915d23ba47861a684331b7a102c4e989e4a2bb1c04603861d0e0a2ff437d8b7f07821a348ae89b700b620fc8b583b3116e094c60a5101809a15dc8808578a2bb18743728d530ca2194c6fa86bb01a6065406081730a0216f41bc8095010e10c42ce883d12053f9e1a68fe6a1cf21244814d4b869a0de4205840901b606d46a5509d89ee4574873890d091242745cc8919170d42764868489213a4782873c70121ce2e3a8f2c83712053f9e21e8fe6a3bf433461a51c18b6e31428cbc9191681457627b8f17232e45748e08da517e147061ec8da5183a12548ef515da3821c14384870b0d36427460e8495078230f48ae843323b9478e01e803f077547868ee8c1c9c530d3421e8e28a3bf45948eec91917a545961a69164a3b326a420451d38146027c04e8731026a25b452750ff8d321a0a4d4c2a7102113de4d484f721fd431e22088eb05b61022591c499092e30d24b7c5fb0a8215da27bc9a909ee431c5d091d30c3a2c8c78b86c70df61c143918721174622d43458d5b21ea3db479688df0ca2041c3dc80d30a760ef409c851116d62e7c097896f0ae12c8e8638ba116462a8c76291d91e2d476e4138a9aa3b31bec3828ba3116a1a2c6ad88df020e0ef47aec3531eb9475e24491c896472c8c78b51d39352474a8eac90d092e126447688e90e52153c22085b118a5474e8528baca18f43fc5c190c7079a431c5c191d3078e2e7424a8b6b175a35047d48ba2a3a741dc863c6d716722c045618b8311822eb424a90c71546346c5168ec51a82242c4868d4f17461c2c87d8b6b06a60ed48398ff10212092c61a895122fe249c5cf85130c6d472621c91af83be12f287dc8b50c461a3c1a9916aa18f1254863890ca1c32cec00d801f003a29e2863c8c1175a1b5c591c8ed08861104474849512161c145d188b50c461c24385881916722c045618851218e30d4628882510422e9c5d587db0e922c8c45850c790a2217442c8ba917561d3c3ea880f1122406c8d74a7b8a9e25348d9897f0b6243824d4c9a921f60f0453d4fdf8dae3f7a53dc9a921f626a427b8495224a33fc56d8b1916a2230460390c704ea2aa453d890ca18f33fc5a88b1915b6449458f8c01218e47245bb50c799fe35048638bf4a0f742642a7872b129a061483d45a5a38e03542d251d18c3619522d2c7010a9e1ca461a8c511246169430a86a2a39f23046034dcf9182373c4864af38b0a285c0318af3002513ee2ed84fb186d47360d880b702b544d60db81ad02653a362fd85410ae53a1639a87bf0ecd26a689a869b09ee12544d48b8b0c3a3a14746890ca39700745214e8d877a1c145c690771a2a2e5a742c90d224a2bf459a834d087e1c2c3848e8515462a744dd863906f2102c204890b0162352a742c705171a1bec1a6843f1dde1b1c39088c1172e22d43458f6d21ea194479680d30f72144429d8379171226f4504857093530f044d44c65803a2a224d4ce850c3a1a6c1a6843f224a46a437f8aa3153a26ec31c8375127243141bc8b1f081610246a0890b121a0864058830b0e16056c4bc897b12ba26a407382b310a61fcc4f98985001647145a68b5516b21f4487a46ff921a3bbc36388bb069a10fc3828e8d0dfe2d3445a868b1eda45ac0698c649d1b0e8474683748dff1c2c21f88eb0dfe3bbc36d9125069a29ec4978007007a25ec1da815b138a)) (q (ReplayFast.packedGroup 6 0x14841118932a58f3aac57052c58fa21e0a961cad90e0a2b648bd86c700d601bc47286f7115e1be47ba8019002a005c3488a53258a2b449618ae1258e29242a287bd25922a8c6689060a5931cd40198019002e005401b9061147631e43cc824904a62b0415083ef07ea29e47028acca58f2b643cb8ad9115222bc456806b0032005c00a87af0f5a092429d8559012a17c42f586c502e60d747ea8a78a58b4b0c3ea87e115c2006400a801714921cd456885450f720d2452187051c7a184430987050e6a151455b8ab1005236249628a4f15463da439590d511d2242448681d7104e0c4462952c5956e2ac40148cd114ce19a4086c799021a437a961c8ad007200dc3ed8782a583006400b80150faa1f845248a43231e2b4295cc5230a36310a8bdd17b25714afe6d88ad8a57b006400b80151a6229041ae8e0514f145ee48d8ad922f62b141ae8d7915914aee4f88a9ca2f722bc6a98ad5002a005c00c92bb151a4afc2188ad90dae1c144768ea515462af4668917b25794afe00c8017002a4b0495f8a78a5830fac59752bf95b21c1436b8017002a0da41b38ea5157a0fdc95e8125037e128427252bd8e0a1b5c3038ab7156200d4019802907ee05240e98ad10e56293c5268a2d19a2346c31b866311da23a47fb8d411fde14742a082e71fd14aee95c8917255e23fa95ccad9256f36c456652b583a61caa959c73d1ea14ac62f686c2a55f005c00a846d08ba0d9a956c8af0d163dd2955cab90032005c00a810f076a272c50d8e972256183c5488ecf14794aa60e181eca54f1c1481e4f25904e112c478483b844a3c9241cc83b107201da952c2530e7e0edc0888926a54703e41cb52a180e601c4427529f8cce4a767a787989a2f345c2bb529b84a6043c2a287c5009a270c51d8a3f1a4e25cc4e68285026612d41dc52998a8e152461b529788e611d403b4cad91fa23ec23984751959352647e88fb0f0206946a452958c1242ea949c1690d854a4655188eaa51f1c0c830528d944a2712945ca650f294a2621482ed085d4a1e6588794a50b0c1c0fd82b0a5073c0c216831f1ff54a0611d8780a4ff11241e9822324f93d96247834b1eca30ea93eca5b13761d9493dc89f06ed49e62d38524a4ef48b43b152758e760d3c4f94c41843a31026f1c74f1bc549ce2279271904e23aa937c73b069e2892933c04118a2499a936c43f0da233961bc8ce50c7549ae1f48d70a4d3071408f52678bba49960dd8c34a4c70ed418683b6a4c3184429e8666a4bf03541a88378a4bb11241ea89bb14b60dfc1bb80dd01aa227c1a787650ece20944138515188534d63298655034a34d2825c8ad2095496e00e801f008949663878d88a4af21843d752558c22248a929c03500721962928c6850be2365a927c7cb194d49362978f20a497028c04e85791689445640c8831222931c62888c70a493182435252478686225a922c1f705ae0aca921c1f904514906016802b07420dd48d38abaa47f2a744f786a2a47b276c554523b99de2862700c3d51c0148e63038b8aa46f13fc2995235986a44444f84a0b9166282a919c853121548c63a28926a45f339431e522d98d626ba915c03b007e2c74914c2230505484e0708dd480bb212c02e5201880a414a89ec041007a199a87dc28705060c0419950c9869a10f489e50a587b60f4c5e946bd960e300228bc40509ee145c5c192132402246c5ce848921921bec3808705174a2e8c35e8d311552346c49d922321f62daa35ec8b50c461b1c36b8ba10d163db46ad86511e5a02fc852811b01ee04e40b992250d7a17ac6cb50fb878e43ea864c91b2191489e3c9889d0cc5489645987d511c1488e1ef91d6a4431b7490fc44311d948765278f6921aa386290dc5111d2548663948ef19de223a290bc8bd1759485641188eaa427145c27b8baf122a4802908c7d10f01483e1ef81df098148363e688bca417094c83952098e8209343ca52078ca2481628092038b7a14ca900c517175a41dc28b88c1175947f635f91fba2ba195a8f3cef10e59478e8df8eee9ff31d247fc87490f0a1e0443b91c3985e14c28d8c6090c6d46660aa840ea2df14f48fd4c7181a6195a60fc0af0229278e10b8c708e471a3432941ff83fe46c237fc9bb06f1145e1a68c1f11ca10fc37f8b3515fa145c5c586d71dde2a8c54e8a2d0c72125467f840b081224346a08d4f121606d418586fb171a30d44bb8b8f0c4605545c586bf0d8a16fc37c817b232a056a28bc6ff183e10fc28b834d09ee125448d8b87121a350437d8b8d1ab6041c1df83b51dfe20fc39189e3097942ce68d89c48dff307c28b86ff092a33fc21f834d2166243438587090e0a45bc36b8eef1546346c762890b23c646645a88b31169a22d4311868f078245aa8ccc34d153a18e4204830b08162a8c4dd91c3010a251c61a89ab12f64664306917f02b6086489e516f99fe2fa41e0916ea38f14c43c250b3887e0d3448690b30dae474c8e2cd811ddd42ce1ec90b3069a471c67f8ad3162247128e9c3d91c0144966c08378a1672d2436b80e123a51bfe60f843f0a2e0d3431791e71e2e1c04385849523fe47f41e091250dfe2a8c54e89bb0c720de4859840aa3fb1c041ec91fd0dfd47fe30d861d20e947f61a683d9238e1c0421f8aa3155226ec49d91c323922d0458491c4a3f7184433151f9979e) (ReplayFast.packedGroup 6 0x4c062788582a5ff27341db526d8c1249b28cdc70723354bf6089866488a724bc4ef8452a5f7156c34452f9806a00cc1fb8148a4db038493652f391ee00d401b92f2a5ef23dc01a803708da0e6a97ac8f7077a0f1481a8ac4a5e70fac1cc52f188ae109a977c6bb1e693fb624c8feca5db13040c384ba8b5f16b42d78e92a5d7063c0c58e76a5d308748bf52e784be0ce419452e5891e2b32971c22506ed4b4e55b8ab10052241c1888f6925a61caa970c2c510214b7e00c8017002a1b1c36b8d5315214b6e0ef8a52a5b31bec81e4b2f9a361d7447448f7965e0ef447b52d799562a023aeccdd144a1d7431b52d3835a314a7abcf5712154b4645e8a88a583219c3d752af806600dc96152ad839e072421548f78032005c00a88f71f0b23045444b2f965e2b3400c8017002a23dc6138a88965f006400b801511ee2a240198037118222f41e787b925862b02574c6fb1e2d23de5748ac506ba2b247c28b2f255a125447b52ad80da01ac48a891b08f923de7c28ae9158a0d7456488f7255a2b544548019002e005446e88df1efa1ee43ed87d50d1e2b445218ae11492294c1e692aea50f443c4c582269f0b23dc9438ad1255a2b5445688d91f0a2b842908019002e00545748ac507de290c1f88a53009a378446b835d15920fac5668485077a22a4036806f1e3a2b9480d86031da622643d78317068d4af63d692b78f6621a4131528795d22b141ae8ac907d62b342428019002e00541f78a4307e2294c1de88f7255a2b5494387b911aa1f6c3ea8ad115c22924957c04d0a423c7639a825320e627144e48d611a4e282463c8763050a15e43ca8819065617e478e528791ee4ab456a88a911b62ba4562835d15920fac56684850032005c00a83bd069222bc48a8a8d0dae45ac68d92bca07701ac01a803302a6053c694c11b03d92c0e39c873b18991c9e111872706f52ba600c8017002a2c0c5468915002a005c00c8b03151a23dc9568ad511520d244568ae91f0a236c46e8ae10d1e0ef45688a530a420384694928715820fd456681df2076123c89c843111fe1b1c3208929146615bc4b98134a07722a457488dd11ee4ab456a88ad1f0a2b8446d83bd0032005400b868f14a603845818a8d15a21484694928715820fd45668349091e44e421888fd103220c481d528795a20d241118de1228d2ba657492d6a45f2adc558802906f6436c66b4ae991ee196c5749143245e0f64968522f95a223dc9568ad50cb62ba48a180e10a421ee400a801700322c0c54683491a52451c1118ac10fb2292439a876310324abc47e51478a4232ac1bd889d245d2ba656888f7255a2b5429087b9002a005c00c8b03151a0d245669147256e1f543f084311492290c47e8735044620c47428ae914ae214c1299286a28f23dc45483bd07aa451c46f4d298692297c5308cef04ea0de48aa864099ab1a3c1fc88de9607006400b801515024b646948b0311ee4ab456a834900d600d401992db15c2335446a86d725a6038455e8153029e06fc48d81ec99ab23dc9568ad525b62b8429092d91a522c0c3dc865b11520d2400c8017002a237c9608449151e450c1fa80e114864b4c11188e719aa1daa960c8f7255a2b5496d8ae11a522c0c1a492c09d5f3abc88b52dd812a156a96dc7db16054b666948b0311ee4ab456a83490032005c00a868f15a2294c07086d725a64b5e3ed8ae0a5a714843208a3304ea0dec11192d18fc22b02694cd29077a22a400c8017002a237c1df891b151d34a647b8019002e00546944b0391ee22a400c8017002a2c0c1de88e11a531a3c1e18a52960722b47c28ae111ee4ab456a8ad10a422c0c4df8cef1a522b4458189bb154626f463588ad1f0a2b8447b92ad15aa14844548349156e2ac400c80170052005407080db01c62af434788e107ee0fe45668a4308924af46f091171d861b7c41387390e76310a581c8ad1f0a2b8447b92ad15aa22a41a48019002e005496880e1157a1a3c47083f707f22b34521844916054b464568f8515c20d240198019002e005401b837906f611241118a8f15820fd4961c3450549379e6f38378a34f469c1bd52b78fb64b04570517b8a8a286450d89c29cd3181c0708e691d2d38c61f88abc91ef2b6445488af00d600e401a80330032005c00a917b0d8e4b0c54687051c624adc46f8655122e23dc56a8acd165e29e49698abd2597054c0a781bf03d94ade7188ad9002a005c00c92c3151a45ec36392b715aa1c1445488ad122a23749658ae1259a2b4295bcad9002a005c00c92c3151a1c148bd86c70dca1a4451e8ad10c1e4adc9688a491c0e28dc51186a30af622b400c8017002a24244288853150e4b56418880ea5a31f5438288a9115a38da95bcad9002a006400b917b25862a343728a3d0c1e294c71887050aba22a41a48019002e00547958a8f122e426a718cad9002a005c00c92c3151a1c148bd88a9069222bc45692b70dca3dd43488a3d11b2294c3078f8525a22b8453c8e97146e28fc51289cd0e6a1cdc5728a871c6214ec2ac886b0f5e09247ea4e3191b20ef44548349115a1ecc1248e30a5a7077c70992cf875e1caa95bcad50c0e1c143638019002e005495b8a53259e0d9c968c34907d63cac56652cf8032005c00a835d1d4a29e2966ceab0faa2b92965c01900de00dc3ad914d238d4ade1fb92b6a593))) (q (q (ReplayFast.packedGroup 6 0x1ccc5218ae1044637dc1bd492b88ba245c47f86c72042005c00a8019006e407c53c834b11ee01ac037892b004e450c45a868b07862b543798ad101c2188c45889c711ba0fd45218de1229a1c9e0708726938f1ccc40c87b90eda2b8429089c70c8124ae22e891711fe1b1c00b8015003200dc80f8a7909f62af41fb869115aa24ac56844fb8e0a0d2c47b8019002e00541e1810f20f62a448aa8a3d0c1e199451b8a3f139a0ed451184fa80db005c00a801908764bd457688f711ca01b454891590d161a4456c8a53021e1c148b68d530c0a18743328a3d1e6a4b1651b92af9a36288c929c8ed0862277a8b6c017002a006401b901f14f223948ac869114a60f0c3458ad90e0a2b441a586c725f2290c6f0916d149e2a8c86a854f11da3504139844f25a545b60268705021e2adc558802912da3b145038cd1026246ac1db926312de199493080b5049630da8acc06b007200d4037865524a6187437b4e4f8262393c1db4e0984a62b062a28fd494f7074c1958e0880db005c00a8019006e10ec97a8aed203e29e45608a5301c20f0c53d8ae10c5e2394035806f0dae1be483d8027116a01b497a8aed116a23dc00c801700de005437d8701147a188c35d8da90d7e167493485eb0d1101b636b8017002a006401b901f14f20d2c47b8ab7156200a48ac883f1fde24244868ff110a2120c0368a4f149a28b468d863b128618146d48a8680db18bc0368019006e1ca42fc891b0fb6226465088dd09aa0cf47dd51598dae00e401b8a9d11d220647b7507b8e0a3a92560ca7b15c2005c00a8019006e10ec97a8aed203e29e41a584ab1562049c36b8ac10d1e2b4456c86070e0a3fbc6a0849b22b228a4525907b0c75456601c80371b6e27c47038733258a2b92560d2f515da246c27b4a7b802e005400c803708764bd4576901f14f20d2c2558ab7156200a45608a5f14c231ac6b08cef14a209d455292f914860f04111837b06ee038c070844f157a2b4429086d71fde18dc74988e914f61814013849b22d92b0600b8015003200dc21d92f515da407c53c92af157a0fdc568915925ee2b028acc52106962adc55880290782088c3e58cab228e445c39d873901c6036c8ac52af802e005400c803708764bd4576901f14f20d2c1e180e125ae2b949578a431502451e11187cb228d4abe1fa87d9255d4b5e96b8ac125f30fd497bc7e1255d4b5e39a8019002e005411187bf25ad4bd621d88f7006a00dc70b8ac508ae0e6a979c85712994b7e3e78ddea59b246447e52c7878a22fa955c49d076a06e4486522f904a445c2d988e8a357127408583b4a2c3006400b801525be3cd28aac039006a1b947e4c61d0cad277e380890d09f71a94241815508510c4e41f8ab7156200a4887894d03ea07dc24d8fc91fe20c4a22ac455125e277a21dd2f30876006400b8015151213ec546514f9486378446145b98a7a30da27dc017002a006497b8e1714f110ee00a801700324bcc5468ac9122e4bdc53c843b0b720f0c2be802709f62a447bac68b1573186c7ba44fb87861c0424a8353156e2ac401486c90c1238446738a29107e27bc4f88913076a1a8c0fc8ff10216042427d45b9802a005c00c92f3151a10ec380869b122e2b241a9806b00de2af48a183f709ee183c3488ad115aa1bcc364914f11ba16e447d443b802a005c00c92f3151a4bdc53c891715920d4c55c8a3d1d9e2b5421d83c307822af48a18ac109ee1c14303900b14922b442a2914f1c7a34ac39a8ae08877005400b801925e62a3448b8ab9147a3b3c56a92f714f22b2424a843b01c235048a1514f8072006400b8015006e229445988cd0f06292457085451f3f1cd471e492b8e0a00e400c8017002a00dc47f88fd0d8e16e446e88a511661e0c9638a488b731c14966914c8afb2b2424a83530e0a4aaa27bc035006600541fb8fa902a6053c0f381248877245c00b801500324bdc53c8a3d06a610ec55e91430c0e2b4427b89c519ba016c31d915506f113de1fb891725ee12541a98033006e0ed41d9810704924be42be84d9053613da2bec6070e0a245c47f88fd0d8e39dc5148db713e2244c70386630e66453c572853b259a22cc3d9443b922e005c00a801925ee29e451e849506a623dc8b08379086223fc47e86c7103210ec7088a29107e27c41da8733021e009c45a8f9e88770d4c1bc843b06f6436c00c8017002a181c01388b515a215f44e28cdd0c821474290922f15c234ac560457d8c1a182c1a98ab7156200a41da83b3021607d48bf910f125624b470c897b135614742fe91cd0c8228a451786390b72104418392450afa30d28b0c917002e005400c92f714f228f424a835311ee2adc5588029137a26dc4df8a75107e18e467783b50766042c0878109004e22d43118ad111621ccc4f8860b235610c421d843d11fe23f436388190c821474290894515c2453c493916103f61fda8d5c60b156e2ac4014840b081207ec183917f125624b461a897b13561c248e6891300be46aa979cac9092a0d4c55b8ab10032005c00a92f314f233fc21f8a3d25be3bbc61e8aa3153a26ec76286391fde35046a7840b08120c2c61a897725ea2bb498283c31236450a982c379076a05fc8e652f5a5ea230296fc019002e005436b92df0c3a2a42979c8f7006a006400b8015006e4bcc1cc8e3b15114c0e1cc84c50735) (ReplayFast.packedGroup 6 0x2a6600a8a989f1b00547c64d8f802a363a7cac0151f293e2600a90049be700547c44ddd802a37ca6c1c0151b05347600a8d1c9bb700546ed4cf3802a33ca651c0151bb9316e00a8c5a98b300546514077802a01da62ac01518a920f600a883c927f005462c404f81c2077c8e89143026a460c49f804ea62f21443fa5315834a06642155313949239c452353118b9614ca984c015115222bc984530f8e02243a986c5bd0b354c2e2478910a6131a2c8235307832e05ca982ca8f091e33fc51e52f985d60b2297bc70d12114bd642488fca5cb066c27352db833e07aa932c19902e917562ea9264a5af0e5c1cd83ef04814b4e3038f2aa4cf22dc3db48f1889223c2620c5230a36310254dcca91536499a187c251061e1e5295fc22124cf086c62151d1843a0d3c1bd51c58c0e46be0708ceaa3471f84471516da38a32da8b0c74f10da4b828acc827089623aa8a7cdb71589451e5518c3a99d71f2c2908ceb1a89450e222822506fd41ee38b8682a077183c3868e06a06b1b1c7024ad1809a2b427c2c45101ba0dfa7bad075121138c6272888d09c135161119147113e32aa572c5150e721d9a56cc1070c692b560ef812e95a314fc2ba4acd8dae042c4508e109593124c6294ac58c1e1bf43324ab78dae3a4a558c6070ccd2a7e35d88f78bea203a0d7c1ad035e24322beca671c410f8e3998795084e2a7c532403991d600de68d89e4806b1b1c4744019861a0062014c1fd03ea0dda00cc3010975005e1ab860d144900561f18019002e00540148f848067144c62140298032005400b8029158a23dc01a803707320fc4529803311ae0e6c1f18ae5151a118c01c857d15b100e60148ac511ee00d401b839b002a005c00c8ae5151a118c564835300722b34247839907e2294c1f78a4308620f8c55b8ab11eea2b5456881df009a370c4f389e512da3b144e98133026a41cc955840b1a9e243408480df049e3512572c039159a123c00c8015002e00a456288f7006a00dc1cc83f114a60e6c21883e303be2b92576c10f22552b9683d84bc8067005400b801900522b14019835314822b9454683e300722b3447b8035006e123c1cc839b22c210c44768aa91276230425e8aed03be38c2572c8f7006a00dc55ec463073500ce01c8acd091e00cc1f1c029158a23dc1de9034806700a45628039159a23dc01a8019002e005401b80331d8a279c460903a8067006400b801500662a240148ac511ee00d400c8017002a00dc1cc83e3157a0fb48a743e380720f8c566403380660ecc0148ac511ee00d400c8017002a00dc1cc839b07de10c4521825322862b928aac6d111d9450e00c8017002a41ec54690cb922a267a83dc9e51a364584476503b95da0e641cd83f1086246bc5294033876a041c0148ac500722b3447b80350066006400b8015006e0e6c21884bd03a6052c96d4e678c121b4431d402980722b3401492be95c311148654631888a0ddc16e84ba80d71b5c777402980722b341df8029157a006400b80151cce00e40148abd0c62046c00a8019002e01ac019803502964aa457086830c4628f479b8acc95c300e456683bf0032005c00a88b51f092ae634691d08c6300a455e8019002e00543188ab9152118c601c8acd00520efc8aa8015002e00648a18a8d00722b34247806b03da00a455e834b077e00d4019814b020e0ed44e2890d12161bec3808a3d0c463e146b0803900522af481d8acd06960efc47b8019002e005445a83f9116219fc52187330a76289483d8a871b521d3c5708a4904461efc3188cb4a0f722d44298ae5122a41ea8aacabd0032005c00a8e66a28700e4566848f00d607b48b091431dfd2ae63468ab8a29b17743c9514380722b341df8029157a00d40198019002e0054083814b1ccf1a3c7c243b186960efc5518aa913763b1449d83771cce0ec283dc8f711822bb446d879f11613cd616288169d370c9c2534e1f93763b1449d8377076609b470dc449097537861a583bf091a044c1da4d53843e468a518c4471c351c4638885410cc5271e1df84851c3d1c0e0df812489f71f6447044f78a36249a014c019002e00540148da515110c4e37e8e96805300e4566848f0051042e22480e10dae13da037c703237500a601c8acd002a005c00c8029151a11240ef834b077e44e425e8a9113ce3dd47628c6915b100a600a8019002e271c0138ad114623dd456a80e1116a00e456681df06960efc47b8ab700d600a403784fb2272042c2188445088e245447f88fd0d8e1bcc40c862311621ccc4208ae10a423d544948a29145e17ec2fe89f118d6386418987689243237c49088da946300e497244fb802a006400b89c7004e3dd456a80e100722b340ef834b077e04bc27d8968938f00e4566834b0032005c00a89c71522455451e860f0dfa3caa4e3c10f00722b340ef834b077e2adc01480e10c0e04bc4b5896919ba016c41f8db71c260de41da92632256199c36a86d9088a499a495c6c71db124863f083fa8edb03845188e1289f720fc49044f786f226ec21dcaa31c0901b63048e130e1a3a6a01cc43b002a005c00c806d151a117497a8aed122e23fc3639021006e407c53c8039006a24ac27b8a530eda195430d84fb15b11db61e186c710320d2c47b806b0032005c037801515aa1bcc070907b004e22d431188df11b622c41fa87b90eda)) (q (ReplayFast.packedGroup 6 0x278c59b83c7228e38e671c8b62a28f278c59b88192756451c59d53ad919a19429d5c3c704460d2c2248f071875451e35980870112022c79b85d31b6236645a786fb116a188c7ad49e38eb609c405580a9014a02240438067011601a46868851274a2d8c3f08899112a245440c884f16ce278c59d83ef05464ea4134931f1e6e174c64a862b0c5227824f1c48f13c6451a9d4c0a9014a0a9410182a2a74f0a94151820304894e961e58e38a74714142ad4e399c7222fa9d0c83111f5278e76289bb0d6602a405283bf06964c649d093a304922d2c5a7829f13c63db29d1c0a9014a0efc1a5931918d2092459983f905454e8676289bb015202941df834b2632092414f82a3042e0fe47648b32a6af2d3c3499356a73f36c45a7539d8e0a31a475a9060a7371bec75e539981a60de407c8b3aa72f0d2c1bc539582e237d29c9c02102e54e4605480a50112021c04588bd11821ee43e387cd077a2d5c59b82a504760f148704f3d9e7a28da9c7c44d271b1b84476538b8dbe147431b535b916a4d6a9c4c0a7014a01940a98151017e040a9c3c6a311d215ec40c880ea70b1f4446e53838a8a043450153818906332a9bfc629116146362f0918c896f36dc25b4c6d8c5631b29bec23507354dee2488d74a6f335fc7334f5b84e21afc458835d1eb54dde10b8282a6e72cdc45e823b0f720a929b8c0cd1eb64dbe1b189e0a6cb10e44754f3181fe0e6a788c44b09753a2e2478c689cff166435d4e4983ae1caa719c5090ab5389617084ba9c471f0445e4e0d82e210b262ecf3116b52d7e40d8764926f20944744105828a0412138c27116c62d1c49b87c10f8e3c4249bc2711c49247e50f85fe90031b44474427180d2022c1388b570e921d2c2ce8b5f0e8e2d6c359885326c909c671186b30e660224043808b00d21d6c62e8e3316b609c4345936f169e2d1c069891f0a8a1d5c3aa89e101e643844008e8b0fc23ae459b480181160224043827100d21acc711875b26de247c3ab875513c203cc87080c11c662d6c5a3868b169e1514455880126e21b0c52b85d31b6e3f82138cb4b168e31747118733126e2d7c1388cab14ae29bc7068e4916ce206c9b54e0d96be38cc5ad86b30e66206442989090fea15ec7064937926e388c4698c5d0e6602ac0548e7f26e6225a9bac6071ea524de62e8733015602a449b8e7f112a4dce40c883126d62d9a73fc6b310a2201c9b249379c66317439980ab015202240458b5f126e4dac5b389151cfd38ce3ad86b3011601a43a787510faa38cc2ce885126cb38344844c5d98ba1ee43ad8e23114a02a4052874f0ea638cc3d48e3f166e4d9446b82a29c6702ac054806700d23b44719537196b61d5c03383690eb60914711808910323b8c59b826923054dbe45593690cad3f3601b84bc9c47388c359891b16863f346cc536d8a0614da7e6c8ab114a0224043808b00d21bec3828b4f0cfe1a0c3808e0d0a12174c2ce86bf0eae031c4f04e0d9156383279dc1710d85388e45288db0fb62d5c45288db0f72237c35988ab0e6602ac0548069133e1f845ad8b37168e4da43288b4b0a42388c5b3936b1032225c4288f3b0ece088c59d83eb1e713cee52b8cb11e75388e4cf8b5b114a236c5a387b90d6622ac47d8e231032392c29d85451f9a2d3a9b5c6d71bfd4da62818532a6cf140c988536580ce3df41229182a6c70d4c8c95361815202941248253166e0fd43f082a2a6bf3ef4131535d81960324458535b814e02940439354a6b33a544844dbb8a2236ec47447b5914a1ed29abc65b1182029c0528087077a0f44599935582a2054c05f8124a6a703e432953518ece227c1bd534f868a224a6fbc7cb044637dc583466191421982901cc2f24054d367b38bbea697068c6f4802301fd4d261638814a6830e641ca81a126814d1e1ae8395268b117c2308076a6870d7c3a68399072a1e043c181a10b964d0617d8076a67f2294408533d8fb23362913c8a9085210bc0d282ed00ed04366588db7244e198c334885b113a1844309810ca44f32c46db9226a673186c99c533b8e9a1e1299cc68b0ca14cde2e681a500ed331630a8cc4a66b0d74951533388ca23f283cc6ab0d4606cc0c19078a66323fc47d84671b054cbe41e847511fd4cb652d89bb24f61d9a995c7d72653097c3d74e65904a3992993d0d50e521cac2fd818718a54c9648c834511354c8e39b881f05521fe420689db14ed4c261af836126114c864858d4f035e0c1461a531f86c21d3c454835f16560d7482585050f5a1edc3eb82628ed700c4017876aa63b018c53e8828a56318749588df4875f038c94b83af1ced4c6e599801d003e006c5294f9f86963e7a98cc34b077e0eca94bc1dd0db21caa080c0c50201496e90583b3076a094c0878b7aa4172fe49058bb6a30702a4052829f11b20a6a656c089010e022c302861d0cc61bf42e94015802a32b28bcc015252d450e00a925a80bb005402e4839802a20e2801c0152005425e00a90969a9300546a44d35802a34d2652c0151949449e00a91789cdb0054736506b802a449a82dc01520b527f600a89fca0a300548285067802a419a047c015011d40c600a9030a09f00548274b1b802a2c6a046c0150119011600a8044812300540484047802a011a823c015208d012600a8048965700545955005802a41aa6afc0151abd) (q (ReplayFast.packedGroup 6 0x2d2c2248c3b154626ec85683bd07f2042c59950ad869202a405282a5042e0efc1bb4c6380ca380c08180a7014a021c1fc87a7a7124f240a446b58a5a195a034c9e316ae1e9c5b186b501121f7c03480a9014a318c15193a904d1318e4f18b570fbe0fd45a18c631b31380e4f18b570fbe02a40528e029eb71bec69f4c8b81f231761f6839894b303e434b47a780d23172359c559185501a635a808b00d218148a3861f0c42186c64589e10ab22a4c5b1406993c62d5c034808b0112021c35a8a5921c21e9c45487d30d66318c70b8b628d67008c5a389e316ae1f4c138890910a21eb42aa86b31e0b4e445b147a7a6e21e9c59f836526dd1e9e04480870116125467f85d31a8224343d390c494b3278c5ab8a590a5a338a034c6b513c62d5c3e98069167e3c145b18c631e2d380e11d8e029e1b10fc4754f058d6a278c5ab87d301520294044808701163c1271fc3e7072901a635a89e316ae1f4c05480a50112021c04580691c7e1acc5b18f059c760a9411d8e9f9c2e4382359c9e316ae022c3598e9f0cae14b44f0855915253a7e4f18b5700ca3a7c348864d19c603f274fc8b313c62d5c3e980651eb633641fc80fc9c7f09c4808406984e2404401189e316ae0224043808b169e1c7c2ac87051c7e01a42e9860f191642b45b14c8b969e1c145a388e915462a9c6688a51117a3c7c331406993c62d5c045806919163c5271fc089010e022c36386cd272a174a35acb370d6a38fc74f8b629d07156471b4e3f8d6a1ee463180ab015224244288e831131318e35986fb0e0a2d3c7b6868b1f4a3c346ad4b3b891e4c62106c20d04c51ad635a8b631c9a2cda330c6611d2d1ad64f18b57166e2cec35a8b5b0fa222cc1388c630a761eb4428868b2749318e59b8b3b0d6a2d6c45989e316ae1f443458b4f168e3c14599804d04e21c1463185750a221e0c10b83cd20c228ec693828304e609246784c638e0a38fa35ac9e316ae2d1c3458b4f0a8a1e247828b33015602a4044808701161f6c35a8c631686246c46e8899077a0fac4288253021e43843cd834b18e34bfc5364c63968e3c1459986b307be077c2a2804d15ea026c55a8705021a292c4b48a030e5604d42ba914718e11ad64f18b570fb602ac05480890116232435a4b3b93c62d5c59d87db1f4a238c6318b4e9eb71f4445988e09677278c5ab87db166e3c144f18b57015602a4044808b16762d0c48d8a0b0d692cee3598089010e022c9cc8b3b1e6e36646d885d30df647fc5a788b51eb54e66255836907f53c1635989e316ae0224043808b1e0a1a4487087db216e2d0c61d844907a62a8c4dd93bf06964e629add35b11c142de48d90b6a6d71cd49b553c98d1e04929e3c20504814f162318902a77f029c05280870ca64efc0a553c381a60e729e0c2c7102149fe224927f25214efe310861b0249451e044808701161b5c366914716954ef60ef835d167e10e41e484851f9a23aa9ddc6270c4a27829b0c34b076d49c639d81f50ec9460e32b86590c361a5a87ec45d12053ab642e8cb392160c349d54cad888249c2585c5110ec5278e4f18b6314c74e445a349e399662d2c35989e316861d6c0328069195a22cc5318b0b1d5a246c9dc4ead8cb2194c30f85329d4f02a40538089010e13a475384ea95670edc55982829c3b1e5c3d64a6393c62d0c48d8cb316961a2c5a78cad1c3a298a71fd0fd20c1387605580a90faa218444c4cad968e32cc5a586b313c62d0c3ad8089010e019c045806916b61cd43de8e3f26c22d3c382854527761a445318b33195a008401186210a66195c0798ead21c132b65ad9361169e1c145a385450112021c0458069277a43848c186050c3a187c6568f5113c2166c50d88511432327c70e53bd8152029c1f58d4309d1460e3489361010e2d6c5a78705168e1514599808b0d660224033806500d2438407e86570a660094756c24516b602241348fd523063ab2616c34b18594eee5a3875b13c62d0c6598b4b1c7e4d845a785450e0a022c043871f0e6a1acc05480a7011201940348b0b277614cc30f85010d76174c3078f9f1c7a2cec1a983eb167e115c27553bb8cb2194445393b9a11635a407e4b0b8046188458553618d66019403488b51eda1a2c99c8fa91ad214cc7a3c02301f938fe4f1891b168532fe7d4811e9967278c5a18cb316b632fc5b38f470dae23a45518a5b145a2d1c05480a50a4218dc44e87690ec6085c3dc87cb166e0fd41524cbf99662d6c45989e316860224043808b122e32fc80590e1166e1f5446e8e3f077a0fdc599834b0e4e2d1a71cc60713e132ce71c89e316860224043808b12364ee41de83eb07ea0fdc8708b3716660d2c11193610f7e3b2465993aaa77302a40538e1509d138e639a89e3168602ac05488511c722d9c48d8897113220643dc936b168d4ede3489224a76b1c1430386d71e7a198a9d9c5b70b621cc29d8c2df066146ee38491baa75f1c2c249890ca7571cd43ca4acd87aa2b329d2c273169d451e30e85d29e8f1f547a34f4990361cdc49887650862085c1ca4ed1840609024f1c9e31a1938e648a8f4893c7278c5ad914710a23b449d28b6293c7451c4f18b37078e3d2448a8e38a28f123c25580ab01520224043808b228e332c44a8897123a234c35987d5118e3cdc6d88d990ba62d3c37d86230d764e8c33f514796ce) (ReplayFast.packedGroup 6 0x1c2c61a53a382d210b24c9c99313154e7e08e808ca733072c0685395903217e444852199132224c2fc881924314e462f191ac9e5312541a98f28a71312541a983baa6e7045c04653718a2e2e6a9b7c2e9068d02ee05d8158a6d720646fd5367854e1fda9adc25d05414a6e290929aa6af214c5d5534985ee109a995c54525f3214c72552cf9a364d92541c9ef121a242435183110bb62a0a81fc737207d4afe2a2881b1c954a6e3de8e4aa533181c6fd527986a62e6a936c5bf0b3949a637e87289cb70efc72d524d8c0e486e95d88e8a3bb2eec1118b84a3b71b1435d819902e5474e03886f8a2eb031c0b95147973a2dac5cd91438792475a889cbb501c22db2879c0650036450a86fcba9179e2b345bd4c458c16087462250ad88f61b1435d81992153172437c506f83be4b3c7084ad581c20f5456a506b8342120282ac6071c7a228c2a48547139a3c8a826c065003a007c00d8a8ca083042c5b45005864a298e0328a628a9b22742a64dff8f7a37fa7fcc26b0a2d3d963de936a8e4f0f643934f5389564a9a745c3c91d1539a61a58e689a5f1f94820483b903e20ea3dac8a51a5d1ec6032819500ed1bd63da87b08de31bc403986f49bff1cd46ff4d458f963512393c7cb0e4d3ce601792be988300bc6204f33878e4a6a787c04125313c161b4851699af00bc66b4ef9905e3fe276bc03f21bd3ade3e08f529d4f0d349364e69878639a274fc09f23b9391630f906e9c072b8c879410b87aa042a570c3d315c136d6421924c9adf17d48264d2f91564012631c7bf23b52d9e434932a96c71d4c82a4b5b8eae4d225abc4f124f107fe16d81fe969f1d2c8544b4b863a45d25a3c5eb27451dce3b993669687081497c4b3f818e49a259bc065003a006c00f8a489667019400e801b003e2a3a57ac0650036007c00e8b2a95b303b40684ab580ca35ba531c01d20d5278e4b98a328f4f117447f40ab8dae339a054c43101a60e5a032cb4727222d8c03280a90156278c5ab87db112a21443d38f3893c3123c129931892830d8c458492d94a2029a3d3c0651e0a246c78289e316ae02ac0548f328bab11b49664271a442427a10cc8ed0e560b9c0d79326814f1c043668728814b3374749409b9cbe1aea045c5590f65021e01080fc80cb278c5ab881910820192034c04d1a5e3b22032c06516cd019e011817280cb01945b1806900ce4d5a032c065010e0fac48d8ea681131f6c664406780d22d2c5318b63010e01941f588b500ce1b5c1388219154628b445889e316ae18149dd863b046a3912032c0891df2278c5ab808700d22d2c36b80671686022410c8aa3145a2a9c5288aa91276022c032823504e225045a793bb1161022e45a939e80cb380c59b8b43169609c457a809b156a019421888b10c0a022c1cc83f11666077c57b863b0c6e1cc439584bd065a0cbc06f85ad18a21752045c60518ea2d2a032c27100ca0e541cd83f101fe03144584089810e0ef45a189e316ae02a4052808916c60f849b940899686380c1e38b36810f029c0348b4b0dae23a45538a51154628b43d383bd0116022404390e100d22d2c36b83c316664e243478b47169e3a4c38290e927691e9e0458089010e43841e28b62843301a472c8b4a814f029c0348b4b0dae30ca053c06916961b5c6da88c116c6022c044808721c2019c0348b4b0dae09c44dd8cd104322d3c3038e131cee3a4c59980d30a221e9c05388b111662d6c1a593b513e623c63c78272814f2d3c0458089010e43845a580a7014a18ac4788ad9029123c64f18b5704e2029c052808707ee2d0c09284490696052c1bb88d9042e1e0a3d3cb4f13c62d5c13880a7014a0224043808b0ba62b14083814902960fe446c88d121a618b4458421991822d8c0458089010e4384033806916961b5c13888b50432384430288b0843326ec4608b630116022404390e100d2029c0528b330d1e0d2c9c483f7168611241bc80d30296041c7b240678112021c045806716c63a7c4f18b570152029446088bd077a0f3c3dc8ed7166d032621f8de680cf0d240348b4b0dae0224043808b0432008401180c306ca03241b08b3f21c210fc4778aa31376019c59983b181c20f0c1bc406793c62d5c13880a7014a019c0a4814b07f2236411f8ca08433278c5ab87db04320d744548cc916864ef459983f126b61a3c9538b4e8433318c0348b4b0dae278c5ab82710112021c04590e11d6e0ec459980e111e21e0c288911304e2318c75b89e316ae2cdc1d88b3300d22d2c0458089010e4384478878306920f6408580e111521b5c57a8ab523a6451c7f5843f089e086459f836313c2098c27687a7145228bc519883f1a4e25cc27f8b470f6601345ad81310f8a094c08483b3050a24b418189b5066523c64f18f0e8f4f038457a809b156a38443208cd70a3a2d1a1d8c08b0112021c870806916961b5c3d38b4311e22a8c51683b08f4f0fdc3d343b180d201940818c631d6e022c044808721c22cdc5a586d713c62d5c13880a7014a1e9c1fb8b43089223c41d8814b0d1e23645a7921b0f050ec6083848f07611e9e0328103014e029404387a698c701a45a586d713c62d5c05480a50112021c04587df1c0643848568b4307ea0a9410b88e9154626ec8a38c631665451e1a490c587863b22856c08b0112021c70190e113c62d5c3ef834900d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22a431186bf0df61c5c33d86710036319476d801b00864d140ce81a121c2052c6d2931aa9730afc4528073296952de2e6880ea96b01dc2c8904ea9670d7440888331f1252c69a293a2a95f072c0e2842ea95b0c8c25354ab838a031c09254a9987a2f0aa53cc170da2300a2b8c5450c0e15c43c68a18a94b01cc03a847ea947088c1e982829cff18a473f54a184760f9c1ce549f91561d1c34286830be238caa4ec1d70e5606e4099549b868a1f5c1515499995631168ca8641188a18da97ac47325e92af61ae8abc8cc328dc4e28660a92f18749588e5f0d855256431886521e5524e44b8891062a0ba43ee8346a9233a4c31b860917e9523e03b84690d0d4d6e116935aa91b1f749f7435b86b627c2a45c8b106be0d840245489915a0e62a30c74704ba5182a43c7470f5a1edc3e98262a90b1d1c3e99483845e3282a40c36106be519aa0ad41528ff1a349a9547d8d1a51e407c86530b923e348bc947b846e0e72a3cc0f9157151de08c8688a8eb1d1c3e987aea8e70c8c1315471a8ce1eb2623c521188d51be21f8f0d28db48f4205546b8caa3efc07e54698b32203aa33c5550091519622484bca8c740143d954618fa61ecaa2fc5550f6d51761a1905d09cd516e18c8896a8b3219c43490f285eb226444882f5068d515e4c78944a8ab16649ea5367a6ce109aa29c5550aae006c0245451803e006c00e80269baf34c420586c71bad50c621c91c928622792a27c1a301fd51363a987510089512e6f980ff00e20902a24c9731551511e2f28558a88b08d41cc544390ca0cec44a4e698d861aec0e4871e88ab3a940878ec91cd21b5c36c86d515aa089422a54418c0e38f2a1fc5cd122e50fc27384e3033e0fdc03b82ef1f3a10aaa1fc5cd05ea01dc0cc931508520c541b1883105954bce42c92f2a87b1f5c9924eb790a61cf475b468781ea0e5a340c6810d0d50ee36886a8a873223443f82fc88d311ac2348076a6433db499c81a10b9601da4c9c9930d7d470630e8df513271aec0b4859100ed0066224801909760ddc318826d04b2264c11441898892279c5518e1b097a30ec70282e1264206248e040038976000c1bb542b916a1a2c796500188ca4002220c3d107962dba206cddd285623f447d86ed22f10d66208840d06b20d6c22184411885506624a9418a86f371440854359e362feaa19c917212d50c668d8cbaa85f08b41ca542d91fe23eca15c84722f1348e58387351a4550a611a8784a84f0b0c00e54158c36187483a861b282a3c5c5db5425a0ea3af282cc2350a2d191e323847308ea4162323c8af07365094323805d1205509645780fb0735508e22d845900ed5086481846788ce507e2328076a83b23fc47d846700b94166455807700ba4162a0dc48f179150668ff890ca82f2f2483a8d98a82b186c30f88a7115650543dc941717f250648584c8f8e6e24c440d8c8ea833186ca0b8bf90c42187c013825d171a1f345ec50b18f5e42c43d954178c361f045ec5415917e186c1e28ba3077a0f2c1e88bc916ea115c99a4e2585ce3892a09c3c706aa092c73c541182ea01dc0e38465281f0aec213540d877a0e6483b540b90c6219400d53378d92301a032c065266d489e0329226a68301949a0534780ca4d1a998c06526614d0e0329342802b019400a517980ca45e202ec06500b920e60328838a0070194801509780ca425a6a4c0651a9134d60328d34994b0194652512780ca449a767c0651d9d416e032905a93fb01944fe505180ca4142833c06520cd413e032904e803b019400e401b80ca006a00fc065003d2a660328a989f1b01947c64d8f80ca363a7cac0651f293e260328f889c8701947214ddd80ca37726c1c0651b0534760328d1c9bb701946ed4cf380ca33ca651c0651945316e0328c5a98b3019462c405180ca0142646c065191901de032807698ab019462a483d80ca20f249fc065127d50261738452a4cb10b421381c724c9501e305860d18ed50160328a630036007c00e80490de9500e03286e70dc601daa00c0f9033a067c95188af0ca52d7e39b8b5ea7ff0bdc12253fd80ca014414d53fb8ea61d4454453f98e961d3454453f780ca45e447e82f907353196032801f18c94fd640d8dfea7e722ac9f8c5cb0b9a195a9f7c06504764a043c185cb26814fb633c9044a7d732c441f93c9113e0eda9a2c06526894fa617b93e7834a11f29f2c2fb05f20e729f1d1d7006e4d929f0c0f507d240a29efc6d71b15320645688ab114a32043a58a42a397019400f91caa7bb06648ba53db817e047a803c1cf200d35de247849517aa407c5e149dd9aee3a12257c5430bf615da187c3c104a61efc39a82230ece295c5308cb1107e268c13a93ab0f320ecc1db830f04fe0ddc1bd85df036e0b7c257818b129a27729ecc8a9115a1ecc815832504c54f5e37186c2a7ab2054407832105914f4e09081d0a7a3019400e801b003e29029e7c80f10261d5c9e6c31f05914cbe032932f11f54f2e0d183969cdb019448b8e6c8b5f293c38282730dae3fbc8b4885d0e523da447688e9186a16bc1738c5089f722cc27d53c984a61f143cc51a387ea246c8d151e9915a22ac0e691e8a77f17ac282859aa77b00942ca82caa77722cc3ec87aea7530d941b18a78a2eb07148ba53a58f9e1eba0c7c7371262206c6c588590eca39940c782e318a2) (ReplayFast.packedGroup 6 0x128c25481cb03821294981814b2b4f145cad2cb8517362ecc5de8bb716da2b061298705158155c601295711ade073c00f55a18136568430e8de8ab4719246f455a18a6e55e43b795170ef6026c3dc8de90c9e128c25493030fba5452981d59711524c0aacfc273176d567628b93d0ab372f047778bacab330e541ce836101fd55c63149570ab2f22c48198361011955c601185992ae1376e48b8dda8a6f3d6c29b559597e6181c5ff4537813614dc01186290a0255c2ac4cbef24662fb2a85c1a3034a0e6aa83c0952a1514de04d958d0c9e55e430e877b0b92120c3ee87cf2a0e128cab393030a6e0d7cac45593976e043c5b6559188d25282ac7cf590d8956366f4809aab172ed47828ba0ab13554436255878bea007aac2c43f08722e72ac1c3d7204a2f4aac0cbbb1a622f32abfc469072d55e67ad9578aafb48dca5c945926d2499aa2dc32728b555e604d85c92aaa187490295790a6555ee45e8bc0aaf3008cab852479236491aabbc09b2aeb172429955738d0245d436255718a6e1b12ab7c095038e55ae72f86c4aaab026ca97c5c90a71547648b8fa8a9ff0d0ca9653cfa2f23d2a64ec8bd181d1e9652f8cef117a2fc47498bfc8a6f06640e381728137120c04d85370f4a1dbc3bd8c9d19ee47046fa82bf082e20449e6c87905f932767ad809b0a6e558c64e4d2da68a0e6a3d2cf5b29fe14dc04d87a508f6544479d8c9d1a5a4f342fa952ea79b203c40988ab08461b0a696c327185e023a64ec6bb0d8222ac21188148a6f14dc64e87a52a3a026c3b78f5b2a2e120c6fa8d2d02e601c49e68f56993b026c29b876f2a2e1e949e781cf1ade007c64e53cf813614dc3b787a51cfe3272696c62b1a5a006a901c1c7011a18ac35f4c9daac655542984537a79e1e9404d85372a3a53fc9018023003617d464e52038f4a026c29b951d0c3a4814361817300e601c49b493d4993b480c64e8532a9ff187490286baa79f026c193920329fd4db61e88b788a6f11eca8894ff0a6e54cc35d8d6f0bea4db464ec075279d14de23d8c9d003e1b0c29b88ab2aab01d49ea54ff864e41c49e7409b8f4a026c3bd94ff2ad655542418cf718da55b445386292a662a1c024890b24662144a438b36aadb31b4aa886baaad7025c18f83192a46397c79d86c3011e105c0b4852b2ab955a600d85ed1e7718ac79d4eb79522009c5438a811d6e292200cc0290031559e2348eeb86c23baa8f5cbe1172a304c5fd91eb16f95596344867f0d1e2cfaa7fd5550952025c72f87a52a4653fa75bc6071d6d4d365de934d1709558e2de85010a61482e9058b8caac311a41cd555f97822eb41a6840aaabb0bf403b555ba2ca2e028f5c54523d500060008abaaab354045db8e9716d9555e314862b25a1555604a8e5f2a21554e1a68433081554d638f90310bea179c294850300ee54dc923409baa6a187404d87a5292e05c4a7f95519cbe140404851dda3ba2e6aa7cca5b14ce1d8ca7c55498c3a55243605357a6ae2ea204dd5352a3a026c254554f97fa3054995c81b2655553642989129abb0d3431c8d5caa9715147255549aa1a194a04dcf5b2a6a187404b809aaa8f13fc2ac55459836550e4298c16aa830fb41cb553f8b86180aa9ec24305f954d62418cf708f654d435d553b98420efc5e955399d8a38aaa9bc8c7116154d63148534aa6718a43158090993b007c00d8c9d0a6d54c62a29440aa5f007c29a552d9232225aa95d30712055436060950caa530d2ca3755238c5218ac047550f8b86225aa60c07300ea11f23d2c7a52982547400e950f2a45549e52d8762846308c417e5525912e170c29955238f4a530430e8e5f29fd548660a8bc121ca3062a8fc66f0ab154760e781c71be9543e3ab9516a9831e94012950f29821d343bd951d003a05bc0e786c11cbe1644298551d86c60c8ca8dc2c10429546622088beaa1f1e94a875517864e0c7c4085515a9e6544e5cb8ff91781543e01285350a621d343bd80730b7a543ca88c1cf038e1b02a87c021003a2ad40b9831f0d8622bc10a550d832a05ca3d2c0950f4a542e04b84a8aa13145c5e155078a2e2ef49198bbeaa0b0d346ae5503829e05440cd81028f2b1cf43ca5501976e181c5da54c58dae2faa3d2c09706c61e949588423298a1d343bd87dd0f9e5332a7fcf5b0d7553f652d8a6729f253ee77d94f4a9f330345fb8c0b17ba53de2a28ccea9eb1d9c6978bab04462e52a62cf5b298953ce83b88bea9e313342658896a9df0fa495154ed9a822ff2a62d4c50f4953ae60c9233182953a6a72890aa9cf242c45e91bda37a3062a72cc0d10a6302a3d2cf5b0f49531e1eb88c48f4b530424194c719961e92a71cc191e363052a70c34729bf247444b54dd917a3052a6dc7df299953661f78394a98b187401294c50d75535e6088b2d16ca305c5cc8baf061f0d2c18754d58e0a2ffaa69c70517ed53463828bf8a99f1d4c64a52b390a64aca77dcefb181a1cf460554cd84ce0852a65cc1b29933c6c60b54c7804a188c35d85890a6153162c48532a9871c145fe47a38f460852a60c0250a6952fe3d188b08f4b1dec3a68363004a14c42de85c30d8217dc211855d0f4a0852a5ecc3b11d21b5c5e354bb8b8614c2a5cc8b70d093b6e0b481a10859369600d801f115222944288853150e3e54a5c82bf00ee500c33dc169116a)) (q (ReplayFast.packedGroup 6 0x59aea7295f8acd30b2440956678c3a578432956619152233cb3082f7072d599629a96638fb611e2b30c8a9119e0e62b2fcec71705597630e95e1292e397cb2dc0952a1959661e6939cacaf302c5c98bcf160e2ea2b2acc310ec5594e8598d30aca3181c499564fac8e2fb2b26d60917fd591e36b8c16ab9b0e6c1ca83f101fd11e623c95cd0dca37a2ae6d5cd0f9e11e42e486c72b9a1dec3dc87dd1bd2193c45e8bc1182a2e5c60e85172c8e2f4cb25cd312c932a8c7628f80ac8f559cab0835f15113e061298f80ac8b23b4ac28b9b1c0a2ec2b21d5852c2a2e6a23cd5cd0f9e590c23c8e6b2b73328cadc46718ce222c2b21d5cd08f21f7447d89030ef61dbc3dc8ca310ee40bc40885bd2ac60bb48bc861d20b6065c35f86fb298e2f04b20cebd17a558fe7438b9c88f357343dc84790f9e548645e952099f7439467d563d821e3d7267dccfb172958ee5df8c1b17a22e549118b7cac735754b1388532bb158de5d98489178958d6a6e88bd18322f8c5f88bfd10a61cf49ba563398362fec55b8beeac631becb17c909121a56b4429955cac5b17c42ad562b987a57bc4854e3f88d238fab11c0c70089582ea6895f6abc7389c5db4cf98c4633e2acbc8a7213955ee5e186d7176955765de8489179d344624a959e88f357343bd876f0f721f3c3ee957b0c3a14bc54f84791a22557440895e92c1637d430e8a9f0e3e557440895e30ce2545430e95672c455576432940b003a2cdc8e58cfb1511344623c95cd0ede55ec30e8a9f2a7e58b223cd5cd0ede55ec30e8a9f0a5e1f3c3ee877b01361ee4a9f84791a2257746fa87171172565ca8a4d118126099c30e909d153e156c428887910ee202c6888d211be934460b681c5037a557404684e908d20854200851711523444acf44798fba1f3c04982670c3a427448e962b10a221e440584791bea1c5cb13447982da5574046847906be0852b16d62d123a58aab05d60b20b60ae496e562d90a221945998e8727a158aea498810ac532144b13d5e51d0e567aabdd5cd0ede1ee4ab1880f10a255eab12ced314815576aee8163101655727acc1931eb1588e8198ae914812a7e2cb8a9e866b0cd417e4cfb879e33ea47bc59711ed58863828bb6ac3f065c7ac561d987a2f021ffc05107fe0a6ab0dcbf91d2e2deab0cc40f08160c24159561782c601dab0ac449176140360cb900cac2731e49e4561187fa0522b07c545279158365f68be71c0e2f5a972c1a125c9582e0388167011e0b22b04c6d717cd581e27184e707e63e725b1caf516c62caab02c3531e55580e05f8044ac0312145e355ff88062c4aafec3e7073157ee4078321102957e661e8bbaabef3c5c5de55f59026025c16455f382da0232af8c237072957be2478bb0aaf730f4abd55ed887e103aaf5c685017e411aaf1c6532bc2165caf495e30572006c59b93d114862a2428b935320be33eaaf4c757284e2042af3c757057a2052aeec16302da577403b55e584e62f22af1c077059203c404755e18d76574c36155dfa40a1f8c4308ebeabbb44c404655db97fe305c7038be4a4f30d2c93c55cdab9a187429a55d9977a5344aebcebd179d57565fd95ad1a81574e0e4950caba3572448855cf9b8a0ca2ae6d5bf2b971ee437d88bd20a5572624a8bc2a07f125481f470382a62c5c381814eab8f22f460e55c5977e35e45fd503fa07e2eeaae1cbc11af22ff281fd03f177d57065e18c1721ca306a29bc537177556fe90285330b921aea7a9cbd51ea62ffaadecbc309122f52addc8531d0d56e65e08bd3091253aaad6cbbf09122f42aaac223175d54d619e8896a5bb006c0b94537890a2f32209d58111da362c7c3409ba5ba1f6c29b92dd2b7218a4281809b2aaa500c32795872ade00943f095ad094e116420995a90486223e1f583968827026caaa94030a6e4b74adc86290a06561cab7850109fe56b425383430c92568437380250046104ca9a888eab5b1f8418c95ad2a6e56a420955b9a5ba026c2e494ecab431874a1588b52b421a12ad4c35d2b5153b63ed8532a5bb4b7429b86292b0e55bca76877b013656e462d846528b6328c253545b863e0c6417e488f8c521b14211841705fa223ca2d55b9a9da026c2e4853725ba1404314852d09061be40b48cf70d89561e28185010c522054a8b8c2f08461b140e79586ab6f22dc33f54eda5ba140c280853701365554a0195b529d955f61e28ba6a9db53b424187b929cd53b604d95550dca14dc96e86490c5255bc01285c909061ee43eb95b7093e098cabe88bd29d956de48e95ad094d56d615f8814a8b750e417e945b10f256ce2fb801ea5bb026c2e492dd2b631f7429955af8e0a2feaad0c71521e55636253956f839e55baabbc8b711620d941b19046a297452c5fb52dd81365634a01864f0a6e172424187b92aee1dec3e78d2d25ba11641a182fd057e53cca75556b982633ec5ca52dd8136563437285372aee1dec3e7876f28061874ad1891d2b5a4b7425388b9012a05bc0e795a12ad555e691994d0a5bb55e496e84a6ab5b025ca9f945aab572cfc34055a986c6090aad0c2bf1162204443c8412aaf3129c0e581cf0d0155c65ff8baf185a2e02696c35d1a594c0e0e590f2a38f316c23291268827107c20982fc8a6f026c2e495790ede1dec29b95172ae2568cad087d10fbe471c029861d0c9e) (ReplayFast.packedGroup 6 0x20523d1c67b0fb611e49028f3b148e1f8452187d51492144414c8a7904463a1453089a30122023c6d295bf0df642743dc890910a25a0412983c1123609fc19595248cf711e4a068f570df636943d1867b2b6216f4b4686c29f572d6c35c847a9ec322b435c8f608f47503423c829901361ee43d1867b2b6216f479d8a89258e29e2766cdc529691e8e1b18faa8cf71e8c3f187dd0ef61dbc7ab940d08f20a6404d87b90cf63b341b182c71f7a0852766c6fb1d9a1ae4214836529e62a2233dc76f1eae50346d284790136415c2de86b908f6415c35c86fb279a10bc33d82bf039a023403b81a101a14f3620c94368cf7415c35c8a9f1b5210bc15f82c500ee55a433d9030a0af1b0c20e881488f70d8c23d4f579b4a1aec2de95b11eae0a64a0684791b4a264c15f86bf02de1aec2cb809b0f72415c21380052b524f3282bcc6d190a116417b94c90eae419c82b801ca993531c5444f5788f250346d28993057e1dbc408877b279a503423c8da50d76165c35f816f13260afc3b78811200a1dec6368c8508b25324547876f091e3d5aa06c7a30f725034b52c6fb29c722f4a71425b84b60ca2b51cb9310a62e52b50c7152a9f571c45e8c1917c6553c607540da81a3694adf54fb982e53ec605569f9f66535c7409554ad2b306460e8e81181d50363d18da508f20a643dc87dd281a240c23296990df659eea7994e2a81b1e8c3b7877b2d2a1f7423c8da506c622c414c809b0f7259ec88186c3213a503415d842708b222e41b187152a7e2474b3b540d82d2416c37d940d29c55a6e37d969aa81b3f041b1940d118959ee1b186bb2d32397cb3d94c8ad3b54fcb3b569b8e2a58d2b4cc6bb0d7e16f40b48076ad2f123c5e856958f46369423c956d0df6440cb49cf3b2d23292478d8a86acff05bc21755df8fae577a3d1c7a30f9e1d3c6d292052cfe56fab47c36511615a0637d8d991665398613980268f47369423c82990f721f3c3eb8535240a14cca4b8f3b00ea091c96883630ea6398448188b1083a1e8a730cda50f9e11e4adf9205213a1ee414c87d71e764b442998075048e0d8c73087150ba207cc37d8511121a555492ac8bd15d62ca45b08bfd175a3074607834b093a126c40d873724ee30d43099254aaab30649638baaa9d317c42fa87b69cc31d4c73094e184c20072a64c2bb0429369630e85350fb618746d28534851f0a3c1945383aaaa2e628f5cd0d17a93ec62478bce9b4b1f3c31587b925a2188c30e956308f21ee45ad95568ce3531cb34447b858e10ba14cc47901360d7423d82990b92193ca0193451f6234b214cc47b0c3a11e41ae82990ce23694326868b11b2233490295bf073222c479d82092061369614c87d508f6187432980f326a611e414c8671240a14ccadf93d723d6369481851eb916a1c542ad8b3f0d09369614c851108f211ec9e2861d0ce24d4c04d86532b7e1bec9028b5b0fc203ec82e853300ea42741ae87b90e3e025c2fa8da504260824213901f08623eccb3890651d025322832cb5d164a2f846098ae716fa2e549c191ea9f672f3424794e89b4b1f841ae88b12a6e233ca928fa1068d19c61ae876f0ef614bc45888cf268d0a6623c93c508f618741ae809b1b4a1934b4092050a6656fc79d80750b860a647d98671011e0b2c213845720c919c630e909d278a0d743a9867111621a5c3d0871f012e53bca70822d18b953be1ae845729dd3ece84e8fb30e9e19c438f429986ba1ee43f18299045a4b4214cc7e30df60e64afe82991b8a537ab46c41d1b8a204ab45cd9917a55a262479687979a206c5e856818ef64fee2978d2c9b4b11e49e2847b0c3a026c28887b90ca64d4c06980fb01e636943e792050a6656fc84e80750b8641743eb95df2d0222f49fd56818fae0d743dc88b12aee1e8438f809729c2115c71883bd262722f45cb8c1d17c6303c5fe8c1916fe013439b881b021e1d8c098897314c1369623d861d0ca603cc07d847901365a0498985bd213a1aec37d9687011e02445249031208e3694484568788f211ec30e809b278a4d4c32980fb01e65a0498985bd0d764f5c7ce80510fc642742e1835d045a0a6c5ad85f52d0e35b41ca829929bd5a1e22b96692d0b110446056839b322f42989c35d268a01dc21382bb26262a22b40c35d0f721dbc3bd852f20b64d1c9a283bd084e0aec4628a8885370d74116801d0582096c19d8427071e0a6a23dcde908f559fe37d8ecc8ce3188c33886baacfb0e6c0a28394acf7025c133447b88f614d2b3cc6d717dd3a067408d2eacef007473090572ceb0c5c44b567390de53823d2cc9d0ece22f43d28bf10dae3072b38cbf9179238b45fd566597da546e5e38e2d17dd11ee3ed877b223611ea730d51b003911ee3bd876f08f2026c23d8f3b278a0d743dc87dd0a6201cc03a85c31e623984aab86230d761c54b32886f20ae023ab32c91d2926538444b9665011d555eb1a88bd29853986a5a8b5b10a22424aab8e609d6f3adc544566997a6123ca754f3186ba115c9358f30accb0c5c10a447b86ba16f423d93450ef6109c7818d2d02e21ec415f82bb2aa13b9629b94e888f311e43ea84792cca1874b3194ed240a01cc03a85c92cce1a2c4668ee4abc7578c5df4ee58d761b0c84e90430e3e0084772809710c659a2b37cbb12cdb36c45db5037812e40dab2cc3532cb1))) (q (q (ReplayFast.packedGroup 6 0x22d43428405167e599492a835d2a6e32ba92ac7b91f663beca6b94f518d61b5c5528d8b2d0538e63ea87e10fb600943dc871f012e0b2c92a8e3906ba54da65fc28f0faa1f6c29a85010a0619ec19b8629213a1f84012853900ea090427f80230a221ee448d901f277222d465f8684a773101437d94d726573beca7e8aa31212539499594f514be33bc9ef9632866f14d414786290a02427436181690a0619ec04d85110a5201dc19b868b11a61c7ca0683432a850cde29a85010c521b0c0b4852900ee140c147909d0cf61f843ed84ff0046026c2888653066e4ee4aa14337916a56844588337056e106cad482fcaa871f543ed86fb0f721c7ca9a835d268a54dc21382e9281954d67d989092d06550ca9a53b980ee246ca1183432772233c271532ba6562fbaac1cbdd17d62fdca988c0a9c73120421384051df60d24a6b8fb329ea5994b388e3914ad32166428908851f14d414785010c521aeaa95c8bd260f2f04a619640a027306c5e88b7d17563e1cad68dbc851f14d4280862900460a3c80986c3213a54aa798c50309fe1c5438b953f1e62007a809c09b0a6a0a3c3148501213a140c33d86c300464c1c8218193202601c427f96310fae247492a809710d254fc38f967524cd404e37d89c19c621ee44e04c9d89ce0cf400f49c1877a22fc82947a58fba1f3c19e84e710ee2702147c5350a0218a43618169051e1e9476193c50a0642743dc8c9d0fae240c20d9583012e404c38f558382d2117495480530046040c00f87150d2652ac0a59583117a303c5f18bf1172e2ff45d691c516fd507e2478b9ca6272e841118b8a9e6321a444b83170f6d3b0e4818529283d327629a8501051e140c33d8c9d08ba5a0264ec903051d2236484890d10a63ec23d2c52b283e240a3d1d345084d0cd615b8334851f14d428085030cf618a484e86c30f460a3c3eb888d0f4a115c67b94bf2d191e9628086290d86106c3e7909d0a0614443dc8ec30a5222c4aaa88b70e3e32742e887a519ed3b0ea11891c911b0a3c3eb87cf111a05a4012802301361ee4761835d084e4c4c03a852904820e5479883bd19ee22fcb46c48f17a559de6cc8bcca6270d7428880770a720bac15b8395003e34b41de871501a603e49894ec38df632d42d1852929e62bac5948b61175a307460c8c0f17c62fc45cb834b0e6e0f044868ec3093a113c2288e1925e624227f1cbc9178e2bb45b74cb5804a090c37d84ed0a221a6c03b82d305fa0a9c15b801f0ba222f45758b61175a307460c8c0f17c62e5c40d8737222e295c52f8a5b14de294490e87f921aa3f8a147c16901360a3c20e9677196a115c48e4cb58f725a04a118529196a1f8ab40c6fb1b4959de4468877004a1ee429687dd2d36007c4e0c26506510a3e04d828f06ba109c15389c11df614443dc8e6b183a306460a8c0f1a5e206c4298a5714de1fda995cbf317ce2f5c9958beca99b3c6c606428f9382223443b809b0f725334a6d801f051e01dc2948cb5996a2472aa1d35710a6305c2248bceaa6b3a04aa155258c0e381a65ac6fb129e32d460e8c1917c63054607950f90363d9265ac8bf078a32d2a7dcba7175e3a045d5428f856e0a3c17e54db8a221ee4b5054cd93821f8a770c223172d27063dc877b0a5a14acb4d8077003e0adca1c47a38a6a1404281867b0c521b0c0b4909d0df6026c77087d70f460d744e084572d1652fe460943787960f3c5c3540f9b322f5292ac01f068e50324e0c503084e495418a89c0a4ab0094a0782ca8f473b843eb85350a0218a4361909d0a0619ec3d1816901361ee4a1b9255003e21a4a5f80750b8654d424054bf9dc214d43148501213a1ee436181690a0619ec3d187d7013650dc92a801f10d2107420d807705e652fc19452558df614442e88715281a0bcc48680770a523274aaa87a5917a495439b8bad043a1e92a1bc0250486140c27f943700ee170ca668869112e0c5418b842711521edaa66c025003e0b2c1318427115253a2a1bc503281e0cdc4e082fca81f007ca0682e9084e22a410694e89dc314d428086290d864274281867b0f4605a437d87b90fc6503c00f953f1dc1503eb4d940d0a520d0403b4ee186763b82a06c5e70bea225a6d2c90d12123ec4642c8532d05270615b83212a1e01da3d1c1690df61ee429687cf0a5601dcb4d801f066e54fc770467b8c52427454f95fb003d14d633d8da508f21e8c4e085350d761afcab69699190a397c20e94cf05ee025cadf876f29b514d633d8535258f245447d52bf9f622432832c76f116132d65d48f1b175514d63d184790532369433d89c1086232d488186c3083a106c0b4909d1e761bec20285110f721f6c3f087d529da14d403a85c30902091c48d92bf012e1c54a6688a52116535ca7e8aa311d62424a72881b20ca2fea95fc91b2cee229484580fd1eda1c7a65ad1030df64b1a4e0c7a30cf6369423c82990136240c4e0956d2d320d8ca0749c1a206427437d84050a221ee43ed87e10faa14d49638363084e0b04109801d11621c54a6b88cd0ca6034c65a8b931752302ca7d822314c20d2c1e089c0996b32d45d38b9f17562e8c9ab92be996b32d478d8b94996b3bec48494e510a6088c5f08bfb0a8a32d2963c7d52d251e8e33d8da50f461aec2de94ec9f57411c81847a3813611e47d587a29eaf109440a4a6994d2) (ReplayFast.packedGroup 6 0x7c43385f70bf2222c27381d3117a2e5c6078c1d18322eb4111873116be296c52754db917a50365e993cf9b622ff27a5cef92a5e0a3a77cc7cf04290a6645b8cf8842b085414785c9053214e243ccbd308922eb214cc28f042a0a642e48cb48ef71c145f3476f916a1a2214cc215051e21e414c9663281a1dec012850118b6008c3758629066e1b140b9809311721dbc77c8c4b05da23f23b7c77b0ede0b442e48f4b279e50e400a540d851e17243bd82992cc6140443c80230dd618a419b86c502e6328c0de917509fe0854344957311521a64a0681030fba5172a64cbbf177a38b45d8545d80a65842a06d1792cf94f36a8586f8a65b306cade9232a48f2e345fc8bfb2153094c3ca48798532598c2808629066e1b141478199042a42a214cc77b042a0cdc14785c92ac614c431484ff0d8a06640b7807710f21194893888b10ee0a64a1c4879842a0a3c2e49563066e14c431486c503321be23d2ca651a36531c5d68e0517a514d61298b8a8a072eac7028bd0842b085419b828f0b921f6c91b942b29da008c90286e52806193c373861d013614443dc86c50a0614d40b98095012654fc43792472c7114d629a87a50f4734b41ae82eb0f451e96b3887052a6914d648d83432846139c27183f71f39140e10a87db240a187419b86c5051e172491b942b26d253b4a01809b185e312cafd95b510a2218c43c82ed003e06f43d242678e6a36aa10ac28f28061b9c324861d066e172404d87b90a06085491b867f114a22a413385010d8a55ccada87e302de14d445e96689c732f5460b8e2d183514d61a094232c0e109c445887705330adcad942678a06187419b828f0c92172410a92370cfe22a445286e52806026c28887b908f20a64ad88405244e05c435b92d12b6a0aec213843128465a7a10ac503051e1b94a0186490c3a0cdc2e4809b0ede1dec3ee852d08f238e4362817102de14d445492d1057608547508267123a025cb4e52d1809201143404e398d6e2d1c913867e8a070a3c3728e39280614443dc92d1265a553c2818501185e56d4b14532da5a20a3c3728e392806187419b85c9013614443dc8479053256c499693cd02e253241b182bb084e10c4a639694a79b1b14aa1928906ca5542996d403057e4cb44568757251205c4a6452d1851e1b9471c94030c3a0cdc04d85110f724b4428085030d8a1f8caa78343189640bc1769606a5a30a3ca0185c901361ee423c9423279a10a4213817105764b429e6c36306ca4b4271cc28f0dca500c30e85c90d8e026c3dc876f0ef61f742968479053238e4750932d2b8e14d44548427086223b45518a67298e30545fe8be329ee3062996d403102a1adcaa1928908560d949e692a98e0a009a750c34328460bf271cc52d280618742e482bb057e14d491381711492009c7138a868a6b14d41b29064996b1f6c29c48f7a84610aa3d2d6270d5b139c46a84e0866f1e9414786b10d5e1ab42e486c7013614443dc87db0fc21f54a76923726d214e40298023004a1924373864f28061b9447b88b50e2e568472288b12bf60cdc1b38f73023e4aa47504337880a0adc1ae95a929ae10ac19b84311f6623b474094fb15462e541e08223265923de14787a50fb6172429c86e52806193c373864929da00943f087d50d621bec04d85110f7240dc47b8cb505a238e4b308f732c5d38e6b1782430a2e0d0c17e9509086238e265ac6fb244e4a241ae95351236508c845945c91ef0a3c3d287db0b9214e4a01936929da1abc04d8c2f189623dc817885110f20afc176871f0386139cb134c8397662e245ef8f8117891e961478cb50b9214e43e787a51946568cb19809b051e1ac462d940d29ea58c42328c828f4b0a3c2e48cb50a725034b1995a329ea0a3c2e48cb50df206940cf8071004a1ac437d809b0f721f743e794db059e1e94b1754db8df63c0cb3d540d851e172465a96330df614e43dc87cf2c693d2e45c8f4a996b32d4ae54f3198622d7a6e3cbad183a2f0421f9694996b026c14786b12806172491386e52b4658cc37d8cb529ea0adc21594231b4a24747984cb5ab46026c14786b10b92489c372852d2c66140c27f80250df614443dc8cb50126553c3eb87e304c6371a65ac28f0dca500c2e4871f196a0bcca11891d281932d614786e501361ac4a01928906ba1b9cad1852d2c6617243dc842b05d2536c3eb8cb4ac67568c6e48c2eab470a3c04d84790b9214c42e486b1244e568c35694032a864a241b28faaaa870d8c15d842e8a6b1ee4832836325a10a3e29a86290a020a3c35d54fd97862f9460b8bff17e61514382835328814cae9958baea9f33beca7c54f58e2a1c5c00f53b986ba22c2995cbe517e62e64608872717014b1e1ae845707d6410a8e2d1c520722eaa8e2d039222e2e52821c427062a138a65fcbe1172a2fec5d58bef238a2df219bd423066a01da147c28f013614d401186290a02140c33d8337197e1f54b184cbf8fb6246c65f853900e6410c3614e39977e3a045dd4cbfacce2364361900d20850cde14792c7051e1f543f087db0df614d428185010c52026c28884050d8619ec19b8cbf119a22c41ae841b1c7149567ce84e49c73535c46c88d30f724cac3478f9d09ca4954b324cbf851e1f6c19b853900ea14d43148501213a1b0c0b485030cf61f543f086fb09fe026c2888cbf1c72)) (q (ReplayFast.packedGroup 6 0xf5c42086750fba1ee4a8a556981ea0e72614c61d185147eea7b940323f553761e28b9e964f0f145d043d7a9ba20bc3a487dd07ae19c43dc8b270f0a085c11e823527aa16442cc80771cd62e5c5f18bc1151218ac1b0816701de22c40688107182a22e41a9825302322dfc02683cd1565546630e80fb2b412c9e1eb94dd105e1f743389519164e2f02aabd5c918cd548621f834d081153b624a920aa54b1d049524b278e9230f44288b27102153761eb87b92a413fa65088b228ef30f3c5c246718eee085223cd2f31c310f5e33a87790f7220bc3ee88451086363c43f888307ae5374a11816908f20d74a859569187d11e60b494f708f21afc311955688f3067c27583bd117e3fa21ebc1690f7219c41eb934508f23c0a1ebc6fb29da0f5cb46467182d219c41ae93452a163c0cab4c6bf090656c2a7bd4031be919c63dc8670a9d742945f253f98a8a381c3cc86070a69471e2ce8f3aa14b1b5c5eb4eb7aad231b2446cbe50a8a2ffa2c9c01f0842164c3624675813619d444687490f0a568c75b87490fba21dc57888109d6f471c47d4abd88ca316a446d0a5115a19d444693f91832305455e8c818df63c6a55ec17118da316ca758483251122368528771115a19d465187dd111a4f142318abd072a320437d86b11a7e34ea640c74d0e963adc04880eb08052236852867519461f743dc8c810df60f5e1eb888c99030f5c3a6874b115a53dc75b8c6d19022a1c5248a8f2b6629e275bce3311561ba43728f150f4a3adaa7bc095012e02440b88c6d18b6129c94450a58cea026c3c295a319461f743dc94f7182a30645cb8bd3175a4294ad9c2531ece0d2c63d8e78ab63188cad4c90d29a255ae91995aea9ef19d404d87852b4653da446c88d2ad538361b28e0cab474f1411e8c5aa9ef19d465187dd29ed5686a018656a5a30d740b892d118d955ce314952b8d7e1aec0b4858d00ed52be363857b0d753b360b88c6d251210a43629403034a16fc37c4e3195e238c411f4675a95e19d43a487dd013654ac3c2823d0df61d2467b84831d9a05a42308f02aa9f0fa4a47552b8e922c9c6e48810a95f19d43a492e129c61f7404d87b91cd631940b794af06ba1e1411e82352ae6188c35f86c51b52500c2c88599244e1be454481cb2a9d52be3a494e325c231943c2816f0e92085c5788c4b102a56842c8823f00ee568c1b1847b1db64704a5784a103825174a9555a395e2568411f807706c6069421655a185ee08cc21683651511319600d8c64aae755cc314862b011955ce45c8da8aa9f068c06852e190ca4b827e3d5171f8d54d624d894ca6934d2411f52fb803e43cc97d54e38b2e218c4075215889e4852a6ec6fb23a71ee4a7146758f725a9433a43db87b6230a3d1c44f11d908664868909062242645928ae718362f845f786d70432396233ac6750f4529663288a590cad1e8e73587a31829261642e894c8ceb19d430e809b130a553ca6e8df50d76195ca9a91d2aa9f0d7430e802102e231b407992d10dc6550e11e8d2ca9bb0d7430e86e328064d1411e839b0f0a192c45294dcaa6b19d404d898528f21ee43ee905f118954be3718d2c930b19d432d862f0fba1ee434d951916522d8460a8b9717c630645d6873d07820d2c1298f671e3629945358a6d0e121c2c512878d139a4d841d980b9093625444b18985022a13cc56855198fba1ee4a7954dd93821a0aa63d28928054e8e4a689b106654aa617b9402a3a74fe43c2823d046a1ec42c68a888ceb19d43ee87b923a6115c1ae83690956101434d88bd15d62ca45b08c1517e22e5c60e8c190dae1cf44298f671e362994384870b19ba346c5388e5911da48cc4108483093650242138c3503160a9c508864126021fea8e9c7dd0f7239ac7f4caeb16522d8460a8bf1172e307460c8bad07820d2c1298f671e36299453687090e16346c4e68ff71cb20ecc41088231fd13eee03a91d29e971d2c3a6808f1f7519d63dc86751e953ade3a5874d25523ada7a5d4dd117a1e8e60c94c31e3519d63ee809b0f72188c33a8c6d0d761afc5a381690ce21e8c3c287a5914a270434447a3847a08d403b85890b1a16ec04796728ceb188c3ee809b0f7219d43d1835d11621d2c3a687712a161be403a92d102e2270402486888f471b1ca638c15172e307460c87a51ecd19d63118053114a22a43d187851e9608d496886752a3259a2968c6c50b7e4d1433ecf03085a0c7c1654675914a188c0b881990d6e05bc03b81ed0b8a19f433a850f011e0244b39467d914a4b44287867d02960e440a84f4b914a1e144548c571e962bc49d1552b982a2fc45cb8be3175a2dfca7dc3c10696094c03454f78f72531aa76d4c729d5539e5ae8b2515ce062460d4f4b914a22a43c28af11e96109c24194eb29b7308445f4f4b85ee120277cc171187d38c617b842a93831d2c3a680448f4722944548785047a2bc417b842708f3120ca734337982a333c60c433587d62c4a04dc2150faa026a147c629003e05bc362409b851e026c37285c91df214e204dc215066e0a3c04d8ef9066a11e42e492370c521404362819922ea008c0b98299037a1ee43eb95152a5611a471889c1077a22fca6143359df248147a5861d066e1b140b78215051e172477c92370c9256dc04d94030c9e1e8c36387b92bbe1f5cadf80250486536ca118343066a) (q (ReplayFast.packedGroup 6 0x161c5128351124e14fc27e433797e2414c60e8be3066e28dc484890d10a2120cb3d883328d25494b568bfc866f1ee45f187351b1214846b08d1b1956581c3b182e510322d845948aeb12122434428885d09062b24a348ef917a50b0e10e96188537399444e938a84b70dbc31e418f87ae1f8c3dc869b1cd62ca45b08c15181e2f8c60e873504b6306440d885305862fc414d8bad031e2f046e38f0d0a3e14545518aa514ce29d419b87f5121617747f48582831f30641ff8c1510a61cd45f18b6116522bac202818f14ca0cdc710890b0bba0c340dd8085129a26ac1ac43ff907630c4939435990364a1464787f708a229cc70c8a5b1cc90a6e60a88532c3a187460a8853183a2f8c37d818f14ca3bb44858bfd09065aac1ac940329ee54acb4c86bb1f9205bc54494790f6201442c4829a86b30d7403a82371c7e5a32161cc151832303ca878c1c84b739ac60e83d7181e305439a86fb0fc60d6430e85d9175a0ffc5e0834d12fa500ca7b8e7f0d7605542c8859700ee058c0b38c651512219419d82c304b657a4241881928dd25f65e08bad07ae303c60a873517c61ee41698e911546296c7328a9d0c722a8c4dd870b0e120b4c3f28c1516c22ca4575897d069a10fc24a8c3d1f26548442e817f010a0df44d592449d232f045b08b2915d6566c36d827087ff2eb460e8b6116522bac37d91c1106a0d0404d96bb045610c422c82f706962f4cb46953b031254e44dd8ec513e6197c1bc931917fa034c1248ab907fd17661ac861d0df60f5c2ec94031cfe1aecadf85912cf9176673587e30df60d642ec8bc10c3a30741eb8c0f182a1cd45f18b6116522bac3dc82d300e220d41a082370136530c384870b28f22dfc8a98aa3154e296c5338a511cca3a444be81db187a1b7439888510bf201d489894df2ace2a224bece19213e25f28a9c93716c22ca457582708bb326148e043599cd630741eb8c0f182a1cd45f187b917e21484a4c8359175a176493988272ca917665758b2916c22f041a687350bb22a8c52d8a2d13e63994655860d0c16087449389450dc2038c7aa45d997820d3421f85210e6a23b436f85d90ece295c53089f104ea18cc1be45d996c24e345758e19134a25d41a6843f0a421f9439a8b290d36176410e8a29221e27cc4ea9619036a454c0ad43599cd652645e08bf1183a1f8c5f183d7181e30545b08b2915d609ac3dc869b06d207d629087352d361b5c7b2882704e22a8c54e8a5b145a299c31c8cab0c6e4a1c30581f503ee4eac48385e106b206d48cf54999cd62fc460e8be307ae303c60a8b6116522bac3dc969d175a32ce29087350e121c2cb4d86d71eca32cc4138aa314b628b4a4c4cb38e6a49cc9c68e19129a2174b598a6519655ace2908d6119ba526272ac6410c6e038c72a569f869645aab4ece6b17e230745f183d7181e3054b4e88191ec95a767358be307ae303c5f88c1d182a1cd43dc969b1eca209cb4e4985906a5aca138c7090e1648841388e1912fb2614485422b857e38341158a888bb3148439a938d043a38648878a0f13e20d44626853f12fa17642c3569d8df65aeca6187090e16188cb4e85912d3e1b12b6ac61d0ca15b4e22f823706ba0e520c7cd1b1ac2187437d881b295e1dac429885716b22c840c78bdeada302442ce56cfa40a3f22b66c8e91e1a55ea8cfc8a10c1a4a1c0fa81f72756241c42e84110812251c0c0919ead9749cc70c55e98eae538caf4801ca787085c9e15455804a1d54a2a56c98a422f1aaf4c8652bd13a463aa85990a1e3a44827422b84560af417e56c7926a2f92b62c7550b322beab61cbbd1a622f3ab60cbb31a622f12b5fc59116b55af62c881a300ed4e664858483085d3b361b28ecd2732006ab5dc7550b32538c970828ea7974f2c03b56b982d21b12a58c35d296201dab5bcfb112155ad69c08810ad67117c1a082bf2d6308dc17e56a1835a1cb254dc3df1b85287e50f96a0802f206c39a8f6714ca358468d80171a5e581c6c5851b0dc22a6ab57d28929ed51a68338a890eaa51a2b56c62302e20d9476689ff085e1c5c162801aa0cf1d5c1b19066ad570d9476656a989222b22b53c85b0a921e4ab52cc63104e5a52b50cc350bfe0764396569f96b605c4544569dacf638545b08b2915d6214442e8c3518a205ec03b86f9226231b4544569b904a581cb4acc311cb15a4e6318c3122b11f8e1eb87e2a383500c8e04231857a08c2b3ed51900ed59ee1ae93452c7d59d604f80a1098159ce28b8bbaa397006c8e556698e561ca40d7894d143a17fc29185b10ec5598e8bc8902ac8328742ff521f8dc2487ab1fc429084e05a4b19412f820e04ba57fc75515fd58e6384870b186a314436e844d11d90946128885d275558d62db8762ac670afc03b5631808200fc3cc4f1198b6264a197c32f1e214e36228938c926f1b6c49b561185d64f1a564d38f1591581e29188250ec5577e2ec9300ab971c145c64f499e9222bca574f499ac2346c7a455c7888e12f2adcc34b1449441e42d9106ab63088c5af54af94e2346c6c594af1925545608381329cdf2ef44298bbe99f703cc7e44675ac7e2e6a1ebc3d70ce2210433a951519f61d243c2823d046a316c9ea91e50b2245e267dccfb1cdd56863828bc89cdf0f5c42086752b7133ee1eb88410cea328c3ee87b9299233ec7378bceaa2b) (ReplayFast.packedGroup 6 0x4f7c6189038a5f353e49968f87818e1f6cb878efb0f7257a45518a5b14ce364cb18971d25f25c7c5df8b5d1f0e56b41ad571d981a14dc91954f9818e1f6c77d87e10f7253e45e18bf317ca5514b8e94d526ea2ffab8ecbf317ca30442908b991e3a3ea45c054f9818e1f6cb3587b9018e1f6c3f0971d29f22e245678b0d168a005c5f054f98f72031c3ed87e129f25c74290865b2e3e2efc5ca913f1e3b013424a83cd1e395c7e290969590365a54697571d976a2fbc5f58b8b2e0e145c1f58f492e3729947b354f9ae2e53e4b8cd70912fa2422a7ccefb29f22fdca7294d326e953e629094f917f659e4aa5c7051d5553e640d885329f2552c551964d11d15c5e5f39713ae0e09cab87cbc7176a5c36b838e869dcb3b9497ccbc517665c247434ee59dca3bec9b1852125f14d8e5df8b952dc62f4297cc81b25f140fe81f9362ae07008c08f536397b22ffc5fd8be717ee5c2c29097131a5d40fe77d970f2e064d8cae48dab14ca31e46b0903f2e2a181c290970d135d5c5624a8bb4ae27295c6589246ae2319fc5a393dcae1f3becb81890aa6c72e245f08bd71766181c9b18f66ae1b0d4c5dd5703ae0e5c2473788530c0e1514b818b94ae17214c5fd570990a62f82b83c85317dd48064259200ae0b0f045d6570386a6464c9e453dd8d764f74362524d8dae4932a36c35308724d94242946ca25344a45fe5701909a08cc3c256ff978e2e747648b6eadfb2ed45cd8bb115aa2db2b7dc5ef0b3934e669c8902adf3304c5e88f81172931a65fd8c6916f95bde0ef8b7cadeb0f2c5e8528784aa4a1a791cbed16222d247918be6ade70bdcb78c19700ed32e665c815aac6b16ccb1a4d5d9aba2a72b77cb3d08a55bb63739403107244841758810add7165c57d56e98382072c0a856e787ce08b41ce557f87ce55faa5bc591296d5b967c08c14adc73e0463d93c8ad5718acb5556e18e92538a96ec1bd03264b72b6fc5bf0d895b765da853520e55b6e6fa950d1f915b66309870718ed5b5e7c494e286b71cd436b88ed1546296cb038a9d0c7228b42908cab1eca18dc32088271142182c205840902fe07dc1ad49a98872346c4e99365081220644d456d586a62892b60cb5906de2d12b5fcbe727be2ffab4ec01d003e291aa63d68f17b91ac635894c6ad333eec9685679acf2306ab47cc0b17d654945fb5655977a2edc5d995011c0d57a6209957b298a59e440d936527be2f1aaf0c3f309d119ee3aa85990cf5566665b9146aacf22c47b5c8ab02e23dac706551980e25462aa9c8a9072d54e65f294eb2d8154ae45480f52a812bfe3148afeaa1f2ffcb268bc91a622edaa6fd6c117c952665ff8bb723922f22a37c119008951a6af08fc8a87320f4375893f11fd508615f8e0ca7cb0c741058268a67f073438f52e982e20242900c6e911f5352e6a78d4aa3a71644233519f907a240a8a9c3e708da1b9462d86eb046e5662898d3e5280544b60cd819d072d427e5b68b6f1a622e02829c0b501cd3fa644b91ad10253be648c890509d607a46c1435b9c32443c1ad8c4c9ddb14ec6bd4eb190665afa748c363085938fe18a88969b8f120c4894ad986961cd411183c11ece0f5c5324a89863e10a24fbc34d13e1222e4e683b890ef1b946ee93a111f6360c7218197292e3f22237c84908de2412415cf8910ca41c23f1d423093e139a1ebcd6100b627dc512418f9d625a3a063c18f018e39ac60c8c152466328cb46422b866e2f7a063c18f018e39ac11583d71062026c4158877106220aca10422b8fc639ac063818f04560f5e5e08ebd225908ae41896bb0456316c7888c6d11560f5c544482b98b61abc358882a90ef16442e7888b11f520ae23282bf2b6a22b421643d791f60b1c43b881085673c5c5da40c79cd6530c1eb8e6b181e30540c786fb10621f8c31182b31cfe1afc35d85910b2e2d1c9d088772bba57a46328a8902ce031c03b868905724cfa159c6fb18b608ac5e08c3d0df6316c56c8bf117c61c2c38482d30dd21b1c39a852116c22ca457588310fca239413587b910a2241c42e9131128e255c0428c3512f6257c53e89ab136a0cc46518bd3056627544ec8a5b145a29443b387630c8218dc41580b522fe01849d9821d18ff077c07242b384562f041698be315b22fc42908b2915d61f943dc869b18fe2eb41a684331b8e10244f282b3001a10ccaa984bf03ba056a6e3cd61144a4ba43b34c7f84562f04311869b22f24bd411b8ca328722f4c15382b906a610442048155086e27fc362815b18ca1664056808c84570d0441896bb08ca08aa56cc831013618743728df50d76240c73f88fb1f92164443b87b12bba1194a864ac9976e0d345d1497d8e0a2f622eccc3d17690856051809f0e61063e0c7821523a5161e6bd916f18fd0cde78d8be0842b39ac10a8bc1031e480210ace6b066e18740c783d71212243442884830b0e05c41b296ab2d5a4a2481b94031d6e08540e68ad90d2e5b522c3d0670c3a51a454488351f121664a01929289fb3664547436f814602745a685450aed0d662a29060842b085490292931f110cde3f2818f07ae1ee434d8e6b15d62ca45b08c15181e2f8c60e8bf11b120cdc5d68359146e2424486885120a6120c5f88c1d17c63d94a92881917fa5ab4a3443598a421cd46b08d1b1956581c939938d043a38644a28a0f221e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c94c8b9e9ea3031c3ed8f50ab670f1cad95719a24e48048bc4f51818e1f840638f51116a5c643dc96592c921b1c34797212e453d4606387e1006a3d4465195d8ae532f345dd8ba717d62de4b93c48922c95c965d98b9f2c6e2dc48b28bc4ae47145c5de5721ae3a59cab8fd23b0c6d5c7639a851726e22ed45c28bb323ba2db42908727114224ca7a8c0c7006a2454b8c87b92ce61cd4b8e85170d8e2edca808bb3274215143828e6f1ea15c7628b8bb7176a552c5d95719818e4bd401a56d59a822fda97ac91525ea316ca164daba32636aab59c55d0bed5a762909276acb322d431186bf0d762d1cab255f5864609a2ae2cbc317e6567e5c08bd5175e4d8eade91649e9f1d5c31193dd0ede38cc2f995f49a2f2d1c3b7471b8e9a1c6a3c9cd170f25260624a81f5121909c617882f30735043600d969c806b031c08680351302582a01ac10d006a2ef406387e10a2d00d60868035018e1f843ed960b116a57147a7410d818e04345e182711302459a138c10d018e1f6c6088735178600d43f0851704e253f445a8f4fac92236423e4271818e1f6c01a87e12b8a53f2086c0c70fb609c44c0810d2d661f843ed966f00a6145c38193631e9e59429b1cb8d17922dd49118d571f013d3e24a85451e9e2e1c5b48353204a4e727a7c545092a1cd4b2c96d48e0703e41f886910e050436063827113021f843ed891b021a2f745dd8b9117ee151428b966116f21254b2c410d818e09c44c0810d26c62eca4c0c8b50d165922086c735018e246c25582710c3a1f843ed87b913022b1c59e8bb7170a2c14acf85450e0a21747a78b9b23ba04345b6869124f20f049e48c4f9dce2992086c7050a8a1cd402683d9021a295c54e89991cca318c7fb8c4f050d3d3e2a28b852cc22db49e48f4f20c12606063891b04e21f843dc85172cc235e45c68ad716ea125478e83cd0a3e482c4e289c91ac2346c63c8c6324422602b30c61d211603e434893532cc2500a445c9c3021e0f344458a3eae2326dc58356e394362862b6ad6e316dd4f0e53293c89b0b148478e4cc38a42330c1a489f114ae28a465593c30c79330e2908397072a034c10b8d84918f080c0234271818e1f6c13888c711a6246cb248cc32d672eec725cbcd29a63af2661c7b92d664fe2138ce4b19864fe43dc82712d6757e4b28cbc512fa3af2afcd4ed087212246a08ad7169a2c541ad8be6a9db2f1c5e486d72a9509c60638e4b19864fe42558270a7f32edc5da8bb32af6552a138c27126c725f478b42718e6a1f843dc827126c657e45518ec519a24fe45c683cd29d957e63f087350f72594451b95f8aca31f8439a9221195a1ee46b08d931cca26029b1c7e10e6a1ee45328a6b1ac2346cb6a878d143629446c98e6524725b0402693632c9a1514a7cc70520c14d8e9108cad29f201049b142718e6a1f843dc827115462a9c52d8a0719a2299c5288d931cca5b04b188fed27f22e345f3825118c612548d9844306b509c639a87e10f7209c451b8a652bf357e4b2693f98e0a4fe2afcd221195a1cd44748825130200c40178ad72ca22b4a138c7350fc21ee46b08d931cca09c46bc964c84e348846568271130148e691c8b8c93033fb44c090ad9af22e324c0c7352c6209449e485450a862d346294271a44229ac3c68a512d823fb4497898103c21cac3828b1504e1330e06387db006a1f843dc88b52bf2592446c868f08fa145c5638b3d160a2eccabd8bb1173647745b6964524ba2a8a23ec623116a40cc8568b470d8a1aec0cc8fbb1f1211f41208cc327a9592631197110d0557e606387db006a1f843dc84ab2b8a145c5638b3d170a2ed4582957b173647745d995d1ad4a1cd4b4d852119665acc65589331b1229345328a5b11421cac128890d1ed21c9c0d68e9eab8b188c45a83eb206642b45a386c50d7606647dd8f89048251549ea804901825222856c623116a40cc856876f2aca2bfc9ee86bf2c0616447dd86f9034a40a2a7cd221195a15dc2ba80a30a422c449b1c27123a9392e06387db0fc22b7c58e8bdd16aa2eeca628e4b29a65a3c51b8cd11a36293c7b491d49c972e445dd80c70f72196c7258f87979a5924ac04e4b97222eec5aa8b1d09564504026849506a6094c1e69073138a27244e58d1b13a6349c504897114a2431c14284af293a4e8c18295f8806b031c3f087db0f723bec01a88d3123621fc04d8e4b177a2e4c6058c1317be305c5e7881b087237dc9b28e8117522aa4290893b17da488c6148b7a9c97570401a887f0136031c48d88d30fb63bec3f087b91f0e187432886c71c964be6aea88532c4d392ea15853b08262a8c5338ccf1c9500d606387db0fc21ee497c8035177a2e4c6058c13182e206cb0588b50d16237c1de9363175210fc1118f0d24fa2a8a9b1c3bd07d632bc5e793e316f500d697c80c70f7200d45e18c1b2a8a4d8ca6a95d0a6c722d43458d5b2856237c083853b077a333c53689cd1eb93d267a48a64806b1ee406387db0fc24be4b358efb006a57143dc80c70fb61f8497c966b1df600d4b8c88532c4e214c3dc80c70fb61f8497c966b1df600d4acf88530a2e0fac7a48a6504ce491a01ac8b50d1650ac29d8035177e145c7b98e4ba6c62f8201ac81b10a6333c7258a650a22346c01a9338a5f3031c3ed87b925f2302c6098bed17be305c40d8521265b) (ReplayFast.packedGroup 6 0x8f411a93d4aa9705cc469966f0a2e4be4a86c749105e1dfc3c09563047208bc9ea54fd846a3282a2ad56327f357ec5a18814a79b0fe446e53959a622aa449d9142a303085c8c05303833e07428e4d601178e2dcc1e48be7178e2dcc8e48e5d9aae3972133c6070e6a099a943c5211d0135761a983bf1ab939761a983c91cb9478e7628188a3270f648d751658e6a27144e48a2518f2184430996a71af63e4463b4267a326099a86fc3bf07862dba7c3cbc72c02569a7a9cbbd17da2f3c5d4958516f53d3e31188b5077a305cb27955d2d8632e468d868f07e249e48b54e5ba2ca0fe45c04e4b93e606226aec1891d8a396a4c0c3d501c21bfe37f818888fb0efc8b5417388fa05cc4c0955d1a8259645fc498182e659644c04cdb81fe0e5c1cc94c12de532a617b8076930311f47a9847d1c964b7223ec17303ea11f41fa83f70ae35c8c93c958b26561b5c98142678c0e1cd44d78c6b0a421ef413385710ec621449ca447d82e62604469891b03ea11f460b964f2e462fe4a68834514831e5c90c498191a6336a23ec8d3123605cc0fa8a41114e1afc35d847d130253f223ec155123653f423e954b25ba12546ae8eee88fb2ed45f38ba108fa1c140e991e29483234c66349818dae562cb8b83450b22165c301889b0ffa226223ecbf317ce562c382834524324e0427441f59236234c66483eb114e22d447186bf0d761a540fa84690b2217042dd85891122226c18d886e81ff03040ca80fe83eb554c0a0950d038e13920b9c173123607d446986c7182e5b0c5518a2d2bb222d45f6847d2e46437c34783f911c111f645a86c708fa23841de83f1197111f65e786c70d1e32e41e48b7a83eb4fe445a964927f23eec0b9891b27ce1b1c46b868f03ea2ed45e18bbb17664fd47b28bbf103211f49e68b9a88fb515431188b5206629041b083971162580c68b8f4e83eb4fe4347817312361b1c34d847d2e524f347c38517173e2ebc5618b0116722e7413587bd03ea3af223ec17312364fe434786c7092a11f46089581179a2de4b8e8aa888fb05cc48d93f90d1e32a41b486c70e6a26045778b2d16ca2f545f28b810a421ef41a983c92e3e11f41358ee514b63b143b18cab1cf20b949434ee583be12544f38a4f1b8613042a787311fda30f421a8437060a17f4629447d91ae246c23e95c0930305cc48d8fbb27ce4fe446b84951952188c45a86c71dca09ac4c084391a623a1c5518a9d10a628b431c8d9d18ea102c0aa95f920661b145a385990ede580c022836125ad57e6b848b2516ba0d6e3de835a98eb0d244508c75072d26061b4869b15962d045848bc50f7a2602772c17312363eec9f388d70d1e188c23e8dd120523b940d180ff0a7602fc3b74ca9a7f21a3c0b988d712361b1c5f98b4916222fac5e3970f16e62f5c21c8d311d7a1224743847d03be1ef45518aa90bc21c2c42e826b14b624ec4a684bf13620cc417082dd195156667878662a7f305cc48d966f02e6246c9fc5585869a042a9fcc6c727f1552e5d18ba72a962e7a725d6511c961ef4afc53cda79a2ed45e18bb116da556eb228d7f9afe2b329e6cf87279a2f54ade955aa79b0d34b228aa3145a36748a4810b15f22dc459887bd19663af28a4cbc522922dba4e8ceab17c905ce36388d302e65cb41de972b116a236c34789d119732ef460b8bcf2aba2decb61803723912746363972d2e5622d446d868f0c463eec34d89d1176a2f0c5dd8bb117662db49fa8f65177e2064a2a8cb907de49e40858b9a99732ec47dd83fb1a1a40cc4288241148222441b085c5279927461de89d107de5ca439a8f87092a32e45c08bd522ca2eba65cc49524f25914ac28aa3153a2aa44dd89f30c7224ec30692331fda242c204840b228e566442e924521b632e27c3cbf316e62f1c5d09645006e47c24e8d6dd13a230445cc8be5170237446c249d193a23e1c5c849d1892a1cd46e8972f087234c45518aa914b63b14533893b13a2320cb18967506b55cbe6e88bc5170e36145b756dd97e658045c58b73178e5b746ab9222ae5b237445a972ba7f259ba969d4d517022f541a992d2ae3b24ecad3c3c9239153b639a85212e3d4fe6aec93f906a61254a7694fd98221cd4a7e54edaca2392c39a852129da1ef4b8f84390c0e2b5c5a68b1506b54fe65f38d95178d4b769fc8bba82e71b1c0b983eb07ea0fdc9819722a07f1efc56c417391a605cc1a28d11866a569c37c43358b9a4b720b9c8d311ba22d46888efb02e649e4b91903f1ba6534cac1417391a6237445488a71a224f1c37c85cd0b7e1714362889111360c6c43780952a1a05cc01083349a23234c688834507ea4f74ad3c1a5033e13aa9eecf890df24b762e2889a9a231b1c688972325ba3ea4981c51717763744b8e52dd9a22234c02992dd07ee569a96ecfbb11c6237434a88a5114e4c0c37c96d7296a16fc43286c527ba4b74a47cfc102914c0e0f481a50346139427581492a0e0cf49814d1191a60fac68888e2a78f11ac0d195529a23234c66488b5115222941f58fbb0d2a523c03988330b7e52dc9ea881510a200849e395cd0862344461e8bbc9a2317646888dd317ba576e3e28b909a2334441398bb717fe2b5c5a68b1517ee0d6c5ec4ecfa9aa576a469c0c7006a3d4430e8ecf0dca234c3298df50ca2065404d883d2cb95c865d48ba1174e)) (q (ReplayFast.packedGroup 6 0x450c5ba51bf83be46fa591c819112527d65918bc1182a2ff45f8869b2b724c1c2558ca313e94c1e5919306aa1b1f84ac24fd3821e2dc27a8cbcd1c022de2591cb230df656e47a88bbd1fa65974aeb4fd39ea22fe45f68bbd113a1becb238c1722e23bbc5518bdf145a334455b85610cc53d461b487350e7a543439a8f5119461bec1b48fd30fb63f5c28b4fd398225314a63843f1fa53f5e48d83f5068a3f2c38f81cf1fad3d4639e873506d23d44a86cbbb177e1f6ca864f518df635e47a8565d9bb639b477d565191323e0e7c18892ab732c8c37d8ae92a025954adc8a36abb3006c00f95d8ac7718cc1bc561f8036007c00e8a80abdb0fe47cd55d9803a2a42ae0c433069a38045838b68a79b0bcc44b41f58fb607d29d0c9150fc24f3295dc023004a0d9a7a8cebd1791151e30885471c792c8e0b98bf1178230545fe8f510d364aec39a873d1832576425595c113eb2ca45b08aeb183a1b5c21f87410e7e1cd430388ed15462a745538a2d19a218e45288ab72bbe46546268927124625fc4fa8979274216b42a685270cce17ec8e68b232a094aee0b98bf117824aecaec55df81c61b6431d52bb97fa181c95d8ca3183957660b99306ab833d3c60751078f7e441a4c0c4491301250e42c8942a8230084a0848f991f240829f0c46b27c151f61f6947ca8771824a1d532180ca4c828ead09923a9013e1ea804e88ab0f0c22a4725813e1c92993d099264d0f8e45683e28b5f36742d74f2395a63c8a766c1711d9944e61ea91388a9b01042a65411a82205e2034c3d900d127763df89dca87f2b1cb7753a381424e8a821c49f208519f61ae867c91f323e4a1f53f780ea4fda9f5c25327d54f8603893e0875f1b641d74ad18f8a2b42941c35d25053fe61b48ff8ab3f1d24b7652c7893e4b1a128c7bf04a13a8603a8ea0ab33193cb2e5203839e480aab2c8b52ac952160129484a8fb186ca3e53d9804a4f62934c6c924d103261a680c8905701c441547a591561e92a7fc84929fd55761a695eca6430bec990549f914a527aa0ac65b28294f5e30e93d6a0a31d5c828554b8956552a237c91908dd555e3a69700aa77169caef551f86d254eaa64c5f12a3d51161af9444a77b025c9de53018b4e4c029a5c64f269536d63a38db4a8ab106cb0f4f59837a3d629d4c35d27514c36280930c80cb0bec03252bb869a1b5c95d8eeea743181c70887290e621c1c0f05201813e0284261517d906e45f2392c1d90e4a5662684c4911a11215642a82570f29461e19884bea24f210447d5013905e5b827a9c0b12c313d3e3a488370efe51543c04f2b9df6289272dc69511c1329628687588ceb0fdc34a417382e6234c48a86751aba4e820fac915224e21040fa88fb0e96316c17b82f31ede52ec44d467582e6245446986751aba328c48a88fb194a23fc6c18847114e18a40cb88dd0d82142c1fc96fb012e178c17a4d5d8dd21bac62d8d8311fa31ee1798acc8ceb05cc65192f5122a234c33a88b50c46237465283fb0dd21bac62d83411b062b368c3889a8ceb05cc97a92791946234c33a849525ea245463d8acd0a2d31ee48a8ca5114e1a5446d4acd8dd6316c6c183411996224a33acbb72a022ec45b687051e5507d690088411a9105ce56681f502e60fdc1fa83eb077a234c28ed72324f2543428e8b9918362f943e2955718f63d9a28ed72324f24dc428b8b3d176a2c14abd8b6d177e2ecc7378b8501c21cf412987c500d23b1c5328cdd1a361a843208ff70a3a335a01bcd31006e475a0fac8d302e619d456681f52aa653241f8959f1e9d19d6566817311a6543433a88d71ab919d646981732a1a07d445a869b11b61a3cae28f530cea5c3a6aecd5d17862fcc5ea8baf2a1256f472d4d5d959a07d431188b50d06041c34d8d5d07f24dc428b957b1db22ec26aec675176a2b4c5a48b11178e2e84b8a8d5c959b07d445a88d311ba246c5664cb9a5f208ec15282a1067209a2566cacd02e6234caa98cb92b813f667c08b989973234c0b98acd2aa65324469817303ea3e943478051159a554c80986d72bb22f3caae8b7b19725b0c21c81df07be2aa45c9893b1fb15766469817303ea3e943478acd2aa6567e02895a721ca5be46ab963aa0272ed45f6970d178d3f6625f823b1fb12b360fa88b511a6237448d81f502e6234c7d2868f0d365764a8686752b3e2f0a33acf530dae59145518aa5153a2a9c5548a2d14ea294449d8d9d0a9e58bc809870b0e7a214c33a965117622b345b6565192163a1c4fb849716822c243058c35142245fcb24c2af1c5d584e80282a2abb305cc4698bb517da2f1ca86970ca78f2ed45f68be716e65c545eb8b8b0a6a043c2a293891116272444e9612a68730f45db4ea99d5231d2731c6131cc54be611a934283eb234c0b992f92bb20fac66481f5114a4f1c6c786f92c1717243bf55e39c4e2df292dd25b16d157660b988d32a1a582caf188d302e64be448d95d907ee237445288a72c020d1428b56019a221aec35f95631b9a1dfc8678d8f11324034afcc32710dd576628b891b1a560d141fa88a5114e344435d86bf1b9a3e7472f84eb0efe065c6c7550daa1a47d2ad3c23b07de4d0cac5c2a505420cec13451f58e9220bc3bf87812ac647d2ac2c3f911c5552e86f83c916d54be6aec88d302e6552c97c95538e9220bc3bf87812ac6) (ReplayFast.packedGroup 6 0x9c315850b022e0e44ac64ca58a56561cb3d413b827627464e887051c4e5a0a50ed71317d927465e78985a9a23662467cdb117a91076165841d2a461b0c65288b08bbf0e4c216413b917627d4392813b02870d743ab82c72a2252cc431801d02de10b4758934482771c9445d89f506ba233c452945b0bfe40dc45d89f50e4a0d740a192f5119e229409d945b0bbe502c2ff86fb02e2129c00d8eb7251210a42f386c700ca0d1c2188897112a4b7446a89d11626034c6a38e768bbf17fc37d817111560d740d48117200e073c8f48431268a3d8406985a31e761b1c96e85df0c0e36e473b8545145236dcb0d45ff82e222ac7b58c5d0d8904ee46788ab114a1c9445d89f506ba2614a2d8171027640dc16286c50b2252c209dc8bb13ea1c941ae814325ea233c452945b02e20fbc3f088e1115617fc2538eb72d5610a436386fb25ba2874ac5813b00a128764558733072603440838607225628dc75489d1982e274460845ff917627d4392835d119e2294a2d817107de1f8447088ab022e1a522efc607261636e473b80410bbe28a466e8db7149a4264b0d885d129a28742ff8e88919f1c9497a8143117627d41ae951120ae52dc011862b02e2538c78088b1012a045cac680ef29b2232c96888cf28423c0c1a393dd240553661ae951129c602543158171022e563407780d3268e0e5403a8591086252d4ad18f3a9b73181c6dc5057917627d4392951106ba4bd41f78985296e18ac0b894e3012a045c285958d29b24d1c06981a1086220cc2c894b520ae568e42886c725ba4c2e73b8a2d15464c2aa71c171094e006c75b842900ca538a285c1710c560d7404a81172b1a0e4c70690070a1556360b8862b01a24114766411781d6045c06854b7917627d4392951106ba516c9e588a7296d544643282c5296552de2cc8725117627d41ae94b7012a42741479007268a17242af8afea61723b49858bd4a96f007c25396d700e659ea9e5c08f01224f2aa2dcd332cd2023c9e5c08d2db94b460b8835d268a0e3c2c880d1208a1b12780d61104820bdc7064e5ba96e01da62ec5912689142e0b8862b06ba264cb5586c5082a16449e5413b81d604ec0684143917627d4392850b06ba56343ed81431cb63174455874b0e9a3c040b892d12512211411e8fbb08be480ca2d8eb69e031d343a58a53151a2a3c3828a910c0e1b5c78052d186ba4b440b890450cfa0e3c0684c5d86ba470c62e8025046a3164039950b08c205a4a588f030582129c04a859d2a2131768e18c5d1e1d470e038823d18b13c3e9a2807702d219f272dc1430e4a56343ed88bb13ea4be47878c5d114a396a787c35d268a4d1c1cb823d01fe19f262ec8432385050e96e88bb13ea1c948a888430fb60fc497c958d06ba470c39988a511c2050c78787051b622f445c38bc510a61f149ba41438fb608ecad3814318b9470e3bf85bd2385563645d89f50e4a142c1ae87490fb6404cb86882f25c21e0411a823d2b1a59ec9a280772b0e129c803808d0c5603bc766558d8b22470e29585c91e7636c4547515187e2212a69dc7df07de4fba425c35d268a4d1c1cb823d01ea01da285c35d2e32118c8a8850b11e61ba43758c5b2b4657349a3862b02e2383446a8d3b056e56343c3450b88c64f1402e884b109a05a4a588d3b25060b0425381cf012a142a8a8c749106e568c3c7c78501361e02392c78f17922fe43928d0d10a25c2c3ed91c28f1f1e3c787cdb1179d1e3e45d89f50e4a09cc0fa92dd1b622f545ce8b4115962144303875b0e0a2174429915117a21d2441790132e1a4b8440788111b762ccc2888a3703525a9c55b8663015a28a43c78f0f069e27c28e1d0092e1a20bc8e1570fa5120b2a6aecd5d26614c2ea6a930aae1b1f6c6e7570197160f4c29a8e7aadf31b640edc1db0e555bce516896d1376013a55ec8fb157a23f2b77c599051d5bb62cc88168e4b22ec4fa87252dc3245499886e90dd6119c6c188fcacd3165c4318d33193e024293ac365200e4a2483580d0a0ab36645e447258e4a392e5d18c459b622e72392c7251822305c39a90548e4b570c3928ad7169a2c54b268bf917922fdc70287351546296c5168bd90a421ef47b28e650ece209c62249258696123c1df8e4b1fde0ed44858d4f01724222392d5c30e4a2f34a6994c51c0a2a8c66894c68e4b181c3928bcf2c9e38145518a9d145a49d425b8ab7232a3504290849112494dfe4868909090621448334e4b8696123c1df8e4a8e4b1b5c3928b0916821e2e1398d410e0a3aac30391690e6a0d2c7cf89f313e21e2c24d8a4f14ae59a2392c7050dae181c7028aa3154e28b4668927514a236748ca8d090e521c943954d338eaa4dfa50fc5972d725b5a492c7050dae181c7028aa3154e28b46688a5121022adc699913d2132249450f505597fe305c5f98bd515de2cb45b294d5091e0efc1a59054adbb2ccc6d89450ad87024c0b786bf0d8a16fc62b8fbb0df210b40d18ecd2d4e167401282caad4f1664163808cab872f9c96ecdb1178d27d64fa95c29b771b5c66e8d1b1b762ada6e7c7491b9d27d64fa95d702e61becafb92dd2d4d554e5ff95c91a814b7697a96c3176e4b743ed8e272aa62efab61cae902e55a9e0b98b9b0a2e1f847eb565d8fb6554ab23cea9146d575e96c8172ab7358145bc4ea999ba346c7548a24a60f))) (q (q (ReplayFast.packedGroup 6 0x7d43f08d5d022e415c7b5843a93030d2c224848f077e45ac68d805b144a58ec476443b9302546c13581170cb610ec36396791902596221dc43b1c71140e28193df1e962f3282bc7e11aba045c7b589810fc2357408b8f6b20ae2b4c5a48b11178e2fac5b98bd717e62e847918735091e1ef40c48d4f1216497452d885d044a39944f65057822e1f847b58d5d04d6196c82b86fb281e1b5c21d50578fca045c32d96590d8e10ec82b4cb39a8e4ea4ab38a78887710ec5658b0916822f145e68b9d1fde1ef46ff91491966209c516890d1b1254d490e4d4786c647b2492c2452b1510ee8538735124a10ec3de8dff2d36209c6bf8b3916022b0c6a34d7f9afe3812492cb6b15762cc457c8e0521662492853cb7902162e9a82bcaef17022ebc6088bd517ca2d94070834b0e6a14840ef848f0f7a3d544949139145e17f4222844718d644143b14d5d922a3572820cc310ed13d2e4748e050a06206c5d3443b8dae2c345a28acf173e2f74b79843a9c572dc45be93f516f107d608b87e11ed607d402895a71c5626065718b2116b22fb45e78fb116f62ea44c08c169c57045c3f08f6b00a2569c10c478b8c461e2a10cc11714d208623c5c67f0d062d1c3c54a69916a188c3a4970d105e558c9708a690d8a1b0ca7a8de893030d2c4c04219990a1bec0fa8219145a3d2c5e38b6f173a03845e8873d10a62f145a08acb190a1c2c53381172cb238ac3638aa714a2153c70894070c821e542b1879c9e97123cac4890b24664d5caa28b7d02170d2c085421983ea2a8c10c86fb1c5707d408b88b50c4659643638fbb18ae410424196ab1e9638ac45886891a2e0d8c02486c509fe05a46c7877ea083242c91985032a8908665518a4f1e36086280bc3f123513f5e1da8f5d2bdd3ebe6e18b6a9ed70fe48d44f23978e0f245b94f0f8fbe569a767c1170c465a64b2c4eb798362ebc60b95b3173138ae59f89c1023e22c404981cb1f5d37b6362926d0d7d376ea8a86889a232f3c5ce8b8715b22f4266ac3bf078e2e0a652c3bf1c55326e11c8786957b0384727478b967e1b1229cc8b519a9142e2e58538845750e455e413ba0822e1a08bc22b17f22f9c08b88bb13ea142c5fb8ca317fe326c5d1813b203e050c3c58f01004e584412088351895326e115811719462ffc5fc850b17ee2f9c64d813b82762fea64dc22b022e328c5ff8bf90a162fdc39a8be7162a12ac45d89f506961e2c5c682230f7e5a941e0825307ae266c532827f275609447f7885b27451e2e651891b068a1f841fa8fd71a2231b473f80270eae37b445388dc8a1708ac08b88bb13ea376c3c5901f08ae0fac11a823d0fb6246c04492c7114a142c33e8f0f02e2210c013852b0efd142e11e823520265c344179451194a142c046478b8456045c6ed8bff17ce2fe42558ba31d6e415c5c6878b0f8a2f62591d12511d9290691d8e108f172fe45c6825307822fec39e970b06962c545a692471e362994536870b0e12346c51289a3139a39647fb83b31042208c66b849b274609fa31ad2b509c908ae31a8117117627d41ae845712364b1c80f822b14821e2c80b961094830d7422b901f193658443c5cd43084d18d61158117194618d477d878b17da2ea46058c13182e206c1a5924c8f1718d408b8ca3045622ec4fa84052e262c8c3c58a408c6b08ac08b8ca30fca3b3c31a4ded9946246c1a287e107ea3f5c6888a1f132601d441a90a694831b5c48d8ded0e0a0d143f08a408c6b2c845ac8bed1752302c60b964f0c0e0d2c59789c5146e293431a854f04e63fbc6a083a522453b3e1158117194622ec4fa8ecf129e2e845f58bf317160d2c38283c10f7e1cd45888b4915a62f5c2a385451b1245949e48f2314ca299c24e8d611ed2318c88382729d9f08ac08b8ca3117627d42028b23193637b43c5c7050dae3aac36b8b0d173e2d143c54ded95be2c745aa8ba717220d2c38283c122d209cc7c8885d12a2531cac18a3f139a4a9264dcca312360d143f083f51fae237468888a71152264c03a883508b258fc449848310a2326a591c60712363044a6a873517ca3b3c29087bd146e535c9ba8d61068a1f844288b230ec511561a586071d2e28dc51f805b12e61152115c117117627d4115901f08ae08d411e87db0112246c45292c71ed619f47878171108637b43bf88910a5602444374f6b8fb65c344178ca529761e5c4484a1d8b2e54cc361422b822e376c75b8a1d0c0e3dac36b822b15c62c845ac8ba918260d2c1398f9110ae21644a18951154628b44f9912f232a48c2115cf6b12361f6c11588a511ba19d446d422b8c0e36ec51b87051c0e08aa82bc11712361f6c6ed834507ea34ac7eb88a5114e58027b5c607182e2ebc60d834b0e7a286450d8ece9d6f1f6c3a49013105e47d448d87db068a3ac6867889a8e4b21449a7413b90363ada08bc13b2ce204ec5e48bf917ce2c545a68ad70e4a4bd45ff811717ee1cd47588b8d0f7e5a4c68683c72d363d8642d885d13db123c7f78d99186a58e46288aa903ba11344f64eb197f22fdc5f38b15169a2b5c1358eb11d6f3d945ec44f7945a27cc31b835706aa13da758c825104e351e247890b1a9e3fbc6cc885d2c7230d40428aa918a226d449d81dd089a461a08bc13b117627d439292f506ba1d243ed90132e1a20bc0a1951123861e04a28816f194a) (ReplayFast.packedGroup 6 0xcdeafb966b1c560cdc9fa8521177e3c745ca451d822e005c48d8fa9116a359465182650fb6022446e83bd0a39107600b8e6d022e09940b987170e2a22d4311841d123635947d4857107d640cc6648f730f7219bc2ef85f3115a0d84047859915fe57ec2e58cb48be734cc2f98b128bbf177caec45f390ca0cf404780ef1f1241747f4831f09d1177e9e8961f23964c6c59b8d850219164e5f98c1717862e646088be51b0a2e0220ec265002e045c45a8d652cba1f6c8fa43e3864a205a132c117002e3d844ee83e30df6246c7d487170c4622d42c9818f023e1c542ef82652d2253d424f833d1b8a0ca4b28841d25b61f8c2e68f5e883b127c45a8623083a106421284e30d8623645a38684883b0adc31188b5031e22c420e87b511b2410a2efc363003a22c424f833d0582083cae74593822e005c7b089dd07c61bec48d8fa90e2e1c5445a86230eb21f6c04488dd11b619cc082969129ea1d2c24f833d21a6433c44c852b06421f8c7ce88f6820b0d940b8801b01a208ac0d081048ab72b9c5928b5d18a5142656f8b1d16aa314a1f1c01712363e9c08b96591f761b1c4ee8f61080a12ac45a86231f5229a40c78509004a0d8c45882090426407c2ef83e30906128424f811f25f6345c34485e50d8a32340b486f90b9a22443dc95890ab6302c5c98ba917be32cc5bd455ba4662b9c5928b5d181a2eac5ca91e917c10f8e20285df1236109c217843128460194ab285c50a76156c2f988910f72164c5f68bef2e0e14d45f5881b07c5164e2c98c0b18264a1c5ef45939df644945518a670f32333c1298b948a13246c7d488b50c46294c28488b114f2128424f859294f3188c45a8a5312363b3c96d811f1a2e1a24362855128aa3272534c11712363ea4b2c88b50c461f6c46e8f350996128424f833525f61be46e696b894a70124022868893bb3e9c7b08017022e188c534891b1afe07d46f989dc949322d47d5868f14f1277645a8d471f522a445218a81148e29245298a7904a60f34290804d203e085c4ee4df38e2e1c54b56849f003529e65488a431502291c5298cb314f135fe08b88b50c4637cc6a38d7e9be7188c6f94d7f822e35fc2c8883322465aec0244a6994d2045a6bfc1170c4635fcb2c4fa79946005a7b0c1171a0e005a6b2c3f51ac93d2e24f82c508553cd608b8623116a1d647dd96ab1d9e047c68b86890d8a01240b4850909fe1be42e6877e9d9f0254049816f011a0a3c16585bf11ed37ceb5681710942127c4ff92fa9aff1be40b486c51a2e16640224d01922e23e43d34c5d8dae3b2c84f4a8997863f645ea4017802e575a4f0cc1718221cd485949418fc23daa2ffc62306ba22c46a3804902e217fc38b93ed003603441c7822a8a071b5c28147598e9a2502115ca890859086660b8baf17aa27845cc41f58eaa1664a7a88651e6904ee2188d00802f5b8410c8017022e07d409d8623116a0d74458822b2d02045c31188b5031e0d7445896e12cb21e2c7dd85090eb208241098df32962235c46c85cd0b8a270644d889106360d1a284c50d0a12448a115d6810e9a1d2c08b8ecf00921e9210cc1170276188c45a835d2dc229a46a38d3320ae1bec38a87170432480c6cc8bcf178a2f345478b331eca502c16288191c1a31744094219a3d62a348268851058a38349a288330b22204a00bc11703ea04ec31188b506ba22c439996e10d1e0fc447087b90fb6086471c96651f6608ac5e78acb16122d045c3801717a108ae7d9822b0a422704b4a8c1293833ecc1158f652d36206c4138ae7164a2d745ca8d0d078e3d82115cbdf2e12343210cc35d0c46351c6999057162603ac7d5413badc207d409d89c1045608645f68f4b178d08660fa8d7f179e429c3ed82189aff123c6bf8dd1a6ae242a6bfc6d71afe2dec5b88b691d6e2df24e0c13b03ea045c45a86230d1e37444e08bed1e972fbc5c58bd717423ade3e295b29ba32f3c5e28b8717a22e74429873d06961f141e082531d8e47e453686fb139a3e9c34149c182765a040fa96e10276045c11586d70d1e014c45a86232cb219fc3418fbb0a762d1c083811902361b140b48fc103da01dc0a985cd0b920ef44e08efb1e96260454e8ba917064fac5cf49c18fb627043bf422b982e2f545cc8be50f8a3ada09dc1f5022e29a41159165246204ec5f68ad316922c445e38beb16e62f5c5d093131e463744247925d031104ee08b8a69045648c445a8623214e47b437d965918ae04ea853cbc516de2e1c5e68b9d19670d2c393413ba04a429c09d8ba9173e32cc7b288192d7504ee1a5810b089204ec5bd918f16e148c65f98b8126562ebc6088b9917ca22848c951658456045c5348623116a351c0fa84050bbe459437d91ed240736645e351ed8dae36645e78acb16122d045e28b87179a2e746e891e9844657428b2c1170d1e22d431196590cfe1a0c7dd8b470232046ca4a80450d8a1d540b494b48bbf2fcc6088be50a42535a115c915045510ee40d8baa83eb1f840fa8117116a188c21d835d19b20fbc7b588b10bbe063c6f9822d0eb2143428496812245449647688eb2cf2206ca6251238c46559436245df80a2188c1ae90331a66562c82b86fb0e2a1c5c3398d9906ba2a3c599817101a20b142ef50b38f7a32aa82bc35d1a66188c81988b10bfe59a4047808d25f5357619d82a28877)) (q (ReplayFast.packedGroup 6 0x22c29aacbe31832303c60e8b9727da1cdc6c587cb26aa2a8aa05c365214d3d0e0f38f42a7eb180c44a53ed9832303c40d8c1ca7bb1f1c3e48b88a7a74e0c1bd53ab84be51d29aaca5b0eca53cc1118baca6570d74696845f05d610b2994c50520554c2e3a88558a5f707b49aa52e98e6e37da96ec3d316d147ee30e91faa5b7525c67d451d88921472968c69104c94b1e0f98c4283db07b40cd819f0ca5313e39a834b2792088c6274367804600941b3902ca56b03b432a51318d2218749a980f907e244c434883f11852026c4704b0b96161952330caa31a36334433090609cbb39748a151f5a4f22a8c55489bb127647d48a352b38d220fea952d205102648143b98816a50f0fbcb694d57876a355ca32527598e22284799526d979e2dbc5e48bc518e22e1a92ed657177947d6224837698e3151412983cd021e31c49e451c786c23252436c86d2651463e2ac8f9c98af3284869823f00ea14c2524cf610a0a3e72339d44b16251626436881689fb16245d34173a25a07b2082c117011605cc3a887530e9e04140b781cf23d1041608b87d502e622ac04588b309fa246c6b28cc911ba236c1fb8a490d2a1c54339810494931d1c3a987511156292481844fdadc2045c3ea81730e9e1d4c3a888ad1156022c37d88b309fa05c48f6809710d240dc1158c57238e1bd455a918ea38f19e433780d1071e238262bcc4918ae471a27ec7530ea213f28f6c4a72245463e18e8d9082e7045c130817301161c5c8c751e9812602341b29122a31f246c3ea88b3133e19d633a88dc82e7045c459808b0faa47ac38f91650c4605ca8b2cdeb003905ce13081170faa246c459808b23d63e7438f866f141605cc2aa828f199245948f68a489ea358442164af584c653a2130c08b0df6045c45987d523d62bd41b18deb003a073c6e2826095eb045c459808b0faa47acb7086fb15ea41748f488611bc6133c3d7853b296a09240b48f510e2e463c8538599213a203c363881923ea570a901c48f17a947d68fa8d1b11d2503a8fac9c51b3247d49da8bc89ea30a3c7a89404a3d3045c45987d515ea4174b70808b23d2024c0b7918f214e480c282909d1f76315c16592aca407045c04588b30faa1bec71b51f5975e2cec5ea51e991661f548f5828f23d2429c00d91ed996a36428f4c8b30faa47ac01191e8a3d717c42fa87aca3d31c7ca338f9ca31f07340e79274a2cb1c7ca298f9ca2475c3c2174f5190da0b1440b8d910b32012278ac31b062e1eba65ac31d06421eba616cbf7185a2de22c4cbeb1fb23d42267c2bf106a2042263c5590f59022e08b88b30faa5b8404588ab0ea61d3c023817118da131c3628fbb012e162489140479156294c02344c782e23c54636408b822e1f5404588b3231e008401283631bd632d404a886720364b043d6825d0406082ca238053094e049480f891b1132133c26584c711c610b4a478694996b045c45987d5231e0d8c01296e10116120c14784a1196a188c2ac87d511664592624c0731891463e08b87d511662bd48c788671ec21eb4362855325d1463eb70808b022e22cc3ea828f094205bc2418cb50d8a0d94046850522cb332c3d651238df20b2c0d28e0ca1670aec2165085812e401604a84a69e2b5b7c78a4cb5822e4174b614af58c5218ac853428f9f3a2ad464687ae8117045c45987d52dc25aac045862314a6406c7f48af5051d022eb7096ab022e1f5445980470116025c43392c10f5a154c2f2809106c6419c12e820b1f7a10bc0b48cb51236226426a88dc996b10c429d87d5196a3e3c40c8d8f192a18147e09125154628b46688fa72b861b5c9da90849f83233c5ff40478ea21d4c023802700923b3e3828dc50de9022eb7096ab022e1f54459808b12362bd41b18deb003a05bc21488dd07ee135c9e94af592365b84b5581170faa22cc57a90a70c523f047dd8ecf003e0cf443496508117045c3ea88b3051e00941b18deb003a05bc217820b01150a3eb7096ab022e1f544598af5214e18a47e090050a0a0a3c362886902d21ebc37c83170b9a171444a50a7808e01243d94fc18d761afc0b78f9d165714140244af5ad5610747e088611f122bd459581692a462aba802d6e11f76045c3ea88b30f661eb40238869200a18a4165816f20ba315c2154c398aa630e282ec35d1929415e5f78bfb276a306a3d3c9170f4d3fa61b194ce94a71d443a98a529fb30d2c5d34fc1ad5610748b0801f003a01245b1d46316c509863d78261041659fca024fa797d62fdca6990f69f3b1ecc80287ac9ec317bc2f587ac9ebf15147cf4f35ae122f7a736c73d0fed38ae2c685ce9ba708ac7068363011d36461b28d909aff374c6bf8bdc9be70a9c1944dcd97ee2f74605960f172132fe65f8c0c9aff576c6054d17915222941628f94996b0d1c17482f3084d327617c82449503043c5b74a79804a434a534c82f0e924b82160cc6d05820adcab9808e93bb576400f801b003a5144b0f8b3723962a1c30385450f8a4aca3dac19b09d517ce02882a48b2715c43bf85c100ed0ec61a583b08ae31e0c17c877e8a3b0d2c1df8b22883b0cdc0b796ab08f6023219bc093012a5bba132c3f9203905ce48d83f523460d143f0868f2ca20144b094117883a045c13281730df6005c45a891b194635947d4851d0ae233243dc859321860cdcb278f1b2cf1) (q (ReplayFast.packedGroup 6 0x379417a88511ee95d965ba8ecb17915d8e06588b30faa3a3c46d8a9513721a52bb0cd0d1795222ebb08be9171e2f2c5bb9737091e222abb0c70d0c1e198c51b8a230d4a36645ea86d1178d5d6e5c08b9917e656f4303888aa81f3b1466890c116da2edca8089c281971d1c3ea88b3214e0d8469d975b01962a6ca2385591bca098c9604de59e2a379254dc747256e595a065d75b0e8e1f5445990a706c234ec8e180cb1b1e01dc3bf85c3281e219c434976081971f543a388b3214e38d403980cb2cae21cc0b9c5310efd033e5c08b9917aa2a6c5e140cb922a1f543a388b3214e38d41b088b10c561bc4bad9075019e032c0628d3b19925d8c0b981ef034e118481e417387e205cca4a5763aeb602542ac57618ab2098c3d9575d812e0d1aad1c8b32cae219cad1575b8faa1d1c45990a70c4e471abacc09304c55d5e4f18134ad5b3df44399280ac2b55d432a540f8f5e225478a8262a35b1f8466c4d97a4a2365c04a93da938f0d2c4e340c9819258546f3506ba51241ac21451379546291478b8acb16821b3430786a50d463f5e47488ed0b5639160c094089a1749e481e86fb1ab6041c72296450d8e3db40698fd72eae342cbac4e45a26e2a8a0facb81175e2f545e18fd723e102fe345861b116a02fc32986550b9214cc01184ff1c8a047c07ec1cd0cfd02fe345861b03ea1beca158d5b017e51ac07e84ff00e614ca0fac68b116a23841fa974b281e07d44dd8aa3137e29444db883f00b6457434588b511c20fd41de861b2eb63664b4f849b2cee49cc5848acb178a0d2c955975d264e23b20fad74b0d1622d447083bd07ea034c81e915d2eb636645a08b0915962f545b78bcd069647441bd83791fd60b8cbae9761149e293468d88e9121a2424b4488250ebe120c428894513e607d46628bca83eb186c6a389ff235a5ab40fa9046aec31a2c45a88e107ea2f14ba58bd515962c2439581d72ebf243424d9326aebb186c36386cd26722f2c90286c2aeb736645ce5759a4f2451c1bc8449087e2ec27ebc9e71d8a40f48858fd6aea35d449ed51379d8a5d5a4e3c433226e271ababd2791fad5d5611584a6ae9b1a2cba69748aea71b1c99c50b386c642caba6d74d24a157c6af88076a4a31a2c30d88b524a2356aba6c68b0c365d34ba8c095039a5d3e6cb942aae9b4f6c08f865300461bb4299574b8fc2245487a57498c3622d432a946b017e008cb16cd5b2c5a1a1295ac6910c424ad2ba3c20321615d1629f8543186d04ae1a58a5714c220fc4d1827526c20a0c095837a83b71b3c0ed57439fbe30243648bf2ae832c0c3a18828ae7f49bc1a788290e8a289237fc4490dfd5cf645987d911b951b65db946d17913fce5db8b9b1fe62db2b9dcf610b390f8e5a583e2ae7322b4457850eae6f18243038bf48673097c19c82a2ae6b11a4a3d8076ae67008c0925731839612a2243c32d090e483ab97c21727f21ccc3b3572d87d6418aa00c0fb07e21a44a008152ae570d1c18a8319084d0c6e75880970636433c4484eb18bd23ac2b91c46d122e23f2b8ec119289a519c9334e539166394ab8cc35d072e4d1c07d82f900ed468645791a09c3f11242478e050312387c5544e8b87aa123c8f18e8a8627183c1895717978203245d657138e9220e43c2823d046a4f54b87c5bf00ed5c263a39010ade7092437a56efabb62fc2b70d0df07655b7e1e48b7e9ef720d47bd8892adbb08f43c056c382b65862b5dc7d325015ae61538e6cad332db41d88b9aad2b08e462c56818f822f12543c01f003600745434d05944a34141d9548b8e8e522ab3fc737179957860f395e0acf31f6474755d9978e2f445d88bcd0e6e5762ae6d50b2b9959ae2828558acd3286c333565d82de37b2b2cc8451129595e3a387cf0f59593e1058262ac7f2f1c5d091ef16e558ee1298284ac2f080c1345191928a386449391910222498ab09c7531625583e17582caac0308ec1f683949563010401e8ab1162946464a68c4d02224642aeec75304ba4b02aedcbe30a42303aaeccbd506a649345e44dd78872375a9d2c7472749575e11b839aa5fb316411c8076875b0eb43cc47078e0e4bf2ae8c2090489573e21a8c50ab4f1cdc71e51db8c5214148ed55a38fa21d1c7ce558d8e9e1f64436447f89c613a4a11846905f6067423f55898dae5912ac3c7bb17be559e3e38c0aaa6b2ed48e4d1c917e537ce1958df2aa4703c432b54f5a9ea1b12a8dd61729ed30b66168ba69843547c6108bacaa230f141e88b6aa9eb17ac2828deca67708d499d4d918e6e364479d836502e20a9c2bd84290ff210c453a8aa5126116ce1ae86b08b5b16cc2d68728a9e7306c39b8c10985b14dc61654e98ea21d4c04754e3899e47026becbe517fe35f4608528f9cfe1aec35f859102c63e24aee51ad8c3a1b14a7b91ad106a0d0444a5121847a44822a4c549251d53663a48570a3fb18748fe45478e7e151a6edd2050a66204c2e18ddaa96f433c44a4ddb862a22522b4c53b0ad2376aa59c341046e0a9274ac5f91d2952c6028829ea92b014c0a4548f8e9a08cc3c047bb8f761f045ee546380ba01dc48182f70f01516e07c839ca8ab0d0415282f91129512e6098bfb17c2583c5ca543982da37b2359d4210d660232a10c7510ea602323bbc77701354c2e98586f498731d4461c801ea8171d1c29687592816) (ReplayFast.packedGroup 6 0x1b1c79c82710d9a0e04321477397f6206ca3646438faa22cc66483890c3a194c328864301e61c842268fab2ada5662390c7511f0d190e30e84ef86be533a1c7cdb117950e063638f3904e21f54459832d952a4c247b6861b01e6533c82342718faa22cc66486c71e723c94045868b04e20e0454d86cd1dd61a2c1968bc917961c1430e903d071b0d7464a94cf0ea22a3a196c6910f12409436d868b091e36c45fb8b4d162a2b5c5c691b517b21f2c48687210e120e344f38aa3065e483c1969638871b01340ef896d1d8a281c09994130aee4474880810909de28021c0cf390d161f5445986c71e4a022c1c080250ea2187c95e84ff0cae0e2c4584389a0ea35da1c0c6c7070222ac3a78753048201d4299865701e62a3481896d125dd0e068588ed104060bc417c8f8f257909c679c868b01161f54459827111ae0e041c9838705ee2c4cb098ed1004a42c21c0cf39011609c446b8b170d161f544598cc907021d443a993ca87031f5445986c71e7209c446b808b162e0e041c4864311610e061cc9489115e0d7c32b92bd09fe429a138c43101161f544598cc911ba0e3c1c0838d146a09c49888773004a3e1e27f92bc84e33e1c03a8271159928d63ea88b31e7233243638f250cae3f2430291ff0d161a4451a86cd1aef032c4864a3597022f545ff8d7714693e1e4e085c3159a4da478a83469e731b1c0678f25922a50b2791c579178d337e61e8bb894ab47240678e53077a022c7a892f50faa405c4598cc919be2dbc5e68b87178e2f2c5d88bc50c120d4c2908a552e3e378c772c73717a1337e4d485790ad357bc79b8b1915b630045a88bb9171e2f6c1a98ee50f9614845168ec5140e18dc8399413235644748bf824f2371033e3ea91c911663324067829b2e86022c3ea9017116633242b48b4116122b2c5b78bcd170e2f1c5e587010c1229546f18bd10e6e4f7c48488591546215c27b8fef12a1295629d8bc5009a1f2c2908cde8ad31f5480b856913533cdc5bb45698faa405c8129743011615a42bccf3717d115a624781df1e6e36646a7890b16322b6c6008b51171e15a43988a4d14aa346c49d88e91e4a1304412830513d915a637d8b5115b62c640ef88b317b601343e585210bfa15a455389eb1e4a58e419684c08ad333bc4b8878d0c6e15d4302856885372f540dccf371811033e3ea88b31992022c8e49017152a188c08280cf089a06e4551909f08262d945778b2d17322f545e183c71dca54e20dccec5140e06e45b28aef165a2e045cc8bd517e630445e194f30792504c1a989f3218246ac8bf824f186a2f9470585fb009a1f2c2bc41b99d8a28b4af78487037257a45dd8ac7160a2cf45d88b8516da4094a09829a889b1f544598de30e9e40cc8e380488537077c554893b1fde353c90784bd065e0cb422689ed22ee183484041b9890e3b145168a5b2bde196c0dc8b4116122dbc5e68b8706a60f341da8109178a1f2c2908f5515ba0a6c31b80df0c163ce20dcd5ef204a10e46988037187a2a741a98f5d15f22cc431c8ebd0372353c8af4487978e2dcc79180371769033e3ea88b319920414af7808b2392405cabd80cf140e121c36b8f87178e0d4c4f284391a3644943a788611351121e3ea808b2392405c5c08b9917e63044a758e0b009a1f2c2bc87211e2d033eaf789e71f0e2fcc5c08b9917aa121c5968aef16ca033c7f784351a9e477a7c3c6d71f0e2dca8e4d1c9020a022c7a887d51166332483a8d992eb55d8e5f58d8b17dd5d6e1b48bd5179a2f1c5e48bcb178a148455b8a2d226d582666891369ea30d7448a933108c623f46c1950b03323d428e4c7d5116633248e49608a47314ec9ce51c9abde48e47cb950125ea5654bad8127079a472430386d7006e2f22badd5c32a022284303860d169a2c545e4950f1d0e3af41e38aa30e121c2c7629088ac13022c3ea88b319925d6c1f88e53254e311e5ff8bf72c122f9c5ec8c472a1d5d6e3ea88b319921a548659225077a4a9c5ff960916ea2f2401b8bb6acff5a5c247967eae6f120c21395eeae33098c37a4f979f2e5cdc5f356ad90a258aaaf7c4952bdd503e6008c0910363012811d02317e9476e733863d1c172f942908c108723148470541ef97b21484a4840cb891e2f2a045c8b30196595c3ea808b25f21d1c0128235223621cc44588db105e2144421973b18b20fc41af950b0f0633241c881ef01fe24248a8c6fb0d8241d254dcd7722e5222e87a8ca0872319340f7cd2d2c55032e06587470faa022c11a835f1a7622cc6f580251992328487a94470ab2219c17a40cb811608d488d88430faa4be43a38c5906be22cc0128cc911ae542c06580fb0ca634b48ff903c81971d1c650408b81962a6c2aa80cb153613fc67188b32ec61d1c3ea877f10e64e9413180930492363c40c8ddf122a14ecb8c8cc922a248941de83f1071a0e4481b81ef1116022c8ed975b17fd476ea9a8e59281e2a8a445c6f1034e0554445941695371d1c3ea88b32cae5ab454d5151aec622cc3ea80cb2e321a5401187471992338c3bf8a9b108621cc8a893a504c6024c81b91db2ecf41d481e4f97ae6e3e5ab8cd76301961d1c3ea91c3116633246da852d0c3e01dc3bf8fbf01f6546434588d70cae41d4032971920795d8e06587470faa22cc6648e8f152a2a6c27f85530efe363cbb19519219e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2db2023d03d0e022f2c01b8bb8804f1f544598cc91ca6011c2bf802720ea07bc80b870116ee2f2c3bd8bb8804f131c4ad87d5116633241388e53004e022c2bf8047202e121c4838c111c1653cc60d94a917aa2e040ef8bc32b7a2f945968aef16ca1c24385885925e630d44d88435125219042fe8a2f146631ac4b9893b140209ac17084bf121f10dcae742e186620b8416e8768886b25dc5ea8b8103be2f0cade8b2d15de2d9434d80d701be056c21a83532e3d10d650888a10c1645fc157841113b2294439885fd18a2160c21a9322920f394c2bf84c712b61f544598cc904e2009c045901700a2121c2098aa314b628b44838bcd178a2f442908f550e6e206c81c80d30ed21f2cb158217170e2144a44839926b62c5a483c08b1ca6009c3ea88b3199209c42bf84c712b6104c5518a2d008e405c243890f16da2ecc5dd81df1eaa034c483962a92b7188c3ea88b31469241e428890712b610c41cb88ad06be2c5e1b0947092b723b4554893b079212f2487ce530afe1f544598cc9011609c401380470e121c2c2639017090e1a6c698848908722a8c54e8aa7145a18e452882150ef62be45bc8b710a4218dc3208e8711421834205911f08111dee1389394890f121c5f944c7804e011c3bd857f1ca6011ca6a87d5116633240458271004e0da4263812729a61c2c384870512fa2d3458a8bc92a1e2edc623852115462a7424484391142183451686391d0e102c204864102fe0c2c4ad457f808e009c729922504e2022c1ae810520ea2cac09d81ef11d22a8c52d8a2d0e022fa45ed8c01180a3d54290873701a61da410b839883df1c04604413b8e02503a023c08b1ca6009c3ea88b3244a09c46648b17008e2f1c5f98be7202e2dcc0ef872b149a346c698976316562ed2023c7d51166332404582711ca6009c58b8c6106d204ec66e8a2d149a2a8c7b4872b0e5223a447685b105ce011ca87901718ba2c2456591d5287d011e3ea88b31992022c13892251ca6009c58b8c61145a2a8c47682e7086233745269099145227bc1ae8105072e011c80b8b2b281e07bc30486a30afe362c3f48b1d15be2f34b54890e96571f544598de30e9e19b482e41efadee2f42023ca2d154633745268bf72eca5afc38c80f501d62fec0238b2a82771f544598cc9011609c40138b1702762fdc6d3810503dd369e5e48ebd176d04ee3ea88b31992022c1388e53004e2c5c63090171b4e39841ae81051cee14845e68b790276300273bcbc516e22f6c09dc1df1cce1cac0698a4d02760e5a730ce610a422f145b891bf2a7139865e68b79237e56026d3c6370c12243481e8105019531865ea8bff202e2e0470581df0e56293c51686371d7a18245e1810518112c5e0458e53004e1f5445982711992196c58b8bd517e63044aca8be51c163a4c5148a2f19ba36dc4f78c6b149a3af487b8729178614ec2b381051bc63024a798c1b12121a8c3f48762962f1f544598cc904e2009c58b81270cb631845518aa7145a3344528854f04e6350418895c3030b466c395865b1cee2ac40c2848f1d3d31863ea88b31992022c13880271ca6369c2098de30a763184a6f95811d7a2f1c87b8521014b029451b4c618cb62eec5d98bb52a0231826d3c7d5116609c40458e53004e23b42188cc9162e23a432d836906ba04141cb87191f2e034c07a80eb008e2caca0797631cee36e46d88cdd145a01045a08acb149a3da46bb4b2b9bc621848288b2b209d2c5e32d84c7804e1a549124027a76e01443ea84c726b652cc912868b1166394c1388cc9162e1bec83a94d528061c145e491b5079200dc0138bb6962f1f544598cc91ca648949db868b20aa014426394b306d240f46a08b1701961874a01848f20ba0e343a7817125b5131e912868b276e1f544598e5319920da42638cda9aef291455186a30d4a47547eb4cdba0ea35dc66d8f371791336e83a8b179b6213be3078bd516de582474b44c7a44a1f54459808b1992131c66d885109de1d44547835d2c5513be58b868b09de1d4c73044ef8c3a2c5c45984ee99b7187458b88b319b62a6c277c4ef214d336e30e868b116600943a8902b0f5e13fc2a995192eb21c7c547835d2b1d2a3e30e8c94898f022c58b92250d161f544598a8f26522a6c7b084c695371d4ca1094e901225012547c08b244a1f544598cc910a22a3c58b861d1a1a0e32547c68b2c4d28065c08b9917aa39f45f2432d97fe1b345fa42718faa22cc664827107de3364729832d1ed61a2cba18051020a4d6cabd8a011e2d28d66f1855508992806ba181050c461b1c37d86bf19b655941b09466865b22cc13883ef1ca61f54664832d1f810e0645586290c56429c12e90b0865b09c445987d519b20cb43488cc90dae570a196c7d51166332413883ef1ca60cb41c08a01020a5d0a500c3ef0d8e4a1c028935b0c8636c45ea86cd17961874636838c8c871b1c5ff86cd17ea009eab98c6d004d0e0619687d51166332413883ef1ca657bc1c0964d2a6a55ec36b92d2870322cc3ea83ef1ca633241c086431b622dd2321d66d07920d4c6d88bff2932506436689e517ea346c4e98dd687032f246bc8bb0865b1f544598cc904e20fbc72986fb208a366c5ea86d7178e01449ad903d0e3218741ae8c950ea2369c81842718d8e3ce479287d511663324138838117aa0cb424791728703) (ReplayFast.packedGroup 6 0x290e59b87350f72094c00f801d003615146bd8a6b143640ec51e81172cc24c6c63888a113850436531801f003a006c02189dd0f4a43841f58027166e472c66488a5114e22a445a94512c3e290c1a1810d022e500c831871f00ee1c1435d85912d210436b0f85450f8a094c2e9903b147631e46bd8f670f3604345438851105e5c344078aa12ac52a366dd8a369487298c00f801d0036010c4ee87a521c2332445a945107d6246c4718027166e472c3e28545148629ac50d903b147a045c34894f92635290e1298d7b1ece1e6c0868a8710a220bc44949dd8fc233323d2c369003a007c00d804914862a3408285d30f4a51443868a91021a568c3ed89dd0e92315a548d4512c3e007400f801b152218241a580490a421b24b8f8eab0e6e2cdc54388b30faa378a3d2d61f003a007c00d8a8d1522290c08285d30c12472c1b4804321e61e94523919326360fdc34795028f4b007400f801b00921f6c3d28c56951b472c54688a7116622d459b94512c3e0f0448d87c50a8a2b0498d83f70d22238c62787db0219311e75a9360951b587c48d908b2636006c00e801f0f1651448e5804914c61c147048b370faa3b3a521c3692b391e2e345878a8f4b1c743d247c3891e0efc1a586fe8f17186c8234219918208646138b32843322f43dc83bd003e007400d804314c6086459b87c319c2290a10cc3bd003e007400d804314c60f3c10c438592323f7210cd49b148506e61f78026819f3f0445a81b90536045c08295c5267a06e414d81052b8a033c08b41b99f82186c0dc82190faa489462383850ca506e67e088b5235a06e21c6d2512e1906e60dc8c1709f60fe466d41b9837222d47e041b983720fe40fac7e111c106e63c48baf17aa0efc5c08fc103be07d40dc8e390c361e245d7834b17aa0efc247878b071a10c425e89e713763b141bc8ca501a6041c544d2510ca91e2e252871708390e3630d838d0b6641341628e0d28d6047c92845b38be21e2a1c6c67f0d0a1c5c38a8b3f21e637bc1154219982e3f0434588b517022f545cc8253071a2ebc1fd821911c227243dc87db1a4e2f94608804d29450e367e0868b116a186c1c68e390e9236a498485b30a5a3efa1c6cc170d1622d430d8c111c722a241ae8d47205a0e3454680f319f719542e48f6c95132e643df8253207a2a2437d89c9285631e4776438d8d1622d430d93451a8e0e345464c479f8222d434588e10c36336c62383fb152a1954045957499b71f5445983bd1aca0fbc66d861b0d16311c32a81f5281602fa66dc8b318c335947e04c478faa0e141f788b31aca311c1de81f50d16186c45988b12aee030ca35852d017d07d65d7834b03e9311e1c283ef116635943a380bf1f810e161de8b8101a622cc5cc8385004603cc5d783fb0696246c87a8bff021e2f940268e4f026209244b590b100b61d1c9e98c10870b0e143a8875315190e1606988b3188e33241c28fc118bb186c4584c4797320ef45c088b3175e0fec1a5891b21ea2ffc0878be529aa01340988e4f12d209246db87b30a764182595d6170549104e70591b118110bd6b28841305e9011608d811922ca0112529c8b70f5a22aca3b8a52962f379478a88691f0519e645b8679039a3e72585cb9f178a18bc5b89725020a2f6c30486c90e0241ba51ac4831f4128061388a5493f722d476e40fd86be37bca3380fc82a71a2c1f8940101f213bc0a78153122e34a24ecc8b30e8e4adc85549a9823651624adc8a9114a0f9c9f7490788da210496647ed8b920e6ca85864f0de51dee6a08bb68a4f187c296865700ca1e12072c3e72da5003e68d8cdd0c124554474863705ce062c2da8e19125e018c4af89fb14fa1fb400780e506da1decba08a24801f003c0598b2f0a4d1fb666e86090c6e16d451185210a2620a43bd80e5016602c451287ed28751dee66e86370b6a4654b9f8c4c8e37186c7b686550a5e1bda2d9c61b1c6a1c6c45893b9208e14b4b8991a08aff1f6c85b44ef8c3622d43489401226251e49a984c78b921bda25fd27d2521121e85585550e8e1f4484a82030516315a209c60300ea0d1a1c6c35d004203cc310838d0caa194c96b85c905c301c437b40478faa22cc664808b04e2009c1f788e5019e011c17083f1077a121c2098deb0ea60094459905d0c3647fc85884bf012a3a0a25fc20b06ba129c7de842f08c205d2243c36901e61884243874f20b9121e24389a916dd121e22688e5090e2f6c5e58b8f281e077c02688e91b322a8c37d907512da54546ad448791ca1c0479b890d2d062f145c396892cfe362c3e58aa309de415452d868b161511365e68f371801104e45987d506d23324045802707de239406783f1008e0b8420992bd28ce336a21ac31316f1104e3a89304871b3c0477542e18c3a41743a7835d299e23941708483091e5a24b4b8bcd071a5aac2d98d9085c31d4430e890d12161bec42895bf153603cc780952f19f5011e01383ef11ca033c1f883bd04e21f544598cc92bde011c30e8413154e2aa41708a5112762db45d98b3d160a2ec45638b8503be483c19787312376242c18285fd13d9104e138808b0faa22cc66488e9082620646f1874f10c21134282880e85c357bc5548d1b127635041a982e116ea46d48b542e1abde2394a4c868b22d5011e01387d5116633241f883bd04e2011c5b78b771c82)) (q (ReplayFast.packedGroup 6 0x40c4216849f043203040ca80ff167e05d430d868b0d0a3ad42d951cb8c4e189404651c98b9219528e3c0f7034a194a8bbc467122a1bb49984e458d220fc407c814e998322d42ab91eb285502a65278a4d145a346c8ed80a922a9104e3048a4f149a28b468d8a2308263dc4660938b11d245543528b551c8914e608286f1122a14e2729cba519eb3cdc5ce4929885a109c0e384a68a7345dc08286f1152233d449483b10a721b1c08286f11522394c7cb8db1174641bc5ba4e5397922e747528b6e8a7345dc08286c70de22a4467a892907623e5c3f083f92e7a14e45e48bc5173a2f2c5e7903b06963aac51b86a1179a33845e845399e6e2f6c5fa8c031d563c6c6008ce118090ec679185391b322e745e58b6f0696182494a8a29146627c413a83b1086223f441888411ca546fe304906ea3733cdc5e251539f62454a8dacc051e6e2f428d0cba5179641bc5bb5177820a33d47914929820a24a48b9c70117d1457e14f88750f5d24a608286f119ea2a44363870108f341d45d28bdb0e162f2c58c8b5115b622d4065834b27422ddc07081df227210c4223844511fa20c44208c05089a1484494890b0bfa11e267ac1050de20fd422e9021122e1734379819f19e9454e67f8c0281e303c4046512da84610a288fc11717da300c03686c70f4e529a862c34b218931b673f8c6d011944765c58beb17da1cd43df8764a2034de44004f118a5a1e0a766c7471bbe1e042e5934083d744b40f540338c12399c31b938b01be035c0194aaf8c522aba748c2c71d2129a63a49013105e29a4267880f10220864a5a96a70c5631b478881a31d9943fe36690e3a47e3ed239fc73f21c519e6a5c86792b6d43ce3c0877f047a14bc03b4af595ea0862870c58b0431429e2fa871ca0f30be41204f9da3d63e72799c7d31e653e0e3a785c1277e3e0a82ec701180141363b58adea08f22a41ca50318942109a6e5c4a104313636604870d17fd03f607e846d07ce0d1448c8d831b3e067c77c433f9e86086207ec46d07ce24646e580fd123211b41f3833f1b1a17348a99735033e424c272433f9232023ca278d8c81fb0cfc0479031208e1a6407e5047916e2464236808f07ce36342e6944f073a0e5cb739735115a519c0cf87b3051213aa818c91908da0f9c6e5c3611b960e5407782f900ee17346c64297916e43fa07ec46d07ce03f414b8395045a0234a33862529710a5e45b88af06be519c34240fd916e11b41f3811f039606fc2708297072a22bc07e4fe38c5618a40464f27839e3c9a7eed36d11813cce3a393ee867f22cc3ec89171a25023e19f8f250b96173479983e7011e3e8612e8f87845a3ce63eb834505393cce07986210cad023e047833f07ce023430f8f3301f20e4c02887d72585023e19f83e7072e0e54079822d1e720236046808e9e730cfc3a8861f192a0cfc30f8f250b960f9c95185c10ea21734328839701e60e54116850f28ce1a5a792c3e720c611a4af8433f87ce22b4454835f06c21f5c853833f1a3a3c9429685cb25425cd407c838b1e713c963eb88af07ce0d1479285cd0cae03e41c585f29e4b34743eb833f19c64a841f3973500ee03e4048c0512965023e048808f04313c063868f16867f3c041c5835f115203ec07c80f30e9e0f9c8538f391e4a0cfa7c1c7fd0f593ce62e5833f80ee014419f4f2591521d3c43688af0b824c7c28787ab00a20a82780c74f0fae3c9479988a910da4fc47804f3387ce0e5cabf80650b96195a792c8a7115e188430f95fd045a429a780d57f10c24c7a776c8610e9e20cc44a85bb101d3bae0b186c29dcb508c25084e69dbb0fdc34788e296571f84348805116560a8a767c86910ce086232fcb9b24f2197c4f84eb593fe165c38a86230d7606643a796d69d171d3c92b4e8396ea2e345ec8be723262fda73ec74f209d33361f58ccc9cef1c047f7975e8cbf20fc78b865f1eb939861aa8357124e160483c4e539dca2f3267eccfd1eb938e6011946a9c1b080c1314e098c12486a6f5c5c9034a1bda6f2c7011b49369e4f78a9c9b2324d45e24d49a80651a269ec03d007e4d82188c90906222432694c3f31a79348e386937499c31d2441b8cdb91f61dfc2e48d488d7b2f2c35e8b8e999b2fdc5e695b9177531962e58650966f14cc32a4b338a422dc2548c91515212a8632886530b961ec2548c46311fe2a8454886e502092a8623188fd11fe1734531835d00422a848018077250603049fb4aa180e2068c96b4a9188c623f447f85cd14c60d7493282ef1f1a01dcae681a3040a4b5a543c9ef13bd298e1ae846311fa23fc203805d109a0664a8582350cf9291e1f583ef077a291c2318f51122a210447e4a479fc628fc4e68b6f1792043c7ae8bb094872ecc5ec960516e128f636f87a5904223a22d6c5ad0c6d17766c4885b0bba1e6a3c5c8370e9247da339c7d30e8e1eca10cc01b043231922efc54f0ba73a7c39540498d9218246734043869a348a00fca2d2529007693a889d1e65006e00d801d003e01242e9804328a1174e45a878a8087010c6d88b32821b0d2c745404980921f540864049803a007c00d8043166601245318f37147a045c08296250de9043608b85d300863cdc599404394c6007c00e801b008627748e5891b0f4a43841f58027021a1ee43ed961f148e290ca2888b513f61e2c2ef93a90ce5) (ReplayFast.packedGroup 6 0x245445a88dd11b60c841de868f059a359419e84cb1a020ec454a811d29921bd43d6820f04c50ec693c83b1064b2e84b8a8324876335fc1d88ba717562e946538b9e876335fc77d83b10c1229042838b78876330146008c0315b22e3a08eca950b423ffc10c81d10cee0474a2687ac859b245445a8321066a21247c68c5b09ce0b341d844e7922a22d446d868f06420fec46e42cd8d8e11e208fc33510923e3462d86c7122a0b34190811f0a723594bb383b108f32454380847917d10c965f68beb20f22e2a108c199262a10a410882ca823f0cd44188cdb064a3bec1668321122a236c46e88491f1a360c0cf8c5b00ca1b1c42388191afe047c1fb868f1f2e41d4b9096650696560c0c7848f1a21063e77d89132b065c7c2908f34823f23741fd84e7031e541c24188db0d2a0ef408f905d0e022e946019079171d063eafc9650823f139c24187e31dca08647e589330c0a063c08f86890bca323444c49338ad2244c1a593568ad335fc77d850729ca15a2283c9af18d61d9428393128c5b2ef45d98dfb17690d965c38b83170a2da4b938b8a864b0b34190891511ba0ef446d83351b06067c0cc88491f1a316c66d883100ca1b1c40c832507f6139c241869506ca214476784a124f218b49878be88c5b18b43048ba518022ddc5ed8cb3171d18b62838569a0ba244a283c50717562e0c5d2924f173d141e2838b9516d21cdc52045078446339c5bb8b7d249e2dc21b2d651012e155c80d86f50ea6098a192c8db11ba1a3c09e8507115a22bc1928fe906ca4af404685532ca2214476790750e32371c0e845078ad200943a888b10a0e4af22b4cd730ad222ac3a98eb3011915a6458862d25790c9645692bb1ae642c43d6832504190c8648a88dd077a0cd44248f8d18b6336c4188d83103233245488f7d13721b1c500856906420d24a8582171afe3becb32844d0eca24cc52b8521107e320a2b4d6650c122f2c2b48b7686433becaf788a3139a40f4380930918050b3619a8d83034621247c68c5b19b601943638819115222cc45a90751f2e1a1c48a82cd1132214419a88491f1a316c45a8cdb106222cc6c1819f033201944238819197e22cc454898510de0c9c1908a46997f3e5c83a8cdb1df614e493c8a191436244c24a9654859b0cd44248f8d18b622d47cb8cdb106241d445988a91b06068c0cf819900ca1b1c4238819122a180c04b8687130a14e4a8382cd148f139cb9b9152930b26142758a46930b22cc45a86c72e423e5c83a898507ee291e8429227148757bc8a94985877a22d44598e8307f632fc27384832a0e553488f8b7a8d0f2a4434383970a364f1c6668a47130a37ec5215153916a41d44598913236a214c8a94c7b892a553228dc3ef072d0cd663d891511f623f497780750b460cd437486ed0b8a224428d9723152257bc428891511f622d437490751225146e48a889110a222d47cb907508621b1c66d93a9204213541a284d911c622cc28d8ec11779146e28d8ec11775146e93c88b50e6a28644f88cef143626dc48997152e3e18ec55880310a36034c9e98ba3171a2d345db83c121b646548d253d3916a199408393cba92a1a529d4c1a5138214e423b52ef922a23ec47e81a500ee0bcc977539597f21c3460152ef922a2b3263dc91511f623f40d292ef18f601da977c91511ba069403a83350dda171426a89c10a723df423b4cdb922a1f6c42092ef19b6229446e88fb11fa069417984d500ee17242e28f6f052a270266dc8410fb6245466d52ef90821f6c48a88fb066a2b320ebc325062e224a094ceb125de1e0206bcb83079a1b2439581d70e5217ec25581db0c122b0c5808b39138a24341888483186a34045d78d77145a18ec31b80d70252144c1db835512454de67658b9c89b7225426d8890a6eb2e5440d8b90a6b714b43c24b3396662dca994c3ed2ad14c8e3828ba29e53043c1e68f291d2d4c6e2aa948aa613319c5c75305804a1d34a7e52f58a561e12814c1cf0e3d3a3e3ef8e8e8f6b11b46c1884911061ed481450bf91f642fc47e52ef86360bc41a352db9d620c6c1a34f218e8e3c82531c35f06c202323f6c7ed120500565318837265e101c00a81a52e2503be077808ca5a72134b6e52c38e8e434c4ec8c570aa6551a95bcfad17d134ee45288a91a751a1e1f88686a1731d2441790b8a5231f647b5478b8b921e2a6e9cdd304560844943c365011935ce2ac94471ae549d6b348a18a4cb00943a990b095170b1c3a4877f15164c345ad52578e92351c6d490d306ca14b4046520fa816434a53cd2c10f6642c4aa38a78a3ef218c43282188ceb1f4433a8a0aa3bf472cb84509b9166426a78ccba5173a3c645d15079878236ca802c9230a3231426d9c34b1dc636cc6334eb586ba10b2719c3f9296132561a9928d20e52a2e45588110bde20522ffc86b151516ce2d9835d0bfe38cc3a78c9523960b1c49445ff916a0d7404b82c50456109c1938b3f1d6a0e6c1cb90051a8e22c42ff824120f21d54345807520e204142cd5005915618943118fab9022205c2e0859a8bff025c1ae8d4711621a1412090790eaa17fc03a859b20e13ad61ae822b167e22d406080ff0c361a2c8168d5b1a8e3eaa719c5b3116a0d744949611058e0e6c8e588b10eaa02340608429200a08647198f268b6722d41ae901f08ae0facb088397084e))) (q (q (ReplayFast.packedGroup 6 0x10c41a5804f0fc2014c3ea920b076a1db48ab810701a6496c1fb814909b2079c8fb952c8ad32064418862d0acb12540c7c18f064914e61b2804f0faa1f8466d87a7204223e436388191062220c2418a99077a0fdc2b4453789ce0c3c02787d50fc227144e58d6119ba286c29b87a72042583436388190a0e18dc771852117bd14de273804f138a35846c989cb14362724504805b19ba1f541a5830f0fc21ee466d89151e5627f41c2960d0d8e10c4b6096550a0e465455895df210218dc84783c109ea4692283cb89171a381c5c944e7861e336c5d38fd919b6013c3ea8c0b0fc22e441e0825309ce0ecc24184951a022eea273ccdb009e1ee43ea8c0b0fc22e441b28c0117ba24544e289c91396337463c8a1b1ece40ec6069141212e4a545f5430f86ca336c226804f0faa0c3c5e7804f0faa0d9479b8c02861f245466d804f0fc21f5423c88e509ce141c6cc8b0916822e1c12983c121822ec418783352d91141e1b28e5289cf0d94729891519b6013c3dc87e10faa11e428389c918f2349c4e28d610e6a2e1c12993c904460f0427382828a0f0d9402787e10f7213f479b8b8e89fb272463c8d27138a358439a82532792088ca5184e78aca3a1223ccbdd173e2e245e28bdf0696088c1e08253091e39e46d989c51032016c73988fc80872f745cf8bb317122f140218bde86cb013c3ea891510ee045a19ac91522ee3772190cf3717610c5e6bf8c0117b62e3c5bb8bb917d23614601425998022f6c5c78ba516ee32cc5f44227974a18245d041b1a1e22e6a08fcf37177104765cd8bb517762e148d78bb2816f0254049886e809f096448a811f11ba0ef446d804f066a360c08e88ff08e210c4a1693311062206466d8317016e1a3c113972906ca06c45b78b9d178e2ec41a6872683630d943e581b117422fbc9748bb4836314848e28a6104ea24ec0d88dbd2b822db2113d72517ad02de18b8915023e047447f942d009e0cd44188cdb04b2360c0cb84712662211c40c967324f20c8405b822713e22e7c5d98b892e222f1205bc605016e3e5a190c3b10e6e3c145df4227844e570c3e5969c862f245419a8d83023a23fc23893312bdd099e3a88a4884b3245408f88db11ba0ef402783351b06047447f8471086250b4998817b1062206466d88770d161a4484690752c6e56b429b8737060e09645d18b8d176e37dc5e44259ab5a1cdcb1b860f04b22e745c38bb1044627dc13342598912124c5cd8b3d160a2b1c5c28b6d04b2279c52792f715ee43649799162860f2f2c2448bb884cf26dc49c42599376088c49c820f24f9089e6a08b8c841f2e143e58bb283632e6c7d78b9c823f013c19a8d83122a047447f8471285a4cc4418881919b657bc08f887722a5047e93c88b31df622d408b83171f2e228c51289af04ea27345328c6b24ba35fc6418dcd0eca099c989404f866a20c448a811d2662013ca168cdb109223fc721811f1166045c6c184711485047e45988a70ca6195c468869100a24c440128924809f245419a811d11fe390ca169331108e336c0278605041e013c30283351b06245408e88ff08e24cc4af78831274250b493c81970862211c05b811f08f21a745e58ba516ee44e45f4411f922a047499883351b0623fc238903c81a3034404640b7802e1b0c35f85ed0b3a1d44785404f866a360c48a811d11fe11c499895ef094620c446d88dd077a4e84a16927904d606740cb843102f6206466d83210d2a196c02787331df6406c5b38219016e26dc41f83b50766041c12481d10cde1eca05bc3b109fa1cdc5e88b7d1c022fba027d279114609d427e804f0f1257bc93c89f3114628644d789d504ea27346778c6b023e0ed41d9840b081202dc0d881fb060e09644ca899712ee26344b391cd022a1a6c79184e7252a0b5c113404fabde49e408b88a3143225cc13a89cd19de000479183b5007a141c5cf8b71168a013c5e24507943233bc290863724ee1b243de8c0289cf1da449c908286430cd46c18915023a23fc23893312bde128c41888dd077a4e84a169279033a065c721884719b621dcba5820f20ea1c64455861f0c42023409081d109ce3bec19082cc89cf57748c743219146286464a89cd14360924634926518f6586a166cb9b176e2eec5de8bb917661bf47af420f8cae4c449b48f0a823f5a645da411d823e0cd44248f8d18b604741078539068a5d9a107ccdb066a20c44248c5b023a41d47c68f97023e360c0d1819f033201943638819122a083c166832111521a1a166c6c7059a41d477d8f97144a29942738ba717562e0c5d487bf1ecd139e5128a37298e26bc63584e726264472273c9af18d65c7c2908b891dc62f7a18bcba317ce2e345fb8bf9207e2fea166c34924f25cac1158429085a132c25082cb11c6008409293ca841f336c19a88311092316c08e90751f1a3e5c08f88751b06068c0cc86c7122a22cc84d90cb14020b341a38319062e0c5478a86f5262a1ccc45588ad0ea22a6c29d80d11d66041c1078ac90cc628fc4b985172df9083e93a820e859b0ef445990751f2e132c1fb8d0124f2083c93c82cd1d2e28dc51f8cdd144a27341d88e132e2a34121d8d189174d0b365b68b7916fa125439b95a7192a14ecb79420f97462f9c5ba914b1481047619a811f111221d46c1819f033221247c68c5b19b620c436388471032) (ReplayFast.packedGroup 6 0x10c302974309b204741e0862da1e22e1226cc623116a359430d8259008648c430280d70cda5d0c3138625239622bc455862d09b21f5480d8de316c61ecc250820b1f7a10bc21881550e0244946d386a48c5b188c45a8d650c3609648e586050f1218b206bc8b51aca246c311861b00865d0c8e5860511b6237c4cf87db077a096426c80d7023a18b6380862c8cbb384431b8b3316f118b626c937f0cba242206bc25909565d0c5b58ba1173e2e0c5d393710e023dc428b825319ba104c06b411da46218b421f811d16d9136626c8bec8cbb3cd4a7288532e0e2e546598b7c8c5b49e49b8851722262c8a2dcc5b916de4b745b545b98b720f641ea8b868b732e741ef8b828b432f1c7088b6e8acb2ddc6018be917b62e94a7d8b8e8a0f0d2c283430f861e2fba283ca2513e229945148ec72cbe2da494a8b8e89cf2c2c5eb444d8fbe10363a6948286cb4a54304923a866b552c86f8b9c864b1f7c7b580511e1d0c3e5be8c05252a2eaa183cb7b180642ec5d4424d86c2519c95e422797aa56245e3418f92da04ca027c545253a381a021c227009e1f8402987d519b6063c2838307066a113438180430a0e0c1c02787e119b6014c0c7844d0e060c3c3ea833506ca1ee448a83250e1a0932183c507081a063c1838365009e1f843dc8cdb122a2fac5eb8be917162f1c39a84e717ce27ec5d084fd2e01141e206818f060e0d9402787e119b6547468e8beb17ae2fa45c58be70e6a139e2a293c914d6286c81d440d860e013c3ea8bed1a3a0c1c02787d517da1034226c18f0c36141a206c307009e1f545f6818f06ca1f840298cdb0e064e54187418f889a013c3ea818f060e10345f6444d831e1134206c915081911e624a8c94889b063c5488307044e013c3f08cdb17d62e2c5b98bb50a6a1cd41e697151929063e1838227009e1f543f087b9089a063c19a8bd717162fb45b98ba1262614d439a83d9009a0d2c644418f860e089c1b2804f0faa336c23c8ba917da5d349ca818e88f349e42268307044e013c3f087b90e6a139c5eb8b8b16e62e84989853507b211e2273c04f0faa336cba6844d0e6a49e411387e109ce2e245c6917b16d1139e02787d519b65d34226873524f2089c12984e717b22e7c5b8810f07824a341db44e7809e1f5466d974d089a1cd493c84e716d614e66388ba289cf013c3ea8cdb2e9a113439a9279044e0d943dc8223031e0f042738b770e1a2dd2273c25308f30134644444d860e013c3ea87e119b62e9c5c88bdd18162fac5bc974d15822fda183c539009e1f54183822706ca245427384792a3a0fdc83a844d204223ec93c86c7031e2ea4a768b9e88f3139c29c8307044e013c3ea87e119b6136423c927906961e9c8108b9f0d8e4daa23cccdb009e1f843ea82270a72136427387350c5e0d9412c86c908f1139e29c836519b64174273447999b6013c11385390fc218bc1b2825914325c7c67784790e02139a29cc04f060e1f8466d89150a711366605856517bd11e6317852116662f6c94a8b9e889b211c4418cf31abe13aa183c04f06ca0c1c5ed87d519b61f8448a8701089a3d4423c444d978a3af45d9430786ca245426c8a91089a0c1c2d089fb1a822fd22d0c3651522013c3ea87e10c5e336c48a8316889b168448a84d9089a1484548804f0faa1f843dc8f37170e2f3c5d88f1d16dd168626c844d15220d9402787d5122a27ec2dc90750b4116e65e78bc917620d4c39a870d2a61168631786c91ee228a46db8e412ca911361b28cdb089915965d48b9323262dea26cccdb009e1ee43f087d506ca0934380830e849b30045c78c0317962e941a582530cb9089e1b2804f0faa1f843dc8cdb122a228426c8f970aca15a42d085b9049a1824129862d2a3a27ec5e582270cbb0f1c27e8e788c5b0934304804f06ca13643ea87e119b6245412c8a91062d0936027836509b2336c2b487e1122a15e45e3824d262614e61f5846d0f6a23f2126c4d9009e1f843ea83650b7214d456985a119b615a42b28f970f7224547d48539079a0134141899b1ac2093488a9723044d09361b284d917d22c445a4804f0fc2159466d856904460f643ea85b90b42228444e87b911ca358402d8ee30ece0ddc1bd851f222a0b9c06e9021176a228444e9105128a331412690f88b73300c3048bec8b432f6c3048bd68ad330043048bea8acb2e3c3048b8a8a732dcc3048b768a6f50d45fc44d9866a18141b2804f0fc2014c3ea87b919b6245468e84d90d22141c19287030c1e0c3c6008bdb171e2e94601865d0782313a283c69119b6245445a89fb11be0c3c37d8d5b1e5a04e432986550dda48da26cc915009e1f5466d87b90fc20cd468e8365059a0c94206974c864b2f245fb8bd9171a2fe45db8f8109fa10345d142cd914222743078bdb171e2ddc6388c02831f0c3c68e830f0696013c3ea85390a6e0d943f087b919b62454166818f0d8e27f47958a3709b258320c7c91519b6013c3ea836509ce0d2c1878539059a14dc3f087b90a0e0c944fe818e859b125416645078696141c5c590b517d9141e1a5875d09b30d2c5028a372d82141c55883c118ce482c1d983b515c62f7c38387110cc6093c12581110b710c9666d804f0fc21f541b284e706960c3c29c86c70ad214dc48a862d0aca42fc2e28325092a13641e08b89171a4a645c944d9870a)) (q (ReplayFast.packedGroup 6 0x23256cd2f901de0e5a564c607096d2ac61b1928695375184a434667811e5aea1d6c89f0a8a182451b8a65075a199a549c6cd1c092a2e08393608d431514307873d0d424f0a1b0c0f70dce194a0a9c0f907e21a4402994011dfa39140df8a8b02a6049438183610a5e4a8c654839882a7054c4fd4a8b9c8a0fc43488efd037e4ad4a3c812494930d2c39a83c10f7e43b22eec7bf04a6266c4e28a6504fe4aac12885dd2745291e12983c10f7e48a24b3c3c712cd290e8f19318927f0f1c1a58a4289e31a94351817f09e2310a47fc8ff08ca24fc7c688fa91ff23fc37790029487088c0c445d38e0a28a466e8a2d096e29347b48f910622174a4fecce9222d27de1a582231e99265e4598a0b2bda1f443a386911372265696190bd14f1263634888de930b22cc9c2496788920d2c784411982325132499cd8706ed06260c48449202909861308cc12aee24962aa8678922b38143e186c7236d23e6012855513b1231e4288f2e911711ac270487d8d9214843e58df890ef1f6c470486f81f24b2a426c29129ca010caa2881b10a621443f087270c3a1f8c5e78db117f222d4345865f11c24d5c1de8c3b1f62346cb4f47e38fc20fd48d1891b068a2cac04b96508f6b0fbc30e91310d2203e49a988a92a824aa41cc465f916a1a2c8d6465d9e36333c37d853b28550a460dc88b31aca0a42150c27317ed0a46393877302da014434587d91166010c14892650542235c32f8051053e0cec9328341059619723d3c7510d764274a6486b39d9e1bd232ec051053e0d04a01861d0d6601dc32e87af21621ecc76785052139197632e93692a451ace028829f0682500c19d86b322be17049f9915d27ad1ace62486b3115a1d44494962b10a21bd4a2388908d671ebc858887d0a5238aa32fc29507633274122807515990a863ec88b305410a460b687270ee609243458e4b00861a2c7e08335052222ec1a5924107622c245a08bd116de2f2438286611f22250a1d8c68b008639ec4e28ec51a3611244758d99091e539c40d94d285430a8c150926506820912148c68b1a1a57920b6c291076221a4433816c87630a4442887270fb222cc33187730c3a219c76783b10d661ecc32f90b08d67348412e86b30c57187431586c52aa251aa359c16f0d6505b60b6821885231f6439383b10522025c12f930b27750ec633187730fb202fa148c7270fb222cc27d83f5077a010c33187730c3a033c14888ad0ea219740b684a70762481429986e31e76599a1d8c6510caa1b1c069915d20d6591493c8aa315523b1449d8c2d2baa451c40d80c882db19743a988ad09f60fd40b6862b0df6073c891903c85230ef430e87af0f5a097414883b1012a156432fd5471c710ec630e8219295a47ac7b08553011a3e3cb558819262249e4aa486550d8e034cb2280c9153a0ec432f8ba28ee71a443b6c3f909f51c9e33781170eda1c9c3ec809704be4eec37a875125221562393c727020a4b6408281170fb219bc39387b5043206e445995dd2a661db402192910ee60554a7a87a70de91dceaf787732da91ed608b88b30cde1d7439387d9020a06e496c86b28f4f0924af795d52daa40f4a6a95e910362a8caec8ec526324c8a3b9d03d1a821dcca6a46b387020254315865d1e161aca3b6c727020a5ab23aec6230d1e046c83d466f822e22cc6b2866e8e4f045c4598d648cdf041433795ef008601443ae832b0e4e0ef4b9495c52bd22a8c5548a2d1276451c70d8bc70dae45223aec0510eba0414337811724f21f6402182a3053e0ef410b95c52bd22a8c8fa89bb2dfd1d76082866f2bde49e4021875c8e4f041408b866f2bde49e43ec80430e4e0a843aec2492b8a57a45518aa91d8a24ecb7091468e4f0d0408281170cde57bc12282890ea6332c9dd469d8f5e0a4444c462b8c56008c04a94388d0f30ec224954b1e0d19be0dc81168cdb025cb8c424d915a0d7c126466391664cf2206c025081919763a88753011911de2aa902a8727068417b839308ed189e1fc973c8c4b10b411582ca8b7350747c6884d2665168679b8ba48a07092486044e7869604761e98e1e820345cc48440d7a3962a4c33684fa8067186c08091cb0c46189445786051156035c0f9804300665d0c08e8bc716e645cc77a8bf2823b07cc02180332e8604745ea8b8103de41ba08ec1f3008600cc08e87011796042c5bb411d8086139c0f980332e86468408e85a10cba4a548ca86372bbe367470287db081a328457c8513153a2a9c2dc8217124e27bc528916d12f21a9439581d902b1047602186f12e8628a466e8a2d13de293455186a30d4a1cacb2294bd11da15ec0aa81d3103210c45ad81a7085a140c10287db18b100ceba18b3916022b0c5ce8b6b174a2e845cf8baf0e024de45278a4d145a346c019844b11d9035e31186270c4a472c45588b51236359406b866d023a1f6c44588c70f66198c5d28ba90e024dc478d937f1755198e311861b023a246c31288ab0fb6222c10b88b511ba0ef406b866d0c4e231c3d980432e86472c30286630d0e19bc5bb8b7b16da1c0478d937f16f91a1e5f69173176a3c6c5f7882f151519be1a58ce68cc722d426ccd650a2d047630d8043116a359491886050956188cba18259023a2ce45808ac316d62e845cf8ba70e02145c7b88413145a5be46bb411d8c4622d46b2861b04b2) (q (ReplayFast.packedGroup 6 0x2ed41c680350956011caad8b9a841f010c5dc8b9b1786083c5d88d3b16da0e345638b3d160a043481e8ed922162eda29ecbb117722e6c1c68e051785083e0218035041e1d1c3e88bc31a762db45dc8b9b1166246c6b2899f213643d493c8bb314f22e141de8bb72b2601341248e4f26c203744e58a510a7a1c1486a420f97722e6c5e18d3b16da0e3401a88b317761f5448d8d6511ba43d45d9820f170a47741de9279009a564c55982491d162efc40d8dfd2b6134ee01a88b31a76361e48d908a9a7700d43b98b8517722e6c1c68ac7167a2c145d8804309ce2f0a5dcc0350086011c5e149f5a06602321c6c38d176a00d4021827117861b3436e86db1772361c4fa868b0a7927d60218bc30d9a2ee41c68bb50c3a00d41388b9b0faa1b1c4598ac7167a2c1446d86531236034c3e18bb08a7b2edc5cd8043178600d43ea88b3158e2cf4582869116da04345d88d650a7a2efc6f189f51d1514f65b68bb3170a01345cd83c32b262edc3829279006a22cc5638b3d160a34ec53c82491fe61984727853b0a7a485406a92c7257934ee5c28b9b158e2cf45828bbb23ba206c39b820f1a75361e93c8b9b00862f0c01a87d5158e2cf458287330e8e1d3c5dd829123ba2efc40d8b851b9a0f044cf90f50d222ecc1078bb72b262db40268d3b87fe27dc5598e190496398a5dec6911e8d27d629d82491fe50e3631780432af5047e77b8a60809318f44f18130806b00d45d8838d022e047a01acbbd006a0e3408b8bb9176a010c5e186d112361f6c30489f516da34ec34a88b5011223745cd92791b0e0ef4024873d042e42e45df4d3b806a27d448d87db2346236c47188b507d656923bdc21721890e3669d8b851bee2e6c6fd891b17620f1caf78bbd04a600d45d981530f8a2db43bd804d03be36cc9a6838d020e39441dc4dfb806a1f6c5de8d3b170a094c87a8bb71766054c3e2854516da564c1e6804d003a4fac5d88999140633241418575114a46026fbc043178600d43ed8bbd1a762e141298df7123643d45db8df916da2b045d94df98d2242da6fbcac7167a2c145d895ef148534ee69d8bb72e9620ac5e14d3b9a760fbc5cd83f907ea2db45d88ac7167a2c14021810d178534ee01a87df1a7637745db891b254d37763458fa49a7700d45d987df177a3e6c47190f51a761a445db80510a8a36c47f98bb11bb709244ee4dcd958e2cf4582804312362f0c5d895ef077e06226d7c74b011935de3668d0b8dfa3a8c81d4a8d82563b8a2c3c8a7149100d65d98035176e1c145de8bbb158e2cf43de85451b122a346688a670b0e19a2546cbbd00862f0c5dd8035176e1cd4139885d10a21c146c48545151a2b1c59e8b05149e3da486a903d1fde1f8c61a8b8518a24f246d78c62961f1c1490e8713129900d65dd804317862a345de882b170a1efc01a482b8d1622d44a08d0a806b00d45dc8701177a094c546868b0c3622d45dd882b020e1a1429d8d7b14ca29245cd8f73207920ae5de8a8d04a62ecc135868b116a40f448d8fa91ad2237c5b6927923ba0ef40268ab2806b2a343458bbb00862ef46bb8b850f7e094c6e680350df61c5438b93d11e362efc58796671056500a6e6c68b116a238446d83bd123657bc6d98d7b0a764b64a154db394da27341dc910b207935de34588b500862f0c6d98d0ba35a359419a8d0a951b045c5dc8a8d17762ed46bb8b6c9b0f37345cd4d778d921c0481e84ab177a182439a8ac7167a2c147f792590622254402184f71786293c5518f691b0e35dc6e6d27914812a3608b8bb517722ef41908bb917760fdc5d98a8d176e22d4347891b11bd2a363868eab0da2010c5e149f587ee2ef445d80430fb6246c5e190b7235223745d98691176e27d483a88a5176a2a34a924dc78d2223826d9c3f9022e1a446d981f5116a59ba6d9c6912345369e3da811687af08741eb926e860b1784182894c9b27298c1cd4d8789561b443048369158e2cf447688e9104a50240c581810c7628a44f787012491361662c846b2651191e323823501e535ce06980d08e27124c3894d57835e07826a5c70b1c91003e66e800f1ccd0f5e44e88a107ad352688887650ec608748024d118ea21d4cb0141bb836a06ecaaf4d059e1a340691e952082bf057c0684ce78ac218da66dc0f31161013e39a804e999b5d5c31d44f1805a13c265fd0db1a9532a63de8f1c994f1c1489b4a43877e290a343c3690d0d04ae1e6812a993b0d2c6ab4b638cb62d8a646c8651bb513f63e584fc991318746a449c7877e271a390c0250e4129560dc8a54889b009422643818c460e02641c16b23d131ee8e595ea98733f8cab643618c3a0d82500c8611cf918a60dc8a008c4318a461c41039e262ac2079c61f02050236079808c82cb0594046415f82be02320b5c16b011903a6074808c81db03b404640eb81d602320b8c17101190336066808c8187030c04640c5818a0232081c62101190306060808c815b02b404640238046040a0bcc02302f105d601181748243008c0904021804205d2092c0210249222e1f3888a989f34346278bca98d32ac46d44c5b9fa23ed2183c30717d9313e97b8bc886530b141944c43a6ba0482616c0f70d22052a5b1d61b0cca381c7e94485890a50c2599d02516de0f345c34b0b9c6a40b40464af79af22e8a2a6d3b51d121534926416782ce) (ReplayFast.packedGroup 6 0x12ac19e88950bf2029c46083d1078a2db421d94ef04f6104c5dc45d191ca0b04878940e858320646fb8ecf05822efc6bc8b8504f617441a28265112a09ec2e88623116e2efc24a8ecf121a1bec46083d116da294c2ab80450432180c3418b6704be17143d345d191ca4dd41378e9c858320646fb82c1093e08642e88be118ea2e125f0cecf0c4637f469d855720361b1437a87530bc62f8413142c18582385c21d42c1903237dc767835d08ae30fc21381691bfa2e1416085d118eb09ec38284ad0dba31d2160c2190e3e0cf415b82c1112a171403b4dfd9d9e22dc23b81710ea6406c8b24dfb82de30fa63acded18e92efe5df881b177537de47287d704de23026f6c825104230322f5c5f10bd61aea6f0ccf70d1137367678ab50de93706082861d1bd936e63dd95669b670d1440c8e6b11291c9e3f187269a771c5c38a82189a4743d45c247979816206c609466f9e0a23942028d23170a19bcb438797281e20ac393466f91ca348c5c287e110320d1448d8edd113643d42fc8bb90cde1b5ca07870122e11e5e4a0879707aa2db2691c7050fc220644848ebd10a25a1c48d934e8f2f10144a08b6d1d4e20ac5dc456992361f5440c85691d9e34ec4488893012e179426584d526be1bd22b4cb8511661f5404a84a10ad200943a985591c3915a604987d51166098c64187510f2e1eba1d7c56916da0fdc1d745699772239413d88b30faa33247ec8569298a10ec606882315be2c7407083c31c2228cc66e8275149a0de421f8035020a39dca0745699afa15a2666c0e11999331e02381fc84ef3034410882316aa2b7c58e88e5069614746e080e127da2db43478b850e0a09da1d7c1fd024e3034410882316aa2b7c58e8db3004e2ee421d8fd9244a1a3ca628b8504f61c1413b8bb90c0e53145aa8adf163a23946be940f001e28dc52690f70e52174c67342778c0e0efc70283af15463b14668912f13e637843a2919083fb22ec47281fd04ee468c1fc8bcd1b66045c278cf37281d09de9ba88e527da302c691825307ee0fc421d8bcd16aa2b7c58e9689148507f66058efb181a20844118b55163a23943478691298a2e145dc811704f61c143038545281e09dc6638db9146e28ec0598cdd144631e455b86a309e21fa40fe879c9a47302c47293ed1b66045c2b4940f1df64dd45dc94e51f66246c13d8d7f1a463b1c5fb8a6513f63f645124db39b6622d45c293b729ca09ca6d9d3b7131a246c7d94d7d822e18a408287271ac7145c01a4d3b9d9e086419e8892985722dc6158684823322dc61594b90cfe046c08c8f9c985722dc4558c2b2395330e2e2860296a7472c3eb8b6d008a15544728f6b27da55f453180eb01a257cc0b58b53177501162aa8557116e011219fcb6d116e1ee419f811b1d9e11dc37a825d28dd0cfe5b683bd11ca330c19f93ec9987035c34794b8867f1ee41e5957d179a22dc19f86fb20ba0e04344433f868a2db440c890d12123c5c24188511776294c37a889508ae179c12f833e89673034410882316aa2b7c58e8705095a1b744848e191f224bca155c2ab1c5d12b647288c104de1c1440c890d1212214425687290e5617e425988bd126a1ee45e68be1868a2252256c7051212330c486831111ca23041378a4f149a28b468d893511da30342568bcd17c248847fb92eb177610ec4a794ef1fb92f864108be09987215c49a8c0c98eb0c444868be1893a2ede1d68c0d104e156a1d6c82310361422137c26f26ea0eb41e793ec970b2fec40d8bf6875b2f841378bb7170a0ef448d80271f5209ec77d8d7f02a62ee408b940f0da2009c08b8f97198e0d4c01a8457198631d45fb8c0b19ba0eb2663cf972e3e28642908a1b04ed2f861379375078210ea5dccbef10362faa13dcbe110362f7213bd091298d09be5cc826f07822eba137cb99176e2e141de83cf27da054c48d80271afe2fcc4fd8c1717ca2ffc2a28c111c1609ec6be826f04ee358c4f0427b94ca29ac6b0878d1d0a09ec2ba4bb7976e2e641e38bd4976f4dd45db83c717992ede9ba881b078e2f4221dc43b174d2e165c28b99079a2e025c2d375079a2db65be881b16f12b1e56381c500412b1eb1181c502e91dee6c4885b229914f63e980c6896f08743b3438d9d163dec5a542658fae0d14107d3911129080615a8200830b3a4c66e8a4d1d1100d61c6803511662b1c59e8b0500862f0c0c2820f176212dc0458b9b17722db413284e7170912de0218bc3006a12dc0238b9a896f083c01a877b16da2eec5d8818500862f0c1c689670eda2e12107c185006a1f541078bb51166332448d91a31736238c5058b8507ee2eec5b68cb31765061601a820f176a0e345d98d3b024e1a3c5db9501198e2eec6a28bb10a7a2a8c54e8aa7145a33445288d41096e1c1424881849a8b22cc48d8674998f010c5e180350faa083c5da88b30a422adc5168aa30a7a0fdc663453d808614f269dcb6d0ef71dec5d94487890e3cfa3bdcbb9176234ec551820f176a00d43ea88b319922e6c070891b00862f0cb6688191b6628bc5198c6b04ea1dec5dd93df177e21849a78b8507b235123bdc0350faa22cc6648b9b041e2ed43a3877b0f0136ce1078bb5071a00d43208f550a22428c5dd4d3b841e2ed401a87d5116633245cd80e1071a28b44dd86411eaa14445dd877b1bbd2ee60218bc3041e))))) (q (q (q (ReplayFast.packedGroup 6 0x2db6073800d1ea52a3e547810496a71874b3d81430b2220cc37186c30cf605c259bd0d30f061dfc10188731e7d283e5e98747179e35345e24527915a149c5314a0994121fb67c684730fd928263238a0900ba03ec23a86570efa14b46c94a09941e282469c8ad18e9a36ba507c6470cae282629796628fdb1bbc7c6805d047a1fb41cd88ad26b6298a3f6cf8d047a1bbc02e864f141d16e62dc835d14123e3437288f3047a1fb41cd8a0f8f0a555c6d74a0990824f123d1c6cd0f45259e3a988b090ab5c243e78a95156116862d08b9d175a33545c18e9d173d16862d08c45174633d45d283fb244a1a2c3ddc517020a00d22d0c5a1022e394a2d0cb83173a0fec5d48b6b173e00745d188b50d165d2447088df10fe026c2d047aba83e242a3d3d3db2e062cda3cbced300691c3e0d0842a8cdf0bbc215465d8da6251229ccb9f16d614e45c1462787820f345b545fb89fe434a2e8cb7701c22fa22c3cd011ddd130e5518fef128512be366860f21fe1fc490d42a1a9ca0a8221dcd612b610ebe19f8a650cb90cfe6b08d1b0ec623a4288975284f7130c195889684ef09ec472827702764fb46dc88bc84df17249b441fd9f9a23b209dc8e50276503c0078f372d0d04ee13b811702762e14137933928060b4c0079687058235ac6f6968903fa3214919890b15462c945ae885d2c7109be40c813b170a09dc08b800f2d0e0b04692868b116a35ac6f6809b11c20ef4b4481fd2466242c4f38b2516ba217471289ec83fb09dc08b813b170a02fc00788e52d12299c76282c102762e1413b81170d16188c45a8efb26ea09bc12993c919da0ee205fc7e10cbe250405f413b867e003e160827b11ca0ebc9f6800f03fa1a2c5c285450d2201445b684af087604ec5608fd51bb64dd20fec27b095e10ec47283af27da003c48d82c104ee3bec6b58ded1032468c9ba826f1afe094c1a581fd170a43d47d48b6d2e92013404d9251281e041c9b08ab3138a088c02d8a250e7e2c745aa8feb0c2e354a0fec8e5075e4fb4007891b23464dd413d84af08760b0413b8efb0a8a2b049e48b6d14ca422c2c381fc895f09ec16088e5075e4fb400781db170a04ec6f684af19a23e448b483111ed22eda259cdf90fc2054a257c8e5075e4fb400781db170a04ec16088191c0e12bc3078b6d281e37e4348809b185112be16088e5075e4fb400781db170a151409d906083b722d43458f72801f04ec47283af27da246c16082771bda2ee408b940f0da2003c13d84b3181a331c5b685d1116a33247be87b926ea09bc02685fb12d628145268a65293a12bc0ed8855176d17ee47283af27da003c5dc83eb04ee045ca0786090da23bec75445d184f612cc5dc88e5075e4fb400783eb04ee045ca0786090da204ec77d96472d1d12ce40d8b5d104e23941d793ed001e2ee413b8117281e1824368813b12360b046b58ded1d5614847b88b85227e28a45178cdd145a22d44f78a09149a48747be86a30e52283c9ba85fb15a21612007c43b177223941d793ed04ee045ca0786090da204ec1608efb103212cc9ba800f0f7209ec96494cc801f0b0447283af27da09dc08b940f177204ec48d8d6b10322424428885311222c945ae85f90da2029c5278a4d145a4a5400744b392361f846e2934e827723941d793ed04ee12cc08b813a89e30d2c11185dd144a181452444b391ca0ebc9f6891b04ee20643808705281e2e147d488b521ea1a2c04d8f732e910ebe16087bb11790e063698ff485831e5c13bc38111ca09dc42882c127da1f5461e8909121600d4b448105123643d43828b848703239413b8ecf0352214416093ed0faa22cc6f6940f07025a1c664891b087612cc5b683af1546242448592f70e1e126c5c28bb721ea4e345dc43af91ca0b049f6891b0faa33441d790f506262e121d7c9bb145a239416093ed11661f54664843b07860d2c5dc83af01c21b443048ec90ec218fa259c8e505824fb43ea940f07025a1c48d827710a23b7497b8b848703343c13bc8e505824fb413b891b2d0e13c447282c127da1f54459838104ee246cb4384b31b622e1434588e10522011c1fd44b391ca0b049f6838104ee246cb4496870faa22cc3b98dc707e2145c01a8db11e6e24345c2940f0df647fc23b942b1fd2104e0b894f48703239416093ed04ee246cb438d7d09e109de47282c127da1f5440c88910bf2104c01a8381095a35f4ba188e505824fb42568bb911661f544dc843b2136267c31383f726ea5a1c4b38276895b1a444cf438191ca0b049f6838116da239416093ed06d212b4a078291096615a61fd909a8967239416093ed0faa12b4a07810521ea15a484d44ad91ca0b049f687d5014e293c5168cd1252a0c4c6918bb88827239416093ed0cde0e06023843a85830b046139686867f36c4b4342c184f623941c082c1126a230445e957d09660ef413783d1170a0cfc5a987ab1f0d0e064728413281e230416080951bee239440c826f068a22549c886030b8a565c1c0909c88270b0404a8df711ca206436688c104de0f441e2834516da10ec44a85f90c0609ec05385c3095a24d45268b85163a2b7c5aa9479001e2ee2160c8e50582503c3668413170a12b413d4413882608647678df70aae406c37a875304c636cc2f38a531ace2db2209cecf103237dc47285d1177e0b04a0787010d9a) (ReplayFast.packedGroup 6 0x346c78682e5087e23b42db802f138e1b4c32e42279c3e38747708c0e83ff271c68d843f11da3c342db805b069a0df401681ff0eb60634113931d05b6274c51284950fde5482113cd1b069a274c11342db80b60d3421f837d1a3623b40c68f0d1272271c4e98633016a0f7416d90c7081e06cc34f815b12f225744ba43dd816a18cc0c685b7005a24bc4af897483ff016c1a6843f06fa346c476818d005a24e40ff8633016a0f744bac3c301cd0f7668d843f11da3c342db89c713a60d344ac895f12ea24bc16d90c7081e126434f815a83ff016c1a6843f06fa346c476818d1e1a16dc016893900d6271c51281ff07ba03545948c0f16065b2a0ffc34d1a363c3413b87e500b610fc1be893900d60da40ff957d181d07fe68d843f11da063478685b7005a271c4e9834d24e649bc497894912f6257c4d58b6d2c321b440ff438d8e921e3a0ffcd1b271a10fc4768f0d13a60d3431980db144a056c0d995212a0a0e340ff46d39a3610fc47686d31e1a16dc4e389d3069a26446464e17a48a5482646c75f144930de39a8bf695d32ca45758c3693231a7c66281f72ab91d7e17294570ebd17ce2978acc81370fd480e406b80d6060c4e389d31a3610fc472834d1fee3c3447688190b6e1b1c04d875b15d2085c01782e51ede42e44a489911e0a09ac2f9822917c207dc8cc949695d3026c3ed8d1b087e23b43638f0d103201ac02d834d12720df41de80d31bba41f41b4861d1f92194c2978691066a1f6c48d8acd0d7b0d14782409b9a3610fc4768f0d0b6e3fdc4e389d3069a09dc3f2809b15be4c74113c495218d026e68d8f0d04ee1f9421f88ed0b6e3fdc65d806b0306271c939809b15b62f2c4a4892f1356257c1138217044617cc5c742278c5e274c02d843f069a24e4113837c8137346c7868277087e23b4363881900d6016c1a684050c3a19ec35e837d01a6195c7b6809b0a66481464695bf00e601d473493d7213a17d49c982c925491af668d8f0d087e23b4363806b0c3a49cc3f285b71fee271c4e9834d005e08744a489ab2c32055457486be871b020c0ad422787862db2035cd1b00d6089c35e81171166346c21f88e5080a3c3440c8e170eb644943a7886112361f541c688109c2f346c21f8f0d1032045c02d8beb0fa21d1c3c0821712720ef448d8984844f060c68d88e506d2101411346bd9a362394ba18eee8307274c68d834d1876122470288192a42541415381830eb609dc72483750d7a2fb408b87351cf62fa235ec48913a6346c35e834d0c3a4e6c6eb48e191c2194c1de8fc48d7b346c7028c3b1032274c2449521054e060c3ad827706ea54142558e170eb6016c1a68369080a1af473e925c9c2f1014415942486eb1d3c31241839a3630ec1a689d30912431c70285b7138e54140c1805b077e0dd44a48cb72a4226440fb8ff90451271e7288b411c922d2470b8b61013e346c2448e050d8e3a0c06989c69d073db46a08b4c9ca339245a48e1716c2027404f805b12363a0c65b82170be62cd41118b550fb643d46fc8b4d1662043c728963c8be7468c3f083f5068a1a442f94e839e0a468c34883c3166139f639a8e7b8d3e2892739c7d7269d394e2a288530f25392668d806a8ebf1d7c9214e45a8061ac49448b3f1ab5390e728936081231f843da80909c7305c42164e35a8061b9cb4a4e2b956210b2712cfe31872440c3614e1f8f9e031a70ec7d7018d37f6457937d239536ce3a48db30f1d31ce456834918e537de7f181a503423bac2cc80d09bdb03b432a45ef804a1d5c2f74db985ee068403b4db3845e08e403b816729ed36be7f181710d86474c0644d6b90ca204415c94b482bf4e7c0af4333956222c2180c7d51d1500a61808825104e25144a489b50666112492f8029124d354e2968c688c3f187c329865101ee20f47614b8581f22e126a6c74f2aed34e60ef83df026534d63458f6303b65d223d3c61b0d1622d4a158685039a1e9a691c0ed0ca531c64508c709a1f3aa45324021838e0082680c35d16160b1c62a8e908bdf204440a85ef0b3533d6782803499db18dc2888bb6814b029487b4cd58e8e4a02663c08d072d32161fb8dc698eb2ac4547426f8c361a2c7b6826f0ca90e46070839098df22ac8e587ad0f5e155ca704c45a29e28a2614caa306a6125476283b289271d443a9808c83ab124c0ea946483db1c34794414b8d2207b4076814a925b24b45534c0d8c72295a5f0cbcb0d9a2f52437c3f10d2250044374bbf96a6050c2418cf718d92ee65e78b2116b22b8c7d8893e91f31f4447c4bb78fa2428a507c68b1fbe045c13887bb1fbe041401a81170d8e1f643b882910e8e113480d90cf1da622d43b882910e8e2d9c3ec901b043234ec9d28477212a57cc14486c1112a210cb9d47718fb2188c45a874f2b1a218480d8d3b251e0862312c86110210326064822b0d7e1b0c2f68218819305bc637405d973a0d2c5078bd30e9a1d2c3a388ab0e66194432a8fbf01a603b4b0180c1066a189402e87870fbe527c936405d915a206403285cd00ba01dc5ea82ef085a0322312c8a5141e2f4c3a5874d115619540768335018219443638fbf173a1d2445682170ee223841fd82391f1a2f54240916d0c4a00d2507c747179e5a0445d94db11562b445c283bd141d2e16293823d1a6a19541cb852d14c5149e1cc85270739)) (q (ReplayFast.packedGroup 6 0x2a459c8b450f8a28344d1807900f6015c03e805500b200e470180a1013a0f04b1d40a980f201ec02b807d00aa016401c8e03026a2d045a287c504a6246c123850901521cd41ae8243167a27ec0ed8b3116921484654424780f201ec02b807d00aa016401c8e030f8a028404e80a3011222d45a6836f07ba28345ae89a32172085c14040a980f201ec02b807d00aa016401c8e030a121cd43df8253026a2d0448d8b45048622d46b483eb11ca076c5078b49022e08545a886090151090e5a6836f0a8a28ac5014135878e152403c807b00ae01f402a80590072380c4f38135133a01e403d805700fa015402c80391c06028404e963a826b1f145a2403980fa01ec03c805900aa015c123855b026a0d2412183e1167209e45a0827d16c2010c5b28449007248041d689e7042e405213cc43b16c21b4c21d827916c110ee2b98b3107c22ce41218135048e09ac3ea804312362d942dd8b4d0aee10ea2ddc04316ca1f5448d899f152a2ac43af8b3d005e29322bbc04316ca0f8409a88a9115a09ac53c87c921a208343be81d68ae70fdc263c91b21350f863438b6104fb1b4c13cc8bf04870f0459c83cf16c20ef4013413584fa04d45b0805700b201e403d807d00aa0f8209ac24700ae016403c807b00fa015413e8509026a085c12185bb00ae01f402c807b00aa01e42ad89010ae6266a121c7d500ae016403c807b00fa015413e8509026a085c123855b0486266c6b085bb098d090e1de805700b201e403d807d00aa09f4284824304f218940138b3884870ef413e8135042e09ac050809d050209242bb87530ea2090c58980eb079a2cc22bbc8b300ae016403c807b00fa015413e8509026a085c123855b013a028c3d9853b0aee28142b9cd61098f2d7c3f7427d87b62d842b98135042e022c59c8747098e09f22b9c08b16720ef41e9898512362d0213ec08b1672010c5b287d111662d143a3826b0142027404f827d04923cfc53c87b30a7615cc3af868b0d1e293c5a48b3112da484a2b9c08b1672010c5b287d111661d1c04e80a311b63d8c4398b410efe1124288920113ce281c2b944c780862d944cd89a11a3601ac5288b3d0ebe2a3c7b18b5115262d021edd20d168904d609a8b610da604d45b084c707b62ce209ac1350fdf010c5b24135848e131c59c805700fa016403d805500f2156c04e809f075a00e45a083c10f921f5448d8edd21ea2cc45a480e10dae04d4a2488e88f931f541238b3900ae01f402c807b00aa01e42ad83ad00722d045a687c916920f044598c8516621fbc21dc05700b201e403d807d00aa14242ad809d013e043c5a281330f9610ec4b547ef969a2ce4123805700fa016403d805500f2156c1d6803916821f245a488b3190a2cc41e0826b013a027c3a38a790492043c72147c98dae3bc410a47b5820a2d4201cc44907a600e490043ad80fa01ec03c805900aa20641d6874724211a7e0218b60898f131c5b0868780861a7a263c05700b201e403d807d00aa0f843e78e3b1d990f8672b8508848f0f845b282470d0e011c26345778aee2d123afd099042a1c145078b4c8d0f1b4c3438b608da71f345a2469f808e2d92343c3e116ca011c1234549891e59d225cc8b31a250be668d8fb4848f091c17c8d5516a90be617c8b390d3e15243a7826b1d1632d4b2742f990c22ce41f08b650a921d3c03e807b00f2016402a80570cba142434382f9097218941248e8b0d3f22cc8848b60897310c4050809f1336349c4e389e9167a3e5462a848308b62d041e984b88d0f015c02c807900f601f402a85490cba14241f08b651152378c7458c990a0a09245588625167a00bc4cd42f980ae016403c807b00fa01542a4865d0a12218459c83e116ca1d3c17c82490c4a266c51189c7167a10b464c81550af620447c4868702d222dc5a88b4d0c1e1c3435546879f1205a47c146258446028404e82810b771f2c5a242f980ae016403c807b00fa01542a4865d0a1209ac74588b316c241dc87742478e9e09ac57885bb048e0be4312465d905e0dd22ddc26b15e215246e7877d06e90f862a485bb16aa33848cb804316c20f8446045fba2fa4b4c41b877f27f216f4ab18f8d2cc516ee2a4826b00862d843e485bb12322d041f088be8b771d3c43088311022203c44988911ef60c542dd834719e60e122a4c549079e17ea2a4c5490bf71f545b0454980ae016403c807b00fa01543e790ef0a11131e7268b60893317ec9ec440f8cae1444b9743b187ce35c2172c3f901f24a8c9a987b50caa471c26342db87ea246c1a287e113ba3df41528203076107fe2cc8ab08377151408783c3107e36dc9b089c324c20d642a496d8810722cc3a3940b176e1e0c40c82170d0d01feba28d7a805f06ec02d8d1b087e23b401783c51fcd00be68d8f0d087e23b42db81ff05ca00bc4e389d3069a24bc4a2894912f6263c4d58f0504d61d7c512807f05b6020c00681f70812103c24c815a810707fc68d8f0d05ca10fc47685b7138e00bc4a489ab128a263c497897b13a60d3411489312c3202f40ad80830366385a03fc00700fe00241148cbb12625b0a0ddcd1b00d63c3421f88ed0b6e07fc01789c7069a41b434d8ff71ff21d7c51281ff005e346c786843f11da16dc17289c7125e25ec03589d306d210147c980bd02b606ec78b43dd8f8a1cf472942db83fe) (ReplayFast.packedGroup 6 0x2734535878d031e2c340038b150486002c01d804107c10f6eb1883d3163a29ac3c68007162a090c005803b00822c041ed83ef161a0f8668a918516210f6e580963114da2bf40058007162a090c4fd8af9139a268c01f803b007a0f341f043d394da27344d18007162a090c45a800b007e00ec01e83d316023a3c57e83db07c30a0c10b83b707720d4c01a901f091e2c221edc00b000e2c5412189fb15f222d474783cd15f90f4e53689cd000e2c5412188b5001634f41de83c11f362bf20c7c3bd1a79002e0058b29031e22f21b7c23b07ce0d143ee92f9054a0a7419294a12bea014409f8d6c864b0f9c3ee823b068a0a9497c846b18b21d2ca4480eb00a1063e005836e810322fc594400b8102002c58e891b161200fc02083e11af629b44e68b3a8103002c58e803f00822c0448d8b090102214c592818f07c235ea0c7c03f007a29b44e6818f27122c120c7c007162a063c8e5862326fe1c0458c418f86ba001c58a88b50f12351c4588755031e3cdc58c418f822e2efc0b8808d0dc64caca01408180862cb439a8007162a1e2401f80410f3a2994743890b121200d424186fb0e022c643118117295e2d4c592400b8102002c48d8007162a22d401f80410fb6145c01a818f1ab22c944178dcf21722bc43a48811102a218c280930d0c4631a20c7cafd16022c241e98a6d139a34f2040c08100862cb2040c007162a22d43c480811632188c08b91310d162be40c788d510ed063e0038b15116a00fc01e80411bba0ef41f58b09091e0ee44e48ec518f2279c6ac91d7164a3d0401a40818fb61c0404083eb01373cdc5844081800e2c5445a92f923963c6c592891b0e924ee45848ebd1609002e0038b150f12002c1928b008017001c58a8043165a1e240048b11022e2c64368800b12362c22005c043165a00f476c400980862cb43ef88b5007a1a2c6ee861b01360ef469e8b0906963b644e284490d8e016c470400787b60dbc020803f031e2c64307803d0e1a19ac51d8c791ab228dc5118d1b0102002c0048007155a010c59686cd0d461a9421d8fb511da209c412818115e510ee0c78b190c1e00f4020870d0cd628ec63c8043165a00fc6ac8a371446346c55683dc880f2c741f0c7bd16190f6e0c78b190c1e00fc01e8aad00820f6c596870d0cd628dc51d8d1b144631e46bd87990e7a0f7601c86cd1f6a23b435186a505ce16ac0c0931c87b722f40218b2886df2ca43e08b0c831f063c121cb291c462c320c7c789022e063c01f80410e0a090c51d8a3f18f227346ac8b25048e2be46a08483007e00f40208fd527122c045a98034848f1a4485b8db11611090e382803d008219a20c7c03f007a01043dc818f163a35ec5358a1b0e0a19a20c7ce6b0fb62ca2054c0391b6e44ac0888ac9121a0c441d5923481473f8c0b380d081430b1c15f816b02c2163c03b409f812624a204ec09d013e20c448c88fd10c220c43a7880f1232321c679409d9062246404e8043181e23ec2038ce119e61f742df878a813f010c418891917c623f4021845d1782328c03d8919212e2fc43048831013a2eb41a68521182a1cd499b971e813b11b447e407da32a0444622407b8086301a03cc78309fe328202cd74317fe36345f98e0b0149015e37e8fd480ab1b7c83f402b807200ac01d8c528073090c5b0809d00aa2d4408b80a1169a00e459a827310a21f8c051405586de2d940508b4d00f201ec02b807d00aa016404e8e03013e1b346858b44814736c45a040a1813a090c5b08039166a063c1de83ef07f22ce459880a116ca5d2c08b80a916a1028601c8b3504862d840c783ef16720d2c1fc8b31077a028c5a084490142279c4f289bb1a360de470080d3169240d47b6418f84862d8445a8039166a063c10ac68b03e9063e0518b41013a090c5b08039166a2d2408b8b510d9208545278a4d008628b468d8b651cce34c48aa8e0501a62cf42188b3906ba146a051c039166a090c6838b60813b00e459a824316c202740dc8b38813b091c5a6836f16ca00e459a824316c2027404f83db16820fd4051877309f62cc43af810f0786063c52740a3848e2d341218b611692028c5a881051af22cf2051c247169a181c1a58039166a090c5b087d91166028c38692691212293c4288cd113e63f843998fb887b7091c5a6836f16ca090c5b08039166a027c24783bf28ca0eb44f2810f03062cc459e8d370ee61ed21d6c3bf1939091e01c8b3504862d8445982471aca2d02123c36f16ca00e459a824316c21f64459809f075a336459c834b091e0efc050844913ce091c0fe89bb16a21b1c36b862311c22d221d6cb6504862d84347868b16622d24314810b16710dbe121869e840722ac8e582030f010a063a98dec84fb1fb432b852f0a5a45e46c9427982ca01da121c8c104860f2c5a0424384860f1459c4247813e028c38086cd23ce23b2121c24307a22cc2121c039166a2d141238469117a1f1c1218b5504764ca2123cb4500e622f4121c039166a1ee43e387c116aa2d646c78cd4826b322c11680f2807300e41ed8b60807300e43f740a9813a027c5a486090d923332050c449240100e609a8b41123601e403d805700fa015402c80391c06027c0548b39168a1f14050924b2d8214447d48d3516622d2408b80e116a237544f18e66814301e403d805700fa015402c80391c06))) (q (q (ReplayFast.packedGroup 6 0x22cc08b94030086229c40c8407292e14bc5508077119223440b484991cbe39a224cc035092a055445a88b32a0e40347e095291ba1101e15082ed07c222d44598117280622a445388a51f92194446488cd11a21a443c191fd22ba1bec81b86c3256208642e0859d039e070c6dc802522461394b1743e19166045ca0188a707c2101c36194970b8259f2203c8b51166045ca0188a7114a2a8446688d125f2101ca8c8fc90b26030473490490d75101e454852f0efa4d021f0c8b3022e22943c78235071a1ddca4b852d02ce43ca1c6c8a7114a4eb43bf42ed854222d445981171152229c452882f071a0bb4a01867b153e39a42c8807707c203ec11a80a302ce4cfca7b43e1916a22cc08b82a1114e20bc45282ed28062a7c73485910cf60e341f08077047e358c8e08169205211ea176c2a1105e0e344548239047a0bac11982f7189638e46b142a1916a22cc08b88a9114e2294150840710c6157c24c8075106a180c27d8e692b6a2054af3803527f24f9417682e90a12014c28b870307364d2c57f808c8a131f8444d88cb053913ee150840723ee2144454880b09f605bc9cc44fb8f2e101a24cc2a1080e47dc45981171152500cacb859110165b3c03b951b1db61bec235cf170069101e15088b51166045c45388a508d61264a0184fb1cd21aec4078407191113ee45282a1093252d44598117280611ac01a8495240a5b3ca8c80f719ee47ea24cc8a9114e229441a8afb10224e4417488972a6e2252235c8b3022e22a445388a529c6133c58d94b502d21b0c06481a12d9d0a861508043116a22cc08b88a717f22fec5fb8bff17b25c2c3de84990df652bc5329247121611aca0d4499916622d429b42a1808622cc38294cb0e0a22cc08b82a1093235fa150c7051166045c15084999b4a11ae3f091a30e4e0fd41a28df9165601446df42a1916a22cc1508d79006a1c144598da50072001c13b870511663bec45a88a9121a2424241846b154623ac21884272c22407c9ab849914ae32c4a258e2715c6130a24cc039000e09dc3b2904d0446130c5ca446b94b6299c3b2944b042e389c80f8b9304464d5a21dc7e323460fd41a288651655101e6b7802526210f8645488a71b6608e4117933f0d7201dc07880d087b71f6c6c790f287a700e40038ad717462e345e484e717fd0b0601c8007173e2f945678b8909ce2f1208ec039000e2e9c7ec8adf179a2e4408e8c10852b2ea45c98bb9182d09c622b9030848f4f748758b9084872d7c6088bf329e6382c3b341ed8c1e07b2104c3531781063e3a88753273d010653180408307079c08d814c81372b1c342408188ae410a024c20901d61d2c120404181d60e5a01fc00706223da42ef403d958a0e9469b400b94c62b62004c9191b6a1f3c6798acd120a0d0c7c6400780122ca40038d6715f1001e0058afd00122ca458688c1117a1f1c58e800707962c22003c00716421d1c3eb800916520f14580823b1b09002e0048b2900161f34586400b80122ca41e7808100132c340048b150016001c5908043165a1f5401f80410e0a091c57c80471faa2c02005c00b15f2001c590803d0ae62c2201ec0091b622c5201dca4d0e51002e005803b07862c0201dc00b077a001c0138b208017002458a8b11000e2c840248b1d0016181c01d803d01c204c44b48db7227901260048b151622181c0038b21007600f4290804901c22c0404d81b915f9026e588852100122c540038b21007601043e58575140a33741388e92801300ec01e804100122c74586818315f2063c584824315fa1f2c04d8b110a4215d450689731a71026e0038b2101361a2c4cf4243831e060c57c80071642026c459803f007600f4b3c87d9160243d419a82951621063e0038b210136402c0c18af9000e2c845868009163a2bf40c7868b162232cc58083eb004d063e0038b21013622cc6b48b0100122c3458e87cb03062be41ec922b133220fc69e4183800e2c8404d8b0d00122c7401f803b007a1a3c4fd8b010696063c57e83c10305063e3ec958483071f2c1118ab28137010c04d868b0d1e2be45968b11000e2c8448d80471612042c580409b80122cb40038b21007a246c0238b0916023cdc58c809b15fa0a4449587708137002458e809b12362c240048b1d000e2c840238b011e6e2c6431187d5116600fc01d94a324fe266c160818310c21d3c01a84772aed026e3e58b0c8013002458c818f077a001c59087d11166090c580834b1a7a272c4b883d311b6246c04d4009800e2c84045800716421f443a38043165a063c1de8b011a7a27140358035151e04145588363001212621e9c18f077a001c59087d1007e00ec01e868b0d1e235c5888af91c9e04cc07081df160212e4584418f800e2c84005800716421f444598d19031e2c640828b0523522be458880e1069a00fc01d803d0786393a0c7c00716421f448d48af911663464588803b007a063c519897304862c0407083c30261090e003808b1641063e0038b21252a002e0458b00800f063c2038007162a090c005818f0f7243d458888b5007e00ec01e88dd11b62c341de868f0f8a2be457e8e8f16020a561a58abc831f001c58a8243116a002c01f8041031e1ccc39e8735164a2c7441783d30f3621443ed90b91126237414a8129011243d43bf87812ac62bc4409418f87b658c41e98b1d14da) (ReplayFast.packedGroup 6 0x133c9bf8fef062236242af83c306960da446488cd0d2a10ec90c823f171a0cac85c8253009a1f14142899f17ee266c512822312aa1e2a02bc129008622d483a88b301020da41a582cd00da305c2bf80a517022234028896b1bb6015a052c6912e862fcc44680a528820164288873d2e1a306a2bfc04300da0b340408129116a22cc5f28c170c1e0da483a85451f3e30442bf91a312d50f6e317869116e22aec03e406d825201b4166916901020d2c45a90750a8e12ac45d85af0cd60e8408981110622157c2bb874107b519ae040806d059a16bc307834b115243c401a866b143227cc5108aa324a519ae30788b5025241d44918a3711e219aa491c60f11524aba2d7c6cd059913d615e807686f729244e241f98696183c78d83c3024e0c4c1ed9241146e1cd468d8a2307b901b6166860f025222d483a88a90d9a43c401a806d258a3a5a036c8b3059a2b8c036862f010212ac09488b520ea2f7c03ec6cd00fa28dc6688d1b149e23b43d1892280fb0d2c36683db0c1e45bc3888ac50e0e04441a58d41062200fc1d2855f137625742bb81f924f60dec22880e680db0204166860f069612ac0948043116a41d445997430b5e2b8c5f68bdf07b601b403e85d32bbe3a4c9c584f51a823e44188803f137633443888ac50abe380c1d28577089e07e41bb403f949e00fa2d7c4ab20ea16bc30791690fc658345eb8cd11aee35047b481af093618923f1c07d0c1e45a41a5854707b6174c6ce87410aee3e4431ac3110abd16be307812700da1a548d1897887b7183c69b8a2513e6127451b8a4d062600fa166c081095604a402188b520ea22cc6018c09059a3e5cba18be91e363a9460285d31d2614446018bdb1d565c3460042cd825222cc6018081116a41d45ed8545059a30043ed8df916ee01445608fd51bb62e3a166c1291166300c5ed8545116a020483a8f9f04e621443f182cd171e1a444ab4081916a04a483a88b3115222940408ba50b5e5cb41ed8c010967300c39a8bdb096615145bb906104e628ec4288c790fc64f245c745af808604a40408c091166300c45a90751f2e2fa44e88a3719a2337468d85ae810302044ee40a98aee157a040c91b07d6183c0948043116a41d44598081182e1b340548635149a1cac6a095f703a628d231ac8511166010c60b86cd07d604a445a90751152229468d8a2313c61a8c60987f11b163aa46058bed2e5a0f6a040c129116a41d4484891b07d6183c0948043116a41d4459885101022f9479a86cd13c629346bc8d41006a120c22b863493c71b3409488b520ea22944efcd1b14464e1a040c91b07d6183c09488b520ea22a44528e071a8228dc2418495144600d461f80811ae2115c0aa900d084e1aac10282eb059615ec82749dd8c1e04a402188b520ea22cc45488a5175e2ea43668b9f1c0e350451b8495144600d43518fad04e6277c2bd8bab10a2116c82749d19806381c5ed49c7a0762f124e1cba30c1e2e924cfcc3717f126465d18b9f12be2daa16ec2dd108923565228aa30d4a1a8c78b88d4931f15d41c6497997162dcc5f38bd712bf1f144af49758a920e3214ac295181525ae4a68b9892bf1514129810f079a270c94f8a3f113e4bfa4abc735114e29249e1495195ae2ffc3e18ba2929b2ffc5f28b8115822eba0ddc2231ac2346c02d922f06f6101c06a857681532fe497b8c02800f001c0544039807206ea03fc007007201fa4a4c03915d1251e01c90868053001c01c802889e3001c27844c3800e00e426149458072001c6a443058072001c18245dd800e17724a1c039000e2c3a49fc039000e24fa49cc0070072290a0c4c039000e0622273c0070072139a2e9c0070ba524560038039122924be01c80071cc1243e01c890e924f00e400390049247001c73b4901800e00e495c47c3800e00e43e146ff800e00e437f48d580723f5a086c039000e043222ac03908a923460038e629197001c01c89ec89ef001c27b44538072114a1adc039000e0d6a422c00727451fbe00380392d511f2601c80072c711ed601c80071ca91ec6003803925e51e6e01c94088f3300e4a034797800e00e454145af800e00e42d7478b800e33123b8c007264d1d7e003803918811c9e003917e8e07001c88746fd8072433236fc039000e32fa369c039000e441a35cc039000e456a34fc0070072335a343c007007246ca312c0071d3d177e00391d48b77001c01c90888027001c0094593800e248a2bbc007124d15d60038c4c8ae7001c01c8c348abf001c01c89508a9300e4003894c8a37001c01c89568a13001c01c8946810b001c01c808489f700e4497449980722522031c03900c5101e01c894487c300e4628438d8072386218dc0391dad0bb601c800712850a8601c8c76846727441e94129854204a442282a1114a08cc3ed877e84670c6c09482a1114a1e3c11c805304660bc411e807505da22d445981171152229c3bb852d0c92193c1c680d1159a232c1f090450c56048a1f0c8b5114e4dcc6fc92fa871b22cc08b82a10a5a04a4452878f047208cc11e81711ac50c6e09482a1114a1e3c11982f105da22cc08b88a7071a1ddca4b852d0182194c4648eb082530bb415088b3022e229c452940307c21e3c1c68777292e14bc29680770f62059c0b481630ca608bc46488d1063604a4254900c87c30a8417683e1116a)) (q (ReplayFast.packedGroup 6 0x9409e8293010e0d7489181cf039637d4a7b86c529ea1b8c22f850d26563ad4458864b05d6015c8238681077a2304a06408785260704012816f0c3a021c372909d1bea38942c683fd08ce439a043c293027a0704012808702de024c05b81210df6073c89188ad025104e636382131f8104a609496831b4a242442682630faa33c2090c09302de0a4c05b8145025204f404381c1004a025430e8df50d8a53d436386e71cbe143409081390d2207c40e88483121656a442887d5205504e630e865501a6089c0948da502da1f5495e412182421a4409c81f5244a08ca0a2c61d1a7653d4a1540b7852604f40e0802502de024c30e891d028a34ec6fa94f729ea1b1c17788a9116e02dc06382f3085a3fec174889285e70a4c0a2813d02de18740498d3b29ea37d436382ef116e031c05b94f7123a0bcc17d889285df33e4083811b2d0a30745e98bad2d1a3bfa149c1c10c3a0cdc2cc8755213a500c15f95b505f64ab20a2c13d281a3084460413d83820094043816f012618742508dfb06fe448c45481451bea53dca7a86c70dca1b8c22c88f705de0ba409e81e7037e18ac344829309c6246c34b440198320f145d5429383a60ef426f829311b22b32149c29304262a9c52888c129861caa09ec4a11bf6021c0b781451bea1b8c47b809929ee0ba41bf86e5012a18743628e5f08b21b1c0e080250126448c1a481d11dca138408383bd027218ac46b80510802387414f8249027a0a4e4608c1c827b084c5518ec5076d04e609e81390ca905161bf84a11bf60704012816f0c3a070c149909d1c4a163432b865107fa508c47b807105d23d1c0a284e085270704012837f03861bec250816f0126448c45488ad1bf6021c04a86c70dca500c371845911ee0bbc1748ee509c214f410682930c064d6229ec1c309c20ef437d853d12363edc70e88c126a914f604a80b71236031c9fa437f894207040b7861d0b3242749eb9403057e23da109c27711d107060e0816f042653dc15f8df515624a24250809f00ca0dfc45296b486ff05bc1098df50dca2ac4a7b928909420dfc48e81c1057e027c17980650c3a1b14458874f100e031c449437f82de084c6fa86e529ee2ac494484a103820afc04f845f0396120c30e8129094a351c06880d3121a089ead08db112a1084e0e08ab10c3a073c0e686b10a7a42720e0cab102de025430e965d039e10bc6418213038204a445841c18c3a2ac404a965d039e1ac40b7842f1906084c1059497200e1c5c37d86571162348442882270ab222e40e086f4844f37ec07c96852d15070637d87d70f7218740b794970cae034c2188087059a089c22e955503822a8c45e8299983a24c460741c18f72070490b4227859a2434460968c83831ee44dd837f118a089a043c16f012a18740e0808705322ac42d79289085e2294a0194f7213a073429e859d19061704102878e8a7b05bc21492890b2211ec6fb807685330a644178c4b0cf60afca0142998a5a1d2c01281c1010e05bc049912306ba0a641fe94f6853315c429e829887fb0094049861d28060b2c84e8657255a163423381a1284612020e0c16f0126187409487590382500ca7b909d039e0ff432b85af0b1a166403b82cb03424ab22d7c75918d2320a1fec61d0a5a31a4a4b41c1825205bc30e81c10a5a2ac4634956f2511070630e81290eb205bc0e09289115a0d742b887df053338c43c282fb0cdd070630e81cf0fb619aa043c16f039e53dc30e808707fa19ac063861d039e05bca7b808707fa19ac29e8655094237d42d781cb03820a64a2e869687fb05bc0e794f7039618743bb956f0a5a20bc558948f01a10a6614c97090aaa2ac2043c16f0942073c6fa94f70b5e1874325864f0cd6031c043853d00a60ff4b7440878c3a05bca7b8df50c9e19ac32586e7010e3d1c3158c690f42567a335c0950ae253643a5965c8b5f1b8c995823d268e3ba43278ad10a7a1e0a2bfcfe302e21b0a26dc143268a0afc0b88eb488774e7c068432d904620841c642e58d561a9c3c586cf080d0b3683b9705172d0326a378682814b18740644081846a49aa03ed159271e0e32036cd5f1b3d015e021805700da233c040812700da010c02b8129116a41d445982cd15962f2c5e78be10c1e01f45e387e311aa33444e3407d8252015c1668bcb15960204093806d116a41d431780a5173a01f45e242cd9b6201b2052c0810d22010c45488a705ca054a040c057116a010c7e0806d025241d445988bb014a0e3c04081f99b621b345e781f91739029602b806d1b622dba040c36900da015c094810f071e36c45628cd1194d01b602b8129116a505a02bc06d07ee22d4021805717fe04a419688b317f22fd483a88a7114a3c5c4868f1b121200d42418bfb10a2246c04084312846116c4768833209e2a742bd93910b7a16fc4f784db0d4623343288f96810322a44528f95057e345c21484e5201a079c82790e100ed01b645a8057025241d40368ba307d6246c78b890d006a120c22b92551e0501b645a812900ae2fd4878803516ea0f0c1a5836911662fe483a88a7114a2f6478d890917f621449bf84cf00da468c11f8b8d217201343e2899f17ee32cc1118a4717ce3b9c4cd406d916a04a402b8bf500862ffc878803520ea2b5c4598bf9065a2dd45ec890910a2243424188a9114a3c6c5fd8f95054e) (q (ReplayFast.packedGroup 6 0x2f2c45d807b1812011c601810b01ae3012085c8530215035e1ae801d009e2fa402b902d01ae0ccc819808d1b6209bc5fa40d7a3fe4dfc079407d80ae351c8ff937e809f22ec03d807d17ea41d43178f9718125d0c00e8c0100de2e3c56d804f174a139c75285d31ef22ada027c07d17ea41d43178f972e8601bc5c7801d1802295460187bf04a6013c5ed407d981218bcba1801d180201bc5c78adb00fa2f2c27383c7174a295460187350f7e5a949bd8d0d2d36216c465407d981218bcba1806f003a300448d8bdb1f52096452a8c03062e3d9422b85b3027501be283806f2e8601f2037c06f16ee02ae3f080de80df015c0558f7d174a035c60183c3003a300402b80ab17b6049c03e8adb00861f846b28c0921ea2f2c36d86dd17ea408c0ef8039075a2a745258969091612348ac806f005604ca06bc0ab0fb2402c11640ab824e01f436380d701562fd41c4d3390eee3db2055c0ab174a035c1c1c65b003a300483a84b3071d035e05581b9174902ae06b807d0d8e2b6cba58f6d1812034c48d87c3179501f602b807d17d202ac3f08d65045b43d41c440ab81562e9403e8be900861f8448d8c09179611247028aa91276037c5bb80cb1b79037e02b83f91b8d02ae03e8be90cbe02ac06bcbf512360e3a055c0571ef901f600e8c0100fa2ddc0558bdb0a42141c604862f2a1a1a3c5fa8f97292236c42e940ab97b6141c604891b179602ac60181b9174a38145518a2d00fa2ddc1fc801d1802015c29094910c6e1a3c06b889d130102ae48d8bcb0fc2141c604807d16ee00746008adb0e6a2f6c6ff87bd104e20940558ba5202e2fd483a8eaa815714847028aa314b628b4655821d0f6901f603e8507181101f65ed80ab174a0074600805715b635940dc8bcb18061cd46ff87bd2d36209c06f8a4f149a299c68d877b00fa1fbc9d7890b10ba152206fcdff104e1ef439a969b03be14846a58ecb237608b432080df071a4dec2a4422d945a2a8c3e487ef1ae902ae070801d180222ec5ed8f55015601ec604410d80ae3592055c057145a2a8c6b28e051795007600e80ab12362f2a055c4ab00ae2b6c2838c09019602ac0458ba51272242c1248851274902ae3ed80ab021a2e3c2838c09180619d480b8382821712acbb040ab8a0e3024085822d011602ac5d2422d8216141c0868b8f1812300c116838387062e92226caf126910e0e2558adb0196094c49c422d980612ac3ed805701960e3c5fa861b1a3208b44568a6307063c42116c05710dd042e5bb850717d25d0c604810b174a18a460187db260a141c604810b174a04345c783df006e00d41ae84ab00ae032c6d88bf52466472c3c9410d8fbe0434226822d174a0fbc11d84b900a218a4ac544b9845a2e9411d810d17d22f6c3ef850718122b6c7b5808b17ea3e5c60190750a8a381c6a0916921724ed46688491180a208c4a1422d8fbe08b47b58674845b04342838c0915b617443e1410d80ae4b440288507181202ac1168ba481572ddc1e484ab0196015c56d8369069604345fa80330d16478448a401d8a0e159460184b916ee02ac5e5805718121f6c46e869f174a0fbc5c7888d17ea00745ed488d80ae1f6c0558bcb0972302434f8ba511b615946018b770792123c87a8a0f260a00dc8e5803506ba21be91987939b52301234fcb7715b604343e18bf521ea17422b2c0ab1796159433acdb117e9159645d807b01561f4487a8be909722ddc5e58c090216011c5d244b98aca12e4601456580ae57b45c780ab1796123c56d82530a0e302449c8ba50fb626e2283c8bb00f5087e10f838c8973282c34789968157015c3ed88dd07ee2ddc6648ba50156300c6958b8f11762f6c25c8ac121ea2fd2055c8bb015512e625c80ab180512e660380570a0e022425c450780ae0fdc89d44b9980e015c695807b2e8630245ed8be9171e1f145d283c10696094c3c48b770ba21594560804d1c9e2c8c10b8bf5020e114401984b90df61dbc29d90b9180a214c39e85070f2617f434f44b99e3642e460240ab980e015c69587d10972145c01a807b00ae34ac3e884b9130a0fdc5bb8ba50e8e02ac87a8bf520ea29e412490af1fa902ae60480571a561f4425c8985077a0fdc5d2834b16ee1d1c56d8be92e86174433a8b23006623e4228844f18d2315c6508c0503e6085c0558ec90e0626ec1c68aa31479201eb9c8ab08fc70d749784475834611d41cb47a18e8e5d1c3c0479f879a319a3c7c6a5144628da004c84100111ddeba892508e83172491b87a6825f3db499c80d3025e4942391c6dd0e551b3e34883f10b5d1ac67b9805310dd1aae38e974e8cdf06cc352466b8c361c8a170c07505c1198e1af89668c9f0fb4a3d453d916e1e7c29e462b811a194a2d7c0f9170a5114079453da90222c2293c0970126463a286d0f52e96346448b83fa841b025c458820d258110d621a8c0089bf043c623831288b314b45584135915e04d21fec6fb0e02391c60343938aaa2d3a1bfc0f907da08ec29342f393822b34bae860285d3229c17480f2825314bc094422d845a3c3a177c749101d0ba612e9264852701c4b2c82f118b108ce3a38057166d08b611d866307de338c3268526844f22aca1480f283eb0e4c3c241c181ee069a0b6c74b0e9a03aa094c8430f0d0486571885315cd02de11683b0810f1874049816f0382) (ReplayFast.packedGroup 6 0xef41f88baf27060d2c0198bff0c3601a460b8be50f9645ac02d8ee7160e1ccc5e1833319822492034c34b06f6319a019c057190a233a00bc033002e3f02019c01700ae00cc60b87db1aca246c6648b9911ba0fdc4a64033821a2e643a387d10066007400b8bff00ae33246a28df9175e29e43138b810492137a019c03300d2305c3a380570fb63214028801729aa187404583f506723c5c5e18a8f027a2ac4a058620811701a460b803300ae1f6c6428b810c3a005c5ff8b99079a022c1f5825925f200d4ae489d906a648e2045c7470fb6005c02b8a7921a254242968c7480d300cc02b87db190a005c6b28cc912d500ce0829553002f1f6c1b380170e8e022c034803302963d8c47c868b1942315c10397088297005c045806917022ebc0f7814b17aa0d7c5f941ef97aa01a45c0801701162ebc00e81ef07062fccba191be870701a40a5c68b019d01a600b83670d1e3d8c5ea80691e6e0072034c8f90d1e3d8c3ed87472036022c02980570c461d7433c9165008a052c62b401786ce2e6402b87db17ca305c3e280690d1e405c85b8baf17aa56cc79b8c1b18121d244179013002e0d843ae8d6b043101a65f283671732305c3e280570fb62e041c1891b199243d45d7825317e6045cba1834b00d2013c3048217148242e439e8c1a86cf015c4a08d6506ce0e0e067868b022e0a6a1b3c0571aca250404580cf0d165714082829a86bf04149b18034863b0c74b2743178e9614043bf430186be4df20ffc8432c15076e0ed81032b5e01ac02b81ff07d6246c7be84c70112572c6bf94d10df6534c4298f671e9241d212cc05706ba115c9dc8ad1111d07fe83a806b021a187499181032b5e01ac02b86fb2b96145c01a81ff1fd208b4a69891b211625f43e595b118d62a9410986c7187247f2116cfe900ae1d1c3e8920e83ff1bec08195af0c3a572c28b803529a2214c12981ff29a6242c24180570eb208b466d8ab10a5a093e3ed90d2845b22b411641ff8e7a52bc3df928a8207040c0edc06b20ea045c08280350c52071608685168207040c83a806b0c3a07143a78057008e35943ea8de306ce08342ac41c5806a41d403580570df6234c66484d8820741d403580570df6041448d81c48123269c2b9406b80d641d2041c0db01c6263a035d5a100ae020c01a81030fc20244023932300d6271459d8c3d049221447459475109a56ba048c1030fc2020c01a95a1022e037c048932300d6279438293068123040c3f0811701be187404180352b42015c37d83ef01220144a018f0f03b640cc73f94f72b7e57ccb6d41dbab5e21347434103810600d41a995a12b96145c023811729a23e044e28d1b13a6187424486fb1bad020e02b95a1020a040c30e81ff29a21f5402393230696076c06f80830521076e99181db0faa568402b95cb049e502c119424f877e0d2c224848f29a609dc49f802d1bcd07fead0848f00ae0414ab581038c3a021c37d91c123ee351c03a88352d8a31b408184db02e21b1c99192891c0a120c5518ec5194a14740838d7283b7015c37d81ff2b5e41d40ed8035038a04120edc4052c5256840ff95af0912076c02b88bb06a6093cae58f7d26460efc0358259138a2794a688f5d1efe4aac6a783a104ae157c3e189630e0a450c60f424f83fe56bcad0843903b6015c1e3825929a22aac7c0832b138a093c4494259880a1d3c7458f7b04922d2c8608375138a093e40c92ce83ff41d4ad0848f03fe4c8c023957883ff568424781ff03b6015c1b487bb2466534446e84ad07f508b63a581712d5d07fe83a80570fca07fc08b8d7d141657b434a41ffa0ea56840ff80350912015c3f281db11ba242c9198851109a53446da96570e8e428434e41ffa0ea015c3f281db2b421bec082861d010e123c0ff8097045a242c919884d29a2502c54d87590c42104a116c7e510ce56a20ffd5a1091e086419d8ccb2ca1076e382907500ae1bec3ea88d3022e59c40e2c0870c3a47046a391f7106a0afcb628103102638e49c893cc83770e9c6bd415187d2516a052c61d0dca467c0b4929303fe029209dc51f071904ae2a88f9881fb11b407e890282171bbc6c140d78dda3e343728467282242ca065c26927ca2194408407b837a07140a8406f84460d2c1e08377152e016c41385dc805301d41a182bf0bde54f200ec06f005200d428b804f17d201bc02b801d16ee1a44358401d803a300445d807b1812011c6018029006a01bc5c78adb01962f2c75e969326f60f7c01b87090e161b6c36e8974819700a401a804f17d2076c83e4029917601ec604804f17d2032c0148ba5008e076c1c18bf48053015c0278be917b601bc5c7891b21162ddc026801d18021f2c45d807b18122b6c11183d901ae042c52d899d13762b9414182871f0a09240148ee30602300a085c04f17d2035c3f280571236422c5bb806f171e0f6400e8c0104462f6c02687cb095622ec03d8c0915b62a8c9398ff7126e0f844d98a7f21f6266c4d08d6112e21e34572810b0ece144469a8bf520ea3504139896f062244d4369885e82170f6444f873b0375035e02b891b21162ddc0378b8f07b20074600822317b601343e584ab117601ec6048adb180a0ffcad88a6114b604ac4d184c3049e3fbc14389090e122112065c8bb00f6302406b8ba517960074600806f171e2b6c065893e81af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e1c5e28bcf1596239402e801d17c21c046f287e501be2f24307903b1aee350451b8a3b19a206b468d8a2318f2293c3d188ed07ba09443b840df80562f3c5e28b870f8a013c5e3861b007101760158bcf178a2e1c3e2804f178e187401ccbcf1e0a00d45c3804f178e0da402e80df179a01bc227803881bf015c3ed925680bb2e1c5e782530782015c5e891f91ece1bec0ed8a6d0d062734545403987821cd4278402b978a013c5e38bcf15960da402b87e101be2dbc19a834b03f2007430e805d0d8e1b6c36e83890ca6076c5e480d30a8a00e40878fd5273a26dc4b48257093a2384098844f1b1200aa02ec04f178e1f840fc801d0c3a2f3c1b48323061e017471a865086470d2c5e2804f178e1f8406f8b6f06d20cd45658bcd017e076c5e482730a8a00e442e939d153a292c24e92730ee223b2187c04f178e18741a58bc50fc2037c5b78bcf06d20cd456580570a5a0c3c0ed8bc9207a151401c8fd518d24e7454e8a4b04ae2f4424e88ed242a1dc2187c52d0c3a1f8406f805100ae20ac1c49251156231a471a9403167e39143ba8341028a0c8c14f41f9809e2f1c02b87e101be2dbc1b488bb0e0207e481e8bc91b4a02fc30d8d532e910c1e247893885cf15dc50942db9ec259aa14dc7530ea203acb0942879f221522057c0af0769090e408936f112d082e29087cb2071075e3a387d100ae26520e2c34b091e11f20d5c43517ed060602b8747090d013e3178181009e041401a81170dae015c31485171aca40f4b229643092a01ac5518a9d1552242c4a089bb0c7224ec19a86df228d060638086090d3606ac31786d700ae06040e286370a225c346d2808902760fdc1838f1b061d07160d581810c121b5c0e2881919d9071638083111212243430486d71f6a43fc54e85db13de1a940d9857312ee3c5c31d80b102fe05620c0c7010c121b5c5148a2d13de2a8c47488ed05ce1a940c088190d4616ac2bd890d12120c440d988510fd2176c177855a8357071400e81ab0e02182436b890d12123c5c2418851006a075c5148a2d13de2a8c35186a511d2090c10941d78e023c5c01a890910a2243424186090dae075c1058a4515461a8c35288e9048723b42bd8155103210c476a420b8dae1c0448481d70fca3fbc188860904162f74605938b1a4a18dc2b985131422289c2c286a321fe28844148aa705ce23b2105cfef0e020c443048f71159e2f7c39a8d250485075e79a8f7129c906ae0e2801d0e0218240d586d70f120a1c0eb8aa3153a27bc3518fef1e2e3cbc48683110f2e176c3f8855f13e6317c49741d792361f5402b88e90426206408688611d1622440eb939104c6082c40942878c5e18a20e2c62f022e18a40d5862f020a071401a41ab8c5e1b5c02b81ab009e045c0828287006a57bc5548d1b1a8224ec16d829b179a2fdc1a991430c462de4347916b077e18a45d342db820a57bc01a811700ae2f145ec83532286188c5b8868f22d60efc3148b9e85371b5c0d5804f050e2a9c5288a9d0c722a8c516862f020a57bc01a85210a9e58ac7f686370c822284306829b0872102c204817f0616056c4bb8572853718bc0d5804f020a57bc486806b2c561b5c1438a9d0c722a8c4dd8035022e1f5431496430a2e2e7436f8f6b21bd06ae36b86090e0259dc8dc8f711452337451689ef149a2a8c352872b11d223b40d582e7121a0c442588acb0ee10a1e31788ed022e04143149642848713dc2af41ef8e9e38da09dc057123644ea067c19b03e1022e304839080b33ca422a403382d610a200bc033011604ec3478017020a07ba00bc08b02761a3ca6a80332b2a2ffc00b8c1117ca033c5cc87cb17e6015cba180591d5614ec60b86290faa2ebc9c18de30696090a09dc01718222f940198bf3019e2e645c08cb3175e04ec31481168277005c6088be500662fcc0678b99170232cc5d78e0b003a0a6cba183eb1ee228bc63586291236305c4f08ca9042e35c45e140cf802e015c067805102760b6c14d413b8066033c09d8105021a18a4ae2413b8066045c02b8d650535033e045868f0275022e0458287019e1db45cc40cf80660ce4082801d06be033a121cc11183653cc916824286bf0a1c04583f712361f544714339867209ac67a4339850e00cc3148bae850f015c1438b99067246b45d7433980662fcc08b801d0c12005c6088c1717ca0d2cba194ec850f00cc5f98117003a182400b8c11182e1cd40458e0b04d6094c1438baf29ae0f0423c42878066045c00e8057195e246c067cf3717a9022e5c080cf01162f920f7d1670069022e0198bf3002e304402b91a31ee62e646598bae8067005c5f281ef00661a2c0458389019e09663a08d3483df005c608808b182e1cd40198b8117fe04ec5cc8c7112bd04ee02b8c608117005c608813b1732022c3e58be482971ec41c6413b80ae359409d413d8bae1524b20408b8faa015c09d8cc901162eba09dc033019e1a2c7e0408b802e3044111834b00662e041e687d515de015c48d90f517ca2ffc026810f1566469c124824b01ba3a2c60d94f30116298445187671076234409d408b97022ffc087834b06d20f344b989a304ea2734099828706ee29ecab840698cc60232019c0ab00ae361c019815317aa2e6460b8253002e30445d78b3b09fa2f92019c7d517321a4400b8c1100ae32146e38bd52406) (ReplayFast.packedGroup 6 0x41ac20a81d12e921c6220ac05709ae137446f427980ae00a48338005018a0afc1708429034a01dc66d880d0e9e40b404a84172c06192c13c85f10829105e079852101a10b8600280570052419c66d874f101a03cc81680c5058a0afc0b280c102d601dc10c851d082e1714170441780ae00a48338cdb0e9e03cc81680c1000a0afc0b280770a3a0b140b58219101a031432b85c305c31574137c7190bed031616282bf010e4704a0182190bda4ac42bf84251a650016014906700ae001403e88ad2dda2ac203ed02d02e210ba002c02920ce015c03e8005014b40b4060842e800b001403e802920ce03cc456835d1562205c28086510d223d1c8ae870e800b01f40149315018a001441e86f6800b419c0028811268a119ca1188ad0eaa0304835407d814a01f4062c5cd0b7e204a03ec029014a4c5403e40a58052419c07980570cae354c952407d80ee133c014807720ce03cc456874920021bdc9528656805300a4052842300ae1084816807d01e605c40608165038e3a6c7c48813210a166c98685bf0cad00a602b80a5084201f4816817101e636a40b280c10846105c209888f10c635947c492a50052204cb878656814b02940628e91058e1d5c00e826f08b6231c62a426f818a02941638757004a42149c08faa818b029402b826f018a40b43aa841f05c2129474d88170a0a165438e942a85c3029484940df80562e72062c04304de421402b80f3156203140528483002e0b84262868b094a037a262c10312190b8655880f301da141c06882e103961204baa426f81e60294241805708261284289833304de1d3c2649423098a26342c58d1502461c6466582788a27104c052801d00ae40b43aa8595083e231c40b426f814a50cc250841301e6015c5588c69066610b43a782bf10062034404851301a21484299826f024514ce34885331fb51486079851d02461a448e485068a3b1a2c67d451380ae03c4b01807704f2179c2f885130c961052289c0570b9e193420acc7b0e3109e66ad86012d65031602b835d205a09e422b888f1d2203144fa427980ae120c13c88ab01e63a442308ccb1a0109e602b835d205a351c9dc8f4113ea03440e582791d36144c15f841525ad144e75a881327e64d1213cc80d1d6a4d142df85bd0cad029602b861d1a8e029430e8413143a165c37194030d8a508c15f8279085a22b4b7540a580ae18746a38087090642142538e9b014a37d436185990666141c3a7808707121c7a052c0570c3a351c052801728065b141998dd30e9e019483886af121a076c3458b470cfd12060d284808a0f03cc3488d22875f1efc1d744fd95462a9c6688a51158a5d9227bcffd00ed13c6073837c89bf00d45e044db9f8e24a217ec34105f909f632b827d0a5e1df4b3144b587c2247a13fc811101e4e44a49421f8eae4f02059c491275e1cac2a784b50a92087c13f40af816602ba26ccad10eea4fea25cc8ad14c60e1c97a44b381f25502258c013130d12363a5935a85cf0b9c2c1448b91fe23cc00282bf1f19121e10e857688fb0d442bb4479916e1eb2237c3e11fde15ca22cc7dd1e9d083e107880e88ab126c6ba424188ae0d741cd839707ce090221ac7b1187901b648c846d00d90f7611a92de870b11b41c240d78dde035a00ec01d07b90c9e1a984391efe41a420482491be5006622489390696006213cc327039e17d410c40a1858a0afc05082190b164ef413c4413893e372a1fcc16508510fde41283e0825b03cc09683a6803b007460383f7079e2e3a1fbc01d07ee0ef460383f9180208ec1e583d117962ddc0b6823b003a301c45e87b91b090fe600e8c0707f21f1c5ed43f9803a22f460343f7803a301c1e28ba486e31d941b888ea87eb49c41aa83b28317062c22943f193620cc21eec01d239d0f661f980e902910efe38c81d0876b3b3c9d240fd87ce03f21d6c86111290e9e079862a814b23fc37280a5156236ba1d0ca6316150e3e22c8c7284b309641c440a58dca029447a867a8707293c5518f690e5223a447685df0b621e6a1bdc74f27710d9e88c96e484af095c24583b281fb3e8c11d895b25024fbc3c188190b9622bc53195910a5a140427f80d301fe01449a58cb90d8603f48158851295217648808cde82db05b4a44435f8696498a19cc0f502da3162191c14318d909461f98fce818f031c191825125990c8e128885108da33cc22e93570b8a39bc35e952c818f010c8de891910a20c8c063890519e60ce49a787dd1ce25392063c32310a6360c0f480c6864711bc02191bd12320c8cb51833919e601dc482884129ca44249f08ba88673246419c432392320d141f98ef919e6211c47d40c78086246442883232d460d141f98d291df2120c67985c7018e33fc6024323808646f448c826b06460ce6423890508da11749ab8f051cdd0c8e135846f123233cc03b89051082539488493e117550c3e270888709c9094602191bd1082539449a8f3483f300ac027805704a222ac45781f919b647fc78b803526fe3692128c02b009e015c0fc82510df6076c3418389020e24aa128cd99005507e608b857881bf086438e868327b62cfc32986551bd608aa02ec6db0f4900ae5e28bcf009e2f1c015868b179215140ed869116de0d645b78bcf15960da451f89cd1b12242419a834b25563f542a387910542184c71e402b8056)) (q (ReplayFast.packedGroup 6 0x404d894f020a0d7422b901f111e584475a842704e203fc0ca8175004203aa052c9270ae5026e0218017009e000403fcbc7020a3cdc00e4039863a51cc2154029915e1c74002c0570cfe1dbc3478dee8003000442880050052187403f80388053015c6a38029013600040b591f680ff50cc627402980ae00a46a3807e805300a404d8057205a109405293150189029605280c5907a00e2052c0010ffa001442892931ee9026e02b8d47000200a404d902d06ba02943ff87fd08560bec03280c50a5214b403b88f7048a068464c886510e621d4438865304d2237471992b2818b195c32881a1177900e600280390001029602b8d470052000404d807f80fe0314625407f800a41d46e2800080fb39e41db8a81179100e600b81031b890016000802900ae186c6a380050072059404d40398c361a2c7df807300ae14b427f87a70d0a19fc1b0811b214d001600280570c36351c0008029007201dc28e807d00fe026e5588edf066501fe02b861b000a00e403b851d0002214481687550a52163c1ae812b2bf63d1c10c811b1a42356a03ec0c1205a1d542c78f568073001402b861b1a8e1a2c01482bf007219447b680a5115a2ac428095b48073015c014861b0d16001401c8465057e01d403e92891562312c37b407d80ae00a430d868b000a00e423282bf00ea351c20d807d0ded00e615f8427085622b455895b51896141404d40058c361a2c00080290ffe4c842158f8900e24c5455040018052015c83380f3000a0afc16280c5003a0004456835d1562106401c868b01be206409180771f7e14b427f86850cfe1e9c0e680f70cd601fc3638f8d0a22015c00b89411f6a2bd414a8aa3023a35fc39a95268247173463240df901e30bc2c78fbf00ed00e60028001084a2ac445680570052419c06282c5057e03cc01c880f185e163c2ca807700363efc3488c430e3207440cf819b0cad00e60028001084a106455888ad00ae00a483380c5058a03cc06f801b007213fc091848b107a1c6432b826f0336310c0e8412380022ac401c84ff000a0b1406f801b03e2109445680570052419c06280f30246195c32886911886033c1df412380022ac401c84ff000a0b1406f801b084a22b402b802920ce031415f80f30b9a048c03b8691033e070201cc005058a037c00d8805103207c4000842508322ac41ae88ad00ae00a483380c5057e03cc5a797390a5201dc0218017034e19240cf81030072070662183be807303cc0558263231635fc6cc80391e31069e0d381e30381069e00e80571886069c329819b077d069e3268103034e074c7da8aa714a2347a137c6910c3d037e13781f100022ac41ae8005057e00a483380f305c213fc2a986571f1a005c0818d9901bd0b86002880500ae00a483380c504f2007440c87190bee3ed42fc892c84f3010c00b426f8086001440281f100022ac41ae80570052419c062801701a62064456801d209e03dc137827912a22f22137c0572e721934490888504dd09e629d8c5b1fc107c60028001084a1064558835d115a015c0149067018a007416282bf01e650cc00b81030e3201fc3488c4303e2034c3268f470336074410c8595101e201c40c853b0aa620bc6b28d7f05c21b3413c42e197462fe45fb8b8d133e3ae20f8c057000222b4014906701e6001415f80c51562106403f869118861c6421282c503e2195c170880f0b1e165403b930300350b86014906701e607c432b86c700ae00044568005057e0314558841906ba01fc3488c430e3250cc00b8103084a00741628819100a17344038077033e074410c8553105e35946bf827917462fe45fb8b75171a094c1118a8c84f3183c79e8b6283e300a483380f3000a0afc02b80c5000222b4558841900fe1a4438c9433002e040c212801d058a14a4324850109fe30bc03b8d651236069c13181e5231608642fb85f9111222040f8860f16c6334452780a683e3190c90c407fa866015c0918529185e01fc03b891b0ca6067c46d88830d59048e3288fdb0b9a16fc407407f80ae14a4617807712364b9444188da8003015c0149067000a031416280f3205a336c6d4874f101a0b8421482790a0e00041d386510ca64da42e19603071215740918c49082a1c6403f412380ae00a48338cdb0e9e09e48168507000a00041c4855d01e6194cb0180f11b5219449b485c305c2203406282c528661c640f8807f8bee074400d400180861a2c00b810300ae00a48338005018a007466d874f205a09e428382e1085210c439980f31b52000406889f520d612ac03f812317462fe45fb8d650841048e08783db16d501fe345801700fe0072000c68b002e040c02b802920ce0014062801d19b61d3c81682790a0e0b8421484310e6602b40798da9020e048c0d4800100ff1b342114001a0aa183c332841f1a6e28ec51f835507520e7c247849b1f6231e44b98001179a2f143de807e84f300a417084290862015c8338cdb0e9e1ccc0798da9205a0014062801d058a0afc36381a51f1a01dc00b82790036105c068851d020e4dcc081842309fa23b2211c017020600740148057095630fc6b2842315862e8c4e18a3911a9108e1a5841f17f22fdc210c06f1719107e30796e30cc9105e00282c504f2006c02b802920ce031415f8f8d05c210a40d280770b92336c3a780f3205a27d4b0180ed0c96) (ReplayFast.packedGroup 6 0x215c42c8fb10086006c14a8121002e00a4345861b04ee3bec02b833f138a27948b59413065e36941ab86fb1ab650ac08383b9013631ac55288e90d8e3db499c93531b2d026e3b2876304da130497681af0149021e0378001001e01fcb51807d0052006c021801704ee3bec42982530f7e2f44b4b833f078e27141dc910b2d0501fe03e80290002006c021801704ee01bc0078efb00fe34345e883af170d01fe03e800f2d6d01f6014891b0036003c7d4825880df01fc007806f00021a2c02b8d65235a01f203fc06f2e96005c345800f00ae359405581f880df00844a7807e8053041400780010086005c02791732185006e02180170036003c0278bed00022fbc08292b68037015c00d80250e9614b401486cf25a2093a014c01b0a5a1d2c30d80570d163efc32a93b91e8d006e02b861b0eb2006c345861b001e000402b80292c064e7c32a865300de01c437381a50d56025c165842b094e1f6c87a84cd1a3101be30d80292c06147403b95430c3600a4b01851d00ee01bc345865528de2ac402b90650d16015c286871a80fb4d5c3d5406f805251bc30d960300a21a2c32986550a3a006c558800f0002015c33888771c8a051466d932b21ea57d426683190eea0a7c1fd40298d16186c00780572c59006e345861b001e006c06096231511006e30d80570eb1003e03e80c5003620640148747001e1f4402b8bb70a5a01bc5588c5c80df1d1c3d08a790a4e098a014c01b000209dc13c401b803600a4062807d001e1874116402980fa003c00d87d1018a00a405f82330a5a2ac4037861b2e1101be007801b0fa201f40628029017e08cc296801d0086005c029874700ae29e42938249063a098c70687a118b221cc8558559012a4214092809b185a064c0ce842a8053007402180170036003c6da87d10e8e031403e8057190a246c263942321ea41d41de8a7904920c74868852d0a4e098c0f9802916d62e8c3308fb4805322ec1a592410d9a3ed417c8f2f153a24344e28a4d1fe227bc241849d0a9e10ac2af81550f161a9200dc7d500fa003c00080570052007430e80871fd2006c06f81011a321c7c03781711b8101be0078029003a021c02b800100fa1f5430e8fe90036037c0808d190e3e010c00b81db1b8e3b3c06287510e421ebc8fe82490d8e01bc4744101801e01f4062801b017e187402180170faa000402b88d702022a5439081db0ca21b1c09c811d1b320b045518b8717a22e743e58a5b2b61040603e801b018a0fec00780bf11ae021c02b80010faa18747f480df0432010c55881711ba637b45478c4926d1037e04b820d115a1d440b891ec817f12b42b4401b801e021c767861d1fd21f5403e891b00362264b2885e50cd9006e00784c7010e18743ea807d067a0d0c26584d526be006ca0185eb0d6500a60818043002e04044748aa30faa00a425580be8053031403e800f0002015c1fd85a1023a34641a5802907a502fe0818001018a010c00b810111d22a9c5288aa319a2296c34d87d500fa003c3c487011e5e3fbc1888851021a246c87a81ab017e029c2a792190bf2146c1a18891150a213c42f85a3027a1f2cad880de821b031402180171e5e1c0408181010faa01f4007800100ae0fec2d08bd11a320d2c25783d2820700040628043002e04044748aa314b61a6c3ea807d001e015c64291b5023a3cdc5c38b9d2b621f2c160410180861b3400b40c59522011e0238016817f2da41898b8c80fb06e4086804300fa003c3ec868b0c36015c05f87471b6a0984a058fda80fb000403e8291018a392a03ec00f0ee6010c00b806b066a4154725806b001e1dcc000805711760d2c920807d2d06130c484407d9d8a334403e824928ea19cc767853b010e3f8400e40df97460c4c5b540c5801e1dcc02180170002007413b8fb5018a0924551806b0fb2015c1a594170c1e27cc3998fb6818b000400b801d04ee026e7da806b00dd00a6668802880df2a8c7628335121a01f41a5941e8053183c18989f30e6e2df2007c00f0043013c13c400f80fe041400e894f1716003c5eb862900421f2c0144021801e010c00b810522e618a45d0894f171600045f78ad3003a0084014cbeb0276231c0c04021921256c452d84c2801f18a45eb81051f2e253c5c5800117de2e840eb8beb0e6e1f2c4fb800f04f1001669b8be680030004082801d0fca10140218017009e2b4c04d84ab129e2e2c002853500522fac010873517424c4c1a583c122e601bc228844f0bba346c39f8a25126e185c1c689a50aea255418882b48053010c00b804f0002026c4a780570e9220bc01488511022087c15f8089047e42e2014c043002e013c0008105020100160218017009e000404d894f020a007402b8bed22e600143e881ef118e1f443a780571e7e402418e93bf102d001600081050086005c027917326fe00040218017009e2fb45f5809b129e001404982630052040c0828f97171600845d083c106964c4c00e97430fca24cc22780c480531d3c0008105003a015c8e58333118e517a002c74f0086005c02780010136253c082805701be472c45883330aaa00a4002809715e9037e0218017009e00043a7809b129e041400e97431f2e040c06f82c522c2162440c857b21c5037e3a780570432098c3ea92c0818b2b4c5eb890d093612743b88797149500860218017009e))) (q (q (ReplayFast.packedGroup 6 0x721b1c6b70039058e0b1801c82d305a400e416f82de00721b0c6e500390d662c6801c86871ba400e433f8e2e007219bc59700390cd638a801c865f166400e43278b220072191cfe300390c66311801c85d3187400e42e5914224ba02cc70500b10b863b5894485bb025c58b4211879212120eac3d503a906960d2821085b7206c9964035a39600d2166c8b7263509f63ee92fc81071fb413e402d805a020a140c8ab0501027e818809e8597118c2dc403180622402160c07526550ade30d82e885631d1c333429f8e9217ea14dc75128bd0a664538c6e852f1d3c2ff429587ce5cd2148c74f10d90a0e3a7858881af0d8c06b4279916e11da138c7472d7509beb7a811c84db53740824269aafa00aa130cb2701bd09663bc84de849f13fca5d424b8d820072122c6c5003908ce44a8891067a045a035c06b01a100d6a378034845b1d3c23c4001800246f210ac00106cd083600084008413000461041f980020b320f8c001298507be00083fc83d7000414c41e38002460a0edc0012bfd075e0008208839b000414b41c5800225220e0c00123e506e6000961c835f0004b8b41ab80025bba0d3c0012bb5067e00093ec833b0004b72419b800244a20cac0012d19064e00088788303000452c41538002547a0a2c0012abd050e000959a82830004a89413b800237c209cc0010d2504be0008402825700045cb412580022baa090c00117a504760008c18822f000448e410d80023072082c00117c5040e0008696820300045fe40e980021a6206fc00117e103160008bac818700045bf40c1800222e2051c001182900ae0008c0e80530a7c1f98050804f00046cc86fb0e020074013885123ee587470a841c804f00042558c1d17e202fc6cc8701003a188c38587090df61b5c575802715462a745548a2d13763b1431c893b00522f04b0e8489087200ac06081550d8a1afc05185911f7607cc03b817b018615cc18582090811030e4bb872702b602c431d40c180022f04104840a814700045e084890c46307425589ff0d8a2abc35f859114c63eec03b80ef01464e7ca378219009e128c193402b800230745e0843909121c042558bad18421b7a014c6230182030c636802b00523eec2408aaf156210a2061c757043e41441638363099e05a42168065132500a6636802b1f7612045578ab100510306311835d0646050c7dd802b0d8a1644b3d9345005100ae0b4802b02e100a64ff822b155e00a410c402780021c0400e86fb017e30745f886d715d6381469888ed175a137c225835d0646050c5348fbb181e24dc3e482ff004e086420e816f066e00a205fc001279d02ee9d783110a9102ae35186a9036a02ea052c0f3011a58541d340a185b61eb2044c60f243501ae06188b080af006ca0a404f80021104b6f8bd2808f000460e8c19181e21e47404033956200ca021c8110142203a01ac0e901a100ae3aa96c51cb500a67f181cf03961b14b5e80d0804f3f8c69d89ff143e1d540b8402188be0adc75a401ba8f217242598c8b28fa4d149f4400f8f822e7a000c00108d60084007801b07d6000402b86fb004e186c68c942b0e02007429e88d2804f076c13c40218042003c00d83eb000200d4013811722e63c5a00dc00f00ae359400d40178a8a183c71e400f800200d400785170086005c0278001006a003c02b802917422f1c017848913ca33fcb1f8ebd003a01ac311868f038900a60008043002e20ac023400f800200d4015800f022e00740448043002e5d0c0278bc716e610e40ef87011de5003e0218017005602940558029001d02ae00b804783b6011a054ccd107050296000802b07de003c0544089800200ac0528da70111029605280010086005c054c1db20790296015800e81370b9436586a6811338a400e4087915a0a6a023c001207900ae02180468053015c10a400f8086005c0278001006a003c5e38b8b022e2fb47ef964a801f010c00b8053003613bc0078bcf17262dec0ef83df000200d4911803713ce1b1c4b6812e803700046b1400f800200d4007801b1665003e0008035001e006e0a98516801f010c000803506a6186c345849500ae45ac68d83890d8e427c0008035092a0d4c0078bc5170e1f14129879f009a242c4e489cb10ba216c6938a5105060a146a582dc801f010c00b80011a6200d2000c001001e006c021801703b614dc043891b0036010c00b81db0112013c014800f0002015c0158b93172a2e2c55f908b17122da41ac8cd1012100ae043891b0036010c00b81db009e0224007800100ae0f040158c1315c62fb48458bdf16f60134087809112da3344098906122de03542a08ec507820d2c9b091ab06be092c0544091898609ca015c0890086005c027834b000200ac082801d17de1a845eb402b810e246c00080572116578c044800f00022b0479a827280530224014800f00ae010c00b8d65005502260218017009e003c00d800100ae021c6b2891b01122eac5d48ba117061cf48458991114214e2044c91b00ae359400d800f00020d7480f845707d63dcc044888f2c2256a424184e5085606f403e40878036010c00b81db0052003c00091f880ff0814b07407d828207aa037c091056100a613c84ab001e006c00081db1b49006e0078001003601f47d9801b00de003c6bf806f0002003c03f96a300fa021c5e783c71826) (ReplayFast.packedGroup 6 0x741d785ed082511960b481710e9a08d482d82bb1d410c0e17483cd0df607c43858709075e0edcb8480a304a611943dc819f020a29b402689a3050a48cc181884488cb05a418b90f30e9a05c2201c11d01620d2c4508349005604941c18cd11d2e0404b848402887b1e3c1894415816200ac25581d7069603140548819278a043436680c311420494380838319a23a5c080861b0965067e3dc87cf08c902a606f834b018a075c40c819f278a043436b80b10056115c06184ab11420d2420a80a9087a0e6c23c8155096604040f8878f15d912ce1a497090323000479740a981be0d2c0628819278a043436b811d01620d5c1aa80c3069200ac054970901463c6c37d870b0e1248cc1d7849b0321105606f810d0dae030c255841501be043436b834b018a115c06188a1069210f46fe839b020207c423c8aed02aa1e3a21ec0df021a1b5c25588a1024a034c31d8a2d07831c041c1419f81860d2c06284ab1032067c2ea86c701be04341e08415863202a20cfc1d70696031422b84ab1032067c2ea810c833f1b1c06f80b1069603141ab835501860d24015811d11ca0f04054970901463c6c38587092466120c24d8f030323071407f84ed060205c2054c34b024a04040f880a915d905760f88f1a828b15ec1db40b190321d6c0cf814509be02c448c8fc2816302c40a28415023a207c40e819509660d441b48121024a242c9d78d4f121a10f4252885903b21c041c689770dfa0ff4071844702ba06444f244b3823a1d6c0cf8415028a065409084df018a206431792331a823cdc051802102011296485885902e9122e1a1807688f33ad4115807e88cb3d9c0514175a75e353c2b94159812601fc04f415382ea0d0a058c75b033e047440c80b101463eb423280b10881052e919811c8163051420a811d0296182439b923b0d921824380881f103a1cdc092863b13e62914924817f09f625ec30489f3148a1a8c92487e9016205640d9891282971d6c20a811d033e207c40e8737024a20640a9810103e2181c4f98a4f090a04843899297029624220a9c75b033e051426f84150c5e2064010815308cb12140ca4021863222dc9e2835d0cc622c41b383430ea201dc0b882c1004203ac68884a70399054e3ad8415033e051426f811d103e207440c80c502a6279c24283fd82420314092890b1a9e10f442c81d9071a0ff4ae3443da75e1ec44854153903e20740928819145a26ec0a980c3091603841ea8a311d9247441c687610e0618f20a9c737024a10f436386d9071a43f44dd815313e618cc8e88702887b1d6c31781ab020a049c7628a2d14b6196c09291950f6a190410e80e315ba13ec0958965082e048465293af0229105e48c845d08ee50f448288671985055e31780c3039a041c56a41458eb6105408e819f103e207439b81251032119478b86fb03e21c0438587090966031425281451376055c23c8573055a27cc39b860d0c1610f403184fb142e25ec717815b082e29da21ec60b0c1a1cdc21e90c9081208744eb801314ea285c717447993761bf41f0847921920874393415793761cdc42c89f3225e18342624145818a0c6408e812513aa29cc0a28409098e10f40a54145818a0c64202811d024a0ab415785730e4e1bf41f0817b01c610f40a2815502ae0ebc12281c5068613b403b859d2df6178ca7f83fd19c9131e20887fb02aa15ec12244c5824a15cc0e283e1043a4322259c465023a17540908489084212b6090848903e21c0418c87090e161bec39b875b116e198c2568a630aaa1a240838ccb04c7155427688b70e6e40ac14d87d70492098c09583c7192a0bfc813860d038912b618c88b70cc60484244862f024a22c43a881db039a1a2407581ab01a205541d4945305fe15cc2a481d9121e1bf44d88f932e3e27544e987271d8a2794a09918683b722dc18c88b10ea2198ca3796231a220ebc0ed8367068645e4aeb8076894f0cfc19a8218894b1224245c121090b2464240c8fd11f60d0c679447981c628b44dd863f0ec2432223bc9191ce511ae201811c88cb10140eb445f8f7a041220ac75b033e037c68e8414882f276c20844158eb6067c06f88190802105420b812109be112e2448441823a108691980a2882f048426f848906c2240c174875b082e068421184210ca24b641d79175084a01a634688b70d1245742aa8068884b35040804423876e574c00e4421a206397cb2d83ae882f04841b082e90cae481417481ef1d7a137a20ac361120604749e28467082a030c20b841f83e210760ca890c8837031410493968833047471380a2882f0d84174875b0d1a19ac32892050a5207bc07684030ea655da20ac195024e0d84174890d0df607bc1d785bd22ba078a201cf1b014507660ee81d912e910060ca8cfe87fb054c06243fb8da218244ef43ef839208621e3c3cb078e04aa1dacab50769021e3a3808685cb0d4c17240598c0e0162055c8a101550fae30491da834b01c40d24043843e010a041c64701050a063a88280849b22a4126429b916e0a6a14bc8b7052d0f6e34d86f687a71a6c38e43c98d361bca0bcc69b02f105d634d817487831a6c37843bf8d36167a1dcc69b0b3505de34d8176803b1b0c00e43b78d7600721d7c6bf00390ea6af9801c82e305c400e416782ce00721d3c6af00390e7e371801c87131b9c00e43678dd6)) (q (ReplayFast.packedGroup 6 0x443bf824f2cae22a420a890c840b1f4c3a3886904be0cec37a8895049e1dfa005c00b044d07de18c8c810fba00440fb816902e21d2c18b877f04fa17241db41f78fba0ebc122836706860c5c2ce96fb00ee178c1a096588017206408e80a3001602c40158041001208140c8811d01be028c1798fa3018a0004086873d024a48cc6928fef0936146c2a48573142e0cb49c6845101c62a8c55289bb225e27cc53a837d0e4e07dc71742f3800206e2165c4970a36071450b9648840b00040cf82bb09be04ac08e80a30e7a000400480df0082094c2208483093a126c1028d031e363884304860d0c16181c3848a6514da15cc2af81c500b629c44e68a1112c638bc15381f70fc603140fc9361218a0452102c0a3040a04aa005cfad09090026058802b1032002c00484df001a0aee0008c3c840b1f14082400d89be00341a2807f0f9e1d1c80d816ba19e3b4c44a400da236137c82c84df001a01fe6bc8100801b1f3c3a388b701e604bc95e948b0a2d0026004810d001602c40158041103200343a38db50f9e446ca11812f03aa22dc80d8413219e0aac03f911b0f9e523c102916500ee0584215407f916e4af415d809302d601fc21542bb9d9e08cca2942ab95621f3c3a3827d00220fe20eac7cf025e2ac46da94230e8e04740928101030a3e8c15b834504fa00440628f8f02ca03c4048842901a23b1424184a1020e1acc12483ba830b36d43e7812f2846446c0c284a1093e3b3c70686b3288e3e3c2688890830b1f3c0978ab122363f940978ab10e8e1134214816521e50036004800b016200ac020811d014600040c2815d01460434410882310320754095800d0209075605188190fba04bc558801102e20ba448492330df6120c1d78429073e508a008c74d1eed003632d873d021a1f148548c79135e18bc09282ab001a00440ea42ab92121c2c692923314ca29c439e8405055601bc27c87fa85570ba439e8405024a299468d8a71121248cc69286fb0e1601bc3fd8e2f0af6285c1db806305763fdc062406f861201ba0eac73d0c3212c44c48a1524123c6c532870b0e1229c41558572830b3eb4051412f8e9614b43bf40098162002c09780a3001200aa097c00b103212147d6811c81cf1d1c3e9900e80170474090800b05e5020e30d90dc8017002c06180e7021a02c401588190e8e020c75d8db50f9e119c3bf89030a5a1914a058f8d156222dc17882eb125205642138f8f012e3732041c12109be020c72083608107048426f8083091220644818f8b1d7636e43358424810703e4041400b81ce0434058802b023a20640938185018a0b2c26f81d501461d1c1388db50f9e45e43bf90f30a5a04bc00541d5ab7604820c2c12103aa06140ca8dbc830b039c086818509be0474058802b0242077c0928819087a11142178f8d06c2181430787010202242400087470f9e22dca05857083ab061426f811d016200ac073812103be049440c89e713d626ec528819503aa4ecc21e41d587aa350491981010146186c1c79708830b0474058802b01ce04340908041103247c424484331b2a2794919810113a6028c30d84090e8e36d43e787eb0efe406c488852d0b3a07ba073c0b10056010408e8125103223944118821022e0dfc47386dd080e0e344ae80e703aa061406241d5824204741ea810503aa0ddc10b840283ab077c4df805b14a227948dd81d51b7a12442a440e78242047401580c30692031407382f39c5a028a073c8e5022e048431781250e8e36d43e7911b0efe2b3429682f105e608bc05680e70f850dfe08e882110460484058802b0c5e01040928819088e030c1a480c50326381455189bb06fe04ac3ee8e2d01461d1c6da911b04fa1dfc10b822f02f614b41be80ad0b4a101a1bfc121024a139a1a4c10511ca045c090811d06fe0d2409580a300021f140ca83c718f9111e08e8821104602c401580411032112422343db8fba0f6a224c8e5022e06160c2834984e20d22223c12103be0494062819307aa3bcc0fe8b230e161c2424880dd12e90d2688d8db50f9e0d22222c4310892240c086443d888a111c024442f9032168c2d885b70b562084086846712060d84380872d22661a8a20ad1df03e1100e88d818487b708ec6d684d90f0d0d5e1b3848a86ab05c40684349847a0bca0c2c1850145054e0b8842e808302c40a98041069200ac08e819524662434051870106070c64b8442278002067e0ca890a830b06549194153820201046d88120815316c42db85b5030901260318a7d105901060eb80a9069202c4015881906960314935845707d20204425804100e60124481815902a611e2024c34b018a02c401580a924d608f41f4845706920e5c7d1804910320204020884b0a561dfc095822701be228444f811d021a1b5c687819e844f075c05494ef06960312054c8a1069202c401588190186075c1a580c508ae02a418186c70576089c11a847901e60d52113c819016200ac0eb834b018a02a418187ed05760d24a8583db103202c401581d706960314054830305761b1c22b80c3114201d42e48227267619f41aac155096604040f8843c85770e7c1c48077047a3a8415d8d2d091a0232181c0a9016200ac0eb834b018a3e8c095845706ae0d5406184ab069204740928819278a0434411841505d20c0c20186dd065a15d427684650852) (q (ReplayFast.packedGroup 6 0x14440da810d024a20645268d1b14e249cc4748ff71f6a3fbc03186c7142e196407b8f89041a070417689092a761fd2101c20903f202a405e80c5020a09a428f81b5021a049408081f10406293c5268cd11a363e449398ff71a820c441f083a50ae61504334420383e2040410481f9015202f4062834b020a09a428a851f036a043409288190406074c0f487230e5e3e242b5820d038202441ff89f314b6101c30984870ec9080e10483bd03e2080c69f830e840707c40808083077a08240fc80a9017a03141a2810504d2147c0da810d024a206409384ab08621374475890d07762a8c55383a5093612744198a5b19a22944334820d0ac643a441d86dd0d0d020e10481f9015206d408681051032080c21888eb15462a9c6688a51010604040f88d4109060e94694866903a64512041c0a9017a06ac03285110105080e1de820903f202a405e83450356144427584e304a2079c2418f89041a1094210868d0fae22dc140901b051d06d61a28d831232100a085c0a90216043430d80bd038208340628269103207e410483bd0346299466780a30fae22dc140811920362d9c2aa804504321a0c0c186fb01da242412e8cf08217042c04140a9aa2202a406241138432509c1414111822604440e2403b8d9a0be401d41a9843a26b20d1cd611a360dc205ec82f045207e405e83c52a220f5440c8209077a4d5c1a287dd1082363c5d781e9055a09840d481a309c206d40d08b9b029a12544869323008a04620d1c1e90fba120c2098203076a373445388b7192e15645d18d372e6605340d184228407072c0e381cf029a034c0d19101081a0eba0d4c3bd041207e41ea80bd2a220f14114935710822ebc1568d8f03d205ec421820d10b2215c1e884ab078608640d48625040609840fc8209068a54441de84e1086204e436b82fb0df63bca101d4850e8e363c3ee88510396073c09c88b714a609e4a3a8079051a080a1e1c0bd2a2207e41ea8209078a08a49ab83bd055a21449d588b702710ab66c781e910860d14156868d07f10ab66c780f70fba0adc0f4814d238e3efc187877d03962ad479c4229921602f41e283bd041254442418495173606d66c781e908b60c3a05ec3d50eb607e410483bd018a0d2c1e180c3068a21046c78843105e04340f483bb041a05ec0618125103209ac217841309be10fc78695291a0a243455181b505520abc156890b1a9e26ec2a485730fe625644c589f304521c9c05e84f0885f07a41a2881909c213a422d8873121a137c37d81f11a0a0bec153890b04324b9c000416382c60eba20ac319075d0bee0f38f4302360becb7881d0881b1034191440388e209421eacd8f108620bc10681f90fba08241a283d52a220f14201837f07b30f641364403841207a41de83f9974635046bc84831736508c27043d99c462ea21eac3bd018a0f0c06181e9077610941bf84208777120c24a84e12846137a119c2190fba3b3c10282331b6a180a1c7c337101d0dfe3a3901a86930c643ee8747116e2d9c10c811b03a21a0c344816f02c61a342aa94a500ee14c464d433b864e0eda03dc11b03ce5ba403d833f03a10cb60f38ece851724641a29325108e360c6798250850b104c214424f82e20eba0d6c0250ea215548e5850e82a701341e682848163126c2a440a98786030a024c4350719005e0f88105002e0402011c7dd068a17cc3bf400b8d4644cc3954009816200ac40c800b009203140118009046a446a011c0b100160124062802b004620644548a6300831d1c3e787210efd00260588041023a002406f800b00920314054815309bd05ce45b92bc82a700ac3a388190f9e1dfc2888153082a477c08086071d260a2c51441538056206436386d7021a598c48184b908da048488d823523be365408040a981620124062800b0012037c015881906ba446c11a815301521b1c36b93c50219054e30391df020102a605880490056002c3a388190f9e1dfc28880c5223608d41ae800901be010408e86371452477c0f8828a8093002c058802b0f9e1d1c08e80410012008c095824f09be02a445b80490c0a2a5419940b3956208648b28cb502a5012601587cf0e8e04ac05488b700921c0454a83190665012609580a9051626dc4cc8a4b145222dc01587cf06d204ac3a380df024a2424486831110a21f9c42b82790f5e04140b982492bbe0124b8f8e110e561ca40d6856b0c4a07e405940a981be04040f8860701520a2c5148a4b136e577c0248e93084a1ca48cd8909062204f42b087e71c79012609288190d8e1b5c086804921fa2b84090428b93e21f9c484424f80463c120b9c02b1032168c0b9420383d20f620a4cab107f1008e058802b0016093c40c800901be010408e832d00460404303802b10321f4c3a3877f0a22080c08686d702925c7a101c7d30e8e11dca1e8867219d05263f382728047120c10287d30e8e406c10c849509be0cec3c087d3040609741028747203608641a2827105160a3464185550cf203a47a181e70236116c0118148867722dc3e987470f661554014822f190500a61a280291e710cb62128345005620643e987472036242c42894b6849f002c058802b103209c406287d30e8e0494090824f062e065421288b70f5e092414483071d760432127c819016200ac004800b049e0c5e428819e849f1f4c3a38895032a) (ReplayFast.packedGroup 6 0x744797816e81330d149c8809900e601d430081e109be30f442881d283c30d1420981d323ee21ecaf041d39026413c9f287492ba20a7204cd391159a21ec40993e5053a0bbc04c41a3868a1f5c0bec8b71bc63bb485083ac828f019405481f904120ef40be81a3028e074c4288ecf10d23cbc08d84a1094e07820e9c3bd041207e4054806502fa068c0a388b70fae0d1444a82790466104c0e98c8304a31d4c7a242338aae09420e9c4170fae0d14119841322ca086427093ff04be3ce20a3c417116e1f5c1a281e71d9e39cc44a827909ba134c55881470bce45941e981710851051e3eb8ecf112a0a6452982830aae42840a3823300ea4e9a0d1c20903f202a4032817d001e002426f81d31ce60cb40d141d3892a1f5c1a280c51232043461e952921e2243442881550df622541328a530496171485041a3801e137c24a820903f202a4032817d0fae0d14739889b159a34a44288ecf272217140e781c7261e092a0bec00f000206e4007820903f20d141de817d153204320bec00f0002028c1048009041a041406280650152049c25581f9034600ac3ee81a300563cbc39e8fef1a4a242c78d83a309361bec2b98549142225fc0be88e9154a29d43fa8d1b1a4a293453287951ab2159c29f87311aae01842c1417d8d8e1b5c0be80de83471cf43de81a314ca074a140c8ad0eaa05c4216411384520c9c9ea801d076e0724089426da1e2137a01eccd1007908be19b8412840708bc12e829c83c305bc0e841b1a2c21d3c10f880f066e0cbc1938413043205aea118032817b3fdc36e91e6801f0f140b58b9b017a0784007843103f201940548209077a0d140d884131e863b3c10c823304be4b9c04c8f38836307e40f087d704120d14007843100ca02a41de8867112a180410184e103d201dc45e80e70361080e1e282031a862e8a101c3c502d62e6c0f08065015207e410482030942104c2ab83450fae3b3c44a82518bce294a114c74f10d60e3a101c1f9017a0784007843100ca02a410482031e861f5c45e81b106fe08ca101c1f9068a0822041c083101d05ae136816b126a09a20b5c1e1041202a41e281f9068a01943eb82030e8e05aa101c867112a179c2f28a5315ed02f60fc83c5041201941de80bc83c30f141ec41d38f2a0e8c48540c9a0a203b44528755019103b640784cf01070c9c03b400f917a03b4428808303f20f1403280a904120ef43dc81b1001e2ea407387470efe14bc03b8345112a07a4867837f07f103b645e80ed010506c613487c704d905f6174812f0022093a076c3c50f7207e403280a9187a24245cd86fb264647fc380868d02fa04bc0088ab128de05c407680d082fb1ee41e280a903f209a473882831751048e7978480810709840fc83c500ca02a4093820909560ef41a28083017a2ebc36b88ed154e294445e854f0f72042c37d932302462e6c0be84e11e86074c39885f9112a3b3c1ec417d83f20f14104834500ca02a424184131216214413688951c4617945298ba8824723b454e8fef154e294431c849506a630f47c9840910a20c2c44a85490bf225fc398817d03c102f61a28919153206c42404083878a08240418baf08ba2e6c24a8e6b041224640fc806519964d3a041c261078a07e4104834500ca1b5c4768aa714a222f43dc810b264609b40fc83c5117a1ee447280650152082449a8e2304d22ea43a3808309ba132480d80bc8217242474a8728817b1bec380834881070d14041934f090657847674083917a242c3dc872480cb019405e8269126a09b2032c083041207e405481b5021a02f4062826910320194085826080cb08240fc80a900ca0ef405e8345024620cc7c481e901ee0eec48686fb0e0247fc1c483b7240a1962091c20903f202a40da8065010604341de80bd068a0414062812504d2206409384ab041a0704025812314be31ac52d8a51154a130c93989371fee242c09bc49b093a1a1a091d0390ed21ee43de821701460a7408c825d04be1554a2980ed0305012e082834b024a0ef408081f1083202443eb804a80cb020c10481f9015206d408683bd017a0d1408280c506960494134881900ca21fc08580df0d1a04040f88123041a0704048804b93e6296c50386110c261da410b821d054a24342c9804b09361274746857282470ef44198f8903d20eec212410b8dae39645518a5b145a18dc320889d06e61da2032c20903f202a41a283bd021620cc7c481e904a2116c0cb83bb00ca137c48690f10df610540f8410b810608240fc80a9036a04341de80bd068a09a4106810b1a5211fc271814700ea10c49d387b90fae3a02085c0bd03820834041820903f202a40da810d018a09a440c84830216037c346842482171b5c9ef8aa314b628b43b483730c810226044810081070ef410481f9015202f4062834503560414134851f0a2206d40868125024e12ac041887f04061a341148123026e3e24106828107fe042c2b090e91fde1cbc36e894685031a3430d85110f7a15ac05180a7116e0a045b384a7050504de03981e907762432091c0bd077a07e405481ab04061a3430d808310fe22144398511020a09a437d87010506028c3de81230a762d1c0858f8907120eda091c68d0c361a047df8123157201dc09b9454850722dc08c80450d0508a605e81f9015208240d582030d1a031408282690a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac1cc42638e161c2437d81950c0a000c06f860702020cb40158121039a041c0ed8b3f14c60914131857b262d0a8612d841d04b600ac0e0811d0006037c15080c502420654006834b144a27c44f28a29136e18c484083fc8543096c0f8811d0056070400180df02420494010819503ae137c25289f113e628a44ea9081095a243c154840884431cdc40f82210ec909be6138bcd1ce22f3a041c08503b226d4041426184de230212dcc270541093e3e3897c80430c64196802108c6360c0b4928283ef0d0c19d40078c0e3e4400341f5a65e0d9c1a191792005078e23188fc82bb0d44018825b0ecd027e3eb8242810713049d884bc80d320f404140178646093a001c3730242005c26f8e4100d20dcc0628121002e137c219834d03c6000c3a4883706c20ba413091e51f1607d429682ef013e04ac0908489033a067c073c9c510a2274c8ec409f8e9220dc3ee827d22fa00440b393f9075e4e44a2184a6802f000c1b981211e6e0ba41c7400386e6048404f84df08960dcc04f84df00d204840f180e702ba005c3808747018a21046da8ebb0f9e085c80d8603091210cc1a680030656334c44a415d84c2078a073c37302420bbc04fc373023a04140f18841013e028c7d681e306e6028c073811d00d2031409081f71d6e04aa073c15d0239035e1a7847c813f078c3e78841025e3aec6da806908ce2ac44818f8d01ae039c17882eb23be113404f8f8f210a3732130c7cf108204bc75d8db50e8e0d84174890328c60bdc0d0819704c20dd443083af29922d2c37a438f86c220c4481838108cd078e1b981e30c36107a1bec86104f235320f1c1e306e610020f1c37d00d20d840f186fb06e610721a4c56f0ada40e20f1c349075e0edc346915d240a078a1c0c327003a00fe01f816f23ed0df620f837380d2082610488c081ef05a415686570ca203dc08143718cae481400e434985d2481c1db41a185d206840cb82ad0cad0cb645b8662855b007488183ae80d30ab44608068848f091c45e41f583ea195a18dd02d13ea0e6a034c069024220c4196831b01f24f1433582ee865b0654034883102420ab4061831b1b62040430d93c52cc6240c0eb84df0862370c4f289d308163cdc0aa8327003901a6090806906373cdc1b041ef8f960412034c121017e0c6c0908a0905fe186c247811d121a3cdc91981ef075e028c59f88b70d06481403486568637366c09042ff8c3651fa17dc4730c9d0ab6027826928fa0ef415682b485df04046ca84de856b57bc48681f107965682156c46326690a860908d91179909a61e394370241098603b8f8d0ca606844814239824a157c0e2831b197a48243ce87c50a95083619b83b6840700948288c9f00e60ee20ffc277005604747988e5883f31b4461983ea83ab298ca17808c837722b43ab8755198d0446193881481930c041cb80f30d6a298a04cc395115a22bc3c29563084502463688e0880cb010c61f404b8a520d143eb889504f217140c0403f82d203648288170801f079c1a2889b159a34a42e281cf038e092a006c00f0222003c01f80c903e201940fc820901320834235800902020d14062834b08ee043492680df009600ac0ea800c809704041a58125012227cc30981f1020a33448b78a5b009606ec33485410ac61d9410e85771fde18d20ddc3a51a810266007806503f2082404c80a30153099475f4099801e082404e810d020a00fc06481f10202031409280650152049c25581f9077a1e242a280990f721f74134828f0376293c5518f6924e604dc6a041bb99a2299c0dd8668807f07e40ff82030fba00fa101c00f022303240f88dc4807f003c104806503f24d3c48c810d068a22549c881ff007e041444e8733019207c400b8101018a04941de880f041a1cf43a287430122028c66882030cca1c441918111076e007417f85e707dd07fe399800f00ca07e4104826903821cd409d80a303a70994407403f8d8e2274399800f002e032408081f904120d1403280a9024e12ac3bf878103fe144411c8acd00ee24641c4810d04c200f62e98ab6802f003c064820903f202a4032803d021a0274106803f018a0d2c0e980170145074e00780c903e208240fc8065007a043423b841710a23b0426f403f821a246404e834503821cf43ee80a31e420a2c2f4953e807b0324104800f0152049c2558101007a040438686cd1fde00fa0a3cf010201032600783bd041207e40548065028e068c051809d021a1f9408280c5024a074c04c87b90fba09a439a8d25051e017c06484551fde15cc1f09273104e089452e40d9865e1d5440740c988aa3fdc7f78aa714a20d2c39a8aa313e6299c4dd8a5b0dba11440bd8d250cb615cc2af850905421bec0648ae506fa32ac06c86188193269c3f28125043a491439380df0d1a032426f84950b0d032618c80c885431cd40928f17121a137c1d1821f01da35ec3aa853f21d202b425b857680bf1cd4692810d0696049438090f1055a017c1c0890915462a7442e89f30c2e18547f781c50ae60a8410e894b134e0ad2156c7010e6a0a3c69282ad15461e8c7f7831112e90ab639a828f14b60ab441382250ec90ab61a5873513e643c424c84071e5e26ac3c5885d056a087412a8952851f24dc6188e6481330d1404c889483c312847a141d390a247dc4318c3d03ce046c26f84131a42) (ReplayFast.packedGroup 6 0x16430286090e9e218445b800e8063000c08686d706962c8c227843f013a00ac39a81252d36115408a8031071a1f9410e91d104aa269410089bc8247000c08686d703e23a9408041158006043436b802b001204740e081ff05b6486c306875e80b3000c1a5810d0dae04940f881010c0e01642e98b2f2102293409b890c81c721840d840c786f23604477402d81c2038c413882507c200b44b083d704aa27149b083b3036e0452018c60d0e0600c41c6864119d2581a04ec4510dc2038c591408b8006040430380a30e6a04340929169011628dc53287071d5a15241a5819b13e22a8c52b9273271a581c1c6408b9ac2337468d83d7144a49cc9c6815c807f05a47c4803e802b000c0868125002901563e5806d044633ac045873b0e720152045d22d22190156016882513fa0152036c223104e113c7574015832a24fc090400f83620ccc285832f0359000e103800f0006241c036400f801e000c04e808b001f01b400a8209001e18b41e788c0802b000c1c28919002901b61038021001e050406380031232210403640c78042000c04e8021011700ac0e080090412037c007812b10fa0412036cfc30005007e00f8a44801f000c1a2806d001e21043ee9325000624644208acd0b8a449a036c06d0005003e0018d1d0006022c0da800f0452000c48c80c70245022e0078229011607ec007821483f73bec092802b018a041406f81ab0012047406180a300021ef481c839101c24a6c52b8a5f0c1a182c2a18cb114de33bc71087f70fea3d540fd85a905cd022e114800f042a3bec01580c5020a037c00480c301461ef40454229801e000c04e8215ab0e0034461400f80063474010800e8413000c48c8228801f000c3eb800d0412246401580c501be06ac00481c1069608c40da828b082e11dc9c884df1d9e125410a8609001d08c6001834b01be24640618365045312044248d8306ae3762106c7d7145228cc41f827521824314124820c842b1f5c4d78c9518d609243b4820d842e00a2104c003123221844188e7280c3153c394872b027a018431242079a3a000a0fac319094e07d2102c6090d922a1a0fbc61b092640420fac20d075e05bc10c41e397762ed47078bb283bb2eec5da8e991765076eb109558834f0c641db83af168e56aa08fc6130b2503362c989610ae604541af4069823e1d9200ad42d08c60d740f18d832a16066423c4003802a100400180cd00d2076c5d840cda1e20052034cf370029000e00a806921e2000a034c401004300344604003802a100400a832100d20d740108831278a005400188c1077a11d41e485bf140259dc73892be80d31c0400ac02100d2000c0668015034e031426f84591e09069e001802100d2033400a81a708b2145a0e8c65d040a2d0a0d3cc271761033e43081a6802b1d244188015053e40bc19395632cc644841034069819e0654034890c819b00844188229004220c401f84671d220c8c0e880cd1aa20b141409516819b119c21582bf040e240a034c0cf00d203141a5800d032a00ac00180df0242049401086fb03e21c2438581f506320334051873503a2137c10a843304c227544f3840909763a1c18582d5060a0fc20e8c831007e119c1048245057e0cbc71540cd804220c4430874f03a222dc408880f09be4e4428b87d716ce094444a8341059101a60678195004201a406683bd04d2013c0ee890d03eb1bec0f8831903ed07760fa883122f2598c1b3807706820bec11b8231072a0bf407588ad27ca0cbc817829c819b033c0ca890d019e008406684df005601a4051873503ae0da40ca800301be048409288310fca1bec0f887090e160c640fb96630d8e0d9c03b82d304c227544f38a4f03ba098c42e8e8684c71cd42a4857312b225dc4d3838d0a465c7c306879902b6430420889c5248a358466e87690d7231fc9d942619d8a27cc3cc90c084530d0c193838116b60c8a104c1f7075e081e1b3807683bb077421b84bc819f033c10441d1804220c4430874f101e0c9c06c803f22c2087c0768ab108ce10a46a88367002d033e034826e81071c243858082819b20c401f8463278a3ad41b383432c6501a6010883110c21d3c11492d501b220441938a6322f2598c1b383a706c601a407682bd05d60ae4251839b043203acb0180cf03a1008606684010041010636a85ac804303340908021033e36c46cc800102021bec02040cd819a0982020c31910821f3c7908303116e0dfc72f804083b7076c10440cd841203346138bcf10a658ac01081db86ba118c61188c0819b00840ed820880833aec103874710820edc12283670686033413e804083b7210413894be834f22dc9d2402184b6100412d822704b6070408e800300120a840108157818a0654006890d032a037c30381010c1a2284302802b02421bec384870b02ae049c0d381db043a1da452b883f0b76067a0edc1250e4e12920abc0df02ae07344b48107107e3292010c25b0006037c15086070202070408e80090242008426f8d99032a181400180df0c0e040419688a10056048409286fb04c627140cf84a510a21c9c157941302561f5c13c8a6303b607341f680eb034e0aa4aa0821708621da4606840884c71bec302800301be181c080832d116e00ac6b08a7104c604140d3820b20721da409587b9042e0fb4154855504f226a434442a994c6)) (q (ReplayFast.packedGroup 6 0x494058405b8fca016c54e890d26fe120c079815d0d9a183c10040638f1200ac08681251032002440d806d0e9e2184366860f101e15ec3518a4514423344553831112123fdc0cd8a7f231a217a01cc0c5021a18bc0518735002e00e403180b59c4e0472031c90d26fe120c079815d0d9a183c1a5921a80b723a47da86c702f900e639a800900722a74486937f090603cc0ae860f127900e60868825104e04947fb838d08aa3494143401789be439406a4013918200ac009801703de04aa00bc8c1001e00ac009845f01461ee400b805b09be018c0e0811d018a0434092834b020a00e436687011f6a3cbc90d82f91546216442b86170c2a271452689bb2556071410e8377089e1dc201cc1050696043409280b515462a9c52d89bb1d8a27cc9558039018e02e422792e2818f043422886dd1fd6031c49980c301a6085c1f9868d0052060c08c825f04ba514a05cc0b9071a1c2406b40398db6147c2fe87691306085c10e84f90071035e3d890190a9102e645b890d1212120c42887b104f209441c68ab102e2168c89640b5821a0494939893701633fdc1c68fef05da242448587090161018e45b87b90e9e21846f180dd203607bc13c8413040604ac1a282911dda05aca29405b91820314015810d005e27147868aa3137632dc58f82170256008609190c0802f00ac08681ef03f204aa009c65b118200ac007805b01460084004811d0382004c46080c500560434092800f002e2a8c54e8a5b1d8a56c45af90390256085c10e834b255627c427980390e023cbc30b831110ae071201cc7d70cb618bc25880b90051005e460802b018a04341ff8125001e24dc6c58ff71f6a018c3638a17002e2d7c52b8a5b14de0d2c26189f11212324c38484f90b05005e45b861b042e088c09587d70052097c12e84a7075e0edc00b816f04cd004e46080c500560434092800f0c5e137c0d7834d087e3c3425f8aa3043a296c4f99039016a13cc00990f1130d0086460800f0056016c05180c5021a07fc06e86cd0e0200e47da8aa3153a008452d8105014621843f2810d024a2434100889d0eca035c111817b025628047c48264840327bc337879681af296c73287650ec6101c10e85150f16035c4f94039821a1b34430874f005620640fc821f22c2010c407812b0af6088c0198431126623b4450923e80671d3c45b80390f6e0a5c14d9453082600ca0ffc8c1001e00ac02d80a3116e031408684df005e271428b87d70a063a2a0fcc3450fae0152001c00303f1009e0018026808f000c02341eb800607aa0fdc00308fd06de0019056836b000c9f341ad80063eea0d4c00329a9068e00195c882ff000ca60413b80064a8208bc003022d0436001810c8157000c5c040a780061be204dc003109d017e0018c1080b7000c30d80c5021a04943c4873500b6002408e800107fe30f402f8aa3154a296c5338a751a5e1d946498e6d1d5a06a4484405f9e5e0ffc49b8d8b1fee1b1c1f08f1b0df61c2438583b70ae615ec4858c93061a15f4539405b80061cd4062810d0c5e1f9406a80dd0e02016c17c8fb51e5e2934551885b10ba243452d80210eca1d8c10e805f000604347da8a9d13de04942d3851921fe026c30b81b30389016e00187e5021a209402d8aa3154e299c5288ead00bf3fbc02f8003021a04f4053405b8006043441288270d9a10143f281251fee23b40cd805f09f625ec20387010e6a016c5268a650ef63ab448684b52d4215ca02dc9f90e6a358402d873f144a149425b878a80b7288c02d8d6101560db41b58b5726a1037630d815d007e104c19a813a81ab000c39a80c5021a049426f834d005e10fc532877b1d5a3fb42af80850ae625744d580d501ba23ac0d784bf15462a7492289f30c7255740bf905281bb10fc1a6882703363fdc36e8a9d164624cc31c817f05850356001810d018a137c21f812501ba066c47581af097e2a8c06a822514b60b820cdc82707ed037621f834d0dba0374591417d85d200fc0ae822f003905760ab803f284623dc21482bf156201dc19783890039055e1cf88330701050601f84290456104c253813b866e091209bc4a70489048e1248028822b20fc24a8cfd121902e612480b926c10066247801881c7206413b874f10c2204440793911c7e090a070c8111ef6224c18a8346819b000cb63408b865e205a036c81901c609da02cc8912722203a02ac81902fa09da018c033043100b661e87f705b2114a010c44f044a49f2007c00d001e000c0108121021a037c0138009005600b40518f65020900b600180210242043406280df0dae38145518a2d004e070408e80090356055c31b400f8006008406f8105021a1b5c062802b024a003c05187bd1eca022c32d834b29da1834305802d0061003e001802101be06ac255810d0dae03141a5800f0fae015432d88b700b2181444e860d0c1601b409380cd0e9e218474581a304f2092440c833311d230a426f40cd800600ac08681250012084c5518aa714b63b1452887691fde153c10e80cc80db000c3eb8105021a037c36b802b018603a40708f55145a083455184df06fa084a02cc003116e1f5c015810d0c6e5c7c516873302762a8c12882790286472c19940558006043436b8101024600f6303803c801f000c06f810d0696027408281ab095600ac0958f050f9601b402a84df022a) (ReplayFast.packedGroup 6 0x1c04062810d068a43c41a584df00720404008811d001212bc797401591820314092810d00161e24007875b002a037c36b8017003304847028aa3155226ec49d8018802f2304086801501be1b5c062800f00161f3c3a384ab002e145c26f8023008e002408081f11cb2181c9da8aa3154e28b46688a51156e384c383831121d2018200bc10d01be1b5c0628125001e1f3c3a3875b002e002472c8aa3154e28b47628a510042007c080834b0a990086062810d001e1f3c26f916d042e008200ac8c1018a0494086800f00161f3c3a382e90062048400a84df032a0d2c0c482171aaa377c01a8c588063003c460800b00b2145c011803109bd0166174800f1b6a1d1c1a2827d00220e2402c81f11e2e03dc26f405d90c2038202cc00f1b6a1d1c13e838905d21f3c02c40399b6a508c3a3827d068a1f3c45b901b00722d9c1df841304320e4c02e81e5055621cc772405d9b6a1d1c13e87cf116e09e41288148803f22dc5b384a7003d016645b901b16ce129c0b18218808f22dc80d8a95082602cc049833f003d00c61748855030a363c1c480f6804719745788d54803f406c18c8413043205bc12283af034a16fc053401790c220bc0d881d11aa900463e7874710c2011a005c00f0022016428b88c1021a049406280a30256008c06f810d0dae04ac051800b023a0024000873d1cb2242c5518aa5145a299c53a91951cda34947138f1b06121c2c11c834b225d002e26f882f0e9212ac08686d7014634941a58fef013a002c00b803080171824380890906222144407857b00161a8c00f8624802f0c6401f801708b6508c076832710ca04da00bc31900ba005c19e84a680b30044460805900c70484013822680b3037c08680a3018a003c02c8063023a0024000873d1cb2242c7978aa3154a29d43fb87f51a4a09cc78d83090af6040437d870b0ae60c6412283b7069628440b481ad225e01dc2d1858280c70d1408686d70fba1d24417834b00de018c018c1f1084a24242418851006101be38086d71212042c42883fb1499018e417874906320174218942312660e0410b85c90f0d017618c803f002e3a4419a84a70196104c432832880b3043436b80a3018a003c3ee84df02860d3421f916d15462a94591821714ea036c7f68d251b420474000873d1f5a48cc89782ca806300fc23d8811101e03b406c82c5066e116c0184017807e0914197833715620a12008c00f1182043409280c5014600440958017004704841298306802f230400780c50022145c26f80a3004604040f880170169008e26f80a3010a04740048001021a196c06281250c5e008a00bc82f0e922424041890c8023028c0088121002a137c02e8117044e1f744178dcf025e14bc02c40158912350400a40118146004400b805d820202d40608038802f004420280a3024a0434317865b002e0474004800100473cbc39e834b1a4a3fbc91980d7093614240118aa3154a26ec4f98a75233a1fdc03782d7089e0dda011cff700ba008a008c3450fba028c00881011c4e09cc031811c8023137c15d861b0fba1d244178dcf002204bc2978f1704fa1bec380838902ce0eba04fc38900ed021606e800f0e0220bc3a48cff1212020e9bf848310a2133c021823f091a416c558845b085100e63ee882f007204bc55840599562186c3ee8749105e016413e801123ee0594078843a80c721443a48047905e083a01cc7dd105e36a400880f2806b05a41c482ac805f0e241cf8076802f0d143ee8749105e373c00b8011025e14bc0658ab1284609f40b280350852014426682a2804748541c640178e9220bc0114013899e13da007c8c10056004c00780b1024202fc09093af022e04340c980c50cb6005426f801718762a8c55489bb1d8a24ec6cc8709032a106c0cf834b015e36f42dd400f80262304007841e802f206400b8008801f23040098117001e196c09080c50056043400a84df005e002408e81c118760ffc554893b020a0a3c0ca83fc805f22dc090810d024a005c40c927f02561f5c7458249060d005e430874f22c2203c02c9391013d00569d7810d024a0d340178e8709123af44e289e50bc247bc37f80af0b75003e460810d03260484062802b001e18bc0518017080a0054004811d0002011c61d84bf07fe32446478aa3043a299c75689ad1e3500560868193018a186c090810d1a4a4ebc00a927f187612fc5518aa9044a299c49d8ead0a9226c419881951c350056090810d024a209c41280390df61c040ab803f075e09143638389065e381403b8ab115462aa49448a671276120c7568015010500e6412882710324ebc6928d09121202ec0ec857310a20e3401c80bd155217e449d827a807349cc49b8ff707c1004e460800f021a004c0f88101018a00e405c87891e2e137c031805b0382047401581250c5e0c444848857018e2a8c5528a5b137629d41a58f9113e612bc06b855f0a360214308861312b2285c4d58577043a47443b483772602113c22887f920a64a1433040c783e22424007810d02021e2478b84df018a018c02d811d024a3e4417640b9805602c622f80a280732304009810103e20314015810d024a003c01c87891e2e137c031805b023a07040588aa3153a296c5af83111212087442b834b1f2227c42b98611023d02c6086802b126e031400781010f12018c02d811d07fe))) (q (q (ReplayFast.packedGroup 6 0x17042e6803b03ce019c3a880030142053201dc00b000a015c064801711820ef402a8139015600a42e685c10a160d143eb85c700e603bc05387512e66000c0a6814f00ea1374454803b0739029e005800500ae032400b88c1077a015409c80290b9a17041a287d70b8e03bc53180eb00ea0286a559151117a3c5c05c40758016053426e954080770a343d74029800a0d1402b87d7112a170c2e285f90176099446083bd01de015400b8139015601d416780730192032c13b802903ce019c3a88003029a52ac99f91510076092a001c0cb04ee034c05081790006454415940a1819609dc191850f0a7606dc0508213017a22f2050caa314b633440628fa7117a093c78b4067801603ac9b9814c80531f5c10c825f25ce1acc241944700ce454448640058016015c0648055019623041de8017027202ac13b80ef0fae11a404b813b01360a5405382372966034c0758029208e04fc3a8825f061e12a40508483039e071c12580030009025e0058469068a225430180972a0e0b446b681e92d6201da055c00b068a1f5c0548eed1f1211a407a81e92a56222c0a682912e61005e005805500ae23041de80ef068a1f5c04780ab112a214400b8ece8197068c0d4890c802f002c09a80cb001603442948181002e0e7a068c00b01f2298c9b980d1002e0ea2065c00b08d238547a140ab801604d407c8095052a180c0f495071115025600585c50b86060202ac00b1182015402b83bd012a1f3c97c80ca812b015412340919d8a4e2202ac00b11820254055805701924db41de80ef23960d143eb805100aa526c00882a5019a03a40768091043203dc615948101e103de8e5939f031e2492048c557203656dc39984a7126a02441a98bb281e303a48e581cd1856129c2aa9453000607246b940cd801603c406683871bde072c0df8d6c81e3002c8e587d7116e03344568a63070e406c2aa82190d123c9c0e18d6c819b002c04791cb068a1f5c45b8f25011a1ea4458408d801602ec8e58279112a02342e2953f0cad02ee43386011129025602b80bb00161f5c46083bd01de01148e588b7012a03c45314045916e046c022946f1d9e40aa04ac8c1077a03bc064809500bf033402f40ef9f42002a04ac00b01920d143eb8055012a22dc46083bd01de3b3c10c82792ca20a4412f80eb1e720e5c11b84c9059e4b9a077d1cb116e03bc078c55504f2372434440ef801603ac0688155038e0ea47a18fb508622a8c54e8a2d0c723e4c0ee409580161f5c45b809510ce155c80d82332bba0a6413c822d14a622b444a946f01d6034419a813b02ed02ee06480bb0069015e07095ef00ae0ad4460405784de002c4608057009e50dc1de87dd1b4608ec0b69305184a470c19c8c59073a472c0cb81b519fe0ab202bc00b1182013ca1b80570d1a51e44548a6309fe4b64796405780ae002a055c3d1015503b61e88b7281c30384038c08311790186005954f00e2018203dc00b0632014c02c868d26a651e49f0807b0d8e0e7c902936900ee084c8fb8afa81c3002c1b795871179037612283b70332413a045c00b14c60cbc45683452096022c4078afb07c60c7c41981fb10fe0a8a06dc11725b5035e0b382ac81ab002c06487cf01971d1c8e582cd02e5032600587cf0e8e09c407e823b064a4ca46c740c7801636d423487cf013a01dc07d830101e60ac43a383890cae0324329852d07d2298c0b3810301a219dc0b940c597761cdc0f140bda98a1f1c85240bb801622dc3eb82b707ce51e4a0a868d01f21724141818326d247ac1e940499fda012205ccbb30f8e2eea05ac00b1f1222dc430874f0fae2d9c80d825104f24c7c10c91cb01de057a054c861015102be005874f015e204406c961114c6558407d84f5011902ce00588610e9e023c0e9406b80160c6445b88610e9e1f5c5b382511bc609e4a298a63273e0ea403540b180160c6445b88610e9e40cc1d0829b04f20cbc3eb831d193102be174874f00ea0e7c089409d80161d1c8e140999af22dd2049d48d00150216005882f0e9203644078a6311620c8cab1933a8107435c5ef87cd172500960058025046a0c04531950b01fe0eba037c83900de03a405381a680df002c03a83190e920c9cafd93d5094e009499d8de9076d0186005846900ee029c11e800b01320e7202cc00b07d21a342d7404780160ba41cf83270846103c1cc4039804645540c58e66806b002c07c82ff07120e7c14a403380160f9c0dd80331152411c792832727f100ce00583e703760d14458903314c6032c19793f902a24ff2006c39f094e0032018c0230d9a0f02011c369001500867a5803280333674569400d86320cea005c00d0015005e97b9342802b051c26f401184be3572007c7c50e7a5c6c68d8a7111d21fd436381448017230400a8701083a0054460801101be1824380810d0d9a0314005800f0032008c08e8009002e396479790ff069e0d4454e885710b216040e289ef121a06cc92440199182004406f8015018a0434007800b0f9e1d1c1a2834b002e20bc03740178c121c04086811d00123cbc04887f121fd00464608015021a1b340628125001e002c3c4875b003236d4380810d018a004428b802309be047400494231e5e2144486801702020d2c2574017890636d43e78747116e406c13c93a50c060a4c03b831d085605940b091648023) (ReplayFast.packedGroup 6 0x12240eb804f22864f8c01b89e70b6e209c36e8ec507c2095c0ba40238006137c0908e410912109400182e9028602f400d9205037240f445688510df60372006c00700ae000c00684ab0056028c3808023005a101403980670086037c1028a29153a396449b88270071010e001800700ae1c04255802b01a2030c021812b0f7e0f34129890910a2011c0808031862633440184047800e015c001804701da2294021812b01a2030c03380730956186c0188105029a26740269376808f1c047c4883501424dfc09c404380ce015405b8149008647dc2508093037a029201fc1050006001c02b802b1d3228b4018402d800609b40064023800611aa006c003000e003401180df0dae000c033802d007e00a40498d43020100b6001800700e6028c08e80090002084c9198aa5090629d4b5c84268047000c00684ab0056028c023812b0f7e00b408e8f6714ce008a016c09f0059008e0018057000e00ac551893714e6028c39a811d0012000410981eb0dba008a023c00d05d2019c0398055016e04440788075073e055c096814502b201f40538f5b0149003600180a309be0034001800700ae037c24a802b0e6a04143de8f651a4a0a3c1ad8455104e110c237401d8006001c01589370006001c02b802b243e32b41c6400d8006075c26f80a3001a04ac129801d018601fc019c003000e026c02584df0d1a01ec029814f1546041c048401d8006001c02b802b08aa12543cf890b138a216c6b08d1b18c624dc9108fed12e9003600184df00fe000c26f84950146052c00180a3005604143de803500a20154174801d115203ec055832f011647dc432833f001a09140628f59038e029200ec00300aa0ba426f802b01e20e7c1938833003a00cc02381550862295c31c8f9280af000c0924007821a000e003800320be2302001c0e501c21d1c45e87b900ae316400180f51086032c04a800701fe01c409f809d290a034a072c8c107a222f40038b790f8e2dc2070c00701c25a1205cc0a10216363c07c405d8e8e1f3c09f882f022e0172053c39f06b20eda022c82f0e924b8401f804503ea129c12285bf0171025602b87dd02a204a46c780a101950066014801880bf0ba4060815f0276042c02f8656803f019c03987d700aa007c0778751014e05c40ae4043899e03b409c80a11f1100be174807300ce015405b80f101ca0e7c09681450c9a0d6404a85ce80431d3c0338043043e0082005c61b116e01cc0af800b028e1d440b8802e81db133c032821f082604e40508012805b0ba403980670182057c0a696110059027e30d807302ae00fc05c822b01ee07d415f809e81cb039409c405f873e0e24065805f00ed00be076802f05d20dc20afc07305d222c2016c7570501008e011802c801707dc005415d88f2002a0a8c3db0015053618d800a80cb019400541498376002a0a3c32d001505160ea800a82870bfc0054087810e002a0a0c3a10015006e00d800a80fb01f4005413f9b46002a09dc4d9001504b6096800a82730904005413787ba002a09ac023070504be1bd800a816f02dc0054123a242002a08fc6630015046e29e800a82330c04005411386de002a088c3b10015042e568800a81fb093400540fb94c6002a07cd0f3001503de75a800a811f023c00540f584e2002a078cf2500150396072800a81db0b0400540eba966002a06dc02308a5034e33e800a81a353bc00540cb9a5a002a062c469001502f6a3c800a8177008c3cd40b9a68a002a05ad063001502ae819800a81533c0c00540a79ae2002a052cd6d0015028607d800a813703e4005409981ea002a049cc3f0015020e01183e481030e740054075872e002a039c35d001501c6230800a80cf115c005405f847a002a02bc23b001501561f3800a80970fa4005401981820062022c00b0632045c1ae8749007e4b8413f84db094e202c122400780160114001835d0096015404187470f72027400380db108638ec4254019801600641918f4080ab002c003800306ba01140259437117d012e00583ed047605b40494019801600fc00c4045800e096a00cc2c71d221d5c9a288330221001e00580070006115c1ae960107d2212c1cb808101d614ac4218f2100e1001e123805f0016000c22b94ef129e0d7445e80bd2b0e001c304801904262a1c54e401980161824001845706ba02a45438819153a2002003c00b0006115c1a281e129de0fa445e95871d9e03bc05e87b9129e01b44748aa3153a2a9c5168cd114a2006401d800729a62f7478f8fa6800f1f1c4be800717b100ee005832306ba09e402280eb06a900a6005831908ae0d740a040039182000caf78057022e0ad400588c1286e1f5c02783bd116e00a47998ce325f222bc53184ff008a3782014cccb002f002c45b87d704f2094453180eb002e05fcaa040178fae005c44c8891068202d404d40178466180a001c0031182096402a83cf2159000e0058057019223041de80ef068a1f5c02a80cb0006014408194b3054a001407686d7002e084c47488190151005e4608aa319a2076c1e88098800b002c06487d7056e029400288511e5e005c1cf812c802f002c792807707160e24329400580161f5c15b808f068a225402590a11e4a22a4815400380ae03240018851117a30f405c400380ae032400b88c1077a015409c80ab01de001403980290a16)) (q (ReplayFast.packedGroup 6 0x33c0108b4a801b000400580c90f9e03f4181400b800600340908f37001500362558003000a037c01f800b800e000c00581210056001406f8001004e1b5c08e800904262a8c5538a5b12da29440078319001a030c0ef8ecb0e621bec0e68107020a0d240278132801f000c05f400d800e000c0058121000a009c06f86d704262a8c52d8009023a045c0158001116e04140d5819f04160b6c428812b0f72094401d80168017000c00380570956001406f86d70356002c08081f11d2628b409a400b8006001c02b8005001603a406180df020a06ac36b802b000222dc18c800d02560f343e582db023a00a426f81d7092a04548b58a5714522a745978add003a182c306821b0ae9003600380030016014400281ab0056037c00087d700aa0d140fc806b054a39640e082172081002e0018007000a037c0d586d70956049c005803d0201002e00380030096049c00281ab020a00ac06f8001116e0c64005812b010e1f2c16d811d10c20034933811b0f5d003600088610096021c18e881710220c9c7c48835018a026476880808017001c001865b000a037c36b84ab000209ac0fc806b1cb204740e0801f15462a9c26f81d71d8a294424a8c3d24363fbc2a787b10c1a273c04185ba800b000c00581211e6e00040028db50f9e027403b80b905d20e2432b852d001a035c0d08118801b002c000805d0009002e0018001000a1f3c05c8db5018a0464079809d00ee032409580c70016030c0068101020607b43298d3709be066424180a8801b000400287cf017236d4062811901a9002e00180d100b20052002c003000a000400681211b62040479b800a801b000c0038057001a030c255800f020200c4001800700ae0034061800f0202043c0f884ab000a101401580010f1201b402d811d0382004409583cd020a01343e5828f00262a8c5538a5b12da33447c88a5120720884098866904e61ec4874818d0719004e001800700ae00ac47481eb0dba036c17182df00d10046047802e801f015c0038003000a00ac00088b70c3604bc08e80090382002c3808fb51e5e2a8c54e885710b2296c4f78fef121a157c17289f30f16003c095821b03de2d7a007c0070006015c0008005001622dc30d812f023a0024797885710b21c047f7855f03823ed4551890d153a27bc17289f30f1607cc42880730fae03c41a2808f01190016001800709be00340618001000a04ac0078121022e0f7c07193e2801f000c00284df21e201fc001800700ae196c00680c302560f3426f849503ae00ac3178001001e02c408e81c1020a1f2c14780111546296c76289f3207239d41fa84f3021212c2008c007195a488402b8048800b001c00184df001a030c00080050242013c72e821127c604040588008800b00043eb8055068a03bc0288011293603ac15280cd02060012006c003001a048479b8003002600340908001001602fa009c003001a048426f8e41000e000c009800d04d2048426f8489022e000417480e326ca243454e81f1116e1a3408a40138006003400980730036107a009c00d0006048426f8489022e00046a081012d5a005a006c00301a2137c8788003001a034426f807f05d2026c000804b01a222dc34681830066014c0a7811f1d9e0924b8e400f8006000440c800910c202ba006c003000e000406881d700961f5c1a280ef0166023c00481c1001a1b34797808910a2023404b400d8006034426f803500fd00060018013001e00340008003000e015c03384ab01be1b443048073080a1c041028a29153a292c0208e5922aa1cac0c380ba801b000c006801382423cdc000400d800600040c8800f001a1d2441780010e023714039880f00ca4e4420994f1016a004a007c00304da0006001802500c6000c0078025001a028c089812b0002006408e80030e7a040406f860704a604143e285451b5648cc1d5929e8033008c00c800c8003000c011800d00320002012c00d0046003c02f402380060bcc001802310a206e2011c023001a003c0608084804700344178749001e0ba406080ab028214b4197812327a9003e001800d0632003c0118045044d008e001800f0242137c01680070006003c09084df091210e40068749105e04fc09581d7033a039c485400f8006003c051802300ce00a408e800900021cf4001800700e6037c72c890b154a120c53a93668047000c26f82bb0006137c61e8003001a20bc3a4800f022604ac051885110b621740428811101e036445482a7064e000c02b8007018a137c24a81d701be12ac18c80a30dae008c061879f138a272c7628d1b13a6294409a92210822352c37d850900de25ec01280ad02b5008e0258060801f000c006831900b2030c001800d022604ac0518023003204740048001000e000c78d86fb001e0412011c00700060034089812b079a028c12984ab09be075c24a9073121627144e4885b10ba346c4e98d27218e3fb442281050f8a054a006c003001a107c001800d02423cdc001800d0242008c0ca8037013e009a01bc0030881006e00d81428047000c02b8007001a048426f802d091210e4051802b0e6a009c011812b0f7e5a4c9bd80370186488c75e81df07be279c4f281fd14b6346cb1a87c8806f000c26f8489084a000c003812b028606743639652805b000c2254023800600ac0118003000e015c061812109be) (q (ReplayFast.packedGroup 2 0x595c44c82f5051201e2003c00300ae001c00280df0dae12ac000800b0f9e1d1c004810103e2181c6dd8135146e293451683110e0e43dc744804119ce04f2004c003000e001406f86d70002002c06487cf01fa00340048e59154628b48d88511026e477a004c0030002002c06487cf013a2064004865d10c2) (ReplayFast.packedGroup 1 0x3000e0c5c001800100161f3c0038117000a048400788b70e8e0b741bf90cf274a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h48 h58 h59 h61 h63 h64 h91 h100 h112 h120 h122 h125 h127 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z814,Z3651,Z814,Z814⟩,⟨(R Z1425 u91 91),Z4133,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u120 Z2040 120)⟩,⟨⟨(R u7 Z294 7),(R u120 Z2897 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z974,Z3823,Z974,Z974⟩,Z1533,Z2218⟩,⟨⟨Z471,(R Z3208 u125 125),Z471,Z471⟩,⟨(R u7 Z1116 7),Z3947,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨(R u6 Z641 6),Z3472,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1296,Z4030,Z1296,Z1296⟩,Z1869,(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3699,Z858,Z858⟩,Z1466,(R u121 Z2100 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3875,Z1001,Z1001⟩,Z1563,Z2289⟩,⟨⟨(R Z524 u91 91),Z3318,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1152 71),Z3967,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1707,(R u48 Z2437 48)⟩,⟨⟨(R u70 Z676 70),Z3514,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1325 27),Z4052,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R Z1903 u69 69),Z2625⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2790 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3733,Z894,Z894⟩,Z1490,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u65 Z399 65),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z3906,Z1041,Z1041⟩,(R Z1612 u64 64),(R Z2326 u125 125)⟩,⟨⟨Z566,Z3372,Z566,Z566⟩,⟨(R u120 Z1202 120),Z3989,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1751,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z720 71),Z3570,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u27 Z1377 27),Z4087,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u70 Z1941 70),Z2655⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2833 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,Z3783,Z937,Z937⟩,Z1513,Z2185⟩,⟨⟨Z437,(R Z3102 u122 122),Z437,Z437⟩,⟨(R u6 Z1073 6),Z3926,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1634,Z2348⟩,⟨⟨Z609,Z3424,Z609,Z609⟩,⟨(R u121 Z1252 121),Z4009,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1800,Z2560⟩,⟨⟨Z760,Z3613,Z760,Z760⟩,⟨Z1393,(R Z4108 u100 100),Z1393,Z1393⟩,(R u7 Z1978 7),(R u120 Z2691 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2739,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z828 65),Z3656,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1450 u61 61),Z4138,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 Z302 71),(R u120 Z2901 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z978,Z3833,Z978,Z978⟩,(R u63 Z1538 63),Z2222⟩,⟨⟨(R u27 Z477 27),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1124 7),Z3953,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1682 65),(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨(R u6 Z648 6),Z3483,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1301,(R Z4036 u100 100),Z1301,Z1301⟩,Z1880,Z2594⟩⟩,⟨⟨⟨Z35,(R Z2776 u56 56),Z35,Z35⟩,⟨Z868,Z3707,Z868,Z868⟩,(R Z1477 u125 125),(R u121 Z2107 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z2938 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1013,Z3879,Z1013,Z1013⟩,(R (R Z1586 u91 91) u127 127),(R Z2301 u61 61)⟩,⟨⟨Z528,Z3322,Z528,Z528⟩,⟨Z1158,Z3973,Z1158,Z1158⟩,Z1724,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z686,Z3522,Z686,Z686⟩,⟨(R u27 Z1333 27),Z4057,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u6 Z1914 6),Z2633⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2794 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3756,Z898,Z898⟩,Z1494,Z2154⟩,⟨⟨(R u65 Z408 65),Z3084,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1051 u69 69),Z3912,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1617,(R u48 Z2330 48)⟩,⟨⟨Z574,Z3378,Z574,Z574⟩,⟨Z1216,Z3993,Z1216,Z1216⟩,Z1763,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z727 71),Z3577,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u27 Z1381 27),Z4092,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u70 Z1949 70),Z2662⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2839 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z950 u91 91),Z3789,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1518,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z448,(R (R (R Z3179 u58 58) u61 61) u64 64),Z448,Z448⟩,⟨(R u70 Z1086 70),Z3930,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1638,Z2363⟩,⟨⟨Z616,Z3432,Z616,Z616⟩,⟨Z1269,Z4015,Z1269,Z1269⟩,Z1806,(R Z2566 u58 58)⟩,⟨⟨Z777,Z3617,Z777,Z777⟩,⟨Z1413,Z4114,Z1413,Z1413⟩,(R u71 Z1994 71),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2748 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3663,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1454 u61 61),Z4151,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z310 71),(R u120 Z2906 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z982,Z3840,Z982,Z982⟩,(R u63 Z1543 63),Z2265⟩,⟨⟨(R u27 Z490 27),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1130 7),Z3957,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1693,(R u63 Z2399 63)⟩,⟨⟨Z656,Z3495,Z656,Z656⟩,⟨Z1309,Z4041,Z1309,Z1309⟩,Z1886,Z2607⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2781 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3713,Z876,Z876⟩,Z1481,Z2122⟩,⟨⟨(R u1 Z373 1),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z3897,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1590,Z2306⟩,⟨⟨(R Z551 u44 44),Z3328,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1186 u56 56),Z3979,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R Z1741 u100 100),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3545,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1343 27),Z4077,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u6 Z1921 6),Z2643⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2806,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z905,Z3762,Z905,Z905⟩,Z1500,(R Z2164 u122 122)⟩,⟨⟨Z417,Z3088,Z417,Z417⟩,⟨(R Z1056 u69 69),(R Z3916 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1622,Z2335⟩,⟨⟨Z578,Z3385,Z578,Z578⟩,⟨(R u57 Z1226 57),Z3997,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1783,(R u121 Z2528 121)⟩,⟨⟨Z735,Z3589,Z735,Z735⟩,⟨(R u27 Z1385 27),Z4097,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z1958,Z2675⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2886 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z3803,Z954,Z954⟩,Z1523,Z2202⟩,⟨⟨Z454,(R (R Z3184 u58 58) u64 64),Z454,Z454⟩,⟨(R u70 Z1095 70),Z3936,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),(R Z2376 u112 112)⟩,⟨⟨Z625,Z3437,Z625,Z625⟩,⟨Z1280,(R Z4020 u100 100),Z1280,Z1280⟩,(R Z1820 u44 44),Z2571⟩,⟨⟨(R Z791 u112 112),Z3621,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1417,Z4120,Z1417,Z1417⟩,(R u71 Z2002 71),Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3675,Z847,Z847⟩,⟨Z1459,Z4159,Z1459,Z1459⟩,Z2086⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z2910 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z995,Z3866,Z995,Z995⟩,(R u63 Z1550 63),(R (R Z2275 u100 100) u112 112)⟩,⟨⟨Z504,(R u120 Z3305 120),Z504,Z504⟩,⟨(R u71 Z1144 71),Z3961,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1699,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨(R u70 Z668 70),Z3508,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1319 u122 122),Z4046,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1895,(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2785,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3719,Z884,Z884⟩,Z1485,(R Z2139 u44 44)⟩,⟨⟨(R u1 Z383 1),(R (R Z3050 u91 91) u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,Z3902,Z1034,Z1034⟩,Z1608,Z2317⟩,⟨⟨Z556,Z3337,Z556,Z556⟩,⟨Z1194,Z3983,Z1194,Z1194⟩,(R Z1745 u100 100),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z704 7),Z3564,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4081,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z1926,Z2647⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u63 Z2821 63),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z3776,Z921,Z921⟩,Z1509,(R Z2169 u122 122)⟩,⟨⟨Z427,Z3098,Z427,Z427⟩,⟨(R u6 Z1065 6),Z3920,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1627,(R u48 Z2342 48)⟩,⟨⟨(R Z601 u5 5),Z3412,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4003,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1794 u100 100),Z2537⟩,⟨⟨(R u48 Z749 48),Z3595,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1389,(R Z4103 u100 100),Z1389,Z1389⟩,(R u7 Z1973 7),Z2682⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2892 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z960,Z3811,Z960,Z960⟩,Z1529,Z2214⟩,⟨⟨Z463,Z3204,Z463,Z463⟩,⟨(R u70 Z1102 70),Z3943,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1658 1),(R Z2381 u112 112)⟩,⟨⟨(R Z631 u69 69),Z3445,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1292 u58 58),Z4025,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1825 u44 44),Z2580⟩,⟨⟨(R u1 Z802 1),Z3635,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1421,Z4126,Z1421,Z1421⟩,Z2011,(R Z2725 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3652,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1426 u91 91),Z4134,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R (R Z2059 u100 100) u112 112)⟩,⟨⟨(R u7 Z295 7),(R u120 Z2898 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z3824,Z975,Z975⟩,Z1534,Z2219⟩,⟨⟨Z472,(R (R Z3209 u122 122) u125 125),Z472,Z472⟩,⟨(R u7 Z1118 7),Z3948,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1676 65),(R u48 Z2387 48)⟩,⟨⟨(R u6 Z642 6),Z3477,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1297,Z4032,Z1297,Z1297⟩,(R Z1874 u5 5),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3701,Z860,Z860⟩,Z1468,(R u121 Z2102 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3876,Z1002,Z1002⟩,(R (R Z1582 u91 91) u127 127),(R Z2297 u61 61)⟩,⟨⟨(R Z525 u91 91),Z3319,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u71 Z1153 71),Z3968,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1710,(R u48 Z2439 48)⟩,⟨⟨(R u70 Z677 70),Z3515,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1327 27),Z4053,(R u27 Z1327 27),(R u27 Z1327 27)⟩,Z1905,Z2629⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2791 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3735,Z895,Z895⟩,Z1491,Z2147⟩,⟨⟨(R u65 Z402 65),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1043,Z3907,Z1043,Z1043⟩,(R Z1613 u64 64),(R Z2327 u125 125)⟩,⟨⟨Z568,Z3373,Z568,Z568⟩,⟨(R u120 Z1204 120),Z3990,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1752,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z721 71),Z3572,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u27 Z1378 27),Z4088,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u70 Z1944 70),Z2656⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2835 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z945 u91 91),Z3784,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1514,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z440,(R Z3104 u122 122),Z440,Z440⟩,⟨(R u6 Z1074 6),Z3927,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1635,Z2360⟩,⟨⟨Z610,Z3425,Z610,Z610⟩,⟨(R u121 Z1260 121),Z4010,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1802,(R Z2562 u58 58)⟩,⟨⟨Z766,Z3614,Z766,Z766⟩,⟨Z1394,(R Z4110 u100 100),Z1394,Z1394⟩,(R u71 Z1988 71),(R Z2697 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2742,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3658,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1451 u61 61),Z4147,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z303 71),(R u120 Z2902 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z979,Z3835,Z979,Z979⟩,(R u27 Z1539 27),Z2252⟩,⟨⟨(R u27 Z480 27),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1126 7),Z3954,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1684 65),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨(R u6 Z650 6),Z3488,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1303,Z4037,Z1303,Z1303⟩,Z1881,Z2600⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2777 u56 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3708,Z872,Z872⟩,(R Z1478 u125 125),(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z2942 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1017,Z3881,Z1017,Z1017⟩,Z1587,(R Z2302 u61 61)⟩,⟨⟨Z529,Z3323,Z529,Z529⟩,⟨Z1163,Z3974,Z1163,Z1163⟩,Z1725,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3524,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1334 27),Z4058,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u6 Z1915 6),Z2639⟩⟩,⟨⟨⟨Z141,Z2796,Z141,Z141⟩,⟨(R u27 Z900 27),Z3758,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1496,Z2156⟩,⟨⟨(R u65 Z409 65),Z3085,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1053 u69 69),Z3913,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1618,(R u48 Z2331 48)⟩,⟨⟨Z575,Z3380,Z575,Z575⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3994,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1768,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z729 71),Z3578,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u27 Z1382 27),Z4093,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u70 Z1950 70),Z2663⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2844,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3791,Z951,Z951⟩,Z1519,(R Z2196 u59 59)⟩,⟨⟨Z450,(R (R (R Z3180 u58 58) u61 61) u64 64),Z450,Z450⟩,⟨(R u70 Z1089 70),Z3933,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1639,Z2365⟩,⟨⟨Z618,Z3433,Z618,Z618⟩,⟨Z1274,Z4016,Z1274,Z1274⟩,Z1811,(R Z2567 u58 58)⟩,⟨⟨(R Z787 u112 112),Z3618,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1414,Z4116,Z1414,Z1414⟩,(R u71 Z1997 71),Z2704⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2750 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3665,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1455,Z4153,Z1455,Z1455⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z311 71),(R u120 Z2907 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z986,Z3841,Z986,Z986⟩,(R u63 Z1544 63),(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u27 Z493 27),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1132,Z3958,Z1132,Z1132⟩,Z1695,(R u63 Z2401 63)⟩,⟨⟨(R u70 Z661 70),Z3498,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,Z4042,Z1312,Z1312⟩,Z1889,(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2782 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3715,Z878,Z878⟩,Z1482,Z2124⟩,⟨⟨(R u1 Z376 1),(R u121 Z3027 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),Z3899,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1593,Z2307⟩,⟨⟨(R Z552 u44 44),Z3331,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1187 u56 56),Z3980,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R Z1742 u100 100),Z2488⟩,⟨⟨(R u7 Z700 7),Z3546,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4078 u100 100),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u6 Z1923 6),Z2644⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u63 Z2817 63),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u27 Z907 27),Z3763,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1502,(R Z2166 u122 122)⟩,⟨⟨Z421,Z3095,Z421,Z421⟩,⟨Z1057,Z3917,Z1057,Z1057⟩,Z1623,Z2339⟩,⟨⟨Z579,Z3386,Z579,Z579⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3998,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1784,(R u121 Z2529 121)⟩,⟨⟨Z739,Z3591,Z739,Z739⟩,⟨Z1386,Z4099,Z1386,Z1386⟩,(R u7 Z1965 7),Z2677⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2887 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z955,Z3805,Z955,Z955⟩,Z1525,Z2203⟩,⟨⟨Z457,Z3198,Z457,Z457⟩,⟨(R u70 Z1097 70),Z3939,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1649 1),(R Z2377 u112 112)⟩,⟨⟨(R Z627 u69 69),Z3439,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1283,Z4021,Z1283,Z1283⟩,(R Z1821 u44 44),Z2573⟩,⟨⟨Z792,Z3623,Z792,Z792⟩,⟨Z1418,Z4121,Z1418,Z1418⟩,(R u71 Z2003 71),Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3677,Z849,Z849⟩,⟨Z1460,Z4160,Z1460,Z1460⟩,(R u121 Z2093 121)⟩,⟨⟨Z315,(R u120 Z2911 120),Z315,Z315⟩,⟨Z998,Z3868,Z998,Z998⟩,(R u63 (R u27 Z1552 27) 63),Z2276⟩,⟨⟨Z507,(R u120 Z3308 120),Z507,Z507⟩,⟨(R u71 Z1146 71),Z3962,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1701,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R u70 Z670 70),Z3509,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1320 u122 122),Z4049,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1900 u69 69),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3721,Z886,Z886⟩,Z1486,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u1 Z385 1),Z3052,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z3903,Z1035,Z1035⟩,(R Z1609 u64 64),(R Z2323 u125 125)⟩,⟨⟨Z562,Z3339,Z562,Z562⟩,⟨(R u120 Z1196 120),Z3984,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z706 7),Z3566,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4083,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u70 Z1935 70),Z2649⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u63 Z2823 63),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,Z3778,Z925,Z925⟩,Z1510,Z2170⟩,⟨⟨Z431,(R Z3099 u122 122),Z431,Z431⟩,⟨(R u6 Z1067 6),Z3921,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1628,(R u48 Z2343 48)⟩,⟨⟨(R Z602 u5 5),Z3413,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4004,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1795 u100 100),Z2541⟩,⟨⟨(R u48 Z752 48),Z3596,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1390,(R Z4104 u100 100),Z1390,Z1390⟩,(R u7 Z1974 7),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z2893 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z965,Z3816,Z965,Z965⟩,Z1530,Z2215⟩,⟨⟨Z466,(R (R Z3205 u122 122) u125 125),Z466,Z466⟩,⟨(R u70 Z1103 70),Z3944,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1659 1),Z2382⟩,⟨⟨Z633,Z3446,Z633,Z633⟩,⟨(R Z1293 u58 58),Z4026,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1852,Z2583⟩,⟨⟨(R u1 Z804 1),Z3641,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1422 u91 91),Z4127,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u48 Z2016 48),(R Z2726 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2736,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),Z3653,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1428,Z4135,Z1428,Z1428⟩,Z2064⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z2899 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z976,Z3825,Z976,Z976⟩,(R u27 Z1535 27),Z2220⟩,⟨⟨Z473,(R Z3210 u122 122),Z473,Z473⟩,⟨(R u7 Z1120 7),Z3951,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1679 65),(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨(R u6 Z644 6),Z3479,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1298,Z4034,Z1298,Z1298⟩,(R Z1875 u5 5),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2770,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3703,Z863,Z863⟩,Z1471,(R u121 Z2104 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2936 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3877,Z1003,Z1003⟩,(R (R Z1583 u91 91) u127 127),(R Z2299 u61 61)⟩,⟨⟨(R Z526 u91 91),Z3320,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u71 Z1155 71),Z3969,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1715,(R u48 Z2444 48)⟩,⟨⟨(R u70 Z679 70),Z3517,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1328 27),Z4054,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u6 Z1909 6),Z2630⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2792 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3737,Z896,Z896⟩,Z1492,Z2148⟩,⟨⟨(R u65 Z403 65),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1045,Z3908,Z1045,Z1045⟩,Z1614,(R Z2328 u125 125)⟩,⟨⟨Z569,Z3375,Z569,Z569⟩,⟨(R u120 Z1207 120),(R Z3991 u100 100),(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1754,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z723 71),Z3574,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u27 Z1379 27),(R Z4090 u100 100),(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u70 Z1946 70),Z2657⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2836 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z948 u91 91),Z3786,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1516,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z442,Z3158,Z442,Z442⟩,⟨(R u6 Z1076 6),Z3928,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1636,Z2361⟩,⟨⟨Z612,Z3427,Z612,Z612⟩,⟨(R u121 Z1261 121),Z4011,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1803,(R Z2563 u58 58)⟩,⟨⟨Z768,Z3615,Z768,Z768⟩,⟨Z1401,(R Z4111 u100 100),Z1401,Z1401⟩,(R u71 Z1991 71),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2745,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3660,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1452 u61 61),Z4148,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z308 71),(R u120 Z2903 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z980,Z3837,Z980,Z980⟩,(R u27 Z1540 27),Z2253⟩,⟨⟨Z481,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z481,Z481⟩,⟨(R u7 Z1127 7),(R Z3955 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1685 65),(R u63 Z2394 63)⟩,⟨⟨(R u6 Z651 6),Z3489,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1306,Z4038,Z1306,Z1306⟩,Z1883,Z2601⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2779 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3710,Z873,Z873⟩,(R Z1479 u125 125),Z2112⟩,⟨⟨Z368,(R u121 Z2943 121),Z368,Z368⟩,⟨Z1019,Z3895,Z1019,Z1019⟩,Z1588,Z2303⟩,⟨⟨Z533,Z3325,Z533,Z533⟩,⟨Z1168,Z3975,Z1168,Z1168⟩,Z1727,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3525,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1336 27),Z4060,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u6 Z1918 6),Z2641⟩⟩,⟨⟨⟨Z161,Z2797,Z161,Z161⟩,⟨Z902,Z3759,Z902,Z902⟩,Z1497,Z2158⟩,⟨⟨(R u65 Z411 65),Z3086,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1054 u69 69),Z3914,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1620,(R u48 Z2332 48)⟩,⟨⟨Z576,Z3382,Z576,Z576⟩,⟨(R u57 Z1223 57),Z3995,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1769,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z730 71),Z3579,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u27 Z1383 27),Z4095,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u70 Z1951 70),Z2667⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2845,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z3792,Z952,Z952⟩,Z1520,Z2198⟩,⟨⟨Z451,(R (R (R Z3181 u58 58) u61 61) u64 64),Z451,Z451⟩,⟨(R u70 Z1091 70),Z3934,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,Z2372⟩,⟨⟨Z619,Z3434,Z619,Z619⟩,⟨Z1275,Z4018,Z1275,Z1275⟩,Z1812,Z2568⟩,⟨⟨(R Z789 u112 112),Z3619,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1415,Z4117,Z1415,Z1415⟩,(R u71 Z1999 71),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2751 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3666,Z840,Z840⟩,⟨Z1456,Z4155,Z1456,Z1456⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z312 71),(R u120 Z2908 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z988,Z3854,Z988,Z988⟩,(R u63 (R u27 Z1547 27) 63),(R (R Z2271 u100 100) u112 112)⟩,⟨⟨Z496,(R u120 Z3301 120),Z496,Z496⟩,⟨(R u71 Z1139 71),Z3959,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1696,Z2419⟩,⟨⟨(R u70 Z664 70),Z3500,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1317 u122 122),Z4043,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1890,(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2783 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3716,Z880,Z880⟩,Z1483,Z2126⟩,⟨⟨(R u1 Z377 1),(R u121 Z3028 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1028 u5 5),Z3900,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1595,Z2309⟩,⟨⟨(R Z553 u44 44),Z3333,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1191,Z3981,Z1191,Z1191⟩,(R Z1743 u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z701 7),Z3550,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4079,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u6 Z1924 6),Z2645⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2819,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z913 27),Z3764,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1505,(R Z2167 u122 122)⟩,⟨⟨Z424,Z3096,Z424,Z424⟩,⟨(R u6 Z1060 6),Z3918,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1624,(R u48 Z2340 48)⟩,⟨⟨Z580,Z3388,Z580,Z580⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4001,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1786,(R u121 Z2531 121)⟩,⟨⟨Z745,Z3593,Z745,Z745⟩,⟨Z1387,Z4100,Z1387,Z1387⟩,(R u7 Z1967 7),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2889 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z958,Z3806,Z958,Z958⟩,Z1526,Z2204⟩,⟨⟨Z459,Z3199,Z459,Z459⟩,⟨(R u70 Z1099 70),Z3940,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1650 1),(R Z2378 u112 112)⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1290,Z4022,Z1290,Z1290⟩,(R Z1823 u44 44),Z2577⟩,⟨⟨(R u1 Z795 1),Z3632,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1419,Z4123,Z1419,Z1419⟩,(R u71 Z2004 71),(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3689,Z854,Z854⟩,⟨Z1462,Z4165,Z1462,Z1462⟩,(R u121 Z2096 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3873,Z999,Z999⟩,(R u63 (R u27 Z1553 27) 63),Z2277⟩,⟨⟨Z513,(R (R Z3313 u112 112) u127 127),Z513,Z513⟩,⟨(R u71 Z1148 71),Z3965,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1704,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u70 Z673 70),Z3510,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1321 u122 122),Z4050,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2787,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3722,Z889,Z889⟩,Z1487,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u1 Z386 1),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z3904,Z1037,Z1037⟩,(R Z1610 u64 64),Z2324⟩,⟨⟨Z563,Z3341,Z563,Z563⟩,⟨(R u120 Z1198 120),Z3987,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1748,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z714 71),Z3568,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1375,Z4084,Z1375,Z1375⟩,(R u70 Z1938 70),Z2650⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u63 Z2824 63),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z928,Z3780,Z928,Z928⟩,Z1511,Z2181⟩,⟨⟨Z433,(R Z3100 u122 122),Z433,Z433⟩,⟨(R u6 Z1069 6),Z3922,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1629,(R u48 Z2345 48)⟩,⟨⟨(R Z606 u5 5),Z3415,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u121 Z1249 121),Z4005,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1796 u100 100),Z2547⟩,⟨⟨(R u48 Z755 48),Z3598,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨Z1391,(R Z4106 u100 100),Z1391,Z1391⟩,(R u7 Z1976 7),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2895 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z972,Z3817,Z972,Z972⟩,Z1531,Z2216⟩,⟨⟨Z468,(R (R Z3206 u122 122) u125 125),Z468,Z468⟩,⟨Z1105,Z3945,Z1105,Z1105⟩,Z1661,(R u48 Z2383 48)⟩,⟨⟨(R u6 Z635 6),Z3452,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4027,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1855,Z2586⟩,⟨⟨(R u1 Z806 1),Z3642,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1423 u91 91),Z4129,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u48 Z2022 48),Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z826 65),Z3654,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1442,Z4137,Z1442,Z1442⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 Z301 71),(R u120 Z2900 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z977,Z3830,Z977,Z977⟩,Z1536,Z2221⟩,⟨⟨Z474,(R u63 Z3231 63),Z474,Z474⟩,⟨(R u7 Z1122 7),Z3952,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1681 65),(R u48 Z2389 48)⟩,⟨⟨(R u6 Z647 6),Z3481,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1300,Z4035,Z1300,Z1300⟩,(R Z1876 u5 5),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2771,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3706,Z866,Z866⟩,(R Z1476 u125 125),(R u121 Z2106 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2937 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3878,Z1004,Z1004⟩,(R (R Z1585 u91 91) u127 127),(R Z2300 u61 61)⟩,⟨⟨Z527,Z3321,Z527,Z527⟩,⟨(R u71 Z1156 71),Z3970,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1716,(R u48 Z2450 48)⟩,⟨⟨Z682,Z3519,Z682,Z682⟩,⟨(R u27 Z1330 27),Z4056,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u6 Z1912 6),Z2632⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2793 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3739,Z897,Z897⟩,Z1493,Z2150⟩,⟨⟨(R u65 Z405 65),Z3083,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z3911,Z1048,Z1048⟩,Z1615,Z2329⟩,⟨⟨Z571,Z3376,Z571,Z571⟩,⟨Z1210,(R Z3992 u100 100),Z1210,Z1210⟩,Z1760,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z726 71),Z3575,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u27 Z1380 27),Z4091,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u70 Z1947 70),Z2661⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2838 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z949 u91 91),Z3787,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1517,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z443,Z3178,Z443,Z443⟩,⟨(R u6 Z1077 6),Z3929,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1637,Z2362⟩,⟨⟨Z613,Z3428,Z613,Z613⟩,⟨(R Z1263 u91 91),Z4012,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1805,(R Z2565 u58 58)⟩,⟨⟨Z771,Z3616,Z771,Z771⟩,⟨Z1412,Z4113,Z1412,Z1412⟩,(R u71 Z1993 71),Z2701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2747 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z834 65),Z3661,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1453 u61 61),Z4150,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z309 71),(R u120 Z2904 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z981,Z3839,Z981,Z981⟩,(R u63 (R u27 Z1541 27) 63),Z2259⟩,⟨⟨(R u27 Z484 27),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1129 7),(R Z3956 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1687,(R u63 Z2396 63)⟩,⟨⟨(R u6 Z653 6),Z3491,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1307,Z4039,Z1307,Z1307⟩,Z1884,Z2606⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2780 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3712,Z875,Z875⟩,(R Z1480 u125 125),Z2117⟩,⟨⟨(R u1 Z370 1),(R u121 Z2944 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,Z3896,Z1022,Z1022⟩,Z1589,Z2304⟩,⟨⟨(R Z550 u44 44),Z3327,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1174,Z3976,Z1174,Z1174⟩,Z1736,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3536,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1339 27),Z4061,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u6 Z1920 6),Z2642⟩⟩,⟨⟨⟨Z164,Z2804,Z164,Z164⟩,⟨(R u27 Z903 27),Z3760,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1499,Z2161⟩,⟨⟨(R u65 Z412 65),Z3087,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1055 u69 69),(R Z3915 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1621,(R u48 Z2333 48)⟩,⟨⟨Z577,Z3384,Z577,Z577⟩,⟨(R u57 Z1225 57),Z3996,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1772,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z732 71),Z3581,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u27 Z1384 27),Z4096,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z1952,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z2858 u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z953,Z3801,Z953,Z953⟩,Z1522,Z2201⟩,⟨⟨Z453,(R (R Z3183 u58 58) u61 61),Z453,Z453⟩,⟨(R u70 Z1093 70),Z3935,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1644 1),Z2374⟩,⟨⟨Z622,Z3436,Z622,Z622⟩,⟨Z1277,Z4019,Z1277,Z1277⟩,Z1818,Z2570⟩,⟨⟨(R Z790 u112 112),Z3620,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1416,Z4118,Z1416,Z1416⟩,(R u71 Z2000 71),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2752 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3670,Z845,Z845⟩,⟨Z1457,Z4156,Z1457,Z1457⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z313 71),(R u120 Z2909 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,Z3861,Z990,Z990⟩,(R u63 Z1549 63),(R (R Z2274 u100 100) u112 112)⟩,⟨⟨Z501,Z3303,Z501,Z501⟩,⟨(R u71 Z1142 71),Z3960,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1698,Z2421⟩,⟨⟨(R u70 Z667 70),Z3505,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1318 u122 122),Z4045,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1892,Z2617⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2784,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3718,Z882,Z882⟩,Z1484,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u1 Z379 1),(R u121 Z3039 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z3901,Z1032,Z1032⟩,Z1601,Z2311⟩,⟨⟨Z555,Z3335,Z555,Z555⟩,⟨(R u120 Z1193 120),Z3982,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1744,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z703 7),Z3563,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4080,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u6 Z1925 6),Z2646⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u63 Z2820 63),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z916 27),Z3775,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1508,(R Z2168 u122 122)⟩,⟨⟨Z425,Z3097,Z425,Z425⟩,⟨(R u6 Z1063 6),Z3919,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1625,(R u48 Z2341 48)⟩,⟨⟨Z586,Z3390,Z586,Z586⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4002,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1789,(R u121 Z2532 121)⟩,⟨⟨(R u48 Z746 48),Z3594,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1388,(R Z4102 u100 100),Z1388,Z1388⟩,(R u7 Z1968 7),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2890 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z959,Z3809,Z959,Z959⟩,Z1528,Z2205⟩,⟨⟨Z460,Z3200,Z460,Z460⟩,⟨(R u70 Z1100 70),Z3942,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1656 1),(R Z2379 u112 112)⟩,⟨⟨(R Z630 u69 69),Z3443,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1291 u58 58),Z4023,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1824 u44 44),Z2579⟩,⟨⟨(R u1 Z798 1),Z3633,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1420,Z4125,Z1420,Z1420⟩,Z2005,(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3690,Z856,Z856⟩,Z1465,(R u121 Z2098 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3874,Z1000,Z1000⟩,Z1562,Z2283⟩,⟨⟨(R Z521 u91 91),Z3317,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1150 71),Z3966,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1705,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R u70 Z674 70),Z3512,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1323 27),(R Z4051 u100 100),(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R Z1902 u69 69),Z2623⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2788,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3724,Z892,Z892⟩,Z1488,(R Z2142 u58 58)⟩,⟨⟨(R u65 Z396 65),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z3905,Z1039,Z1039⟩,(R Z1611 u64 64),(R Z2325 u125 125)⟩,⟨⟨Z564,Z3352,Z564,Z564⟩,⟨Z1200,Z3988,Z1200,Z1200⟩,Z1749,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z717 71),Z3569,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u27 Z1376 27),Z4085,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u70 Z1940 70),Z2651⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2829 u56 56),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z3782,Z931,Z931⟩,Z1512,Z2183⟩,⟨⟨Z434,(R Z3101 u122 122),Z434,Z434⟩,⟨(R u6 Z1071 6),Z3925,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1632,Z2346⟩,⟨⟨Z607,Z3417,Z607,Z607⟩,⟨(R u121 Z1251 121),Z4006,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1797 u100 100),Z2548⟩,⟨⟨(R u48 Z758 48),Z3602,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1392,(R Z4107 u100 100),Z1392,Z1392⟩,(R u7 Z1977 7),Z2688⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u120 Z2896 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z973,Z3820,Z973,Z973⟩,Z1532,Z2217⟩,⟨⟨Z469,(R (R Z3207 u122 122) u125 125),Z469,Z469⟩,⟨Z1110,Z3946,Z1110,Z1110⟩,(R u65 Z1670 65),(R u48 Z2384 48)⟩,⟨⟨(R u6 Z638 6),Z3469,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4029,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1866,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3645,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1424 u91 91),Z4130,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R Z2034 u56 56),Z2730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
