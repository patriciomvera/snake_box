import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2458061 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16711876792) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 1187973) (lf 11208532131) (lf 11208532131)) (lf 16980091037) (lf 12765570287405265141786)) (node (node (lf 385055) (lf 3326223) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 12080021521) (lf 58827831877675) (lf 58827831877675)) (lf 55531042054213) (lf 140202699579551)) (node (node (lf 7822122132367603810436) (lf 3473719) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 26941189365801) (lf 123157785346106) (lf 26941189365801) (lf 26941189365801)) (lf 12249124497688531386436) (lf 125909316706469)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 8043744303020015894674) (lf 16980484301))) (node (node (node (lf 1089541) (lf 70927023595583) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (lf 17114325167) (lf 139103053766861)) (node (node (lf 270353) (lf 3522841) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 15704342545) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12027628456416746422278) (lf 1585337444088807456)) (node (node (lf 118208171532435) (lf 3277119) (lf 118208171532435) (lf 118208171532435)) (node (lf 483379) (lf 119860995244116) (lf 483379) (lf 483379)) (lf 7449747535) (lf 135255903748262)) (node (node (lf 12684861589) (lf 3441003) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 990910679573217428) (lf 17114718415))) (node (node (node (lf 1368199) (lf 70927023808609) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 10200743943) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 104466222612656) (lf 53332690034775)) (node (node (lf 82814444134824463330082835) (lf 3211559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218155) (lf 125354526933016) (lf 15906218155) (lf 15906218155)) (lf 12101424440460528091144) (lf 1013430876934635680)) (node (node (lf 10330428900450345582600) (lf 3195211) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638464533) (lf 128657491050586) (lf 31339638464533) (lf 31339638464533)) (lf 16040845519) (lf 13355938164705535475754)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 135804653084887) (lf 130857723101360))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582308) (lf 15033171975) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161584323) (lf 105784551419033653416149022)) (node (node (lf 46732801155093) (lf 3440943) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 15772442787)) (node (node (lf 50031738724379) (lf 3391829) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 138555109113976) (lf 828761849185206420) (lf 828761849185206420)) (lf 5704933395) (lf 68726792478765)) (node (node (lf 10805829785) (lf 3539325) (lf 10805829785) (lf 10805829785)) (lf 11658617006051033448476) (lf 123709622509721) (lf 16712130775)))) (node (node (node (node (lf 548883) (lf 1711438235534458940) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 11275378728) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 999920078253867210)) (node (node (lf 1302673) (lf 3178773) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 589841) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681115943859833552900) (lf 9371954918371161129118)) (node (node (lf 1677910035) (lf 3277113) (lf 1677910035) (lf 1677910035)) (node (lf 11879702697) (lf 138550948364346) (lf 11879702697) (lf 11879702697)) (lf 15906480331) (lf 125909249589412)) (node (node (lf 1946378261) (lf 3440993) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 186922681647124) (lf 9298226494919463764140))) (node (node (node (lf 565253) (lf 1720445434923302974) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 15301910628) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196232862) (lf 123709890928797)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 16912449553) (lf 4094009387) (lf 4094009387)) (lf 14430101703) (lf 123710025179345)) (node (node (lf 963857191810515078) (lf 3227973) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959840787) (lf 136353669906516) (lf 3959840787) (lf 3959840787)) (lf 7449731143) (lf 57731139051561)) (node (node (lf 1302559) (lf 3162479) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 1761367) (lf 16040943791))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782947) (lf 12080021511) (lf 2751782947) (lf 2751782947)) (lf 103366442483872) (lf 53332690001999)) (node (node (lf 14161191059) (lf 3408169) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 139648178307096) (lf 12684992677) (lf 12684992677)) (lf 12101532530700077006856) (lf 6778806307)) (node (node (lf 119307280490633) (lf 3457357) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608782356) (lf 125359358771296) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 53331750412361) (lf 130307900334251)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 118211661586583) (lf 811059))) (node (node (node (lf 1286277) (lf 3227913) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678565896) (lf 15704342535) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15235342531) (lf 123710025195679)) (node (node (lf 83418980840616371454885892) (lf 3244337) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 117659824472116) (lf 11879702699) (lf 11879702699)) (lf 129207314768067) (lf 59930162520133)) (node (node (lf 10404368998033204142098) (lf 3539285) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228276247) (lf 6107586627) (lf 13429788191944845393964)) (node (node (lf 123705863938201) (lf 3441023) (lf 123705863938201) (lf 123705863938201)) (lf 12685107373) (lf 136903762026649) (lf 2039929)))) (node (node (node (node (lf 1597573) (lf 16980476124) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 12483338298) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705583) (lf 999919527894007962)) (node (node (lf 1433735) (lf 3162391) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 14362001425) (lf 129205167038635) (lf 129205167038635)) (lf 125908377247941) (lf 70925010329681)) (node (node (lf 5838675991) (lf 3506491) (lf 5838675991) (lf 5838675991)) (node (lf 11879686313) (lf 14630469704) (lf 11879686313) (lf 11879686313)) (lf 14832738501) (lf 16040878247)) (node (node (lf 4093878293) (lf 3375461) (lf 4093878293) (lf 4093878293)) (lf 12416622761) (lf 121510599237843) (lf 1648378493627121710))) (node (node (node (lf 1613957) (lf 140203773386943) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 16644087928) (lf 125906229436579) (lf 125906229436579)) (lf 12819308721) (lf 139103053717661)) (node (node (lf 1543675923) (lf 3359011) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 92369177608216) (lf 7315267629) (lf 7315267629)) (lf 40136939708425) (lf 123709890961569)) (node (node (lf 18143619768329) (lf 3227975) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824099) (lf 123159664394326) (lf 12550824099) (lf 12550824099)) (lf 14027448519) (lf 61030211084363)) (node (node (lf 6375612447) (lf 3342703) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 1540282755446358086) (lf 17114718383))) (node (node (node (lf 237585) (lf 3260675) (lf 237585) (lf 237585)) (node (lf 11342766243) (lf 589831) (lf 11342766243) (lf 11342766243)) (lf 5570601027) (lf 69825498701855)) (node (node (lf 12013756563) (lf 3522857) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 1876195)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995749) (lf 139653010145376) (lf 103915996995749) (lf 103915996995749)) (lf 14027448525) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 9076798002144061571222) (lf 2023635))) (node (node (node (lf 1679517) (lf 3260685) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 16912449543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 42336097181763) (lf 140202833862863)) (node (node (lf 99516339626131) (lf 3391797) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 128654940913716) (lf 11745452199) (lf 11745452199)) (lf 1053962173263995074) (lf 57731139018789)) (node (node (lf 102814874558611) (lf 3473751) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973103820822) (lf 14698586323) (lf 15906726061)) (node (node (lf 1335331) (lf 3277185) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 1117012018962530456) (lf 206716307046456)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 14228168788) (lf 55528894275619) (lf 55528894275619)) (lf 11732696719070832476190) (lf 123709890977949)) (node (node (lf 1695919) (lf 3375385) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 15033171985) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 1585320401457250336)) (node (node (lf 84023517438318590189256710) (lf 3277117) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434227) (lf 16643981384) (lf 434227) (lf 434227)) (lf 1695823) (lf 135255903977670)) (node (node (lf 14832345243) (lf 3506533) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 119311307415701) (lf 16040943791))) (node (node (node (lf 319495) (lf 140203706269886) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 17046741118) (lf 125906229502117) (lf 125906229502117)) (lf 12685090977) (lf 9298167940976811278492)) (node (node (lf 1812127763) (lf 3178789) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 116558433779736) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 57729796874309) (lf 8302034753247350751392)) (node (node (lf 10330320810210796666888) (lf 3424585) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538661834789) (lf 138552827412566) (lf 33538661834789) (lf 33538661834789)) (lf 14966972619) (lf 61030076801099)) (node (node (lf 4228112407) (lf 3424627) (lf 4228112407) (lf 4228112407)) (lf 105016045559987) (lf 1540282755446259734) (lf 15906513073))) (node (node (node (lf 368645) (lf 3350935) (lf 368645) (lf 368645)) (node (lf 1384489) (lf 14362001415) (lf 1384489) (lf 1384489)) (lf 5570650179) (lf 69825364451407)) (node (node (lf 46730922074131) (lf 3309867) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 125355600674856) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 1925347)) (node (node (lf 7969822190145161560200) (lf 3227987) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973625493) (lf 139653278580836) (lf 101716973625493) (lf 101716973625493)) (lf 1728595) (lf 68726792478821)) (node (node (lf 53328528777241) (lf 3416479) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 123709622509781) (lf 1728691))) (node (node (node (lf 385041) (lf 3211535) (lf 385041) (lf 385041)) (node (lf 828759099802173576) (lf 10200743953) (lf 828759099802173576) (lf 828759099802173576)) (lf 55530505150531) (lf 122610245099679)) (node (node (lf 117108525703317) (lf 3522869) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 12482838586) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 13134550210374361710628)) (node (node (lf 120407194820755) (lf 3391835) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 14430134467) (lf 139104127639725)) (node (node (lf 2886000675) (lf 1106053) (lf 2886000675) (lf 2886000675)) (lf 12685058221) (lf 1558297154224275530) (lf 16712122584))))) (node (node (node (node (node (lf 548869) (lf 2072701) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 10200743941) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 122610379350219)) (node (node (lf 647199) (lf 3358995) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 12080783412) (lf 58827831894059) (lf 58827831894059)) (lf 55531042086981) (lf 9371954918371161194702)) (node (node (lf 7822230220957683957892) (lf 3506487) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369121227842879504) (lf 125356808634426) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14027432139) (lf 130307497435301)) (node (node (lf 981886983952629915) (lf 3342687) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120639529) (lf 1744981) (lf 16980484269))) (node (node (node (lf 73733) (lf 69826438225983) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 15033171973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325151) (lf 139103053766813)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 15704662122) (lf 1417261) (lf 1417261)) (lf 12027664488512300269574) (lf 123710025212121)) (node (node (lf 711652314142883974) (lf 3350935) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 417827) (lf 123159530176596) (lf 417827) (lf 417827)) (lf 5302214727) (lf 1108016365385072806)) (node (node (lf 14832345237) (lf 3457387) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 972894631594852500) (lf 17114718383))) (node (node (node (lf 1630343) (lf 70926889590881) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 10201653272) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 104466222612640) (lf 53332690034767)) (node (node (lf 10134659219) (lf 3227943) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 99135754491495030974873608) (lf 1859683)) (node (node (lf 101715094462613) (lf 3244363) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661720085) (lf 136354072559706) (lf 33538661720085) (lf 33538661720085)) (lf 8781650092566125297862) (lf 13355929156955920744490)) (node (node (lf 12819112095) (lf 3375481) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 122610110881943) (lf 15973613744))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 89464347790445215167578120) (lf 15033491552) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15235326147) (lf 123710025195735)) (node (node (lf 46732801187861) (lf 3457327) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 1876069)) (node (node (lf 50031738740763) (lf 3424597) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 139654620758136) (lf 846776247694688404) (lf 846776247694688404)) (lf 6107619411) (lf 68726792429645)) (node (node (lf 123705863954585) (lf 3359103) (lf 123705863954585) (lf 123705863954585)) (lf 11658900734477227884572) (lf 136903762043033) (lf 2089207)))) (node (node (node (node (lf 9518817198302440767492) (lf 208915800236092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 12080021509) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 999920078253867162)) (node (node (lf 1433745) (lf 3195157) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 1187912) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 9371954918370892693662)) (node (node (lf 47830433718291) (lf 3359035) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702697) (lf 139650460008506) (lf 11879702697) (lf 11879702697)) (lf 14027432133) (lf 1062975421309026468)) (node (node (lf 4093878299) (lf 3490145) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 1531270608053633044) (lf 1957999))) (node (node (node (lf 1122437) (lf 14093889002892771967038) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 15704342533) (lf 125905424130211) (lf 125905424130211)) (lf 12819341497) (lf 139103322218701)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 16912621692) (lf 7315234859) (lf 7315234859)) (lf 963883583311200390) (lf 123710025179297)) (node (node (lf 1253401) (lf 3342661) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 138552693194836) (lf 12550840499) (lf 12550840499)) (lf 7449862223) (lf 66527500509225)) (node (node (lf 2214846491) (lf 3211631) (lf 2214846491) (lf 2214846491)) (lf 33539064487963) (lf 52232641470487) (lf 140203773485263))) (node (node (node (lf 79791760533807327459983364) (lf 3195139) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154452519) (lf 12080701492) (lf 3154452519) (lf 3154452519)) (lf 1597507) (lf 69825498701911)) (node (node (lf 10403111059) (lf 3424553) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 98967321215016) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 7181459523)) (node (node (lf 119309428007061) (lf 3490125) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363446580124630417428) (lf 128657893703776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 53331750395977) (lf 130307900137643)) (node (node (lf 14966579355) (lf 3473785) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 122609976533143) (lf 679987))) (node (node (node (lf 1417349) (lf 3178765) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 15704580202) (lf 97318121824421) (lf 97318121824421)) (lf 15235375299) (lf 123710025162959)) (node (node (lf 86321931657363) (lf 3260721) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 119858847760436) (lf 11879702695) (lf 11879702695)) (lf 981897982156300482) (lf 59930162520101)) (node (node (lf 87421711769747) (lf 3359063) (lf 87421711769747) (lf 87421711769747)) (lf 3422871575) (lf 6107586579) (lf 15906726117)) (node (node (lf 15100813469) (lf 3473791) (lf 15100813469) (lf 15100813469)) (lf 12685107357) (lf 136904298930329) (lf 206716776947816)))) (node (node (node (node (lf 1204359) (lf 16980476092) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 589829) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 123709890978005)) (node (node (lf 1695879) (lf 3211543) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 14362484822) (lf 102816082649251) (lf 102816082649251)) (lf 954875284410613892) (lf 53332689952801)) (node (node (lf 2080563219) (lf 3522875) (lf 2080563219) (lf 2080563219)) (node (lf 1450157) (lf 15033172040) (lf 1450157) (lf 1450157)) (lf 15906480325) (lf 15235342503)) (node (node (lf 10805813403) (lf 3391845) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 119311307530437) (lf 1958123))) (node (node (node (lf 1105927) (lf 140204243271902) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 16912449541) (lf 99517413531813) (lf 99517413531813)) (lf 12819308705) (lf 9298167940976811344076)) (node (node (lf 1812111379) (lf 3391779) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 98966247473176) (lf 4094009381) (lf 4094009381)) (lf 57729796874311) (lf 123709890896033)) (node (node (lf 31338296188951) (lf 3342663) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (lf 14966989007) (lf 61030211084331)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 12617996332616565440534) (lf 16040960209))) (node (node (node (lf 368657) (lf 3285391) (lf 368657) (lf 368657)) (node (lf 11745435815) (lf 1105992) (lf 11745435815) (lf 11745435815)) (lf 6644342851) (lf 52232909938767)) (node (node (lf 7748434236364146507923) (lf 3195179) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 117659019165736) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 15772459235)) (node (node (lf 7969822190145161576596) (lf 3260753) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995733) (lf 128658162139236) (lf 103915996995733) (lf 103915996995733)) (lf 15101206735) (lf 1062978719843958954)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 9076770979996205891734) (lf 2023603))) (node (node (node (lf 1679533) (lf 3293453) (lf 1679533) (lf 1679533)) (node (lf 828759099802173604) (lf 16912539772) (lf 828759099802173604) (lf 828759099802173604)) (lf 46734143692867) (lf 140202833862815)) (node (node (lf 117108525670547) (lf 3424565) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 136351522422836) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 59930162274341)) (node (node (lf 120407060603027) (lf 3490135) (lf 120407060603027) (lf 120407060603027)) (lf 1396146674166186006) (lf 14295916739) (lf 139104127639781)) (node (node (lf 2617548835) (lf 57349) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 1117015867454570648) (lf 1693423836756508728)))) (node (node (node (node (lf 1597587) (lf 2089087) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 14362001413) (lf 29140078370853) (lf 29140078370853)) (lf 12819325103) (lf 121510733455565)) (node (node (lf 927837191354318982) (lf 3408153) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 15033573472) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 1585337444088922144)) (node (node (lf 87421443301523) (lf 3309885) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959857203) (lf 16912449608) (lf 3959857203) (lf 3959857203)) (lf 5436465227) (lf 135255903977638)) (node (node (lf 10805813397) (lf 3539301) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 121510330671253) (lf 2089199))) (node (node (node (lf 581639) (lf 1148553160883421374) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 1187847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685025441) (lf 9298154428528259072156)) (node (node (lf 3422740499) (lf 3195173) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 117657945423896) (lf 11879686315) (lf 11879686315)) (lf 44535120437257) (lf 1013431976714764448)) (node (node (lf 10330428900450345598996) (lf 3457353) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661834773) (lf 139652339056726) (lf 33538661834773) (lf 33538661834773)) (lf 16040714443) (lf 61030076801067)) (node (node (lf 6375596055) (lf 3473779) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 12617996332616565440534) (lf 15973843152))) (node (node (node (lf 630789) (lf 3416479) (lf 630789) (lf 630789)) (node (lf 22542605918217) (lf 14362402902) (lf 22542605918217) (lf 22542605918217)) (lf 6644392003) (lf 69825364451359)) (node (node (lf 46732801122323) (lf 3326251) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 128654135607336) (lf 3154468903) (lf 3154468903)) (lf 129206509478091) (lf 1859779)) (node (node (lf 1269787) (lf 3277139) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 136355146301546) (lf 103915996881045) (lf 103915996881045)) (lf 5839167571) (lf 59930565189709)) (node (node (lf 10625473221738958618640) (lf 3441021) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860061) (lf 136903762043093) (lf 135255098540210))) (node (node (node (lf 647185) (lf 3244303) (lf 647185) (lf 647185)) (node (lf 828759099802157192) (lf 10201735192) (lf 828759099802157192) (lf 828759099802157192)) (lf 55531042021443) (lf 140202699612367)) (node (node (lf 117110136316053) (lf 3359031) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 13134568224772871192612)) (node (node (lf 120409073901723) (lf 3440987) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 14430134419) (lf 16980484325)) (node (node (lf 3422871587) (lf 139269) (lf 3422871587) (lf 3422871587)) (lf 12685058205) (lf 1558297154224275482) (lf 16712122552))))) (node (node (node (node (node (lf 548871) (lf 70926889492541) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 10201636888) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 122610379350171)) (node (node (lf 647215) (lf 3490067) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 12482723857) (lf 58827831861283) (lf 58827831861283)) (lf 97926090784102505085681668) (lf 8265145767599913156766)) (node (node (lf 7822230220957885309060) (lf 3522871) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 128655343566906) (lf 11879702701) (lf 11879702701)) (lf 13758980293) (lf 129757741859012)) (node (node (lf 1286173) (lf 3375457) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 46734814781461) (lf 139104127590605))) (node (node (node (lf 172037) (lf 1720445434923434078) (lf 172037) (lf 172037)) (node (lf 88255274414894044026257412) (lf 15033475168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866543) (lf 123709890928845)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 16643981329) (lf 3288703019) (lf 3288703019)) (lf 13893165251) (lf 123710025212113)) (node (node (lf 963853893275631750) (lf 3547567) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 417811) (lf 125358553464916) (lf 417811) (lf 417811)) (lf 7449731147) (lf 66527500738633)) (node (node (lf 14832607389) (lf 3309933) (lf 14832607389) (lf 14832607389)) (lf 1116994424494424216) (lf 990909030104334484) (lf 17114718443))) (node (node (node (lf 1122313) (lf 1729453183866994808) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 11274616839) (lf 1368103) (lf 1368103)) (lf 104466222547104) (lf 69825498701915)) (node (node (lf 10403094675) (lf 3309863) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 136349643374616) (lf 12685025453) (lf 12685025453)) (lf 12101532526851584983048) (lf 7181475939)) (node (node (lf 119309428007063) (lf 3260747) (lf 119309428007063) (lf 119309428007063)) (node (lf 93089501971846011145191444) (lf 138553095848026) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1712209) (lf 13355938164155175485482)) (node (node (lf 14966595743) (lf 3408249) (lf 14966595743) (lf 14966595743)) (lf 102816351084699) (lf 119311441649815) (lf 15839396016))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 89464347826474012186542088) (lf 15301640199) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624729795) (lf 123710025195727)) (node (node (lf 83417800140907063963435012) (lf 3178801) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 12080185396) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 57731139264581)) (node (node (lf 50031738707987) (lf 3473749) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 139654889193596) (lf 846777897163456660) (lf 846777897163456660)) (lf 5839151171) (lf 68726792429613)) (node (node (lf 15100813471) (lf 3383707) (lf 15100813471) (lf 15100813471)) (lf 11658900734476825231388) (lf 136904298930389) (lf 17114783959)))) (node (node (node (node (lf 1204357) (lf 208915598770236) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 12080685108) (lf 12013887651) (lf 12013887651)) (lf 4228341791) (lf 999920078253801626)) (node (node (lf 1695889) (lf 3227925) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 14227767313) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 9371950412022486253726)) (node (node (lf 2080579607) (lf 3391803) (lf 2080579607) (lf 2080579607)) (node (lf 1450159) (lf 14227767368) (lf 1450159) (lf 1450159)) (lf 14832771277) (lf 129757741613220)) (node (node (lf 2214830101) (lf 3514795) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 1531270608053633044) (lf 69826438324303))) (node (node (node (lf 1220741) (lf 1720444884026638398) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 15704563818) (lf 99517413499043) (lf 99517413499043)) (lf 12819341489) (lf 139103322218653)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 17046683665) (lf 3288703013) (lf 3288703013)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 18143619768341) (lf 3162439) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 139652204838996) (lf 12148170915) (lf 12148170915)) (lf 100949364644900102929465414) (lf 1925227)) (node (node (lf 2214846487) (lf 3285391) (lf 2214846487) (lf 2214846487)) (lf 34638576115739) (lf 47834326425623) (lf 140203773485231))) (node (node (node (lf 684626317392527492) (lf 3219847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154436131) (lf 12482723847) (lf 3154436131) (lf 3154436131)) (lf 4765294659) (lf 53332690001951)) (node (node (lf 12013723795) (lf 3457321) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 102265856147496) (lf 15906349229) (lf 15906349229)) (lf 58829174317131) (lf 7181459491)) (node (node (lf 119307817394313) (lf 3457359) (lf 119307817394313) (lf 119307817394313)) (node (lf 11363464594523139899412) (lf 136354475212896) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12396576851988690042896) (lf 1071986469458690250)) (node (node (lf 12819095703) (lf 3506553) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 9076798002144061571270) (lf 203416228479026))) (node (node (node (lf 1679493) (lf 3195149) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 16643981319) (lf 101716168335525) (lf 101716168335525)) (lf 8338874188302428700867) (lf 140202833862871)) (node (node (lf 99516071190675) (lf 3309873) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 123157382692916) (lf 12819243183) (lf 12819243183)) (lf 1053955576194228418) (lf 55531981545509)) (node (node (lf 102815008792731) (lf 3408215) (lf 102815008792731) (lf 102815008792731)) (lf 4228177943) (lf 102157552558725185994768402) (lf 16980484331)) (node (node (lf 15100813465) (lf 3506559) (lf 15100813465) (lf 15100813465)) (lf 16980091067) (lf 1117015867454570708) (lf 1693423836756508728)))) (node (node (node (node (lf 1335431) (lf 16980345020) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 1089608) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 123709890977997)) (node (node (lf 1433759) (lf 3227927) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 14630469649) (lf 129204361715875) (lf 129204361715875)) (lf 1026932878448541828) (lf 70925010329633)) (node (node (lf 5838659603) (lf 3178813) (lf 5838659603) (lf 5838659603)) (node (lf 1450153) (lf 15301640264) (lf 1450153) (lf 1450153)) (lf 15906611405) (lf 16577847463)) (node (node (lf 10537361557) (lf 3424613) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 121510599237829) (lf 17114718443))) (node (node (node (lf 73735) (lf 140204243271870) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 16912523388) (lf 125905692598437) (lf 125905692598437)) (lf 12819243169) (lf 8265136760400524181660)) (node (node (lf 3422724115) (lf 3457315) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 123709622460577)) (node (node (lf 18143619751945) (lf 3375433) (lf 18143619751945) (lf 18143619751945)) (node (lf 837768498751226002) (lf 128657222615126) (lf 837768498751226002) (lf 837768498751226002)) (lf 16040730831) (lf 59930565173323)) (node (node (lf 4228112411) (lf 3359091) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 1540282755446358038) (lf 16040960177))) (node (node (node (lf 630801) (lf 3293443) (lf 630801) (lf 630801)) (node (lf 11745419427) (lf 14227767303) (lf 11745419427) (lf 11745419427)) (lf 5033746499) (lf 69825364451415)) (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 119858042454056) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 15369789635)) (node (node (lf 7969822186296669536392) (lf 3342673) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99517816152213) (lf 136354743648356) (lf 99517816152213) (lf 99517816152213)) (lf 15101206733) (lf 1071985919098699946)) (node (node (lf 1318945) (lf 3375485) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 9076798002144061472918) (lf 1859795))) (node (node (node (lf 918828892453732484) (lf 3326221) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 792726454291169416) (lf 17046683655) (lf 792726454291169416) (lf 792726454291169416)) (lf 55530236715075) (lf 122610245099727)) (node (node (lf 117110136283283) (lf 3473717) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 138550545711156) (lf 16040452267) (lf 16040452267)) (lf 5436448843) (lf 13134568226422340206660)) (node (node (lf 120409073885339) (lf 3539287) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973103722518) (lf 14295916691) (lf 130307900350669)) (node (node (lf 2885984291) (lf 1105925) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 1117015867454554264) (lf 1693423836756508728)))) (node (node (node (node (lf 1597603) (lf 70927023726687) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 14362386518) (lf 55528357437477) (lf 55528357437477)) (lf 12819325087) (lf 139103053766869)) (node (node (lf 1187857) (lf 3424537) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 12987084341976450596896)) (node (node (lf 118207768879251) (lf 3162431) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 17046683720) (lf 3557187619) (lf 3557187619)) (lf 5436465223) (lf 130857051930790)) (node (node (lf 12684894365) (lf 3359083) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 990910679573217476) (lf 1958095))) (node (node (node (lf 1122439) (lf 70927023841401) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 1105937) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12416589985) (lf 9298167940976408625308)) (node (node (lf 5570224147) (lf 3227941) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 119856968712216) (lf 11611234469) (lf 11611234469)) (lf 57729259970569) (lf 1013431976714698912)) (node (node (lf 10330428896601853558792) (lf 3490121) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 29140480991253) (lf 123159932829786) (lf 29140480991253) (lf 29140480991253)) (lf 14966972615) (lf 58830516477995)) (node (node (lf 6375858207) (lf 3506547) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 119311441748167) (lf 15973843120))) (node (node (node (lf 368669) (lf 3449251) (lf 368669) (lf 368669)) (node (lf 57727112241189) (lf 14630469639) (lf 57727112241189) (lf 57727112241189)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 29139004497941) (lf 3522861) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 136350717116456) (lf 4228243499) (lf 4228243499)) (lf 120410282221763) (lf 1859747)) (node (node (lf 32437673631771) (lf 3342675) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163571364) (lf 138554169589866) (lf 846777897163571364) (lf 846777897163571364)) (lf 6107603027) (lf 59930565189677)) (node (node (lf 10625756950164884652048) (lf 3473789) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570810925) (lf 119311441764505) (lf 17114800375))) (node (node (node (lf 253959) (lf 3260687) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 11274616849) (lf 1400875) (lf 1400875)) (lf 46734412161093) (lf 140202699612319)) (node (node (lf 117110136348821) (lf 3408183) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 117660227125306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315529805) (lf 13134568226422339960868)) (node (node (lf 120409073868947) (lf 3490139) (lf 120409073868947) (lf 120409073868947)) (lf 3825639449) (lf 14698569923) (lf 15906676941)) (node (node (lf 6644129827) (lf 1187845) (lf 6644129827) (lf 6644129827)) (lf 16980091061) (lf 1558297154224209946) (lf 136905708208312))))) (node (node (node (node (node (lf 286739) (lf 208915800236140) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 11274616837) (lf 15235063971) (lf 15235063971)) (lf 9298010295745849426076) (lf 120410684874907)) (node (node (lf 9961593105864873607174) (lf 3522835) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 12483436602) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681079912863791333380) (lf 9371954918371161194654)) (node (node (lf 1237015) (lf 3178809) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 136351925076026) (lf 11879702701) (lf 11879702701)) (lf 14832738507) (lf 129757741858980)) (node (node (lf 2214830107) (lf 3408225) (lf 2214830107) (lf 2214830107)) (lf 31339638497305) (lf 186922681647172) (lf 139104127590573))) (node (node (node (lf 303109) (lf 1720445434923434046) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 15301640197) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 139103322218709)) (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 16644186232) (lf 3020251173) (lf 3020251173)) (lf 14430036163) (lf 123710025212065)) (node (node (lf 963857191877664902) (lf 3178821) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3959840803) (lf 128657088397396) (lf 3959840803) (lf 3959840803)) (lf 6375989319) (lf 66527500738601)) (node (node (lf 8117414157133615939732) (lf 3342701) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 990910679573102740) (lf 16040943823))) (node (node (node (lf 40134926082057) (lf 3162371) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841275035683) (lf 11275395112) (lf 25841275035683) (lf 25841275035683)) (lf 104465954111648) (lf 53332690034719)) (node (node (lf 12013707411) (lf 3375401) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 138548666662936) (lf 15906250925) (lf 15906250925)) (lf 12101532530700077023240) (lf 6778806339)) (node (node (lf 88520954912905) (lf 3342667) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782372) (lf 139652607492186) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 53331750412365) (lf 131407546245323)) (node (node (lf 10671579287) (lf 3424633) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 135804250415255) (lf 811091))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582280) (lf 15301927012) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14161600707) (lf 140202833862875)) (node (node (lf 83418980732527781374738436) (lf 3211569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957943850287122169894) (lf 116560312827956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129207314800843) (lf 57731139264549)) (node (node (lf 10404224882845128286226) (lf 3490133) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228325399) (lf 5839151123) (lf 13429720636300764741676)) (node (node (lf 10805813401) (lf 3408255) (lf 10805813401) (lf 10805813401)) (lf 12685107381) (lf 123709622493337) (lf 2023639)))) (node (node (node (node (lf 1335429) (lf 139104127525053) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 12482723845) (lf 15235113123) (lf 15235113123)) (lf 8523341883) (lf 990912328639266970)) (node (node (lf 1302663) (lf 3277077) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 14228267092) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 1843297)) (node (node (lf 47830836387863) (lf 3440955) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686313) (lf 14362001480) (lf 11879686313) (lf 11879686313)) (lf 15906513101) (lf 16040878279)) (node (node (lf 4093911069) (lf 3228003) (lf 4093911069) (lf 4093911069)) (lf 11511308765289616048152) (lf 186922681532436) (lf 69826438324271))) (node (node (node (lf 1351813) (lf 140204310257855) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 16643981317) (lf 125905692565667) (lf 125905692565667)) (lf 12819341473) (lf 139103053717709)) (node (node (lf 1204243) (lf 3277089) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 17046839422) (lf 4094042157) (lf 4094042157)) (lf 57729259987013) (lf 123709890961617)) (node (node (lf 13745439023113) (lf 3211591) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 119861129461846) (lf 12148170899) (lf 12148170899)) (lf 14027448523) (lf 61030211084387)) (node (node (lf 4228128799) (lf 3309935) (lf 4228128799) (lf 4228128799)) (lf 34638576050203) (lf 52232641372183) (lf 17114718415))) (node (node (node (lf 756683911430455428) (lf 3227907) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10846892702916925472774) (lf 12483354682) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5033730115) (lf 69825498701903)) (node (node (lf 14161207443) (lf 3506473) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 11274879016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979623499) (lf 13060772240729089523746)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608667668) (lf 138553498501216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12396644407632502292496) (lf 1071986469458690218)) (node (node (lf 14966579351) (lf 3539321) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 8191327264458147414166) (lf 2023651))) (node (node (node (lf 1417373) (lf 3244301) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 16644104312) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 123710025162911)) (node (node (lf 117108257235091) (lf 3375413) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 125356405981236) (lf 16040468655) (lf 16040468655)) (lf 1053962173398221003) (lf 59930430971941)) (node (node (lf 120407194837147) (lf 3424599) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973103820838) (lf 14430150867) (lf 15906726093)) (node (node (lf 8264866511433774596240) (lf 3539327) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665325) (lf 1008925627905638552) (lf 206716776947768)))) (node (node (node (node (lf 1597575) (lf 139104060407996) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 14227767301) (lf 55528088969251) (lf 55528088969251)) (lf 8523341855) (lf 139103322218715)) (node (node (lf 1695903) (lf 3277079) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 14630920282) (lf 129205167055019) (lf 129205167055019)) (lf 1026937276964839556) (lf 1585337444088922192)) (node (node (lf 5838725143) (lf 3195197) (lf 5838725143) (lf 5838725143)) (node (lf 1466419) (lf 15704342600) (lf 1466419) (lf 1466419)) (lf 8707854109071898132676) (lf 16040648871)) (node (node (lf 12684861595) (lf 3457381) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 121510599237781) (lf 16040943823))) (node (node (node (lf 188423) (lf 140204243140798) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 17046683653) (lf 125906229469349) (lf 125906229469349)) (lf 12685090993) (lf 9298167940976811344028)) (node (node (lf 5570207763) (lf 3522851) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 10201137176) (lf 7315365933) (lf 7315365933)) (lf 57729259986953) (lf 1013431976714764496)) (node (node (lf 31338296188949) (lf 3408201) (lf 31338296188949) (lf 31338296188949)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 13893198023) (lf 59930565173291)) (node (node (lf 6375596059) (lf 3391859) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 1540278906820018198) (lf 16040730801))) (node (node (node (lf 237573) (lf 3326211) (lf 237573) (lf 237573)) (node (lf 783718705347707014) (lf 14228185172) (lf 783718705347707014) (lf 783718705347707014)) (lf 6644359235) (lf 52232909938719)) (node (node (lf 29138736029715) (lf 3260715) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 123156577386536) (lf 4228259887) (lf 4228259887)) (lf 12175328513094859710530) (lf 15369789603)) (node (node (lf 7969822190145161576584) (lf 3162451) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447573) (lf 138553766936676) (lf 103916265447573) (lf 103916265447573)) (lf 1008921229322190992) (lf 1941613)) (node (node (lf 53328528793625) (lf 3391869) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 9076798001593970114710) (lf 1859763))) (node (node (node (lf 253969) (lf 3162383) (lf 253969) (lf 253969)) (node (lf 828755251310133384) (lf 17046757502) (lf 828755251310133384) (lf 828755251310133384)) (lf 46734412128323) (lf 140202699612375)) (node (node (lf 99516339658901) (lf 3506485) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 139650057355316) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 13134568226422340206628)) (node (node (lf 102815008776339) (lf 3359067) (lf 102815008776339) (lf 102815008776339)) (lf 1396149972701069334) (lf 14698602707) (lf 139104127639757)) (node (node (lf 6644080675) (lf 1089543) (lf 6644080675) (lf 6644080675)) (lf 139100906021021) (lf 1794139) (lf 136905775325369)))) (node (node (node (node (lf 873787397950718084) (lf 70927023726655) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 14630469637) (lf 55528894308389) (lf 55528894308389)) (lf 17114325179) (lf 121510733455517)) (node (node (lf 139273) (lf 3490073) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 15302008932) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834057990211) (lf 12987084341976450596896)) (node (node (lf 118208171548823) (lf 3244351) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 117661971955796) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 135255098441894)) (node (node (lf 14832378013) (lf 3391851) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 8117540287063797563540) (lf 1958063))) (node (node (node (lf 1237127) (lf 70927023841377) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 1187975) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 855787295642878112) (lf 1826911)) (node (node (lf 5570256915) (lf 3309861) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 123155503644696) (lf 12684992683) (lf 12684992683)) (lf 12101532530700077023300) (lf 1013431976446263456)) (node (node (lf 10330428900450345598984) (lf 3162443) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (lf 16040714439) (lf 13355938164705535475786)) (node (node (lf 10805829787) (lf 3539315) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 122610110881991) (lf 130857723101360))) (node (node (node (lf 630813) (lf 3482023) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 14630838362) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 46731190542357) (lf 3359023) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 138549740404776) (lf 7449468971) (lf 7449468971)) (lf 129206375243971) (lf 15772442819)) (node (node (lf 32437539397651) (lf 3375445) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163571348) (lf 139653681234026) (lf 846777897163571348) (lf 846777897163571348)) (lf 5704933443) (lf 68726792478797)) (node (node (lf 10805829789) (lf 3506557) (lf 10805829789) (lf 10805829789)) (lf 68723570810909) (lf 136904298930391) (lf 2040055))) (node (node (node (lf 385031) (lf 3293455) (lf 385031) (lf 385031)) (node (lf 58827026571307) (lf 11275477032) (lf 58827026571307) (lf 58827026571307)) (lf 55530505183301) (lf 140202699579599)) (node (node (lf 6641530511650192507012) (lf 3424567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (lf 7315497029) (lf 130307497681093)) (node (node (lf 837756402579759250) (lf 3277151) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639541) (lf 14698569875) (lf 15906676909)) (node (node (lf 87650737709102135901454371) (lf 1089553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16980091053) (lf 1558295504352788506) (lf 136905708208312))))))
set_option maxRecDepth 524288 in
private def p2458061 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33e450940598a3e32e2001ca1b0fce000c51b8a1b13fa27d46258421084632846264057872231fa001cc0b145e282c08683851436016402b89fb004a008c67d814103aa000c41e8841146607741fe88ad115e2134429891711d60f9402d8a071806319c1b5824b06060db41a2405b8722317a001c023004a302c51783851436041c0868cfb0282075402d805713f600a400189f30fde270c4e5886510be278c466893b192a209c414852b0d26077445588af1092214c49689530946153c6634c95804e008c204836d081e283c1f3844508860bfc1c88c9499f700a4012889b113e216c4308961139a1fbc41e88411466288c1fe8cfb19fb163c50b4cfb93fa00842b785d90c4e168440c80fd19a9218e43189ce99f312642a284c099ef0cac1f3835c99030e4464046938052008c31f86930c8a287c2bb85d70932331a4c1c9831103021c42c8880981704446054cf587ae0eca679c5630c8217ea678c7d70e9d32ce2bb8cb29817286c60583790fc21fea675c96113b2261a605ca1b19d6176c50b8c0b19df00a4012858e9817259c43088f70fc21fec605839519db0c645054ceb985a286a674c3190695339e3be807499cb0ff440a4ce3939e0994468c86311a133863b587be919727244654cdf984a264266eccd31015336e477834a99b330fc5f24cd78efa1f1266ac7810ef1334e5ba88f299a32dd44b14ccf8c9620a2666ccb11191332e29f87c2999319fc5dc4cc78982284a662cc251309330e17b809a97432e844f14cc18cb21e344164cbf8fca312a65ec66d106d312e4fe89f5189532ee420864f0d3e32e62908824996f0e543fe4cb593b223c2605c027004a302a624c24514261fc46018725140e31245134cb38cc61742658c9d9132532be5c088c6995b0504655c9cd1953263444f4bdd8fc22f72653c45d0b39329642e89c6914727444514ca3905214ac4134ca18cfe026a64fc08702d221e464ec9d31149312e41a88370d0219fc6254c9b8fde32666138828992f16c42948824992b097c5034c93805200946474c91892201d2647c55b0b15323642f88cc99171f3447789e513693226245859c990f1e1c03a4c698fca31a2642c79b1069320e317881099030c5421f4c7f862a111a63ec80b18f7271463cc9d913ad31de61288ee98eb176c3fe4c01805200946004c738ade174a638cb8111dd31be20f8b7e98db2104322882898d718fc2e84c698ade176433685d098cf009c0118c6597fa099260ccc191199318e33c85d698c30fcc4094c5f862a112262ec78b0e35316e42d8c59938a1fba62bc4e90c21315643188f898a70e7c60f4c518bbe1fe2627c39f0ff531363cd883298971e8c04d4c498052009c01280230da21c7c38d84990f16284c18a879b185228dc505834b11de23c4432885b13c624dc5e584c114661514623c77b0f8931161ff8074988727144ec88f1069531064308966987f162c61ec9971366259261dc34b1873259c61bc98d11ed30d64ec896098670e643ff4c31976223d2617c5df185b1f843fc4c2b8c4e1672614c391046e09ca613c9c3184b27944f14c23862a09ca610cbb70fe1307e18a8278983b272c3fa4c1b927630664d989ca982f278c4328c1593861fba461c9c11185302e60587fa98270ec4485c865121530463bd8812981f0c6c606c027004a0d2a5fecbfd1199302e1ca834b141524f6430893c98131dcc4094c058b6220b45f5c96f139227a21a2c2450266009c012811114361f9c5f58c03145e284c3948a270da21c6c3c5879b146e30144f1886511de0d145058c07872a1fea602c827105a1a543fc85df1445300e3958a1297d727ec01480270046000c4f98269119e218449e8a1317d6131404384a310f624c64e08930980315742c54bff92762ff642f89cb0fe12fee43289c30fe12fe63cd87c297ef1fc45facbb511e12fce0438877109223941814beb8052008c5f54bf18aba285a5f7c3fd08912fb61fe881297d7131428e84c891af26b446b4be986360f5c1a34be7907a1fb25f2c4810df12f8e2f587fc97c312442cc836307f60fe403a4bdf8aba1f325dfc507177d2f762b785db0ba12f6e38487070a261dfc03a4bd98e121c1c2898492978f14fc5e34bd785321d525eac79d01352f4e3c9875497a325844c9858b0df203541098362979f1f9c232853709552f363ef87da979720f44134bc98d8a1d6439f499d93ca26725e3c2fb01352f163ee883297871b7400f4bc18b6a044455f4bbf8a1220425dec427084a026a5ddc78310252ee63d08832976f264c5dac9d913892dee5bd800a976705f43054bb190be265a5d7c11106e12eb62408586975716d42c48ba112d52ea63b6874c974f0f243e98834974b216c478834897471b643ed4ba190ca257a5c3c00b04422e1a5cfc57f0afa007a5cec62100e92e6e1988333003d2e663a78755059a142403a4b978eda1d3a5cac87917270184426886c9723094c17e4b8f9092036c5c6c84700152e2e36f84e90ea52e260058b8780c2211c4e8886a970b27444234b8393862e064f288fa8ef31e0c03a47778ef21ddc03a4b7f86560f9c1e44b7d881e209a5bdc0871096274c43c4b7990f2021a5bbc80716eb21744ed4b73936a2dc64f289c296df118c22f874c96db15e42bd801e96d7094438f4b6984520d825b3c02d018a06540bf808900e9) (ReplayFast.packedGroup 6 0x36e442c8a7f043e2a0c4db896104262a8c5478d8f1b4636ca6c7caa312c226dc42c8a7f043a085c10f8a8306a636e44c98aa70e4e2a3c362855b1b5a084c6df8aab1b6229ec6dd8d8f0b1211ec2354dbf951e1b146e34db1829636c41b14db990b229fc10f8a83152636e41c98dbe9b8f1d646e34dbf93260d4c42c8a7f0426275c10f821d042e2a4c6dc8dbf151e258453d8a7f154e1c9c5518a8b0902363a6dfca9314fe2a9c541808d00ce17642b78a9b1b7e210c55583fd102a165430e859709de37326dfc56f154637446e485990b2e374c6df8aaa9b932a8c1b18dc91556374e3ac88069b931c9c55186c51b9211bc2ca86f50eae205a6e4c56f011a019c2d28dc90c3a13ba6e8c3d107fa2aac6e7c759101137366e48dcb87fa0d8a6e4ca3f14021f5c196832f003e129c2364dbf8b4a0d5c40a4db986a62a9c4eb899315461b146dc8aab0eb236fc2ec8a9b1086201a6e3cd77151537162ee8dbf951635dc5474db990b229fc10f8a8312c2084c6dc8a7b0bba2a2c54784811b7e370e06a858e9b83157c2b08b889b7f0ff41b24db990b229fc10f8a83042636e41fe83650b2e20526dcc12b043e2a0c10983fd1b7136f6196832f003d36ee362875b09061bd26dcc06314020d741b2832f0201363e36286f50b1e161c3ad8db886a7216453f899306a6363a6dcc55f08d536de09f8db591f6279444c4db38d8a156c6d6858b01aa0d826c7caa30d8a367c37a8d4d8e522a2a1a9c353151511ae51d89fd013a036406f8b8886a736a4379846f10b229fc10f8a8313ae26dc1098481151e0e542f28a930dc60234044806700ca018c6c785590ac6353454b87890c3a20542d283f306a603d40bf860f1ab213b4345846b0fba1f6a6c7caa30d8a363a6d8c3f31b5e2a1a6a6c563152e3534555861d1021353605580a91a9a20326c7c7cd19ee363a6d7c3210f9936b618b87cc90b3084c05580a710b22a9c6d5c39f04f536a62ed8a8b09022a3a42cc8591546264c3628d9f0dea369e3928a8a9b4b1e2c38c4d9f815a02ac6b54d8b86f2362a6cdc5b7096204f2425c9d310952e565ca808690b3084c37886f31b3602ac053827504f609141bc87f51386219447d89e310b22a6c6cf8da389022a2a6d0c1110b6d21665518bf9155e1bcc4cf86c5015a02ac42c88db8f161f0a42cc7410e7e20944138b7d054e07d416e8287089e13dc327864511b6135442c89469b3f2a3c1bc85e70bb229ec54981111b170dcc18c8d8a9b3b22240744d9b93262a8c36280ab014e09d413d8bf9048a0de4557884115161fc454d8d7713860e441ce8a8f10ca2a0c53d85d911f60c645498d9982220dca6cbc31906e136563a2874109f213526c9c39904f536461fe8a829b1f0c845434d8d81ba0d22647c0e1191d362e1c88a8297f302b40558bf89b1318fc3054d8790d601826c2c0ad01561f126c1c63f0d7936061bf87ee9ae718fc3228d729aff0e2c3f74b7796ee271a6bec41f088935ee2ad8d7981c216226bbc72509021bd26bac9c50fd535ce3048a969ae330fc37a4b8d90922e326b7c4091adb0f442224d699ad227326b5c7570f8934ce0558d329ad331042c44d6793b621744e387ee9acb03841a44d638dea358661e85869abf209c414852b0ca23576043879110fe26044d74d5b85020a142fd85f902c2059426984cf171124fe4e8893e9ab315c43054c839aae31143c08c829aaf2054409863119a93556362879316b5354e40589d51aa321944f18b7c9a9f0d2c1a683791a9b0f442244cd78aaa335a6a5c0cd024531162008c449a93143c28587049a8f15dc2b7863a9a8b1e7c12a871a9a8718ac3c288109a8320cc41b8423178d340e2548d029a7f145403a862d0f1134f628884929a771f9c00e84a70e321c7c3cf82569a732d242ef8b329a6f1e7c3e14d35815202b45498a9b0bbe1afa699c06500ce02b43c487c49a631fec3f08a1d15262cec597883f1a4e2ce2692cb1d0e522d62690cd210f0a1e1c6924d2f9a5a349c05580ad15161f14394877b153d34b60178031142a1ca4695ca291a531b443844d279a421e0c3c08d25973a01d4691c40110293486408881307fe2e7268fc3871a3b011c0a04d1b838207342224b9d8c462e7268cc53b0a5e1f0a68bc3fd06bd34563cd871898e717746394d138f361eea5dacbb50fe1317e33586b697ab1e7c5ea48cd84ca233442f8c1c91f307b462f486391f2218c3f64d119802285a3bcc19f0a2a1de2687c315088134365db87ea9a170c3c13d4d0993d2341e65287ea9a0b26cc49d4d038f3a1c6262dcc5b11e13406013802519ff0c6462187ee99fb1d5c3824cfb93861fb267cc2450e45331e3cd871a997f103c6674cb9986a2712650c86113993256164807498cf1b0c122871a98970e6c3fd4c4986f21ff2605cc931435300e432896b0b61284e1bc87fa93f7201c4f9cc2513a925be51787df0006280c1d087fa92a71e545e2491790ca278c66748eb939225ba429c9e512d5000e0888002909b21f44d689208d27274c48b43e58f060dae2018812868b1b4c3ed40039436000c6058a2f0716009c012802306320d2c47788f111ee219442d886111f6226c49b89c512ce05043f38c0b145e1fbc0838345146e32fc2048c4906dd0d160ea8029004a20f44208a33144633f401480230ade176431385d30d82)) (q (ReplayFast.packedGroup 6 0x2f466238a9e932703846b487f088d720c43318a97151e312c2ae863f015602a404580891c1e0ff402d8813088a112453f87570ef61db42148393153e2a8c1958a7b0d8a1c9c3f889c3138a219442d8977136a25844c98bd10bf22f7c2c48dbb0dee113c191821d08d5383e05580a906f22fba625c83100ce018c31e86630c75300e3eb8a8f1526022c51f85ef18960e8c5458e071c1e095c6018a9f1c231dec3834c038ab612042c3871f12be12646014e0f8fae023451f801d041612ac38f4e0780ca2804102823a9bf325cc4c68902906320c47074df5829605140694de99b5e0dbc4db89d911f92f0e4b689d9136d2eae51f8a010db62f0a418c6a31c1e2a3c5498df5154e2eac31f806700c637e453d8de91c22199c31d8e07015a02ac05483fd088a20c43e14e11811a0224557868d0c2e2aac41e8dde9bd3156c6f44e0f811a022403380630d16383c31e4de99bd2270a707c0ad015602a43e187c51062382e40784449bf302a4053815702a20e741bc80d514fe379c6fc89609beb2a3c0538bab0152382c0ab8a7b0ffa2a4c2ad863f015602a404580890fa61f746ee896b10ca257c6f380e11bea2a0c2238e0d87ce10a2705ca93151e18fc70483a114f538261ca8e079bfe2a0a701c395150537fe2ad8dfd81c237c46f34bab820e2a3c549855b0c7e02a40538dff15062eac55385b51bfa25ac06a80e110ca29ec4e1815906f21fc4545872b073a29fa5d5ca8f0c7e37fc54181071526156c7018a7b01c22eaa701c0a9014e022451f812901860e840ac4dff8152029c0448a3f1bfe380c553812707360562701c1071526156c05480a7011228fc2da896b10ca270c093815906f20e5c7014e05871a37da701c7f114fe38063958a8a9bff041c54980d51bfb156c5d54dfb90a6270a6fcc85b138a2a2c6fbc72b0fe137d606a80e106be2a0a6f9c55b1bb932864b98ca10fe137c66f4895e9ac321944b585b4932f2fe442ec35315461b1442e8a9b0bca2a2c547855b10bf12046b08be490bb2a8c3628353155e192c6cf86f7132e217c47a899110ca278c05680ab01521f0c3c5882d0fbe10243fd837910ba0e5422287cb150637be1e883469bdb156c2c34deb99be1bda6f4c86512d6377608885b490bb0d4c55186c5015a02ac6cf87c30dee1e2c4c8886512d626d44f1885d1b3b2fe4557485d8c961f34416859786d216d21abc35315461b1406a835714f6165c547885d0bc62a4c545855b0902162c4b2885f132e367c37d485d954e2a8c1a9835714f6165c54780d50d8a2a2c39284811bca2f922cbc0d510ba2aac36285e901f6165c5538a8315161c946ce89c510b6264c37b8dcd8eae20426e2c78b0f8136761bf87f090bb1b143ac885d151e17a42f38aa715362a2c42187251a1921766ce8aa710ba2a6c2f08a931516156c6e6485d9086201c4ed885d12c626546f38dc5152536766ee8a931b3a2a2a1abc6e306ae34ca1ccc3990ff5379e2ad85889bbb176c6d48de7151d36c64e287f09a1b343437b4d6b976e1bda1abcbf906ad2dce3e68b730fe10d5e55183531ad61b141ab8db11bba20546f0c06700c637826eecaa30d8a0d4c09583571ad636c406a808d0112019c0318a01102a165c54781010036032406284ed0c221a2c6ee8aa71b52379e37d8de5987a163a6eeca9b155e21046ee4db19b622a5c6f1c617102936c605680a9011a02242fb8db10b2e176434686bc9b6303546d88aa7151e15746e68a8a9b63177c6d88a929bc3165c31a4ddd9bba264c42d89c51bbf0e143f74ddd9ad60d4c55186c51bb1376e27686109ad70d5c3ab8aa30eb2204c55543579b3e35ac55383d101aa0d4c55186c506ae2a0c1c5834f11ea217c4cb8dd99b4e1bda1abc3d115461b141ad83571bae1bdc4ca885d13b60ff44068aaa9baf02ac053872704f629fa6e6cd77090230fa6b5c0ad015635ac6e64dd189da183a6e6ca8b06a62a8c3628dcd0dee265c42f88f51ba237563ef87fa9ba30f4406a837906ae0d3c5414dcd8e5229fc6dfc7df189d36ce32588249b6317945458a8f1b3b156c2408c3f0df50d4e1a98aa71b3a0e7c1ca8a7f043e2a0a6cec21306a62a9c6ce8a7f043e2a0c67b80ab0152022c04487fb088e1f742144b7586420dc2424cb7513290d4e1a9885b138a23f442448598e4e29fa424c2131092216453f80ab0152029c6ce837907222a0c18c8275048a2fe41b78aaf1b5b1024207844507da2a1a6cec0ab014e09ea6c7c44907fa0dfc5414859815602a410f872715060ff43f88379089121263718d32908f0de43f743539546275c42c8a7f043e2a0c1a983d107fa36fa1a9c85914fe36c410f8a8306a60e4c53d435386a62a9c6dc885914fe1c9c6d883790fe22734430889f1386219447d8d8f0b06087c5418217136e084c55186c5147627f46e68363062e36b42b2856702220dcc0058db304b6211c09f8849031a36726e6c353154e36e442c8a7f0e4e36c41bc87f1139a218444f80d5022236ca6e4c47f0de9371e2b28b8c9b670de409e8047151536c66c78353154e36e42d4885914fe1c9c10f8a83042636c453d838d0fe2270c4e6886510c223ec44f8db306ba0d9418b80d502220dcc12d813c9b67216453f89d715460f446d98dbf95561d644064db3843e36426d8c0a9014e022451f80fb06c2053c19781289b1f) (ReplayFast.packedGroup 6 0x357e07a835e8e932a4c3f383af0c2e2a6c5498e79155e15dc23580ab01521c3c2e685d7020e1d246af83791b1d357e4208a3b013a023403387ef138e270c4e489e513d223ec413837506e21e2c17182450642357c3918a870e5a39145d54905924a2412387c3af0aee11ac0458065140228fc0468067094e1c3c3ed8b9b1ce21844276876d0f261d3c106829a8e1f1c3c4324e7d820e175a73dc1231bb7006c0658dda9cf311ac73bc79b1ca51d2620480ab0152103c54383ed087e05143a44e718112018c068817e9cc71e2c3a74e61873a10fa72fc9d91cbd1d260448a3f0246352c06583c8875f11ac05680a900c6019c1d787490d7e18d23a4ce63153e39c45538e610c4e2a6c54b846b16e22abc42086451b4e1fac4e389c90e9139ce4208e729ceb309c4124e739a122092738c3af1cdf1f7c3fc4dad815602a46d64e6d874629fa735c15114f539a605680ab0eae1d643df87931545399e128871a9cc311ac1d7806300ce3982732cc7b0fd9398e1d78c4700ce018c2358e61815a02a435f86389cbf275c4034e5d86f2056272dc7eb1cb332e42c348598ade17321d7ca9708d6018c03383af0d1e21645498d350bb217845538a8f0c762a2c53d855d070a2ed46238a9e9caf1b4411b8708986f259c61b83489cab11bc2c34e538fca20ca5dac7250902161c4b0cbb512c137f66fc837090b32164553806700c60ebc2f2863b0bd629ec5478a970ac6394c55786551bfa2fbc5414e53875e216455385eb14f6019c03185e50c762a3c23587dd106e10245f78a8306fa383a5f7c0ab01520e545f74e51803200742c04e0f8222038418c8de706e22e044af4859952e11ac42c86551c99229636286f690f721ec0434859875e2a5c2b18a3b013a171c5578e0f10b21fbc4e289c7138627644e489e512c225e44db89e912d617e42fd8825105216c42da82e50a5206e422a80b9010e21e44e988a51282394454786271c422aaa728cde70b0e062427b816709ae0eb439c87cc90b320f45558627151e1fa42d48a8b0be221644e289d912c2161c2378481153e1b44713c77b0e09383e2e38aaf015a02ac05483791c1e112440787c49c1f0de4555883d1c4d37861bf8e0f15051fce1c28a7a8b8f11ac5b843af952e11ac05480a700c6019c54d86350c7237842e383af029e0de43f98e4d955e2dc63cd87e310651fce2f48aa70bba2a4c54586410fe5278e25986968fe7210405680ab0f8a1f0c3bd878b153e209439289e316e21fca1d7ca9b08d629ec7268aa70bb62a4c6268aaf0c82158c05680ab10ca1e2c3c987c515461d5c3bd880f153e1b146ee896d12e627644c68979133e27b42fd8741105a056c13e83af08120f2c5434c4d8fba3132726ce4d1b39393e2b186411bb9393653d8a9b0c8a210454587491392271c6bf8a83015602a41fe844900b60de453f8e0b8e561fd23a4c841015a02ac05489e9104a20a43c584091c15171e0448a3f020e2fe45578e4d0e92171c0934e4d8c8a28ec04e812b0bba17a45498aa70ac621042da896d12d625cc4ec89e5131a25e44c289ed0bf61a6c34b8ccf104a061c0d5805905ca392e043887d135a22bc0ed474997f22abc3228089147e049c2c885db154e022451f87491c93352c3ed4e0b9c161f02662ccc50d351d265578841020e022451f81231c56006406587491c922a1c20783211052385c1b84e498fae0fb41e447498fae022c044806508520fb41e688130e920a725fdcbfb11f5391e3f1883697072e0c3f7498b931a262a722c01b02fa376a721c10706e139063ec84e917160f143084e3f8da22a7a71ec5631bb938ee2ac87da9c6f1d5c3834b8587ae202a235cbf908d5216e0058b85115511ae42d846b011a022434586130d19216e2358bf9155e216c5558e37107e20f454d8aa70bca30b271cc7e118e938de5fc885b15562abc31f8e209c6b1d5c3e04e21815a02ac7104e338fc2176c3fc4143811228fc0a180c3024538c619583c89c5f1024716c3d1087d38ae05480a706f20dfc1c28a8314f61774714c0fb02b1389e05580a9088e112420483d1105238964f9880a9c4720f43f74e218f8a1f0c3ab878b1c3f201c70ec9f3104936e646882689b531a6c4058c4b98f2261a42dc46b011a022430e86270d1120c620488348cef035423785a288d7019c031883108d619b433b863488d7312c4188a8f0c7e019c031846b153618d442d876d015a02ac698c7930f81218611b827a90b72a8c42d85f7155e16a405680ab10822a9c69887c5073e1d5c3bd8a7f15162a7c697886090b72abc42d882517a31e2c432c0ad01561f0a42dc0ad0156278c4f3886510b626444e18e1d154e2f4436287e10e5a16a46cf87f91b7236a437d4e1d8fd6311c6d38a9e988f02b40558c469c371e2c41246a381c20d2a235c8310d4611ac6168aa69c330dbc70bc9e91c2b272447f4e13843e0d1c6188be49bcb27b4620858690c312041ca83a1150629ec10f80e11bca1bf2235c8310cc62a5c547855d189618fc05680ab08d62a0c18c8861138621944bb89b50bf21f3426586c31c262a8c3628bd09c27312c3b687930e9921865478c4b1062198c54b855d08d62a0c1bf831910c229ec42cc0ad015602a43f887c5101e1dec2248a9f073a2162430c0ad015603844c9858912be259c4328861136a23dc3e6834b0dce))) (q (q (ReplayFast.packedGroup 6 0x262468783ed165624ec3ab8315088e07543cd88390f8218fc77ec5450d3d24ee6df8b2911762b9c1bf87ed138a27644eb83151d56110245dc3e71a1d04d63f589c513b2275c77d8319138e27244f48ef71386279447d8989139626cc49d88f104b22a3450b8a551e0a209c41284150c9e021c43c89d310da22ec77e880b07ba018427e84ff0d421324098813506e60d2c0f982229e0b1fac4e389c913d23bdc4e189e511f626244e289d913ae3c1432785210d2d3c1618c8ef91df62a3450b8a55010e21e443f89d3130221b44d7880b07ba0184781c75f0f213c065bb87ea9dff1fac4e289d913ae1e2c4e389c91312201c3ab87bf0a8a1a82244c4c7099211342444efd8ec61d940304efb87be202a77cc2e505c60dba77bc4171deb19444144ef381ba0f7c1a44ef1882a2e52426cef10c9a19244264ef18d3e16e40eb849d10993bbe10183c690e701844c088729ddb1954775c5630b613ba63e386f49dcf1ad43e2450f8f7a143c3e14ee59d662b9a771c7dd0ff53b860e284469dbf0c64088837d06e637e42dc4e7d9cfa0dca76ec83d10822cac5918edb87da204c1f68cd51db307ac222484b9096002a75dcebb08892ef63f28bbc99e333c41e34929938224a276bc2d705aa0dba76ac3d1078d3b4e1e88ed181aa0d22767c4411d6e09ea766c3ed10253b263c588231d913b2e062819502053b262dc84990e393b1e10182409d8b082c10483c698e30c6413d8279042609141a38c7106e53b0e0888ab89d832fac6ee4ebf93b2275c4044ebd848a0dca659ccb30ba215ec0c0484d810e213420c4ebb9d5e0f22739c6451ce53ae614c83c68b9f1f442e74eb787a2084c1a34eb58fc21ffa759c23719ed2ef641a88370cfe1e8c5de4eb18aee1f6a757c1bf032607ba756c1e502f6074a755c3d110113aa62b18b209d4f0f3c1e381971731339e3bf8ce6925b27444964ea58642103c1d94ea38ae2187440a8d590c120b340cb8bbf00e93a864ed89891b1e202a74fc4170cbe20a274ec4ab0a6214fc3df4e9b85ea0a7274ccbf5068d3a5e318862f00e93a56315862d00e93a4e1b0835d034204025eccbd91d2300c43844b6d805e08ac5b64e8f8a1e155a6b1c55d1ac526de4db87cc9d1b12045884e8b84561c1a661c7e119922fe43cd8b711cde20d434085bf0e422f7e0208cc292cf15742c3896717be26344de4e898f46109441a4e8780820bdc12b4e85805a00c42d14e8195f62be457f8e7b8aba2eb242fc21f10bd39e62b785db0b4139b62408bdf0dea2ec44dd4e4d8a1a20425dec09b177a1a0441b4e49906e38860e685d69c1f1f743f28b369b5f065c3074bc39b5e2f0c6ee487793a221da704cc31068d380e22f84ec9b4700b40d08cd493531f345e185b090d700b401885a48b8f21ac2e38aae90d7376c5558749154e2a7c38783af107a21ac54d8613151e156c6d38da290d7376c5558749154e20f454f870f013a27f43258e030fd627144e389d91392275c4c489e91016201c34b869b1b66333c0c782b70eb21d8c02c82e500c21e4443589d11351380e6d38aa69bb71d245538a9f1b4e11ac3a48aa7075e185c54d8ddb0e1e1874547855b1b47368c72d4ddb908239326dec31b068d34d61e0817e9a67276c4064ce18fba1fe2624c3d11019300e5008a3f1b792eae3c98718974702b4055879319c11d263a48b9f815a02ac3c987c2973733442c349639392258a4cbc7a510651d2673787df0e1e16a41d787490da22a7c5cd86170c3a1fec4cb8d4d1cda17ba5cdc74911ff1b4469947498e9223fa4cac9c9132923fe3ef87fb15561c3c1d780ad0156367c3e1879b155e23fc54d86130bd62a3c53d855b1c122e6c40389db1392258c2c480e11c052e6e1bc8821072a383c54148ff8e1e2aac325883f1c411d263ef870f0b520ebc5008a3f0c2e187454d8c4717f22a7c3fd8aaf10ba192c60187db0afa2e7c3a48d4d16d629fa3a4c70f0b5228fc04684aa8e1f0ebc2358089147e2a4c2bb8749154e1f845cd85e30e1e175c724846b075e2a4c2bb8749154e1f8438785d7011a019c5d586d91bb51c3e54988ff0e922a9c3f0870e913b272444e4b9b88d60ebc54985770e922a9c3f085d1011228fc04680670ffa0e840918d4b1746376a47fca930e922a9c3f083af0aee11ac0448a3f011a019c5558b9b0ba223fc69a883f155e394c3fe8795074239ea5cdc749154e2a4c03180670bb6177c31e48ff95562a4c3a48aa70fc20ebc2bb846b00ca018c2e881071cf23a045418e8517362a1c2038b8513b6272447f8e87155e3124204883698930c6462483709d0f2a1c5c289db139223fc18c80ab0152022c044881b081e10a41b88379087d2e6e1d78749154e11ac54987e10aee17442e680ab0152280451f8b9b08ca117430885a3077a0f040a1843e9d0b0ebc3a48aa708d62a4c3f085770ba239e4742811d17561f6a742c7e10aee17440448a01147e023403381230186168c3f085770ba2006c3ed8ddb0da61252740c749154e2a4c3f08cb69cf311ac05680a900c6019c35f863c9273272449c474995261d2473c8aaf155620f474087ef107a3a0e05680ab015227144e389d91392275c4f4880710161d5c1e887c10f162f2c20484449d0311ac05680a900c6019c71583850c7a29ec2f086be9cff359c4034e438812390a6c7c18f0d35) (ReplayFast.packedGroup 6 0x7fe45a81fe910b22cc0ff4883916e07fa43fc8b103fd030644380c090fb2214060487591060302043c87f010d21c643e808680c321d4030486f90de018242bc87100c1002e42b800a90ab2154005485190a2002a427c84f00152f5e3708bd69dff1b147364be180622f82709c7291c2534ee00b8d3a979f010c5e74ee58fde2d323bcc0a90ef13a760218e9c93270e2c4c94e458afe39126a0c0431a811dd636987749d971f8c6424d458dba3512680c37f1a01046601b81188607028c1814bd38db22f4a0edc0a103b5077605081dc81cf009407340e9804a03a2112c0270449088e0138222849f00e412744a38076128a250c03b0941121e0148486890b00a42424ec78dba2daa025c0230095012601180488a9f02942a7454d814a1532072c02501c93ace15e8ec69d5f0e5467b4e8f87223aca701c0ad1d1d34f60188d3c9a9700fc6a544ab808612aa027c03d009d155e056855681ff00b407f4101805a0402081c02d0205013601e804c83df02a40f74bc780862f1a091c03f0245049e01f8126824b00fc09242578082095a094c03f0251124e0188492820b00b40824243805e090a24ac0310929125e0188496848300bc120423d805e08f211fc02f047d08ee017823a993702a47574bd5805a3b2a4e3c5051c0504d65478a19026a107c59689c717aa0c5464d8b2b07da20544098d0719aa0e7c3168b2910822c8a64dc83d0fbe2ca25eac135083e2cb42048a8f14323bfc5948ee506f210ac5ea8b2b102a349c4098b2119aa18b4591864519353b9618a8a8f14322f546838b2a97ab0c544e38135083e2cb452b8a8f0836107404d84090fce2f5458f87bd0f861d5c2a98ee516453bfe3ef89c69dcb27ec6674edd87da378a4e3c135083e2cb452b8a8f0836107404d840914320c545ea87c30aa614c42998b0d16461c8438c82510faa1b4436d8c4f164a007c59488410e4a1fac4e389c913d2333c58f85d70b9a04742fa4edb89521c8a75fc6bd0d6e07b42f84d0f8eda204a683c3ed0ef211225b6c4e70e9923ee0f3844891e3150429987c28a6b1ef429a87c490f31c94683471586fa2eba09ac315026a2a3c50c87150fc61f7c5968edd16511c5609a8a8f1432313c5948c851dba2cb209ac315161a3b9443c813514ae2a3c5b687d10fc61f7c3f38715165a2ca458f8725164a1e743c98bd51d7e30a457387ef138a271c4e189d91392279447889e911f6209431f864b0caa2c8c5908cd703ca343c0bd8e45073a04940e94b6d961a3b9409a8a57151e28646278b290e4a2c943ce8bd50da23afc5b6839115ce0c643f789c513b223c476d83d107d60fa41a38ce700ea084c3e2850b0e193b6e5478a19088a077c0f28ce70f8a35242ab4b6d9dca2c3409a8c4f16521e6c5968725164a3afc5478a5717aa21e450c844703ca07140e081e11db601342fa827b16da17424d1c9b31345275e4eb87ee9dcb21e409a8a8f14322c345de8b2d1b7e2ca43928b25062a1ef43688ebf0f86339c1f5844503d63b6c7478d038fce340a76dcb2316522c7c767cc171b653afe1bc837f1dc923ce4e488f29d7b1f9c3ed499f93b2267a43cc31510f13aee0c98442997b192c76f48798f162a3c50c887907d60fa42878074977b1f8c41a48798f1604d42208379073e2ca45868725164a1fbc3de877b138a1d5c72f8b2a90db3bec3c6808710f2274c43688070ec21d7c03047758eea1d34282870493af3afc4e2484d83960f2209aca8f143236fc594884d026a20f44208b2b16460c5476d493b8ac62c7a09aca8f14320c545de8dbf165224ec1ce8ab907222b9c6bf89c513b2275c09a8c7187a2202a5c8c5550d7904d65868dbf1652213449d8379073a2ae41c88ae7062a04d45918a57151e286422281eb03ca2e4452b8a8f17a904d609a8f00977b2cac1f684450ef3204c3bc881497231f0c28787bd0aa601d404d82c1172125ae3b7877100e924ee4268dbf1652295c5478a1912762c8c18a8441088e0f9c1f681ed15ce2cac026831906fe2f9c4e289d911e23b3a2a1c4a90a8524ee6df8b29109a2a3450b8a55151e28643f589c5138e27644e489d711e226244f483150882111c1e883e707da0fac1f481d515ce2cac03a831906fe3bfc1a3880909e60ad477b8efb104e32ec778487790ee021a44fc4db0e9921366df8b29165a21345918cbd163e24ec1bc839d15721fc44e189e512d6227a49dcdbf16522cb44268b23197a2c7c52b8a8f14320c54220844707a20f9c0f68ae7157201341bf811118e121364268b2d1b7e2ca4547868f10862cac18a83ed088211141ce8eaf1d760f2c5d3833105ea1e5440988bb85820a72426cb2d1b7e2ca445d839d07222ae45738d7f138627944b5884d164632f458f889f913e158c59086671c8d227e6ee863f1c8d21366df8b29161a2cb445d839d15720e445738d7f139a263444f89c313ca25ac47d89c7139226244e289d911e20de418c8a57151e286402683a7151a29543478315177a2c7c088837106e60b84122884d12760f441a3821304e924ee75d84450fa6075441b813f0c7e12d42dc48bb9b7e2ca445d8ae706fe1fb44e289c313b2279447888fb12762c8c65e8b1f062a343e18c8a57151e2864220844707a207b41a38ab9009a084c0888ebd04e132f63f28cbc927736fc59488bb15ce0dfc3f689c71392)) (q (ReplayFast.packedGroup 6 0x30946d94f57912a21ea7a2cf2f1eae15747a28ae11eaa30d42c38481159d3d6e6d98f5192b2279a7a2c21f0aba3cbc3f48f5b128a2d447aa8a991446298418d8c35196a256436386c90fbe284c18d834b1ea236f24a2c55d128a25b44c385b10b6a1a5c34d896f035a0dec052851d0076087c2ae8f610d8e1b24499895f12d2249462a85fb0bf236f40b0816509ea3d12499c6c90d8e00ec2c38de70902036c4994f61814a087c2ae831b11c625243e6897b188231542fd85f91bce36f40b084f501c20f4c7afc1db10ae22ba4a2c55d063630d44ab89591802161c6f385fb0bf21b1c36486c50902120c07180e101b6058c7ae85b110a6261434b869b0a36076c26b8945115d3d7601d85231267128400589329eb7157459d8f551eb330d42c38481161d3d5e7978b4715aa2cbc1bd855b043e2a5452e8a1f1ea63d564f38db29ea70c6c61a8cb512b20d2c6de86c70d923d4607180db07a63d3e5c68d871e9b120c2c34f4b89ae3d2642789429e3b391c78e4f4395d619045744f3f8f4a2cd278ecf2f1e7e2ca45178b4d14da2d545a18b07166e2bcc2ae831b1e3a27a44f389ed12c6238c4ab898b1e86379a79fcf471e5e3d245808afb149a2a145668b0315c62bfc57e87270aba1fac73989c51386273461a895710a630944c58de70bf617e42da88290d2e038c06d8f3e9e933d1c7978f389e8f3cbc5b18b59146e29d45568ae116162cec7918b2d168e2bdc10f85630fd60e2418d89c51cb630d465a895712b2120c23d8589068e17ec36480b303123d161e98b889e871b1c36485fb0d3602cc0c480e1171a058c45581da9e83157434b869b00b221c445781db030e06342fd858912c625ea63bcc7710513cfe0d981670a360b9464e8b788dcb29145048a0714fe29f44148825082610443c58f3d0fd63cfc4c4896311c61b942c34f3f8d2e1a6c2a281d50f76110c2008cd49e7b27144e68c3512ae25644c585890bf617e436386c90d2e02cc28d8b7a9e770e245738aed15de2bac393855d0fd639cc4e289c3139a30d44ab8853184a262c2fd882902c610445738aed14922a045758ae90aba16c42c4869b0bf616d4294818d016604b45bc888b01c93ce66d98f3793d2329479ac7ef1e670e0c1bf8aca9e5f3cbc7988b3d0caa2cc2798c6450c962cba797cb51167619045a34f2d86420dba234cf1108d2174a753c2991d4d3cae07e83fb06bd3ca608885b89e4f0e141c18ab09e4b0e3402382689e472d643938ae09e43339c03a84910e153c7e12a87229e3b2c1c6d98b629e370a644b5874e9e3325ac3a64f17813214e478ac75513a60a6a789c06d00d218e44354f11808600fc2e94f0f839e049a5e0cbc116613c267848f0d96be1d645ac4f0b839605fa784cb5f1d8e2d62783c08d01121a2a782c357153d3b1e36286f49d6702543444e91805e3a426d9c40f105134ee017802d06c11a1e370832d0fb51a0e34380970d0529de049808f0d1529ce2b986df0fb529be6fc837294d7073c0944a678db61c62531c35f06ca0cb411e404f814e013a52fc3210d8a092410b828506e6296e0ff890094af28c4553807494a700340078334949f044455e4a4b803a08342758754948f168c0d1859c94870cbc2ba87da947f0aec3a74a3d805e00b41b24a358086010439145ad8b5a0dca4e8c20313a127e6369874f0e0e08344e849f5843e2fa24f2c36106be0b2411e49d9892a16724e9c74d05821d524e8c2bd0475272636d8d3a938320fc6d9401f943a007a4ddca19137526e651a89b8936f28944db49b5946226d24d9ca39136526b651689ac931f28544c7498d941a26324c0ca05130125f6514897c92f328244bc4977942225da4b9ca2112e526fe3ef8ec68137280404d495d940225724adc9ff12b500f6015803c806727dc01949238042248a4dec02f1d65013e015804e809b00ac026404b813e012a024c09f0091012e01a804a809300d4024409b93f2026a00bc0170135005600a809a8027004c04d401f94b6007a4ddca57003d26e6539801e936f298c00f49b594de007a4d9ca77003d26b6535801e931f294c00f498d9496007a4c0ca43003d25f6533801e92f3291c00f4977949e007a4b9ca5f003d257651f801e92b728f400f40918122007a047c08f003d010e021801e8083010400f403d807a007a019c033003d248e4fa801e8127024c00f403f807e007a030c92300c1002e491800a810f2604043485593022152438c9ad10e1215e4d6885690a326b44284945935a2512367c9c10d9d22d64e088b4909f270442748bd938222f244ac9c1112922364e0888c90d32704434494193a62502469c9d311a5222e4e9888a91bb274446e491d93a22472448c9d11121238e4e488e292b327644db488593b222124abc9d912f124364ec890c91c3279447048b193ca22c243fc9e510fd21d64f28874924b27944bb42b9924a0ae2441c9251105030649280c09227249448948a1924a2282459c98d116521f64c6887c929b26344be494b931a25ca296c9b30a5914064d9850085cf26cc17341ff936607fa3e6c9bf0f9925264de87cc91c726e43e648e1936a1f3246fc9bb0f991b3e4c786ce8adb256c2b648dd92ae15b245bc95d0ad922d64ac856c8a5b2534296450192921402459c94b0a010b9e47182e69163237c173488791c20b9a15cc8dd0571) (ReplayFast.packedGroup 6 0x6e4208887b1efa3c7410a8b53110f213c39c8f7a875b1a0c1d389331e5e221c1d68b45169e2bd45b08b3915be2d942b18f65043e3dda1d6cf2f075a2cdc50e8b3b15a6286c5498a9114b22ba41c487271eca087c18d89c5138632c465a8c251e3a0d1c4148825166a0f541e9841308221b143c68f498dee2de43ad8b92875b3cbc7a48af715962bb45058a4915022bcc57587270ac63e2c3f58e73138a270c4ab895910a6309419383290b6216d44148529037210441d6887b0c0211544274f499e5e0c6c7a48f91168e287c52e8a9514422b5454b8b43043e0e243938f65138a270c78e8cb1196a30945a086f7068e3e5641488250f1a1d6c3ae83d508263e4e2088b949f230c6c2b188e113863e445b18f6515c13e4618d85631eb53d961c487ee9e933d2479786c51ef23d945108a971f1f3c745a04f658d8a3d947c0ca7f14123e0248bc91713853dde4e289c3139a32d44ab8853184a262c2d885b51efa20a27b2c6c51ee20e243f78c271ec93dc65188aa71e3a2d6a7b2c8290812087c36287c706363dc47bb8cb512ae3d9478e80a901562a9c22283891bdd3d964148a3107121fbc4e18f6513993dde4148413104a1b143e3896d130e16c47ba85291eed3dc64148b5b07121fbc4e289c3139a32d44ab8f6590a6262c2d88f7d0b693d2618d8a2515362b5c59e8b4d0ac60e243f78f1d138a2d2c3628958910f160c7978887143a2cec59c8ad314362a4c52c8b2f15d22cc410f831b1e3a2cd43628db313d227b44798e1511c6262c2b58569081e0dec1b783711b7a0d2c12483d5171a2224073812d0d35221e2c18887168e287c52e8a2115aa2a5c5758b45043e0c6c78e8b410d8a36cc4f488f31c2a238c2b28567081e0dec1b783711b7a0d2c124811107aa039c428888e910f158c3f48f71110e10247a48af515be2d9418d821f1ec93e367c28ac69e9310242b18f4915ee333c7c58f8c9e9310242b1831b1e9225244ac894b13ce20a43ef8f851f0f37745644f499f0e1b147bc821f08121fa47a48cce910f158c4438af715ea3e2c2078ccf1f1b27a419088e29f172a0c50686c51e3a2bc27c4c1651711221e4438adf14fe28246414f87941229fc3628f819e3a2b6a443c31b0ac61fa410f8f81110e2d947b2cccf13d23d2447148878636158c3f48f6511c225244ac88e3135226144a5894d11fa279c487803b1eea1a5c34d85b50bf617e4414851d09ea07540d6896f02c2059422a8f791ab60ec41e883d3088611146c3837905fe21dc5c68ef9048e221a7b2c21f0fd21b147a488291ef13d2636286c90d8e158c4f489e7132a23ac4ab85b10b6a17ec2fc803b12de05947a48f649f0b17a47a24f818636158c7c088e1129223bc4a6821f0ac617ec1d4837b1b793e0e446886e9efb06e47ba803b082220942948871115e17ec34d81611ef93e067c0840f16c93e06362840f1ef13dfe2948d5c9efb0ea40ed83871b793dee05c86009ef328e45578f1d16bd3dde01d84111aba20927bac0a501421a7a7b9c76d10213dc65a88b4f144a2a6c576831b1e3a2d2c3628f5a9e3b3d8c318862f0eee311440949339e3a10245b889329ed7255c2fd8f710bf13d1e54b8017002600544b94f3b87120c6c2ad87ef138a270c4e68c3512b2214c740c98b0b62251649386969287287c52e8a9515aa2d0c10f83890fde3d4c4e2492788ae14742c384ad09f6249a499cf2f128624cc7a3882913d2279c4b188eb194a3cec7b58f730ac616c42da894515a23a04594494592ae30042c485f9128a161a7b9cb371d022b4a7b5cb551d022b627acc31b12b13cee56a8b431d033cec3f749439e5e3a02499cf2f12662cb45928ad1142e29545908b1f15ce20a410f8563063627a44f3899511d6238c4ab86c70d921b142fd85f902ca213c4a18f650b6124ce797893316662cec59788290aba3d644f34f4587421ff2499c55b12662d1c59f8a1f14ba2a5456a8aeb1052087c4f3837b1ea524ce2ad893316922bbc5ac831b105227a44f389ed12c623ac47189571316161c2d884570bf21a5c27b84ad1ecd24ce2ad893315ee282c41489e913ce258c47589570b0e379c2d885b50bf22516240847b01623daa499c7e9126620a45a8894515c124ce18d855b13d2279c4b188eb11c6255c60085b10bf2148c4994f1d9e3a3d147b7c7dd106d3d167978f451d032c2c5818afd1ede30d47404f718b6216d47b481b312b2059c18e884f114d3dbe57d8b0115fe15745428a4d12da261c4f385b10b6a1a5c34d8829104a14740d682e510e222a47b685fb12f6258c7404f6d835a02e40c381669e8b3cbc7a28af715ce2bbc5058a4915022bac574855d1eaa30d44ab85870bf617e4240847b02c605947b585b1129627b4414882508220eb42928b7912b21b244254f6b9ed225641938f5c9ed31b247ae4f4586363cbc7a28b2d164a2b4458f821f1642158c52a8a8d142e3d54658895712b21b1c36486c50bf617e40b181651096213c4a18f650b62252c4f68829104a10442928b789ecb148c7ae84d70e5211fc27c86fc9ec7204440a84010eed3d1618d8f2f1e8a299454e8b4916b22ccc59f85631eaa30d44ab89590b0e379c2fd85f908a603840b184f71eca16c47b18f678a46249e2438927125a12827b2c94b10a627b44c288291e8310447a04f638b6212b434b89851ec3)))) (q (q (q (ReplayFast.packedGroup 6 0x2b64364884e94431f8454b87fd0742288254bc5e314431624442c0e11561091e5228a0714fa0c6c6d989e913ce238c48689571f9e1b346ad85fb0bf205840b28163099e1344427886f10f60f4c20883b083ff0eb42b78f3b03fe2d445308b4f14462a645128a9b15ae2cf45a48aed043e0c6c7198b4d07121c9c3f689c5139632c465a8c8d1b7a0f541e98f1d16961b147bc82470dee196432d85dd0eb62afc589886f1b0e3c9444282d510ed07fe0ff8f9d15e90ea62b5884e83ff07fc79d83ad07523e047b88a9714420e243938f989f1f1d5c40947698ed201844d34a9796ae2a7c5148f1d16a528863228a21152e3e3c5a24f719f2a38cc7b84f8187523e0456f43a983fe3cec1d683a915b22b547dd8e3315ba1c945674fbb9f7638cc56e4fbb8c8a3eea442c6c5063625647e7856b109e086414288849f773ccc7cccf7b0fd90ea60ff8f3b075a0ea45a28b570c8a3e643938f949f3328cc5548a711ef23e567198b609ef3087c36283890fda27144e18cb1196a309437b8f951b790ea61d48e331f31237618987c087530c6c2c185a907120ea43228b3f143e2a54362821f0e4e1fb44e28cb1196a256437b86f9068e0d2c05b875b0eba11441ea88dd1b0d0ea61d487270adb1cac58a43a987120c6c2c185a90fda27144e18cb1196a30944148825082610443c683a9167e297454a8b110d8a087c43888e10df20d2c05b84750ad90ea61c487ed138a32d44ab8cb11ef20e2418d86c5043e1bdc1a38731075217f27bcca9f1452320a0ffcf3b075a2d945a38af703fe190c3238f791f762d64362831b15c2087c5568a75146e15bc79183890fda27144e58cb1196a091c64686f7068e17743ad875d07aa2b2458e8d87008e3c9443b82d504c907fe57b8b6503fe3eee7198b628cef12b434b4247996232d437c8677069507fe18d8b5915c2087c5568a75146e160c79183890fda27144e589cd196232d44c5834b068e3de41ea83d30d8a3f3c37b89590df21d6c2b5886f1b0e213c4468929050a1a5c34d80e7090a07fc2a481d7048e21da79dc3ad1f763cec1d68fcb0c8a2d1454b8fbc9f970eb47e58b649f9f1b2c2b489589f37076c3504f3b9e763e6c5b24fcd8bba16727e5caaf1f793eee7dd8b4e9f9339d43f64fc78e562c4a7ddca9b1f793cee79d83ad1f762bd47e2cadf16c20e246d989e9194a1fb47e1c72b16353f062a586969f7f07542224fbb9f7627a46528f35154e3ef63688e910ef6340c3828f9709221f1462283131d2e20627ddc8250f163ece3f386d10e3212a47cb8fb29f731c243828fb7859608ea7d9c77b0f753e5e6a485569e830f4c10d83469e7738cc1d649458ad615a40b18b7a8a5b135c49f8d86875b0eb429689449d03156c4f489ed12c623ac74088e2928b1b8c7978fab128a2d8c5a88ae116762cb479d8af6928b3eac7978945163e2cdc5698a9114b22cbc5748b310aba0e243f789c51386273461a8957184a262c2c485fb105203840b18f40928b3eac797894515962bcc6d989e9194a0e0c3f749459e5e3eac7cb894515ae2d341c48f7b1dc93e5e7cb8ad4928b0c6c3718db30ac627a44f6896311d63294471898b0b623ecc3f78389128a2b427dac7ef0a8a27344c586969f6725145944fad8da61dcc3a6881110262efc7d64fb1921e25ec6ad83b09f5f1b4c3b9881110261c142888fad834a18d27d5c7df1f1b1fe43fd8bc1874217ba367c257003a08045ec452d875a3cbc367852d168a2ce45b285631b6627a447587df1bba3e32296cf2f17822d445708b3b168e2bdc2968f789f5317a47d3452d86f60c6c2b18aad14ea28dc36887df1f0a2b2458e80471bba2f0c088897112ea1b2c36688a1120a04fc09e837106e6075c06b840b048a14b25e0cf2f17822bac57485631b6627a44758ddd1e731f7c7c28ab297833cbc79c8b3d1662158c3ef8f851b662fac5e04fa78742200279ccf2f1e722b4c5978db313d227ac70a8a5915222a4c50d8a1d06363c7459a8fa70ad615a436887df0ff63e141bc8abb081e0dc41b78b0f1f47043412282491f453e9e70a8a591522286c47186c30d961b343ef87fb1f0a0de455d8b0f1f4b103c1b8836f021a04241228fa3849614b6427871b0e3e21ec3c5849909a215242964f3986363ce46d989e91c2a1f7c3fd8f8506f2293c7d0c40f06e13ce62b18f390fbe3e145588ec11b653ce679c86c30fbe3a443fc877b188e1c142488595188a20627bec53f09553ce62b1831b13522564470894912da261c4f388ef129a16d44148f7d04263ce27cfc6d10fbe1c6279cc77b188e1c340188c828d9f0eb43718f2f1e722d145a78af516c22ce456f8b650ac60c6c1c487ef138a270c65a895712b230943674f399e723e765068a8319053ce679c8f9b955e28e46414f399e5e3e6c79c8adc9f373cbc6d989e9194a3d947cccaa71462320a443c573091e11b2367c389181e20a42088413104a1f1c3f789c3139a214c4c585b10b6a3dd401d84570a523df443d8215110e1b3a7cbcb431f230e247c5c7ef1ef73d844e14f778da21c12499c5310aad0eb67978683074e24cc1d68b5715de2d645998b3f0ac63ddc5aa8db313d223ac3ef8f851bba2b027bbcb330ac60c6c5a48a9d14ca28a456c8a27153e3d944e289c3139a32d44ab895910a630944c585b10b6a20a4412852908ae) (ReplayFast.packedGroup 6 0x19c49f8e79048e2d9c6c442b98c3a205440882cd0ae221ac75182b90ee61e1403a81970342183c2d289438a72271a49fc61d102a0f445498f071ab236b40ad8ccf127e0eca15cc61d102a2044166857110d63a8c15c81a100ea2efc30780c51e150ae616685710c3a21ac2d28513092a01d422f8dae848f0b341e8886b0fc2176c73c859d0ffa03540d0851306f201d41a48dad18ed07fe0ff824715ee2bd45738aed15d6157415c8aef13de0c844a149ef95da2bac3228db2928727a44b188e30b0e1b0c4f742b986420ae21d6c94f0a990ae63228a49141636cc2ae89e913ce27b44b188e312ae262c2c386c70d921b142fd85f90d2e120c0b2851b1e95091e0ff8247169e2b5c15c8b4d0712316c5918ad7167a0e242ae8b5112860eb422bcd690fdd0eb659e865b0cb22c8c56b83ad16920e242ae80db1532288c530831b0fde27144e18c3512b230942c386c308de114c22b8b4b0ee6302475b870a88af1b34425845716f1250e5918b3d15ae3e041c48a99144629845a8831b1c4e0d241ea89429c4f2c8c59e8ad71f020e2454c8a2314c22d4407189438aba1fbc4e289c3186a255c61285870bf617e4414882502c613dc2928f9288af10443c78826875b0e242ae8a991446298418d821f0e4e1fb44e28c35196a25647c0834b0d8e1b2407180db1e9d0ae60ff824716462cf42ae8ad7169e0c6c1d682b908ae2d247b88abf01c2250c47788f711c23104361858b13df11bc71349438aba0c6c1a582130b12257c47086c31c2124fe48989ee88af2b5c22b88f7188235e427acf71157d115e10f82b90fc20c6c1a580e1152e2afa15cc7e106f20e1c3fe85e3157d091e18d81ff075a091c51b8a75155a2b845b28b2d168e157415c8b6307121fbc4e289cd186a32d44ab8959131635e42c485871f021b0c07180db08a6115c32384f516b224fc6de83d118122d7c3668851171a22bc7c88d86927f11bc109877b0e1513d610f8f5288af114c2fc869709ee146c6c3893f171a1b3426b42b9965a15745708aad14ea28dc18d87e105722d647b88ac9070e038434e8d7908ae084c4af89690c7e238445086c3163a011c09e81070e122f642bc845d0bad115e2ae831b0d3a35e410a821b12be30d449288e1130e17ec2fc869702c2059422d84f517110ae63f0831b043e1b9454b8ac8848f07fc1d6824705720e2422b86450ca2193c5908a1f14ba2a545a28943167e1fbc4e289c3139a30d465a8c2513163cf45bc887b10ee22ac7bc8f811af2161c2c480e317263e4627d8f9a9f030e247a0c31b1e813de65908a9514ba287c1c4831b0abe15844278215069636f407180e107a6076c5c986a10a962c424a1c3890fde271465a8cb10fd20c6c10f872712863d161a58c3b8f8e161437c44579f22091a15cc2b916562d145b086451b661f842ae89e912c635e454b8ac685730c6c2d482b91b661914328864f1642287c52e8a95168630ec59f8f3d16f221ec43b89311ee22af41c380e11e8a1b946bc821b12be25944b488e11a0a31541a483d51b0e2c44023847d0a96130422b84a29e8b1944322855f0ac23d127b8c7e1152d3d1652e8a1f1096085464e8a9506360e1c070834b11de23dc4858c4119522c442c78d1f08fa07645c9816907a63a9279ec411104e1e2c3c78fad16813cde10a821b1b8130ee3f0864506363cdc10f838701c20d2c47b8c411d1a163a510cc390b1d1b961c3869d81c230ec6bc42b993da262c4f3895713d2258c18d83a70dca2ca45178a6d154a2d0c2ae864511c635e42fd85f90d8605840b2816309961a745aa82b916b63eb43b9881310221d4c0d282bf05ea18d414d851104061c2a15cc45b13ce255c4f78d5b0d9a133c268873510962e346c38b7907a6086c18082b88d3b116c36286c91096002c456894703b61a7427a851b09ad1b964f486e50c8a2c8454a8a5d143e1f84479896306361fe43fd85e306f22af458880e106960d2410a821b07aa35e42c78f3b08fa361a372c6e51642288459f8a9514ba287c3f089ed131627a4479896306361fe42f18abd16220e1c070834b0692084c10a821b07aa3f046c38f3b0b1611bc6944f3b8abe15845c64a218fc227a44b18a210f8e35e479bcabd152f178c7a24a21843e27a44ca8b11108f1ca45f246e58fc227a44b186e5108e28842ae8d790ff2178c5618faf158128865928faf164d211e3f087f90bc6284c4f4896313ce0c6c7e789ed1316255c4798c0d108e157447185fb1af21a6c366816102ca058c520885b03b5211e4f488f3063630344f6898b1eea279c7e78e1513d62c9452a8ab9161a211c47186c30d9a3e92423ca5513da262c7ba89e91c2a27ac18d856b0da2103c1b88fa31e591b963f089e912c61b941bc83870ffa178c55c8e7b156d1b9610f89e911e6279c18d8dbd07a2211c4ac86e50aba1ca4586484793d223cc6de83d307aa0c6c1a58c0d13da262c4f387c70d921b1c73785e31eea2884070884694433dd452a8ab9161a035c42786970a9621ba423ca411ea51b964f489951f1e1bda123c31b15be2b4456a8645048e2b7479b88250f161b947d98ad88dcb19144148411082610242ae8a45140e29f479e88470dc9091e56a864515a215745228a0714fa0c6c1238adb1442257c4928c2511c217ec2fc8829104a05940b1845b08221e2c2928fad10f6)) (q (ReplayFast.packedGroup 6 0x3f761c380e106360d2c47b8c4111de30945c083d307aa28cc5548a71081e20a441386510c9e0dc41b78ef9021209247ebc87710f6213c23b8d869fa703841c38aa914e20c6c2fb8d7f138a32d41a5840f1fa53f16104829a80972b7c1bd85f715be012c5b08fb7874237527b0c8fd13ce0dc44148c6b820e31aa3b9cb81121630941b78829104e3bdc124864f1f89012e5198aa914e204ac02587ef138a32d47a08b67139a262c4e18c25042a3f4c7db84130822208c7b0425b848e07fc12d87729fab156c59d4fcb986e379a690c8e113221bda3b9caaf1472349a12dc25b1a421dcc1c48fdc9ea712042c54d218ee617dc12d8fcb1fba1fbc4e289cb191a3d4c7ea8fd70097103c0254c09981228b4690870f10293d867b0886983b61a6a025c31b0fde271465a834b01c2036c7a08b67181a27344c589c3184a272c646890d104e20a4328864f10d23e9443b8b7910ce22ac4728d87193a076c0b486a1076e152c0fc804b0606097a434c2d905be0b8c12f83b704c205a439588a710d2012a7a9c31b196a30343938fdf1ea600d401c82649fbf027c05182689fbb2a9c5188d269fb7120439485870f8e2f927ecc2d905c609827e5c5f7004e087c10a821b1f961fbc4e289c3139a32d4612898b16ce3f547eb8fb71fa6208c20984111a5e3e963f789c5186a3e927ebc9f7147634845324fd38fde270c61288290c9e194441389c5196a2d9c4868c35042a009c18d8fd29fab27fc04e8d2115393f4e7cc8fc50abe161c7e8c45312b13f16428884f115221ec0b48fc49f9728c45538d2116a93f1616f83b69f871fbc4e28c3508ae163c79d84831b0d3ede3f789c5196a2d9c4e18c25186a209441386510c9e10447d2c87710f6361c23b8f99109d3d4e65a8cb10636087c3938f451ea53e662b080db08ad11de2af84770b0d3d5e1b88ef91eae04627b0c8ab10ee34be02c86968ee7096c1bd8772912f12b434f477384b61dcc7cc8d2f0ca2193c3258823112e2f4418d8f950eae349c50e8f71140a0384372834b0f8e23d45d88d2d0ded225e18d881310223e941e883ff0e9223bc5ce8b81121600844fb89ff07660ec416f887110f6225c1b8836f01720464124884f0abe1b92697cf611f2a34bc3a48dad102a20a41e889e911e636f2697c25b1ec236cc3ab8fb7063627a44f389ed132a23cc4c58c0d1a5e1bdc3e386c51eea3d4c4fb877714d13d8640983d11b7a3d844774fbd89021bf27ccc213043e3e647cacf9317a2349a3b9c25b0ee63e545be4fbb8d8a2cd27d6c4810b1d3e564f488f31b7a0f4440a88130e923e544f488f31b7a0f444098757102a1d244ca831b181a279c69389f713fe3eb23b9cb7d04b6087c3b9864b0c7e0c6c4f489e711e624347d28f931a4e1d2454988150aee0f44305815b1b5a0eca7dbc6231a453e96409881107a20ffc3a48349173a03847d9477384b60c6c41289e913ce26544798c0d1e821dcc03b807d1f4a36f41a583d101c2205440987490eae3eb47408faf1a423ece50e8f7114093ebe5608f7116653eb669786f70f8e3d4a7d2c413104a0c6c4f6898b13ce2434109821f1f323e9440a83d1076606ac34d4fa5843e1d247ca4f9990221d247cc4fa383660dc23b9c25b104a27a44798b67063630343b98dad1f4a36f41a583d1102a204c3118fa29f4b084c10f8f991f2b3e9440a84011f293e963118f949f33204c40883ff173a00c43868a288ee717dc12d882513d2279c48688f316ce0c6c6068fa507a236f41a483b3043e085406d8169114e0ffc2008f9914761d2454f884f10223e443b98aa29f333eb410a821f042627a4479831b181a00c44fb8a29109e157c4718f990d861c2a7d6ccd5173a20427d2c25b104a27a44798b670636303440a88130e92188c7cc834b1f4734bc070875713da262c4f489951f2a1bf42418f9d9eea3d7c34d4f99843e3e5666a8f938ef628a27c8c55f0d96238a7bcc28f0e9d36262ad85b496cf0c6c1ea80e30691096e5048d88848f07fc1238b6704b62d927a4c1c508893cf600b80130081096e5b08adf1f8a3f0c56f8b611e7a192c327865107121fbc4e28cb51f02270c5c089cb1a0a243418d8f491046096c1ea8f4f869206241d9425b8f162ce465a8adf16c20e245198aa914e2096c1a5837106de3be4058824516f2222c5c986d10fce1c8c0738b1b093204bc7a7425b8f162b7c5b0838914662aa4538836f1df2091412d8b7917261b443f38723163612647a7c54b098d3d2e02382669e932b7c5b083891aa21fba79ec64f0ca22b7c5b083890fde271465a8f8113862e046588a33155229c418d8b57043e1c9c43183d51aa23a8c77c8d5c9aa335444e14f0b8e121c141008fb69e0f1b443b587069d6f011c2644daf8da21c1a5b3cdaf16cd3a8e362878f1e9136be2b8861d10d636bc75b83891d453ade6d7861d102a0f444088eb710c61dec2b8861d10d62a7c6934863843e1c9c4318dbc9d6f15c430e886b1d472a9c6934a578eae11bc28986fd0e4e295a713c21f0df936be30e857110d6362653f8d26848f07fc1238b2b16ca36243258e331671362656f837b1b662cac18d89e91c2a38cc59c840f06e21f7c7c28111158d091e1d38247155e0ae45964247848e2d9a63bc2df193d2d9e50c8a8f1a4d24fe3bb8812848f0c6c1d385710c3a205440882cd0572) (ReplayFast.packedGroup 6 0x10445bc8b930ec61d7c27e84ff15de2bc435085870da607547ee844503e20c4c186829b1ff9001602580051e9e2b841bd8ae11a5e2cb45c289db194a23ac5a387ef16c63ffc7d48ac91c6638f459d4f4f800a012c7a7837b09eb001402584f51e9f2b5c56a840f0dc913d6002804b1e9e103c7fd84f516462e144ea8c2510523ffe7198f2e89eb0c6c1eb8b8513b627544798c25069220a407084f51e5d3fee5a68b8513b632947e38be69e9f0014025840f0dca40643f78b430dca2a5452e8f4f1ffe2af480f8ffa9fff1b945c289d5184a333c7b88b2e98ef15bc2d146e58c8a3fea12ec52508b62dea002c00515c20dec372800515c22d442fb804b18ee09747a0cc5513c22e120d9c1b3017205a212ecf4f155a28dc18d83d71b7a0d244fa8b59170a276c4ea89df1c2a24e4485898b07663d0412e8fa31ffd3d0605980e71112228c1b881b302d131de3728005165a2b845a885f70636012c1eb901b16c62e144ed89d513be23cc70a89391216262c6de834913ea2d647d48ac904ba408418d88f306922b2406b8ae11b7a08547a08aad14ea28dc63b8873200a0ed446c82dd05121b2c47185651c662cea12ec213163a011c2a586a1025a34a423784c904ba0dca811c70713a23ff63c9874e9c7306e40d7813e993f152424e84c098ef06d47ff40058bee012c0028ad7081e0dec54c8a6106360f5c5c289db13aa23cc4858c2506920ecc4138829194606240598ffd036e327a002c6e50bee012c207800515a231dc71c8ffaa03b0df45584ff5802a25e271cc3790c962b4c7998e3915b931de7fd8f4f148a29f418d83d70ca2193c5c289db13aa23cc4858c2506920ecc1d88827016631da002c37b0009235e3ef87fc916b00544da40059fea17dc18d83d71e9e40745c289db13aa23cc4858c251b7a3d041a483b30762333c4138829042a02cc16f865102d2229c454888d11ae039c144873b11c622d4002901f1c662a427a7c31b07ae3d3a80ec5f706360f5c5c289db13aa23cc652890b184a36f47a0834907660ec466788271052085405982df0ca205a445388a9111a235c07382890e76238c45a8005203e35fc5524ff5a03a0dec18d83d71fea3d3e77d89db13aa23cc4858f4e9feb3fec52a8a8d0bee0c6c3258b85203e2c7c63c8ff51571408677d8cd31de5407e327865106360f5c5c289db13aa23cc4858c2506920ecc1d8882701ae31da7c1cf8301cd4076594838920371fbc80ccff91389405e05885670b6940565c981ff16f1404e06a85a0a02322b45bc81db0a921a7a807c737051140360128023000604f2805c4e10aad40263c68288a00f23dc654813ca00b36f47a09003842a2e22800c48f0b393ffe18d8f410692215c05988a902d11b9602586e515c234be1bd8d2e9dcb06bc34d4d2f970a276c65288f312c62ab453a8a3706360f5c3f78dbd16ce3d041a48b63042a036c0708ac91ee22cec2ad8ded11c6114c5c68d8708fa2c72372c04b081e1b9456b8d2f1dca3ffc1c38abf1ee22cc432f8ffa9fff3ffc7fdcffb10513ffe18d83d7036e197c1d98b31121e23cc1a480e109e93b9656b8ee506f63ff47fd88269ffb0c6c1eb878f05be2d2c1d886d9121e244c47989e11b7a27d440482131c6e2d22772cad70bee298454c837b1dca328c7fdc9e71ff331e45c24ff39146361a772c3d710e222a47728b849827304c4774ee58636276c4ea88f312163fcc1d94d2f95ae0c6c1eb8b4d0712218c5a48ee5138a270c63c890d184a20241d888270eae1ccc13e878b0da21d3c5a546e586360f5c5c289d5121630941d983b1104e20a416f8d2f0dc93fde39d82889a5f2e144ea8c251052193c328882707ae0c6c48583b105be0ecc4ef898b13b623cc4b18c790bee33bc7f88d2f14fa29144388b79115205a4071834d0b1207d47ee4d2f86f634ba7f5c0e3069934be4b18ff11052194441382df199e23cc18d8dbd16ce3d041a4821501c234bc7f58ff58aee3cd63f085e31ec11b963278651170a276c65286e51e6a2b72372c5f70dc93fce18d8b670692036c0b446e5970a276c479896306360f5c67786e5071229b45528b79193a3fc40b480e3069a162410a8fdc9fe3158406d85888dcb2e144ed896319de277c4c589d5184a3294479831b07ae1fbc6de8b671e820d245368aa5042a036c3724c978cba325a7f7c5290b613fb63b2876317113fae52c8a910dc934be53c8a410dcb3f5c0ffc64f1a5d012e0ff804b0dc93fa63ef87229fcb1b145784fd3902a204c3c38b9c8ee7120426246e595ea2a0c5068d2684b71b24363884a848f192c6c4404b83fe012c5a78a9b144a349a025c1ff048e096c56f8b6500962b1c7e98b6101c20e1c5198aa914e20c6c2fb8773069223bc47b890b184a310437282151b6619443278fe516f210441d882df104d3f966bc8fdd8abe158442546e581c20c6c1c385f71fa62d843b9834911ee32a44778c2512162aa4538840f07660ec44148827036e0b7c3278b79193a1b9468f8b1a8dcb06dc0ec81690ac21b92760c8f7188223d45d88fda8ee703841c383d51fba103c3b98b390c96156c7608cce8ee7087c5ab821314662aa4538858306362c6c3b98fe5104e27a44b188e30b161b0c7f3c46f0e113f963c58fe09fc71b4c3834fe18da23e7c2538bd88ee70c6c2af85611e6e1dcc23e895f0b1d))) (q (q (ReplayFast.packedGroup 6 0x3419b83351bfe28141d08ef10252070420e84429de3192c41f855b13fe27dc016802b00420e840a781d5142a1a6c4c48987130a258c4758c79184a161c2d8880b100e3bec6678ef708fa127415b8ef0a1bf436c40a50dd8a72183a86dc00f001a0ff41f68334a1b31f642ed8e84a1af2804008800f001a04441b88903129637746c4856313760ae44b9505d8bb24172452c2211149435607d835ea1a701c40378788880b100c2028074992b204c4088707034a3252868c55d1af1433e2ad80e1186e162a866c1990799432e1b88ba5974a23f2864c3c9057e0f3a863c2db03f20a1a45dce31079a0bcc45d50c5846e1c1a861c99511e6430637b90bf8f920d1a85ed0650de942ee54d8015002626da296c95712b217ec2ff845b0e6a196427c852c970f08645c34bab8db22eaa85cc3dd0eca202285bc6c9063a256285ac03b172642a2859cd410b9942c61eb8c39869230e42c450af872633da856c1c7024542ae36d86dd135942a629381bd16f1429e1b882e106e542962b2849b0b6d428e06b831f069132462d085a3034a324278ac7d71e29428639387eca13f005400b803ea13b07b40ac5099a1322fa2431c38910c5426e3c9871aa133084c6d750978e562f9a84ac02d0062169a62fc55318bd3bfe3948efea12712443825091814a027c2648a88a11f1554360508d8ef62042845c313088942262ae85faa10f030c07f5085938a1fb2809c21f2025420e2b28958a027404c1a5508181c235fc5facbf5069141fe0fa82a7051141f60fb8222a0ef156c2da8dfb0fdd3036070813c92df243c4f4907680470094011896f181a401c501507b827e41e64508974a0ef0ec43998826a0eb275449285f8a0e7244c4f050718b1641be6208948a0db07b435d506b8ab62b42834d06916f13d4e2b886130b41260e0708f528cc3260c330506984b62382833c4650a6e12aa7b1cc390b1524fe7b1862d127d41965d888dea0c7038468f5061815202b438786bc990f1e1464350599fbe087c54e446b88d6416282fc02d0062286431385a688d702a4056846b0d8141762b785a0a0b71b14470493f9ec624fc1ff8e94a0b302a405686bea0af00ec01b85b6a0ab09a4829c26505aa0c0a7f5c31b07aa3faa4bfc87116f225fc330855d1726414623e8586a09f016429384c6a09b0bfc21f504b87b6202a625cc4b100d412615a8808a08f0f6440450458ec22022821c32106e23d5c2b080b108ad410622f850509293de63e78f78a07f11bc81ec55d0b0d40ee24d9030a07302c408c50378ae218742d0500f83fa403a6b2c3871ac940d66698348a06715bc2b88f2ea06315942d8502f8bc63ad2816c1071b1140ae2ad85b0a05318fc6ac50278a6e13b24f7c9ef0c1140963b58704a04327443a94e118da238427fdcb5b0d8a2d527ebc6e10fb53ce60b085fa9b1b011c26249ef8396183a28dc195018a03fa26bc7ef139a262c7ba404b86360f546c640058096001457b8acb09ae2b9c7eb851b1e7227ba28dcacb15e627bc4f48ca50a353f5e002804b15ee135c5738acb1fae3fec79cc9e91c2a3ce280fc3d910120aac1d84411882610445bc50198a9212742634f399e7238cc574840f06420e045d74ffb800a012c57b84d715ce3f5c5768ffb1b65402e02c8529098d3fee3258e3315d13e861908fa09faf00147eb89e9194a2bcc565851b8a361faa7ebc00515e6012c57b8aed1fae3fec6d94fff90521044209880b100e1a5c0ff83d909fa2e527fdc64f0ca22b2c1c687ef1396341464689c518f22a045248a0b1016201c1ec83db0a36103c4138ffb16f22e4c27e84ff1d6e2b927fdc2d905c6099c0238ae49faf2acc57984d715ce15c45768db30c7e192c57485dd1e660c8420787ef13862e041b88f9b820e26be3f385d08a371cac57244d79502282c57689af15d619142ae89ef13d2279c4f68c7912ae262c403880b0bf617e415b84f907b60eac03088e3128e116c39a84d70a361a5a4d7cacb135e0e047eb8af315da2a045058ab31ff627a44f389ed12c623ac63c898b1016201c1ec83db1ee22ba4325855b1f353fee5768fd7081e2acc5798ccf1ee22ba27ebcf33135d27e62818556935f2bb45408a4914162b2c4d78af3081e27e44ed89d518f2258c70a8c25199e209c4148ca315d219447eb8ab306420dc47968ef9021209245bc887b1fba213c57284730b0d3f5e3f085770bc60c847b049f995da2b2c4d78af3081e2a045248a0b1016201c1ec83db1ff627e441489e913da258c70a898b0d361a5c27e8d8706420dc4796812d04923cec2c44f039506004c00b8015131927e65768acb135e2bcc7fd880b07b60f64403840f1502292450586510c9e0c844fc882713d2258c70a83711e5a0424124824b1fad27e6576864b15d21f842bb864f0ca21d5c5408a4914161e2c7818b7917261d8c3af8aef15e21b4c4fc87da9e071e2c7814ffb9566202c1ed83d9100e103c5408a0b1ee22ba4325855b199e27a44f6896311d6262c7cdcded0b6a1a6c27f88571a5f22bc0d681da935f2bb45408a4914161fbc4e289c3139a30d463c8c251316202c40381ff07a20f641ed87571a5e333c413882915d21e2c32889af1e071e3c57886d90e9a1eec681900a935f2de40438b93135e3c0a7a7c1ff10ee405445584fd1f3534be3ab8a811492282c1d384090826) (ReplayFast.packedGroup 6 0x155c3dd4a3d8fb23a14008800f001a0ee44da84f506f21f5c018806d005e10242188829104e43943c589b90fde271463c88070eae1c2c3e08a290d5e1d64789855716da26b227ac011001e00341dc89b50fb21f5c4ff8031005a00840178a3d131a13d44dd8e850b4a294c51c90ed190a26e441e87eb138a272c4e189cd18f23234612898b100e202c5c28757056e0f441ef89770e1628a43ac876306fe26b45c98ee108120efc7318bca9dc327fc4fb8011001e0034220844305fe0c543588979144a087c0ff8ef704c2092c5bc4c85801e00440068a3d09ea26ec5298a3921da0ee44da8031005a1f642d290e50c4e289442087eb13862734612898b10521a6c20481d5088e110c18a83ed000a2842529ca3d0a7f294c3e98c8489eb28f43e984f5147214fc5298835106e1e8c3d087b51dc2026a529c41f14a514fe29f87d7006200bc3858a29001e00340088a3d131a0ee44da837f21da0044007800d077226d418b87f1138a32d41a3821f1d232f8c504453f89ea28e4007800d002228f44c687d307a2204c4dc83d712ee107c7448835106e110c3d081c5013513d68768011001e00341dc89b5147a263418b87d7006200bc27a883d13722f8c4bc83890a7e1c2c4098a2907a2087c5fb83468a7f0044007800d077226d43ab876d145a3e4c1c4821f0d8a308437b44f58022003c00683b9136a28f44c6837f001e00340088a3d131a43d44e58c8d138a32d487683170fae00b40158e9114522f8c4bc821f068e0d2c1e880e1140a43ec17f830d04c213d40f6844302b2053c87785e1025113d61228011001e00341dc89b51036160c4c687d30fb21f5c035806900da289427a897721b61c6c3c587930a7e1ed4739829d013613b4409897321e218f430450fb8022003c0068be3103628f44c687d30fae110422481ed03c213d44bb841b013643e612b90f78f3a1c6a5f1c02b005e2f8a876c011001e00341dc89b50fae00ac0178e9114521c9c87650f58022003c00683b9136a1fbc008800f001a0ee44da802b005e0e2487650f38e4e087c6b587eca1e307440e583caa1df00b401581e321cf07340a750e58fb200c40168011001e00342d2861d0c4e25cc3228a24947b439451c8011001e00341dc89b5147a0f44015802f07fa26e441e90e7138a1fbc1c190ed97c62822873c011001e00341dc89b5107a31e440550e58fa64394873867f0d02026c874c7a3084220d2873c7d321cd43963e990e521cf20dc41987a30f42108c04d50e5943a439c51e87d3005a00ac006863f14d643a48758a05029e10bc41a87a321c943ae008800f001a0ee44da83170fb200c40168111070a0dc448189051296273c6ee8d890ac626ec3f789730b4a187430989b910862892874c63f143a0044007800d077226d418b802d005619f40e28973029e158c4c08ddd02220e146fe50e7865628443e98409081e321451c43b98772439a86dc7d30fae436638c90b38e3e40b63cf825687730ee41ca8a0c9ec71b1c3648b8c9d83087c760834a9e6f27fc4fb802106962d9c79b4ef1a1b6204a704c48117ca0d2c3e38f629b3338247134a978fa61f6433690b2942720d4340867f0842026a1dcc7d314261f5c7488a290772436450c8a150902366447b8c410b1e0ee486c8a190fa62a5a6ccc3b921b228643e98d99152f038454b8a049b331f5c7488a29062e00ac017834b043e28241cf8be3862a09ea1dcc7d3062e0044007800d143a0ee45f18d991432156c69a898d205a26040708ef114521fec50a84810b1625a462a839f21d60d2a83cd0790279401e803834aa05b0e841dc85eb0fa61ff26ccc7d90bca3a1269ac39521cd2f8e006800f00220ee43e98be3141a32dc2f5898107020e645044be386f20ee43e9837d17c628121dcd0e7143a2894006800f002234d44dc902d07721f4c18b87d90fae43a430e8e850bd225cc4c085631d220e54514898d1bba25b44ba8959120a1b144d68d99093212ac3d3871b048a3b7a6ccc3790fa60c5c3eb871f048a3662874ca25143240b4008800f001a0e844c090e9072a0cd2875c21f12f143a6008800f001a0cac6ff898ca1cf1f4c3fd50e58f42026a816c011001e003431f864b0c8228e481689729a6b0ee45128a1d00d201b440186391a6a18fc325902d1471438e20f88369a6b28941dc806900da200c31c87d90c7a3a14008800d001e17a44c08ef114522874008800f001a34d451c883f21c61e2c4e089e718f2201c3ac87931359438e50e87d30fb21f5c0348011001e003438d8719048a126425580970a7a14dc308817f06563b7c4c64d358fa61f643eb8069002200343cd87190956025c33d8537107634d430850e185ca2e52816c7d30fb200440368bc512a620dc3d187a109da026c0e486109de31f5c7484dd1890611ec5c443b98fa60ee46038a0c877b23844ea43b9944a1f644358a19001a003c00890df137243841e88a1d0fa60cdc19a83bd07723bc451c88371ba218fc1d08dff13013bc641f864b101637fc4ed8a0511d640b47784dd18fb221ac50c8a1d0fa600b4015801100da003441b88350c7e29ac2a08dff140a053c0f0809b0d0a1eb46e850e1943a1f4c016802b0022003c00690e3131a0cd48708a39083e20dc41a863f14d615046ff8a050742053c22081e105de026a871c3951479438650e864b001e)) (q (ReplayFast.packedGroup 6 0x257c4b2890b0a020edc16d907f099a2de202ec00f001a0044875898d12e6103c19083b913fe27dc01088f511de23dc4d18c251702242c620837106de04340888109003e1f842bb8a150fb61b0c470855f00ba0f441e983d510261d5c2c7847d090221bc5148f95109e30240fc874080bb157c4ff89f700420ecc1d881f905b63f74428885516f222a446c864f036620b402e90089e2f003c006801121d62634508840f06422ef469d8e6f0bbe17ac78b8a1d130225cc08880e11bc60dc41e88ba4a03f436c40a4f179422103c1908011001e00342ef85eb143a260432a90d699f30e8467c4d3b8022003c00689bb0bca417a2c0ca1100d6160478b8a0d1a76437c5184d3b80d63c5c5068a391a7620f4207832113fe27dc3f789c51386329463c890d184a2e045e58db319460dc41b78ef90376021c46c883d0642103c80f83b9005a0044007800d005e0d841b1839107a225e440483b1049225bc1444f1794720044007800d177a3c5c4da909d907a406a78bcbbd07ae28e420783210022003c0068f170bbe17942f58a1d1432260408880e121953c5e51c840f11ae0044007800d073e0e844c08011001e00344bc8bbd066e0c840188c2f0ff228743e781111f720dc451488fd196a27d267cc02d005642725dec02d00560de41be837f140a28c4417c5eb213916060358a391422103c19089ff13ee0044007800d144a20fc2c0898d0dca0f5c5c28d5313b627544798e15184a242c77b8ccf19460ecc1d882df16f232744178a31177a0df47d94bbd86920dc40c481b2905f34ec881458180d628e441f83b9005a0044007800d005e437c1b08363136a0de41e8809b98fa1fba035c3b900d600b4008800f001a00bc3cd8b710b0226e47658409083e1084211882f0536026c5de8a0d06c210ac1b14bbd801a0044007867b12e619fc50e85630a7214f450883210c7e44141eb8bbd135a3c5c3a886c30eae238c6994bbd864227fc4fb80211f623854471836f0d8633e2535c84306fe406a509c44f09a9164618684448b03160469d8a3121ca43d22c0c79b16e2284c50e800d14d618fc008800f21d6263418c8bbd0ab21f4441a84090842108c04d867b0b0216444c08dfd822237f46ee4591805a00ac88488150b2205542198150a21300b4015842f0856053a509c7e514252ef65b8879b221210245de453f8a7e25ca884c00f001a0044875898d06320ee43f187db106a1b0c2108423013619fc29e867b143a25cc2b187cd120a0dbc1228720a163157485851078fa220ca882c37906fe3b8c51851039086406a772c64d1dc9440608b85b4a1ff215c48c83e0a1fb282418a8274a1f719cc41b50f59b7e2822858c0e12161437e1dc802d005e437a877c8430fdd43b647089c2a1d70ee4016802f1b9534ee1dc837906fe34ea872c3b906f20dec69dcd3b1419437e1ca83609deb0f9c1e3441388263bd286dc011001e003430b89731f8715742c44f138322379a184c25306120bf2778c3d713ad3216110834694a7105477c8826947b27fc4fb802110460b947508f130d35161614b874e8a7f18742d244f5862e2dca1dcc011001e00341dc8a3909ea1f4c29f839313021e6c41988350c7e0744204842121d6026c33f801e8a7f0ee429f8a38877313d41bc8011001e00341dc89b5062e1f643eb89ff13ee00c4010802f147a21ac50c8a53137220f43f789c518f232d4642870b145216145048391073a26344c090b901c23bcc1a582191f8516165148011001e00341dc89b5107a0de43f789c5062e1614770cc790dd2201a2c2c011001e00341dc89b50e4e20f43f789c31702271465a8c79186a32c418b89ff13ee0084403880b0eca1d8c77086f30b0a0d2c506832b14220f6c2078fc304923cb2770c7c713fe27dc010858f0df2064410b8dc0990b0044007800d077226d44dc883d06f22db63ab8e7e94a7437c51ec011001e00341dc89b5062e28f441e8841137228943138617143225cc2ae8a53145a3bc43ab877b14521b1447089911909294e3b68ef0947b0044007800d09ea0de418b89ff13ee008452989c5138632c461a8c79147a28645b68a291dc226e4403880b056e1d8c37490db21ca1bcc2c781910686361c5068f3b0722085c4bc50e5801a004400787c717ca263a86dc011001e00341dc89b50e4a263a374cc3512b21ba42c34ee189ea0de452989c3147a286477883790022003c00683b9136a294c4e28c7916da28a465887570eda28b43628c859aee263a5b6c7d700620044007800d005e1c2c3ab877b100e26e2529c011001e00341dc87ef136928f6008800f001a0ee44da84f506f20c5c4ff89f70042309451e8a5313721874872862712e620a44128a2505ca3bc43ab880f1f261db451687ef0d8a1e344e289cd11c232c47e7898b0ad61a6c0ea81af088a2de450a831510961c944bc82170ded294e61287d91d0a0044007800d077226d427a83790fae00c401788030fde27144e68ca518f2262c403880b0eae0adc3858a290eb21d8c4d68c851dc220945b6879314a53b864928c250fb23a143eb89ff13ee00843c5882305ca1d342658ee1144a1a6c0ff8ea11e2706bc5ca4ee18022003c00685d90c2628744b98e638ac617e2642c7d91d0a0044007800d1052209c3c58a5316db17643098a1d0caa25ca529c7d70e9a1f640368f1309ce) (ReplayFast.packedGroup 6 0xd2c1a380e301c20f745028a1509022f8c512883f1dee161c6f688071e9e156400f84151e6928b6007800d002200bc01581f714623abc4c68a2d140a0e8450a8b831d212f8e2f58cf89707120418c89ff13ee00841bd821f0e522f945148e270d921b1c07180db1fd928b6007800d002200bc01581f714623abc4c6831906fa03845008979131e28a610f87291c11283681a880894030e7c5f141f780560ee4016802f03ee28341f3836284bb1e7c178871a83ef00ac0358a390022003c00681f712f20974296c52d145121ae3c688768a5b00c40178d2884bb0dfc18c83a70022003c0068727043e14b44dc83ed04ba24543f889c5196232d41a5834703220f8c15b88a51a1e26b212ec37f063221ac006800f002226e43938841144a1fc44e28a01043e27dc0108cb1196a389c37b834b08a61b245c680d701b60974502486b801a003c00889b9043e1c9c1bf831913fe27dc01087ed138a270c65a8957184a2e041a58a1110d6281450090f30f8e1b243638b8d0166036c05889bb04ba429c2c08a2510ee25cc32288250a4a1802500c00d001e00447c789b890d70dfc18c821f0e4e1fb44e28cb506960d1c0c889c3184a2e0450889cd131632c44e788a313fe27dc008800f0042003407080d71376059c2c08a0112e615643e3856910d643cc37c8b8d0c4e0adc27f824910fe28940ff8b9306de0b745bc452d843e1c9c1bf8319074e27fc010883d17ce27144e589c3139e32c463c8cb5191a30945c090b906960d1c1ef8a091726361c43788e7114624a4508852d01c2035c0b38a010f8e1be422884851e4a3b5c1814a11882e0dc40dd882894131d8c403452d86fe087c18c872717ce271465a834707be0d2c1d388a30a5a167e05981668a5b20f41bf8be7138a31e485c8021063232d41a383df13fe201c3b1886f111a270c612834b139a262c5c089f70a5a28942cf80e70162429c7a7459f9962167a296ccb10a5a167e61d86e88a5b28144ff8031005a00440078021001a26ec07385e7016e14b44b986130ae2167a500c31913ee00844ac90b70d8e2e3408480d70181246620b810d06e1245e3f78dfb0b6d07de0fb806b14720044007800d062a263c018802f1a5620f41bf8011001e00343928be7138a31e440387570eb226b4458c7930f7907de1bf831900560e9c0358a390022003c00689b907da245c4c08315116228640708919102a185c51288411afe420422b89c51386273461a8cb5184a32a44c5858f06963bdc0ff82b303ee24544a783e300be063c35081410976153248cca1901c22462378c9490f9a25646208c55138a162c1a586f10fe1246650c800d0022003c4b9855d00d201b440a88130c6a436c3b6877b12be28b482d8a2891630044007800d0b0220544b98627144a21046bf864513862734612898b10521a6c2048fbe8b0300c4016861d0a7f15c42d244cd8c8a20a415cc5fb0812056c1e441f7970227fc4fb80211e7621dc0f981f5082a3b5c77c88b080bb0f8c42b8918805701ac508858100ba07dc5028a390022003c00689b5137243ac4c6837f0572133451281ed064200b4015853f11fa24144e78a01003e17840ac839d12f234b43f84a01806200bc2ad87f112b21b0c3848a290e4e282448bc39d17c514fe0f6800f001a0044875898d06fe103c19089ff13ee00b4015802106e20dbc083814f02a20e7450a85e112f2287469682490496156c08b81150fe227144e18959184a214c29f882d0b6214a424d8b7a8a7f27fc4fb8011001e008400686550cba25cc5bc861704b63e4c40844cd881e27fc4fb88410fde270c6128b81199e104c4138ca320850ae6007800d002243ac4c6837f1472103c190802d005626ec12e8a25108200141ce82b906e2041c0aa85dd0fde245c50e42b9947228944208b8284bb0034008800f1376179c82f41f78022003c00689b5137228e42078321070a09744dd81f7144a417c31385d910d628742ac8571022225cc1b886551206252c6ee425d947200340078011137226d41c290eb131a103c190802f01c20ae41b7825d1c2228a215cc8fd120a30d465a89cf06921fbc1e88841203e289212ec02b005e091412e834b196a27143f8872721f90976122802b005e087c87e41f7947221043478031005a0044007800d21d626346bf89c3184a36cc32290330a7d0176006800f002216044dc8a1100d628e4875898d1e2e289402e8c0906fa133400f81f71376176c2b78e8483ef0df4322840f064227fc4fb80210aba35e434e895f184a2e0449288e1105a0dc42fc81f71df20434084825c80bb003400780110b0226e4875898d00ba0dec87a405d801a003c0088581137201ac51c8f17140225cc15c8a1921d62634508805d01c230267db8a04899b284420783210c96435a16dc02d005600341d08f7102b205540f0812880bb289451c805d1f66156c16d88fd186a162216dca39144a103c190836f048a156c3258de712be214c47085b10d8612643ef871e80bb003c006801121d626344b9840f06420ee402e834907a2204c3ab82db1af2257c5c088e106e21b0c088801f0fc23ac216dc32106920f4c1a58b670022003c006855b003e1f8450a82db11fa30d42c7847d1e6e313c50442db8ac2157c19089ff13ee00841b8836f021a07cc7ee8f3b10a221546c388a911b211f42a581b30b1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39d4547855b2213162c06a8151022229ea73ac48f12ba15d407a85a1206e0eba3f9c0a9014e1fca30ec61d151e43f42d480a9014e022473a910f0fdd39d62ad808b011202344e289c3186a31e442985b51432091c8898f471536171c30b85870da22aac716c46f19fa201a30ed0fd015a02ac71683af0c26187454d8aab0c9644244e28e7518f21e2c71a88069c5b43f42d491131c5a16d42dc84992212270c73a8c25170220a48889115222f09142d651158f163b24390c7cf0e41442687e85a922221fba716ca8b21fa02b405580a912da23ac4a58c7913d227348848725153e2094414878b08121efc3ab877b15561fbc40483791c59444e05680a90c7e192c35c8a9aa22302a40538089221f0de41c28a7b221b055c0ac80c30251442e2ad90fd0152029c2db81070b0e30d44e287ef0fe70de40ab87f2a21343f43f5510581f61682881c6f90f920d2a87ec84108d62a6a87ac3150f791dde200877694631f8c51845ad8f9616b286fc36106ba068486f50eb86560d741f8c3ef07e201d2872c32d0dae0d841ae87070e12068428990df859a01d27bfc2e50c96091c2ad81b91efe16c2250c64b108220942d88529094143761f58175034d436e36b870aa1af14540d28074875315a41d4509f8656435284ac1930301417e82f862d1d2a335483fc3f51025417e40a881107ee335282dc55d16e5414e2d2870306c5410e129871a9b931d8c6e450319f821a5c34d8549031e2e5280fc3150f894026309905c9e2b0cbc36c87d3065a28d41958f1508ca1c62801c029004e1bf27f6c061134e1d9a7e9c57121ba3562749ca7b002a005c00989809ae315742408d7081930d840648e929f6702ac0538274880b1134818400d801a10127cac00d213d321e0068c869e3b003478e4c95801a3252648c00d19213e4e0068fd29e7b003479e4f21801a3c8278dc00d1e353a9e0068ea6812300340484a77801a29da78cc00d1e31023e006808e807f003401f4093801a024a020c00d00813c460068f10808700340214a35801a28d2234c00d08d11de600687789a0f00346834e97801a3a5a673c00d19cd3a560068e9492d700344b54e93801a3a4a6abc00d1aad34fe0068d3e99ab003466a4c83801a320a622c00d1889349e0068d26973b00345ce4bdb801a2f6a03ac00d00e92e660068b988eef00343bb4f4f834a06641e54f418a26125279bc4950b493cd632a88249e2f189c4084eb1857a0a6a5ddc3fd033e205227ac3fd17760ff427a8814936b066c22244f5801a3ac41ca89b5072225e41bc895d1a4e25cc1fe8e9713761574409876d19aa1dec4d681a312fa08f4362872709ea0d8a0f7c19f03dd3b060cc81809d6325741fe8eb1062a0c4c409800d19aa1dec53181a310293ac600683fd0ef2112274cc37f06323a643f64e918db21f8c3914e858fce1c8a49fc00d127d38261db81f9049d2e1e325869688f7120c23d8b869be31b643c9871c8a4f16dc29385b49bc7087410b8b889b37086418e834a8277044409d4d3b8fe234b665c858a99f3156c63bc0e1177930de7a08be88b0b1b643d48584985b011c75b852d098930263d986bc97c72e4c43788e71252121402390531e492ef63948481187e289251ec5630c8216c251cc4811b1928c63ca883494530f7c06e834e9433158c50c4a25843e28a43e48be4943b11d436386f8943319542da4a158aa61eea502c2b104d1280632a882893ff158c32085b493ef1c9c3f5485b8ab616da2c0c6090a821d320d8c1af036220a20fdc1fb03e60d1a2a6c3250ac22562296c51d0a9d0ee6350851f0a990b6e2398b8883ef1d5c4eb40c187e60d8a036c0db018101ae2ee8c7680d3230c127402f8436400a016c65d093a16c2015c6c7109d00864148ca30cc10046070855b219e0d2447788f710a632a46cd400f81c230dc6bd400d8022003c006802f00d628e401581f714623abc4c6802113720fb40168d3b1bc62f8c4b98981006230bc00f40318aba35ec32a8df0805b00ac006800f002200844dc83ed03ee28c40178eaf131a01ac51c8031005a289403682db13020ee42d1856f00d228721dcca250022003c0068a19145a30b400f406d944a3b34007800d002200bc757898d063201b400f8fb30fc2176c1be8a19142a1fec1cf89791f260ae60708ec080db0fb4007800d002200bc757898d181201a6325831907720044007800d06fa044451689bb0b0225cc2b185b512da25d4482837112ae0ae2010c00f001a004401581f7146201ac51c852d1376003c0068011005e3abc4c6880310b601a42f4898106fa28942ed8a1d0c96285441f8319140225e469680211312276c4f48fc103fe202c66789c107ba28f2010c0470c9604444ff89f70042227470a893911d604f448c8373214e40642da90a5016e09245bd406980d200c4016806d0b4642542b8863890b70c644fb8031005a00440078021001a1a3c5de85e519f2168c7a989810ab21f442b789730ffa287432a839f022225e450a80471bba25b44ba8cb512ae256445089051de617ec2fc813d027e24641b9845b01660774124885a8a5b28142964d2b827a36d41b94b8383aa0bfc6b74a2d8c9637fa502c00f001a0044017802b03ee28c4757898d00d628e418c89ff13ee008451689911332266c5d88cb1184a31044c58c5513ba28044bc837b043e) (ReplayFast.packedGroup 6 0x36fc7818a7f0ff60de41d08a7b06320ae454551219c4a209a870c64b0ab643842d8511f89fa1a8247fc8ff048144763ac86c51b9e1bdc1e8821306b93aae100823c9d071f843ed48ff8156029c13d820104f111ae13d8279040209021d7c0d5069203ec54143539d060ebc47f8a8f06a62aac05680ab015211ac35e85e50c7e2a9c545911d0cce2abc87e89c5138631e4612882510521e2c20487c1088a1d5c755511d91fe2a3c23585d90112023405680a9075e1af45fc868c9d0723fc5478353155611ac2f28aa7107a36721d7c8ff151e184c1d748ff86a62aac47f8bf9155e4474741883d08d617ac553511d91fe02b4054808b011202342ad855d15261c3c7a385e10cc61ae2741c8ff08d617ac5538a8b21fa271461a8e82a23720a40dcc1b90b6943f605580a70116022404687eb0fde1c943958379153e29fc830c27b046e0dfc7814e8397f22abc47f846b0bd62a9c54585e115260d4c55580ad015602a4053808b011202340338de70b0e03542408a9f21fa418432a8f471d06446c3f750618b0e43f447f846b1516120454f85e11526379c06a8bf9155e23fc2f58aa70bc20d4c5558583015a02ac05480a701160224046806720c23afc3f783af22370de43e28447029e1dac2148e45025143f65fc8aaf11fe11ac2f58aa7151617845498353155602b4055863f20c21fac25787c50b621d5c870ce5f12d9418605580a9138a270c63c8c25101635bc41447f38fc21fca7f7c0a9014e018c0ac81570186040a782c0d5020e0542738c5f9100e132c3ab874c91ff160c47f85a908d617c447f8a7b015a02a43a486bd151618fc2ad808b011202343ef8c4f0ff629fc1bc8395022237740238f0312ea0384450813c890f3b842434de18afa1f6a6e6c41517953646087865f0b6935862958fee992f214c6128c96976715fc5d94d4d84620d8a47fca9311fe43f45534cfd93d2279c4b18c791c5a161a623c46f19f92a8e6688fc291ff29ec1c2870f15260d4c5558a3b015a02a404e808b011227f404686bd20c218fc3318aaf15163d1c41e855d0fde115c4e289c301be30d463c8957184a161c4058807211217e4412882908fa0adc0da852521c103460688e710d230cc44ae43538d2202b405480a708d61af431f88ff0eae2a8c5538c4706f20e1453d85e10bce2a4c5458a8f0ab61dec3b68a9f06a63c142408725029e1bf40838d611321311e6238691102a36445518aa7153e1a4440a83d111fe1d5c2358a8b0e4a1fc44e28cb1196a43043b68352988f1dec47f4aa388d6179454785df152617ac53d8a8b11fe02b405486910d7a18fc623876d153e12043ab8aa306a61b1437d899110a637ca47fc8110d23185c1d7435786ae2a3c3688a9f151612046a68aa71b4e23fc5558ddb0d221b0c6f087f5138a32c46e686f4a2331c94240911283af075c34d4de19a9a2a9c47f8de1155544566ed8ce486af019c368846306ad444e3f58bb70df10d5e3688a9f11fe2aac6ed87d50b4a16747b98356a22305f41e64fb3986a35d2732c7590ded38fe18c8f02820b052c0824dd998f23bea6cfc5f90e6220926b9ce65100d04de09b869a9a9b38fc6a68e6f0e921a44361808d00ce1b6436d835317f221942768d9f155e1e2c42e86f7152626442ef8c25153635cc4124d4d8dc61f3c36e88650e2235347d98a7e9ae71f546b94dad97622774403446388c612526bec0ab015235f2348c8ff15563764553874910221db43488d9c97a3118c7a0469191fe2aac6ec8aa7188e2a7c3a488110eae1f3c361806710362f4436d86dd1cde219478283530e2244445478a8b09021bec4c889991f66309449e8a7f1a9a217454990fd0bc62a6c53d8eb70d2236b44164fb380ca0e641208fb2a2231f5479b50fd8bbe11aa6ecc6d117f22abc4208a9b21fa23fc55586c3011602240468a9f1bb620544088ce507a20fb43ab876d1e062a1c1a98dd91336444462a8a931b7a17841c58a7a9bb31b0c6ec5111863626444cd88e118aa156c6de8a8f0716179c53d510d976e35da830ca930cda4182884c9591ea323f45d74e75888e107c2034e6b92da377247fc8030db223fa6d2c5631ea22802653cec504ad033e06780cd0fb51fce05480a70112443230ec61d020e2a2c87e80ad0156019c3f987ef138a270c6588c25194e1b0c3ea86d10db62a7c2e38495222616744128a8f0f1638d46bb4ca7951643f430e81070fe61fbc4e18c25138a30d42d4808d1b4a2a7c2e391131cd62a3c412878b1cea12ac2b98ca69ceb041c05480a70116019c38e87190fa2167424a8111003a29ec12b839d02ad39ae08380a9014e156c24091089b4b43f430e81070fe61fbc4e18c25138a31e46d28aab1cd6444c412878b1cea443e3ab8806a2173b147478256a06f15cc8004e75815a02ac3df4e6b9b4a2aac87e861d020e1fcc3f789c3184a271463c80ad0156201c3ab8e6b1b8a2092735cda5155643f430e81070fe61fbc4e189c518f2201c3ab83af10a6192c2d78a9b0c262a3c885846f0e0936963bd90fd0c3a041c3f987ef138630944e28cb5186a16a40458089011a1c14383846f042639d47818e6b151e123c2558da501aa166c1a783d1102d36960458089011a40dc7a383af0caa168441287d11b4939ae05480a70ab6162c06a80e11cd539d6383870508de041c05480a70462)) (q (ReplayFast.packedGroup 6 0x20fc04e802b153e02ac05480a70116022404680670fe62a4c3a48aa70c3a17cc094839d04f6053c109823701aa3c0c1bf8cfe8e9300ac54f808d0e921ffc2d2848f12ba12ac4df47ff80562a7c03187ff0bd2166472b80fe8fff1f7c03188d718660e8c07f47f386ae3af2033c3571d7a006c5578353153620fc04e802b153e022c044808d15261a2c255864b00ce3d1c2b180ad154e3e7c3c5882513d223ac6ee8a7b0bd20e8c3f940ad86a62a6c549864b151620fc40389db13be23ac652898b0fd6278c2d8406780562a7c04680671746391204eca7f0ffe02747008aa6813b0d4c54d8bf9155e20fc3ef8357028602b4122871b0e3e1e2c24c882513d223ac73785e90bb6027453d40ad97f22abc0a180ad0156236c71541438e920d4c54d863f0c962a4c73c85db1d6a050c5ee4e2b94fe2fe45578353153620fc41289e91c2a23ac73785e90bb629ec54983811bae3ca2704c2b3055e09823ffc35315361ffc553884314fe0e0c6b94ddb8416095a3ffca7f06a62a6c1ab8fa914f639bc2ed8a930fbe1ffc24c871f0e3209143c5838117f22abc32589c113d238544758dd78b5a37723ffca7f1cde1f7c0158a9f0bb62a4c1a98a9b15163ea453d804706ae2fe4557864b0ffe1314237870904260e04794897111d632344f482651382091462e47ff86a62a6c325893510a63ca23f9c7f30ffd37363ee8f849b4f0e847f74d9d8bc604a26c5c203047932ee1f98816983b03541b24be385321d3a52bcbb1183928ee05580a900ca018c73a8448918730d465888c293fb32c465a90c093b31e5447fc41f1069230e774858690bb0c641b945c7821a04fa015c02b1b390ebe36481f30ded04c600e84aa813b3ca4549402b90ba2a9c6d388ff139632344e28cb5011a022c04489d91e06217455383531536210404e89fd075e29ec1c5813114fe087c01587c70f9643cc889834706961a8c15b84ff08a203745f1402b811a022c04489d91e0604c453f821f10ba2a9c1a98a9b11fe271463c8cb1108228ec04e89fd0b8e2aac77d90b9141242dc437802b063e213c50e8a8a805727f404e885d154e0234045808913b23c0c1a98a9b075e29ec1c588ff138a31e442085c7155642e477d813114fe282443790b7043e32d451d834b12b2035c01545c78dc6171c42e8aa7011a022c04489d91e060d4c54d8841103604c40028a8714fe087c1d78a7b071623fc4e28cb51962019403183ed11860d2c35180d5151e205c52b8bef8b4a169c2b785f291870234045808913b238fa445c3ed103104c61a98a9b10ba2a9c42088ff13863094098888b075e29ec4e28cb5011a022c04489d91e060e2c0258413063609645c0890d147602742078db316fa0dc479686451df22de443d8c9d118606cc704488b86a62a6c3278db282630234045808913b23c0c42e8aa7075e29ec1c58353153623fc4e6898b1386214c5c08c25139634144208357015602a4543888b15562fbc3278ca319762094204878b0a5239a479489d715260f443f3843f0e362a2c122900b0262362a5f7c85d154e0234045808913b23c0c1a98a9b075e29ec47f89c518f221044458aab21723bec4e18b81184a02744fe8dcd0ec62e4c1c58a3b013a2fba6e6c353153621044034bef863224645bc8ef91b99222e1f686e31bb620521d7c08d011602244ec8f03075e222c18c8a8f025623fc4e6898b13862e0461289c5196a32c442e8aa706a62a6c4208a3b013a27f41bf8ef717de0e7453f821f0696038c06d8c3b12b2096c44988ad0232076c8538cbb16f12fbe42e8aa7011a022c04489d91e060dfc18c88ff13862e044e28cb506a62a6c42080ab0152029c5f78213043e29fc138824506de0dcc2048107087e3b4c0a7488b951e23fc4e18853184a21745538353153621043258d89199e0da42ad83531536192c47f89c310a630944e2885d154e210451d809d199e20944ac86c51efd0ebe046808b01122764781885d154e0dfc44588ff13862e044e28cb5011a022c04489d91e06217455383531536210405580a9014e0c645f78213043e29fc138824506de0dcc2048107087e053c1e883ae97df0c6405580a9014e3a641a583d101aa10fc721814e91170d4c54d8bef0bba2a4c325885d154e23fc4e18853151640ec2c1812b139a262c5c089c5196a0234045808913b23c0c4208a3b013a27f41ce8a7f043e0c6474c834b0322405c073888911162e34124836f082a105c8084bef91fe270c5c089c5196a0234045808913b23c0c42e8aa70c3a2a4c387856f1c560c645f7839d202629fa5f7c0ab0152029c0ab8159020e0ebc717837091ff0234045808913b23c0c42e8aa706a62a6c4208d7f14f61fac4ec885d154e1b8c032872714fe0e7447f8dd693b321745538353153621044ec89c517dd276663c885d154e276455583531536210473488069c1b276c6528befa1fa2a2a4ecc6e3222921765f78a8f0e921b8c03180670fbe21744ec91230b4e16842b98494995f02ac054808b011238325cfc373195e099242ecbef151e176c5498a8b103636fc53f8729173e2172706c4471c1a112238ac3190e29448e7c28cb701fd276600d857513b136ae00d80fe97df0d4c54d8bef155620fc734880713b626544b18a8b0156029c24085870f8e1bec37a82130e5236ac53f4bef8fbe022c044808d17de) (ReplayFast.packedGroup 6 0x2f6a026c02b00992f1e0158bc680eb00ac03a4b9980562e62856c2b721fd3b061e683c703923b02855c55b21da1fba854c02b06ae004c00b8015008618da849c02b0c3e186c03a4e658d8a3992840c2c9048122d601580171169418631f86411c1e20da816c5130a2a1692814c02b046e4314384851321bd405660b8a0087e300ac1f84a6381ee0e4c5314ff58056005c7fa5013a02617442b7857b0201404e0618122909b074442650118fa61f5c38f902d14cd403e01586250c5201d2805c61b0c1d3fbe3a9874d05ea0a6a7e2c12503a53e5601580150026005c4bb4f7f8e9a1d443708f6b85e60a6a7b4c39f10013d7629b846509d53cfe00e84e505393cf601584e100ea18640b7860a9e4b0ccc198898c9e3f1ec441d4d15838e3452774c725090212fa024c04909893b4e0f686be8b3f17fc2fc81b70b3d3ad63628b729d630c4c2244e9180561ef43dd83130aaa3a5462288189d0704840474e798eae39d62a287ba9cd31f0c3de85450eae312c34b49f98a5e27e2725c9e716f9390e207832106ed046e08d808e9c7f079435d4e3b800a2b8a717c02b0d5a07ac4b587c09c57094413b4e1d881e38364ac89e71059381e70e8dd29c0314f43484de385920f1a6d3cc25124a20a441285f905ca14946ae4d9d89ce13a42554d9386422b8a6c2c50709d936062ad83bd877a201a6becb03043e2b3269ac06f0c793456065817e99ff2bec0708ab4999300ac0098f94995f19fc3d588328f5b1eb441a4ba5974a2eba619c02b002a005c00989b89807087c34e4bf985f20d5e015835697bf1d6479f4bdd907e4052493c7c7124d0ae61c382b895570e2c84046e5907e1b92452c33715551c863ae88a488d31f3c234471d8056065403a46378e421c72319c63300e218da5e8c5631ed52e8e2ae85f8944b1ca45124aaf804e378a23dc02708f52aae40d8004954f0c6c8584a9f871243ca54dc0a11c95292e3eb8a4a95271df48494a8f88aa3d72545c45b1ed12a1e3958f2488d31f542344a838fca332253fc79f208529ee01d90a894771b7478f4a218f4a3a424aec2ab201d221e36a888691b70bc47e246ff8dfe2f42432c2031d611ffe06590ac8fef1b6485547498056004c00b801514691a460158bde86af005479e435398fa1fd2123cb2b16ca091c59c4103914225a207fc3ed10290346109846f0e1902a61908372814f103c796408d86621f6a045c56f0fb502263228696805700ac6c24067986a37b2031c01901fd00ae0158a9f0eae1dec0318aaa80cb006c0bf406380c62a9c1a98a9b10863834403406380c60e5460387dd195d018e031837906a62a6c401808900ca1c3c033408990060d4c54d883f00cf28ec557406593be262c4ed896300ca0de4046808b01123c0c0338a8f06a62a6c401837d06f629ec53f8fef0bc603445458a93155e37b4325867721c10196046808b01123c0c1bf8aa680c7040c5538691150e018c046808b01123c0c0338a8f06a62a6c401896912c631544ed870f155e034453f8d7d14760c641e883a11aca29ea031c103154e023404580891e0601940338a8f06a62a6c401835700c6276c3878aaf0fba1f6c51d8559074235e453d406382062a9c046808b01123c0c0328067151e0d5c4758749152635ec6f38ded14f6035423780a7179a15fc03140a7952600ac54f835315360d5c05480a7011602240468f4713fe041c0a7815107461fdc7dc8e510fb51d260818aa7011a022c0448f0300ca019c54783570fc21d2471d8d788e93040c553806714f6178c6d3469182062a9c046808b01123c0c0328067151e0d5c1eb880d13b6258c47986910ab2156c7418a928d232fa4109802b153e0d5c7f3858682070d4c54d80ab908639fa032c3531536022c044808d00ca2a9c42180ab1e060dfc73f40ab86a62a6c421802b153e02ac053880713b632943f783790706218453f40cd87ae2832032c31700ce2a3c0458089011a040c00c801b018e0ccc066832f150e3c0c1eb880d13b623cc0328a7b0c3b03841be834880cb00ac54f83570152029c032814f074608ec5ec41039a6a1a440338a8f00562a7c1ab808b011202347818e07020629ec070870908de28841ab86911c0e00ac54f8a7f020629ec0338a8f011a022c0448f030e120c5c3e98d6507ae2a1c198895d04ae117438f410380ce018e1d08063020602a405380890c391a463e98c4e81a303441cf8a3a8c3b3fbc6ce814e8287123c2d240d180562a7c05580a70ffd02b607d839706c1027607d85f280cf019c3f183571a2a019c04e871710c902763f18357198d019e04e808d155e019c2ac85730aea15bc056895d095626fc5534067955e019c046808b0112027430e8f0301a21f4c1a98a9b107e1d244ed8691194a050c6c08aa68e930d4c54d870f907e201a348c01b06a62a6c41f8a8b06ae276c4ea8ca5184a20943c58719094e1d2487e8aa681a303443878a8706661a42387c353153620fc0458089011a1fcc20789d50dca30947a38ccf10521c3c814461d80562a7c601848f1cad019e5578353153620fc04e802b153e02ac0538067150e187455381431b66279c63c87f315061ffe11b8d928fe70f5c404461d813a00ac54f80ab014e022c044808d0c3a0de4830461d86a62a6c41f809d00562a7c4eb8ef107a22a0c11b839106b9019e1a98a9b155e))) (q (q (ReplayFast.packedGroup 6 0x46ce3628b04a363117425551af872e0d7a8d6c50b0aad46ae11f82ce82ff03140bf51a98afa15fc0484cdf99be39928d3c5bf095546960e881c91ab1468e1498210a3430bec179874e82ff06540bf5199a3262d8c8cc8b64a33f2bb441f8af699eb0c6c67a519d8fc61c8c10587da9a5b34b43f54a6b8ab62cc459b8a6b15d1466e57e855b15f546664218b50a32746648c98b60a33320f44208b4ea32f0e4c86a5195976e3c228c9c83f169946465b28b390c962d3a8c3d1871665463e36e8bcca31b2cec6f68b2ca3172cdc3258b4ca313342441451878c962d228c2c31906dd460e3f18bb8a303142c249517f8fce174a065c1c7019604a28bec07100e6101a8bdc40b081a2de28bcc23722ef0e441b25143802a450a060c32b0181375e4b688fd1bad45d62b88fd3138e183a8b9cded0b0e157459745d580ea44542ea517187b62032194c32911c120ee3d2883aa2df1f6c196832f008545b63eb8360a2d71b4438c51698da208ac5ec516788de395a8b2c32f065a453a8b1c3f722c31774882515f84660d928aec11f199101ae07d806aa2b704742eb51598da21c6a7c4c1611f1145563409154a2af30d42c351558cfe0d5a8a9c3d70fe641cc1d951519146059a7f3cfe70b15453e2538042a29b2fe438f514b894e1c8a8a4cc451031451e17687c0a28b3a5c40c51438026005c4d95141917a21ba89fc4a70952004c021513d802e004c00a801ea277068c080452d898a14b4264513980ea12442ce51378dba1b6c01f5135871a011c3fa8cab027923361c68047119944ce29884aaa263179c80785a0a25f08c41b04f3d8cd23cf2896c39d03da054a895c55b135144a628a9129088a11040cf83a100ea0b041e583c7193606fc1998617030144a628a82c700ea06647a783c905d20cc43b6829c90d71e3c4355127884620d2891c8411149175607b835e8b9f173c2ea511587f60fe403a50fd8aba115a872d0e50c1543ae2b88d5921cb18240ba84e100e931764e988da8c5f355c62e8813102218bc006429f857e0a7a7bec22906b931763c0800c97bf1c6c7be871e96d308c438543f796d215bc5ef8b3b07ee2bf4207856f07ee2bf487589c318ba09145c08f2c98bb43ac4e18c250ade2f7c59d90e507ee2bf43e887d518ba2df459d50eb8ade2f7c59d90e516d21fba5efc56f0aea15cc00f8c83167243f45ef89db194a43ac5b487eca1fb210c84f8b3096d30de42b785750ae6007c3ec837f070a0e0c5748abb15a603ec5b44bdf97be0de42b78c8316720fdc57e85750ae6007c3ec880b170a0f4457490d506ba08a47934bdf8ade320c59c8571165e0fdc57e85750ae6007c3e885590faa43ac4038b850eae2ba45ef84210846005419087ed0f422714883895712b218fc29c85f90e9a1cd459a4bdf8eae20d45ef8b3304621c1a84fc7d1213e1e8c3d0801521f7108c87d50eb8fa21f548758cc6852b0a5400a509f8fa2441c41a81d10ce2108400a4f218f6220d2760cc87102d0fde1fb856f21ca2cec2ba8573003e1f4487e8e8910862cc420f8835106e1e8433980149c6f1d5c6d743f7a13e27144ab89c3184a15bc7608b3307ee38dc1e88c791906202c59c4e378ade2cec2ba8573003e15c43ec87d10faa38dc88a83c704060a3479051158812209c3c59115079a07240c04e378ade2cec2ba8573003e1f643e887d500de38dc204882710521e2c31f9033201e44541e681c90326448c20d8014a22b082438d4e378ade15c459785750ae6007c3ec87d10faa0f1c1e48ec5052606640b68193002a38dc598912321e7150429e87229c6f1f642ac84cc87ef15bc7608b33213e27144ab85750ae6007c2b88b2f0fb21f442ac911507ee43cc03a841f078e0f24149815b02da00543d0883b0c7e17ea1fbc41f07a215bc7608b33222a427c4e28c790aea15cc00f87d90faa449c1fb819716720f3c40482031c6d449e00f8ce700ea44961178daea22b1f5454950f380de0a341e383cd084e060284ac3eb07d201d276ac4cf17293b062b78ed5167615c4879909f138630944e28c790aea1f643ea8c83167244541e88ec1079a0f1c0e4840903024254413882900e21e2c31f9033224a374c59a51258ade15d42b9801f0ae22f5c27591238aa61af288acdcf10122cd43ab8ffc9dab15bc76a90fd967203fc6ab83f51d2d3b56879909f138a31e42b785750ae6007c2b887d921fa1e843d18bdf002a20242138ed4a1fb1f546e98b350e9e1dbc5eb84eb0a72441a879d09f138a31e42b785750ae6007c14c8b3521e6374c59c50f38ade15d42b9801f051a3a5c07f50eb8ade15d42b9801f04a22b4c3958b0ea13f1fbc2b7837f15d20de41c28abb07ce427a872c56f107a320c59c4d5d904e328c6ae477796ae1c9c56f402b80561dda86bc02b21ad437e01590dea18300ac875505f8056417a858c02b21c924fe015893e801b00ac0064c878056321a78ec02b1e392a5e0158a96992b00ac64a4c91805632427c9c02b1f253c860158f209e3700ac78d4ea780563a9a78cc02b1e3100560158014802700ac00940178056005a683c02b1a0d3a5e0158e9699cf00ac6734e9580563a524b5c02b12d5368e0158da29aaf00ac6ab4d3f805634fa66ac02b19a9320e0158c829a8300ac6a04c4580563112693c02b1a4d2e760158b9c97c300ac5f04bdb8056) (ReplayFast.packedGroup 6 0x3e9e2f58fa6a19f0c841eb837d219d4c3e2ad930d870e31da773c31504f209ec1009081048211241658ee6820303140ca8100a61712049834f938a2a14343e24bd587ae467a3c2cbd5029d00367c9878500194c2657b8b1d15c20ae45645307a0de161a982caf7163a2b847ea885ea5af4b5c563530389022c728e4c481239149560099254a60320fc00252ff9296252266cc3871c2530762408cd9062e23844c8895f17ca30742c54cd989020d7c1ae80d50426336297ec201008141ae8358ad2a5f732fc56952f99ba6212476352f793b6202297ac01b02454bce2078afaa5e30b0c164844492c325846f347858f0a188440852ef9672210c59852ed9612210c58052eb8aaa4452974c37b15e54b9e088838106e54b1607192c4a197045406d90ca8f0f108421188b4845f1e1c117870aa5cb14ec27652e3966a2ebc56152e195f6466c2c452df832e01d296ec1c3039a055a96dc39104520d928e7c391239d4b66210842318654b5e5958b391af62bd296ac7a3084220e292fc57f24bd4b4e2838610a5a33c0c1eb8f94a59f0e244fa5255802a005c4be507f81fe2e743c1907e8c0b181492a52cd83d61af2965c39d088d0bd636f84e905e94b263e980f7235d4b1e08e803ea58b036c23d52c382fa024a960c7cb0b11365e1bf8d969b47368c40840b7816e039a95fc8190892079c66a52bd870a2b22194cf3b06522e3295dccb11aed4ae619883cc9e9307447a452b785e60f2295ac31b11c14ace14583c69ee7355c7b9881119aa368c0cb91750a7d41b62f3906c97ef2fdc6de52b18f060ffc40c50bb802e42ea957d095083611127a2ccb1196a3d144ac52ad80320402138c391046609c219ec33d1a594aae580831b15d94aa6587864b16254a9e05280a10d410b8684a82e0a54b37243e39050a5470cf42c552a1862a0e4488a8440a53f1c8442490b89b83163c2c380e31b814a463b89290a53b0fbc119832b06b94a6e57883d71609411e3b29046983b084c60e5299873a4a5e0f68448a52b1b7c27489d2a527079402d529187de0c44148928f84660b3a753c6e106623a9a92fc33324bd43ae84990ea9feb004c7fa4e2f8f320c3420d8e2f08890b861e483c702ea4a3216bcfd917960b5c1708260a51b0a4403a4d8b857a362a945cf1310154a2624187630de944766588c7922394a1e10f8e64a50b31e46e95283939a37da940c107027d49fe2aa807493d7268c4f5527d81ee0d9293dc37f15c949e61bf8ae6a4ef011c564527597f63cb22a7c88112aa153a28fc51f098d49ce1eb831b076149c61c4838d1565153e26284c709f6153a937c65f105949b61c18acca4d70fa416083c6a4d3424c6ac42fd861a0bf2933c67b177149963d087c08aa315443e0511186664442931c9fb104d49862be860b0c1205d426e8074a4bf05f45d990c90792184484991dd034a141c31e522387d23b14911524f93a2493c11d45d58726175245ac0131169497620e8e30a3bb18548ee525b8bc23b4a6f1cde30475496620d8590a08b0f74822525787ba202a04ec59d013a169292ad0c9212534d60398d34a4a738c41e682f3053949463ff85d6a49f0b241e5524d8afa005c0bd861098c71f9c631524b8fc2175a845c6190d62422c03a52498d6611122c0d1c506560af42c05247837e1112922c79516dd490e3d08838a4830c4c84a82cea47f2124732523da12a0f2a63ecc7d0fd548ee91a8af4a47319943348016a46f0cac3ed523596362cac56f8b5705722b1a919d2331d8e2bc2919cec71c4e2b6a174c3c705d2110267ccb1715b62cd45788b2719f22b0a918cb290ab62cda790c7e31e4148be573821f15a148b6088885c8b030fc41e342f58afa27bc2c082f5002d48ae198918ea4531f7474452279e2229da75cc3311d7148861989220a3470cc436e91a3244b095400a5223851a08428f8d1f115bd488614c83cea43f0cac1f39196a347468c00a521d82223e8290dcb351bda2c9a90ccc1b1d6d485e1b0843706c5485606a836298c715dc63152138fa227ba8c5d18b16c53f567ea8b2ca4231ab4222520f81f244c22c0c4e70b014836580864b15f93aee0cb8eba936b06844da520b9eea2a6264dc441088a0e7464d51ef8f4647ba904ce15121d28ee3a48a3b14692fd65fa87eca40f2cec5968df31591030e061803ea40b0e441b042f58e9a0bd43a9520396fa2c0a900cb3916562bd46478ac6a3ff309465f417982f2023a41dc7e3107547f6119835ca17b156c85e41ef888a11041c981eea3f7466400251f987ae0ed28fbc2950e9d364e18c8d9282ff072c0bf51f58f3e47ba8f9c40f161147c610f8af4a3df0c343e051ed872a0d7a8f5c7e70b9947a61bf8aeea3cf1f9c3ed833306623c427ddcfbb1665479659c8af50e2a2b1a8e2c32b2389478e0e68cc8a3c32c1c5c28af2a3bf001458551dd8c3201d28edcb2b0ab62ce28ecc1a3034a0d8a8e6c0972399475e57e81111569475688a9178a3a710cc35f51d192c237b28e7d11506bd451e17d9146a39b026421451cb8a2212528e4c3212179471e6138bcaa38b0fc41b151c3870a2b028dbcbb3236e18228a9c31b22a51416282845f0925470688a8362a37f2c1c579831b076546f68068a02a377466c57e8ddd1569303e6078a0ea373237403a51b7938e117c0494d7d9afa2b8a8dac37f15ed)) (q (ReplayFast.packedGroup 6 0x1b7436c810502f6074488841058b7e1f5400f87df13d6313c60387fb0ff20e844c085ef0cea170c08249818da21b7436d87d5130229da4f5c5bf0da2007c3ef86630ff217ac6278c0720fe4df23a2c9eb0e8916fe2df801f0cd219e47d55111812a023c1998d3498af351400a45bf8fbe007c722938318ae1a2c2df8e6e98af391483f801518ad41fe3cf830d1a6e143c7e2c6ad255d389671288249d5b3f549c34e458a7a150438c4d35a6a60f3a62bc66924722f1e009914c8f0b0bbc175871a860f1aa43fc401f8fbe007c76e83070faa1b6c36e86d90da21fe42ef85eb189e301c5e387850122023c99c4bc781261e749c0925e860f007c3ef83070f3a154c872935b0f852ece59d8af70e2a2b2251ac481043e2b3a215cb2d267e2cea183c01f0fbe28d4183801d0662351400a817b1b0a15dc3fd84ab0e3e08241e6842b079d0c1e00f8a350fbe26cc3c2914d18ae498430a909506260c1c00b841d1a363ab2183c7df060e34dc35787f8946b1f7c3c98bab136e4dcc9308577095526de14887710e9d0106732938a803f1f7c83f80410faa1b7436c801f02fa2ecc3c286111a6a026426c8a34803f1f549c6801e8f0b05f44db8bb2808301043ef8e45003200741988bc7012e1e7468190f70e32094410082092266013c0948eaf0f8610d4218842d10020f343c285ee9c8b1f7c4d98bc70f3a439438c8611094a4b0a5e3c0410fbe10743fb4a358c7a0a740d29110936f4b4c72249b38afa15fc8a647f7a7061a445e3871a80831f7c83f925f008215dc9c68d03245628d2020d07f24be1f7c00f8fc50f3a43dc38c84a50a62024c76287c3086e1fea00fc6db0dba1b443fb89b3136e010400f8043137225f43258637107e1e2c7034fc5a0fe497c3ef8a350662351400a817b07921fec1d084391f8928d683f925f0fbe28d48a6857d18ae34d49268017061a1e7c9a0514d8082010c38f4c578c12182c0bd938308ca010a51ad25f269245343c9896b0e9228d40ba91a918ad4e4630e8abea71f005c00a898ca71b1b6c36e898ca7173ef458b538986322bba9c3cb2d163a2bdc5708ac9261a2d628a6d25f2692161400b8015008628ee8a68a3aa60b1b149825385964a2ccc5ac918720554e0e38f8bf90e31439629d85370e31438e3ee90e285c30b84039861521c94e062a986650f860c4c21a91dd0d7933e667c8b52a6ff3b64673535b8626477435e8609087a4d6a9bec6650cd24ce2773cee7263201329bdc82913e62022987cb3916562d5c58d8af515be4c3c56353399d263fd492a913d26764ce49878f02a6f30b2c1205261a3ba49829bbc01d1f710c1618292aea6eb07ac0d3461d863218729b9d1dd21c94d269a4817b24be48840475349812a025c9a4537182020d8a15cd33b26723fd47498f0305724952913c0051f290416199817d0026034c95b81a1020928ae5158a6915422e524c7ca2714ca2a745ca498d808600fc2eb49818fc2489c2f189bb12f2263c4be898126d626329b7caf506322bd4563936d86fa1a8a926c097012a05ec047924d053a141c91e408d8dae023295bd2b707994dae18c82b8a4772cac563923b15ea2d5c56f8b1b26d31f2c98653678eb22bc29b2c30b04f13f5e1988fd6a6c7212437d536181c205021d1c3a3205d4d7e45c82229b0b18446c2860aa5034a042eb535d808e038469544978a26125a9adc7d10ff5386670c8826a06b40d4405506fa0de35e2407c80f01fd300e5708c0315912f065e087f8a6b33e5c3e253578f1643d29aac06f04722f6a860c32b07e243041af823901ee01d29a9d0c905394d4633e934f884e20da9a6c31911c54d2e0ec869aa69313a4926534790522094204878b1d4d378636f8de0a58b4b141a3534592d61f027adc3211eb538b661a8c791c5a37b2812c6d3204929be0888a6ea6871d5c3de4799861a1dac3cc87bc9dcf0e7c7738f68a6831f0c701ce030f791eb621087aca67f35ec564533d8fba43a299cc013002e4ce299dc013002e00544c75339802a26ea99bc2c50f814cd600d801d06694cce18a9331809a09ea997c9a311bd4cb645481b2a4a7038c2c44fff907e3ffa436c78f10d92e9618c8ba4919b1cac46651238d1e448a407c80f1d99298e1fd8a62a34315742ff406d863e01b2657c7e5195d0f961f28e9519c9350e6088d431889199e3d287dd1066199c36c8671106a07443488fe90e920bcc3aa91a10a123d727ffcf751ffd40c67ba90309d471e34751486d907e21b2734c83f1cd1438641f90e097e7028c5f942e988360ba2911c32b24a546761989222a117185484551358dba4672894c72b2269203e407912894c701bc53148bb865622ea920c073248116060398580a2d300748b45011803a4042044c83f0111033618d80cc80db15840364271861e09c2995c78311b947e618d91f8998f1f8c66351638b52458a805c57120153c7e3f18f1e9e371b8478d422f8dae08ba8d3c53d234d44be196912e9e7f026479f4a1389ee284a994c7e321d12a4e3688a929e4b0cac79250d7859a435a993c1ab02d14c960708456a6134c245ac53238f8a14d42ab5321914605a2761cec3163d4c7e591883f1659371e2b38dc6a16308c4858531d8a221c125d2c0e106fa2e9298dc8fd0e294c662f583a310014c5e3bf8704a62b084c1b2531384622f62988c19f03a5) (ReplayFast.packedGroup 6 0x11a623487e70e3d21d63f78379002e0054009803d06ae50aa036c8412176005400b8013107a26e41f2924d1a4e3d1c4dd8f03127e26b46a1897d0d8a4fcc99d4033a27a005c00a801313863094019865d104a20b4420883d081e42ec4dc905f12ed00ce89e89c317024f0c61289ad06322714a18837f0026005400b895b124600cc036837306de045420a8b7910961b344ac855b0b5626ec926882480db44f44e18b81278630944d68319138a50c44e7837f0fa6004c00a801712b6248c01991770f8e1b344bc8b79109604546cb8fa1081225dc69a815b10ea01b406a80d713763a4c92688250caa192c4b990bb0bce3d4a926c017002a004c41e8c83137125e65c08015249a005c1ab8013049610544bc87151d260e7460f5177a86225642b1917716f2105485385ab105950c62b286cb12b145de4a0899f12b236542b381f9109526363c590a8868720fc00a8017002625e44c6883f0e4a1fac4e28c79186a32c40098015002e26ec240880b1cb6163c1e880d51876084c1a191771e0526360098015002e010c1ab942f0ade1f9c4c6863f285b50b4412542f8026005c00a804306ae44f44e0942d8f1618daa15c383183e25e2a14c1070ba1509e28585110d7940062f39000a71b501c81e8b44807f047c08e8c57007d456e3f387190faa456c9c64e03a8021e143cf8e02a84b1f9c2e581cf270542ce3ef86d121663e7aa11c7d30f9e0e4481450538fa61f4407e9052a7e30ff4608529d8ae6123c2d290d70e15269e39387f1176e39923b3c3912539121e54a867b1559002663c8c350aba202c4038587056e064427f8d8710ae0184447892b134e1d9c00480e50676508c9f889588013002405a84868ecf30d42ae858709fe255c24084730ece508c07280b50166256439a91a0a84730d42c384ff1fe24fbc5c652f79092389a7f0d0c325ed09b67cf84a70da23f84100826d14ed50862f28f52a83f0f44712541d9c9e2b02a0dc2830761019e033896ca83325ec4ed89e90bf217ec7ff93f8a82f1f542be857f229a09445ef54158db6117486c54139662156c59154118c96333c5f5902aa3932ccc5698b0f1f761ca48e44fd59faa19ec754540f84ae18da754cea927ba2c7aa06cf2d23ae0dd2786cf0d16c9502e59f8b450eb22d02a04ca4f165d501e58d848116ad50167198bd8a8071f7c6034ea9a7ba3aa2a00c7851a6d4ffe3ef916b0f3a4e729fec66f0bbe17429fdc10302814fe6403880b09f24fde0c590aca3fb47f403a53f584022f7a097c3191322266c5c088d118aa2174132812f06954fce1bf83190e4a416a1fac81310220fd474a53f19ec61b2c3b353efa16e0c743b393ed8d9a25629f5c4930956166482e4cbd96162bf45808ae3197a2ad29f4c46527cf439427653e5965a3f542c553e396524f742c453e18fae1f64236468b8846110a342c6850cf61a2a9efc5150c6909c61388074a7bb15742ad8b2ea6cb094c9b253dba22a457c03a53d9803604a29ebc1cd08514f561c5831f01ae0d2a9e9c3951e554d6629a9358a7a315745a353cf823a44dc8a78e848c93174408f938e893f093c46088c51096021c2b28649093e16c2525c20d0fae292c3a785090ea9033658380cd15e54f362838074a7971b4475e52cb881207b496553c9848a18da9e3cfd50c9a2cea9e2c1af035a0dc27b9c6171ee54f0e20b81171b2d4c0e596930316b14e869d08b28947f1dc451f87bca78308e438350fb8fc643ea9dfcab50c3a2b8a9dec75f0ec221ba4d6c017002600544d64c6792b2319c1b7516f8da245ba9ddc7cf0e0d4ee60f092caa76f107c76553b588ca12aa6c2c17b1b094ece3bf87bea71f004c9c752c5986a32d49628586a7631f8c4cb53af8412095a9d3c37f274d4e5e4378d87109e4e5c08a90a6a75b2e344278d87114e0a041e9816907694eae36e89e4a7531c9458d42bd857a0a729d3c3192155216e01d803710b629629cbc877171a04542934d7592b235d27cad13d0026005c00a8f9524aa3c0c2ad939713594e9636e825121ed4e8e2408d2ca7432c642408b54a2032f6c11a80748c9b1934880539f8d8a26a29cec6d1270504b62ad89c5138627346528c3510a6262c7508de72056362482b86970d361474096539b8882111c84a9115059a06742034fbf87a23efa096c1ad025a2a6a9cccbc315894e5e36292b4a72b0c4c3de53939692210c5ab538b827e29e29a8d3510c214df6540905914f9089e113830f04e948b659c8ac715ea0e2c916535b86fe0e145595353846a09ca9a8c53708ca361286dc23121b54ace21292b289f713ec34b534996124ad457a528196ba1b145ab44b5893212d49404311862208cc13d533f8a8a371299ec04f029d306e07d83648993306c264467d96ae2bd454f8ade8cf72dc43cd867d0cf64ca485453398da2123c04687db06664532730c1e11cc14b4e5ad8b550eb22d82961c7250e4e2b3a933c25322b14986129863687df0cac8e283ef057a0f3292fc1f117114936009801700790cd600d801d066a29ca6ebc9db18f223ac6eb8f28a47341043a886ffa0821bfc3aa52298eae451a8d4c0d5027941fe99e85bea0871ea48214f1f89564e0a53bcbd91f7208ec039849293d74394232938293031ea43aa45c38fbe007c9a8801f0fbe48a493385bf8f3642a2082c4251e3d007e00f85bf0db6)))) (q (q (q (ReplayFast.packedGroup 6 0xe449ed807501f601341884091812602440094d0ba05a0d5419687d301fa03ec07a86d9072245349b992051a151d1e3a38718a6e7144c685c075009a342a902c7d30db2410c3ec85091e2a11b438b804d04ed40b636c9205239e1f4c821902d26e5473e1c8835f239e435c28985a4a40b1f443ec85750ae64814114914ca6e7473c3c98f14a6771e4c87a52d1a606463293ac7930db21dbc3df85030e9949be0b7860ea41348241d846ff862a1bfa913c76f0aaa1eea37fc7930dfe2d8c3de87570ed62d643b68b65163a26ce3928f008dff1b648e391990f260c5487a850f0f861dac4b587710aa607ac37f8df10e361f9c255801d08ca2f4c4d9801305e613d402b804d137a09d24d9c095249a0a6a37fd1c723321e4c58e8b6321ea1dac5ac872512d607ac18a87c30aa61dc4287824504a6004c9268b0b11b6489c1fd90d7034246d44d987d10fce1bfc59d85a5165a495698191d093671e4c87a896b04a21dc418a850f03d61f0c2a982530026493446d86d90e3226cc5e95227862a4a4c22291b5081249d24d9c6d91eba26cc913524da12a107422252279e7a3d728e3c7930eda43d28a1c79f228545de2f886baa2871e74009513d882249bc5bc50bb8e8210541434c5d8db21e743f193b113b214e48798c5d17a5426e36c909a88b7243c4bd89db07660ec42fc880d03fa116c27c82ab1f1142a6362866715853fd655d8ad3161e2c7c9868b329f2b1b6478c4f8f81fa01d26cfc9c3184a27144ab8d9e9f07191477b871d20613dce33688389ea730945c08db30b563e82792c323064a213c26985f898d731ac7d04f1182222ebc6fc8a189e07080412b4edd8aba0ef2749ca0117d62862619c94b14312f1e337866b14fe004a4d6c219000e366c1a381911f05263646d875492fb24944ea49778e4a1faa4b9c7c718f2255c38788b58e6a17e243ac0370072217238ec82505ca20a227ac39d18fd0b8640887050a223252036c5130b39010e2408ab6807b0cac1f983cd244601bc03982c10c6a32ea00bc59d0b42144c38e401597be119c38f401386ae00cc8a18015002e004c021879b0c6d00ce00f88b500da007c45a84f5186621d44e28cb1007a3fd44be82e1135a26343a4925500661b4400a8017178d1d2639392868067007c45a87e700650d0e3af880685c31b6417087930e910b8627a8c33003e22d443a89c3184a2634412863f068610244bb8017002a004c3e887d30fce44f44e08f3521760b844b9497d803e22d443a89c3184a3a4c4bb8f0307ce005c792801f116a13d46198875138630944e2801500261024854878b104a18fc76e87cf0fa21f9ca1783c7227a42ec79a89731e2226b414e935512f93c4614893729dbb13d461990a90f26004c00a8017007a010c86c89ad003e22d443a89c5002e005400986d112fb4a144be4977802e00540098977081e007c45a887513863094749c98d104d13d601e8ff5003e22d400b8015002613d47818f65138630944c68e9316fa25da749cedd1d2626b202ec34b068e064415b805c9dbb263401e8ff5003e22d40098017002a13d47818f65138630944138825081e18fc4bb83ed1e2249546a190bb0c96191489e8edd12e53c4601e8ff5003e22d40098017002a13d478186c51f1e2a7a27dc4fb0b0d3a4e1f68d0e93731dac3a745bf8da21c7a1a1c01f116a471c43a403d802e005400989b91d2625dc747897d04b200f485d85bf2286007c45a884109ea30cc43a89c3184a0d0c99d4e93803e22d401e90bb0b7e450c42088751386309474949b9803e22d4781837f131a005c0098015007a42ec2df91431372007c45a88410fde270c6128973104a18fc325913d1dbb15dc3f3938e9d2726345be49b9807a42ec2df89b9228533260ff89bb95361a6a4dcc01f116a21043f789c3184a191476e495b8aba1a722dfc03d062a1e6c9a044699086374a01ec3150b7e44f400a80170026010c01e8cc906ae307c3f38469147609d41c887d50da209049c782cb0d521f122dfc95b0b7e450a4adc5a9003e22d400a80170026010c1ab89b912e6256c74989c5138630944dd8c331e2218fc7a986d10c6e1c7c3c587d10fa6508c5e58b7d1e0610244bb82e100653d4e00a80170026010c1ab897d1be24a144d64f11984a3b760098015002e010c1ab942c9377005c00a801309ea24fc7b98edd1a863e544dd4e93803e21d445a49b9803e22d40368655003e22d400a80170026010c1ab887513863094a16495b803e22d400b8015002620f469389b890fb0c6c2b181650216035c851887d11ed0ae62498704803f16fc1ab8017002a004c01e8c53003e500c781401fa286005400b801300860ae44ad801f1e8e3a4c9ff92549d274cec00a8017002626ec2ae83190086120498386c5135a34d63ef8baa92b71f7c4ad4cdf9bf221724adc95b217625e62f28e6e92b74cec0098015002e256c89e8ff500860d5c9ff8637175625f43c589ad043e1ca46418c3319be270215ccff506f60c6419b9143002a005c0098977081e0ae43ef895b1f0a44f47498715022223f44818cb5129628644b98d2718664b441a480d5284242ec41f922685731f7c7fa837b066e1fec1d082b892b7176c4ad42b99fea3c0c7498015002e004c4dd80e100864ffc4be933b177a1f2c15c495b8ade3c420f4c0f903d20542491c6270b41) (ReplayFast.packedGroup 6 0x3654340867f20fd256e18c895a9b2b1e6c88341f983f23652197c32f229e4362758c4d11da9260e4c18ab08d631ac47584df58c5631126d1d3c31641355e59f855d164918d6039806f0c6a4ac269fcb3b0ac62d1a63bd2f31659319e3d487c0980b355c3138da312452e7659f8b1115aa2bac55e936b164127ae7fa8ae8901f2b8c57d8b03159a31dc57c44f18db627aa199c8f3043e36f486182c5959a1ca457c40d381a6023a090c2c519aa04846914145a77e2bea090c2c5028a1ed409087dd106a10c43fd4121828a0c54a4282c50eda1e0c69f8b9d02423a5c0a287b51baa500c1bc87df1e5e3aa421883a1101e364c2788c0516b20ccc5964c059b2630146ee896d12ea30d44ac89051bd635ec9798c669bd73f945774c05956a2b04561840f0d8a4e7c6f4854389324f22278cae9163e2aec7dd906e82430b140a287b90f6a33540cf81990f062e743b687810fc21fec3fc8c4f061a10c44e48121234e0be631b82f90e3104864e484f10a86004c0e985c5024244dc38c41458fbe313c0a24bc580261a143d18bc49807108c2224bdf83323d3c106c3c9041a0a725d0cb0b06362bda199cc0315ed05163ef8c070ff60de43fc82c519aa067c0cc87831d2e2e74a42876d1a7e435c3ab8145088a10242f785a919860ccc3c59143083a364c5d08b4b167a2b5c5898d391dfe2c8a5d0c46717422c845928b2715a248bc58686450d8a1ca46f5882c97432e842ae8aeb167e2af4588936b15a92e865ef8aef257e3ebc4168ba11af12f7e5ef8af115962bac77f8ae497bf2f7c56d8ab10d8a41ba5efc21f0d3a2af45618eff156d119e9848b2c86674d0404c84a91a0618dc17cc6dd04ad05163fc87fb0bc6051475484670fae1f6418b82f924560ccc86c808f093212949a0878b0f36450c797868303a610245ef8e0d180a3eea5efcae116b22cb45af8d252609119e5ef801d0db61f6c23390d897bf332c5ef87d50dba37d40474bdf8fb6394486c42f98fae4cd46658bdf0e320be46ed53d1a7a22cb2162c7df058952266228812858b204440981a50ff2522403a82c50f8a1abc99154898ff610dc7c954858ef65214a4487cf0ff610dc40954898ef60b82a42c77b0f8a52143bd87c50f9e1fe440886af290f3e4c99154859a923252a41c2f905d61ef247fc7dd11fd51fe2118012a8df1454165896b19ce1e22338cf271e6651fc56b837903da19c4570883d15be3ac4a3b877b28dd19c6799947f15ae0de40f6948128b2520c21180130aa61e8435e86710f82435c2244671885a19c2a41c1ed290251647235481861a1084223467183da110c2108423002619c45b8547f90862b7ca3ec3fd10264fc45318cd4a8f72b6c3ac8ad8a8f3123c385526b8a2a435c9354eb19d2a0ffc758547783da0e4c1fe805b0892298c1898cd51d2a51ba021c0431571205e383870d0daa34f440b545b865a516a93ec39724f951d6125825ea8e70edca38c9110bfd51be1fe8818a7bf20549ef88129e872ba47a1864b0cf62bda6fcc111070237746fc8fa0a8db177c670546b894e45ba989c01d0dae4c4aa34c1d10d09519e196832f011d519674a8810844b07cc11240f181e2023aa2cc67128b1518e1229376a8c3150434253598f9e4d62a2fc45d216551766fc8e4ea8b70cac1978fef08be023aa2cc673002524464a68910a8af0ccc0474ccb895644cc6655455803a1b745ef5453a6723ee2074c13f028202c40745377a1ee1c7c5ef91b126ed3cf679e89eea8a3510c9e54479909611e45c9544f86560f326f4c3211bd1513659e883f168d512e3ea874f0a761d4a76dc7a71db551263ea85790aee511e3a787550a1213aaa22c5c316462cf42ae930ca88715ec2bc808ea7ef07440094a4f8b6216dc3208a4ea71b03e40d285a0980315744c4898712c631e44ab938d1cf63004828870f101617ec54e93f6a8832a0c7b78f21287f1a04009543d9772004aa1dc83f0c8a387a935c3c924d6066403a40f381e6023aa1cd09507914db618c936ca1bf2a8c40345138da234a4383851321bd0b6e2ae8fc30b0e414406f80d905b54ae614c92b8a86f41d440354358db6129ca19d1eb0cd650968bf942523d544e68079138a85f1c1c3828239092201d2a16c0fd0c521682a15c01304ae43ca510ce45270503263ec80c8931b1b643d2898d144150868a784a900260f9c20e81771c611d1e36c85091eba1d1a9e1c64516454dce589864516394afe5ac8b490c8a2cfa902c7d306b93dae20e83c68f531e9c3d4801285e73dac179913b883a004a2bfc57f07fa0e4418a8cd500b6067c95f457f872215fc1fe83912276339428a91fda7b6067c02d513b812244ec672457f865e345c0788cd48afb15fc2be808ea39f17d42e84e2183a238821add1c30fdd024e36890288123024c68585130a2a0d6c1c8809121ab0944816c22918450d6e07a85750b49024604880930722023c2b991cf01f60d6c999409181260e441af835d01ea08a4816808f811e0242816c39101260d74114835f01ea435468585130a2a142436d857308da167402684a5229e4d948168012a29b22ac0ee502d8722375494985f29a170e44795911523f9024e1c887d70fa60cb4197914d1a16320c049848f0a26434c9ed80fb06aa4dca049c7d907220c5404985150b4a03ec1aa93308127320c6858e5721a6)) (q (ReplayFast.packedGroup 6 0x4d490f835aa9831d7ca6048798f1a07fc5a988791311530e41e94af29721fbc4e189cd194a30944c58ea11f8207fca6154b9a9722d22a61c83d0fde270c612871d1052530620b94bfa97a2d4c3b28a2aa97b1d843ac898ea95f16a432594bca95b52bca56947aa97b52e48c354bba726210ca5cc7591695446e32f911aa96f2cd43ac8b32a96b0de46ea54b3964e1d6459254b1962e1d6458a54af95be52b61bc83831baa4b4a9b3d36715dd52ae5618759158152a688a8443088207aca53c31300e95296a2c8838a9470c841c18eb4a9431d5c96c949f8f361eec2998b70a93b1f8c3cd8daf22b2520c781549b8c8a3e2a352c6a523621672a4cc5d909521732601c1e5180552460d881dc9afb1fac63d8efa997b0dfc18c8a109477179c2d3480f83da13d2162ce6f1f6e28ec2ef8afd28060b144078afa9477013455a8af902422c241628afb0fbe2c042f78c0715c632f441f8b0b0cf61e6c57f855d1afa28ec3688dd504db09b438d4d7d98a6094c8aa8c4c997b32f44ed82c515f61f7c6038ae301c2048458488070eae35f44b2896917623154a488b031ba62c143c990f5159a0e1c51254918fbe301c57182c515f61b44a4887069afb0b1457d858f1f5a11bc7bb8b02997b0b1457d87df180e2b8c070896311e6163c7d6846f1606524469442c582420b1248fc5e50ff10b1616286d116123ea455a940315c61f7c6278e6f1baa38cc6c98af926ee2b342f2837915fa475c0238245160234ac42e80dd1206252c4c58e4f15fe19ec5858cbd107e192c7e042c5a8062b8c5848fa9156a1f7c5078a4d1606313c3fd87f91c662be41628acd1afa0de46c985e515fa011c8eb8b01173e0914124824b21362c143628759250e441c4c88999176215942b38b81195227744278baf0e1e247c71c8418a4bf1a1c0474cbd82422c243ef85e9189e32f45828bab2932426a65ecab515f22b340238ae306fa475c5858b0115fa192c6c9883f0fbe283c5428a4d29364ddc1228cbd1bae34ac24c849b208a035c92f90d8a9372b345718a0f150a29345818d7d0eb21b14162929f220e2e7c6c382491b8d526624c82451979525e100823a9b7336e44cd549582160364081c58b020604f2a49c1eb1a29203e5718ab501c2156c2d485831b260444571837d15f21f7c6df8acd101e011c36894631a555246109936ca91f1b54047548d8432505485b548b933231046f65485984a3bdaa2bc52b05b221da40bd457102d517666b877b188a36bca2bc819046a3a52a22cbdb07f649f25dbc72512ee2edc763543581be115aa12c0d501a539663f789c518f2396427f8806a83319440d8869a801330d40048fc2a82f0c7c06d834aa82b1f1c3e58f44a81f2314127447984b61bdc37a821908f141ce3f9907324e550160f286bca06f0c84427884b10f645eca0d49239246189c07c9037190e44e489280eea7f705ac06953c98bce168481b80ee860b189480786a706094f0e2568586a77f03d43ed539fa7f616225c4c025171104be1c0812e8667096419951b7803a5052865c319219526363d2898ca22315dca0b4f9582ee4442720c57d236d084619682108af31e4c7ca45758af250d20c0ce4125e503d62b98180811f03d4047417182e2023a0b5c16b011d05de0bb808e81d703ac04740ef81de023a076c0ed011d05f60be808e818f031c04741818aea023a062c0c5011d02be057808e8037006c0c041258036049200cc0190301048e00c812282530064094538795be233458d536f958e2b7c8948b1a9fcb0e447f2533581aa34b2984c657022e36223d6d2f3068906769b78b2a832706740c992b88d031f743d68953195e1a0400f40cf819e0492108c2310421290e5218a73011d4c165b28b0916722b7c6fc8ac69e7b477479e4fb3942e3ecc649417382e6023a97ec55b192d39662ad8e590fdd4bce1989456858f0fb407f88130a2a110c220819f058e01d275ac7271d69263636c89d313194b8e1fe857f10254ac61a5858b080a00ba096c9c3025a309438e523b812243125cac16317292e262fd85f90312113c5c4514f820e2862041c08101061e424ddc64b107e257c61a8963184a325c4c38ea11d3e1c744dd5137987a389a883c319043e3482859c41f0885047608e913699bb33741a3507f894e50927fac01d094e42ca7f2c3fb087d358e0e887f69abf12043948d62937f1f5c6af89be9f5f450c31b4effa2661eea76ad379048201cc9914ec58132503a6cac7d7065f0cb419749bf8db61b74047497d894e299a400cb351586517497147e1a88626fc2de88008af715ec2bc87d50fc239bc2de897d280a4bf438f495b965a2d1c4ad8ac899ff2b5c9868b4894772bec55a8af9159a4c34581497d8ade30bc09087e1189e48ec2ac8d95270e15dc5ce897d150229245058ab315da2b9c572919f15de19140028e7b1802258c9a5941892fb15dc3f08c4f0ade2e746178121247615646ca938712fa33fc1bd8acd15ae1b9620786e492fb15dc3f08c4f0ade2e746178121247615646ca93871cde16f42bd857928861f643ea8d0314761c7c20e82091d8a0f3c1e8815b1daa20fc322880b12fa17ea76acabf16262b5ca228b489c7735e42c38043158133fe91d938719fe0f5c4078ab499ff364c71d8ed5000a33fc81a4ed5907e4c7c55f8aa7160138ee8cf8e3a9b2b) (ReplayFast.packedGroup 6 0x48d2a62c55d27fb120472d533596a620f4a588a5304960b5c16c87cb0632099c10986f326ce011c1f394ab0726487c1b2933529654fbe41e8ca310524d2432894bf00a2412c9fe93eea9432c149fec75916054fbe5348d5ca6931d8c3af8b52a60b14f429b8608a52719ac3378012a46b1c74a5f4ecf907a3b3a71dd1430d2218da639c72b15b220f43ab87ef23d204cc18a8c732525355e18a8e348b9319e433a801285d736fc19b868f1aae52ac17585c89aaf200c9808bc587423b8a52fce33296d17264018dbf066e1a3c98042eb8fba52e4401867b28164d9c3ab85c90f361eec3de87190e360bac24c8531048a004c52f94b70c823b7a52fd15512dd172609094ad0d8617245ab8af523e22f146ab8fa90b92048457a8bc50db61b740578a5f29423b2a52fc12116722b1c5ab8b5d0eba1d6c57a8adf14662aa453894ad074e3c348c89305022248742b28a5f11fa213c65a804b10dd355e0908af506360e9c59591db1f6e2b1c351934911dd2f1618d81211c663dc491a45c9824252b4a3d85c926ce52dc18d83d70d8639bc71985e3296652c4a558d651c2623dc6ab8c411c75172636885a9178a500c4bc8fa726ce52cc2e494aa978b16a46ea83950eae1b4409087df26021e6ca4f912717894c06a5c93011e194fb690e8e179c2e32fa9dec7572406450ca6187bb0f7a02642988431086e329c31b520390064edc78694b7022252b43ef8c0726ce025c20e9203003a515436e84ab048a1c6442e878b1c2a27a44e05203812a1f7c12b8f950db6436438d84990f163ca45f589c09f073e0c7db94aa9f07172ca5c94b3100652c43ef8c072712355c9b38b530ec2289c53280e106fa35e44af8969186a309462a8987069220141eb82c5276e170c7868f832815355ea5c88031aae19ec873883f1e19439e33d8b8fa80626962e18dbf0b7b001416244898626403a112c5bd10061d5c50a85cb25a652c42aa854516a61d7c54e8a2721ea1ef4a56947b009e0bfc189872b00ea1fc40c289cb277a341449482252966122431480472956179c0f481cf20d908965a987610ebe2a74513818510e626949de88bd296e52c440194ad28f61cac3f889c310a62e0461289cb191a361c4e2804f0aaa07940d48a650ab60894a558b6b26ce4fbc5c78b03276e3c3441e802d0632294ca5f4b8f996a0f5c18d9431171e0d225b5c393222a03dc8738442844b51ec3958803295a2d4c3b08b6b008e2a1c58182670b92089250ad143142a530a5b5c385296e200c9db8f0d107a156c5a9875f0ec22a745138a650fde50d44e18d87184a214c97e911b297e21ac4bfc415104d172e2de87df1f4e247ca5594b328064d9ca5b88031dce172416293b70b863c34018940a8b93200ca5694b707ae0c6c00745bd90061d5c3f394c116d612a4a6194b10b7a17242e285cb0ff24b4a2e5c75716d612a4a6181e5298252c42de85c90b8a1afc2aa88030d76047ca55896f1e1a20f42e58385201e1fbc18989c30f7a4934612878b24051726401896f1e1a52c425384a90fce16a434785d127fa17842ec92d30b9252aa4b7c4231c8d17261c294b303522d4c3b08a9d144e299441e87ef138a270c6528c3527da30945c08d851606480c190840f12de36cc2958ef907b625fa2dec1e503522d4c3af8761153a289c53288030ade510c2de85770b92427c61794b30d7e1aeca058f0d25a6155441e863b030a06646c381d310d610245e589e727da00225b5c757298216a44018c2f25a653141fb94c70b9e52c42f08b6b2955531e3f394c50faa340ca218c570b52200c61792d307ee047c2e594b0a98b200c3ab94c1185e4b4c3f385d723d652c42f085d90b955306335866f29852dae1c2880316d5172e40194ab070a1d5c2e594c529822daea21857716d6427c9f6947b1e1a271484b54c5839e19aca6154c18eae53043ce8a14a9831f9c40194b30eae530c0e08e212982391c4e48f0d062a015c41e844526ce4e241e88aaa8b9752ac3ab84a9094e17242e594c12987450c009830d0f7953060838385100607347238f0d107a1fbc4e289c327da2e046c28fa116054fb6a598c3516a61d8454e8a2714ca200ca058d5705b64afe19193eca4171f9c5b585d2823b1f9c5b5917f0b9a047c08e8a2096d71f9c3ea8b6b2885318e28685568747510ca55803f094e2a745138a6510060de41d192d323d2519c07681e101a6054c0e48179039605dc2ee85e12816391c58194b32332002478692bf1ea900fe25384a90fce00fa3f0d4ab0fce1f8408f914312fa18dc12892c68fc352ac1bc88030eae1f849698c631e1a34be3cd90f48fc31f842f1917e98c752ac1bc8757107a47a418a8c63252e31ce97587c498c7206c3f38c630c7e4afc88885d698c70c54a55875718c620a44128db308121e2c581915b0c6e1efc1f3853304a639840094c638fce52ac63994b929662a745138a6510061d5c4f389ed0012262ca05869718c612ce2a291430f7d0d6e12283768267530c41e94af29720d6c4f489e713da23ac6528c7913161fac4bb880b24163f0434b869b0966289c15b8d8f0b72215c0998d2e86b7200ca6194ad107a52bca5c8757104a1e2c1ad86970a8a21e618a87be86b752e441e94af104a21e4414871d1006530ca568989130e258c6528c7912ee202c5a994c120963bec7898b0326ce))) (q (q (ReplayFast.packedGroup 6 0x34ce1228eda99f351649a7801298e7170c1624333866634ca628c1a1079530f603a900f0d6e142c2ce496f85f6478a333c563221110962128e6e884f07940094425a806109c2128d930cce25bc204881b0bbe17947ea85eb18a21b0c6398d93187931ce40d85df0bca3f542f58ab91582010c9834c51884e1094162896f0812206c2ef85e51faa17ac3ee879b1dc61c6c1bc824518a22b048548de898a325bc21384251b26199c204881b0bbe17947ea85eb187b36fc61e838106fa2b2a61ec9eb19f22ebc88488fd1bd61b1461a8d7b1649109e4b785df0bca1b443ee84211b7e1b3a212c96f0fba10942139459287930061bd838115652e969bb86cf0132025412a8f1f273a11747dc46cf8d9e4dda5b9c4810eb245cc61e8ec694bf2af40708b2092df3c84a2c8f6e90f320fc4ed89e91dee21b23f0c563286e1ce41de465799624a1a2e5c5630cae043c2da40bb8c8227144e189cd18f2214c4c5880b056e02ea0d6c67f287d02ee4ab85630b6a363c34d92a712b217ec0d680bb1b0e0eac8a845c9a01e41b2175c56316e504ce66185ee801f200c09992d30fbe0bac3cd8f0d0b92201441f94b912f2500c7d394b326ce52ac18c837d001e21e22e4c80302664b4c2e485cb29563e9c7d490e68b97200c09992d30fbe301c9b383190b9627a44798dbf295a51ec3f094b31f06087c35147e1900604cc969897929720bac3cd8f0d22861f7c60393011c660b14a5b94af2405172e2e4880305d61e6c786878b02664b4c5be8825058a170c4bc8e33295e52da2e4c80305d61e6c786914303521e2c09992d30fbe4d24a058c0726ce1724a5585cb13b627a441288270cb2105477d94be8b97200c09992d311d6172c4bc8e332972393ca5b45cb91e6258c401813325a61f7c603936706fa0c64a598f8301c2157435186f30b191726401813325a61f7ca058c0726ce0c64175879b1e1a1e2c7d48f7129663e0ca5b93dd0dd2279c79a42eb9006172409992d30eae1eec2a282eb058a172c3f0880302663edc96947e190063c3409992d30fc252ac401813325a636fca5c880302664b4c4b7940b0b8638cc6ea94b7295e4ef24b7c80302664b4c044898912c623ac8688e4f14be52ca2e5c80302664b4c17582c512f2500ca5985c326ce502c18c855d12de52ac1be80e11f86257c4b488e118aa1a8c37585ca92df200c0998fa725a50bae401813325a61724786840f05d652e44b78fa7295525be401813325a6500c9b383d712f252cc3ef8ba510f33144a5b47e1a8064d9a2e4c80302664b4c2e494b911fe0b14175c80302664b4c3ef82eb180e4d9a2e4c80302664b4c3ef8979280651b41d194b326ce364ca5b82c507ae3e9c6ea94ab06f2003a1d1ce8928b220ca112c7e7293104ce11294b9100604cc3cd8f0d0f1617243f083a329611f8641e81a92692200c4e289c3180231e4612940b16fa20945e594a10c9e102420a94c7297e3bec9b343a3900604cc3cd8f0d107a17244bb87ef0fd647a46398379295a0e14a5b87e107461c5c8164225900604cc3cd8f0d107a17243ab81e5044a21e418a87c50aaa1fbc1bc837f089244549b3487990061724099879b1e1a089441e94ad0fdd08960f2883d0f1606a49a48757100627144e18c3518f230945be88251796528431f8415041a1af43e283131016403c8ee94b328163f0c32c8191297d08360f287b70aaa4932099c5c9035202544018757026652e487a87bb0f7a51eca5682250aaa0c4ca5887590e4a01d45348aa10fe2272c4e18c8d184a2e0487d8f0d107a4cd46ae8409081e528484a816d041a0f2a099c5c90eae200c42181331e1a25bc87a87bb0c7e52b47da4133900604cca05881b10861a3c2e48d570fde27144e18c79184a202c43c83d1083a05eca6383c926ce1f4c9798f7512fa52da6abc5c9012e200c3ab94ad062a1efc4fc85570a1a484c88889ee8267210c34785c9012e200c3ab8c010fde52b41c2837f062a52ac9b387bf0a8a155ca5880890a1604cc4bb8987296e29945138a9d00d60024a594c018c8a210c4e189cd194a30944c58ea103fe48d22e4c75710062854a4f8f0d0b9252dc09994b08b93300400991430eae2854a5c8803293e3c342e4940b297612a468186370dba095c6ab85450a6602248ad8989295632946ef4c01a2861d5c50a94b91006527c78693ef29421724a05864529760c343df85450112262465287ef070a0dfca559367243e52c460094b2a93f527ca6153ef90061d5c50a94b90b92502ca5d91430c8a36cc4f6898b1f1652e43ab8803295a0c543df8545011117264018757142a450c33d8f0d0b9252c487a93ee90f3200ca508321081e52eca5c87ef138a270c63c8878a7df200ca508321081e52eca5c947b295a425c4e289c318f2309443ccb8114a64fba2e4c67b0eae2854a66841b0026532c8a18577299217242548d030c2218dc36e852f10f2095aa66c67b0eae28548a194cd26ce3dd4a5b87e70aee25f4a6492f3079242543dd89f90a1a183a7bac80306fe3c34a5d94b9269252bc7678d010fde27144e189cd194a31e46128b81290a262c750871d10ea3dd44368b530eca2f72a66c67b0eae28545bf94c9299752dca58880302663c32a64d1430fce25f40be86dd1a06315aa63c17b16fd4cd641e8a53082a0c845e594a10f1e4cd291ad3491dee) (ReplayFast.packedGroup 6 0x1d5ca05800e820731e47b4810307ae203400787570fba109448687950d02491215ac2b5228241f2922d319106520be61a882f020640749228c7907ae2034007868107ae20bc0818c35203a49142128c79101a1d5c00787dd121a254c3ca9319906a10240e892730d0a09f429c8750a48b2cb49e893030b0d407633d8f69905e4d22081ce6f105e31e41eb81030fba20343ab8c4f293936de7228d62820731e461a81031b6e20343ab831526b2313a6dbc5e50bbe17ac215482f9b6e25e44174ed1866e300480e4db79b6e288c530882f121a32d41eb8fa91c662c4c55f8b311d4a103c088837d24e61c545f4804b214607d448182131952252c7b48a19214a2b5c4278047114e4c9c09f4db798f24912417ccb518f20f5c4178db71da2491641f8b849da337541d093909b6f20bc40d8c7907ae4c7c4054885957222141c38ad0905f32d41eb831b1f4e37541bc839f17d2084c442882f0da234a45ec801d28bd22161eb831b06922fa419b89f5110a48ba417cb25196a187456083a12632013c56c882f06f63b42550ce550e09257636c8ffc91af235c546895d154a027c0508cb518f20f5c5508be91c663ea45488a79248a04446db921c9ed33da41cf83150bd24cc2922c213155a1f746278a7d101a087c3ab8daf15392a865508aad27f62a6441f88a51ed217a492253fb9f4e49161be8a7895431f746e68c4f14f20e1c53e495d996a0f5c18d8aa101aa2572550cc7907ae2a8484cc75710192a861bf83d718f24fec54a93dd153232d402a805100f201ec02980772132263c9678a7d11ae2a3418d8be9154225642ac85631522176482e85a30a2220345c2800f107a2ab4922849495431bac36287f3154220f4556940b8f4a43d29fdcc7907ae17dc24393ef907a202a9eec8431015426663c83d7213220329dec9cb273f341484850998eae32d45e2c37f2131235e63c83d7063620345c288d7154a20f4243855d0dd22a7446b8aa5063631e45c2883d090e15744ac86c307ae20343ab870508de4e7a46bcc79170a30d49de8a950aba235c54c8d79107e29e45e28aac91af32d446b53bd98f22e1465a85f7090e20fc54c88d78fbe235c0708a790bd61fe246bc3d706360d241bc8f7514f217ac46b495d86fe0d2245ec31b12b231e4243883d0fe601e403b8051121a22f445388d502d225748fc48bd863625640298cb507ae22f483e837f1b7941f6375907ca73f31e461a8b850b0e20f42ae84869fa319ec52e4f6788a23f42545c4ff101913de18681ed252e111c86b914688a7114c2fc902b09ee2a2c7b3539d8e562c729b3c17d07994d3e978870ca69336fc0815335846a339c386530182062b841c48b62a5cf0e0c5704e418afa39044a1860ea5830cec960529d8fb23534a21526f8fce473a86ec84d03a5408e3648327864e23827f9c8bf04453efe42b886f1152213c227859e9edb15f40d281a124de13a40694ead8c2605ec3348d589b5b063c0c881409a7f03bc2d14d35803a1b849014d258592068403a4c738ec636b49444c5b9d064fea5eac3d718e5119e97987da82074a7408184671f562b847db8ac9070e2c7402384671676316c5af812116ca2f545ac8d25043e4a1c4c8899913362e0465488d118aa09a417f811106322ebc09f834708123efa5eac12116ca2b847db8ac9070e0cdc58e804702062d442338b3b1a7e1d5c6738e6f1a6a044447e890318f232a44a587df0da24ddc09f813d1c9e3c2c0ea80d5168e165486e82c523be2f544064d3f866e040c23387df0da22a4c9bb8daf040208ec16193229a6b2b847db8ac9070e0cdc2338b3b02220c641b987df0da2518a62dcc5b0da60cdc3b5902298b72b847db8ac9070e2c740238b591a4a087c62d88cf04ca09143ef909a98b7252c2338b3b0206316c69a8f2f1a7e16c269acae11a4a2d642b88ae1043e3edc5648387163a011c23387df0db21f6c84d8317048a09944638b810a01316e24c8d34988f123c3d6495b81f6316a34ac6d923cd119e7b881211c662cb45708b1d1592011c0818b65253a0cdc18c80e108ce3ab434a82c51eea0f5c36888f711e631044ed858f188e203234acb2d159203841c08b51155a28dc1d385c3168e4f444ad90d1273e084c10d895f12d2076434a8f07124a228484485f916be04f47b684cf1fe53ab6719929d066e0c642338b2d15920384570838116ca3ab42e18b4712b64344109896313b638dc4034ead9d5a0b1294ed40315ed3ab61eb9034820725e47378ae1163a17ac56480470bbe3f5459d8b2d0fbe500c57b8ead01c20e1c36893771e1611bc0888102a46b0afc3a8522583ca4932909c1c90031480e3a787530a7613aa087c10f02162dea082c099012a1a14082406780ce40aa8f1c53d0c6d2f063ef8bc11dc5431636890c48a034b9c59d447188e214028eec7d528861c6438d84a9244945461ca8ee2a153257c4298a18a0f71b6c36e808ea09341ec50c4fb582223a4a65bc5e5196d3e0e07c85a69eeb0f5c30e4f2181e2034a6c7c6e30fd21bfc7914c9187ba412485f4c87871a011c6324c5b880608e464885a306be123ca33440386c20d943eb929d28cd08be74b8403045d18c636b948e845f18c474b8c87047208bc1b187d728f2519a117ce97047218c4643859b0e1608bca47464398b60d3a2a3c6430a8e1a5a6abc6dd0fb5)) (q (ReplayFast.packedGroup 6 0x203c1398409048a2fec1b741698636235c08187dd0066057c0b48219196a0f5c1a481f50166088463c821316c62c74392831504b229d4095804d0fe209d44e182451702217408682b483eb32d41eb831b06921f740af810316c600cc48683b323f2102413e81f5054e203c56490a301c22cb40fe821a855711bc2d341fd83d60794204880f062a084c58e804d04f609d421c81fd16760fdc2ec82ab16b244e467382ce8557091439287f113862e0442e810704a2094c89f917e843732d41a4880f1592038459690a301aa0c5463c8445062a2d8c109821b03fa2cea10dd05d21ae203410d8daf16b1086e37186ff001d07f6564811104b229d40138213163a013413a824510ba240c482894b139e42943f88b8d0e4a4d7a0b4c7dd02be040c4868cb507ae200c18d8ff923320c540b483490096062456492cb076505a63ee815f02062d8c19b91b482bf00cc01382130fba040c46b890d18f230d41eb880306360cdc1d3824105563fe48cc81ed04362b7418a839d09ea4a5c204917d24e633d40fa82a703fa22c45aa8223117222fc99382730d2207440af8873151605a405f81651686112c2c68b288897184c836416983da13d418a839d04e64c9c34881a9114629b45c6931902d1057e536818502be05846738b8d16861c3422584930c264692458c10303da2b7427a839d062a4a5c63c83d710060cdc1d386e31e7a3f8c0c28407101a0b3445892d29e7b2434204927304fa33d4081803304260c5418d80bf02ca25645a186c30d8a35545ad93810e9e09cc34882cd04a215f479e4fe38066243408181ed15ba13d42049273054e07d467a87dd14da235c63c83d706360e9c7f1900903520ad64068763056948c62f385e1246140260f68add09ea0bdc21441fd8066243408181ed15ba13d4204927319ea1f74109802711ae0f5c18d83a701aa07f47f182f727ae30d49984fe382062b741ce80331acb084c61141fd8166062406a81ed09ea0e7418a81fd264e1a44139421b87ae235c081803305563fe440187dd233232d418d8d6506f20d2406a890d1d4a0624059821f16aa084c63c880d0eae1c342378fe3042a086c5368027186a37048044d6582061f7401982410556200c7fc919904b207b446b890d196a30d41eb831b1d4a0dec1a480d5031202cc99e81071f42240c4a58259267a041c53680271632013c0ac85e70bc22ca459b855b214a4144017424198f2040c401824123262e12120c10305562b14120810307ae31e40198213043e2d5465a831b1aca0e1c1a480d521463bcc46b9009101a3f8e3ab875f1fc54026594821f16aa086c5368027042631e40179319168640244068b3728623fb298ccfcf1e0e2d6a120c10305562b141be82ab02062b1465a83d70636428c77982410066235c4868c791d4a103c93981f5054e203456e831514da084c3ab90f5009a09d45fc81a9056a1d8c3af8b551fc73f8c5ad42b5804e215c43782b51152213c4ac856902d10aae63c83d727dd090663c83d727de040c65a8ac504823dd4594424182062b142a980970066084c65a837d055609045aa89f515ba0c544dcd1430f850aae562863f0cca19ac4788b43166e0c542b18df915b909062a982410a6a1c341898491201e4b3403a40338fba040c65a83d71b7a3fe498c803306fa2b12120c77f19ce403c96640338fba040c1eb8cb51b7a3fe498c803306f62b72019c8030fba040c7fc919903da090418d83d7196a36f41a680d526322d8c012837911ae243463c831509ea4c9c204927319ea062405981fd00660bec84c87bc83fb09f40f684f514da31e461a81cd225a2c642f385e116522cdc2ad895920a21b0c0fe82ab109e50c45ad879313710aae43782ab101909063ee810306360f5c65a8dbd069a03547fc931916c6200c8cc8379186a32c419b83a706f60df456e8ac5062a07b422391cd04820734998d12d0bce178459493a11bda2cda120cac503da0c54223929716aa0354019869105f64cc4362824116b644b46f894c318461784255801d26f14cc656280d52662179c13987bd26f2435c00e8f410b4d4cc65aa93a126861bea120cb550d8a2d6c6f894c3184600fc166812904814c9e0f69245252d4c6619b883d236949162a985350f8623c486b8c08a2831f8c3d28bc4a13f1f8c93394a4a0fb4b543d084271811383e3cd8e0ea0c31f8c41c92cd0aa61fda731d09f01e919ce3f1867310651a9635486a48fbb1e6c3ee4b7b94da28bc5bd41318f761ef438d87190aa61e1409882568fbb1f74707c7e3178b20d4419842128b12e5687d8a148fbb383c65a8103172a2d343ee8bc51691383e63c83d721312e560818ff90fba31e41eb833710862d5440687571cc62e545ad86d30f2a1d3c87a89d0972b31e41eb81031ff22034421875f0ec2383c081867b1ff220c428c8b951ed310247654b95820628bc53688d7121a49cc67a828302c22e52731cc7907ae040c7fc880d0eae1f744218daf16a9383e3c38eca90632d0c4218b3c8fbb19ec63c81030fba2d0c59e884317091f763718957121a31e41eb831b1ff21f74421880d0eae003c3ca883109963da441a90611cc6383a7b4c31b07ae24343ca88310cf6040c204878724e62a0c27284db04fa49143e7920290631d443a6827d0f9e20c41d847dd98f20f5c4068103196a2d349678ad70dc6) (ReplayFast.packedGroup 6 0x28c00687d30fae09646d78213040a08ec3a38073065e325455442639f6e29e412f8a8101460034121825902422aa434c851307362a4413186568737048455489c925e640245428ff9130d098e0908aa904be00343e987d704b24ddc1e68f0b1bb61c0ca41425f84be0e6c12f800d0fa60964131832f18f5098e12f825904c631eea3e8aa884c73ff412180a30e8e084c44e8daf04c522763f689c518f2443a12fd403154a3ff453c800d0146096412f87f0865f210c41e8a99155a1e6c5e2425f939a32a43e987d7013e02841978fe31521028e1c194b515490036029805500ee01e403d80510146263c12f8aa50e4e0034540838919564162006c89d1552014c02a807700f201ec02880a3131e097c5528727001a084c6568d2707fa0de41c68d1714f203ec07b947727bd2ff63f5855d1ad12276029805500ee01e403d80510146263c12f8aa50e4e00341098243145639944cd88d107063f7a12fc24300a6015403b807900f60144051898f001a084ca5a908500a601ec02a807900a201dc5158fdf119232c47328c7a81472ff4552812128062aa454094b50a262ff455294b5001a084ca018a8102422aa434c8ec128062a040908aa90d321f7c54486d104b2028c04f80a104be09149bb8e6f2012176c2f18989151a29e444e90629d83233c4c5900897fb0e0c544872b001a084c5fe8fde9ca7210441e8a991552312e313877b22910036029807b00aa01e40288077048628ac0068a8118962a947298aa9199a3b0454e4fe79b0a4d4462b817c999b0e2410f87270e9233347ef4ec198962a946948ffd18962a940068a810712394c55486d10146027c76089cb17ce2ab43f1879b276e1c6c542824502be23241334ec188de4e7a729c00d1502312c5528d718712014c03d805500f2014403b8e11131e087c3938cad9fbe32ae64689cb2145312e6258c7b82422aa2625c00d0799195e029805500ee01e403d8051131e28ac04f80a102222a2409f87290cae226a1e6ca8118f62a64121805300f6015403c805100ee28ac1e68699189531ee029807b00aa01e40288077048628ac1e685130d320e1c53c8c4b1f4e2a62625cc4b254d1a66a5a80a1014a144c54c883f155a121c3cd93b7150a37540af83a112da261c34c8a791c9e18fc7298a908a27027c0508fa712f229e454680e10282226c61a88d71f862a142e18a94879b01ec03c807700aa01443ab8daf29790036006940315490e6e552839b1ba90036029807b00aa01e40288077048628ac63d80d5001a2aa4289898f001e1c9c36283cd107a121c6558d7114f132ae1c68cad19561fc26b8c0d501f62a346b88a88995b027c050838d02810f36029805500ee01e403d80510a26263c3938243001a2aa463d8a2b079a0f441ae80d51959144e0068aa918f6035404f80a10da23b0428983790fde27346548bdb028203dc53c4cad813e02841bc83930fde32b453c4ec18da220f44218aad15321f8c3cd8bdb21f61c6438491d901fa418422e918128025162006cc7b01aa027c050909907fa0d741c98a790282226c6548c35139a428c54e86d1001a2a547608a8d0aba3f9a760c0fd045e3b02851c7270fe142661bc83fd06b931ee851909918f629e41c6824306c60f444eb87571b5e003a84cd0992147372c5545099907a210c5568a9921f6450c8e092170a1d31ee1c98360879b1fac63d8dce84c7014c03d805500f2014403b898f001e1c9c6b942438146027c281824304c60f34a018aa507061fb44e58c8d1a0a1e4c13382450c6e126404f80a5098e2a22804d2a715310f367fe83cd15493ff63958a889fc7044409f4747a0121fb21e6d4030485098e5549403154a210c41e8fe28487090c1318f071539098e1318a810a062aa412c86e30e8e1f7c3f18aa5155a1c9c1c483cd18324df23a3c6d904b2426c12e93ae879b0e2441e90a084c71e4c540850315521b6403d807900ee0154028805312ba263c10f8747079a0f447fe8263048a426c3ef87e3154a2ab4393883d1d313ff646488d7150a0fac5cc474780a6015403b807900f601444ae898f0a062aa43e98bab21362f4c232824525e6098c542815f11910f36029805500ee01e403d805112ba263c3c98a810a062aa436c8ffd048a098c464895711ae2a141e68bd302b6132c3a7896b0e8e05d43f187e7152a2ab454885630caa18023a3c96b02ea1d1a131c21f0146027c13190858e522a227fec05300aa01dc03c807b00a225744c787930a062aa436c825921361f7c3f1874f154a2ab479987570e4e20f46b942438db209644e8908504860b2c7fe495d8ed62572842c25913a24094381895ca01330647ef45038db21e4c3b6874d0f76140c6228d0e9fc72ab48a08a989e7b027c0528bff098d3b564138825037a3b5479e8b79152a3cd45484f3d94ba3cd452c4ed58cba19645974a8b8da64f0245fc15f07124212458d4671a150ee61dc869a887307943598c66859f0e4c94b42b585220f3210dc39119ed07d61cf831518a60e6413d82011da905a6673877f241d057e65a83d70fba057c0b4810316c62b8496781f516b107f690c8e0482d305a43ee810318f20f5c4019199101505a63ee815f02062d8c19b91b50fba057c0b48b5907ae07d6019821318f242646d741698fba057c019821302062d8c18d8b1d062a1c940b48ac9073a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5411d80a3155a094c3cd90fb01432a543e1409f84be1fbc11d800d14fa028c122825f013e02844e189cd170232a418a8cd70986029c5428e8f212a2a0494c936114f1130e11d800d14fa0c5466b89c518f230d42438d4315523f0c40580d507a2475494c8a8101c229e211dca990476097c2618aa916da2a640068a7d062a4c8c11d839b1522003453e80a3048a097c3be850f0f8a142c386822b046e1fbc26b94431502270c31f87170fce0c645c08e7c8987003453e82c78ef6407c72694888477003453e88431552132418a877b1f265222051c00d14fa2a24051823b151a0cbc54e82c71532210c55484c9062a1deca4342c784762a342618487155a2a241978a9d058e097c1d18a85001a29f418a8d4318522aa45408aa714f207b41ce880f25325204922947e8987028c544823b151a0cbc54e8841107a2a646a18aa88477028c0068a7d0476029454c84c3155a394c289c31519ad130e11d82c70f36456211dca8900a6015403b807900f601444c7872501460b1c12f80a51532320c554883d155a121c1d18a850642130c1758a910bb208ea261c6c3198d08ee16380a3014a2a6441e8aad1cc62a2412f866d0b9a126479e41418aaa407a052c84319062aa2051c23b0b7e0fdc54880a31532050453c85e1058e003453e85750d3e27140528a9d0da2144c91d8aa91502235c2338a84814b1a7c4e58d0504762a440518a99028229e42f0800d14fa047424c85750b7e0fdc54482c7013e029439284c308de32ac38d88bd18562aa2655c6dd1a7d22f65448725138a32c40068a7d028229e41ce807b00f201dc02a805100a61e4c5158d651cc91a7e544825f00f601e403b805500a2014c34f898f0e4a1fb234fc23b1522028c54c814114f217840068a7d023a12a42df839d058e1b4440783151ac6174e9a985c88b7f050453c80a315322a24163825f001a29f4546832f0fde2a744e191590da2309445e414195120b1c12f800d14fa027c05080a502822a342df87ee82832a2411d8a9101462a64163825f013e028405283f70bb232ac4e589c3139a34146128ca9028204fc06a810718d2174c34f85d1155a1264254866f081e13040098a8508de0c142d34cab84be003453e8d7f0fea2a043928091218a2a722dfc32f1396273454e8d05195216fc0a0849901c213048b38a808d3f31a42e8869f15592a562a9801292471894847469f8c7e20a211dc23b0b520b1c00ac7d5002908ee54485a901462a64163825f013e01ec03c807700aa014405280531246263c392823b0fde272c4e68d0519524244263869f08de126453c85e728aa1c7c36d8d3e9247028c54c82c704be003453e87ef138627346128ca90d3e29e43689159117b331c3c58aad104e1bbe204880e8a27179c49140a387362a44163825f001a29f43f784d71396270c4e6863f1a0a309465480a3153a144c25486d122b2129c84d8cc70f162ab45be8645150a2a548888fe68a27135c31f825f0fde272c68289cd1952028c54e82c70b7d028e5488a89058e097c04f80a1014a1c9419784c7151a126442c83f70bba028c2eb439b8736135a1d1c3a31d121e8467c42c780f601e403b805500a2014c3f18aad058e210441e8a991552350c641898f079b2a341978a88858f0b1c5428a890a26270c1e646578d3e29e2289c7e3155a1f9c54886ef13d232fc54c840f1402097c414800d14fa027c0528b811ea63e8408a85af079a27144e58d05098e1c9454e94231a862a0445e8aa8858f0b1c204841f155a144c20d841d00261f9c54886ef13d2280454a8d2719562aa432b8a989957450c9c04c7b820e365a377cca507991ace1f687d301fe49ac409465790861acc26b42c7858e32a44e686ef04be1fbc289c841107a2a6482f8aa8858f144c1638a790d3e195a163c9cd079a1bbc0068a7d073a20f41638aa88e8f05c403a45138a261bbe3f18aac8d3f097c04f80a11fc5144e4c580a1014a144c54c88410d3e1ace1cd86578fce2a42289c93d04be01ec03c807700aa01440298513155220f43f789c518f232d432b83d107ce2024540875706320d1c10993bb131e1bbc37990908d331f442f3913101f244e232bc7d30792195c12f800d14fa027c0508315101e110453c8391027e0504540851b02220384548905d1519195e3e9800d14fa49ac18a84450d661f12289c7d307da0fd4935881489af097c26b44c99086423455443cd84be1fba1cdc6410c96121a197c25f013e0294240872509921fc2131c7250fe1097e12f837f1501097e12f8a99001a29f41c28a7915124b8c5548263065e1c9407b83fb22f22a72131c84304c50cbe0068a7d0e4a2a7467390c484c7028405287eb139a262c350425f86f2003453e837f070a2a0453c81ed062a203c167840907a244541fe83e70aaa2aa411f8aad107a090c35e863f03a24dec9148428848714546e29120847f1554a40842328b2004c35e851524c9015e18a89c5138631e461288270812015ca54844103ca0f443d4880919ae003a056c0ad045203d211dca8d15121c943f584812779028e083938a801b097c540800d00a601ec02a807900a201dc1218a2b04b2098c55280a3131e33345548d71040a08fa051c263154a3ff412f8a8104c62a94051800d0fa6096411d877b15520cbc45f8747150a084c97991b71a5108ee12f8263154a) (ReplayFast.packedGroup 6 0x291411a80750caf077c3854033873603046d7821315260cbc538810314da445484a87bb149229343cd803323f627143f78d7f0cad19fe1cd814101821b44382848f1b5e084c5498a51065e29c40818a6d142a43ec0f28a750cfe01d43b980f501e61c2c8989115212a29045248a4d1afe00cc4e24773842608ac1188a450d3e2922385c0f302d6069a34fc32f14e2040c5368039006a1cac1c482651832425a33fc1e501821b44081831305924d5411a84491e9241b41d2439b865e29c40818a6d107a210c53a8b9514c105060608daf02820e6c164900e8caf195c520439b818236bc1098a930da20cbc538810314da050450a900f21f60794189935514ea11249268a49107a0de461b8a4c8283030436887050b2a166c6d78213152629441978a71020629b401c8a612646210c18a8313148a013c03a88cd0282067c72e8a40872b4c8c40c83131d2d0cbe64180c08283040c5368039006a1cac6718e0a818303040818a6d028229041978dde818329540818a6d028229041cd8a45018229d441e884114e229845288385099229943928bff0729132618a945c82830e6c52280c114ea040c536832f0cfe20f44208a7114c20c5494c8c450f020502197ca55139634144e18a51072a29945c0832e872b040c536803500760e52197c037018229d401c8e43149a0e6c52284c91d1e0cba33fc39b148a040c5368a510fde1fac3928a650caf1b440818a6d06fe29242d9c237288913261cd8a45018229d40818a6d007200dc721837f149a3a3c524439b8736040c536872b14a10e6e0818a6d07060e6a243c8411a1231b21cdc10314da1fc401a80391396323413289cd1952270c5c080c114ea00dc721885d06e6292418b8213149a0f9c01a803706c642bc1cd40c194aa040c5368039006a00dc33d8a5d0aba121c52284c914920e0c528872b1bee31944e289c3042630d463c8b810b0e16241b9846f0902035418b832114ca2934368870b01820d8c3ab8c4914e113262438a45020629b41c48875090e29140818a6d071224144e78df714a1121e52884c9090e29643f1810314da1e6c3928a6524ce06b441944c9820629b42648a4906fe0da43f844c994aa19ec52e855d0fc6040c536803500762944264858712ca3414262872514ca1b4411b879b00a245aa243ca55020629b42d4885b12da30d4243837f070629245228a511bda132623784811cae2992243c5a910b625d44828039006e3da41ba43958e4a1dca12fc037007616e44ff864b0cad040e2648a59006e00ec0908a71090e29d433d8ee314ba158c12f85b312da0e549db8a4902062932243c4c914b2121c4bc8a610c963ea452084c914b200e401d94031dbe2922243c4871f6e290232bcfd114e9121ea5a84c914b22954243855b006a00dc070813d1132214c82b45bf81c22892264c7df2806292418c87f909920de401c8035006e176c2f18a55148234ac07084868993121c3ef8c75099229742e18a4d205e290452a80e1063600e401a803706fa34aa264d02f14821f7c63a8a55006a00dc26489691142500c52480e106fa04f2264d0d1090f500c5244469a1d206b21e6c67f24850e8e1c88237062a09ec85883fb17b61b548b680ed00990e6e06a813d14810da64e18b8110e90cbe43a8a4884f3003441f8807101617e42fd82b709f2062c7f6425f8caa19049a4842514c108ee1c18a44814700344298d89022a309497e88290e3a0da4834409f9e862bb203dc299052205dc0b684df00e901e67f88115215101de0908b4280ab4d0429887c280a709e413d825121010146384845d17b100360068a7d00a236fc552405180f601e403b805500a2014c04f898f01461c9454440a58fc60e8a051c23b00a6015403b807900f6014404f898f01462a6405283cc8147097c55680a3065e0bdca2c8b70865f097c7658aac84bf08ec1978a850146091412f8bfb014d0cbe029805500ee01e403d8051013e263c9db8aad107a2aa45448c83065e2a3211dc0a3001a29f4122825f0fda08ec243825104a60c544e289c3170211a461284c908120dbc1ba88290632041c31f8a8107ce16fc548839b02222a641678a788b7f510c3f394210bad13260068a7d04be1fb411d8315138a270c5c0846909922aa41f687790889132612f805300aa01dc03c807b00a2027c4c787ed047628ac94289c4898711143e181e51529121e12f87ed138a270c5c0823b08d24edc556446980a6015403b807900f6014404f898f14561b1463c80a3048a097c5428321014e0dcc4ac8aad090e041c2ae8563151a2a446348c83153211a4554423b84be1fb44e68ca913862e0411d80a3048a097c2618a85014e3cb47b48aac8987003453e831524ea2eac3c986d90146094412989b7212a01d42618a9907362a444be913f25e605c420e81df1d064372261c1eb0f86493454a423b8f26003453e80a3048a097c3f187e7155a2a44053839b150a2a6418a9227212a4a6432b409f801a29f4261823b013e2a340068a7d062a335c6258aa90146091412f8e5309921d5c67381eb0fde275c4e183d11702016c2228a810812461226bc9c5138631e461288091ade2f2a264c00d14fa0c54051824504be43d429a87c50f162fe41068a850642103c70c409f8476003453e8583013e0c5466b84c9107a2aa43bd8c45102d13260068a7d0987)) (q (ReplayFast.packedGroup 6 0x83e1f892b682933ab40bd841d02923564934861b247a0b0415d932282972d6c1bf8af08293083c20e94c7029200740bd8571038a0bd44f78e4109ba16942ce8d5d212a48f403782bb1b56052c21f42f5838a10740bd90930c3648f415d924c84ef1d6c02e420f883a05240bd857109d227bc8059093052248f20a4c17b029249a4979841d219105260a492f30ae207440e78605171627ba0a4d2f302f6025c2b88d8503a20f3c7ca820f179a15c497980971b0a074430289ef09da01c40bd83cf1f2a080c104827d109a19e40a4878b095618da0a4c1d1298e19ec75687450ae205ec8ba859d0b4a03544f784cb07a218fc04680630296052413b82f48e8b03fc8cc42f599f21d142b68fc905ea2bda3a2cb6316b63fec3a288248c872d846e78b5485eb2d8c5ac8ae1043e190a046c17b012e15c420e82f525e6023486483cf0f9e424c93489ef039e2e2c2768f950a12080c3834b8b82f60f2486484e124423db403a42f59ac61dac5c582f50522424a6b1c48f0daa05ec98b92691abb007404a857121260a744f790f109ba4252046c08d0f5a3e526adc57d02fa183a69fce811051349e29588e09a271d843af88d69a132d3459b918b0c8219ec5a14cf99e664ba456e4ce3a58e1742666c231215d332699088d68d67107c359428f851e01d2060c83f13120302663c83f0ac636944ac88e3082e25b44c389e71c9e0302656cd8b0e9d324e427887a98eb21444544c6595d2158c5754c49961e2c440188ab6955325ec4ed89e90bf617e46d98aa89857273c46b4c2990ee235a5bdd0791431028e56f883f15ad00ce01980a2801b00345bd4c19801a3fb25ffc00d1ebd2fce019800d1f7d0026019800d0011043e019800d021d0086019800d004121e6019800d10f12f76019800d206d2f4600680331d6111e6006803308f12e4e006803328ad2e26019800d171126ee01989ba971b00cc00692b096f300cc79249ad801a26b2557c00d006644f2017c00d006600ba22dc033001a116a16dc033001a0b6a556c033001a374224fc033001a127a554c00d27f10176006805c954b003401993ac953b00cc00693969537003401992c4953300cc6e34769801a1da2194c03306512a4600690fe951b00cc5f94661801a00cc330454f801a00cc2a74a89801a00cc6e04a85801a00cc6ae4a81801a00cc8bd4a7d806600347c44a7b80663d8a435c033001a21aa53cc00d215929d6019800d1b4d0ea601983a894e300cc8184a6d80660034557447b8066003423d4a69801a29ea532c00d216929860198fdc94bb00cc79d4a59801a00cc751425b8066096a52ac00d00664012528c033001a3e92208c033001a1042526c033001a2f72524c033153529160198ffe948300cc0068f5690ab00cc42a400b8066002a428c03310a1212e019884a944b00340198fb0928b00cc0068944909f00cc42749cf80662e3248ec033001a2de243dc033001a21ea43bc00d006621da440c033001a2202438c033001a21c2043c033001a021a42bc00d10ad21ce006887280c30034030486f801a21ba472c00d1725235e0068d86917b00cc5e8486d801a00cc4364899806600346ad487588920bb4214485b87ce3daa2b6d2c30ada2b6240bc55d1cb51fe60078e7e8ee739945ab8b2b2502501c37c469fa01e3e3c79b467fa01e41722cbc5630caa37e229fc3f3219a4f7a295c321160d13163aa8539288d112e36d86dd1d050e6e1cd8b7d16010e6e7398b7d15fd0506a338140865f078408f815284cf106c1e5423b801a00cc486832116fa36cc2078fa114a628442958f57010e02f405c88d912b23a941db82a91fed04b610380ed0daa08f200cc67b07260f9c1958c6f083e04b475d81e1003600640a0c0ed06bd04b61f390b282071f2c3258597199d0306019871d1d42332203ec00d192601f203fc3b1076e062c0d9407d9e2642b201cc841025900de3ab84cb0ea100d650c8367140100ce0818a6d01822944019814114920244522872b006a1fc40818a6d006603040a08a49012208ea01ac10314da00cc060814114920244522838313862e044e58c8d138a31e40818a6d14a200cc060814114920244522872b0eae0cbc538807f007200d403e803704ca099c156830311ca24741ba8373064210641b4c83d100d05060a08369020629b40a0832f14e221d447e815f149a4edc7118a748283040c1bf8a6c8273079c21f4033873600ca01dc563294500ce5288033028229840818a6d14ca1c940608035006e00ec33f8a590fd6272c4e189cd1a0a214c65484c7098a16dc2dc854508de158c31f8a5d0c2614fc22586bd01aa29040ea81388cff2944019814114c203043f3856f0bb219fc0f2866f0d76248c2e88859201e18a408f81cd094e0c4c22284951d06445403185a2844b15bc33582248cff29440198141142a298232bc56f21f619b411292d5002505060a08a6484bf003c4034141820629b41978a71108625dc39280350076272c68284c70a8a32344e28c7902820cbc538810314da210c3c98dd314d105060818a6d007200d43df82ff062a29141c182668067294401a803b0da21c14237867f14c200cc8a187bb0a8a3e5c2608d03126a2964429825e8067294433f814101821b44382848f1b5e2a4c04b8f970066344c53a87730d3e292432b942e8d3f084c06087730d3e) (ReplayFast.packedGroup 6 0x247c5d247fb82ee0f222bdce7b165501de7db807716ae2c6c2bd8b2b1b7e2b7c563936b28062bd22bdc07716ae36fc56f857b0e522c6a34ec86b11ad0eb602c83ac8af71f7c6038af500ee2d5c10f83191f522b1c1c08a330fbe38cc58d8b39008e04445cf9007048a092406e909b16ba4a042bd899b0f9a1be43908a990d3915ee5638b3902220c6419b83811142234462a8905027e09a41a38b8323c9081670b8fa0811b01844aa4077840a2ce458d87df0da236fc56f8077123e301c7d38b2b15ea4ddc6008ac70632276203bcdbf15be1b44410808d00ee081459c87df169e301c7d58fa915ea4ddc6008ac7048a35ba046c6d10af61f7c4bc8f85158e081459c882123222d946278c071baa2bd49bb83790222091476f885d093238547cf93ff13d21e2c04691f3105915ee1028b3916361f7c59585c30da215ec6278c071f4e2b7c3fd8af526ee2b1c1bc8d9313b30914088935c8af73eac102cdbf0da2500c7b8857b1cde3fd42ed8bd914ee08149e548cf85e24eba410cc4d1d963b8c96c843111e10cb61968d4c84831df498e40a38482028c410881b21ce3cba410c8cf26910906a01863f0482313479742418fbe313c33d93490ae2027c0c08821014609044ec82c512a6461c9548729250e2ec44ee825e92a748ac3ef86d128a5060631f89532692060431f89531e5e028c5c74335a80636fc00241818302206c79785710db21f7ca018c4f17560cd46c284aa8303206c79787df0c7e06042e14c3f890230fc7de4c1b91a624725e0c0db01c630aa545c77115152766051800484832b5c1208ad291972154a07482196962cd4120c64b0c824d2433d812e830305242b890eb1fae1ea43b88291252a06043a8936713f24cda10ad0e31e5d028e46587df189e232c4ec9349107e2c4c7d58803119627649a480a30fbe301c8cf837b06323cbc41f8b310cbe197451188210ae23e1455f804702221c5447e8901120632d41208c8d1952252c77982c5027e04f485281492456077406b91431156273c43b8249042a0b4413282570e5245648c349d99196233e31f8f6f0c7e108421191830025232e401863f16e2466202ac31500aa1c623eec42327711e561c98c1a8d3b11fc46b439b8fd6309c1cd42ab81aa0aaa0e3c389043e310c85041bf837e071c0ab45bf964204bc5a18b1109022b5439385bf138a30d48b945bf825e1fac5a1412fa8062bac0908b4500ee1f7c0978abd0b7e2cbc34e8b4113b21e5416288350fba102498d469da8062bac6df8ad5025e2af41c3869d167e087c0908b4500ee232c943899b18aa2fa49db82c48b7f330c03b412f9ee201dc6e68425178101de0978eb1164201dc59e8dbf15aa1a7459f88cf1f4e23d45888abd17620e1c2df4eb180ee25e459e4e1b8f82154c2aa9225002534d60398313052234d48d548cf9b7e2b5434e8b3f043e25e45888b211f4e2af41c393690d45232e6df8ad50d3a2cfc3948b1080ef01dc097d40315d501de3ef8b9d16422c446df8ad51f0a2af4023869d167e1ca49a4821f070e04bc03b88cb04ca091484d4077a6922e74590812f0e5a1f7c7c28abd1b7e2b541c3869d167e087c58880470e521fa403b8b45107e1a3c50f89db13d242e477d8de311ca239c4d59055119e24f47198b2f1e5e270480c871d0f21378e41f8a08825f1f7c7c28abd1b7e2b541c3869d167e087c58880470e521fa403b8b45107e287c5a0929f250e26444cd8995025e3094468887904963bdc13488250c9e2a325cec7e900ee2e74597868f1e5e160c7548b4526921a7459f940315d637fc4dd8e8d1bd92e762c18dbf0d3a3dc4a018b9c87331f7c1cc4d2b93a2378a52fc9cf1a251eb63d693b08d3b1a745b886d10fbe36dc2c9d1511cde1b443ef8c4f2652510475886cf04ae376c7858593231d1eb66db8a308d3b1f7c62787e91baa1a74a018379074234aca26807716891a765a187df189e3754a018379074234ac00282c500ee1f7c6279349280637541bc83a11a562af457586d10d3a38cc5978f2f28124ddc1228edf10ba126470a8f9f13d2386a34ecb450fbe313ca018dd506f20e846958aeb06322af43688a1f1642297c7c690350af63fd41ef83dd0f5a29dc5ec8b4103e2084c34e86a314ba23cc46b89db068534ae5758319157a1b4456a87df123e30bc5888a5f28124ddc02382451a553ac63ef86d126ee1c7c756c1ad1a813a8e9f092f29d2f0cac77a4e89813202543424e7d8fc6449c342853d22d539763f191830f0e20da72bc1bf030526369d88a31083e1e1c29c853d1319394e0f1811b02a1393636893f50e0d39062fd895712d9388e09e8e0b827e21dc700c18d22990e563bd8a93188a312c1ca4dd185060a045e84931926221ea6e7c1d11c01371e91a8f7e875b21dc1d64d57865a355a6e2d00f0b490e5e1cb915e9b83023c2d04da78db236924adc0fb12b644bc07a4da58f4e1d526c3c099012a3c7a6c2c0990fb6376c87b4d71a83a2cfa6b7c11119be393a6b4c28514f935963ec80ac9ac703ec1cb8237080535663e88d5901e93576369874c9ab30944a2a42c380de4ecc1618bda979b22344374b8b969e2ce451e879b093245aa5b4c0fd238127be3ea8b6901e921360838fa08e8b03e40d34605839e352a276c6bb0382404a17acb390bb22d3a15dc6d50dae03b210dc2290435))) (q (q (ReplayFast.packedGroup 6 0x110402d90f50386450a45ac6c505d502ee4e2895718f2201c45a80ba931b1f8c3cd86d100a92626a338a4292131f8c8ac489988de36323d6c6d90fc61eb2085c31f0216035c80345db8fbe426c4678bab0db239bc2ed8a2917a50aae155834e908b03542d347ab9312276c4f48ea10d2e201c4058a4509fa29e2226cb611bbe2b1a216c6d9246d093663c89571ce100ae015898d16b500de3e6894911c6244c4a689db076217e4406827d006d00ae015867b1686107c583852b0f0e1464211842108122d345178a83166e34242b1842d049a320c5b087ab12f626845128f39113217e42fd83d707b22014226874109a6133c0b1895915e629f446b890910ee23f44b681f11df2393c1bc838f04b239743f189bf28551eae33d8b430ac6107c29588e2889b0f6c1ec894910ae25345c1424d8cf62d0c59b85631a12107c583852b0f0e14642048b4d145e2ca44ac87cd1292238c4d4930712da2534512844d0b6a19345c18f39113204543d58889111e21dc4e78857049a0acc44147ab966e19ec5a185631a12107c2958b0712b225b42da81151292253479c8c4127c6102451788e3144a2f0c40d87ab01ca27c41eb88448f572d0c59b85631a1228bc4ac894911c62f0c4b68c41129a28942da93e317063ce408a885707a60392015c02b085b1b0c72e87e31b6d00ae21683d10cf62d0c20f8787198a2d6c65787ab166e158c0158b6119961d5c4068d2713a9332e3e089f91b8d00ae62283ff0056136c7bf4cc58f0e2a0c33d8b43166e158c684841f0a562c1c1e88b43081228bc29fc8e3144900f61f9832b27be14fc8ec8199040600f2629cad50cf62b825f8cbf1075109c62a985552542445402d81c303d61a441384c4d8eae1db43bd8b41167e1c94362910d0fe131261c68f4a98872af457f8385243a103c1908c01923200825fcc23726650aee15d916c97d732d45eac9c521452f1618687b529492e963e98bc4973f0c4c9264b9d8632429a5c7c0f705762f6a5c1c4cf0bf123ee1ce88fa96e727344c589c3184a506242fd32b1d291c1e18a92988bd7270c5c08c25138a029c124823a87330c549bf90f482671d7c387406597d63bb2021c7070266010c1cc8ee680872e7402180650ab6500c5744065808604cc73785eb173a0194383800f10be500c5728aef15e22b2c3948b7290bf160c2e182c5084a4d248e494031bd62b2c5598d931802103c88440438632160c099842500ca1c1c0078b9d1cde17ac19b8b9f0086276c40683d7058a170c09793490b060cdc4f5800f10be19545c78b83260e44ac2578c48973f04cc2f587070d1e160c3e58ea917aa160c3e3855b20d62c3c69c8cd91575010e4b1858313d6010c6bd8ac0973b30bc0994b8f8d8a2b0c56d930d162d2e0e2ae8319220e39b45674a2b95e2038456147078266500c41040658fbe301c032876b0b061b4c38287070a0a36fc8104a29a1ca4ed2032c6d9145204cc2c187df10061e4c84d92270e32233c0328f5d17a501963c986d90b860192514c3991dce04ca335c6dd0db603b49d545df93f628022dec0b106e110f644089b10f210c1e00985530cd6496a021c99512c623cc2de891f043e010c07083870b1a366c1a7941714520f745564043843e16f42c18ab700861ca4713858d17ca28743b287630d922f02098c4810e523b1a032c7df1cde177c5158dd50e321c6c09890d3087a00742328257012a500403283070d5e183221ec5df234e12ac8998ccb270210dc21e908b0d7928ae36c879321362eac51f88db1b3a2f4a4ecc6d10fbe2e92410c6d1185e208242fc0311581214610f936c8e130394428888e8b7b00a4012858c875735c459941339f6e160c2de83ab026516f6661813284db1f7c368826c875717bc67043358e52217a0ebcae501c22ada099c5830266075c5ce85c3058a4d2441f833483af1c244f6898b13d2258c4f3855d0b7a04cc2c3934918f21c3c322855d12ae17e427c883f10160adc2fd818b0eae1b8c014846f11ae09e43868705114625cc10386d511c602bc1d5816703ae0022384c1330b7a1c242ae89d90eae39547bb49d9a692191441f871d104a20a42ae8807286e275429289250bf606d448e8c9d1b6616244d2c0b30312059a384d3490c8a157441f895f12c624944ed870f0e12202a417c9d107951c2615b85fb03161d5c2fc84f9099620a4412871d036a1e2c39885251aba28aa2dec13326921c2409786450aba20fca01882f13b6275461289250bf2132c2de800f1dee50ec38e8a750a4a1ce443d88e319da2de22dec7df0db236fc3c98bab21361d343b789332802095c5eb85bc905f20fc3ef870f04be1d5c6df879321361eeca4189f904ae08243a84709a806160c0999349107e2692266cc9d12390cc6070800883eb309449284cc83671b6486c87190e3e0cc4104878b0f4e2fe4a0f8f6a82673edc099940315d904ce0268583157e2c4c099934903ea04bc2e182c507ae20bc44d88fd066e160c09785c325560b14070837d0c3a24647d0840f1e5a23bc122890b18a63a9456b8d1f030e06cc0ee8c9d115907d655f80e10b061f7c2ae8fc303ea257c4b48c4f18aa0c649b688e104261b0c38491b717b104ce2c1813319c107d60268abf16261f7c0fa8cfe930719146628db292ab048403b491f93062b3a468c3711b6a04f2410c7df189e) (ReplayFast.packedGroup 6 0x47ba61dc05715d610d45a280a1167e217c5fb89c502be2bfc4e58c8d0e8e0aec61d8cf10f820a5c14885530aaa386c0098075062a05b41e488cf0fa6426a3e0ccf11d722cfc3e082ff062a2b5410f82610db209143a6807b07921f4c97984650e4530ee02b8aeb014210d45a2885f17ee271463c812f16861d1c0af8aff18762d1c41e910e987720e471794a490bf04bc61d8b428e8f10d45a2805715d604bc5a187470aaa2c4484a8aff02be27145fb872510be2cfa5fbc2bb025e1fc45a1485f80ae2bac21a8b450e8e155484a8aff02be271458880a1025e2d0c3958ad5101e2af46bf883d213e2d1a3a3c3d1086a2d1415d80a1025e2d0c02b8aeb0f761d5c3a38b3f19ce0fac57f8ef1107a2d1c5e287c28e8f1d1c56a83150f851d1e21a8b45057604bc5a1805715d61c9c10f89fd1b6110d621a8d43167d10d605084350e8e217c74886ad0f72111242fc747014204bc5a1805715d6217c40c87570eda33545a081eb0d8a110c2228379062a2b5454ad0a30e4e087c6b54747988a15543c087ba89b7087c5fb4435886a311431585550f021af421d87c0886b10d47488cd50f723b6221ac85f10324b3466a407b852e0a4403d801309b63cfc3a340a1825e2d0c02b8aeb06fe015c575812f168602845a38a95168a20f421a85530d62309e80d8afe886b10d43e14a9599062c840978b431622313474846b1883644ea050c4350846108405045cf8aa61f0a21ac2ed086a173c2118a948b9f10d45a382ed00ae2bac0978b43062a154c3dc8ad500262c44748841d0e562d1457f883d117d10d621a82ed28b20744949868d0c7e0c5420491cd168e04bc5a1905f168a20f44148c271ae110d618a8ad5086a10c40978b4300ae2bac35f86bd0d622d142e78b47107a3d944e28c79100e1d5c3dd45cf825e2d0c20f8aff02be23f44e28e17214609144848b3e80af04bc5a18d6300ae20f42e74e178812107c7968afe9887154c2aa8013222a4b54210830d2421015e02b85cf9c1e2d1a2dfc12f16860aec1b6c7ed05fb271463c825e80af358c15d812f1686305c17e878b104e2df42048aff07ce0dd41b6812f1686358c15d80571ae50dd618a839108810db60978375168504360b883c880af0bf43c58b7d15fe0f9c0978b431ac6209c20482bb17ce015c56a9143021a079455e83930885015e1c88056821b04bc5a18d6305762f9c4e58d05191a270c17e878b104e1054412810d0d1e2c44023904f0cc2385c1588a8c85fb358c15d812f16861a3c17e8be7138a272c4e189cd18f23414654836d0b7e0b3c55e8c430f861514588804d04e22b5402384c7093235cc3ab8e1b24b2075435a86ad027e041c2e7940896d70abc54345bf87a2445440485551c690db60978b431ac60aec17e8be71386272c646868f05fe0c4c18a830d15aa2c445b5836d165e385c55e83930b6616fc59f93130f76095c3be91590fa6175270bc12f168604ac54381111886084c894832b07ce48525b5c315009e0c34189812f1686358c15d82fd17ce270c34785530aaa004c88a807503ca2dac621816d24b90db618692930b522c4418a8ad505fe04bc5a18d6305760bf45f389cd1952272c646810d0d1e287c92d8abd150e011c6248245049600841b687e7027e44a48ac818d167e077410e88ad1ae6377e3b188e485fb04bc17e8b42821b358c0978b43082e2f2c3c5810d05fb0bf418a83759ade2b5217ec12f16861f0c287911516220b3c395804d04e22b52086c12f1686358c20b882903762f2c3c58e9f165e06a415d8be713862e047d0837515fe09146ef810d0026106c14b82fc9bbf04bc5a182bb17ce271463c8bcb0f161f9c6e6d15904bd04366b18417105218fc74f8b2f0aa6496c55e82bb021934ce0f5896a821b1b6474f810d165e0dd43f38d329b8f03548944dc1a78a07726b1c3e51689310e57f8b81184a04bc5a18c430642294a1cbc12f16860aec3f78ca5143e1eac59e42bb85760e5a644c0f5191232ba2d9c1ed0bce248c714911500b6013a15dc2bb1b3a0de40978b43107a2d1c1c28383157a2b540f6880f062a016c11f9114872f0aec6ce8379025e2d0c1c28383157a2b540f68b11101e0c5402d83a3222a2cfc2aa823f0e4a2d1c56a8315057636741bc812f16861fac3e180578f16015a15dc12f16860aec1c18ad4857704bc6ce837916860e5c59f8237070a2af415d85b2872f04bc5a1839718771c945884397825e20c41cb8b2116861fac4e28c79186a32c46ce837910160f4474685870b1e035498a8c3a872f04bc4188d9d06f22d0c5888385157a358c90f80fb167e25dc4e28c79100e1d5c007880b07a246bc1cb92db0fae1f64a33945b1fde169426f91fc9b6b27e43e04d9d95d63616097837f168535c60978b4315aa1fac6b7c72b162101a6034887a9abb0ebc191836e9a9b06445484d39825e1fbc5a14d27967e19ec5ac4d1f822e0dc40de907699ff20f43f789c3192e39646144a65907a0c643f789c31702309452989c5196a31e44ac8c911df60dc49928abb1cb2245c5329076924325b461a8d7a88331064438892099db0e74075814e998b09441158cc5086209d2066c7ef019933864ed89d51c2a309466cc8291765332e8a1915897f30e445fc4cc5845638aa657c0f51b812f4e0778e52950732945b980c0948b467403a49f1862a)) (q (ReplayFast.packedGroup 6 0x8465a382110fca2ee4724938e85a304bc5a1863f1f162d1c10881ac853f4fc45a2425584aa04bc5a18b11009a1cac3928ad5167e0e4418a886084ab04bc5a18b110e561c9456a8b3f074645e411b8b8e807b03fc641803c8423025400b8b470fca108414f41ef83de2d1410882d1138a31e43968b9704aa1f9c3cf8dcc85a7217c59f42d1972e20aa0f7c21103de0bec176801701324d020f7c211061a005c1fe809503dd0a7e5e282ef1069084600b8b3d025e2d0c1088841168e1f947564211962209542548f4705a2084456a83912059084636e84a728ce04bc5a1825509321cb41c1872b0fea27144e58c791a0a08441c98abd1b1a11bc14f8b4504be0ab61188d28853f0a7c5258b3e853f12046418b20842304bc5a1872d04222cfc15686c507fa0d74109822d22323434590875722890846118821106ba33dc14f42d1894e2c44396812f16860b4456a8383025e2d0c24c84a70e561fd44e58c8d1a0a0b4c5a289c518f2510c3f3916f04bd0b4e0978b430e563a0ca21946707fa0b4c1c98abd1b1a0b646e58e11011e2cfc178c48116410b66a33821306b22a1c06982ff0392491a169c3fd1d06510ca3387e7002e04bc5a18d1706ba023c0768213239e2af454381d1038a4132168d4670722024c59f82ad0d8a0b4a156c12f16862d1415d87ef138a2cfc392911c84ab12640978b430fce12a425387170e26519c588825506ae0b441568ad5072209448148b3f0e4a1b144bb89c505a644745a242d3a8ce04bc5a183fd1a2e0d74047821322322c82156cb11048a096412b804f05590b4600b8b3d025e2d0c4208b4722aa3502156c12f16861cac1c181a9002e2cf43fa89c51396270c4cf8c8d1a0a2e041688abd1892011c15682ff098e0b6476b82d30a8a1f2471a874085a304bc5a1872b07061fd44e58d05138a32c41c981e1023e42c40ab8b3f0bba2c840988e791dd1095600b8b3d025e2d0c58894670fce091404a82d104a60bc412a82f7172e477456a804f07061cac3fa89cb138632346828b811d2e2bfc1908f2d06e6103408382ad157a0e4c076814f01a6079c72b42ad8e5623346248047055a131c2a48a8c978b0ff40f7c1ef19c92e960978b4305761fb25cbc017167a04bc5a18841168e1f948744b9187fa343a525c2311c2121a65a08017167a04bc5a1886b10822092056ca4b015a18fc5b840ad825e2d0c00b8c83168a20c415d87ef1386214c10483f70ab22d040f88b3d143e16d40568aeb0fde270c42985b5194a3a844e6898b138a19346ee8115063250c442588ad10d102b6104812f168615bc3ec85591682502405680fb0726487c56a912f15fe2a26a518b3e949704bc5a180170ade320c5a2883105761fbc4e18853184a271463c8ca504120fdc3e885590faa2d0459e8a1f168e40cc767911b1d4216d42d8878b10da21ac24c8aeb1a261c8c404940904020f443ca482b857634e2104c82b146220ac3d287e30dc2007410493b110571b84396801d002e2cf40978b43168e2104544840910562d1415d87ef138630944148f2f20661f9c233882f15fd20ae5448409025e2d0c00b8b3d168e2104370801d17221fbc4e18c25174a20ac59787e708ce2bfc3c98a4a905704bc5a18017167a1b845a38a8908122e4442087ef1386309465f864b15fe20ac14c878b172d2e964208ccf07ed2e460978ba516852a265a3812f16862e445a28a89174b0e141c1837f157a2b5457583fd04521e52544cb47025e005c5448aff16862cf442087930fde270c525c12f1686005c59e88410dc230945c08cbf014e2cbc1fb82450fce3b6c52587da97231cb44178aff15131e4c753482f8642103c15d812f1686005c59e88411f161fbc32889c3184a2e043a3ca531509082626281d1041243cc14a46bf90ca36ba353c6c5167d18b639584fd09fe07f2050c12f16862d1464c8be680af4a349014017802e015c2df80a1168916fe3d987b50f023354622862d03d6111435e84db85f607442a080128143005c02b87b5025e2d0c050883d168e1e8c3d09459002641f486b8c0281430aec02b8757025e39fc5a140579622015c575812f16860dfc00b8793168202842df8b45025e2d0c59f872500ae2bac353881922920f441f6855515fe407c26d8ad48d4f04bc5a18725143e189c74a8b21054612043f889c5196230d4a468dbb151119ce5c891488b7f04bc5a18b3f0e4a005c7078b47107a1e4c2df40a1802e04bc5a1805715d602843958ad5062a1e6c26491430f8a2d1c5a2820d107a0aec61340a18142350c5a240a181422d0400b878b025e2d0c02b8aeb0d1e287c15d879b142a2d1c0d481e5107a3f245f3863f138a270c4e68c7902be30945c08ca9208a2bfc10686bd0d7e1f1418a83131ae6202c56a900f0ebe0f7c59088e5115a07748318abd0bc23b5421ac31914a502863c980178d4e02843a3801707322b5421a8b4500ae2bac0978b43142a1eec3de86730aaa0c4c5a38b1100ea20f439588bf15fe05b44178dae8d4f02843a3801707322b540978b431ade04bc5a18435168a02843a3801719ce07ac2228bc5168e20f43ab82bb1ae5005e3a38435168a028402b8aeb025e2d0c59f885f16222fdc4e28cb102be2bfc61d8b41001e1b143a485bf1aee2b5441e8b21062a2d1c7318445174a20e4a528ba725661ab435586a7002e) (ReplayFast.packedGroup 6 0x25c31f8b3d143e206c6f1868321723bec41288d70fce1e2c434831524ea25f484a82f6814318fc00b81ad168e1a2428c81f9167e217c097801700aa2d1441882bb168600f45758b3d143e2e940508fc9138a270c1728c79184a42e46f18efb11ca3bdc48e41f9802e06b43448541053e12a43f3916a835b0a7c3f3812f002e01545a28831168600f457581ad0f620bc49338ad516221cac45f81f885e304bc00b8055168a20c401e8aeb167e07e40af89c510be2e9214fc12f002e01545a2883105762d0c01e8aeb0d0608263f789c502be07e69db8afe80ab005c59e812f16860154420820919062d1c75487e316e20a74765879b15fe108c342853d077231748b58ad515122d0202ac01706ae0d64597835d00aa0264759405586ae0d64597835d168e07e40978b43007a2bac00b805505e207446c28f8b15fe0e5414f42f186ae0d64597835d0fce005c34484a90a8245aa02ac35706b22cbc1ae812f168600f45758017167e01545a086c507361a241dc8ad507124284393821f138a32c464186f905e22c421dcc31511e10e6e1ab8359165e0d745a381f9025e2d0c01e8aeb1b0a0e6c18a8f4907da3e2c57f439b86ae0d64597835d025e2d0c01e8aeb002e2b540028a9f15fe1d5c7664055967e0d5c1ac8b2f06ba1f9c0978b43007a2bac00b86d90f261db45d48b1100aa27e429c89770e4a2b540028f4713960e2457f841d191a0fb43e043978fce25f21aed32903590d661ab80170b521a0c7b4812f168600f4575801706ae16a4341837f0fde270c5c089c506321f8c50f8d9706de045c08a824506b2092c124835d08461a1428c90f3123a1b0c841884a86bb005c1ab85a91d961a0a1acc01706ae16a4341803d15d604bc5a18b3d06fe1fbc4e18b811b2e502408a811706320dbc42989c5121a32d43f18a1f15aa0e741ac8835146251845a081e10d160f441f681fb15fe506c24f4359802e16a4341812f168600f4575837f0fde270c5c0831906de091421184db23c61a121abcb71168e07e40978b43002e0d5c3f789c3184a3e2c57f88290812320c14f41f9802e2cf40978b430c7e2dc45a38357108207e21abc03d1b3907e6641863f002e2dc47978b4706ae2d04590812f168600f457587ef13862e0461289c5196a30d400b8b3d0c9e194450f831914a6247443d889503f21f1c36686cb24a6294442580db282e0acc1a441f9928200f457583191642267c65a8017167a193c328864b0c7e287c2a689590ab2157c5308359025604641b8885d104607e21accb210fce00f45758017025e2af48e7936d020e07cc42e43578c7e005c1ab93b11e5d0d5e31f87e7132e00f457583190e5a04bc5a1863f0fde270c5c08c25002e2cf45a383570ca22bfc207874686af0fb40978b43007a2bac16883570952129c17b43579d72510c1bf87e70db2175c08387ef13862e0442e82450f261c8a17bceb925e60f241e38177052e3d1a168c7e70db21ac43d384a90e310a7e31a83ed27be03fc687877924b22f7a14ec3ed083e1acc41b883528c23d243da8ecc8413005c59e812f05a22d0a02bc2090da61dac812848f09224bcc02b8171287109566da874c83df0f9c195836306be0e4411e41038b1e12041dc403d807a2d043c981030fc64ca462e91271e8d040e0f78b4502060cdc00b8b4704aa3cbc1cb4255807a2d040f78b45168e20bc57f8103025e2d0c15d87ef138a31e488787e70f261b642c2874f053243d412b94210e4507be01e8b91168102c6058884a820700f45a08017025e20c45c88b44807b09540978b430e5a040c59f829d0fd6271463c803d04be2d1201ec12f1686040c59f801703de0a74362872d007a2bfc1908d750c5e3aa214ec12f1686005c0f7872d10622d1401e862f25c62bfc75494a315a9040e14f812f1686005c0f78b2f167a287c15d8831174a27144e18c791702214c177810307223a3c11b8aff064250c414e92bf1d52100c318923a853b412c10888d706422a641cd410396222b54097801710622e944e18853184a271439682bb03de2cbc59e82f706b20d74206810306420d5c5a38aff046208e420f8e97020a0a72206c12f002e20c45d289c310a62d0c0f78b3d165e193415d82ef1702271463c8a1f28620e6c57f840d157a293ca048ddd175e12748538f31083110361f3832b057604bc5a18393243e0d7c59080d512c10e6e326904b04222a721aec12f1686005c15d883105de2e944e28c7903de2cbc50f87cb1d5215942b38a9910960d7490f8aff2096084446b435d825e005c4188ba5139a32a44e18b811396341415d8b2f167a2af4a048baf008e429c80c8e3912390d665c081ef06460924366887f06e6256414294091d52487c57f4357825e2d0c18b832115fe0f9c8578363157a50246e342f7842604bc5a18017057620c471b8d7285df1d7c6b942118ec20f644eb41ef825e005c1088b45106209540f782d9168e0bbc3f386d1002e04bc5a1916b0f161e743cf871f07360f9c358910a85df005c0978831174a271463c872d04bd0bb64358b7c85b31f942348e768423005c59e812f16860844168c841172e2d1c0d68b708423005c396803d15fe0c8412a812f16861fac4e282110ab225649f886a6842309540978b430fd6270c5c080170e5a00f457f81ef25c62b541c182d104223e8408387e70bad)))) (q (q (q (ReplayFast.packedGroup 6 0x10dc653801f21264c147d740898036500c0908077100e276c4ca93b7269206cc6df8089020b048403b8b4b15da2b5c5a492870e522c4a044c2150036500c0908077100e277c4c589d5184a276c47589950bee36fc062864528763bdc38e878b1c660eac0cf808903fe39a42a2888106261eec4d887890f2213cc1d68729250e041210acfa9018906ce4bc80c4833f2ac47278ad2832b028c0c0ce3d166104165748e4f1565033e31f8214818b0bdc00d8b27142e170c00b813515a2031458680cf26920484a0189c900ee2b9c18c81051646368c98f81810e522c943688dd504da29dc3c581f12876389441287610ebe0f7c4f3886f12e62fc44ac4181818a033c0908077020a4c7c2e193491b463dc45918ab928062b9c09a89c9161a2b4400d8b27142e005c3ef8181164a1b446ea826d14ee2f643c582012876209438f875713d212647bb8939113106067039287132a21e2082cc2f0189033e20f9440818b500c58685c31d5204d4568801b164e2b9c4ec8b250d8a1ca48838057801e255200dc9550086015c09a801b00ae170c36c87df0f26489c38c80cf0e35006e09080770086015c09a85c30fbe03149a4931f1b46006c0d987930db21f7c38d8775019f233c7ae87548037015c2e1812100ee010c06293491b464c7c3c9801b03f24d1c3ab89fa8037006c062c7a511fd006e02b812100ee010c5928135018a025412b80cf0302170c7548ad100362b9c1bd8319245e005c3969349263e33741ee83df0329033e36c87df2886119c3c9914a818b1b6409080770086015c09a85c30fbe041434094430fb6119c25380cf018a0264a154105824201dc02180570db204d42e180171d5206040cf8105052e16144c0931f0eae132ca1b419f8db21f7c87c8012832b2c7c5918a17161a331c36486c7032a105420b8a7114ea26120cac8291d2627a44f381171c2a23ac63c8de31539006e09080770086015c09a85c306560f9c75791ed1b16513c1e3885b0202065400d921301d9066e4678e870795033e3ec8689018b1f7c2e6924b0bc6352a02bc7931c66015a036c51500d9015e062835d078a4bcc19587d70fbe015c7538345052e23fc4bc86831cde17a4067819f0b3236ac0cd81d3002613942528ea2833f1f7c1ae87d700ae3a9c07a80c505220d1497989791cde17a406788ff0d060f1414b83950b4a067c3a684df09ca01d4988801e833f015c75380f5072a16943ef835d0fae0314148834525e625e473785e9019e23fc34183c5052e1d2c28a8ea300ea067c0e984a500250e5602b8ea7018a1f7c1ae87d725e60a5c22e8c4f04ae3fa21aec7df00ae3a9c36c93be86b3158c97f85b4868b0a5c148814921d6424c00985391fa6356c1e28de0818b015c75387df068a0d6453980c5079d0d661ac834500ae3a9c07a87d706564bcc3aa845f0b3a17a46d5851b18a10d6602b8f4f072a0d621a2c34506ba0e5628a85070ea10d7602b83451e9e0d6684a896b19e10d1602b8ea701ea1f7c2d28c472471015e3ef835d0782015c539817d01ea0d140b880c507860eec35891ed0f2e313c4b592391a6a1d449e685a480af1e4c3ef8fd70ade107c2b88f1d269201dc1ae921307824f4c35881990326015c2ac86e114e60f0c0ad840917ae1314265852f06b23cbc300897b12ae38544f39347107e467c7c28c4f157e2cc418c8ed1175d0d763ef835d1fae0a641ca944b0d610e561ae92b907d625aa1aec35d0d621f7c53986df09ca0efc6d2435d81ea1f7c36c846686b3179435c43579146235a032c06514010d3644f807485ef010c4aa42f1804a009c1a742d381ce0d3215dc2c5160d0ace9a48b62853f134c2678c2a83f31b845f140b5816a16f2097cca3064208ec0038a4081cb1f1c3768d2c815b30d465885870b1e1f1c2b080e5111e215c15982b70df5015e05680f48017002c45b40558daa51e201ec31f109d005e02b801716e22d1a00bc055168a00f4575812f002e20c45a182bb0fde270c5c08c25086a005c59e812f00aa2d144188b4305761fbc4e28c79007a2bac0fc8efb143e2d04099904511ca270c6128ef7035a193c48e40838ca2020c41241f9853e015c01e8aeb00aa2d14097801710622d0c15d87ef138a057c57f81f9167a31e477d8b47139a262c4e18b81184a287c5b98807101607fc15b88e5086a247214fc057007a2bac02a8b45025e005c4188b4305761fbc4e2815f15fe07e43c986d9139a262c63c8b3d09e6201c3ab84fd0e9a1a5c7ae8f2f04131f9c38c41f9883e20ea02bc12f002e01545a28831057600f45758b4300ae08245a340578c7e04bc00b8055168a20c401e8aeb00ae2bfc050c15f1ea9015e00b8055014206a431f812f168a20c401e8aeb167a287c02b8b41105606b64e289c318f23094436882480af06b436880a103a2072c01e876b2442015c3c9874d0a0a43d4927870c835b02840e880970c7e04bc00b8055168a20c415d803d15d62cf45a18a1f167e0b4c5d289c51396270c6588c7902be32346128aff035a4a1c10f8b410db20bc45a386831bc60b5c85c8efb104a1f9c439878b11da0c0c1308e99048a0f448a582f6835b00f45758055168a04bc00b883105a62e944e2815f15fe2b540d693b7168d06b601e8aeb00aa2d14097801710620b4c5d289c502be2bfc4e18c2518f22cfc05081d10352) (ReplayFast.packedGroup 6 0x5a30fc61f002d188e311801682df05bc00b417582ea005a0bdc17b002d181e303801689bb137400b46218c42005a33cc679002d19a633480168ccb199400b46638cc6005a30cc619002d185e30b80168c2b185400b46138c26005a273c4e7002d19d633a801689b3136400b44e989d2005a270c4e1002d15f62be80168aef15dc00b45718ae2005a1aec7c906b921fe0128bf28487143412148698f962de2430c31b15490bc61788a548ee71b8c3b944d7907a135a000c0011359217e368937690b72a6c61c443586fe10d241fc39113e111e680184789077026470146a58a661a9241bc561292920d69c3842090634dbc210482f907a3962415c1a517bd117622e93ea90431d6497c47fda45a108233ec67d08411fee27291de8feb1f9ca3547e98aba2e0a3efc38d1a391f560128bc083fb1f54655410f8e5607f2001c003021d1f063958c868f6b19144b9402f804e00ba3d8c02915591e9636893aa87df01cc1f747a38fd6108214ed05f053916ce1c985b28f2f15bc6ac47878da248ea3bcc6db22951dde195885a802b1f4400a47518fa2477238bc6d91db51c4e1c893da83d3179c0f445738ae6400237fc6d920851bb636c89808da71e6c48446b99a0210c2359cd8f05651a9e7d984308d173354a3745938f5a164a341d39307751a0697682ba8cf74bbc2014671a4f61062335d1e90775190e93c83c28c6b49b415d462fa36a0aca308c7770841183679182b28c1311748c046058ce2117a300cf3308bd17d630480168be7183400b45f18c22005a063c0c701a5082636c82088057519c05083c08037006c015444d80361132066c01b0199052e00d814a8bdf006c67c45ed803634222f4c01b0c85179600d8bee8a57006c29545e3803649ba006c01b0019176e00d92308b87006c7fd45bd803645da2c9c01b0dfd152600d93a08a83006c969452f80361e1a04ec01b0139146e00d8ebe89cb006c8cc44df803646fa26dc01b23f5133e00d91e0898b006c8c944a5803629aa24fc01b1aa911a600d85ec88bf006c56e443780362d32218c01b145d109600d8b5a874b006c1d2442180362d8220cc01b1631103600d85f28807006c59b43cd803617c21e2c01b0be90f0e00d8b288783006c57943bf80362b121ddc01b16a90eae13a839d00990e8607a808f195e472c2d1439f94521c621cdc5630779031e06387da872b1c949fe4387863243b21aec6c70d922a72199c15f13890bde00d8b3727322c1a162c84f11d1081607090fc833f03540d34195a5e61fea03dc74f00f61d32090cf73079a04163d180128147161c2c480df155901de00d8a2f160e2d6c0b28161053d010e00d8ddd166d006ea01801b0146375473783a10bde330c082401b9042028c090807700863e9c55c82051b7e2b440238ae7070e006c162815f11921f7c592922f110a1ca413288f5048a2ec484d8773164d0416051812100ee010c57393491646375400d82c5073e0d72051c01b058a1f7c71981051f0a028c33d8121269201dc41f89791baa467c5988abf06f2407447e921c8147005c6df87df1f0a38cc17b801b058a04844bc8dd500ee0de4051839b0f5a003c1ca801700360b140af896d033e065455f419f80360b140af896d07ae005c0cf833307550e6e090807712f21f7c0828f851c66006c1629349233e20fc0af8abf12da0652082c7df189e006c1628979020a005c33d8004820b38cc4bc812100ee028c17b85db1f52006c16285f7020a0e565748c65156637ac5e141058bee048403b82f70bb6003c6ea83791f5225e4719801b058a057c3f9896d13b62654479810517d20eac10f819e85ef20843ef8f851c6637541bc801b1b26313c3689377048a0bdc1ca839b0fbe3e147198dd506f2006c62786d126ee091416287e9014e503415984090b250e6e00d82c511fa057c4aa439595d2027c6328ab314de377217bc7df189e38cc3689377048a37541bc882100360b1433d8121269201dc20780a7014623f470a815f13d2467c4144205840a0bdc5864205840a38cc587435d907e2292102c01b058a1f7c1028b13084a25547c28cb70bca4d243fe8ab71b262b94207837902be3d42102c7df1f0a36fc5678ab702220e04102801713fe25b4090807700360b143ef815f180e2b92102c01b058a19ec090934900ee20fc102434582be25b215ec67b002d09b647587aa842b47ac302917e83671d046e8873e819f1f5c33540c582be23f2045c37b0632217448c8b9d01130924649405793d221e44e0402384060af200fcc1b050d006e6df9403003e1d5c00d86d1018a1f7c7bb848f00464bcc04540238da239349bb8d8704ad006e00f801b00ad007e00f8023280636fc062857112a5008e00b812100ee007c0628a93276e1b440d994031b7e1f7c7c28dd5212a38cc067837926ee09144678f0b091e361c12b81f1042a008c5598ae91bae201a011c21526921fa418c80230112201c72f943b13aa338447e898713ce3be44928409082e07fc1e5887b02b60ea42fd4215a692467c41f8089957e2cc40888cdf0329007e0d99403018a006c3ef812100ee4edc9a48089233e20fc7c2801f1c66033c18c8b4b16922afc59880170d8a052608883588113022400b81b3003f03140a491430ae248ac6df801f0f864d042988ec4803f03146ea81490ae236fc18683130862)) (q (ReplayFast.packedGroup 6 0x20a438e878d24a635e434d81af149104b63ab881b06b60f0c21b84030bda156c09689f112be26146f689ad1d021a5c77288250e3a0eb4256872f135127c661288e10e5e20924f7c00707761b4440d875713de0b8427249ef9362229215cc3bb0eae13cc15c49d9954e0efa4e0c1e719d90436979810c9363001c1dd87570da243d480f879d1f2d0eae18a83ab18451c7e3f386d10e3e129c01f8e83009a08ac13a49ad886e100c2f68d3e932f3e5c3df498d87761b44170842086171b443cf8253061618dc3df86090e0922c60ae84e486b73b34272402b800e0eec3ab8c8306b60aec2628421086e2a4c36a802b11620c541e0815f13ce263465f8402931b1b446818f970f7e1e2c5be402b9b5e0aec40d802b0462136a015c6d515261b4415d84c50842206c21b898d080617b401584db285e4d5479585d506f24fb41df498d8da21f9c07a86d521b245bc26d435b9906108400383bb00aa10dc3ab86d1152636bc84a86d506b6080e3f38d030d623e5c4c68daf224a080c62b807502da0f2a4c6c98d012a05dc01183ca931b450c3dd4981a5e61b4488082dd02190d6e36a92f31526425436884250862100c4a98e8f0f2e0c5488082dd07823a740b880f300ae0f240698e1508121074083835b1f5d254e54986d5212a36bc4a9841d0836450c7818eff1f5d254e36a92f31b5e3bbc36a92f30da234ac1e48171285d0b7636b8e8a803f0b7400f46d58daa123c38246338ade3f32311d4510bd918863118620851b05f4069426d82fa0f3a117c577279504b627e84ff170e33ac6f640558a560c641e0800707760154857823907260f9c18b835f1d1e04b43ab8ccd02824304246870480ab1f2c18b8007077610dc3ab83bf0a560c641e083e704da18cc02a822f046223fc07a828c845f1d5c00383bb0a560c641e0826d0c6608bc02a831723b218e43ab8007077614ac18c83c104da18cc02a83e7077e1f2c21b80730a2227bc86d9223051b056c4c684030bda254a02ac61b0c3e01d411c9241051a471402a808e8c6709b400383bb0a560c641e083bf062e1d5c65d84210c660af42b882b309ca26042b893cb0bd9260600383190f960c5c1dd843708621eac4758ddd2796100a319c319078214ac1df87cb086e18cc16c8c6f080617b40ad89539c82393a319c007077614ac18c83c104da1d5c65d8421086e0efc3e584310566139432287ab11d63774201856f131909b61e18319078214ac3ab86331976001c1dd83e7077e1f2c18b826d12a626041b188ff02b6263420185ed1c8237ca4c6c3172795254e1e1831907821d5c65d8421000e0efc18b8953077509b61e18421077e09b41e1831907820f9c1df87cb062e260494e8363080617b447f8df302b639024c0c3c3086e10841e087cb08620354080858918de258c15984e512ab19143d54633877e0c641e0875712aa2fb41e184210c6609b615e857705661394136495586320f043ab895517da10824aac3c3000e0efc18b83bb100618cc4a9c2bd056613949e5826d863210dc21884030bda09b46f940078eae1b8c2a080071d9a0aea310c62100e923fea2792b7004523c61f690f5203e20643ce8c62800f1b8c47f85410eae001c21b82b30c8a0572003c757084a1b8c2a088ff12a62554003437b8cf219d400943778d8a38320aec81310221884622400785661d743ad86c508621d5c20788f10782001c4c082830e66383441685610ab6298452e89e913ce224c46088d711e6385448683d516ce3a9430e837b02ba093c08c83769303001c1e0840f0d8a10c44c0882d0f161e343c790f508be17bc10f898d07aa304c7f5498d91ca235c48e8a5d11c61f3448789051f460eda4c0c9e913ce3e44486854d139e0ec41ea88d6800f0f0420786c50862001c1428219130215744c690f508be17bc1248a5b1e5926363c59143105a06a44f489e711e624347f58cc9076d260620787cd1c1a220c3c5824921ea117a4aac31b17da0f024a9c6e312a61502488c73312aa244420783b092fb20b470689e70ad224341d98d69076125e62958e1c82ff17d40bf801692e71b748f349558f1a1e3c39885fd02c60584614495399060f0a47fc8ff12130b6420148ff8eae16a45b88ecb0f363a240e880130a661eea478c75717d91ebe3d7916b0a7a391a41ac835158d09362ae824c919b045442547099c1e2bb41e0881b0f5a1c244218af519060a7416c8ae71faa364c572879b16e239f45778deb26151c263848e0f07822b944bb87ef15de26342f7470985b22ba47078aed057a270c42989ff022a393c2b1809f138a255c61a8a0b0f5a2bc446692bf15ea320c14e8ae715c6364c6f38f391f9e1c22466caed0782282c574809f017522de9ad880f0bdd02ee4218563138a02ec3af8e5e913f0e7422481a102a522663488cca819f1b4406748958e4a4e8a442c55b17190d763e3835c88b71f2422d47738e5a1dca000c31d000100e6325803885df210c177482b80de20aa03dc1f900f507f636d81fc8f4b1f4c6ca47798fae1e9214ec2d905391c5e3f387788d1b1f9c38b45f78bee1a3231cc5f70c711a262fb86888c7717dc31d46338bee18ca307c5f71ca113be2fb84ee89d717dc27541838bee060a00bc60f002d182e305801682f305e400b417d82fa005a0b9c173002d180e301801689c7138c00b461b8c36) (ReplayFast.packedGroup 6 0x344c4f48e151f220dc408383cf077e4db408481f3139d0f3e0f68a1502f619a41e74623878217bc1be8315077e14d4358880e8a9b0c646a184210ebe1d8415e82b308621d5c2a0861d06920efc07181ed1a26106444883b30a9a156c2ed84030cc61aea2a6c3190692187447087cd1c1a257c482836f06e207ec0dd87d5207211cc6f643b38d960eca2a0c2bd056623bc6128b81105a0dc431f8107142a05ec0f283cf883a074a135c17702c2001c3ab85410c2e222a0bbc16102ee108482f800683bb49640094177800e1d5c0bb81a583ca28520bbc425025a05841d383c30aba1d840d282b3079e10c468988a3000e1d5c50a81a902ee30d44ab92bf03ba0efc13584030caa17ec2fc81670e6a1532135ca151006530432d41dd878610c416d841882ef001c34783cf084a1d7c218876111ca22b409681610786003c0d282b304d6117c68987570b1a28540d481dd083a200c44d896d13ce106431184031392530432d83bf0702011c831813f0782041c989817703a5196e20e809524b617842aa86bb105618ea311c55d0caa20b401685d3882a21da1e7c185000e05843ab8a1503ca0f3c5cf8074879f001c0078757079e05822cdc0e318710f3e50a841d03ca02546d78f7700461234a1392f303960f3a2c6c007084a10c43ab878b142a1ef43dd81a9062615544358075030a344a135c26b0806003c0968161000e1d5c368830b1a06004c1ffc31503ca335c926426b801e0694159812d084a001c32a83ff056619541e1855d0eae43141e0831900620efc13585f90e6a1bbc706426b87861d7c3b0855d0eae25ec4b18f9111c61b343ea826a87ff04b41e1800f0aba10943ab872f0e6243142fc83c1269a25ea0d2c161014a001a0b0c0070eae2e5421283ff08421d7c3b0852b057604b41e184310566103c0d2835b13d2058440283db16fa36cc6518d130f1e196c43b41a585660ffc21085410a560aec0968007084a1d5c0d28a150b361b2c36687370da21d5c50a866903ca06a4207875f0ec20f0c21886230ba6243c4b1826b01aa1f541e093550e0a509c88a80750c3205bc0d3426b878609ac2c64623878610c43ab89e913ce258c48683b70762062c3828d1308de273c059858c8b3706a421887cd11c6244c4f4859b0ba7103c1db83b1031620141768d128b37238c4f487cd122623844af83c308621ccc1428b7d100a3a9420c93070b1211cc0c480b314bd12ee88a855524b512460b785f2834b001c09683c30ab6100c15983ff084215042958757034a1f9c2ad84030cc6156424885f10c16185430c807508ca0c4c2eb85cd1a36178435792f525ca2372248c55b0806198c2ac849100e207ac30c86bb0bea1784232925089230aec20784911a2a0f043fa85d6834b0f0c2ad84030cc6156415d840f084206940cb8d150976175c24887f5078112ee1e1855b0806198c2ac87cf097618542fa85050e0912ee03a82c917b5069633182bb081e10842f8860b0c2a069488a8465080e0f04164815f11fa12b43e78bda895b175c25685cc89730df41df44ad8bc2041c1df837d06e11196232902689230aec0ad8d1519ea174448785e111e63dd41df43ff800e1d5c40983ff28c90ece36687d486b715747c888e30d9a1cdc39a8a7d28e5058648789e907660ec40b181610e660a0c46b882d0cb221da135c46f1eed04b63ab812d1eee04b400384250eae124462584210ec21d7c13585d90bce100c1df84ad212a445415d83c102be0df447e921d06b512b620c85e7077e176420185950b32124421884ad062a0c4c22f80750702011c0c281eb034e2394456835b030a04443478a15035205bc0ee9048895b044429a87bd0f8a271c35486b5088a112429786b105f60de415982bb002648740e48903186617ca135c12d000e1d5c1358491091e1b446d78a1503ca12b4314900f0b364404a178313224a013c2248e53074912b650a81e5012a1aec3608f4929821edc18a9133076b3c0c31b426b884a001c0968491189610843af876108621d5c1e89095057614ac256826b0f8e1b2c36687370e6a29f4a3883b4895b12442b886130b4234946d7426b8eae09ac1adcb95056509ae2488c4b084244541e090950576057c47e852b07a210c4135863f0caa100c2b78f9b0782390c7d0824506f217bc1be83150ba60efa135c40f0ebe1d84488897c825b001c3ab8f170a8100be2ae906e8057158c4844007800e0eec368802b05661f8c3ab802f1b5e1b4c3cd916b025a14c47cb412d85861efc1359496805f001c1dd802b05661d5c86286d10fc636bc369879b04623a1c12b87af0f0a265a015c00707761d5c01783c1025a00ac1188dae825b001c01783c10eae0eec4d887d328ce015636891b70e0900ae0038055084a00ac09683c285731f9c86c412d87761b443ab870508de188ca28881b0eae100c2ad8ded260e257c39a892513e217e4458402f800e0eec368842500aa00ac4d889ef057604b43f3802f0ab22724233426d8be2182c28393e684bb4bcc0098c5704ba09b20d7c63f0cf21a5c8a18e74805f0eec368812d0fce10dc0178645139215dc233402f825a1d5c40d835b078610dc4f8895f130a231c0d789e91f22238c36683bb066e117c36883c3086e17bc4e484190572494c2c38ff10b121a5c25d802f0faa12e450241af93e226144af83c3104a))) (q (q (ReplayFast.packedGroup 6 0x17bc03b83c1063201b418a8223101e4a5c094806f0c8607f42f084030bb6435c1e8840903da108420c843121a60fac0cb8e0f0f260aec317815f11fa24dc10386bd0a8a11ac02284c10db2126431b8719048a1f44721860b0b5e00dc2c3896308b5081e35487c283fb0c5494b90d7101e07b484786bb0d8242540e885531c1e10a434882732102081c00e878480df07b42f389230b9201d40e8806e80db0de42f781a300ee0c54237854900da07b494b85e70252248c86b8f8300e901b603b83790bde068c2a4846f044610841e083190eae06dc0fe82bd0f5a170c86982d30bba01b2169c39b080501b615e856f00d90a563f3811d007e1742137c49d0b7107f631783790bde068c03b8549036e10dc111842108321d5c0fe83d11012276c4ea89df11d630944c5826f080617b4667840906ce13d42dc81d5112d09be0d180770a92435c237863283fb0de42f781a300ee0c542a481b708de112422081d503c2102413785dd0fce07f468187f684df10dc20185ed199e450c4f687c313163bf2111c3150e6106de18a81b70e6213920dbcc8300364e6c22093b722f901b603686390b39068e9ad84b9078105fe00982950dd903ae08b8115001902fe0ba92b9034e15f407584e9002d01de3b585ef017e0dfc3848af726b601dc3ab8379062a1dec6738af503ce20f41118643036e05fc21f88b706fa0f440d08ae302a6103c9bd809f007e04720bfc1e70e122bdc20486b104de226471d87d10fce2f3c24c84ab15d201949ec8153034605fa137c1cd039207440a980d50346437c16941b786f217bc03b80bf26b60dfc38481b715ee1dec57a883d0446190c67381e7030a1df40a5878f0f1a0e1426f80130352292413785ef06fe1c2457b883d062a4d6c1bc843f116e0f445768469121e18fc6d4426fa2d21b443be8ce70ef60c543c586b1039a07446c98ae30a5e4a5c23487e722b60e5c8ac805104de2702297c40915ea1e2c384875707a2202444889db13aa17844858ae90762156c44544df817e4d6c2f7807706fe1c240db8af706f21dec57a883d04460c543c5825324ce18dc3e887e70932419c5748469116e4a5c2048d3721ae019435485f48447339c0f3877b15ea1df418a870915ee1d5c1118aed09be177448444df99ce03e43cb81e702a64e3452384430e0607343488c22836f02fc1bf81b7017e0dfc3848af706f24d6c204840f15c60df667381e707d6110a0dbc70915ee1d5c3bd8af5107a498a05fc0770dc61d5c2f7837907820c641be83bf0a5e18bc18a877b19ce1df43b5842103ce1e840a580bf098a1c1c1e881b710190b4e238860a84471e5c0b441b78ef610841e080770bde0df41df8ce703ce0de437183190a5e18bc3be876b062a1e840a580bf09ea1ac415d815f13ce131438390d707a206143bf843113b627544b1890b09be49cc1408285050606dc416878d0e76238c2ac89450bb605a435d86430cc6156c20141b78782057c4f3896d06fa0efc2f7870721ae1064218863f103a172435d86430bc2176c8288403005a239455740bf830a0efc218875704b224c435882bb02be0f5c3f9915320e6279c9bd89db036e0a041428283104e328c4798877123a1cec44488b911c6088c53080bf05a524c60f38c7e922705bc30549118aee182a297c77b00ee14bc2f78379062a1df49cd490f83c2398408f82cd25be074a094c30f059a4a62037c5e700de03e433f913102a604a407a4471a2d215f203bc7570bde0de418a877b19ce1df43b58185029601dc238890f078210dc1be9327077d243e2f7831506f24d6c1bf932715d911c631785ef062a1a3c262847126b60dfc57a889b03ce18bc1bc890995d227ec6678cbf08122b8c84a843e88e31a3c2628379078210841be83bf03ce1e8444d84708f431024207843f212a0aea238c68f0bda05964fd882880ef14643ab8379057a1c243d0837f27361f0c21884210812107c20c85450aa60aec00d880720e6454c4ee828505020a0c03b816502c62474006847111c9041618a90f50a6a0412482d14321e92376009914306161eec5498556913f139c3a6489b8da2340a448c315273623ec9a083eb2399222e39d88e29027139c3ecc6650be91ede2f085748f5f270c612864515051006622840107da33546fa8555239a451c9fb86728f0b025404c82fb0fee18dc3f384aa8f030c5492d87e70bc215542e886bb113e31146a341bf823e078496e81bf0cf2074a39bc1e122851cd618a901f0e631e0466a8c4511f51cbe0ba80168943158c79a871d223612846b0893087130cdc1c486008d6b1ac41e4465b9f86185a2c6c17d0c1514ee36a870a8653417c15d4327864e0ca20f9c7291b1905de00e86db094e510c23641618c2a186403a412d8aa614ec96691b8800f001c3ab812d02c205dc0f983e7079e196c2c643cf8c2a18641e7465b87ce07b41c985410d62110a0f9c00702c205dc3ab81f30c2a186484a83cf80ea0c4c29a87c50d6249220f9c177000e0584096875703e610241e7858d942a15360bd866903ca182c2bb85bc879f07b42a0854d002619a41e786bd0aaa42522a6c1ed061a4abc2aa91f48a83154c33286bc879f05ec33483c90fb2182a135c3a5088507ce3ab800702c209ac0bb8d430842188c1e08319057a0acc2c68425025a0f0c21885410a9a20141ef88271c32) (ReplayFast.packedGroup 6 0x68c1bc8035084209e40f688f9101e311411f840084f3015c0ed85ed0bde068c01b803508420304201856307820c6487a88f10f161e6c15d8e1d0c5d03062108503062a170c7bb87350a6a13248d6403583b617bc02b83c1006e068c09581050c5e127415d84a5096610dc40184e5080619542b18431018223ac326803513ce27b463c89570f6a397c4c58efb24ae09e43b18f9c8967015c01b8622894b015c24e82bb0bde068c01b83c10632076c082862f0806158c18a812b06f2238c060880f264e1ac2060c9e908061954401843709ca3bdc060449d80ae076c20185ef034600dc1e081050c5e19540af89e7081e4d5c4164105862a1f7408241db85b217bc01b81a306f20ddc0ed446b89d21b7c3a6442f9bc621246e443ed883a39821bbc3150fce0e6c5d59275126634c20edc62f00ae00dc0d185ef06f2001c1cd843706ee23c421083ed085e1e2c8a1879f2876047c20e837b03b510be1bc85ef034600dc1bb83ed07361f9c18a87bf072e06dc358842f1f2a10fe36e8e66836f12a40db442f862a23743588c57002610fc840825318450fb60f0890486ef17bc0d1803721ea1cdc31780570576103c1bc85ef034600dc1cd843702960c541e0831921ea1f1499184f508921e2c8a189f90a1645f428681d1039218cc40185f30c862634322855d06ed0e6e18a81ed11f2203c87a9327228625bc337878086fb10044074367885e4734214881918c6451a1adc15f1c9505fe0c384e11fde005c2fa81cb02fd0d0627386b0829b17840fc85852886053219fc5e1029909ce115825104e5081e2f09293040d0c3e31f865508061784103d4430f6e1f9c67141db82f6074a04fc5850db207e43a684e709d21384358801300db42540ca4057813e0dfc0368ae300ae0f442f7803703460de418a81db0d6239848a1801311ba094c18489bd1845076e01b85ef0f3a43d20dbc53322b5061e36c87a7113d02b631f85f4813f015c1e885ef03460de447c406d813e190c02b837f00da2bd41ed870915ee20f450581a3025619c40c3866b09021c944bb8395138a1f1c63980ac830f068c095837f0bde1c2457b806d15ea027c321805707a20de418a9297006e19c40db87e7107a061c1ec8321081e282c36888dd1cc236dc0e48f7705ba3e5c28294430f7e34c4710878b0296129c5be92630ebe34f44f4835b0be506de576840f107a2ba425280390fd650444dd84af1bd9061e94b8aed074e2bdc3ce91cd0f7e10fc2a285330a620754350915b130a47fc574409f8bde0dfc3848af7081e0e9c02b83d1006e068c1bc81870cd6015c1e88379034617bc18a929706fe1c2457b806d15ea20f433887970e4a462431f809f0bba0a520c3c315252e2a4c36886d51eee440416e81e701f210fc8e688dd039a1c2c2ca815280db17bc1bf870915ee068c01b805707a2061c576884106f201b20c3d29910320c3c74a41658e9a26dc2708074829b4a4c32441298bde00dc87a40ef984a4bf474f891c80af17bc1bf870915ee00dc0d1812b06f20c5402b929715da21040368af5101627544ef8c25131607fc03b863f013e03bc5718129087e39840ea84b30d4104a62f7837f0e122bdc4208315006e068c20486b122421e2c3df853122b503be40589d5184a3bdc4ef898b1216103c1908d531d4a0ec43c582df0f7e21dc2a288ab0d42061c0ed406d862a4a5c576870915ee11240ea8d0702ba260c571405786fe1c2457b806d15da015c57a8c4507da2b8c20785ef06fe1c2457b8841006e068c39a90f50a161e2c338882713d232944bb8f770cd5015e1bf806d15da1c2457b8841101617bc1bf870915ee00dc02b81a280ef209499f869680af0c5402b90f508124ee48a1406d86fe17bc3848af7006e068c45b81ed0812100457a883d1016015e4ea8c2526ae2f2a01bc0370bde0dfc3848af70346088c57a883d00ee19ac3388757136500de2f781a304460de403b83150cd61d5c1e08319084201b401b812900ae0af43d685c3029a0f0c0db880705a6276c4ca80ee829b01dc02b87ad0b860af403683c10632259a02bc037086e01b42f781a30446108403b83c10cd61d5c3178057029a190a02bc5ef0346088c01b84e50c5e04a421b842106f201dc18a875700ae1dbc4b581e701f21e840b2863f0c8a40cc30f85f52082169a02bc5ef0346088c01b84e50c5e04a421b806d08420de403b8315078210c433587570296170c02b80ef132226645d88995184a262c4ee88792172378c77d882703fb105420b8a4c81df1bec1098273023a094412984a7227e03bc1974057886e106418c843106f2100c2f6805711c6265449c85650ace1bec109833f043209ec9bd884b008a105420b8c9f1239053638789db132a258c2c3858f0f8e0d0437d4129806e10dc2f781a3044610841e083150eae0de409487ad0ede25ac31784e503ce23ec1f581970f420f4486b82bb26f61b9431f89110bd904a62f781a304460de403b8315025213d49cd814d00e611aa094c0770b86052c01b806d0bde068c1118421078219ac3ab8409025207f41e185dd080600dc21b85ef0346088c21083c106321d5c40382d313aa0af46128ccf0c5d07f66e989db132a258c37d83410b1d04a600d84e4806f01b42f781a307820c641bc8077101e04a4037864303fa176c01b896b0b864c1a01bc1a306f2)) (q (ReplayFast.packedGroup 6 0x2d645a98ac127122bbc58a80e120be2c0c4d6865b0e7e103c3f3855d0c2e1b0c5e383d28c2f1f346f48c5513090f4e4d680e10aba162c23987e70d861b3453f8d03134a004c0f283d2880303fc33991c70802185a339c223073a0e6a25ec6b108890f4e070855d081e26b42c587530cb611f425e867311a216fc084871b139e091446b80a707a60a0490449ad92be25a45c08c55014e26169b68245130926962ae8992880300d42ae81b3059a2b940eb83190de10b362ae8035176906ce6f586c5162e1c94240840081ff471c1dd83c30a92170c16c82b3238e10940d98007078200d418c80ff0576103c4cb85590aba0b324cbc8df1bd226365d882450df6261610983aa930705d491e460f8fc60af40099461285614f4307913492fb0e4c0f380f702b125e6247817292e719e451049458d9a21824a1c1ff0d2e1a6c1d6805f149124ee1c58c0c92730924615493195720e2c57348658fce21922d6c57706f60afa044c5ad0aca159c04449118ade41ec75e40338ab6309477b80328303060455f42bf857e182c0bd8012921f2c0c57d8e7b15f1242690691ba804f16a44e18c251f162df4207863f004d08563ed84a7042924162b3884a8c0349c430048fb8e722e8a1bfc37f0caa103c18c89c5138630d44868957257e50c46128b8110a61d4c3f4882d261222dc54e878d07a62f7246ecab3159628e457248bb814e232c11dcfa1021208ea40ccae70ab62ba2350c6a113891bce3ab86f31bde206245cc55d127522de08a8a1891632b9c57486550065227e83385f4912f158c75a4895a65e1d0223bc55d186a16242c38ff112ae225423b887e912b157461a89571fe21624427829f114e167a448cc350f6a3fc463a488b9096222a323c647278a1a6a445c893123a04645ce48798faa0d2c072c6e701c9219636c87a50e321c6c3ed84a9119e512242ccdb90ded1cf62ff873d076d0fce67283f30656318466a91d9033223fa424c6450aba270c5b98a74903b257418588648fbb1e4c3ee47b58aba30d43da48158aba37946364811848a1f763f391588fb304c422f479f8d8a1d743cf47b592ae16244d290888f3f087437b4027938a270c6128b811f4204bc083812b0bc500960148025004e440c50546b98d72282a089c11310ed0c9e23e8473064e235a3c2cdbb0e422d9c52e88d68f03087c2ae86c50fe23ad44e2831d063e32c461a87210df21d4c3d8477f8aba30d465a89571eb2162c6de87e907a60eca3a9c55d24a5023606f808c8c2f185c39fc577059b198c16642e18ef61b441704731964e1b1459246ed82f619a430546df8aba528a291c6590a4617e22e6c5770cc6173236ec6c70fa91aa63ea834a8d4332c461a895925462f92058c8530ab640ec6c48895204602c234ac55b00651a4633480128ce315747a6465f8cbe045c83b458da55a040445d45378afa163201ec31d007913ae29b84ea8cd703540e3445588aa17e2294c529087919360c883468c931e4c1cb86948c872d243928b128c731f9c8f585d1094e25cc963463389c2005c01bc03702f61ea2317c1750a7216942ce80f9081918ae2d29041002d189e08a8bdc8c4715bc2ec8c04834315c40d081970a7216922f7cb5916162c7459d8b5f06421c942b185e58d8a35d22edc7e71aad16d658e872516b116be55a8e4f15f9165652b86fc8a73005c4a1860a8a6b05dc25384ef0a722162298c6410c8a2cea297c725163913d67278b3a89c7138c3ec44df98da28045984461881a17942d084611e8113562b7916089731c948c4426f8cba09ba259c2b315922c745ac8af716be3c34392838b18423b1a252c1ed0bce248a0dec21f134d06e60de81b8893b19147e44401958628ac1c58d3a87eb25e415d436b86261f120d9ce950f0618ac0d986d1192906ce1fa86170c4e3a543c181b306d60f020d9c3c30aba14ac39685c311c223bc47189a10576001c2188337006a2d9c200878b228606a40d944018f063a421face950f060fd2166c811102a0b342fa860b177e4b7a15fc4e70be908fe003842508320eec1e18549291604c20c9c553003a4bcc78d8bd70532064c1f58539219a1af2038c01d1e362f5c03884ea83b7003c15984370776109491f870e83472ff4210414b8e861d043c684d48287519c7be808e825313843a940c1865a0d7c07a814328cd015e03d8b7e806f05d42358f1b02f900d6094879302521e2c060805703b608fc2f68035057a18bc2f78315006e068c0a5800722860afc4f3899f0e7e132c164c1e1062a1f1499184f50a1a07440e485f2857f20b420493b8818304a401b823f006a0af4458805708321f1c0ed85ed086e18bc20183c10862068c2f7878b104a27a44f388eb18f216d481d81150f26052c06086cd208a04cc77d8c2a84f326ec6f6423f806a0af40ed805708060f0418c8037034617bc1bc81ed11f2203c1e88401084208fc0b086190c260b2415f86430ab609e46f6930712c61b0c4ed880d000e1d4c5cc8505093e1c341dd427988de1c342a4423f8bde00dc87a805706f217bc0d188f903da00d415e880f080210841e0823f212a0aec0af89e7239a102401b862f0f160bec41680130c7e072435d906d0be6176c265850504f21b0c24f8705077509e63c5805707820c6447189a10f26052c003873e847f18548be85410d6100d62f7831500ae) (ReplayFast.packedGroup 6 0x16bc6fd90a2870f0e1c5a443b9820a4fc4082837d1722057401783b915b22b5c5708adb15a22b3442086450d8a15747ad43b987722d645968b5f0dbe2c2a1dcc38305f21c9c85189c3184a0e1c4208645090e36cc1fa8c77141e0bda1c3cb2316961b7c580437d97220fca082cc83020a0df4017877b29390416281810505660df41e183c1063210dc01a8425070e0aec207877b02ba15743228e111eee084c23793070b0e1dfc4af89e7124a23ec416438786fa1dec766437d8a060414170c3bb0b86001c0ae83c3005e117c6af8418820b0b8408243758aba455a082cc8302090be62008b58820b04140ae4277a0d6087ca0a41c39082193c3c68fc8820b00bc0e181050fc64ca45b88ecb0f36108c342853d05f104161ba81c3117200d4017853104ee2d6459d8a3715ee2b843068b2d21460c644e289c323a2216c4b08105186a214c20284811e26405c1d388bc84ef09dc1bac1c3006a00bc5a48a2315ae2cc45768b230e4e428c10f8781063227144e18f451696523442986c70f5a4c245a881050caa0e9c44841c385b200d401781c306b32d645708b2d214615744e2930322ad070e0e182d904ef00d40178841000a1fbc4e28c3504ee1db4766890e84ef00d442087ef04ee03fc5934277806a21043f789c5196a1ae4017880305ee2b9c5928ad10e620c649178277153d0bde42086450fde270c61288250f1a1c744e289570aba43f484485f916e64afc05984d31925070e16c8035005e2d2456b8aed16460b1c5a5876d1d9a070a163c7270f01088e1118af6853b21cc02388ed20a9088e57188410009070e1c481c316b22b843068b0b17422cb42ae90a3138a30d465a90b70dd2230c3a98ff11f021ec20e1c72d04462c040e18004844721048918b03159a2bec07f89f683870e244208b4915ae2c8c393821f2146271461a8cb5282a42dc7c08b67282e1ec42c34105917200bc0828b59167628dc5a88af726022cb4570860d1742190410f90a323a225844e289c30902036c4ab8f4510a6114a082c02f03862c0457681050009070e0178841000a2b8c57e8afb07120f4a082c31b005e0e244208b4915ae2cc4a098b230e4e087c85191d1138a3d9c2418cb5216e3e04354402f858e00bc0e1810507ca088c7078b3a844704140e1829d0b26383c01a822305650a7601a8105038600bc15e8d27127e417c57b8c831faa0dd2082c1c3005e4b8c082840316762ccc57482bd19061eb458f8fbb27e62c3a082c02f020a2dc476583b928d104160828035038605742c982238ac62d645af8af706321b144ac89c506b104160e1815d0b26158c01782b30bda170c14e82f7044604121bacb5f0d8a0acc58592b513860d661318b1c8387070c82f81c310360df41f28035005e471c1ac8d9306ea286c5998b3515fa3eec5748b0f15761c943f889c5138632d44ac8b8100963e8448c8387190622e21c3c0bd121a32c46418ec31b7652342af886086eb057432a8563238e070c017881b06fa0c546c9838713520dd424c82450c6e3ebc3c585bf03ca383480f84090aaa311422243879b2600d41c391b316050e1e1c386c509922b021c3c4c915850dd66c980350ac606cc4ac91d706cf23f405341c3a38e0d6440d802f038600d40ae8367074e320c45c813506ea21041e987ef1f760e1c5744375990600bc0ae88b9238e0dd21e9c65510821fbc5b98c17138a270c38e87b5193a03ba1b3c15d1036070c01a8359005e0d9c59883d315f90d9e40d81c3006a0d640ae84011b26471c2b1865507ea1b144ac89c50fde21041b343f596960fd4582437596922d2c36283679036070c5768319006a0d644ac89c50c861fc20e1c31507fa0e4402d83751776341c0e18cd506cd0fd64208f8a86b3206c01784030a060eec2e18c830786156c1ac92e30a920f0418c89491882323c1df837d83da0df43834359805e100c1e185ed06b21e2c87a82230afe0efc6ff83c086b300bc2f684030786156c2818425000e0fd41f98359044623c2264c40f1bf90d661e0803504090b261dd83c30a9242f2102c403077e044418c83c301c2156c4ac87cd221222544b68c550372103c2938d9b06920aa400f41b38caa0d62017c31525c600bc3bd901f09921dec991850d211903fe4208848805f320c07f91c705b200d401781b316462cb409a8b25164e2c344208afb1b261b1439287ef1f1635d43288559004d06ce07f802f062a00d48e382d90366088c39a88f121ea27e46c9878b22860b249dc8409040a2bdc5ac8b1d16be1b149f94205840a10065a48b0307a72104a4d42058aba081436289591c1a27141319372840b2d2c58b87251ce506ce8e382d902ba15741028af716b22c740d993f2840b00d41e98b491582081457743d38aba06cc1e98aed15ca21041ca43d3806a075a102c8410409075e2ae831927e6075c378402f806a03fc8e382d907760f0415983c30a92001c2e18319005e088c39a88f121ea27e415d9143081e265c2ae82c8805f0c641e183bf005e05760ae878319aa188469140ff8c4619cc01a91c70fce0b6407f83d3165a285c5738135164a2c9c55c8c77161a0c6457d86c50e4a1fc44e289c3196232d44ac8c2517021c84025855912323e840538107048a0eac10986f914b21bdc41687570de618fc80f86af0ba10f4e33980ff006a471c16c8401144e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bec0af89c50fe21c945864113857a157405287ad0e12067c01a8d9302262b0456186c503ad044e2ae8aa716062c143628112833f00bc5ab9281158e2c241c580e106361bc2072c19f0fce03941dd83c107860efc15982050db21e4c20c803526d6117c21f909b072e510c122846705760c8c1b34205805e0394159843107860f041df80e10842001c18c80350b8610941dd819f0fce10642a4936b08be41c42b0855f062e15642ae8663064623f419282bb040a05847d682a307d2257c4b483cf133a31541658d9b0756213c12288d506de207c85d43259eea029c4c688f4864703841914317805e03941df83c307760f04210841901c210946e98cd11f59081618a85f50c16153468c84f118ae05f2072c02f006a08140728a17164a2cb455c8b2b107a0c6458687ef0e4a27146588c79196a057c85c8ef315f604d4568922f14124f543e08a1d12710b460178b2b001e2c943988a9f064903960178205006a067c1c386d90f2603945ab8b5915824e2441e80e115561fbc1eb89c5160630d416889b71f863a9c0b086630aee17d4274853681cb067c1c387930db2081401a87e707fa03945648a03156e20f413189c502be002455a857702ef027c233849709d205da072c6d90fce039441e859315c24dac58e40e581c200d43f789c5186a31e465a8fc31df615dc3ed83170d460394089856108f6163a1fec02f158e501c58d80e104c6271461a858e870f00bc01a838716ae0fd61fe8b58870f08140178387260612ca1c3c03507fa00bc56380e11636098c4e28323986a3eb2102c02f006a067c3f3868f15ea2bbc57b8ae7107a1fbc4e289cb138632c461a8d05170206f436c879315ca1c949528205087e0e5c84d9443048a119c0538ae2840b2b942408725156616a456588dd021e30b428e894f125a128c2af8e5a837b2b940178aef15ea003c6f58d76833f00bc01a819f08420eec1e083c3077e0acc20181bd0f26081422f831521ea1f0c4b585490aa607ac15490cf05750aa61f584bc840b4dac20c41bd86320f0c201855b077e0eec00384250b8608144ac9109104639aa0cfc02f006a0aa436c8793064606f45928b2d15722cac58f883d02220c643f789c51386057c5c0885315f61c5450c8135136e027c20483a515a205843b7896b1d76071c84a81eb033d06f60178323006a06f45138b5707ea2d620dec323055200d40de8ac90b260e1c57041bd86460aa4200883d006a1fbc4e28c790f2606f488790f4880300d401794071636480465c8262864700bc154803515ea282c5778af715ce2acc5748819107a04443f7865f20ee270c458863f1702487457186d90f2626dc0b0809f1a6616f2154c02f006a0aa41918b25164e1cc45968b2b0eb22a5441e832595a23bc409a8afa864700d4192840116b22d7c7ea8ac90d8a0c8a200c03507fb20f43fc43f595822ccc2ad811114c90c960178b5725022b1c8ed83238632044a154c02f006a2bd45058aef1bd62bc457b8ae715662ba440c800f107a0444417943513ae1fbc8558917138a0c8419283231962267c5488d7705522a3c3a143f382f615348648160837b00bc987883d0ada35f430087eb139a32a48de89c310a630944e58c8d138a31e461a8277123e42e47a689eb043e235c88d8c9705ae21da082c02f16ca2d6457081bd16bd00be0828d43005d015602a8d3d1eed0f9639589a4805f04141f2802e87732c2c194cab515fa05760888a18805f320c082893f005d02d618d89c5138632d45c08dbd06960f5405a80e7111229ec7ac408d88721112017c08d0776170c0ae83c307821574017845f020a0ca410f92b51322211c20c408d811a0572163c6c50fe227146588cb5291a1e147ac408d820a00bc04683b9058e383c57043b9811a04141bace0f16b10b1e0468375020a0b1c7078b5e858f00bc1c48105058e383c59643758e122bda046c02f011a2b6456d8acb15a21b149f98ace82270384378408d806a04140468aef16a64e24592811320be2c0a14ec6b1002607942214113944e00bc2b68b1520b61b34365840f0fe227144e18c35196a0dd46128b810ea63e0423e8cc1014e3e8443788d70496044c427408d820a417c01a8d93011a2c9c5788b05043e157439390a3138a30d465a948d1eb219c47c086dd069502366c98105011a07b401a802f053a0b1c1dc8afa87a7087c3628cb1196a1e7c37c8dbd069611fc1ea8bcd016d0ee610f90a31d6a27144e188b9196a2e042f0834b1f42013c782408d820a0ee482f808c877300d45938af115860e1e5f58850811b00d4082868f053a0b1c0468ab8853b2b9c36f8ae2811b1c9c0178601214627144e58cb1186a32d4682879f004a0a745738ae50aba36ec24080470a5a02342c5429d8e4e428c4e28cb10f3e272c6468cb50d8a087c3c083870df22c34025847f05390e1e39390a3138a32c43cf89cb191a32d436288030f02087c37c8b0d0dee1f04543847f08ea0b54181805d007a23a21bec10914d90b863948418820b320c17093f102090b8628182e1020a0ff4017815d17220df41dc881b17da0b646088cd51faa298c1c38ad915ae2b6c5668ad315621b143208bc2870f00bc082815d17220df41dc82d907fa304440d8fd517da33545318f27070e0f4c190932916e23b2c20484231002183ca5186c31666442456043d39606) (ReplayFast.packedGroup 6 0x10c4003825f13b627544ef89951c2a30944c586fb1dee07fc10c888a837b00bc27282b3083210841e183bb077e0f140708fad12c626b44ed82bb0c92097a0cfc02f0fce0eec2108587260e258c361849f13b610fc1cb84cf2886119a0bbc02f084210dc20181bd0227156c13c4083805e13941e1842106320c9415984190a920eec22f88a50e5207dc0cf82bb0226020c2ac855d0db21e4c3f38176837b17b46ff8402822700bc27284210776001c21285c303b620841de856108f5020e017831909ca0acc2108437086217b4201855b145a26ec7708f4d130e279c0fe8828808300bc022804116462b9c5928b2b161a210c4bb89c502be2bec13b802f00822b9c5958b25008a2c8c4218b0d05a21cb43d68b2d005e2cac4218ae712ee271463c90b91df6285c6f188e51356057c57d89cd1316270c61289cb191a1c9409a8ad1245e0b5c0418a4c808300d401780450082289c5ab868316922bbc58a87ef138a270c4e68c3518f237646128b811316097c40588070e5a1eb41ee8c1916b211f488f8b7303fe163c070843514910106022838b02260af43d6855d037a01041b3c7e30f360c549a087c30a6620ca0dec02f1636501c94081bc822700bc02284e50fde271463c838b07ea057c08986430e4a374c58e8af904be201c424838882271fbc4e28c35196a31e485c83671962009408943678f920d9a1fac02f008a13943f789cd1316270c5c08c25138a30d41c58a3316ca2c6ca038b4f0e4a523477b83cf0b520fd409583951f3207fc2af888a87eb00bc56380e10b1d0f3e0178b4f16ca30942728ef71466464434a8b38871700bc3848af514162bb457b8ae509ca43bc055872509020e544e289c3139a2dcc3b2876306a61f2c61a8c251702262c2c781ff03222394529891c82271fbc4e2948d02250d9e3e386c906cd0e263ab83878f26027a1b3c6c71e9a21e21aec3c7247a1f4c6a58cb2867b0d24669880c864b0f7c0719034862f0f741108fe0859b0f7c2cd4277826a0e2201bc17512d600da102c3d10539075e779886e82271fac4e28c79217232c46be928911ae29746ba831f0f620cf488940e5862e1faa022c02f022610841e083c3008a0af43d680a50aba001c15d854907ae2e6c406404582260f0c1e080e5008a152401a83190bc21f9c0eb845f023a09dc01f85c312ce0b2a0ebc02f083217841e083bb0842067c2ac87c70aba384c33183d70c720aea0cfc72903ee087c5de819f0d921b1c102419fa0ca211a029c3d713ea103c479845a808b044c20182b3078203940cf84190a9200d418c81d708be00bc1e083190f2610840f68315073a203c3839227264e1e843e186b100a6151415d804502be23f449b836f0982091424c8df083af00bc2a484190786156c1dd84210e522ef40eb86c90d8e07dc102c7d50ec644dc7a641f7843e1d941ee8d9883af10641dd83c30ab60cd20cfc1130b860f0c201855b0782152418c93068227383c017811316562cb441e8ae7006a2c9450b80e50fde27144e589c318f232d40af8c8d184a2e0485c8afb026a2b4491787271412376416b88d7033e2c7c2f0804f197a33a474c887701aa0f440f6851902a249648ae419f805e2b9c595883d006a1fbc4e2815f15f604d44e18853184a272c646812b161a00bc3928b2b107a2b9c63c90b9196a285c568922f1412376416b800111ae2a64016911b10ed044e0cf80350226039409581d70bc209dc2b687f1138a07dc0af82cd16b22c0c41e832304090b360cf803501ca075c08982770ada1fc44e281f702be272c6828c3519620b3458e8ae1043e3f6a166c5e10fce04ac41e83230cc615dc2e6863909322be4774854524b507de0178c3519622d5c0fb8b1a84ef1f9c3c986ff087e081a0fbc02f15be47c47ed41d7833e00d40eb81f716b22ccc41e882f274e197c3f789c5138630d463c8cb5184a2e0497e928b192210d44c741f783ae00d408981f7107a1acc92a8b3a83ef075c0cf803502261e4c07286b90fde27144e18c3518f22e0442990b91df607dc59d8fd51e9a0c649d38d1f06b907de13b870721ea0f440fb42778fde271463c8efb2172270c5c08c25186a32c42b68277291a3d3421a82c715a62c3c10f8bbd143a1f52163c7ef1386214c612911b19fd075e017803516722d5c58d94070e4a47420cfc02f15ea2bdc41e8aef14160394095819f138a270c0048b8103ae1f9c2f086630aee0b2c31c8107006a3e8457141d7805e2bd457b883d10320e545724113822600d4072812b03ae1784163800f059a289c5ac883d0fde3bc44e28b0300120812166c0e5022600d40eb82c70bc21f9c0958041023a00fc1658323107a0b3458e43238fde1ae418bc00913890b1e01785e10fce2d745ab9281058e047458d803f27e60b2e33185770ba10b1e0178b57146617843088adf058e1e0458482058cc615dc31c41d783ae0fd40eb800f022603940208205107a0c541ce880f16be3f54981932708121ac43628319132e2c2a102c00f13ae0f443834041801e15b43f889c51962010451a923283af00bc089928123b600d40178b57280e2c6c0dec7250d42098a089caf7005e2bd441e8113033f00d43f74113938a32c40de40e5805e039415e87090f5a0294089842107860efc00382bb01c20f5c551880c822700bc07280a50e12044c5928b2b1262)) (q (ReplayFast.packedGroup 6 0x3a0c7c02f15b22d5c2b886130ada22fc5818d730eae063c0074025805e009426d800101d2071c3f789c518f20e2c40343d3870e16b43b7896b08360a5c4c1438b8eae003c3b28763070e15b45808a0f0fda27144e189cd1bb230945c0898b086a239465e81ff1239071e01784db008200042b880e90c222b7c8f88b090fda2714658838b0cfa389c3e4928108de071c1c380d512d6187c2d2438b805e1fb44e28cb5161228cc3ab838707150ede10c86e706730ce454c895887172d743ad831900b90096000802501d10e2635b906d0d76129c2aa81eb092a0afe84385a6831f027c2c287a90cd20afa012c0410c2615b43f689c518f200940af8807008215c43ab800f0db21e4c3a6809f20822b342d28d930cd5009601787ed138a32c465a8025138630944e58c8d15be47c458d8a1d031e0e2c5638835150e4f541c483af1c4e27f4427847f055e21ba1c5c02f0c2607b483685410c7e19a474c8db300260f4492c8b0887132a1c158862d03ed063e74c819119d10006000818f06ef00bc5ab81fd0fde00bc5bb8b56831f00bc000818f16ca164c007802f1cfe2d920c7c18f0fdd0cd6362831517921d0c3c5827d0a1e0c2484a84c285cb15d43f3879317561bfc21f913f25263a0c2e8418f831e0b9400043318eae003c698879324ea24cc1044325939a262c4e18c25138a31e440383038eae01da172c9c518f20a8e0fe880684c3214c61285630caa3cd464b911b0e3a10f20c7c7ef005e4ea401789c3170200040748c25086a32f44e6898b138a255c658831904c228cc02082a3169e1914636849d1b6610248f9878b05ca2ce43f38397087e02bc58d8fc1064a0c0c34d818f031a2fd2192c02f0f1610fc65882210e4227f45ae843d07a21bfc28c819500250c0e23c8857123a22a429281670bf90b96612864510a6158c51e82e508aa1282151c02f13862e046128435197a27144cf8cb1063228cc12c80b30606403c151877125022d7437b89591f9e08642b183a91176235443d828709a21d0a181c02f0d1e270c58d879705ca2ce417a85751e821672172c8b5033d0986130800085bf270c2b186551b3e29d2130c02f275200bc3ab80b3169e191418a87ed093a27343c5898b0f7e151434b40b3805e0c5487a87c516361e2c8a18725041a1fb46a88b08800303a40008b59016615b40178d7316ad06f60f69259067d06e64298c250ac606f40dc8a00816715b4020802f16ae003c36c87570f262b6445f8b030e9a132c3f689c518f23bec4db8585139a262c4e18c2512ae1cb451380b31692191424e925718da17f438e8c19036a151c21e40b3805e2d5c007872d201e2c540cf8b330bb208949498e3f0025000601780e9008202cc5b2860d1ae600bc5b28ae121422714658928716be1b643c987570e9a132c63c8a09217228dc77d887311da272c646821f0b06415458e90a1138a32c463c8a0921723bec42b88a910de255c65a88bf043e2874023803d0002071c1d4859e8167098405982d78ada35ca168ce2f252502ce017826101d2184456f91f10cfa1fb42ca87c70f921b1436486c7138a11bc0e389fd05ae00bc06a86110fda270c61289c5121a0b4405942d7805e11fc58d42d1805e18443f689c31702309402082a305a22d3c3228cbd14e90b46017868f201e169c58d819f05e902ce0178191146621cc46b88d91236273c1f180b3081e0edc41382df0511017e02f84ff09f21be488187c70d921b1c2cf85ff114e02cc42742618eae03a4020856d0fda27144e189cd196231e465a8c251702262c01282d1001e1d643b2876302be3bec21a86d911ca09845668793197a16140fc807b150a247412b84090a32004c16b81ff15ad0b5e567819f15a61c5c94981e51d06074a130c7650fda271463c8efb0ec621cc476830310de23943ac89c3170230944e58c8d043e098465e8249123a0ea432c8a7485a300bc3f689c5196232d401289c3170230948f88319197a0b4426d8b4f00ba19143ad84ff14ea1f1c37c42d1805e1fb44e28cb519d23a640c882b7138630945c08cbd086a2b7c4e58c8d0eae07dc58d875b09fe13f40cf8b5d150a043c59c879323e62b1c3f38225029907de0178cb51962160c3b4887310de1b14476905516362874023803d00ba0f4c47040e995de03a40fb802f1ae62bd213cc55304ef07ac15440e9805e03a457a81fd8eae4cec00741f78e4a2b92074c02f01d22bbc56590a113861c9c57b8af51ae600bc5c08c2515de2bd43ab800f0eb21e4c04f8ae31b26076e2078a110e8d03a60178aef15961c9c57a8d73005e2bbc56590a1194a1c9c57b8a0b15ea010400787590eca1d8c1a980e909b62bb453c86451d4103a601787930eae273465489c314162bd42c1868f15ca067c57487e7044a03a41ed818f03222b8c3ef814d156503a653c85eb008e03a20decc25033e21ac79a40e9939a32a44e18c2511ca21bc456888d292203a20cfc853184a158c5008f35223600b4172843c82ef170c18c88e081070f7411090c2808b0cc44e24041806a01041e1804507820eec20c8083057a1eb42ae85c3066a0d9c22f4083805e01142728041056610dc1e1854908420f0418c808302ee16a43f3819f0ab21f1c2b0855f037a04ac1ce81db0db21e4c84d8377072e09143ab84670e1e0aec4ed8e15014d076e01783bb0842) (ReplayFast.packedGroup 6 0x1d4274861f002d03a6322832481cf086419c40b58ec635ca059c61b0ede18ca037c03707924adc358837b09ce17c202fc5d912d618a40f583eb05a21aea02ec707094a4252001d39500e90006017800100062d5c341883d06e9000e01780010166000c3d684e4800700bc059800100821e4c001831521ea164c3cb87c312d61dc441e80690aa607ac1548b1b23e61c943f889c317024794025c39d00de203a001c0b300021eb43c986d9008215b4001883d15ee2b8458e804b161626dc807805d16760fdc3f382250bb2087c41e8a37214627144e58cb1196a323450e805f0d9242fc1e883dd037a039c564405fa146271465a8cb1043e2a5437c8805055501763d687930db220f458589b7201e087c51b90a3138a272c6588cb5191a287402e87c90d9242fc1a583dd100a03540738e27159211bc51d405da14627144ab8cb5196220f4585821f0f261b6454a86f91b921d5c4028765038e1d341a3834f0ac6132c18e831f0bfe062443f404b82be2f52001c02f01661eb40208af523e200bc3088adf0db22d943c98b1b009e000c3f3856f044a17640258b09136e403c1e9805d1c0a2b1c25280e880bb27146588cb512ae017437b8e270f9211bc422834a80bb00bc519831900be0172025c02f074e28cc2c190a3138a272c6588cb5191a28747c0804b0f8e1b2407391f30169039e02393d5058a4152001c02f16361e4c36c872d0b062ce485189c51396270c6588cb5191a214c50e8105161226dc80781870f9242fc1a583d101aa000c1c3896b02ea4dd2001c02f03221f1c01686c91466195450c901714f6222448a80e707c62a1c1808002830f428c4e18853139632344e28cb1152a1be4025875705620e1c13484b11dd904160178b1b1672428c4e18853139632344e28cb514660c6c7c0834b01aa0414309804b0f8e061c56385e703da129483685a702a219a40ebd3d90929061e01687c1150e364416a8a8c8097428c4e28cb1152a1be427f804a820b428c4e18853184a272c64686550ac60bac80b802d04b610444d5882d1fb21e42059c0b3030e0d9c0178001030e02cc9db86810e12075c4218b4b020a2b5a0ebc02f01661c240008187276e1a0418d82bd16ba2b7c16c802f112e19ea0c3ce0f016504164fa8c310e9102f612283aa816700bc00084e5016620f457b852f020a1fc458e831916be1b1451b89c5138632c465a895917021c847848e651b923d9c1098219075609141b7885d081202f4407884f03ae2b22074d095037902ce017928116ba02cc9d480e8825f04440d940e9805e00045b28af509ca010407487570fe200bc57a8319138a270c658895917021bdc2ac821307560914129818f10ba1f9c2ec9293285103a60178319062a1a3c87a87c50f16450c3cb820d161247cc3f8802f138a270c4ac8c25170220b47d0863f020e16ac59c82f5135d02ce0178af500822b7c8f88611152a00bc56f875b0eba1fc4025c02f146627144e589c3196a32340fb83190c9a33a2000c0010f5a00bc02587f916ad012e02580011ace1eb412f404b80021c24020804b06ce00bc3d69281057a029458480b30ac64ad460a40b3805e195c59c404b805e00043848adf009602cc9db8b0881670f54431404b805e184438487ad250247c456f90a1138a32c437c8cb513862d7433e875d0eb628cc15e80410b06215c437888f12520c646748fcf11c202dc24283a904921f02012cb81184a103c6358828800300bc0748041000200945b28b59146e012c5a88b1d0e4a25dc4e289cb138632c463c815f191a2e0485c8efb161602cc2c98b5f1e121b141778e6508ea0c644ac88d7042608641d589cf017f091405e885c816700bc5b28b5921721c9451b8ae1020a087c504887311da415405f9276809700bc0128b5916ca000407480410c262c7439287ed138a057c9428b0b16be227402540698bb20b92025c793030e11ac2c281f90d2214da012c02506ee009400080e9009602cc3f789c518f2201c18a8757001e49d40c385571a61012e01780e900020094059825900822d3c18187ef138a270c0258cb1133e30945c08b1b0e4a00bc21a8ef700d22c24097824f870e0f4c30f896a825f00bc9408b5d0dee1bd439081c3043211d423f891d11a62504143814a80d3103c0538ca31aba01a2025c02f0002009407480b306062d3c0208571138a270c6128b8116361c9401784351dee32d43ab87e70b520c64519825900962c241c38b5d0eb6070c02e80870426086446283ab049e094c128885d06de0dec08384090bae129c7ca913e809710d465a8cb116fa103c6518a85025e21dc390875b0096235a181c02f01d20c6418a8b4f00822ce48c887ef1f1627144e189cd161230945c08853290a262c21a88250f160c0c1c58b1b207602fc39283ae817f0e1c3b7896b212a187c0f380be875f00bc6588a3325022d7437b8959038608642b38c92871700bc59c8ac70ffa150c79440b381660afe0fe8e7e816700bc02086130ae22c6c05987250eae1fb44e289c3196232d46128b8110a610d465e838b0fce198c2ec82e50aea0a542e890d31e820afa1c5c02f16361c9418c8a3304b22ce40c78245075e0eac12782131182231450e834b1096021c32e9016831f00bc3fe86ef06dd00960178041000203a4012818f09b62c0c2b6802f16ae35cc0e3c757070e))) (q (q (ReplayFast.packedGroup 6 0x19540308083057626dc807811d08be10640bb847f25ee201a0bbc563220e0c641ba821f1fc20f7c18b843111ca235c4738a7b022a05dc4c888c711de389c82a834b08de011c06a8a3b077d05de2b18655184a214c79a871d1d3e14a42dd411d8f260c5487a87c304f225aa030c7930db21cb420183bb06ea1d5c0fe845f043e018415d89b703f21d3480780f520820c642d280d504c2336a073c01b00020f041dd83750082023415d815f07ae23f406e8fe10426087c26740dd8f261b641dd83750eae07f43a7845f04fa27d420788ef121649ca046c613020901b6807831307d2023201ec001056601b400083c107760dd421280070b8600f405bc45f250e2ec44ee8dd2807b010400d8225000202dc15d86b1010e1f9c1e0843107760dd494289e711fa0c5c2ec856f00ba0efc20c83191ec2284420a803d07be0374506403d97a200f44d08334816f1f9c020801b0bb215bc00083c106ea1fcc01289d4810f1f9c02085d90c26198c2e68389059501b60438041003617642b7800107820eec01580b70576017c11280690db21e4c03640b78ade0dd41eb8fe1043e01a422f40878082006c2ec856f00020f041dd83750eae00ac11280690db21e4c22f8061057601b62c2807100f626dc9498e1b032a403c21d86ba80c3087c61b402b8bb215bc3098663049e1aec3f3860b2926174200dc0010782018401587ad0632170c2128007003610dc1ba82bd05b2100c2b188df129205dc4d1894d13aa33cc406815b07a20f5c20383cb174e09f43c587408057000403087ad0b861eb4003837507820af418c802b07790186073800100da100c2f683fd056610dc1e083bb06ea10c40208583023a0aec0cd80b3084a170c04389e913ce265447988eb18f212c485c8de31df6018442b88d71256223c1db86fb06322564a18834b016e12142578f28810f00040208375086e0acc1fe806d0bda100c1e0811d0576066c05985c3084a0eec21885830e3a20943c682e113b627744ca88f313460c6474f88e30fc213e443d8881010e15942b38889128e236442782191b361bec1a38a1307ba0f7c3a180b7218e375a170c2b307fa17b4412804106ea10dc201811d05760f040cd80b3084a10c474f886c81cf000403684030bda0ff4159843707820eec1ba84310082047415d819b016610942e180e713b627544ca8c251cca1c7441282190f1a0c6474f88e1123a159448240e787760f041ba80410806066c0598425253e170c21884b11bc63bec46b82e113d2279c4ca80e71cc90b861ba83bb1bc60f040208403033602cc212929f08623bec0fbc4e511ad02ce396870f13aa30944149347081203d405985630989066e1dd837508621d5c0038759038e1b643c985630e9a132c2fc897b12ae253447589e713be1c744128efb03ee26ac6b08790823b0ff4159808389820f02036c0010776020c03680bf85c2117a036c00100820eec041843705660ff426484db057601b42e1842507820dd42188319083202fc322880728760ef472f89db0f1e1e342b5856911fa261c4f388f31422003410c834707ba29c205fc41906320dd4218819b13b627544ef899511e638544718c25142202fc08e845907ba321208ec37507be3bcc19e8cdd077e0354109839d0bba0eac197811d04a6094489f445989e2235c32784f8817f11fc2a586fb1166084c10c8459017d13e6435897f10ed13c63f38829104a10243c5886b072e10fc46b92f302fa13cca1c44e59dee21b441288270c9e174a036c7e70db21e4c5d5824f1a060b841cb86b100e2117c18a86ff24ea01b489f44db80020f041dd837502be23f43f989db11e62fa44fa8213099f117c05ec0bd014d13261dd837505c2068c22f44c181420dd2041c3fd00020acc21b8083000e10942e1800107820eec1ba8431008213044ed89d5132a385461292871cca3b1c22f821304320c6450888e108a202fc322943b0ad61c743c6800c817f16a42c1800b017e0eaa260c0010776066e6e983748107000402083bb07fa0acc21b83c106ea130412786450336201c72f89db13aa279c041899508321e4c3968375086220a426287c70dee00f410f818508be25ac87a44c5924a29d40da85fa807b26546e486f70dea21bc10c8475075200f4471419b86ea1e4c36c83bb0eae068c0fc858500f61d3422f84cb043e06541e88cdd10161f2c83a41958db21f9c0cd87230d1a1c5c89f86b10329130600087e705660f041ba82bb02be23f484d8245014d068e18a8330805f00bc0d144bd805e18ea226c02f089912ce017857a896300bc2f442f5805e0bd2250c02f171512760178772890700bca564481805e20c20cec02f033911ee017940688f300bc8ed4467805e3c3222dc02f2735114e0179280887300bc3414423805e4792210c02f25ad101e0178680880b00bc8c84401805e1e8a1fec02f09c90fd601787fa87c700bc8f943d5805e13121e9c02f0c21091e0178246879300bc86943af805e28ca1bbc02f16b90dd60178420869f00bc57a4341805e2b1a19cc02f16550c960178b4e860700bc5b24301805e2c6a172c02f16710b16017863c856300bc20342ab805e1e22154c02f16ad0a460178ade850f00bc58441f78eca377a0c4c02f16ae1a0c40341878ae2184c2fa41058ae200dc0598341002d02ce0598037212a48f41e4829125e6) (ReplayFast.packedGroup 6 0x39e027829106022a4c36887e71a0645648b58f9709320b0c03a94971a5211bc6c683410bba079c07c803f02a1020e2048a930da20c5488083e3212a020c1c5839d0271020e54986d122021f9c1cb843f0219014e00f834f06060ebc00086d107fa014c19c87ef138a270c612885301060014143807701960ddc172840508f2091c97e871d223621ec18c92bf022a50c4427408387fa1fbc4e18853170230944e2833906060ebc368809f06ee020c1438435063202dc1728479048e50c407780b9a57e233205bc7e714fe0dec05b4083938630942098027197e0b92013c577004d014e00f830307fa00043f789c3184a014c0028077010e0a1a029c57100022a4c3688315220200f430f804105ca32fc317828680831f9c6818a7f06f6244c009401f87fa02e400f87ef138a02ac61a8b2d146e01b457b401f8002007c041807701721b441fe87ef138a31e40658041165a2bdc5af8fd508ae202c403875f06760adc1d9895880831fbc020805315cd01063f780dd0d72010206ecb2700722cd2065c7e71a062724358825d012a19e405b40b987fa007c00086d115261fbc4e28c7900ee020c84a88070eae254c36a82031b5d02ae4e6898b1952270c6128ca50c8a1ebc412871d16e607fc806843d035a1eaa043c571010e254c673861f0c5d021e4e492f32795020e000801f00ee0ff400287ef07ea088c507808280ef25744e88f06803f000436883fd003e1fbc4e289c3139a30d463c8b8110a6262c03b8b2d15ee164c5c2880b100e37641ee92c116be2c2c3ab875f061602ac04390d1064502ae51b8fd516764f1c95f94311539021e1fe81af016d01de00087ef139a262c4e18c25062a1b44074809f010e04d435c80ab00721d5c18580770c7e02dc59a804115d102de68185770d62004c0bd85f10c1620ac28382c4810f1fbc4e28c79016e2b8c8258086816f271465a8c0f0105027e3c9876b013e2074783401f862a000436883fd152644043cb87ef138a270c63c8b81003e2bdc0af8b0b212a201c3ab86d505ba4bcc079898102e2102463d80d2803f1fbc0c2800115261b44074861f007a021c00f81750e5e1674317860b08ca17044b940878fde270c61289c518f21ae40418ae315e2104c5be821102661a72041c9c502be0104582403d8da21e4c01e406180c227a44f3896300db434400440618c8a209403b878b049a261a02fc33902be2bea02ec0370be213a427392f30d69014e01c8ae8808327144e18c79184a3bec822813303ed00f63b58254803f05d430f85388037187c30d807480030004707801a8003007c00082b3003600041e083bb008202fc18c803d0576047402e80b70b8601841df812f080500f6000806d01ba100a015c9b70699007e00082b300361a3c1e083bb008200f4015805f0806014c15d801f08be013c04381ed094a020c84a8313088a493435891430b9d021e20c821f0632100c2b1865508620efc02381111bfa042c0d99049200e105c53d8e008107403c0f684a5212a01d40f480cb0e89007e18c82bb0ac60eec1ba81fd023a017421285c3077e199c69088df103e105c110821913461d0400f84d11791014e000805f0806158c32a83c107760dd4218806d08be014c041406d80020f0400d804b0081017e00d800107820eec1ba80410ade08943f380b905761ac405b845f043e106418c805f000e10942e19287133631541a383d1037a0efc1d2804708820bfc42c405f8bb2089435887e70f26017c0a6806d0b0a4a4c04340b78082089435887e70bb215bc02e8575016e021c2e886250c52125484385a2816f0c5494980b71a6d02e62d4800107820eec1ba84310636057c1eb88c911fa037422f821f13ea106447a88ef1762242c7328a1d081e3e840538ea5076202e4124824b02c6212c42a889311b204641448047054a09a206ec00106ea0f040af88fd0fce010400d85d90ade3e840538107048a17441d59293298235149bc40b78aaa3f12043cc5f0d761adc0f581e50aaa004c84a807505160d72041c31b191627d2015c01b00020f041dd8375086201042b886130056001c21285c3010e100c030845f043e4a1c20c804f1322266c5c0885318aa2fa415d86ed0632441c1a585650ace035404183bf022209bc04540838bce07b4252815103ae169a030c0010036021c20180410c2615c41e0831500960aec3769143142a143c3e182ab0aa60b0435883090025012e18c831506ea057c20788fd06de0dc45d78245020e0efc1d585e7094a4a64692912c8057010400d86130ae200041e083bb06ea00ac04684030576057c464896d08320374025845f043e27d447a8bb10dee389c50e87c70d9211bc03085e70b39018620c8403077e011c0168d9104ca09a408582d50019012e3c986d900020dd41e0815f11fa006c0208a3f243a012c1df403d80020acc01e840300c200041e0843107760dd4212928513ce23f400383170b8602dc32a85631e6a1e2c04182bb02ee117c10f92871fc234844c883df063a0c7c492829f0bf102de00d804100020f041dd8375084a4a1447e80070b8615c430980e705761bb48a180b702ef006c00083c10082017418a90f5077e143c1558715212a0b0420483090985039e1e0837506361fcc4ed89d51ea6238a030c001007a0acc39680010806006c1e083bb06ea010436c879301ce)) (q (ReplayFast.packedGroup 6 0x2cb40f280e10c3a23bc48580530bae129c0408409198a0ec479680af05060a14465855f1871020622281d3032e05e41588251044d014e3688d030fce29fc00981070e3e09140544021800a00840298ae9069e20f4571800101062bc40428ab301021fba042cae9069e20f45058001008a2b9c40c87ef042227144e18c3518f23094429928b223633fc207878f1795014e1a7883d00021b4434785a900822acc3f789c3184a2e041a7883d15c6364c2078a53180100860108004808315dc3f385e100a500860008083004201041438085067211e418080bd0682030c14889ad0841030e3958992817b0104000802105ca020c143808506720c0423c837701160a446fb89c5186a32d47ac8f81013f379c6f6847d0765022e180828706360004041837705ca0ebc37182590e0e0f8c1e890cb011623f44b6818f1f4200b412281170756084c6de88ef12164ad436586cd17b9022e18d8cb5121a50c495f8dbd076221541538ff2810b0b9400086d11526184c1808051068202147028291220207ac90e85411206252c043863f0cd23ca48a1801309324982043c61315261b4488081eb0a820c542b881a10c1617d4222816f08ca38ea042c00100a20d04172808193862e0490e40518c2615c40f6906d02d215cc9e485410cd236bc25582011f5d010641e8c59008220f40108001010630d463c815f00be302c77d8b0523362bf41a190450fde235c16389c30102021461284f8808320f462c8001008a184c2b8883d0042020c65a815f181e2be45828afd0fde270c5c088531b2650c40208acd156a475c137912901ae022a022c6130ae241b40b486691429010641e89c3184a2bf474f885317022be40418b0515261b4418a9101008206140f58ab523ae1c541b9826f048a13e47648d1309ad008600080830da21f9c331857700420a1c18083e3008a23bc65a8b81138a3e840538df7020e091414885d722b2144c1d584a727d2450c11a822b02f205842f9404580020c0403183390da2340c2bb87e7008a37dc148831514fe004c19f81e50682067430e821307a211140288e20808b0c6c18085770cc61f9c34789cb138634146128b811f42029c08382450596175c8ac80450bc212643c5914305220d0441681a90e56011c125851f0a9d008641e802118b1014ea19803f05950086000868f00c6021c41e80530da2340c2bb87e70b5231e465a815f0686411477d8c0f15f2215c46b88e50fde22bc4e589c3139a34146128b811952524465e84f9086a21ac0108059104a1024534809f159a1cac83184bf156a11bc19f8d451f71027e28983152202203c0f58d6d0289021e41e805f18b1018e33187e70c2641b42ec905d0aea0b2c35d80c303d6018a029c5a90002020c3478377160a20f4029408392ba1dac3cc86be80c34b34673405382be279c47e831b081e0d6c5088ef9004101163318315008a07b42f0839d0d764d4c0b04045809a0d0413a82130d4501060b482dd279100f630985710aa6199496685f519ce1364096401f9616057c57b40058082007c00283c30aba10dc159864506ea0f041fe8001008a01dc2128007007a1c3ca1d8e5f286e0c7418f89d50f1a1e3c4f384d3001a249441481b52111011600f80050786010421b82b3078210c41ba80010da20ff418a8319007a1dac030403d8aba19141ba8425000e50ec76e8739286d001600f804100022a4c21b82b30c8a0dd41e083fd007a001403b82bb084a001c84a943b1cbe1e2c4f38829008a100c18c87e0808b102454986d10fce340c1cb91590aae0b0c03a88cf079605c40b68c56807b10dc32283c106ea0c5437283190576020c201803d084a001c3f0943a8083007c1ba843700820f0c15983c100021b441fe8045000a0aec03b80cb000e100c2f6870f0ab643844ed89d513be258c4758c25131637b46bd911b0e3a19dc4a1404586ea10dc1e183c100021b44371809f000e1c3c4ed89df12c638544c58045016e100c18c8d8121c2249c5c3404587820dd415d8c37042602f2020c001003e0acc1fe8041000a01dc04382ba808315c40008a9307820dd43688315220200f430f80410bda028431782ba8083000454986d12202187c2b88040803f0ff4000801f15da2d44029804500ee2d2c3f78325144627144e180e998f230945c088071df6344c21a8cbd10d621dc32c882481cf344c403404594460c9457680e7164615743f7804508ad039e511832515da000458987ef063227144e1815f184a2e044298b01086a32f40418b31033e158c64b88b728624afc649408395261b4488083150fce340c53f801303be4932029c01f16a2288c1928aed00021b441fe805316461fbc4e289c318f2057c6128b8110a63bec580808300ee032c5a58b312826411488d843519fd020e19287ef138a057c5808b2318f23bec4e18b81184a288c368809f169602dc8228b31282610d41634053803e2d441fe800100a6001403b80871601014e2b880011526288c1928aed0da20c54880803d030a187c5a587ef138a270c63c815f184a2e048228b01197a05d4317860b0c7e13c200fc3fd003e0ebc181805301060ce43f782f71091020e00f830300a6191400086d107fa2a4c18087ef1396270c6828c251702214c636882508121e2c041800505220a1c395909501ce0b9451e84990e3218dc3e988cf078d) (ReplayFast.packedGroup 6 0x25c54980030c5202843ab89d707a2112422187b903a24b32050c6d51b5e12ac1da400399ce000a025c001000a015401e801503522a4c3689101030a02841e0804b0565028612c8d930002020c02a80110142034441e8a3715ee2cec58e8b5f15922c2c06285630222102c0af83d711fa25b443e80a9214a232c3668c8b03f5028602a87ef138a270c5c080cb003e01543f789c31702032c61289c518f21ae40008083002201143c590f50eae275c94d886b01cd011679a8b7d15f900560f28a930da2179c00a87970e0e4e3488040158bce025402780451e06005442f81690d321b548928bd2808b179c3688bdb008a073c0f4403d800a000454980550da2004405780c3014242544a98ce70c5207ac92c803d00261ee4966863f0a7a39147d787d3119e0f1c20480e101de03341e083bf01c6100a077caf716762b24071c563063237f2066c0cd107a0c641a740e181c2270c3f782b3077e3ed420140e1984a2e0466c40a18186000402a8005002202bc1d280a101ae036e159845f077e0aec2cb840281af364c068883d15ee2c745708ac916160ccc70240d186060f8c06640a180aa0044002800101a21fbc22683c105660aec2018655014103464e289c318f22e040658a150eae339c40481eb07a221d422140cb86060f8c21140c3800201540028011015e450c54986d10f2e0c5488090f50f8618a40f587570aa6004c2fb827704a61aec6c98faf0756117424c82130b4a03544da84090186032c06280cd0782012e15d804b080503161818af71766031458540cd907a0b9478883408197033422640c3938a270c65a8b8110a6353c5d98eed15d102be8a180af0fa21a640b49394815f450c3688719015e14f42fb40af8bce07b476985c9008a154c44c92f0810f0f0404382ba808b1b4402286ba80ab000444d8011000a030c065809500aa02bc1e183bf06ea0f0455380e105763f0c1ff896300ee276c00383a5040a2032057c001000a004406180cb00aa02bc1818af7165a2c742ae8ac9154e264c585872b07fe2b8202ac0db00a902be00080c30dc602bc505834f15ca2b9c41e855d0fde115c04d89c51386064461a8c790012161c828880714f20adc19382db0d9a3062057c00101960254061889b01a21ac41ff80af074a0a741e8809b06020ce414883e50681026e41e809a81a3000406580c300da0a1c180833901a2036c1a080d707ca0a4206bc0e10aba035a06dc77d0cde02543f386d10f6e1784769820709261ecc694871b087e3c0a068c0010196030c036830106721574143831b00aa0d0407080d1138a37dc14880d7935a1622068c0e1186a32d42c580d10d4501b641e909d0fde283c0368afa80ab19bc0f280950fce178410386bb22d20152065c0c311361f9c36880132706315ca008a7f0c123ee2061c89b0fce1b44549856f0186450c00987f70e360c3453f948302d20e9422d40c38bb215bc3f386d103ca19bc35d85d1201e01140e692f080db271461a806c817b425413540af8cde07942f0811f24b61aec0e98555033212f2056c66f03ca176449186bb09124932043c3c313b20dd2022c62917b500f61d2844880432c2c5648aa71659004600280010042004415983c106ea000400282bb06360f5c04381a9083200f430986190786339c02284031f96156c06d80e306ea0aec1eb831b0862020c0038425101a276c4ea89631f22238c4859051128901160b0837502be23f43f380450d5e0daa01ec01106ea0f0415d815f11fa0acc01e83bf000a021c056921d080502b6334837507820aec0af88fd07ae0c6c00086d10fce15dc02285d9078603841a488ef0106079448586bd1d4a1554207815b095a4fa42f94045909a0b2a01ec011000a021c15980010da2010401e81e3008a19a41ba83c10576057c47e851b0aaa029c12280ad0f66182c2fa816f039214149a78074815b227c31b408780220aec0008005010e18646738a14810f450c00883750782057c47e82b30002021c1df921d014e2044201408780220dd41e0815f12da23f415980010da200140208045080600f41e1855b014e09147d7849920ce02b42d84011800200140108010807b1f442be85711a8a11c436887d10d9d0086010803d015e02140f28669083a05ec1f981d3024a4bca042d143010e07ac04240af80421b440f68087015e18545cf8160815f05ec33486ed0a3617cc3e8820d073d021e8a18063010b339c3dd87bd0aaa529a031c61907d6014e2a081dc80a3144c84a8706807b008454985710c26014401e90950dda1ac48a1801307320c341d2844080431b443f386630aee340c01089c900a605ec376826d0c321e4c3b5816480a71b4444c825c804300843688d030aee198c3f38a7f002605ec37685f10c3205842829334804315dc3f386130bb24ce42ce40118042014c59d830315ee2c2c0af89c512da23f41eb8ba100020014041806315922c747028ae1022200440548b2d048a021c31f86691e52020624c8fae80c70084000800501062d7c0298b3b06062bdc585815f138a23f41eb8ba1146e01145968fd5163a37dc570880f08123cb486582450756084c5f488ef12164ad41d886cb0d9a0a0c465405380420c0c57b8b0b02be271447e83d7174228dc00086d1000a1f9c33185771a06010458e804d1592381457083150b2629fc0318b5f0026)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac34785b3016a2c2c58e8ae116762b242b183211bba04442e580470ca644a48538e0a816b214c5c08c2501d20ca2055c7ed139a262c4e188531702271463c8ca501d61cb407882f90156201c2988ea1016a28dc5858b3b0eca38f434d83210c8e2ffa078cb311626067c5a840698f5a01a4079875701e215b46b9883d16b22cb458e8ae1260637dc46189c481e300044b587e70f261b6453f8d03087e0e5c78a8013288603c462d40f380d21eb4075933b01e620f41ac40f381d61eb4034933b0ada1cb43f689c5138630d46128b8101e6157408780f916b20e5458e410f95f22eb458140f3965a03a457d40ef87fa2cb40558b2280d300043d680690eae25ac3b8809101fa15b433f83fd1ae501a63c98069000215bc3f386d90bb61d3c4c488cf0e2d01a62b786d9062a01a46818d3124ea155a075c2bd01de007408781150eae25ac07583cd05ae0ff441e81eb0c321b0458e8ae1260603cc5644115800203bc00e810f0ada1fc44e28c350f260af436c872d0e9a1d3c23584e11b16519c88a836301aa045441e87f113862e0461289c5186a03a49704115a6064f92087c593107a1fbc4e28c79221e4cea00ec0010f2615c408680730ede25ac3b8911501fa187c53184611026169479b81eb2472007414d82f30b2101ce00086d900e61d3c2358d8b28ce470407e828f011d043600087930217024487a40ef818e03ba07cc7ed13862e0461280e881e7151408740ef80021e4c43240eb94c60002074c32103b5031e00085770fce1e4c36c8a7f087e2eac1cb913f28ce3a0c0bc80c681c700042bb87e70f261b64343839713110326000857d04520322039c5710db201cc30d817e81c30004368935481b70584334849081af079433485bc81a31eb43ab800f1a5e5272066c6d10571032e1fe8ac9157e32fc55d40c58aba2a82061c0012162201c9ee875707a21b540a040bd89660c0205dc5d90002398ca1685b30fca19b46348a97187a0fe41898c0318860484809812323a6279205cc00103da0e4c2f08156815f302c50b40a98fb613a4a3340a38ae2184c05180010c2615c40f583fb01fa069c2d2832d12f1028e0008ce7285e1b543eb86d70c6232bc2d2870117c1027e0008ce7222a01d4162823915164d5438687d726e214e2045c02112a9021e00083930bba256a03cc0010ae2184c0c384e909c21a7c79b877124be3de4047407797f64872036c3210fda27144e18f5312b101562078321184a2e046d98a531946015202fc021101635347e1405594221982028c61912d5012e06c80a2806b1d5c633800e8063000407d84d50c3e186c3894021866e000200fc195052e099a00ac1b10b8d00466778a1680071bb44098012800300d40018709000200540088e0f08060dd415e85ed0f361f8c9db916b0576126400f40118022383c001401f868a3baa008c01500060af400080110fc60d9c25083010522252c9414011802a000c38487ad057a4edc1b380110fde1fc44218fc715ad005616c80028023271465a815f181e2c045828afd000b190405d40038022015400188b9003e0acc57b8b3b165a0014564842b163a0444490899312d216dc45084b71275001600f830315ee004402a800311720c6459682b3059a28dc00a83a700020014028807715c22d7c58e872b1bee416c4e286cd00961d8423b401f80060154008801f00420f041df83c30062100a010c021107a0d3c172833900620d02010c8b900421fbc35c8655138a270c4ab8c2510a6325c130911b0e3a286477684550172247200fc015074e004402a800311720014000805100ee007c1ba843107820f0c2018007084a0c6432a8419059a01e402588fd12da279c50c802d2076045c02f86cd01d63be420a882c80bf238c983897b13b611f42fd880d02ce0f741ab404b98f24afc23b83dd1019007e45c801f075e0d3c172833905220ddc18c865506021cac6fb905b138a272c4e186cb0d9a30d465a89571702214c3a987e9261222dc01688850766212c48e8ef90496105476b827f05cd007e095883d0fde1ae419189c513862b9c0748b26802b000c02a8011003e021c00a8d93117200f43f78021138a270c32a826118f22e044f88807019500f641e80d0803f0004041801100aa000c00f803d06060acc57b8ae11616057c4e28df7163900f60958d93117200f41ba84310782106422f82bb0786100c21283d7081e195451290cb059a258c4798f9120a20bc201ec8b9007a0ebc1a7828706020b9419c829106ee0dfc6fb403d907a0c8c0368ae6803f000400280831b26004402a800311721c1c40783d10812007c1818af716762cb45858b5f163a057c47e8f2d048a0eac109834711de23dc48592b5188249cc140809e803f000418a839d04e6203c204870707a209640418d931172007c01e837508620f0420c82bb0786100c187842502be432c47e896d13ce14fc053903b105a1b3417188ca807b20f401e8338803f203c20480010106007c1ba8403000e177a00fc12b11721fbc4e2801f064600f6045834e804322e42018ae915764c9458f401f80be2b9a00ac30300422bda001c00115260154002803d03ca005400183ff083a02f2001c001000a004402a803d002a012c06d8001000a004402a803d002a012c1d280d70fde27144e18c251702032c001878b008a007a001c1e5012a) (ReplayFast.packedGroup 6 0x1c9413189c3184a2e04013855d06421794074402785520c0413189c3170230943928303004e1a3c02a80e90d8a01b2013c2a906720c0413189c3184a0c0c1928413004e0c9461282a906060ebc1728405199e02c497e841080f3000401d82a906060a1c18087250fda27144e18cb1184a2e041f18829104e18fc3c581190ae203c4092868f0b66184c03c834106ee3b1c237859d243a0bd2092c30305521c943f689c3184a328c4138829170227144cf83af064a10142098ccf01c60ddc2298bb70f1e11fc23a8881123a251c0a582850476212a08ccc2518da280417282f507ee1f9c01240f1800200ec15483010e4a1fb44e18303050e03c434785b3068201dc02a40f180760aa418087250fda270c5c08c25138a24341818287064a104c1f1832116fa03a47d08ca314a61ccc266807e8143215c996408190e222bc6e0407d80020e4c2f3895a8077000401d80a30102028498980c1018a20f45b6807c812b2c343958ad080fb000401d80a126260304041807d01460204062883d01361b443828a15012e025409791b104ae18dc3f7878b1386309402240c5a73a2b8204dc00101b6339c0f583fb01c2058498981190146013c09180d70a82004c1868445081216f431f87ef138630944298829026501f6000803b01424c4c06086d107fa1fbc4e28c3500fa39fc0778757018901f600080a100764c4c06083fd0fde271463c88070002028401d931301820ff43f789c3170230944e28c3501061b443ab8705024a11bc90d918d015e1d843af809b00fa103c7d08b7d1b660f6c651878f037630a203ec02115f601f457e40a1800200ec07086d11526445403a80fd065a03d4050900f03d6169424794670e161f6c8298a148143000401d8a93222a038403a80fd065a03041fe87ef138a270c63c8c2510a6443c0504081800200ec05180830da2020498980c101e220f41fe8ae1146e2c2c58e8b5f165a37dc4e289c3186a31e4486895710a604cc2ae858720a204b42399171101a0f6447283270f921b3453e91a10e7a1344540413380024c4c06080a3009e03840b0811916763f5406d8ce707f607ac09185bd0c7e3e1a06dc6d10e0a141406d412d8eae2a82060c00101461b4406040f18fda271463c8807000200ec07887ed01024c4c36887570e0a11bc0968a15035204bc45c8e5b165a0b7c58f412f8002028c087c6d12886043a096c7ed102e03ba078c0f11ae5049e2048829240d046605186d10cc6272408c80db0be605cc67340f18fda270c5c08c25138a243461a80810076020c36887570e0a11bc078835307b60494057921b231a2df4689840f1f420c8439988a300fd049600086d1262615f4051810f8fea0ae2078c7ed138a31e45078afb160a0d0c3b080d081b71b4438280e1142a19a40f280db284e01d2068c0210fda271461a83531a9a163a051c001218a2fe411b83a324fa339a040c0010076038436887871526445403a80fd065a028c3f8883d13862e04429808101831f8c3698257012a20ec6219400810300040348a93222a038403a80fd065a03d43c383fd16162b842d9900f0cfe07ac1908ac90b4a2cec0d38501091e158c6d0816b048a0202051c0a301a235ca051c7ed1386214c612803b113a0286000806915264454070807501fa0cb43c386d528ce51442ea83b90142285480781eb0a75028600086d528ce514407a80e1152601d407e840d019616840cc80d3024e025c04a80a10f16011427a8b5080d30004549911501c201d407e832d01ea1e1c36880a30c3e169406085a1091e0e4ca338173081a034c2e282b8807700ec0788069017615b4707800f1cfe1fc44218439138a2c8c5a58b130d8a4aea05dce0f06cd00ee078806901e615b408780bb0fe2271463c8e0f10860af4007803b080d02ee087884301e203cc2b682bd00d2003c05d8439080e288c56b8b4b16261b143f889a7042e528c4e2821d0ad615a46588c79139e37248b888d6821f03c4079810e8077062456b8b4b00762cc2079c001012234ba078c06901e603c441e8b59163a4c0c392919504c5048e0008393059e07b418683130a82110c00981cd0cd2053c28d80f724fd04869818f0882331f9c4e493e70aaa14240d286bc81f3104c17688d681e7000403480f301f215b408c883d07fa2c2c5ac8b1d16be2b842d98ac91c0a27146588f0908de048401d8b3a824300043f3856f0bb617642ce83a10c4a14d208cc0f9021d045600087e70f2e02441c8806b22c617741cd80fb0a220a5419784631c8a1a22079c00100d215c407980f90ada1fc44e289cd196232a4087883d07fa2c7459d8c531e1216cc309846f1592169402380d5022204f2087c56d00d20db207cc001062a024407883fd0f8a4bac41f40f3800215c43f380f107fa16cc33186130bb24174a1684ed059503c66b3806904bd03ae57c8725160502ae57c8afb298a2c0a034c7ad00d203ac3ab80ab01e215b43f889c5186a31e41b492d081e3164c41e8e7e81d701a43d680eb0e5a02ac45c933b0ada1fc44e289c3186a4b4441e8261016a2c3c9fe8b32816b2c34596819f163d02ae00080690f5a03ac08680ab07fa210c41e85b316162c745708b3b159238142b183210222011c4e189cd1702214c65490a70b96149c71140ab800204342b680690f5a03ac39687ed138627345c088531952)) (q (ReplayFast.packedGroup 6 0x11602480a3013a0ff418a802706f2011423480d3001e025c08a878b2286498c2048e6107a2202c4ed89d5194a30943f58b7d01d5045608a83150a1d025e1fe809716b1045600080a3009202740138379008a11a4069800f07fa052c88a810f07920aac38982c504660c4406a80ed075648140a386db04a6299c2218429073e126420481d1039217cc86f8b1f00ca17ba087c001222a0c543df8557013247341508c8103ce4a3c03a40d380020c5499d927512d6445407b81e725923f940a986ff27ad0116000804901460274013837902960c54048810d021e1efc3c58045228502761fe830307c60aa420284b9060101160008d6507fa003c08a804516b22d7c58e85ef176e186c237809c808b000400783fd01a6122c04e861b008a097a069c00101f6519c08d919701a60f440bc8809008b27cc02241158002003c0f080fb222a1c4c73084090392069c30f92630bdd043e0008d6501f602c4389855703ce47347f240b180021434285809c81533c8400040498002009c1bc80491e4e4b9c02780bd015220f40f685e1016102a6000802700920de405490b1021d02a60008027009201dc1fe80bd1e4e0de406792e70c6a1f9c2b687eb138a3dec03c8c790c7e15dc01e87930152010205ec3830521020670a8e4280930004013837901460c540248081009a09c49b2827b0f861f14949879322860f243459404810300040138049024a028c8e183790296510c18a83fd009a0cc460f936504f6084c04783c50102045400981452416459405e4145a8863a0c225907e822b12a468191eb0d860dec88c8edd06422be205ec3c52886178c905837b094e44fc86f81cb2849023e00080bd011e0d446a581cd0382320205ec00128861f9c04787d728ce0d4468184a70026175c71081c51901023e000809128860c543f38d0b00fe1c443ed407f800201fca2183970f7e023c28691ad0b4901fe3ce85508093028c013837900fe0ff408a80490b262d64233809796be2c749818bb6809300040138379029600fc0518315012e510c3f380490fae519c53f84a7072e004c71085d70f16398431f867907a220944f489e712c631e440580bd055100fe3f3811f007e4b1c8a18a66809304ac01383790296510c05182590fce0514143832507c60aa419c830108f61c944bb88152312272c4e180c70c7e19446828c2506ee175c5be886b0932219c024414ba1aa00020a2c0a3062a0cc404b814522864d020a2d4430fce051425383970bae1e2c31f8e1e828b000407680d302b607240bc8e61100e0f444ed89d512c6242c752890e812f00043f380970f3a12a468181b7274a1d441cb820922b61f5c3df92c701da034c33a83c90305045605181150061039e2468f7680ab27144e18c3510a6453c02a40ab907a02ac3f589c5138630d463c80af2096002458f8b0d016a06e40734141801204e60458b2282670a441c68340824b0e141a041198f524d1208bc0f1252e111c1e891150812090c2aa8d83231103c600085b3061a0c4c074816102464bac28d40e98cca1a42066c001222a4a8402d91cd05f6109a058c157023e0c1c1868449088e0f4488a84090486423a049cae1071a2b22040c385157101fe00085e103da203c47c807f03a210a488a855509ee423a03fc001097623e203ccca50f5e022c1c68a0680ef0e0c56b406b800215dc02780870bba44140358a63037e186c820846300ea097c3d489d280c30e1455f40418be217d40cc8f18807b0ff412f403ba14e4f14040402d80020e440494027804e0af401d802d05ca158c14380bb052201b43d6837729460aa2016c2d9004f0004013803b050e0ebc18183fd00820b9418080610106028c1bb82910e560f8c190802d007a19542d983390fe20bac4e186cd0d9630945c08853198220b445b93091df2324a016c3210602028c148872b009e038417283af00d2058423c87f100ee27144e18341121a50c495f8b8110a6048c7d0802d07a2045c313406180020b9418082a90e4a1fc44e28c3500ee0d042d9833908f637b202ac0010b6607b419c814f01aa3f0a020c001004e00ec181884107fa0a1c1f180550106028c4e4804100f24c4c097404180020c0405182910e56038436880690cc601040b0931317b20d043f880cd0426011c4e58499191a341426382690a8a0bfc03087c480ab0c041908303075e0aa439287f1138a272c4e18cb1186a34146128b81014e3e84122810700aa01fc148804f049602e41a089190212011c058833908f615743388959185a096c4a840b18fce16a41fb85d90ba245fc31f8499105a131c290854e80ff000418082a90e4a1f9c1c88c232136307c1098377009a045424e405580020aa418087e70b52198c2bb82cb0bae0bd42f0849906720d04026847b03e60a441c88c1e804f009c02a806d80021b4c05180c1293a4c4c118820b19ce1df45b4405580760a1c013832105520af43d6845306021c9417582d905c9009e01d8303050e009c02a83e300d901e60008a930ade226c9e587f509de221ca33406d80020c0405182910e5601b49899015021e0b92036c11919f5015601d802701060ddc181828707c60c8418083af014601a414883390e561fb44e289c3121a30945c08ca316fa294c50880a71f4221c448e82491152298403f873b11c1009e01d82a906060a1c03c83390602) (ReplayFast.packedGroup 6 0x32a48d480ae8177009c008804507fa20f400780550db21e4c2c989b70126005c038823d00562cb43f889c5186a3f0c06a80ae805726dc015819f01f625aa038c19300e102d602a92b701d2182a058c0450afa0a6495c8eb90c0e369c358407b8ae20154022803d0322058c0ab816f0c3606940a1859909ba145c23685f50d4a02c202bc001004d00463f589c518f2004412f401b85260622008c01b0fd6270c013872d0db21e4c4db805700f6005c00880b480f7006c3f589c5186a04e405d405780ae1e4c3f589c518f2009c887801f8db2011403d81f9003d015e00d87eb1386214c6128027026a004403781268037015c17e87ea800315bc3f38055036e00040d886db02fa006a0dcc027008a06b6048819c80af009c00786d90f260434793889d005726dc02b81f90d62067c07d802a83031b643f3856f031e06b2090c0930242428a09cc7eb0022329450b81391659057e0078181166219545a840118fd6271463c8011100d049e013800f007a0114064803700ba032c31f81268243271465881208053106c14b81888023157401383a70fd631f472d89c5056e00a427f801082af057c0cf401b82ae006c2b8862a836f01542b887da8003244400041b58b1a00020d9c8ff0001015e02b80008363176c000414382860002067c0cf000106be1d08000835b290c00041a9885a00020d2cc89000106861388000833f07bc000419d907e00020cdc2ad0001008601087aa832f16cc000419580422aa20c8c21b0001063e6ab800083133a5c0004187865a00020c2c7950001060e167800082ff1ddc000417b8c6200020bccc6f000105de3d2800081db03b40004173a8ce00020b7c9bf000105b6a16800082d750840004169a85e00020b3d31300010596a2780008123024400041639a1600020afc7670001056e389800082b31de4000415787de00020a9c3110001054660e8000829f488c000414d8b0200020a3d21f0001051688a8000828317540004129804229e208dce8f0001045e7188000822b33dc000405b80b6000207ec3fb000103ee07e800081ef03ec00040eb81ee0002065cb7f0001030e010838e817b00841f040af86c6000204bc365000101e61af800080bf0d84000405586560002022c3e7000100fe1168000807b0e4400040198726000200bc16100020cac01b80190afa005c00184e1041d0066000803705324ae437083f10ede04a2007c001004e0f9c195800f072643041af8ccd01da12343be8f76802330d463c805e801f015400780bd0002009c007801900aa0e4c90f83e70256013c2b6803d03da0b3c92c844325ce01e420e883d060e03c40228a1b01c9003e0008027243e0e4c1f388f9026a032c1fe800f05520c0423d872512ee27144e18cb1186a03aa007c001004e0f9c1c988f901960ff490f813502560cac01e864300221574019800f04be025c0fa89d4806700042ae802707ce0cac2c9933b03ea1d5c4ea88068023000401383e7062a0fb4095921f072623e4065803d2286052c32183fd026a071c40389db13aa277c4b188eb131600440578097007e00cc8c38b1513c64e12019c725255200cc587403f800215f41958397007e03b414640af80020c54195929124ea175201ec3fd0fd62714652803c80ab0004013921f07260f9c0618019015e0c0c15483d30672013c180847b04c627144e18cb1186a04540f682cf24b2110c20e830705ca0154078411580020c0419c802707ce03ae25980eb0217009c03783ce815f000401380c30032487c1c983e70256013c2b687f1138a270c6528c35184a00f40f682cf24b2110c204841d060e02bc07892d1107a03945008b1e807b31e461a803d017634441fe80e502822cb2061c001004e487c1c983e711f204d406583fd01861fbc154830108f627144e18725196230d41e784b300de03ae1bb849d0426370c1b240cb80020c541f38c6f083e326a061c3fd057d02ee000802707fa0f9c01b806f16fe4ae496884090afa462431f805c80df00042bb83e7065601ba022c6a701c9009e013806d0089009e05d8027017a009c05d80450ada1eb42418f010706181205dc0bb008901e61c18ad080ef1e9c27389d2809315bc2ec9138808b000401383790092011479380cf00ee16cc0f6807901c242c404e879d228602ac2aa877d04823ddc28d848d039e03b499e40ab800207b4a54807512de03dc99e409d813a15543be87ba813b000485880e12952175474387d322b101e60008049004e011479380770b6607b402792e7017a20f409583790ada02ac08b4077800201140138f27009e4b9c05e883d06f2033c31a804900ee01e4234897d013a1fac2b680e12162339c03a8f771a92123407681590e6e1eea04ec07725ce02f441e89c3184a0e0c97d4079800220f4013837900f203840348a930186445403a89d503ce3094221840909bd01e641e80270ada1fac4e2807918f2007412f4045800201240138379062a0114030804d04e21f0c3e29143019a024428a81e5079a423a030c001062a16cc40788f9222a15542878f932286074428d40458002028c013837902960c5402483fd013a011495e8061009a1034188827b01a60a8c01392bd13b627544758c2512120e1406540d38002028c3cb810d001e034c3c5943b01d6186c64440eb8002342c03a83550c3e1682069c10b0001))) (q (q (ReplayFast.packedGroup 6 0xdd4002c00f000a0024013811b05221cac180400f80120014154872506010026031800f00663c9c0168039000a009c1d393b7018a20f43f789c5139a30d463c8ca9237a0174017855d00123f0c40385871016037c00b4063805a00cc04a800480bb009c01c8057276e0114016816701c2003c02e857d029e05d40be8ce701ce027a02ec00f00663c9c016803907fa39fc3f78757138a03bc7bb8c35207d00b60168039806615b400240378db605f2019c039004e4edc0dc8005004e04d401b803300ba1fe441e85b480bb0e140314033800a009c2c9811d107a00cc3214037807a01dc007803d0192009c0268c1f0296011402a86d900de00dc99d805d019605944b584970e963c3c6e7846d015101de0138045001e015408a8079020206ca031c005001e2b043928ab68073046c013402383d6018a008c0fb02f6339c0b44005804e001420f818902f20114008800f00aa1eb416c80390202061c057814d1d36008c41c8099061a496474486ad04ee339c8f74005801e001401c81250fe2270c4298011001e0d04181802700aa01dc0ae808905c901de19c800f0682009c02a822f005e0b942028df280730044016c0270236011400780551526038403a809b01f6254c0c380af0e0603d42d185a50c521032002c011001e009c02a802d107a0ff451b8ac9008a046c0498ae1000a2cb43f889c5139630d463c8c8d0da2015c5af802f0aba3f0c09692bf01aa20340578213163a2dac16d402f801e009c02a813901090016013811b15c2003c5648a37163a38140348057000900b60168011001e009c08d8f26805b00b40138055002200e43f689c310a600bc59680770113059ca28402d802200e4044800f0fda273465491bd014a00165af89c310a6009c04d802d000a2cea052c0110072003c3f689cd195246f44e18853194a022c016c02700aa00b40228a9301c201d407d8187015e03d404d895302be1c0c6e2409b808a0384549807501f6061c02a9450807300443f689c500720294596802700aa08bc59d86d11c5900e605280890022026c00880e1014a009c02a822f005a0114044800f0fda273465491bd1386214c61289cb191a271463c8c3500722cc45a58abf15ae2c8ca098e9f02224bf4417928b0b6e13e468988d7093222ac40494911c1204ec12280d50c6e3ebc0c38e9b02fd00e600886d1001e1fb44e188531702309406e80b10072192c7678ccf15723b0c6ee8f29222e3b22058c2ef001e1fb44e68ca9002246f44e28c79004e0e9c58f870f0eae1d847bb846f01a1029603480108113004402b802680ef003c58f815d1571015e02a802d0da225743b58793119e40941c3874d0c6e1dd45b784ea8097186c26e85f4809315bc2ec816d009100be00787ed139a32a48de89c518f230d401383a70aba202c0728d73207a50d400bc4ff025100460088017005e0b9200bc00f00220d040138017024a1fc44e18853057a393c0528324805f0b6400bc017005e1a3c0088377001e0d04025833905520ebc093812505221fc44e289cb196230d46828dbb060211ec24e80470a5a085c2c38a5d129d00be008801706ee0c0c007834100960ce41d783fd064a10044e6898b00ae00bc322813705ed015e00882a900960ce400b837707fa10044e28cb11b7627344c589c3184a30d41928303001e0d041d78027024a0f3c77b81c309f2253c02982910f3e235c0ec80df0205014e0228055007a02dc0a586db022a05f40d940038db200a402a80b1070e000c935816100ee1ac200bc6d9004e00a402280110606003c1a082a90f26014c00b811d00e20a4409982572146270c429815d05ca05ac742401780aa00dc15a801680a71cb4008830300960ce415483fd064a100407f810b1385012e02980110096114c1bb800f0682009c9db81b906060a440998057060238144e189cd10a632a4044815d05c902260238027008a1f9c2b785d9015a0894009925903aa04fc3ef810701aa1744182905c80af004418182a9001e0d041d783fd064a02ec8518645090e070c4e289c3139a32c44ab898b26961e7c3c7841710f62964434821707522382029c00f00220d0402b82e5057a0c0c2b88027055201140dc82910266428c08889cd195202241ea86130dda0c04023813f03aa014a044c0110552003c1a0804b00ae0b940dc81330522428c4e68ca91386214c6128111057a0c0c1bb8e9f01121a3c1808481008e09bc09f84f9031a22aca48408980220b9418182a9001e0d0485189c3184a3a7c4298b81075e0c9420281c31bba1c740448f288177004473983248097003c0088341004e01543d683030096060409282e519420572025c0270ae20414022805d0c3e180c2bc401180224edc0134011801e004441e83fd16b228dc56480bb16be03a40908b2d0aba050c5708093134e428c10e8217138a30d40258fc282872cb45ac8b5f0d8a009c022803d02a22c72090cb5f004e01140078ac900aa06e458e8ae10126381402389a7139a084c65480af01aa03ec09e87df0222075459d92590fce4a4c05685d9202503a605d8011107a2d641fe800f01d2049c0908ae0827310741f94127804e01140078055033a00f418a83c9036a0ba414e815b0f3a143a074c011107a02ec5af8027008a003c5648b5900aa015c0dc8b1d16762b8404987f1008e04444d389cd0426) (ReplayFast.packedGroup 6 0x100c00583bb00020064030845f0832013c39480f10306011407e81450a56155430a851b0cd200d408c85c305910046002800b0d1e0eec00083c30fce198c2bb84190a9200441df801308be0e043948047002a005c2128007026226444cc8b81188232a449e81f31d6e126428e84b50bae041c09e80df0b0e1f2c01d4017800a002400784190026117c3948011077e0e0400082bd05660f0c00182bb002e12640f98937126a32c461a890d11862e049528fad0eca20147d080df01423a9200bc7930db215dc33187e70bae1c8c3ff88cf0c1601443a74015800a0024005841900220efc009845f008e0eec39483810002152434782bd05660f0c00b8425000e170c0988c73132226646128ca9127a005475b8c2d00b213e44a740178aee198c3f386d90f26010427481730fb5004e008804d0cc600f418a81a102a61f143e181612286079460440118cc600640f685e124b61aec2aa8161028a0c4c94b400b800a002400782bd056600041e1843707fa152400584030bda37b44b1802080170014004800f0002002c1e283bf086e0f0c20c8549057a0ff415983bb0fce15dc008845f07021ca4410842500de0aec295840f004a3d844c8895f13aa3b847ed802d0abe158410b89ce80230024002800b009a00042a48437057a0acc1dd803d062a068c063827b0e1e170c109936280170014004843700020f0c2a482bd056604ac00581130805002e0048005003204ac000854908320af41fe83bb0fce002c22f80cf0e52208421287930e361e4c00c80cf119e1d543a784e112d61dc40a280eb1d56025a005c009000a16a421b800107860af41fe82b304b2068c063870f084a170c02989db13aa277c15d852b1c2a30944c5840f16fa0ef477b81ff10d6158448380c31481000600280011526038403a8011014601a40a2845f030e03d406082b3001601f4024900f03d60efc20185a5034e165c24781710575002e002800100222a4c0a2818701820acc07a80e100ea028c22f806907fa002c1df80130806103408885970b423a4c15d81990812045a009c00100222a4c0a28187025d002e0028141028e021c0b990110576100c24c840f00c900060008e0f000a000400b82bd0f5a170c9db852b05b200141df84030bda0522000c009000a007400580550566005c1df83bb008a10640008013080619542b181111bba25b44ba8cb1114206b422f80bf0702011c09e80d5015e084c73284250db21e4c038802a802700740058017044a15bc2ec80ad0d62004c011801b035d008e25392f522fd00060048005003a10640058045002e0efc1dd808d0ae2000430981c70062170c37680b508be02fc8a180230702011c01987cf006e012c109803f10b201d417f850e80971bb40118115234619942a085f50866136452240378ae2184c3768023008a02d402a817d09c61ac400983c724b20a2c03a804b0d560692019c571036e063c01b401d800a002400783fd086e0acc00b83bf003a100c01980050012005c1df801d080604442f683fd086e002c15983bb038e02cc212803108be1064394805d13b6277c4ca88eb13163b1c33b85b880bb1c3c0044031812201ea00ec00f0012001400583fd086e0acc1dd87e70ade06a421280070b86000432288072876397c4ed89d513c21e343c789e7124a3bdc414887b081221a447183a9003a117c10b8249110609f40c4401d80120014007800b00021f9c2b781a9084a0acc003843728761e343c783fd0c8a397c4f38ef710f6170c40389db13aa249443488e3075207c43c5805502c60c54048807e80170014018845f00160aec1598017077e0eec05f8419008e14ac207838100ba100c0888baf0b2e234447e857100d6184c00e80d5196210942d2846f1d8d017600580170fce15bc2ec81b1035e1b6c10a403180160c5404890f50f8a1554066400b800a00c422f83fd086e0aec1598017077e0eec295838100ba002c9f6840280bb00240078381081e19146d989e913ce385463c836f16ea378c823904b0492042446b886f075229ec7ad400b800a002400785a9002e0efc22f83810576103c29583bb0b0601ac07184250b861064394842f00ba276c4ca8e1511c63b1c5ba8d5d08a20424005405d80120e042079047209601744f489951c2a238c7328ec716ea11441be405d801e03e2018c017000a002421b82b3007a0c540a5804d26ca307c0a9827b011e1034069401781ee065c00c80170fc61e6c07982d902b2017438d8ddb1e06017a00bc0050012051c15d8197086e006407b82b307fa00c40ac80170c8a36cc4f38c791cbe202c12f875707a21e4c6568184802f00140048031028e0aec159819707fa10dc03580630ae203dc00c81470fce17741978017009e05540c79143048a4f3a035c0050eae001c3c9807280630014004819707fa0acc0a3852b086e006418a814b021a024400385c3006250ec169878b00fe043a018c005001204340038197086e0acc0a382bb07fa00c4031c40313f632fa02ece8925a900e6004801903da02e4083811f1c860c1c47e830d18f231c42244029808a0b44014801924b6154c14e40339c9e23ac045402f800a002400783bb1cf6258c045402d800a00241dd8de3004f0014004800f0776412c82388d6802f001400480f700320aec2ee806b009e05544ed81070101003e00284308013)) (q (ReplayFast.packedGroup 5 0x59c00583bf008e37cc0888df907022dec824896d12e20aec06a80d9186a31e44ab92bf191a015402280af1bda414440685fb0bf22e24109844f0356134415794750019002e005800301460384368801903da02743ce914301561df412085551eee1af424681cf01da4cf2009c00500020f0c00884030ab6002c00180a308be03840b0804f01b6339c07e81eb024616f41df80d70c7e37e404282ba8023000c051800102ee0222007c00300ae020a005c00300da0014007800900020f0c21b80030da20acc1fe800b080617b42ad8e2d004233f44b6898712c61c7488d902b170e13ec9e183ac8017001400482b300020f0c21b8003014605dc00580110e1e276c4b1903d08de066ca284011800a000c05180e10eae001c4ae87930fba007c46d400b8006028c0bb822e8007001400880031c1e0aca001c009000a004400a8403001600041e180030aba0eec32a84190a9240f4033895f12c6126c429892513b6010c6c488b70bf620341df810707a2062c00c81ed00264a5c99e845f062603540758729187e01d42798a6c802b00447078009000a0eec00083c3000600442a4903d12ca2ec4005841912c6276c40683d10026117c39486f50d8e127c36186fd043a04c42128969114234144af8925170216a42ae82b3002a0efc1c0804703e636b424c85231d0a128c122892f014e1a4c05e40158026013c00c929703da02e4014830d0886047c2144013807a0c5447c805b009a07940d089b880230024002800b00060eec00083c3083239ec4b289631762276c40383fd0f5a0d9c3ec84248017001400083c3000615743ab80070f5a1b643c982b30a92002c2018655207a257c49285f909961d32005c009000a003c00588050002001c3c987570a9207f43d682b307761d8c3b283c30006157400f82bb0a5640f4983895f0d8e1b244858a7d1d49002e002800f0012000400385490f5a0acc1e180030aba002c2018655207a258c0ca400b800a003c00483bb000e1e4c3ab841903fa117c39480010a921eb415987630786000c2ae801f057614ac00583bf0702011c81e93071dc2258c37588c911fa279c4ed819504d224645be8b93004d002e0048005000e002c0fe87930eae007c15d804f0f5a0acc36c80b90072047c122868d23ee4f3a005c005000e1eb415980010786000c21b83fd005e1062001c005057a0acc1dd800100161a3c008840300260efc20c8549009a005422f8017000608fa00bc005001e002400083c30702011c41b87290ab60aec295840f243a442447e890114f632c461a8d05129e4a946164015800200f418a81a102a61f0c0b080d72285004e00480050022) (ReplayFast.packedGroup 1 0x1806d001200140078007084a00041e180110806156c00180a308be0acc00986550832)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458061 : (runProg 6 (evenMask 217) (s2458061,get4 s2458061 0) p2458061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h46 h51 h58 h59 h61 h91 h96 h100 h115 h116 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2458061 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3104 u116 116) u122 122) u128 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3902,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1523 96),(R Z2302 u61 61)⟩,⟨⟨(R u7 Z295 7),Z3390,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z3983,Z1013,Z1013⟩,Z1707,Z2427⟩,⟨⟨Z469,Z3577,Z469,Z469⟩,⟨Z1164,Z4082,Z1164,Z1164⟩,(R Z1926 u46 46),Z2577⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1383 27),Z2112,(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z35,Z3221,Z35,Z35⟩,⟨Z863,Z3922,Z863,Z863⟩,(R u96 Z1569 96),Z2363⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3439,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z4005,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1769 u51 51),(R (R Z2461 u44 44) u46 46)⟩,⟨⟨Z513,Z3610,Z513,Z513⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4114,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1968 7),(R (R u115 Z2645 115) u116 116)⟩,⟨⟨(R u70 Z676 70),Z3805,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1420 96),(R Z2166 u122 122),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3270,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3943,Z896,Z896⟩,(R (R u96 Z1635 96) u128 128),Z2383⟩,⟨⟨Z391,Z3500,Z391,Z391⟩,⟨(R u70 Z1093 70),Z4025,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1821 u44 44),(R Z2487 u128 128)⟩,⟨⟨(R Z553 u44 44),Z3663,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1283,Z4135,Z1283,Z1283⟩,(R u71 Z2004 71),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3854,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,Z2202,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z973,Z3963,Z973,Z973⟩,(R u65 Z1675 65),Z2404⟩,⟨⟨Z437,Z3539,Z437,Z437⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,(R u121 Z2532 121)⟩,⟨⟨Z590,Z3708,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4165,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2074 57),Z2762⟩,⟨⟨(R u96 Z771 96),Z3879,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1502 u32 32),Z2256,(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3180 u58 58) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3906,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z301 71),Z3412,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),(R Z3991 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1718,Z2432⟩,⟨⟨(R u27 Z477 27),Z3585,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u96 Z1194 96),Z4088,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1941 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3760,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3234 u59 59) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3926,Z873,Z873⟩,(R Z1586 u91 91),Z2368⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z4011,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u115 Z1789 115),Z2466⟩,⟨⟨(R Z526 u91 91),Z3635,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1235 57),Z4120,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1977 7),Z2663⟩,⟨⟨Z686,Z3818,Z686,Z686⟩,Z1431,Z2170,(R u115 Z2845 115)⟩⟩,⟨⟨⟨Z162,Z3318,Z162,Z162⟩,⟨(R u27 Z900 27),Z3947,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R u96 Z1639 96) u128 128),Z2387⟩,⟨⟨(R u65 Z403 65),Z3509,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z4031,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1825 u44 44),(R u57 Z2497 57)⟩,⟨⟨Z568,Z3675,Z568,Z568⟩,⟨(R Z1292 u58 58),Z4140,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2016,Z2733⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),Z2211,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3353,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z977,Z3969,Z977,Z977⟩,(R u65 Z1682 65),Z2412⟩,⟨⟨Z446,Z3547,Z446,Z446⟩,⟨(R u71 Z1139 71),Z4053,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1895,Z2547⟩,⟨⟨(R Z602 u5 5),Z3715,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1334 27),(R u57 Z2081 57),(R Z2777 u56 56)⟩,⟨⟨Z778,Z3883,Z778,Z778⟩,(R u96 Z1509 96),Z2265,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z840,Z3912,Z840,Z840⟩,Z1549,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z309 71),Z3422,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3995,Z1039,Z1039⟩,Z1736,Z2443⟩,⟨⟨(R u27 Z484 27),Z3595,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u120 Z1202 120),(R Z4104 u100 100),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1949 70),(R u115 Z2633 115)⟩,⟨⟨(R u6 Z650 6),Z3775,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1412 96),Z2144,(R (R Z2829 u51 51) u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3257,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z3934,Z880,Z880⟩,(R u96 Z1618 96),Z2374⟩,⟨⟨(R u1 Z370 1),Z3477,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4015,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1803,Z2474⟩,⟨⟨Z532,Z3645,Z532,Z532⟩,⟨(R u121 Z1260 121),Z4124,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1991 71),Z2703⟩,⟨⟨(R u7 Z695 7),Z3825,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),(R (R Z2191 u44 44) u59 59),(R u115 Z2850 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3323,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u115 Z928 115),(R Z3955 u100 100),(R u115 Z928 115),(R u115 Z928 115)⟩,(R u1 Z1649 1),Z2392⟩,⟨⟨(R u65 Z411 65),Z3515,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,Z1866,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,⟨Z1300,Z4146,Z1300,Z1300⟩,(R u120 Z2040 120),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2219,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3376,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3975,Z998,Z998⟩,Z1694,Z2416⟩,⟨⟨Z453,Z3564,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4058,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1903 u69 69),Z2557⟩,⟨⟨Z612,Z3721,Z612,Z612⟩,(R (R u27 Z1345 27) u59 59),(R u121 Z2096 121),(R u120 Z2783 120)⟩,⟨⟨Z792,Z3890,Z792,Z792⟩,Z1513,(R Z2273 u100 100),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3210 u122 122) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3918,Z854,Z854⟩,(R Z1558 u32 32),Z2359⟩,⟨⟨(R u71 Z313 71),Z3432,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3999,Z1048,Z1048⟩,Z1746,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z496,Z3602,Z496,Z496⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4110 u100 100),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1958,(R (R u115 Z2641 115) u116 116)⟩,⟨⟨(R u70 Z668 70),Z3782,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2158,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3938,Z889,Z889⟩,(R u96 Z1625 96),Z2379⟩,⟨⟨(R u1 Z379 1),Z3488,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1079,Z4021,Z1079,Z1079⟩,Z1811,Z2483⟩,⟨⟨(R Z549 u44 44),Z3654,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1274,Z4130,Z1274,Z1274⟩,(R u71 Z1999 71),Z2712⟩,⟨⟨(R u7 Z703 7),Z3837,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1455,(R (R Z2195 u44 44) u59 59),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3328,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z951,Z3959,Z951,Z951⟩,(R u1 Z1658 1),Z2396⟩,⟨⟨Z425,Z3524,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4041,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z579,Z3701,Z579,Z579⟩,⟨Z1309,Z4152,Z1309,Z1309⟩,Z2064,Z2758⟩,⟨⟨Z752,Z3875,Z752,Z752⟩,Z1490,Z2250,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3384,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1002 u116 116),Z3979,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1699,Z2421⟩,⟨⟨Z460,Z3570,Z460,Z460⟩,⟨(R u71 Z1155 71),(R Z4078 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),(R Z2565 u58 58)⟩,⟨⟨Z619,Z3735,Z619,Z619⟩,Z1375,(R u121 Z2104 121),Z2788⟩,⟨⟨(R u1 Z804 1),Z3898,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1518 96),(R (R Z2297 u46 46) u61 61),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3158,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),Z3903,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2304⟩,⟨⟨(R u7 Z296 7),Z3401,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3984,Z1019,Z1019⟩,Z1710,Z2429⟩,⟨⟨Z472,Z3578,Z472,Z472⟩,⟨(R (R Z1187 u32 32) u56 56),Z4083,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u70 Z1935 70),Z2586⟩,⟨⟨(R Z630 u69 69),Z3757,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1384 27),Z2117,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3231,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3923,Z868,Z868⟩,(R u96 Z1570 96),Z2365⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4006,Z1057,Z1057⟩,(R Z1772 u51 51),Z2462⟩,⟨⟨(R Z521 u91 91),Z3613,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4115,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1971 7),(R u115 Z2646 115)⟩,⟨⟨(R u70 Z677 70),Z3806,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R Z2167 u122 122),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3276,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z3944,Z897,Z897⟩,(R (R u96 Z1636 96) u128 128),Z2384⟩,⟨⟨(R u65 Z396 65),Z3501,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1822,Z2488⟩,⟨⟨Z556,Z3665,Z556,Z556⟩,⟨Z1286,Z4137,Z1286,Z1286⟩,Z2005,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3858,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2203,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z974,Z3964,Z974,Z974⟩,(R u65 Z1676 65),Z2409⟩,⟨⟨Z440,Z3540,Z440,Z440⟩,⟨(R u7 Z1129 7),Z4049,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2541⟩,⟨⟨Z596,Z3710,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4166,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2076 57),Z2770⟩,⟨⟨Z772,Z3880,Z772,Z772⟩,(R Z1505 u32 32),Z2259,(R u121 (R u115 Z3036 115) 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3181 u46 46) u58 58) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3907,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1545 27),(R Z2325 u125 125)⟩,⟨⟨(R u71 Z302 71),Z3413,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,(R Z3992 u100 100),Z1032,Z1032⟩,Z1724,Z2433⟩,⟨⟨Z478,Z3589,Z478,Z478⟩,⟨(R u120 Z1196 120),Z4089,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1944 70),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3762,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,(R (R Z2141 u44 44) u58 58),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3236 u59 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3929,Z875,Z875⟩,(R u96 Z1614 96),Z2369⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4012,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1794 u100 100),Z2468⟩,⟨⟨Z527,Z3641,Z527,Z527⟩,⟨(R u121 Z1249 121),Z4121,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1978 7),Z2667⟩,⟨⟨(R u7 Z688 7),Z3820,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1434,Z2183,Z2846⟩⟩,⟨⟨⟨Z163,Z3319,Z163,Z163⟩,⟨(R u27 Z903 27),Z3948,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1640,Z2388⟩,⟨⟨(R u65 Z405 65),Z3510,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z4032,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,(R u57 Z2505 57)⟩,⟨⟨Z569,Z3677,Z569,Z569⟩,⟨(R Z1293 u58 58),Z4142,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2022,Z2736⟩,⟨⟨(R u71 Z727 71),Z3862,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),Z2214,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3372,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,Z3970,Z978,Z978⟩,(R u65 Z1685 65),Z2413⟩,⟨⟨Z448,Z3548,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4054,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1900 u69 69),Z2548⟩,⟨⟨Z607,Z3716,Z607,Z607⟩,(R u27 Z1336 27),(R u57 Z2083 57),(R u120 Z2780 120)⟩,⟨⟨(R u96 Z781 96),Z3884,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1510 96),Z2268,(R (R (R Z3073 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,(R Z3915 u100 100),Z845,Z845⟩,Z1550,Z2356⟩,⟨⟨(R u71 Z310 71),Z3424,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3996,Z1041,Z1041⟩,(R Z1741 u100 100),Z2444⟩,⟨⟨(R u27 Z486 27),Z3596,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u120 (R u96 Z1204 96) 120),(R Z4105 u100 100),(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u70 Z1950 70),(R u115 Z2636 115)⟩,⟨⟨(R u70 Z661 70),Z3776,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1413 96),Z2145,(R u120 (R u115 Z2833 115) 120)⟩⟩,⟨⟨⟨Z88,(R (R Z3258 u125 125) u128 128),Z88,Z88⟩,⟨Z882,Z3935,Z882,Z882⟩,(R u96 Z1619 96),Z2376⟩,⟨⟨(R u1 Z373 1),Z3479,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4016,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1805,Z2476⟩,⟨⟨Z533,Z3651,Z533,Z533⟩,⟨(R u121 Z1261 121),Z4125,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1993 71),Z2704⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),(R Z2192 u44 44),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3324,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u115 Z931 115),(R Z3956 u100 100),(R u115 Z931 115),(R u115 Z931 115)⟩,(R u1 Z1650 1),Z2393⟩,⟨⟨Z417,Z3519,Z417,Z417⟩,⟨(R u7 Z1113 7),Z4038,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,(R u121 Z2519 121)⟩,⟨⟨Z576,Z3692,Z576,Z576⟩,⟨Z1301,Z4148,Z1301,Z1301⟩,(R u120 Z2045 120),(R Z2751 u125 125)⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,Z1486,Z2220,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3378,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z999 u116 116),Z3976,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1695,Z2418⟩,⟨⟨Z454,Z3566,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4060,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2560⟩,⟨⟨Z613,Z3722,Z613,Z613⟩,(R (R u27 Z1346 27) u59 59),(R u121 Z2098 121),Z2784⟩,⟨⟨(R u1 Z795 1),Z3895,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,(R Z2274 u100 100),(R (R Z3077 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3919,Z856,Z856⟩,(R u96 Z1562 96),Z2360⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3433,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z4000,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,(R (R Z2458 u44 44) u46 46)⟩,⟨⟨Z501,Z3603,Z501,Z501⟩,⟨(R u57 Z1223 57),(R Z4111 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1962 7),(R (R u115 Z2642 115) u116 116)⟩,⟨⟨(R u70 Z670 70),Z3783,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2161,(R u120 (R u115 Z2837 115) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3263 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3940,Z892,Z892⟩,(R u96 Z1627 96),Z2380⟩,⟨⟨(R u1 Z382 1),Z3489,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z4022,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1812,(R Z2484 u128 128)⟩,⟨⟨(R Z550 u44 44),Z3656,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1275,Z4131,Z1275,Z1275⟩,(R u71 Z2000 71),Z2713⟩,⟨⟨(R u7 Z704 7),Z3839,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R Z2196 u59 59),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3331,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z954,Z3960,Z954,Z954⟩,(R u1 Z1659 1),Z2398⟩,⟨⟨Z431,Z3525,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4043,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1881,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z580,Z3703,Z580,Z580⟩,⟨Z1312,Z4159,Z1312,Z1312⟩,(R u57 Z2067 57),Z2759⟩,⟨⟨(R Z760 u32 32),Z3876,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1491,Z2252,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3385,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1003 u116 116),Z3980,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1701,Z2422⟩,⟨⟨Z463,Z3572,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4079,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R Z2566 u58 58)⟩,⟨⟨Z622,Z3737,Z622,Z622⟩,(R u27 Z1377 27),(R u121 Z2106 121),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z806 1),Z3899,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1519 96),(R (R Z2299 u46 46) u61 61),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3173,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z826 65),Z3904,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,Z2306⟩,⟨⟨(R u7 Z297 7),Z3408,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z3987,Z1022,Z1022⟩,Z1715,Z2430⟩,⟨⟨Z473,Z3579,Z473,Z473⟩,⟨(R u96 Z1191 96),Z4085,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1938 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z633,Z3758,Z633,Z633⟩,(R u27 Z1385 27),Z2126,Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3232 u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z870,Z3924,Z870,Z870⟩,Z1575,Z2366⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z4009,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u115 Z1784 115),Z2463⟩,⟨⟨(R Z524 u91 91),Z3620,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4116,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1974 7),Z2661⟩,⟨⟨(R u70 Z679 70),Z3816,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1425 u91 91),(R Z2168 u122 122),(R u115 Z2843 115)⟩⟩,⟨⟨⟨Z141,(R (R Z3286 u32 32) u56 56),Z141,Z141⟩,⟨Z898,Z3945,Z898,Z898⟩,(R (R u96 Z1637 96) u128 128),Z2385⟩,⟨⟨(R u65 Z399 65),Z3505,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4029,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1823 u44 44),(R u57 Z2493 57)⟩,⟨⟨Z563,Z3666,Z563,Z563⟩,⟨Z1290,Z4138,Z1290,Z1290⟩,Z2011,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3859,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1471,Z2205,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z975,Z3965,Z975,Z975⟩,(R u65 Z1679 65),Z2410⟩,⟨⟨Z442,Z3545,Z442,Z442⟩,⟨(R u7 Z1130 7),(R Z4051 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,Z2544⟩,⟨⟨Z599,Z3712,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4167,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2078 57),Z2771⟩,⟨⟨(R u96 Z775 96),Z3881,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1507 u32 32),Z2261,(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z835 65),Z3908,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1546 27),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z303 71),Z3415,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z3993,Z1035,Z1035⟩,Z1725,Z2434⟩,⟨⟨(R u27 Z480 27),Z3591,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u120 (R u96 Z1198 96) 120),(R Z4102 u100 100),(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u70 Z1946 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3763,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R (R Z2142 u46 46) u58 58),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3237 u59 59) u61 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z3930,Z876,Z876⟩,(R u96 Z1615 96),Z2371⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4013,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1800,Z2470⟩,⟨⟨Z528,Z3642,Z528,Z528⟩,⟨(R u121 Z1251 121),Z4122,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1979,Z2700⟩,⟨⟨(R u7 Z691 7),Z3823,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1440,Z2185,Z2847⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3320,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u27 Z909 27),Z3951,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u1 Z1644 1),Z2389⟩,⟨⟨(R u65 Z408 65),Z3512,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1103 70),Z4034,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1855,(R u57 Z2506 57)⟩,⟨⟨Z571,Z3684,Z571,Z571⟩,⟨(R Z1294 u58 58),Z4144,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z2034 u56 56),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3863,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),Z2217,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3373,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z3973,Z979,Z979⟩,Z1687,Z2414⟩,⟨⟨Z450,Z3550,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4055,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1901 u69 69),Z2551⟩,⟨⟨Z609,Z3718,Z609,Z609⟩,(R u27 Z1339 27),Z2086,(R u120 Z2781 120)⟩,⟨⟨(R u96 Z784 96),Z3885,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1511 96),(R Z2270 u100 100),(R (R Z3074 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,(R Z3916 u100 100),Z847,Z847⟩,(R u27 Z1552 27),Z2357⟩,⟨⟨(R u71 Z311 71),Z3425,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z3997,Z1043,Z1043⟩,(R Z1742 u100 100),Z2445⟩,⟨⟨(R u27 Z490 27),Z3598,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u120 (R u96 Z1207 96) 120),(R Z4106 u100 100),(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u70 Z1951 70),(R u115 Z2638 115)⟩,⟨⟨(R u70 Z664 70),Z3778,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1414 96),Z2154,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3259 u125 125) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z3936,Z884,Z884⟩,(R u96 Z1621 96),Z2377⟩,⟨⟨(R u1 Z376 1),Z3483,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,Z2479⟩,⟨⟨Z538,Z3652,Z538,Z538⟩,⟨(R Z1263 u91 91),Z4127,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z1994 71),Z2706⟩,⟨⟨(R u7 Z700 7),Z3833,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),(R (R Z2193 u44 44) u59 59),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3325,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u115 Z937 115),Z3957,(R u115 Z937 115),(R u115 Z937 115)⟩,(R u1 Z1653 1),Z2394⟩,⟨⟨Z421,Z3521,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4039,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),(R u121 Z2522 121)⟩,⟨⟨Z577,Z3696,Z577,Z577⟩,⟨Z1303,Z4150,Z1303,Z1303⟩,(R u120 Z2051 120),(R Z2752 u125 125)⟩,⟨⟨Z739,Z3873,Z739,Z739⟩,Z1487,Z2221,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3380,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1000 u116 116),Z3977,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1696,Z2419⟩,⟨⟨Z457,Z3568,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4061,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1909 6),(R Z2562 u58 58)⟩,⟨⟨Z616,Z3724,Z616,Z616⟩,(R (R u27 Z1347 27) u59 59),(R u121 Z2100 121),Z2785⟩,⟨⟨(R u1 Z798 1),Z3896,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,(R Z2275 u100 100),(R (R Z3078 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3219,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3920,Z858,Z858⟩,(R u96 Z1563 96),Z2361⟩,⟨⟨Z315,Z3434,Z315,Z315⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,(R Z2459 u46 46)⟩,⟨⟨Z504,Z3606,Z504,Z504⟩,⟨(R u57 Z1225 57),(R Z4112 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1965 7),(R (R u115 Z2643 115) u116 116)⟩,⟨⟨(R u70 Z673 70),Z3801,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),(R Z2164 u122 122),(R u120 (R u115 Z2838 115) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3265,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3941,Z894,Z894⟩,(R u96 Z1630 96),Z2381⟩,⟨⟨(R u1 Z383 1),Z3491,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4023,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1815,(R Z2485 u128 128)⟩,⟨⟨(R Z551 u44 44),Z3658,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1277,Z4132,Z1277,Z1277⟩,(R u71 Z2002 71),Z2719⟩,⟨⟨(R u7 Z706 7),Z3840,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,Z2198,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3333,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z955,Z3961,Z955,Z955⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨Z433,Z3534,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4045,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1883,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z583,Z3706,Z583,Z583⟩,⟨(R Z1317 u122 122),Z4160,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2070 57),Z2760⟩,⟨⟨(R Z763 u32 32),Z3877,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1499,Z2253,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3386,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,Z3981,Z1004,Z1004⟩,Z1704,Z2424⟩,⟨⟨Z466,Z3574,Z466,Z466⟩,⟨Z1158,Z4080,Z1158,Z1158⟩,(R u6 Z1921 6),(R Z2567 u58 58)⟩,⟨⟨Z625,Z3739,Z625,Z625⟩,(R u27 Z1378 27),(R u121 Z2107 121),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z811 1),Z3900,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1520 96),(R (R Z2300 u46 46) u61 61),(R (R Z3101 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3179 u46 46) u58 58) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z828 65),Z3905,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1532,Z2320⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3410,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z3988,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1716,Z2431⟩,⟨⟨Z474,Z3581,Z474,Z474⟩,⟨(R u120 Z1193 120),Z4087,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1940 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3759,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1389,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3233 u59 59) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3925,Z872,Z872⟩,Z1576,Z2367⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4010,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u115 Z1786 115),Z2465⟩,⟨⟨(R Z525 u91 91),Z3632,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1234 57),Z4118,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1976 7),Z2662⟩,⟨⟨Z682,Z3817,Z682,Z682⟩,Z1428,(R Z2169 u122 122),(R u115 Z2844 115)⟩⟩,⟨⟨⟨Z161,Z3317,Z161,Z161⟩,⟨Z899,Z3946,Z899,Z899⟩,(R (R u96 Z1638 96) u128 128),Z2386⟩,⟨⟨(R u65 Z402 65),Z3508,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z4030,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1824 u44 44),(R u57 Z2496 57)⟩,⟨⟨Z564,Z3670,Z564,Z564⟩,⟨(R Z1291 u58 58),Z4139,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2013,Z2729⟩,⟨⟨(R u71 Z723 71),Z3860,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),Z2206,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z976,Z3966,Z976,Z976⟩,(R u65 Z1681 65),Z2411⟩,⟨⟨Z443,Z3546,Z443,Z443⟩,⟨Z1132,Z4052,Z1132,Z1132⟩,Z1892,Z2545⟩,⟨⟨(R Z601 u5 5),Z3713,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1328 27),(R u57 Z2080 57),(R Z2776 u56 56)⟩,⟨⟨(R u96 Z777 96),Z3882,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1508 96),Z2262,(R u121 (R u115 Z3039 115) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3204,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z837 65),Z3911,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1547 27),(R Z2327 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3417,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z3994,Z1037,Z1037⟩,Z1727,Z2435⟩,⟨⟨Z481,Z3593,Z481,Z481⟩,⟨(R u96 Z1200 96),(R Z4103 u100 100),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u70 Z1947 70),(R u115 Z2632 115)⟩,⟨⟨(R u6 Z647 6),Z3769,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1401 u32 32),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3256,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z3933,Z878,Z878⟩,(R u96 Z1616 96),Z2372⟩,⟨⟨Z368,Z3472,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4014,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1802,Z2472⟩,⟨⟨Z529,Z3644,Z529,Z529⟩,⟨(R u121 Z1252 121),Z4123,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1988 71),Z2701⟩,⟨⟨(R u7 Z694 7),Z3824,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1442,Z2188,(R u115 Z2849 115)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3321,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z921 u51 51),Z3952,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u1 Z1647 1),Z2390⟩,⟨⟨(R u65 Z409 65),Z3514,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1105,(R Z4036 u100 100),Z1105,Z1105⟩,Z1860,(R Z2511 u51 51)⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,⟨(R Z1295 u58 58),Z4145,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z2035 u56 56),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3864,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),Z2218,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3375,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3974,Z980,Z980⟩,Z1693,Z2415⟩,⟨⟨Z451,Z3563,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4056,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1902 u69 69),Z2554⟩,⟨⟨Z610,Z3719,Z610,Z610⟩,(R (R u27 Z1344 27) u59 59),(R u121 Z2093 121),(R u120 Z2782 120)⟩,⟨⟨Z787,Z3886,Z787,Z787⟩,Z1512,(R Z2271 u100 100),(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3209 u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z849,Z3917,Z849,Z849⟩,(R u27 Z1553 27),Z2358⟩,⟨⟨(R u71 Z312 71),Z3427,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3998,Z1045,Z1045⟩,(R Z1745 u100 100),(R (R Z2456 u44 44) u46 46)⟩,⟨⟨(R u27 Z493 27),Z3599,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1216,(R Z4108 u100 100),Z1216,Z1216⟩,Z1952,(R u115 Z2639 115)⟩,⟨⟨(R u70 Z667 70),Z3780,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2156,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3260 u125 125) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z3937,Z886,Z886⟩,(R u96 Z1624 96),Z2378⟩,⟨⟨(R u1 Z377 1),Z3486,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),(R Z4020 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1809,(R Z2482 u128 128)⟩,⟨⟨Z539,Z3653,Z539,Z539⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u71 Z1997 71),Z2707⟩,⟨⟨(R u7 Z701 7),Z3835,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u61 61),(R (R Z2194 u44 44) u59 59),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3327,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z945 u91 91),Z3958,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1656 1),Z2395⟩,⟨⟨Z424,Z3522,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4040,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1875 u5 5),(R u121 Z2523 121)⟩,⟨⟨Z578,Z3697,Z578,Z578⟩,⟨Z1307,Z4151,Z1307,Z1307⟩,(R Z2059 u100 100),Z2753⟩,⟨⟨Z746,Z3874,Z746,Z746⟩,Z1488,Z2222,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3382,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1001 u116 116),Z3978,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1698,Z2420⟩,⟨⟨Z459,Z3569,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4062,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),(R Z2563 u58 58)⟩,⟨⟨Z618,Z3733,Z618,Z618⟩,(R (R u27 Z1348 27) u59 59),(R u121 Z2102 121),Z2787⟩,⟨⟨(R u1 Z802 1),Z3897,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1517,Z2276,Z3088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3220,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3921,Z860,Z860⟩,(R u96 Z1564 96),Z2362⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3437,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z4002,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1757,(R Z2460 u44 44)⟩,⟨⟨Z507,Z3609,Z507,Z507⟩,⟨(R u57 Z1226 57),Z4113,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1967 7),(R (R u115 Z2644 115) u116 116)⟩,⟨⟨(R u70 Z674 70),Z3803,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1419 96),Z2165,(R u120 (R u115 Z2839 115) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3267,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z3942,Z895,Z895⟩,(R u96 Z1634 96),Z2382⟩,⟨⟨(R u1 Z386 1),Z3495,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z4024,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1820 u44 44),(R Z2486 u128 128)⟩,⟨⟨(R Z552 u44 44),Z3661,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1280,Z4133,Z1280,Z1280⟩,(R u71 Z2003 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3841,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,Z2201,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3335,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3962,Z972,Z972⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z434,Z3536,Z434,Z434⟩,⟨(R u7 Z1126 7),Z4046,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1884,(R u121 Z2531 121)⟩,⟨⟨Z586,Z3707,Z586,Z586⟩,⟨(R Z1318 u122 122),Z4161,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2072 57),Z2761⟩,⟨⟨(R u96 Z768 96),Z3878,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1500,Z2255,(R u121 (R u115 Z3027 115) 121)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3388,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1008,Z3982,Z1008,Z1008⟩,Z1705,Z2425⟩,⟨⟨Z468,Z3575,Z468,Z468⟩,⟨Z1163,Z4081,Z1163,Z1163⟩,(R u6 Z1924 6),Z2573⟩,⟨⟨(R Z627 u69 69),Z3754,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1379 27),(R u121 Z2109 121),(R u120 Z2792 120)⟩,⟨⟨Z814,Z3901,Z814,Z814⟩,(R u96 Z1522 96),(R (R Z2301 u46 46) u61 61),(R (R Z3102 u116 116) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458061 ok2458061)
