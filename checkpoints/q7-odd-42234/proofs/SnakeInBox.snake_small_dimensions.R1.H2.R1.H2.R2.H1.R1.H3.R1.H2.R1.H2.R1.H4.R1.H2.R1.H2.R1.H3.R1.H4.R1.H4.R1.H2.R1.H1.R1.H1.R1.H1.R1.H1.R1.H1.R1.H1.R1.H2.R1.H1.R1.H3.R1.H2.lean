import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2471334 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224751857) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 14228185172) (lf 11208532131) (lf 11208532131)) (lf 105016045559979) (lf 188022327394326)) (node (node (lf 647185) (lf 3309861) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866527) (lf 1144036915530023070)) (node (node (lf 7822230220957683957892) (lf 3244363) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 16980517101)) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835947542) (lf 16040714439) (lf 9445818464107209818288))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 136903762026649)) (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (node (lf 32438613270563) (lf 12214403126) (lf 32438613270563) (lf 32438613270563)) (lf 17248526497) (lf 15839592612)) (node (node (lf 118208171548823) (lf 3490135) (lf 118208171548823) (lf 118208171548823)) (lf 16174686377) (lf 1477224663142154248) (lf 69826572574823)) (node (node (lf 2214830101) (lf 1187845) (lf 2214830101) (lf 2214830101)) (lf 855784546461073558) (lf 131955422757008) (lf 141303956185305))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 14630920282) (lf 56628540203047) (lf 56628540203047)) (lf 12685058221) (lf 121510733373595)) (node (node (lf 10134659219) (lf 3178809) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (lf 6644359235) (lf 130857454854342)) (node (node (lf 31338296188951) (lf 3359079) (lf 31338296188951) (lf 31338296188951)) (lf 12282388627) (lf 5436448843) (lf 132507192058031)) (node (node (lf 2214846487) (lf 14228168788) (lf 2214846487) (lf 2214846487)) (lf 101717107974297) (lf 14698602707) (lf 141304224653533))) (node (node (node (lf 368669) (lf 3473689) (lf 368669) (lf 368669)) (node (lf 8486322021408760414342) (lf 116558433779736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11732412989545260630046) (lf 139103053717661)) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (lf 117111747289283) (lf 16040960203)) (node (node (lf 119307280490633) (lf 3482023) (lf 119307280490633) (lf 119307280490633)) (lf 103915996995749) (lf 1695823) (lf 1657386792662171696)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 16711622809) (lf 117112149942421) (lf 141304358887647)))) (node (node (node (node (lf 286739) (lf 1157564759124410608) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 14630838362) (lf 12013854883) (lf 12013854883)) (lf 105015911276715) (lf 122610110881943)) (node (node (lf 385055) (lf 3260711) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 100067638165556) (lf 101716705222821) (lf 101716705222821)) (lf 12819341497) (lf 2883616)) (node (node (lf 30238650343447) (lf 3178833) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 963883583311200390) (lf 1941709)) (node (node (lf 102815008776339) (lf 3539325) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091763) (lf 5436465229) (lf 811059))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 11611218085) (lf 12080783412) (lf 11611218085) (lf 11611218085)) (lf 68723570810909) (lf 136354006204568)) (node (node (lf 270353) (lf 3375413) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 126456051843126) (lf 102815948431523) (lf 102815948431523)) (lf 855787295642878112) (lf 1892455)) (node (node (lf 118209782145171) (lf 3440987) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 1486230763086635074) (lf 69826572574767)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 66524279136309) (lf 5704933443) (lf 140754200363224))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 16107315312) (lf 96218610196643) (lf 96218610196643)) (lf 16980091037) (lf 120410684874907)) (node (node (lf 10403111059) (lf 3440955) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 14630469704) (lf 7315365933) (lf 7315365933)) (lf 14161584323) (lf 130857387475110)) (node (node (lf 10330320810210796666888) (lf 3506535) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1482805) (lf 7315529805) (lf 16040911055)) (node (node (lf 4228112407) (lf 14630821978) (lf 4228112407) (lf 4228112407)) (lf 16711622839) (lf 14698569875) (lf 140754468831452))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 131951596797976) (lf 26940786663461) (lf 26940786663461)) (lf 12819325103) (lf 1135028616763637916)) (node (node (lf 99516071190675) (lf 3211591) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 136353804124246) (lf 7449485359) (lf 7449485359)) (lf 954875284410613892) (lf 15973843146)) (node (node (lf 7969822190145161576596) (lf 3506547) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571364) (lf 5302214727) (lf 141303419363565)) (node (node (lf 10805829789) (lf 10201653272) (lf 10805829789) (lf 10805829789)) (lf 34638710399027) (lf 121510330671253) (lf 140754603065566)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 16107233392) (lf 24741763391523) (lf 24741763391523)) (lf 855787295844221098) (lf 999917878962176198)) (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 117659824472116) (lf 128105521225897) (lf 128105521225897)) (lf 12819308705) (lf 6913024067)) (node (node (lf 47832447049751) (lf 3424597) (lf 47832447049751) (lf 47832447049751)) (lf 11215841098488869093392) (lf 44535120453701) (lf 16980517101)) (node (node (lf 837756402579759250) (lf 3441023) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642841239) (lf 5436448841) (lf 1720498))) (node (node (node (lf 1220741) (lf 3227913) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 12483436602) (lf 1368103) (lf 1368103)) (lf 12685107373) (lf 190221619118106)) (node (node (lf 1319057) (lf 3506485) (lf 1319057) (lf 1319057)) (node (lf 11745452195) (lf 139650191573046) (lf 11745452195) (lf 11745452195)) (lf 1153025970560958624) (lf 1612349146651181126)) (node (node (lf 7896026202252887867526) (lf 3375457) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405347) (lf 13758980291) (lf 13503584177088541343790)) (node (node (lf 12684894365) (lf 12080685108) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 5839151123) (lf 1153058409375531192))) (node (node (node (lf 684626317392527492) (lf 3277077) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338443943) (lf 16912621692) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 990912328639266970)) (node (node (lf 14161240211) (lf 3277117) (lf 14161240211) (lf 14161240211)) (node (lf 15906218155) (lf 16912449608) (lf 15906218155) (lf 15906218155)) (lf 945866985711370435) (lf 136905372803303)) (node (node (lf 10330428900450345582600) (lf 3244399) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 93089501971846011145191444) (lf 14832738507) (lf 140203773452495)) (node (node (lf 14966595743) (lf 16107217008) (lf 14966595743) (lf 14966595743)) (lf 12416622761) (lf 186922681647124) (lf 1153060608667254972))) (node (node (node (lf 1417349) (lf 3211553) (lf 1417349) (lf 1417349)) (node (lf 10920724719606218145828) (lf 98967321215016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12819292319) (lf 122610245099679)) (node (node (lf 117110136283283) (lf 3375433) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 131956025983066) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 15839346858)) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 14027448523) (lf 141303419363537)) (node (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (lf 33539064422427) (lf 990909030104334484) (lf 1153061708313116862)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 16912539772) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 855786745484361882) (lf 999917328870719638)) (node (node (lf 1433735) (lf 3162411) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 136351522422836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17248542881) (lf 15906709669)) (node (node (lf 87421443301523) (lf 3359063) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849705) (lf 1477224663142154308) (lf 139104396091565)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 855785096552530086) (lf 101553901283135817486237712) (lf 25233924152))) (node (node (node (lf 73735) (lf 3260685) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 14228267092) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665309) (lf 122610379350219)) (node (node (lf 1543675923) (lf 3424567) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 131407277777095)) (node (node (lf 18143619768341) (lf 3490145) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 14698537163) (lf 16175194319)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 11511308765289750364184) (lf 14430150867) (lf 25502392380))) (node (node (node (lf 630801) (lf 3277079) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 98966247473176) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705583) (lf 121510733455517)) (node (node (lf 46730922074131) (lf 3309887) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 126458065109076) (lf 12684992677) (lf 12684992677)) (lf 46734412128323) (lf 16175145129)) (node (node (lf 119307280507017) (lf 3375473) (lf 119307280507017) (lf 119307280507017)) (lf 11363464594523139899412) (lf 14832738501) (lf 62129856946257)) (node (node (lf 12819095703) (lf 16912523388) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 121510599237843) (lf 25636626494))) (node (node (node (lf 1679533) (lf 3391779) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218129416) (lf 116559507521576) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 105015911309487) (lf 140202699579551)) (node (node (lf 117110136348821) (lf 3490121) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 68727060930605)) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680279) (lf 13893198023) (lf 141303419314353)) (node (node (lf 2886000675) (lf 12483354682) (lf 2886000675) (lf 2886000675)) (lf 11584834534455804051482) (lf 188022327492678) (lf 17249067261))))) (node (node (node (node (node (lf 286725) (lf 17249050873) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 14362001415) (lf 11476967587) (lf 11476967587)) (lf 103916399648939) (lf 1540278906820018198)) (node (node (lf 253959) (lf 3162407) (lf 253959) (lf 253959)) (node (lf 97318121824393) (lf 136350717116456) (lf 97318121824393) (lf 97318121824393)) (lf 140200551833775) (lf 1144036915261587614)) (node (node (lf 1237015) (lf 3260747) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 138554572243056) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 16175177933)) (node (node (lf 102814874558611) (lf 3441021) (lf 102814874558611) (lf 102814874558611)) (lf 11437233557518980268054) (lf 16040845519) (lf 9445818464106941382832))) (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185315) (lf 11274616849) (lf 11611185315) (lf 11611185315)) (lf 68723570860077) (lf 136354006221012)) (node (node (lf 927837191354318982) (lf 3178801) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 116560447045686) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 17248493745) (lf 15570862244)) (node (node (lf 118209782161559) (lf 3539287) (lf 118209782161559) (lf 118209782161559)) (lf 8855234388183685070992) (lf 1477224663142137864) (lf 62129856897103)) (node (node (lf 4093911069) (lf 1089553) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 1728595) (lf 141303956185273))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 15435874321) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685058205) (lf 122610245066955)) (node (node (lf 10403094675) (lf 3211577) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 6644392003) (lf 130857454854310)) (node (node (lf 31337759301641) (lf 3408231) (lf 31337759301641) (lf 31337759301641)) (lf 12550824099) (lf 5167996997) (lf 140203907735759)) (node (node (lf 4228128799) (lf 14362001413) (lf 4228128799) (lf 4228128799)) (lf 136901614297269) (lf 14430134467) (lf 141304224653501))) (node (node (node (lf 630813) (lf 3490073) (lf 630813) (lf 630813)) (node (lf 8486322024707362447494) (lf 117657945423896) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11732696719070832476190) (lf 1135028616763703500)) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 119861129461846) (lf 3288719403) (lf 3288719403)) (lf 13758931139) (lf 16040960171)) (node (node (lf 119307817394313) (lf 3359091) (lf 119307817394313) (lf 119307817394313)) (lf 99517816152213) (lf 5436465227) (lf 13577312605488510795824)) (node (node (lf 2214846489) (lf 1105937) (lf 2214846489) (lf 2214846489)) (lf 136901614182553) (lf 121510599237829) (lf 141304358887615)))) (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 15435874311) (lf 12013887651) (lf 12013887651)) (lf 105015911276699) (lf 119311441649815)) (node (node (lf 647199) (lf 3309863) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 102266661453876) (lf 128104984289445) (lf 128104984289445)) (lf 12819341473) (lf 23622975520)) (node (node (lf 47830836387863) (lf 3227987) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 1035941177349128326) (lf 1941677)) (node (node (lf 120407194820755) (lf 3359103) (lf 120407194820755) (lf 120407194820755)) (lf 101717107957927) (lf 5436465225) (lf 679987))) (node (node (node (lf 303109) (lf 3383707) (lf 303109) (lf 303109)) (node (lf 12148088997) (lf 12214255633) (lf 12148088997) (lf 12148088997)) (lf 11658617006051033448476) (lf 1794139)) (node (node (lf 401425) (lf 3391797) (lf 401425) (lf 401425)) (node (lf 11611234467) (lf 131953610063926) (lf 11611234467) (lf 11611234467)) (lf 1153025970829459632) (lf 61029808365639)) (node (node (lf 118209782210711) (lf 3490139) (lf 118209782210711) (lf 118209782210711)) (lf 3557187619) (lf 1486237360156401730) (lf 69826438291535)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 5704933395) (lf 140754200363192))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 16643981329) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971885) (lf 999920078253867210)) (node (node (lf 12013723795) (lf 3506491) (lf 12013723795) (lf 12013723795)) (node (lf 11879686315) (lf 15435874376) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 16175145191)) (node (node (lf 10330428900450345598996) (lf 3539303) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538661834773) (lf 7315497029) (lf 16040911023)) (node (node (lf 10805829787) (lf 15435874309) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 8043744303020015894674) (lf 140754468831420))) (node (node (node (lf 1417361) (lf 3244315) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 136349643374616) (lf 26940786663433) (lf 26940786663433)) (lf 12819325087) (lf 1135028616360984732)) (node (node (lf 117108257235091) (lf 3227975) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 138552827412566) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 15973843114)) (node (node (lf 7969822186296669536392) (lf 3252619) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571348) (lf 7449731147) (lf 141303419363561)) (node (node (lf 10805829785) (lf 11274616839) (lf 10805829785) (lf 10805829785)) (lf 34638710399019) (lf 990910679573217476) (lf 140754603065534)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 16643981319) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221082) (lf 999917878962176150)) (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 119858847760436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17248542905) (lf 6913024035)) (node (node (lf 84022336846697872777953286) (lf 3473749) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11216124826914795126800) (lf 40136939708425) (lf 16175177933)) (node (node (lf 981871590655615122) (lf 3473791) (lf 981871590655615122) (lf 981871590655615122)) (lf 100617327796375) (lf 62127843418185) (lf 2039929))) (node (node (node (lf 1351813) (lf 3178765) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 589841) (lf 30239321546787) (lf 30239321546787)) (lf 12685107357) (lf 1558295504352788506)) (node (node (lf 1450129) (lf 3522869) (lf 1450129) (lf 1450129)) (node (lf 12550791339) (lf 12482838586) (lf 12550791339) (lf 12550791339)) (lf 1153024871049330848) (lf 1612349146651181094)) (node (node (lf 7896026205551489900678) (lf 3408225) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691405331) (lf 14698520779) (lf 13503584176538181550126)) (node (node (lf 14832378013) (lf 12214255621) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 6107586627) (lf 2072701))) (node (node (node (lf 756683911430455428) (lf 3162391) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875314855) (lf 17046683665) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148527) (lf 999919527894007962)) (node (node (lf 7748434236364146507923) (lf 3309885) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686309) (lf 17046683720) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 132506789404841)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782372) (lf 15906480331) (lf 140203773452463)) (node (node (lf 10671579287) (lf 16643981317) (lf 10671579287) (lf 10671579287)) (lf 12416622745) (lf 1531270608053633044) (lf 2089087))) (node (node (node (lf 1679493) (lf 3244321) (lf 1679493) (lf 1679493)) (node (lf 10920688686960707141640) (lf 100066832859176) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17114325175) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3408201) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 15973564586)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 14027448519) (lf 141303419363505)) (node (node (lf 2617548835) (lf 12214255623) (lf 2617548835) (lf 2617548835)) (lf 34638576115739) (lf 990910679573102740) (lf 140203706269886)))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 17046683655) (lf 95119098552483) (lf 95119098552483)) (lf 1548349) (lf 136903762043093)) (node (node (lf 1695879) (lf 3195179) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248526521) (lf 15637979301)) (node (node (lf 100615582834835) (lf 3408215) (lf 100615582834835) (lf 100615582834835)) (lf 16174686383) (lf 12101424440460528091144) (lf 16980484301)) (node (node (lf 2214830107) (lf 1089543) (lf 2214830107) (lf 2214830107)) (lf 855785096552530070) (lf 132505178595533) (lf 25233924152))) (node (node (node (lf 188423) (lf 3293453) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 14362001425) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021045) (lf 122610379350171)) (node (node (lf 1812111379) (lf 3473719) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 126456320278586) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 131407277777063)) (node (node (lf 13745439023113) (lf 3514795) (lf 13745439023113) (lf 13745439023113)) (lf 12148170899) (lf 14698504387) (lf 16175194287)) (node (node (lf 8117414157133615939732) (lf 589829) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11511308765289750265880) (lf 14698586323) (lf 208915598770236))) (node (node (node (lf 237573) (lf 3375385) (lf 237573) (lf 237573)) (node (lf 127005875364007) (lf 100065759117336) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705567) (lf 139103053766861)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 131955623329876) (lf 15906218149) (lf 15906218149)) (lf 46734412161093) (lf 16712016041)) (node (node (lf 119309428007063) (lf 3408241) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608667668) (lf 15906480325) (lf 62129856946225)) (node (node (lf 14966579351) (lf 17046683653) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 119311307530437) (lf 210015244632126))) (node (node (node (lf 918828892453732484) (lf 3457315) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 117659019165736) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 1144036915530088654)) (node (node (lf 6641530511650192507012) (lf 3539273) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 98530627489893313900199942) (lf 1639371844329504812)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 14966972619) (lf 9445818464107210014928)) (node (node (lf 3422871587) (lf 589831) (lf 3422871587) (lf 3422871587)) (lf 11584825526706189451290) (lf 1540278906820018198) (lf 141304358969585))))) (node (node (node (node (node (lf 548869) (lf 17249050865) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 14362402902) (lf 12013838499) (lf 12013838499)) (lf 103916399648923) (lf 119311441748119)) (node (node (lf 385031) (lf 3211559) (lf 385031) (lf 385031)) (node (lf 128104984289447) (lf 138549740404776) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833759) (lf 2883664)) (node (node (lf 30238247673875) (lf 3342667) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 139654083887216) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 16175177901)) (node (node (lf 120407060603027) (lf 3473789) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835849238) (lf 8781650092566125297862) (lf 9445818463007429755056))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 11275477032) (lf 12148056227) (lf 12148056227)) (lf 68723570860061) (lf 119311374647448)) (node (node (lf 1187857) (lf 3211569) (lf 1187857) (lf 1187857)) (node (lf 1342097980676988962) (lf 117659958689846) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 17248493729) (lf 15839297700)) (node (node (lf 100615985488019) (lf 3359067) (lf 100615985488019) (lf 100615985488019)) (lf 1466419) (lf 1663051) (lf 62129856897071)) (node (node (lf 4093878293) (lf 1187973) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 5839167571) (lf 141303956054201))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 15436226662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16980091061) (lf 122610245066907)) (node (node (lf 12013707411) (lf 3359035) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 14227767368) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 1071984270166769830)) (node (node (lf 18143619751945) (lf 3424615) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 7315497035) (lf 140203907735727)) (node (node (lf 2080595991) (lf 14362386518) (lf 2080595991) (lf 2080595991)) (lf 12416639145) (lf 14430134419) (lf 141304224522429))) (node (node (node (lf 630829) (lf 3522841) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 119856968712216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11732696719070564040734) (lf 995415378645057692)) (node (node (lf 83418980732527781374738436) (lf 3342661) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 126458199326806) (lf 3288719399) (lf 3288719399)) (lf 14295802051) (lf 15906463915)) (node (node (lf 6789122479188201341064) (lf 3391859) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 5436465223) (lf 1657386792661942320)) (node (node (lf 2214830105) (lf 1187975) (lf 2214830105) (lf 2214830105)) (lf 9150418326558640242840) (lf 121510599237781) (lf 141304358756543)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 801734203301724323) (lf 15436144742) (lf 801734203301724323) (lf 801734203301724323)) (lf 105015911211163) (lf 122609976631447)) (node (node (lf 647215) (lf 3375401) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 12080185396) (lf 128105521160357) (lf 128105521160357)) (lf 17248542909) (lf 23622975520)) (node (node (lf 47832447000599) (lf 3375445) (lf 47832447000599) (lf 47832447000599)) (lf 62125695688745) (lf 1035945575395639430) (lf 16980484301)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091751) (lf 62127843434569) (lf 203416228479026))) (node (node (node (lf 565253) (lf 3178761) (lf 565253) (lf 565253)) (node (lf 12148121765) (lf 12215001142) (lf 12148121765) (lf 12148121765)) (lf 11658900734477227884572) (lf 190221619183690)) (node (node (lf 663569) (lf 3424565) (lf 663569) (lf 663569)) (node (lf 12550774955) (lf 136351656640566) (lf 12550774955) (lf 12550774955)) (lf 1153025970829459616) (lf 56631493189671)) (node (node (lf 6715326495144419672198) (lf 3539291) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187603) (lf 113813212455107) (lf 69826438291503)) (node (node (lf 14832345243) (lf 11275378728) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 6107619411) (lf 140754200232120))) (node (node (node (lf 79790579942186610048679940) (lf 3195157) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 16644186232) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 999920078253867162)) (node (node (lf 14161207443) (lf 3522875) (lf 14161207443) (lf 14161207443)) (node (lf 11611234469) (lf 16107044936) (lf 11611234469) (lf 11611234469)) (lf 14161600707) (lf 16712016103)) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538930286613) (lf 14027432139) (lf 17114718415)) (node (node (lf 10805829783) (lf 15436128358) (lf 10805829783) (lf 10805829783)) (lf 136901614297257) (lf 1744981) (lf 140754468700348))) (node (node (node (lf 1679505) (lf 3277083) (lf 1679505) (lf 1679505)) (node (lf 31338833158153) (lf 138548666662936) (lf 31338833158153) (lf 31338833158153)) (lf 17114325179) (lf 122610245099727)) (node (node (lf 99516339626131) (lf 3260743) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 139652339056726) (lf 4228243499) (lf 4228243499)) (lf 47833655337027) (lf 130857723052202)) (node (node (lf 7969822190145161576584) (lf 3375481) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828761849185206420) (lf 7449731143) (lf 132507192074449)) (node (node (lf 10805813401) (lf 11275395112) (lf 10805813401) (lf 10805813401)) (lf 34638710399003) (lf 990910679573217428) (lf 140754602934462)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 16644104312) (lf 29140078338083) (lf 29140078338083)) (lf 855787295844155546) (lf 972895731106496662)) (node (node (lf 1695889) (lf 3506473) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 126455917625396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819243169) (lf 1594330349826490402)) (node (node (lf 84023517438318590189256710) (lf 3490133) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702701) (lf 44535120453641) (lf 16175177901)) (node (node (lf 981886983818403986) (lf 3506559) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642742935) (lf 7583965261) (lf 3080313))) (node (node (node (lf 1613957) (lf 3195149) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 1187912) (lf 56627600613411) (lf 56627600613411)) (lf 16980091067) (lf 1558295504352788506)) (node (node (lf 1712273) (lf 3359031) (lf 1712273) (lf 1712273)) (node (lf 12550758563) (lf 116560715481146) (lf 12550758563) (lf 12550758563)) (lf 1597507) (lf 1612345298024710182)) (node (node (lf 7896026205551422750854) (lf 3440993) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282405043) (lf 120410416439491) (lf 16175194343)) (node (node (lf 12684861589) (lf 12214902838) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 6107586579) (lf 25502392428))) (node (node (node (lf 237585) (lf 3211543) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 17046839422) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148511) (lf 121510733455565)) (node (node (lf 1220629) (lf 3162431) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 117661971955796) (lf 12685025453) (lf 12685025453)) (lf 42336097181763) (lf 136904835915945)) (node (node (lf 101715094462613) (lf 3309935) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608782356) (lf 14027432133) (lf 9372026984762097385646)) (node (node (lf 12819095707) (lf 16644087928) (lf 12819095707) (lf 12819095707)) (lf 16711622837) (lf 1531270608053633044) (lf 25636626542))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 10920724715757726105608) (lf 102265856147496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17114325167) (lf 140202699612319)) (node (node (lf 117108525703317) (lf 3424585) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 138553095848026) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 1941613)) (node (node (lf 50031738740763) (lf 3473785) (lf 50031738740763) (lf 50031738740763)) (lf 34638441930775) (lf 14966989007) (lf 141303419347177)) (node (node (lf 2885984291) (lf 12214919222) (lf 2885984291) (lf 2885984291)) (lf 32439015923739) (lf 1761367) (lf 141304359002361)))) (node (node (node (node (lf 1335443) (lf 3326211) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 17046757502) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 119311441764505)) (node (node (lf 1433759) (lf 3244331) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12685025441) (lf 15906414757)) (node (node (lf 118207768879251) (lf 3424599) (lf 118207768879251) (lf 118207768879251)) (lf 11879686313) (lf 12101424440460528091144) (lf 16980484269)) (node (node (lf 1946378261) (lf 1106053) (lf 1946378261) (lf 1946378261)) (lf 828762948696850582) (lf 114912791199888) (lf 25233924152))) (node (node (node (lf 319495) (lf 3326221) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 14362484822) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021037) (lf 121510733439179)) (node (node (lf 1812127763) (lf 3506487) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 131953878499386) (lf 7315234859) (lf 7315234859)) (lf 6644342851) (lf 128108608413863)) (node (node (lf 31337759301653) (lf 3195235) (lf 31337759301653) (lf 31337759301653)) (lf 12550856883) (lf 981897982156300482) (lf 140203907735783)) (node (node (lf 1302559) (lf 1089608) (lf 1302559) (lf 1302559)) (lf 12416639157) (lf 14295916739) (lf 208915598770236))) (node (node (node (lf 368645) (lf 3408153) (lf 368645) (lf 368645)) (node (lf 6715398561535624495238) (lf 102264782405656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672815) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 136353669906516) (lf 15906349229) (lf 15906349229)) (lf 11953832472922519257092) (lf 136905372803241)) (node (node (lf 88520954912905) (lf 3441009) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447603) (lf 15906611405) (lf 62129856716849)) (node (node (lf 14966841503) (lf 17046741118) (lf 14966841503) (lf 14966841503)) (lf 12416524441) (lf 121510330785989) (lf 210015244632126))) (node (node (node (lf 253969) (lf 3178789) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 119858042454056) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866551) (lf 1004422578034032798)) (node (node (lf 7822122132367603810436) (lf 3162443) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 98531217785703672605851654) (lf 1639378441399271468)) (node (node (lf 87421711769747) (lf 3375485) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 16040714443) (lf 9445818464107210014896)) (node (node (lf 6644129827) (lf 1105992) (lf 6644129827) (lf 6644129827)) (lf 11584834533905444192282) (lf 188022327492630) (lf 17249067257))))) (node (node (node (node (node (lf 548871) (lf 17249018097) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 14630469639) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 122610110881991)) (node (node (lf 647175) (lf 3227943) (lf 647175) (lf 647175)) (node (lf 128105521160359) (lf 139649252048936) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 23622975520)) (node (node (lf 47830433718291) (lf 3359055) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 2072813)) (node (node (lf 120409073885339) (lf 3506557) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579116744491030) (lf 1712209) (lf 811091))) (node (node (node (lf 73733) (lf 3514795) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 12080021521) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 136354006220952)) (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (node (lf 11745468587) (lf 119858981978166) (lf 11745468587) (lf 11745468587)) (lf 17248428193) (lf 129757942939812)) (node (node (lf 118208171532435) (lf 3391835) (lf 118208171532435) (lf 118208171532435)) (lf 3691421747) (lf 50032947060803) (lf 69826572574799)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 31339772813337) (lf 6107603027) (lf 136904835801273))) (node (node (node (lf 1630343) (lf 3293455) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 16107044881) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16980091053) (lf 122610245001371)) (node (node (lf 14161191059) (lf 3391803) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 14362001480) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 127558852591782)) (node (node (lf 31338296188949) (lf 3457383) (lf 31338296188949) (lf 31338296188949)) (lf 6863008549520194945170) (lf 5436448837) (lf 17114718439)) (node (node (lf 4228112411) (lf 14630469637) (lf 4228112411) (lf 4228112411)) (lf 12416639129) (lf 14698569923) (lf 139104127525053))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 126454038577176) (lf 1384489) (lf 1384489)) (lf 12819325111) (lf 1135028616763703452)) (node (node (lf 86321931657363) (lf 3162439) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 131955757547606) (lf 4228259887) (lf 4228259887)) (lf 14295867589) (lf 16040681643)) (node (node (lf 7969714099905612644488) (lf 3424627) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 7449747535) (lf 1657386792527724592)) (node (node (lf 10625473221738958618640) (lf 10200743943) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1531963) (lf 119311307415701) (lf 140203773386943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 16107044871) (lf 1351717) (lf 1351717)) (lf 102816351084699) (lf 122609976533143)) (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 116560312827956) (lf 128104447385737) (lf 128104447385737)) (lf 12819308721) (lf 23622975520)) (node (node (lf 47832446984211) (lf 3391829) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 1035945575865442438) (lf 16980484269)) (node (node (lf 120409073868947) (lf 3408255) (lf 120409073868947) (lf 120409073868947)) (lf 105015642841255) (lf 7583965263) (lf 1728691))) (node (node (node (lf 1122437) (lf 3211529) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 12482723857) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685107381) (lf 190221619183642)) (node (node (lf 1187977) (lf 3473717) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 138550679928886) (lf 102816082649251) (lf 102816082649251)) (lf 1153025970829394080) (lf 61029808136231)) (node (node (lf 7895918115861830975622) (lf 3318163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959873587) (lf 13893214411) (lf 13503521126143398363182)) (node (node (lf 10805813397) (lf 12080021509) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 5839151171) (lf 136904768684216))) (node (node (node (lf 79791760533807327459983364) (lf 3227925) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 16912449553) (lf 100617059377319) (lf 100617059377319)) (lf 9298010295745849426076) (lf 999920078253801626)) (node (node (lf 12013756563) (lf 3178813) (lf 12013756563) (lf 12013756563)) (node (lf 12684992683) (lf 16643981384) (lf 12684992683) (lf 12684992683)) (lf 14161633475) (lf 15638257833)) (node (node (lf 10330428900450345598984) (lf 3342701) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538661720085) (lf 13758980293) (lf 17114718383)) (node (node (lf 12819112095) (lf 16107044869) (lf 12819112095) (lf 12819112095)) (lf 136901614297241) (lf 186922681647172) (lf 139104060407996))) (node (node (node (lf 1286277) (lf 3178785) (lf 1286277) (lf 1286277)) (node (lf 89462576903014139050622984) (lf 139648178307096) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819292335) (lf 140202699612375)) (node (node (lf 117108525670547) (lf 3342663) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 126458467762266) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 130857723052202)) (node (node (lf 7969822190145161560200) (lf 3408249) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846776247694688404) (lf 12322920481182758551622) (lf 132507192074417)) (node (node (lf 725166411895472272) (lf 12080021511) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064487963) (lf 972894631594852500) (lf 1153061708313116862)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 16912449543) (lf 29140078370853) (lf 29140078370853)) (lf 846779546229620890) (lf 999917878962077846)) (node (node (lf 1302663) (lf 3522857) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 131953475846196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17248542897) (lf 15906709701)) (node (node (lf 84023517546408279781031942) (lf 3539285) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702697) (lf 44535120437257) (lf 139104396091597)) (node (node (lf 981886983952621714) (lf 57349) (lf 981886983952621714) (lf 981886983952621714)) (lf 7010591510958326464662) (lf 7583965257) (lf 25233924152))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 14227767313) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665325) (lf 122610379350227)) (node (node (lf 1204243) (lf 3408183) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 1612349146650951718)) (node (node (lf 1253401) (lf 3473761) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 13893198019) (lf 17114734831)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 66524279021593) (lf 102157552558725185994768402) (lf 208915598770236))) (node (node (node (lf 368657) (lf 3227927) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 92369177608216) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705591) (lf 139103053766869)) (node (node (lf 29138736029715) (lf 3277119) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 119860995244116) (lf 15906250925) (lf 15906250925)) (lf 46734143692867) (lf 16712081641)) (node (node (lf 119307817394327) (lf 3342703) (lf 119307817394327) (lf 119307817394327)) (lf 11363446580124630417428) (lf 15906513101) (lf 1974385)) (node (node (lf 14966579355) (lf 16912449541) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 186922681532436) (lf 210015244632126))) (node (node (node (lf 1679517) (lf 3293473) (lf 1679517) (lf 1679517)) (node (lf 10920724719606218145800) (lf 11274879016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 17114325151) (lf 140202699579599)) (node (node (lf 117110136316053) (lf 3457353) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 139652607492186) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 68727060930637)) (node (node (lf 50031738707987) (lf 3506553) (lf 50031738707987) (lf 50031738707987)) (lf 31339772698647) (lf 16040730831) (lf 141303419347121)) (node (node (lf 6644080675) (lf 12482723847) (lf 6644080675) (lf 6644080675)) (lf 11584834534455804051498) (lf 47834326425623) (lf 141304359002353)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 11342749859) (lf 10200743953) (lf 11342749859) (lf 11342749859)) (lf 33539064504349) (lf 136903762043033)) (node (node (lf 1695903) (lf 3260715) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 17248526513) (lf 15839592644)) (node (node (lf 100615985504407) (lf 3473751) (lf 100615985504407) (lf 100615985504407)) (lf 16174686381) (lf 1477220814650114056) (lf 1957999)) (node (node (lf 4093878299) (lf 139269) (lf 4093878299) (lf 4093878299)) (lf 855785096552431766) (lf 131955422773392) (lf 25233924152))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 14630469649) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 121510733439131)) (node (node (lf 5570224147) (lf 3522871) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 131407143297191)) (node (node (lf 18143619768329) (lf 3228003) (lf 18143619768329) (lf 18143619768329)) (lf 12282388643) (lf 1679437) (lf 132507192058063)) (node (node (lf 2214846491) (lf 14227767301) (lf 2214846491) (lf 2214846491)) (lf 101717107974313) (lf 14295916691) (lf 208915598770236))) (node (node (node (lf 630789) (lf 3424537) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 10201137176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672799) (lf 139103053717709)) (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 138552693194836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953868503918561476612) (lf 1117024664621465768)) (node (node (lf 119307817394325) (lf 3457393) (lf 119307817394325) (lf 119307817394325)) (lf 101716973740197) (lf 8707854109071898132676) (lf 1657386792662171728)) (node (node (lf 8191210140627843104918) (lf 139271) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16711622825) (lf 121510330785941) (lf 210015244632126))) (node (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 126455112319016) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866543) (lf 1144036915530088606)) (node (node (lf 7822230218758660702340) (lf 3195211) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 139653412798566) (lf 12819226795) (lf 12819226795)) (lf 98531217821735768159698950) (lf 1974509)) (node (node (lf 102815008792731) (lf 3391869) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947558) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 87650737709102135901454371) (lf 14227767303) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559987) (lf 1540278906820018198) (lf 17249067249))))))
set_option maxRecDepth 524288 in
private def p2471334 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x301a608c3d104560a52607c7210f3e30363eb8c0b92da30264c6898a980f26ac11889a1133200ac0148025180e1e6c4b7882111560d5c4d783d10456014414c4c07935600b4013879b12ea209447b89bb0a46165c36c89ce980b165c2914c03974a25b2600c97112e625725ffc66f0c312ff627986b097f723dc5fcc96112e92fde4cc802517eb0d0419f8022977f200c5dcc3c90f5514ae39a86c286a32fa43d542a3854608c40a081c50206016c4cf802b004e00044cb8351021a26cc29589d3177209e4446888f105620844c588ab17ea26dc0bc833d177e21a41d085611022114423e884113b6023c17887d697eb2ec45f6cbf3135d2f561948356977308c44d98bed05ca2ec44d7805b133e00044cb8bb9011e2104408886902f20ca45f28bd507ee2fae41588c4977315845dc4bbf867a1ab41d04bb9934226641e4839f08e211bc051452b828200ac013852b17d51ab64d0899908f611e4051452b85ca0d4408689b302820714081805b133e000c00089970a56023c42088431022205443488870f3e05ec123896d105624644b1898b0b5a08c42fc86af0d5a1f544ed847307420c943c6452b838a2ee42958907905615be4b6879a8a570b940e2805f00ba016c4cf80050002241c48c8bd902f6219c436880d1032228c48183130e4614ac2b74bb985ca016c0018001132e091c442881110d21e7c0bd896d0b5a20ac48c89250bf215a431648ed8ff21f221a8c2a3046205040e2810300b600ac0138001132e0d444d9811710aa215c42c8811102a20644348843111223b40bc8bb913a62ec44d78bf3115620844478bbf04f12fce1948bf1805600a41ab4bef87921eb25dfc231176226bc194899f132e0b940478be517aa20ac5df8bed88a20f241cf4be58616078420d842113ae0f2440184b2977f0c2c0f088c513160fdc20d83c917ca12ca5dcc99f132e2ee411c8bbf011d2fae13c8bc987ea224a5dcc02d0056009c0028003132e091c04682e5137613fc13c889f8a3e2f2c44a4351854605040e2837b06fa08ec11b8bc9113e274c4dd805d133e00b40138005132e2ee418581e1005600a45d588f111e620ac41088c5131622ac5f583f706a226dc4d78be5085e0f542594beb86160784015802908362f942598be987aa0d5c4d74be78d9a1ea25f2c7fd100e276c4e787270fad227e0e28141046e08ec4dd889f11d7267c0168027000a265c0478843102a23ac3cf84ff12ee2f4e28f8bcb904e23e244fc141175623dc1fac82512ea1e6a1f8c7070f950a8e11882eb113e2f2c11d89b3038a0a8c1f883f50282040c0158029004e09e4447889310422094455897517a52f8623989da9797227c0e282eb00ba000c4cb8be117952f8e48e897313212f860a0810d17912f7e1ea8bcd900e1eaa5e4c99f005a00ac0138005132e09e444a882711f226ec5d5851f011e13fc5e3c843176b25ac475489f838a0bac15183f107ea08c40a0810300ba016c4cf80030002265c44f817b176a26cc5e489c3179a2f54415891917b2023c5e3884097bb26ec5edc4f50a3d2f662d68bd789f217e25eac02b005222a44b68bd386a226bc5d88bd18f36274a5e7c3bd17652f36175805d0006265c5e5c247178e22125e4c2eb00ba000c00089970bea045c42a8bc79022226c1524bb5838a0bac086823b17692f1647b8bc38a3e26ea5e0c5a70ba52efe3cf8975104a23dc5d589ba977b00ac014835117771e6c5c1cb8311552ed602e899f005a009c002899713762ed45dcc08f107e210c4068815114623ac27f851f11ea208c49a8313176f165c3424bb5975623d441189350b161a125d5c02d004e2eaa5d9c4450965227e175805d000621b440c889f05492ec619a83c307392ebe3fc8bad888a1f2a5d5c51f0aca148a151c05d00b6000c0008179054621b44a9889e97530ca42108352974f0c9c1d2823b06ae1ad44548ba5931a25025d1c1b90cd215442ae86f097431bdc37c8066973f139c2f3836f08862e76220807a971315445c44b9b8b72186c3094b998d461a842ad871500f52e5e35186a10ab613a25c6c58117192e563a9858101452e4e15a86f29723093436a86c6971f1cd43794b8d860e028a5c5c7fb0fd12e262a987c8970f1e3c202864c970b120423f80a2970726044b74b818222043c5964b7f91762df64b0894696f703542e84b79841e1a925bbc0cb0f212dd624086790fe52dce0c7864c96e311ac2094b6f821a0e025b6c23b06fd2dae0868b6981c22d9e2fe85d116cb2d6c48c4b638aba1ba25b0c6e30fc21f2a5afc4090f212d7606d85d096b720ac4864b598d4a1a7c36d822e96af20ac48c85f896ab196c03d4b53887e2cda5a8c343068a008a5a7c6eb0de60b742a9807a969b11b42084b4b8e9e1d340514b4990822d1e0338b45902220d25a1c80b001d2d0629d86f0967f038c59ec00f00ce202c4bc8832967725b459cc98d11692cde387870d00f52cd629c86730c952cce19b842f08252cc622b87d6965f14d42684b2d847e0904595c00f011e203c4bd884096532044593c841011d2c963da8b239046260a590c4c70dd12c7e2e185c500452c7612686c69637048c30a4b1984a61b1a58bc22506760d8c0118b1589ca17ba589c78f0b7a16fc07b8023162308741b64b0f81ee17ba2b7c4f90b1e15ba586c031018606a40c8809100f5) (ReplayFast.packedGroup 6 0x224a5a5c66d110f14e432943f3977a11444e18141038a040c02d802d005600a40138001132e0fcc5a589b3022e0f246258855073626bc40883250f1e0d5c43488ab116205ec410882711e624545e089bf0c36221c30a4b4b88a209140a081c502e2040c02d899f005600a40138001132e0de463789cb1696276c22b845d136e05e45998869135e20441ab8841115222ac047882b1042262c4478c6d190a322613a89aa98db201c3ea8727139d2d2e0f0802b0052009c5a589c718da321e3fe8c858daa0f7c3d54c6f88a205c402d899f005600a4000899718de276c22b845d136e05e443488111082023c3958b33135e0d5c4548c819056262c3ea4c6f83c200ac01480270ffa2d2c4e38c4718db26ac6378c6d135d31be3fe802b004e0f543d6861b04ea26fc44b8bc11052245a623c3df18671b6c3d543f3977a11441228141038a040c02d802b005200044cb89d3186626cc08b8c4b10aa26bc408886902f20fcc6144c3393a60de462389d3005600a46378c3298ff1cf43f54c6f93a611440f0817118fe11440b88c8107a231ba641c65f0f9131fe4ed845718fd32061f68c7f966626da5a5c9a1133219bc0ef8b4b0fe531d61e881e118df31d4256844518dd31f661d879a98f725bc63cc98112fd31d63fc8c6f8f32275c61dc96f187320844bf87b8977b270c61c89d3048a05040e2810300b600044cb8bbd1366045c429885510ae20344088815114621a44218179187605ea632c61b0f5d2fde1e68bf698b7316c6324c3b805600a40138c3b135631d44e58c6f18ee276c4d08999133e00ac0138025132e2ec4625825b04b211c458f80a30ac2141c04786150c3626fc5e0890d121e20ac410898b111e1f7c174826e98ef0f243fe847307360e7c3c7825b054531d64d5813700ba267c0158029004e1aa463289db18e626bc1948357115222ac41588211316223c3ef826f0e421cb41894c738792266401283351762312c181825f003a08041b4836d0886123407e8c718c361eb2637c9af065231b61ab8c6b91562084447827498cb07844cc83c90ffa11cc1cd839f09620cfc17b825e98770f3461d89cb17ef094c36a839d17ee141458c4c3b933e00ac014899718b6276c63289af06520d5c454882b13161f7c3958c3a98cb26844cc899f004a265c5d88c4b049e092c2388b1f01461584047872d0fbe262c415890d178226fc5cd861b0afe18525e0c02d00522f0262dc3cd03c21ff4239839f09620a143d54c558c361ea25decc55135e2ef44d58c5b139631941bf878b07aa00b40158029004e09d44478821121e174c4df8c698c36319e36687ae98cb00ac01388b51056318e446827498c300ac013827498bf1ff462ec3d50f55316e016802b0052009c13a888d111e20ac41088b51282243c1bf87890f161ad42e984eb137e186c62cc5b90c29315e487882111e6148a62ac02b00520c9c1ab8c5386fe2ce44544c4d8ffa1eaa5dec3df189a0c94193832f135e2ef44db4c5188da2cca626c02d00520dfc62688b50c3620ac4df8c4f921a175a626c02b00520dfc45a882b11520d5c4d78c498db6304a61cc24502820714081805b0002265c61c89b3022e21544088869189205e2625c335077a0e6a624cc4718920c9419489af077e0e6c2398c4113b531261e28c4113b611cc1cd8335185626ba61ccc39188f26ac622c02b004e2f265e4827497f32fe44494c438ce21862620c799187f25b461ec82b13161f6261cc907064a0c9c19789af17af26dc1e88bbd885e08ac1b4490786fe222648388b48fe30c8425942a39342266415186770cf2028a151c9a11332186428386bf014611dc3f842458282071408182a311120434122488597760d4a1cbc7370fd109164d985f5135608c40f08137005600a412289d3079a2ec41ce839f135e0c9419e8451136e22141ad88ab104223cc5de839713952f0e29d8652977b00b401386d51632221e2758bc2910b2684012841b0842275c40187ad0f961f34259855d063a01ec3308624872f016c4cf802b0052000c000899706b622a441588c512320fdc1758243110a221c408881510d2210c0bd8bd9011d091612289b3135608c402d80030002265c22882ef04862214408886902f20fcc1f68bbd135e0cd41df8396848b26cc4d5823100b6000c000899718722f5c12288851022305443489af065205e25ebcc390f161e6c4b6882b131624645eb832500b6267c0008997182a0e844d78329136e05e423e886913b620443eb884118771cb404748b3905222ca61ccc2b182a26ba61bc3df06420a6a61acc31121d30ce61489ae98632084617c96f0f3130b6223807a980f302c3cc4889854626ac1188141038a040c02d80030002265c60389b3022e215442c8811103221a4444817904860bbc60a89af065230ac4e983cd17e60e7c454882b131611cc3ec89da985700ac0148c298f3625bc613c98111560d5a60ac335077e0e72603c9c3054626ac118814102e2040c1bd837d180e274c36d8c14984b209c48a4c2390061eb2610c4eb0c29307e1ab8c1d922a305e49d88b0982b078409b89a1133200941ef8c151396014414d8317182d306e4798c199302243a60bc9a113321ebc3d586c7092e141c30381df0145305601680270f561ff440389bb13b6273c2cb87210a461f5c60488f098270f643d74c07826e)) (q (ReplayFast.packedGroup 6 0x11444e18103005a00ac01480271006275c67c89bf0bae243c48889151042208c413885d111e260c45881510f72078420d8cfb0f5e12a436d830b04f226aa67dc02b00520f241ea89b3135e0de41ab4cf9900e273c01680270b72185427589bb0b2e146c67bc8f5104624d43424cf59386040c01680290ffa201c4ed89cf19da186c4df89bb19e7165c6794ced805a00a44dd859719da26fc679c5d719e3243c4108cef92661a12676c597005a009c2dc861509d6146c61e88f099d70c9c1ab4ce9980a26ea673c5970d1933961e187ae99c710ec3e74ce18e2601ea5fbc4450f99225e13a88299052225a448c6ff0efd204639587d4848b25cc448405f994a0d6a000c2450206000408689b300be274c670845110222fda670cbf7076a26bc625847313b6337e61f879499a71c5c65c4c9388e6312a02fc245000204344d981031926114463789af079220541cd89b7064a334c1f687ab00be33761d88cd899a700ac014880313ae1084652835896472c8c4564c93800204344d982450206324c1d18cd313b61ff42398c6f19b726bc1d887ab19b31b6c4d54cd796462442669c103048a000408689b31926334c61e8bdd874623c43d58bdd0d9a272a5eec02d004e2f7266ac02d004e32145ee89ca99a7201c668c9cf0fb2262c41589310d1a165c4dd4c95991626fa649c027005205444308825112623dc02d89af00be217441088ab00560f2440a89b707de0d5a40ac46719290dde12986c280b700b40158027176208c413a8c931375001619e847d0825000612281c5020600044cb837706e6045c42b88151086001402d89a11332267c4cb8bf7076e0ed44d589af182a094c1278c4b139611cc23889db01461584047872d199f1f5c666c98b196f20ac658c96d0f29315e33b88698ea21fa202dc45100b620461d183b507360cd44d7405b8002016c0e2899706e6045c42a881110d205e41f68451048a040c02f8c4b135d2fde0148027196d2f565ea89ae800b016c0e28001132e0ddc1b9811710aa2044434817b02f2270c1228103005a009c4e9800508a20fb463789af00be0e8c1d889ab17ee272c65887ab0f5a1b7430d89bb139e26fc2cb8c57178132c63fe880713b6273c39086890fb71f54343cc091261017e0158029004e05441ad884110b900164e9805b038a00044cb837706e6045c42a881110d205ec42b8815108623fc4e18245005a00a465883a30fb61eb430d89bf0b4e175c486890f10562084492893300be001431686870ac614a2665c303014533262eb859712221a3c663c82312691f6e4cf89970ffa201c4ed89cf0d1224c4415898b0fb61c9c394808e998b24543dc8827130d2d6e5ad898a996300a4013815110be208c49a868885c70b8c1524bd18da21ea21bdc3c30f590dde4e18245038a00a401389b306ee0dd41be837906f632c45e84cc390c6330641389770f3132fe3468cbd8ace1f52658c02d005600a4013815110ba218441088251156224c47b835104ea26ec636c9ab0a461b7465d4bd387aa1eb21bdc029004e0dec5e8ccb713a521064c088aa86f7016c4cf8029004e00044cb87fd13b6117422b817910d22044420808f18da262c415885b02a10dde1228029004e2f4c658837706f6054442e886110c620844128827115623dc4bb8bd113760fcc1a8c02b00520d421f9c02d004e0fcc2918cbb8b2e273a5f4c02b00522fa43d64ca9805600a43d683d5195226ba658cbd3048a05c465883a307560ebc4d58c3313a532c6014802702a2216c41588b506fe0c9c19789af136e32c462889da99731c6403d4bd3848a040c014802717a6276c3fe89d3075e32de3cc8151196b25dc659c93b10c52f4e016802919620ebc4e98803100e275c4e78bd3137e175c486890f122220ac4108823131624cc4c187d70d1e1d643da4bd3805a009c30d85b90c2a13ac3ec89bb17a62652658c029004e054461e885a995f1e5c651c82312e1219e4bc886687e71b4436e89cb047626aa1f4c97b10d109160e28103028209141f9810d07d130ae19e8ca287d326cc0f083e908a211cc237846713b626dc62089d31856275c3ec898b1056223445488f1195632b6016802b004e09d44dd89ab0a3e13d464289ca99570f2423389b7091a00ac0138ba9135e0cd41b4822b191130ae0158029185626bc1948ca986ae329e61e88a898570f2440187ab1342111419a8bb106d212cc14082d30dae0c8a1f4c9b3005600a41f489d3079231bc1cd839f135e0c9419e833f136e30ac4eb842106ae3296456882313061ee2615c9a11332200c25684b10f56111c17b828506461b4412f43e9936600ac01480270f3225bc4ba8821104a22ac44983e9189626bc1ad841b095a12bc1e2830b04dd0fa64d983e902e230ac4db8c9d867a0e6c24d8412985732744eb43e982e20fa464c89af18560c9419489b7194710d42094ca18e6e1faa1f4c05b133e00ac0148001132e1fe4402879913b6273c4b6896f105620844c588ab0fb21f541798727011e21046258811135e21a41ab835b07d205e264fc5f90ada1f5264ec02b189626bc5dd8ba899371c9c3ea4c99888a0ef4256426f84de26aa64bc43b0825325619e839a991700b40148c8a9927147c4d584f504a6272a648c74d0fd1323e4ba8b7d0d653236273807a991716942e94c6f866a0f0c1cd4bbd904a) (ReplayFast.packedGroup 6 0x22c44db8357102a33225f4c6ad137e2fa441088f3005a009c4008ce9139d2fa6016802b00522fa21f9c02b00520c9c61383f28d5b00b40158029004e16e45cd861509d615fc4dd851f11e6208445583570d5a332619389b299771b5c65d46ad805600a41ab8bf3064a26dc356839a80bf00ac014805e998700041f089a6995b1f6460acbe30bf1223e4b9891c80b7223c60a8bd30002269c1ed87ab020618844df89bb00b6316a655cb650bf132264c68918982b223c00089a707b6040c4d08999004a201c4e789410f5e2f1636d89bb00a605b40b581e101ee2f144df4be196b61f524a0c621137e26ec645859719e1016e4878913104220941f9805b1365223e4e18001134e0f6c30f87ad0f5e040c3fe880713b6273c676845119f231bc4df89b318b6243c41083f313750d460f0816c8003040c1a889d3000204344d98941076e0ed44d589af18962f8460a8c4b04a611444474c75811e1184630c84512a6235a622c2310d6d30c611586d90d412506000810d13660d444e981031282276c3cc8473189626bc0158029004e25bc4ba8821104a22ac4498357064a0e6c1d083c5046232224a0c02b00521e644b78821115630c44a089ae98631e644b6882b131630a65f28c4a97af1c043e448eb89ea1ac2000c10306a2274c00088eb13660ed4618802b005222ac4a0cbf306ae26dc192881508ce0f141d089ab04623112475c35113a60ed4462c02b00520a8e1938c2880030d444e980011366040c4d78c4b08e6276c19a83bd073a114415183b71356094c447c9cb0f2a25b4415898b0fae1c844e7822b0db21fc637f86a085470d444e980011366040c4d78c4b08e6276c2288c4084df214c4bc886e8003040c1a889d3135e0424447800104de276c0138029075e330c0a881e1026e1e644b6896f12ea20ac4108825118a243c47b8c5b137e0a8c4a087f1135611441e884ad083631d2151c9c30b7223dc0f089a1133200944e58c61139e26ec475805113560f4419086d309620a6c23a82a291d723dc5d58c45046e23aa3f8c1e1075e25045eb8c611356273c3f8841b085e0fe44db426f935e223c13747f187a21fc2137c02700520d444e983af198605440f0879912da25d441588251316224c3ec802b004e11441be8457136e10bc25784ad06160f44137488f86a2274c4d789c3111e275c3fc844513b60ebc3cc8999004a25b4415898b0fb2114422b89b7066e104415a8ca9963e1e42447c35113a60ebc3cc8975104a23dc44789db0ffe31844e74c6d805a009c6024c61805a009c6744bdd866e10bc1b44bd7875e25044d58325065e2f5a4a0c23b1889223e4d787d3004e00a41a889d3075e1e644bb882710c605440f08975104a224c4b6882b13161ecc40487d908a20df422b89b7085e212463089aa90930f4419084a8903f023c40f884880b7224c47b805a86a30d4408689b30206223c1d181411282336c0818351021a26cc447814112822f74415898b18de11cc4ed8be588a21f625eac42107f125061d1802b005225044d78803100e20544eb89cf136e0ca42108359115620844dd893319cd250663784510ffa201c66889da913f25044c688f0911f009c014810306a204344d98001113e0f2440a89b717aa054463689af079220544db8329005600a40138357115222ac4158821118a223c4798cad19aa08c44d5839f04f211445f283f898db0d4408689b30206000444f83c9004e00ac6258bb108a211cc11889db186626ac636827497ab00ac014885d10c2208441288ab112623dc02d8bd498ef16b43174c738bae26fa636cc3d1119227e4d9889f0f4a200c3fe881513ae276c4db8c6d135e312c5d8845104621f644c5882b111a22a4655489f9366200c3fe83c913ae276c40a89b718da26bc44f87ae98db00ac1948421175222a4456882b104623144c5898307f61f543db829f0e3e1bd4375489f8ffa276c1e4802b004e312c5d8833508a2123411887d906d2262c140882b18c626aa1a8c9c302060d440a0889f07461eac6368cdd135d31b61d187ab17da26ec30d89bf026e00b401480270bae243c41088f30a46165c4e786dd0da226ac63983ab13652fb61d187ac913f227c30d89bf13762f160168029100e33244e7489f805a00a440389cf113e26fc2eb890f104224cc344489f805a009c2dc861509d626ec2cb851f0d1a331c47a43519386040c679889f0c3626fc4dd8bc508a2316c48789151042209c458835113660f2440a8c6f17da26da62dc02d0052175a5f4c8ab121e0d5c3c585d2978b26ec30d89bf17d2276c0168029178a175c48789151042209c4588351136631dc62d435187e61eac1a883d519510fce479888f005a00ac01383f304ea31b2654c327135d2fa630d89bf005a00a42eb8c3d12192f160168029004e054442e8821121e175a44fccf31386040c016802b00522f4c5f789af13660c9c5e289db19520df444f89bf19f60d5a44fc02d0056009c2dc86150f5a26ec27583df1356227c13a4bc597a626bc5f789b3064e00b40158029178a26fc1ab88b1104e24545e085d3138e168c3378612978b2f4c4d78bef13660c9c5e28825115e2fa2654cbd3135e2fbc4d98327195133ee4588827122a175a5e2c5b90c2a13ac0168027178933d6262850a99e7270c016802919ea186c4df89bb100e33cc4e74cf599ea))) (q (q (ReplayFast.packedGroup 6 0x32ac6b54d5787aa355c5144d6f923220ac49886889aaf16940708d6b121a20ac48c85fd021a35ba5b3ca39012a02444f2806d00d21a0c3358b67149a1fd46c787ad1b2e0f240994b67947a040c2d280b1015e2d9c2fe80d5123236444158a2912da03846ab8a209b2f02c40578069134a365c08d83cf020205ba6cbc0b1015e02444f2813501820f840b74d958e8e1faa6c7c0b1015e02444f28d8f1b2229341bd813307b605ba6c8c103147a169405880af012227942fe8919105625b46c881331aaf355c0b74d919b220cec08d8a211aae0db41158a251b270edc3cd4d91816202bc04889e5025e04d41e0816e9b1f040c51e80d516cf16945b34d8d991225b26c5c79b14993626048806901a2064a6c3c10d0bf9361627a8a349b0717f4660ccc11241360603489a5018e04026bacd7506a935fe05a80b30e6e35f638087809af71c7c3bf4d798b4a173a6bbc0b3015e0f3468b4d75991222a26b9c5c9032135c638f87e89adf0f245164d6d87b21eaa6b5c5a50ba135a612c86c89acf01b403485e50cc935963fb87c89ac704345104d61865e0e026afc3c3066a0da26aec5970ebd356e2cb87669ab312bc21a8a309aaf0e8c3cc4d558b5e20326a9c23b0d6935462d485ab1679353e19c833b0045353645a898d10b5352e06a836c9a9327844d080a501b2037c59e480f92f6203a5a4cb49011d351e08685fe9a8b04341c1489f913e14626a1c327070135061ec829c9a7f02cc05883a91a5534f606e83549a7708c435948339066019a69cc0b301620e8c1d484a908ce28b269bc3b50f3134d659289709a6711b42574d318b4a2d0e07085d096532ca441a480d901a2d0a697c451083612ba696c4f50bf134ae6918a2c9a53106c2594d278f2a0384692c977184a1742691c473096134860708354969717045a54d1f811e1cbc423892f12a9334e4bc88fc990716ec3264717900a334c61687171905334e3e687cb0cc2334a68ec7b912fa20ac4c58b309a37032c0964d19878a345e129829a985b11246164d138aae155434f4d0d878a0e62682cb890a79340e3f487ed08ee2e32674c50719d133fe2ac84e899db008428286c10d8e1d0412e4c738e821e0a5d5cb550e361c745d5471996aa1c6438b8bab904a01ec22487cc96ab1f243e5844710492c4e1d8804b02a1267e576861b15c1224e2e086530c961864064865d0321220e0e681d9095d209632e8b5487eb16e4272850109a1091e23987ec8007040c02d8b131356000c1d989af075a26cc64989db1896114461f879500b50176222836a8007016c1fa882513862c4c4d589bb00ba267c01580270006265c44988f704ea09e45ed8bab18da0b9418988a3101a20fc441808f0222091a412c05b13761e5400089a7020600b4014802712de25d44108825121e23dc28f84eb18e6316630e8c5899b31cd43604cc9846209d2589c10319b20e8c02d8cc9135e0ea44d989bb1626270c676879519fe272c4b684eb04a620ac1cf898b08e61b244ed8cf98e3e1f52664ccd9074626ec58989c300b600044d38ced0f2a272c4b789751042209448788f7191626fc07b8cc899b3016c66c89af118a26cc00089a70796016c66c89af13762c4c4e18103005600a43cc8ced12de272c410825311560e74192835699b326ec02d8b13138600044d383d719b226fc07b879b12ea209447b8bdb1396332663689cf0da62664012822b06da1a8c19d833909ca008a589c001134e2c4c30e89bf1992016a589c9bb00b6040c6898b13135e33e41d489b31a1a340c30a4cf9962626bc02d8d130206231467c89b31a1a1852589c05b020600b40148b131a0a26fa65cc1b30aba32e2589cd130002269c08189a11332009407b8b1302d217b42f781b30ab201ec113844106e1344e02d8001134e0e8c1eb83cb1a2626ba68ac3210955344e46289b29a23089c687c31d053934364cc80250f1e2c7c685c24b0739332666487949a0b341430a85a31a13174c48788211a0f25bc3ca4d059376340e2758cfe9a03328c3ca4cff805a009c6794cfd92c223da676cced17b533e6275805b005a009c4dd8cf38a3e33b647b882512ea1e52674c73f0d81337637a869e99b708c43644cd9986a322a66ac2590739334622b87d897b700b40138bda999325bc410890f18b5330e60c896e99770b6403d4bed8e4223aa5f4c3e10f592f161ed87ac80bf0f6c3d5405b93a6016c02f8001134e2f145f6802d004e188430f89bf1376270c5f48c8a978b0e8c3d5494188e60e6a02fc05b13a6017c1d18103005a00ac01480271282200c40389d7139e2f144d98815136e0ca42108359115620844798ce8978b0e9466c4941874600044d38807139e2f144e189410f5d2f161d18bc4992b1ed4613cc0912f92f1600089a707e7187c3d7405f93a6016c1d189af00be1e841d18001134e040c4d08999004a2f1202fc001134e1ebc30f89c3100e25044e7405b93a6016c00089a700be270c1f0802d004e1eac3d683f313762fa6487882111e632ec29143f38c42325202fc001134e187c66187ac80b7274c02f8cc300b626bc00089a70206200c40389d7139e2504016802b004e1ebc4dd83f30b2e26cc291881511e626dc41088ab17511ab64c187b480bf274c02d89af0002269c08189c30c3e330c35689bf005600a45f489d718b6245402f88270842) (ReplayFast.packedGroup 6 0x387c51687fd0f76292405980b1096212bc1d183d507be0f8420d8a29144a28843f58327021a1c7c710897d12fe260c4158821104622d44ad88ad07060d4c11d820f04d229143b086cd1c471bd43504e2188362d9c3dc8a509c3f1ff405980b108e638761e484b09c3302cc05884a90fca12ca70ac7bb1b9f373c5244df588421ee26f9c5bb0f211eee41387ff16ce209c40c87bb1479378e23e87ea995f322449847bb94a202d405980b11c2a28b46f98caf096212cc3f3841b0f061e0437a87bb12fe20844b78de2995f02cc05883a307aa0f4c5268a21195e04346fa8799083625b4257882b08a211b445a8d619ac228c26f9ca51016a02cc058806b00d228a470c87e708da1e0c3c08a31089e1bd421084b30f7a32bc52687a71be5386670a8a2d14520c9c52880b3016212c425783a3083637d44be8caf1056293445a83df07c21fac5128a210e7a0434522823b070537d605a80b31bea1efa657c3a3195d38562398ca09beb1bd439b87809ba32084694c97f0f692d9e40c8b67012a024432b867c904f206404a80910d05206640c8df5104e37445288d2914a920666fa8819104e37445288a5516ce0e8c70a8e191499386e39087d49c3302cc058856f1056262c3ec8451095e385e20d8c7c9c2b28b42dc861b0f52385430a84eb0dae1b3436d8a49148a28946dec72104761f546de86b69c2b186c3d483a3145a040c36b86cd0db629245228a250e4208ec3ea8991104622e44a283831c271e243594e0b812227940aa80c1025937d640c88271ba22d9c2dc809501221a0431c863b1c16293430d8df49c231d7c4c5898d12b137d65168a5514a2201c5248df50f460f7c1ea8493093628a4708898b105625f43dc87b508421bd451884131b3e1a82708ca2d012627943ea87d90e3e1c8422b8a4514621b0c5c9825c9beb295452887af1c221ed44be882b13161f646fa845108ae2ccc5184e11812a024c37a86cd1c1f1d543744e0d866e104a705c827012a02443408639103228b46e88a5114aa2d9c6fb879912da25bc4158821131625fc3ea87b50e3e382637a86e89bef02c405783a307520ebc5148a210c3a362e07b816e9033209c52a8dd114a22d9c2dc80b30162362c1d188190f72106c25484671462108446bcd57145120661b989e1016602c4052806b00d225f44bf882b1042262c49987d50fb21a1434482f308a232f40e184a9011e211440c88d708c20f9c6ab844e9bbb309c3dc4d8b9bba37dc6c54e078f6a381661387d49bbb209c6e88a5114aa02cc0588095012225b44b7882b1042262c4bf87d90f72114420d8681095218ec1de8a29084237745184e039a6a1e5a700c42118f932be65789829a5302cc0588d2912fa20ac4c587d91bff11442584d29816602c469487b89bfb0cd45144dfb8e4237e666687d49bef209c52a8dd116ce16e404a809107921a0431c8d5714a202cc0588a291bea262c415897d0f72106c21084a908ce28c26fac0b3016201ac03487d50fb21c7c22884a90de6113c20187909be71b5c3d44df18d1237be3dc8ded98f224ca6f5c0b1015e048c6efc3cf02d937465b380950122195c34048279bbe2924034806d0cde19a45b388271ba1348e05980b10ff2348a6f4c02318430cfc3c848f98eb21a12413c7f50c361ea4413888d8db62892413c7f50c361eb41d18a490b7201a44d28deb148a2f4c51a8a290b2e0f241f08a2d144208ec193804b104e09d4107888d105623c46f4488d812a279445a8383020618543838cf50d49209e44688951056209c45a88f9070614840818c209bd71fd430d8be69bd3148c29084d309d617bc30a80c101f5379e38f87ea9bcb03c41b74ddf80d201b433786691aff1fdc6bf4d59824631625b3c06d00d22d9c6ac866f0cc935666d68a551ab229246ef8701016a02cc40287810e3e1f544c5882b12da378e3ca86d71499378630f8bc49bbf1c0405a80b3100a1e126eec33d0825376605a80b310021b443c14d5996ce36b403680690cca170431c8d591bb228b26edc09300d600843798791067a0ada6ecc09300d61c1c3788791067a375e19f82b69ab3356452a4dd58d9a1d525e3cbc7011d374e5a887909ab335646e8ca4d1b9f28d46e6cbb71b97331c3ca4d59816602c451a8bb7126220ac4c587d908a2115c4018d589b932edc51a4dc781c20d5a6e2c23b0d65370e1bf8dc1932236fe4b988b89b7b26446ddc973128936e60708db79a4a1e6a6d8c0b1015e0e8c1da8db09b6b1c043e54db3816602c41d18bb29b632884091816c9b5f01a44d28123025203f25e7c0b301622f3a6d6c06d00d219aa5b3c09501221a0c036806916ce19aa6d5c1a10d112d9e5b38623147236843fa87ab147a169451e86cd0dae291451a8a491b5313d46d3c5970bf2369648c8da3905624c43424da187c218926cfc06b134a08141174d9d9242366649d88bc9b2f246c4c089649aaf0cd43c84b679b2e28e451e8d57149a2d9c2d2809501221a0c6cc8a211a561e644b6896f1056208448c890f1b0e35ac51680e1192628a2695c0b301620e8c1d78d2a9b371f1c2574d99816202bc0b681670746035461a8d6a9b2f0254048806d00d21a0c3fc866a998f331c4b84d57812a024403680691aae1a0c3fa866a9aaf355c3d64d9188361ee26abca3d1472355c1f08a209b1f209c48a8d6a9957)) (q (ReplayFast.packedGroup 6 0x1a40368df70cd539be27586a9145a170404889e512de25d44c0896112fe251c35b823104761ed451286f51c5e170405980af13ca025408e83dd052608ac10f850b0f2234a41a34e6989d628b405980b10e421e544b7897512e226044b0897312fe251c4c887b90d6e1f5c598841b047611445188a251cd637f61ee84a89ba71e742e082690c2535863ce85c104d2184c6b08a5504d21e742e0865714721e544ba8961128e25bc4c0890f134a27946e981230252184451084eb1bfa29146f4c5051bd137f639086b10f0e17443c880e11bf9374e5168d6114aa09a43ce85c10f2a25b44c688b5016602c404980910c22374c1d183a9145211142548e41090d374e51681030f3a17046e98e690701374e51681030f3a170405980b108a2115c5188435095239ac6e98e6d9cd20e0a735c09113ca399e0968d1b0192104a6e9c9a513ca0f74512823b148a14146e94d6184d21e742e0879512da263445a897512c2251c30886130206399c0918d61145939a619287909ac31fe43f68d3f08a211b46b04e67820613ac5108e25145a0ebc3fc87e90fda1c7c3a38451148a0e043c486b09ccb17e43588e6396fa247a605cc0b0fa939861a387909a5702d40598d2a9cbf14f43744e5d9a02260a72dc24d0d851e76034806d0f3a19a272cc9e5012a142a72bc33d0f2138c636686c29b9f134c726479d946a1e743fc84cf0f3a1f1452a8e3114991e762678a4d0f3a373c6bec0b5016635f2267c79d099d39563b28e5392c2257a727c4d3146a392e27a85970a31133e049806b134a025403687070dd61ba429e8021098e133c15b8b591c830cdc3c8479d8f3a09a4049806b00d226944f2809500da39047258a4d0e0e393c3aa86cd0d3e1a84721866509ca177429e87910de239465a882b69c9f1fd43e587ad09121fb2726c7951986173a725ce411b9d39262d68da89c8f37345244e4586761e42721c09500da0084101853d0de1390638f873714aa38fc6fc8a4c9c7f1c4405a80b3100238f636b87849c7716e43084c1784561b3c3514915922a305c1aa4e39979e1c443e58db9088a28a271bc72109ea38d660a87d49c6736741c04e29874e38a25d9c0b301620f545d94e2b803a00842e54e29821a03841938d6b07022ce44864e278d9e1a7a6edc37d0d6d37661c08b8106fd210e421808e9baf34d43ca4db389ea17fa6bfc5430a51359e365869e979f0ebc1da8a2d179e28a269fc3a31a7e36cc51448fd92f223f429448198e8e1fa23ceca4104d202c4057806900da19943348d671afe20640b28621074628d4526879d14aa1e6c4b88973126a2edc7198a488f3b18845268a350f3a29246ccce2b176d1e7640280b501661e744b8897313221f54695c71f1af923de38f888d980e1f5240ccd7f0bb209a45108d2b149a186c51a8a3d0b5a206444688f7100202d40598a4509ea17e4490893b132a35f467c8a5491ef1cd46ec488d94aa16b4049806b134a279452485970d0a24d4499893912e6260449d891d124e26546c3862d0faa28b4292871f1bb61e443798b511bad206630d8a3d146a1fd43f487ed0e6e29242cb88190f561d1c52284f50bf2247c4b088f70a42012c446481988a2186c51e8e1f08da28b45188d87065e24846cc88189b37043451e4d2b9b36295451085d904d238d45248e270ff234ac3cf4e2792ea25c44b68e2712c225cc4c68a3d11ee24d445a8a350c3238a42cb84eb0ff21a3c29087ed027e1144712846d1ac228b271acd9b14aa09a4719c7f7072d389e4b6898d123216b46c38e269b3728d46808d9a9c3b1b645124d9b816a02cc058893513222edc3ea87d914921c7c22888051b3535fe0818d7f14aa38744f080a5026e187451e85ad0bfa246c48c89211302263449d89271262265431786890d0a1f643ea819b037e32f41798e2d811e21144a9887503cd38766bf8a55020602444f28a211c5a28f409985ad0bfa2464490898d127625b44ca8e33149a02cc05887d908a2200c70e4e33816602c43ec8d3708a228a422283bd095138b652a85d90c3628d45268e2d0f8a38c605980b1100a29245db8935127225cc49d8971132a1e7c3ec83a308a212a2716ca55149a288404889e51c5a28a45e78e2f9a361e42716c0b5016602c469b8dcd12e229244b989910faa1f6438f84511b37366c3c04e218d0e1a2270cc457065e1f646e083809aff09a47108a311afe186c5268e29020638943fc8a2d0fda0cbc2288e189c57331c3cf4e299bee389e5168e258ff2091a6bfca3d0b5a040c2fe8a35123226344988bb71afe29226ffc0b3016237fa710c26908da18fe31f87ec9c3322241c04e1592ee37263478d89927624e26b1c46d0c7f1ff431f48218f2234a45a8463f9ac62084209863f1b121e4231fc63f0f2131ee63d87be904329343fc88209a531e3c29d8b41081e194a410c33714520cf451683a913ca26945a8878f04d201b40348a510cd214ec3298797081e25bc5a088210dea34a26b1c26913ca01b403489a50f8a358c3c78b51080a2f0c3344d638f8a01b4034866b1be619a25b3c2b5083120ae05880af07b618846c5482789d6040c30047bb8b5a361a134c8271c2a29343dd8a4916ce2944134846d146220ac6fa87b91452106c1ea8e18905725fc41088239266372240cc3a307c2358c1c04269903228f44138e15149a) (q (ReplayFast.packedGroup 6 0x39c43d08e7599ba1ed2738c0b3016239ae3da87b90dea106c34f87a7096538be479891b126614842ff813f0d1d382e20d87bc9b1f03846c789869b431c7c39087e914a9353e6d087aa927326944f28d4e921f1b34448879d071224e452886570e0e28e434f85a509a6173c4878981126618fe31f8a3492731b344488a490f3a09a4049806b00d226944f2806d0f6619ac2dd8a3512722954695c7471cd5224605a80b30e6a224249ccbb7126624e44c0893b12fe26543da8d2b0fa924464b989109bd3103c3c84b25964a24426e9c75f105737444ad463f976e2922202c29b14490e263ce8269012226944f28a3d0b820e2452684051056187c31f86190f2239d468d48b9888a0dba31fc4050f3a28f42e08269012626944f280950f2222e43298e890816103c5a8863f0a0a1bcc5a087010ea922e6134879d147a170420287911172195c05980b10126024403589a513ca025403684cb0a162d442748de91ba61f1c3e08819090e12ba6f4c9e5012a132c28586b90dc21a7a415c79d147a17041348611105622e43c8485f92e6217a45cce7911722fd2415c2690f3a28f41c48a4d080a170441586129a5f37a44c948b98996194a415c09113ca200c3d683e11c5d10162028389149a28f4034806d0c3619aa202cd2f145a294451e8389149a1e742e0826900d601a430981031b5a20ac5148e71080a28c42278df5130625cc45c8e0b14aa39dc2288e7f8ffa1fb273bc32707020e8c739c7fd0f59382e5188df5130625cc45c8a2d064e02cc058809301221f4c22b848707020e8c25444058f3a09a451e85c10c26184405980b1134a27945a884cb098a194c2f784050816382c2544e718f3a358451e4e6f900e2f42415c79d1b5a0e245268269147a17043098d2f012227944158e2e9cd71ff43f44e59900e2f4a728c69b06d938e63c585d09a5f28f41c48a4d0f3a1704134806900da19ac30d8b9b0c22186c1e487af1bd604a42e086cd00d226944f2809519ea17bc6ab80fa979f260c410c97311e90e2651e83890f2a294446b8a5512de26044bf87b908361ed437a897112e62644410879d0b822f3c7398a28979f02cc058809300d626944f283bd095211445e787d6904328b473888d714aa29443ce85c104d226944f28d2f08ae28c43cb896f130225fc3da86f5104137fe0d186889a5f28b446b8a5514a21e742e0809300d601a44d289e500da19ac6fb879712de25c44c0897312fe26443da87d71a571bd45e7c71f1ba50e2651e8bcf0712292446b8a550f3a28b42e082691a5e184430c8dff100a29546958cce917f237445f4d2f8f3a235c1c48a490b8234bc3ce8a5504d238e438f870113ca02543ca897112e6264459887910a1634a45184e398f3a1c44049806b134a27946e9c7910dd21bac29d820b1ca134be3ce85c1012601ac4d289e50a0a1e445a887010e6a1bac10582b6979f1e7451e85c104d22f3c30c8e7f0f3a170413489e5012a3a142854bcf947a0e2452481290246288469784eb1ba62014522879d0cae28e46958bcf0f3225d44b089470d621e1c71c4de996fa1ac26e9c79d0b8237a2697ca3d0f3a17041348e7691af0e24524873704d20e2452488938ffe1fa21c4c79d1126235c32b8a510c3a178c3ab87930b8202cc0588d2f148a1e446e988090f2a25bc4c0897f0f6a1ee437a841b0d4a1a7c25784b306be1b3c1c483e49ba734bc522879d11ae224c32b8a510c3a1704134809113ca1d1c40c87f31ac611cc5188dd30f2a25bc4c08e6f12fe37d45144d2f8f3a224c46b8a350b2e195c52885e30b821e544b7897512e225b44c0896112e626344bf895f132222d46978e5908a211cc2368a2d146237dc1978df506fe28a43da823b0dea289411586a49cb309a405980b10fe618fc38f8a310ebe37d437a8a290f72106c35284a906be1e42697ca510eae1e4c05980b114aa202439087b91a5e1f5a6ffc451145a02cc0588457146210d4254815b1cd5224e3ce85c11cb21e44134879d0b8218640818e83145a36b446b80b3016202444f283251a36056c3ca896d131a22d4449833714520ea41c08451086a12a231fc2690c7d224e51685c10c32040c06589e50122346c0ad8dff0a76224a745c22b052537fe19289a513ca2d440118a31067228a41d4838108ae37fc3fc8a549cb31e746d685c1134a01b472c850509d21e4473787070d3e1a943678d9e9d1302440348e87819e064272cc79d1b5a1704134809100d21e4472c801f0996194c0c887071a513a0e3ce85c104d23a0c73e85c11d0b132c3298e790f213a0e134879d1b5a170473b4e8181c2175a73fc5051cfb2fd43c84e7b97f614625fac9a513ca2fd273cc09100d20cf41a081909cef02444d289e50f2239d62e0861902520cf419f88930a76008a6e9c01f0a0a04b430c4d618b821e4246bc79d0b8235846e988d70b8229446d8879712de26044bf8e739bea395c5184e698e3e1baa6f4c9a513ca37a26e9cd6114a21e741348dd31cd229143ca85c10c221414516896f12da26044c6897f116a39cc1d48e6f145139ce0818a2d134a27943dc841b1cde28a46fa832714620e045a88451082239ac15a811d004539be4d289e51a9e1e42734ca2d1ba6040c6b08a510f3a170413486111cd22954738879712da39bc4c6871f116a1fcc3f4845107020cbc6b18a309ce3) (ReplayFast.packedGroup 6 0xc44452897b106a3c0406e8ba09c2b15643524ca1907e2b744a28aa31c2a2a3c1d4879712e225cc49a8f2719421bd47858adb064212c40f087371e421e02650cac5107e2b744a28aa31c2a2a3c1d4879712e225cc49a897512c2257c7938f2b19422b6a795c5971ab63ca61858ec90961385641f8add1e4e2b1421784ab095a0c840f08adb0b2e38543ca4f27907e2b747858adb06421ffc4028ae115be3c966eb879512e225cc4c887d50f2a25c44b989350e3e1bd456d86d90efe161c3424f23858e0d4a790c5870d1d3c7e2908523096e137a78ec4290f713c6e17982f106fd2ca65948ba081bb037421483549e3308a415682de9e2f11745a44c618d1a18040f184f118c120ee033892f10753c562d685f89e271bd43524f1189ea3c3635887870bf13c2e41f8add1b9a2b122abc77d0aae1e0a41fc3df107e30ca76ec5971e19399e4af8961126d368e0e884b0907f2b143fe880715c22b6c2cb883f163f1f544c5cda3131520fe3fe8ae1163e2b54562880715b6251455183df04ce28044e0871f0e521c843938ad90daa1b0436184eb046209441268e67151e3c245308edd107d3c26193810d074e0e0c6ce86009dbb200c56f8a391382106c2198b4f08061e442d185f91db71ee474dcc79123520fe4038adb0b2e280451b89bf13fe28e44e08e9b026e13ac28184cb01461ba40de81eb0dea023c254883f061625e43b3882d12ba013476cc97311ea148274dcb510046104c06887909ccf10bc19b836b0f22133476c4b1f963e311a654c61f0f592c7e65483df128a2a8c3fe880715c22b6c7848a8f1e1e187c3d08a61074e3a6c56c8a0114722704028894515462a3c1938ac50b2e399c20d84330862127c03d829b053a09341078b1f06a622bc3c8896116a2257c2718cdd0ebd399e5008a39138201445628597128a399c1858f0b0ec9399e14d8edb095209443c78b511cce1414360861903a23b7274dcac50b2e280451c89c10d523c3c30f87a100a23c2c3b2875f06161bd414d829d1d3608043c8822916b209945a8830516413c3e36d87ae9e1b1d7c785cc8112b13c261ef8ed499530f7c51c89c10e3e32a47848adb0dba0c843be84ab0f0610cc218855700f53c2638f87eb15c21c846428ad899531c7c50089c10ffa201c5708adb0e422b6436a86c10d8614141268b511951203e407800e9e0f0acc1844b458622019c5a288a491c725ac4714f0585ce0b941bf4f0385661042470c97b11c13c0656f8eff886a1f2a77cc71f1df13bf627586009df7030c0d481009df3180427586c49def1d1c3614ef58412081c2084ed996a23b640114ef389d61b02778c10d14c13bbe3a486c09ddb2f8c6c34c27984e1eda775c2cd08213ba63a387f29dcf1c7c3f94ee58e3e1b02771c23f0d261aca770c7230e4a31860478c6108c53b7e15a84109dbb160c0514edb88263b3c2544ed98186104a76bc20f06a53b561158bdc9ccf07342508e669da319bc3f94ecf8396069c0f74ec983c21a32601cc030f293b1e76386b0928b3b4456a833d078a20547648add147228041cc824f1d9e2b841298ad90462040c4a28c329d731b743d54945878a201c75c8adb13221c844b9891d128a17f43c386b2850b0a142584ecf8ffa3b3a764cec91da22b52769c53709a13b4650083c5067a0e644e0824b19513b3e3f587ed0b06076c0514ecd92c21c7c4a386b69d9716b456b4ec9878a0cf41cc825315b208c440a81030f2a25d44b68961131a251c48c8ac509ea1ad4763c7870bfd3b163b087b718f2256a761c23102060e7a760c419082206ac5a74ebf885e12a275ec6f50ecd3aee38386ea99c31c5467048e792f2239a75cc8070ffa2b6c57087d50fb21c842288ad91d6f094c1cc4eb5865e115c1fc4eb384b20e82758c1d903ba2e6a756c4f51d5a1e52757c7991d5b36343004eab930624d46ff87b89d53117c3ec4e119c222cc2753c6610cbe01ea752c68d0aca17e2751c49b091a0e62750c36d06d206d407e4e9f88e2047c1cd4b97972e3a7601a86a29d3700cc10f8b1e9d33155c2ce496592ca1e3274bc5110d093a5610f86a09d27306c28f4ccb808a332a748c74508fe1faa747c031006a17ba746c329064e2a7a742c5b90c3617b25c2c0a3170a3a12744c4851d0b19e43f64e83942a028a73cc1d90c31398600f80211cc139de4bc883e9b2f1e346cb85f89ce300c401a85f09c9f375c5264e3f88da1fca714c73d112536b60478113108a254c42c4cb7996e24626d0c32906a534fe3fc8d3e96ff11f41d0490f9cc617e2202cdad14920e243ce84050cae28e44878a4504d238fc3fa87ed1b4211445d98e1f08da28a45168a31065238a451083e1146a1eac27a86db144a08ec1d286b716fe0dfa71fc90f148a36b45248a550e421f544c5898d126218fa6d6ce3f08092c5e3fd87a8880b101452486d712ff02d405986ff1047201c3c24405921e29141c48a511b5a1e7420285bb134a2794411898112fe1ed47278e750dea1b6c3c886a5162e367a727ce4f146a39ae47a89731c5f24d45db440594a236b41c4890f148a09a405980b10bc618845108a350b2e13d47178787080a36843588943130225fc7354405816602bc3d287a11cea260c4b988f5128a148435a804b04621012717c90f148a36b451a838909ea165c3108a210bc62944717898112fe))))) (q (q (q (ReplayFast.packedGroup 6 0x76c0974f3d9b3a0e0a79dc1db0269014e0578052961b16ec272853b0be21ba44cc86510e122c3279cc01100260d1a72fc01d05fa0adc0358016985729940868aa6943b0084105853d0de527e6374857b13f1286650a86690bd528562f781b70bd5284619d85bf0f2127a6134865513d12836094839a94130c8c16b82cb0dd528161a38043008a0e7a500c03300620dc24fec047008a1b222fbc5f7070527e64c089f58dd627c6352898d840626324f6c6eb0d42082c4c649e98c7219644cc807a93cb36ec44784f50bf218043c381030d6a08c411d839f1555278e0e088b4934b16ec272899d8a7613424ccc6e905a21bca4c6c2cd045d260659084e71cbd008e4e8802292f327144bc4973938225ca4b5c9b512d525a64ec896892cf27544b3496593ba25924b1c9bd12c525864d8896092a726a44a9493f939a24fa49ec9ad127924ee4dc893a925f2724497497b88ce30aa051c9a5014524ae4d2892a924f268c4934041805e010201bc99b006d236e01288da80a700bc0294051805e0142027c0a7009d0136053804c809f00e4027404d80720132051c99d0145006e00d80a2803300640514017802e028a011ca11004525e6502802292e72804011496b93ea008a4b4ca190045259e50a802292cb2874011496393fa008a4b0c9f10045254e4f48022927f2834011493d93da008a49dc9f9004524be504802292572794011492793c6008a04cc0990045025e04b8022808f011c0114045808a008a020c041004500de01b802291b72664011409b8136008a021c0430045019e46d8066801f236c007408f925e023a40dc92f103521de49788769073254c41c481d92a6207240bc953102d240e4a98902908b25ac42245b792d616da409c96b102521fe4b5887e90af25ac42b484f92d6213a418c96b10611a564bd869491ff25ec47f489b92f6226a426c97b109923564bc88d4913325e444c485392f2214a43cc97310f124964c08964907b260441e49219302249a463c981118d211e4c6884691bb263449248cd91ba2332432c8dd10c9242e49d892a90f724ec49041ff92c207fa3c6c9690f1921e64b3878c908f258c3c64695927a1a52422c93f0d2916de48585b683ff21ec0ff483d90f207fa047c847011d20e6422808e80cf20f40334837906e019a40ec83900cd003e40e800e9037206c0074817902e003a409c813001d2e7e01a8b9e9dc31c847704ced803633b25c0c03b17012cb601e8b2c9a07011c6814719900a1c62405c02b1015327623e8c9c9d670cfc7594e9f878e3a7a64bc337192d23161d488c4972b011c5ca411580760452189c0ab0625079e05481e681cb00a4072431181560c4210cc02b0431045e01d8116822700ec0894243807a090a27dc03f09f513fe01f84fe89fb00fc27e44dd805a137226fc02d09bd013e013804e809b009c0264599815a166279bc8031dfd3cd61ea8bdc9dab0f4476a4bb390062eca74cc0b51d3137ae30f8dea91231b2c4484cf5808e33d267fc03519fd35de36a8d769a37010c68d459f816a167a284c0470a111436023850c8a1f011c287450b808e142a029c04100a5168605a85a08b3b02d42ce40fb806203ea07fc03101fd03f601880fc820300c4080432381660c8a028c04100a107be05881ee971b011c5c6412d808604b2097c043025d04ce02181328263010c0984263808a098a12ec04504b904d6021813489d300d42744261808a0982132c04504c9097e022825e845f00cc1174ecf81623b3a77dc0311df5202e3488693001e0864405897910f93cce5db8ac49e630cf475b4947900a251a797c5390c953cb629c86f090c7141c364451590c6145275cc3df1d71251e21a894709653cae29c86e89ddf160c2ba878296a31df42bb878490c7218c623497188a21f5a48ec231120d218e431851595ba1e544b889731322145247ac5390e921ba228ac51508da2f94570486391ea14542498467154611b45708a01147211a423580a308a228dc4df89ff1382201c4018adb15be3b54547886312e6247477784eb0a0e140c56a8b510f22168c2fc4eef8daa3bba431c9831322218c3eb48f58a2a23d456e846d15c23ca62288cde9e4f14e42c2495f8b82184247acad90a2a124c24b846708da2b8423484511402201c56d87210fae26444c9897312c223d44af86db158a165c3af86f50d3e1a84269821f0a460994024829a9e4b0e9c5b74f218faa3c2e343868c98f731ec3cc4f0184520a7277cc6e30d413b1e3728650915b25cc4564e7784521a826f3c27b0d8532e60d384ac994308c477c4c6192aa1cba5c2c7090dd2153c34f4b2983ae104a41fc5ad15a914567938a3913823c2c56d832116523c2c56d8321107e2b74792851496532b7c21a84af128f1f2c65c87cc928b2cdc3e54919855a1042431c7270e52218c3da48b59cee023a455cf290ec9218e7548f1d165120d629786e88a2b20fc56e8ac515c232841ee8a6107a22a3c4a28aa31a6e25dc49d886312da263448c88b512e225cc49a897512c2251c4af896f130222ac1d18f27064e379c5008a39138201441f38267146e27fc41a8adb06422e1456a810d07020e0c177823118c2145420d8353041e0a5c3698ad9174313d47634515895e07840a785150c012e163f68e910cee2e1241ac32714c228dc4df85970ebe1d9437a82c31e0a) (ReplayFast.packedGroup 6 0x1ea436686d70b723a3c4e48991115a3efc26790299a0a3a9a7f3c3c91541341638e87cb05b20b3c35286eb0de213942be8d049f831b3436b8fe30b2e2be27dfc61b0f5a0e8c3d485b91d0a3ea62f580d50d2e0d5420d87d093933f9c3ea405b9392016c56f8af51536285c52789d715d62a1458585a506523eac3ec8cd108b611645578fa9160e0ecc3cc896f12ee30646c485d101c23e527d4cfa917713eae2d28991132a24444478fbf10f1369e6688bb9155d016e6d3805b1612276c50d8a8715da2b847e08a9c80b7369c02d8ad515d229ec51d8a0315c62a442d383b30f3225bc4b68977183224846048d890ba218bc3ec80e102ea3eaa02dcda700b5409e5ab896ca04b3624342405b80b6408e8108a9880b7016c57990218f2a407e4b68fbd9812407202dc329203a16b44c889951222223c65188791b1217e42fe8795007e016c7de8adca03b1f54808c71f20071c1c37487c90f962e248084da79b4e2bb457085a52006404a6d3cda72026406e36b86cd15ce2b9456390198e42405e3ed8bb69b4f369c809501597722a22809c7070f921f2c34f8559202306e4332500f84ba3ff60108201172d369e36b900f151e3ff454b8a8d0b4a369a807c6cd0dae3ea456b8ac915e22bbc806c5a51c6d3f365f187d49f5316b419486d70f263ea47e685f90bfa016c8064fcd923621ec60c89950faa1c847e68b4315b540362d6803f09ea2b1456687210faa26444ca891110f236247de4fcd90f632244ca89310fb21f547e4845b08b21c8456d8a0f1f293ea62d686cd0dae2b647f18af91486282c5db89351266244444789210ba2173c317862d01c2036c0ba8fa893933f344e48af515d62c2c2d6900ba00e2ee45578cd11322223c6c387a90c4229b2804ccd108ae0e9411d8ffea00f1b5c3668b0315fa401671b8ad0939327245768af70b5a29544ee90030e0e1a843e487cb05b23a9a801c6d70d9a2c1457f8da915a540066448931176d3ffe6e08f869ffb1b3454a84f515193fee5f78aa49fc71b345654fc787c21ec24e4cfe31f8e27227fcc98f0fa93fde2c085089fd3361c5554fc78b5a3fa47ec87110dae1a7c7e38bd10bc61f227e3c6d70e221a7c2698fc71fea13d42fc891f10f633f44ca85190faa161c38f877a9fd33fa44ca8d89176e3fd64de8a351f5d3fa63ec87d51f961c847e386cd17713f9e7e387211fb329244e88fae9f9f1b343604fcd9f9a2bd454d8b0715d62a1458585ad06520ecc3cc896f12da21044908925181221127e6cfd91f9e3f327eac21710653f3e7f18fd51fd23f3c4c88ca31fcd3fce07a85f29fe316f427284d09f9f3fc449088411fca2724422c3b30fb2116422d87d50f0e1e644b68977191236242fc85fd1f9200fc26086ab0ada3f3c421821310893fc64b78fe69fdf15cc2ce4fed861a1d927f1c9c51fc53fa67f489c89fd7116c22c8b489fd30ca42d6884712da3fa43ca8a829fd30ca42d6884712da3f9e7f28a4187661e624e4c9c914823eba7f2c9d5149a3eba7f1ca3d1f5d3f8609c86889fbf1b443d54f9f865e3e7a7eec6211fb70f3c3d64fd9945226c47d74fd782ee2cf27eac9ad144a3eba7e9c62117d13f3e0e48fc9007e11643ea856d107221d4317868902e63f3a7e8c5970a413f3e1f681e7076236827e6c9dd14aa3eba630c03f08b21f545e3808f176e31827e5c457136a28b47d74bc7807e11643ea856d178e13f27e4c0ad01521a327e3c9cd148a3ebe7d786610cbe2cdc7e2cc2d0f953f0e520801b002e00644974fc187660ca42d2879912de25b44bb8c19124a32247dfcd890bf23ef67d686849f77137400788e49f73137447ec8fd11bd3eb626085650ba2173c06d85110a8e3eb27dbcf3315b53ed619489249f67070405e819b02f13ec61e787aa9f5f1f243e68449166d3eb626e88df11ce203434984fc9f5711647ca4fa98bf217f42b485110d0a24c460487d919a23e9e22c8dac9f4b18943d64fa3867e097a7d0ccd11f3f24944c74f9d971213442ad85590f9109be0e0817302ee079c13781129f37079c7ccc81d10e9240e0f38529120621d2480c529102624027cbc86f03cd3e562d386850d1232f441c887503ce066c0d0862f0ba224444944f9387d22c9a7c8c8ff0a513e3e2d685fc9f1b1e647c5cf8b075a0ecc5444f8b94e20ea45394f8987da18ba7c3c32f06fd3e1615386ee9f0717bc26286149f0319dc33c801a9eff0ad47604f7d93a6284c5258b0114d61a2434281e503c63dee2ca858f16913de607c8f7788860daa7bac10d0c013dce7b98a73076e296a7b9c3af075a295a7b8c1d703253dbe1db804b04f13db60e881ee9ed7338403d8f6989ce1a927b3c301060a08327b2c2570d913d8e5568abf19a22c227b0c2b519c21baa7afcce10dd13d76050857b1eb71bcc4cc82b69eb315fc2bd84d08ddb011c02186148267076c09943f58cf616e427285eb143215742a880790dda0fd415b809d0d013a760198e9c9eaf00544f48b0c9eab260c4be882118123d547ab8cd114e6296c7a98aa09eaf29d45598f5314b93d565378a8715a63d4e2cb804b0a413d4633d85830d0202740ed87550d7218527a7c5830eaa3d3604e86829e9700cc018836c8cff0ce43c8467b8cfe027c33d4f498d02142c7a3c1db0c293d1604d80970d053d0e3b587750dd13d062de87909e7f)) (q (ReplayFast.packedGroup 6 0xd044b25055a0aa422c83a83b3210d423e2e0908d04b21864336905ea11b0964283905ea11741d41949055211e421c3cc896f12da25dc4208c091b1240741ab80e12116423484bcc41212b116c22c907da0fa4242849c0a7015609e2848c1e70d110bc614f86ea85d30ba41788270a11f00ac1098217210e1e644b7896d12ee21046048d89203a422c8468c4108b6116483d90858f3225bc60c9084a11b266c4f08baaa117268c0528baaa11312f4492508793aa29345d55085916a210c41984d91026420e2d580db1b6d13662d484d90b9d42062e7907f89a61a9283ec86f116a41ee65e8684a0f324cc5db5077945a28846f58a3ca0eb1c1c3e587c9088e10144128033006a1a92839c3e10792296a838c9c517d226a2837c1bf0d11406e30f901aa0db3f247cd8688a0d72edc4de50698ec21d7c1868f7aa0cf0aac37550658b4a17f282ac9ad144a2eaa80ec329083e038c1aa4bed800e2fb480e90551615418e0e884aea0bf006c00b8044a0bb0d540ce83f8a0b71bfc36f5055a0aa2c1a81ac6a30d3e080481a505595be2a141d9879912da30243ec845908b61f544b78841201225dc6c4897519fa394c463862b149e285c194905d20aa0d4c1aa821320be418482d8b26a0c30fa444d82a507f602ec0bd505f8fb2116422d8a4f142e06740d083fb0d160a9465e889b164d41563ec845908b6106c20f9054a0bb1c7c2dd8a5113b2083c1ab80d5131a1bcc37585330e161a7403d86590be141563ec84510faa415482dc8110e4e2bf458190598dfe40b282ac9d7149e285c59388b5168e21bc82a86a50dea1bfc3448b0303c21654257830b0ecd415e38586a4a0ab134c3448ad103ce414e2c890518096148a816c6cb0d4140ae5dd8da097db001c80e8b0b15be2a148168bed1b4f1f546d386d70d9a402e581872115f92fb656f8329132236fc6dd902b15d6402c3c38bed17722abc22b83811fa604345364bed8dae1b345818ad117da2bf2815c61b18aa1eb4366902aa05b0e941d88aaf1fba29b2811cd890d1140767de89c114722eaa7dec65707eb1c1c3e4400787ea001c54e8a9b20462a3c54985a71f7a407280ad01f20293ef64c88995122236242e784d3203e1a7c3888fbca03f1b5c7deca8d176e2a5a02dc6910d262caa003c3f500b6001c5438b0b15c22bdc2d38fbd16120ecc3cc896f183221042e7901f1b42106c1f8501f89a6083c808c7070d493ef65708a8714a6286c4ed8be914de0ec47de5003898a18627dec5a70652307c5a18213042e243460c88dd108e24cc317862d0d0a05cc0bb84c30a822cf2003c3f500b63ef40039002a0130ecc043c3292059001e7de83b320121e644b7896d12ee30246c487d5000e404457a40078fb2116422d8fc9124230642d390451f2a18b42e785d10d12001c043854301c6240a804cfbd07662b7c80f8798a007400c56f8af5160e40243ec8cd1208a2abc5368ca9879232a2804c5a7132224445a18a6d0c3e4022801d0032039413e2c88522a09b1c84598504b897a1372824c14d10ca252a6a8c213042e3542823c6150c2614142808681013a097a822c5a706520ec40708b43121a245c46e88b30c5e0fb41aa50218762307e0708c1f1685400e4c7892107ce408456e8af30b4e18b429290030e0e1f2c3e486f103720b3c1808665056e156410186a4a04326546c4902120261b5c821caf120832edc564503f8d9a1a8a81ec5a90b5620325f4c61f17d140864ca8d891322244481085a71686402430f868514be165c80986d714d140263d487ad17de0f8452d86cd2012299a810d0130dae3eda7deca851f7a40845414fbd94fa29e42d3903d1f7a243281ed03f0f5a0f8481e503f8c3e40f62e880e114ad40ee2da881289ff12dc27f50338c362fba7faca4314162d227ecc5b90c3a3f2e09186129e9316cc4924db183ce1a3a3e8c239046a2caa1fac3f513ba29548148b0a899f161c3c043f5899e016c3e88a9b142e293c5428b07076636c457e9009155e1e5c4ba896d12ee2ef46048d890fb21f54408845108b6116438f8721116a2c0c37f89d7149e16e41f38ad11f9629b430e83c7024618541cd8613067e0fd42bf8f489f971a142c385910f020c2c3448fcb1edd36c66d88c0714a233443ea8aaf0e3e1b043618ad109d6141c282823104b6096468989690f2a0d0400b89751d3e2ef467e8a6d0096148413b859706161e0c5814db18d9635f658189c99b9a2b423e8c7d1136228a481447d18fa236c44e44d058b221a124e4c6a90faa272438f8d7d0b72341474787169fab07842574fcb83ca3f527d4c20f0d411f466d887d10fb21f547f2871f1f521b0436184eb0a0e344c8198fd91fea3f2c2cb82590f2a25d467e85192073134c81bc6a30d3e40d616d822ea0671c443bd4d139a2616727d4c9cd148a1c5c4e447d19a0a1f446d8c99119461e547f247d18b723a3c19487d91fca3f2c3ca896f108240cc2f58fa909ce1a5c6d88c2d0fa140ce3ce90289f533ea42f65031878e40be091839aa05b107410b83529a0b1c1c68287c90f3a3a9c2f180330d49133e02d861b0f521eb436684cf15362a14585902b95fa40241e48aaea0531c1c6828ea70f91133e30d85b91d1e133c5148fae9f7f16d42d981751655133e30d85b91d1e133c52a90290c361ea42dc85eb0d2e1f22267c3290c36) (ReplayFast.packedGroup 6 0x34145a390cd027a0d6415f8d5b219504f609e81470c021a3427a85970e5d4326278858b21921f544c88821111e050e29081430c01433e4f58a23065210848678839011e21b445090d121a703744568eaaa1a30ca42108df5130625f44568beb1b420d5406b817b07f607d60fa82bb0549433e278858b21921f544c888ad1042223c1aa852102761802866c6f921971b5c54050c98e4e1cac54086d114fd3b0e30e8ec2a18f15b4089c6010bf202fc08950c5867e0d0450250bd98f237d2013c117000e009c85e90c508ae0ec41d190c71fa6296a863d0b108b2116c22887b307ce2fbc3108a1f2175431601383b1074628dc858845908b611443d983e72175430e05c85b10bf943065a3907b164d42fe36b8bb8a17b001c1f38117004e0ecc1d88a4b14260e8c22c845b08a21ecc85dcdf512fa261c6048d891dd942e60f3858b0d193b0e091839b18b20e7c19f83410bd613140224027a15a115c22880270152029c0558a3714560f247e98a1f1f9224d442f8245029e3b0c13b402788ae114431590af10be091401390ab007600e401e89f3029e0f240f084b1061609da855c421065222b41aa80dd1b42084c0438df512fa261c5f58c091b1242aa85bc2130549009e456842106520d543158df5130e36248588dab004d42a630d862114c5009e6fa89871b1225f46048beb08b2116c83d8421115a3684109832906aa021c85440018052009c000814ca16b04fc13c50b38a9a1672858c9ff1fa6279a857c9831be942b66fa8983194642b43cc8a4aa15b37d44c188ad130e36244be8c0917d6328c210832906aa36ac3cc84211b42084c1948355010e18ac50990ab88b2116c194842120f642a68308b26a14f148c519486b88b2116c4354eaf807e00ec7578a12a1433684043909f84262cf2435c79912de21040438b4710d541be27285eaa0370ca40438355103a02ec436817a90d7264449a887103fa2c9a232cbbb201107f665e8db0822f18ac19480070842045c4ed8a1b14a62a1c6fa898312fa261c488888f17d6362480383a507660ec45848a6f17d22bb42d28d791ad622ac43c84bd01c611941fc83f703fa204c435906f02f511962328ea583861a22232cd6b01c622ac2d2832908ca0bb41fd817b10d6219c42b886f0226079c2ff8fad0d1d119623288d910ee023c0f38ea4a00f37d44c18ca3115a24445298a1b13b60ca421087991b42407404383551612084c06d80e114de2fa457685a51af221e425e880d1066136c5694117800e045c7fdcdf5182b30f44be4b5d84262182455c5ab16b9045e0038117200d145e2b685f882933054408411788b2115c22d862b084237d44c1897d130e244442f88ad111e2fac6048d8911563fec4f589ab14461e4c194907b116a2c9c42188c107d2215c1dd80e116860d642eb8d6b0b56218408b81f507f605ec0f28a770d1e145c0a44ffb88ae26ac194835501c23fec52b48aba1420ec41d18df5130e36244c28e531306244422b845118b6406c52d8bb90dae1b3452f8a6914ce165c39088aaa03725f44c38d891306223c488845706523fee7fd85a50bfa1a142fc884700763eb27fdcffb2036427a850cdf5130e36244be8c091306223c456891108b2116c194842117e2368480e808706aa084c06d80e121413fee5f48ffaa14342842d285fd1f9200ec2e950a1a1422fa45018a3b0ba5428650f89e70ba5427e5dc8be91549401e8038a83210b39746fa5055854a0fea803c45908b611443d983e71bea25f44c38c091b122fb41d183b30762284c5258eed8d121f5434281e10ace12b425888b505aa21bc227819903cd2fb66fa89871b1225f46048983194622b4488845908b60ca42108da1203a021c5f883550426036c3cc8a131496174e83d90a2800f001c2e98bec9cab3dec3424da7952e1c8454a4c4f8f9a1f2c38e882497db2fb454d44d9916a2c9c26c88611b6d136606f80d9106613644074bed945226c45d545d397da41545428b0b200e29b48428b0701c20ec419485d31b4e0d52430c5a90b56203a2e9c0e10762106c20f909f10c2395455785d315d6169477687d88ba73ffc10789d7149e285c2e68ad1189e42843eb89911222174c852c4d30d45428638f90a115fa1c843f88b02a1433f3c2828b96989f354461e84db189d3ffe36b86cd16062bf4390823b1ffe1f5a72ac3c917721b5c3668ad116062bf42cb87210fae26444c9885f1ca62c4c850876490c3114422b8aaf07922ee425584ad0dae1b3418581e115a22c0c57e8b130b2e1c8472a8860a13f0ec4070832906ae22c465988a9181222bc5de841b213e1f62851c8b51086204c26c8832a143078418584b2a13f114422b8aaf079212ac256830b03c209c4761814aa10b03841d889d7149e285c19483e71a6e25bc4b68977108230246c4901d010e0d541ab841b04263104446845108b6116438f90850d12204439381e115fa2c0c257831f06361bfc36586eb212f1b0c843c207056d3e9e22d8fa6a00f2a1484383b3160e0e945578be917722bac2d290069b4f22a46048da6a10f421c58389d7142e0ca45f48aeb212e42767d587d8a12f2fa457585a508ae2abc8038bb8a10f293c3cc896f1082285c09b901d12ee36244b68c09212d41565f6800720aa421a84dc7070d4142662d28aeca11724546b5508794aa27745d55075867e))) (q (q (ReplayFast.packedGroup 6 0x26bc3dc87b5084610943ec845b08b2372c2e945278476241a1dcc4230f7108ce53882330a4e2a641dc83ab1512214480d899490a3149c54c8a7104660ee442889871b120eac80a48518a4e2a646d887d88773149c54c8233144e26bc52c83b9151221444c8898f132a24444478c791b121ee43da8423084a2fa454885a51af217f4344854b02223e6a428c2330a4e0ee46688a8887732a6451389af06e63bb43ec898f18f21ee43da8423084a0ee44288b4711853bb63d983e708a2116c22c8db112fa261c6048d891dd9149e1198a71076e337c72e845908b6289c4f789af0f721ed421184251a0224d44c885d28467149c54c901f182a08ca819cbb90dae1b346d3423394e2149c54c901f144e27bc4d787b90f6a108c21290330fb226444ca89111b7e362434486850a9220cc8038a89065e0e047c38139046640f42e850479452005c00d801912c140ce52c87b9084a108c3da901f144e26bc5f48a910b4a1f644c889951222223c6c48d790bfa1a242a5881d10ea07040f3501f88ae2a246d8898720373624803d01f17713bb61e48a2713de3bb26d8c45715120f2422c845b08a2289c4f789af07ce1ee43da841b0846109437a84ad095607844288b47164e1a244988c090faa204438f8727152a2a5c36886eb063e0c6c84b48518dee42fc54b45278f3225bc4b6897718f230246c487b90f6a41ec21184250a4e1f622e9d07b116a430443785491b61149e51389ef135e116c22c8b27168e130e2a48684804f001c01385d3150e130c570901b150e10846fa897d17d60ca48198af707f205cc0bb84c3130e362446e8983194636fc4568da1010e0d5410987991612149c8038ab11fc20e02293ca531436276c53780e517d2212c4288aed101a20742d685270c5940ce54384c315c2406c54384c315c237d44c38d891306328c44788ad15ee0ca4043879916123f4c53790d3200e2ac4229845514a6286c4ed86851ef62c1436b8c550f762bb2803cbb90dae2fb65698903976e2c12261cdf5130e36244be88dd1306244457b8329200e169c1d888790c5a18bc0b9817509861a142b189028ba7009c1f380070f66174c1d18bed144627ac53e8ffb1bea114422d845708b2260c4be898714e624444478c091b1240cc53c904715063f7452b87ad0c361a2453d81411f1d411e4f58a2307460ed477650338746169c5a18eec97db001c7fd85d307620e8c013800717da173481990b11bea261c6c4897d1812116422d84510f660f9c7e48eeca067174c1d183b30762001c22c845b08a20f9c3d98a13149642ea5f8c5b902460e7c1cd833f0682411c5024bed88b2116c22883e70f6637d44c1897d130e23746048d8917da1f545f88a3713fe3bb25f8c91108b60ca42d388790c5a18bc2b584c302e6240e2e786890d0a151c4814bed940e28fc77645d3804e0ca400384210ba6288c4d589eb14fa3fec6fa845b08ae11644c1897d130e29cc456888f194623746048d891b420d543ea879915060f245f68a791fba1eb452b861b0d1229ec09c8f8e97db169c06d88790c5a07dc08b45d3804e001c7fd90530ba62fb422c845708b60ca42108bf11b42021c1aa821320ba37d44c1897d130e223c46e8c091b1242ac86980d71f921a248648139007e27cc3009033140542ae6fa89871b1225f460485cd21623e5e7e4907b0d1222d40d08f96a0bb115c5038a3f154e42bc7ee90ab14c92fb622c845708b6114419484210f660f9c5f68df5130625f44c388ad194623746048d8917e23684043835504261e645098a4b20ba438686980d7219143762dc85eea19341ec3428b27168e203c2a085b30c5941765568a4b142629ac1e38eec97db380457945d39ff6115c5f685d3154637d44be8c090faa2ee436686d71fb72b643908ada8ba70ca42108df5130625f44c388ad11ba30246c48bf11b42407404383550426036c2e985a70faa18b443c856b09863f6c4efc529120a019c4ef800e9fb7150434245d381b637d44c38d8912fa30244c1891108b2116c5038a3f0ba52fb65f68e0115b9045e2b584c31655009e08b8027150e2b847ed901b874a0ecc1d88ab116123f745374fdb822e009c57085bb150e18ac003901b1fb6414e45989891be907160e280bd02f53f6e7008b0920ba294c4ed8329084236840438355042637d44c1897d1b7e20845f583f907ee3f6c82990c89fb702ec5708a6f01ca18847ed884b1562219c1c081c502f5406e08b802715c216ec543862b0652001c2108e01161237d44c1897d115a20845f58da106aa3f4c537905321a60ca44568a871b42084c0438a5313b6406c41d83fb11424342829c0d5041e2b84829899f15a6012c2c890dd21bf134c29150dd8a4213d481f8afea0a717bc269905315a5436e1738276a1b3162c2788520a1af07240e1814ea1ab162c278851aa037071c80d50d185da0a92867cbbb06a9009e00380271ff5433600c893ca19700644b350c99076432282ec32908424172864d01b11424322462c8c51365432604482a4a0bb3c744c1897d115a2fac82e5023a17a263a09ec3b31c01009e08b862b000e116c22b8459004e29e4539908515060f245dc87ad1fa6186c52b8a7b14ee433c09e8f1d03ca25568118986827b27ac51190c9011e255459389ab065210846fa8983130a25f44c388ad111e394c6048d890faa) (ReplayFast.packedGroup 6 0x211641c887521211a5685887d50ac215b465f81e710de214c08990eb0ce243ba1f6c3b30fb2116469b823312de25d44bb8841124233f46c48bf31a7a3f2434a90bb108a21ac855901b168e1a142a0862d0c620fb47df82131b4142ae3ea90ab21e3012c80a48458b7633443ec90b11a6e25dc6c48fc9076625bc4208d3d17e608cc3ea88450ce219b4877901b168e341485550ef8e3e20444028a4915f21e441a0833f0046141400d90b784b61b22422c6571a6e25dc6c4896d191225bc42083b30fb21f5419490eb108a15b465f860102720d5420d907c908b195c2dd8d3712ee36247e483b312de210469e8bf312ea33f4119813720362d1c85586270b2217ac2699050897b13042fc42f187661f641508329000e12f485b90ef05e221ac3cc85ad12de24944208921108943be66883b321de1e5c4b78977108236245f99009212f3f2484b50ef93ce27cc7ec8eaea16f0ecc3ec84590faa001c69b823312de25d44bb8841177a33f46c48bf31a7a3f2434a90ab0096405468290b69cab09541cc486b900a2bc234ac3b31a6e25bc4208d3d17e625dc6c4897519fa08cc3ec8fd11f92116422d8e54897b0ecc3ec832907ce16ec32b8e710c96320c43581371a6e08cc4b7897512ee210467e8d8917e634f425e90ed0be2153c34a8fd109a63f2422c845b1ef6414451a8c2d20f91a5685d8cd10fb242c409b8d3712ee36247e483b312de210469e8bf312ea33f411987d50d2a189a876c1a9018603ea875c80515cd1a56855804b0d2a40547f5486b876621ac847879890d70ecc8758eaf10d61e5c4b78977108236245f99009212d3abe7578a0290d70ecc3ec82f11d5e1e644b78977194621046c48bf321563e54682886a9f2b1f6422c845b06523e52875c3b30fb20ca41f385f505e21e5c4b78977108236245f99009097a18747e489e7212d43a60d485f0a1cf165c872c75f0eca0b0c18850e38096148427f8522a17720145074fd1807e00e47e889faa16f2d1c452901b062600f413b50b1900a2aaa855c80515991a5609b804b0b22148429184eb09a618642f88129035203ea26cc45704761e5c59d8f86897b16ec32b8e710bda320c06a81a9018606441aa809108362cdc3e742f188ae20141784465a16e0fea178c02715563f64573400980121a52150c329000e0bc43ec87d508b611641508a85144627ac53e8a8314f2169c4028a810e4e406c47f8d2709790a863ec845908b611941d884d90fb24114150446588ca2b7c56e83b3100a2b6c3cb896f12ee21046c4900913fe28dc4df90978fb2116422d87d50e4e20e443a832920ba3e567cb841f06a911963ec845908b61f541948465160e2bcc5098a4b100a2c04393901b1aff23fc25ec5a71f2a24d4499891110f224842e7862d097a35fa232ca4108ca423e4bb8d891f9140863ea87210fb2116c4b7896d12ee24946449020a0fb1c1c3e7505d83ce3dec34650338faa1c843ec845b115222c46448847204336242fc868d0982165c5e3500789d614825aec4eb0a4228ca178c62b000e0f9c1788cd11ec629cc5518a2b16ba1192178c62b0652001c17887d908b611645ae8a85144626ac4f58a8314f20ed469b80e1100a25bc4bb8a811082362480e83550d0a10747bd4b5d8fb2116422d83b10542136656f89bf146e27fc56e8d37046620144b7897715b621046c48d3d1ca90a861d887d908b2116c3ea832901c2401c26c8b0713a6284c4028b010e4e406c1f48b5d083a085c0439021115216ac4308beb05420fec030817a96bb284c4e983b101c204dc7be8b5d1269407e109835689b30ec407090071a6e13644bb8d8920f534f6194841f1a79401e05680a9014e1a3c0a8885f12692d7648888ad16862d741ab45d384d61ada26cc0e107620ca469b823312de25dc60c884119662fcc1ab821309b200ec01c814c85e30dcc00383e70ba62a145118a25135a27ac53c8a570fb21f54228845b08b21c7c1e3880515021c9c39088b514fe21bc66382f114f6244444785a511563e9c2fe4eed96fa1ada2e9c0070fb21f5422d84590e3e174c56f8a39138228dc4ff8add0766201456d87270f2e22d4651886f05e1174e7768a4b0ba63f22776c7d50e3e1f6422c845b08a20dcc1f38465160e27545268a1314d60f1c4028b010e4e1c8445a8afb10de0bc4488888f11563e9c663906515d1331e2e0812307360e7c759834104b62814847850518850bc619488c9126a1a240f38199083e066c59b82f107f511963ec845908b60ecc1198465148225bc4bb88411b122fcc83e86890d0a285c0f3880510e2283c2ca8b468ba7331c520446587661e645c1901c84670ecc232402794da20145344007804e001c54e8233151e29c42e98eed1322263c4ca8dbf1b12401a15ec4230f6e0af41fb4fed8e523fb280dc45b08b22c9a803cc790f72106c80d901f15221a240f09033200e2a2419783ab16dd40ce2288457095a0f24544501f8c3631543d683a307922a2422b8f8704761b3454a501b9fa62962776c027153a3bb42e95015997a15b42904eed99a21f548198a888ba7009c2e98db19322328c3ca8a988ba7009c54c8007153a289c4f789af14e2174c1db879912de25dc6518c79120f362475588c38fb2116422d87b90f6a1a1483d84230a922d222e9ca991cba174a428c1030c25174e54c8a2713de)) (q (ReplayFast.packedGroup 6 0x223c4f28ba906aa2be4107821301ae3f3c35184eb09a617e486a85af1ef935fe3ec8451161b42bc032c9e50d9a2be2004c027000e00244018a848013009c003806510062b7c4038b0300122bd485588071606293c50b8b0c8013201c58190ab001127660819064898316942fc42338b2e1c843af4009900e2c0c52889d713b2293c50b832907ce1f6466887d508a2116c22c8aaf1ec61c9c3908b2715fa2b441198a6d198e2bac2d28bb7126a223c43c90650bf23e9c2608008961b0ca43ec87d508b6116482287271afe2c9a429c1230c3e05b21a8c1230c3e377a119c5970faa1c9c80d8e2f115a208484b84db20a10196586905515ea2764013800707ce201c581909114da18841f08065132226544478d8900a62b442cb823315d6214c3d78aaf08ae0e947ff42338b5a17f4346810306a101960138b0d20aa001c57a909114da0f844038b0313ae27645278a170b9a0f9c66887d9155e11444358aeb0b5a2b440328233176e42b646e8930a123201c581909121571a545685091900e2c0c4eb8a4f142e17343ec87d508b6116438f87270e42207c80d8afd11ca2b4402585972122425c4578cfd1e3d425e1d88d3d010e2d1a848c04b1a0a24d4410905d8a4240ce2758fce961b009c0038b0d20aa1f644ca8d89206541560138803000d2c360038027161a26546c488032067201c810cf9916053efe2cb8ad09f332edc5684b0d88ae0f9c5864f959d0a43b46414b0d8b761f5438f8b0d0caa101432c865713b22abc03d879113320d0419f853b12d12c363ea871f0b76200c557879106820cfc5868968897b12f43254f638792200c5574eaf8dfe1a7a013c02720463d8c54180271d5e0ec42108df5130625f44c388ad17d636243ec845908b6292c50983291f2e41ec3448359203622d41098217113621bc0f3819b20a93abe5258a1313a62a0c21083291d5e2bcc7fd8df508b611644c1897d130e22b446e8c091b122ea41aa8087042643847cb4f7d901e406a7b1d085004d3abe8568ffa98c316942fc84f5159d2fce3528bc7931a1bc2520c5c913f30d043c8492d8b2e414243ac6cb0e221a82429c61d078e048c435849902d90e2e6c4838a909b1a2434281c103ce16547cc47c38b2a1d9234ac99509ff36245db4027804e264465184ff150a290458344ff800e009c6668805132a36241f6cb0107172edc56742a188ae2dba119c1730c5d05de29084ff20a1009e15085cd000e0f9c3ec87d508a21c7c0138a83160e274c4ea8a4d1426292c7b1880516021c8457d823314d60f1c1c58af310d62ba42d6869500cb1f6422d84590faa1c9c41c887503ce16b480d88ff109a334419483ed2066019420e821706b203940058177218614a448d89210c691a561948199083e05cc59b862f0dd624b414f88cd07f50fb62d6845b08b220e443a905d126a24cc44789210c5e17f40bb8fa6871716ec32b8cc707161e441a0833f0d2a27f2119c3e71ec61f5400387d9100a2c043908afb13aa2a0c38f845104660e2c57983ed0b721e441a0833f0f8627f21f6c3b11602292c1948ae90b5a214c1f68217061e021c45788a920662ef464490b50bf9214e19481e5206634f21f6cae90b5a04dc3ec8a1314961f54580872720361c844e9845908b63dec5a38f7d126a24cc410888f10f224842fc862d09822f1c2a19050871716ec32b87910c960d0419f853b13f908ce40282330cf616e43c88341067e0e2c4fe42338b761e441a0833f1eae27f2013ccd10542001c0138a8510122abc1198a6d078e214c7ec83ed15d5214e5368cd1155e2a144ec87d908a20f9c5f98a6d19a22abc52889d90faa1c7c3ec84510b760fb45758ec30cb218e47af43ed8766293c50b87d908b2116c3ea8cd10f3225bc4b68977108232246c48f950d12079c4378853218e22d2119c027150a001c40483b31a6e25bc4208d3d12ee362411989d7149e285c3ec83ed15fa204480d8b471a0a2b421f6cd3712ea33f43ea871f0dfe1b2c34f86c115a2134c27582f18096147a013c7d50e3e1f6422c845b08a233441508329000e0f9c0138a2313d629cc4028a810e4e1c8441c8a7f10ea0bc452b83c713f23f641f68a7b14fa1e542d687d908b625bc810892103ce066c31749f9935a27e45f9c86b0cf527e64d68a250b76195c663879106820cfc49e86959eba14ec34184bd83ae1942178c0070fb2201454087d50e4229fc6688a7314461c7c228832907ce34dc4b7896d19120bc41f68a7d13f2168c2dc892514f612f434a49f98faa1c8453f8cd114e6288c38f879106820cfc49e84b50d2a29ec3e1c5050c320e4c364469592ee36244b68c890fb21f54393872108b616b463085f887db16ec32b864b19061e4429d80cf067e24f2178c80505e219ec2dc879106820cfc49e838b9eba141434086c9013a07441c58a0909521f0c4fc42f18b76195c3c88341067e2c3449e402785421f642288cd1000e0f9c1d982f107da009c3cb896f12ee21046c48bf320121a5433d9097197f266c4f389f3078e21ae30e8bf08d2b0ecc3cb896f108240245f989771b121f642288cd10b76195c738909713ce27cc75783c71d85009e00382a105e20fb43ec845119a20f9c01390b10d2a19ec2dc861d1d1e0f1c5f846958b761f6485d83b308b2116c6688a4112de25b44bb8841191236247ca8fc90d2a) (q (ReplayFast.packedGroup 6 0x6e46464b9d9ef22e7288bc0190036010a88ac031006a17ca889c6150afe33d26b3c4e71acd429e05680a7214d44462d3862ea21f030407d510d863e1e025c1c0e11a6e2e0c1aa4e358e4e13c471a510b83ee0862884c5a51b05441e070814ca20b346c3c851038d2221e2880c2d50645226e41d889aa1ff25f446e862c93131e5c2d29026919b23344c450fd980e334287dcc250f1943e62d28a78a1ef132c2bc8508a1eb223c78850f39ca61d7a032c0ad00c943be22c90eb8e521f5a870c033006a404286ac03f007617fa027c82d009d434e20d84ac920f0c2c2544177800e241c4038176a19342d4863d0331066417637b87b4a06710943dc4e55867e39520bbcb23152e2a7454681770d2a1f62663cd8910d72edc546417796462a7454b8a8d02ee405a429c4df11c620da0bbcb23153a115c544845908b611445388fff120e2a5c54680530b2e289c4f78a2913620f9c3908727152a207c47790331522214c52c804b20ba05dc4c148538792187c0918cc710a60e6c0b5886b03da0d04080505da16a11644f78a2708b61c9c45a89af20ba208485d5033a066431627f8986a067116422d89ef144e1c9c4218857116a1c8454a871f08ae26bc85a90bb1042223c82e9033022541763908a950e3e165c025905ca17724d47558d05106542d621190b18df21eda855c88f1222419409c8d6aa12b1a14848cded0f69241e7ff8b23120e2a726d8cdb10fb1241e54c8a2713de26bc3ca896f12da25dc6518c791812241a83fc27704ea0afc189472f92ae1cba7ffcb23000e2a6c4018ffe82ef20840bb4fff96463ffc54d5073817236da830c23b1f0d415634982350d65413e54b904b9b9a2a327ffca99000e2a344028dcd152d2c8e00380091ffe2c8a822d0750f21406e6f6868e9fff3ffc543501592aa37d27ffc13d1612201c5828c6915a52c8e00480071616200c5914f7b89ea146270ace151ef53e9e2ca854b0ebd3df6107907e9ef71a94350876b164213a27b1c5a70b9d2c8e0048b0b000e201459144ed89da2c32697cb0900c301845824b2380122c245918b049a4302e408a4cbf8c3a17b2591c00900c1018e2dd86570bd901866e68ad2804f1bdc3af400980c2009c003880700122a046fa89871b122edc53b40618012009c003806100c63fea2eac4e90d4911961d88d2080c7201c031426d96460d52031ccbf1a5e37d44c38d891eaa37d44c38d891f9225f460487d5065210844c188ad08ca20844888fb7212a018c071835904da084c7b185d520f6406a2eac91111c2218443c904b0ba93d8e80a85d110c2406a697cdf5130e36244be8c09130634bc7aaca0f176e27ea697c421065222b41aa845908b63e5a65fc45908b6108419483b121a637d44c1897d130e22b45f588dd181236242328ba906aa021c3ea821301c2035c51b89ff15b61c9c80d90c920c12fc639584f31a5e2042586c5af0bf1135618786f90ec11196014802b06b10196055876480c300248118007004e002423284d507ce1f64668845100c200fc01d8a07197e280c6fa85ad1306223c301406180ca1f5439387d908b2116c013800908ca001c26a84211bea260c4be8987115a2fac6c48fc900c1019600380270012119426a880707ce2744534862107c23fec6fa845108ae260c5558bf10f5e2b9c0328acc89ab201c26a90230fb22c344fd8c69976e37b46fa4b0d88b2116c19483b121a642bc42f88ad0002021c46589ed9bea37b434244d586520ec48698421141e273c5238af11ff637d422d8459130625f44c388ad11ba30246c483551752021c06b8213219111960138007001213548118464919702b47bd489b929a1bea232c80707ce1f6466887d508a241cc232803f1336278401d803913ce283c4f987211416331c4fd8a030b2e14843008845991223c2232ccd120e61f6422887d50b76201c1f388cb0e4e1c844f690a920ee3a3c6fa898312fa261c4568beb1b12119450f8a2b1486331c51d446588b2116c2108061a036226c422868900c20ca40d0819b08ca0d624f6ccd120e6201c46587d90faa1c9c39089ed111e1c7c22c845b161a18843d08a1f14ce20e442c86c109d6044a586c7af161a1b345214b0d88b2116c22883e71072216408984eb0f5e2c343668aa8961b16ec74789a5218a1e424f6c7d50e4e1f6422c845b084224d44c18f1d0f6e1d644f2cfc91c5a1a32465c7d50e3e1f642288cd10b7627445558a6911962b9c7ec89e91d85232e53486210f5e1f642288b0d1599135600490230c56009c0038807001233443ea89e509aa283c4f98a030e420f2430d8c67141513560138009000e201c31589e50faa1c7c66881370b7610841f384d50e42232c55486cd1f9e1e4427589ed0dea3d543db48cb8faa1354390872707621f641e490af10be22b400088cb148631a451d44d58faa1f6419483b10842273c5238acd009642bc456882117520d5480a821301ae406c407909709aa413a4f2c7d519a21f644f28aab136628ac4f9872720a6232a4f2c3c913ca00fc01d8a0f1bbf180448f8d7f99fa3f424f2c3b10fb21f5438f89e50e4e1c84857885f115a208400088cb015a029c521905d1465232e1d88ba90426021c210832906aa116422d90d320363dec8309025119527961d883290fb21f5438f84510842273c5238acd009635fc85788ad1042) (ReplayFast.packedGroup 6 0x4676236919b886a104245cc071006200cc45c4f4b80e20e8c1d48f4aa33301c41d183a51e973d2c4d8519787aa0db28cac42f0821459617d832280e345944bb8d89002a004c0088070a327116c3ec4b83876a2e0a8c8c597231f3c143b2518d8a8e35e28bac1a51ad501c603891750045462e20182b6a31305944d45187862e0c228c2c42118f5460e127846f073d46063ca896f183235aa8bfce5d0f6d40968128976a0d741ac4bb517d92ee36248bacbb712c501c600a8013002201c44b3879512de31e48ba517b88ba3c6c3eb517985661baa8bbc6f51c0545d601a80150026004401986a50dea1c443da8968a2e700d4019916fa2de1e628b8c79522df25bc63c8f12a2cb0054009801100e21e544b3515583ba075c20a51519872341a835cd8920d52806410852280e30044009801522aa25a40389151140145864d1899b004a0d5c80e8d50a2bb0f8c3d65155802a004c008915512c53b163908ec4a2ab005400980111d3a1b5c01186cd127e00cc039807122a2175437a859722ba1d7c8aa87210ffa27728aec01500e2454401980730baa1bd44155155802a00cc039807122a2175437a875f0e3e1c844ee87e9229f1fac33c867708ea028a8a4c61f228f0f843d74ec98d8235d6363874b04b931162d280e11aea361a038c015002600448b28969188a308c0088013002a45944b480711d913ce64b184f18b4a36a2038cc4500e227744e28011002600548b2896909e2195c310892f137a16b479c9147127e34b448d888f124224d44c8862d0a4a2edc3ea89d10e3e1c0437451478d9a005400980110f561b04400871f202e008a79cc011002a004c8b28969188a01bc284850d013e02842bc858103de3ce419e8f5a9e73200c64291550f5612cc3688a08988b0044009801522ca25a43c78c451d930054500c07300661c1c2ea4071938a0044009801500e20cdc19e8961136a280476489c116d60f844d44ec994021e3c622d1471d1d28064e28071067a26d42788011002600548b2896914020cdc4b087f50f5a311449f8ec90c4226f44a984f51e1208ec61989ac9d9301bc03986650ce619d431d80a308fe1fac21a8301082931160088013002a45944b487f50f5a1eac4e284f1140201c419e8f3b136a0cdc4b08325006200bc36886d5004626f449e8597188a2704312916102ca24d47644c45874a1fd400a80130022195c310892f12a616b40868d87124622fc1c0835d88a23652038c011002600548b289690fea01c43f587470022004c00a916512d21fd403887eb0e3e27142788a01064a1e3c0378073127e0d7433a81db125e19942d68e8f0c4226f44a98d2d124622fc62289b51e72453c08683a307b20e0c11d893c988b26f4696891f16fa13d48a38c45073d451e3d38e9c86bb0054008801322ca25a450087f500e21fac2c1915c80e327140088013002a45944b48a010fea0c94038845103ba45bc051867d090626d479c835d2292451c4a983a3229945be3f3916d80263d728b5c74d014528063fa87ed08da11cc79c835d140139fe2368e7ea2cb2714278806f00e61ecc3c7866b1d1e005400880130c42254c8b289bca2d342445db410b8d6a042c3e8516788ea1faa8b2c035002a004c00880330d461b3436d86d7127e24f401184f50096458e2cb915b9cd6148278bc937176d13c600a80130022456c4b484f1066a0cf44b089b9217e008c63489bc89e326d43c78e7113820044009801522b625a44e2899b006a00cc27887fd100e27740118f171e273c4c3da4f178b4a260c4be89871222223c6048d891ad6361c75487d50e523e5a278c9c50f1e39c44e08011002600548ad89691e2e106c27889b107aa1eac4de87b9130645862d280150026004444786cd1a5a24fa8afc84712f913c63c78e7113820044009801522b625a478b841b136a27141a4834707fe13c44ee915f07c22dac4a944f18f722dac4c189a9111e2764278515f936a1e3c73889c1138a00c401780110fda1fac79d858316d626a40b281eb22bb1d3c0514f17936a2714018802f002a004c0088a0112c20d1c78b89dd08da1fb43f58f3b0b062dac4d483e102ca12ac0f582fb014528061ea8a009e2f27144da801300220d241a38b6b13520f842788135039a11ac2564b6b8b4a2daa278c5a51346266c018802f004a0f840b281e1137a1a2449a8933126224444478c791812173c2fc87b90f6a3c743ec8ea909b613c41648f16a2b7200c1fa51598e923d6a8abc57b0ca10d7679c835d229d45560098011088a10d41a351538e9e1faa8a8c78f0c363a3a8a7cf39088a28028a6c015002600440868381117a21ec6c390650b5a25cc7de892ea2971d1c4e6514987b611148a3ca010f9a101441251458e161c2403d514384761a441c1810f1025450607b836aa27f106c1b7513d8bfe398e73186b4908b13d40258d47108a148289dc4f709f22caa89cc44b089a01ea65dc7cb0f921a840dc8cbaa26f169c5a1513588260b3c20c513386fe072477051318ebe30043cb512f84561a82896c47d082144ae115870b0e120da41b681b500f544a61e18398a24f2ce4423838106fe1a440828109165930762108355183a1742892c3d317b9448e33b87510fe544863fe8be8a23f074c096511d87020bbc1c1511b84a60f3414c511981ae0cb41aa50bf900e42fa646c5ed0bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fb2019c3c7002b048c40a40138dfe1a9a008c30304bd001e0098011002a00cc4ea9197000e01c4039906b1d3a1b6c366817712760f24233839904be028418282fd0f221bcc20c86490a7941ae838803320d62752858c30504bd41ae74e86cd2162001c03880110f2241ac1cc83a1079e1e8c3f6860d1e7d41ae00a801300e6097c050830505fa1fcc83586f2a163001c1e6909f8ffa30ca838c473000d41ae321853ca07f0adc3794f71878e07ba77fc7ff1ee100d63fc8efe806700d400a8013002200cc3ca896f18f243843528db512d13e5e2dc87909ee311cc3f54f4b8d961a8a738c3330b5624926a6c10d20c9277621d836e93a3169c2e849cd8b2e1d924e2c1351e7607643f649bd8c3a43724dac2fd0dd5268e159847f0831245610b909e8bb3363469640a38daa1eba012c0e1122a34c2003c0070022004c00a802512d2268c4ea8031886a0baa012c0130022005400389a313aa26d405189dd00e21ecc01289730062186c31089c512a604342ec8e710b4616ec2fe892f1236223c63c892113221ee420d87de8bb31ecc01885d9233d01be7a58bb6806301bc01a803100e617bc88a85bb0cd1266e0a68d4d070500be11d84f51e1100960098011002a00cc00389a313aa3cd44b0802512a603844b18071005e24d448885d10b97168c3c8402f8b9a00540198bb713a21b5c5cb40258026004400a8033000e268c4ea8f3512c2028c4ee89b5064e266c0128137005e187c4de89c50b4a3eac75487d908ba172c48689311f2e17422e5c03500663224696903f139900be4d189d507c226d40098011002a00cc0038f3512c20c9c018802f02d605bc2e5810303c2201c01187af1e1e1b344de893d127e165c1d2823b0d1e3d2e1c18b39126126c613687b69347001c03880310066268c4d8842f06dd3a3e12e86c89b6b1bd43da4d15900a1f2a4e0c427216126e622f8109070126b66c685fe9347268c4da83a922e5268e4da8007002a004c0088969086a268c4e889a9900a36d24d1c3a920d61e5a468c657117316ec2f847df8fb218bc228864582e2104a245c8051a29001e4da80a31372122c0038015002600444b389690026004400a88b912c20ea487e89dc83ef25b408bcc0919a1001e0088013002a122c4b489b9014627744da88031172258400388d1074e19144bc811712e6186c2dc8e8e822f0e9c22b832f1346266c01285a71686307c4868c091672237442387df070218b40fb8f1b0212041408b48d18022004c00a848b12d2001c315880300de01cc4d485cb0c4219941fa4007936a00440098015091625a445c89611006001c1d291a6800f00440098015091625a440189b5014624bc7de89c1117225844dc800701c226a41f087ab11431b6c0bb46459372115c197914c8b9700c4017801107c22fa40fac16f02d607ac09a4007900627740fa89a920e2169400388b718321742003c9dd07c2200c45c8457065e00bc019838106fe040c11891a305d61274149800685d7200c1f841f59006004c0088015117225844978457065e01c432281f51686172c48641f5865e0d5420e8357203a26f40fa88b71832175c26d9161234d07d62d585a9065e268c4cd802507020dfc0f9903d102e206c419886d1142136c0e285d7121a2fac1fe82eb03e919160098011002a24bc22b832f00e222a42e5cb39070204346b089788917028c4ee89b9136a115c00a80130022122c7fd8960891701c4018801500260044019919706da0dbc4b383a31c2d028e468914b091611b423a847722da028a248c3a91c01122e0088013002a122c4b4914b11a226d4038806f0922259c7a585cb22de25843cb896f18f237d449d86451ee236442094645a29600440098015091625a44da88d10922259c7a585cb22de25843cb896f18f237d449d919f0b4625b46448071006200bc3378645138a3cec2098d870942126c8c445cb91a21faa24ac8bf070512463fe87ea891723443fc87eb22960044468914f1e7626d42458f4b13aa004c00a88b912c20e9c4d491a30ff246644d68c85074600bc019847504ca1254149448b936a23448a5914f138a004479d87f9002a004c45c8961064e467c2d187eb08a211d423b80a30ce6172c2458953021a38cc6c3448b806200bc24587cd0bb205ac2488166891700c4017848b091205928a7c7f9229d452e468914b136930762d38c1ca2971fa40098011002a452c4b087fd12ce3d2c3cb896f18f245ac3f951a1822217f28b5c015002600443fc896908da37d44dc514b80e200c4019836d06de45bc24487ee91a326d48b591a1229626c400a8013002246944b388d1138a01c40188015002600440198f4b06da0f4c4a987991b1a361a468c9b108ee19e48b787ec88572074468842aa2df01c4018803306da126c1b7514b936a0054009801122d646848d2896708ee00d401983a9229625e433c87ed0ff245bc4b451ab8a1618628a5c9b522d646848a551a98cea192a8a5d1a50e3e452c00a80130022259c1d4879b12da32244ba8b7d1e2226f28d2c477002a004c00887fd0fda19e40ed81d1138a468c4a98d87124622fc08687fd002a004c008919712c20c9c1d38383234a469e62389aca34b08ec8a551a3806200bc1f08164983b038460e519780e200c40199196a343168c8cfc0710f2145ae3a7916a991f08ec1d68c8f0f2d) (ReplayFast.packedGroup 6 0x1ac034922909654ad61258398a5671e546c68f8ea5631cdc3ff92af88da1faa956c5c50b8624aa955c32707054aa6490862ca54f1ff46ca52a588e636524abc9e1014a2684084810516551cce4ab8732a5471d1c52a52a188e6343294fc0d508360daa94ec4350f9d4a6e20d9150a533121c2545297984e1f6294ac0c50f213c961938f24a5273f4c5e980faa523007c07d528f876241da946c0b3016212c42598451083637743eb528b8b4a17e4944ce9b0f694a1e2a4868ea50b0cd48945283867a3582940c0b3015e0a74100829aa4ff132c285527d8b8a1e4293dc265052549e65b78d9d1ee949de37a8b789cfb176c2728e7ca4eb0adc939c7550dd549c63ec81c90bf949be2d28e4ca4db136c2e7526b816202bc034816f02da03040804fa387363e8c1cf52698d3e1a9414686de9c1318b43da85251c11499e36687aaa4cb1b4466c5263820631ba930c5c70f21497e22e87d6a4bb0f1475b4c9f9912302464f4b738b922dca92dc22506dd496639687d6a4af26444c7891118f239d42e74cdd89a6337266bccd713a149561078274a4a70d0c495525181fa0dba927c53b0c9549363948b26a4971b3c58c524989921e42923c36d01823a82922c1e30d11490e1d082870735490632b879ca47f063c20b523d98f23c7291dc795149948e62d685d98bb21e5291bc0eb0c4d48d605a80b324671cdc3ff8780a463169c726522f90061f22916c18f0ca148ae6448d2c9a6702cc0588d32a45312c4236844ea44f3bd412e4b77819a2dda90ec5f506e60f7405880af01224872912c0b3015e094c1e5829aa03f0cac80f50eb88ba43aa911cc09193548862de906ea43f08c4363521d82de05b406081349ceb134c73a521b9122292290cc70714a1485e65b85fc9c3b322460489e1016a02cc05289a109ea34b43008f0d0f0e16c42d7871f0e421cac3ec86b51492072437f87d11c3a1dfa90ac0f70bd9484e126829691171e241ab4243811e222c1214ebf816602c475f52118e12138c374858109a1483e233920d03522cca906c3bd06d5482e190877ca413112459b52078dba0f343d545f78f1617da902c39d00220e6a901c1b719fe480600f80fca3ff0ad437851f786da0da40da91f6a3fb0cdc1b491fb886e10e403d51f986720db41b486a10d4606d42ad91f785ba01ea4abc81f12ad47d61a1834512d547ce23f874f0fe547c636a8c1282172e946448f0d0bf2180439587870b5e16c40854f0d974a3224786490b921626528f7c5b90c3617aa8f6c5c90b8e25aa8f5c55d037201ea81dc5b3207547a619b914091ab094436144618842109c23088d510652d2668286850d12162c0d18b48a3cf19e48f2c4770fd9478e3fc91e18ea6459a8efca2d0032005c00d896aa3bb076c09651db86720cec8e451d986760ce44fe8335066e3d6c26384cb0d92305c12e51d78a621bc28eace710662204a66dc45716620dfc38f8cdaa2af16ec8ab8c82a3a7033479f51d19442006400d801712a5472e2ca8684a2971e3c8a5506195ca418455b4b0d896e2c325cec7470d81001e0038b9ca273001c89c5117800e445a8a2c0072289251600389449f5f001c7d7512b800e44aa65dc007197532360038c8c989f001c6274ec3800e3b0a5aac00716a94236003908ca0bf001c82f4f6b800e3daa814c00720513d860038f609eff001c7bf4099800e02627a2c0071e893d7e0038f5e93d3001c4f44097800e025a021c007008528160038a048137001c04d4045800e0112376c0070dd9011e003804693fb001c4fe4947800e251a753c0071d4d3b060038ec099c3001c6704ea1800e3a8238bc0070e2d2eae0038baa985b001c6164719800e1c62412c00710492e660038b9896b3001c5ac407b800e01ea5a7c007169d2cde0038b3696a7001c5a951c7837206b420a4fc58e0e3f144b391c722fb008c8be8794a393001c3c791ca9f8b4724495865f000e200c7e251c98f9247243e751cf817220328e6c54f0a79462e167918aa397186c37651c9800e1114246849b086a28128e3c00712561c5a8e2c1ab0321470e16786f0992f1c7c3644c0f800e01140218c0f192e0cd41ce51b5859a0ada8d9c0072369325e8dd87f91006259c4b58965192e24ec0fbc1f70f29325e60791bb0ff225944018967088a0cdc5ee836b199a001c04b892b0e0e1f3c0db8be5000e0cdc64b841103260b344124c0fa3761fe44b2880312ce46f4011844507460f4c1de849312d61e7c4b68c09181e24ec83e8007066e325c04b892b238606b40c98411104a0b341b74c0f800e011402384571662303c38f91b2a387001c04b81b701fa195c0c98c972383334449d51bf888a06cc3e651bd900a46ee22283f0a37306cc0f751b787520c9c4424e8b87a23a2a8dac71f0e4227f449f51b38d9224fa8d8c7350d8946be11c82e90d6546b61e284671e61469e1e2839ea34b1b743d85053a0a62ea28d1c74b22f1467e3fb87eaa333074c097519783a6064a8c4c6d306ed45ce71c8356a2df13d478a516d8ce2184a88ac04b222945ae09583a0a2c31f4c0bb514f860a1faa8a6c88f20c91de625684a90ef220228a5c399073a11c4097511b84620a6288ac4ef0a3d438640187aaa1bb1b5488d50718b4a17fa835c64b1d3b160c37449d58e9a19cc3f949b583861f62039c25f060a26d2038c7f30ed6)) (q (ReplayFast.packedGroup 6 0x27663ab85f50712024c04a87b311da41f44ec8445086a1d5451886cf1ffd352e00f81909a7325742cb85f507120a8c3af8a510e3e2766049806b0e0e1bac83e86a5040610d415b47bf931a1baa1c8c69f0d4a0a34311926a8547393c4ec82a31a822922151ca351c5e276469c8a3d07aa0a8c51c85a5072224442e880d506d6106c86287be9a831b5c5ef4d39854628e46eb8a4d13b20f541c887b5130624443c885a3255a17441128d4a93b335043da89871b12260c4888d39074602540498091208e0a8c51c89d9145a0e9c510926b0c3e28d451e8d791d2e4a2a4ecc983111e0e8c04a80930122411c1b98e1f1aee28940bb83b1146241dc4ec88149aef387c52a90bf149225f46048d771c36291269cc095012602448238a4d1cba37d43df8a31083634e26a0cb250d5a380c52680950126024482382a31472223c6a08a3d1a6235ac51080d5147a28e405880af07c227640b24d519c561e426a0c095012602448238391054628e46a085cb168535067018a4d0546288430f92bc99f749b426b90a087230e44727463f875e380a1c9c42113610e4619282a31472024c04880950722007400f80c5068a032c19d83411462411c51684210f7a260c45683931442119607083a706a90e4e05880af00d605940b383e30f4e08bc5cb43918f6a261c6c483910dae18fa1c8c391066e28c43da897d18120cd4516839301260ce412e8bdf14920f543d587fd14aa2cc438f87210d8629121c8c393144a0a8c51c8093012202548238d9f072228840708d511cfa1a8c2698cfb0726367c512839114420a8c51c8095012602448238d511cfa1a8c19283b101c227844d084651dee03742108427042628c41a1833d1256097451684b51a822434489891716722ef443284c5146a1b1c0258a45029a08ec0828e2f06fe09dc40d82e7114e0c4a73ec6d7149238bc51a4d4181c2278405289a1168635042eb4d518762038419289e1014a268448888ad1686175c77b80dd1a83354426d8a3487230a8c3d98069020202cc05880af00d60f840b28d4107220cf46fbc44f095135060348101016202bc0488df687270a8c51c8069016602c405780930122025436d8d41208e04041ef829d0536083c3da8983115a3bdc51083931cf93bde19280e11b8e0d641d38421145a0cf451843938726059273ec0691a82040405880af01220f8c6fbd26b257205924bfc4e50be10a8e6eb8a4d080a37dc4bf82a31dee17c42f680930db602cc05787911cfa487413283df0535487605980af043e082414b4ef78db616f42df892b07be4a026fbcdd7149a25fc6b18d4100d203ec2df92949ac71b6c9514d418db602cc0578d40973b03dc5c8c3d706d92c7607b862691af1ed49298982854725fc3678b9124262c7400f84e50b7a305c5ce8a4d11ae28f415182690f2237dc2f78627244a0d1c3a38d630fd137de367806901f61794912921d14590a8e52680950126024460b90470d9e1a8c10785eb0be2189c06a9225054628b246bc06911ae17ac2f8861d01f52e7620291ef25852c765c8897f0d9e025458e850917392c764bf8b91242624ac58e86cf0bea0e2477b8a4d1bee2e7277bd2951d0937de4bf8b911dee13ac2fa838904a628b4909892b163a28d46fb879912ea33f44488a490b2e146426992950be13bde3678ef6a4271b3c05980af043e484a58ec6cf012a16fc2dc892b0a122c725c8c97f012a48ec2de85bf0b72375c495850917222932929cca31a6d48ee52a8791012a024c048897f2592411c92987b5003e1b3c4c1897d194630243ea871f0d821414961923aa4a72fd45168c1514620d149294c15a58e115c60a52c99272139460b4d4184563502963c4210f6d4b1611583d106d10a8e1d482a2a587025420292c30be21394495850917214b0e03492c30c42179c60b80faa5871b3c0348c6718260f8c07d52a38c420f8c3d75227868a1e4290dc2c5058209c282dc06b068a0d0c19b892b045e1394352905b0d4525fe4bf8e4ea2c7082412e497f944a024c4bf9163148a1b3490d84eb0d8e489c2ed92a304ba4b0610487908bef17dc6c352a38d9a1b0438f8e1f14aa4b1485f8a48a44f28944bf9163148a1b3490d84eb0d821c7c3638a3501261a8c100825d217e292476e92a2a43728944bf9163148a486c512897f22c62914366861b146a4b0c510804b012602542cb8521104225743af871f1f9e1b0c284802109ca16f412e8d57206d458e30d8a3d146a4b0c510804b09ea489c8b18a48a44f28d430d8a3d09ea4b0c51080b50166024c04880950dae201c85f87ab0f0628b41d183d50e3e08ec08690470d6e0c9c6c2c495129525fe512897f18ce29146c28a490dae201c3d84d85946a4b0c510804b080a165c717882120a214842698d8523de28f24bfca252586288451a8093012202541d1897f0dae1b345248a4507aa0f248238a2d1c5e255e11d83270b2e012c1228dbf104209dc13a838320a214841868213096e13cc4ab497f92fe1ff43d4497f81260f541e4897f149229540bb8a312582126c24992c50e3e1c8452292270d854b1676e8a34a58328d45f392c0a58718849618a490dae3f1e4038fc6a587188451a92bf07c229543d786cd258329143908edca57f1ff47e952bd87c249aa95dc47307314ae630f8134a56f0ad43754bff8b822ffa914c0b30162) (ReplayFast.packedGroup 6 0x27641c485d3100e2c843788755056e462c366833708121a8411783df0951174e92480ae8713008415180a5015e024c035809507122c843aa86cd0f561a841ea8c85045d0e2605a80b31c790a8e05280af0546008426484c70f221ff41c489d90de10e26049806b056e462c69942a3814a1ff46238405015e01a403684e905460e243c78d9f0ba61a5c47692290f4e17b406292928ba727643504389815e01b427480a50ffa0e243d483918bb61e421c4c0a51c3e28b404a8093012202bc03684e90546411c19387fd188e289495f8a210756134c36b86cd149229142cb823b20a223c459c83831f2e366a151c7fd07aa2f4c49c87ab0bce3942052c0af09a602545268391145202941c48a5105461bd42e984e512721cc452485970f2a25d467e85191f2e28f427a8a450e8e1e763c885bb13011cc61c48a5105461bd491a80a48ba729341c480a5015e134c049809100d202540368a3909d219ac26484c71c9a16942d38a3d1f8619bc3254389814a0e2452640a593b20e4451485d3149202942228d14814b294452a8a4d0ba629244488a450f2a25dc6c4896d181225bc63c82a313c202944d087d50e5a1ee434482c9136a2d222e9cdcd14990e465268349072229441c489d90e6229242e987948e63294405a80b3100a1e1436c8fff146210d41f845d394a20e2452a89d9015e024c035806d0ba61c7c39086eb1642291427492410f9e10d451882b724263ffa2e9c96d181229441c487d514a90e2605784d31a7e0e244ec88ec87130e249208799147225bc2e5cc191af10e4652680b501660a8c37a83911b9a48cc52440d781ae0d5a1c8ca4d054629543ca8ca3072229242cb86f70df235da1c8ca4d14aa1e544b68c09072233e41a48a4d14aa00245188a2507660a8c37a80af016a02cc036877f0d9629146358a3d0dd62c8415a84e9255a416c3c8439194aa1e544b68c0905461bd405a80b30db233e43bf405f80be1892134c0950042080428486c6815f02bc4ec869e815f02bc51e8269149a101436b86cd1492291427a839113b21a9480085f90b46169451c85f106c61e421c8c269149a02bc51e83910db61b3452284f51b3e172c5ab86cd148a13d436b8a490db628946cf85cb0d32263448784f50b2e23c429089590dd61c7c2e9876484d309a43658e4684d309a41c8c9d90d4909a613487930dbe29140578a3d04560a04146879512ea25b45be83910e62387452a4731812a024c0489047075228b405980b100d601a469f84730ade37da1c8c0af147a291427a82691492165c04a809301221e4c36f822b208e1e544ba8cfd0a4225bc420828d05021a641078c6b14aa0e44516856f14622ea46918a508adf0cf423e8398872302540498091208e1e544bb8d8912de21043c980b3016246dc193841b06ae0e445288ba9146211b42544391a0fa1e7432b868f072205145104269815e28f452284f50eae1b6437f8a2504d228b41d68c6b0d4a083c3cf823b13c226844ba896d177a2df459c8c890d6a1adc3c387890d26145c174873122862542134c6ff0db202bc51e8a4509ea024c0488095164631ac52a856f208e1e6c4b78c7910821a941078d9f131a360452887f71aca09a41234d81975228c46c8912c8adf02bc51e8a4509ea1b6437f8b230ade322469685a31aad31ae3cf897512da2df470e4b23944a28f404983a3076628a419a86a5044a097c1cc839d08a211cc0818a5504f318045f187d8815f09e452486d70db21b2c5268a250dfe02bc1d183b3076e0eb45148a21145a0cd40918d490d4a080490240af84f2292437f86d7149a1b2c52286d9144a024c5918a290d4a089412f8c6b1a9228b411d86ff0d4a089495680af02061e6c4b68b391cd902be37f86a5044a4ab405880af0f220d8c1af81649a930cd409183c1073931ae37f86a5044a4ab41078a4d1442012c5e4823b1aae28b2591c27914921bfc36c8b229767048c1e38fa296470d2403586a51b3e08bc3c885c11c8509e613c8e2e93b31bd4151921892af012c6358dc684f317d41c489d9149a47bc51c86cd148a1b6c51280b1015e24446dd895704f20e8c591823b07562884890861f14aa05bc39080d50d661e1c2e84b23874629140498a2d066a37ac69c82251766387c12f920514a229546d7872106d63a8c946427993b2293436d86cd0bea0e248f78957104236fc122885f147229145128597164628b483b8335078637ac025905109b6135c69c820f044a09e413a9205061e08d40818d49029934e619a8ea1248e00749024b238d9a291436d8a2504762c8c510804b04ea083c5d986a514a21bd41514b238db628943668a45047602c405783db0c3e05b40818383070a0cbc2288ebf1461255e6df885f1472291451285f5016202bc049809100d202548238d3916460c9c11d895707062884081861f02ce36040808615003e142a591ca25012a024c04890471a7228b483b80e1009605340818e1f079220545918a309a730e9494749d99a0234e437a89d914a21be437b859713b229443ab80b30162024c03586a51aee295472786eb04060adc23692ad0f22100c19b84a9051a2632727c6a5041e1e4c05980b1012602440358069012a1d1c36f92690456087c8239229255a1f8c254841b089e46dc72b8a2c9aef264464d893513c202944d08eab0d1a1f545a389b52499))) (q (q (ReplayFast.packedGroup 6 0x4a563a78018a5270ac400c519d8ff23eba815c67d0fe53da62dc8b4d156e16fc2de89791ed20894548821f14f60ecc10782231d4e1c1c3e7841b20553da67b487070f9e177435251978ea61faa7b4c449088e3da25eecbdd089611347b44bdd8f1e0dbc8ce85df25192d365ee896d18124a542dc85bf0b7a25e43c79197169946763c780f906dd465e20d85b9233a465c5ee896f18f216fc2de85bb252610fc3dc8aeaa52725e467092baa32f16e42df85bd12f216ec3c7807700f23dac10782010406089495e8a91083646dc552847d0742465c20c519d8b722f744b78c790b7e16f44bc878f2532467457592930dea1edc20d8b4d856a2d3295ec411082e12040c952938f1e16ec2df85b90b7a25e494c92930d4a139c95dc2b50dd647fc3a6853ca57310cc218807aa527083c1008203044a2a4423684110832106c2198193236e074c1d08aa4a33b4a643c7929323394ab621f92a3887a01ea7b4c07b166e3da294cc5b915da16ec5ee896d181225bc63c85bf0b7a25e43c782b5253211443eb871f0dd61bd438387b515d54a664bc82b508221064760841b0356064c8a2809f013a074c8ff8755239a3acc3528aa5041e08948db8a90a52b16e457685bf0b7a25e43c787d90faa114438f8f7ea52716e42df85bd056a25e28f4c2b504192f763cb85b917ba2a941d491e915212f761d185b90b7e16f44bc878f17ba2a441d98a7b04964a3a5eec3a30b7216fc2de89790f1e2f74947c46707312f761d1820117b947a61d183af14c610bc8f4528d966e1f3a940c40d230549fe39c873b002d482637486f106021ce4866406980d248228f5c06923d547de03491f6a3fb01a48fe51f980d247e2003c069000d44e60349138a28b01a48a2494580d225127d7c0691f5d44ae034912a997701a465d4c8d80d23232627c069189d2d560348b54a11b01a48464f6b80d23daa814c06920513d860348f609eff01a47bf4f5f80d23d7a00cc0690031005e0348016803701a400d4f8180d23e024a3c069128d3a9e0348ea69d8301a47604ce180d2338238bc0690e2d2eae0348baa9a0701a46814c2d80d230b238cc0690e3120960348824973f01a45cf4b9580d22e525ccc069173101460348050971b01a45c6407b80d201ea5a7c069169d2cde0348b3696a701a45a9526b859210aa929c0690cb2195403d524d81ee06c40d991410f1e17b2920c1ab0325432e034801b21953a0e03486730cea3a0a91dc55b0aba17c291ac069045644bc351855b23ed48ce3078132a45f2e9459c8d530f120e0a8fdc06923f548a616e82db06e148963ca89771b1225b4604896f18f216943ea8f1d0d12349c83d87d9136a0bcc51c521d80d22cdc37550cd80d2006c8664ccb80d20e743638ccb0d8548662be85c10ca62ffc3259213835a3602908c79515594756060812c96530774594458b89e6162c29051b58caa19428b3c74f22cd469637886e906020ada8ccc0690032005c00d893aa31701a439b8f5ea3070bfc15b513b836e0daa896c06910062eaa88fc3df1e1d445e5be89931c3542ce1ef8807234942862bc84cb0a79421e36a86c2a0ef04a41d0505f843e3d9a82dc345068625827ffc01f025d3fd63a987f29b03074c6c04fad8ca63e0e20686f09ebb0c1c17f86ea9def1b2c3614ec3830e105a75fc3af151139f62c7875e9cdb1d0c3f44e518af61ba2727c47708ea411a723c1d901a5390e37a90948ae315c48594e3388ae0cbc7194e3d88ae0cbc1c34e2f82ee2a2a716c24f1a19387e85586889c3b096c3614d1f981223743ec87d50c5a0bcc2b58d1e9c2b14ec2844df795160cbc5444deb8b4a36be8af87b49b3f194c32581ad0321366e03a866a9b0303240c84d7780d2005c88b4d67904214626b2c5810dd134fe12783989a67076c6354d238906454a68ac6771921336e03480190036005c4b44ccb83b22e32635c305080b01a42024c4580d219e47c08019002e477c0228043074130761978cda97eb1e1c7d64a55869229525abc26722c100261a48008947b0c9c51e4a0d86822832333c069035201ea331c66300ee199a426cfc910992c8e3c491d488c310a42304a5584ce05da528c03f227529361a4817694931bfc70a40098fa600223e8c03d0fa114b62969210948b0ca460e4a3d874e311251cc0a91c5928d62de8f829463272c7fa4a2d8e26359a514c5b91d8528962c18f5c94431d1c36449e1878a460a4ecc33d2259268617e908692b315e493f49518416462a49cc203236924ae064911e912301a400c8017003624fa411c0c923311e7623987f91b291cc60348017003600644fe45d380d2332a202c01920bd0e2656f906515d50a8e432891684d310d43e6406980d228d205ac32f070502ce19a83bd257502c622b8f86815f00741128ea0814b03542eb4095899216e42744093883646da048c4f500db1464035cf0d11e101a64ec80a5016a02cc03486d7104501a61c482a3012601ac04a80690eaa01b4375820b12560d1415b406d815e0a8c1c4806d09d2025404980690eaa02543ce4069815e01b41c484e90546029436686a100d216fc3c88405245e0242034c6cd080a01a4495822504d2186c74287af07c203ea048c0b30162024c048806b00d224e45fa8205045e24ac1ef8345089e4a621c4c2a3014a02bc05980b1012601ac04a8021098e) (ReplayFast.packedGroup 6 0xadc27a82cb0f02008c2cb8e6b0a3101b62dd8f5d08a2320c3258f2f02e2064429c893b00ea06ac8c187cf0dd625a438f806d090e2594003904717aa231c4c787d6a7e71b5c6ea406d8e3e3cbc4b18043008a011c325853917fe288439b89791122008c27a859700d94fbe7ae931d27de0774512801b27d54fc62e093c8a7df4c7492793ea9e5f17247978016a7db075404b85c90c994fae9ee84e900f246929f4c96719be25929f3c0170af648b62e4922ca7cb2c249e68796a7c74b746f2c33b1bc9001e19a83bd000e0da2466c32911994f8630c86110c3e24aa9efcabf16122d5c54153dd8a9e131c2745061954a418453d53dba5ba0dba9ecc2df00f54f5e55b800915214f5600089a6a68b4d1456853d3a7322adc6c38a5ca7a325cc7268966a79f0cd41b653cd95620ea454e53cb900e2fba9e4c66d0036005c37653c7898a14222aac5550b394f1600b8022a787010c90253c1866a01729dfc6730c964ef62e385c901354e9606193a4a753171c2e48098a63b4c749d493b71eba00629ddcaf915022b345558a69005e2b9a9dcc6070a114ede0ee81d519054ea698e802127521a6c9da8019031a0774327853309d14ed61a18303055e08329d9c47f090200629d4d31d27514ec60bb8f8d157d4ebe55f8ab5170629729d6ca8716122a741d98a8715fe2c242938ab0a7530084274869b00ee153c9d493ab83ba075432753a9803a00642e9819105fe19443c7820ca70b12142418018a63b4e142dd85390dd24c7432553a782ee2b02110c33f273a03e4110807aa74b06a40c84e9d8af63a725eac32917a94e8e5808af9159a2b9c679c4f519e54b0696086c8a70b14e49c253a182d605b40d78100a72f2b6c2d28ae6a7174e2c5765385a70a3a749cb539f985a1f3a9ced2dd27370ef41b45399956e169455a5397813e008400e864f032201dc27453958926123c3c0539387a645029c8c7d91322244465187950b9e2b729c7cb091c9a2b829c6c3d925914e2e5698ae109e22bfa9c4caf909ea2b329c3caed1af22b829c2c53923fd4e0e18e82dea7030084274854f23fd4dfe45b896f0f2a2ab45358f2515d14df621f807aa6f715542745127866e43b202dd127108e117402d5379965a0dfa9bbc07b0a663d7a9bac3370dd61c0c6709373a3f63b0a9b8c1d903a610629b7c1d3019204d29b6c6591d094dae03b8079089d4da627584f524ca2bfa9b3c16f1e1e014a927c5c7249d4d962298455164d4d8e11583d106e14c7e00c931e9ee32094223865d12f6119c0c684ab1ee212ba4eec33713b917de48d88b70bed4d86978836ea6bf35e42e785a715c54b8603d92dd25c14d763c883390676011a9adc6c10d921b3c12e41278b8a049c30c53598d9e4d5e10f8b9699bb394c67e875f19ba14629aac22706e14d4e30886130a0e04846bb535198f22484704534f81ee26f27ebc6cf0d8505ce0b98fd6a69b0c0c12e494f8cf219dc20246fd80ce253c37e534b86820cfc7e2534992de25d463c8e531e3a270483453479482025a9a2ca85265729b47a98b02a6134c2498dc6790cee4a943f287e10e6219e433b931b04b64cac19f932f0d914cae12d83a12656183c7b2531b8682005c12d9076a6134c6c9848246a637007498d9345090612149855345a6360d043f986bf20ed4c2698487f31fea4cb4759932f0c324bd43c7804507414c2624184850fc64c24985873101364cdc1cac3950d91233621092c7119a0fe29a1c33f012d23b60b8800480d323b403487cca683048c99fc3c7073d467e3a2919ea67b120c242801a81f717bc50a80fa9f03048c7ec83cb1f024cee127839ea6730f2c99953378036140497a5335890a04941d05333890a4cc608f839ea65f1414023532d82564bea995d16b074241dc97d9325008545ae242916aa65331ac36353178a0e11c42379316a64f012c78f53258a0a1b22991c4670825332e665925ca6431494316531f802e006c4b2531d8b0607741838018a63704a42e28618a62b4c541ce531988e2174c19a83bd08de35dc1ce531780324c2a98ac6c926271d2c3a48d76a62321fc41b530f8e7a1ffc3f7530d8a76469275bc335077e3ada985c5050a0e005c023530984b200643a88862a60f006c00b801912f1423612d908d0c314c160db80fca6071d343f94cb5876e012c3cf8cb502994c061db804b17914bfe1698322a5fb08941b652fb8ea21d4c6bb52f980a6188c0b552f7845a47dc35252f59f02170c30c52f388fa1fca978c33b06722592977c5a51b2d4bb617b8322a5d7157440192eb095e12ac0d983e100f60b447678414a5d7157416b807b238e0bd43808322a5d30f7c25584ad063a06cc03d52e7878e2052972c4770fd526b62d289ad0f294b8e74887eb0e8635da970c0f306d54b7e129839ca5bb110c220807aa5b73a148f781b50ab601ea96bd2d70c994b662dd8c8325af192c0c3853300f537666df88790d22376296ac6f325a726644d052d18b8e172449f52cf8c3638ea966c43d12314b2e38486cd1f9e1b0c85082070de54b2610e83689fef1b0c7fb86c6a587200c7d752bd8dea357295dc2250d492d363ca896f18f22d3294ccd9106d13da64b7896d18f230248778c3f1936116c85a88b5218d2d362dc8f6915d62d3455b85bf0b7a25e43c787b90f6a37d420d86f51522089435285e106dd)) (q (ReplayFast.packedGroup 6 0x19bc3f093c728b21ba437594690c8e1b7ca528e8b018a005c72f85ed28de0bd4313807b07ba07b414981bb0092106c9d18c3919e72c1c57e8aeb19e62b4261cd151159e165c2918c3911e5529e6028ab29ef72a8455285971ef53a2e022809900820d1c15b831d1d1552966ab8341078a2812a51c5bb166a320c3f98ee9274a033c635874f0dbe00646bb9409234e0d1aa50cd950fda1fac337871f0e9e005c7418019260e22444b18795293f13d4786896ca8971cdc003944a997306ac65c549d954234b45544f7b95423dec5545495800e134ca4a85a30b922754a4e874f28b24ea2a4ed0cb003239344b9549b84aa0e82a4ccad915aa34b4562549780ea061404c82b6a92b2cd4a48549383da059aa48d3dd27d6520c00c548f865e2ab2a46c7311eca27f2a45c10f14a14f4e9e98a9ea9130304021548787a20db29c8caad08ae4e42a42c1912526160c3275451a90614cca2c86eb054e5142a41c6e906021bc2a40c3a9076a296aa3fc09d056e1baaa3ec20b0f2151eea3c87211556334455e5479957633445545275803249d27c2c74f1f0951de5558a9707520d52a3ac09d0eaa5122a39c09d0ea951c655e8df5152d51be3a782a70dd551b60c58096a8d70c74105821b04120b7c24d8292a6870d049a154699dd223d46ca86750fc2288437582fd0e61519e3a982510d9151961138368a8c74b7415382cd002e4c7c448919927b60dc49ce8967127a0c941d1945b12d5518621083faa8bf185406086eca8bb17b4a27853928b2514415382cd002e4c7c4489199127a259c0bb939d242a25ac7b984d8a8b7115c2935459a5261baaa2bc33b01a5515615586f0a89306040c5944900f5514e0e9818b0742081c04b545180f60adc0778098a89f192ca1e8650a89b001c038544b8ffe1faaa24d067012d511e9d2836ea88b2bac57e8d2d15a137de7468df6a8871e3c1d083990782474aa20c39b0732010c12a8d76a87f115c551543d83ae4e92a1dc25b074150e65608457155d50de5608b07155e2bac536832f08ae1e547b98b3b16dd50be18d8780871f005c0c84007871e500400343ff87aa0daa003c3ff071e001c2ac86d70d361b342ea925308da4edaa10c5bb259e50dc30a43ff871e0ffca00c4c70b8e1bc47ae8b21081a194c0ee9400a82f0ab43784f2d95c230d457643ff871e001ca109253285e0ffc36c86cf276d0ffe0039421285e494c1c7845107fe11a423586df11ea3cb400b941712cd50de3368d76a8671e441a283430dd94eb65588a9d064e4eb21ffc00728420e3c34d92530b760ab43c886eb0ede0ffaa17c46d071d3c9e339874d1e4d4ff639b86eaa79319bc4af4f83866e3e0a9dbcf5d055a3ac637586f10a721d52747c825087a313a1ffc40907fe0b7a1c7c0070ab21a6c7ae8e8f279236c41c786cd0db6175402985bb0bd2494c9db848703b2073c758941b02ce4fbe0bb8a9f14ea2a2c5598abb156e00bc52e53b78b761b6c7ae93fd1aae1e447969075276e0d0449d8009208d4f26010806d144a077400d438f800e0e3c2dd8cfe871f001c6d88e8f1eba5084929838f03ba27a4796858327921a0a9ebd3d715d94dfe31c86e90b061d526d8c5e319fd0e3e7478f5d0d36001c2288cff0bd2178c32b9253071e4fbc24381d9039e506ca1786cf0db20c7428587551012185c3758db1059e12cc1ee937f18f250cc4c88ca30f2a50d6a148b06a8674ffc3ec8ac2a7ff37d49ff542f82ee4ec461f8ac2871f3d746ab942f27fa3cb41e2831d071e1e426d8cdb115390e3e1a0838f28630104149542f88a205dc55f8a7515862a2c1d98c40a85705dc8cc4e8f9eba1a6c0038559285601b474785d50b7619642f192530f2211cca1684771e5a509aa16c7fd17a550ae31c87e70dd150a655f8df515313a3e003806d1eba50842dd865924a63a3c23984771e5a1e44a13c3471d0e50964438016a84723d436787910e8e4f1c8b186c89d1f001c036942124a617a42dd8f5d0ab23a3ca1194090dbd508e34d87370dd21bac29c82cf0aaa4e541b84e8f9aae1b3c3a3867f26ba3a3a036c5c700d9508667f8006a83f30d44b9541d875a149aa0dc7910cfe0cec04b406d803e14ec036541982ee2b0aa0bc79512da30243ec8060a82b2b7c2d28aeaa8272ad45708009151d50464c1897d194630243ca87d71611503e0db81b906dd4fbe04f93eea81b0efc9e7540b956e043452e5409a5ba4d8aa03d3df02ee501655a93991c994e7619a939c97571fe45d54c35986a35e2a01c3c1279d50062c1801aa7ff2abc6688b0a9e5b0aac7968018a7fb30840ec81d5012e0d0406953fb98f24dfc54c53f9a5ba0dc29f9c2530d914fbe0508486a76f0cfc1a0809a80db01b4329531d90062fa2797c79516bf2b746bc8ae880db06b40ea8190800f114498e80071eba01b427285bb276e4fbc79793e701364fd436b86cd0eaa2d7a9f7c5bb1e5e1f9c5afcb5f0dd53cbe2dd8c8308161e42036c06d03ba3d74797931d08a24f74374858300364fcc9fa406d800e4f740364f83a3f60dba797c46d000d01b67c1864e800f4fbc272931d276e3d74269869b09ce01b4512801723321144797848712ca001c82393f527ef1b6c00453f5802e4fa2797d3ef276e3d7498e84d30d361394273806d144a005c4b180470ba61f943f3866f14421bac4bc85551122) (q (ReplayFast.packedGroup 6 0x25d463c8cfd020251c43dc83fb180b2adc6fa8a9087f70fec2108c0482032bf45758b031c962b42035c11f1aed016e93a88f50d9e01ac02d87c90f9e106c003939f088a111c224849b0a9e139c8d286f1282252440bb801d041637dc2db8a8b0202358497c93aea4ff4d2c3c8527580d6016c3e792750db243442738c2ca4eb1c6436f5115880a35dc1cf50f18c2642662bf850a98872fec8284a55957a002454b40c98192010a4fcc5c1188522661c7938e8b6f076c0e9864e871f426457042e3a8f61f5202dc06b0d36134c17186cb0db222642dd84e720d627e452a92750dd651641c78c830b7641ac34185f524ea516437585cd0c56517430e8791064a49fc9d88177068e25d44b689b713ee28bc55f8ab314ea2aec5618a9f2332297405b8cfd18123e2c4468ea905c243c488a805b0b6e210a93fc5bb27c6512a93ac73b24fe477c00c889123324c7c866945b12cd29564fc88990b76139c03582e30d961b6434d8007013a06f452a86eb2892320c0e8879128360c944a8820b276205dc3bc947f12de25b44bb89b713ee28bc55f8ab314ea2b045458abb15862a7c1d182b918f230246c4852708ba3c7468290c094ab16ec25e871f0ede1dac52a8c8303a219c425784b125ba0e8c9d8817712da4e8c55f4a5583964f6425892dd074605dc55f888d158527e644c85bb20d6139c03582e30db21a6c93a939d02ee29548cc945913f2026252ac73b24fe46648668a55208d0e3ea4b8f6b054e0e3a93ac8990b764d0c3c8489985c61b64035800709a64f7427493eb0dd21bc47a182070e3e1dbc39c9293041649d4a3a84bd0b4617049c7841b26d6226432781d10faa12c44c783d318f21ee4a1b489991324e3a93ad45327220e82171c06b0d36001c1719275289a1b3c47a94850b76139ca4a87910d9e23d42dd94a327624f7c4b68f8b18122ce4a5286eb28b21cc417e94a128a21b2464193b90bd952963a586b923be466460e931ea9474f8c33f92f126ba523449d8967127a25ac38f83ad180e2cc2a50d49700f60c541c7549580d60b8c93a944d0d9e23d4003948509ce16ec0de8809292a1c7ca0d93b1274e05dc4b7897512da25dc4db89f7145e29d45458ac3157a2a7c63c8e53181236249a484d51e3a43ac37b90c0a92b0274a248a0920c6320a9ecd44903021b9c9ec5485a7ba4faca4886e928aa45944049475895e07440e5864ea89b01ac93a82e3000e1b7c86885bb09ce41aca3a8809052207843c894a10676005c18b84ab0746513455f8acf15f62c245808aad0b2e1c84a4a544d8f2a52144b7896d18f23024a3d8ac316162a74210944ca9432024a25834728b2006438f82fb09560e8ca428abf159e2c245808aad0b2e52567858b30a90b22345618b0b202a2a72148c779052212baa25c67f28964bc2a3ac5bb20d60274a3a87551012320c375879103a2082c15b831d095d51ae07a85eca0d714e48354315854e0c5416f545b865e0eb4a2d544b927625ac22b93e8a4eb0b8c035800728961b7c86883c509ce20243bc84ab062e0c7403d8cb903d2455c93a5461808601148d3544b80d6001c36794110b76355c679541191ea4f749f594910de20cfc75994532723076c3274d09a8ea4e925afc335077e0da2171c06b000e106c68482e30d9e23d45af84e725ba4ec461d93a696bf202420d84d327ba13a4a4886e900f24dac25e871f22ca168c2e0938f2722193c0e887d5096226441d18911111a2d7a9c8d38f101222660e584b107a650dc8a89391157d0b8e684806b21a2139c96e8df70836512c4e98a4b157e2b3c5838afb16122c0455685970e42115c6688e11282226444c789930df243246dd88c71ca6226477183f705c61d92a25d2dd08361e544b7896d18f23024a25947b2899512ea25888d289b1ee4585544b8faa4f329d1c88d15fe2bb456984f51e1946a61d490cea1a34f7427493eb0dd21bc4a418077003a521404f8754a0eb170404f94750ce21932684c06b000e3424367907525ba0cd41de854f07321aec3745075a6d613a42dd8cf399e61e42684c0070dbe34249b584e90b761e4472fc33f2949342696e8441066a153c37891a5040e3432679d07518730cfc1a0893b0012258260dcc6b073d30165598e4b15750fee5468e4b15290bb65728d8714cd01ae5d5806a85871d94161875e80d7001c61c867528963ba403585a30f1e16ec2e085c905da025a1fcc3fb21a20fe244fc18100f50bb634d800709a613a436f93dd00ee1bc43278d81053e514c0b881cb05da2c1c5818afd15d6397c56842ed8c460bb45678afb15d22b74580859709ea35e460d851885db1e544b78975183231e44638cfd05da37dca26887f28c235e455a487f9bea2ada176c3d1290e02bc06a816d1a1201245628c0515b50a9644f86b680d730e433a864d0316025c0c091a90a9e01ec003944b28921b9c38f81d302e23ba404f869b09a61e443f6941b26861b7c2858bff04ce0c940f882b928d60c7402482df083633cc9d182a5159e2bec574859709ea01ac29142a5a7461e544b7897518f2231c7298cfd00ca529c7bd83fb07f20bb4152889d113221fc10c91b7135e4322a26ca911af22a3aa25c67528993a2e00b818528de01ea73dc02312f2259c4b1893f1cbf1e542cb84f51cf530e6a2594950b762cd4273869b000e134c3c894a12946) (ReplayFast.packedGroup 6 0x1c76f934b27022dcc96b809901360ab43758e7f1ba94e069a5800700b63b7c73d82a527024e0e9e8866f284224fc4bc93830045508e20786f0a707134c36d87911cae24f44b191f50b2e13d411d851911e22e94644944b0d6937a66f486f0a7034d2c003805b1dbe39ec15286cd20d615d49ee864708260d148e480970d054d2e36b8e7aa41347fc3238b669e9b4d2c9bb8cf9263d3b7e1a18ede9cf74e0c9c082a51a12016c00384d30d3641ac90486d9285e3d342a78f4d0c8e2d9c73d93e79e9a191c5b3906b286e106415682b300f606d4a28942327cd51464b38961127e008c4b293ef289b1c844465437868a100c04c9272a85f51349d88e7b8cde508473d53b1a4ea191c209834520b6259c011896527de4ec2904c69b27064e04152805b1a12001ca1b907d285e4824a26c343056a3bd41065209a0d6513428592090c8e4f742098345067a416c4b38043006e236c493893f127a25944b1896912d63e2c7c693e90476117c22e8ca3111a1cac45a8f4518b2254c85d82172601482691684bd0dd248244b3896112ca1c7c9ec544d8e6e19d433794210dd251644bc8967127e24f44b1864709ea1e54002897512da25ac5be8c891aa6512e3c38d2ca86f4e0c152805b1a12001ca1794371e9a191c5b38791275f0d1419e840312ce4ebc4b24f4d9e9a1942a1bc2a520d6016c39b867528421baca2c809912a21e42a17d3810dbd2d9e1a18b66a847076c06954218cea0d140c789a327cd4e0e02d82a525ae0ab434d942128224e0aa10c05b054a4b5c15686eb0d364e04a1082df0ede1b7aa10c05b054a504621892d68493092418453ff96724aaa9fcc7450ffe50ba9f7c043008a0e8c1d4839f12d54fae21e87cea7b30ecc44653d191ea001ca3487471da214229c0c2a500b64e049e4c3430f214e06152805b2346395c9c086cf0d9634243c8834512ce008c4b28f8b276346cc44653af9f1a1bac9c8c96d19031c7c6405381800e1d1c7689422a4a315fc2c186c8854b16ec92886cd0b9217043c7805b000e134c36b86db27ba47fc374804512c6010c9688979004624f438f83a109ea47b42cb823b054949462e485bb0b46134c9e885bb2702016a775d49d1549342602d8007066e342492885590bd2494c8fd8eeb1f05494602d8d0924a2179c9c853a3866e10bc9c953918d36139c7c152519a1216ec2f680f900b6001c928538f8dda3d12928c33709ce47ec48cc91900f5342667f869b00b6001c684922d09d201dc19b842f224a49429a5c73726ed4a568ff809b24eb1ba4a418754a2fb193c7a6c4070de1342619b854f23f61a6c2088e0d1f060ab43334cf381423d32441c1530951129e2dd944f0bd9128612d839885233d3c374405b80b61b6c02986cd0dae1a6c04884d3052216ec27388831b6217a49298d0919e6506483a917d07c22fa40b7816b0942129c08e82df05561bb28edcdf715822bf45818a8515362abca1c823b0e422cc41d28dc2a2fb37dc8688ab314ea2aec55e8a5d0b2e1c848288c8111e143460048a97152a29c452c8a8904761c841d584571b862cc283ad41927ae05dc5598a7515762af454f8dbd89ea36f2707c7210d6d33ce2dd86db19e534261ea93f891070a44273805b0db61b3436b8091000e220c2dd8cf31a12188430d93ee9a1316ec67985ed0b7641ac06a850b1a1241d430a945f284247540a9945905f60f8438f84a9083637dca0c87d5132222b40bb8a7515162a7c1d283549a1316ec8358d091906014c34181d103b64fbc4afc3e102d9220e14884e700b61b6c366869b01220f549f1939d25ba0dc41b480f7064a4bc48ed83391276258c49f893d12f225ac4a984f508ae0eac93c4575a90641ac707429180b61b3436b809119fe4342048c05b012216ec003869b09ce1e443fe87ed0fd619d4339857505222fbc44192530c72257a7b6d3bb152d257ea419455002e0d1a441c5bb0bda031494a83468aeb2f4c1ea92dd0bce0dc21fdc33f0682008a148c7a10f4e1fb43f586750ce61d3c88a801700320d1a048c05b000e1ff43f686750ce6524202dc05b0122195c67f41018e4a22d2048c05b0ab21a6c04886cf19fe17a4080829102020244365805b19fe17a436785590d360fec0bb8ab30aab373455e43fba7c64f6c19c917c8203024402d8cff000e3ba43a389e88123155402d85590d36134c04886d919fe17a40808291957e05dc9f193db0672259a080d25305721e544b7897512da25dc63c8cfd18123624853831f020205dca0c89b713ee2acc5608abb0f721f543ec872d1d4a2d22080d3e325ba4f6c16f8339012e026ca3140918aaa016c6d8800709a6040457d8b0916021c8467f8acf0cb2494c2cb809110121b7c18e8291059e1bc431c895912bd0246567809115d104062aa805b1b62156400384d319fe1b7c32c85e924a62024080831d0522106c8a88d7c85230a4425583dd03de3db404f88830a16185a080c8090f2a25bc4ba896d063a502463c8cfd181204046c887b928e212ac1fd83c5156e4ffc5484555800e016c6d88cff25f2494c2f4855909a615d4574855515f62b3c27a8b070dbe2c042cb851911e631e4a0494288aeb001c02d8cff24a649d42aac7370ffe44343f785750aa949d6003805b1b6233fc97c85e90ab2134c93a86dea5f34f2476885810a1549d6a04879512de))))) (q (q (q (ReplayFast.packedGroup 6 0x2bf45688b030e4244c2168c43105a21042898c597226148fe37f80929d1f0cf49914ce3a4a6320a321c6731cd910fe56884f515d50aa620585350ca5024e00380930d4a190c3bc87bf12e20aa4412907d087e01ec299922d25290aa616c93b7055241f23dfc6d90ed61efa3bcce8f0f911db623d8479003119261a2923e8c87338c11688248127001c3b687790c92024c4b88965068a17240c794071d3a49d429986431eba077498f49718b8e5142324c6491d3a49d429986470a76259c1a289710c87190c8fd841292e33d740ee90ca8ef30d0c8ff82b5275e14cc29c86eb044601ec3aa81871eba2d9a324c6490b8e17244b34649a8a2501c4b340938eda001c04983370d4a08943c885c70b924b4494a80230f2a14cc324872112da47ec60489711c19024e3b680931d3a49d429d864308a23d740ee801927e9190e74e92750a76191c32186390a662d9c9f393b081271e543b6800712da302435287790b8e172494a85390c92024c15a8b670dd63d743aa40938b8e172494a86490a721e3c10789610132010c49f80230eaa1c8437587d7131a11449218413012647b23bcc0070eda1a944b68c0928a2501c94a87790a6614e415a82230dd64b5c03d87551eba471aa03c345031e27e45b98653276e3d74299853900f6501c00b4779800e514404d8099252a24fc01187550a661c8437587d7055a263422892d700f60a340dc81b30ef1514629d84d10dd250de2c09274a75f47fc15a820d0a721bac1828754a75b32543eb4f4da4a617c24fcc18f16e644d4209865324a606e42a8866a8edb001c36c876d1a12501498f94371a12501498f818d13f22d9c9d749f988a211ec9d6476da80a342436c800713f23d34865818d03ba2d9ca2883371c1a44d43b6545183ba4ebe3528091931a02441174f4d93f21b6400393af066e1a9411682251e9a2ca43b6c43923f64ddc299876d28a2157a7a6d4051a12006c00b93e908a21e544b68c091e9a061c21c8e0ca83f0f4c97053afa80a34244f88b410dd61bc438f8647283e07748aa8b67275e1062a0fc019002e411c9ec893c93f3501468486d9000e27e4865941f286f0cdc352822528c5501e0ec9406a83f3424a0290cb0d4a06344c68b41283e08bc2358b66a83f0b641118417068a259a865c017219527e600389f90d4a089419b941f286e518e3c8945d8b8e172404b5437a80a0cdc68488910036005c98389630f2a25b464487910b4634b2a0fc5c11c81501e0db80d29e5b16946d949f9a80a342436c80071e5a1e54352897516fa26345a086eb0de21c7c6068451280e27e40c6878f083127e6299898d280e063432689f9238e19aaa03c98d1122006400b9307045e24f44b184f505b21adc208823b23eb0cf48fa54058e7645e2796c79512da302436c80071e5a1a9299fc619024218a2796c5c11a12263437586f10e3e1cec29987d708a236040c692089b37256430c4d81803635dc8d54d098a721ce43744c1d88ce4cfa58ec4270f7129262f58b1d0be1228e89a9252862722d4451831293f3320c20a82d924a51dbe03c8d9a83970e94193823b12ad024616c8414800f016c366805b0122001c77481ca8c6f171c00d818d0ca50a9656989cd1609072e02d82a5000e1b3c31b805b0d9e02441528559000e134c9ee84e9003e171c2628653035a01eca0f8d810322072c4fc8b2116821c7c16782cb09520e8ca038d571e5a1dbc56e8ae9155a2afc6bc8b5b16611dbea02879712da302459c8c1d154a49bc551405b80b62eac3b7405ba86e016c26385c71a12024415285590ca606b4335476fa86e016c26385c70122194c00f82a5035a064404f9275286e016c26385c70122194c00f82a5035a06440e58d090ab201ec34d800714922c845a0876f059e12baa29c597158950de68482a50ab24f7404884e90b8e194c0d6941fa82e01ea9a5ca7904762a8a6d8c737164134261528559000e139402d9253055a505c32092088553505c15686410a720aa489a9437082918de272805b1a1218dc92986f10c820aa489a93af082918de156925281230244336866f0c6e36c415286390d9a49d2904d2b908293cbe5598ab509e22aea048c2a50ab23cbc04886750ce618e434d934b0ba9024679782a524a619d43398639282e02447c2801a96ab200c5aa4f43895e1e8c2544f2f9b6218dc15286390d9a0a426d8c6d70c6d226618082fd0d9118de31b82a50c72134c5908e9d29061c7ca17801b1b622262796cf2d1611226633a88990faa26444888ca31e5d36c631b82a50c72520c74e801b0cea07445a0800724a6195c16782cb1b6220242574db18c6e0a9431c94831d3a006c5a0925305960b3c0e880071e8612ba154c3430552106231bc2a5000e016c6d88d090c7218dc269920928a20d1419e905b23ea1bc44b386ed07520ab44bc9253283d514631b8790a89713d419792eea88f1ff425791650fd550be33686710035508619b842f07aa104417a84aaa8230c841e284a8a38b4714a2353d1875a2a8a152c2a5098e4e026a2caa31a8a2982143c31709520a1c18452a38f9e138495153838b4a34b29c0c5c7097a41ac9a5d483003539ee54b8ae715b62aac5b58a6884930c5c12442a5854a016c9c09411000e016c904934b270239ec1529383000e016c9048e7b054a1b3483594370f214e0673d82a500b6) (ReplayFast.packedGroup 6 0x266496c54cfa452494aa66cd871561350e1d48d42a99706bc0d8836aa99337d454e54c78e06391aa62d4a9263e25941598648a9870d0c20b506383ba418a6b9c2ff0825193e3258d730c9d530606a8d6aa97f22fc1c254bd878a52ee95a8a0d28c152e655b832915214ad619f92b4a96f02b40538a3b296b13d429054b389ea3dd2a58c33d08ce52be95c82eea95b26d434454aba4a6338c32585330cce22e2a54cd0929520062986c021261952a639d94588437086c15582de92c324ec6fa8960a94f14ec4cc4b9181d22e42723c53323fd27e61a289f91c8e005aa52d3730a661bc2a51c53b1a12501431b513ba27601ea9b9c33726e601eaa50d40500313dc6412831f1ee13dfe1a18f7ea92b47fc76f8533257152461a289f8a8ff0cd41de8398a5b3494c96c547580662a2aa34c01721994df617792cd26f9514689c87ce92131aac2fc4599921216629f2d1fb066e0bbe2098411030e402a174c2e90fae0b9c177827092334b7419a8467241e2462805c2ad00f5313e01f803d0d69090e41292d681274c641cd40618486018402d870701261a941df93e528310efe627900a8487018402d83bf0e0e1a9412193e5157e47b40bb424380b6018438386a5077e090c9f2c21f0452469441285278a664e7a121c05b00c21c1c352824312e20efc8f6898d0a4e1bac37885330a724e7c3aa88250cae0ae4111879514aa504c04c896f12da25dc0bb8341183232246c489b7151635849cc8ab70ba2349c83280e3109947b6222900b845a3846412907c8a4f083c383898d1f1637dc37586f10e3e14cc29c939f0eaa209432b82e10572088c3ca8a55282602644b7897512da05dc05b8c1910822df46048b39136e27dc5178abb153e2a2c53a8ee3236e0d5c11d8527034a0e0c0e48c9b2145313e16c8707044a44e429991a492a70e8c6ed8f728f7f2af45988aaa877f018438380928487018402d87110126090c352822d044a20948d2907d0a6644e2121c06100b61c4435287bf0f92313c16c882480c3016c4a991ed077e090c58580611586303658490851539254e1218b0b00c22b0c02d91ed12a608ac1e886a524ee1c248a2878f25e2502429d81b7289d254e5848a9d279a4f94805896e8487016c6068e1104860efe19a83be8487090c0308b0712a6263c63c942892a7090c57d89531c362c02a1ac53b28a2493c7bbc653035a4512708cc0d00c2090c55f800915320ef4606824312a6018455f800915320cd402d8eb112e21a941168225234a259c299807b01da3dda606c24315f6254c580872100c22afc5838a4b13a6016c5568b31131e264c63c8e5323da099c567943504561a9437a91451c221d840cc8593061642d43db883b0836229c1e89363062249dc07982e10672014493d42438486303419a805b23da0efe1df9277845644ac35251ed92a61b7a8b8c11b00853ac634c870923ed397e34c8709228a4b746edc0f306e134d634886b0961f16ec5874c0d848601844a9805b0dbe303457e8b032872333e3908cce981b08ac8b848c98f2a1bd469a425580e651a412a8eb084871e5403089530dbe30346ed837304ce016c4648e5f12da302450b8a4f15fa2b445818aeb0e4220441214e5f80c2254c6ed896d181225bc63c87d51bea369a464c5c10f220c9446484511cbe14eca2884d1228a47b432581ad0ca547b630789e1285d402e4208c79258e49dc5d44ddb8f2a2af455d8721181530364a98061181a37dc3ca896f18f22324a1c84571bea2a22464c96d18121f5c6d3900b12de31e46518421258e1bd44644c0d80c2303454f4ba189ea376c5d04c0d80c22aec4a98abd0e422a2c1d4879712da30243eb8451158225bc63c8db512a61b7c02d92690d4a083c14591b70836202425549f5951a0ea4550495380c2016c37f895313ea1a941168225234a14ec97889650b921e424facb0b15861b6437f805b153a0ca421086a516122a1c54e83b3041e22124a9c6ff00c2016c4fa86a5045a08948d2853b12a651ec4b3495380b627d437f86a5045a018411291a50a6601ec7a6853b0db247b419a947f127e254c53b8a7b127a51d453c4953844a08b437f91a50a6614ec19a8c0d07460edca4892e112a5303611686ff044a1e5ca4a8c0d0e3e1bac49c93a91aad525637f91a50a7634242289485292317246ab5485812e02641de9114a8eb17240c280ed09ea51d4069547f8b82355a8f6d1a50a7651fc8f6893f28b651ec49e493fa5a2391449f4f4d8b763d328f6d1ed29093d3607c8f4ca90b39144b5547f927651ee2e48e4493eb018436c89f527bd2326464899107ee1f5c14f8e6893eb018437f86d900b627d2121c4f512ea2df460688eb0d6e116422d8693048551d608189aca8d3081c039546388420ca41fb51438d26450aa03c177157527d60bb89f4a7eb0ecc1db8a5893eb27d454593d914e9436e11c90da93eb1c7c4fa53e996f20d5a9f3ca75075a2a7a02dc69700b54ede1d8814ca263108468e406181261a643849145226201849d8c187247f4ae47475131830e0cdc8fd940f082e1b948984061812648fc37a806115f62c045848b07159e4c8e39090f38f6a26142cb90f280c31bd40305131a45a19443c785c7082e104c15a845127d101863ca896f18f244c403052439b9a2c12898c7b522622a6c1d48aaea2631e5c4b78c790f6a)) (q (ReplayFast.packedGroup 6 0x1a92894c05b228a54da866c5eb274a1e843f64dbd866a0274238825f2251211614388452a6236f44228287219a170459f94fd0f22187c9ae941b1a362ffa866c8452a0a36f4143805b0db617fc9e250c7850e1fa43d0942c8bff1ff4a958d030fda1fa44ce847708ea1c7c3a68019002e4c1c8ef90cd124e25cc4b188db006e13d4197823b0b4a165c35b8dd31286252437c8c1918f2249443d90c71ad61a4434991cf0bfd4f163fe8d030fda1fa44ce847708ea1d349e1c019278936f614386db07860cd402d8eb11aae1a942e485c7044a4f0a422c2870db6016ca828255286a21145818aeb15a22a145858dbd155d50d62e08b3f286a506c3c8861f26ba346c30c40af867202ba422d505050e016ca9b8699228a1c2412a86db2a7a2c141c78aed15a62a1c558859707aa4b74422837101e629baa9ec28704aa54cc390805b2a6e54ee37a8e06aa730f5475855378d4a25c41168225234a14e4a9b93a91c8a0262a9bc7552a1154d66dd888f1e222b52a99cabd15ce4e5c5668aab08ae50c212ac6db00b60f0c19a8d571d6217242e386a504aa08940218bb0a9eb17041438b3f0f421fb43f494f51a2a0c1c6c055318ffa1fb43f4874d0fed54ae3fe87ed0fd211d423b874d2331549e3fe8246aa0b1b5c14354bf8c362cfaa55cd47021a0eaca5f8922a87f0804022543189ea32b287cd0f914f549b619a931928812cfe2e08b3f0c25484ea1f8ab4967f18444ac8b3e9e270e9454c4b3f8c96484c3294961821a0eac1c1428780c22eac03886df12c20a1c2e385c912ce1704574878f160e016c57d821f159e1a9427a8b3f0e3e1b8c1068db50462260c6dd86b6967f016c14385c700e20184a829430850f258402d8061050e493c59a864d0c9614cc59f874f2196062c0c0952a967f0184143864b0a66193459a924f12c2549c8a281812a5e432a143c0710dbe01844b082870e9a1d3c865871f160e016c0388b0115f652ac5678add1e262ba4287899d2836165c2d28abf1496284c4e98a9928520ca44c18985122221e47298d6b24da22ac349869105862cfa789c05b29563c4aa97c4750fe50a1e4b0807100c2541414390cb2a5b11dc3f9428780b6540c0308475050d54ae4b3807b0446415aa94c691102518f6412863d0e1e5152a93d4491d16432aa92c47508ee432aa91c71d04461a92a06c22b2819548632b94ec8323027c00f85350322194aa8fd07d0c9a0b64a8ec1ab00f525864b08bab00c1546e5518a891686296aa8cc6f716793cae3a68f2aa433160490c54fda49e53ae3b78f76a67f16ec7bb870b20ae4be61668b409e274be46c0876f0c9619340e98d9a92c3018402d80710dbe52aca7e874f0e9a48ac97c94eb00b601843a6874f00e21b7ca55922b25f2143c4ce879512de31e44b0806108ee016c03886df24561ee43da841b0dea49a4352821f05164694254853303d201ea4b0c96104563c4a97cc0610b823604a7a8f770a164cfc97c4f778a76493c7bb930ca95716ec91594aaaa2f1a4c52885f8a9d72b44575879512da3224a7554fd80b60184038950529fa143c4ce94310dbd3a2ea2c8e8b01310a1e36f831700b62d8c33581b3035a06e414384a90ca61b9493449618032005c4b054318fd21fcc23b8475092e124ca8585d30032005c34c9430a9fb01842e094fcaa0b028429c94e90de61ba415b820b0e1200842d08f271ac21432a81c65924a6451482b82cd0dd553f676894f508ea3602a74c5391331528e8a2950aa94311cc3f9522b8452415a8f9c3d1043a0dc28c5c1111a8544369cb94fd15552d8e2998b629d230f149a183988fef11d423b8cda8eeb0c74254464f80ee1574327471195be2bac6988a9a80e301843fb80712a0a018403887f70eea1c4439b86ff1d211dd63fb806100e2190c03087110eea1daca818e91a3e6528c37590cb056a52423fbc06100e21c4488686730cea19bc3fb879512da322437f8e91294253a23fbc0610db2016ca8a47118e221fda886c071221a018439b86ff23e6528c3758d09056a462ca489307002e22443ca896312e625b42d2922aa923120404b93f98b9252428c5c5c116ea36023fbc7f70ef1443603087370dfe1bac15692d880e3018403886750ce6545c1cbc7370dfe462c1cb86eb28b244349fc82b6aa2b16ec33787370dfe1bac4f49514aa2f1ffc0305515949227c2a86c22d24a62922038c06100e2016ca868060aa272ad49a58f87154554468308a7b075a2a92a87d04708424662a86c7370dfe542a9d2cc83117207549d2550b9eba5426375950792721a92a82ce831d2350143ba8e90a9a314e4a6855038eea3422a80c47708ea190c86554ff8e8a1faaa7ec32f124952de52194b71465228e31d88a2a9f72cb435a54f995762adc55993991a5953de24187eaa9eb19bc0ec81d51b36194aa79c3dd096153c672e92c6a9df11fc7bf8098a9db16ec32693a50be10e5e1cb86730b39462e03b918aa9d72bf49c18adea70314ec9c04f4d80ea3d32a74c01700364c1c44889732706258aa73c4770cea1fba4cec5c71339539608e8042a31714cc8c552818fca4a0432954e3909a4192a6bc2ad29ae2d044b254e1a89e22e2a6fcb370cba2d4c3e654dd8a66513aa6dc5a51ff1536654583b514b9535e1568648a9ab20943e0831d0955534e17e820704c93fe67da8ff8a9a3) (ReplayFast.packedGroup 6 0x2c1aa77c7872a2d30e62e08c388bff00742ff53f18ce24fc23e3c7c71e6d4cd62d38632a5b70d0499a520fa3d64b6a83bc34120ed10e621c920ea6f30e04088810f26f1230e7e488c296933f245a4506980ca41a21cbcd09072d53562dd950c93f3063c4fc4bf5807e2fd2970c3bd25c1255e1d88956829313e40a445ff868217fa936c3bd24d94bae8f594d4862702ac1894dd58afa37523e3c7c725d5311633b8c44a45f08ec9174b5786922d5a11ec69304793a462388e90a84311a4a10495392a63e2aa42c09b29094fb60ee93eca6b300849ac502980423b221c9c3290725404e8149012a92f1d3ca7753c1830e525a036c06d249d4e3619c938ca5b70b7496d51b58b7646d280fc3b3203d483e19a920ea37f12648df53b9877a4f0297ec57f2771480e19c92fca3a717a4901505b866e416a306c60d23a5473626391cca3d70b748f554fd968e20cc593823d101950fe194915f1be950d67d384dc847b1c9411e86b2a2371c8c5934d098dfe3422012d12d00494076383869f22361a827f4c707077e1a827f1d39715ce3fa453442ed85da2aa25a8c78516a21672778cef115a900967f183c9004a0f7c1ea85c1050e53f49f08791172e1dbc102822e9fc7009414387ab100e3f8c80e85c11aae53f49f08cff28694b861158b5f093e0a728d5d1f90456411614e8299062e09927f1d01d004a0a1c3d7861f0b82355c7f194fd0f22346c9ae8bfea03b009414387ab189a1ebc30f80510b8253f43c88b97040a40741a3943f140a125c14d9044a03b170406780cb169646aa012c287004a0f546269505203a0a1c01283d5189a54148fc92e115ca2b9c57692f7154a355c52085c712f14bde3908a031476270c55b8d1d1662108c2128991131e36ec63c87b50dea1bdc89786a1106e29ec1168dc520aa4c343488979016e204a970c287004a5414aa383d52a82552c863d0c72a7e0cd438f8d57170a171c97084e925ed431e1ea90c6aa9b36445bc554b850e0094a8295472a565502aa3c3d5189a551c570554984562d7aaa3cad915b6551639087d52a6b2644a9a8ac49aab16c46aa51f9844a47e2aa1d0b518b640cca7155358e4254d2aa0c287004a0f5462695052a634e2c5825505850e2f7c012500d8ab21a7a012c287004a42fc5dc87fd201a407657e8adf15d62c0c58585a520094036143802517721ff41e487af217e0dcc3c9900d15aa2adc5738a3b14062a4443f8aed130625f44c38b57115a30246c4919321de41ec45a88c10c4a04dc1dd8ac7203a165c4f2500d850e00945dc87fd217e541454a8a8f153a2a5c8068a8caa0b0a1c0128bb90ffa42fca9895051e5f3cbc55e5505aa0a2be46348acaaa0b5414143953daa7a1c84a9fc5a524ae1f52a9ecacd1bea4f144c1553195860ca44165505aa0a2ad26c7cd8f1be920b64168afeaa0b2b645708adb20471c8449fd0230fa900960128afd15be2bac2d29505160654c48028b0a804b0a1ca828025127e2ad455b952b158524fea828025127e2b945738aa515222bb43909130927f54140128287127e2b64a958afe927f54140128df7050e20b449f952b8b4a52d692b82e2927f2a3c56d84210e4224fa416c17704ce0e3c4ed8a1b15c22a745828df51306244441088791a6222ac3488693101a20b40268ad30b2e52d2792cf2515c100966fb82870ffa1fb43f487ab08ea11dc1d183e10e9a0092a82c287297d3c965478aa3242629846688dc11e490096a87801b1c9e4c1c00c801723a200944b954bfa97e53d637f869f0d424f745e354db8dfe1a7c35093dd045a08948d254bf8dfe1a7ca13c6a127ba08a410f91a4a78b223c9c1533f844a2e5a931c69f22374f74521d4831485431e61c8d56a14b083c852508b8366077a7f1d4fd28353f06107911a9d432c2ca6d8aea99f70b6403d4c39866a17242e3914b287e3a8207ec0c3035203f25bcc3250f162dec1b54a4392721bc249fcadf156a2b8468e8aa28bff04a490242878bfe44b414348a18b4a50c22ffc2870bfe228402d893f0b761e44a93933e8bff17fc55d8287114224fc54a86db1fc653d453f8ae516f22b642d28afd08420ca45218a0b139637d4845898301b6038c48888ad19f635e25bcd527074a2aa249fc2870bfe3f8ca828af90b2e2bf445094f500b6431c38f874d1ba6143c37a899d0d4a089449f48a18bfe2aec5bc88a1050d2de62ff8abb15fe2de45548457050e3f044c587d896f3541412a8286908b114493145ff850e2de461c884500b617fc2dd8791267f16ec3fe87ed0fd24e9423a84770e9a196400c9426a0eb0e941d88a5a8bff0a1c5bc95312a0a0a1c5bc8c390db6016c9e294f50bfe0a1a61cc2872a4e2de61438c39297e0a1c36d8845274e41d44228df7050e30e436d805b2a0a50640bb8e2f28e6504c3908a75153e2acc59f83a50476165c30f8dd314ba1bd45bc8956a0eb211461c85c1050e1b6c822ce2f208a0024a7e8791067e0d0449d5045a9fa411261cc2870db6016c42295052a5616ec83a9419267e30e43c8552b908a0a1c36d950502ee51cc79793d6a1eb1f5488b90f513214f862e0864d0c9625649f0547394aa2c12914c30304c944a658187211615433604f94728e231c445364845850e21142dd805b2252433402d884524a6415e1169056a253211402d8f4d2a0a44a28e7c22d2452))) (q (q (ReplayFast.packedGroup 6 0x4b449404f4f90fe275451e88909e7b0cac7dd4f2f961a13f25bfc405003635dc8ef91f516fd3c9637993bd250134d619e839889ef13dc69a4ea189ea3d4a746c69f0dea374a732c4d30a3d393e2698e1f8dae3aba6d1c67509021fb26cbc4d31d5d34760f286888ef31fd4a6f87789347120451e487f90fe0d140c789a2947b06345b38909813a19d4a4886378a7618da43fc74f0566525c3c6c53b0de5190e8a68934872f1f643ea84510e3e3dfa1c4c111291509563c6825515ba2ba457d8a990b4a0e5c58480610c860e24583884524ae246c48487d48c8709541cb8b0915d22afc3c68a9900c23fa456e85a515f62c1c7d08aad077a3a8443f439784aa2ba457d83971602190c56e4845983231e473a8d788c8713c456743978ffe1cdca738396877f1ffc1df86431d065494a7f43bf8ffe54043f643898e0e0efc7f4805b0d4909563c68025225a0e2412a8ad915ca2bf47328aff108a306463c8d790f6a134c37a869f0dae54da422c91b131e4194a3c88450fb109563c6838904aa44b451e8d1d15d63184a9e4d1d8f1a0e2451e8d971a3a28f470f8ab71b462ad270fca3d004a3d3c6798e1f15da2b9c3908e070dea3a7493a950916421bac29989390ba9387e8868da3804a3d3c67995312a661c84a958e0700b61bd4a844d978f1a35041c44d3b821a3cf2630c6d729b528f689680250ce619d43fe8e8d29f20094339867507aa313451e8d970ffa5434619805b1e4a2aac5408acd271208ec9c1891b123e31e45be87b50d6e1bd438f88a1aa161faa1c4c025152a2a2c5488a8f1b462a5c2788a8c84ab00941c48ad915ca2a542d2912d15fa399457f88a1217e0952450cabb15523e7ca3c43899c3e35041c48f2f156d0e268968c611a82228468e8b0b22521f544c8888f1b760e240818d3b1761347619a80251e9e33cc1ea8d1d15da2b9c39087d5131e31e43da87b90dea106caa283689a3b3474a98825584aa0f548634d1d84aa551a450d12d18c234745758adf161650e44504d1d98c200946a08f4f19e6393c51d8aed1386280c56a8ae7154a1c8468e8e07065e334421184250dea1bdc4c8883310f240f4a8481f1000e4bda727cc61004a35047a78cf3221a453c36d805b2a62393ca8487212a75453ea959530a21b2b8456d8aa32a6a33427d0c32f1f413fe648885d098c3009433986750ffa3184ab08d9707aa1ff4977950d0ffa30cc7278f2589e2459caab4e4fa21a2aac54093891286354a6cbc7fd07aa11cc942914f2229318601286750ce63c946cb8c612ab64c1c8ef944b2aad387e0128a8b1522368c54b8e4f153a1c843ea8991131e265463c8d89225a223c4888a8f1536387caa14e4f804a19cc33a87fd1c9e454c8234da39ff205dc36e8da29ff319cc33a955b208d3ed619c80989d43306463c954d124922864508ad098c331846bb840517613186241955890ff246c630478d8f1a2afc57d8ae915ba54fc43f8ea119e64f1438387191d3a49d49bf85269d43169455f89d306922eac583942913da3a844c143978ffe0e5a43fc78d1ff120b61e5933a8f1b54fc3c6912d105a2b9456c8abb0f0e2bf44f68df513062b2c488888f1af214442fc482d8f120d247da912d105a27dc55b89b7156a2b0c7d587d50e4252fc55e482d9f6a553c4168aed15ce2bac3908e0510fd20b63c38fb52a9e0d240bb95630f121b6c416953d8f0e40165859005160520b61a4953d1059558e5708adb0e421f544c8888f2931553e1a494be9db7108476d54bf8dae52fa6d1c80707be0c84777868303ba368aaa2c9390dd53ed633986750ffa3ed4a8687fd1d1a459c00b801b0032008c27895569f6b19d451e4ea19222223c5fa85f89d331e0c612ce990ef928f63fd83968f1b54fc51e8a0b15b2272c5728abb0b4a0ca47328aff1f6a21e43c68933131e260c6129517225a230c57e4e658ce619d444887fd22cd28f6a9f8349147a39947508aed15ce1c843ea898f18f230148968aea9d4328f479795451cca28f4896954f22523a82aa2ce65147a2b6caa28ae09ccb1ff433a86731cca55868b391989ccb19cc33a92ef0ffa3994a86d167260d399689685a50ffa553c3fb87eb0e3e558473254f999b61fdc8a952ef8ffa3a368b39552947b28f49cc94f9123642fc74689249b2f19cc33a955b233128f61a48719100e0ca451e950d25de543433986752ab64c1c2d28d9709ea555aa86c3e1100e3c940bb83210dba3bbc34181dd2a193c9633986752ab6554a51ec3490e32201c51e8f2525df4bbc5768aeb10fe27b40bb897d0b0e0c8436e8c0919f21e0a977c3292a9e4bbcab0c4f515a1557e6988a6ea99b53345374f25900e2b54792955da40e05da51ec6730cea556c98391d12aa628f48ef83c908e6445251eca3d08421c6466d555b88ea5562aa9c0170036554aaacc7fb29fd555e00b801b0032258aaaac3e31865554e00c8972aaa3007c0108346a937006419f93852935553e2d2943eaa9716bc27b8d96aa7f009456e8abf15f62ba4143953f203a4f12aa0c80d11be1a142a3859709b94f1650989d3160e108434986910f72260c4c389111b1235e4455880d11be1a142a393c509b954fe0128ff995ba3fe455f550d83d612c27fccae90b4a2beca1f8b072a1a2eac58487211ff1545e07185d0aa1b2ba42d2943f160e1c645805505a03a) (ReplayFast.packedGroup 6 0x6400b8a048f0b0c6c23787848c130f2408c8291004a19c433685c11aae1e44520833f1c8e182402d942b013211bc29d899d0c1e3e92304ce47023217043c8833f148244b46ab90bf07920a44012866d0f5e40dc30493dd24ea1c24746846f1f4b0e7c17e83050de5391e08c85c10f220cfc520912d217e0f2414880250cda3c3c36d860913c237a63aa8b851d1915d602380430c310a468968fa5023217043c893c91bd2391c1a28fad0cda19c4802829108d23a3400d87a7271d0a4608c8fa5225a17049e48de91c8e1e441a28fad0ce240141f08d1b052249cc02d87a70c2a1bb44ac942f12e215d415991b8a00b04647d2912d0b824f246f48e470f220d147d686710cda0cdc192829100a64014941845108d2477c98f94690036411c44890750476008c8d98da2a50704647d2912d0b824f246f48e470f220d147d686710cda4ae4148927314120acc04c84150a7618ec2ba4a098eaa006c504938f0f4212aa939c66d0b821e4419b83451c8e4f2481b8e8d27ba0acc93a85752373471c8a250058b82187c1f993a10dda016c307899c9f5b04642e08fad27c10a461489004a29f2a6c557832715362abc5368773874e371a148c1190b824f241ef82911f4a1e4478786db0ee60d1430f8e4700a24ae4822822900f6061c746909188d20acc20a4e8d8ce219b4a17931f19b6555c01184e90b2e46cc7465005823217049e482911f4a311c3c88807068a4f847238fad8cd6061c3298d9b0a76010a5aac3df0c3e3c3a148c3df10062d5421a826917d22094975831d05213e9694181188f8f200c3e382689957048c1e78cab205d3e8636e8ef49ae735cc20b4f9f825635da6f4c5c11c3e1bfc9ee94051bd2194c328942f19fd3d4e670869e8ee730cc36e8ef500a2170470f86ff0f224f74a0283430dd209943b9829a9e730f6c1f94ef587c60fca761c6db07b246aa75cc3cd18653a76336867100324fc269fc33d08f234fa6e1c65d104a2cdc73b4d0b8246342a655c5d3073927e60218045073915d62ba92950ca1057e7cf941682331e4c12a815f023211b43bc8fa08f0b12c425581b103dd0a46259846b237104660af879304aa44b41488f3507aa1e1485f8807284208b41128d091c3e1bfc9838cab0232025a3c2c15f0f2609541488ed514f62bb477a8e47154a4f948a9845114c60eac4fc429182be1e4c12a8a910f0a0a426d1cdc30fad09b613687b885232bb48968aeb1dea391c5528291295e368c2288a7b074a27e2148caed15ca2b9c3908343068a25e4a9d82909b47391c57694af1d86114423584690fb24c1c4c78539277a31e43da86f51d3a3eb2694cc0917c928f64038eb882bf1e4c12a912d147a3cd421783d502be1b5c85f8807189a508436b822d044a342470f86ff09a632ac9bd877b0e3e34a43ea8991122235e44b981192aa534a64b281192989057e51e83d50f26095419b842f06d63cd41168ed51a521ff4a16846d288e057c7d24d29947a0f543c98255066e10bc1b58f35045a089406a842f066e391c177807b0cce11442358469036e34a498f95530fb22d6c6b54d298a724ef43284a3d947a1e1636b8d090dfe53d440386d70642344c3c24a3da25a1e4c12a8d290ffa11b443f8f531b46275451e95530036005c79c80229a531e4c12a8ef51a522b644df8a370a2a2a3c56d8a7915c22a8c9a58721074a0c9c3ea92d11322117c22e8dbf1b764aac82a948b0d6d34a63c982551c8e4ae48968ef51a52272c5058a9515f22bfc5548afd064e3eac1cb87d90faa1144177834523662b2c1488dd9976e1bd48484d298f26095472392b91a5237641778edf064a0d149398a9d13b6286c5828965096a0a4437a8deb0f6a1a4c4c18987122236246bc88ab09e21a142a38fba9bb3401469485a50f26095477a845108d611a49398a9d13b6286c5298b0515622a1c98f8327074a08ec2b0837f1bb222dc4c18c19124a1ed478e89c111561a4434995189c8f391c8a752d19b861f62939cd290f260954968845124e6525494a8b66a4e734a49688451200a1e4c12a914f25720bbc192834525ee1bd414892ef013602644c69272a5ef37ac94586ab1c0d4bbe3c9825505221752968c5a50fb250c44c8898f132a24444478c791b12322c6b590650f6a2a3456680e301c21be44265295830e4512802d531200a34a2761c2b5043e391c76193aea29f1c24299914f277a49d2802c6db0b4a211492b891b0faa17e439093889c8f1c247234ec3a28a4ae47614d298b4a44b480242918a760a446944ef588ce0cf41e49261148220541cc80431dea525489dc4332289384e51e8909260d32ae271940127c927e6572823b15ce1f6439089911b7e36ec709837e8c9311f495a4401866e0ad489d93750e7200640c68417298e47ea099c5a5195504660c785c9066e027c08c813306ce192459484008267063c2e480d3026627e208cc0e90232034a89dc73b05664dd251ec87f00324ecc51e4401831e172419b92d727f2194c200853322754a0619b822523d148b603a822d173147f69168964a2a70f6c886514f8e1214cca4192750aea4dfc2968653031e4a528a6c6db07b248d2886c33723f647f41b5822d01e601ea863c70926e53fa635280070d413e8643f89d5147a4c1a7cfc64108293d4e43f8f4f09022244339874d29d214e43f486f31726)) (q (ReplayFast.packedGroup 6 0x1b433786730a1e267406794791b321e544ba8cfd296e11fc1708d7d0aaa25dc6c4896d19122df4729896f18f21d3c33a8bdb09ea34b43c386b504d648de37a9459246d09ae96387b71a0a40cc54b84230b2e356c290826b168952465db8abca917165c39187870b621a344e081c129f9366633a867310fe11b4a0080172aae006482393ef1b32008aa3cc06d1596373457c5237813216ec91b88b88acf0f041cd40bf8f2a25b4644897516fa33f427a8ead09da34b428c8f0d017e04443c3856729f53dee7bd8aaaa74b08fc6aa4f01863a3c026bdc5871af53fd62368fbd8ffe1fb27abc05302c9088e11186a0972b03dc1b849e98e8a1ffc18d8e988c6f2a542108afc88ff1fe47de406d80da11fc3378ff51dd216ec59a864d274a0754a1d929488ff1d1c337847f29a22dd4398406d93d23fd431b89e91dd201b43a385bb166a4e94284943b0d8127a62dd87910e8e18dc339867513d22e547ab8509291a50ec06288b89feb1d1c774925329d23fd4a2ec4770e6150ee34b80069feb11d47fa537f8ffe47825cac6730cea4dfc5ca84e528752cbe597801aa8970d0c7e25237a46e17aaa23c4e527921e441a280449bfb07ac6fe4b958cea19cc06782db0d4650ec93994d5045e50045ca89fd84a23f5a31bc5bb0f221d1c9e4887f068a4fc44fe94010c6d50ee3398675276550963fd8fde97171cf45c55421890650eaa02c4830fe5500633986750035121e243887f208e4fc6339874d29a14f866578f74a5af1c2c35051e5803e00841a38f40992303ac2f74b0f8c4216ec90a80f707b6533c31083db161e001c3d74c1b84760eac3da85f7930631e444785f71ee9033e3fe91e5019e478443488878036005c202801925ad21a63398868819f1ff48f280cf22ce00643398c90819f16ec3c891e50ffa306c0679167002e19cc4434c1ba3ca16ec60d8673013614d473f8d9e983716ec3c891e5257e1ff460d9167003622449f08c4712794f868ef92bf23a2006c8e48979021a0c941d5823b070622f443d95571b0a13d43c38d46983747943fe952708e60f2433787eb1e7e306a9e2c47307923e8a6c2c4f504760eac0868d851aa547963fe867523c923563a588d4a767142493953af972e40dc117807909d1332e12983cd19954e3e80284cb24e54df63a586f28323194c32581ad0321379e01282a91bce19d42408ee89e8b1ff42368d949bcf0aa40128de70cde19cc9bf8f4526f94dfe01080190a121d4c7b2537d8552379c012867310fe006c9bdc40525af011c5104f4590fe005a6f3c2a9004a11fc7a292f71bcd3d1601282a908fe17240c7942488ff11fc7fa4de79bce006491380249bcf0aa401280451bce4a547fa801a9bcf1d4428186c08c0f201c5dc42a98552181c0c681dd16ce517401286cd0552181c72b81dd031a2d9c59981d103b619c40128791068a3d1429d84bd25ae1314351869f206e45148f583df238e12a43718de6a5af4b5c363902909a20f7c2718f0f257219ac31284a9036e0a0c0b24ddd9bba1f52303c2a9004a181c2e385c90b823d1491386828c0f0aa401286cd26ea49cc34185050c0e50ca9bac57f0b061b029b9cae7272e17e299dc683265e49ca17dc2fb05ee1b0a180c2fd06021b0a6a2cd4515a94ca6570955f15d91c1615687050dd50aa699480250552489e29c874917252dce2be85791ad10aa65b99329277a489c3c882a901354ca65b9802508d64a5497bc6cd00494bbe2e385c900894a5693985d3171a1b0a913c5c9244d011602280470d8d2dce01292d727f24a545b94b2f8a062cba94ac7491efe3f3c28189fc96e72dcc01292d70d9a4a543849145295e061c8e3878f0dca194a96bc7c725a3200c6424b73804a4b445b9528396862a425b9d2d704d22dcc01287792506171c9778024a5af2dcc012924f25ae10c476f92ef808a011c36686c684d3200c13452eb803600642ba52d196e61d249278f7f01354a569fc8779234645f600d8019008e45f2941cf7f0e9600628bed32929192e1e5c3815f8cb64ab4412865d166e0ab40af4b87970e1e3c9be870d0a6645f43e74b878f22090c5c3870f0f9d3cc61e68f30a4e71b1c63586c0a00b15f42bc86c09f4b1b0c2c086c69d1b08ec3908da29cbf008481b4e478dfe50126f4d2dd088214cc38491a498c30ab48a286f0941339549d4490980a20a72232c32708c90b6e35182db0d3d1de63bc818d27f22d9c04b4779813a027c31b4609845a0dba08cc46d0fd9009608c82910cde00942e08779279221fc30489091b0118262e0879113aa102c5a54487813e2422148c291090e28f463086d729e9121e08c85c10f22182414880250ce219b47238e8d07aa19fc19d8de900b654dc8a2869908860dc40db944f0a7602642438a089bd304641488025225a18242e087911c8e3a3472f833b0cfe0f5433687af0c0e37a404c853b133a49d4271869d25ba0dc48e9944e9bd319b46f44e5f87aa0fcc02d8e5f2a6d3a36a0c947302ee0b8c34a8ab29c8f44b41928291004a04641ef8f0f0db6187c0288ec31c8e0c5c14d829d04620bf4182820f0dd61bd47468fa5200a108454e91b99b4e381a802cabb15862af47d6c7211c0d3e963db898312fa22b460482e315c229bc54e835981c20d62746cafd16162a6c5578a6d225250e41d38da29c8f19c43368487285e) (q (ReplayFast.packedGroup 6 0x28dc4ff8ad515b62b7c55a879512de25b44bb8ca318f2210459c8c891b123aac85a90c913c6096c85b84eb0bf218046aa81030b3a27841cf8a8f14f20e8c1098ba893c701b443f8ab50cde2b544df874f0cea19cc551832f12f213ac7b28a2128ce4ea411882fd14f21bac37983ad0dea14ec3238d4507064614a468103151e2696074945692f318047ba884c92cf07046d6489f8e0e426ca1d86a4889f12ac25892b925ba0b740d8844e8fdf25bc4bb8c791b121edc346841b1fa918de0e081391471167619a94208aab2b3474b93728a8f514c56d450d813a028494a8ee8890f227c671447f813e14e46cf424f849e4a8221bca6d230a29721dfcafd152a461455d4319a9023afc52c40c5818a3f120c8cb03152e108455e418b8c6e2aea093c1e31195033e2a3868480db033c09383bf00d902fe23a874f0fdd01b6067812706322afc03680bf050e16ec0c8809d031619649298657228a088c16d8b070d421394107822d0452259c54c8a8304be4b6c82983a51559062e927864b0c9a14cc0c0818b00f645141118966832316ec0c88b350e9a53a49294191819e049c5678b010b2e01b457d90cb13d22ba428784f5134a064432c9253228a51ba0c8c06d017e0c6414380cf024e432c3a78b850aaa2c1c55f8acf0b761934a768e8b09a6064437a851915322f3c9634319824e02fc06792d910fe4fc46cc82d39346432a0c8ce8b228a1a740c28fb52389049e05f806d019e049c39b807103220c6416986ff1a123abc9168b850d421bac6d88ce31d1624e2169c5bb013e0fec32c92530caa3384833859d0efe0b2c16a82d31682379404b43fba49e192c326853303023384a244319824e1cdc03680cf00e2064437f8d091a261a84375877f12720c644c64191817e3fd2093c0bf00da16ec4f1812707f60a1c0c88b3f086e02fc03685bb167e360468a8b351696275432c85e51d0e1234249836a886f027c63692530bc60b6a0c8c127017e0fec03689e3032210dc28785bb134a506a21bc287260e555c00b80191122006c27a80230b2e1e544ba8cfd0a32134ca7682db24a50fee09380bf25b210dc03c833708da0bba093c9e3017e01b42dd8487050e11fc1fd850d0e3e1d346c0879512de25d463c8e53024e25e2636d24f0c9a142c0e98bfe824f1d3403680bf050e36d4093497995a22c0c2cb875f0dea049e34f86a11f2e33d42728205024e025a2d0ccf50d3d14361fd806d090e02fc59f89e30b763b4423b8d81166a19642f194a287f7121c23f806d017e0a1c4f181910a1a1c7c2d089790f2a25bc4ba8c791c460fec3ca897519fa25bc63c81bd0e3e0a1c793879512ea33f4a5b896f18f251c43ca896f18f240cc4bb8d8912ea33f472988410b2e42d4636875f0dee2d1c4388e530b2e1d7c37a8cdd0d4213d41078a9117521a341da81e69e4f2adc55e84f50b2e39d428c4e2395a22bac5818de989ea165c66e497980da02fc4f1848708fe064428685a10a1e0a1c2dd8de9184226949a345a18e3e0a1c4489557002e006400d9307004613d43ca859719ba25d2286c487032211fc03680bf050e278ca50879512de31e4a96919919b6411c8ef950f258e25e48db4191817e01b42dd8b350a72064432a850d0b423c9a6f4ca9515762bf431b8aa9236e0ea463d8979841e388a243c9e3017e01b42dd92d91b3211b4218877927f23b7c9f884871122006c5bf9557075238fc6c089790f321c7ca4f4d998cae1c3c9f549e98e9e11d476849e3817e258e3a7952e8aab16ec32b952109ce547c84d40bf8ce601b406780bf1d061554580807113d1155606780bf159e165c0368afb1d0621fc55f866f15d213d4170919d160e292c50989d30b76155428c8c6909a62a6452492530c7236648b4455591e623c467e8c7919123c3449b90c90c021c8c4f1868c84d71a44aa540bf819e19bc03686750ce609ac39b80710ffe3bfc4f48e9923be500400b9557003222449838321124e236c05f84d32a2909ae337806d0cea19cca3c879512ea25b467e8b7d191209aca5b85552802005caab80191aee4c1c78888db0046324c27a8ead1a5a13b439191df0f0e16c408894fa8aab1e54135896f18f211fc6be855512c6494c31c87b51b331bd47c249638cde21fc3a780cf0cea19cc2dd8a4909ca3664a2c8963067603c42f686271bd24e4a6ccc55b228a1a7407c93e31f6a4f6a2aac66f019e51e423f8d7d0e9e09ac3ca896f18f201b42dd85551492494c31c87b5054e1bd437745558f2a25dc6c484d30aaa2f6e5db8ae68aab1e544ba8cfd296e2f6c75680bf0206324c7bd426b8cde51e43ca89771b1225b4644897516fa25bc63c86750ce6366423f826b2802466400b955700324c1c8238cdb1a0a40cc49388db006e008c7568d2d09da522c788426b9b3211fc3ca896f18f235f413583fb951a37d4559426b8cde51e46cc847f05c201b423a874f04d6540c91b426b8f2a25d467e94b71afa15544bb8d8912de231c63c84d309ca09ac4e18a0315ce2a4468290330b2e42d43468519168e13cc59381c3037e2f52135c79512ea33f4a5b855512ee36244b68c8916fa394c4b78c7917b613d47568f0d1a5a02fc28c81030f0e3dec35a823104d60e843ac83faa46f19bc067806d1b321e5423f8d7d0aaa25bc63c874f0ce6143c33a899d292a2a4491b92c6a92b) (ReplayFast.packedGroup 6 0x134c2eb448195fa37d454a443793461704036812117fe31b4a75850a87d701b43148b3e84ab01c431b81010b82090c23b8ee88487005c975410180e201b4121810104aa3ba43a387e908a20fac04f853911ea53a437986f51342460c10586c3003a188c5d58b0708e61b3c2498499026a014c3da8eb102da4fea1f5c24300e201b408082550c6e2672080c10113aa11cc08080710c6e090c3a689d508a21fa45d583eb050e124c24b843715d62adc5728aa5065e50742488a7b134a2a4221bc07104862eac080874d0c6e1fa44ea849709260fac14384510a7201b4a748f2b0de61bd449c89a123060a548fc8f8b0f320efc351896f12da134c60c8b391af2544a1f5c07104862eac08085390e9a027c03686371dd223d44348e2908a253a437986f50c9e124c2468499127226848c1807b0d861b247eb801d0416254c275862300a611fc09a8eb10f3205b42d18df712de25d44b68c1918f233f459c93452a3630145b7843714b104060368bab048618dc03881010fde11cc7de87f30e3e120457593070f2a25bc63c83eb1809120641e8287170e2d8c2d28cdb16061e544b7897518322df424083eb179d120634990550d661ac4542823109d612047484bcf95362df427b8e53142e275c93788ab1f4e37a47dd483d95be2ad4aa9879512de31e46fa8a8f07d7355c1de8567187104060368bab048618dc038899d050e04045e789c31476280c5758ab7260e2b945528477065e12447de8a9115ce1e544b7896d183231e459c87b90f6a432437a869f225e1a842698a7b2a22083c2e7823b07d61e1c41e903c979f01b41218bab179e01c431b899d020226741438b62979f01c43fb8fbd1af92e1e57e8b63908a341a080c9bf146e27fc56a8adf156a2a8caa98ad9037a11dc7de8adb0f2a25bc4ba896d18f22df464490c90cde1c8c080466f9dc613dc6aa866e933b3ba43a3945c92c7081c12e47ef9dd21d1c24287308903373c4ce42d3847609da121c63700e201b43f7824316c60b4a121c243219612045c347ef8c6e01c403687ef179e258c7098b638e9a14e45c993bd277e194c3b7818716c601ea5e7c37308fa27543bc8b7e94131d3471f496388da258a4f4cb630cd5258e3f7807127f21de4036863713d23d3c4ea87f32aa6477c00d80190e3e1cdc46d803700461e54937896f12ea134c60c8b7d1ad613dc77180d512c6416c82394af085e0dac384926892c70ea44b142438e9a090c3f447ef80e21fba121c53917264ef49df82430f820ab437749e99dd21d1c24087e90e6214e491394e91e49278e1008264934b30448fc826492f32aac1d48a9692c71e644b78c1912ee362484195411af121fe074940c8fdf1fe408c478384560f5c1b444f989f213022b3c3350acd19d61298fd68acf047c2b34673807e00ec8388a028cdf203408785fc8c8f00fc01d89ad140518de03889628bf32e64114807a8acb1d3ca02407180da19cc33a80712802101400b8019008e159451080248b3b1b34939456580e219cc33a8e830aca2244337930700da554c3ca896d19124e0caab456580e219cc33a80192802005c9bd41c5880a2882038c07100da00940e292a68aaf00ec6d643898daa23520e2c06d004a1d3c339866f06060bfc5108e150de501c643f866f00da11d45d5859d04aa07140388aeb0f2a25bc63c8c05077a28246ab41c590fe19bc036859d04aa2eac23a874f05c201c455b8aeb154a07143f78ae6838b0cbc50189c30f2a25bc4bb8ca318f2231c6c48eab0f6a42d434286890dea232c3758455037e0a7c1fe4071838a21fc337806d0b3a09545d584750e9e0e243ff831b00e2155c3be8783089e161c1d190250f310e261708d7d0f2a16944b7896d12ee328c60c8c891b123aac6b584c120ca435434286890aca18da11ac5a512de25b44928c890d2613041c49064838b21fc337806d0b3a09545d582e10c5626fc51b89ff15aa2b6456f8ab512f22b6c3ca864712de25d44b68ca3154631e44638b7d19123aac8648867046a13e445a81c50bfa168c2fc8d57151d17e6036887f156a37d456f41c5820607140e48c9317aa2a3a11ac9ff137e17e430087871aaa040c35a89e1046a29e24bcc06d10fe2eac56f859d0cde095423a874f0fdf1ffc18d80710efa1e0c37a85870fde1e52323c32f0f2a25bc4b68977194631e459c8c891b123aac85a90c912f213e445a811108aa17f49d283868b3b01b45d584750cde1d3c43f82e126fe16745098a4b15d22b745808b070c8e0dcc12d90b709d626944c189871222223c6c48d6b20e21a1434480b9038204e42c78dac934b50a419a94430f21191e0368add0cde2ba42d28a1305c22ab4323891b126641946c386850d1204442c78a391d5606847fc464790fe19bc3a7867318f21ed437a86eb28de0bf49868509144116769bf866f0b3a2b9c6e68ac68b3b16743a78647216e13ac65b84c08c8f1e542ce85a526fe2eac3a7887f05c219d4339896f12ea25b44bb8c1918f221047298bbd1912362464584c120ca43542758f651442519c9d4823105fa1bac37986f50a76191ca4689e30f6a419408185a516062abc5428d87022229b44f489a5153527a62d290d52a2e402446590690d1a145c51c49e399162af45608a9f27ce29d43db8685022245d490d88ca8b3b4dfc0368bab08ea19bc3a7887f137e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x101414d829707460f441e283dd041e411c8ef91d1064e371a443ca2111211d6e48786b68b3b3f347c7458d8b5a38da121d55704864c1c00c801700364994011858d1122167487a931e8b3b006400b801b24ca008c2c688910b2e090c983806d1f8636948b7458d910e4c7c00c801b002e499401191b30faa006400b801b24ca1a5401142438032005c00d80470b3a45f400c80170036090c36d893c84874f6c00c801b002e4ea44b980251f86169c12191df1122187c8e8955724ca008c49388db006e012c1d5823b0eb625a46079047064e038489b8c1f133624344898213174a2ce45de8cfd06fe09dc86d858c8eb7224412191df04764f6c30f91d10756555c02580190036005c9d48973004a3f0c932802311b62edc4ef89351266091463c82770eb61ed24efc5971ba61be437b804b0b4e2edc49a8933122220846dd892113a2173c2c59055222218b40ce80d909ae277a8bed3e70032006c00b93a912e64994011917d004a3f0c2d390e119b6495c626931f23661f529f5c911226d45f600b917ca7cf4f6c3d380170032006c9d483df07aa4eba4fcc473073d090e6bb84050032006c00b93a9008e0f244fc839f0f1e090c23986810b3a00929edc01b002e006437685c11f864ea44b993db24ca008c3fe8be917a647448239137183224cc9f1cbb72aad4f6e00d801700321bb42e080471aee1a0430b53bf87c21eaa932c6d7080a006c00c8017008230dc9328bdf208d30de36e8c36a4cb49941a4801900361b5c9d74d9d9b3a4aaa932d557100e3f4c8e880170032006c9d4930728d24efc8ef8047005e499444853c38dae1fc29dfca3d1aee10141e4839f08e620545d8942aa753186c2dc86eca74b49b44b5521d80ea0ab490e537b9666064c03b853d0dfe1ba29b9cd051d5643029aac5ef0ab23a124f1c9e3053931ce19a9234984b31cc17d874118494d1e30781db24e53d1e9ba8f4724e5471640191c499971b5419a8cca9aeb35d47e750778f160ed41aa505fa496141412986cf1f4a19d483b8045067e3acc82f8f9ea68b15641b7940f0bd21992986c0d501ee4be62e88ae0a5e30f3478751c3a3d606e48e152eba3d606e435291c38ab2131c8e1807aa5b716f427285f123d61a923d8c8070c420f8436b87b0a3fb4e048fe52a780da2a9c57887371dfd4a8651f806d14a549be63c8c190b4e1ee43da85cf059206942a5889aa49b02ec8884b638b72284433f87911c821bb427289a516c548de30d85c123de17b47bd8ff923aa19c471d5227931648665548e1b15613c9e7938ea0a1eb1c8487a51c58b7218845ff8b0f269e48542ac8668a33301d4334518b883637722e5c5cb123545d62e392ef04b23fda899c57b1c7d444e2e385c9008a09347fb51059042414284cc4eb24f141c63ec8be309810e3e1c7806d1d973b2c6d88ad4a0df3e1ca058384985730ac571505b98aa2e5a765cdb11d9540ae52e8ab714ea4e64a554c7385f631ca812c6d117bd40263128c669ff33dec67a809f23a93fd658591290fa913ce11d84f30e461ada7eac7b50f7215140cf926a9f8b087c84d4f8590063e127dad46500f53e9ea488ab29ef7186c2dc8f7a9f0b1b6c62a4f7ba2262e6a060c5b90bde03ec060801f1736426430a4c918c4216fc6484f658f961f343878ea69e9f45bc57b4f4d82464e8224cc351093240ba795caff156208ec1d2832714a6286c3da8dd3130636fc8998ab115fe08ec9554f2791e232248b74f25845a01ea768c2011fed2cae1a2944a8b1b0424082858d0a421d7627784f3165516363ae858d0d6654a44214ebf95620c9c1d182670692294c50d8a6f07ca1e94a0c83e715a6165c75f84eb09ea2bb471d85b90c2a076c8824ebf809608ec29088f1174a2ce491786b706fe04247704e978daa1eaa748c80316053a2e36a8cca9d072adc54f8a8b1e12297271fc1db0cf938a61bb924b08e22e32711c78f09a138563fc8477095919f633e806d0d05384e2ae86649bd301b40304de59b6217426e7c795160d36c62d385a515c5367e12883170535366613d86c69b032bc47c78ae69afb4b749aa807a9a8b1d547ad40d7876a0cb406b49658b7a16fc4b24d2b980a29bc56985cd07aa35047bc8b050f1e0cd49788ab109ca3d3450a8af7133e33762d6810d176e31b665785fc98230f547bc4c059ac6014c5ffc0f907b61884926816e97ab13c45764bcf8b4e2bda5d5c44510061f2a1f1c3e301452e1e383901d170e160435c875512b2520a5c3c6e90dd6132c4ac93dd0d9e1a94101898d265e17149ae4a1d8416287437585530de52d8e3c7906e969701b455c4b3f953e4b1c5444b3584121e3c7d286c30e961b8425e80188fc71f843f181de94134c1c44887ef1f86555c2d68d2d09ea165c66e891e93d301b4379820b1eb6460c050809d2055275630886150cee19e406580431aee1d3c50e49a5a28a1a941168225234a154403d49a3a5f24c324cec06d00c250ec8f7802492a7070c0e0838090d3117c8c5483d845a1a823f7c01b27851d16367912e8c6f08a45cc447f88fa1fb2080c1eb29e501c63a294f680db01b403881011a56009212ac4cb0a1104060388255020218dc90c8bab0b8201b45a58b3508fe06144f4463784aa01c450444378d961b021f5c33706d5095603881010c6e17041218bab1346095421b83ea8c9f) (ReplayFast.packedGroup 6 0x2c8a1c2c97311b600dc3c387890d261a441c1907310250cce12190cb021e4c7c3ca896d18121f5412190cb021e4c7c3ca896d1812006400d8017070a122c1998927006e35dc202872b0e5a210c22f8297852e25aa245d047008251a400d8019002e2d5c49d43858486432c087931f0f2a25b460487d9021e4c7c00d8019002e249c01b8451290a477c22e845f09390cce08787d9263d018612190cb008251a4087931f0f2a25b459c8c0912ea2df400d8019002e249c46d803709160eb411d881100c21e24193832f06660cc46e2904712761cb49d191d10aea204c421845f02120e122bac48b00c2090c865804128d208ec3ca897516fa1e2435a84ef89de555a030c24321960104a34810f263e1e544b68c09091620441d68061167225bc00d8019002e249c46d8037124a507475486930d221174267884310264c1c02094690486432c3ca801b002e00644b68b3904760eb41c180471aee041462c91d0899f3aa48a1849d9022210a245c01b002e00644b58041021e4c7c6bb840524da411c14b800912750a5e23391f5074101860878243002e006400d8061260e16bc2d890cb263e0104a34879512da3024408897516fa1e1c49388db0fb20a5caab4455989605da14bc4f51d5a1ad40e487d080c3090c865810f263e0104a34879512da30242d189771b1232cc65186a90032006c00b8047124e236c01b8d7718b215d4aab91d10d02012c1db87d51bf61f64030871f0e5a1fbc22890d726e60ae45c286ff00f61bac3c886a127820adc2018e0d045d043e00d8019002e0a5c4b48c0f0032006c00b810f12e601b47e185a70082090c8658e4d09a60a5c4b4870705de1a9429e8079045d0bbe3838bf2852f090c865804128d2006400d8017021e25cc3ca896d167225bc4908c7900da3f0c2d38d77080a1ee4177893b08aa0a5c8ef823b1f123e1a177c0190036005c087897300da3f0c12190cb008251a43ca896f18f21ee460c89d1034a1ed416488db124e169c726854b107625344198cd3106e238c4ba8b7d12422dfc31684b909ba1bec2798528821f467466d810f0036006400b82ef12d6115612190cb0f2a25bc63c8d770f72324ca8742ef8036005c00c893b0486432c3ca89771b1225b459c896f18f20104a3488db006e0eb411d8f8708aa114caab87b908462d22087c01b0032005c17780230486432c3ca89771b124f8a027c96d167208ec1d6897516fa1acc3c4838306fe072434886b720aa32245de8ba1021a043c528880d009e436a177c06d0082006c00c80170dfe1cdc4c087050d4a08bc236937a852f0e8c1d689f912d5057e60c90808083006c00c80170082057c76a893a82bf090c86584cf263e1e544b68c0905de33448ef40418486432c00d8019002e411c0208795075225b44b58c0905dd0106823815f0082090c865879912da302426787d5263d010612190cb099e4c7c3cc896d1672302417791df064e3c6c00d801700321cc44b7892f137221046518047124e010446d8037080a122c3f7832113be1c64448806119b61cac14b88b5041e0d4c21390bb2aad122e267931f0032006c00b91b282bf411c12190cb0f3225b460482ef23be0c9c00b8019003625bc42080411aee10148e8815f07ba106c1a98355041e0354149849d02c90bbe267931f0036006400b8be528c1057e00c801b002e0bbc4b4815f23a20f748238731125e090c86584cf263e1e644b68c09008210148be848b166224ec2088ec71c21122e267931f0032005c00d91d107ba122c8bec451099e4c7c1218c4121950bbe12190cb099e4c7c3cc896d18122f94267931f0486432c3cc896d1812006c00c801728c2477c17791c09d8f0c74166829285df006400d801728c2477c0af90470e6224bc267931f05de14fc29982432196006c00c80170f3225b46048ea912de31e478e89771b12249c46d80371c061ee437a84270dd2430438f925e82bf47441ee80170032006c8238731125e090c86584cf263e1e644b68c0912de31e48d89461140a3b1c8ef818702be3c74754917c82bf006c00c801712d2057c94651b1899e2f9498f4ec7a3a20f7400b80190036411c398892f0486432c267931f0f3225dc6c4896d181225bc63c803728c228148ef8ec719b63c7475487d920f61a2422e8a38a2fb25dc6c4896d1812006400d8017006e1f543ec82f31f993b1e20a878f02be3b1c3e747318486432c267931f0f3225b4604801b0032005c01b87d90faa1144179946123be3aa4668893b0e6247441ee917d12d210d4245c48b2366008a8bec9771b1225b4604896f18f23c747e6d07b14721a22398c24321961e644b68c091d521f643ea82f30e3e25dc6c4896f1832006400d8017124e236c01b91371a3a25cc39888912aae20446fd8d05116a1fbc419871719b6243e2138c7c910f169c60f44cf8486432c3ca84050032006c00b8047110e555c4b68c8912de21040368fc30486432c00c801b002e011c6bb916f260e133c8e88c5912e637343f783210db2243a267c96d191201b47e1916f260e25bc60c82430036006400b8137099e25cc31491370b4e1bb42e890470f1e03541159486899f25dc6c4801b0032005c2678bb70045133e19087ff12ee36244b78c790e6e3ebc66d87b50d0a1bd42674da58d9e1b1a4efc6d3236124f63698cd8921f006c00c80170082)) (q (ReplayFast.packedGroup 6 0x8a410f807b012e03bc2f686611616414c8cb8ebaa5272b4c56186f50e0e1bfc5858b05218a4b1a75dc3a714dd25964b28ebb043e1a8c2ed8ebf87be1eba75dcac30b760ca41a48a871d762c2c21091d90dea3afc351820f2526260c456835307460ec43d7862114dd4a4e3db8b0a9d7f1bfc58285db1d7e1eba8ecc69f0d42290c4c691cd0afa1baa75dc70721361a7c521898d239a15f475d493b86920f7c93685bb12ca49f449d8707161524ee1a4926d0b76259493e86ff160a1c2437a82b50f1e2a1c1f383c92572476476f8e790bb611a400b8ad30d4624ec7d28f2b8b2e3caa93ec2b50d3e47d48e691fea4db4f243c89037068a139404b4ebf869217343d4919707920f7c54394191d7e476457f896524cb511c81b4e5f9f4a1b1c7fb93c71cbd497e39c873b002d492652186a485d72b4c1758445225a2bdc2fa85a70b9a200c6238d4f15fe45bc48d8c191242173c31684d30a4a0bba6a7c6cd1a9e2f9a3a0c741153948ee8ef8790a44f0cdc20b520b88a24eb28fac6eb0afa1bc2431c74910c5154e37586f30aa614f28f3c5790de5477e2e285c3012d47663d487af0926126c76f51d1878a20528e0c0f5037217b28d9c62107b603dc0b551b18a0e4dd4967519795c2451e3109146a2fb24d4499891118f2274494f87b8964b173c37a8b24a2b30d1493e512b921a17425b0cb6122a9315e62b87ed232e19e633c80169e6f273456447c79006311a168cde70062198a0d6c41305a206b403d4269886a09a479b88030f8e1c34974512781de025a865d2b908251dce19387729feb3fd457e4ce5911e24447658de5293118161e191f9045636f419a920519ca04bc3028d5699af335c3da45ff8c3e1e9c30d80af0d9a1e8419a85ff1a7236f49028097045a1a6c302860b09a2436c865928521ff4bb425850dba99607ba865c53726312f0e2e38bc2a15f0ad4a6150818e5a11643eb4f49a1fe1ed223ac6911e9100de23b8475006d0c2600b825725261d2c18450738c2a4d1c3085047a28a40fe350869f045a139c03d4fef802e09749284fbfa6261ba48d1852f002d3ed69ba92729f131b3c91a4f5b8e8e236c5104ec781421d2481f4e459aee1b54763938d1976336c76a8e4499b7154c8508cda9c8b1c246bb8ec7271a1b5462e87fd0e0e01141e894092256035436a83890dea0cd47ad83630e3e305c2698051053a0c2c72285d7121a244c4888c091ca6260c5f987bf0f6a3efc3b14e4595b6151c3428e670ec532ee36a8c5d0ffa0e2402282a925de391404b8cbb0a7612f42ae930528113b1e22191449aef35dc8a24d998516366273cc46b082139c63a5801685ff460c17f8e1188d6005a6bbc44301e64d8a2e9d32f0d9235dc2e94daf8b92171c04b4d7783ba39e2687c71f1bf132ee00b938f22b132b65378ab115da2b841d7810d221131664018c5c813316b46564045808a026c2ad8c16812f025c04c4c0f960a2b4c35fd1691615026e1e88f7925ba3ed2022c6cf0089026604d8099002d01166078363067203e407b80f107a2011465d86bf18b1336e37086c09977156c62cc07b00a2343a35fc8d50f1e154c8ec84d10d7e014414c4c0f8d9e303c91d9408981f1e3c2df85bd290e0874022454d8a9a2c243ca87010dea25bc63c8bf38f6a2c2a2a6c54d0da61cd4905454d900a2c2c2a686f51743375c584454d8da60c842a687350efe3fbc360454d8e6a1c0c3bf854d0dd12dfe0c0865096cb094c369852a93c71b74310920700a2278c14d4b578b9a4e1c48890ae96471b449df4741871e2bb49948b6529991cfe3a0873f002d294639f87ff10324ac42bd925125a62e3a4efcb071bba2c224c0c7fd177125ce165832292d7513c893865092d30f04817494d8e622d2249dc20104b924be2d38dae924f1f645f18f8e91b7268437948918cea417c129924b171a07641ce85052685218633c8677006d1fbe32584bd26751f7e92994e08fa300ec01e92ab13e51cc63ea82f30fb11bee36a80088aeb2a842cb922689df1c1c3e4869f0ab232ea24ec485002d122e2ad85ea88770f0c1b5429790060a5a202c5eb0bda156c3334385855a3a9a1bcd2490d3d0cce60488dd0fbd0a5e21d83f0846b3fdc26686c684232cdc0e2c6991bb5011e3fe91671a2a006e8f382428033112c3e5401784224c7c00c801b002e011c01b81c51121084612190cb0f2a25b46048cf9002e006c00c80371122011ca46410f819e173a01bc24321960104a3480170036006401b8969181e411c1d9879b12da3024087931f0faa006400d8017006e25a4108893b086a043c98f872113521fba108c041002e006c00c803712d2303c823810f00124c7a01bc10f263e0104a3482432196006c00c80170f2a25b459c80371276122c9d28061875a08ec05840378486432c087931f0f2a25b460487d90032006c00b8d77080a0a5c087931f0486432c02094690f2a25b460487d50e5a006400d801700c225cc49388db075a00dc8848379046900de12190cb021e4c7c02094690f2a25b460488110faa1cb400d8019002e249c01b845f164e08ec1d68dfb06662ed442b806112e62ce44ba8b7d177a25bc46d83850d6a39c424e878b10c216a41c184fb022a012c980827704220c4a24ec24321960104a34879512de006400d801712e608ec4ba8b7d0d6a236c01b892509de) (ReplayFast.packedGroup 6 0x1e3c106869923e91bee36b8b16837f003c8ef878f079e06fc6858052837f187c2dc85c5079e3d32007c0470b72003c57085a323be170460f8e6d15ee29bc89b8c1912662fb2007c5a323be17042dc8047183e39b40078adb037e1c7c3908ad915ae168c7db8933124218b42928b9325aa2ad437d86c2837f1f6c7db400f8b46477c2e085b9008e307c736800f14ca17045648af10b2e168c6788b42801f168c8ef85c10b72011c60f8e6d1f0a07c47e281bf13ce287c4d38a69176e165c49a8933126e24444908e532a2e173c455862d09ae136c00741bf81c244dc48689171832302446e8865126618b43178fc90d0a1a245db8563037e283c54083b1009605340bb87311f263eca7e2ca5f226e243460c8c0912663f1282dc20f172d3f160bb83971f4d3e162dc85c31ea2477a736c1f1144e27bc4d78a9714b22a4c5478a8d153a165c5db8935126624dc48889211ca6173c2e8862d09ae136c06f80d9001f003c40689051cda20ca7a8c6db26ad39b616187270a51307e2dc8801008e477c2d18a3d0dae307c5478a9d1536495c1cb8e2e983f201c36b87ab0746170c82d820f217e16e440085a31cda29b456f8aaf064e307a736c5c10b72011c85f88070b861b5c82d820f0f560e8c74591df0b4639b47c292571ea20e5c52e4f85956a1bfc93e4f51a4ae307c1cb8df69d172b8457b8a6f03962ac2736ca3d02ed394622b8ffa855f0abc2348419248210426eac78f1d152f1e52c8a6f170f002452e4b2b8cee39b24d2d16b05a31d343a78016852f4e142838d6883970c9c44340c594ca2bbc56b8ac915262a9c0e58a7c80c73e14062806310061752096c6110c2a076c7a88e510d01018e062806310020a5c8dd87f50f461e845c380af23be1e446ab86110c2a0cec8ee40c580c61b3438388010c3616e47d787910fea03148f780c1142a0a5c4d240c58d9a13947bd80cb23920cfc105812d0de21bac04e8dd480c71c1c7c2909b05a22f1c30d85b90f5e1e441af8205018a2cac03191d8978f1c1c34f909b203a4f7414b8bc685a31c1c34f909b09ca0b427c2cf850db63f14383909b0d3e0b4627184c705a13f1636d8fc527dd43ee89b85a721f5503636d8ef500a23b0a7e2c6db22b23f1404b540594ce2d0c54a53ef9f0a407242fc33506764cbc764414f90be053a731c4f51cc634b279fc39b07323cfc00e825ea567005c08f84711f45489656485a71589484e53e85a714f1467e3c587870b5a2b2453e8a65154e36145775015954a16b45534f7195da16b457b4f57a4262b82069c0d3012d049656183291539010e0928042979f2f3c5704c999eae1892400c6d7100213ba4b3c7fd255d1e163f68477002d1d0e04e8784880f0cd41cd8c99039a436a038ca71076a295c1d48f8b074650142038a7d12ce29d40bb87ff08e61d0c53d807126122eca3a1c4730bea09bc5428e25233e1d0a137c5ad202a37d44c1897d111e23747c7826f0c5d259e7c58467074629c41da8a57067a40bc53d840714fa4b9c08192b2880f29c41da8a571f160e8c036817714ea0cf4233840702360e6a203c06d1f1629c40bb8a7508ce50147b884071d1e061c67093ee880f3dc40368a871f1629c40bb8a7508ce0e8c1da8a57067a40bc1d4841b257210d45428967080e45fa87cc77f093e1dea203c5330dea16ec036864b0ca212f43418583080e1bba4b3ca7b144627ac53c90f90f72260c4be89871222223c6048c9f1b1222ac832873112ce1a227b8ca7100da05dc53a8f8b067a119ca028f71150a0e8c1da8a57205e29ec54389eb281a19549128a78a81b3e2c0368177296229d20d6c55d23d606b27b8c8051ee14fbe76f938127dd50165408dcd14ed500699887eaa7f71bd48bf42cb867a12a49a282cb08214d1619e832305ea10423a1ceff0e7a1d0c71f8fa283f71a4c49281fb0d69227e3839011113e4d12982c44d00ea1c1c83e9011281e0ce49824ddb87ae376a9dfc3ab252708ec6d141278d12049c3424e139a924efa3e6c7cd1c261f2a744cd151a463a2400b4e33821a0eac7198d868bab4a4c2ea4209841235429fcc3e121c14f0627593c099773ce499f8cbb0e894fc66f083db27cf0cd424c41c5838a45129aec50526b94f8e485862ea67f008499f53db89c601ea1bcc11b06f2025a9e0c71f1f9d4efe715867e9adb1b6c6b653ad86724ea619d8096a74b03cc1e0836aa68b4d143e7538f8e0e1d129c6c0ed012d4dee38e883ca68f40dc6ba93af0a064f1a99dc0fd06d51676081859ca663160c33e53299e4a0da2983d1df1c814c1619b833b234a131c04b52ed8db601448d552e9835e4b4e25684b305f20c8a2eac70707e21f240dc807b05b24bac2ea42d194861c1c95682d10f9d4a7e36a8ef4a5271c343e4910597123aee2ac82ee8aef198c2af859f014215dc49c86ee949b441449a4345868a025a1aac3cb26610a960108ff68287261c6c489851ca6328c5378d3716122b4c582859700a216ec1aa83a3074e2ac40a186d51a2e094c1858fd70e3e0a920a1c88f104229bc57f84f502850d565378821115a2b0c210832906aa03542f884d30a46121e0a2868c84932b0c8a287090e160d242dd86f50c9a493c325848702e2061437086e50a72005c466809708a20924a0c4965958629344b28ac30b9a4bc455892930d3e1a8427384e5041e))) (q (q (ReplayFast.packedGroup 6 0x360478a810309d627e440a8c931d660e6c12d8abd152e1e3c1a08a0504de2c0c3fc8e251f8a3e747da8c2d03d6385208dc3c700b62c043ca896d18121bb4081811a8ddb20546148a548237016c580879512da322460483c70bea37e42fe86011b021c7c2d184eb0d8242dc3ec8d692876114408d88151896295208dc11f023632ba216c05b0bea188c58081ad03f62c142168aab04a63ca48d384ed82062c043ca8df912da1c7c6448efd27e510b60fd8b0500b610b4668899119461bb2216c4ed06e607ec58285cd00b62c0455e93a3152e0ea419386ed12de25b44bb884118122ce46448d8903fb21a402d8b01152e04dc5238a0f0e620394a3b8357058a37fc21688cf11a622d443b81fc81cb1cc48618dab01ca212c42788b510e607f2276c1fb160a2b3402d8b01148e283c4e786ed12de25b44bb8ca3108230246c48eab1d521cc46688d0521822af49d18a9707520c9c2138f2318f507ee0d68acd00b617d409b8a47139e01b457885ad233a2c0c27686ed12de25b44bb8ca303f631e44908c891b121ed43dc862f1b021a241648fb310ce42ea376c79516011556022874489db01b45788137155646b42398abd1d6e09bc54b41fb8b5a25bc4b68977194631e46448d891d561ee48d08d050d12108c7cd41ad959a4e2402d8b0115f204dc5238a0f139e06463ca896d191245bc578806d160a34b427686010f0e16c45f8879512ea25b45be8c090d6a1f643988b81039236b202dc1370aaa016c0c8861f15ce2be456d8acd004a2bc427a8f15123630646bc84db09ae223c49a891f16fa248409985a7141e273c88881fb033a02ec406886f035a022c85c41ad9242169c888862d03f602ec48041918322200c0c8805b22ba2f142ea41918aaa016c0128af1159a2be40d6891b032207d68b78ae6832306448a441ad9832155402d802515e22b6c58185a7148e273c0fa41919eca2c0c2aa805b004a2bc456d8acd15f20f840c886ed15ce048c40a8abd17d21b6c02993e702ed06465558b050aaa016c0128af115b62c0c2d38acd15f2291c4e786ed15ce064455e84570fb226444c7891103e906460d681908ddb291c4e784cf89ea1304099926f123506465558a9707c2155402d802515e22b6c58185a715f2291c4e781911502014c11d83a522b24e8408192ab116e30640fad26f0ba106b68928225260d047657c8acd1b7e223c955916f02063dec573405b83ea06b45558b11152e0c9c2aa8af90c422b345238a0f139e0f8495f8b050f5e1b6c272805b1502295457883a5099e2b9c2dc811d27921bb2267c23b09ea16b48b7875b1cc6248c447872d117e26442674b9181ea19642f641f583ea4b0c581470f8b7a197c753870f28aa0aac8fa853c83eb3f4c6b18b110f66014c2aa8c91035a188456691470f464afc0fa80d501ea2c1452a8b910b7247bc8a293c91f0a25c404b4b9195f22aac540823b152e2b9c27a91450d4a083c4c68ba70dd61e1c38f875a83eb26f40fa4b11835a188407b876d17222ffc2f7878f0b7a2c440114bff835a1db45c880f707b6188467d878f0672485460980970ab22ffc8e1837097ff089c1478bff00f533ee07b83db0c422e748a08b11044e025c26484e1238201ea5c8c33b04562e423b6c0f707b618840298bff1b1646cc0e6876d1d2204d419d84e7228233ec1b64e91a38a37823b6d1b307b618846c581cd19224d3c09a41ad8c423a4464881ad152e03dc7e585ef0b7a089401141ad86923a446488621079e1ebc86e8b050db6295419e84670eda45140d68ff2a1bb0f3c3108e729d2318841e78e730c420f3c3d7869b1f962a5c36d8b0500123a4455e4fcb81ee500a748c5550c420f3c3d786970db60cf4748876c9f2718843d7411d823a3dec6484f858cd215442ae86e9286e04b27b2c3e11ce51db619e83cf0aaa3d043b64b3d8c5e18b40ce84b916793a4600e811b24091db604b82b523ea1bac3aa876d1ca910f67b2843d16a63a9c3e445558aaa32ae1f08fca8aab32ac7c98555183224cc48689111f0a2c145738137141e2b6c9cb8e91191241946048eab0fb21cc464f8689039228e27fec3db1f9515561f085551f971884633455599562b9c56d8d791f0a200c56d8cab16062b9c3668845123624cc2aa4fc588e61fac35d8751266644527c9c7fd1f0b0f849334f4d88da12b266ad3471ffa397a655c61f194b0f846334b8d994a0d4a506c0210a0a35d22e9c3cf0246174c3c78cd523bd174e1e7861f1f962c6c2e9860f941a183a2e9c61f1636141c7e581dd19562e3419f83410ba5183e997860f1d650aa60ee929483232d5436d83df06922b6c5828a6901c243845818acd00a23d34578802505522af40c894710652260c13688ad074e0d64555820f21b93d3650789cf226e243460c8911181224cc4c186890f72078c213894c9d331b741ef90b3100e0c844f180a11d3139b630d8ebe87c718841f14cf18b82187c090916c90bf0ce442f4caf965e025a60fc3cd01452c461ec8b10962f141436043038d1a32bc6c342af8606098a106c1bf001e187c2dc85c10b8a477c1f0912107e60abc7c2805327420484366878f041a501a157c5b90b86477c7a8800f224206fc35483e107e617042dc861f0b8a477c3c7805327420484432820d855e098c00b82b5041921960bb941928e61f6e80c8ab2841b) (ReplayFast.packedGroup 6 0x417a0a0c06d0e0e0b140a093a70dea1c1c03682c50316008c366814107121f7c55a8a8b14ba1ed4070898312222d0c2eb85a307251f7e036814102ed0e4e610903887134e9c1c9838902ee2a7a1c9cac315c229bc5438a9d076203841c9438982ee504c3ef8a8b0f6a03844c18309922222b42eb90a50ee5050637a8707058a1bfc011818b0e161b341f691450712090c0c082fb0c4a4d642e08d610ce20c947bb86530c9a2e5c04b93430dc206cc10780cb210e077c118845102822b7c54d8aaf14da453c1d38c5282831ed44c188ad06121ed44c38d89130636fc1bf838702820efe5348bb714bd05061d38141152e339c5464309953e2a2452d8aa308420d6217dc3df0145062e0c5804100da0b149ef818b00461c1c37f82c50e161b341df83ed252a090c18082fb26fa0c2429d93ae87db14e43a488db1f490efe02d806d19e24e9c9eb817728262acc18bc84520f1062e020802300da1c1c37f82c50e161bd418b83bf13ae2c2c50b8b0715822b7c5aa832926b22bac1c483ed0486062ca1c909c8ebf45140c08b7f0c9a1b8497e8fce87db14e476343bf80da1bfc37a87b5130e36245f686f5058a1bfc3da89871b1225f46048137228a06641df8ab515b627fc2a3919321de488c4f243bf8dea1bfc3da89871b120fb437a86ff0f6a261c6c4898312221b3c5aa805b2226316c3c88325218a2b1c945868517ea37aa18bca9715361ed48628a8c80831c1c37a80411bae2a6a020c06d0e0e1bfc3c9880900460b148a288c916162b0456f93a706521b3c0a1924b06ee23542c08041031629b471481e9078a434c5c1418ba49613ac12983cb11222bac838845106a9050e5608b0b28722abc1d4879912da302459c87d71f0e1c7c1188fd6804701b438386ff058a451438486f500460c5c0a181990dea062c1df875f0ec337ec54e475f8f2a25dc659896d181225d4729896f18f21ed45858a1715822b7c89490ef23261d7c5368329076a00045c1841d11950efe5338a95076a0efa0c5c6f50ec22bf40c5917e8ec31bd43b08873158653c454e48738ec21e4c40486f5199e114443983a31c0521ce37a81ed089e12b4185841b1d891d863c988090dea2c2c89493a70f2a25d44b68e5318121d843eb830b07ba1144227431782860c5c0368afd1bf62c2a18bc31715762a2c43988d714b921ce2dd806d172218744b2431780da53c454e8dfb1529092669b8a6682872c0c4398abc804701b438386ff058a1c2c37a814316062c145808abd152e0a4496385bb0dda25f460482e318422904011414380da1c1c16291450286092403685bb1722188430e8acf16122bec87a8ae88287050c0368707058a09260128b0716122afc57d90231531050e03687070dfe0b1438586f524a61bb41248143160e2c2455f8afb15321c8470292c68287050c30d8e9d1f29050e036814315762bf457f8a950316002494b845108ae0f7c55492b51482025a0a1c06d062e50645618b0b15da2a74963814313050c5e03688cd11a62592124c70b058a1bb4929806d0e0e1bfc8a2870901420c5c285890119e60924475cb0b15fa23368948aeb15a254f488b88ea849316ec38582c50dda45149298c83030a025c610817100da1bd41248abb15fe2a5455484571199092638582c524a601b437a896511a6092454e496595862acc87a8ab6920316ec30d936d246e3084a2f48d38e421f544c7899318f2394c9638d5d15190c5e37a8809160e2c2455f8afb27be2a6439092c712fa0c5c6048b310fae2ab422883c5089d233e37688778b76284433f809690e753c454b4869830a025a425d1f9271a0daa3efcb8714b11bb62dd853b09ca1f7a28bcb0715322c2455f8c1515590e2e4b28a9c858b0b143768de6858b1bfc37a82c50a2e2c043da838b130d145e1628517228a1c24425806d0dea45dc9d893cd109f32543ec484b8dfe4514383806d10120b140c386f508a2212c20d841508261b943c786511c060e8c137484ba7f60b12376d145030e1c2c37642c58a2e1c1c37f9145030e1c2c3848b03160e0b1456f86ed8b76494c328853b0c130d143c842c5942e01b45858a9b13ae066430493b1155e0ea43cc896f12da25dc4208c091672362487583270d121a144a9858f11960b143b98a388c13061c304923f155d182650b806d1616066419383a917061e644b6897718122ce46c490eb0d121a144a9858f1471145e8a281870e161c248fd8609215e1b9428b86531786172404b4517a28a061c38491fb215e0cdc6b98b290a2e005a304d0c72949145e19b93bd0f2110b62f4860924a50d161a1834485f30f4c886426f8aba12b425581b305ae01ea0fec9991eb5044617c92fe81cb016c58085f5026e291c50789cf159a188c2e6842d1502046c1d6879f12de25b44bb8ca318f221046048c891b1207f4581811100da2c146688ea90e622af49b980e527462a5c193821706ad04462fa8137148e273c6c08d050f6a044475587b90d120b247cd41fd9502016c58083ad0f3e25dc6c4896d19122ce4604896f10820dcc2e687b31f5e1fe45828cd1157a4e8c54b832703f906461d6897512da013c5be8b39191248bc6a981110f0e1e248a185171e36210a08dcacd00b62c0409b8a47141e273c08d8af92712064208dcaab078e016c58085f5026e1e5408d896d160a3224036847315e2)) (q (ReplayFast.packedGroup 6 0x27420886f30d021e3c68d85251b363b2c7b68741038a06c60d88aea838b3d24703872115dd047637f8451026a03b438591450e1207b408e81c505232194a0341c587c24ae425492d306460bd43d084150cce4d9a08ec3e1228a07b402980fb08a21c1c011813501da1c2c38486ff07e6198c765811d257207142548efb06460bd4904411d9eae5064a5a93a681f704d438380ed0dfe1bd407d94190522476a07dc6ff026a03b401187070dea03ec5818b0b15fa44a476e8ad081f70f9c0b180fb152e369c76e8a8c81f703ec540916914ed03ee19d8af900b62aac578823b20ea3db43da91590b72186c4c1811d01f50cee8b48fad1595058e5828a9d150e3cac5694161864e0e9494940958d462e5c04a8e60826b11f409a83ed0e0e008c0b087d301da1c2c37f86f50ffa459c73986e1008e0c8c1f086ab071e39ec20d84890fd61c7c0b1833b02863a6c3de447d808e1c2c38486ff08f91d7e9d784c9206d04d602383ed02c21c2c8a287090dfe04d423ec7fd22ce0c8c23e46ed95fa2bac2788ad0826b18943fe916703da0f84370832325a612c40da84771932005c09a801d14491b863fe91670fd21fb43a6847704851aae8b39063002e4cc4512857b1c5627a43c8447d8ffa39fc4b392b920c64cc21f6c3ed0ffa3a221f6c68302c21c2c38487070dfe18941e787fd22ce11cc191844e82c345140b083ed1f2e16e430d833f0682285427291c887db058435586210dc21e3c2df85bd012e1bb44c087a10f4e0fb43f487eb229604bca4d857b08fa4b52376c74f0e9a4e144c087a10f4e3cfc3f646e18d560584076870b1cae1e446108341012e139481b87a10dda1d34370850f1fe11bb64f487eb0a6e4cf2355c1610d071ff45f745f79a5a2b221f6c09d090a1fac3f987a31e7d06c65818afd15ea2a145688f2714d905863fe816082cf2ddc098416181da008c8a287070dfe1bd41f6805302c21fb43f5871f0e9a1b8c37093310a1e38fc0eb81d11fe2058c0b38f6d067606c41a28418867743cc56341b1a1e62b2c5468a5f15662a8453b8421074a08ec2fb87b682cf03d4310816682c72bf457a8aaf150a2bac56884f5047616b43ad4161a28a0fb4076870b0e0e1bfc22892bf08da459c23b80170e9a1fa42bd8f6d13d21bcc3c8829f0b46058454d8afd155e2a145758a6d005e2b420b0c161156e2a446348ac682c3050c48d888f118e24d45db8a8d28c62aca0a1c2ed293a17f4696810d14bd03b60a18337066a03b4011870b228a1bfc0d883d91d8608ac9768f0f1ada1b6ca06816302b205841b88d630d4606ac9ee89e90e3e1d3c3a687e3141106c60a183390676025c3c780ed0e16451437f81b101f213942f891eb03660f543fe92d28363050c19d833501da1a0c1ed8053036231320e2c1bb26de05920d8c6ab07b6451407981c503624d9c0b287a113891aae1ed914501e6187c1f9816f03620712341c0ed0c0b011c2a045c993061aac76c45418c4a50b228bc22525023dfc9da8262828754e41ea81430f221ebc8fc91df0c4a0e4e5088f41012d050e3858709283d03b60a183370e12454c8fd870700461c2c8a286ff0dea30441ea8919015e0dac0768667012e105c20986e50dc6114417f80af066e453472084cd23be19ec2c2858707262bfc5588bf3150e29bc576823b075617da1c9c84f0fb22bf456f8aeb14da264489490ab1e41050e38391450e121bfc37a839301f234ac6089409066a3014148814287db186c2dc8c550d2e28521c9c3ed06720cec04b84b5066a0c9438380230dfe0e4c4eb8b031616285c5608afd15be2bd455787210b4e2cc44c8898f132a244443c89211b1218bc3168bb70d0a17442e78693017615047dd43938e124b741ea83ed066a0c9401186ff0dea145c34c837101aa0e4a28bc7b5130625f460482e30a2d04ee11d813a8a2f244496e83d5160a2f3c57f8ab115c2174406a940906e22a1c107823b027629bc79c938a827736fc12283ab04ea04ec1c143ed8e0e008c38591450e121bfc37a914d07aa3ac48fb92dd283e0dac06a80ed0c0a050c1c9c7b5130624441488bcf25f10a463da897d030b3024171414396162b0457e8a8514da50e4557832f22524efa088cb0316162bac57e8af50b1a2b42020c4b3022212b2011c70b00da0b1401181430082233c14840418286008c162806d0e16451437f80410d9a233ca3d83ed1c8a0f5463391f925de025c6ab853b030a1fbc31280531e761a0c0e881b702c9050e01187090286355c2e485c7012e08949ce434788a212b20a1c14300da0b1437a88c916122afc5568c9519a106162e38f76828701b40118707058a2c2c5838ac1155e050c87e40418b8201020a1c3af075a29b46bb8a848083010429d8f770a0a50bc077c89926f901066b0867f2751008e0368707058a1c2c01180410b761bb40a080ef07262c1c9d38143153503be01180410b761c2c16286ed0282494c03691450d9a1e441f68b35068e06140778ce30bda4db43af868287271c1c02085bb0e160b14376814100da1bfc37a83930a2e1f7c9e6879512de25b463c8c0919a22cfa3efc799230a25b454e811715110e4e55e8abf0317373455941419482308404b404180461c1c16286f50082062c0a08b07157e2a6456e8a6b08420ca40708d8f13622ba41d883a715062ab41c4c6cf1c52) (q (ReplayFast.packedGroup 6 0x259627582311d0521ce366901c8d0f4eb43c84683976e24d4499891118f224844b843518d062af485f8687004a2ae455a88070dae0d4452e8d410f562a2c6fb83a3110e21c610793c28d071a1c55d887106a225943128683153e2aec5598871156e13d43438ab5004a2ae42d38a5d00a2351c59f891b0db621cc1ef8ec3108241145458b4b841e1dca59fcab314ba29d40258ab709ea28bc4fb823b0756502c9178d472056216c48f90d71dc23bb2438cab3157640640238ac28d0f2aec59f8a750d0e42fc55e8351156629742cb88710c361a0c5618721163d21c64388ab2965f16ec6ab468795660d4452e8b2f157a2cfc53a8abb0d0e186c438cab712ca3c9c5a5468790e22acc5978abd0b2e50b456186850d0e0b8a438cabb167e29d454f8b2f157a2a2c438835114ba0e9411d8ab312ca165c30d80c109a63dec5bbd05102064ffc4784871a57e2acc59f8a75153e2a2c55d8a5d005e21c2597cb2f1a822a2a597c6d715762cfc53a8a9f100e315455b8b2f16b718847e34b3f87be30cc40386db18ca2adc84f85f5157a259455d4b3d8ff6481a59acd6f22dd2cbe52e802f15652c4640387a89483040c7d14871808e2ada1a8c3e106a21f6e36b8bcc86a32aec55e8351156a1f6c5619121156e13c45594351957a04dc55d89b7145e4afc6b18ac314ea2acc02989650e42165c98e8e9115822a2c87987d51e42377437b86f9132207840d18b471b7e0d444388a9f1bee079c1d289529423290c7f44a09956645bc55b4a0581e21e424f4c657273d149e59b852693cb1bd401289d58d9a498c7f449c5a75a0dba4d8c531234925c64db85a70ba21ee40d285cf0f6a152c51782c91066334c433862d0972169c317862d249a05e4045852892d72e642218dda92d32f74112819481bf037c6db49558f3225bc63c8c350a961ed24a7cc1924de27424a0c32d01b60d5a49dc045225d24ae021817d01a5144628885ce92331fd43f5490184b2236e0ca879091a7165c58148cf80522cf2466c06d13a923263c49142828717d40a1489980da47f243fc06d29ad21e6036897083fb1d1c0fe487380423d42150c32f054121963c7896a8fdf409472247df8b8245d23dec5c122251e9e19f8d0a8e1f16ec5c8434186821c3a3afc3352749171e2e38b2e8e8316ec61c463d866a25a22dfc7470dd10d0631e8dae832b16f41a040f1867e065204bc0f1012d060e0c1809682fb05f404b41898312025a094c129012d039e073809681d703ac04b40e981d2025a0c7c18f012d034606880968197032c04b40c7818e025a1a0c5bf012d030e0618096832b0d0404b40cd819a025a05bc0b7012d007e00f81948327007c0c94197803e065a098c01f0261007600e8192825f0074097471187922242376c5c51aad1afe542930115a11a5e5368a85196a2b42242c3350b8a25a40918d49090a120c99b894f211a19fc12f887f012d18368a291f48b8b1e3c4a0812b0b8a048c30685c30f1e11cc3f9874d288115960768707160e1e544bb8d890e0e1bfc810433b919a2c2a0fac0a1013a19f42b240ed8dea1bfc383802301da04d4088811d07be427c0fa823306761bb456f41f59d9604dc34b87b512fa30240fa8adb15c2386c56c46978e222d6c7fa41f59306255448890ab2505047608881350db603b401187070dfe3bd408e8a9b15ea2b7c5369137121a30240238ff4823b04d437a86ff004603b408880470db63bd43da8983130a261c4888e531b123edc08e8a9d15ee44dc537411d877e04744e880e12371044609a86db1cda04d46b181350db6008c38386ff0dea07d44c0811106770cec57c8af1159a2b9c944916e86771ed44be89871812362434285971596386c56941f58dfe1c1c011813507be427c08886f509121ed44c1888f03ea2bb47b894cc83eb1bfc37a833b15f207d4566448995e22bdc57783ed959243d4571438b92760e2a0d3ca9300122ae209ac6ff0e12451409a80fb01fe0714076870b0792069c1f685b90c36285434b87ae87db05dca03896514a903fe07d8707026a03b438591450e121bfc07f93a7034f0f24233923f2572069c9a284a881ff071407686ff0dea46e40e286ff0dea03fc56d8ad926462b1207fc6ff00a6071407d8023228a1bd407f423380b629a207fc7b5130626144888e5301fe03844e8811c81ff1ed44c38d89130a394c1df805b01fe260c4888199079e08cc0f6816f064703544e84233930e36244be8c091306223c30f87d90ce61f54179895520f63a9451c41c58e0e04d437f86f5181d06c635f8b0482c71bd435f416194fa3a3457740fb81f604d438380ed0dfe058c5858a9b15fa2abc542912902c1058e09a87070dfe03ec07686f502ee213c0b1411d95e203fe5778233159103ee09a8707004603b438591450e121bfc37a845101f604741f6866302ee0a4495c8edf038a40dc9d7875f27ba007c26280ff02c6122419184a903761e9449586150f2206c420786f30d571c7c70344898dea07844aa87b508fb2c0c57e901915a1058e0b18b0a86471c2c38486ff25723b7c25790370646459417a93dd0de50fb608e80fb08a204d407680230e16451438487070dfe1a5c14892b90dea07147a181a703d2104c904834505661b941218e230a023b2c7b6874103621ed470389830e422444a028ad8838b0c8c8b282f50142) (ReplayFast.packedGroup 6 0xb244a645b38c36187c005892d0bea16cc5708bcf09b6158e5db8935126624444108c7912421ee43da82c90ac516ce2cb8685126a24cc4988911104231e44908c090f721ed416486f70ac616cc90985a70faa137c390872711be239c8714563883600b4317862d033e12e42b18a3710a5158e2cb913713a2035421d8a2714e2019c02589050a4215a4294400b959a48945628a5f0016158c49a8933122231e489b89d10f722a343eec0d50bb1158e2b18911226e274454680d50876106c3dc897d11ba033a2b1c929019d002e49689fb159a26ec5198ad3244a2b1452f85cf121a30644888c0911ba24cc4c18eab222218b434292450f721ed482e85630eb20b2441987dd10ce334c7f58529001605e2496c92d14c2151c53c8a4d1f6d28065008934925b169c2e7890d122630644888c0919fa24cc4c183bf0f721ed4164894d150e24b4582494da48a2edc50789cf1299033e3168685176e033c25c85631f71183e6b092f710bd176620d843a89db1cd437541fb9baa2cfa08dc05b078e046c5738d5902463f642bf8bcd012640bc307833f19ea25640fd86df206d07ee6ac8fd90afe2f341e3902f01e20cfc307812325ce27847c08d448237016c58083c703f62bc40368b05023606b412984ec82370dcc08d41fb86e6046c02d8b01159a16b42ec8af9078e094c0fd8b0509db3ca4276839e80831114020836898a7186c36680c0987325a41168c8d0bde0dac27293ac92d30db44b48370977737cc6f344018b764f9420085330e0619543289381031d1d063a08790938b0434275921f1c7910ee19a843a92d34b6c9d6466192d2112e753844b0cc125a64b48bbb166e03e422685f10d3a13944e24bbb98722eec35283670f9d30e64b485f11777139ca2846618cc23a9c59b822d17760dbc61ad3ad185313943524bbb9d4e08b43308b370bd21a921adcbbb06b530567f08f8e8b1316243424c1382ee379c04a4c1195e208cc89b8a968a2f0cdc3c891df044a0ad428b8f670c1a1d52607c1b508291c96392911a8bab46ec2ea4c05a0ea29641d58a8897ff403c72f4bfd94ca038456b4bf1a2c202523a1c6d1100e0f243a193c52a4e3bfc2c18e3e97db03a48b8816a96570f048a046798c36396233bc6770cf1006eaad8b2b0035191620d864497bb19c4336801685430a846e08cd096330f2c0918b1925be14140784bd1900e3f7a5e6c46f08e2005a049c33501252f1698c863c97871ffc39e92ae819303240e9801c819303240e981929763109c79187b6974f1b3c6f44b919516025455f8a9f1bee46a24f2c72b17f921861d487df885231f2341c6d30642177e2b8877e86a300dc43087ec812b0d443668095153e279456087df0bc22af455985df0d062ad23efcab90fbe2da6011814113461a824f2c3510d9a177c80e409586a21b3404a41e5976e2aca04ac09503ca317204ac5df156a2e4452e8095156e502c9cc8b69151507965c8809528162adc2ef8ab510062b048328845123502561b985e1157a0d445598597012a2b0462c87c7141a2e9a04ac35103ca0f7c84f8ac313ca1b0438f80952a761d1204ac35113ca1b1c11886c10e3e07941ef909f15862e442f08abd1566165c52e83730bbe2ad45458df701c20e9c6d1826d08a2106c5d886a30d42156c04a4bb1841e36643b984a9116207846e449e586a207945c88a5d06e6177c55a8505172e083c1158a8b1bee0e9c3b98887115a2ae44c189e50f6907962f08abd06a22e4455985970bbe29741b989b7145e29d4506804b174e0d2499f8d7509d614844798cfd18f224dc82e87b90f6a1a3c0f2926a974f0d442ef8b97041e2e4452e8ab314ea012c55a8a8b275e1dcc10088af0d8e33f48034b9197224fe45604b918bc22af42ef8ab507c22acc1f98597156e25964228cee8bc325942f04971900e353a4b2c3510da20f845e645e194ba25944c185df156a0d443688bdf151603844008ac10f6a1bd44b8891711660d443688bdf1516177c55a90bf0bc21a824b8c5df156a175c269869e92cb177c55a83510da22f7c54580e1122222b42eb84d3217e1a8c2f0cb4b153d177e2f085df06a21b344b28abd17220f7c6438c6515862acc4b885970d0a19d464089309723259455e83510d9a178452e85df14ea2acc5c8804b0b2e0f246328e5f0d0a096449a90371042437a5c8cab3153e259455e83510d9a178452e8b91158601b43fe8ab918aa337455b4b9195662af42cb85e114ba29d402583510d9a177c4b885b90c3646c48398b8789d6456a4b2c3510d9a177c40390bf17a231544b245f38ffa4a922f0ccab06a1177e1a885df0bc20f8c3b645e187aa0d445599025157a165c52e85df153e178453a86d523e2186c55b85f315861a1449a8931111e30247ba87d509d63b922f9cc8706a1178652e85df153e099c1a88ab3204a2af42cb86cd18ca47e47648ab709d64f8434245df8bbe17cc2f08d56970739ac82845f38786177c19a836b09ce4b722efc3c306a22e0c3108fdd01ee17cc2ef85ee97070d445c1861b03b307640ca8d5683b30f0c19a825903b12e0e1a883c306f62e0c6ab85df866a177c4808ea306d52e0e1e1833523de17ac0ca890103b30e645d8812f83b204ba4b2c3510da2188466c89650a552e063109290967f0504927853b26ea12f433e4971a02e0d4438f86c10d86))))) (q (q (q (ReplayFast.packedGroup 6 0x19b48018cfe8e3b50ec16cc8250e3a088c0368fe91b864dec16c887f90fe50625e5c6cb1bd12ea61a58e3896e306345b84ba19a12391c00b846b17072ca43bc4b7f8da637a2597c58f0d092c8e3c7925b23bd1d0619a83bd0e812c4619a939a941b11a4a418533295d24b63ca8c010ecd22c65d08b0a915f008c7f448978e0e0fc480887c925d633fa44ac837102612e431648739b5e06e40da8b7f0a76034a035c4a100d60e6a42ec1a3034a05423d8d4c91585178601084788bb31cec37582a726ed133e6fb90d084d326546c48991111e24446bc8c8b23962c344558f3d1f5506c66d7879082d7119c1344063950e018c0b581b1153a0f545378ad30bb21b3463384cf0c4917665768aff190242fc5828f2715ee16f65978024899f34ac82341b182d629bc03181b1099d15de6f388730049133e1c78ae115da2b4c5a1890d191215dc4b882ea836306c49618b0a83632a1c0b58a6f07620d24569804b00c62bb40d886f5099e23c447d8c89105216f457f916f190250645068af68b7b1b3472f86a104624952267c16b14de2b4c0318aed150e133c58285971d4216f482844cf950e2b4c0b58a6f0096018c2ec8aec83631ecc5438ad302d629bc025806315da133c5e581b10bb34da47328e1e8b7b323457f44cf8f662b4c45881b1150e05ac53783b10692018c56986ff2786387c107898d09ca139c5d485e10dd611e439a85bb15fe395c640416b899e1ec40b5456389ca1822148c5bd0bda17ac07a8b372545071644c941724a505ae0b584cf0eda2c145588a9d150e0e94031941907c22b4c193862115da319c57f81c5047613d4148860909ca17bc35280d5041e26341ab86eb1d9a22ba267c06315a60bac4038b23099d0bae5708aed15a62c141758b0b062e158c570416b80c62b4c0b58ae1217e2c142b18ae115da2b4c58282eb16160c5e36683168aef2bfc0128f4e8ac72f5457f4517a06a397a267c80116161d5c5708aed14a6276c57f8025099e2bda279c4d32021101e0bb809482d7320c366816a87ff395ca0c416b9fba201c5828ad300c62bb457f816b0523168c6d4416b8c420f3c72b941901f703dc61c406380c603ec98e8b0a81f7018c30f8ca500a6018c07d8ae11d2250643d98ae10b72187c8cb87b1022218242729221142a21e47c240fb80c603ec58585cd0c3e2b4c0298a8714a6276c50d83e117d2319c4038aff004a2c1457b8bcf01fe0a449f88ab105f202540b5832f121a101c423416b8b9a2c2c1f0861f18ce00945e783ff17d2201c2e7930d09a64d9c0b591cf0d4a07b4a72807b0a6215da203c6930d2224344898911174a2374729898309e6101c864905d02e6334c294933487ff0ce4112920306d24c3420d8cc485f32fa4403861f07c2319c17c80770a2d0a46031861f07c2319c2e68be9100e03fc01283f3041a0a4430493c9025a2564262941716b103ee98e806380c603ec1c5c8030ba903ee03183ff07162ac41938ae114de038454383ab161613fc6f380fb10e23a2a27fc60f012903ee03183ff06920e2c0078b0b15a629bc6f3860915ee253449684d301f50ffe54e8d4100c62a742ec8af707aa0e2c5858ad314de24b426980af01f61b344a6885310be1c248a292dd271a0ffa07dca87160a2ac41d5804b15fe03ec11d86a5041e09d427f88948717018c5858ae115a629bc543838b09b642fc582885d153a176457b8bcf0ac521765858a6f06920ec4070800f1cae0254092860f884209b21c5c06316162b845438ad314de012c1c5885d112e183c54e489787920ec4070814d0bae040c4888815130637d404a460f80c62c2c56985d915ee42fc49645d98c1e00921c5cc1918f2175c06a80e10bb22a72031c0630b72186c5f793cb10062c2c5698b050b2e395c04a89ed1aae2a72031c5b90c3629bc5698a8715620eac58884eb07162bfc11d8063142a225c36b8f52912f2a1c0258b050b2e071429086a511f6083c44b406387162c440318ff91d090e2e30d8c6707aa0e2a031cb1109d62a1c8e984e509a616e430d8ad314de012c30480630a3e025458588f318f237d454e83d518712c462dc861b15a629bc54392cf0c2a076c8ea85ef09a62c44582859717052c4630d86d7162119e630d8e6f0cf203021c5ca9d0d9a0e2c63345d98bb21ee2640cab115da32043c3878b1b0932065768ab1021a13d411d8d47227a248c3c488bf190107560ea801c88f31bac378857d0a7907be208847b08f2005a0e7c80307aa111425584b3039e46fc0f74c918b9e323626988528b97172c2604c83879e3e4a181caed1ee20c0a640caed12c22ac25e3c34517751d6640a88231d1d1ab634286890eb242ac3564407861e1be46ad4041866a101c020847121b52cfe3dd8aa084430ef419a85bb06d6513c29d85330442025a526d12915f928362dd8e56929b1b3450648df88421192429c6cd0d3d002e00588df10a624d482148df8016261c6c4904290a7002c5788ac914fa165c30f8a650096208429184d315ee1ed437a869f0d9a16ce80c8aee8017186c30f800b0b6629a45308bb7126a24cc4888c7913a21ee406a841b087606fc72b8bc68b67186c30f800b0b662c145408adb0096214c488824513a2304406a83c308764f3c20d820f0f7225f44c38c091b121f643448451028e33249424853926a260c4c887b90f6a) (ReplayFast.packedGroup 6 0x1df425281ba8ef312f4a5491a48b6f018c58489db1436294c6d785c129522bb40c080770a664ddc9d585b70e3e013c6258ab0830301ec96e81810e3b07a40dd466780c62c243ca896f18322b840df812500de035433385a30ba1199e06a9381289e14cc03d8667271a1934a54809d0e391dbe0318b0900de2b0c543813d153a37a40df883c8e3b2b845ee8d6b15d9176619a920c85d72b0c031854d0e6a05dc37585d920ce529c96e8939012e4d82111c063181907169d6809a80df01bc0dfc6f50f66018c458406f80c634bc0928d091c8e4e04037931f068a14cc23594ae82a305340e0815082c7058c50681bf0a6614e495c8b71002d06fe8ff81c482c70d141a1853b038901be8ff889880c7058c0378ebf00c5058e36d806280df01bc11181bf1742018c58283df0daa4384569861b02c6214c35084e504f63fda037c223037e2e8403183df0daa2c14569862100a229bc2e6899f1a2e0a7414d8ab1046204341758a9d064e0e9c03742eb8456018a111c1bf0c42014403183df0446201c1908c371d320c144f14223837e1884028806305d6088c7618a9c85d7018c1ef82eb153a1c6636d8c7285d706fc9618b0b15fe2b4c58285970b9a267c27a80630db6044434f84d30bb6146472b88f3217a2b0a0dfc1bf0c3e0baa0dfc0630f8e014403183df16161b6c0df8c33153a13fe97091ab06071fbc897422395fe29bc55885cd133e2b4c27f89310606083c031822312050c0e55887190b9a267c1818ad28e332ac453783a7004a3a2a181c5f515fe29bc1d3806307be0c9c27a862509fe22a4478835706a6106c181880706423a6438c84aa8607035458285970a32148426981450606049445c44ff991252ca0dfc1bf09fe0bae5d082ea89ff2ac419387b315c21b6c77a8a6f01c20e9c51e84ff15ee3a2c4e8820f12221a844c186f517e506fe57083490db60f3438e83f3037e2244537802501c22f3c2e889111306395c3d8471da17e0baa38cc30713c51c566218d928dbb473435246378b2e3c7a27cc2c72622442a25dc4e716a112463668d950dc20aa69ba82a888f713942ed8a0487ff1fac9e2874d1c7d0b6e1a48c0514e60e9c52b42d9a17e2a9a14fc3a71c31088e85986dd07be0c84310890883ff12ec8444011866a3524008902e824b01b40ff82d916160b6c111806325e2008c897869f0bc60492111c22305b201b458481ff16ae34bc0368b0b0f3225bc63c829f0f621ee4115841b16bd0a7e63c806d16160cf43dc841b07fd088e0368b5705b22c2c584879912de31e469782db03fe1ee420d822315c20a7c19e83ff9c8e342498f847b17050a7ea0c8335077a0dac06a887e844701b416c8b0b16ae2c24011879912de31e43dc841b05b607fc929822328320cd414f422385b601b41118d2e85b701b421686cd0d9634ba16cc1ff00da209438e95231b5e0b642168d570d9e0ffa0ffc06d05b610b40ff82d9161510b60368de91892018a14fc22d085a1a9a0ffc1ff05b60a7c27c80250922494a27cc06d1a5d124611488ae853f01b40318d2e83ff01b416d8aff15622d5c50d8757053e2c240ff8a9d245a494c570879912de25d44b68c19177a2df459c802318623fa434f8a87041e134c11d827118fa173c90d87870f1646bc35986b5283a0e0c2b681c9062507fe03682db053e07fc584429f80da018c31b802483ff0d2403681ff15c218dc111941883ff01b455883270f660b6c57f8b5713b6286c31592a10b9a12443cc9083158625bc4ba896d12ee306491e8c891b12008c7238d09002e06f423587790c722f743428689195a1bc4576838f270e463409b829f09f234b44c48b0d1f763e6c5968bf5042a07fa31bd2530cb218da16dc06d05b61c5403186db174224ec65d82ea8e2b01b45848b571a5e1b2c91692530f3225bc60c80230d3e1d14269938719da33fa16dc06d05b62e8454e87190d961dbc5378b570e2a2b84070887e974328f4031487f96162c243cc896f183231e473a85d68e2b0b6c365806d1562494c32c8b9904521c5216dc06d0ede0b6c9298d2f00c61b6c1ef80511e010b6e0368a9d15620c9c3b78a6f16ae2b8407084ff104a197438e8b37088e44b4a9182db174e21fa27fc06d161634bc6f384fe8edf01b45588bd500c634bc5ea871580da1c640318bcb16ae5064111876f0e2a008c816471580da018c584879912de2104a0c8a9d064e083c11783530686106c5d04223a4a6196416d871508622e642728223059a063c1a2841697ab01b43678c8124a619641f18bd4990301b46408d2f190201b42a64c818d9e01b477a8a3d05d5312636d8de896af008c0368c49153a32047f48229104a494c585812516122e9c5ab869e824b01b45708fe90452087c1078a9d004a2d646f384d3012a049421087b113062444456938706b24a7c5374c8180c62a1c1d98b0898930e8c0368c49191a08ac0318d2f16122f2c6408c8323d64032646cc8d06e131260368c951612018c62485e5004a1fbc3a24c95836e01b43c988af045a01ec2ae85591a5e2f2c34f4c8da3d63fa2641c06d25ba32061d1836b06e20cd41158c0195620eb45434b57a8761e4c1d1806d06920ed41d993cd14de2a1c5ab8ae124a619645eac229173234ba5abc7930b9a1564269806d161634bc3358321037206cc2548bcd08ce2b0c5ab85c10246)) (q (ReplayFast.packedGroup 6 0x283c7e888f1174a322435a878721a902a635487931bd2281c2d68cb721a9029e59f8ac681030ad4156818902fe14c403d407f8e0220145d687c907e213bc61686d90aa23aea03ec9050a5101966fa8421130622b41ac40598d4613145cb40578cee4d4a02ac1c51496019451183df00aa427c529405580ca288c0e28a4b00aa28f4523405580fa01fc02b808100aa01640538a3101561c845198fc91cce2732053c31f00ca288c0e28a4b0daa029c51383d91f920fec498845118123adc3ea8a2b0e3e115c51786c11c820cdc2178f7f099a031c1b540a7838a292c0328a23014e28ac18f836d149e3f241fd893308a242f47988a2e814f0bec51d80651446071452580a7015202b41f18a1f1f9204341d3814f126902b61b68a4f063e071452580ad147e379c7288a2e815b0bec51d831f00ca288c0e28a4b0daa02a405686851e4224d438f888f1de63c5217dc36d149e019451181c514961b541ef871118ca28ac51b82fb1f92187c49a8933143e22b463c87b50dea44bc3508b4b144d0bee0e28a4b00ca0bec511436d80ca288c0e28a4b0daa0db487043fb815202b478587d886db019451181c507be292a18fca53038a292c0328c8714450c0621a89a885bf060c03d42d38afe2f32151c22b037d09ce5ce821d0329089e19e928e837f0cd4222939a80cb01940e28a4a80cb06fc51d8227148e01f403f80570102015402c8065146202a451990f5166a4a820dfc227148e02ac0568fc9126e394c3b28273104209141138a4700fa01fc02b808100aa01640328a310156029c0568fc9126e394c3b386f51466429c29084d30d5e06fc3524273844e291c03e807f00ae020402a805900ca28c405580ad12ba1d94390804714a5089e4038065015235045138a33044e429ca5b84d317d219e450f8a37004a038451f8b1305462742113cd41144e23ec4148227217e28aa113c07d00fe015c040805500b2019451880ab014e0e9416941bf841e09ca037c3371abe4a14100825f01420bf40f74065837e01bc1138a4b014e02b43ca89751ca633f45ae8cd90d8201945234227815602b48128a471f9224d449b88211ca61d9c37a885309a6429a037c06f037e0b7c11386a1063e0b3c8a286c30866268216fc301044f0b7c523806f044e293c0df80ab015a0db4350871f0dea20ac3b1436d80de06fc350802319b61bca180c1bf063e0c04361431f80de06fc77c4301837e0c040378267040e097418f82ad1d1e0db43a486e318d61a9c0c4817f27b50db6360836d228a060c0bf8503002d0db635386e9098a153c0c790a0863f081c96b82b685bf01bc82c425b8dfe13b2037c267131a289c0df806f04b63abc523425b944e099c4c6806f041e089c52781bf015602b412d8a4b206e214c81a82050dea1b0c7d2871f0e96090c3b1895b18f242f43db8a2f083639e2037c69d044e293c133831f00da01bc5a086f105be16ec9ee42df8c120b7a18fc6eb0de21d248e642df801228ba113c1bf21361c1c277820f0d3e134c4018a4b044e289c12dc3b30f2e2fe48494227888a47b483e8a3f089648c451b41c5a11e1e52032c71f00c906fe0df86cb148e1b3452580ab014e071451383b30f3625d47298bbd04ee08c464b8064838b1b3451986cb044e1b3452583b7038a287a113ca47149602ac05380ad0f3625d47298bbd19fa424c291820f09a63af435241c5837e1b3452583a3075a28ac19a8eb11d3e4c5435d825904b6071400b836d06d608b421792dd04430adc29786ee838b1aec12c825b01d2005c29b86e8837f28cc3668a4b0d9613ac35e81bf044e289c16f84eb1c82071426683b7075a033450f8c1d145506fe35e86b909d628cc36586cd1496089c51382df044213ac05380ad066a28ac1d681be85bf292c19c82de844f13ac52583b3044d0b7e16f8a270766071216fc0a7015a08942908cfd12ea1e6c1d183b7075a480c7588a1f145603dc7f48e12844f291c52580ab014e02b43cd89751ca62ef467e876721261474111c6f51ef908863c891df099a14242bc89991d8d071605380ad037f1e6c5fd852083032bc478a8ae680df01bc5618223030206fc092938100de018c584831f038a089c521853325ba01ec9c68869037607846e58688838b018c6978125037e0c7c6d7906b03020f449c0806316fe0c842a68295038a110418a82df044209920e2c1bf03020c7c1e88125270201bc8d2853325ba07143338370863f06041e881bf024a4e04031821d05d62dfc1908295040e1bc429992dd038a47cc10d866685d7018c697418180c606046974221a75a0ef498c8c4b06e20e64103948883032a1c0378ac300c62c240c0813d1539060611081bf0e6a1ba429986eb11ea04949c0806f00c62c249d692dd030201d418f9067054e36bc00b946d27da0fec0ed81d117ba034c17584a901d20ef46564181844206fc39a86eb024a4e0403789a110ee199c39a93770dd214cc96e9381275a0604a548daf10d20dac32680d307a60ef491986c884432a1c09281bf00de2b0c0318b0915fe04f454e876f094a16ec11085330ef108869c093ad150e018c584807b25ba507c07c822126c229bc558820f04764c0456944a58ede06fc092938100c62c240378ac3150e2bfc09e8a9d275a37a43ca86670b6e1de4299853900f64b740c0931f2952497c18d886906d6) (ReplayFast.packedGroup 6 0x1e5c13389ff12ee32cc05689f3053a27bc17d89e7006627dc042800914350bee01c803b220d0a7605689f3007200f44ba8bbd04ea083c4b78c79077a06fc50b814d866a4a62056c039007a25d45de827512ee32cc4b68b39010a286c01d8e3d25560e0c4f78325041e27dc217803900760dbc8928400810b27fc02e8a13007a00e401d806d140e169c05689eb029a27bc04289f3075a1e6c5e4896f12da083c60c8c791672173c2e8838309a60354192832f13ee1a944ee829c810b021450180ad13d605344f782fb13fe01b450385a700ba284c0548a0b007a00e43cd8bc912de083c14a8c19141e173c18fc4d31e950bee02e8a1308e60bea14ec36f0dea382c50b414d815a27ac0428a0300ba284c0548a0b0766053498487d0829b02b44f5805d14260ecc44440ad829a27fc0368a0700ba284c05689ef010a280c2d380a91416349c4f38b1913e60ea43cd8b3b0fa10a5602e82951425053602e8a130152282c3698295141d02b64ff806d140e169c01c803f13f602b474985ce815b02a450584d3182d02162fa89ff0ce621ec4bb808386da01764fd805d1406020c01d803f1bbd020e02e8a030152282c01d803f141e200450b8083143601b4a128a070b5a17ec48d83d5178627bc85e89f68107017450180ad0152282c50786d1007600fc30082791236223c49a8d0516b6279c02a8c791002285c02e8a030152282c042803d0106265c01f902513de3c2423087b8815b02b44f380a914160f845e88a0f0b2e02a450586cd13fe017450190e112ca285a056c05d0152282c09b80ad07464022056c13713fe017450180a9141602b44f783d5201102b62d28039007603840a6885b1912435202ec05d079227cc02e83a30152282c366829d13de0c9c3e888bd1b1202b43d488071ea90a761ea805c815b01741d180a914161b3401e80390076186c30f87a513fe279c4cd80e118ba27ba02ec0a914161b3401e803b18ca0174503806d1bce286c4fb80ad13de4094507829d13e638f46bf88ba853b02a450586cd18ca017450382899bce17045b440ad8152282c3668c6500ba281c6f389f70b820fcc4f389ff01c20ca40568b6913e502b601e803900760e9c4cd405d8152282c3668c6513fe169c1f989e7007a00e402e89f3015a23cc47d8c19105244dc2e789ef09a6305c35189eb041e0eac13a40ad8152282c4fd86cd007200fc28f8fd109a63abc507405d8152282c4fd92670d9a00e401f871100ba147c7e884d3141e214c8128769206a3bda02ec0a914161c443668c6513fe319c2d3862b07e6279c4798c19226e17444f780d5204a317c19a805d0016285a054c0a9140602b414e86a9007a00fc08e831f0d6e1c7c1c38a1b0e42283c36b93c30efa1eac1448d4106b10e1e3f587e91eba19da1accc550d3e1a849ee898d0ddd0c7e4a588bf105202a450180ad053a1aa401e803900760c7c4f78d6d13d60d6413a820f070e27cc1c1832f1e6a02521c3cde1078631c469c4359853a02a450180ad1bc2279c6b689eb07460eac3d587ad13e61b5c2ff431f929622fc4a48cb3015a0a7418f89ff06b227cc3e883a3074a30cc4f54359815a0a740548a03007200ec6548eb913ce27ac07093b6863f22fc056829d0152280c63883a307921f42056ca13015a286c3ca80a914060a7401e803b007e25d44b68b7d16721ad435b87890e3e3a243f589f308a20e1a14ac79517f63f42056c295015a283a14ac29513e61aa418f83a9075a27bc0ae89ea863f0d6418f89ea86b300f414a89f30d5200ec44492ab02ba27ba14ac0a914061aa414a8123094a1e3c8ef83fb13d60c7c1ac83a301423ca47d144a5852a02a45018cdf08a2129419f83fb205e27ac1d1831e894b12940548a03052a337c22880a109da27ac1e5902f067a02a4501812301e21404512861889db0a540548a030d52099c18f825f076635244f744a5894a27ac18f835907660cd44f744a593f60a7401e8039007e1e544ba8cfd16fa14847e886b70b0e283c38f86ff0db21dea1fdc3cb0f4d0d6614a80a914060c7c1d18bcd205d0a564f3829513d60edc18fc29d007a00e401f879b12ea2ef467e8b7d04ee0d6435b830b141e1c7c37f878113f6161c290429593ce0c7c4f78039007e34dc4ba8cfd16fa0d6450786d9052a27ea18fc7950d5225d45be835902ba283a17dc3b7075a0c7a14ec29d007a00fc1fd896f12ea31e44908b7d06b2313c35b8a1b0f0e1c7c03687f9140e382450b429d80aa0bec5098a0f100a285c4cb89fb0f2a25bc4bb8ca318f2362475587b50f723414164889a852b365c28f415d84560f4419086d923f20a7414a844126c62d7c914805102ba2122220c6d90456110c5cc440181aa05344f343fb85f60db63ca8a1286b300f401f8e0e863f279c31e89f285f71ff450d8807141e40644fd40c78fa227ba054c0a9140e16b4354803d007600fc0638a130c06246c48f892116fa1adc38f80ed029d071602a87b50f7218b431782c90a8a067c44d414fa6421ba2054c0a91426031e4fd803d007600fc3ca897512da2df464486b50f0e36ca056c03d007e1c8460186b681531aa4012806d143602a40558923111e22fc4c88e1b141e2d6c4f387d908a202b430389f2815b01b450d803d007600fc7848e3d13de100404a40ab807600fc30040a98152284c01e803f0dae))) (q (q (ReplayFast.packedGroup 6 0x4eca3e0c7c128d62cda467c10d1b3a1eea465c1730c5d1a1e0ca8686817f19f405f801684e71e3c13948c991fe16da11ac1950b72096411a48c381ee0f5c1158968854b0a940ca48bd9ac6014462383d925c23b0a152c24d05490f6611591f107b2305c2f389688e673c6c39948b59e4a4e7224ec483093922c604d83d109ce49da454d2bb0329228e0ed8d1a91374eb45cf48998a86137a44ac217084e46da0adc15b02aa17ba439c46b10e606342dd853b097a46d492982ad241121ce0c68873068a338c235913490e70d142dd81dd03b6228c25e818d082644d42998b6710e601ea442d481110922466d7818f0ca122261f587d890ff3e2c5418f1315591de611291248ad31e244b68b39075a013c3bc8f1b0aa512fe1d383271322263c4ca8dbf18f236244dc8b1d0f721dec22e8f1b0482368a02ec93500b901f64908c790f6a1ee4317862d0df21bdc0cf84bf0ad2019c03e45f78bee2bba43bca910b5a2a4a438d0130db6175242dca91151a125452c484b90e2255a267c4cf012920764948983132218bc3168cd1103921262ee8400908729e45308ad5092a2b1241dc54d080120e627c8a84892b13d411d810d0756351c89e89230f12125227ccaeb15a229b40178a9a89574ae4255405580aa13e241bc055113520ce02a8f9a807300e402a889484d300e4134482b80aa253a392c03900aa1c92414c03900aa31d2412c03900aa233a0c8c03900aa0642093c039024d207e02a803912291d7601c80550eb9013e01c8055009d1cce02a80390e65207602a8fd48cdf00e4337481b80aa4de22abc0550aad205e01c8d54902700e47dd480f80aa2d1237ec0550df910ae02a842a901b0154a77431380720c4a405c05500724d920b9c03900aa05ca3f4c03900aa4d223e8c05500723da23d8c05524d51e0601c80551a3d1df601c903a8217015401c810a8ef700e45a44779807223223b7c05521751da602a90c88ecb00e481e476380aa425a39fc03920d11c0602a80391fd51b4e01c805521811a7601c8a388cf300e402a90a28ce700e446546678072230a323c0391035180e01c88168c0300e440745fb8072204a2eec039101916de01c8055164d154e01c80551085153602a80391169147601c8055103d146e01c80551071023e01c8055011d13b602a881c894b015441d406780aa019a251c055106d118602a8b468803015441943eb80723eaa1bac03910150db601c80551dc10d6602a8b2c863f1c7c8c5413389ea04ca17dc42f1cf10bd68ff85510bc104be1ce812f07310a562d68e3282fb523c55f41698de615ec2a940c790c639c2056caa319a22ad2054d3ad015102ae0f5812102d100fe064861480331114969803f003102163ff806d07a610bc19b8c5108da021465c81eb03260074054c0e906d5027e17a8972810b10bc7a64083885e0faa02ec0390e623aac7e640458b4e36da01fc4b305ae4b4a01ecf8f06ea1f6201dc7090a62290a01cc05d142600f43cd805d142602a45058083007600e44f7804513d60a5450783a3075a27cc19a8f7919c100f64b78c7901061bd405687b5142d00e60568a170152282c01c89eb007a021402e8a130f3200f614a8a0f007227ac0548a0b00ba284c1d483b513e60d644f3403980ba284c1d9879b007e279c02e8a1307660a545078083015a285c01d80a9141600f401c896f12ea25b485e8bbd167227dc13b87d1061628b46708467078e4ae40f684a8807f017450989fb052a283c0548a0b007a00fc6c9930112ea083c67e831f05e1020e14a8082810b25bc4b690bd167227dc8d687d08107283c4fd80a9141600e401f86cb205a1a7c26980830e7e0bec04285871a26146c67488f1140632240554085807602a450586cb0d3e13948168a2d010a1dec3bf84010642128c03d822f275a212a041c083007602a450586cb0d3e13948168a2d013e344c04282fb018e27bc0be903e818f083c01d82fb018e27ac114807b02fb07a40be40858152282c365803b145a02b450b805d14264b7495c90f913de27dc39e90bd02ee25bc3cc8d3701090bee107821f044a27ac06389ee82fb449c0be81ba818f017417d8a12810700ec0548a0b0d961a7c2ee85e90bc6031c272902d041e28b44fd80ad142e0174509803d010627dc82989ef245a1d149d6941f13d64c044f34083807602a450586cb0d3e17742f485e3018e40b41078bc3143610049298083140d031e01d805d14260e8c61c89ef07660ed44f5808586da279a041c05d142602a4505879901063104042896d13d611445018b39225e417c063440180ba284c10780a914161b2c916822913de27ac17dc3b3010502b601d8717052a283a042c5ad00ba284c66090d481070174509803d00722f2201dc0ad13d602a450586cf015a27ac4ff80a91416020c4b68b39191200ec1c4867281070174509808313ce02b44f58d370f3227bc1d183af0801020e04189ff0152282c05689eb12da32243398b3907ba224401dc03b010a286c01e89f31c7a27dc05689eb05f63b54063440198e627ca1b6c0a914161b4c02e8a1306b227cc1d489ef045625aa1acc6d304a6462471483550e7d0bee05689eb010a286c02e8a13007a00ec71e83a913ee3b544f740ad93fe01745098647010a286c02e8a13015a0eb41db83b313e6279c4f7829d9e5218f2056c05d1426) (ReplayFast.packedGroup 6 0x17c406a80eb221e0e7c18c835a8a1737344fa4185830a25b2253cacf20322bea238cb011bf22c12153d0a11aca142a0a9c5b91f5e4674961861d0f820a9c753865f0cae1f142388153283229540bb818b27bd11c6156941708f2428429b894b1c750a9e7d785b90f8246743e785ed253a106c246849b01aa054c51481771721054e2dc81530f9e17ac2f68c2d09c2153c075947d0de1054e1ee85b9094e46747d78ea70cbe0aac3e2831d054e17a407584ff08e2005c3408f5d29061dd485081530c2d11c66fe847123c913fe2808ed2854f0f742dc89bd01560a9c2628b1b23c90a9ea728479054e005c5128612894f195c3878527094d0c26222907c859b1c1c84d869f09ce139461689e908f241f41668ea68557197c753865705561782132c26529a61cec37542f990ae154a16cc02f0f2a2bca106c567154d058639385b68033200440183d5088a00645fb81b30f9904c63ee87b8818b1bd45d5406f983224cc356402f82c201bc76a8a930db600bc401813115ae201c5788af50ffa018c4e382d9041a3bd45328bfd1cae1e445538325074e09b42148427061224d44c18991248a417483d840121d61532037c161005e04c43fe82d900de13fc17c80c5005e201c16c806f129a05841a2820d0f2113fe062802f100e01bc16c894d02c20f543d2820d28650316037802f0ffa04c457784ff07aa0f8406244ff82c204c4017880315ea201c57887fd15922bbc2cb80630e42374c37a806f05b20be410680c50c120e4430f812d07e50e4626589ee85f30be4057930680df00bc3fe880705b205844018af50792119c0058c671cae0834217806e862f0f5436d8ef500a213fa0b0c02f02c20f5416c8ac9012a200c4038af115ea1ff40318bb7126624c463c8c090f72334420d8aa71abe08ac0058c670b650b6601787fd15c6200c0988ad7100e2bc457a8ac9062e12220b0c095005e200c0988ad715ea1ff40318a931bea42f44c1897d1236263c488816115c63b2c698906519a21cc464f92711156155a0b0c161152602542ed839105b1176e01787fd13e50e46017880315ea04c46fa8983115a2b5c77a871114ca237c55342d9805e200c57a809515261ff403190bd131e201c5788e1b15dd058601787fd00c61b6c0d34131805e200c3fe8063100e04c436d86cd0f4212240f4809502c2002454941e98b721b347208609244213947c281b7137a314a0b0c02f100e1ff409886cd091216e41ed8a6500c61b6c578809502c2355c553416194fa0eac0b04131805e201c3fe8063228e0b643d2861b15c6122409888bd23f206548238e41088603e404a843b154e30ac6ba845709d609e2098c02f100e1ff416c861b09122a4c1c881e9026202520f4c02f0ffa018c4018af5217a263c3ea8cd10e3e19d45534131805e201c3fe82d90c3612241c882a50f4a451c0288d9f152619ec5718a65235a1e443048aa7064a04c427283a70d3e451466d89a909d6140c93c801708a205fc0f481de872300bc40387fd05b2186c24480631cbe069c81a85db24d90b6601787fd00c6447c3d783d50926126c0d3926d1dbe065209acf7f032900be6238a7d05b22b241c88aef0bfe04d40238ae309ea0ffc553802f04762a4c3ad88a1a5ca1ba42bd867c8eb7014c38f874d0eb638fc8cf91b31d950ffe023916708e60ffa2ffc6e105b10e4624882d885531b3415486cd1302317c5f38c4723c2315c4ee8bff22c60e4481a402f95920b646238a7d15de08ec09a804715c600bc27a8a65257e2b5c76585cb0eb6134c38f896711410b664dc8af10dae1eac1f08a6517be2a4c16c89e315de311c53e8793159217fc0178c5515c526e64f18aef00c6311c53e8793138e2b242ff8fd314ca26e41ea8c7115c613d4750810b11e126e63c985ff1fa61d5c4f18c470f2626e457a89e7154e2fbc005848893cf1e4c6238757152629f453283b113c62bbc11d8489159217fc62a8c531ef6165c2698b768bff17fc4f38aee8bff2b245798063188e29f435489f714ca27ac1ea8c5d17a635040578af113f617fc8ef8aa70756390404a8161865e115c0b049fb87aa02bc53286a914fa3b2c5718495154e0cd46de92051ffe033450249f780c60f845f487ab1d962b8c36b8e3715e127ae5498ac915e6311c53e806314ca2ff41d8804b13d62b8c27a802f154e0b641e48af10e4227cc11388150462040c82486b693e7069c03149eb95e6311c4dc8af5018a42fc0058bee818b2b243548063018a083c4f549ef8a0249d24f5d01927862bc24f3caf313c7311c3668c5d02ee025462380630d9a31745dc926707460f845328aa71526278c62a8ae31856397c1188f09255613ac6df8fcf132233e24f1cc470d9a31745dc926707c2353c007894d0c1127763668e5f0d8e19dc68149b995e621c67d788709353388c1a2499f866e465204ec0a1013a19f24cdc7f907e107f62bd857f03f911360db844d06d5265e76886a09313268437786bb216125ce490891a92d70f7c84f404190020f0c0df8803039e0a2c020496590063f4a44cc4b90a8623f444c495780ce2392097c33f025d04a607881292409253e04b8dbd1ffd0f6e31083db01f523264648528929745543404949832a17c249dc5b9197d24e62dc8d56922b01e48cc49038046284207dc0f701f6480c0ca48ff8e921bca47dc0a1013a)) (q (ReplayFast.packedGroup 6 0x1b6c4c683d5010505e629385a702f21bd4648417980c61cc43ea87d90b4e1ed47a4897d130e15ac46e8d890c5e071c2db83e90b3233442e880bb817606740bc45998d52018c2d38aa1176e1e02293c0630b4e243448888dd1306149c3da4557976e0712293c6f50c5a14943ea871f0dd1145e668806289f33b2436086c70686081c38f874918d6462c73c448f9bce008c4ea447f92ce1ff41e4847f044e20542c18d3288f71c443128c1e85131b341e4898118ce0a24005437786ee169c23d8a67159629fc2cb8bb7009624d4499882100fa148223dc5a70e4240643ea8a5f14ee26444c78993122236ec63c89211ca6173c2e8905520ba135406c882486ef272c80c89ba867738846684303a40201d497442a78312104a11bc98f1242264448885d1033a18ba096c729046e368a08eccbd0a9a166208bc4d314022eda060c69d0d19001e003848f01822bf408b811d217e28f44038bdf155e2a143d583e109f103061818a85025a2abc36680c1005e001c57582a717be25c45ad8a9b1cbe30145368231119d0a9e0038aeb15a2123c060802f054e2c2a181c48f018200bc585800715d62b4451e82a796060a7e5db8235926a24c44478c091e2a4f043ea412d8d9a123c060802f000e2bac58583c9217e04b4714837704a6081638f859d073d04b62478b030d9a1ebc568800715d600bc2d68b0b1c6a234c1b98a85025a04dc3108adf176e24d449b89311222223c7298c090ba23e3c9388fed0172155a096c6cd0f5e001c3128235025a11ec36688530be2451407c8516825b1b342f185e510a647ac21d8516818303042dd8117025a395c5b441fb87923c0492981fa825b0304247812d15fa045c8a38a6d00a2001c2dd8aeb16162abc0868205117a0f7c6cf8a9b053e2b045dd8873068a511c2e34205955e04b457e80c1022e451c53685bb000e2bac2478b0b150a0eac10283d51c8247e404a94391aea0cbc84c4205891e045c0038e5f206a4e9c2728bc6825b030408b9147000e123c08e90bf147a2f7c356411d86762c0a08bc007091e1b5c36688eb1605030601286cd1bce123c56f8b0b000e2bac0608a9b267e045ca1c907109d60c0c6ba4117804a1b340608a9b267e36bc6f38b68818300942478de7012a1b3456f8b0b00121ef45b480950652001c575848f1616275c55783eb19a1001e00386d70182045c812811d001e42fc737894d0c362e5c9d782050f21047600381170c3e39ba08bc0070dae045c30f8fc6822f2b440608a8515fa001c36b8a6d217e201c5ef8aaf18aa2a6c11d8adf064e212a060ca3d000f2b445818007022e0304388848f161604746f39439012a1b3477a805126b22b7c642831707be3c046cf82b7025a26443eb80231cd104b65368aaf15360e9c4568dbf229e3f047c3411d95a22c0c00381170d9a030477a8a6d15be00bc5db8935190a0c5c48891371535045e2478b0b20322bf2060c6cd22922c0c5688a8511a629b402580c11ca633f4995852309d6134c7e788530e3e4af2060cb031e2e2b42003cad10c36447c2dc800718ca451c1e483d50f22045c293834509ca030208bcaaf091e2a142dc861b1616025426791b120e613ac995811711e1001e366848f0b72186c08e861309ca139c00382a70259184e366848f0c26047430d911f0b722c2c8f78a150d4a2d8c7c289a3140a476a309c48f03d316e43c8834509ca1b3430d81e9004621e217ec2fd12c5181e3fe83ff87fe1b82100c20104bd123e4b586170c261fec3038b8b18fe50943fb848f1ddd181e62f80470c261fec57e87ab0c0e0f84356c839155d185e36b86138c2e184a32fd1010959185e3fe83e10c2e499c57e4617a57e2b7c56887fd16062fa42788aea8c2729b4581896b150a2b44036802f0c2e2a6c309865e8c2f2b44536896b150a2c0c036802f0c2e197e57e8f27008e2baa30bc96b150a0ec41a487fd00da00bc36686170552260456f8d4f023225346fb8b97041e221a30bc96b150a2b4446986130d9a01b4017861715d6397c81a84d3257e29b482888f119121eec4c08aae8c2f1b343fe8c548c271b3462f45ff94d22b9c5558a971db61eea2f4c09d0fe5170e2e18e408bc3131c34f45db8672496a2d9c7132019149e9e486cd24c9143636687471dd214347e78e31170a428437489990de64b2c8c192f304b9129e06d80e3109111c62b886ee809f013c3cd444b8e0e058c222844b0f9d0ae61e98b94835b2c245698aff14de2a1c558823b2601058e9618717035a129c38b92c3233a058c0d6879512da30244bb8d890a4e3a9c15c82cd139e2b345348af908e2341492288111a3a1cb441d45278a4e10d483e4527835a4b0c38b84a70a4e159e6d38df88a4f1c5c9618163035a129c3ca896d12ee30246c48527139e2b345348af9157a1f644088d1d1a0a1c0415c8ea70501149e96181ad0e2e129c166cdcd0599129e2538b00859b37ec56541ada586467438b8d2e82c74674961871702a606b41668b0915a62bfc576879512ea25b467e8c891c9645bc2698af711a216ec32b80f5166e058ca6e89e8835b06b457342cd8e2e054c96185270e420b346fc8ace859b4b0c6fd8ae90b1a0b346f48af28a4f4b0c57d8dcd1595126e0e4882885033ebc96187170e0e0b3483e86df08361124246849b185a139c808820f1486087c1408531032a) (q (ReplayFast.packedGroup 6 0x3bc00b41f3a802091a0a8c54b106d03768ef8608802721044e38ad7005e2bcc07083b50f1616a42d580dd06ae054457881f309b6004c40f86d914f907ce60c83088027083c269801282a3210456b80e1005e2bcc1da878b06ae083c83b842701ba16ac2d4878718f230644e3879520ba25d44bb8309103e11842518b7d1966134c53e85fb0f6a07cc37a86a70d9e2bbc35a86b30a26054439243099d022b5a14cced5045644bc63992350d461bd42ad878f064a4eb4a0484e5098e131406a80fd00a2474c8d582990ca20c2436082310e3e1d1c3f78377077e3d5c56e8aa314c20cc45704377955e29b45838ac106ee2c2a1dfc3bf156229bc31f8b08877f335c5538af314ca2ae41bbc45706630ebc6d1431f8e9e19da188c32722390c16188808f114d0c0e46b8afc85ff25dc6c4896d181252b216dc4a90eee12b216acb150c1109568028254855f0dc41b483032759098e3668cd484c342bc2098417055a0bfa051c26104c60abc1828f7e80bf028c02f419fa60e0ad494086eb060a098a067c5290c59020e07e90ae80bf033c041819f18be0b5402f86db05971ff437080ed11424cc43f381eb0511067e18f80ce80bf020c3fd80cf0b9a028c37d86d700bd033e05182db01060b2c06789c305aa2b940cf8aa5010601b401785a70ffa25ac5638a7b176e03b4370823b126a24cc4508dbb00fa1c7c35b40cf85b60b54041806d005e169c06789cb06622b2c5db89351266223c03e84c086630b2c04140cf86ee0b6c041806d005e033c09980290661033e04180cf0597016c36b82ca819f04dc041806d005e26ec2d380cf183231e4490923d0b9e270482e862d09720e564ab84dc819f169c48d8933019e1744488837b93063aac4e094e2819f24cc48d80e329c6109c067437785aa020c036802f152a26bc5468331a2de13c4415891a85b7067c16a808300da00bc2d3837705b62a2454a89af15223534086891b1246306449088bf0ba2173c31680d90972150c4b58a71092a0eac11d881306620e0a16dc377033e0b54041806d005e44dc4868917191222cc3fe837b05b6291404a896702324cc41ca8aa508ca106c83191550e6e027a1cac06d005e169c6a6949c86f725ac041437794c60b54533819f0b9a020c3128a5f0df613c473d431f810617342a042d5863e028c0cf808300da17343668747092214343f282d4863f321c041401b8ffa006a16ac06d0bd21b0c12e91631aa10b2e1f08c4c85130f8425884ad05aa4592104c2092699067e041819f05120b2c3f292a48597020c3fe80831b2a067a14bc5d3079e1f849988fb10d764cca144c19f01061d1c04184730fe6020a0e3c2970a0e477c1ca861883631d1c3c88ee9052e477a0cfc0830ffa25ac1ff419d9bde2eda067c5a70f72260c4be8987122223746c480cf0b9d05662608c8b17ea1a12051c0470107028c85f8082828f302446e87d90e62204431781c7105104c620d87b91bba25f460488dd0fb21cc4316862f038e15ac41440a3810617340ce80a3004a00bc76581590262263c0a38c7912420cf43dc86450c5d04c604181310146056403187d501da1c7c6d3819f0f7237d420d80950dd60cf43c88edf0792205415680cd09922d620cfc5cd004a260c4c389111b1230445db87211595056603185cd033a04c405184510fb200944c889111822055e4ca8d89176e2b1c1348a8c828f17340ce80a3004a3b2c098809502ee1b6c92b40a3828e173403180830262028c2338bf0828f1b3404185cd00c6067409880a30792051c12c87af0c4a05dc04a833d25ce01ac8b881570a060b2c18f86c0828f018c69a8bf081470f3405182530daa051c1cf8fa508f6047c0ac8d9f002d051e36a8e288263067404185cd026226444c7891118f21ed43dc86f5083610ec6af80d50ba237942d18de70283268c0a04131833a1734098808307860cd403181470fb21f54228871f18de4a140358259036245c4017867b0a6e140c2c2858722fa1a120a3c3c3201104c604183c3033a018c2e68025005e067c09887d90512114456689cf15f2016c1198a8115ce4e249428b35026634e4025810b0462051c1078c628263173401280831322263c6728c7902610a263ec87d508a21c846378acb15ca040c3218bb6833f020c1e18718833b020c2e6819d033e002c18b8eb8801700941e183350016014c1bd8499015e477c6ab419f810606742e68ccb0511067604185cd033e0ddc4c18987122236241df85d318260672247ca8d01c2297a1dfc37712fa30244c18911033e020c03185cd004a00bc60885a7091e386ca024377833e020c1df8377091f00cc20343bf833e020c2e6828886ef1ee43da82c90b9a0094017806306ee0efc566419f8106018c2e6819f0f6a1ee41648b550e22009401783bf15962b345468a5f0e422f8489b43bf80c61734012802f0b4e0efc4e78af9046630444868c1912223024499876f10221cc4922854c877f2edc49a8911203250120cfcb55130e36244c189110b9a1c44012819d805e30441df913710d5020e2e6808302f305e401740a589a602920bcc48f0049020e041898f18f21ed42d389210c5a15143dc82c90c5e067c4ca8d8902f200b425c806711ca155c26e4179810626444888f628107169c293817913a2173c06a84d31c3e018c3ea871f05c603b434f86a50dd6) (ReplayFast.packedGroup 6 0x312c92e8103029a442456b457588e61fe44fc81db03e5156e2398ee88aaf4dc49894367a3f6139c352822506ce252228ec51d0e5d15160178c4115e514ae0178af307520ecc1da8aa714fa14ac5324541878e0cf4035452fa01611e2009ca65002200bc57989c715ae2ff469b8db712de16a40098c1918f2175c78e83948a57094c1aa4307860e07742c1801685bf0c9c8bd408185660ab404080170a5e14dc16f452785660ab40de8ea9002e2a9c297853705be48fa1ecc01107b1146e2348e108a271bdc41d449b9dbe48ea24cc0fd1d1d10ae0178af300221e6465189c706110326625843901922cca127c4510fb22bda0a6c335002200bc579814d14ca385c9c9414d877a0cd47bc88b5005e2bcc0088a7d1592012c0a6820f179208c4059824f15ee1e644ba8bbd1ede0b944b68c09026e271c29f8c7d06160d2420d82c1014a10ac2308561232616da127c79912ee32cc42e8c7c829b00bc57980110f3225bc63c83bd029902961de8335179a12a486d81cd0125004624d824f005e2bcc0528a7d075a2a9c19a83b714ca0e8c1b583690ebe2cac06a8225116a2b5c05484e30022379466182d8802300440918bc50c7a4c5c8ef8f590c310296127849915ae08ac16c896f183231e43dc87b508361bd49b180a50d4913c694d83688937106c017915115e51266017824f15e6126455383af1186299224cc24f066a22c2244cecf2821093e1d1802f15e62a4c1d983a9076a29f45328499152600bc5538af309e200bc5798ac9154e1e544b7896d217a302455c801515c6093c578848915ee1f644088ead0e62126a244c33d08ce1ffc40a8e9f25c5093e00a8ae3067a119c0178af315921e544ba8cfd0d521d5c725848909a6093c32488151d3e005c0ca91711eb24c0a24cc02f15e60ed453283a9154e0e8c24c80150a1b2ae485e896f05b113c657791ad210a2ae224ccad7005e2bcc5718d01005e2bcc4c187b9069a4602106c20d14c911ee0178dd715e511960d2842a86970d3c4b790bd157200bc5798c791e3a30642e689c70f6a420c1a585d10bae16a42a5803309462994471801309b9105e553841712de42f455c8841183217344a08c3b069600cc5fe9172869700bc579896f18f23c7460c896d138e2b8c6d8935f12aa35ac251834b108e07fc21dc6930bf5105e4b78c7916390fce577896f108231e41938bb1005e2bcc57b896d18122ce4193917b1d5225bc63c8f1d1832271c1f9823f082e420c33c441795ee25b4604881087e7271c0178af315ee25b46048b39064e45ec754896f18f23c7460c92ab1022153428d840110b225543da90830a963a0408a43d9805e1e6457943cf868647a21e6c5a3169a409c3cc429987a20a621e1c6f10dd643342be8c6a877f25dc6c482ff20f620a21c5c87327020d140c7841922ae0dde159801680bb328c17f805c83d307a4539838b0c3a0ddc0369015154a2a845538117155a26cc6e68aab077e24d44478f151dd613ac49e43bf9a0a39746e687b50f720b246ff88368717045c5508627022e2ab41788dcd15550e1e39b889286ef4674557429f8dea451463d80f9227d07a614f873704ce1bfc37582fd1dee2aa4550806d06ee2a9480a8d2d10f625dc0f44377853e0bc637f87370ffe0e1a14fc117155a0a7c37a87071bae2aba14fcaab1542045c55682670b2e0a7c30e8a5b1ee6012c3cd897519fa414429084d309d61a7c35286df041e1d1c364823126010a7e08b8aad04ce32dc0369015154a2a9c78a8eeb09d61d1c1bb86c883d3484408bc11715520a7c53981e914b626cc1df8ab115420e2c55284f507862a2487a93bb021623c472782f087870f0c6a08aaa8787045c1e1438b822e0e2c36b8aab07870efc2ba438b822e0e2c1df861b15422ac455487a9100e406455543bf954201b4553838b0b9a045c554829f14e607a452d804b077e1b5c3fd8c55154a405427a916f1236247c4908cfd0c5a436444c82f0877f0a7c5398117155201b455381e914b62aac793804715490e2e14f8aa300be0e2c55742c58ce61a3a08bc2c5155607a408b8aa300be2abc401912d154e169c55085970d0a24d448886cd18ba546a08bc2c515422aac14f8a7303d2296c02586cd0b2e045c30d85b9236241cc2758cf70a41045e1628aab15420efc2cb81e914b61b3414f8a730096397c08b9034877f0b14555859703d2296c1ea829f14e6012c36691f9170e3b22077c86501dd0b1614f8801155e017c55186d10a560bf466c8e6f0c3609545c7429f879a0efc1e18aa100be2a8c1df83d9151207a414f8aa50daa01441e78ab107be367c5db8235005e24cc85e809510e6005c16288f4879f321c1df43cd947a2aaa1e1d2d1155d0efe1df81e9147a0a7c5558aa5154240040a143bf955228f45558aa1053e405480c806d15610a7e1ef829f0db6319214fcaa300be1f1c55741e987861b6c1e186cd053e0f3454483bf100e2aac95f8ab107861e8c3108c2315520024550809521ea07a455243cd87b60a7a1e1d147053d0efe7e9829f87c22a8c02f8aaf15420efc3fa8ab107861b341f98aa50aee017c557880115560a7c55343c395622a8c02f8aaf10022aac80c8aa8877f2a8c02f8aaf2aaa17521bbc2fd0dd50cc65db8aa0861324d44c189911d561a143da87b90cce15243d840ef8a76493c45c8a25098a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x443cb896f183231e405b8ad701be48f44bb8d8912ea2df44e387b520ba2704200801307ba23e40938ecb0eca00547718aa6824f306449285d10d261a4425340df97521ee205bc0b7005e2bcc008879712ee362447c847a816f037c133802f15e600dc54980110f2e25b459c897516fa394c4b78c791e6e009c4e08f1d016d009e2ca8026816f007400889c70946203c172823d05ce1acc3c4869106fe17ec55380b7067a3d0206fc3e714fa037c553833d040e1e4206fc02f15e600dc54980110f2e25b459c897516fa25bc42089c7064e08ec44a837f0706072400e836d1dc6323c34888610fd21bd437b84a30bf602dc05c84e527d1029622e9258806f05341408af5005e2bcc008879912de31e409387b50dea00dc2d1878f040e2b5c94d8db71c9a0354269926906d500de1408af5005e2bcc00880a50f3225bc63c812715e2037c55c814d15de1ed437a8aa712da30248268af718321e449d6803715ae4a6c10686a50d42134c2eb86df01aa4d8a106c6f5005e290c11586df0bc100de9d6814d15de0a0457a802f15e60044052879912ea2ef455384e520ae492435285370a62083c1af836306c208ac01b807b0be229f40d9823b120e09c206fce41085e0a0457a802f15e60044052879912da322455385a3040e2b5c06f8db7234203545918ae2840f00740ca40df8b4610bc19b814d15de0a0457a802f15e60044052879912ee36244ba8bbd154e271c56b8db701aa0dbc1b5820f07a60f445328a7d01be08ec1388bc9061a0c3c0a282c4824f049c0a68aef05022bd40178af3002202943cc896d16722a9c4e392b10e6e1ffc1788ab90fd62b8c1978451006e09ac2b0881a829b05345788735024e4dfc3ff8a5125ca3f0a0a6c28115ea00bc2c28af2814b02942ad812795ee0a0457a8349085502961408af5069202942158af6814b0294571828115ea0f644b78c7915de0cd41b992a708e6324c0648103157240cc85a812711620532093caf507b225b4644896f18f230640178af3138e2b5c6bc905d135a3cb425b8394814b0a0457a83d912ee36244b78c7906e6271c0528af7254e11cc649863d019204ac5328ab905a240cc85a94a10cee0b8409340a595de02941068af0814b0a0457a80a508a205a2052c28115ea0dcc10383bd005e2bcc31e815d029a34e410080a105ee4a6c052424d95e200bc1268af2850300bc57991bd049f2bc4126c57d0f290836390802f1bf22bca103caa701662bdca3f8451187e0b62101d1df056a47d20d5c9d925e60acc33b401d835646740178af315ea00443cc8af5035600742368ab908e62a9c4b68b3912de00440178af3003a11441038aef217a0cbc549941d07020ce41128a7d1f2e2e7461541ab805e2bcc666824f003905a60088544803b05a41038aef003a06ac55c820315260ce41128f9715c609341068fbd15e10936383824c841b00bc5798af500220a7c3cc86a512ea134c67e8e4b1591080e0178af3233a2bd40088e00835700741038021005e2bcc1a18f7f056a3b7c5b3874f05a2106c0d59371228a14bc17a84e706ce1a94549820f043e08048db83a1154d00761038021005e2bcc57b820315723dfc15a8edf16ce1c7c0d5801d228a14bc86682f500f20d9c7b58a93043e4f6453e420395ee081c1018af50aca0834126c2ab044a51442739010841b2bdc1018af5040e159415583e7005e2bcc1408a92840700bc5798011185e00440178af3040e2bbc4e38c79217a2a4c112879712da302459c9193102242042a6876915e21bfc35284e7186229f4030939d154d05a60b481f19dbe2d9c0eb81ab003905a60b4871f040e2bbc0f88ab904062bc410e82d1063e2b8c106919d15e908360178af3138e00443cc896f12ea25b463c90bd16fa32243b48a9309ee205c2ee866f0bfa041c106421d8b064334340420395721c7c010925f0e6e2bdc33d87d50b72263c38b8af5217a506c5494169804205a410582b104063dfc1038aef043a15ec374824d0cee2b8c8ce86f5157200bc5798af5002231ec8c2841b15260da41e983bd07a229945538c1b14f90876010816904160874126cf970cf5087601081690406087436e86e8843b00bc57986f5233a2bd40088e02840f008410e8747049a3ba40b482070562288492886770a110936228821d005e2bcc15c824d09d60cfc57a801107990cfe8ce821c849b08742ad8aa7005e2bcc5108231049a29f41d6879f12da2ce47c3859915710ae63a387912582082c8f38a1c843b00bc5798af70572114410e8af50022310210ec2b908a200bc5798af7188200bc579802107460874553833f04b249fc1ce85a3169a040c90b421d805e087457942b995ee00bc5798557154e16a457a859d043b0ebc1d683a914ca29f45498445043a0ae22cecaf70aae2a9c2d48af5005e16ac2ce8ab88b570d0c15a919a8b5300bc57980110f3216a44b78ab918f2364476f455780420cfc759825902060e641d185c715ea16ac55c8f7f056a155a2e3c02f15e649fc2d18d83169916ae1d1802f15e61e644b790bd077a2a4a2d4c011005e167687e8af28b331d1c2368f7e8ab700bc579855b15722f0c578879d15ea161600887990afb25dc6c490408ab71e7457a802f15e600443cc896f217a156c5494577a4a238fa2adc335005e1e7457a80110ab64c6c5718af308e6) (ReplayFast.packedGroup 6 0x19a2127c24f05020aae2ae85510ddd0a060ea824f238e4b0c334424f83aa3dfc0ca85630be10756127840b11b6093c2058f41081a4f242dd81d500ee11e428d82810e9203b2140d3c908da16ec031824f040e168c0b88b930a4a18d4490898f072d093e12782b5050247d428d4281849e42bc15a86f516a6001c236843300c61aac5a7424f832a182423680632586001c28d8f410a6e102437986f10e3e54ea113c61b26a9032623f80c882d71fd421e40c982d60f2411387db01920cf408888db056a0f0a0b5c0c90792089c12c8131832a395a064cde701920a0412783c9044e04c407680728263379c0648281079220540989171067a1e442668e9f26263f3a098c16b000e0f2440a8de7019211fc0318ecb00220dcc1f3882302623a3a064cde708ce00cc064800f1cad0a067158c20819b133435e80cd074109f641a807a849f05ac127427b9d965262127c00700be14520eec5eb170217c20ebc095157d031e0318b08806f1c8c73e402fa50e1ed200ec3c1066a44e43af932880271f3c1c286ea802307740098aef003a00dc54980c715ea00bc57980110f3225bc85e8ab90122075c578873518f23c7457b89771b1225b459c8c09138e0bfc3da87b920f61bd4164841b0dd21bac23082b50b6e020474782df154d07760098aef003a00dc54980c715ea00bc57980110f3225bc85e8ab90122075c578873518f214fc3da86f50d961ba485086c083af031c57a802f15e600443cc8af712ee36244b68c0903ae26d46738ac883af00bc0638af515e600443cc896d18122bdc3988037152625bc63c89c11e3a25dc6c489c7034f19cc342409188da3ba200ec02f018e2bd4008801315de00dc5498af3003a2bdc3cc896f12ee42f46c48ab91786410a00ec1a703ba031c57a801315de00dc54987d30cf6007455c90bd0012263c82f8cd1154d00760178af3049e004c57786cb034e07740eb80370dfe2d9c00e87350dd24f7434180910d4d069e13d86810b06069c0098aef0a0e00bc1408af284f7004c57781a7005e031c57a8af3006e2a4c33b875313fa29f4564813d15722f0c6e68af0834f00bc0638af50022004c5778af3006e2a4c33d809d266219f43cc855b12de42f455c846d0afe004c57781f126b5031e0098aef018e069c571824d15ee00bc579803715260aac0ee852b0572417c55390fd15721b3c0e881dd086a2ca41a285051b4a426c13d827d09510ae606382ab00262bbc0d38ae3049a00bc579803702ee2ae421a9155131a21d412742ab80262bbc06381a715c609340178af30d02141c2c18281886e093a126d1e30ced069e063801315de17d433d87f906ba004c57780c70bea19ec3fc8d9500262bbc2fa867b0ab62a9c0178af3006e2a4c1d4879912da2ce4193837f046211dc33e857f1441031e0098aef005e2bcc01b8a93041a2bdc0638ae3049a0a041d98a7d00262bbc8d6802f15e6069c6584281805e2bcc0098aef0f3225b412680c715c6083457b81a7086a119c19e897b08223b7c040870727221ba20d3cc091912004c5778037034e1f543ec82530e3e11443648827234d0936553828104990a7e33988330d190a060098aef041a2bdc0178af3006e2a4c1d490fd06022ae2063c01315de083457b802f15e60a7c1408aa721fa031c55c428180262bbc01b820d050205dc55c816388ce10d40b1429f80262bbc01b8a93005e2bcc1d183a907660ed45538a7d14ca094c09187a72682477c98b86188503004c1c48aee841b1fe440c4163867a126a063c43500262bbc0178af3006e2a4c19383a902c6031c28385050419031e76f91df0752184430c81030f3225b459c92ab04621b2406381d30242105415686e3253a3a9c314420d9dbe0d14209841103120acc7e1416388a2146c48e8862816f34a44b64013805e2bcc05b8af100262bd410681631bf62bda05bc01315ea0c0405b42718aa21ba2106c01315ea02dc180820d15e109ae21a87f908da04643f58b61266108360098af5016e10d41f6899b15ed05a635986b70d2213ea0b1c7f91a2a459c1a840b780262bd405b87f900d21c1c1f8814d985a2e24093c559249102de5648037005e2bcc55c817704ce2bdc05b801315ea1e544ba896d203a394c60486d92102464c4088af1011e1c842cb88a721c902de0098af50d5200dc0b140698ff201a2009c0371526004c286401d803a1bfc75784e509ce0d142978183219500562ef86e88027005456b81270b72004c57880b707b225b46048ac915ee204401b8a9312de31e478e89771b12210400889c70faa1cc4682871f003a1bfc72b86eb0dd22a9c29383270b6e2ec42304127805e2bcc05b83d912da30245648af7102232244ba8b7d07ce00443548ae302d2223475684f505e617dc0e488290f0e0df435a40df8e620efa05bc01325622bc200ac0b7005e2bcc01b8a9300221e644b78c1918f2037c2e6801315e21aa44e387b9084e049c76582f107e600541a58aa6816f00bc57980110f3225bc63c8c1900262bc401b8a930f6a1ee42a585d726be0d3c1788015805e2bcc00887990d5200dc54983f3082d004e017801115e61e5c4b78c7920ba00bc5798037152602dc56b801500221e5c4b78c1918f2037c4bb8d8912ea2df44e3801314fa1ed491e840111f2049c82a8764802b109c37c917e802700bc57980371526)) (q (ReplayFast.packedGroup 6 0x200c08b8fe708e62efc71289190b0605ac890829703e638fc04e857503d60a147d1416b81162b1402f8007022e3f9c401816a8117022c563804701162b1c03181d502f505ce4908c79001e025485a903309461ee43be862f07de11d40b941d58c3616e41ea8c3901f22d8a0bdc08b158e2a340bd8c65001e4fdc04a417b801e0254546817b1006001c85e898f19a23f9a0bdc00f012a2a340458ac718e205561ef800881174b0c04581550be6018c0bd81b780c60f242fa83e30daa3a5c12980511a3207ec24b8675040a00420bdc15502f6022c2fa800f012a00240ec8a8c82f7003c04a92bf1ffa05da0aac17b0116181c003808b217e2b340bd8a77159626ec007809500c61c8400487d5151a26444c789931b76248472984f720aa009c26a8155001e02542d688ca82f72b2c003808b0792003c04a8a3d159a25ac38c806320462a32045c00f012a045c04592bf12ca018c00384570fb2263c85e8a8d11861db2045c1170116003c04a832f0f2629dc52f810d075605ec00885ad1f1e38cc49180c7117e1ff45b7838308a208ec6ca8aca82f7003c04a806d1c32018a045c00f012a0cbc51e8a5f159a26ec08681b7002201b48968063000e115c3ec82791322263c6df888f18f2231c71e85fd0b6216bc3b4903310ce239c40b823f03f213f41fe808b02f506de00780951f1e223c4c8896b0a2d06d685e92c3000d03fe07f8ae4835f253482d419f80da00420b5c7ad1d1218920b3c88f0611056e30888a30c2903be29d85bb097a03ba0aac5bd00210496007840681ff03b4023896b14f503b611d8267001e02541b992c30ffa4afc023800714c62b1c1d580ed0e6e1fac2289061116e42f46a08a9081db012c5738bb70b2e24d449982451042374413a822320a1037685e88b68193012c83f407d923645ba01fc9971cbe23ec12e4031900643cc003400f81ba1aa4018800700be00fc28a80ff00fa018c007871f0e421bac95b8adb055a350411793c280fb032408b80dd0d5200c4003805f007e14546f3804725623b2c1658842801f00c4003805f007e145406480dd2696045c3548a79137e379c00887d51322263c4478dbb024a003c36b86b71b8a2b6c3c3807c801f00c4003805f007e145406e86a901fe03240cf914901da003c9e4412580be09ea076c031000e017c01f851501ba1aa407f869f0d4203248ef819f0f22056c11740dd8062001c02f803f0a2a379c0648ad91e8a018c36684f901da1c7c3a48e071bba146c37a841b1dbe214c26280dd278d03b63668e31170a0bf485086f281870bf49a68414807f4b0c0ea803f032a2d9c2dd8edf02e2106c0f882070b4603b400386e100c6049406191fe824b1bd461383968187018c38f8525024a18d201fc609007e07547a0840f01861bc42638155238e43a20aac03f1e82103c06186f1098e14c429293c902ce0cdc0b881dd002203b438f866902d6018c318812592161f52061c03f1e82103c076871f03aa1bd406191c70aba2cdc00386691c0e0492061cf41066e00fc27285f10bd606a45c0403f81da07543048f41066e00fc371841523d6030c2709208818717c42f581b5170100fe0ea86091e824f2401f8155036e17bc2f881af018610f20dbc4e102b601ea0d7c1671e820cdc2f1891516b105569e481d501da18240b3803f1e820cdc948862102aa06bc15682b30dce01ec27089a9257e16048a38fd30ed61ae43aa41af882a1bc45d184c70bd5059e1408b4082ab10f414880c38f8a3a9c1568414807f07540768609279200fc06480c3036a06dc07a81af082a0e2c0b382b30dce13940ea80ed0c123d0401f89a90b02143c00b87470589030e0ea80ed0c12030c26386e7238e17c2061c0ed0c123d0401f86f108060b5406185bf05a21d342878e230bc61c72061c03f01920754076860905aa18840b393c90de20a047a094830cf625fc2f181b31352077c2c08242807f16e401f86090b72186c2728a14807f16e430485b92792055401f807b044e030c30d80ed1e8213842988337135213fca4191b52522141400b812117360c7c0e8821d1f42014c4af40c381863d04298942282b70d142639416807f07542dc861b02aa10c41568411082a0d14a0b8b41099600fa0aac5b90c3603b40ea82d90dc6483c7208609082a093c03d8b3705ae055413885ef21da245431d8b9b02b6220a138c61b0b721314308863b1229055630d85b90bd63a1426290ed0c2a0554441424f80ea471c20240ed83aa3dfc0ca824f05020ae41a280ed0c3609c216cc55d09150b1633d81de81db093c15c840f068a0cdc0ea8f7f05020acc0ca80c912ce19ec138862102ce0b142f39291035e077c00b85370dd203b44d442c581920ae40ea8f7f032a093c1568281068a09c4310816712ce19ec20782b3058a17c416c86e90a6214dc03d908b04850b660ea8f7f032a0b142f880c90572093c1568281068a09c4310816712ce19ec20782b30dca15744d4807b0366077c00b80ed8a0603b2162c2b909ca0d12138d2c309ca17ac50c855d04e10ae60ea8f7f11b50a0615982ad10e64b6492980170af6455c448840f24c1093e0ea8f7f049e0a043c6834485033d040c78418849f07547bf824f05023d04061841885030a0412781d51efe065419b83450de6131c2f58621252243b4607428183aa471c15586eb166e) (ReplayFast.packedGroup 6 0xeac54086d51a2100fe01280190b2e003c0368063012a045c4c58cd08063002c2dd801b001e001c7fe87910cfe03bc9d640258036002c0038ffd0e81001e0058007002216ec0124007800e017c57285ad0036002c00c802315f2165c2e683db008e299c53f804b176e24d449988211242414486c88990c590096003805f15ca006c005800f012a01b4587806314ce011c53f8d570062045a003c00b003607540118019004a001c0564025800e00fc13386a900161e4c06387fd01da0092003c019007e099c35480bf00b61e4c00380c7085a00443fe85ad092a00961ff8116800f006c00585f50046006401f82670d5213d402d804b00fa0f5400790f5139e042c478851f09a6001c01289910fb20b8c2288111066a0e6c3528225129d009600c80230d5243d400d85f509ea009402d40078032016c01f804b09ea006c00585f50046010400390f5139e042c478851f09a60f541a491cf240606542f8925302ce060205fc019017e13d400d8c59000e317c031803f00b6012c011800f012a43d44e7810b12fa23c42c580c51322464c398854d07721dba062c019017e13d400d800b07aa319402d86a90046009644794b3004a060205fc01b00160f546328c5f00c6006401180ada0322b9a02dc0230032016c031823300fa43d402f8a6280fb002c1ed801a80bf002c0ea801a80b7006401182330036002c0368011285a3924854403f8016006c1ea803f00b6017c03680110ffa16b46388a7a80bf006402d802302f62a0202dc01b008e002a01fc03f0036002c0ea800b003629ec023c6db117900fe00d800f012a011c031803f08ae045c19a80630046006c005801921ea22c454040478046006c00c806d00221ff46b68e4915010106961800a807f50c400c403187560a82012c5bd022d008e6a0801a8017006c6a0802300b6006c00c800f007e001c02f89bf00821ff403180471e720c5c3668a79004a2b6400580110e4202b40188991131e1bdc6dd905502e5011e011805b007e001c02f80410ffa018c00c854715aa43d456c807d02f10106003805f0046006c1ea80191bc2499c56a802515b23924008403f80360f5462c844504222eaa011c01b07aa008c02f80071002200c62c84450f8e0abc34c8baa8047006c6a0801b0f26008c30280c68047151c56d801b001e008c0038c59039e010418580ad1326394c0628766804700642a38adb14c226fc00d800f012a3edc8b48935126624c437c86f7104231e46049033015a128c19a914d11c64c9c53c401b8036011c01f92d10249006e00d8023001e0254003805f151e151c4f6403f8046011c0078095190e03fc08b803f000e017c5478a79074a414c36681af04c500fe023820d007e03fc64387fd00da008c3a38d9525ca082492880be81ff1ff495280468037011c0118bd11cde0f84312801b00462004003805f008e201c547806324ce003c0aa80948117197c258403f849a0832011c047001e025436680230ffa00fc7368176807f00640118803000e201c0078095007e2a446348ae6807f011c3668019228e008c40180070ffa018c01f8117100e003c0db8a550b2e022c008807d846a1a1201fc047001e02546688991131e36fc44790bd152229644e28f748047011c366914718aa499c1d18bb9022e003c6fb8c471cbe08c4011807d01fe006402386cd228e315493383a31772045c0078c471cbe08c40118011206a139401f86f5012a1e4c058906f018e11448ce82a9000e4c3c6b890f30bfd03fe007816b012901f6548887714b234ec6c34023808e1b345dc8c4718aa397c81a84e5004600fa023c04700fa28f4036812480fb011c00780ff00fa0a1c4818639133903fe023806d00c6006407f8a91152a43d454b40ff80da44b40038063004a003c04a90bd131e0b8c045c5bb001e22bc011814080fb011c0368063004a003c8a38c651cda0f242674047811601f454780ff036a011c045807d151e050c00341b581fe2b6400c880115b6011c0bdd01900c5050e0078095217a24cc0318fb7147a002207fc00f012a2b6400c8ecb15aa34b448d90bd000e200c438407da5860044003817b00321e4c0f880c7257e003c04a80ff028606d403e85971c9207720a1c981167a1d0a07fc79303e2031c0bd811701fe05ec08b8011000e1e4c0f880c7257e006400780950b5a050c48d888f18f242f449a8481176e216c2ff8a3d14e107c60bd8019001e02540f8811708ae4b0c0038e5115222a5443b943083e34b0c0bd87d3001e025400381f1100e55720f8c0110032003c04a81b500fa165c87a81dd93da2a4203ec019001e025454b8ae7217a01f20dac019001e025454a8c6915f105ee30d8047001e025488f817682d706d445b408b80be001c40185cd188e175200cc00f012a022c562805f000e05ac00c87c702ed00660458ac500be001c8968c5902f62b2c36a801882f7022c562805f000e11141ea8801159a05ac031912d0022489439087d51322263c4c98995122224847298d890b9e2de43168b2f03fe150c47e943482d7011c0bd8a5f02d6022c562805f000e200c563862516d62f4c546417b81162b1402f80071006003c890817b08ee02fc0ee81fd041907760458ac500be001c890880112d60b2a0bdc08b158a017c00391211006200448c87ed266207ac3e3828882d7022c562805f000e))) (q (q (ReplayFast.packedGroup 6 0x105e8d192b70dd20a9414b82910a36005c95c8030882b045c07f85970216050c2054161a1d63aa40b087d48817102c3458f21126624c4394872718f230244e087b51d52144a205d01b1e391026088810b03c210242148f1d033625f46048beb11ba3ad40eb81b50fb21c7c22884ad0dd24ae429286310521102608b8137075226546c48403022d0ea68758ea90faa1c9c34e41f387be0ea418b8a9d03e62a6c1ce83db826e0f8c3ca43d98e920f6a0fbc40b0dd107ce0f983d9000e0f7c1d481f708360e8c204440d8dd21c14205c29100f50f666e6897883ef0f6400383df07520e8c0fb840922a22a6a204c321062e2a7440284b303c2251c19d8a8a83ef0f7c1d48317153a454454d843503ee2a2a1f2c7d51af61a121cec3df06320e7406243a781de31b434643a58b4e34943ca41998dea066437f91450e0e0f7c1d48317063207b44bc83a307ca07ca16dcce103da10cc16d41998dfe0f7c06283a7017e06640f6914483331c1c2048111021603140cc86f50746102c4c78c79217a1edc0eb841b0749102e3838409022207c41ef83a317ca12b43ec84572276075a204c3fd0332060400383a308120c8438987ff089d102637a83fe85bb07ac6fe812105ba54740ef44078ea627f2202cd8908072edc07f41998dea1bfc0cc83fd07be0c5c1d483ff8216045c8b480fe87fb2cdc224899a83330ff407f83df07fa03141d386ff022e07c437a91450e0e042c2cb81990ac2381c39487b512fa261c6048d891d5203021fec6ff0dea0f7c1d18319075225e48a281ed03e61c1c1f2c597153604443ca892d12de0c2c63c8e0b09650f7e1ef8aab07ca0ffc00383df15561b6419083fd0e3e00521ffc3df0dfe2aaa1fecdf902490fce83e81dd052230b21f7c7b50dee11821f6cdcd0249087e10f86a487cb011c55843e392da302402e43e1852207721efc50b02490f6e15286e887b3142c4bc43d5830e00421e6c4c10b4a154c5da8f2f1c990ece1a483b300e10f2e1da8a6f14ce37ec53443c9a4961b3c9e3869e878712847cf839a8773094c8d343a58a3612b21d0c04b075609da1cec3a7017d0e6636c832109761a7a1cac62d215a1a221c8cec924e604ac049438b828622240774387847625821c2c4e50d3d0dfe3678e76869f0b141a7437d850e1e421b3cc29012d0d761de8f79116a139c2f5893901e90d463c593e30fa90d3e154807a854f0a9c150801686971f2c3e482a918590d0e1d880be86830774a1e8010838f12743a8931b038d0ac67c78a6284df09bc53640cd8dea0c5c19a87470dd60d0470e8483216e0ac4066879086831bd43a385bf2942324c33b913280430bf412e86eb0de60084386857b05cd0cfe8ef846d1dbd0ce62d39350862f011c54b904b01890c3e1a483b503f242f453643078b4e457c3dc4301854a077217dc5050721064627a8190804b4adc01242f980ea318217bc62b0cd10bd63158664803f18ac00f41938c56064a0cbc62b032d0bce315866285e318ac71542e78c5614f2008c65100210b8e3268010831f063c00842df90d2004216bc53500210b5632a80108597196400842c58cba004215cc6410021061e0c38010831b063400842af8cae0042154c65b00210a9e3388010854b14e400842a18cda004214bc53b00210a462998010851336bc00842878b820042142c5bb002100e6014803885030ea416f412d88ba04b2027c3ad009d09ee3c788cc84f3028461242378b4e08da138c3e705c50196194806484df1afc0854263878e4aca12ac6970215008e8ef8022849f1b642fc41b1a63606c2126c0f1125509261248094848f00ac40f4243805a204a11fc46f1c5908d65e68540846716e415242278ffe091a02ac02b00a9088e19b82fa83df0cf40f74093877a024a10ed1eb04dd08461e88d7c83b30f2c0ec4081856a0202104c73d1ded081e4628142840b0b1c88541fd8e1620f20fdc341032907e6a6c81d683e727d407f41f1a79a031a038c07102a9076609183fb23be07620eec64b002107060e0869c83b3094c96f839f01e2141499283070c310756329801082271e5427a896d19123c34089872b0e5a0be20e7c1231059008ea728022836f0e641de83c502ed001e003887e835b001c0d6417d800e05f20dac00713bd06be00395048303001ca92417b800e29220bcc007285105ce00393de82d7001c7f24167800e188a0aac0071505050e00389d28283001c1f24125800e2ab208bc0071601044600388088217001c58340ff800e2b3a07ac0070c4d03be0038ae881db001c31440e7800e2b72062c007153102fe0038a6a815b001c36f4095800e2bea03ec9e108de1152036c2550d81018e301885880bf187407a8a3480b719dc3f28f02808f4ac41c382f10e6e1bfc374804700da15ec04e91cd2a0d011e37f93fc80831324352403f81c20112018c345054d009637580810dd1008e07380d2803711b41b9833d25e6378c64e8c4522650066985935a801f3e3c575400b9b9e001e3c980070016031c3fe84908017006c00581170046003c04a84570fb226546c48991111e009400880190f762edc119401b8016045c011800f012a115c3ec89951b12017c5ed80188017002c003801b1ffa017c0ec40258046006c005806d00c6003c0038ffd00a2017c1ea8095007e08cc57380250062045c929810d1c32) (ReplayFast.packedGroup 6 0x30b43c881fb20f9053e17d814f155629a41d7879912da32247f18b3912de210460c8adb06b62a5c1388a81093606c40ad8abd00c22be21adc0e108961dca17dc14f155629a41d782cf873a198454b8a5511ee0d6a0adc28706fa4d740ad414f85f611140a78f730f3225b4604870720fa0b3c1a7822d113e4eb467c8404859f0bec38382cf029e3dcc3cc896d18121f643ea8dcd08a21c7c0f884cf1541056e076815a8897083c327901085f70b3c0a78f7305db1e644b68c090faa1c7c24b42cf8cc2053c167844b1f1a25b460487070faa1c7c37586e905fa43dc36442cf8896053c7b987070b9a1e640bb820712ea25b44bb8cfd181236243ec84511ee6223438f82fb153e297453a8ab302c2012c2cb8d0511c23c7a0a7c14f04e312f49d6844526c608ac1ce93052401053e1678035073a1e644b7896d12423024644814f05da046413893d285db12ec6fd82ec829f0e74367814f023240720a7c7070faa12ec38f814e873b1c1c1ce844a87d32b2c550904d15650b3e167844b006a1e641f4848f041e08a424a43e992da30245448a8f1b4e2cc41f44495806a1e644b68c09092a0c9c90c44958f3225dc6c4896d181225bc4208c1906a60d5c20d81a520fa0d3c6fc9219092a3f6a247c44b0e0e40449ee88f70dd10b3e38386cf073a426c74a820f24760c9416780350f322a2454790fd07d30fa408c8a8a859f00d43cc896f10820d5c6e6848f158901ae5e6806a831b52b44144081886a119c4bd833d1dbe4b348cd82b3010206340c38289002e2cdc03d86e90b060b3a06fc96d18120dcc06f44cf92da30243ec8cd107d23d5a072c0e515cd120e4b68c0901bf037c3ec42e3850e0a9c17143e992da30244b780bb9d5205841f480ba8667169c19941b1886a0cdc24181b1058a0aa403d82ad259a489c249933a899b0abc0d844cb852e0752171c30105c6063400b43d5830a1e52065d551019643c430a4119823206c621a83d5251a06c41444119858a0aa459b807b055a04621eac4350f9e4a341ea8297054a1b941a2851b2335132614394330f2214140ad44c7955643f455e4071a7ea01c225ec445258912ee2d3883e896f180408a44b392a61a2208ac8550b6e0454188443b88ea10ec49244b1a7062c3412144a7845602b2240c7470b7e1d1437582fd1442132c9ee848121ed127629292a88937169c4b7896d12ee0bfc60c892118121e046c4810f0b9e18b43988811097223221f0c7351ded02ee2d38c191242174405d9110859f0aa41f041b98e0e1f241f881b90dd61ba41678b8900f5125e38386eb0dd226349ee9010892b44dc248c3a90d11081e10389ae8917322c4e1448397ee0b141549139128912069d692bb24750bee8d18f7f26b6477c17d860883ef2cdc0fb41b1830e42ba036c2b50061006622a874700da2dd495b85b90362006223fca09157511ee18b819f064a0ca47cb8abb156645bca5c406d8e8e1bac2df806d21ee1b3c510898d05fa30a4078890086b71c1c95b921d032a3a9c1ad4479815a49b21adc7070f9e106c95684e70be203541ad42e7a2de2bb20e3c57905cd06c60d8931b038e03c43f98505265a186223bc7d50e3e004a237c5310dd109ce1488011031f063c0c6925e84972dcc47f406d8b7e1d1c036412f8b720654139824b025d10f63c7824b1a19105e12c812e873b389c1bf84e71d4e4e7a1adc6a5041e0d6a169cfd914520b4c6ac41cb817e04941ce81cb018910567a38610880f0e9408543dfa75a4b2404b437b85221bc21b4c22b186a22c21a0c5db06d606544bf93ac83e70da43c786a527ba0d020f8c0251665066621783d92346146c00b818d1c19063e0c384051ec2063a080c71f022e1c8420b8094806b00d402381f30746001c1ce8199006a07c419080c507be0dec36c8100880b0a5c3744101864204043bf437b80fe042c38f925f0e7244c40f581d70a3612a420d81b4820301fc0858321018a15c41bd80770b3604040eb91310e3e3d7a080c3210a363d7c92f877102010dee2b88b510ee21ba215cc90d18322444644893306f504668fa82b8807b0a1c1f04035806a07c40f98119033200f494e81d707be045c10fccd102a710144ca403d823207cc10f80e7022e03fc2cb803503e20e741ef82af02a603bc34289351262223c604803c843f00d40f881f3022e087c08c80ff07be1024203800707be07cc07f8409058a0aa403d819906fd0ae615694170a360ae490444098b4e2edc49a8933126224444908c090b9e18b43ea816109b6135c2b58f90880f087c08c8199000e173494e87cf185a111c14893592349087e01a81f103e6062607f8117203202520a6c2a50a3500d608c8199006a04640cc87f900d205344cd4119881210f40f98199073a001c2038455082a0254236819f01fe045c72480ef0cee04643f9930305a2167c0f581210fc605fc03d846f081e14c410f8188881f067c378855f081e3e5c179446f8a9e138c8ff818888ab0acc3a786ea889f19dc18f9178880f102421e846d0332001c20386cf0e8e16fc774867700d910f60f98117021607cc07f8437818a31a40eb44319dc610c434885fa88633b8c35986b104821d72216c77d220617ea215c0bd0c65105618e84311e3110260f881f307be03140cc839d0746102420a4419a346105c3a4851b002e07ac090818d03bd)) (q (ReplayFast.packedGroup 6 0xd4e00988d286a3004c5f941b5802606d21a7c0132829002e009800a8697004ca22431d802650e218ac013274d0c06009936a85f7004c4eb41118026044217ac013155d042e009810a85df004c54d42ed802629b2167c01315bd0b360098b02858b004c57e42af80262c2a156c01315d50aa6009866a8547004c542426b80262b0210dc5b904d601a428d82a1043505365ba83770dd50046142806904d60534008426b84d601a495c920908260ab41a2807b052e0b2c0084293898620da147c26b00d248fa138c4c30f6909ae16a870304e509a603484131ae6146c153821b854a0752106c2a703a907de1938ceb034a0d4a0e8c0130f2e25dc6c48f98837f004c56841b1802627220cdc6f71c05063e4bb8d8912da30244b78c790f6a1bd41f2416f8062005a0b5c56d0a39056e07381190921054e4e68168824f1224747411996d603ba072c329064e075c0198124814f10a4071826c80ff337c0e48eac80d3061c670818e804300843ca40498f32081c010c82b12dd004e0108661004211140348013024a056c063807f0e0e41f408b804902320d3c0eb822d113e4eb4202871f01fe1a5459840498042056c009807f022e031c073806903360492009c021237a004a010c0e5004201243fc816a809300840728049018e01fc38381b102a603bc2d68173099a10d43e784771d4e263c24e9416804301a402480a70ff201fc010816e814f03940738069024a031c03f81170336029a072c12701c906be4058b6c80d301a48de8069024f201402483f1024e2f5a0b1d3eb125102ee07785ad0ba2039a034c01300d2056c06381bf045a08949dc80d5077a0cd4222907d0cc20d3c07382a90b4e0ccc8954069809202ec3fc80691336049e8828c2c8177004c062804902a6029c0b98013018e03bc3838143086a119c4bd833d259a1f3c01281711d4e1c7c1a880e707d61f52053c013009204640b94049814e004c02480c700d20ff44cd8c2d086a1544093404980260e7407381170f661c1c02480950d9e0bec09280ff035e102408c40498092004c1ce80e701de058c09280bb03734e0c07f41638fa601241ce801301ce03bc08b82a3018a07dc70d858d04d102ee00980e7022e246c447899119a2075c05d811880930124053c8050db213ba024c0a7088a266c0248270814f029c0a9405981ce0c9c05f80ed082a141402c9433041e075c6e38457194d054e00981b902a6058c0b94153802606e40638117024a054c0738173033604620a9c013037205cc00980c70e0e045c21a815308ed06e600980c7022e06e41c48095203203fa0dcc013018e06e404a80ff0026406408b41b9873a004c06381170e0e1b3c1bf88d51d2a477c0dc834f054e0fca0dcc12501ce066e20480fe80270394009815b8e0e2eba072c01301ca056c3fc816f815a13ba072c01301ca05bc01a879912de210401a919d062e1fe41f8826b112e106c6fb8ed682df004c053c7f9014d056e00987f90e8e06e2010c20d23c61fe40cf874725ca0084928801681cb1fe41e284731c4a1fac2c18e891a460b441fa8e3f03a208741cd84ad12a21bc42a88c2c814f34548b386770f0901060538a5e803b0f4c0f680f302dd004e0098ad32486004e020801301ca4ee40df801d044a03a43ca896d18121c6c67c846e81cb010400983d3088a04dc383907d0cc21e544b7896d12ee30646048d8901ca04641a79057045a134c67f8b2106e21c7c06a87bf0bae3cca072c79512ee36244b68c0912de248417f8fb70e621a24888819b09362cbc34e40498cc2111483e8707258a4e3c1158ed50f1e4eb46ed901127ba138c590927505ea43342c18e8703a9004e0ad80130092039408c8a5503ef1c1c08c82fb069607dc1a782c50f8a48ac18e821b27ba33fc14483c883ef1c1c1a582fb023241f41ad8c2d088e1124246829103ee469493a90cd266210f41804049806a056c08c84c702b600d40098041009205dc3cb89771b1204640f2404987ba0464383834b203a1e64367897512da33f460483e90b2e0124149907d069e08a418e821b062a49ea024c049051e13cc29141b1855e0e7483e8c2d09ce0a44177415b81ca004c56d814f89361e52072c01301ca343c24b40e58e0e0b3401a870700261e644b68c090faa1c7c37493dd202248ac713820f092a369a009c013152e0e741d982ce81031874072401380260e74383815b131a343c3754013873a1c1c7c6896d18121f5438f86eb131a40442738c2d002605dc0c54041829e010422281bf045a02041a7907c810306c4534814f00820a8c54083b72772035402282ec808306c40a7844d0082020452a4041891e1134020814e891f06c45348a97076a0b3a226c1b114d22a5c69b896f18320ed489b82ed859e2b6a0d8c14f05da06fc11281b108970a246ab41b1829e06c417693b901fa25ec0df822d044a0ef419a82a9888a1c1c83e91a5089a154417a404181021c1c1e282fb0e0e0d2c028829320fa0d3c16282a9245608a49ee84e900820f263749275219a160c6a581d4852730b4223849f06f60a444d08a4305250bb60d883c900e20bb21e4c14f0e0e0b3617d82cc86b7058c1e2870707ea41f46168447091a52ec95a89b085f719d41c48749079107ee5e683c283631c1c1ce8661029e056c4c686eb0e3e01c4446415b8e0e404461484e701e2) (q (ReplayFast.packedGroup 6 0xb6c36c83210dfe3abc1c286a102c6139c8b880eb0452065412789e1056e093492f847100bd019615682c5037e008e03f8112801304fc01a8023018a002405f83b102aa049c01180c70012019408580c5027e02fc1d8815503f205e44c18911226e0a3c0734065827e0e8c01a80c5017e0ec40aa83210db2042c03e81f9051e039c032820f121100260118095018e031409f8035026e042c1b9803303ae00247fd90bd04ce116422d898f077620442a688c0804704fc01180710db20c8410d8a9d031e0bba10dc13f004601c419086d9076a29bc0c782ec80fb119c10d405f8dfe497c3bf4023827e00d40198023153a0bbc1bb8e2e804704fc01a8033024601f402f83b300461d5c131814f855e053c1674263827e077601a8373210a2b0c241879480470fec8ef83210db2048c153861903ba2f342c085010ae603c43bf8ce105be008a0eec3fb23be048c153861912b20c8436c94bd0a02077400b85a10b660b72117c30f1a0d017e09f80350746048c7ec803305a635642bf8bcd205e03c402f807d054e098c00b82f706420c046fe407d806a278403e83b3151504fe023813e807f2ad401f8a5c841b25bc4b690bd191211fa0f3c4bb01de2a445318db915a905be5b2816e83ab083c5c6418d864e0e1a0b1c6d91d2904fe0b1816f027d060e4bb8d8912da30243ea873105fe41ec28e416f84b6263482c4163864204fc3658735081d04fe0c1822f02ee04fc06280c701ce042c0a18163131e265463c923d1b121ed43dc84270689058e0eb86ff021602544088147024a0c9c75480a702c605bc196838a82c7169c3ea87310e3e1ba429283950c5a058c34e416f850e01a40b7843325721034148873b041905be143816f04c9051e408837305ae169c0a387d90e6224c40c6416f83aa0c6c153413f86a2060c1178177027e079c18a82ef058a0a8c3cc87570dfe0a9424d82f5064e507422888f702dd079e0c1822f02ee04fc3cc896f1832328c7018c5b061225bc63c87b90592306462d89771b123c741a2413f8eae2a3c16789bf15b229e43cb896f12ea25b44bb8c79177a302459c8d891e3a204406f8aa326960294754889525561534200831310de09dc7019287027e079a117c183045e031c07380c5072e0c84085809502861b6437f8261024a0c9c150827301de0e2c1f5832d8faa114438f816e85431d5c150882b131d0a863ea83e50e3e0ce449942738dfe0a1c132841b25722e34139820f0ab21a9a132c28700d2075485782a1054e099428d873b1e0d098637f832102861b6409380ef0b4a09844c8899507d624444478d8906560cb46bc810f096109861b983e704c20f940a38930872f042c06286d903ae414c10787f0845f08bc1a8c2af13b62a743cc896f12ee31e491e8d8906a21ee416483458eae0a4a16bc6ff04c3119c13042a588ce25b460487570dfe126c130ccf902df01a45b386eb0dd2103420282b3054a10cc0b741278dfe119c1e48127297a080c29692b8845f0c8436c839884370a1c1e48127297a4ae416b850109c61342093c4670066049a0eac06903aa0a5c152834504c1071637f86d9284e3aba0c1c183018a0ba40bb81d7012a031c0e280ef00231bfc117899101fe223c6dd916f1e22004438f82cb081907160eb809502aa03fc2dc80c50286042c3ab821b1cae0494193822f1322263c4ca84bf1b7e36ec63c89211ba236245b68f1d163a071422f845d106e1e1c2a489e501810ba6063840706421b6408581d7217a263c20a87d4851f1b6437f838507d1060e0c182e90f320e5c57f8aed150e50644ed896d19122b4c8b78191050a0a3c5584397830605dc1748799072e25b4604822e872f25b460489b715762adc53a87d90e622044559807f032220a2174c18302ee0ba454e839715150ba61748ad3055e1e5c4b78c791e3a25dc6c489db0eae0efe3da8b1d1a0a20da174c18302ee0ba41cb831485d30ba41cbcc07045f1bfc3ec87d5072e114438f8705004a08bc6148f6b068a10cc20942e98eae26dc55d8a750f2e25bc4ba896d12ee31e45de8c091b123c744088ab305d22a7c11d8ea9014a22542db8461062616441d080c085d31bfc2dc82e918522812174c3730f2e25b46048975177a083c174896d18120efc66f4399882a22320c1c18305de2a741bbc3210db2063a0c1c3210db20ffc15782c503061e644ba896d19fa30243ea871f0dfe3abc3bf84d30b0e06fc1bb851883070ffc15783210db20e6421a8183063910d63ca896d18121f5c20ac71f081f1bfc00a43998732139479494bc87ff0ffc203c39909ca0d1436c86ff0f223a540ca43998db23aba0c1c3210db21bfc75783991d2a0e142738265068a4ae412781830046104c028849305350ffe36c8e0106422b0c0c7c18f0f290b6e19e8467078a1b6416d8e95070a06548b880eb01a61a7c0c184e7049d0ff619e8f9687331bfc1cc427d8e0a09f21facf1d08c10fce2728f5887e3119c19e80331d1e1044767809f095d0946128874b08d20acc8c343e9821642f44c787d91ca21144a5e812487930cf48e8823f1f3d030e74780c30d92218c992930b0a3600c2009c013081d0e7600984068737004c1ff426f802609ba17bc01305ed0bce00982f2861f004c187437f802611f2007c013001d0c0e009830286ef004c21f435b8026293212ac01304a9) (ReplayFast.packedGroup 6 0x67c003800900b60ed453489a701721e544b7896d12ee328c7558dd11912362437c884d056102e618b8007045e01fe1e28d3f08e60f2433b930280b7017418b819f000e016c3cc896f18f21ee420d807f23a2208c002405b80ba11cca5e80b918fa106c060833d07923a2402d930281831e5c4bb8d8912da32244ba8cfd12de210418b819f18fa10842148e030df21bd40cd8007007e29744db85cd1852019c559847b041e23942cb8f1f090e0d5a05cc05d08e60f1495a819f0012273c3cc896f18f220aca3881310a29017600482eb00ba159a040ce1707e1018e038944c80bb002400383cb0063002417587991c02037a003c081000e0bec17782c505460ecc3cb896f12da2ce4644803105ea0c9c11d941d0706072402e819f00c60ab42d68bd90ad22492031c00705de00c417a8327001202041d982c50f2e25bc02e819f08ea0a8c4ba8b7d059a15944b68b3904760e0ca0e81c912ee362442082fb026e17d406083e700260db420d8ee3219e02e40318d20818317d40e482ef05ea0c9c00482cd05f604dc1358087018207dc20f8b2f0426433c05c84b68183114c17d867302421624060412188a60bec14f405d85de0ecc1518009058a1e5c4ba8b7d059a1594193896d167208ec1c1941d039230244b7884105f60bac1ad881121d63b8c6e285b70d22180405c8ceb015a3ea2018c081000e0bbc1d9879712da32241e3805d033e11cc01882ad1f1e07d45204031878e2ecc9a08e550aca01ca003c1370102049c0998317000e05b40a389cb155229fc19387970fbe25b44bb819b112a2ce46c484b320d9004e22a846d1dbe19dc3f9930305a207ac090803103be4bd44ac859f19ea004c0bf82f900f5051e0408127026e04cc18b816d033e1f4c00387971c0631f40cd897512da25dc37c84290842394c5be8b39191236240c78207094a019c46c88ef11f2051c046cb2f154a29ec193823b283a12cc0b4919108c5013e1038a9f14ea013c046418f8102049c003879712ee36244b68b3912ea2df44b78921026e04cc18b819f02da31f421084290836380c37c819b0fa617d40468207165e019c2518461120a23e409f816f064e3b8c23a84b30efa12dc05ec5290b6e18cc05e911c82df0024551833f08f10236003879712da2ce44ba8b7d1ca625bc6fb8a9f136e29d423a84a500ce08eca0e88d911de0e0c0e4836d08c61adc0468f05139a13ea0b6c0070012273c5558a810f2e22544bb8e030fbe058e6c482928267002417580070012044c003813302c604b65548a7f064e1e5c09687df12da22546048ea91936066c5184163800e5132099c00700122be44e78aab15021e5c193941d12de25b44bb88950fbe117c22e8c7918123624408869d0b6e00bc2304127810204cc0938473078e00cc19e856f03ea3a7c12f82d11efd049e040813300120c5c0a483b31b9a049a0a4cabd027a2a02099c08100120bac08383b30acd041e00482eb0f3203ae09b83e2810303ac01a80810012038e0e882cc8103038c0838317033e03ac01a8267026e0204103879912de25d44b6897718f233f45be8b391912362478e87b5163a1ee459786f700ce128c20088e511de2414418804d027e14540998637158e051e4268f8e827f1e644b789211832169c5d485cf0c5a07fc29441338bea2cbc2e68637159623e408acaa102d20c9c25982410a990206083819f01c60c5c075803500122be44e78aab064e1e64024896f12da25dc28a8c79167232246c48081163a1ee42598acd22de2b9c5a6877b05c2447433b885081c7041c18b819f01d604dc07185f51bee0c5c0cf80350012081c3cc8e0312de25b44bb8c79124242f459c8d891e3a2c74a388a9f157612cc59786f708ea019c23089050b6e0454294911d0b6a10aa093ce011565041e02f80eb00120bac01a81070227369c446410781d600241758035026e041c3cc896f18f23c744bb8d8912da30244e08c9b1bf62aa48758ea90d3a00bc5184107806a00243cc896f18f23c744bb8d8912da3024103813715f22aac4088ea9014a1a74017890f0da503ae1ee805d0fa6067c18b8473256a007c071833d1a7e4b9c74f917105a2005c3f985370dd21bd4075838f0e1248fc0b885650f6a25f446e862e81d706541f940e380fe0b141569239037d01fe1068794803f11cc0cf83dd024600cc9a081cf297a4cdc33b8f8125ea13140f581df12b23bec00f924902ca01dc14182dc80bb002417581370f2a25b4604805d00bf0024028c37f05d5008e1ad888c802b4fd41a180c48013002409f816f0069002602380088023119c2554009801204fc01a801502160314063809501de004405f83b102aa0ba40738d8f04c2075a008c009002a03bc04a80c7018a04fc01a80ff004605dc0eb813f006a0044073938317c6051a011c09509ea04dc085805f01ce1694099826120e205241a680e303ae116c22c869d1be10056004813f074600544d78a9d152a2a44011807114b20c8436c8051151a0a6c27a879500fe3ab4118897512da041c5be8c0919121ad4398880c80472a4454e813f006a0dcc09b802315190056004813f006a0dcc1da801514c629bc533802314bd005609f83a3006a0ecc004805f02ce03ac37f86d90642119c00a925f023e07ac1aa816d04fe1a82075c13f006a0ecc02f81c480fb3064245882a80bf))))) (q (q (q (ReplayFast.packedGroup 6 0xa4004904e805300a401a8005076646b40ee402980120bac3cc896f12ea25b44bb8ca318f2394c6048d89005226bc54b8eab0e622a3467389b500ba1be43db82c11ab500a60148005020e00c4004879912ee32cc9ea896d181225bc63c82eb0d5200bc02f89771b120cc2017c0090f3225b46448b3918122aac5348ae7064e45ec7548f7502d61f52015c0eb05d500a601b8177005200d41d9947500e100a6004804f0f3200a400482eb12de25b44bb8c79181232cc6c493d5005600bc02f8330805f00a401b802b028225dc659896d18124f540048d8912de31e4002811105d651cc5558a811e3a22543ec84510f6a1bd441b91a3005e0784045402b805625dc00480371b1205dc088808103c900ae002800900560baa014c03702ee00241758799026e25bc4b6897718f221046048b391b12016c014806300be0132031c00915562a0478e8327112a3aa48bd86d3005e41ec34e405b801200cc0c58a54806f001401b8389006900de0048037009f2a5c3cc8cc712ed00de00482eb006e1e64002838912de25b463c8841181200a4027805b00bf43ac75489c11e3a017664d83ef0b6d016e4bb8d89000a0e24198404f800a0e244b78841005225dc6c48c7900122aac78e832700b61ed41388836806f00241758799000a0e244b7896d12ee31e44208c091672362401b8029009a3aa41408861138204dc64d86d30d3a00ba026c3ed154100de002802b8d52060a014c029005633ac4d94007938241741fa40058012001c00282ef058a0bb41668795076a25bc4b68c1910822ce402682f5006e0a8c0c68dfb055e067c89b82cf169a01741358087009d01760048478809f0c9c3ca896f05f60ed44b68b3904764aac08481051bf60abc0cf8475283a25dc6c489751ca6210469e8453011a19cc2c4880b0d1e180409c901e806f0014177804d05ea0c9c00482c5059a001c3ca89771b1225b46448b3912ea2df4729896f118e210417682fb00be067c3dd8475055a013c01b826b08da01741618597037d01767738565089d00de19383b5083a46dc88c82c7042a0aec01b860110160fda027cd1d04ce0c9c1da82cd058a0bec02780631dc601742c487c31e0a0c1202ec4a50946220402e4063859a0bec78d81a680bf0024039404d800a0bbc00382ed00120b14166879512da322402f82a3009a067c031879512de30640cf9137059e21041da85b91cae09ac043879512de25dc6c489751ca6210402791cb011b0ed469e82fb0ec61c9437e873e80e70b141668dfb05d5017e002879512da3224026819f00be018e15685ad0695017e00282ef000e0bb41da8009058a0b343ca896f183201340cf9137059e0f14239826712ee362442094bb00fe12d4272826b1a7a472c02f841d1b42083c2b286a480bf0bb43ca89771b1225bc027897516fa210417d8461094a128c4408b2f0b6e08f402e404f83c6339c0df404d80be00160048005062e2a543b08a96800b0134003800506320024031819f009e2aa453f8a67049204f44b7896d18fa2aec60c8c89083611b489b87bb1dbe2b6457291df08f1013e0038005009a018c0cf87d300e60c643cb819b1c0631f44b7897512da25dc37c841b085210844908e5316fa2ce46448d89040e2cbc252806709da128c23088d911de241443688f9017204fc027808d02de0c9c771847509661df405e85fa80c701cc18c800905d6018c0964073863200244e78aab150229a43cb889512de25d43ef8c7919fa1ed441b854b0a924144566405d8432035c2fd404d80ba0c5c0cf8007000a0c64039804d040e1e644b7897512da25dc63c8921217a2df46448d891e3a27043da8b2f0dee019c27684a3120a21b405c8ae5154a23e41938ee308ea1df4067404d80e6017418b87d3000e001418c804d0f322aa4533830312de25d44b68977064e1be437b8c791ca62ce46c48f1d165e12cc3998a311e0a2734565404d800a081c2fa807300ba067c18b8267000e0c643cb819b1c0631f44b7897512da25dc37c84291082394c67e8b7d16723624597846108021294033882f114a23a447c8cd31102239409f81150b2e273487386370d1e0b9411e804d0d6608640a2888a80e701740cf8317000e001418c8009139e2aac53483270f3225bc4ba896d12ee31e4420882b19fa32246c48f1d163a1ed4a388adb0f761bd45a68acd106e182494385490a9630a4291820f028a0d5a02ec007000a0c6400482eb022600241758007000a0c643cc896f12da31e46048f1d00ba270464d8dfb155243ac754905d146101760048007000a0c643cc896f18f23c744bb8d8912da30241038af91556029440883271d5216dc02d827108c1016e21387b7058e2212002c00700ba0c5c239805b00e2067c00480730f3225bc4b6897718f2248485e8c891966362458e8f1d0f6a1ee49ea841b000a1bdc200886701722adc0f3833d169a1e4205ccc771f1e3ecc3444005833e0524573800502e231da039c19f00e629fc5338249027a25bc55d8c19067a44dc7cb8ad880e702e40388e0318fa1bd420d80c1067a3b7c0d5807313490306038879712ee36244ba8b7d12de21040cf8c7d084210a470186f90dea066c01f8a5d136e29d42dc84010f2223e419280f120aa11d461485dd041e035a05cc071033e00244e781490f2e0cf44b78f9710562b6a02dc05d062e) (ReplayFast.packedGroup 6 0x1c0778e49001a243415c88dd16d6012463b8125083623b2006c0ef01ce169c08581431af202eca8b88ab001a37447a4891b1266150c0ac84b91bd60cac121400d8dee1be403388e509ba003458689730071001e00885f5003e11b40cf80030062039c2d3810b0012025408b80c50286004c0aa8027017e2d0c4868913183224445d28e531266260c59787b5000e1bd447488f908aa19dc3f982d1037a16dc186823902a5009e001801108da042c06280e50066028c02b8003033e169c8ef8009015a042c3048791206e009c2698b248027007c008819f000600c407385a70216002404a8117018a099c03f8125064e004c05f81cb21f601245a18693084e243460c837504322ce4499810510fa12cc59783110a99004e001810b001200c407380c5003e004403f8125064e029c133846d033e045c1ee80ff009a004c1cd841b0dee2e3402a8306809b1bd438491450f6a4ae40f689850952394c017c30b1ab5009e0098455257225448eb401f8022067c001803101ce169c0858009012a045c062814303ae05e419490bd0842414c017943f130625f4053891b1266256c02480db0d221a4c4888beb02b202fc216860101de227400f8155042e091c1fc802702ea1c9200fc0030286025434986910c8e2204300810b018a42f44ad8009022e099c00f820506ea049415f82bb0ece518c2c7880a8063000c00481170022067c04a804d0062016e07780599c9203fa02bcedf079e106c0ea40318006031400885b90012045c23c85b90c12139427f84b51cae0494193846d0b9a042c0a180ff0b2e015c38f82d1063e43cc01886f50df230a434f820f05160a345c6841b085212a403381e1039a2394347861909be24d42758d6680af2dd400b8dd908a90136008819f0006042c04a80c503ae42f448d804d01de45bc07f404d8006042c0048011033e05e44c188ad018a075c01780d520a6083c85e895b116e025408b85b901fe1e44026812500b218744de893b00ae139c17b815500a6524c11d81030169016607f85970652042c85e88b712b600144a1893311e600bc2108143017e4464597868f0966051409c85530a4202d4357843080af47942dc879107ba18744de80ab0196139c168820b04f62564379404d88e603c42728c2925b617c435186f5228a02b46ad81b3078a241a01bc38902a900c637b85931ba5004601480090222000c0638117018a050c085803701ce00c40b9804d01de015c3ea8011024a0c9c0b080a7000e37b40ad40578012055c08b401188ce0cf4001810b0012045c062871f1d82027c00880bf00de34c2008c33d078e4b9c74f80110e123efa026c009000600c40b9803701ce00a40638117009a049402b8059024a039c07f80ed0812132202cc00302160024063811701fe165c2048dd30dea468c153841880af002400181170e3e03fc2048101228a10cc0c390af009f4244061404d8012000c0188173006e039c08880c5021600cc05f804908360fc2024c0e10f7209b44c1878b12222d0a018c003021600dc07380290012031c08b80c5028600c4077803f024a0c9c08c838b014e0fac22e845f0752102c6f884270ce500c601486cf000600dc07380090222031c08b80c507120494018804901fe102414380588093000c08580c50012031c89881d7022e03fc20483dd04a20b8c15384190dea482c10e40318d9e031438f8e5b23be00c201bc0030012031c08b80ff202e000c01b810b0012045c07f80c702e6165c08880c502861c7c0268125009e01240a08bb7081624c40f083471879013e21992b9169e451427389f0809b119c09a8e56806f000c004811701fe031c80b8003018a00240148037018e03bc01f81250d9e03fc08b8049017e04345db89351b7e223c65092aa8093000c06280090216031c08b8597028604dc5db840b126624c463c8c091e3a0ea201fc10b235a19d40eb871f127d00de3678233022e03fc2cb80c70712049458f80318d9e042c38f8b171fae182411881d701ba02c2017c3290c1d00a600180c700120622002cf1b231d000e001800903620b32001c00500520c5c01780350f32081c018802f006a000c0028029062e1e644bb8d8912de42f463c819f0f6a1bd401b803f08da448c3a3814c806f00243da86f500323e9a017c00300520c5c002802f006e0ecc8d6822e806f1e644bb8cb327aa00c6026879912de31e44e0819f1e3a25dc6c4896d191242f44908c190f6a00c437a86f7006e100443380b8805f00a49848004800700a418b8005026e00bc01a8049040e1e64001804d801225bc63c8f1d12ee36241df8acc80930014017813700520c5c02480350f3225bc63c831713823c744bb8d8912da2ce485e8207000a1ed437b8461009a0b84044867710661a3c2cb80911565013659785b70d12373442681c31a862a82024c009033e00d43cc896f18f225dc6c4896d1672081c5558acd00922c741938adb0f7212cc30e85b90ef60b8402b402f800a00a418b8473261200bc1d9825307724ce497d8577294100be0028029261204dc18b819f00121e644b7802f0007067c3cc896f18f23c744bb8d8912da322485e892118322c743da86f5006200dc7c78003109900de00c8ab6805f046c01740319e3a2c743da87b9165e1bdc0188c5b137d00c60338401120a219c09f80b915a900be03e8ada8053)) (q (ReplayFast.packedGroup 6 0x106c2ec80d5074a26fc049c02915c102360ae80028113000c30e809b242a15649a7403d80060cd411f82a7050e01f46a4812307f61864280858101d2034c16f821100f22684155803c80fb000c7cf809280b3000c1e88f88800b001403e80e2800b001c044800500b2380c37a80cd008b1204001404192de30640208bc10089022e00185f10bda1a6c272889a81131e5c4b78c791b6a1e5c4b78c790f6a000c0038059000a1554066805f8b7e1d1c375805f05fa43dc510407d80e20012007c07f0d961ffc104800f00f9021e001807f0d96477c9ae8390809b000c1de833500fe014c365804d00d633a40b3407f80061b2c3a28299045611046ed8ce080fb09e412e4073800628b496e86cb003201ec07c85db032a155416585f1068217b427283d3275a0b7c07a80d319d2182c1c840718d96006412d89a107c101064df804080bf000c2dc867f1aae1bac34382fd2649010e00183bd066a010c1ec806a80832b840208ab4808b328c01482ea8087000c1de833507b22f34049947f09420f0c4118259002e0a2402181db099501063e88ada803348b4001400f8e7a3bfa002c07300be0014007826b05da0b14166879f12ee36244b68c89167225bc17d819f00320b3c2d3839d165e305406c82ad00820bd41978475087612cc03884530aa5010600183bd0b8a005200cc2c50f3e25b4644819f037e45bc5a680030aca0112007c0730f2e25bc63c805f033e01043da800512ee32cc9ea8d8912da322459c8c190f72003c164808720660064597819b00fa2edc045407d800601cc3cb896f18f2017c0cf8c19000a01043da87b90592021c819897719664f5400c86f51b1208ac5db807c808b007c3c880ad070a4eb2020c003000a01cc3cb89771b1225b4644896f18f2017c0cf87b50f721bd420d804500fe02240568385275a3e5c5db80408113000c9b1822b07a230a41ef407f80e61e5c4b78c790f6a1ee4164800512ee32cc9ea8abd159a29a48198837003e15242a58715150101160019549162217640568225070a025a00ccc1915b6169c0a885ce801f000c0cf83bd19261bb40818018800b011403982cd04d604dc02f819f00fe0b3c005839d12ea25b44bb8e53167232246c48b2f001e0bd419781bf09660d4c347800503421a72007c003033e324c0338103001d01fe0018045058a01cc17d88c300220a8c05682ad037e01bc3cf819105e90116022807300be067c056879712de25b44bb8c1918f22ce46c4807f0f6a0204044819b0df2021c8198b2f1b9a022e5658aa1137629dc1978461035d02264e7802115b5021e4db8abd156a4174006408180061ed437a83d323f20cd41bc8c9280ff000c039879712de31e402280ad07a6000c8fc87b50f721bd420d8385015101be00183d323f2065400a401980061ee47c7841b00322b52022c0030f2e25bc63c83d700be08ac46187b50dea1a94269804508e6324c9ce92b509c645c2022c05f033e1e5c4b78c1900de000c02f819f00e61e5c4b7822b18f21ed437a807d12ee36244b68b3912ea394c3dc841b08464b149b1832501aa01144df8adb1546151c25980050ef501f656285a702bd01ce023805e80e30cbc7c3838102120d62037cf631569019e00183c10909018600186ff080a1ba49d6879105124f7495d405f80b20abc011805900be1d5c0a7800300b2057415182af04d60b14030945b05e9018602c805f004e0ab42d6879f1b1a0d2a02fc059055e008c02c826b00be000c162815d05460abc005896d1672322403082f500c60ab41a78d2d037d018e143801480bf000c162815d05460abc00d84d905e9016602c805d80020baa02cc00115861d5c4ed879718fa380c4bb84250846058a00dc01b0091015e001903f094e1a9202ac9b300510076001801d000622d4670833505221ba474f925e809b000c1de91f9003a338445a869f09c62fb2024c003077a0cd41428f79116a139c16a817a807f000c19a83bd007222d403c947f2062312c095924721b608ac87f40018f2e25dc6598ca307c60004014403980060ef419a80750886532caa492d2806f000c45a803580f2451414891a480670a5c8d2403180064b7403d82a9045a000c0f983708027000c19a83bd1ef2007c0094029800e0c22013c00302ba16e419a83bd1ef222d4670807909ce4aec09483850a6213fc4c48bcd28fd007e00183d1045625a407c914506d1006e00180110b720cd41de8f79116a0b541ae40198646176200acd570005004e05690468023000c1e9861d01f5003600387b908ca2742004cbcd036d001e1a48003800e00d400180c50012003400880130216045c07f839b0b2e1bd44f685bf0e8e07d40eb8025003500460038035001a000c00483a3022e03140638111002203bc01f815502e60054233833d102a08d42508103011607840f680ff0b2e0e9c2d6914507b1004e003930900690046001800d000e00d40088015006d00460068007006a000c0ec803302e500360018029012a067c006800901de016408b400d800e00d401483a30b8a000c0858009022e031472b81d7217a004a003c011000e1d1c0cf80030216002408b800d01ce0ce4009c9330805003600880070006042c004811701fe165c0068e43003100360018009022e03fc21b810a800f000c04a8011033e002408b80c50286042c01880e7003e) (ReplayFast.packedGroup 6 0xa14082825501ea451406a80ba80470124009c0010056001404480a7055e008c0008037058a001404482a305ea08ec02a802b00ae159405180b904de083c0098066806f000401580050112029c1578467012e3384446871f0205000601b8001009f00ac0028089014a3dca01bc001074600ac0028057006e03e40248f72806f0004015800501123dcc03e80dc8043008456d400180ba00dc000879712da322400b8aed0056013c2d694cc80bb017401b40db802a0a2412c80b8813f3b7c46d405d800a45dc082405980ae016412d86cb0dfe1cd417e8eaf020a1ba43628b851642071a00bc00500ae48ec05c82b504ae036c00b80550c1a42bc0d480e2806f00dc02e4085a572015c0428411030e402a03ec02b000a015c1fe807d0f221c248ef92b9013e02e41c68ede8167365c7b140af80ee02ca052c00500aa00ac24c80e4806f00dc0028757005a0086015879712ee32cc9ea8020806f00ac3cb897719664f5401b80a515c101f60748015040601f201bc0af000a022401b80dd800a03a402a802b01ba02042338e8f0402208c1cf40af8dfe00ac3cb8005011201541fe80a30172037c0d6820f1852004c05740df800a02241f380df006d013e0028055005602043ac4049800a015c7cb802b11b60ad412c841704960f3c02481ee804b015401292b7009d01b602a80db08d601b2074c469056603a2084c0570e8e4adc46d4003a576000a083c8a9000504160cc8002820707c400140cd8682000a003c00701990406343800281f751fc00140f99f12000a07bc007103903ce2e1800281e31de400140eda0ae000a075c8b5000503a64cf800281cb176400140e38bb6000a070cb2300050376588800281b7088c00140d983fa000a06bcc510005034e42f8002819f411c00140cba75a000a062d03f0005030e99f800281831d1400140bd9c82000a05cd281000502de0bd8002816b4e8c00140b39f06000a057d361000502ae901800281534b7400140a1a83e000a04fc0af0005027600387b0812f10e400140939ef2000a045c67f0005022676a8002810b38340014081877a000a03bc0f9000501be079800280d70d8c0014069866a000a033c36f000501961b5800280af0cdc0014055885e000a028c361000501361af800280930d940014041844a000a01fc22b000500f61e98002806f000c19b80a325020e4a016c003005a0a24720402d800601a415a90af23f61c0c1bd402b8006001419b842f07a644343bc878306d601dc074802b033e0214628846d0326267c0f5809f095100ae001802b000a4e8c16783d3066e10bc1b580d5073a00da015c02b00060f4c0028337085e0dac06a93a30eae00dc3ca896f1946306401689d1137d00de0018005066e1de41448790805b0084049401d80060a1c217833704d1004e1b38002800b000c00283a3002600740168f730dda32dc0018005003a00b40098f731926040c0cf8f8f05620edc53d402d80060074009819f000a00b405a8c9300ce040c1568f8f10f625dc005402d800a007401b803d00aa015c009802d1b9a0142016c19f0b4e1d5c726802d004100f6003801d002600f46eb8795019a25bc0568c79010100f6001801d0026019c01b80b3066a00141d1804d044e027410084f0806f000c00e8013000a0e8c07b80fb240600dc02b81e9075a37340238a80806f000c0ca801101ee324c059804900de45c4273808b0aa2134435e825f0142143a00ec01f0026067c00e8003059e169c115839d001603544b794090e12057a00ec0030026067c00f801d0f2a25bc4bb8c1918f236243dc841b26c603544e88fb6803b011c009c795000600141d1801d002600fc01e8f73015e044401c80a7008200da02bca77075a2a8202ad3d114f1014655583ad150100f600980ab007e0074002803d04d601440018335074601ac2b086a9059a0b3c157800b015225b44bb82ad181232246c48bb70e62464c1e64051803a00f402840438e12010a024c003066a22d403a941e807f004c002803f012e0124053403f8006004c00283a301ee480c0ca803d1aae02d201ac0a10e920882009c013003a0bac00280b9006a1e5201ec01d005700ac3ca403599460f8c1d780548027000c009801d05d63ca475b4013803a0bac1ea8003007a007408882eb000a0e8caa4803925ba004c07a803f0f2a02bc605835b008200d201fc003025e139c16c80568027007408882eb00261e5405b803e80270074009403d803a00f43ca818505d500f601e8373003a04dc175879507c6019201ec003066a00741758005074640bc1fd845123be02243ca896d18121f5c1ad8041007902ae0028c01015602d205dc2cb0bd902e6157831d19bd02d615183ad05e901c617a83af05d90076038801c8163000c19a81fa8157012400240a980060cd4794902e814f0a8c1db82ec803b000c00e8005014e0bb41db815d0545029e00e82af014e0c7466f82ae814f000c1b9801d026e0abc14e8064812f2a1c1db8a6e803b001400e808d0092300200ec097000a0074046879512da32240248ad305ce2bfa024c79519460f8c01483b7135500760018097000a0e8c024801d015e112c001401d812e0234024816700a60072052cca30051025e0028097011a30040468097000a0f6c7b9409b8006507c03a8030812f000c03180270f2a25bc6518c790f72))) (q (q (ReplayFast.packedGroup 5 0x3e004807f0d96034c1be4005800200243658005145a02a4071800f018e0394092801900fe0554039801b017e0074077829500b2075a00ec0090d96001451680a901c633a4043401b8002049405080b50022032c81481d701de13ac22b80988013011c004801d00360004005800d00aa039c2d3805707ce031c199890d12fa24c408787b50f721a240d1809c803b000400d80c7012a008c0008009080e055405a80bf0dfe03fc0258095018e0ff4092823b0756007438f925f0faa01b44c88c29048a495200ec0570dd2040c2b8851b272a024c13e40098002006c00480ef003a039c2d380950dfe03fc9c184f51236172c49084d30c5a03b400185252349002600081d700120004005800d018e1d5c70387d5036a0b2407f8995084a20dc6c48d04801300340058001012a031c396872b0dfe02340aa801b003a039c2d381d7005224446df89d10b9e035426980ed1d5e1a94001820f001204940be823b19a238f419d813b046e0702004c00123be075c034808101ca04a4054853109fe2624004401d8002006c0638095003a008e000800b001a03bc2d680ff004634b200ec00103ae009c008812502fa00ac05f401b805a000400e801b018e0254006800b000203bc0738029111e06e200ec6ff050a022c08084e5052e03b48d2401b803a0004005800d03ae006c0468155018e02543ab86ff00c604940be823b08ae01045988da3131e0e8c1d58c79118e02fc81982bd0f6a20dc29f8031006e01d403780cb015600ca020c01b0e3e018201bc03d0135006e0008011003602fa015c001011a05541d580950476031c3ab84571f0e368c45d8dbf0e561cb45de89912326023c07f88a70191006e00d802d001600040468155024a0eac04a823b018e1d5c0eb817d08ae3e1c6d188b7117636fc395872d18f2231c5de8991057a464c18983a101fd008e4478028801b00040a1400b8002042a002c07719c20312000c00d0046000400280570f22067c015805501ae05c407e800b01c225bc156892118ed008602b8791032a01040848709015e4512009d1df01790036011804f0f2e25dc659896f18f23064000819f002600840cd8005014a11b401583e71bae4f5437a86f918fa0274081800d034606941688a611546052c03680f31de1008e002800108da005e02b8055013d004e023800180560004176802300e21e6c4b682f5191200dc00987bb002e0ab2009c005000200ac1768013059e008c038879b12da322417a805706fa3534156403780020abc1bf87570002004c002814f0059008e0528013800200ac011807105ea004c3cf896d19120014044802b05da005c15687bb021a) (ReplayFast.packedGroup 4 0x240018125018e087c0eb4003800a04440028001001e002c00480ff007203ac021800301ce169c5db819d126a106c4888b7b01c9000e00780eb00f245140408011019e139c0018107003202c45e680b701f615444c44019801e01e401a4011800a0004008839a802b11444274011801e1bd4060400f8002003c0cf8095002203bc07f8e490011004600280010016002404a801b02aa0054007819f0022039c009817d01fe014c05680c30b2e03648ef87910196006405f804b003a1bd43da892f0b9243ca00ec0d90bc2469200cc0cb033e0bcc01e8019007601ac028807b03da06ec0b281d3032d004e02a846d1dbe004a008c005000200240078095002a049400d8155047600442dc8f97017e032c1d584e509fe03fc056869f0302012c35180cf0dea083c026806b00a209d406682450366257401784a88037003c00080ff003e00fc0cf80198002002400580e70b2e42542d386f502be33ba00ac0090002003c0cf8095010200542e2805a801f000404a80ff018e4064004c0050002045a002c04700020034005800501ce00243658757018e003c07785a5108a00a492b891b12662444398927109821a1408785110239003e000800b000a039c00486cb001e00643da8983122202ca00cc00900fe1b2c00c86f504b61cd41f080251341)) (q (ReplayFast.packedGroup 2 0x19200ac0010012001c092800501de000c05a80bf021a249c22880168013003c0058003020a1bd438480150109001e00780050006015406d8e570102025c2338e8f102a3b7c0688193023e208a002c00300aa015c91d87911f2e0384078808280070004002839b001e000c00886f5000e017c02240038002) (q (ReplayFast.packedGroup 1 0x44074801301ae0244178817f1fdd000600080c7001a002c000800300ae015400280ef000e049400485ad002a039c07b8911111e353405f803d2982) (ReplayFast.packedGroup 0 0xf0002000c0108007008a451402b8791033e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471334 : (runProg 6 (evenMask 217) (s2471334,get4 s2471334 0) p2471334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h47 h48 h52 h58 h59 h61 h64 h96 h100 h114 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u117 (R u114 Z2519 114) 117) 121)
  have good : Claims4 f s2471334 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3301,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3958,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1456,(R (R (R Z2195 u44 44) u47 47) u59 59)⟩,⟨⟨(R u7 Z287 7),Z3495,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z4044,Z981,Z981⟩,Z1576,(R Z2432 u112 112)⟩,⟨⟨Z472,Z3665,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4162,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,(R u117 Z2781 117)⟩,⟨⟨Z610,Z3875,Z610,Z610⟩,(R Z1345 u59 59),(R u71 Z2003 71),Z2909⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3331,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3980,Z876,Z876⟩,Z1488,Z2265⟩,⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1009,(R Z4065 u100 100),Z1009,Z1009⟩,(R u96 Z1629 96),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z507,Z3722,Z507,Z507⟩,(R u96 Z1207 96),(R (R Z1824 u44 44) u52 52),Z2811⟩,⟨⟨(R u6 Z644 6),Z3900,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1374 u123 123),(R (R Z2063 u100 100) u112 112),Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z3998,Z916,Z916⟩,(R u96 Z1518 96),Z2311⟩,⟨⟨(R u65 Z396 65),Z3581,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4088,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1656 1),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z533,Z3784,Z533,Z533⟩,(R u121 Z1258 121),(R u6 Z1909 6),Z2839⟩,⟨⟨(R u7 Z691 7),Z3918,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1404,(R u121 Z2102 121),Z3198⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3436,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z948,Z4021,Z948,Z948⟩,(R Z1555 u32 32),Z2374⟩,⟨⟨Z437,Z3633,Z437,Z437⟩,⟨Z1110,Z4122,Z1110,Z1110⟩,Z1724,(R u117 Z2729 117)⟩,⟨⟨Z568,Z3830,Z568,Z568⟩,Z1300,Z1958,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,(R u96 Z1420 96),Z2152,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3311 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3962,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1465,Z2203⟩,⟨⟨(R u7 Z295 7),Z3503,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z4048,Z988,Z988⟩,(R u96 Z1614 96),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z480,Z3689,Z480,Z480⟩,⟨Z1158,Z4166,Z1158,Z1158⟩,(R Z1794 u100 100),(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,Z1349,(R u48 Z2013 48),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3339,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u114 Z884 114),Z3984,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1500,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3563,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4071,Z1035,Z1035⟩,(R u96 Z1634 96),Z2594⟩,⟨⟨Z516,Z3737,Z516,Z516⟩,(R u57 Z1223 57),(R (R Z1875 u5 5) u53 53),Z2815⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1379,(R u57 Z2072 57),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨Z925,Z4008,Z925,Z925⟩,(R u96 Z1523 96),Z2320⟩,⟨⟨(R u65 Z405 65),Z3593,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),(R Z4104 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1675 65),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z549 u44 44),Z3791,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1269,(R u6 Z1921 6),(R u117 Z2844 117)⟩,⟨⟨(R u7 Z703 7),Z3922,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1408 96),(R u121 Z2109 121),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z4028,Z952,Z952⟩,(R u96 Z1562 96),(R Z2379 u112 112)⟩,⟨⟨Z450,Z3644,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4129,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1741 u100 100),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z576,Z3840,Z576,Z576⟩,(R Z1317 u122 122),(R u7 Z1971 7),Z2887⟩,⟨⟨(R u96 Z768 96),Z3944,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1429,Z2161,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z846,Z3972,Z846,Z846⟩,(R Z1476 u125 125),(R Z2217 u123 123)⟩,⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z4053,Z995,Z995⟩,(R u96 Z1619 96),(R u57 Z2502 57)⟩,⟨⟨Z493,Z3710,Z493,Z493⟩,(R Z1184 u32 32),Z1800,(R u114 Z2790 114)⟩,⟨⟨(R Z627 u69 69),Z3883,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1360,(R u48 Z2022 48),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3353,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3988,Z898,Z898⟩,(R u96 Z1509 96),(R (R (R Z2300 u46 46) u47 47) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3569,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1043 117),Z4076,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u96 Z1638 96),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z524,Z3758,Z524,Z524⟩,(R u57 Z1231 57),(R u117 Z1884 117),(R Z2830 u53 53)⟩,⟨⟨(R u70 Z673 70),Z3908,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,(R u57 Z2080 57),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3417,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z931,Z4012,Z931,Z931⟩,Z1534,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3602,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1093 70),(R Z4111 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1687 u113 113),Z2678⟩,⟨⟨(R Z553 u44 44),Z3821,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1290,(R u70 Z1940 70),Z2849⟩,⟨⟨(R u71 Z721 71),Z3932,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1412 96),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3470,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u52 52),Z4032,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1566 96),Z2421⟩,⟨⟨Z457,Z3652,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4136,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z580,Z3860,Z580,Z580⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2893⟩,⟨⟨Z792,Z3948,Z792,Z792⟩,Z1436,(R Z2168 u122 122),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3324,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z868 u50 50),Z3976,(R Z868 u50 50),(R Z868 u50 50)⟩,(R Z1480 u125 125),(R Z2222 u123 123)⟩,⟨⟨(R u71 Z309 71),Z3517,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z4060,Z1001,Z1001⟩,(R u96 Z1623 96),(R u114 Z2580 114)⟩,⟨⟨Z501,Z3716,Z501,Z501⟩,Z1196,(R (R Z1820 u44 44) u52 52),Z2794⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,(R Z1370 u123 123),Z2034,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3994,Z905,Z905⟩,Z1513,Z2304⟩,⟨⟨(R u1 Z370 1),Z3575,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4081,Z1057,Z1057⟩,(R u1 Z1647 1),Z2626⟩,⟨⟨Z528,Z3762,Z528,Z528⟩,(R u121 Z1251 121),(R u117 Z1892 117),(R u117 Z2835 117)⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1398 u32 32),(R u121 Z2093 121),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3427,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z4016,Z939,Z939⟩,Z1549,Z2362⟩,⟨⟨Z425,Z3611,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4117,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1698,(R u114 Z2686 114)⟩,⟨⟨Z562,Z3826,Z562,Z562⟩,(R Z1294 u58 58),(R u70 Z1949 70),Z2862⟩,⟨⟨(R u71 Z729 71),Z3936,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,Z2144,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3479,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z977 u52 52),Z4037,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1571,Z2427⟩,⟨⟨Z466,Z3658,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4154,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,Z2768⟩,⟨⟨(R Z601 u5 5),Z3866,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1334,(R u71 Z1997 71),Z2903⟩,⟨⟨(R u1 Z804 1),Z3952,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1451 u61 61),(R (R (R Z2191 u44 44) u47 47) u59 59),(R u96 Z3294 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u96 Z3303 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3959,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1459,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨(R u7 Z292 7),Z3498,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z983,Z4045,Z983,Z983⟩,Z1578,(R Z2433 u112 112)⟩,⟨⟨Z474,Z3666,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4163,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,(R u117 Z2782 117)⟩,⟨⟨Z612,Z3876,Z612,Z612⟩,(R Z1346 u59 59),(R u71 Z2004 71),Z2910⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3333,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z878 114),Z3981,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1490,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3545,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z4066,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1631 96),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z510,Z3724,Z510,Z510⟩,Z1212,(R (R Z1825 u44 44) u52 52),Z2812⟩,⟨⟨(R u6 Z647 6),Z3901,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,Z2064,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z4003,Z919,Z919⟩,(R u96 Z1519 96),Z2313⟩,⟨⟨(R u65 Z399 65),Z3582,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1659 1),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z535,Z3786,Z535,Z535⟩,(R u121 Z1260 121),(R u6 Z1912 6),Z2840⟩,⟨⟨(R u7 Z694 7),Z3919,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1405,(R u121 Z2104 121),Z3199⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3437,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z949,Z4022,Z949,Z949⟩,(R Z1558 u32 32),(R Z2376 u112 112)⟩,⟨⟨Z440,Z3635,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4123,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u114 Z1725 114),(R u117 Z2730 117)⟩,⟨⟨Z571,Z3833,Z571,Z571⟩,Z1303,(R u7 Z1962 7),(R Z2883 u64 64)⟩,⟨⟨(R u48 Z746 48),Z3941,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1421,Z2154,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3967,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1466,Z2205⟩,⟨⟨(R u7 Z296 7),Z3505,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z4049,Z990,Z990⟩,(R u96 Z1616 96),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z481,Z3701,Z481,Z481⟩,⟨Z1163,Z4167,Z1163,Z1163⟩,(R Z1795 u100 100),(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,Z1350,(R u48 Z2016 48),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3341,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u114 Z886 114),Z3985,(R u114 Z886 114),(R u114 Z886 114)⟩,(R Z1502 u32 32),Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3564,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1037 117),Z4073,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u96 Z1635 96),Z2606⟩,⟨⟨Z519,Z3739,Z519,Z519⟩,(R u57 Z1225 57),(R (R Z1877 u5 5) u53 53),Z2823⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,(R u57 Z2074 57),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3412,Z161,Z161⟩,⟨Z926,Z4009,Z926,Z926⟩,Z1525,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3595,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1086 70),(R Z4107 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),(R u114 Z2674 114)⟩,⟨⟨(R Z550 u44 44),Z3792,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1275,(R u6 Z1924 6),(R u117 Z2845 117)⟩,⟨⟨(R u71 Z714 71),Z3927,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1409,Z2112,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3445,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z4029,Z957,Z957⟩,(R u96 Z1563 96),(R Z2381 u112 112)⟩,⟨⟨Z451,Z3645,Z451,Z451⟩,⟨(R u7 Z1122 7),Z4130,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z577,Z3854,Z577,Z577⟩,(R Z1318 u122 122),(R u7 Z1974 7),Z2890⟩,⟨⟨(R u96 Z771 96),Z3945,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1430,(R Z2164 u122 122),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3973,Z847,Z847⟩,(R Z1477 u125 125),(R Z2219 u123 123)⟩,⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z4054,Z998,Z998⟩,(R u96 Z1620 96),(R u57 Z2503 57)⟩,⟨⟨Z495,Z3712,Z495,Z495⟩,(R Z1187 u32 32),Z1803,(R u114 Z2791 114)⟩,⟨⟨(R Z628 u69 69),Z3884,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1362,Z2023,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3372,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,(R Z3991 u100 100),Z900,Z900⟩,(R u96 Z1510 96),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3570,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1045 117),(R Z4078 u100 100),(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u96 Z1639 96),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z525,Z3759,Z525,Z525⟩,(R u57 Z1232 57),(R u117 Z1886 117),(R Z2832 u53 53)⟩,⟨⟨(R u70 Z674 70),Z3909,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,(R u57 Z2081 57),Z3158⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3422,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z933,Z4013,Z933,Z933⟩,Z1545,(R Z2328 u125 125)⟩,⟨⟨Z417,Z3603,Z417,Z417⟩,⟨(R u70 Z1095 70),(R Z4112 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,Z2680⟩,⟨⟨Z554,Z3823,Z554,Z554⟩,(R Z1291 u58 58),(R u70 Z1941 70),Z2850⟩,⟨⟨(R u71 Z723 71),Z3933,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1413 96),(R (R Z2141 u44 44) u58 58),Z3211⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3471,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z974 u52 52),Z4033,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1567 96),Z2422⟩,⟨⟨Z459,Z3653,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4137,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z590,Z3861,Z590,Z590⟩,Z1322,(R u71 Z1991 71),Z2894⟩,⟨⟨(R u1 Z795 1),Z3949,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1440,(R Z2169 u122 122),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3977,Z872,Z872⟩,Z1481,Z2252⟩,⟨⟨(R u71 Z310 71),Z3519,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z4061,Z1002,Z1002⟩,(R u96 Z1626 96),(R u114 Z2583 114)⟩,⟨⟨Z503,Z3718,Z503,Z503⟩,(R u96 Z1198 96),(R Z1821 u44 44),(R u114 Z2796 114)⟩,⟨⟨(R u6 Z635 6),Z3897,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1371 u123 123),Z2040,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3995,Z907,Z907⟩,Z1514,Z2306⟩,⟨⟨(R u1 Z373 1),Z3577,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4084,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),Z2627⟩,⟨⟨Z529,Z3763,Z529,Z529⟩,(R u121 Z1252 121),(R u117 Z1895 117),(R u117 Z2836 117)⟩,⟨⟨Z682,(R Z3915 u100 100),Z682,Z682⟩,(R Z1400 u32 32),(R u121 Z2096 121),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3432,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z942,Z4017,Z942,Z942⟩,Z1550,Z2363⟩,⟨⟨Z431,Z3613,Z431,Z431⟩,⟨(R u70 Z1102 70),Z4119,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1704,(R u114 Z2688 114)⟩,⟨⟨Z563,Z3827,Z563,Z563⟩,(R Z1295 u58 58),(R u70 Z1950 70),Z2863⟩,⟨⟨(R u71 Z730 71),Z3937,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,Z2145,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3483,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z4038,Z978,Z978⟩,Z1572,(R Z2429 u112 112)⟩,⟨⟨Z468,Z3660,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4155,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1768,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R Z602 u5 5),Z3868,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R u71 Z1999 71),Z2906⟩,⟨⟨(R u1 Z806 1),(R Z3955 u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1453 u61 61),(R (R Z2192 u44 44) u47 47),Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u96 Z3305 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z826 65),Z3960,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1460,Z2200⟩,⟨⟨(R u7 Z293 7),Z3500,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z984,Z4046,Z984,Z984⟩,Z1579,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z477,Z3670,Z477,Z477⟩,⟨(R u71 Z1155 71),Z4164,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,(R u117 Z2783 117)⟩,⟨⟨Z613,Z3877,Z613,Z613⟩,(R Z1347 u59 59),Z2005,Z2911⟩⟩,⟨⟨⟨Z35,Z3335,Z35,Z35⟩,⟨(R u114 Z880 114),Z3982,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1491,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨Z315,Z3546,Z315,Z315⟩,⟨(R (R Z1027 u5 5) u53 53),Z4067,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1632 96),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z512,Z3733,Z512,Z512⟩,Z1216,Z1852,Z2813⟩,⟨⟨(R u6 Z650 6),Z3902,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,(R u57 Z2067 57),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,Z4004,Z922,Z922⟩,(R u96 Z1520 96),Z2315⟩,⟨⟨(R u65 Z402 65),Z3589,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),(R Z4102 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),(R Z2643 u113 113)⟩,⟨⟨Z538,Z3787,Z538,Z538⟩,(R u121 Z1261 121),(R u6 Z1915 6),Z2841⟩,⟨⟨(R u7 Z697 7),Z3920,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1406 96),(R u121 Z2106 121),Z3200⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3439,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z4023,Z950,Z950⟩,(R Z1559 u32 32),(R Z2377 u112 112)⟩,⟨⟨Z443,Z3641,Z443,Z443⟩,⟨(R u7 Z1116 7),Z4126,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u114 Z1727 114),(R u117 Z2736 117)⟩,⟨⟨Z574,Z3835,Z574,Z574⟩,Z1306,(R u7 Z1965 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3942,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1425,Z2156,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3318,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z840 u113 113),Z3968,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1468,Z2209⟩,⟨⟨(R u7 Z297 7),Z3508,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,(R Z4051 u100 100),Z992,Z992⟩,(R u96 Z1617 96),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z484,Z3707,Z484,Z484⟩,Z1170,(R Z1796 u100 100),(R u117 Z2787 117)⟩,⟨⟨Z622,Z3881,Z622,Z622⟩,Z1353,Z2017,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3351,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u114 Z889 114),Z3986,(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1505 u32 32),(R (R (R Z2297 u46 46) u47 47) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3566,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1039 117),Z4074,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u96 Z1636 96),Z2610⟩,⟨⟨Z521,Z3741,Z521,Z521⟩,(R u57 Z1226 57),Z1879,Z2824⟩,⟨⟨(R u70 Z668 70),Z3906,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1384,(R u57 Z2076 57),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z162,Z3413,Z162,Z162⟩,⟨Z928,Z4010,Z928,Z928⟩,Z1526,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3596,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1089 70),(R Z4109 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1681 65),(R u114 Z2675 114)⟩,⟨⟨(R Z551 u44 44),Z3816,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1281,(R u70 Z1935 70),(R u117 Z2846 117)⟩,⟨⟨(R u71 Z717 71),Z3928,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1410,Z2117,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3446,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z965,Z4030,Z965,Z965⟩,(R u96 Z1564 96),Z2419⟩,⟨⟨Z453,Z3647,Z453,Z453⟩,⟨(R u7 Z1124 7),Z4131,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1748,(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨Z578,Z3858,Z578,Z578⟩,(R Z1319 u122 122),(R u7 Z1977 7),Z2891⟩,⟨⟨(R u96 Z777 96),Z3946,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1431,(R Z2166 u122 122),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z3974,Z850,Z850⟩,(R Z1478 u125 125),(R Z2220 u123 123)⟩,⟨⟨(R u71 Z303 71),Z3514,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z4057,Z999,Z999⟩,(R u96 Z1621 96),(R (R Z2511 u50 50) u53 53)⟩,⟨⟨Z496,Z3713,Z496,Z496⟩,(R u96 Z1191 96),Z1806,(R u114 Z2792 114)⟩,⟨⟨(R Z631 u69 69),Z3885,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1365,(R u48 Z2025 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3373,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,(R Z3992 u100 100),Z902,Z902⟩,(R u96 Z1511 96),(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3572,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1048 117),Z4079,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1640,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z526,Z3760,Z526,Z526⟩,(R u121 Z1246 121),Z1889,(R u117 Z2833 117)⟩,⟨⟨(R u70 Z676 70),Z3910,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,(R u57 Z2083 57),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3424,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z4014,Z935,Z935⟩,Z1546,Z2360⟩,⟨⟨Z421,Z3606,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4113,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1694,Z2682⟩,⟨⟨Z556,Z3824,Z556,Z556⟩,(R Z1292 u58 58),(R u70 Z1944 70),Z2857⟩,⟨⟨(R u71 Z726 71),Z3934,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1414 96),(R (R Z2142 u46 46) u58 58),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z975 u52 52),Z4034,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1569 96),Z2424⟩,⟨⟨Z460,Z3654,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4138,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,Z2753⟩,⟨⟨Z596,Z3862,Z596,Z596⟩,Z1328,(R u71 Z1993 71),Z2896⟩,⟨⟨(R u1 Z798 1),Z3950,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1445,Z2170,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3978,Z873,Z873⟩,Z1486,Z2253⟩,⟨⟨(R u71 Z311 71),Z3521,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4062,Z1003,Z1003⟩,(R u96 Z1627 96),(R u114 Z2586 114)⟩,⟨⟨Z504,Z3719,Z504,Z504⟩,(R u96 Z1200 96),(R Z1822 u52 52),(R u114 Z2797 114)⟩,⟨⟨(R u6 Z638 6),Z3898,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1372 u123 123),(R (R Z2059 u100 100) u112 112),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z3996,Z911,Z911⟩,Z1516,Z2307⟩,⟨⟨(R u1 Z379 1),Z3578,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z4086,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1650 1),Z2630⟩,⟨⟨Z530,Z3767,Z530,Z530⟩,(R u121 Z1255 121),(R Z1900 u69 69),Z2837⟩,⟨⟨Z686,(R Z3916 u100 100),Z686,Z686⟩,(R u96 Z1402 96),(R u121 Z2098 121),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3433,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z945,Z4018,Z945,Z945⟩,Z1552,Z2365⟩,⟨⟨Z433,Z3620,Z433,Z433⟩,⟨(R u70 Z1103 70),Z4120,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1716 u50 50),Z2691⟩,⟨⟨Z564,Z3828,Z564,Z564⟩,Z1296,(R u70 Z1951 70),Z2869⟩,⟨⟨(R u71 Z732 71),Z3938,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1418 96),Z2148,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3488,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z4039,Z979,Z979⟩,Z1573,(R Z2430 u112 112)⟩,⟨⟨Z469,Z3661,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4156,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1769,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z607,Z3873,Z607,Z607⟩,Z1339,(R u71 Z2000 71),Z2907⟩,⟨⟨(R u1 Z811 1),(R Z3956 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1454 u61 61),(R (R (R Z2193 u44 44) u47 47) u59 59),(R u96 Z3297 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u96 Z3308 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3961,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1462,Z2201⟩,⟨⟨(R u7 Z294 7),Z3501,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z986,Z4047,Z986,Z986⟩,Z1586,(R u48 (R (R (R Z2457 u44 44) u46 46) u47 47) 48)⟩,⟨⟨Z478,Z3680,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4165,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨Z616,Z3878,Z616,Z616⟩,(R Z1348 u59 59),Z2011,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3337,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3983,Z882,Z882⟩,Z1499,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1034 117),Z4068,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1633 96),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z513,Z3735,Z513,Z513⟩,(R u57 Z1220 57),Z1857,Z2814⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1378,(R u57 Z2070 57),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3388,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z4007,Z924,Z924⟩,(R u96 Z1522 96),Z2317⟩,⟨⟨(R u65 Z403 65),Z3591,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),(R Z4103 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z539,Z3789,Z539,Z539⟩,Z1263,(R u6 Z1918 6),(R u117 Z2843 117)⟩,⟨⟨(R u7 Z700 7),Z3921,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1407 96),(R u121 Z2107 121),Z3204⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z4026,Z951,Z951⟩,(R u96 Z1561 96),(R Z2378 u112 112)⟩,⟨⟨Z448,Z3642,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4128,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u114 Z1736 114),(R u117 Z2742 117)⟩,⟨⟨Z575,Z3837,Z575,Z575⟩,Z1312,(R u7 Z1968 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z760 u32 32),Z3943,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1428,Z2158,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3319,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3971,Z845,Z845⟩,Z1471,Z2214⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,Z4052,Z993,Z993⟩,(R u96 Z1618 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z490,Z3708,Z490,Z490⟩,Z1176,(R Z1797 u100 100),(R u117 Z2788 117)⟩,⟨⟨Z625,Z3882,Z625,Z625⟩,Z1359,(R u48 Z2019 48),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3352,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3987,Z892,Z892⟩,(R u96 Z1508 96),(R (R (R Z2299 u46 46) u47 47) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3568,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4075,Z1041,Z1041⟩,(R u96 Z1637 96),Z2613⟩,⟨⟨Z522,Z3756,Z522,Z522⟩,(R u57 Z1229 57),(R u117 Z1881 117),(R Z2829 u53 53)⟩,⟨⟨(R u70 Z670 70),Z3907,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,(R u57 Z2078 57),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3415,Z163,Z163⟩,⟨Z929,Z4011,Z929,Z929⟩,Z1532,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3598,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1091 70),(R Z4110 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1684 65),(R u114 Z2677 114)⟩,⟨⟨(R Z552 u44 44),Z3817,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1286,(R u70 Z1938 70),(R u117 Z2847 117)⟩,⟨⟨(R u71 Z720 71),Z3931,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1411,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3469,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z972,Z4031,Z972,Z972⟩,(R u96 Z1565 96),Z2420⟩,⟨⟨Z454,Z3651,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4134,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z579,Z3859,Z579,Z579⟩,(R Z1320 u122 122),(R Z1979 u47 47),Z2892⟩,⟨⟨(R Z787 u112 112),Z3947,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1434,(R Z2167 u122 122),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3975,Z856,Z856⟩,(R Z1479 u125 125),(R Z2221 u123 123)⟩,⟨⟨(R u71 Z308 71),Z3515,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z4059,Z1000,Z1000⟩,(R u96 Z1622 96),(R u114 Z2579 114)⟩,⟨⟨Z500,Z3715,Z500,Z500⟩,(R u96 Z1194 96),Z1812,Z2793⟩,⟨⟨(R Z632 u69 69),Z3895,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1369,(R u48 Z2028 48),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨Z903,Z3993,Z903,Z903⟩,Z1512,Z2303⟩,⟨⟨Z368,Z3574,Z368,Z368⟩,⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z527,Z3761,Z527,Z527⟩,(R u121 Z1249 121),(R u117 Z1890 117),(R u117 Z2834 117)⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1395,Z2086,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3425,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z4015,Z937,Z937⟩,Z1547,Z2361⟩,⟨⟨Z424,Z3610,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4114,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1695,(R u114 Z2684 114)⟩,⟨⟨Z560,Z3825,Z560,Z560⟩,(R Z1293 u58 58),(R u70 Z1947 70),Z2859⟩,⟨⟨(R u71 Z727 71),Z3935,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1415,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3473,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z976 u52 52),(R Z4036 u100 100),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1570 96),Z2425⟩,⟨⟨Z463,Z3656,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4139,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,Z2767⟩,⟨⟨Z599,Z3863,Z599,Z599⟩,Z1330,(R u71 Z1994 71),Z2900⟩,⟨⟨(R u1 Z802 1),Z3951,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1450 u61 61),Z2185,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z875 114),Z3979,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1487,Z2259⟩,⟨⟨(R u71 Z312 71),Z3522,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4063,Z1004,Z1004⟩,(R u96 Z1628 96),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z506,Z3721,Z506,Z506⟩,(R u96 Z1204 96),(R (R Z1823 u44 44) u52 52),Z2806⟩,⟨⟨(R u6 Z641 6),Z3899,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1373 u123 123),(R (R Z2062 u100 100) u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z3997,Z913,Z913⟩,Z1517,Z2309⟩,⟨⟨(R u1 Z383 1),Z3579,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z4087,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),Z2639⟩,⟨⟨Z532,Z3769,Z532,Z532⟩,(R u121 Z1257 121),Z1905,Z2838⟩,⟨⟨(R u7 Z688 7),Z3917,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1403,(R u121 Z2100 121),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3434,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,(R Z4020 u100 100),Z947,Z947⟩,Z1553,Z2372⟩,⟨⟨Z434,Z3632,Z434,Z434⟩,⟨Z1105,Z4121,Z1105,Z1105⟩,(R Z1718 u50 50),(R Z2698 u100 100)⟩,⟨⟨Z566,Z3829,Z566,Z566⟩,Z1297,Z1952,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z735,Z3939,Z735,Z735⟩,(R u96 Z1419 96),Z2150,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3491,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z4042,Z980,Z980⟩,Z1575,(R Z2431 u112 112)⟩,⟨⟨Z471,Z3663,Z471,Z471⟩,⟨(R u71 Z1150 71),Z4157,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1772,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨Z609,Z3874,Z609,Z609⟩,(R Z1344 u59 59),(R u71 Z2002 71),Z2908⟩,⟨⟨Z814,Z3957,Z814,Z814⟩,Z1455,(R (R Z2194 u44 44) u59 59),(R u96 Z3299 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471334 ok2471334)
