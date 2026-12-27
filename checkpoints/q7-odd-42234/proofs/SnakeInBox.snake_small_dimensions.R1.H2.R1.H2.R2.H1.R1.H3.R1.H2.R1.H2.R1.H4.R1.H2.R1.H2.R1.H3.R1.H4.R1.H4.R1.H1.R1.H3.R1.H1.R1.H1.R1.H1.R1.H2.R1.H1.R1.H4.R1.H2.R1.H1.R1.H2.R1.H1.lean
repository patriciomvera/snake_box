import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304291885304) (lf 286725) (lf 286725)) (node (lf 6778298403) (lf 13422362631) (lf 6778298403) (lf 6778298403)) (lf 4765294659) (lf 999920078253867210)) (node (node (lf 1433745) (lf 3326247) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 126455112319016) (lf 96218878664867) (lf 96218878664867)) (lf 8486430125394151096454) (lf 13134568226422340206660)) (node (node (lf 87421443301523) (lf 3375445) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 14027432139) (lf 128108474212521)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (lf 103916399648939) (lf 119311307530389) (lf 17248919729))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 16912449543) (lf 56628003282983) (lf 56628003282983)) (lf 15235375299) (lf 1135028616360984732)) (node (node (lf 1450129) (lf 3244337) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 117661166649416) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077006856) (lf 1062975421309026468)) (node (node (lf 10330428900450345598984) (lf 3539291) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3422855189) (lf 7449731147) (lf 13355938164155175485482)) (node (node (lf 4228112407) (lf 3441023) (lf 4228112407) (lf 4228112407)) (lf 4094124077) (lf 188022327492678) (lf 15168323762))) (node (node (node (lf 1122439) (lf 3326223) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 14630469649) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 23622975520)) (node (node (lf 14161191059) (lf 3408193) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 119861129461846) (lf 15906250925) (lf 15906250925)) (lf 8560226109437932765320) (lf 127558852821158)) (node (node (lf 7969822190145161560200) (lf 3408231) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12013854871) (lf 14027448521) (lf 68726792429613)) (node (node (lf 270367) (lf 12482723845) (lf 270367) (lf 270367)) (lf 138551150198940) (lf 999917878962077846) (lf 1153058409375531192))) (node (node (node (lf 1286289) (lf 3473689) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 109961363914776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151028807) (lf 15369789603)) (node (node (lf 86321931657363) (lf 3375433) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 13282196222757367775272)) (node (node (lf 102815008776339) (lf 3162479) (lf 102815008776339) (lf 102815008776339)) (lf 8120639513) (lf 14295916739) (lf 16980484301)) (node (node (lf 6644129827) (lf 16643981317) (lf 6644129827) (lf 6644129827)) (lf 17114325167) (lf 1117012018828214424) (lf 2089087)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 14362001415) (lf 6778363941) (lf 6778363941)) (lf 5570617411) (lf 999919527894007962)) (node (node (lf 1695879) (lf 3457321) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 139649252048936) (lf 129204227498147) (lf 129204227498147)) (lf 1646665) (lf 13134568226422339960868)) (node (node (lf 118208171548823) (lf 3490133) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 14027432133) (lf 136904835670185)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 105015911276699) (lf 121510599237829) (lf 140753327947952))) (node (node (node (lf 172037) (lf 3326217) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 10200743953) (lf 96218610196643) (lf 96218610196643)) (lf 55530236715075) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3391797) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 128656283091016) (lf 4094042157) (lf 4094042157)) (lf 119311039013063) (lf 61029942616135)) (node (node (lf 119307817394327) (lf 3440993) (lf 119307817394327) (lf 119307817394327)) (lf 1387141674337452052) (lf 14966989007) (lf 129758144512202)) (node (node (lf 12819112095) (lf 57349) (lf 12819112095) (lf 12819112095)) (lf 68723570860061) (lf 188022327394326) (lf 25233924152))) (node (node (node (lf 40134926082057) (lf 3195157) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 15435874321) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125907840344261) (lf 7181475939)) (node (node (lf 12013756563) (lf 3522881) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 136353804124246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 127008761233574)) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (lf 101167016493206) (lf 5839167571) (lf 15906726117)) (node (node (lf 270361) (lf 14227767301) (lf 270361) (lf 270361)) (lf 4228341791) (lf 119311441764505) (lf 208915598770236))) (node (node (node (lf 1417349) (lf 3195163) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 125354526933016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687948871) (lf 15772442819)) (node (node (lf 702645114753925252) (lf 3490121) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 138553901154406) (lf 12819226795) (lf 12819226795)) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 837756402579759250) (lf 3342703) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622809) (lf 14430134419) (lf 9298226494919463764140)) (node (node (lf 12013838499) (lf 17046683653) (lf 12013838499) (lf 12013838499)) (lf 4228358193) (lf 190221619183642) (lf 210015244632126)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 139103053766861)) (node (node (lf 927837191354318982) (lf 3195179) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (lf 57729796874309) (lf 130307497681093)) (node (node (lf 14429642899) (lf 3424599) (lf 14429642899) (lf 14429642899)) (lf 1466515) (lf 15906480325) (lf 61030211084363)) (node (node (lf 14832607389) (lf 3416479) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 990910679573217476) (lf 1153051262549885104))) (node (node (node (lf 1220741) (lf 3260685) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 12482723857) (lf 127005338443943) (lf 127005338443943)) (lf 46734412161093) (lf 1144036915530088654)) (node (node (lf 3422740499) (lf 3522869) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 117661971955796) (lf 7315365933) (lf 7315365933)) (lf 128106595147913) (lf 13208364209916567371814)) (node (node (lf 119307280490633) (lf 3309923) (lf 119307280490633) (lf 119307280490633)) (lf 12819308723) (lf 999913480378728646) (lf 129207784521898)) (node (node (lf 14966579355) (lf 139269) (lf 14966579355) (lf 14966579355)) (lf 8389107757) (lf 122610110881943) (lf 141303956185305))) (node (node (node (lf 110512261243017) (lf 3162391) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 16643981329) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412634141899923931268) (lf 6913024067)) (node (node (lf 1677893651) (lf 3178821) (lf 1677893651) (lf 1677893651)) (node (lf 4228259887) (lf 126458467762266) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 3391851) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 466985) (lf 6107619411) (lf 139104127639781)) (node (node (lf 1335331) (lf 14630469637) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 136903762026697) (lf 141304224653533))) (node (node (node (lf 1679533) (lf 3359011) (lf 1679533) (lf 1679533)) (node (lf 58827026571307) (lf 138548666662936) (lf 58827026571307) (lf 58827026571307)) (lf 118211393167559) (lf 59930430972003)) (node (node (lf 954848893111279748) (lf 3244363) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 26941189365801) (lf 139653681234026) (lf 26941189365801) (lf 26941189365801)) (lf 1053962173398221003) (lf 136904835915977)) (node (node (lf 981886983952621714) (lf 3424627) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064487963) (lf 1744981) (lf 69826438324303)) (node (node (lf 15235080355) (lf 1105937) (lf 15235080355) (lf 15235080355)) (lf 4094107681) (lf 122610379350219) (lf 17181958334)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 15704342535) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13624729795) (lf 1135028616763703500)) (node (node (lf 401425) (lf 3457325) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 136351925076026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532530700077023300) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3359067) (lf 18143619768341) (lf 18143619768341)) (lf 3825623077) (lf 5436465227) (lf 61030076801099)) (node (node (lf 2214846487) (lf 3539325) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 990909030104334484) (lf 203416228479026))) (node (node (node (lf 73735) (lf 3211535) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 14227767313) (lf 15503515811) (lf 15503515811)) (lf 97926090784102505085681668) (lf 1144036915261587614)) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 128657088397396) (lf 12684992683) (lf 12684992683)) (lf 128107668906181) (lf 128108608643239)) (node (node (lf 7969714099905612644488) (lf 3457381) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819308695) (lf 5436448841) (lf 59930565189677)) (node (node (lf 8191210140627843104918) (lf 10200743941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 122609976533143) (lf 140754200363224))) (node (node (node (lf 368669) (lf 3326231) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 17046683665) (lf 128105521160359) (lf 128105521160359)) (lf 1630279) (lf 106993846205060452603936802)) (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 139652607492186) (lf 7449468971) (lf 7449468971)) (lf 12175328519692063703115) (lf 66527500738633)) (node (node (lf 120407194837147) (lf 3195245) (lf 120407194837147) (lf 120407194837147)) (lf 8120639529) (lf 6107586579) (lf 139104127639725)) (node (node (lf 6644080675) (lf 15435874309) (lf 6644080675) (lf 6644080675)) (lf 12819325087) (lf 1117012018962530504) (lf 140754468831420))) (node (node (node (lf 647199) (lf 3227941) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 116559507521576) (lf 58827831861283) (lf 58827831861283)) (lf 127007486173379) (lf 55531981545509)) (node (node (lf 47830836371475) (lf 3211601) (lf 47830836371475) (lf 47830836371475)) (lf 11879702701) (lf 7315497035) (lf 15638241481)) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 1531270608053633044) (lf 13503516619794991923246)) (node (node (lf 1351717) (lf 11274616839) (lf 1351717) (lf 1351717)) (lf 1441185969645944864) (lf 121510733373595) (lf 141304359002361))))) (node (node (node (node (node (lf 155655) (lf 3162371) (lf 155655) (lf 155655)) (node (lf 3020234789) (lf 13422878792) (lf 3020234789) (lf 3020234789)) (lf 5033730115) (lf 999920078253867162)) (node (node (lf 1695889) (lf 3375401) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 128654135607336) (lf 102816082665643) (lf 102816082665643)) (lf 8486466154191170060422) (lf 13134568226422340206628)) (node (node (lf 10268893331) (lf 3391829) (lf 10268893331) (lf 10268893331)) (lf 483379) (lf 13758980293) (lf 16712016073)) (node (node (lf 10537361557) (lf 3473785) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 121510330785989) (lf 17248886993))) (node (node (node (lf 873787397950718084) (lf 3178761) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846892702916925472774) (lf 16912539772) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8338874188302428700867) (lf 122610245099727)) (node (node (lf 1712273) (lf 3260721) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 119860189937736) (lf 3020251173) (lf 3020251173)) (lf 114912455614661) (lf 1062977070777794724)) (node (node (lf 10330428900450345582600) (lf 3318163) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825508373) (lf 7449731143) (lf 130307900334283)) (node (node (lf 10551816850933027127318) (lf 3473791) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 4094124061) (lf 1540278906820018198) (lf 2039929))) (node (node (node (lf 1237127) (lf 3490067) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 14630920282) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 23622975520)) (node (node (lf 10403111059) (lf 3440961) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 125358687682646) (lf 12684992677) (lf 12684992677)) (lf 8560262138234951729288) (lf 1044962122311188646)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 12819161239) (lf 14027432137) (lf 13429720636300764741676)) (node (node (lf 2214830105) (lf 12483338298) (lf 2214830105) (lf 2214830105)) (lf 138551150084252) (lf 999917328870719638) (lf 1153058409375531192))) (node (node (node (lf 1417361) (lf 3490073) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 116558433779736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 15772475619)) (node (node (lf 117108257235091) (lf 3408201) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 15638257893)) (node (node (lf 120407194820755) (lf 3244399) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 14295916691) (lf 16980484269)) (node (node (lf 87650737709102135901454371) (lf 16644087928) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325151) (lf 1794139) (lf 25636626542)))) (node (node (node (node (lf 548883) (lf 3227907) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 14362402902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644359235) (lf 121510733455565)) (node (node (lf 1433759) (lf 3506473) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 109963645616186) (lf 129205167038635) (lf 129205167038635)) (lf 44535120453701) (lf 130307766132963)) (node (node (lf 14429659287) (lf 3539285) (lf 14429659287) (lf 14429659287)) (lf 3959840787) (lf 14832771277) (lf 9150634525732254580904)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 121510599237781) (lf 129757943038128))) (node (node (node (lf 303109) (lf 3178765) (lf 303109) (lf 303109)) (node (lf 11342766243) (lf 10201735192) (lf 11342766243) (lf 11342766243)) (lf 46734412128323) (lf 140202699612319)) (node (node (lf 3422724115) (lf 3424565) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 136352864600136) (lf 7315267629) (lf 7315267629)) (lf 114912455614601) (lf 61029808365639)) (node (node (lf 101715094462601) (lf 3490145) (lf 101715094462601) (lf 101715094462601)) (lf 1387139474911428628) (lf 13893198023) (lf 129758144512170)) (node (node (lf 14966595743) (lf 1105925) (lf 14966595743) (lf 14966595743)) (lf 499757) (lf 1540278906820018198) (lf 206716307046456))) (node (node (node (lf 79790579942186610048679940) (lf 3227925) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582308) (lf 15436226662) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377215173) (lf 6778806339)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 50032947060803) (lf 1908841)) (node (node (lf 50031738740763) (lf 3178857) (lf 50031738740763) (lf 50031738740763)) (lf 104465954029718) (lf 6107603027) (lf 16980484331)) (node (node (lf 88521290514576) (lf 14228168788) (lf 88521290514576) (lf 88521290514576)) (lf 8523341883) (lf 136903762043081) (lf 25502392380))) (node (node (node (lf 1679493) (lf 3244315) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 126454038577176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217785703672605851654) (lf 15772442787)) (node (node (lf 7822122132367603810436) (lf 3539273) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 16712016103)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 14698569923) (lf 69826438324327)) (node (node (lf 15235063971) (lf 17046741118) (lf 15235063971) (lf 15235063971)) (lf 4228358177) (lf 190221619118106) (lf 210015244632126)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 15301927012) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 139103053766813)) (node (node (lf 1187857) (lf 3244331) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 125356808634426) (lf 129205167022243) (lf 129205167022243)) (lf 44535120437257) (lf 130307497681061)) (node (node (lf 14429708439) (lf 3473751) (lf 14429708439) (lf 14429708439)) (lf 12550824099) (lf 15906611405) (lf 61030211084331)) (node (node (lf 8117414157133615939732) (lf 3441021) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 8117540287063797563540) (lf 811091))) (node (node (node (lf 1351813) (lf 3293453) (lf 1351813) (lf 1351813)) (node (lf 15503532199) (lf 12483436602) (lf 15503532199) (lf 15503532199)) (lf 55530505183301) (lf 1004422578034032798)) (node (node (lf 5570224147) (lf 3359035) (lf 5570224147) (lf 5570224147)) (node (lf 90673421238059478307651620) (lf 119860995244116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311039013061) (lf 13208337187768711561254)) (node (node (lf 119309428007061) (lf 3375461) (lf 119309428007061) (lf 119309428007061)) (lf 12416606375) (lf 1712209) (lf 1941613)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 8389107741) (lf 119311441649815) (lf 141303956185273))) (node (node (node (lf 6198790635083801870468) (lf 3211543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 16644186232) (lf 97318121824421) (lf 97318121824421)) (lf 8412670170696942895236) (lf 6913024035)) (node (node (lf 46730922074131) (lf 3195205) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 128657491050586) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 66527500755017)) (node (node (lf 10404369013426501156891) (lf 3441003) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 466969) (lf 5839151171) (lf 130307900350669)) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 119311307448473) (lf 141304224653501))) (node (node (node (lf 918828892453732484) (lf 3391779) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 139648178307096) (lf 58827831877675) (lf 58827831877675)) (lf 127007486189767) (lf 57731139264549)) (node (node (lf 1237015) (lf 3260747) (lf 1237015) (lf 1237015)) (node (lf 3288719401) (lf 138555109113976) (lf 3288719401) (lf 3288719401)) (lf 1679437) (lf 136904835915945)) (node (node (lf 1286173) (lf 3473779) (lf 1286173) (lf 1286173)) (lf 34638576115739) (lf 46734814781461) (lf 69826438324271)) (node (node (lf 12013887651) (lf 1187975) (lf 12013887651) (lf 12013887651)) (lf 11806195463340117327904) (lf 122610379350171) (lf 140754602934462)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1026915284316102788) (lf 15704580202) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 14161600707) (lf 995415378645057692)) (node (node (lf 663569) (lf 3522861) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 138550948364346) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101424440460528091144) (lf 1062977070778040516)) (node (node (lf 13745439023113) (lf 3391835) (lf 13745439023113) (lf 13745439023113)) (lf 3825623061) (lf 5436465223) (lf 13355938164705535475786)) (node (node (lf 4228128799) (lf 3359103) (lf 4228128799) (lf 4228128799)) (lf 499771) (lf 990910679573102740) (lf 1859795))) (node (node (node (lf 188423) (lf 3244303) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 14228267092) (lf 15503581351) (lf 15503581351)) (lf 97926681079912863791333380) (lf 2883664)) (node (node (lf 10134659219) (lf 3277119) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 136353669906516) (lf 15906218155) (lf 15906218155)) (lf 128106595131529) (lf 128108608413863)) (node (node (lf 7969822190145161576596) (lf 3506533) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416508055) (lf 12396576851988690042896) (lf 68726792478797)) (node (node (lf 1318945) (lf 10201636888) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 999917878962176198) (lf 140754200363192))) (node (node (node (lf 630813) (lf 3375385) (lf 630813) (lf 630813)) (node (lf 101716705222821) (lf 17046839422) (lf 101716705222821) (lf 101716705222821)) (lf 47833655337027) (lf 15504023779)) (node (node (lf 5704458261) (lf 3211591) (lf 5704458261) (lf 5704458261)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 66527500738601)) (node (node (lf 102814874558611) (lf 3244397) (lf 102814874558611) (lf 102814874558611)) (lf 8120639513) (lf 102157552558725185994768402) (lf 16980484325)) (node (node (lf 2886000675) (lf 15436128358) (lf 2886000675) (lf 2886000675)) (lf 17114325179) (lf 977398781112287384) (lf 140754468700348))) (node (node (node (lf 647215) (lf 3211559) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 117659019165736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023044291) (lf 59930430971941)) (node (node (lf 10256524826167014998022) (lf 3260753) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11879702697) (lf 5436448837) (lf 15638241449)) (node (node (lf 2214830101) (lf 3375481) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 186922681532436) (lf 13503584176538449985582)) (node (node (lf 2751766563) (lf 11275395112) (lf 2751766563) (lf 2751766563)) (lf 1441185969377509408) (lf 122610245066907) (lf 17249067261))))) (node (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 14227767303) (lf 55528357437477) (lf 55528357437477)) (lf 6644342851) (lf 999920078253801626)) (node (node (lf 1302663) (lf 3408169) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 136350717116456) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489772093574) (lf 13134550210374361710628)) (node (node (lf 118207768879251) (lf 3424597) (lf 118207768879251) (lf 118207768879251)) (lf 417827) (lf 14832738507) (lf 16712016041)) (node (node (lf 12684861595) (lf 3506553) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 121510330785941) (lf 17248886961))) (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 10847144907794660253702) (lf 17046683655) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1613893) (lf 140202699612375)) (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 125357748158536) (lf 7315234859) (lf 7315234859)) (lf 128106595147973) (lf 1892455)) (node (node (lf 101715094462613) (lf 3375457) (lf 101715094462613) (lf 101715094462613)) (lf 4093943829) (lf 14027448523) (lf 130307900334251)) (node (node (lf 10805829787) (lf 3506559) (lf 10805829787) (lf 10805829787)) (lf 8389107771) (lf 188022327492630) (lf 25233924200))) (node (node (node (lf 1368199) (lf 3522835) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 15301640209) (lf 31339370061861) (lf 31339370061861)) (lf 125908377182403) (lf 1859683)) (node (node (lf 12013723795) (lf 3473729) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 126458199326806) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769480) (lf 1044962122311188646)) (node (node (lf 32437673631771) (lf 3457383) (lf 32437673631771) (lf 32437673631771)) (lf 104465954128038) (lf 941365585509941392) (lf 13429788191944845393964)) (node (node (lf 2214830105) (lf 13422362629) (lf 2214830105) (lf 2214830105)) (lf 1564735) (lf 119311441764553) (lf 2072701))) (node (node (node (lf 1679505) (lf 3522841) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 117657945423896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834057990211) (lf 15504007363)) (node (node (lf 117108525670547) (lf 3424585) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 128658296356966) (lf 12819243183) (lf 12819243183)) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 120409073901723) (lf 3285391) (lf 120409073901723) (lf 120409073901723)) (lf 12416524441) (lf 14698602707) (lf 139104127590605)) (node (node (lf 11208532131) (lf 16912449541) (lf 11208532131) (lf 11208532131)) (lf 1144019321196232862) (lf 50033349713947) (lf 210015244632126)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (lf 6644392003) (lf 139103053766869)) (node (node (lf 1695903) (lf 3522857) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 116560715481146) (lf 102816082649251) (lf 102816082649251)) (lf 57729796874311) (lf 128108474425541)) (node (node (lf 10671546515) (lf 3359063) (lf 10671546515) (lf 10671546515)) (lf 1532083) (lf 15906513101) (lf 1925227)) (node (node (lf 12684861589) (lf 3375485) (lf 12684861589) (lf 12684861589)) (lf 102816351084699) (lf 119311307415701) (lf 140753327751344))) (node (node (node (lf 565253) (lf 3195149) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 11274616849) (lf 127004935774371) (lf 127004935774371)) (lf 55530505150531) (lf 140202699579599)) (node (node (lf 5570207763) (lf 3473717) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 119307280507017) (lf 3514795) (lf 119307280507017) (lf 119307280507017)) (lf 1387141673934684180) (lf 14966972619) (lf 129758144315562)) (node (node (lf 10671579287) (lf 1089543) (lf 10671579287) (lf 10671579287)) (lf 499741) (lf 119311441748119) (lf 206716307046456))) (node (node (node (lf 79791760533807327459983364) (lf 3277077) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826474012186542088) (lf 15704342545) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377247941) (lf 6778806307)) (node (node (lf 7748434236364146507923) (lf 3391811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 139652339056726) (lf 3288719403) (lf 3288719403)) (lf 58829979623499) (lf 66527500755045)) (node (node (lf 50031738707987) (lf 3342697) (lf 50031738707987) (lf 50031738707987)) (lf 104465551376534) (lf 5704933443) (lf 15906726093)) (node (node (lf 88521290481808) (lf 14362001413) (lf 88521290481808) (lf 88521290481808)) (lf 8523341871) (lf 119311441666201) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3277083) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 128653061865496) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 8634112179769926238370)) (node (node (lf 954846693886673028) (lf 3162443) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855780697969082534) (lf 136355146301546) (lf 855780697969082534) (lf 855780697969082534)) (lf 981897982156300482) (lf 15638257865)) (node (node (lf 981886983952629915) (lf 3359091) (lf 981886983952629915) (lf 981886983952629915)) (lf 136351858360472) (lf 14698569875) (lf 61030076833871)) (node (node (lf 11476983971) (lf 139271) (lf 11476983971) (lf 11476983971)) (lf 4228325409) (lf 1558295504352788506) (lf 141304358756543)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 15435874311) (lf 774711505958748292) (lf 774711505958748292)) (lf 14161584323) (lf 139103053717709)) (node (node (lf 139273) (lf 3260715) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 57729259970569) (lf 130307766132933)) (node (node (lf 7895918115861830975622) (lf 3490135) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824083) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 1302559) (lf 3473789) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 990910679573217428) (lf 811059))) (node (node (node (lf 1613957) (lf 3326221) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 13422362641) (lf 11745419427) (lf 11745419427)) (lf 55531042054213) (lf 1144036915530088606)) (node (node (lf 3422773267) (lf 3391803) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 13208364209366475784230)) (node (node (lf 119309428072601) (lf 3391845) (lf 119309428072601) (lf 119309428072601)) (lf 12416606359) (lf 5436465229) (lf 68726792478821)) (node (node (lf 14966579351) (lf 1089553) (lf 14966579351) (lf 14966579351)) (lf 8389107757) (lf 122609976631447) (lf 141303956054201))) (node (node (node (lf 7379382255801213173892) (lf 3227927) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 16912449553) (lf 128104447402149) (lf 128104447402149)) (lf 8412670172895966150788) (lf 7181459523)) (node (node (lf 5704425491) (lf 3227973) (lf 5704425491) (lf 5704425491)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 66527500754985)) (node (node (lf 87421711769747) (lf 3457387) (lf 87421711769747) (lf 87421711769747)) (lf 991289) (lf 5839151123) (lf 130307900350637)) (node (node (lf 2885984291) (lf 15301640197) (lf 2885984291) (lf 2885984291)) (lf 11732696719070832476190) (lf 136903762026649) (lf 141304224522429))) (node (node (node (lf 647175) (lf 3522851) (lf 647175) (lf 647175)) (node (lf 58827026554915) (lf 102265856147496) (lf 58827026554915) (lf 58827026554915)) (lf 127008023060679) (lf 59930162520133)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703017) (lf 139654620758136) (lf 3288703017) (lf 3288703017)) (lf 5436448843) (lf 128108608430249)) (node (node (lf 2214830107) (lf 3506547) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051498) (lf 186922681647172) (lf 69826438291535)) (node (node (lf 15235113123) (lf 10200743943) (lf 15235113123) (lf 15235113123)) (lf 1441185969646010416) (lf 121510733439179) (lf 140754602934462)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 16643981319) (lf 1368103) (lf 1368103)) (lf 15235342531) (lf 1135028616763703452)) (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 139650460008506) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101532526851584983048) (lf 1062977070778040484)) (node (node (lf 10330428900450345598996) (lf 3440987) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4094058533) (lf 7449747535) (lf 13355938164705535475754)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 4094124077) (lf 1761367) (lf 1859763))) (node (node (node (lf 319495) (lf 3260687) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 14362001425) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111478853827) (lf 2883616)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 138552693194836) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769540) (lf 127008828350631)) (node (node (lf 7969822186296669536392) (lf 3539301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819259559) (lf 114912858317001) (lf 68726792478765)) (node (node (lf 2214846489) (lf 11274616837) (lf 2214846489) (lf 2214846489)) (lf 103916332482716) (lf 999917878962176150) (lf 140754200232120))) (node (node (node (lf 630829) (lf 3408153) (lf 630829) (lf 630829)) (node (lf 97318121808009) (lf 92369177608216) (lf 97318121808009) (lf 97318121808009)) (lf 56629748359235) (lf 15772459235)) (node (node (lf 5704491029) (lf 3227975) (lf 5704491029) (lf 5704491029)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 129206509478091) (lf 57731139051561)) (node (node (lf 120407060603027) (lf 3309933) (lf 120407060603027) (lf 120407060603027)) (lf 3825541145) (lf 14430150867) (lf 15906676941)) (node (node (lf 3422871587) (lf 15704342533) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 1117012018962530456) (lf 139104060407996))) (node (node (node (lf 9961593105864873607174) (lf 3227943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 119858042454056) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023109831) (lf 57731139018789)) (node (node (lf 10256777031044749778950) (lf 3342673) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 11879686313) (lf 7315529805) (lf 136904835899593)) (node (node (lf 4093911069) (lf 3408249) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 121510599237843) (lf 17248919785)) (node (node (lf 55528088969251) (lf 12482723847) (lf 55528088969251) (lf 55528088969251)) (lf 1441184869865881632) (lf 122610245001371) (lf 17249067257))))) (node (node (node (node (node (lf 548871) (lf 3195139) (lf 548871) (lf 548871)) (node (lf 6778331173) (lf 14228185172) (lf 6778331173) (lf 6778331173)) (lf 5033746499) (lf 990912328639266970)) (node (node (lf 1433735) (lf 3424553) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 138549740404776) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489704943750) (lf 13134568224772871192612)) (node (node (lf 10671562903) (lf 3473749) (lf 10671562903) (lf 10671562903)) (lf 417811) (lf 15906480331) (lf 15638012073)) (node (node (lf 14832345243) (lf 3539321) (lf 14832345243) (lf 14832345243)) (lf 105015911276715) (lf 117112149942421) (lf 140753327947984))) (node (node (node (lf 73733) (lf 3227913) (lf 73733) (lf 73733)) (node (lf 10847144907794593103878) (lf 17046757502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3375413) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 126457259802696) (lf 3288703013) (lf 3288703013)) (lf 110514274869385) (lf 61029942616163)) (node (node (lf 119307280507029) (lf 3408225) (lf 119307280507029) (lf 119307280507029)) (lf 1387141674337452068) (lf 14027448519) (lf 129207851638955)) (node (node (lf 10805829783) (lf 3539327) (lf 10805829783) (lf 10805829783)) (lf 68723570860077) (lf 1540278906820018198) (lf 206716307046456))) (node (node (node (lf 1630343) (lf 3178773) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 15302008932) (lf 57727649128485) (lf 57727649128485)) (lf 117111747322053) (lf 6913040483)) (node (node (lf 14161207443) (lf 3506497) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 128657222615126) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443753096) (lf 127558852591782)) (node (node (lf 50029725442067) (lf 3506535) (lf 50029725442067) (lf 50029725442067)) (lf 104465954128022) (lf 1728595) (lf 13429788191944442740780)) (node (node (lf 270365) (lf 13422862408) (lf 270365) (lf 270365)) (lf 4228341807) (lf 136903762043093) (lf 25502392428))) (node (node (node (lf 1286277) (lf 3162395) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 119856968712216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687883331) (lf 15504007331)) (node (node (lf 117108525703317) (lf 3457353) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (lf 129206509461699) (lf 128108608659657)) (node (node (lf 120409073868947) (lf 3309935) (lf 120409073868947) (lf 120409073868947)) (lf 16711622825) (lf 14430134467) (lf 139104127590573)) (node (node (lf 11476967587) (lf 16912523388) (lf 11476967587) (lf 11476967587)) (lf 4228358201) (lf 190221619183690) (lf 25636626494)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 14630838362) (lf 125905424130211) (lf 125905424130211)) (lf 97322144410151951708749891) (lf 121510733455517)) (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 117660227125306) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453641) (lf 128108474425509)) (node (node (lf 118208171532435) (lf 3408215) (lf 118208171532435) (lf 118208171532435)) (lf 1466531) (lf 14832738501) (lf 61030211084387)) (node (node (lf 14832345237) (lf 3391869) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 121510330671253) (lf 140753059315888))) (node (node (node (lf 1122437) (lf 3244301) (lf 1122437) (lf 1122437)) (node (lf 11745435815) (lf 11275477032) (lf 11745435815) (lf 11745435815)) (lf 55531042021443) (lf 140202699579551)) (node (node (lf 1812127763) (lf 3506485) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 139651399532616) (lf 7315234853) (lf 7315234853)) (lf 119310502125705) (lf 13208364209916567371846)) (node (node (lf 119309428007063) (lf 3539297) (lf 119309428007063) (lf 119309428007063)) (lf 1387141674337337364) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 12819095707) (lf 1106053) (lf 12819095707) (lf 12819095707)) (lf 1024061) (lf 122610110881991) (lf 206716307046456))) (node (node (node (lf 79791760605864921497911300) (lf 3293461) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582280) (lf 15704662122) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7822338331541218279556) (lf 7181492323)) (node (node (lf 1220629) (lf 3490115) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (lf 58829174300739) (lf 57731273498697)) (node (node (lf 10404224882845128286226) (lf 3359083) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 5704933395) (lf 15906726061)) (node (node (lf 88521156264080) (lf 14362386518) (lf 88521156264080) (lf 88521156264080)) (lf 8523341855) (lf 136903762043033) (lf 208915598770236))) (node (node (node (lf 1679517) (lf 3408159) (lf 1679517) (lf 1679517)) (node (lf 25841543503907) (lf 136349643374616) (lf 25841543503907) (lf 25841543503907)) (lf 127007083520195) (lf 1876069)) (node (node (lf 954848892909928580) (lf 3195211) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1450033) (lf 138554169589866) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 15638257833)) (node (node (lf 981886983818403986) (lf 3391859) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 8043744303020015894674) (lf 61030076833839)) (node (node (lf 12013854883) (lf 1187847) (lf 12013854883) (lf 12013854883)) (lf 4228259873) (lf 122610379350227) (lf 17181958366)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 15436144742) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15235326147) (lf 139103053717661)) (node (node (lf 270353) (lf 3309867) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 128655343566906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 57729796874249) (lf 130307766132901)) (node (node (lf 1253401) (lf 3539287) (lf 1253401) (lf 1253401)) (lf 4094107699) (lf 1695823) (lf 59930564976683)) (node (node (lf 2214846491) (lf 3506557) (lf 2214846491) (lf 2214846491)) (lf 855786745484361882) (lf 972894631594852500) (lf 679987))) (node (node (node (lf 1105927) (lf 3162383) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 13422960712) (lf 127005338427555) (lf 127005338427555)) (lf 55531042086981) (lf 1144036915530023070)) (node (node (lf 5570256915) (lf 3440955) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 126458065109076) (lf 11611234469) (lf 11611234469)) (lf 114912455598217) (lf 128108608643271)) (node (node (lf 6789122479188201341064) (lf 3424613) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308711) (lf 5436465225) (lf 59930565189709)) (node (node (lf 14966841503) (lf 1187973) (lf 14966841503) (lf 14966841503)) (lf 8389107741) (lf 118211661586583) (lf 136904835801273))) (node (node (node (lf 7379454313395251101828) (lf 3277079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222823) (lf 16912621692) (lf 101716705222823) (lf 101716705222823)) (lf 8412670172896167501956) (lf 7181459491)) (node (node (lf 1946361877) (lf 3342661) (lf 1946361877) (lf 1946361877)) (node (lf 4228243499) (lf 138553095848026) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 57731273269289)) (node (node (lf 102815008792731) (lf 3178861) (lf 102815008792731) (lf 102815008792731)) (lf 3825541145) (lf 6107586627) (lf 139104127639757)) (node (node (lf 3422855203) (lf 15301910628) (lf 3422855203) (lf 3422855203)) (lf 12819325103) (lf 136903761928345) (lf 140754468831452))) (node (node (node (lf 385055) (lf 3178789) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 109962437656616) (lf 58827831894059) (lf 58827831894059)) (lf 118211393151171) (lf 59930162520101)) (node (node (lf 47830836387863) (lf 3178833) (lf 47830836387863) (lf 47830836387863)) (node (lf 11215841098488869093392) (lf 139654889193596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5167996997) (lf 16712016101)) (node (node (lf 1946378261) (lf 3539315) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051482) (lf 186922681647124) (lf 69826438291503)) (node (node (lf 8338730055520019054755) (lf 10201653272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1441185969646010400) (lf 121510733439131) (lf 17114579134)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 16644104312) (lf 56627600613411) (lf 56627600613411)) (lf 14161633475) (lf 1135028616763637916)) (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (lf 12101532530700077023240) (lf 1044961022799544484)) (node (node (lf 10330428896601853558792) (lf 3490139) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4094058517) (lf 5302214727) (lf 13355929156955920744490)) (node (node (lf 4228112411) (lf 3408255) (lf 4228112411) (lf 4228112411)) (lf 8389107771) (lf 47834326425623) (lf 1728691))) (node (node (node (lf 581639) (lf 3293455) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 14362484822) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 23622975520)) (node (node (lf 12013707411) (lf 3375425) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 139652204838996) (lf 12685025453) (lf 12685025453)) (lf 7969930299079227113608) (lf 127558852821190)) (node (node (lf 7969822190145161576584) (lf 3359079) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819259543) (lf 14027448525) (lf 68726792429645)) (node (node (lf 2214846489) (lf 11275378728) (lf 2214846489) (lf 2214846489)) (lf 138551150198956) (lf 972895731106496662) (lf 136904768684216))) (node (node (node (lf 9887797121271134814212) (lf 3424537) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222793) (lf 102264782405656) (lf 101716705222793) (lf 101716705222793)) (lf 47834058006599) (lf 15369789635)) (node (node (lf 83418980732527781374738436) (lf 3342663) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 120409073885339) (lf 3342701) (lf 120409073885339) (lf 120409073885339)) (lf 8120639529) (lf 14698586323) (lf 15906676909)) (node (node (lf 3422904355) (lf 15704563818) (lf 3422904355) (lf 3422904355)) (lf 140200551866527) (lf 1117012018962432152) (lf 1153060608667254972))) (node (node (node (lf 1302673) (lf 3309863) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 125355600674856) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 10256777031044682629126) (lf 3227987) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 797232803100295312) (lf 7315497029) (lf 136904835899561)) (node (node (lf 4093878293) (lf 3424633) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 119311307530437) (lf 17248919761)) (node (node (lf 3020202019) (lf 12483354682) (lf 3020202019) (lf 3020202019)) (lf 1597507) (lf 120410684874907) (lf 17249050873))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x205c4cd88a906562eac18089c117c20d1a4d8cbdd01e62eba444cc1718fe26e40158029004e0d944de8ba7139a1ea44bd897d1306208440b881b121a266c454888906560cbc3cb83af13ca1fec4f487e70fc6333c2d081a1079a0fa436a852313612e9e60b80f3174e333e60b80f3005600a401387a712f625f44c18821102e206c4cd88a911120cac5d5824d0602270410e834d17c30f141ed8be0999b1ccc34d4ccb84720d22664c9dd0e6a27525ccc02d004e1b4c5cc4cc78b92272460b8cc5805a00a43d48c7712f9330e6048cc1979625f265fc2c300e532f64848687103a24ea652c3690f79315e33186be982f278462b8c1718fe26e461d8ca5069e1ef265dc21d069132962ea85cf139232944e64cb59042315648685a098770d3c3dd4c1798ae278461d8351182d30ee1a78c7f137232d44e687bf0baa272462a83af187532e65e2898c996b31fc4dc8cb38b9e1efa650cca30d65315e4f08cb518fe26e465989cd06d21eec3de8ca10baa315a659cc7f1372173c65987bc996f06ac0e54cb593c231541d78cb4975f00ac014832b17560c044e08baf068d32d6015802918d132ce63f8369137132c61d787ca995f1f9c656cb9f0b4132ae4c0891099532cec2d04ca7933a2432652cc091943241c40d89391941328e5c1893299431b2c37586f7193f27645dd89d4993b1a1c4ea4c9b907a259445d49b19362092264cc4630d5d325e2af87a0992b19743d04c938cba1d2434e4ba78daa1b7c5d389d8908300b4014857a902b01f440a884099230e941bb4c8f8fce32364cd88211917249431e4c898aa217a2643c79d0e5532160b3860898ff0d4c63f4c83920626444934c818822120263fc029004e07240918c7d90be31ee40c89290c7931e63ba87e298ef205c481857a98eb07240914c7382ce0e5a638c75d00e531be4c3824d111b207c4464c6d8e921e2a443c981110d31ae5e2893298d30cbc633cc610f952eee016802b17753196225869a98c71b543d74c2d8ec230b2630cb0b115530ee61d8c0898bf2c2c4824c5d8c8e1aba62dc46318b3191c3594c579812272262ac7ff13c9314e11986c098a30c341ed8390989f11c45c84c4d8c5a1fba625c4750d7d3126431881d130a1ea2623c63d188b1f8c621cbc51249310661a885c987f0bac0484c3d903224a261dc9090f9620744cb4c39986a230261bc51d0fc530d64c888a898671b4c3d54c318e0a1eea617c991126930b63b1807298572614614c92d10c5309e38187b8984b10442c84c2388961a7a610c76b0d69307e2238590983b20644bf48679312219a60dc97f1302230a60cc98b10d1305e38289bc982b1ea4609cbc70fcd30462d085230fc5303e4108c0d93361f9a605c30d068d30260168029180f15242bc4c05873e1f2a601c81b111130063cc88a7133a25b25ffc62309d218225fec30d07212fee3b3807297f311ec2e14bf78f962fd64be8bf39322263a5f8c817131e1f2a5f7cbc5114d2fb62e387be97d7171c3de4b93805a00a45c94be98dd61ee25f3c5c717cb15742df4be38b961ee25f0c7e713d122c640f88b097bf1d6c3c84bdd9152205c5edc97d0f512f664be899111520caa5ebc81d12112f562bc8bd3927225ac4834bd186562f3e4848bcd925a22ba5e5c99112052f265a288ac978f25ec5e2c99d13352f0e5c1897a97832d543d54bbf8c4a170a5dec4610d5d2eee32386849773266c4108bb792f61ea25dac9ab004a2ece188830f004526c64d88001135201f4113883b176325e443e48b3904222ca5d7c9b313560f641eb8090975b1bb43634bab86062ea6015802906552e9e4e28ba588ea2e425d1c44b098d23a640e88e8974317443dc4b9f922226044d04b9d88ea1b1246ec97911b92e6e32787989733118c24e4b978aa22e5623485a09727152c2bc4b918aba17142df4b8f904225ec3d54b8d8f562e2e5a988a8971311d437885cb0d8a1e6c2df4b8790da22564b28894970b0c0c1d283269707267449f4b81886a1a125bfc6470d052df62a5879896cb14145b24b7b8aba171c2de4b79859a09ea5bbc40309ee135421d88ed131223425bac69f0d3a14443af807296e71a7c34e8511089d2dc6149873096df08b437986c4929f26744a74b6d8ffa1fba5b5c66700452da6324872096cf0a341cb4b658a0e1f5a5b1c79f0706180a5b0c28307252d7e1ef83dd01212d763fd87f296b715d422c842508452d6633087a096af1fec3f74b55926a2d4e4c8897c96a325ac4a24b119622003a5a7c32703f21a825a6c3df0c5e1fda5a5c7fb0fe12d260c88390968f059c3014b45903624e25a1c4350ae92cee59d890c96831d2c3944b3f8cc61e8259ec807001d2cee41089009637003c1048b1a967318440394b3787761d5a59ac313062a008a599c72b0e620b1c283807296631fec3ec4b2f8e961f72596c7fb0fad2cae41c8b2980be20244164b27900a0354592c803001d2c8e33484eb0e5d2c86334866b00452c7e06e8b1d801e2c6e02f8803131220aa3acc837131223da3abc7590eae01ca58cc4e90c52180258bc79d15f52c561d787c8962711d42dd4b1180fa201c4c58838961f20e403e4b0d8f8e2c2e40c8992961325b44ce897a960f105c2098728960b0d9409f4b038ace15a40114b01845a1b1257fc10b0b7d2bf623a8afb84661b1257cc6bd0699) (ReplayFast.packedGroup 6 0x7c06080bd09de182431c858114a635746ca4d3194b6367c0678d831a62293a6aac58b0c3534c632487ff14a60d840e487a912f625f44c28821102e20744cd893510c61f9c3f18683023a0f141e5876b0db603cc5198a4b061a34c451745818b0224d440b897d1a5916063d18d9f022e360c527864901460274041807f00ca1a0c34386cb0db61b3436c8425145e292c51b8d550982177431c846f0b16160427786009b3f293c39a8a571b3e1ffc6d2ca531b470d840e487a918f731ec4bf4da189de18226cfcd850e66293c39a87d914ad36761e58d9b83920fda6c2cd8514a60e640678d8306b636665ee832e9b2f0d843d54d85822e01844db8d85147e171c0784d958d0e363e49c881b120e15ea6c2c399022e01844db8d851b1e1ccc6af8d938b1603c26c8c66d0f4123264d383f7103f207c4644d8f873236143ff8399019e360c52786491b0e1b2c34189331272208440d890d115a1c0c51b8d8f0dd6292a6c7c4630b421e5c1964d8d88c6362e3b586ae9b130e64067834f065d361e05180a10f1d36166c18a4f0c9219bc05180a100ca018c52b87690e6a35ac4c98819126e1a0c365878a9b0707e46bc8a531b0a360c6b14d859af2294c1038367145d360e050809d0e0a09aa585cb0b126d34f6050809d1a7935e633e881712fa35e26c0c6cd0f4935fe23186b29afb1b2c3d24d7b8ed61ac26bcc1f9014202746bb8a2f0f4a1b2c135834f0f5135de36d87a49aeb09041fa4d7388661a026b8c42908b612726b7c553164935b60e4811c9ad71cd43e44d698b9a172451b8d231475359e2a6854f163935963248737086e1a0233ec67d1ac7081c5174d618dd61ffc3dd4d17933a216a06cc0a30142345a069c9ef1366024c06980d91639357e3ff87d69abb172c2e38a37086a28ea6adc3c506993566007887b1aaf262c4034d558146027437a847509812cf60e483fc901320242178b3c9a77071c595cb2b00f919f60fc867d1496028404e8d3a9aa7028c050806500c634dc6a6c7690f15352e15682a707f934ee377823304c919f64c7890303f2293c33e8d3b1a9a1ed452987a512f620844cd8d4b1aa3296c43ec76b0fc5203603e883b101a21f41114d4f8e421c7427c84d49a9b263c32480a1013a0984135821d0f62294c3d2897b104224fc358876b14b6352e3fd8a571a931cd43e34d3b9206028c050867d1a76351e399878c9a8b035c194467d8d9a1b3c33e8a53146e17442e585d7147628fc5158c0781b6301a69dc93503f2293c32486811a7e294c1aa8d3a9a8720844bd87a49a77293c32481f91a7628dc21a8a3b1a7e294c3d5897f103224a4461897b104224fc2148d430ed6296c6a286b308c628fc2e48a2b0fe20f141ed8a3303920e6c1fb4d458ed6296c3b781d3047e22d445489ef1366088c3f8887b078a0f6c4048a33100e0c0c1cd8377001e02a41944d438d5e118c2458a3f0b9228ac6a0c1c90c8134fe050809d0e0a34f61b3826a9a77028c05087070f1d34e61aa830307360c9a69bc0a3014234d63fd878e9a671bd435f4d3184660d32697c82b00bd34b61ad87a89a570ebc1aa8d139a261f2a586cb0d12fd34a62e585d7147e28ac693c5491a4b036c2bb4d238db210d43404d2199ae1a0268fc307164934761e2838e9a37116421284c0964b20145924d1988c6168268acd151309345e39987909a2b2f5c2bb4d139326344640c897f0f51343e06d83289a1b10d43408d0b961a24da684c4350d02341e5e9857497ff15945ff4d0580fa1de441f892312cd340e13982790bd2179c0a4814d09a6133458e4d0197921a0a476c98911d90f06209850308a90efe1e0806d077d33fe2af860299fb1f6c3ec8cfb8c2e30b267cc23304d133de28685090d3533d611b86c099e72d942764cf188fa1afa677c50f089d33b623d86be99d7143c22a4ce980c6019405187690f21339e55786dd15c533963658033006a271c36b86dd13b6275c671c65b0d3d33861ab80490245337e66a8aa70dba2a0266ac6cf0da229da663c5650c1218042e180c30c2605a2661c5bd0952170a59cc613167132de292878e993b15043c74be588e61afa5ccc79b0b2d26c62e48be4911326c44de8c1711120d7c016802b00521ea44be8817115224d4197832b07320ebc3ca89e50fb21ccc3ad8c9c96a72d4c3d54b038dda1b024d8c9b106aa305a4d8cc7f13720d9460b89b1138a2c0c4e680f3005600a43d48b9912fa276440b823311520d24180832a975f330c3d54b03982e0d5463f89b9198e33540798b0308b2305c4d889c501e62eba581cb030b7d26c660b8cb7139a31fc4dc89b10ba627246048903102e33764be8cdb86aa1ea266bcb550f4926c663f89b900a203cc66a813f027a062460b83551366072c04689b0996f26cc0798c7f137217340288cd5027e04f40c4802519ae03bc2b48cb70b7933661e2834699af31fc4dc805119aa31fc4dc80f30b9a04fc2ae85bd035604f40c489b30395335663f83651371334e4818817124e18f2668c97d0f49222660b835511112c0e4d580250f3e2c0c667c22b06912ebe5d789d9046611ec5da8348975f1b4c5d74cc593422f8660e87a4975f00b40138bae974f25ac4734b9997321b4c5d34baf893a2e9e473881b13061e92444cc17111233144e448899112305c079802b00521ea44bd897d1042)) (q (ReplayFast.packedGroup 6 0x1c3406c87b90cfa35743434e05872228ca701c7330d013806051809d1bff11d437885cb098937f62e587be9bf7072431e4df981b60caa6fbc705145d37d637b8a469be726846f8c981128537be103832717922e026eac0db1a2a1eaa38cc91912da266c2f387990fc6132432287190e52293a6e7c6630e5136565158b5b821604fa40ec06500c2188224ac08300fe18e403280610c4201fc04186330be228ec51f8d951baa125440e830f14a61e744f989b70622008c66d854912f625f44108817121a240c5ad85a0903b207418787f90f7628fc37b8a471a361e7404080630fe21cc41c38294903b0da440e4d2980c626dc0f48214903b28ec51585db069e0c0469480db121220744578329061a373a24acdd500fe020c31985f3092a36526f6c133025e03326f3c01d003e19b26bcc90f132225ba24ac7a1147e28ec6bc8a530ff237b459f865b16d6291c0758495019a346c3dd812f1bcd346e3658d1a9bdb28ec51f8549010627cc4db8a4b1bda197c3308487004637bc51b85db08c616844868821120236f40678103019937be05180a1013a1bf426086910f2137b65258a3b147e291c59d8a370e0637b259dc54908c610d42d08b3b0ae937b6051809d1bd6107420b84c09bd7028c04e808313e601944db848708aa13026f3c0db145535e651d8a3f0f46176466d85490146027404089f300c601844db897b12fa25fc4108817103224344818935125216942d08dbd0aea18ec31e80f3014e11640678425080213ec0e380cd09822c843658b6b1496379c14b80230cbe291c6bc8b7f0e662cc41de8de987b60e5a6f3ca4f13de26cc04981d10cc2003c52388031af220145bf882b0e72017a5b5c9f3136e19945b54de18cb61e826ecc09f013a0d3c1b0813f1455365651d8a3f1bc2294c6ec809f013a368c515813f02720d3c0678d950f5130f661e897e9bc3020c03f806500c2378431c87f90c4137866f087bc995332a46de4de5840e0cba6f0ca3f010601fc03280610c7218843fc87b9147637846f1c3691455378606d8dbd1206205c42e8367145e07246708703146d376651f8a3b010601fc032806101e618e43108de114a61fe43de8dd9069e28ac06d8dbd1206072440b885d0239378651f80f30a9216946efc90d1bbb20846edc97b19b5376604f809d00c226dc081836901de05026ebc4c7146d375603280610bde186a6e9cca712f5374636f87aa9b9f0e6c5194dcd80fe0184065816a9b8f20840798dc69b9304e419c81409b8f24342d24dc5814602843a5878c9b6f1ff43c74db59a3619bc05180a10f1e367e05180a100ca018c3ff8d4c9a37360c52786491a36296c3818dc9146e1a0c6518d309a371ec46db87b11b06293c3248d1b0d061ccc3eb8703146e2e0451d8d9f0afa36d42a88a429a3724cc41087030dd628dc5258dc50a8e15242a88a3b1b6a290a40dc5490ae9125624a8703092a174451d85491b06293c32480a3013a03646e38901120e208440d890d1272168468d86869b8f17446de8a3a9b8711642604495946e125436586cf0dba292c5178cbd86ce370a24aca37149e360c324866f014602840328063092a296c6e486831266208449f8d310f161e3c3ff8768892b28dc24a85511486151c5278d83197a28ec6dac0eb0cde01fc032806300c226dc3fe8db50ed218342cc87db08a2104c20b801f0c0e1e841c18168892b12546cfcd83149e19246cf8dc714b637243418933104224344b6899b0b4a1e640798301068e372e1e287e69b93293c05180a10e6603643d8878c9b8f367c6c180a301421ff43dd86eb1496371441089331a8e2dfa6e2c46318a9367e05180a10f6a1edc3c74495949e360c65e8a3b0baa28ac32486cb0d9e1b745258a2f01b2367c410885b12661a1c24a8dc3069e31d26e1c0a1013a33e26cfc90d12da16943cc80f3060208cc6b4c3670691036639a80d8997b19242a484350af2241c40d89390d0e2e0439a86cb01b3036452b40eb9b06293c32480cf01d628ac65e8a571ad228ec6cf85cf0bae28fc51b8549086a15e4483881b12721a1c5c086cb01b31ffc06c4d9f94a6293c6c180eb145635a451d86491b3e28fc2e68a371b771b6466b8b809b3f294c5278d8301d628ac6b480cf0266028404e8d9f0d961b6c3668a2f19f2292a6cfca3b0f4a36564be8817120636f26b4c0cf197a295c32480a3014217542e9858b14a628dc36c87a512f625f44108817133622a449a86830e662cb452d87e30ed61e2c52586ef145e0d7c19783990fb932f63248735197a28ec2ea85d314a628dc36c8d84997b32f452987c71326206448289371b7a35a451f4cbd9b2a175c51f8a37086a32f46de40eb8cde01940318d9f01d61da46dd8dc18d9636fe05180a10f1536f62a485769b2b171c6ae8d95147536ee52786491b06295c6dccd0b0d0536de03280630cde1da46dac0a301421e326d9c97d0f5536c658687a89b5f205c4c787c69b5b028404e834f19f136ae52786490cde36143658d529b0b335c34140eb81d61fec6c24d9396aa1a0a6c2c1171b0a01844db8d9296131e6458487aa9b27364c3ed4d318d961bac6c68a4a81d734c46c280eb0b021f6a6d4c2390d91369e11c86c49aab1b6451b458180ca01846aa40eb949e19246c181171b0a367c69880cf010601fc0328061136e1f6c2c58a3b01d6) (ReplayFast.packedGroup 6 0x2d5c52d8a431cae291c4f780930aa23adc36586ef145e3ac43d2897d12fe25ec4c88981133a22a448d8929134224342f385e90c7a1f9c2d28521015e06740ba82df00fa20e44c58869040e34e40a74eb79c123a8a1b9cea306e6382275ac4631d6716843578eaf96a2244a5e3c0a3013a27cc04184c5098e10f4243437394960dcc7574719978e1f8a1b9cea714a6395c52386cd1d46160452184950faa1f443fd8a5b0e3228fc1b98d7c8e331c647098b8f971e1f9a757cea714a6292c72b8a470d9a3a8c24a8eaf1d563ac666287e29d57028c050876b0f1a1d2c5274ea7892a3a9c7558eaf8fde296a756c3db07793aae7518ea70b023aa43f1899b133a24943de83691c9d3aa605180a10f1a381c3a58a4b0ed6293a753c7ff1d453a966f987e29d470184032861e9d431f1c4c98e9f930224442d04e9d827228aa74dc0a301423a66399878a9caf01840328e570c3d3a5e72187a69d171b2c3698e8a9d2b0e645fb48e7930601244b588e709393a4e1e283449d231b943604e8f8dfa2e8a746c65b0d7d3a2e5d18a36900b0f141e588049caf160452184951cf6294c72b87d51c121b8c37c86fb0ff61b2c5258a37145e296c1af87af12fe25ec4c0899d134224343f38719147e38162a88d1886e715444be897f12f626444c0899d123626841b94719878a01fc03083cb14660c341c8816b1b9a030c2de43738e3217a43f3830102860f141b98e049747028c04e8ba29caf028c0508e569d1311642d04e87966a0a52742c14114553a0e3d28e81998215d273fc08300ca00840f384ed0e5d39f637c8c649cf71d6c05180a10ffe1bdc3c84e798aba16ea5e6c909179a0ca273bc4250ae939d61e587e496a72d4c4814e73932209b445a83748adf0074010856e9ce30e6c18183289cdf1bdc3dd4e5f8c921a0a72ac6e90d3520ee41d807c9a632c343d249458dc61a6a3d6c0f3026d16065218495013e027403080650c36187c2c08e55128a04dc1a787ad16ae296a3d6c5d514a6172451f85d3146e045c72f85511a621f9c0d087e305be27bc0498e090d961eb44be897b1322267448d890d0bce17a42d0851f015e398e03e883d12ca215c07d4d319342266c4c0899d122225fc49285a10f5e1236246863a971f2e3c4cd4945892a398c52985d10b8e28dc51f85511cda381c3ff8a5b0146028452584630b42244c4b589451c121e3437b874b148e293c3238d309cdb1fe43f74e6b8eb62cc2734c0a301421b2c3c74e6792fe260472d4e659c261eba731ca2b1cb626044bf8d7d1c11398637d8a2e9cb724a46fd4e5581e6395452d8e5b1cbf17242ea8a3f14a615442d2890d122a2674496892512f6269431e87e71c121b2c1f687ae9cb703cc5158e5b147e15442d28e5d921a26744928dfa9cb7171c5298e599b4628aa72bc75b0f19395624a8b569ca7072431e8c3d0f5d36b61b18dad145d39463658d369c9f37ec515492b925a24aa726c55d1625391e1ed8e469c97007c0b38da09c9312fc51b4e47892a1fda3e7cbf50f9d391622c80f30b5120862a387a0902f19f431e4495892a208440b87fd14a634ac52b4e439c3e25f240cc3990f95205e24a8a571042028c050881714a6361c36586eb0dee1c145258a47145e390c3e58993103224dc3c687331c19390e24a83af14ad205e40b8a569c831b4c3d24817814602843c78d7d12fa205c4c787cb073e28cc71fc3db0fe119f66538924892b19f424a808300fe18343194e3d875e38e271dc0a3013a1b2c36d84c70896291a71cccb90f9538de3e38e3599721f8a719c7c70e6638c6400878c9baf028c04e86cb0db2375a717ce2b145538b64938e1f902e263c658467d8cfa208652d8e1f14ae020c03f806300c20f0c1d787cb131a20844cd87e7078a0f2c519830d0c6e17cc1c84e2b839238a61d78e278c7a1f2c712cbf3124d388e04f809d021638861b4813e9c3f1254041807f0c1a18da70ec64f0d5d386e0a185e89c330c341c74e17878a1fc270ac0cf1c29384e04f809d069e0d84515810b0b9204fa33ec06100ca189430f80a301421fec33e878c9b2b042c4d8493588b22bfa33ec06100ca189430f87fb1b8a1ccc3ad8a471c26294c49a809f013a19f46d18d949b570fac31e49359b0636aa33ec06100ca189430f875b148e384c3fd8dc5149e192424a8e09069e294c399855d0d961e9c3f8897d102e24d43418339066216fc3d086b70cfa358e3838d629c27018403286250c3e1fec24a855d0b8e384a70ac4250b2d384e3dc86eb0e061ef433e87f09c23379c3d04e0d840e2dfa33ec08313e60ce419885bf0f421074240449580ca018424a867d0c4a186a33ec81d092a28ec032806114b6186c2f885f30cfa38346e24e0f840e1a12706ce090d961d2c04080630faa1ffc396872914a607d43ce87a5052a25ec1c88c0d90420f146064e0b8fc637766ee899a900b2ff4519467d949e296c4f789b3012619f43f187e705be1dc43b58a4b1c0e294c66d897d12fe205c40c8903126a24a431e819b00fa20dc402882b1c121b2c37186ed148e28dc3248d65086a2e04691857b055e05ec02f4e09814602843c787d10f15381e05180a10ffe2f7e375878e8cfb028c050899b133e208440b893312f6336c52987ff0cfa291c37b8bde8cfb028c05086490cfa1b2c3818a37086a380c3c6467d8c92))) (q (q (ReplayFast.packedGroup 6 0x1e944be897f132226044c7892913421f2c3e3863b0c7a1f8c3f3817d05621cd439f8c3705be017c3bc882b115326244b048078fc21b2c4008d8684df291c13788070d963822403c38d14a60dcc52585810c1a28ec2a4859d014602747418807084a10d42ee8a370dda131a403c58106e6183451d8549071a294c3d28e8312fa25fc4bd8425086e10d421789911302267448188a9125224342bb80cf146e292c4f780a3013e027404989b30b42169431d863d08b203cc053851b02f6130409b846b0dea0d3c46d8a2f131620b4403805f001e080c1d58305064d09be2c083730c1a28ec2a4838d14a6291c1378d439b0232d665a897a84df0e345298a470d9a09bc40ecd43121909be2c0845906e618341c6859d14a620742ec8a470d9a28ec2a480a3013a3604741897d084a10dc4c884c1120615dc5298a471b0225fc4c0892912fa2644439846708d2169431d863d014e07040e384890c8e27bc04989b30e0e14ec51788f711f226244c58803106e20b4007807d00be087c100830504de078a62ac303064d266e2ba8bd30d092076523881d147524de1ed834c903b1b342a48d811d0625ec212899d1b3e31521c6c373103a183451d8e7b148e16041c68a4b1c121c0c59d8a36903b207449b85d5145638ac52b493786e620741c68581092a24dc37b899b14b638be3fe87b8933712541b98581071a207449b86f71496295c05180a10f161ccc3a48a4f12871dac71b493794ae1674523899b1496191c7098a3708c624dc4a186ae9c271c0c5e34943928626044d087e316da296a6f1cd49149d2c8639987c6926f167452389371337292c36586cf1c2524de5b68a5b148e292c323859d0146028449b8bc70f1628dc39984630f8e264c4c6898f130226744c889111286266c49385a90d661f9c31e80f3043a0f140e48de3069524de5b68a5b0ed6293c523855f0102018c4db89f30e0a28bc5908e870e661f1c4c98981126e3832590c7030abe26dc4f98065164219a4228859701c638ba724c21d0d65384e5e38a369b3f028c04e845908c639226aec5f50f41218e186834c871b0e343758e08871b218c3318373092a018403286210abe1e845d9866309d6182472b838d0e6131b605180a118d9346e2e88e8e9a2f317c2ba49059302241259ac38d0f41218e375886306e601840328b3514ae1ee4310855f1c7a1ff452d87e71b3e0f2c32d8a33198f0c343d04b358ffe1ee2431c86314ae018403286210baa38ba49fc981126d218e2c088631c1124e648a892d134a1f8a431c6e51a36291a2c0c373092a28fc2b2886314a62cd42e189390f420d042c08a4b0dd61b122c0c3731c26183451d8a3f10c6294c49f85cf1456159449c87a113e6125459a807f01b626dc2c08a4f0c9e345c5238d83198d345e70988631cf6294a663c5cb146e35743678d8f0d0924e651f849510c6294c1b98565166a170c49f85cb146e173c5158e130c1a28ec3228cc714963afc68b865f12713afe24a8373147e159459a85c3136e27cc0888b209a2f15942e18cc7149619142e58a370b9e28ac51d808300ca3af475f8939948e35743678d830d0a24e44b5890701b615ea663c08300ca2dac3318ebc966b28fc4318a53127e172c70989f30106331c20e8b34998f0dcc51f8565092a331c3d04b35966a120249fc86314a6384c1b98a3f0aca12542de893f0ff21fcc19c87bc927f0dcc51f8565092a218c52985bb08b216f40798e130c1a28ec4db89f314b6388c0888a2b198e1e843228b21149e2dac7668a4b0f7a1ee43b5834f0d961abc06d893f0392345c08e4ecd90c6294c3ff8e1290bf260442f4cc7998e3b345d94ec59d8a268a766c4190c113b0e39386089c2728fc4318a5306e6159424a806100ca18842e38b7b0b76044452b85c71c46159403089b713e6020c7618e130f7e1c0c64080e90b2d384e5258061136e27cc041836701d228bc65885971326109464089811d1e24dc5238d558c8e1b4470748e593022392431ca3f00c201944318e131aa939362e28e4c9c27384c3104d559aaa3b343d188009d9f1bbc5174ecd94ae028c05087a912fa26444c78d470f8d3b2e05180a11a8d3b260be863c9d0f1e84394872b09d607cc7434b3586e6159424a808100c626dc4f9808300ca11ec76587a1166a395c30484ef0e961cac0f9829490c70dcc51f8565092a218c2e185bd1d9211ec5d987a11d971adc7044ec986e6159424a89f301063b242e68481083a10643d08cc70c113b261b9860d0f4617842568e0890c70dcc3068a3b147e03cc0858a2b1a5a0d840e48985125a218c763c0db02393b165a886ae9d8715945b5847b1d832ecc3d04d55892a2d5c6aa4ebf936e27cc0118bb316b13af600f80c31b41355652b806100ca18846aa8ebb8f4a25f44c8898f1c8f30147238a329aab028c05086cb1d16292c3c58ebb0cc61afc3a484751aaa291a75dcd530cb63aea745c6cd0da6291c51b85c51d153aee6a983730aca1e8424a86e31d731fdc19e86c09d4f1c9c1cb4e5780fe01844344bb3936e27cc5d94cc780fe01841868869862205a22c0c5650b860444186830f198e13ac011437380c2019430d8e57148e3a9c5298581092a26dc032837310d228fc2ae8e790b7a11ec23a84511bae1e944bf89811cb63ade0858a2a9d47081c19548699d4e294c751849506e6) (ReplayFast.packedGroup 6 0x3cea784c30f1e113cbe1b58f2e9c1b1b447064cf58cce33d27bac6630e610bde04c82f681bf00a406f420b8056082a07fc03b01fd03ee01d80fa81fb00ec07e4223807a088a112c03d0449089e01e822688d700fc235443b805a10ea5bbc02d16ed10e6016843896df199c5b7404d804e0132025c027009514ee04d853a809f009c0274f378dfa37f2711c2b71e6d1436051850c9b8b173c7114c6d8dc631b2640c047190133be3fd8dc499d700d46774cbd8de632f25bcc03519d5121e023848688ff011c23f4483808e120a242c04709091206023848088a700d422940578082015a2a2c0a30a8903a601880e881db00c407640ef806203ba17fc0a105fd073604f81cc80a7010402941cf813e073a02ac04100a90a861508b78822b010c08a444f806a113a078c03101e1086e019821a8397027c0e5423d808a08f222ac03508a9114601a845088af00d422b42198066086210bc033042d085601982149e7300c479c498f8a06263a1e0c035078121de37f87be9007191c3288653001e082c401898910ed3dce1868f0a9ee307241a983f69edf06443108f6d80e20f0a7b5c4e90c013da6274872e973711f4364496f932225bc5cd4f6789d21ca27b2c5290f1d2f8636c8be09ec713a46e7497f934226044bf8d809ec313a4298495592d625523e7c7cf0f513d7e02881409157260445549518aa232b241cc99112a120b67a5877100fa20e44c5882d0f8e1cf439d805e9ebb1d4c39485030d353d6e0d883909eb31d343a780729eaf0a2c1c74837906e01f27aac2bb052d3d4e28786a09c3b118c70e4f518a6619027a7c1bb0c853d3615783269e970edc3e54f4981ae0edc194483380be248c4194f478aa216827a2c7930d013d0e3e58bf3121d3d063238ab49937326c03e4d579aae003a643cc87071d3cfe02f8439105e23564bc88d49e7b0e64067832891a723e44c588d29e771c243e1c5d70f8524462a8898112221692796c7091e593ce605e818301dd3cde0f382189e6b14cc22c84c483df07bc0f6838e9e671e7432e8661052e0e3a798c4590d7d3cbe02885d7027d3cb62eb87be9e570b9c1cb47c18e12172c3e04f298a761d663ac807c9e4f0a4c1c74f258e121efa791c1f904c53c8631287f69e3f15943d04f1b88b23c6a78ec16503713c6e29984be9e3309b41cb4f178dfe1eea78ac55115653c4e4d087e28893112434d4f11872e0e3c0c28b329e1f1d443954c718ebe31c2708c0cb1c2123664c488d89e1b1a0c344864b08713c2e11983449e1308e41a64f078abe18343ed8cff1e0b1804163818516ca01ca781c6d308c61e94780cdd30b513bfe4c989291d921f2a6d3c6671b4d3bf623f85270f153bee30b861500e53bd6037807107793bce0db83e49ddb1b34775c7a717861aca770c39f152d2dce5b98ed5806a1a7a286c50d0a8934263238d089da30c043d04ecd92de1e62747c5c71dd52f9e245863a96fb083c34e49098ffa24245afc6250fdd242676687fd184e2f9c5be89090032006c4d78a130dee1d6c3dd87b90fae2cc42e3819119de3a3c1dc861b1dbe142c10a825b0f2124263fe87f11d9a2f9c5be8ef51daa2d7c7708e8f0b8e173c598875b15b62b3c56e8a93156a29a42a5864f0606036c48485769d9b3bd476a87fd16ae2fa437587f10c5e16bc3638c3f808a30fa5f3cef51daa1ff43a58b310fe23a3c1be8b5f0e5a006c6794b7d9dea1ff46138ed51cae2df42e387b91dd63b84365870507323be47688be71d992df672b8ef50ffa309c76a8eed0e662cc47478ef91da23b345018a0f140e10d42a58575121324245be892d12e93bb677a87fd184e3b547768ef31df30f743f84ef39da23bcc7664eed8ffa3bb477bc7051af13bd63168b569de7395c50b8a03141e281c3678ed69ddb3b842e387fd184e3a3c598874b0e663b547768b570dd61fc42d787bb1de30cdc3634eed9dde3bb45ab4eef87c21fc2776c62f0c5a337c72b8ed10122280c5078ed7140d3b863fe8c271d1e2cc43ad874b1daa2fa43dc86cb0e0a1fbc3f886250c5a18bc77583e10122285c5018a0f13f6286c5098a07040e193c2a58ee09dd7157467e8ee9806200d42cb4ee7951a2a2c5488ee58a962d0a613c5cb184d2f9e021804714062f9c4fd4ee3840e3b8621a899a9dbf1bdc3514ed186020c0c7684edd8fae1e440c88edb857e0ef2747c3991daa1ff43f787f10c5a18bc76d87bb0f72171c2e785cb06ce0d3c1f08e8f01220c0c50189fb140e27dc02481c901b6048c62083289db71ff476a87f10fde18b431783990d961bac37b87030e0a0f8474780910606010c0238a171406284c4fd864717cf0d446f78be7140d3b662ae85c70b293b5e21a8b7d0d022d144b94ed58ffa167403080630b021f6c1de8ed38ffa38fa768ce8f1d9a010c02289369d9b02445af8ecc9d1f27fc7474ecd8c5e1fca651c2071946383275fca1f01213aee0d985c29d1f0244743c62f07c61fca20fc6030c0a107c2774e578c8e19245724e09830a181a41bc989106d35e61b387ba99472f24193498f882613ba4b0cad50ba22a8a486c6af19461a02481c031031a30b246dc7991af21682415c031006a1662403c82b100e296c1378a57071a3aec529482b9496201c52d8a47071a294c36586db145e354c3318c52900f09bc52b838d14a6291c04989b3100e)) (q (ReplayFast.packedGroup 6 0x21b480285e9123a24147738575091210dc29d5005833202bc0ba814ea0071ce4421500186d21eea7ffc6470c9a3fa233cc6791ffb2afc55a8fcf14f13f9628f8fe909ae1b7421984f90d1119e6181867913aa28445228ae315862b3c2a88ff51796233446785751b7a17a42f3840501b603540a584f71fee16847f28ffb8a3e3fe621d88d111b22c94329846a9fef22644d28fbc9fcb16842d2851f091618ec4928bc50fce0f44731467986063f842a58fe5151228b44de89f91fea2f2c46785750c8e10d433c8a8114ee3f743788c3a9feb267c7de4ff3861e08f27f8c8cf133d3f963d18fe51fa3152c7f5890f124e168431d8c1706a2026c28d803f040e152c7f8864b0c9a3f9c480890b119622c42f485e718aa05240a684f51fa13f9e326864b0c8e00fc2ba8dbd086a03547f34ff18a960c0c7f7c7991fdb22c44fd4feb986a27ea7f4c03f0a3e3f9e235800f11bd3f967e78acc9fc7282451e89cd06062f2c4678fdd0aea191c1a78435158a2a8437887ba9fc32b647efcfcf14f93f761818bcb186a233c1958c550c96193406e80d507422c946978fdb886e15d27ecc80b11e13f5e467864715893f2e3f98fd31f962a1456f8fd59f9e2a627e5cfd31faa2a344fe8a3114ea2a4c5488a8f0db6152c3d28eb112fa25ec4c28bcb119a329c5e2892b1b7a17a42f385a50fce18ec06e80d51f953f567e28fd395ea2b8c4f48a2514b22a2454e8acd1f562afc56c82070aa21e941ac830312fa3a0c5e58c35119a233c21b842f0aee0c9c2f4864d015205dc7e8c3a116393f3e1e589fb1f9b2fbc3f34fcb833a053c28c82df1f9330645874fc78aa216927e2c3551f871ea47e0c97b1f7f2f147dec3cb0fcd27ee1cd89fa9f770a143964fb98b2e10442df4fb78c5a18bc00d4fb58a5214bc2624fb39f2e10742df4f1185263c4259ecb3d14b93ec625984b90f152fd65fa8d6a9f5f06c40b54fad810601fc31b4fab95c61b6c5444fa998e201cc22686a09f4f08dc3644fa585263d643954fa39eb21ca27d0c08f0a5a3e7e39889af05293e7637686be9f3714bc29684229f33021404486329f2f011c02185be9f2b14bc2434d7b8c9e35ea7c9ca8314da07241ae83f69f1b3e347c8caf10e6a2b8a7c7c1b102d13e365788f8515c53e2e0758a469f13395c39a86809f0f25ac4968f858c921a0276ac0331da918d604586388c6318d404686309f07022404286389f031df43944f7f8ac219a43d04f7d836a04527bdc43d097d3de633286be9eef027402b4ecd9bf6297a711cced0c3e1642676c597031e1642651c5630f41281e24a860b140d289e088834694470ad43954a1f80de05a250dc047008a1b2250bc97103da0d12509c6a1133b079c4ce4a0f840e2e12505c36914d1281e2f8860f135e01ca501c5d113ff1bc43df49fb86060d444fbc207064d27ce187831112c927c632e855f088a279e275842293a717444dbc6fd0f7d26be39482bb0e6126ae0e4835d07f9267615b8214932313b4394498b840a2dfa4c4c6d1194526063328cec92f30e346af4023939e008a4bac9cb12e925ce4f3897292e3278c4b8496d93d625b24b5c9df12d525964e3896492b326ec4ac493193b624c2496c9d71259248e4df8922923f270c48f491b93a6246a048c9b7012124664db8918922b26d448a4041805e010201bc9ad006d22f601288bc92ef00cc7114057805e015a029c02f00a501560178054809b0254026404b812a012a027c095009d013601c804c809700e4025404f8072013a048c9af0121006e00d8090803300640484017802e0242011ca0b004525d6503802292e7288c0114971943e008a4b6ca27004525ae50d802292cb280c011495993ee008a498ca17004524b65098022924727ec011491f93fe008a48dca0f004524664f98022922b27c40114087810e008a042c0850045011e0238022808b011401140418082008a01bc037004522f64d580228113022401140438086008a02fc8bd00bd003e45e800e90b322f442c4881917a2202414c8bd105101f6491807c9023248c408484f9246213a418c9651061204e4b28812901f259440748fb92ca23ea479c96511e5228e4b288a28ab725e42ad480b92f2202a43cc97910f121564bc8854909725e4425482792f2209a47fc98b12b123be4c588ee9123262c448484993162122447c989111d21464c4885090e7260443948cf93223b32207c991081d078e4c881e2919b264448d48b5932222d2438c99d10e120f64ce883c9197267448c42b391960aca41fc8cb107d02e646580b89173232c45c486591962192422c92d108920d64968834913724b448f4899925a2452421c96b10851e664bb879890eb25d43cc487392e21e62438c96d0f3121be4b987988cb324c432c455b91fe156a207c8cd081d2116467840e8567226c159484391320aca0f1c87303c520fe43a81e2907b21c40f141a390de068a05cc845017120d642180b880fb20fc03e4831907a01f202fc83500bd20be417805e902720c402f400f9026003a408c811001d203e407800e9017202c0074b718cd62dc26f7c6dd1bdd2436323890c9a131b3c6844efd808e3bf2708c0c91c213af62b68ebc9bab0d6c6ea4e4b8ada392a401c02b10053bb63238eec9ebb19747ae4e7f83d639fa709c5d11c2533a60508ce89843193c6104f3b86d6) (ReplayFast.packedGroup 6 0x2afc56c854906061bdc8228af11fee193c46d88cf10e21164231890f124e240455785a50c7618f42bb85750a66046421284bd0bae29ca7fbc303159a2afc2a489e90f721eec1b48a730bb6036c2448dbd1202329c46588710b4216942f386550cae03d47f44f93916e2474421cd0306e91a9e3538ab114f6273451e8a091582152c18186f7208a2b1c8178ac51f7a26844cf89a3120a21cc46685770aea195432b8d030bce037406a8425164a133438a8ce31a5e07e41d082f510851a9e37b90450d4e0c0c5598ad30a9240bc56887bb069e0da453380db1f7a268448288ab0af20cac21281f919c51a9e18190450aa23fdc81786a715521ee42eb83cb07361f9c81e8f92a08b19743a887d70fb21a6c287902b8322186a353c5510606118c2d088db122622643228ba7134a1d6c3f1869b0d4e10943c3853309313fde7fb866f205640ee2a8903aa087203c42b502b8aa227647de902b195941063dd83690bb540ae01f8303156e3ef44d089a5120a21cc4958ff88cb319e432c902b15ee1bdc3dc85d507960e6c538903f8fce3dc481ec81f134d40ae8158acd15b20c0c2a88a5b13d61bdc81e8aeb207e2bc432788db08c62e84557503f8cba1d4434e87d70fb20b0c77d503d8aa21bdc3dc85d514e6396c655903b8b42116474650398a6e2caa81bc6f70d3940ae8158fbd134e207c1e5839b1ee229942ea90358dee1ee2815c3030ae240ac53e903387960d441cd87e71342267c4d388ab116a207c818c32906ee3dc41fb81750152065c0a880df109621aa815c3030aa240ac4de89f907960e6c3f389a1133e269c6558873116a207c2d085a506ea0ddc7b8840b03c2052c0a69014a05f193c3b588cf205b267c3f1502b8aa20c0c2b883cb06a20e6c3f389a1133e269c4558cab10e622d440f8c55065216842d283771ee200ac0fd80a7007e102c814c149200540960f286c09d1b196c37286be8cb319e432c8af3150e405c57b46598cde0c0c7468af513d228945448acd15b20d642a887a912fa25ec61a88cf194e19142d085a508160e6c69c832903f207ec0538811204e409457886590ea2118c350844b155d409e3ad869c8bdb06742f650258c9e1b8c5754e8d9d1a3f7e564901714f53a368078e8d1f7a268460e8fdf134230747e889a7103e3fd445a8c35060615c44f08a1d07960d441cd8f7106520ddc1ba8c5507ea05240a681d504060bcc06f8847111e2c9432a827ca047158422284229d1b0c0c8118a8514fa154446d88cf08b225f44cf87a50fc61b2c3548e8d1501408e1818ff5119e154480b8ad4a043196c34d4fd98a4e151233cc63106de19e47ec8ae320422b7c7de89a7103e0f2c1cd8f7114d2175450587bca04329fc80bcfc11fa13f66318836f0cf23f6480b501f8d062c3c39b8b28a03b0f4c1e88b2aa0371e741a35017a02e2bd4544901993f62e2c66d50179f9e403e7e28a849fb33f645668fcf14f53f8608c863c9fb33f647f0500381be203c426439d840a0e7417a82732005402e36586829fdf17546524fe5829a2c727ecc55106063f645448fe5119e3fd27f2c9f9137a0c0c2b8864b0c9a0f2c1cd87e71342267c4d388ab116a207c1bb8f710292053452e8b250baa211c3de80df069e0ca27ecc3030aa21e8c103900f1fca2bdc3f389a11fb221ca7f2c3030aa23fbc10385510f461914324900b0c2e0e347ec87e713d62bc477d89fb0eae229c3ec88cb0572179c264872e9fb31924326864b0c8e15444d0899f127e32ac46685a10bd2179c01f8c17029a3f647f2500b8c92402c326864b040e0c0c2a887a30fce26844cf88ab195622d42d085a5007e305c3ed8399065a31541bb80a706ae052c80acd5710a603ea807c3030aa2403c7f75013909620ba808c6eb0f75403e7f5864d0c9615443d1890f124e16842d2803f182e068404b863b0a3627ec1e388a7161e232c6ab80af0bd140364b38778812f026c04b8640a0172bc4804c74b0fad3b9e37586be8cf319e41e287ef1dcd401646685e92012179a47dc86d11f614ea521ca430036005c00c891a9fff0d6418185490f5225f44bd89851796233c6538ffd925616847fccfd30c753f8e21d800f11ad3f4e205851b0aee15d406a848b09f63fe27e5c5d719493b9e7738fcb1fa61f9c4d0899f120a32ac60e8fe31ffe40142a885a10b4a3ff453c8fd115753ff64668b930aee179c2ba80a7080e10d47fe500595923f4453d4fff95be3f4453f4ffd9ffe3fee18188ce9fc729f47efcad51fa30d643d44ee7951a2a744e089fd15262a4454787e7200a152c4d08bcb119a32ac773881b1b7a17a42f38489085e037406a90089f973ff47e58ac3159a29ec56087e7040e152c7f1899e9f973f2c56c8fdf159d3f2e2a48fcb13aa284457183030fce26844cf89a5120a32ac43988cd125615d46de85a10816179c31d84f7091603547fd4fcb8f463f2c3f38fd115113f2e18185491342267c4828cab10e623345c985a10bce147c7f346799f961fcc33c8a8d153a27044fe8a3115262a44547854b200a2f2c4668ee70aea36f42f485e7091210bc06e80d52012226465389a5124a1f9c3f1863d0336148416f8fc9029d40262d085a51ffe0674467814f060a401e405886aa00b2a34548854b146227f44878927133e16842d2863b0c7a1f9c3f1851b03320b7c40a883111fa)))) (q (q (q (ReplayFast.packedGroup 6 0x41fa178c1e30cb2417c81a82f0a1270d64827c303209d424619585738f2615cc3425035a02e417a178c2f1157a2b5c5798fbd0a9626844828d2514e2173c7e7903515c10bc61788fbca11f173c81a508d83f6080c6b35047961e02bc6ab4d03979e15ea5e8c3571417036c5e88d2485e3267c46689a10606282c55d89e1143a294456a854b10e617a42f38149029a052c7e78adf0566411c57642b3881a267c46689a71a06195c26684d10e2a355c5928d2f161e0e8410182f1056541164d088ab13f5282e5058ab31f9e2b3c846904515a542365208a0d13a2269449589a11156241418190350b9e172c5338aa306ae036c195832903f207ec10183a320ae34bc843902f0af22b4421286e519c5421e2a6854f1649419636e8b8094173f3c50589a7103e267c46688b5134222ac18183cb07360d447b8837718aa0ca41ba83f5175205240a681fb04060bcc13e88971126213c06f854b0bce21cc206880b14222864822c6f72089282e4d3881f133e233445a89a111560c0c1e5839b06a23dc41ba83f51752026450585cf14c627d42a58d0294171ee43de86f71415417e53c8a7d0a96417c5428fbd134226944828c1d125615dc2ba87a50f5234b431d863d019e12441a78a5d037629dc2e6810b0275417e1e5839b0fce269c40f8f7114ba3ffe2e78ca49d1f156440541e39d1e3ffc32c830303c641941ac83cb07361f9c4d089a71156307440f832720be1e9a83ec74500be257a832cfcf15be171c7de87bd134e207c59ec3cb07363dc450541e383c63a3c7ff865914fe2a0c1e5839b0fce26844d38c1d103e3dc452e85c9167a2a141aa87a70db21b343658a771502198c6254b3d994a2972112c27d112a21320f1ce8f1ffe19648328a7f145e29f40f186cb210a2a1436c86cd14ee2a042e28e4d174a312c0da86650cce18dc843892283c7078c54285c70f7a08945f48a80844b0d3c2e3864913f226f4181855d0ed640bc3f185590aae26844cf89a71be241f440f8d7b0402355c43d834f04460da4167839b1679078e4fc89bd145a418475887a5211a1dcc5d8822512fa192418188cf20e61564405820104f2078a846ceb10f4a1dcc3b8897b10762f14845c3d30fcd41967478fff20ca1962842c5c70f7141968428fcf20c942265248a15165541965678adf0b8e3ef43dc89a1133e26946f888b5125641943818aa4a0cb41945f48adaa0cb291450889d5060641948175085a10a17147e086cb0db61b5471d8adb1c9a2e9462581b50cca199c31b892d210f3ed40828052a10b3f0436d90838dbe2a927e0c3591f813a3e7ff86591d1e2b6283dc0491fdb07240904e8f86062bdc5448a5b144a27a4571836f20f62bd42e38fed13f60e6c45688a7115e2d145a8892b17d2309c5758e8f155d42064d5836914e53a3e2e387bd069e1ee436582070c8e262443886850e6613fc74785590aae1f5c0c883bd053e2f9c3a286b312ae087c5924fed8b8e1ee47f68703155d3fb62ae85c70f723fb483fc6eb15d53fb63dc86cb0f7a0d3c52c8a2513d241fc7f6893ca0ff081c181864920fa250449386830d0a10942cb80cf0656229c465887117ce1abc359876f0e22087c2f5876d0d4d41f66178c350d0a3854195507b95c62a247d5835920f31e9c7f5cfeb12f941de2ae85c920eb042c2de50738caa41ae2ab88cea0ab088410f8b109fff3ffc32c905513d62bd452d8a8915ee2b6433c835906062bc48358aeb0daa193c3d3897d119e15642ab8af515120d6457586d50f4e2614495897d186a30741818359144a27a42b8839b1a72396c19481fb164a211c06f9071838e18f2837c5330f1941ae54483590cb61b8c6258aaf1ba225f461a86e320d541b62e48590a0d7196c3ad869d20d307e469c50678ed61c6638c87a6a0ab3ffc32c9055150e2bcc1ac906715d21b547e0cfc10f4d419e32d86e31f7a268460e87a70dbe312c55650618ed63ac282ad0551f7a26844d388ab1be2307440f8cdb150a0f2c1cd906106a20fd41238c54a0cb155c2ac864f0ed60c0c36b8d7b0d5e088410f846110161a9c592883b07a60ddc1d183a120c7415c697506187360f2c4f18a53150a19e41a88aed07ea31541208d7aa0af14e431d5055a0ae0f2c3f389a1134e22ac60e881f20aa196c66d839b150a0d443ad8c5503f21a7282ac39b15ce2a0482a83551a72417e12383f4a0bb1a7c34d905b858a085282cc75b0f0d33de67b8544a0af1b2c1e587e713423074371905595ce2a04829c3590f4d41460858346a09f0e84825c203064d236646c88d09fff19647fec5c7206919e63a886791df61f5a353c5590aae052c58846798ece19743ec82b90e55196633c866f0cb21a9c55e8a2113ca2b2c57b83031ff33ef47efc549134226944828cab1ffa21ca353c66f0d4e3f7c57a89e9144a2a245668fff157d3f7e3538fdf0d4e412c8228ff906062acc53e8ad515a615241ac902f0f522b444bd865b194e412679885a09ff30c0c3378fbd0aa226844d2890519563074439892b0b4200fc82487a906b229e44de8ff8a09b24ac31d504b8606412c3658ab315aa15243d2897d12f6233c6538bc50b421f8c35586e315a1412e18186cb0cde3ef42a889a1134a24146558c1d10e624ac2d087a5209300fc60b8ff91575411e32e87510e521f5c7fbc7d916ca40aa353c6a7159a) (ReplayFast.packedGroup 6 0x43ae29185a0995b32b463c50e98392439e495863ca1cb1f6c3ec8767167139be21a849c9c131bb462542d98c9a192c6ab41e383c6382416c8e6f15ed438e69290e18a9a153c6ab50df915e2f5c4568b4521854376212869ea1b7197434e50d9906e20ec405842b1a5d435e0f682949cdf2a1c1a88a870bc63f0c57983cb0fce26844cf89a7116a207c61d8e6ea1ab15942e7907485b3382416c81e2a1a7037406a8d2f105e2c94413821f009a0932232c95f0e890b6616c8a8906a21192864c39b208d42d62eb90b4a087152456644659512119457a830320862b348648a7301b60e6c19488af17ae36f2868c2f51a5d4326544846515ea0da43de87bb0bae2abc86482070dee2b8a864c39b18aa22b44578b4517ae1bdc8618ae2a0870c0c1cd8fff14e6036c0e48329115e30a46708c27155d119652c8a2513d20c0c2f183590f5225f44c38bcb186a22d440f90a3209e0e6c69c832903f603548678465187605441bb446586b21ea44be8c350606296451289e907360ca406d80d51a7207ec82790a312f6329c1e383c9219242f456685490b4a168407d84652085433e435886d101610ac40950c98aca0d643d4897d186a0c0c52c8a2513d20e6c19480db14e634e40fd904f21462614495898316a20f141e383c9217a432455790cd8a6e18ea864c10b218e173457585bf0daa11642368fc90f420d343228e489f930c3c188896c85b30b647e490c906aa2a12865c10b218d43261a88fc8a18f173423a85bea18b08e423e90a08133025404c8250a18710d436e85750f262e02169c2d305ba092a85ec7a912fa2f2c41b883b1a5e10ac405854f01aa1032215c54d085615d27e4c2d9217a3f22860cc1d116d42fe2ba8645084a1a8285ec5e3112a3ef2853cc370c7522564d088ab209e428c1818ba9134e207c4cf88b5183a0f2c1cd8c3b07ea0ddc1ba8c5506520bcc12381d501aa1e940a88a1d10d621b44058895214a09f27e4c3cb1f921f9a16cc2d906a2429a85dca2b1b8a28fa857c48b0c81371e6e38136a14f0b648538fbc970f05445c3827ca14f42bc1e990a6a15f178c85750b98c922b1a85bc4350af542d637e87b8a167173c4dd50b1843a35ea857c9a1133e22d44d3881f1cdd42b63ad89d6a153172c2634e6f9156428c1818ba907960e6c7e78f7107ea3154194837706ea0bcc17a81fb01aa0544435886d112a09f4852880b13ea28441b48e6ea14b153432a8872a08f036c7b88c3906510c8e33582890e550b664fc89bd145a0c0c19183cb07361f9c4d0899f134e32ac45a881f06ee0dd47b882d914ba3f241a790ad0f7a173c53d854910e616842d281e10a46102c8234fc9934e207c4cf88b5134222ac1cd83cb13f228b42f18c55187642947e4432386460f4c3f1899f116a268465590a9215b0d3c181839b06a60ddc52e819d0f7a173c53d90ab8a921692854c32307a61f8c853c9a7103e30ee1cd81c107ed0c8e3f1899f116a26fc517830306460a7c1d08b390fae30ec139874b150542961d08303054630ee1e5837486471f8c19186cb187627e451685e31f93268445590a3134e207c4cf88b506060f2c1cd8fc907ea0ddc194807b114702a40a8886d11460bda191c7e3134a24ac8388322a01f15244394323a01e1f8c2f18323069e2694495899f116a268445589bd145a0c0c1e5839b06a60ddc1968a5d015205443de886d0bae204c82b8a768647403c1a787e313422414191835314ba1ef42e78dbd14f5403e3f189a1115626fc51790a3201e31541cc87db0fb2184c61650a386060e8c82fc0dd0651403e4cf88b5134222ac49f89f9137a28b418185e307960e6c7e4832906ee0dd403d80d503aa0544435886d10f22254409820b1aca09f27e4c9a7103e267c45a89a111560c0c1e5839b06ee0dd419483f5015205441668fc89c13078c704900f20be2bda850c01b002e011284fc71d09f21c8282fca8715e6178c82f505b8d3e1a6c0f2905aa12f196c3a49096a13b19743aa86a0a137196c84bc6e30d39417e1ac9096a01f0dbc80789eb14b62a2455f8af50abe18341ac87db0fae3c141cc82c7171a2b8c3a8905f0779407e3248773203d425618183cb07364252807d033201d2e3610386db171a315284cc2070d1138260f185e31c122bdc5438351212f3ef4818c9a7103e267c45a89a111560c0c1e5839b206138261b78e0914b62f4455f4e099c1240cc53c509586520ddc1fa8f7107ee02a40ba82f301be212c41d4f058fb61f5c7828602a0ff397c55c50338606178c8194f078eae1f62704c36f1c122f4630687db0fae0b1c2af882b1e0e2f443a8876500e6417e0c2818d0c0e16647eec52d131d382630687db0fae0b1c1b7806107793456178837697a318343ed87d7058e157c4158f0717a206340398b650c0e02f47c74bd1858e157c306882b0b2a16642e8851108a201cc2098e088cb323dc29d440d9a2a1ea2178c8b9134d078e18181e30cb20bc44f48a2514b22a2457b8abf15b2152c2068af506b21ea44be8bcb186a233c2ba864517a22b8c69c842503f21d6c3504bd1840e3f72206cabf0a962a2452c8a2513d22f44571908f14e60d5c20650358822170a206c54b0606282c69281fb040624045e588cb10e2249c2f485e70c7605240a6840d09ea2c725e8c303040e2f4453985cf0f7227ec45388710c8e)) (q (ReplayFast.packedGroup 6 0x1be432e8c64a1e30d741fdc1c907f5433e329821f0d6142fe2c8908d88264206281845083c745442cc405780f62a240f183511512015c5718535a256283a02bd12b1512445c57a8535157e27a45448b8503f632c44c98905214629648278a25074a0c0c19480d5219e266440f917f14e6033c8ba8e29038242041fa8057078e175c86c8537155d42064c688cb1326241417983ef21b243dc28c854b0bcd2e6671286428a6b2a2488b8af5170a07e41d283030652033c29a8aaf209e2e642ea8e2b14e52e6606783a51512296451289e9196245d44cb89990a7214dc495881f20e218f402b8b2903820bcc58745358ba21bf42258b990d3d078e03d81e315ee1ffc29a40579512296c4d583fd210229cc0dd81412316015a801c1c901bd3f461e38b2a8a6b01ec5448af51fa225f461a853513f62b8a29ac07b15ee400c29a4f538cba3d4c8ca453580f62a2457a8fd1130a24ac4be88b5186a2f2c4bd8abf13d20c0c1ac839b0652035489f8a5921fa289469c81fb219e07e43ad863d0c76070429a90bf10e114d669c81fb073644fc87e83590606152c84690f10a6a0ddc1e390bca32b1974350869d0df22c1c227500380f62a2457a835915ee1ea44be8c350ae228944f48da314e646548cb8ad920062b328cbc5c90aba2a2457a835907362e3457183030652033c3d48597130a112c4958f770c7a06ec0858138a0070e6c1ac830319b615444be897b10e230d44668ca71a720ca48af85a103f644442059002a32b29cc1ac839b060646542e4918d019e0ca45c58fd0a32b0e6c1ac83031a2224a45398571144a27a45668cdb12fa25ec61a8ca71a720ca40fd80cf222246342e98aaf20e2037c4238b252327116c8bb51918aba17142c8518f8b9216528c6c55f0c1a16528c5c5d7136d3efe7df898ca3130d4c8c3d127230b387c46051838d3a1a8437e844ea3031c0c3df517f86ae343a8becc61065101ee87c807aa2f71dd42308ec518f145e62258596a2ef154c2d051759962389431d51738dca1efa864c353219140ce0c481caa02b32ac18185490b4244048558873081606740f0901480f740cc0f1807b0ffe2a1a819c07b03c640cc3ff8abd06a20f2c8648a7113ca28841818fcf0fce2b8437b8fdf159645c61b48cb2a2d315242d051598de2312a4ffc5d713fd388608585cf1c4140ce18185712066456451089e515ae0f2c1cd83510fce26844cf89a7115622d440f8c550652413c1ba837722ce0fd40fd8149029a0bcc8b4516d919624928b4c0df108e223c592907304f940ce2b89032a2b3078c3ff807aa12b454467f5031a2b2180203dc1e300f61f1440048958e921a6a427c84b01bd01ee7de8ddd150a0d4403d42b38d422674397407b80f63ef46ee8abb14a228744f08af3150a267c46689a11156241418190a3109e2b542a588cf0bce17a432284c9029a052c1598fcf15da2b7c3a8872f133a39dc350484f9f7a01ec6ee8abb150a178c44a42418ada089618887a080f73ef4818884f150a2bcc56a916922da2b9c1a88a51143a15c44d3881f133e22d44d08df111560c0c82783cb073630ec84a837706ea0fd462a832900f605240a681fb048e090406f8d7b044945be22c8d94a2db2a144d088ab07360d447e78c5515be07e4813c6e30cb6409a8b5caed0c922b7a8b4c9a7103e459e1e5901787363dc2427cfbd134230748188d2d0ae2405c53e89a7103e267c45a89a111560c0c1aa83cb073634e41bb837507ea0ca41538149029a0b3417b80df109e2292818c5e30ae23ef46ee8a8506a240c28b2c30f22c719ac3d05161861e2d628afc1490bd1457607d85aaa2b7012424e514d8ee245328acc1b10c0d455e11d86c8a2ab08d41a25153958e315c5625151830602f4074514f916a23028a6c2070db6407a8a5c6e7189545261cd8376a28f07ec195514586b634b406d897d186a0e6c19451438ea21a82864c30321914506136872aa27f0d643d48b8b214543f61ac90fca27b14dc22f849ea2771d044c551398796449a89bc3630f5144d60728192874f1f9c1e883d30f961f1c31d90a7074e13f459551338a021512893c39f1b3543ee4be840597e630120f1c1e321f62a242028abf224e2a242028abf1962265c4958993183a1ea457a8fef226337ec5394e9f9342118c74f512f8aba165a4f6c4d711ea017c4f6800ea25b13d431d512786b20d5c8938af4a25722c44cc8cb0a25306740578150a24f3fbc53951258342066c090449b8a6e117c24d51238c8e1b443424c419882048a5eecbdd065144862ea87bca23f006c00b911d8032248a88dc01912e144663d48a1ca027404c06f511786b2445672187a8a217172488551138b52168405980faa223029c2aa85a4a21f1dac573510d8a6e1902885c10b068e26c41a5830f062216442088044a213112c3515107821604f2882c44b0b21440e62a904f03f62c72880c555015e169287fc4450b2143f65ee9092880b0d44202508f833618f2202ccb113263074455890514b228944f48303074a1ea462a90a3209e0ca45078af503f207ec06a80db15c629cc8478acd0a92206c4398425080a191434f8b250dfa34bc2188aaea1f7078c87cc3cb21e943de1818993131a22ac45990f106ed43d66588c0f131943ce06e832ca1e30c0c851832901aa0542877c54f01aa15da876c6471bdd) (ReplayFast.packedGroup 6 0x1bec351525f806a00c4306925d8abe166292dc7e70bd20f140a18390a4b3171c92bc55d1dd1495640c8390a4a70a4404851e98a9647a2928c5c30b8a1202927cce313b547a606d91e8a49b21c44bd4c3b879230ea876c0f3021643b2925c4fb1035492692483f702f636f2924c17f1b7949161d287cea4730824915c3ab064d20ae415922aa4470f2c9114dc785221caa415cdc70022004c00a87fb12e620ac69589709b8f371c91c924513d5491e3e38972a48b0cc43f8467597e61f1c5e588cf0cea15d2921c7a912e1371e6e3922ba47227aa6e3c7f107c648ac0188011002a004c415897100ce00bc3f7862d0c52397c4e7891b0aa2336c6d1897b1b8e26ea920cda312b1364e36d82071b261e9a91fc1b703620e4a91ec13701e642aa91dc97b194e42aa91cc30d13860f2c00a8013002220ac4b8923786aa305291ac0f3242b06ec09b50eda156273a86fc1c907ee230c856cc1d1a593b56325864d1649363e10390df065520ae00a8013002243b44b987ff0022004c00a882b242a272c3ce90ad1daa1ee43dd89d70b96173c1a789c712b210d406d8d8f246a0d9c4df5235938e0c041038ce5234b10d45c0832b0f264692859c0150026004437587051262355449150ad905648544e580110026005418090b3215a0e6c91150b390560d3c1a990b30f7948961b587bca1db0ebc4159215139648dc4eb9235244a0c0487652378dee489291ad235069e20ac1a989bb220f00c40179106a46b48944158015002600442e7895906ae48be38289bea44b20ac00a8013002248941a787bf0b9e48b61a98958a44b44ac9125227932632c2912c79d1daa275c415921513960c0400a80130022489406d89bb0b9e1efc1b58923075e27da912c301075e0ca2856c6f721da275a415c9cf0f3e019c01a8031005e48b44158597139648cc4dd81a7828204f40d381ca905748b44e780110026005491289731056272c3ce87ff0f7642b438189d7245e271a415d22d244e27ac4e78011002600549128973105618342e8891b138e15446b089311a32243c65588cd1342179c264879d002a004c00887e30ed62d044b5522d939e00440098015244a25cc41583010f3e1e74916860d1dd2174448d87b7138e154476a89d7246a243c467864713b60ccc36052359a3216844ed8459245148b63ff922ca46707246698d26a45b272c2a4834f06021e7400a801300220da44ac922d0f6e3b544eb8a0b06ce48c61038922a45b272c3ce8015002600443dc90ad13ae48b4917cb3b244142b600a806b006619bc8569182a45b1c0c4b25227861a00440098015244a25cc3fc92270fe148a63ce83330f6e1b12913c9cf105600440098015244a25cc73681b7244e24c4914922b87c20242914c3c513860c043cf879d136a26b403380150026009403580110c523e8448d861b13be154477485d1138e0e6c68c8cab1f25489e0db879d244e14bc19ec33d0d91489e3ce801501220bac36086c90de211fa912c82b00ce01ac3e2879f0c423ba400a8011002617547158958a4470c3448f50e9a1d2265a80ac6b31e5b03dc82a482b939e1e7c00a8013002220ac4e58549202a3cb44b952218dd6276a796c30d1386004c0088015139630144c98905115615d469289bb06d248844eb89fb086a26fc7968964a4431e7401a80330dee1a7a876c0150026004437587050e0624c449190ed138d487e87782090402487606e921b886e10bc58e521790e2263280ac9cf242e27ac3cf882b13960c044d68025061a270c1cd83cb0fce43244d0899f116a0dd480a8376a43314b4303521780d2019c3fc87db061a0ef290ac79f0b8e3ba272fc1ab03951d561048e5e8ea71d543a98072a42701bc0368768a423169c757ceaf0d65483e38184c6a41b106c2938486a417119c2348b10997f1f643eb869d032232fa904c3b907763bec03985110fad481e2a58d24a40b057c30352038822121a900c39105720e5a16ac2d503b609ea8ffc3af06a2081c8fec93f115647ee34191f98f2a0c9a8fbc3db071d47d627b8438a3e7468c34051f18c9a47be18288729637080458d4e93843a3a4a8f6c3b50e821f228f5c64d060a233a8f4c3a506522f3c2bb51e784660d9c13351e581a20c1c19451e3875e0d4c455893f065e0c9c06b80d10f2a0c1434186850e7e1d042148b1c9f3f1e747cf51e18db61e9a8efc4472321477600c801b00852e361ac8b8ca3b7154c6ab51d9806200d42cd51d78b7e47562978c80a3a710942c851d19792448a8e7c44d1289473604d8095094228d283fc7330e9641fa8e5c54b0bd1472605d80e8a38f0a8c1ba51c581b634b48e1cb8b06510a8e0ea82a304f947062a485a5237f374c3d451bd81b6047a8ddc8b7134246d28dcc121236f219448b51b586ea1c4c3f251b3931a232c2f348b9917226628d8c14d0292037a8d7c579235b2f5c43a4d0f86a6343a8d5c54914f146a6252841108a1469e6f88cab232d46965e78578a3472d1443751a1807200f4508919f840e09325fdc76517f5026604c8207148946762188498a33700fc01d85a6a333017c47e50f386060e8c8794b27964e34ba8a5c65b2295465e23191958d5e1e4c2d051558dd61efa89fc35d227109161fb824507f10ea61d487caa1fb0c3c8aa506392523bfc83141199956241485581191b7943de2148d5698cb))) (q (q (ReplayFast.packedGroup 6 0x4c008801500664aac6b88971034e272c916802f0a921ea44be897b185e2f2c6538129138e48bc4df8267046624c423192b48253069c4e58015002600446b88971245a1ea44bd8ca70a924aac415812908b2169c95a80f313b60d1c1a4823b08e60f6404841298b3a272c01a8031005e130c2ee812921da04da95bc3d70fed4ad691680b713ae20ac2d38eed197703cc65d52b3843a099a763c01500260044079810b1d8e2562958c73513bd4abe0838090a55748b400a8013002235c44b886cb0f5e260c5d38c0312fa30d45e58c2f016e275c0d389cb135a009495589bf0e0e1bbc4e38931086a191c3408b81055e080463b80d501b6037495784fd08561284592882300954abe4da89ad004a2ca46978825255b2c94025845d09394aae36580b713ae26d44d68015002600940088207245e259437689311c1a448c21b842f246a0c1c1828b2510164a6c19783ab075a20ba94dc0b713ae10bc21b8207136a26b401280db24d6434c1558250a46b02dc4eb8207136a26b4012832b2096036c869522f816e275c10390c2a20f206c859c905244d35c60098011002a069c4e5882b1ae21ef43dd90b312b2441c1a38349245e259438486f1248d48be05b89d70392036c91a8ce1245d48d606d885d179642da883c1c901b602dc4eb922d002a004c00880f3023a217442d8bcb194e42ac01185cb216e271a859cd710f761ef405b89d7034e272c018802f220e175c09489cf138e04dc21a80f32156243c61790b2a44307045954d718022004c00a8d710ffe25ca6b8c013002200540d389cb245a32c44c98997120a32ac4958d710046441c4ac8f2da4e61e5c6924d71806200bc69390ab0c7a48d44dd41a7802a004c00881a7253625646b881c90ffe38a44b94cd981e633626b8c0150022004c94d89590f7a1eec2e889c724b2273c0e486cb245a02dc4eb89b5135a0054009802500221c1437589231262081c024863d1252217c44388e5244204841268d71227a02cc79652219956346491052a9879e2caa0d3c0150022004c4b881a724814a9e3ee877d0fb54a9636c8e52a4db48b405b89d710561ebc6c086db13b63c2c4df41a78026004400a922d006200bc0d385c9139e336c4bd8ca7025204dc0798fc71236497c88a8972825320ac0338129039606a41a341a780ce00c401781a6a45b0054009801124da25d4916835512e148b61a7801500260044916929b80ce00c401785d5034d49b694d89931956307493689e3254e4a9495452a78026004400a922ca20f173c88352a5869e019c018802f06a226fc95292a6a5530d3c41590ed068d4a9e01780330e0a099a908c0b713ae1b3c323882b068e0d14079810b043a273c2a4846324214a961a181370352072a94dc0130022005494d835112454a6e1aa89e30e0a0d3c94d52a38ffa1eea94dc015002600443dd87ff25354a86017803323cf1bcc8f3526d869e02dc4eb802f006636044ed926d137e08cc6be8266a4db02dc6bb89d6a4a7493c9295215806200bc1e28343242a0fe2930c5490b4d493e31487f68337066c3f34d1d8686170a05bc035006602dc4f18d1d0eb63b7a923c2eb04793fb600a801300223fb402489650ba2272c763c1c91d8d347692389eb0022004c00a8973016e278c415806900ce00d40198edf0dee0f0c39987490d3e338c58a89df0c8a24c44ca898d0ed625545e28e750e3a1f9468e891ea48f02dc4f180690ffa1bdc3dd83670fe20f841f182ff01223d945b640b7806a00cc05b926c9aeb2fcc46040b7802a004c008926112460d649278035006602dc35087330eb625cc58687a6816f0054009801124c2248c1ac924f0f5e261c40f897d116a30d45f9865d13be19144da89ad004a35d44e792a113d6491c1e283db07c20f8c4e18091073634e418183770a2e0dd460d83f503f6233c05b8197059a154c58852a192f62f1432e887d13bd4a7e18388cea48f005400980110fe21fec92383af12e54a760da823d0699491e00a801300221fec3e589729aeb25f45f980150026004449183591aea1dac4f592470fe21fec94dccb112e5491e45a8bf3002a004c00883c507b60f841f189c301220e6c181862d06ea2d5c38992469aeb260c5a880150026004449187a310561ac410e8d75068a0d3494ac10b06d935d64c3881f12f62f144be8c35078a1f944f583db13860e6c6ba8d388f5b1eb42d3526186aa00540088013252a0ebc4b9875b24c14a5694a873324c14a5e16d9296a53307740e98326a52f0b3c1fa51438cba450a94ac01500260044930875b0f9e25ca949c4630a754a463fe87f2a51f1ffc5f4528d8a9615da825c3ab20950a9e1d58327054e0fd205cc0d501714a2e17b83fca5130eb40e38c1aa25f172489752878dde1b02942c291072d495e2e49256a50721e4105528185221cc293fc29107ba0e5a93ec3af07e949ee14b8394a0bf0eb482f4c1b8f52306c1fb445f88be168293cc89d05ed19ce33987a6a4ef191c49852758de61efa939c3af01b649c68958328979b036c5e68d269b1f036c6c751d980ce00d4018806b0b2e47642af861ea34b081c36e91a4a2fb45f43e4526f8ee220da936c9db0dc6338a927c03500661b2c36a924e9a3b09b468e526b91a2208c02680db087149a639f87c6a4cf02a40a7526585ce0a5a931c7a91ba6169a930c0350066) (ReplayFast.packedGroup 6 0x30d469c891f17e620ac034806707b61fc43fb87fb12e60f0c1d791f718a23ebc0d882cf25621f22167c3db24a500d65fb87ae805f396c60e8cab1156221c05b89d7059e08240088015002600bc4ba81170062276c916803507563d3c4b9832724be1e5c48d87a913c64a8492c8923139e0bd40e48fc71356046c463825112564b1c67242cf80220054009802f12ea045c01889db245a00d44b98e5b127e217c44388e5183a490c0088015002625d40e480b713ae005400980112542248c1039259139e26d44d680250dd64a3c2e88fed138e339407b804919c23b1c89e824d04a2035c21982cf165546961e28f7098ef06b408a41c3835a05aa01ac03113b600cc01a81c3137f264c58a41c3806600c44ed8035245a00540098011183a490c3e280b713ae005400980112542248c8ff8ce50ba2476201ac7c5016e275c00a801300221ccc39a896b0cc600d40d3c6ef18a500d63318069002a0db492c86eb18ae1b0411d82ff0f163bf425491d8805f036c05b89d7245a00540098011005e0eac7a78c35118225f40e1892305ea26aa017c0db016e275c08b8033245a26d400a8013004a00440d3823f040e0db4017890712162d14458832b065e1e541cc83ad075e25cc4df80b713ae1a1c39987ff0fb100be916803113b6036c0d38033022e08fc1b6802f006a15e25eac6dd086a2f54957402f816e275c1038015002600443cb85490656008c456802f168a46944e34035816e275c0d38033022e08fc1b6803113b600540098011086a25940178d27139d00be3788035005e11d42e584c298eb02dc4eb89b5004a2f2c61a832b065e1e5c1d68579137f10dc95a41a7a45a26fc0e1897d130a30a40d341c3802a004c008803306ce25c491687a8834f036c05b89d7136a00945e58c35034e417c63b8437086a2ca4412804f18e9069e06d80b713ae26d401287970af210dc21a842f034e208c697804f0386048a7a7c3ab04120cba018c011002a004c019803106ca25641b392349dd3044c31385bc9cbb12042e14031802200540098ee91e9e25d40188547245e273c01a802f1cba168468c845912ca174438184c29cbb004400a8013006600c41b48e5d12b13d3e00a8011002600cc018836912b23ba42a3922f139e02dc4eb8923245a036c95f88e3121e249c94d81c9258e259278dc0f3069900c67748547016e275c00a8013002248bc4e789711b0225ec6538985125600d4018802f0b4234642d2845912ca03cc78d8975248226ec2e984bf027214cc7a75241802a004c00892359b4625c278dc0150022004c05b89d712e236044bd8ca7245e273c77485471a3225942d08459130a24ac4c18c0312fa30bc01a802f0ae248d44ac85dd03923d4425f4ee9a45e273c00a80130022248c05b89d7006a00bc77485710a924b0c92089711b0225f44c1897b130a30bc5d38ca7125648d44ac85dd03924a6c4b285a11e361902963c033006a00bc2d0864108b214cc25f87b70981490691789cf002a0044009803306d225649198ee9a45e273c05b89d7002a004c00889230da200cc4ba924106d225647748207039217444e38463258e25cc92f891b0aa2205c2d052c7802a0044009803306d2256405b89d7136a26b401292c5a3c6489a920c011002a004c4ba922f139e248c91680b713ae26d401289711b0225f44bd8c2f17e630d465392411236497c4b992c5022e081c70683af0e7e1d0419783271e960c1c80952c586da00ca64dcc9b07a9490600a8013002225c42a88d1912ca3ba42e99240a58702dc4eb86d1006648b400a80130022221460189830f5e278c1b4895901b64afa91ac0b713ae0054009801112461b443238033245a0da44b88d811b26081c4be9123170230d491a52c185ea0814125529b8da2118c21a915aa45f00540098011124600cc9168035005e48bc4f1836924b225644e581c901b64afc42e892719c225942e58f51241d48be05b89d7002a004c0088923040e1b443238033245a1e8c6c08d9306da25f44c19257185e2f2c61a8c031396448c9179235a57e13fc217929b034e48d295fc0b713ae081c6178c351c1a448c197832b05620eb495c52bd87360c0c4c452bb961a360295cc0b713ae26d401284ff256b10bc0d38d2e9e573cac11e43b7876e035c19752af840e46943ca8b80a5571d2c4b9526d8ed61f92763c0b713ae081c00a80130022426434291230e66191432489db12d6315c3608459043a12641258d718a66270e177878a864b10a43258684834f26b40128307060a2c92094c533098100ce09489c30026004400a839b060635c44b880b713ae069c4e5922d10560c944b28ec7006649b41a3834512fa30d44fd8329137e036c11792af137500ce4e18013002200541cd92ab1ae225c405b89d7245a00bc01983c50f522e344c389bf103e09ac90ac2ef07e93b1e9558015002600446b88971034e272c9168035005e1504260845908e211cc4e789310a921ea46e992b482534aac01a802f002a004c008812900460c944b28ec72422150423884c09d8f005400980111ae225c40d389cb245a20ac9368347130a30a4763521187b20f5c0484325a556005400980111ae225c40d389cb245a02dc4eb802f00661b6421a87af12fa261c6178bcb103e48bc4df8267046609ac49882ef0c8e2e0463b80db064a26ec90a92108253)) (q (ReplayFast.packedGroup 6 0x47663f185a10a4611aa80acb83194e46542d085a90eea1e4c2a98555202946565c18ca7232919de157832100be34bc467895f0cee07643a18655164945de44d89a4a1db1574876510b8ada189c0b18602a1db171c2c850e58a2606440394e8f8aae3a3a871c8cd0bce472c3f38521033e02a40bb82df106220ec587886d10160b640a78309119d3ca63d2897d12f626147588e83119a2f144958437086a472c3f390a70c76067c16f8f28a1bf0ee43ec50c58fb61f5c1dd89eaa143152c5844fed927e22ac8fc86849f671bbc11886c09ae71cfc6b9417da0ae18ec31e853702fa2caa7d4c02d00561a227d2c6c10d7e11bc11c80469f47017c4af87429f3319dc8fc4f978abe486467f4f8381ba41c46418dbc91e7135c479886c818f031c7be4f639456006400d801712b103b6263920d0985030606080ec9eb306340744f3d897233aa756c06300c23ab2788c40122ed3c1e2a385a0802300449044f05802247725fdc01117f51d4e00887529df700447834cbf802232fa76ec0111e093b1e00890e49cb700448854e538022431267ec011214133ee0088fa88cf3004433c4ce580223e92660c0111e21021e008808698eb00447c14c7180223e8a503c011140d0216008808480870044021408980220222022c011008930b60088f96808f00440234a1b8022286a5bac0111f652ce60088efa966f00446384b3380223d62593c01119f927ae0088c2c93c7004459c49df80222dd2039c01100e5276e0088b328eaf00443ab482580222cda027c0db039200bc09190e3104a013a4e7c191030e0e4a4e5d21f1b79210e008879f0f3a011402380411232210c39989cb13b624b44ef89e30d8a24c44f585d112e21b346c0897d185e273c2cc84c112061dfc3ed49eb939627ac3ed8b270ffe25c2593c011139627ac3ed884313b60114023879d13c61b14498892d12ca1b3c39980411b0225f46178b7f03f23834491878104c927ae4e589ea93c7277c4e588430f3e24644f187db164e12e44818598964f272c4f187db13d7276c421891913d52c6e288845093d71e7c3b0890308a216624f1c77d1085277e0088843123230b400888430f3e272c2c8851113b611442ca8047008206343ed89df0efa13124efc77f1085276e3ad884293af174c07449cf80221e740228047084a12e434086c524ed272e0088843123233ea4e3c5d30271246e28184ec9087210c3eb8b2d0ffe246c4b849bb86c2437a4dac18502d1246e4b69223246d210e00889190f3e02140218047011200dc48a88bd1df6183414f891b108633f459887ff12da18dc4b885c30046154466d897d12f626144668bc5125617a42f387e7214e18ec31e819f09ea0f340ba8b2a9087004404486150c1a13b448d89191df60c043cf879d010a010c0238037122a22f41cc83b90572247c397896b136a25b431b83cb0b86008c2a887e7133e22d44668842936b004404486150c1a246477d83b90faa010c02389b5121226c45c8897112b215141aa8e530d963b724dac0111f322d5a4d6c64f10e520ae15b82948d87198c3644573886e10bc58d42d38c1a157c3ee8f3d0b310b3e0088045008e1b2c36689310cc61b0a05bcb9508ce136442240338c8e01a40198091016d07f637684c080672dfc4c58032816f4154587824b05562ca2048c22105a61ac2035c0f70b4901a6102803383fa2c72018c011008a010c1808303126e247a017c201060a0caa012ccc10af1005606d8bd4802744ac5c24011816e275c00a8013002248b4019802f13760da41b289711246081c36d87af12fa233416789eb004a277c3248d930e6a1ce44b9803112ea497c92b891b139e3ac42a880678e22179a018cc2f016e275c3428c750ae6037495c88ce804b004400a8013016e275c019802f13760d94491820706d225c491686db0f5e25f461a8d39123e2fcc01889db0cc6009419b92110d9214ac4e340258022005400980b713ae00cc01789bb06ca248c103836912e248b436d87af12fa30d469c891f17e630bc01889db00d2019c01287331ec606ec03580908377198c6e3406b805e26ec00a8011002648b4019836912e202dc4eb836512461b6c3d7897d186a081c69c891f130a24ac0838165037206ec31e4025816e275c36d8207136a26b400a8013004a004458a86830d1225cc3ca864d0c96497c82583270656272c1d68437164d019e0088015002602dc4eb8033005e26ec1b28923040e0da44b8922d0db61ebc4be8c351a72247c01889db0cc62fcc415806700d6278c1c8816b011a13b44e349e3873202dc4eb801500260044019802f13760da44b88365124648b410386db0f5e25f461a83270f2a364c3998797123600c44ed8663119a1ca426485e680d3004400a8013016e275c019802f13760d94491820706d225c491686db0f5e25f461a8d39123e00c44ed86631056019c03580691f5e0e441cc83270f2a364c39987290a5a13b2034c01500260044019802f13760da44b880b713ae0d944918207245a1b6c3d7897d186a34e448f897b194e260c6018bf3185e00c44ed882b00d2019c4f1839907860cbc193925f0f2a272c6c9868521da037495c834d043a4b024f1c663105600540098011072217f44e3c7290e662c5495542cf8022005400980b713ae00cc01789bb06ca248c103836912e248b436d87af12fa) (q (ReplayFast.packedGroup 6 0x36692f866f100a028c04e80651476490c06c8a370b961c0c6f540d9a4b2201432280d9149e360c6da8b81147e24cc5e28d5112f2295c39a8d0c9aa3293c92f8a4b0cde018c03287691212354206cc0d9100a1ec492c86450146028493b878ca543152475a40d9a4b2191405180a101b21e2c93bc7330e96343452b40d9a4b2191405180a1149e03646868a570ffe1e3a92fc66f0cc61bac6a65259900a497c2e88a370d9e4964525525f8d9619bc40280a3013a0194921925914961b3c51b85cb1bd54966365866f0cc6353605180a100c601947038d4c9bd737ac20e84c09a7f292c33580630cde08643998e0d1a7e28ba92bc399065d48ee3cd85d11fe21662402c79b071a48ec51d8591014602844028a471a8f1a34348878a900b01943cd838d247628ec2c884170cde114438187bf069e351c3fe8a5b0ffe165405180a100c63a6c40289190cd63532402ca5700c6018405e80e314560f0c0e483af162a2014929cd7507ed48ee6a3879b0c8a028c04e808300ca15c491d8a4724861ffc9078a57146e494c52586cf1676343451f8735149e19ac3348919090204442df52538146028403180650cc61bac6a65243882e115291dc65d149e196c5258d47014602843ff87fd0dee295c52d878b1c6f1dac3998e369d53059c3034d478f721bdc52387b90d960e343cd8645014602840328703146e3fc42c88a3b086a3aa452b8d471a19451e6f987e49d53451c52d87b90d960e3432287d71d521ccc3408933178a1f8a8a3c7b90d960e343cd864500ca2fa437b87031496291c51b8ff10b2228ec21a914714ae1f5c4848733147e1a042a4922f9266329c68c51478c8a3b2c6864ff1882e1142767cc2f121d3a8e20b8b1a974715447f887e6938f028404e823306ca09a22cfc6e71745075e0eb8a4b138e1b8c2cf4e9d861a3dfc6cfc7a10ac62462612c305228d167e7678c250b3e154c2aa87970f26151c0eb8a4b138e1b2c52387a512f62f144038d9f12fa30bc51b8bcb13062e9c6538b4314761f9c3f182df034230d474e851d093210943778593145e033c7514e9d93de024c4d98b0f1076355c42a820122261a141ad8425005e033c2c94c2583ae292c4e386cb148e1e944bd8bc51b3e25f46128a371d9e329c3f387e305be068461a89ef012626cc22f85a11076116422d86c9046647ac517880b06b2081c0538307065530964e386cb1d9e03cc6cf8a3703ae292c032879b0cb61994523880708a216443d28a3b12fa10d45e58e9c938f3b3c0798d9f146e075c52580a3014201944e387a912fa30bc61286450f36196c3328a47100e11442c88a3b1d32348a612cd9f146e075c5258ecf01e6271c3d4897d17961674041922f148e201c5a18a3b0d7e11fc2b08c24968715245a150ff8ac243fa917d22f14ae075c5258ecf01e6271c3d4897d17e6028c0508e990f8d48d6212869aa45f1d6c6cf81d714963b3c07989c70f5225f45e5859d01061a6c2128e9d1476111484ac47f0d7d3a7604f809d0a9215e406780db1d39271e04f809d138d3b3e84a8a3b1d9e367c51b81d7149648ec91a4ccd884a33343e350959d9e367c51b81d71496490c2d285a90a8e1e4c22c922f0d8e08cc35f8a2f0cb64252921cd9f146e075c5258899130a48d63d2922f8db21b7c5238a2f243f196c6294ecf83ae292c37186cb03ae292c3d2897b194e169485585470f2628ec767909583ae1e94403897d185e42542c84ea386b23a8a84aca47084a383a6cfc1d714961bb40eb8d9f148e292c05180a1013a131426384590822109484a87a912fa25ec6178bc5194e16842d4879301e61f9c1e28bb3069a08cc51786db23a73a6434050958142027c04e834f1b5a28ac09f81410176246411c82691d0b0d645174d9f83ae292c051809f013a1b9c5d184c5098e28ec22c84250a9245a44878899179626142bc87a9019e0d3c6d68e84938f0d3c09f8dad1455075e2ce80a3013a161c4e3898312f62d4465381d71cc228dc6cf8a3b0a92168422c86f9098939866538bc513de028c05080931366118c68c85a9232a1e4c2aa85530ed61dd43f386b3149e06843a490551cc21e2a0ebca4703ae09bc9168a569b3f1a942ce86f9178d271e2ce87a50b0f1a94051809d01061b2c369921f146d075e5238d8112f6329c4c18b5112fa2f2c61786cd03ae28ac73b9095013e02742a38f071a3216946cf8a3701e6161c4e350958c8e474c34286470d4a16741008207145e42542318a370e0e2f1a84acca7178a27bc04989b30b4216a435991950aaa154c16e87750fce202c0d0883a83af291c6c0897b194e25f45e587e10b3a01fc04186391cee48bc91a91d3022e36044be8c2f0d9a191c040807f01061a140eb90951485490629d864083af36044bd8ca7178a25f4366864713de024c4d985510fce3f1c75888cf0b420b7c07b80f503ae482a73bca3b0a92168473b8d9ea46b291c2ca922f9b0225ec6538bc50d9a27bc04989b30a8e158c2b08f070b4a246407b80f503a21f9c75882df241548b64f78093136636044be897b130a30745f98bc512563bfc3e387e318f21f9c3a0873f0eee423c59552238d0a1e54195521f898a480c263521988321ca2908c4251b3d483636e82071a0227ea840cb07210148263e58993120a3074439857706361ea28fcc349248e0d1a8eec2930e5d) (ReplayFast.packedGroup 6 0x1b344f78093136633a495a8a3f0aa201ac2d0920b19de4abc3bb8a5a99d30b4c2c38a47062e295c137879b0b321644075897999de3eb2169c31714ae161c137879b0b32291c2c880eb0cd619a448c80e314560364529835b0cc6292c6c08987103e25f461a80bd0f3a181c391872705a61f741818399146646941cb43738c1a0dca3b4c0a3013a112c2604587862e295c2c3876913420364529865b14961974527831714ae191405180a10d961a2c3d2898316a21be451b89790b02118c6c58a5b0ff61e324bcc31714ae2cb44bc8a5a8ed303645298c1d1afa0c5c52b8587814602843ad878a862f0c5c3b4858700ca01843e286208ed31a9432d88068b0f0c5c1b980d914a6125404180651496161c523865d0cbe198448c8e4b14661da451b86d319a343ec3d24769862e16042ce80831496161c523865f090e028c04e844b0df213022c3c0d914a648b46c08a5b12fa2fcc2c3467782ce0e522c3ce47062f0c5c06c8a530f8a161c51d8cd1148e19dc3668a4b0ed2370233bc0d914a6335c032879b062e161c51d85911d8a33447f88a47082e109433b86450d0a1a0439a8a4f0cc619ac48c80bb0b7a358c5e34cd18f36351c2c845878cee033c18b8ec501b2294c3cd808100fe020c0328ce90cb6197432f86611496246427780bb0c0216f4521858719a24a32674c3170ae219dc06780d914a6019452392431bae33a42bb8cd197963342674c6771d8a15c43cd808100fe020c2a58a431e72180a33bc0d914a619dc515836119d1378e39a868299d319dc51583170f36165451d80d914a633a451f8549141d354e21a8a3699d303645298bdb1d8a0c5c3cd85bb083a16f433b8a2b0b2a28ec040807f01062f2c5f98ce91232030c3019207148519de762809f062e1e6c2ca8a3b01b2294c04e814102720d3c079810316d6292c3d4897d17e619dc51f85bb083a2464674c6610cd6378c523467781b2294c3d4897d17961524931921110350c5e762879b010201fc04180650cee197432f866109de24643008a431aa628fc6748a2b062e28ec0718d470b310c5e51585510cbe198448c865d149e0364529865b14960c5c74c87a9081a25f45f9896f063e1f2a74cc09f013a0d3c0818136862f03645298645019e4a34206890124120c5c4384ce981b2294c1ad807f0102020c3cd8ec500ca19dc32e865f09de18045218d53147e154406c8a530cb6292c330891900c60a5c52787c50f3a01843d48ce912fa28ec4b78d470b3202f41818a3307860e526a3c44b1a8d354e0418ec50cee197c06c8a530cb6198448c90d31456445406c835b14a533a62a580d914a6283e06d840c8cef3b1406c8a530f8a020403f8083148e33a46a986630cd619a452589191b0202944be8bcb17e630d4507834f1d3228ec9348677147e434c51580db251a290c92f8a3306060e9419450d38f3617340828e5c8cef03645298d8112fa2f2c6de80db01b2294c6c0897d17962fcc8f68dbd01ba15244c18c0313de024c4d98677086a10bc2b9923b21a628ba33bc0dd185e19144f7809313661a0433b86849d33020c040807f1aa619ac74c80d914a6291c3318a4b1b0225f45f987c519d2283c1a791ed12f6329c61a866912320294762879b0b32033c05e80bb005e33fc52192b5147e49a495852b58cd2198c3cd9250a5632fcc2a885a113de024c4d98467164a3d2c69752af8f3619144f7809313661abc35884590b8628fc2318551172e119c51b806b0e0e41545174e99948e03645298d530cc6292c6c0897d185e1f1467486450146028403284251fe21a0425c8e98a4bf1e6c5a3523b81b2294c6c0897d185e191405180a11b0a2e043998a371f2b1c1c3c54a0f948e03645298663149636044c18b51180625f461a8c2f130e19a43358919014a1c34762879d0f361914040806304323e5439f8741247628bc11e8359141e081c3428091084a49dc92f842f1476166405d8348a4bf26cc049882f13de497c955c21f101549de5f98f4aa4bf27bc04989b3105e34bc405888f060a09fc41f523b949624643cd864501420274041826b04c21c1c10e8a3709021acc2318a3f0222170a7cac0d914a6198c95d8a4a9aa71f146748a4701b2294c3228a4f1b061cd46c24ce9948e036452986cb0d9a292c3318d53100233a26a3c0a3014201946a38ff09d8b3b143e28769149648ec51b8f9501b2294c52386cd0e6634c27cac0a3013a197c37c86910982131c2d78f948ed3018c03286630cb61da292cc6d31a6148ee06c8a530da61e944be8bf316423b128ccc0e30bbd354e331865b1aa53b166df80d914a637ae3658d519c861e9269fc17b100b466429d469391f214ea06cc0a3013a020c40280d9148e196c32f8693146e172c37e848709821a446df469381b2291c37b8dbf0e6639ec52b88050d2628fc2e385cf147628ac3e38993131a24145e28d3f14b61ff43dd834f1e5934fe06c8a4712f31974527865b10fa292a349c0d9148e196c32e86f71b7e1a4c5278a4b100a191405180a1013a118c3c787b50ffa09ac52d8a2f0ed61f8c36b8ec481b320141c6879d00ca19bc92f80d924763e2c3358669123202ec4bc8dbf0f6e1c148fc49798106020403f80d900ca0e34402866f24763e2c3358669123202f492f8a4b0ba228dc2e38a3f08c61e6c3918d3f0c0e24cc5218ca71e8d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28fc5258e771c2628ea73bca370ae239dc2eb92b5a46628aa958d2af14a6167485d81c9191a1f9294dd29b145e32f452992af998a1f9294dc7e51342267c60e8bf31aee294c94d8a571d371f1c3758e9aa5371f944d08c1d1aee381c529525f861a015c519523b861a3c7a916c9a1195642aa755c7ff1d554846050809d04d607941345209883212028e9c0a301421e3c3c5874b10013b061e288628aff034c2bf84451d8146962ae90d381a6331a7f9c08300ca157c2b1856109da2dc448c4fad8fce3ce60d085a49d8b15247414eb7886215d2732c09f013a01840a0813f017603ba72cc3690f7d391e4e38a2e9c1f0d1c7f9834a98170f6c6054dd9886a3a0a5efc0a301422f7a33ac6750875375e94d8463202a23826e1c1ed072d36262b587a09823329c5e28c10968f15b45a34d5b93de024c1e683cf161d34d61e687770fc934864d0899f120a2fcc666857495f7317c946458783f20932232c39f0f910c5e1d883f485a713ac30041fd8dd22bea075cc53145d03666ec83611d6d034e0758a3b0b0e291c1698a37086a03645298065248607f46eb80d31496198c527831714ae09bc32289ef012626cc23287af12fa25ec4c28c2f178a24ac6b286810e661ce45968a5b20e22dae3f387e31a5e0f341e7926e88cb07f40698a4b16d603645298dd906c2040c51542d383fa034c52580650b0e03ac92180a3013a131c35b84be83fb07f4515858701a6292c3318f8b05a611945238d8301d628ec06c8a530f3619143d4897d185e34848638a370db22e02690c0d914a6161c0698a4b0cc63e2c0fe8a2b05a61ea44bd8ca700ca03ac9218a3b0146027451f85d90a921bb46e185a088cb034c5258b6b01d628ec06c8a5301e604148e08a3e85a7034c5258e9916d507f60698a4b00ca161c075924301b2028c04e81170bba178423a81fc81a7161c52380d914a61b3406987a5130a24ac169907108ca28dc2e68e5888cb161c52380d914a61b340758a3b01a61e944c2892b12fa30bc18b8645012626cc5c08d2320ae360c157846481a70b4c352879b0106034c5a185bf02163482069c0d914a603ac2c38a470d9a1e944c3881f130a24ac4c18b5112fa30d45e58d3505a60194921831714ae09bc3ce86450146027425f84590b721acc10e80d30fba36241a48a2b07321e741a781c91ab60fda6c4c39901d628ec2c38a4713de027c04e809300c226cc09f8139069e033c6c480ef20e20ca405287970ae615e2069c6450b0e291c06c8a530d9a03ac3d2898316a2019492180a3013a12fc22c86b30d5e34d416985b9083a131c352831714ae027c0698a2b0272383c0758061003a03ba069c587148e036452980eb14761b343d2897d185e1ccc5bf81d30c8a1a04217843717960b4c040807f0106391c3358a4f0ed61c1c52d8a2f0c4a081452180d32519391e2c386a5062e295c707c74b0cd934d669082d30f3641d2690ca2b01b236925a1c41d09010b4e2c38a4701b2294c36680eb147628fc3d2897d17960b4c5a18a3685a7020c35284870b0e291c06c8a530d9a03ac51d8a3f0f4a25ec653854900ca490c051809d098212fc16980f30b49121e20e848685a71a943ce82d3069e0d241a381f10e0e491a169ca3f05a634d4690446580be1c342324d35862e295c2c3826f0e661f741cc8a4701b2294c36680eb14761e944c3881f12fa30d42a4879d0c8a27bc04989b31a6a33a41978437085e47ac06e80d510160d3441783c51ac70aac1fa4d358b0e291c06c8a530d9a03ac51d87a512fa2f2c33f881a9a43161c52380d914a61b343d28987103e25f45e58c2f0f3a19143408b7f069a161c5238d830cd619a448c80a5147e0f140758a3b0b0e291c4f78093136649242b942d38d4a02040f88707047903ae06c8a530b0e291c18b8a5704de1e743cd86450146027403280eb084a105c7f882d30b2a033c69086630cd6292c48c86cd0176038c515835b0f4e25f46178c350d021a1439982070fba28bc1cc8329060628cc69a84c5172228fc0eb8a5b07b6351e1a68259068d34d62c38a470f360c5c52b826f05a6165407584171a4219ac48c864501b2294c3318a4b0d9a10940718a2b06b61e9c4be8c2f0d0a081c5178063043201947f880a1013a11642528eed043a0992690ca4f1a4228fc6a38587148e0364529806501d63fc416980a3013a131423a8a4b0d9a116469a8b511306399269ac587148e036452986cd062e295c32280a30142362c69a8a5a9a8f161c03280eb1fe2036452986cb0e0e28bc6a38b451306414a6a3c0eb084a161c52386451c1d348616980eb084a03645298587148e0c5c52b826f0c8a075c52d8e51165a1ccc69042d380ca161c0758ff1084a03645298a470c8a12e42e98a2b05a6360c67486cd149636b43d4897d185e3a6c3434ce98f4a2d5434242d381b2294c032858701d63fc425c8425148e191405180a10cc6292c6c086cd12fa30bc8e940eb862e295c2c3826f148e1e6c051809d010616642c880eb0cc619a467482d3098225e68c8848685a70b4c18b8a570b0e09bc3cd8599148e1644075866b0cd2246407180d9010602ec2ef8979256933a603f808101060b4c521831714ae161c137879b0b32291c2c880eb0cd619a448c80e314560364529835b019e198c5258d8112fa30d4017897b194e260c5a880bb014a) (ReplayFast.packedGroup 6 0x1b345bf44bf897e020452d87fb0cde09bc3eb87331496191c051809d1c5e131c5e38a53084a3a2c34044bf8cde09bc0408a5b19de3a543fd87d70e66292c32380a3013a020c3658b7f0d02360c2128979097d354e51d85dd1496191c0408a5b1b4a1ff47658d870d961c0c6a986809a7b1fe41a787bb06ba37da2eecdb9146e1bb42ee48079e8a15d22eece4f100e36e451b81170cde034c051809d00ca1afc625846f0bba115426348079b7228dc7278a53100e293c69e8361046628bc36d8bc1040e192405180a10d061ccc376878a9d2b158421e8e06900f36e451b866f0d4a201c08b80611d2a007c2b0843d01d2166274acdb9146e034c041806517662cfc2af856309da246439881ed1a79393e0408bdf14b5381e2c88f8b0b3136e60698db9034e28ba6dcce070102296c5ef8a5306c21ebc4c18c031b7201248cf4e138102296c03f80831c2639262ae855f0c661fba709c66f0d4a201c2c88b3f1b05381e0408a5b0db2294c5efc7fd17bd38062ae8f07147d375e32681d30d053716067925c9b7336e4529821d01a61bac3604d599ab2088a6dcc3611b724a9451b4db981a608745814d3d81a62c0a16dc7770fca0b6c8d24ca19d2a1e9257ecdf11c91264600f80e881b338e43f240818146028470080d9010228fc57e8991197a292c3238eab14ae1c143c58d3d0e6607e46dc499181b2020451f8dc5071a018451789911db203a42ae80d3044926460408a3f01b219bc051809d00ca28ec4c88a370b961c0c90784c5082211524c8c0d91c0232845258eab14ae1dac5278647010242ec1c68a3f25622bf4069808300ca34343998d4d0aca159c4c84d4d81a61e82650c0d9010242ec1ae8a3f15fa034c8ac8a37009210d4650849d08b23b9a650c0d9010242ec0e488eb10ca075e06d81228103036406980a30142075c5158e13146e328451780811476353452586eb1c0e1afc3c58a5708b21ccc7274d4d8dba27bc04989b31bad32867098a3701b2028c050809d197a0d9c52586470d9e118c3828d3d0f1609a40fc8733043a3284341408181b2384c51b81d7145607242ce8e01071a1f8433789ef012626cc517925f06ba012436e808114961dac7558463149e295c80a88bf10b6238489c8123093a28cc06784251fe61662040c38d01a6028c050808100fe020c375878f1a9a1afc360847f082208e400f85611d3a04542c883e50f6a0d1a709c59d01b21f848e98e13197a497c06986f119463e928e9c1d7145648cc51d51558c7a389671287c683af03641b481d722aa292a43dc87b044d455606980a301421bac703878b0d7e295c39984591c9e28ec750c5d522a9393e2a48ea083af03641b4859d1c02028c04e80830d4a3aac52b81d714762cec51b85d70e06483c90184c483af1a942ce809f013a175470987bf028204fc51b8705019e03cc1d78463145e16a41a88207121e03ae61a832e81b3294c0758a4b0d9a1e944c2892b12f6329c5e2898318061f84700876b149e474c3bb877513de024c06c8a3f03ae393c90886412526045c2ef84890a7623dc95cd2b5106d4a4e06c8a3f14a603ac52586cd0f4a26144958e010eea1ddc3f0876b149e474c4c18c0312f6329c0eb8e4f242219045e29293256b0f3c3f3529393de024c41d881510aa23f49499112a4231b344f780931366071c0e481c1107620dc42a8d2f22261ab42318a370e0e28bc1af92c09c9f1b343d28985125625ec65389ef012618f40e481c1145620ec42a911308c628dc2e98a3b0a9210dc74140d994a603ac52586cd0f4a261449580d91c9d3a6e15582b107f9356e27e864281b338040758a4b0ed6294c0858d5b01b23a6a6adca5301d6292c36687a5130a24ac4be8c2f1c021dd43238093136617342e48a37147636ec69192af055e356c838905716513a6e36687a512fa30d46178647013e027404989b3027204fc06783651e9e28bc1038d9322460cbc27f83ad075e41f2075ce9b147e294c07587a5130a24ac4c18c03242228ac08592af078a0f2c519830d068e0d341a78365043a28bc103863d07de092a957cc130f49484652980eb215f399c3d24e9b94a6075c2ce80eb0fc23a6c37786ed24be28dc2ec85df022e03ac3d2897b178a034c7de87e7146642bc7f987a0a15f0f341e781d70f4a2614495897b194e25f46178e0113de024c4d98a4f1b0619243b88ce90d0620ec39c8855203e444c0e390ae9d37294c05180a10f16474c3998a4f1b0639de3248d8481d7034c36586db01d538060698e770d96380452986db0d9a28bc6298a4a9c0339dc7008cbd145e1b7451b9211147617443f1928f133e295c5f98e9aa42339dc57e8a3f1c0232f451786dd146e4abc5018a3b13fe4ad2700ce770d9619bc031921095fb1b2c337806315fa294c700921194961b4451783671a7a484410c4e0195fa294c65e8e01145e1b7451b4afd8d96034c36d86cd0db228bc5258afd146d4ac66e28061061a0c4451980e90796432476c8a3aa537029c1944e779cee3ac452951a58c8e1ac273bce77079628cc18683c5234a28ec3f189a1134a32ac495929b215603cc1a392af86d24ad294dcdfb21753cb61a98f2ca34b469418680d30f423736186807f0abe158c2b08dcd12320e5c0f68345069a0da408a4e77a536292c9578a53256228fc3f489a1120a32ac6f89197146e)) (q (ReplayFast.packedGroup 6 0x125475687f281272e14519881923ed018e03f8a470f5e260c4bd8b511cc1018603f8a470dee1bec5298a2f06b2020c03f8a470dee1b8c37d86cb00c228ec5298a4b0f56261c40f897b12fa2f2c517807f148e034c4f7809300c626cc3508d29042a07440f28d4d0a8e159473f8a4f21de37542bb85750c9e28ac06e8431084e21c4085880b063e0d3441783c505ea0fd2030c59d0b0201fc52380d300c601842ae86a10b22166410a85c9013b0074074408380fe291c399875b14ae020c51d809f013a09bc1a7838d06a22c541a98a2f132628ac85d8cbd120a32ac73285d70a9236f45258a37019e118c3d6438d86aa294a137c26f120a26fa137c9bf1b62294c0418a3b195609bc51f8d271b7a28ac0678a3f1476027c04e8369247909be13780831476034c1c688211a490e362ce8db12176294a137c26f071a294c1aa9244891b0e948be438d86220e340418a3b00fe291c0698d290afe28ac06d8b6f0d3e1094681838d145e15fc515808314760c04246917e96df01fc6fa457f962a264c48288ab01060e345178a3b022e01fc52389ef012626cc5d98369061a42ec1ff918b146615246de8a37074a43bc06e8eb706a2440a1c6c08300c203bc1c6448d874a09ba1c6c07f148e1bfc180808314760ebc58a899311560e341a7836b24e628aa1c6c3010142027c04e826b04d207e419680db14560d0409b426f861a28ca041c07f148e1234529838d04de3b6451f80831496346c51b846316de16642bf859496df3c1c2cfce1f121d09be2468a5304de167c03f8a4712331bfc686459f80c203a400f8bb301a6018465180e8891b2dbc246826f00fe291c2cf820f1232038c74c8db08b3f09bc1b2826f00fe291c050809d0df609aa246c07f148e018400f84450ac2167c2ce85810b2212342cc459f80fe291c041826f0b3e1c045e385d316df28ac4e3cb15215a264a2cfc0831496496451b448d8b9203a2041c59f04de020c4e385470ac2158c2ae848d123211fc5b78a52938f09bc03f8a470dd2434c5198465197a271c4c98a53215a28aa686c5d50ed30dac3df448d947e28dc3e38993132e32ac60e892b0f4a12342d0459f84de01fc52386e901a6346c2cf844b0ed2294c2e9869f08de28ac0fc820f1b5a2464696856312fa30d45c28a3318db0c543d0426f945e09bc6368a530dbe28dc71d85d314562c3489b4c6d945e09bc6368a4b0d9601fc5238d311a1a45ca698c0d31b0608e46988bb31b3d34c603f8a4701a634c26c1c5c700fe291c68d80d301061b1423f80211a63111482e4c6d80fe291c36a86d714a6346c51b426f84de34c45294bdf861a3252137ca2f1b0636d4525826f08b201fc52386e501a61afa137ca2f1b0636d4525807f148e171c51f8d1b146e09bc515804918da2f7c5278a5b1b6e1274212826f14560d740e480d300fe291c372869f03f2346c51b8049071a020c74686c108fe08742b0824d0b32222c0678c29024536de4f780931366238c4708bf3178a329c3f187e70b520b7c0d0882c9b6b171c51f807f148e1bdc68d8a3704de28ac05180a11b6a36dc52d4db58392118c4f78093136640546454d8380fe291c6c18d878dee1efa6c1c07f148e1bdc686c26f1c5e296c51581c9069e01fc5238d1b146e28bc024838d162a0ebc4c9899910be207c0918d9d07ee033c51983c50b2a3b646e6426f80fe291c040c5d50dee396203fc08114b609bc3fe807e99df191c686407f8102296c1378bdf1496191c6778d870e0628dc3828cdf14ae360c03f8d0d147501fe137807f1fde28aa677c26f0102296c4848a3f17be292c677807f1456381c51786d11b6a3292703c26f00fe28ac618c36b1861360e6c18eca9c0310647cf4d8384de02043fe8a5a84df020452d826f0ff6360a6fbc5d30b29360e52b8a5306aa0ebc6c1803514a5365e149872a9b07294c03f8a2b0d961b3436d8e47149509be7348a5304de360c52b4bbf8aca2efa6c1cecb1a61354e1d791ff1a7b264c3e4426f84de294a403cbcb185e201a69bc22b068917766178c3523f509be2ee8a4b0102296c69b86ed146e0284051878d0e661bbc5178cef149e1924337826f20a625f461786811a461a0c2128a3b1b0616443cf8e128bbb020452d8cef149e1924337826f014602743d2897d185e177451b87d70e661a0434184251b06131c3838e0d145d17760408a5b19de1e944bd8ca712fa30bc52786490cde09bc3eb87330d02348c2128a3b1c0e38042ae8463147d01fe6a985dd14ae3b2c685807e8bbb01fc5a289830bba292c69e8a530d9a365a69ec08114b619bc1378d5300c601843ed8d3d077a0e640408a5b1aa601fc49e88b11dee3ab4517820701a60c9c197830101b61e8451d855d1b99354e03f8b4513061774525808114b636043fe8a5280ff177452586470102296c03f8d531bee1ff452986cd0f4a25f45f98e499962295a6fbcecb2016361a6a9c07f14ae07248aa808114b601fc52b8ecb0ffa294c33d87a5130e207c4be8bf306c21cfc3a081c9012626cc10383af1e96354a6dcc1c9075e36961fb83fd05a20bda6a9c3f707fa2ca41688979913e0bda25fcbf31a9101fe6a985dd1496191c0408a5b0cde01fc041826f19de1fec3eb8733097e28dc3678681084a392470344bf8102296c3fd866f04de1f5c3998cef149612fc6c185d114a6) (ReplayFast.packedGroup 6 0x1e7c3cd87e70fc60f141c7839719820eec563816b0ed606b47848ac4964315745908acb25c71fec96e8b2725c30ee459c4b21a5b2336c4be8bf30aba1e6c6a48ac716421caa96cccdb12fa2fcc2ae85630ac2008c1498ac725b24b7e6a48acaa5b3157496c8acd0ac61584011828716724b763fd90c4a5b70f6c04987f7069a0d947be52d98aba158c2b0802305262b1c324855f158207b466d897b178a25f446685470f361f8c3b58ac50d821bbc53d80671a61308e2ae92d9158a1b2c2b1856100461e6c0f2822d14f61b6c36f8ac318462a8296cc6cb0aba158c2b080230f361b4c36a86cd154229ec561820f18454b5e3cd87f725ab14bc36452d388c6236a6b1c2b11ac54b460b58073035e0ee4143838ea59f0e2c89952cd8e5219a43358922a597038c6fb52c9a59229fc36a8adaa5931b3436d8a80a1cb2b8436d8a8680c3018487250c580c24312008c06100213c160308f0497f701845fd475380c21d4a77dc0611df532fe0308cbe9dbb018476e4ec780c23b1a5e8c06117a1394e0308e5299f7018467d467980c219e2672c06119c933060308cc098e30184638401980c2006200bc061002d006e030801a9f6f01847db4b3980c22ce259bc061166d2cce0308b32920701844814b2780c22c9a4f5c06113d5278e03089e293bf01844ef405380c2014a02ac06100a901ce030807293b701844ed475780c21d5a412c06110494b1e2a4924d0f514b0e366820916fe0ac419352bf8dda4af623986c6a56301842c0801700360064952c0470d8d4a4e58186bf08e626fa939c6470d9a1a025adc36516b5497e3a5872ca4b30184307860b00e5051641781451075378e3248de2a47b0b0c10c5235872e48460c2816aa4170d94828520986a64792901c65f0cc225c288dc0610036446a8fdc0d106513afe03086290c563afa8f4c06123d218bc3168016a3ef355c5948305197947d639a8ceea3d30184317862d00323edc4b848058c7641c440251dd878a1fda88fc0610fe21fbc62681b707c2447a8e9c0610eae1caa88ec061003644728e7c5650c122efc30091c5830e39fa7adc1b71eb5467e2308537093d45ce3f48df3234945663058606a277018400c80170036247a89bc729226e1cb289cc06118e21cb43f891378cd644ce1748294a1af018422591050d361a7c6768513058a01ca869c52b083213b285dc02109ce0a5a856c6f30d812e7637a8b9ca11304441a650558116023c23f9053803e0452794c6cd0a963ca273fc1ad1cfd412e3238d229fe706dc7f950238dc61b02805c6d9086a1262802c6e70d813fce0d786029fd311c42dd4fe781ca03327e9c2f90f19043e08780849f7f2cec2a489a1133e26944828cab17e624ac40d8dbd0b421f1c3e5863b086e05fc2348741100938963c787890a661ccc712863a84bf018412f80529f7314948994101820202127d3c2b505fd3aae21a8eaa9f1708ec3604f89919e267c3f54f539c6a35227a2c52f137d3c1e161838e921b118c3b5890c9d973efc2324d05978a232c3f387e30bce0b7c2908d049d5b13ac23f4eab8d9e2432751c50509dd3a762a48e99a42e1f1a74aca93040e29d2745c6090c02061c0b44e8580da188273fc0c302d139ee03080171e0939a655b8e659e5a29aa730c54d04022c7a72dc3c10c1218040c3850f0c4139460e48cd31a49393e11783449adb036c1a98d6c9c93072c0e6818900a204f2723c18d078538ee1b3839703da08f2709c0610032006c00b89729c0f130c262850908a937d667e8a648b0301842c04dd580c218bc7db8019002e37360228043069937060a183969b7f1e4c7e94db78a923f9a677c6cf19dd363e1ab8d8e9b6b0d6c8e24dad8e1a3e223aac7390ea9289e1888a268c3b01840c180728c331864037861c9b3f15448024069805601a22b9c02b0ae5364e01f920a9b171d247a9407b8fc201ea6c1c03d20a935363698eb49a770c0c8f44d3186b2364a694c5611f71346e4ec90889a070d4495e4cfd86a649ca65ec3512095328e3ae91ce98ef157472d498b8da2262a61fc4071fd12f963278d8a96eb1e6c5ba4bc78da244ea5d9c6671f4d2dbe33591dc94b7100c8fa4a57861a47da529c65f2045293e17390d6949714ac9044a478d223a8a415c1e7105528fe2618527098d28ee0308019002e006c4984a3797ca28ba519c0c318ed28be03080170036006450d4a2b950a08cc57349ef81c603324dfc061187d160600c8cfc80ff2af48558aca80c3018451b807f148e1be44f74373842a1a82069c8651215028e1b4918a814330d462a4083878a1f92032d235103501860308a5301060284051807f148e1bdc3c54061937e1e944be8bf300c23922031c8ff161d01860418061084a01fc5238e7b14a6018c52d8b2d1ca216041b98ec51475018e03f8a471cf6294c4df87e100c21224069806506aa27bc37d86e300ae292c5198063147e331c20a855d089d27be0418dbe937f020c6e049b386261e823d6c1c11a7515fe2ae87a0892b1f2c31e82b10863066c0be438d9796206a137c98f0c01027e024835d04a10186030807f148e034c041869a80c301fc52380610dee294a030c07f148e1b8c0304093861a0f6c1a24061810601fc52386fb00c228fc52586cb01a63a140318a5b0f5625f45f98c350d4207e4694899d0126295c3fd8b2d1662))) (q (q (ReplayFast.packedGroup 6 0x49b46358daca7072bd457b87a516aa3e32887d10f15d94de656e876b15b54c1e01093070e061bdc22953078626008400e83c50d964e3433086f90d321bec371844f00de01c4281850916de4e0c9bc862327361f74077839906fa07dc10e8343066e4c1c9cb939ca73f0d543d7539d95ea26ec539539b811e4e2a9cccaf51d062afa9bcd38d0df24de29c7c7a515cd4e0e37c862926f34e0c9bc538d8042109436584550782114c038850916de1bb4383938f0f364ddc10d808f271a4e1c18983c506fa07dc10e9393272f304c3d28aed18022b9a1f3c3e715d14e269c48af6a6ef18a49bb538f8c0e18041bf8629271d4e566748ae0a7272bd45448ae32723081c674538f811e4e363ee938b85fe38c21f3c3e715cd4e2657a8a8915c63e4469853879cae2b743278adaa70b2b3440d8abea707198491d53818cce1e829bfc64919d14df633389b2a6f718141bf87dca6f31a6433083130042113c28185090c0a14c41c584830d7607da9bbc6010abe11542298509094a14c29bac3bb00e54dce25993718a12113a882c1c322094dbe4ba8db51ec54db603984e318e14dae0d981ad072d4da6103835104990b4e2b582d298670d6c61953678f36196c2df85bd26cb14bc5a141bf837e18f29b1c22126c31dbc358531d80324c729afc435185e2f2c6b2935d97023986877857b1cc215d29adc55f1f2e263c3034bdd8b32033c5ee53598c1a157c76387d70ea22fec0c2818d1f2e181c4c78598a6af1e343c382e1056a1bec17f5355903615d42a58ac0a6a70c2c4385351841e2dca084c5bb0b7a11f40848e7aa69f179c465897aa69b196c37486c09fcb05247f2534b8c5e18b42c0534982060db29a3c311061e210a9a2c65b0dce435a995c1b1061a0e5c7ad82b9052d2e6e7db862f0c5a2e6c3f6911f1baa1e74517511f8c5e18b483c823b223e1e74187932d0d91447e11d834d265616e45d950798622005c11d908897373edc316862f17363bbc00b4b9b9f6e18b431787f1223e0f6c1f0933b06b244ec5cd8a2f2562196c365907912593ede7db801d26361fdc1f083e3262d3ede3fb83e107c62e6c98b9345011219947db83430d914d167829312a687059451d534190ce053a99fc39705ce0d327f4c5c51fd14cf6117834ca6770f841f1801aa673165c67680e8a66f08bc1a541278b32049c2c853358dea11bc58b53338dea4af27dbc01b08ee3eda998c3e3021a0d32997c10706954cb623d8046a6570d34844930d264a010a994c3af07ed4c9e23e83d707b24c4a0fec65b03f94c9623d86c8a6472e94088930c9ef739342e285291ef54c86172878ca63f1b2c8578a72a63b005c00d896ca63704442b485c285831e3c3c382c105fd4c662758728a62f11ec23e8017008d2e6e11c86671736006298ac01b002e00640115313a56228bc35b879b0b854c4611d8e530b854c3e05380fea61b199c332804298570d8c02487af1856047a985c52708fd4c2611d83e106893ede7db85670b854c1e7bb85d902794c161ed87f6a6070bec3c55301988a18fa937c72d0e5207d414a519d8ee649ba6d5d24b233935363b5864f1a990fc6119834887cf4c043e583e70f5225ec4c28bc5125636ac3f343e787ce0fc46475301932626344cb8c1d178a24ac3d487e707da18f297fc7850efa0b22206c54b08194bee97d8602a5fb157c67f92fb8c02057c2718072a5f326bc52752f38ad615b449852f187ea30e419352e586d20d9c0294e798b8e39e27abc3b91ead41a638485d11faf0d9c3df4faf8ba21c0c7174d0187320e6c6288a949847083c34f4c018ed63a946bd429993f6191c60041c399b625f45f9855d05322b2c0e18b21980a2a3a339c1b5036e3c22147c28f00310a662ae8b2115863ebc3a58ac70c921d8c39981c3151e158c2b080230a8e0c0c3398c23053230048344673951e0e6c1aa8ac70c92151c7eb829903f2340469c4299951e0e6c181879f0a8e1e6c0fb826d05320ba45a58acd079619cc45b83749f5f15745908ac303862a3c2b1856100461e7c2a3879b25ca2ce41aa839b1f5e2b3459882b9058607dc6118fd786062e343d38a7b12fa08b47eb52e58aba2c8456181c3151e151c5968acd1f5f0f2c3f389a10ce73074455830306aa34e43398872964315740e18a8f0ac615840118faf041e084459c875b16413ebe7d7875b0f361f742c186a09f5f15740e18a8f0f363ebc0c8875b165a1a7456686fb00f53ebe2ae81c3151e1e6c5fd86a10d3a160c37d8b21965a015a0e1ccdb12fa23344bd8bc50aba070c7d7839917e64bcc66d897d119a25ec5e2855d16422b0c0e18faf07322fcc2b1856100464be497292f0a5f31e6c0f3828719f53ebe2ae8faf15994bde1eb80189f5f15742af8faf15814bd629787e30d921dac5624faf8f3e151c92d41c38aba336c4be88cd0abe2b043cf854703860f6c70d839083870f6c1cc855d16422b0c0e18cdb12fa2fcc2b1855f0f3e3ebc979c3bb25e31f2c5654faf80e60ae41cb8faf0fed070e2ae85630ac2008c2af879f0f3601bc0388cfb03ca079c1ed834d03860e5a977c79b0d4211342c192ed8fba4bae1dd92e9877201ca973c7db0fae0eec5fd4f0f8f363c3a96cc4cd16552c862ae8b21159a4b6466d897b178a25f45f9879f25ca2b2c3e583991b960e3a972c55d159a157c2b185610046) (ReplayFast.packedGroup 6 0x239e57a8aaf15122bac5668a7308c6239c619515b9a0e1e944be898312f630745f988b5174e2d445e2940122b649b48dd8ae8a2b72aa45418ae5158e456c53651bba4da2a5418183a523761192a00ca9d15e22bdc5578aeb159a0c0c1d287c90c9e118c357871306e935362a48d4ca6b3140c209844e87135004137868d1b1a0e241f2808f27c2263c9ac87dd0c0e06141128168a80f2a641818376a6b309bc37b838928020f94172808f278e38c28adc46322b5341e57a8aed15562b249fb8ae6937331fc4dc4389a80209bc3468d8d078a341c222855f26b6050c9de83890fda18a49ac87a1060203240b4808712e60104021891f03020e7c1988377026e22d47b188c11ee1341e13786f71a0e500431487ed0fae0f847098d2b1d7d50162a3856b0ada500e4ba8e8312e15006046898f277d45261819148a7ff2afc54e8af1159a2bac57a830306aa4ff632792c6a7f7015c54e518397562702683c26f0d321a346c683e307121e7c2b5856d008a01040218d9b069218149de816900de0604227918309721c0409c836c87131e8430186010192366a137cd070abe09bc6c6935b02ce366c300837f0fba0e2436583db0abe4fec3d0841718ea171c61653fb878a4c7e21293e69b37263c209808884df341c9e9855f078a1b2c13787dd26b61f5c1cc93bd030a46340b48e7f09721ec4064908d0c021fb41f2808f05d618e42e48349069e4c7c3f389a1134e307440f87af1b3629ba98fd31f15e94fe656f8aed15e62aac486cac915ce1cd448653f78ed61fac8d389a0a7eb188c00d801718594dee25293f284df341c9e9937b07ca0b94137808f278e18e43c688011db24ef49ad426f9a0e157c047826ea7e7104423f53f1818604529f5c99508c94f3e577876b15d14f269e3878d0f6220029bdcd070abe4d6c0d793bd26f618a41f0801b002e4f3c0b453c7896a14242a2537b9a0e4d6c0d793bd0abe18042818413278d3e1e3c28707042e0efc1644d079a0e0f047c3937b0fae1fb46c693eb0ad64f229f7c21705914fb65718af10c924e4a9f5c3c108a612e49f585650ada31d29f5c60702ce4f466168c749f0f363468393d11f0e0f0438184530ad6105c30393e987121e827c3cf8727cb0f1421286cb27cd3e1e1e093bf084a1b2c9f4801b002e384c229896b125a1cd47c38b4513061e94381911aa7a30f5c683c3c1277e36349e88d0707ca0f049df93e9143e4f943024d0787824efc9dc86cb07ca0f049f48425143e341a9f4c6290c024dde2b5856d0111341e9bb86070036005c4df8e130f36151c4ba896b125a1b246838dac943f006c00b8a1f08a94f9e9c187e71342267c60e8bf30f4a2b7c5768d4915e54f8e4da87dca7a3022c1e08d8d27c2181c9f1860127ca4f4425c808f277218e42df8e7f030a1f729f2c7ed0fad4f8e1e08d8d27c2181c9f18600a77b02f49de53e381164f4417293c30f1a1c0c3f68800a7c315ac2b68086a7bf16fc31c53dd95c62afc5578af715d63e446774f8d9f1a2bda9edcc6b270e0d549c487a712fa25ec6178c35178a1f949bc93a727b32a6c9ebc9fb150d4f462298457003e287a9e1c4b50a12115a9dcc4a50822114a6c6d3c31b1a4ee49e992f6a78736349dc93d300320ba44df93d10cc21a649e153d58b5e11fa9e9c1b7035e33fa9e8d3d10cd64f129e8c08b2772157c010801d26b605a49de93cf80de4f1e9d48450a773363401093b9278e198434c93cf003205940db8605131e138c9cd53cf86260bac9e6c28d03ed4f2e1ee83df00314f1e9dc8d8d07824f1c0db92f6a7931f741bf8606a78f18140b292f6a78335dc54453b99b1a4ee437c93c0a78b0ba439553c3861e07da9e0cd8d277212d4010845507824efc037801d02d218149e086070aca18e2635cc6b15e94f0600e81690c0a006417287ed0f194ee60108453089e198434c806f0a064ee49dfc1b7035e18129dcc01d003226fc0b482e90c0e1e7c0fb530787c60f8400c4d8d9b1a4c1c9dc84b9011a157c00e8f970b2a4ef60c18168a7734c1c9dc855f22c14eee02b8a9aa77302346c6930700420074228806f02d23e5a6bfcacd15d635fc55753b795ee2bbc6008ae8a75312e42ca4c9186063242983c021260e4ea426d939a804b00943d253b5827a04fc0c480eea7672a5480b8a6aa7632ae43278ab6a75f15942dd53ad951e152454653a9811a363404793a907c94eae3d28aeca7534c1c6c6808d004200749bb816900de4e6e37c844ea60f36340109306a6ef18a430253078782023c046937707c9363618993070abe2d649838021084a4e6c381845100e2140c28493770abe18043118b6f1f2e0dfc3ee8313136607c46c64ecf927e37c49d393a49b1b1bac9c387050e06023c1e286cb05fe1e343d9834901e63b3c3f389a1127e37c49d293a7155a2b2c5778d8d15d14e9e9c393a0a74b2b745618adb154a4e8e2318be4a7431a146d6820715053b3e5578af7159a2bac2318f8d1d9e16a29cdd3071f2e0dfc3ee83c5084a1b2c1ed93a30a5a2dbc9c193a10dde4e6a9d0d3071f2e0dfc9d1852d16de0f6c29487dd011e008421286cb271601c422886ed27414e8e9838f9706fe0f6c2af80210d96180426d84e908a21bb421293a18fba0f149ced383273731ac9cbd39f12f630745e2938da44e2bbc9368ae898d72bb456f8ae715e6)) (q (ReplayFast.packedGroup 6 0xee47634d1387b605020f5c6252461050613781eb0d1a344c9e2814100424f947d081b7003505060f5826f0282157ca0d4bf78b123cf20a0c1411a2607ac346826f2836163c9e2943107c9050668981eb0d1a09bc5a986f7028122e61cf88b919612d4e2f88728828309bc68993e503d61a345a9855f0c1e163c2c4814124b10cc65fb87a482834f141e283e303963da43d093d306220cc488d913b008205041cd89bb1ec54f962b593e496a7506468981eb0d1a09bc3658ceb0e022d4c2fa872896a74f1421283e30f424f4c1878311262a447488d897506be2d4aa0ccd1303d61a349e2826f0aca1e849f292310b1249642de81b3018a3da402153e5803e13aca0c523199d63cf425293ae9a2707ac37b943d1a2606dc9f281eb2852344c0db826f0d32188c00d93c705d20b9491889e305921f549905231a46250f6a148d13036e1fb4314801b278e4c82a14c1eb0dee50f468981b727ca50f413794290c1a48c66898623278e06dc918543d84de50a42c4858f0c1e07ac2258d130bde1a343f68629278e50f43de83310f4150f63f681b70d961bec9908f771cbe006400b911b1b9242bc4ac541d957a15245655413810e504a689c26f1a26007c2b5941ca2b72ae48ad8abea8772af45658ec515e550e655d8a9915da2b2457385491036193c18191aca86f0c0c6da54359326263460e8bc50f4a1f9457a5433957a3b14565515ba4da2ada689cd1304de50a40f586cb0df61b8c37b860d08963ddc2c4858f0c1e157c1e2842528664ebc8ad940f03963722a19c481011a149c9184d1384de50a40f5855f0d1a0f84689542983d609bca0dc6f919d546ee02b9081951a4eb47414b5396a6206a689d41b27a61e820f5c1eb160e07ac13790810be20e240db91bb0c1a143c22881b70e061c1c1f286291a2546ee2878b79248600847d0801aa10307ac1379081096a46ec2c7843d285250ca7b4c289003219ac7b454338c1a157c381923128634594a17c1b3035e021418880cc917322e41ba542984de07ac84084b50a1e46a458384550c1a3d845b687071a254f6e6028a929a270f8c1f08e13002e44ec88d911d073e0d7c68950818a1e50a422b41eb83d64f6c0db908127cb18e404783e4a10309bc28791a92102157c2c493e50b7e1c0c7f8833f192d4f960f5826f210218349f2542da3521bb47f886c8a46348c41f253dba7b61c0ca1653dba10250b40f5826f0d96109430686ed0e0e0f149ed542d84de143c84094298abe4234a148450a8571e3417e8e7780ae2a5c5498a9b15323a5439a8e76a853007ca0c54258b8239fc30441eb84de4204306850f084a1b2c0f581b70fda18a49e394252642006ca13c70308a1509631487ed036e4c84a11ce131d7e335e00d8019002e25ac496873519ae3e12a10c6450d924e1a0f5d0810abe09bc0f5801f283b104ca0c41eba102157ca07826f24b218342c4858f0c1e143c212845109761c0c0f553d3861e0c4404441eb878a072c9e98dc90d961bb433687ef03ea07ac3c282c907325074a0fcadf15322bb4579873527d62d146d6541d8f4a25f45f987cb137629c2a0dd40f131e005ca0ccd8d0c11503e04681af131e18229e9c3c507c6072c3d08dc9061e0c444ac891f12e625c41cf89baa10309bc28783c127722de49218457003e15ac25c8d8d0c1242040db856b07ca06dc04793d30c71502e19f87a0a7a73c7c19f85bea77f3b1456f537b92762d145eb89830f4a2aec40d8ac8a4630b9471851bb87822de400f8d8d0ad61822840c629267536360c381af02d109be137908123761a346c6855f0e560e1c3d04d8d84de46ec34693c5210236341e286cb283a48c40db940126f61bf421f940aa6f742041379359282948c613791bb21024efca0751bba376506c9e99081283e5084a00826f1b1a0f143659231087a5062918d08d282946eea0d93d32102507ca10940104de363421286250c522c1ca0a937b137e42343618a3b125a191c91891bb125950861eb9080a83f506c9e9855f210209bc6c6842505a62d1c97e8601010e24b4044828b211a1cac32287032376446aa0ec3db2101506e840826f07825052a0cc70328155056394872d0f360e2c303540f8c0218143cd838b0e5d4206840940f27a609bc34693c5282a0f92a0bc01728155056a0793d304de420434693c51b1a50547d087ed0e564f1c14a82b50f1950569e28cff1ed605a403691330e554fd62b293f4a827005c88d801b12ea1894a08cec50045503e13790810d1a1be49f44f6b8ada3dac00b540d835e02142b68602a7d34d6439453bf8df24d62840d3e91b1a09bc9df93d307ca363413793bf27a64fa42af8b190036005c49689bf008e1b0c51d8647084a42048dd92318e0625c28ddc01b002e1b2c67487072461420684091bb08a14ea62af86010c0642349de93a8a7d3363413793bf27a6157c0478389160e420404384b9094a16549de80bb19fe2e441f08638a77f0f049df8389143e4ddc3008fa1248646ee0389136943f0f0450f86070f361ca21c4cfbb226d09be13783890d1a46ec2af93e926b546ee13786f71b1a09bc8dd8388a81725c4957896ca8132d1c6cd8600a3770f6c37c91baa803005c2968d4ca3771a341868d890d1a48ec9ac8d4d12e21b8c6194ea9861a36226a6c56d1d5130ce4b68975004625ac4b28d4d1261) (q (ReplayFast.packedGroup 6 0x344425d42d786f20ddc16b827c9a2318ac4f9c1410fed12ee9f882050d1a12ec2af8b192792112c37d86e302821b2c79089f2976b47dc58749f38f420c041888bb513e625cc48f8023122a00dc4b889231262336c1aa839f1a223c0c4be897b238624a477f8c35194e029c82b919322054fc610284bb0896157c9ad93bd0b2a15c434681410fee18942ef81170df61b8c36587a110d203240b98301061e2ed44f989731262247c011891512e2248c4b58f03074a0d6492291c30e7a1cec0539012897708140a084250d964fc42a3856d0976493ca3b93c927c151de88d80191d0625d225dc5650ada1e7c25d87f6a8bb1e7c11a834c8977109436586f90dc618a425d9412a8972adc5588d19153d12ee00c84bb046a0d341a780f328962bcc5748acb1e062ab2a25d11528714fc6102868d27e24fa438087a1061e0c444b98971222e248a9f8c141084a1b2c9f887f70c52263c30380c9061e504e3149412a7e3344c102524da49a1e928e1d1c30f4d4f7e3d08d470cd64ea605d8042a53b08bc1764c0795962af46038a709e0b0a143954a1f9e0a08bc1a2834d06ca4fc2252d44b26b651842ca4205840a287ca27926f094a51749ce526f8f36157c80483c11f0112961028f870dda129425c8141143e513c59687dd24de111c8c69467275206341de84e906460ae48e9879d28ee18e4045929ca4df513c22a83c100de01c43008607206249bc7c780c3011e4f7a50fc205143e1e6c2af83c10e5151f61788374a8f70e941bc5479869e0d2aa3bc5bf017630b29e4c66b051e1caa50fca1f084a1b2c9e4850f08a24e74376946ea8e3021408680cca793287c1029471273a1c1c03780710a06114ca28860728ce3e3c00e872d052a165404782fb2791517e81884e3011651d467f81b5019a517c9c5547582b2058ca2f8072a8e706b40b1834d03da02129a4c34d068a4d240215471943e08147c386ed084a1b2ca37c05715322a4c53a8e95152a0d543d3946d96aa448aa35d4651c2551a62df87a1022219ac02154678c0251843034f87a11a373c3854a1f840a287c28791a908a212d47b0814116f249649ce8f86a8cb005c88e913b2236518e496839f17193e1e7c387f70c5617c47dd8f04a753180c9d4861d017a517e1918084943f518c3838a1f1f0f0c3c1888973124624b448f839f171a25c250fc141040a1fdc31587f128c612e43838b190f4219aca328a1f088e165403993bd0c0e1c9c7c34a1f8782287c396860705ce517aa32c06f08aa165407380e506da12eaa31c141040a423422887290e5a181c03780710f3a293ca2fce7f0699516668c8a94a1fb2b2c5748d19155939de5929062840b1b2c87e82050abe2de422a84530e0e517473b542ba87e1f9a25dc347068a010c11a8e7a840b50aca27945928be12e437690fd0e0e129425d81410d96513ca3183c10c0e11540378f8f017a00740d88e7f27f616fc31c808f047a0d2c1a787dd1cbe0e641028139153229bc7de903d1b39518e9ad918d28c306c49de4205a89e109422a83c100de13cc30381b11cfe16fc31c85170f4a25ec4c28bc512561f9c3f1943f28a61dac9bf8a49142a27645408a95040a41c480e545fa856513c228945d9dea1f72a2dc23b06993c1600b8f050b020d32a15d42b21fa0504365945b0e0e39daa2dc4250d9642342288453270601bc27991591f1e39fc0d880c928ba1bbca2d8623267a5132a2ec6cb1ced31ae63587a512fa25ec6178bc50fce1f8ca1f94530ed636b4574545ba7f24e1c3d2897d130625ec60e8c2f174e2f148e687e70fc64de4674868100560abc9e78dad14322a5c5728c791dfe40727c6cae315e22bdc7c68b0b1a915166300944b0781515e54c8adf15da2aac5428af30c921cd4906545595262a5c74a86490d09514e1e58a92a857514472d84b521fa2004365942b2895514684684510a1e1802a15d42b24b151261e58a9aa88b1dac73a4c6b95320f2c635543f87962a5a87ec141084a1b2ca1f855f0aca1fdc5bc8453165a1bb4383942327c24e1c87e834f288a2b845799449150d513e3068b78a84718a43159422a89b005c0b4544b8c024ea4046898ea88f24fc60e8dad275550fe0a0943f0fee18ac314944b1696511aa25c66d03ea00640f887f10f0a0bb2a24c2072729511e36584250f424f4c187831112e2021c0428cd712e55116a229443277d51165768ee10069510e39a8dad28832d144c193eb0f4a2a62a1fc6ed211a114422987f10fee01bc03891590f0a18ac314816910d2007400b829b05da1ae43d048e7840e4dfa137d3db0f963524770414182823aa4473826f0a1e509a990c55f1cf24c842df54278dee509aa1ec2e905ca0b2293dc3d7061a49ea9dfcab5277e2b0aa18c3dd0c52006aa14c28b0e5d239e0a088e71d53105c754540f8a62006a473c26f0a1e239c9cec6fb0e0e1142990c6231cf548c60db940ea1731e8418a831318593da685c8ac29a271a343d048e784de48c40a0858f1ed21b8c225868d1a2649643078bf7084a1b2c91d8f77078a0f640e58dc911ce4c84145872aa6434abc6834f6984de143c22886ed096a12ec689923124b218342c7860f17ee050421286cb10024c841e283d9061a072c6e4836d273a0a2c7b492470692506673d84e90e593d863148f60a46309bca0d8b789f430e2c3044f3d93c6) (ReplayFast.packedGroup 6 0x27a45668d7f1e06464c68c929701663562789c90d16ce504c95586cb0fba10941cc93ed1e263c7e9cf897d185e4e1c75894af0d0a081c540876b1505243625d81eb1c623f748188b6728264bd418981d12556050421286cb27121c1ca4d838f051a0064311938327ce2f0c48687a51e3e51e2486caed1556243456f4f1fa70e1e944be898312f626146178ba716a22f1449591cd274a1f8c3408ce91b5a0b7c3a0802b14323c7c554549ba7124e7403881eb097638c47ee860728fb057c1e1547992fa260c4bd8c1d17e62e9c5a88ca70f9247349d287350e82286457289dd158e2aa478191931a32418c0598b24a88f2b8c57894b315ed4e26a0992ab03d612ec7188fdd0c0e057c8188b6725ea0c4c9c38141084a1b2c385938928f20e3c0f7899d050e07d49e680730c46111ca3e93bf293a52eca2387a5132635245765479a70e4e2421293c3873252bca3c8aed29662bca718d41303d64bd418992ab09760504a2893c3096a0a1c1c783b9057e38c2a3cd39f12fa30bc9c394af274252ec342547783e20492a39c549205d504e0f584bb25ea4aac0a086cb13e62cb4a41815f06261094a11828d071e0f0c17c82ed03e21e829dccaed15e652cc56f52f596ce12ec0f581410d9650247ee8d4d12e224c44b592f5277207ac25d92ab28123f746a68087084a1b2c5969422a55712ec0f5868d13664aaa9e1c6010c06140c0af8072a5571a643468b67097607ac0a084250d9650247ee8d4d0c0e40c44b8893112d6057c97a86fb0df2248c4b292ab2773419c4b652ab92e2193c48a88bd006e4b74312803112e6008c3d484632826260c4c28c1d11b633ec5a8892b1dfe15542a9829f0d66415c955882ea5eb010c0229478a4df05941cb4f878dda1bbc7c34b6789762d9c0f58f1b8cc6331a5b3c4bb16ce07ac376908d0d961bbc6a6937d1e35476e587855523b53c6e21288e696cf07ac25d85fb8d1a331a25dc55f0bf612ec37b85fb8ada157c3cf81eb028210943658b6708aa114c9e183c1277201c4a5c94770fba0e64596926f0e0e086c47385fb02ca0e5c0f694728bf717ec9c393931e272a1456f8ae715da081c1a8876b1fda3c4a2fdc5650f4a25ec3cf85470f36526c29885fb072e07b478d92f4a9371e7c3cd911691cf25c4496892311ce25aa12ac25505d951dea5c855f16ce114c22a84f3078215b40f584250d961c1ca4d8b6f28ed526e5b394b90abe114c38385650a8e10943659387277e51f4a5d93a7126624ec4388bd729360c74a5954bb840e2a1aa5cc55f16ce1bb42294baf975e27225b3c6e316cd500e022934896cf15b42af8547084a1b2ca0185650abe1be49ac81eb084a1b2c5b78b67271f4e3c9cc4b678abe1be49ac879f16cd4bd65e28ca70b4a2b1c97a8acca96f072453554b585260e5a5e1caf315ee2ba45658aef155a1e943278bc2a96736b45858d6aa9632bcc5438ae90ed63442a4ccaed15060d7ca4c54af95be29fc9bc8d10a95b0b8c3c6547da77e4dec342547792e225d44918931010e24b401b891512e6022404286470f4a51dc4be8ce90a9a153c5e58bf300d215ec0bf87caa80b2bb46bb8a82a79b4f3400c511780320a3411a81f6986730cc4b84d1186be1c625b3cd110d1a07ac6a68141084a1e843658547280a1fdc31485fb16ce51da14ad0ab158907ae0f586eb03d6445c2af820528fa1c0ca13908d00de01c428794ab0b8e180430390311f1e18e400e8e11011e0a5231ac08f0c690a5614a872ca957157ca338594a95308ec1a254a3a75247e2a42c55f28ce4d6c4c79481811a4ef2a3ec1eb0282506aa19cadb13f62a028e8c20723a227eaa0dc7fd0fe1445e0f5820509771c0c22942058dee07ae10284bb03d61834a0d41eb83d6445a78fd08f02f934566028cb91ce907ae0a084bb040a07ac2af868d1a2a1fdc3d08ebf061e520268ac4bb040a07ac2af868d0d9635443d0830f062225ca0f5c4250d9607ac68a8af31576441c5644d158f4a390ca1944bb840a1b8c25d947d040a528c3ee86f90732521454c8aed15ce2bd43b58f1f26b6050c1818d149e3f2bd434686cb26b23c7ca465485897651f410286cb0df60d54a424d158796345473a5485a7f6015c54b906715293c7e2b286072062521478f54a7957e3b14566547da8fa1b8c1025347a68e1e82a3ec2050976528c37d87d70fba1be41cc86990d1a050421286cb1f021cac274935904da0ae42af8cfb149e06140c68603231a529c54c8af507960c0ca3e8fbca94f4e7c4c1897b174e2d4465391cd00ae2a2c53a8a95294e17242d8836d0695529e54e89c10c722a3c0ca8d19232e464c23187930aaa1dd4a52cd830d65528e25d9117840a1bec02b8a9914ea445c54d54a1a91a2bd2092c345024a0d325e1c76b17863262a4fc3cb1515525e302949702d14e3ea4e938f0f4a2bb45558abb15921dac32792a0a93b25f44bd8bcb178a1f8ca4d876b158a206c55b549b958e206c55c5499806a2bbaa49c7e7292650faa4bc56d0c0152562c08e7b0695524e3b5948aa92314bc240548f8186010aa46ca990796341a9ccd0432731522e1e58a94a087410c55f5489a6ae1caaa39d473069a06d43025487a2763ef498e5485830a21a225dcb2d0975520e30186070c52263aa40c311010d51fe1bc8375033e05429f8c79f069a1604a2e80448977))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c9c789e1143a29445768af515ce2aaca36864f22f62694495905720e2488431e538f8dc647342ec8bf7028200442f989e326f63e3c5b086cb28ee3f4c8e686fb028200442f989e30bb24dec7c793fb16c30ee45b0537b9fa600448e689e306822fdc2ec85f30a1e05049bd4fd3802247344f185d90c5218ac3fd93c71fa6006a9bdc4250d964dec22b86ed1a2650e43d2897b178a51b4a53537b8d9610fc3718d1328854736008850f068218840c885f30282109436591cd0c4a4dec22b86ed0e0e2ff4a37537ba39a2fdc31285d9082e1b2c37d86e32476524a8e6c0110a1e0d04310819117ee17642f984250d96473422b86ed0e0e50ec9df937b274d47368e684250d961b8ca1d8c511aa250e28e6c4250d964e64a1d91cd08ae4efc9bd86ed1b5a52749d551cd884a1b2c21f86e3271d0d06a0880110c1a16242ec844517ee105c20885ef0a1e473421286cb0b7e042c3d08341285a513ca0f51cd97ee004430694110bb2111421e841708220ffc2f784250d965104a1191cd0f41513e3d2897d17e609bca23d0af14e1473618082cb22ae507c9c387a512fa260c4c28bf3119e2e9c5a8892b196247344f28a2115de2b2c5708aad15d24e5431e863b0aaa080470e8f03033214745885441888a4c7e365931ea8230504008939b8be64964689c30d24012fde58385d896f33e043ec45d9802217cc2f78141084a1b2c0f58bf70bb22de4a2789e30c1a344c990831512ea25c4616941096f3143c5bc939b08a92de62f98bf70bde49649909201062a109436585fb16f14c861898287072d2de6043942327a11766008814103d60c342f985ef072e344c145925916f10046008856b082617643004f8f8c46189c00d4ecf8b8e4c826afcaad157a2a1c5708d8f14e12d9e7c29099150517662ec8d5f0022104c20b872916ce176438187050dd61bdc2b5801f084a1b2c767845700de3e3ca4193dd27c751b402b89a1127e5152767c1410022104c2ec84170e522d9c37587050e061bdc21286cb27c6171c3d887f11d9d4f8e2ec80110ad6104c20b872916ce1bdc2524ecfa88e4f8c76789a128d94fde3148dcd00354f8e5778aad15d22b2ca2493f68bb30044209856b0bb21802858cb5121613b865778a6d1dc250fc7b8538386da0d1a2ecc011082615ac00f8b670bb2181c81893e2a63f10949c1931f28a65124a1f86490e6a51043405443a88625ec3d294a0a8872f14653946d18d72abc5668aeb17bf410c68c45d997be18a4008856b082640c400d86250042105c3948b67003e181c7c7806d053606042088141084a1b2c2ec8c6b087a1bb438393bf2876510c770949898d731ac94ec2fb253931ae8ab870a8bb31094365843f088a1b8c37d85d91eee344c3f8878505da0d04199813f28721e944be8bcb17e632c46034bdf80222d9c2b584132062105c3948607003e3e3ca4d806d082231ac377880117be023c9e394ad0d9131ae21286cb18d6511e54e8af7073e511aa4dc6cb0dc61beca49d493153a2bd457b8a89073e0d7c01a5493a8ee51e654c90f915e551de662946da9261f8aa2fc20714f14ba63ee844125d1504e5d882229e273c4c5545391957235b453652f5a6f23ac2955caa9103a3c4e55c8ae5158e3aa62a48d1897bf006c17f8b6296cf3aa40084b638a521e3259aceb10fc62bb45558ae7159212ee4d0864f1be23262229c23505d9004625d81eb0282114c59a8011168e1804a048b630bf651441e084b90b2a331ca3b8f5880232cd42298011097607ac0a08fdd1a9a181c1c18bdf0fae1fe43d887b30f422d9c9e84dcd8ffa3be25efc45303d612ec0088b351fba181c0af8f6d284d2d9e0f88344966b114c00884bb03d6050459a8313071e07d46634b358dd61bdc3368cc688a7004425d84530c02140ca134453828207ac7898452896b2cd4397445380221bdc0f58703211a35340218045284e01c40378141272100460f5801109764aac229939d0a06181c1c2872c88a74aac0a081eb0022114c7898bdf16ce12ec365870b096a3732789cb6f0bfa38c26e6cf130f3a3a9c6a68dcc9d4f1e742fe8ea69e271094789850307824bac97a8f130bfa0c341cb828b052201cc0c6890d28be5002955c01103d6050479392ab273a01bc03885031a9a01140219391a6da4e263ce834c9e4f0c4c79352ab97be00440f58141084a1b2c95586450f3a0e3c1c8872702ce4b344b8939112594aae5b38bdf08a600440f581410d964aaa97acd7f12194aae21287290bfa0e4418a890c97bf004425d8bdf03d53c4e30383850e5d38c618994b49aff18ac18a816724fe5002229c4bb0c02140c9ce8453002207ac25d92fb05162d9c0a084250d96321c5a38b63121a19ac660490d92e224b44988923273e081ca36480d985e448a229c1eb002212ec97d828b0d1a1caa008cb6728264bd40e892ab270e12ec0f58141084a1b2c7188fdd0c0e40c448687c51e2608fc383939d08a613cc3ee801107320e143c293890032145c3118d7f28f228745288aed15ce341c1e683cf101a3002a3cd3870f4a25f44c1897b130e30bc5d38b51178a303c40f91cd274a33a434082af0fc6018e16f93ed0ed628643a283cf00c54fb650a8355079e20dc68d889d27cf071c6d24d7f95ea0d546bf538984520bb26bfc7a7130e207c4bd8ca713062d445578aeb144a) (ReplayFast.packedGroup 6 0x30ce330865f0f3a1e6c9108c33168e1f743018341008a0dfc1a64c3396861e6c308860d1c9638d461952218112059c5a38f9b93c64abc90044bb82fa1bec00886a1133a12ec7cd821103ca278c3eb87dd0f061e141dd80730a2a136c990931e9f371b2c0be8af50df60044350939f12f6329c37c8aaf15d6267410a82c30fba3b1c33b860d0f0625b42b592ab1f364882955d2ab26430f641eb931ca443139429884770d1912ee37c86cb24422b9c5768aab0ed648ec25d8ac8a4431bec008817d0d4226743659221042207944f187d70fba1e0c3c283bb00e6145426d931f255f0f14957531f86260e5c1768165003119de18a8676a443004435086fb0d9648827e9c96b12ca24c448a88bd124625d45f28d7b24da0f3c8538fd2a4434e7c4bd82150586267491052ab842a0b0c4ce8e18a4430c34606838ea23711b421144df8c0618040af84df00e542260b38b4724020e44304925903223c1e2828620878326741e082149cbb005c88d417d82fa1bec008865d190b1a845efc99d0e552f0e7838214892b292c2e143b5803639ec72e417d876a1be455786fb15e22bac3658a890c9e2bd43d2898316a24d8c4c2892b12fa2fcc57b8a2513d229643e587c70c7a1cf40e0817c876b1be436583b5092a48821dac6cb00221bec37c8bc30c46189c1da8ae715da300410e830d2476480c844882d87ae005a1dacbdf0aca0ed45248a1513b22ba45408aa715ca28ec1ac82cb0f561c644be897b130a2fcc5e2892b105a1f9c21881a10b2216642e480cf185629aa1dacbdf0aca1e944be897b130a30745f98bc512561f8c3f38c79012e0b7c3b58a1913ba2bbc5548a831dfe415c21885910b3217240678a6d185606845878b29076a1f2a218c7e70fc60b7c92c87cb0c7a0a7c2184bdf892a278450e8a5115ce2aec5428aab15e62bb43b58c010fc6087c4d0899f134a24146f88bf3125643bc0a087c71e96415c22e873d163912563d2897d12f626145f98bc512561f8c3f3809705be12543b58a1513b22ba4847882c892b1f9c3f182df012e28644ee8aef155212543e34bc38d96321437c86fb17be1b2c5e1922195ce2aac5768ac90ed612ee25d87e297871b2c5e187a512fa25ec5f98bc52442292450a89d915ca303c3f18773079e20b2910c7a512f6329c5e2898316a2418452689dd15522b1c54187e708c631e47818d19232606843c98555294947364bd91bb978a21f25efc6f917be157c22bd23b0cbe198422b91a9a63638d2840d20124b140d63b58eb29fa743bc22e8d829f0f07ec182821f10793a16272801a9b1701c47424bdf8df21b2c5ef8b349867197c3308c32966b2f0c1f38d5115e90f9e1f38d8b15da1dac59a4d8b87ce4e7c4bd8bc50fc61dac9554bdf8df215945ef86011496362a71ac3410b85362e2e185bb021617825efc6cb17be321657a8c6b9aa22bda5efc80117be0f149cb8ae715e62bb43b5943519612f7e1868f6f07220e3c0c386210a164d5a5bcc80b11251a66683939f12f630745e28ca7271a31aa346cbdf159917be32f8661280512e616183c288af292c642804687830b0c1c943418cbe1984021414195ce2f94576401183d61bac1a081410fee0042102c56b00360594304401183d6004422b860d0a1e08141e0445783d6081422b8f87263d115e22b855f03d6004428782050dda3fc46634457840a004428781eb07831bb422b42058dc607ae10281eb0bde0042102c34102821fdc0f582050782004428784550ad60d0434c86130d1a46a422b84b9284a278c9218d8b16460ae45bc4d8b88ae1c1c21286cb237650e24f9cae7150a355456f469983d60814008850f08aa15ac1a08e5a8d1b004428781eb040a11542b59243198d17be28785ee840b004428781eb0bde0d040a087f703d600443468205087e27cc34c8d8b0df6109436591bb291a4ffa4f9c0110d1a081420989f30c2615ac1a086091cfe40d24f9c34113e638d27c6c7cb287538d63468205082615ac1a0801103d610fc20886cb160e38d278fcaf51a2a2a6271ac609084a38d4a1d94a119a2420271ac18717ef39fc2e1468d8d3207ac1a080110a1e1be49ac844f0ad61044304818702ca01cc5fb83b91d8e1e0c34692fe97ef07ac37c93590022143c22781eb0022143c1a0856b0c12061c31041eb868205043fb81eb0022143c37b87030e0a3fc4306855f084a1b2c78f81eb17ee00426cdc6471931344e71a8cb083d705040f583410fed17ee32786b283d700442c483410a1e17ec0f591a9275d1a36141940e83d717ec3468445247607aa486c047008617022fdc0110c1a17ec21286cb121a10f45838f8d178635449fc490d802218342fd92590abe0d042878141084a1b2c0f5939d1a263e346cd8167121a0c4c14393c3071d366e304932124020c546cd4d13a4b20a2c689879d0cd648040b3890c8bf7157c22285fb03d5344e92c872f0bf2344a2f7c6f70e06115a1a0c341002217c42f7850f0282109436586f70e061c143758ff108ae1834a0d87291e3f331c9f18f8c97ef143c58394268bb352dc31e434197ee3f4c0a080110be647344f185d926f63e3c5b08341082217bc28784250d96488422b84b90dda1c1c78f93e315e93c7e78f90af15fe29ca78fc4251e3d48865fb8fd3028200442f991cd13c617649bd8f8f16c20b2c14f86cb087e)) (q (ReplayFast.packedGroup 6 0x368c52f4fc1a4b21f2c1458399190d34463a684e30a86111c305851490334e3c0be870b0d9634445408adb10321d2c00894930f4a25ec5e287e7078a015ca1a8a949033276450a8a4909121b2c574881909e61e944be897b130a307477f8bf3178a24ac3e387e30fce429c7e0481995d21b2c40c4fc18e820b7ca0148199aee3f044be897b152a2fcc5e287e7078a0c3440c93f89a2305f49c7870b0d964d0c3a58011292634443d2897b178a520a597d2eb165d520e3f383c5286a514a688c4890d96344453c87a512fa25ec4c28c2f178a24aca41549b802e4472a41ca2d13f2191c3f18c790eee520a688c74b00221b2c68854998c8e34c41af8d7712fa30bc61a8327197a448c1d684ff20f934fe4f185770c7a18ec14f8d3e9a23524c6888d771f8225ec5468bc50fce0f14a1a4d118c8e35dc4be8983130a30bc5a8892b1776509404b8d10a9271d2c27185430c221452a41c63d0c76066c41b88f70a7610dc27e86809a23191c3e2870d1a2151be27194558a861452a1ac30d26eb4fe47ab9374a68705f438584890d964d0c4ea8a4514222b843d2897d12f6261460e8eff17e62f1449587c70f961f8c63c863b05621ddc27e9402a68705f438584890d964d0c4de89f9145a2a1c3d2897d130625ec4c28c1d1dfe2fcca168b51178a24ac3e382db18f21d04a0153438c8e05f49c7870b09121b2c6bb897d130625ec4c28c2f17e62d445e2892b17765094a1d809726862af48f6942d18f21f9c1e78b0f106e23dca0053439aee191c4c18b51284a25f46178bbb0e1a4d0c5e38d10a7f30e441c7815f28694d0e4c18b512876191ca12897d185e2eec4bd8bc50e1a31e43f38d1117e650b49fc4b238e96504414583b9164619dc498866b06263d9c6e393430729510e1e294432915513e1e283cb151a510e1868f57282151064c2892b12fa30bc0e48d5b0c8613ec93949e78cd2279a9d7c565275e16f4238846d02224f24486543b84421ddc8d253e3930e207c4be8c2f27c550e655e8437287550d61458072a85b2fcc9345425807e00f4359542386b20262a0fc05715253c9e3a5941105160ee45918677125a19ac1898f271ece371c1ca81af003150464f192faa81f138c28a431785ea0c5aa01c05f165223f4587853b03361902701c6cb084a380c0f55401965214ec0e3863ea7f33d2c95453e39ac6262a9e3c4370e7e1a029e1c4bf12f94e9e5f98d4915794e3e0be93870d964e3c3e293a7149a28644ee8add15ca2a0c698820706b21ccc3d3801112fa30d492b8d111571347e1ac874512ae257441980dd184a347c1954d11840e0d643d3897d185e1a142178d3109fe260c5a88c030122261c40f897b178a30d46888775278e0f3c9e153c786b220dc4ab874500b24b0c1838032a787358c3a2895712ba20dc419819b075a0fda9d3c17d271e4e1c36593a715022b6c698820706b21ccc39c87a7002225f461a9257156e2a041ac8adb040e4f0a92bc60d24ba1f740679256a7871e9c4bd8bc512fa30d461789d9142a292438c87710fce0f3c80f93ab81ba0eb419753a78ed61b2c758539980be3c449cbc8d708714e3e3658deb29622bba9c6c11108da011a5c5c35f06c22972346ca950ed62a5a1f3cb8b1a7105f634683e70df61d6c0be93faa6f7364c357506192aa268a346c3e70eb605f437d91170d961a3402b8a99152a418454b468d8eb61a32990c103008548862e184ad0b792cd60c3860883c7419c92c81e287cf0f9c37d922116694bde45b92afa2820dd2910c3e70df61b2c91052ab874a0c0c1ba5265875e470a910cd51277543ee87d87a6a22f1a540f54b3580ae2a6234cc143280d1a5e06d8357023d1a2e15d838e87cf05f434b86950d161d2437c875f166e1b2c59a815f061a48ec1f383911eb649ec1e291170d3249647cb43e78e660e64030818d24ba0f9c57a8af706aa1f3a59ac15f20ce1b2c59a83c524761a62833d25919fd2cd60af86cb061a48ec1c8806119fe2cd2619cf0321562ada2f7c3db0df61fdc314865f0f3a17bc0b3920107220f0c037819112db13bc6a645ef8f3a17ba416d401168d17fe00886a1105a1bec0be899d12da08542ff8215133a0f6c189839702be12e22ffc313002230cc1ca878302be1e8403985ff0a293f4e31487ee9f370e442f987f6905b05f4008882d0d41341e5568463159520b637d899d105a085492c83131ede341c1ca482d8df626744164f3d89ca1822683c5f70f4130ce1898395071e057c1ee93cb00e60bfc29f878c92db1bec4ce817d105b0b0c52b417d802205f4346c65d0bfb1a8432e86fb17bd12ee79e87d688af0f6497b417d82fa1b2c37d86f909761e6c3ce865f0cc217f45448aeb15ea0d7c55787af12f6329c4b6816708ae20b40db83d7263a5004311860d0d1920b6900922088af329c5578aeb168e183422b868c8bfb12ec330865f0f3a1e6c0be86f90df61b2c2fe920315da2b9c4168c01043a4d241e283d907ae341c3118016905b059c5a3845713c6341c1e292008bfb12ec34786610cbe1e740be86f90df60044365835518663e6c7e987d70fba1e0c1dd83b900e614542fe906724420f644165221872e49949a4506792d6419c4984fd393c618342f983b924023d6c9cf943d12fa260c4bd8985002e2f2c5a88bc512563f4a7cdc08d011e0224a0081671f35) (ReplayFast.packedGroup 6 0x1f2c3a782fd073252da454c09b081e157c0a0870702fa1f9c1e28f4d02ce0c54a568f2b240218d492c882d115206d44f785df29693d36660855f211225c43a78b3309d649649024431878a0d2a04dc17d0d96026c3d2897b178a1f9ca29817d01362b8436581410e0e2a9420787a512f62f143f383c515b61f8c3bb897d17e6284452289d5130a24ac2188c79194e30d460e8fc11586346461e8797075e0d547a68b149f83330479592811259026e3658cc50135148ea588c2c8137026c36587a50fce390ca24409b8d963314207809b09b2148a6dcc66b05262dc41898ce50e5613a4036873325fa2dfc31381f9137e4f32291c55f0fce0f14660897302ce0c54a568f2b24020e4431a9259105a06d47f383c289b3157c2758b1f02be183c303409b89b2103c0a0823f0d961f8c3f382df0f4a25f44c1897b130a261c60e8bf316a2329c495881f012e026c7e089d9158a47b482b8eff20c60ebc1aa83cf165221449f6889f0a4636e48894fc18fc61f9c5f98097185e0b7c7e0409b8fce0f145f9809b19823caca018931250319a427582d325023e3aa01c7e70fc62fcc04b8c2f05be1b2c7e0c6471776509463c91ed187b418c1e78836813749643a78fc0812b026c04a8a3d08c6127a454c1eb211a481459944d982821c1c5568aa70d961e944be897b17e650b45e291ed1e96271451a8a0118f21f8c3bb87a5187a500a207c70d02fa050438386cb0bc622a44f08a1d14a22b9c56f8aab15e62aec323917b081e243c4cf87e709b2256e7de8a9891db08bc2c044d9878a2aec5798aab19de3aa43998ac91e564222207c4350c8e30bc5f98b81278e47b47a582011a5e20bc476908709b2233c183880b08ba103a454c17d02821c1c11f86cb295e1c3445486471aa2256a805c20105ad22a652489d9154e2b6c55b8ae90f4a25f44c1897b185e2f2c5f98ba7178a47b47a587e30fce0b7ca628d2f11521de4291851d201553166b987931d6d256e556895b1579530e1908578a9831e944bd8bc5297f522c3f354b9a9722a4aa5ecfbd151952e66628fbc8337066c31e535d886a30bc5e5935c9acf15ec2ba80dd1acd52de1458677041a25c2a5ac55f0b21411604484ee92b736ec3d2897d185e4114157895aa96319ac7b393c8a95f35445704b1f8cd213ac63844959cfe1252106c20d05120b224adc9e514422ba45568abd0c8e10d46dd87a51d0608044be89830a9e153440590871796201c5d3895b104615ec3a280db163d528633484eb135d520e6028a94a71730145455257980a247a825cae1208b2ba4556904b15793e862718b6e97df19a42758f671b8e08122fac79b0bea50a258fc04b09fa128240cc2c90cee07e41068dbb12c905065f781410ec6278c3a5877d103205f48628b1e97df206457981410e662a140be938b15bd2c7e54c8a8515be2b9c576876b208a39d20a0c81915ce3e84576876b163e0044542817d15be050410383510fc62fbc92b414190322b9c7d08aed0ed62a140be870b0d9630043f182211342269449f8df11256050455d8adf1aca294450e89e109121d549c7d0710c762ca428d8fd591f2520a7d0c81902fa2a1456f8fd502fa1c2c40c8b1f0022524c7d0830d26ea06dc1eb8e5d09d2497ca0a828b13c53e8640c8b1f02fa1c2c0089493061a4dd47d083d707b21e6c7b38e5c963f206458f938ea75f2b9c576876b1ea54e3e542817d15be2bcc576873527172b9c7c6cd0b1c192c7e0be870b10322a1456f8b1f00223f3c54c830d1f1a4e3c31a938b0c7206dc0b28f5b240249641e1818d24b94e2e40084e90a822d8c39682b527154e3e2af8fa1295a422298cd20120cd422666089711fe719a498c4fa187b20f5c72e84e91f421cb27c6c55f0b8a3e3431386231cba0a446e383d71d4e1cb27c6d22102264eba58fc011163d3cae2b28167062a42245ff83970c4e0a4400b4cc18cd60c4c6604b1f82fa206455d8a8515be081c5798ae70c8e1c2c24486cb075e0d447e78dc515320c3458f85651fe648ec335938f294225c49a481671e552c7e55d8af30c8e294450e89e1159215247c68647244e22ac7f691f110e60cbc2178307163d52b618a90889f1b10dc9e38b0b1f19529e3ba84690d5d529629d863aa943294450e89e1078a1f9c4d0899f134a37c45f9892b28763d2c02f8b2911fa520c28b949d87b20f5c72e5483961e14ec0e0863ea71f1cfc68593c69b8b2f1c58591ec903337140be870b271e206468894830c1a2cbca0f52fda4b24bf2a41c17d0d96371453f8359286b1e9c4be940197e6446e6588ae09fe719a4275911a9b8b05f4385938f1032157c6e2860d0e9600443ee8591232249742e9915106da3d643018f97003a02ec31c86351fe608f41a54dc582fa1c2c9c788191a221b2c6e2873328022a046a98ae8a80305f4a00870aa84734c453a4dc5a71e2064365801128462a045748057152a081c1ac87a712fa25ec5f98c35178a1f9c1e28fc1075e37141975423a71e20640be870b1a22500636594011aa22a1aa00c6470ae2122402b939f06aa3ac44be898312f626144c387750eee30bc6018b51178a24ac40f8bbb284650943f383c5186a30bc323870d079e2c3c41b884911fe23dca008a9b297634c48919499061a13fc18393f90e8a0e6402c82f51e9e26ac06f5401985e50b45e39400a687))) (q (q (ReplayFast.packedGroup 6 0xd7c3d3897d130a30bc4958e031a3e157c30685911e0f174c8984d1f80c64fec031817d15ea31ac3858a8906be1b2c3d38abf15c62bac323897d185e380c61a87c5144a27a452c9393040e34c427f842f061a3c1c3868fe71a3e0f149f14f0795ea2a241af8f069fcf524c9ba4fc1815a037a79fd2771e7d3cae6978f27a10e4d4c5924f0795ea2bc436587a712fa30bc5718d650eaa2614495898316a230d43238a2513d229649af8aaf0e0e2a2410393631c664eac758cb291fa938ce3b6938f0d5d36e6004830903aa51fa635c06318d534de59994b098d72bd43658c6a98db18240c78f0697ef0c4c1ca4bd385c21e325ddc09b12812dae1748390965f0c0c4384b2397a638324adc60d164e201e80487d713d6240c0c28229a6b64972106d15124b907ae1038359013636ca075c0eb12f905065998fba813730bc61a9091119d018e0be86cb02821c1c04d820d270e018c5738aab15da1dac403860d045221f44d089a71be2207c64c8ac90c4e03a454c895b03d64d6c3be8e11136a2c9a4adc55f0b2217248b38a6e81d318342af90c50efa00443ee859124ba0eec2e480e909bf379c63642298136201c306855f041a018c0a0870702fa1b2c67f86011dba4234525877d24ba060c1148bf7291908a63068cff24ba02f43ee855f0b2218040b283b925d60dfc8a884df09b6049c09989711cba08a41a548078d9605f40a08707041a018c5558adf157610d45768ae714a228744f0938710fa30044d0893f120a35945c08f8503a61ce46b3406382fa083404d81410d964bd43659477270e1f14383823f0d96201c2af860d218a1df400887dd24ba0e6497580cf09e61e944be897b130a261c6178bc51256207c591809700c62b943aa87e70fc60f343b893ec80c71e944c2892b012e261c40f897b178a260c5a8897d186a30bc5dd942506aa2f740178f4f060e1f9c3f18c79079e0f340318b0f21ee49ca403d3870f4a25f44bd8c2f178a2c8c4038a49142a2764572895b156d201e4bd8bc516462614495898316a225f4617887d177650945268ab9100e36ea591caa710fa2aa258fc97b178a51b24adcd651a461ce49ae48079a460abc403481995b621f456e4807a0ae4d72106c09b0f8a0504383817d0d961c343a58011041a2b9c56f8aab0c8e20645918a99100e256c4d0899f134a269c45a892b103e0c0c4398547165e2aec3ee8ef524ba0f2c8a4818d028601cc58f9167064625c453793a9062227ba597c93f086a2e0434082af143a2784181820110e6421c4ab90570e89256e591895a900f18344038aba96471d2c008840f1c661d2c20792ec90330504383820d155605f456f8ae701361b2c40c8abb16462a64403895b1342267c65588b51d522b242b2860302860f2c8a44807886a29444f0870d0f8a278c14f8fbd1342267c4d28905100e24ac2bd90570c7a05ec83e4b238e962fbc5b589e328222d1c3cd8d9712e1083604d814102fa1b2c1068b2329721d2c2078b2f00de01c42718d4d16de24b4334936c881f278c2f885f3081d2c8e38386cb164634dca6086cb1b7134de365870716461d2c0088d370abe1f743eb925d0f0606343d2897b178a2c7ca07807305721cac3ce87e7078a4f7a69bc7071d621b2c3d2897b178a34dca5e4eb18d962c8c6dcc7a512f62f143a580110fce0f146dc93751c67138c28a87830fad36e63ce872b07021f723efd2eb0fbd2c8e3a589e30be217cc3d2897d130625ec4c28c2f16a22f14495840f0fce26bca458645177650946dc440f87720a2ca14879d0729083604d81410e0e05f43658819041a2b6c5528ab50f4a25ec5e28ca71d522b0c2b28f271f7a2a4a106c6cb041a1e944bd8bc5297e1d2c591879b1b2e4bca106c6cb0e0e20643d2897b194e2f144be8647081e1f9c1e2820d1c66151c2b2944b119e527c21a8dbb06420092719c7a512f6329c5e287e7078a0834a278d378f4a25ec5e287e70fc61ddc63c89851256191c4c18b51284a25f46178bbb1f7a2a2c6918dbb055e34da106c64705a608345a38cc10a8e15940118d1912c9103e3d2897b178a103c5538ab7086a3a0c3f385472885103e3d28985125625ec5e2898316a225f46178647177650942078db993c60a7c3f187e718f21ddca4f8d37812e415c83892a8998b0e6c8a483f9038e05425b5c2fd0e962fbc1dc94b691530e6c1aa83f490331d2c008855f0c1a33fc30087dd05a64974271861d28ea0ee49de45f586062a3a207c9e30e9617d4106c74b17de50441dc82fd0516083440c867712e9026e0be809b081e2b7c9d78af2881f026c0a0870702fa1b2c97a86cb02fa103c9c38cc5149228544ec8aa715ca1e944be897b183a30bc5f98bc51dfe35cc4548b6a998b1b2c0be840f270e33143f187e718f21dac3bb8a4d1432277455487a512fa30745f98c3d11531d046c282ad0f91103e9e78eb08137026c207947889b30c3c69b440f81361b2c0a0870715562bcc573817d15be191c8bd8a51143a278420788a91342267c49f8cab1be22fcc6b984d91f8236e456491971a32464c3bb85551e9647b44178d2f101620dc0e8819512e220b431a8b469b73103c04d8db91e563d326dcc3c5028205f4207809b15e622a44cf8bf30d962b9c56f89a1127e13647e087071b7225c40b3910b1a9a2ffca0b84e30a8a0bec7194fc1a4b2) (ReplayFast.packedGroup 6 0x18ac31287ed29621e944be897b130a30745f98c35194e24ac04b855b1fe6503c12a88811c250956043825500e6039492e42558f0a44cc14282549103005c89d8a3b262a259401b892d117a0d545c291931a3247b483182010aaa2c922adc62b0c5249642f88fbb2715003673b8783044a157c008800d05a6180ca078f9a801b1b2c73b8f6b00c61c2c11f87fb0f060894008925906464bec95387a5130e207c4c18b5112fa2fcc4bd855f0ae21c343f085e32716145c7b084e91ece116420e80470c12191424180a5277a493c2ce912f078a4ecc35786b305ba1dec4b489631102088c00681dd0ab621c297dc06325ef0f843fb4f6b80c61fec73b83bf044a00443838f6b0c5218aca5882171f423fcca3592f59a22157c043913300e64b360ae80e50b26064c2e981cca2670a1497f4fa18c5618a492c85f1140e3eec334946a9ed708946888e770abe00447b582d30c063e6ea3a93bd24b93dae03187f7044a496403187fb1cee0efc3838323042e4bfc14286cb273e25f45f9878327ca4bdc25683e3002d12b62af80111ec213a42568609017a165a73bc0630ff6089436589f70e0e4c1431586250fda52c43d2897d130625ec4c28c1d17e630d45a88ca71256025c7b58d7f1fe625944988037125a22f4011897308c634641aa83af006247b432391930d66155419381d31ced3dae92c85f305164eba4fbc2250abe018c365939f06aa4eac4be925925f630d46bf8ff30c5652c4496892312e60ebc4fb440f8fde18a42a2438980de01c489c4225844a1c1c031840f07123f4c5968d5d93c618445f7c2fd0feb15143c6438980c6103c5af8389044a1c1c36587a512fa25ec5f98ca716421fd4956440f8712089438380630d961fec3d2897d12f62fcc65392ad081e1fdc3128b210feb32c43efcae91d522af2207c063081e0f8ca58440f80c61fb436583890ff6103c3d2897d17e60f847b5440f8f4a25f45f98d8b1aba4f9497b9137226615b427185f90e5601cc3ce818f1f410e26112870700c60e243fd87df0fea103c59647df8ff61b2c1ee83df29621e944bd8ca726b90e26112870700c61b2c1c487a512f6329c3f883dd07be52c49ae43898d961e944be87df17de3e6c97a815f275e0a443fb86290c560e227cdccc11ede321c14887f70c5218ac00d80171f352fbe1ee83df0fda52c45f792cd105a3e6a966cf6f1f3615b418a8ec30f413e6e70f89729d871e6c0b38ec30ced1f7e145872b0e5a13a49c983dd07be0e2670f8e12844b018c365939f12fa2fcc61a8389044a278c59642258d964e7c4be8bf30fbe3fcc03182251fa61fbc3f8862b29624bf2112c6cb00c61c2c3ef8f9b273e25f45f98c3507120044a3780731fe612243c2822525ee52c431592a787c61fda112c56d02ba2c6430386030c5618943f68017254e1c9c11252a785960bb410e8355273e25f45f98b21175e26144958097186a32c45108ae915c22a6c54394391dda4e3c1818cbc9f371f7c365939f12fa2fcc61a838900c635747cd92cd030e063c95387f09abb19ac395872903e63572966c6cb00c61f7c9cf897d17e630d41c48ff325ee3e6c0c3818f254e493c3fb862b0be2005c7c0872d05ce1e749a452a79fe64e7c4be8bf325ee15b4899872b0f3a3e8606681b307c250627cdc6cb273e25f45f98c3507121f7c7f9936d00e61e7427191370e5a293c9a447df8d964e7c4be8bf3186a0e24385801100c63e6c3fd949313c61f7a7cdc6cb273e25f45f98c350712018c7cd92f502be38fc03192a7259a35fc315862906aa3e843f68399275e0a4400d911d125a27de01889f6a75f1cac3ce8396a54f52c41ef8e309f43018c96686290c561fb464382911962384a7cdc0631ede38fc03193af00de138c7d0936d0e5a1e6c3ce92a71f354ebe03192cd0fda17c49fc879d1f014b3698280628713018c19193ab275e1fec7e987ef0fe218ac1c485f116590e261c4801b002e44ec96689fb12594ebe03193ab0646085c1df93af1fa61fbc3f8862b287a4e2e00d938aa75f018c6c593ab077e0c8c10b92ff050a3dac314862b1c26006ca324f6b85a61fdc97b940d1ed54eae031828b0e561cb41ed93939d4e1fda9c5c01725ed4d761ef8b5f0fde3f4ca188017262a28ec4ba8ea912c94d4e3f88fd3260d44e689c807293cf15ac4f34b2196422b2a97ed2f707c2005a97bd25712e54bd6008807309c6503ca0a87830fe14bce1ef93cb00364b3e00b8974a55b4e2c55652a9820a010a89cc4e3227120165ca8804a54f1fb49678608a503039c6fb40b7816e2c9293bc0d50ae52326464926ca40b1e5c82f50f78c8e43da885c7570c2620943ed50f796fe15cc340509186b6297a844c61125d61f62816cffb20593f9e0b380889c07174c2c84df78abe37da68fc7570fb931ae1e5839b06064bda413c9af25f9201e14981f682fb297c6028a7081d330bc5c0820926b9018e0318d1f0e0e2abc635817d15ea2bac36588270abe18349538399100e1df43c180110f4a25ec653835517ba1e5c1818d19153a2b34975940f01d1201e3068806904f018c68f8707155e08fc0be8ae315d6191c57a8a2513d229643658abf086a36ec3d2897d130626146178ba71256348c8389057055e34bc41788270402421c01280d501b64ab268fc06302fa2bd4635870b15122b8c57586470d96)) (q (ReplayFast.packedGroup 6 0x52c400883bf042e3e847f992f481d32b243c2877d0d961c1c555846318b20874176828524b23fcc074409580c61fdc0068af315da1df40318adf03d6156c4a080110f062b9c04a925927ca0c8c4b881db0e1612b41f183e11cb9076e56486470d961c1c55584631b36316416e81da84fb177c2cb40959fe6503c04a41db95320c0c1e28aed143a278492c93e5196222e414f832312e2264c0ed80a510e609f42a98b788ab7018c0068a991e420f1412ac8c1202e41dc53741eb9532101457940e98f061df4008940f077e095204acf9b19fd0246524809514690036031880516be00349c386cb209624c43d2897d130625ec4c28bcb186a2d44653892b012e03a42448707012207ac56d8a7f156a2b0c9b1854921562e542d084670ab5262e00c801b1259156e55a9071142227549df90ef0c7a18ec0cc84fb176907ae9c380910c5618a41aa87a5130a24ac04b897b194e260c5a8897d185e07ac5d7855b142a2adc51d87551aca1524165938f0b41156e1aa8baf0f4a2614495809712f6329c4be8bcb185e156c6b285491b7a2e5431e863b02f614ec47c87551651156ea2f8a790c7a18ec3aa9123038e13ec9cc41eb958a2ac44e68a0914f635948389363131638cc758409186aa1e944c2892b012e25ec653898316a2300c4be8c35179630bc9c38add15ca28644ee8ab915062b1c2ad820720e215243e29499224602445ca8fdb060e10bc8fb8fd481d31b2c0318805209624c431480e9001a1c2c0f58d5d25b9420696e89e30ec60ee4598504b80c624c43158629100a256c0748deb1df2384a7b0d3c3273d262e39c898a9e7f3b145524d7d8be64202402c063126218943fd800d0d9635f43d2897d12f626146178ca71256025c0f584890ab63cfc4f28ae915c22af456594390a921d544024f3f8f4a25f45f98d49295d07ae3d281eb12f935f603189310fda189431586290ff603a400693870d9615c46be897d12f626146178bf3194e24ac7b084890e0e3cfc2448571223618946a489e514aa2b2c54394bb0eaa34c49ca87371e2210e446b907100bd3cfe617938715ba2b945778a4d13ba2a0c56393a1178e354c788873f1e7d3d86031870b0abe0c3450f8d4724020e441cb8e7b24b20f0c173860700de4b6c00f84ee9263018c98280e883d74e1ca0081eb0ab7387c57741eb97e630bc6a489e51442295455e8aad20961ce49af40e980c6156c7b0800d01d21224383911d0c4a1b2c3d2897d186a256c9c3835503d61e944c2892b012e25ec653898316a225f46179387152627044fe8a95152e2a3c54693ad126229d48388d65172a1ce49b18eb083d70c0c0f58ab5258e2b0a0f5c35503d5476e1f08b4a83d70c0c0f592c7227107ae1818ab103d629ea89cc9fb14f103a6031855b1ec2256c36587a512f6329c00693870e162d7c88e86291e2635748998c3301d23b1656d8ab51d522b0a619ca9f1542272e2a48b2e81d31e944bd8ca722662614495809712fa30d45e580e9138a280454f8aa11d8a272c69c40e98f4a25ec65389851256025c4be8c2f01d2464c619803b11122cb439989eb1b0a1a0469181730866512c3aa82010aaa2c72074c7a5130a24ac04b897d15622734504905701d144ce54a8a8f15164eb468c4d5d93c61d8c6ae511d80c6156c3f74fbb87c63686a26801b1b413d863658f6115c22a6c3d2897d186a3eec38393d69f7700349c38f610d96018c2ad8b5f15961e944be8987103e260c5a88aef15362ba452a8a2113ca2ab42318c990d661db43b78f6b986a0c0c1aa839b1876233c94c91da9ec3003436587a5110325f45f9826e8ab7018c2ad8625001a1fec9c38d7d12fa26145f9892b1ec22bbc5658a9b15c2295451089e5186a30bc365830313f634e43aa88cf150e08042a9855520e21c1c40588810e6e20ba7b0c00d04dd156e03187fb0efa00443c2800d270e1b2c6be897d185e2fcc61a855b13ee09bc4f28a2114aa2b8454d8aef157a27ec6b280e9150e1c1c5564e7795362fbe1cd835506062f724fbccff24ba4ef44b4c1af0fed156e45a8c3517e630bc1df86cb04de27945108a5515c22a6c577839b13f634e41818755150e07e438392ad26be2af492c82c904da47741ba400d80c600343be855b1df21d2c39986cb0f4a25f45f987ef0c5218ac58a8e1292c70f7466080868ab70034599817300c61df45af874b0e661b2c3d2897d17e63f4c3f7862b11021c1c49884650ab524c65498a950c8e508a440c7a512fa25ec4c28c2f186a329c4958097161a27945108ae915c22a6c55690fd1596191c6c2927306aa0c0c96185530aaa08042198b1c8ab73bbc7094225802e44eca31911c8047157c30193bd0b31003611280630d9600345af895b0ab627dc38388811fe61fbc3158d7f29621e944b28915126200dc49688bd004625cc4be897b130a0d541d780310c8e30bc61a8ca712560c9c8e192c31ae6464c100907122222c72440d2590c16103c17e878c8ab7018c112800d0ab6258c7f9862b296218a41c48b5f00222204383946b2962085c1df8ff30abe021c4b492cd227125a61df943d0fe12206365870b0a8a1e943c6897d12f6261460e82fb17e630d4653892b1c26025c44049638c5652c431483890c1a49647d0870717dd156e03187ef001b089400880630d961fec3c18e77077e3dac385800d0c52) (q (ReplayFast.packedGroup 6 0x80434751ab85a6159430087a1149619ac2e1931b008544fe54d8abd22572bdc88eca7122375124864406380c629c27d0c0850112021c6d04c69886a2aba4c5c01713150e9e1d38ae9001a1bdc3828a95225650ca1d3c00d16da1c149fd83a7001a2a6c5b6870500ad0e9e0068b6d0e0a1bdc1d3941f0e0a1bdc38186cb00ae27045188a7513fa2a2c74a8351075e3e842af85d51fde1df40088597019e31a288bca7b06a20c0c6f7500f83ca01121d3c3a7001a2db43828703201e427602b9092995f118c6575093951e2a34840cb3b1515412e8d58a7aa01f003437b8b6d0e0a1c0c3658f3d0b9e015c4e08a3113fa2a2c74a8fa1a58a297a7cdd1e313253cf62b28f3d0b790e9e00686f70e0a1c0c4ea8a11154a29145498f9b1d8a243c6558bf31252268477f83a69f3729fc549800d27b6266440f913f21aa29a2752c87d285536b67528c989a171cd46858dac9e9b0c0c1cd8dee9e7b16ec5258d5c9e572b343b58ac69d7b2aa43b58aae9d634de45714e3395721dac55f4deb8abe183476e4d7f8eca18443eb4d5d8c0247143044c8581ba49da5d8d00f15912e1e3b382110d41272e5408a830c9e29e44e58a7a966b2a346b68a5e94272fec3ee86a1135f0b0c1de4869839229b2272c08d003e13940b48608907f34e489d468f87ea0fdc1668197170d17f63278b2e8bdf030c75e86090a0a180a25dc60f24b21d4c84e82b70e55091627489ae835306a40d9813e834b01bc289949680c72af46938aca801b003425d800d0df2018c1228629166a00340d28ae700c6091488b822315e61fb43c2877d0df22aac3128ac908c63afc54c86fb0d96178c5d88aed0c9e17bc10e86b31282251c4a48b511be222d444c892b1a32464c82b87970aaa0e7c5288a1d13c24fac77f873d1a5e219c59282791b7220fa2f7c2ed14261e7432f8661269109160318b57034a018c12281a500c617f40d2800d0efa103c57685170bde018c5798a9915761bec5428a51143a27843fb83c5180a266440f898d1166264c455890525560c0c877835120be30ec153827704f243622f7c0630bde17fe3fd895a8bdf069403185ef0bfb4bdc3fb83e31cb917be0318fd300c6003488b808f011a17bc2af87f7100a183c92c85fd0f424f4c4348f3c8bfb1984347829d077e4bfa2f7c65d0e9217f20d2c00d034a12ee37d9117176212ec71f80628977018c25d877d0bde17fa25dc75b09752ed61ef8085175f15b4a5644bb8ff612ea207c65d1ecd069600686f900c60694314840f166b1d6c3fd8b2d166a2cc2207c063034a003437c86fb222e1b2c5d743898cba1d241c4840f29112ebe312862b0c522ec46a88bae976319743a48c84975f27945108a5515d22a6c5778a87155a384c565864f0596118c1af87af12fa260c4bd898716a2465440f86b30eda3daa0d2c06316ae069259ac9e30c221fd615f87f4834b018c59a87f6830306940c0944c966b018c59a87ee972b14143044b798e92025259ac00d0df6445c03186cb0efa2cd43d2897d1306261c61a8b51103e02546f589e5144229545748a9b15de2af4543864f26c60f8c1f08e130a2e0d7c69c90931876428c0fd90bc966b018c3be83c5001a1be437d91170d96157c04a88050c1e182c6f589e5144229545748a9b15de2a1c556864f06be1ebc4be8983130e2d4440f936307c60f846d08517202e29c483b8acb08c63dac359480599fe49740d793bc812b19749e2872b10561a82006c063012a420400641db93c61d8c86f400d801a018c04a88051d7e2cd4165862515e62b7c576873515ce1b2c1d78b152772264c49f8cab1be247fc0ed8a84966b2cd43be8ef8966b0a441ee8dc727261cb2498cebf07ba3d346bf8827862a35f2402c063260a0252256c4e9095a2cd458c455b89d2209a04ac063012a2d2c00680630ab6025234cc2e924be17c4804455b8ff603a2256cb331ecd091607487f6812b003454c8af3073e2b9c56f8647143a278403186cb012a2aec3e58993131a265c49f8905195624ac9e3824516be12b2122c6cb15e62aec3238a99073e1f2c4c9893f278e265c4958cab120a263450e89e1048a3c84256cac9103615246de8435085e21c45ca80ab0612355c47c94a4848b1df43658af31576191c54c839f0f96264c49f93c71332207c4cb892b183a37c45288a1d13c20f143f6825515561c1c5428bc707c60f8472e8517095a50149b18de31d62071c12244ada96213a49bb91371b16180212ac6470f96264c49f93c7131a22cc4828435170233bc2ba857b0e821e5c2a6837706ea05dc0ea8f2a812b0034031809504471fc4074c3e307c23f4c72e4095812a1b2c0068af315be2a641cf8d6b132624fc6f88cab115652cc39a8ae700c603a479087f71d7e0b2c0f581db959228744f086cb047e1c1c55584630852346462c85551bae3562074c0950d9600345798adf15320e7c6b58993127e26344598df111562fcca598ae700c61fb407481db03d727ec54241db95920f143658af30e6a2a641cf87071556118c70e843318b21dbc3b68dd703b61a6467f41db95322bcc1cf9259053e08fc1e28a9914a228744f0822317620514a0340e980c61fb41e282551531025603180950fde1fc4006806307c23afa04ac063001a2bb45738adf0efa07ac4a080950c5618943f68ebf296203a4385877d0c56) (ReplayFast.packedGroup 6 0x289452c9043277e2b8a5aecfc5157d24364f08a1d15ce2aec5648af50a920c0c1cd83cb1f7a26844cf89a5195621cc45a892b21561944329940720e244a4880900681d325e412f80e9152a2a6454b8cdb12f62f1443e8b57153903a64bc915b01d20d543d4897b178a3ef412f83a7121a2d5c566490d86064b1c9ff8645270e1fec48640e984be2b9c5648aed0a920c0c32788cf133e03a4a228af481d3097c3fd80e916b9456e4bc825f1576336c4bd8bc516ae2afc1e5915a9927155466d897d186a34e44c3881f185e0e6c1818355171a4b0c1008d6f108e22749f380de92f3097c96d8c9304be4b6c4bc811723f5324e12f8c932741103e3a4840e99271c341d3830307364eac1aa87a9222a25f457489e5144229545658c2f179630d42a48d390652417c0fc80d5277e324c57053bf8d9a3f6c961907d21ed4eae18183a715ce2b2457985491962345c4c9842517621914323889515bd4e8655d938d9a562af296dca991a562a6a8fdd2db23f54dce90b8cb0a5b70c0c96d8355222a2ba456593fd15dd4b6e1818ae715922bcc5768549280632c28fdcabb157a2adc4e48a3915622ae41aa8cdb248a0e7c181897d0e761cf45f98c3512de0ea41948555202525e64bc914125b525e655d8abd139228e45028ab114c62ae49d883551a5a49141cf89bb03920c0c4be89870e761cf41e38bf3186a233c40f83a923f6154c1fe8b29220625e28a0c30322814b6e5378d2b14e1450667e839b1b6a2bca88ed49f2192298286ed16714c13b8632e875128090bc61e58e7505e24522094c45902513b7629584c4996f172c2de938d0b750d0696d8ae284bf0d041d387ff04be1154804425f86821ffc1d387b90f22097c2b284551db91e463ff8ec70eb624343eb865f13c60b0c15f8edf26e61e4212fc3410ffe0e9c800825f08ab184c4f189eb0fb2107e15f878884bf1ffc3eb8edd0fb627ac3b0856b030a1eec3dc84550c0a107c2ed8cb70a56149412f84c099ff2cbc453490d9afe1d6c65f45fd90ce05421a0c3411dc233fc1d3940f0bfa1ff448645fd874e33fc1a0940f1dc20d3c2fe87b90b9e1fbc7fc8e6d1536447455e4e6d9ff24e8468a8a8d14c62ae41cf85ef8796072446443419dc217f42b28cff074e172c2de85bb08e211b46ae83410cba0cd43d043418bde263c27783411cd9243686e93be83d315942de865d0e921e8434e80c503d2243286ecee10bfa43541b390419ff201ec68a8a8c9ff3437455f4ee18bfa33fc1d387bf0b9e3cdc8208ff9281e437468a911d153534569d090dd1962264c4cc8905103e3b843b58d151e5a297a86ecaf727562a72820c5fd19fe0e9c3df85cf1e6e2af45468ab714c60e7c0e483531ff22afca0783cb11922ae27fcc3a7254539b6283869a9adf15546b745fd8bfa2af45658a2113ca2a6c67f866f06062db47fc8af68bfb17f455b9483131a39b45628549152a33fc1d387fd0f762cbc1a7864521b917f69fc90411d4a33fc1d385fc9d4b32c44c98cab226517f697e8cb1131a2f142fe86450cba3a948218b2e8bfb32c44c68bc50bfa2b3418183cb1d4a22e43a491408bfb32c44c68bc5132624142a4881b084a1a6c3a48ea50bfa2bc2a07c65d0e9250169f4869aa0834fe41d38e2f0ffa4102a01c64f242d4fe667f93f928032a3454792330146297a9fccb6d19fe0e9c02b92ff0bae1da24d6c993131a2f147529043135a2bc297fd3ed27f24bfc32e87490f261a6c2128d16a7f332c497f898d0c9e2f14a158af0a7db2afc53193e38796459c81e87e6a1bb004c68b81f921b9345e68b8cb0a7bf1e840f4869ca3170dac8c553d788b214cc25e53c7958a2a045358aa70a9200561ab8014a78737c48f18c59256707e495953a1952a2adc9d08a6a99ff2db467f53bf95362af457b9449277643241b58a70a6bb15247fdcfbd1ff6267a67fccff1cd935d62e7876899ff33fc1d3935d1aea1efa9d7c6d11bc54d7667f85cf271d095636782549f7f4bf44e08a31151e2a7454d93ad15263efc65887e30fce264c3bb83cf120a32ac8f890ef1b26168267fccff25fa0e9c9d787bf06ce015c9ae53af99fe0e9c72c4cffa5fa33fc9d7935da6ba2a3a9d7d2fd213a191c97f53ab94e64e861818cfca5ff0c0c6fa935e99ff175c67f85d706064bfa6bacd7527422a6c6588993120a3cb486a8a5ea7430d9c02b4d75951a2f441b58d74a5fb4bf4546538fa71e2a3454d939994be4e56658939398be3cb29c7cd7522560c0c67e90f914e54d7e565923314e137d6658899310e615246fa52ffa5fa4bfc9af90f915c14d7e97e90f915962cec5564d75957a2afc5318cb11aea459a9aed23314bd4bfe5719043155e191c21a92f4a5fb2af4849d0f9157d39b654a8ae921f22baa67fd093152531ae289850b0f212f4602b8a8c8f631b5c53f43a7801a0e9c635855f17a218343d8859519fe16440c180110eae5212635c3a7001a39b400686f718d54bee08891f8a5b72abc5448d8f14e542765498ae3156a29a46f7c3cb219131ae0068705001a0e9c84e8a95156e2bac56d8a8106061c0c553943307360d444558def0c8a395c3a58c6aa13b003484e8703001a435436592db283d4bd68d68574a5b7191c02b8a8d14ea2a2c74a8a5f086a363c3cb899aa13b0034381909d283d4b366818a76a38b2ae48558ac68d1f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b7c3228a9915762b2403285e3121a3afc68b87511e0a278c9e64d179a2e2bca6dbc365266d088e0f08abb15922a642f1890d0a922d7457987fb04451a6634c8b4a96a73aa455649ad9a1e29ca12acd0f14d1078603285e304aa1e4c3ca89ad142a2adc4ec8ac5152a36dc1cd8b5315d6522c7de8f831342267c65588b5215616841bb83750816440489481e1200d36de4d68ac5156e2ba44ec87931962264c8ba8d17120a32ac2d0851b1b6d26b63278647135a2a4c54b86f72802503a67fc82b0e5526b667f864f0c8e1e543c989ad0f221ffc77b941e935b36fc02b87051ff63a94823940f135a42d66588aeea08f2b8487c8ae29ff7427497f912a9b7f2a345588abf00ae4fb41e58ea5195e2a7a68bc7931962345c8ba8993005a24146558dbf0b4133fe67f862b0c522d4c32786470f2a3fec7e59046a1031e3c286c50d0f11411e3fe8017003600644b590b512592d4e3fe86450f224e1c804874b16a53fee7e58cfd9ec633f47094cff8c5618a4323864527622ad46bc8cff283509560328255158a2adc2a48a95208e3fec57550478c5618a451d8fcb87c2506a4dace1113693cbe6938a729af3005c00d8d789d4b175c02887091f6a18e40da81ab1e5d259600b801b0032259270bceef1ec535e600c897493971c246bc425580ca09544e58a8f15362a343ff87911526385c52f8fcb2101385e5469233151d34fe32e8cff8e924f124e5c0651d4a09544e580570e0a33fc69f87ff200134fe565935d15ed33fe825912a98631ffc77b49cb80ca3a9412a87fd13961bdc3c887bb06d2385a4e5c06504aa3a941818cff1f7e34fc61889cb15862a841cd9116939709541818ea50c5234fc181839b1396284479f8aa513aa291453f8f83121e244c48b84630dae0d445e58c35174e2d4440f8327197a36ac3598c3b1a5e4a5c121919f106d272e3fe89cb0c22184c4f1854513d62cc415f878c9397337c3eb900913961ccc49992cd086a2d9a69fcacb155a15249694cff8ffa385c3fe83030736411c67f85db1c5e1c1460b8d3f1e7e29a44878c351a1d34fe97e8d3f114e329c754504794ca2d2c1e2904699ff0c0c3fe8c1709120e6c2a490931a7e29fc5348cff22fd34fe2a492fd114e22bc6538bd71256168404b846913963f6c69f49cb8fae40243998d0313954bf61cd83031a1e4b3e4fd8a5ca1271ff477b4e17860629c41cd8e17208d41be177906e9d4b095455e8ea520951e463ff86f70f221ee2825c7ff1dee015a752cea50dee1e447174ea58ffe27245588a3906062ad47528fbf153e118c3678c3114f227ec9068351115a229c61a873316a2465446087d71662316461d85f113c60ae4825925f1571412e61988db0aaa1db46c14c318ffe30c27dfc7030bae38ba752c7ff14c6072477b8a7913f6439c4574df5a1de43da12ac7c504aa21e475294011f7d21e6314862b0ffa3bbc89d425584aa424c9fe90f91599095643c86290c564b3c3fe87f11bea42d46fa83c5073e2d742a48a3d196227345048ac3132609544558aa113f63cec8254df5860637d2967c7fd259e1fc285ad0b507114b3e777935326764b3a43cc3030f8a21e44d68b2127fa1f1497e48798ffa21e437b830327f240046fa53fd8a922d729fcc6f720024fd67158a629867154c23388da90f31ff4181826f132626344cc893f115637c4439881f10f215245638ac30e6a37d44fd8cef13963cec55048798ffa0e7c55889c9140a2ae455a89fb0aa615544e588791e7630cc23186cf1b3631646f182dd03a6356243cc7fd14c6385c7b8420b9a5e20bc592887901aa0ca4196835104154f9e1e49148a7cb03742bb50e38a96438a252c55f094905be00e816ea5f7007497d53d58c4e4fd288fc3e1223d4cae0db932a9b371b3c6cd53cd8e962cb205cc30701714cc61889330a5a32d7c33187f1189a1fbc3178a2f05d21cc49e28507137e434c36440338da200ca7b5c03d1ed5013e1a9804ea1c700a4871501f8ee2407a252c4a50b21411e1a990469b7f00fc6df4f0d9f523c3245cc303117105be968816e995b11a465652fb86224bea615c6df18554c4e73d9312a657022c9954dd58c5a375225dc65d097512b631484aca77f1b44a1d53ab8b1e52129b1c1b728194b6e18993cc9ef711c47bd52cb8c9e4d8a8e7c625239d4a4e3769292891b0c0c246528986aa4a2205cc54f01714a063079280828301b40a04f878ca63e1a8d4c79b235138d63cd8e34a4ef0c0ca3d51fba7ca0b4a8adc1b7286145662b192caa1b7199c6d44fe98aba3fa2802c65b200927be2b189eea177157c8ac4c2586b23092729c23b1ca533963358ce4970f19845c350a38c1a52d2651c52f27a9306e04790ba9757196c65140c78b6a031a48dc41312350186163806096bb0c0c9b949798792070460d40f98ea2436a074c1c10c7902de06a85491fb64b0c100927700be34bc47a80b680cb097c1d3897901d22d5c3a58b5d138228c454a8a99151a2a3c9d68a9d19b60d544be897b130a30bc5e58c35178a329c49590ab0b4241c42348d3500ca0c1418387e7079e364a032c9fd1462270438687c501f22a4c32e806481f34efc961800901f242f25aec25f12f203a45ab874b074e178c4868b5d0e1a1f14181839b06aa1ea44be897b185e2f2c61a8bc51a722eac19490a303f2035486d8fbd15d6) (ReplayFast.packedGroup 6 0x2a7455f8303068123b62d888ed06920d2c3ce830f06220f941748c0d010d3c5e1b38f169d4718247518602a66f0d9c3e04d698c46189c2d885811ad116ce2e585b3168610746b4822b01112dd65ba81f10699381e26184171c0d4bfe311862700324f52727c30d07ae393a28ac7dd0a2a4baa979c2130d45310e3208c4310f903c60b38565211204441eb80cd0722063407852cd862a044493fc3d707b216041a4522d858e0f0a667c10b199d442e2e790d520a20f5c9ea5089861a4354085836920a2188c22b91f8976b442c5da500780c63c76186923b06ce36243358ca9144e059c08883d917fe39964df83489953010c022834896e3110c34d4b07a35a349249bd22d10f9202676388948ff3296c34347698a9232a2224c96300324f2c3b441358eba1122031c7a300ca018c09a8dcd0ffa3f4c7639314826b018c5588ac510122b348038acb1962264c4828f2d14ca04d479586f721861d247ae8b070146113a09acd131595018e40487a300ca2dc403189370ff22ba41d787cb1326241473286f71c5e37343fe87bb1fa604bc09a8a3b0c560f7c78e49378a922bac49b879115d232c44c68bc518221f9c16f918a926f2bac3c88d1315d1018e3d1806500c64c14314862b1b9a22562c08e7b061a24da031cb711012018c3c8889524fe296451285492252264c4cb8905195624ac40d8f2d21de43ac074842514e6430c8448af108c61dbc73185a6a4ff1dd43bb918b8a9232c49198993132e2414655892b21de466c85580e9012e398a44ac7a300ca2024031879115ee4f3c32e8749081e371c394872b112a384a895c42723ed301e900829680c72024895806313261e8c0328cb10ff2301a895c063200e26844c987e3225332c457b50078f22202243bc36710ed115622a90c49d4b0c341a24a29904634bc026820304a10656212849c80c728a40ca8b7110123a94803880900c62dc2803c3af120a401c3e5898d178a1f8c54486d72113028c5574ea594522dc440487a300ca3a94031c54922561e4448280629d4b241440d9007084a462c86183af1be232ac2a487cb131a2f143f18aaf15e2118c32785a71d4a1ad2514c19516e220243d180650ff2424c5148c079b9a1ff47e98e130c562db2514c9050a923cb440d8425180e1b2c71787fd1fa61eec51486450f361e7432f866110e644a40184c079b9a1ff47e98ec71ec506565b881950a922024603908922571e44655912aa113241440d84252112430e37b8222a11337c405190c2980f2dc42a48905181206548448809200e1e44655890514aa01fc5388c07150e1bdc07b80f50b423c4421284691b06088c9db4195901206548dbc6f70ffa4002894c1671bd928a634f869b20ba267459b93cb0626057c1cb41958f4601944049089120a2dc460487f910be06545388dcd0ffa35b47e980f31c260f6c0b28e3a832b37c44828f2d103643bc5148a5d084a1bdc6e687fd219e088c7e98a6d1ec6193c965819526f54226849880916e244a4844517f8c8a331a894c79119561524894912b814643f2894c6ff1be2241440d84252316088c861ccb1131a2f143f18aaf1c3a2bc2844cb71212620243d180650f22241480386ff1956241403f8c0701e610941118d69043a4eda803cf2d1a2629ca763c62b07be1fca5b8c8090f4601945b88ab69aff2e6458a47f98ff23b1c6bf92ea96e32dc48038e330cba1d242078dc70e521cac6bc8895912a15b4663500796e22afc3c88d1315793a9610e80f31ad12dc66e687fd1fa62dc46bc862b0fe507160e2863c9cc3081c49f8905218536fe6b691b7215535a61868d68999b379c1204bb5a1121f5a4b1c963062a059c93f476982ca38c4045862b19722ed2384c5d70e121da265cc4eb0409258e14889630cd23036275873096e30f7497948098f46019440481db8ffe076c8624809a00e20244e68a3d141239845584809999a36fc7528b710a9220246589233132629a44828cab10363cfc2d084250e0615042eb84590979202628b85491962264c4c6890523e22f144044b71999a36fc75287a300ca2adc55a8cb909d20c345b88d89011235340b38f6f19620e44606898c9d4b33343d180651d4a18e431a81b1036a06dc71d5117862a3d6c9008e47019938ee18683471c760d32823c347069a0d9c11e4ea59d4a401e5708abd15d22b2c9af8b3b06d233f45564ea59d4a401c4e68a3d141239865628ac31962191c4c9893f120a3cb4532836919fa2a8421a86cf19de35cc34287411cc1401e7528ccd1b7e15248038e51196229a44c98997120a32ac495881b1e7e168431d84250e06175c9eb50078a9232c44c9898d120a47c45e28c111013206c87787e7086a0f344044ffb8fce0f146604ea5999a36fc3d18065156e2ad465c830d1b1238f43f383c5175e33044ba4d898cd236226dfcae3157e32c44c98905270a3cb421a8a73155e345e1b48cfd8bae4602666c7a300ca37343fe8fd316da18ac9fb8017147635e400c9315125a00c459d8cfd1f7e259265cce331ea62ae2486ccb91ad520262a48cb11326265c4828cab12563f6c40d8c092336025c4048fd4912b13ac14980848ca72f2c5f98ccd1035088e32e889483c3194c32886470f260e7c3e58993132e2414655892b103630246de8ea9233642ac31d80a724963f8a032c1e115ce088c3278aed0c8e)) (q (ReplayFast.packedGroup 6 0x417410a8071089d13963048601030e13926afc1db1abe18ac1ef87f69abf076c03186eb0ffa37347e992b098eb08ec5d9c6650d8120b6010801908fe2eca33bc0870ce711bc7bc463588f21afa0edc0630cee19cc33286670cc6076c0b281b71e5d076e0ed80630dd619cc33186670cca1e7433b86350c461e44416801707ae41e2416c6670cca25d46af89728c6b18e431a8c750a5e14a40b3882d0d8e301c6c5823305fe49ec88bc0610f15381e11d86c692db3db47b7896c8257196c3cd84750b96381c2df87bf0256014a797c08b010a0c546034e3999ea0062639ce390fc519ce33b80630dd64a946398cf50ce60062639c0630cee1bac95281db221631cc62b8ee726da057c88b90b124764ac2639c0630cee4cac37592a5216249bc84480171e5e31ca937c6eb254a007c93752a58a5e1afa937c639265a1afa88bc1b7222e422427590311ede2ff288bc1b5036e445a603cc07072d48ee148873118e613ac02351ab85c61b02797c2e70d813c9655f8f2f15993b9e145874f0e5519de03186eb03b63b9c3cd86670cc63c940b38b47172a18246c5808f09b619da5cac167172a2d1a773c0630dd63e6c7734f6d80de3db2773c0630dd6442c7738ebd0d7e182423c8fe69dcf3b9c03186eb07b242c233bc621052e064433b4e4b850e0e525cacb951c95458e2578264a21715ac2b69088a16326fc36050418e3641843f24ee783b62ebc03186eb1e4a3b9c36086bf08f208e40444f258cca0116333804525493b9e03186eb1dce0c4c7924ee783b62ebc03186eb211215ac8208ee708320814304815f0d82188417185130a161e2a844c045008e1b12820c6010d7e10640234ee79dce018a803c52b21b5256600d801912b13e6e11c86c09f1f2afc5578a8914e600545714f258d8208dc0f6926f25613c761b38f729d872ad48b48ac29d7b14ac35f4e6d9d7a2a9a732c3671c9d3986189931f071e0e5c15f947c9cb748b41c74de78c9e1c7266fc65f0cc2021a639c31518e51ec666f8aa50f622b6a6e3c2ff056a0afc1c74d8f858a08625a9cabd16a62ba26bfcd150d36141c0394d158d3e0b1434d4cd598da05945d78e31010931b6045808d1971018e03180830c4a2db25e8c0db06592ed64b28d7929363d8c6c7898a96eb38cc55b4b6b93ba28645268b2a936727545088a451655256602380430b8523b62e58f248d1f452434783748f23042c1b48e6520a116ce1f294948a470bec117826889bf520c57444b595d22b843238d7e84bf1c146ba40838106018c26f825f0f2216cc9dd852304de4dec25a8ff88b671c142d9479184be137c04180630ffe30c46138fff27f64274a36805713422a345458e6114e9097e031808304be189c311879111da4eec4ac937b17a2015c9cc49598106018c7bb8959271d23b631386230e0a0d9c47687be8f231ffc3a590090fb2278c2f882b902821cbc1f285811cf64e2226fc0630106097c31386f70f22137c2d993bb0a46028c820452381064eec0318f770a4625662e7935e8b6735d489f85239a2a39b41a98a6289bf1bdc2b2865d281e430c3a482410b9610fc29144b5932626344828bc51cd221f455c8f2d14d9115633089b281e32dac1ca408380c6020c2e587030f7e076c22a8565061a48ec97284b501e2381c26f847108da011c22b81f5071e2dd47b785b90c02396c2778501215103c618685cb0aca197c3308c2d01e232da25ac30d00c6172c2b28d691b1232dc9e880f181e24bfa041c1db08aa018c0418af7157e422453993932251020e5da84b503b61154031830d2476020c55b8ab914c629e454f8abd06ba072436b83af11920f144ac85b302ce04440788e3a92b32af41d78a051472272455a87cb040e3e6a2d9c65f0cc225d2041c4550106018c3229395196229ac5308a5d14da264c885876b0dae37c432f86610d5e256422c91a881070c340318a87155a4f3c6368a7106a2012432f86611b8e25cc42d8167022203c45e280831c7512d622a8063096a16cc5da8c6d1bce2adc4e48a39140a2ad45318a9f28be33549624de780c60c346c485651ad2379c9ca89598c4e188c1868f6301e225626f3c063061a362491d85651ad246ac7b78ec31abf4e544ac4c6d957a29c46af8ae1150e2ab43cb8014976b018c22a90888b671ffc5da445580c611542e5935c88ab1c1422a85b318da401c9ee4d7f8d9e2e026b4c31322c511563ff84548b67018c91d870506ce1efc78e8c6d1bce16cc2b28d690b8603cc6188f8f1afe2adc5358ae91e5a034c6b64d7f80c648ec38283670f7e3c746368de70b6615946b485c301e630c47c78d7f1342267c42f8bf3272242c49d38ab4a16332c46b68a709ad30d9c7278d689aff018c91d870506ce1efc78e8c6d1bce16cc6188f8f0aca170c07990b1156a2ae45318a9f157a1b3c39a84bf03920d4c1d78d7f10ba048424994b2a16342c49ca910b94c229b48fa8a68a1634f3c5388ae1155a2bbc3f28d6d0d9e0f1443090b11d493e3e1b3830d199e442a636c0630f2231b26e3ca710392075a25ac5650cba430c3a493591b8e12d430486071f1e33aa966cb370d3531b62b2830d06ce48ec727865f0cc232a40b38111144e03341ec92cd105a188c636511da23a2a2a9bdc5cb0aca042c1b48cb326be12c42df535f82160da497dd2fb27694d761b38f24981b) (ReplayFast.packedGroup 6 0x378c68c86b303a615546ac44ad8c5618a42af86951fba4d6c6a684ad088a11545d744ad82be04940f1800d0bfe1894315862907b60c3450f88950f6212b42a2868b00e512b621284411eda12b4473468b85f242043c587ed245a1a2a34ac62503c6157c92e85910bbe049c0998c0a8ab70bf413582c50f1512b61898019051a4f2c1c741e9874a2ba20b4c3e11b6d0496092862502d21fdc2ad91fb095a1a543718b790b1207a2256c12502d2198c2af84ad0c4a1fdc2ad91fb28a227dc3078b33278a0f8c9894785a02e2a6a34ac7f70cc6157c58c8603100a06bc34a90b08ab7198c31292b70ab62d349894169824a18942af81690cb61b8c7908cf11ec242c20b4c1251e420f8c092862502d23c843c2860b0abe31d41f0931298eb1894047847d26363a123c2c169024a3c84312855f0c024234402438995c234c4543416382c63a8a0b4c1250c4a4c12092c1690cc604942af83890fee47ec256847f0d860f8c4df438982d2198c314862b040a09f463a909484fb198c13e84eb08fe1b0c4df82e70fe21df4395427d8cc61cc47c082e90fe105a62af8169071209f432d8eb90f4109f61c481690abe09f48938f7928a109f63c2860d03c6049413e8f9fa8ae2c6c66e427d8abe05a41c48f611b1a09f27b0c08d1f3d36363fb83e104664ac429586c684fb05a43fb812503c6157c6ae86091b1a06bc9de80c907e20d9413e478582d204942af8601211a27da1c4c6e307111a5634a8010871305a4092855f0bfe1fdc37787ef0f0a1df400888050c1e496430592f707c63684742801d077e4e420b4c1690dc60e220b4c62b0c5205a49588c7508fe381a0b4c5ff03c618a4315882d024a1b2c0b49259053e40e475f93531ec140e6165915b0f4a278450e8a5115562bb456f8af30c9209bc4c98997127e24ac6b9863d0c7603a40e39038a2b725f44c28bf312564ab4137809713ca288431e863b01d2071c29c9038963730d45f9826f094b4f6457041698dde17fc314862b105a04940f181691d7e4d4c1128e1282d305a42528b1b00211296314862b105a05a404381e3024a456c25241698c5218ac41681251dde1994315855f0f0a1fb48ab801f08321aec30382ed02d201b414d44e584621b0427286c6871318a4315882d0cb60e242229094a2b7466492e4a1b97e622d458a8827a2922a6a092ca1b02490816314862b145d049698281250dc61b2c0f1855f0c5218ac416820524b218342f8915b104e3afc7b0c0171316384c7b0896a904f0f744138086a2b719948ad93530fe20a0c17c877d05da004435d8422840b18ac314882d024a1bbc37181e325ba081423f92a31d7e005c2c0898b2936384c4b594210e6a34c2951d2dd010e0c540b38d4d01e2445e7b684eea2070c4c42150bb9ade418a844ceff22053f9e8cc8590840b157c3328cc6824b157c0928fbb211a0814314862b1c724fcc35f92b11ef23fc4043816721753eee32d844508aa3eec3d04205a56e514484686350409049609293048c6b199431a4fbb862a4222092c1e30abe18a43158fbb25621fb41c9925d0b22177c186823b024939fe2a2878a99732bb456f873515e52e5636c86db14ed0e4e92c860b0be60a0c17c8545222e0e4a1c4c65b1a2a1a7c84a821526a608c49a641e39f5e078a19fc9fb14f5078e1c4855f03c618945bd8e7908fa11ec5ca8cb9167e0cfc3fb4cb99aba13bc751806f1cfd2e561c486251cf211ec23e85c70abe4df465c8b95185932e61c48a1b8abe2cfc3318d6912c60c547f38a1b26a632e284ac6292129428e11886c69fa7071c1fb4fbb9df24ac27cfc7f7035e3a8c30487b388323de2272c66508fd0cce3fe901083c70e242af939303c6198c59f8241198e286c2758fcb1f3d078e2af838927264a8c1b4836703c6196c372824126ba42220f1d2a30712157c0f1908d1f760ccc314862b27e61394037860b217652aca2687b51ddd13962288ff122ae4d4a199d08d224e514433284e526761e843f983330f661b127ddd08d0abe0e249c98cc70cca3fc4a28860b0c5218ac6a68baf810e22520f1c36907122ebc85187b51fa63bbc0f1862b24dd078e7778fd30abe078c3f9807100da3eea851c55f0712165c99c831101762db4314862b002e3b1e1f0945a975f0da41ed830d175e1ed47e98ec71dde22525d7c55f2146164499c8d7d175d4a8e9c792a2a7270c3c9c05391853a4fba742ce851d154e3e3758388a08b19249064e859d0a401c82243898ffa0e229bdc35114b9078e2af81e2a6a718a4315801aa24f1044a2851039ade34ba7f3c55f0c5213a42ad86090cd23f9a7a4c0170036010270bc1cb0312062c2ca4e119a5e356e1008d6e96bf197486b48c78c123844745487981c6165a33ec67d0c81202684688c70e590e2677b8e3f10121fc41e28b6d0c563ebc7e9895b07121ec41f08fef26a621e499d8e171c26259400b949b13160d4c89388bd006e245410391e31185231e8468a470e6120267e98b5f1fde256c7e58ef71012231c3f9862b1ec638ac70948c7878a0f8c99d93071476005c7b18e13262a44eca4d835d12d622f401b8915224e07241cf864f118623044638303115621cc5f9892b08ca48247a485531ab6440a9b6d43315294d7e5238010a6bb111482e87b726712e8637e8ba0a4df1bac958523ba54a3af43044dcd96e6))) (q (q (ReplayFast.packedGroup 6 0x384c28b877b12ce03a403e44859a7207e4a5d82fb04ca098c1b280548753046c982420d8abe0834301429d8ca230ca08dc1e3030218a4092800d02363afc49885ff15e6164c312862b001a2b9c24c8aab1592118c54c848507520a7224ccaab0dae1b3c5428adf05f619743a48cf70f150ea62128a9915ce2aac00683a9093226546584499968a2e9c24c85330f164c0c17089f30c87197439543a98e661d249f58adf168a191c340429d86062aac564846314a228744f089e70d2a2b7c32386cf11b6190c399829d27d62d146b9429d8e662ccc9f58173168a1a0c1048e1083d3258c44a411b875210940c08629024a17fc31284850c560a744b881e913e2046a524ccdb12fa2fcc9c549f193e2336c4be8bf3255927c63698d50823729545108aad1596384c54d86d308c63c0c1658cdb06aa0e6c18191c3130625e40538ba70932127429b811b1cc507a62f189d9142a29245538ac515d22a540f48a3b0d16336c399897d12f6261460e8eff296230d445a8ca71256021c69c919320ae02941578d2f10ce36e459249719fe627c4399868b0a3a1e944be8b0d185e49cc570468b97ea2ba214ec62b0c5218944b1935305390ea60c08629024a078c00685930bfe1894242862b13ce0a741d445938c1e496430585f116661514224c72d056a1e2a1d4c48513ce00342c984490a3a1e941d48aad12ca2c343998643a962190a1d4c00d0b26112428e87a513062e9c0488985125625ec653897d186a2fcc24289e70abe39dc58687332962190c89d8017262a262c41f83a920ae22f401b8d1923da3842321c0870abe3f9c92e44498abe2fbc54a429d92c6112400b896514764c547098031122a22f401b86d308c6336c1aa83af12fa260c4bd8c1d186a2d4465383271a321e4c3e786b3055e074c85d4181853a078c4b88b5515e62aac0c081250d163cf454c85c9073e29bc6ac9259053e072454c839f14a228744f08cb106060d4c4cb899924e224ac40f80d70c86405c61d85370a723f426acc1e3024a3cf42e48a6f0abe180c0a18f21078a3316a03914f1ee10a760f189710d162a640928b55001a2b245768af315ce193c5558a51143a27840c0855f0bc60efc1818d7f0c1e496465893731ab20a7c4c9898d132e26642a98555028624fc6f888b31256207c30480e91b6e2b7c59b8211198a1b5c54282fd04261a8c164898f011e0a72662c4630c9e3264359876f0eda360c3fb807d10620f14452886d05ee33126dbc6cf1bc6366c100876f0eda2c426bfc1e312e21a2c5aa8af3024a2b245768ae70c9e2aac0c0855f0c06050c6acca990606294450e89e119624dcc4c689970aa61554459892b24ee03a413b82791aae43345874b5583021fec6f5497192e218345aa8181024a1a2c79e85c9192734ac605cda314e12ebe299878a96ab25c4306868b024a239e6958ae913ca29545658aad15de2a6c32786d319b6118c4be8983130e2d4440f8e1d0d661dbc47349718d16157c0c085ff0c06050c3fb83c506aa1ea44be8bf3116a32c441347cd904e430466d42118cc2084434e468b83024c1228ec6cd0da62a921c9c2f91cfd060631481810c16151492c860f0bfe078c09286250c56003428e8e5d15562b245768af315ce0be41c984630c9e42043c58a99073e1fb43998b3705761f3456f82ed13261b3c57e451d824a078c00686290302182c2a29259053e183c2ff851d05960be41c990810f161fb459b82bb05da456c3d2822f2591147631586290c4a4d4c51d9315002e259400c8e130da6118c4b588bd006e24543d2897b130a30748ca892b20c61db43b780e9106d0e4e31483dd072506062ff862b0c52189409281e30abe00340c08e5d059612b434a935b088a11342a28baf166e05748b08970895b2b243458aaa830304940f1800d095a17fc312855f0a3a164c9d5935b088a11342ca85df022e18ac314862516aa28ec98a801712ca006473d913b1e92384c0c08f0308c61b4c4b58037122a04dc1cf87a5069e25ec4bc8ca7232a34643b6876f0aaa398a5aac6290a8a18945d7873305962d545facb0d19b52ebe3c582f900e6057466f93df010d2d5657489e514aa2b2c5568aef1536118c369864f19b625f44c1897b130e2d448ca881f11ce1aca2c9c55f24ba1644a3385df01ce038c6bf865f0cc22fbc48f451d895a17fc0f186250c5618a4092851d05964d4c51d8017003244ec709898b1b0225ac1cf8bf48a3b157c2c9842526b6050c28e4a1f9b0227de5aa92728a3b4e1c4fb8baf0052287c5728a4d158e2aa454b8add1b021b34231835512fa260c4bd89871dda2e9c8ca881f1ed6147424c4a1f943e2b6c5618aa51526118c369835519b649144be897b116a465438992768b274e1c2b889f7175e00a406785930bbe045c6058ae514322b1c5548a9715ba118c649830311b5302e0148a1f15b629145618aa515260ebc781835519b6029c9228979183a03ec39e885120c52ebe6058a1f15ca2a5c3668bae98172b6c5528a930da62ebe181835524c9287e39a8b0d1b021e9436c8aa693ef4e1c57489e514aa2b2c5568aef15c22a6c36984631b020d544be897b130e3bb48ca881f11cf1db47b546958abe49742c885df01ce038c59b92030d351a2e5738adf0d9e32e42318aed0c9e2bcc50e89e1075e2c549dc8993085224fc6558df123fe) (ReplayFast.packedGroup 6 0x32431581e9087a085c688855f166601cca588fb11e0a021c2ca879d0176098a10bd159250234dc043420d9a221e0417c94b100e6021c94081cd046d07a6315862903c6008c49180c90bfe058c0f4860f24b2281c25d85f1166652840a0872d1d7e16047098f4910560ad4132822483d3058c0f1862b0c52157c1068eef02c6078c31586290abe07a4106cebf17de44ea0f4c7ed0bfe058c1df862b0046032468881e9041a2ccc03994b1050a3c14164865d253a085a11bc15d2269083606481630abe1664a3380e509d6308a0f4c55f0f020be4a588ff300e6021c072859882c718ac31481e90191049696487a68193271c01181630896078c2ff80c9024a33fc3fb412582c608342c4860f138e4eac0118447087a112c06481e3124617fc2af87f72462072c1f08dc91b42129c25b805127a614c409285f9257a3a141a189ee841b058c4e385ff0046112c0f180c90abe180c0a1820d0fee0f1411b8b1b097b331466d42378f9a2bca106c02302c6271c9d58df682c7271c11b80c903c6008c491855f041a183c92c860b097a2cdc1088d150d46197c15e8fa102c615043c5416382c6368225ec0c90fee271c25e81e30bfe33fe1e28cc519b6335e54c8ccd95e646245374cc592fa261c5f9881f02fa09bc3c2487984664af225ec20d0c16496430789c70192078c01189230abe12f459b82111a2a21e432f8fa0897b008c2e9820d0c16183c4e382370192078c49185ff0abe12f49538da0897b150426384bd00a211cc0924c33835e25a64b4860896370ebc6628a6e938f03249824281852e295a11bc0c925ed049658d8124841b0324106412599720a02064c1e30046248c09286290c56005c11b80c924b20be4011844b07c2333411d86c705da128c15d878a92471bb4006428195322b7c5738d0315090326314862b024a005c011823726b6030c06481e322b2098a11bc1e30046049414086f90c5218ac00b85ff046e183c92c8b3705f21e2c29989c71246336a11bc0230df2007c00e855f046e49740729467166e13bc35180710a864c0c10a49c7a2ea2bca229c23b16050a06314862b024a005c140925905f2007400f802303c6157c43c8ccd06220f8413186ed261208ec5d693a906da0bb42cb897722c5098e1f0826285030494314862b002e497405d80bf1d8e333211bc01f0bfe059c6a6831507ba445c1c841258c5618a42ff802303c60494212844b046e3afc7098cd713161b2c36692b1147508de0118125087a021c11b925905f20a041f08452846f0494011843d010e189411b8f7d046b0f8411a830f069908de0928023087a021c7ee85d3295618a42ff83dd051a08d473041258c5618a42ff802303c6049475f93531c2600644b580471e9208dc4c586f9098613042e985331ec624c66968923a09a261211bc0191e92011c32487351a62248c38384c30ba6271c7b141258c52008c2af81250df2337c86b869f026a34542e9925924ba45447ac860709de008410a862924b2157c92e91510c0e13bc010823705360f8494e4237a2a23142092c55f004604942f8823703c6003431292590bfe24c46198a9915be2bcc65c8ae71a062a145168c5b9c5629ba619c23705f22c6c1f08a2d045e4a747be897705020aec4eb8265010e1e2c3ce84ab084528b61b280510a4508de0c08236926324c4092426393ae4e0a04cc099145908de2428b03046e021a092c6290bfe008c0f1855f0b220494131925d0ba601b40678f590306181c277802108421064628829b22ae30cc54c8af3197229bc1a9848c98670f8494e8b1ba5924e7c58d897c940f19ac5034c23a2ca021a4fbc9f70f492d565708c5d15d121e62e9887893e702342748e8a841b083401149f18e02308a4ebc3e1267925c6373865b1a2925a629584191d4508362af8e03041924c61ed939a917319246ad8b2e900b13ec31d4695965e2a6a24ccaef0c922b82242c46f08450ea632287a084c701bc2238124830319943338086824b157c2c889d724b9046e37a826280470604092811b07520e9c34a80228727126434e402383c612140c0811b16ae2bcc1d48a99024a0e9c2af8adf004602343bd860f24b2182c6588b330a8a264c3c588ab05fa07aa011c1e3090a060408d8b5715e60ea454c8125074e008c30792590c162ccc1c984e90e5a09b492783c511710e4e1c98e5c8047060408d83a90045164e5568acb18b62b82242c3a9024a078c006818102361a542428f2123f62014240859303662efa402c55f163213a43079259239e2ccc29384488b27060408d8f21024a157c2c983b48ef70b4c300860309c605645999474890b060409281e3001a0ea424286958cba1d242078cf70d3a1cac24cc78b10560bec4ce4485890a126428e8d508047157c16994510045164e2af91fb05ca5144402860f0c162ccc73f4499890a04945538adb0db23542242c1e30302046c5ab83a9024a00345748aad15961b4c23187a513062d44242808b093219743a48cff0d39126608d8b57024a2ba455686d315c2316424c821d0302046c2af860920ce13ac3a783232662021224cc11b12d112160f1818102362d5c0928ae9155a1b4c3d289851256260c5a8897d186a0ea454d800d090a2b8432e8749081e33dc34e872b1c264c0c4ce448596ae2ab423186d31442295438687e11b36316410e82dd090a)) (q (ReplayFast.packedGroup 6 0x2a6c05b8ae0897f13a401189f3163218246c5815d166644da05bcd8112f6329c4be8c35179630bc4c286470d9a15241aa8303073634e49f280b6848b13a43318f75048a3e0452786c0896f032411b832309521fdc98383e314910f9e1f387a8895b1fdc33183e3145d12a61628237019212a41ed924f19aa2252254c2c5046e03241ed830d249e3d5c9ba889513c6138c0b2860487430a2c396439d964a202c697886b04e60e840a88378858b032419187f7078a008c1628ac915762bcc11b839d124e03a4576854914a228744f08cb11326263448288b327ca43bc2298a9907c64aac72e827704f209cc28b90d8873b387c57942c59a56336c19184a9058a2b2c229854909590b162298323046e03241628acb16420e744c98c1d0fee1ea41f1834f06be4ac425b8a7a858b34ac16244b78c6a4f4c3fb83e318a60fc43cd8d8d1ab90e7636587a512fa2fcc371826e858b12a41918453046e032425b87f7078a0f8c70983550f5225f445a82c50cb6085c11c93772476050c41342c5846e03243fb83e31c260d541e28aef09322b8454d8a2113ca29542a487a9258e25f44c1897b130e0c245e58bf3103e3f6c40d9249086a10bc9568f27058a34bc1ce8a86896f152436587a512fa2fcc37686e3255a376457044a98646008c9c6445381924c12224c46922d10c8e0648b5685d708cc9a642e9807e00ec9308a08858b08cc9994025886a009213ecaab086a2b7a11bc0c925ed085e32d9022840b277c10980728193008c314862b019208149378062840b0324314862b040a28ec75f801926a6005c48a88bd006e189498a80231af2225489d83031f06336c1aa839b12fa25ec4c2898712f236d45e58c35194e24ac40f8329215645a406a84691cc603ec1e38853054e085a102c0c91d7e18ac31488952276189498a80231af208141aa83030c8a4b1a064c0c9046e09f4a0d42bb8076398a13ec02300c6198c31586290c4a0bac17490b10d861cc43788eac846f008c312827d046e03244b18065058a008c312827d0192258c0328cdb0046189416580c912c609f40328237001a12a425d84490a9225f44bd8985130e0aec1918bf3194e24ac40f803f08b211a485584530daa30148a084b688a703cc11a809708a60b2c1aa91411876398a224ccdb1b4628c44fe897d12f6261415d8bcb194e24ac2348dbd215603a422444bb9a562ba2254c0230c4a03244b18065156e12a436986cd0daa2a7c55a8a790e9228b49818a630a6624c2254c0230192258c5468cd1157908de11b80c888a715243d2897b194e02948888087004a10944f34449a222398a13ec625019218ac314866308a608ec13e86c0846f1fec34c40c98c52008c064806328361ff437582eb05ca2fa4363908102c712a43c740c98c4a008c0b1800d046e0324032844923b62c846d1899314ca30743d4835f145a29ea25bca87145a29c2224c02323b6058c31280c900ca11242a48cdb095b25f44bd8bf309be42d43278cb10d290326312816300460b2c06484b715da2b9c55d8af30c9e2b9c5648a5113c232c44c9899719562ec449584ad22d112de0648625058a336c0118163019211242a4823709120b2c4be897b130a2f2c653892b22d242ac8cd8097103618ec31e88050a3614ec0cc8758895b0c1c18280e91b2511264e48a39140a2ae49d88ab7157a0ebc1aa8cdb0f9e25f44bd8987183a1cf439d8c35194e207c77f8813106634bc42688a5089221c42d08307060a119c59244498f2e15546b78327065207ec06f81c91b490c8e4be897b17e6329c9568d1909bd0bb628e82cf954e0a1636c8ada846f18940b18023046e01944738163001a18a43fd908105ca2d2a11bc1630c4a008c1ee823701920a145648ae715562bcc1d78f431d510a160648625050a0b161768cdc850b336c31482c5050a008c064862502c60f7411b800d12fa25ec65382ce850b0a1466f42ed9c3e2b2a167c6250a92194c87e42c5819218940b182cb095a008c06481630c4a336c4be897b17e6329c7898f3f097e2d4c96f40c987ba032496e423795762ac49d88ab7153e1b4c781846319b603cc4c18b510d660874431416382c61b8c11b42bb92fa25ec5f98ca722d22c82131cda314d1058e3148263124633d433b801f050a058c11d83e106224d220b1ccf505f608c40f182bb04ca12ac1f0929d02c61e2a15dc97704320bb416287ed0f110a1600f802307ba059c18a8b4b12da03c2131c6250c5618a441693e104c60a141f08b4b1f3d0a6e5458e950c9236ea142c3dd061a08ec66386652691098e37784e4846f196c7c542179652492c31d40b7816e470a0f4c649165d078e37a90a282c70aec14d40c993c617cc5b0402382c64a9c06481e30046248c0b181e9042e4c142ff92590c1e2ccc11b83231492397211bc54109d21122112c663146d085e2af80c9163207a40b1877b0bfe384c0f18e5d0c06050c66d897d116a085c89d91dd1921085e0b1930483d34bdc0b1c0c903d2058c0a0d2590be205020f4c02303d210f4225842503c617fc31586290c4a248c0648ebf2562005c7098019262a28ec4c58031059e22f401b891519b6191c4fb8ce912fa307439f874104024224467416382c63bba106c78105c21caa0b1c62b004603240f4843d042e07342ff8163077e08342af8225046e308a112c1e30046) (q (ReplayFast.packedGroup 6 0x28ec4b28ca7103e033c7028f71262a44bc7b148bd973e4c7400d8019002e11dc4ba87fb006216cc72e8355164e0e645e88023148622f401b92dd2012247c11b86490f5225f44c38c35116a233c839881f06520c9c1bb85591ee208048144477973e4c740118a430a9616cc72e8bd1047e006c00c8017006e225448f835500620e6c3d4897d130e30d4467881f107e0ca4153847701aa2efa5e8cb9f263a16cc72e801b0032005c5e88e1319b625f45f9889524ad2f9e6d18f6297a32e7c98e88950b660f145cf931d1cba39ec00d80190b02005c48f834b069a0d94018839b10864dba5dfc8031475218e1e58863123d2e7e2d98e5d19b625ec5e287e11cf61604a438ec10fcd1f9600c801b002e011c73d85510a964c544d8897488ef191400c801b002e011c2c086c30d8a08dc374864912590f263f2903d24f9068e0a581bd079203dc23b81a2906b0c0c2a8814d01ea03448f28835115d0a66181829897131bac62b45b3802e006400d8b89173e136c5b685b2976b154496945b3977e3d8c0e480170032006c5c48e7b0b020d4c98e85b306ce2ed44b98843069a2f361e28c8e973f171c5cf4bb580f6247c186834d078a1f9c81e932897132efc7b1801b0032005c4ba8b890ffe4e547094b898032006c00b8975179a16cc1b38bbf1ec6036c1a98bd1262a2e240318c270032006c00b89751486152ca4d804712ca2f544c586f71b9a18dc71a4b89a9363d8c00c801b002e25d406d80471cf616041628b89125a25945ea879717692f4600c801b002e25d45df92331ec52f365df8f6306a6006c00c801700461ff471f80311486247c69d839b12e624245e69314977f006c00c801706d216cc93787fd1f7e28ec3dd8fef1ffe259437b8975262a2cec49645b38036006400b8ca9061a16ca5cfc55d18592d863ad8b2c8eb3112c02380850112021c02086f90eb21d6c26186a30f36196c2e885d3147639747b18b9f16c216625cfcb390426526c36a90ae96c33d643ee4b538aa619544674b1b8e0a1efa58cc6631dcd288e8408a23058124565f485cf14c2235c0118aa3240e24144c98cb112122ab2286c91523561432524c5b90d7d235e557857114c244740ed862b154519d687187e28c43070c2ca460589a21db438d400b97e62f2c2a587cb0f8e15d4158817f09fe34bc02f88d712be2924005831f0c0a1884467400b801602ac33a4a499796152c2ba84270c0b2f2c2ba84ff21de18145924a37a09a2692517d1fd1a79288e2a2807105fd281e4b5802312c527de036861e93e721a431e49ef94d243a49ed49e7a11e16748b4881b05d22f9c272438d871a243a4e3c1c922a925fe3cd8f9b221525de3f38b9f22d124c68218023097f24c425f8ab092db2a4c54d8d6b152d25ae7c88af692c72b3c56b873515a52566556843515c124c625f8f14924737ec5324915a3561e3a473c08f05fd034e0698122918f480472383908e874bac3a18390905b0c4c72548278b8e15748eb8b7a902b02340da87cd990239e23c0c55d0b2e4ce405d801f16f652442df44a995c612a45f08af48ef71b643d244a98912103c55f8ae3120a1dec1038a890aea2afc821854b15b212a42e78a7301b642da3bdc90515c62afc244840f0ef622ac49f8b8119ce1b3c5448aeb0aea1e5c821854b15b2357c2548a9d0b9e29cc6fc8bd1069e0e946b08af68ef71e4c2ba475f82164ed23acc75b1cf91d0e18a91028d33165c3cd855d0ac63e94076469583f20cba33bc8ab120a2afc6878303153a076c9038ad88c6b338417a80d71651118622e8461162118ce567862b8a963942258c4b11eed18a661a88cf23d60cbc1838625964a0eb469746219daa19543a14605a3d60c143a18657119d17fe33185f98de6314a2f8cebd09dd169e0da84da89cb205446f854921561684731800b08d5136e31980230c7112fe2a58549158112f617983c721e112de1ad830701a20caa094c97d12f626145e58ca71256206c7a3863b084a04a2259c69b011e1e1c2598cf6895b152c56c44a986ce49d4031448d90be0472229c48d153110664bf887c881f2afc6348ae2864709f455d42458e9e288c3c442378036005c00c896a834b07e404f40c9884a1b2c351402381922db401140b7883211fa032c8990b4d008e03280c9064608dc22980b70aca008c046924f09d22ffc58c89f302ba362c31081a5226d08de207832308a6019479083c5046e2efc0858cd6846f01942298245081e2bb40118abb06462bcc238847d15562b9c8fa823715bd11de45a914888cb0594751440f80ca159406480b70646114c7908465046e2efc8d4940a874f1d7c3c5423781923c842b284bf081e0e9c0468237004611c429584770a4e3a2c30086091aba4f4c6c58ceb02ba2cdc3c586a305fe096c129834888cb114c0648065016e3c841918565097e0f142328bbf021612f2232cf210aca12fc207808d0a56231a207c08d0aca11f463a84db239d0b1632d86e30d7d02de0328565046e032495380b6848b032411b80650aca02dc7908565036606bc4b48bbe816f005c4ac40658192008c16284a9016e01943f78245058a12a40648023016e019411b84ac816f12a4162870d004603242f18323096e493c3f7840f048a12fc3cd8f670e661a2c1aa87a912fa2fcc59080b708ca4aec54940b7957a29544f28a2115d2) (ReplayFast.packedGroup 6 0x24247c7941f122a334c1818a8d002a297a086cca90ec627ac0c387ff0f7640043dc818f1672043264ec3031539282e654874b0ec601844f581870ffe1eec6689001069e1ee40c78b39141604320b1ceef16ae327400b81b70fe104362ed816319a9010e086804299ab48a47ce86c71ef21e6c022833b0199282e3b18b3913c632443a587330ffe24245054cd1861a0e441ca927b066e07d43604a0b8b96245484e83418682334c5058cd099a729d452e8def14f1245648a8a9e94171e4c3248a0b1571334636e82070d0624ec49e8bd7116200dc5488ee51519282e5058a8314ba19245834a0b840e282c5338a6d14c2192436e8ed686830d0455f44ad895a2afa662c76b0fd641846f34ca98ffe1f5c3ec81911952107c0394ca98ffe32a2648c7ff0dee1d6c64887d70fb2064415f80731953142c3c34c918eb61bdc3ff878889671e24259869c826b1be409a4c8f95061cd453f4c69888a1a82589c5111cc518960178f4f0c4a0cba00cc01914c528de51b8fbc93773134777895f9d0e005a4a2d1770bd118e63eb902b0fb112ce25982bd05fd156e32d8944895f0bfc3c544a792be1d1a1fdc4a326e10c5699584da83fb11640fe42658cba1d2481b41af8de635d208dc3150109030e29781b5002d02ee3778ae3123e08cc578864918d23f2408d834d01e61b043cd930d022204340618acd0d8e116405d8a9d060601942a88ad912d214bc31c40bb84661bbc6348fc902360d3448f8103069e0d9c1b286c1261a1b1c22c8af502222b3406180bb0cce1e6c0798c0724020bec82a821904ca12bc25385971262498a032c06510e9046e11986ef0d820f146348fc902060d9c57a836514e60d3c571891f15e21924119879b0cce046c95f81af002e0f5c54e839b137506bea1783d9035e06dc0678a9d1d460c0c1cd8ad90652229c59785510a962b3455f85c51625046e5718c691f92040c1b28a7306ce2bd4557834f0db21eac4c3881f00aa199c1e282330dde1b1c08d826505de0fea08dc6ef0432363c12d80711dfa1e2c23e8544820708cc3778f0b07e206cc360930d0cce1b1c088810302364c2c02a855b18eb0864133411b84661bbc36392bf002e0bec291811b0956363c3c54c698dde2ece1198bb2985b0d949974c278cce1b02611c6cf27852ffe61881c91c522bda5fbc65d1ad2325482e8315088a0212314c351040e1b443238c2f186a38343428f4f065613fc21787970c512fbe2368afe97d32efc6f0442d9aae10b45944be78f361caa283c79b0ace159439587310a0e13b25e8c7b50b792efe2b4856701092eb61eb9284973f4bac3ff86152189272e3ff89ca962f2c5c1f84b8fa4f60e42479c0e90c76053c28c88f28c6718cc5344b5b81b60724669857a968f30bc5e58df4949339445334a4387be0f7400b4a3b8c5e005a4f8c60f00c50396072808485a70b4c5a3808493df0a4c5fb498ba3661f1a328c65120d525d62b18561010a1e6c22589f092e73c7c57945bb8b7e29242dd49658cc6141c86986be8adb4cb43648087137d15ae2b6856b010902262e185bd08ea1782043c1b71d7502160428089010e005a496c59b0b3215742ef415982b2181a48fc2330dde21e245ec52d25aa4be47ba489588e63e7243cc6630d81218e3318c70825b04b402a484393de2b8241fc62d0c5e11d40f180169007152c74c47ed84020024017832702fe404a3f2cd5721c210042bc475987c20f8c43c80168d8b232c4c6467980a241d40858b5b035639222c0c7150bcd14463f182df0fcd0ed62a58eb484ab0d9c54141cd85ee0fca0c9c3e3002d011e4988871114e00de1cd8327006e4bf4a2f404194fa27ec567403784aa2ad2018c171039a064a00dc5110b21006621a8a60802f2e7c98e80231486006400d8017008e010451d85810d8622f401b949b0b6639745d68965058a508436f892d0f5625f461a83b512e61fec36f80312142081c193897507322c9a1dac5b31a563972020c01b002e00642c083b5078a39ec0208863263911de4028574876b16cc72e803729360d7c36a8041171e4c7211bc795060a0c1c4058d8310761ddc35840419cf6008c52185b31cba00dca4d86d50036006400b88bd0f5625f40208551262a152c4ba8047177d010600d8019002e010449686470062233a020c0190036005c02089750046290c2a58037293616cc72e86d51d0610941da89730f4a25f4018896f046e1d4432e82b30d4213b4038821485671d4432e82b28083010470983b5912a16cc72e8cdb12fa2fcc00d8019002e495a020c037293616cc72e86d506be1ebc4bd8ca70036006400b875912ca210c0118a430d4a39ec2c08895069a247c8fc80410fda381498a81c30769010601b949b0b66397436a835f0f5e25ec33c82370c9e0db43f28b2e806f006400d8017008e1604020898b0d8a28ec5e888bd173e4c7400d8019002e00c42d98e5d0f52261c40f897d186a0a9c45a8023148608fc01b84770aa2225448f883f0736452446783290152200a23bc5b31cba006400d801708ee25d40238e7b262a2efe4d88be68d8b1ba432d86c4917b16cc1aa8e5c808316cc72e80411a56384a020c0190036005c23b8975173e4c742d98e5d0cde2f440118a43008216043fd8b27073248f41aa8031117a2ce430a82bf04ca1ea436586ef0e0e4e744bd89872386))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c375870519221d8c3ff8e3e812301043758703008e1c146488762809b0104381809111ae045c020870302c602445518aaf0dd62a9c6488aa50c8e28d43828a77138a280402386cb0ffe1d8c1b78fff040e2a844cd8cad1f0610bc21b804d0a7618ec4948927120a32ac8778d9e809b0d4447c88fd165220a417a804d04a222145e58c3521de47da048c57102c632443ff80911ffe18cc3ff80911ffe011c0b180410dd61c14207824314fa0054533440f95020054535424380821c143ff80911ffe10d41218b5b14b9090e21a8207224624ec5eb8ee4812315c4023816300821c0c37587050d963244121809115c62a24575840f040e191c4cd4243959e2b0453e8ad1086a081c9179122812301043758571008e058c38187050d96324404889d51422291453f8adb15863b14231890f122632bc6568f830ed22f2c61a8ba7079a0f3c06a93551b5644ac5874091886a15d44808907194e2d145d382e9139e02444ad8b3b0486045c9e3495b9aaa2b12121c4350aea240446591cb194e2f1422f8fc722020674589410d9a32244c5a88ba7121e30bc23184350c8e256c62c849d1702090c086404782c6011c3ff84bf1ffe2cf40208703181a32445cf870516ce1e5c3c986cb06ae081c6188b81179237e2618c0410e0a058c0238b670ffe12fc7ff8b3d0dd630c43818c0d19222e7c48484ad0f2e1e4c3658c3994722724103835700921f140e4863d1252249449f885f11562f147068685024632f443e843301ae41f2618cad10a962ada606caa30a962a7a5cfcacf0a962ad25b3ca7d0a9629e259eca630a96299a023c0470b8e151c3ff8c9100821bac3818fef0f02020c3de8a41904e0cd459387a11dea3fc251ecac518022b1a023c7ff1fde020c3c9816300821c0c37587050d96324452089cd15862b0451e8a09154229ec5628a8f14ca0d44024820713f6072445688af168a300c614868526d2027c0918433043e0bd406b8046948315442a98555159e2a8c53e89d114ce29045488ad106a227ec02481c9115a22bc6018ba718522cf24f1c9e302412cf60909369233e278e07b8d82939f29dc53d8d191501256e32392d2922b2b8c54e8a8905322baa3d9cac3151e29ec14c8ac48ec72a945458a7705322a9a1a0cab5151a29e414c8ab682c7010437587ff12b6018a041c7ff173e2c9a023ce8f105d01164fd8c3922cd010664887ff19521d2c02290c50fb60e6461887bb0f720d3c02080830b96175c02387e1283e10a40b1807b151d058e3f08057275a2a3474a8a3113fa270452f8dbf01b603d407b832f114e22bc5e28ca710e230445eb851122d20c143f28b0e808f30c43ff80450f7632a43dc80830bae172c020834f218a1d8c3a58c91008e3bbc17f8162808f2b8c5788a9d0c92011a041c0410ffe1ee43dd8c31008a431404183690bb632444848c0c810701043ff87b9186232a402287db073243143a5873319221f8404183410b9e1ecc84e8cd30dba245455c90451519245621a8b67127a22c440f8f7125fa297a3d9d11d153d0d063ff87bb06d20d02214c64900f62a5a1a0c7ff0082176c3dc408380821ffc3dc8ca913d601143ed8185218a1d843a59001010504361818a7481071f842ed810d031e020c2b286070c0614b43d984ee821b0f2c04cca8d0c56297a020c7ff0f721eec1a78c31195227ac02287db073243140b9874b0e6632444ad85d10baa04340209453287e527c1e583cf146227f44e08a7514be0264461892913421f8c4d59057233a43420c7c3cb1521043661887ff008a1eec65487db0f7217441a789030ec61d2c3998c91021a0d04571410d821a063c1a08a88831f43140c78a9d06833bbc17f89151445063e10387db073231545e4818e821b19149c3864915e23bbc0868b56831f340c1038687241a10945578aa70b323bbc5ab879b021b4a94511404180821f9a04cc8ab040e31540c091fc80830d3c4d0899f134e22d440f89b901320104086818194ea1b74545410da1ba1b748b38a5c81332cf45494041910e0264455893f23fa3a541008209040e2d9c181837721ba01044fc843308523f92066ca8314ee4e8c53d4065819a0212022cca90ec61ffc08680450fe20b9477b82fe808b1ffc77b8341192232a43a5876313c6060459c84bf021a27ac0c781870ffe404494782ff05ca0b8c17091ab0d8e273c322879b0f3a19940228459019a37b407980650bea168448b886500ae2cd2032c065156229947b48b06830330c40868ca90ec60bfc047808b05ca0d0483c8181235504363ff87bb06ce1ffc0868909122a282c591c4db16d9282e1f187f0808f0c0c02349159eca2d5a086c10d068332a43a58c91270e1ffc3dc87bb069e1d8c59c89eb030e278c030873320020d042e589150c6612fc5918a0b14f629749198a7896472adc53592331589282e70686d1126624ec49e8b83194e232c438892b111a4efc18283071372248c04c85a10b4a364c035819d0bd2299a48aca8915c62bac5918f24868324542a38797095a18cc5058cd306822a9c6818a8a94170c341c88395198e07d493d49159f1e24541868391072a0f14136863314162adc6628ab89417235c6848e5114d518ce3198ab4922b507c02b8a9515163424546410d8ffe1ee43dd8ca913d6061c3b18b3919221d2c030900119a2282c3cb810d0b96) (ReplayFast.packedGroup 6 0x2f2c5978082877f2ae453690c9152d03063a98be680631e7c2d6834707c615a401183db06922efc11a934b260e159c807855d0f3601bc1df844f08e217042e680c100622d5c30c444f96e6113c350877d18990efe3cf85ad06922efc11a934b068e0f6c5ab83be8fff3cdc3af45ad977e15a43cf8023022616b41ed809303da48d40f745ad8b5a157408585470ffe424452f8a0f15191ffe08580c70fee15741e287ff06aa44545ab8a708fff1ffc18191448fff0d545ab8c0c8b5b16b42ae810b136e044c2b385690f3e29bc55d87ff187a2a623ffc02307b6285c3ff4c3d86a6036c0118ad507360c0c19488af17ae481a4dbc9b70ebd30e65738ab714d63404a1b8a949867023c04584db25ed2c160288b049863171c43b44159b9a105482e4c2d839229c2606cabd151a461c531424184824594042415d82ba02125e7c549196a1ea25e4c11b19292e762a48c1096cf15245b2ce810f51046e189811a8d2b1f7435183990d292cf63ce834903e247e2591c10b06d23ddc97d4b138216209a57dc5d50f7d29de90e832e904b17a42f3817708062c72258c55d02160da41868aff148212c465947db8fb60ee44128b390fad1f6e3ed86171df529061a3813f027a06a407381ca93ff0da44ff4a358dca4002513c6f1218e312c082c10526191e4663383268adb0da4085856d0f3e332c5df456d86d2173c83a8aff08fa289c0db856d0f3a1e42513ca27146915b62e78aff08fa41d40db8791061e0c442b64a39a1621b049528343262128d699685b91e11278e0db90b0938b1094891412b8256312a30ec55f24b216442ca935b088e18724d7c5d1230110c61b38b1a84ab171c7eb41db8046076c73680411d624f3c3829387035e1dac3ba877704aa3434536425588c608fc12a8f4b23da10c44d0893f195635cc2d480f716d510c64ee8a4d14321f9c61e893f195635cc2d481a116d509564c9898d195637c45e285a90d661f9c0798255043a10c24adc5c704be1e02379cae5155236b456341db835e076c1f2c9150ba2015437989c484331bcc1b38218846325ac58a41db8baa0dac93a41af80c626bc1b589ff135e0dac03186f30046076c0d789e318a60f944ad41af8de6023c11890ad0d8e19940d7847e93c70dac3798023046617e40838c2d162e3bcc61949af80c626bc2b289cf8de60d9c476939300aa08668f3821919f127161b3823323ce33e46138219857a08624d7c041135e008c0ed909d227e09bc4c68bc52856192439a89c5272a4fb454649c594c6297c53283031d3926be01181db1ff1256e3ce8f0a922b0d9c93a490984661b1a46bc18d135d22f632f8cc690f70f7c00b4767a5ce2ce43b390de906b1bdc717475f80322efc3cf83690ebe333c7bb475f8b9e15742b483690ebd0fce37f83f28bdf2bec65840198bde15745df85650ace151c3cd8018905332c406d8afa8033010400c8a631c562af200cc04100323944538453994e644a462f8d24884f4e5453340198a72074452490b30032481c877857527ca210465886f707e62dcc4fa8427131a265c3cc81f91016232c495801310d617a431e81c1029d00666928575003229a23b1ca71157a1d8c55647ff872e48441c745f98f3617e23ccc35326f51d8e543801515c118e69038bcf1a1d17be5df86390ffa17ba283ca711a4a2af2147cbbf051e141a31cc5690ace4a44317862d018e4fc2319d30708fa436a2f7cc4d260d058e0b18ab88a73235c54f43f38cc24d420b1ca6d240e2b4a048c22d1739020e5488a8d240e297a026c4d125b1011e33187f10fde06dc45e84da8083013402380410e061bac3828c9101222a7c04187628123058c3ff80911ffe013402380410e061bac3828c910682171c2ae87bd14821e02121cadd152629a4571839b0bdd068e02b8a7482c71ffc0488fff12120134023816300821bac38286cb1922020c4e48a39140a2ad45598a79156e2afc531864728be30e4024835d039245ec31e8929124e24fc42f8df1119a0c9409085e9033a08da048c04d008e058c02087030dd61c143658c910ffe02448628083156a2a7c5598a79156e2ac470282070c8e118c759890f185e41fc31c807116ca142c3c682ff05c23f2c3968e3281230134023816300821bac38286cb19221ffc04881a3152628c44e08a7515222a545468a8f0c8e3fbc52f804906ba3a54121891514162c9c59183990a2e0724702810d121e245c6178c3510ca0c9490489e28487012423189c113fa28c481a9015152e220c470874b013e41bc24f41a3809a011c02086eb0e0a32441a0804702c6010437587051922068c5678a7d05322b420d1c0910ffe3fbc02380410dd61c143658c910f66068c4ec8adb142a2a0453594330092081c1ab88ad11620e6c1818c030f3220d49b4809f0c9a0b64179887a8347324402087050dd6011c04887b30ffe3fbc365846320962c9c1cc8a0b1646145c3f883c51a32243c4898917113230d44668ba7103e090c3198a7f00920d5c0d181c922be127c1f9853905e60bd44d946338c8e103e181887484874b3c534410d88c63abc68c404d809a1ffc71f8243009a24242b8804700821bac3828c91081e04343d9440f82c601043758c910ffe19149c390090e963fdc394410d8d96103c23188db021a0c0c549440f95b62a0454a83511e99090e02680470082)) (q (ReplayFast.packedGroup 6 0x32e20d9c233257e056c3768f0b07e206cc00b82e50a46078c255878a84ab147414242438c4e188c00b403784aa1f145cf8963191e0c0c1d28a350f22081c3e58993115632a435a87c5146a0c0c1b7936d00ce090c01b87fd0f8642146384ca984aa323c18183a50f8a28d43c882070dd6019c633ce2b14612e7e12a802300ad291656d873515c909563e2825521f225aa12ac7c50046258c1d2830304aa2914638425584be09541a98a30948b1f1401189630f96264c2a888730c8a069c9c342558e0a097c5188d3b04aa317a3e1c3030aa24e1c9b947bd8ffa015a35ac73300ae02ae37587fd1dde2db43f8878707c614a4937406780ce0ebc35a406786d202ac3fe922500cd1ad63e2896b1d6231ca055cadb270e2b7439d873d148a28443e285cf0baa175c6388c5f00c631542a4846312c63cfc6338769121e244c0558bcb119a2d4440d85e70ad21c440ee86b480cf1ff403386cb0f861ec2033cca918be1f140318963173e2b6c9c38add0f7a173c2eb8f3f18e2315448792a1119a019a3dec7fd0f7932a67508adb270e17543e2912115f633f43fe86cb0e0a31544b58eb11b5a2b0c02b8c9189620262503c057013123f656e873b0e7a29144ea87c51dfe017c47e863b0a76146c61b8f47140d2c5e4c08110828311ec23e814096030d9458b4105960216fc08286be96031e6c5808bbe962f042c58b83f108f603ba5f0c771214e2b745f0892896d71ea44bd8985183a2f144958eff20ae429c3d4897b178a144495a89b393662b743a08b6a93671cf439a89b298e32b1c39a8ac298cf12fc97a8875086a226479f4c5f95721cd455a4c5595521cd45524a35946a0d445434a3586a2323a518ca6d0e6a29a2411c6ed0a821e1a3d6c7ad035a00723d6d48f035a007a2bdc21704dd128631d863d09fa1eb2056c0ad2005012e21a86d90f2633a469182070412080484388231a5e13f42bd84a101b6012a4f3c4591e8d011e96880468133319c52f89e701321bac72c49e793ce175c63849e780822a6c04c86eb18aa2a343528a31151631c408b85cf151e4eb46488a930cb628d462f87fd132626344cb8d21153a2414655892b0fce30441e689e6992331545468435103624144c98c5e98e3297c633c041153631549ca8a8c98ab010462a8a5f1c562a6a120c6630481317e0208c0c98ab026461ec3691d4103060d980c0978f079410a41418222044c71c4099828230f40518bc700c6026454845678b9e159a61eca8b178e2a340318a9100822a6c0a086f7152a32c42f7899301b632ac52f8e0506d232cc5474c2381e616aa5e3c0411536308c2ea8bc69847010454d81410dee1efc1b48bc79c56297a58ec85f244d205e08888268a3321f44d08cab1be216a465d8c208283050484981410a321ff47f7814100462a4428c8faf151629d454a8a5f06ba072402483b7151e15742e3863d1252217c090812301e6033c4138596876f205c70242f98da2191c6178d73064a30bc61a8bc7076e479458e414182822a3c0208a9b152a2a7428c8a930c8e270451889fd05f217542e88a5f1516015436784631b5a45ec3bb8b7b195637c42d085a92326316405980f71b0629d4382836718452dee4c991ed13424ae483142f996f62a540208a9b15261b446e28c3d05f22a42625ccaf1d26043261eca950a322a740208a9b0abe2a4c6e286d1047e270451889fd1d2a0ebc6a983510e7e1a344558fed1c2a0cba346c99313423d2c63c92b50a222caa0a0c041152a14640a08a910b8e1a345bdc43114e91a3654d8a930da2371417cc23f15362a4c51889fd1d2a0ebc6588d5306a21e444c9898d0e7e1e5c183830511563fb44658569065d050628c85c708622a4c0208a9b153a050454b868d1ea5050628c85c7028219a427594ab13e231c20a0c5190aba459454a8a9314ea1b442e380411536113c0888b7b0c464bfc2408d531a221ccc0a0870321da3b6425180e50f160be40394c398e061eea28cc04115262a6c0318a910a3232c2606ccb11535060632d8a930cc62a5c39a8a750302354a5d6c2010ffe47aa47dc93b17ae206a469c23302b60d3221dc43b11a614ea28cca8d0a96264c4c68997120a232c495928d0aea10d421b85e90bce02a40bb80e90c76053c28c88fa964716e4364400b9796002c9464a1781e63f1a507c3590db64264342937f20fa0ac47cc49b786ca173433c4825860e035419547ff8f261e5c04d475385b21a0c3408201085918e6332866727511866021815500c9181624585748b8308e42d6c1150f410436323810c81a7034c2bb4569805220922b3c56d1645158e0779348882b045420a444f81de51a21f9c02107e50efe327860486230c3c66741cb82c23cba0b8c56b281105ae5df8cb682cf0c345d6415ba66a03ba08ac561022903be18780ee810b056c042415582aa02120b0c16101090446088808481c3038404240e381c6021209bc167010902fe05f80848197032c04240c5818a021208ac563010902f605e808481df0c4404240a5814a021200fc01f02d5007600e816a8183007408a408388e217342e04031977e1e7c2d6834903da0d1c01880c107c615a401183db02e20f1411582390aba151c3ff80ef0396020c09b813b0b9a3dda041c023077e020c56a8abb153229bc1cd83030c71020e3cc802318721ea4327897d12f6) (ReplayFast.packedGroup 6 0x19e142848900d21f146478a350f62116c01e821f00ce28c4110828500d24e1c3e281c9076e258c01182f888f30a1403493870f8a1ff417cc96b1d6236b2110c049075e0a142318cc903c61ccc3e287350e82081c52691e305f222144718251093e0bbc299878d0ffa1a344b54067991e0a1422d8221007a01a424487b10f8a28d41d7859d270e33240338735040e293423c8fef0ffa25ac8bd8b7b08ff22ac65583270f2e346223cc06909121ec4647938718be018c25f8ee288b701a424487b1050a118c9c386b30837387c4a043e3836238ea1b8c0e3027906664be897b130a2fcc653892b0f960ac40cc433d8c5a28ea0ccc8cd0aa21694764863d012e233c2f48199016234bc1b89340850b01a452241818aa22c220a0c13700c901a63e2818112d601a40d08a3502822dac65c41e38e7e1cec56e41418342060450381e30dd601a4244814103420a143328f790836331a142c6eb08fe436c36386b504760264142801683c71bac3d181a103021f144b5814118e201a428b81e321b61afc7bc80a50c8a1e7435a8099067a258c2a8859f196200fc22d8993131a265c6558873178a24ac7d683050a22025c60b8b10867b023c3e2818112d604dc603826f878a43d20f1c6eb0342050463887c50302116423c852f0a56015c2cf809912c625fc304937d026d06860c0814118e201a424487330dde069c339879d0cca3bf423f81a106ce040a0c0c73301561f140f141418f8a060423d80ef04de05044b587f7223e37520a0c18108f603bc137814102260d341198c8f1e120cf403483e30ada319a1f1c0ef02260d1c1a787c5197237444be8bf3075e0f2c0e5896c82830cf4137818108f603bc23e845900d21f147298017069a0d1416580f30282042c1a786cb0dd61bbc5188cb9191e01246e88c2b130625ec4c28ba7178a30a424f8121224a13f461b84aa867b09bc0c0847b01de01a43e283e31ca60d341a28141069e1bac3778cb9067a323a255c17b13650f8e1f1856d14620ebc8c28f7087c7060423d80ef04de044c1a68233191e0d1c1a780690f8a0cf465c426f830211f42d1801707b209bc35d857a84df06043e2847d0b46005c1f183d900d212241378233144612ac400426f83021f1423e85a3002e0f8c4b583d902260f1423d80ef04dd168e0c0847b01de1ccc3e2823b07c20f5c17285a30af61b040a087890f360d245e888008af71f14377857b0dd632e22bdc7c5146a323c0348dd112fa2fcc2bd45a383021f141f0896b07ae08ec1e2847b01de16e4137c349069e1f1460a84ab1971060603484890f8a436c5df8673146a09bc1e280870686170c2d186c90d8e1b2c3758cb90f4e25ec5e287c307c20f5c4b58fbd03011f0e3e280170c5a1f9c4b546c98b461ccc86d8bbf04de0d0c2df85c3010e1f1411d86b9137e4d2c2948787100215b42e38a31272a317a2d1d0db177e09bc1a185c3010e0f143e28673146a323c0348a390d92455c375934b19720cf44b54343a1b604441a186650d91148e172801684df19cc86d8bbf00d2122439987c504de32e437589810d7e1b1c01b80ef0222406c0c0823b0b7e371c3da878884df1f143398a35191e436c5df80690b461b7c3d3896b12fa26145f98c290a46170c0d9826f061a3752339c6ef1211168e03487c5191e28d46e8897b130a30745e2892b1dfe1f8c28890570fce0f3c5f089b28a4703cc085907b14610cf66098dd0862b1e7419e41b384764e248ab41a18f8a32e41aa808f12d61ea44bd8bc50342069c35f8479110203bc29141a18f8a32e41aa87a9130e207c4bd8ca7178a0bbc047879d0342148c44041a18cca199c3ce879b0f8a08cc363852f034203cca478fc712d2258a0d0c233069a0f1493e40698e66315437681b300d2023c41185410f16068418a45239b96371a18ac7c5197228d43d4897d17e60c544b582ff056a0afc52b826e862b1f143f08800834301a462a854108e606cc37689ff1462014c9ca84c50ba2317a034cc550dda19cc62a86ed00d2068470380168343068451887c5062a12ac65c88811a5912ae01b8098862b1bb46d3828587b2072a0d0c4ab034203bc3e28285068e0da40f1428583661bb43e283c5075e0a141f1896b0fce015c4cf8bf312d90a164df86c6834303bc0d0927f068d06863768da701de3bc41a6823b0167072c00b406998aa1164034828518e21f140d98a35191e27fc08b87c519721ea44be897b183a30d45e28ca71e8e258c011896b0fce2f3c77f85a90b4200ec0598889034203ec2a988531092355c06f8c2480d3116462a828518e21f140d98a35191e28c418a8cb90f5225ec4c28c1d178a329c49589b9179e3bfc2d485a111fa025c01d80b30f26154c3a0873f0db601a402f939719d10c561428c710f8a00dc04c85230b3e258c2af937d026e0c54751459f8aa2167c2d0452398be15248598d2489570a1463887c5036628d437684ab08b211cc237852314661f0c65c80f318e21f142d3803701322c5c4b185510b3e168a58bcd5f0abe3a8a3e1c0f31e021ea2291c1071c724c82255c6ed1b4e12ac7bc804289571bb46d381b30e661f147ce86c71ef208ec19d9321002e014c2a084c10f160bfc03892431406078a142c6ed08ea369c58b87c50dda11d46d38bbf219628c42df85cb1b4632e20d9c7c50e6606cc1b381e39a56))) (q (q (ReplayFast.packedGroup 6 0x18ec9eb916883af1bf45f140d380822bdc0eb80d315120d441d782d11962264c33b80a314e50b464e9844b174217440208af7075e1bf405192e514e61a6426380cf0a661dfc76f81f9065e22bc4958d4083af034c5448ae303ae2bac36882d100821c0c41f80530b0e126c9fd458795ee2b8c4b58d5289371c0c41f804115ee0ebc2e883510da2081c20a84251fda28d220ac30d0d32131c8a88541118e059c1ec801685a3075c5718a8912da2afc57586d114b227a45128231840e0d441d78cb11aa61e444c98741060e0c144558a771fd9075e5448ae3040e034c24489e90d4a0d440208af7075e075c55f879119624fec3cb8307060a264c4c68d5f0a7232ac4658ad90ada24d456641d780822bdc1d78a8906a2034c3788ae3040e174450181d715e225ac1188649132624fc4558687065e109406792e50d31075e06986f110f2075c11c811483af034c3788c5708de198c9fd81a582361e82069ca89155e238c539804903ae0d5c0d28abf1262036c0e480d2834b238c5398aaf03ae2b3451c804115ee069400882d0834b01044718a73155e075c5668415034a1ccc168caf715120d5c0248a59144a07241d78b151326265c4cc885f1256207c886932913560b4402b8a30882b28e40208af715e22a244718a7306ae2abc02481d7159a29644f48a25110a222c6018bf3185224ac46281c9075e2c544e78f4b221a4ca44d5873b0e7a03dc1688b2a834b1bdc54488e314e62abc0eb841511d60694575865b0f7e1b0484d844503ca085415e8efd0589069637b8049159a1b5c231849f093a14cc212878b1dbe0bbc0d2441580822bdc54488e314e60d5c557804903ae2b3452c8a2510ca22c440f81c9075e105499489ab05a2126c57586d700ae44f4518449b86ae072499483af13560b44024865b0f7e161c212824709362e14518441591c22e0c4588a390dee010457b8a8911c629cc1ab8a410cb61efc360909b03ca07e420a8b851f760262520c81f10ca010457b8af115122abc4718a730092075c5668a59144a2bac36b8e1d2596015c3b68a308b0f1b94360869d043a161a51cca39147719743a48bdf04c928e60208af715122b8c1038ce711c629cc5578a5913d228949624a31875e273c7b880f719351d5e2b085950b22039c3ab92e891c7238c0eb8aaf00822bdc4d986eb075e28c451ac9930f9528c60eb8aaf120a12a49c2865b084a416c36049b380822bdc55f8acd14b227a45128aeb00c62b64702800b121d238e1b48f770baa3fbc41f80410dee1df457b806927f60c347bf8a41264219ac4bf41d79eee075c2e788e3157e15742b68b131c4241d46768e5e91c7075c2b8856683af238c5398a8906ba072455f8aaf009226cc42e81d69367010457b8abf17963cb2471ca89155e29cc02485c70aba238c2df80f3039231f44e748e395122abc539804908b226cc21288e315d6209c36b80f3093a23ac43289cf83920d7409048e393661044077842508b215745448aaf14e601243cc8de115c6339c2288207093a143c4718ed9185e30d40679222936715742e38597019e2a245578a730092010457b879903922c74091497f998e365c08a45a3861a168a4b6c04115ed256e1c783d907ae005a49ad16911fb30fc2f3488181ee03d4588485390a6401243dc08f0116136c95b438d871a45a2429c5d1268a112c08a81e519c520fe1b48afa843f15742e38ed9043e165a414c83f1c991fce8dc8fc685a70c346c4855f198e4594169813702ce181c7cb801726c63a9a3e1c30d021641448fc8b3d0526115c041852d0e611efe37290208f630bac4e74765885e1a12379c66f1f561b3448f8aea87931e7c2c842f386a20bcc1e6877307911b2695a919d0fc51aee8a888c68d6b2e9423a833b0d8d168e64b8d5e8af7417434f81e51d2114367f08fc686e701c43b283728957143451144798cbe044222dc66321710cd60658d90850b2b4455b8d3b14d50886331830d198e06ec08a8b6f0526401c22b801726d63c220f1c6650221033643d87f280d317541b48fef1d421efc67e87fd0e0a17541b487bf0d96004458a89931be201a456e8adb15c64e945f2875f126901a658a89931be217541b487bf0d96354c54081a3151212c406640118f8a004462a8d2b197201a468b8a3080d301a462f81c9002231543e28d2b19723ebc4b5863d050a078c493892517e62f14288822080d31f146958cb900d215c4031882912c50be62a8806a85bb0ff4177878c844331e495a8f4b1365087e2878ff0827b1acc16e86ae8023122403487c5002232e412a8d50806f494c3e54011806e31c42448069002204f43af8c6720ea475457f40118f8a00444b1803718e2171c2e78c5f105228c209ec03718e212243af821f04be41d41b4810b1eee04fc09e81ab2065087e3e2801112c600dc638848900d228c43c0882918bd004601b8c71091201a40118063002201a44ad85c700ae32443c040678b8e019a0edc5c70f7e019e1b48780802300dc638848900d2018c2e3873300221efc41387c50046159421883350672015c04c8cc7082e3fc40888f6d03ea0e3a01bc28503b61b3c56e806706ce118c3e2803705f202644b5830d0a31076e033828508c616742448069270e1f1410f873505f225ac37981db04410be614284630f8a008c110c59f12c5087e03384791ded) (ReplayFast.packedGroup 6 0x27d4613932083af047c188403b800628540ad811f143a0fc41a7836502f100360018a150dea2422002c11f143a281400289f506c21ea44c28c2900750016002800d13f228140018a15130625ec5d38ca705d2041450081d714221ba458041d7823e287401c803f03ad001608f8004801b047c50e825b176e047c50e800d0db6284436f8a01140a000c50a8ca722960ba20bcc17913e9003608f8a1d06be047c50e87ab0006285401e803912fa260c5f98c03049a07e48d09027001900ee01c803b2379096e08f835f1439041637a84750b9a04120ebc6d91cdd047e0eb8a09007600fc2d4811f121d075e02081d70b8e173c4fa8a21272a28120ebca2103ae28440018a15007a00e46588993132e221c495856d122a27d402989f91a824da429986dd1bfe28020ebc003142a15b44fa82eb13f200e401d89cf10ba047e5f98041001b32c45104003823e00340018a0904b6075c50886cf0da2280499b89f883af000c504811f001a096c0eb8a010dae3c5c4fc425b823e00341b186450c9e191c50c8a110e921bdc13287890f761ee412d84b288371fc43f793c506790d8e01e8039284a2524446836314222c4ca1283631422251c474811f001a000c5048039007e0d9c5f587c1140a39bc5004363928e30a41b18a05023e00340018a09007200ec7ff8f1713ea1a5c4fc4363823e00340018ffd14110d6e777833c823f28740018a09023e289400689ba862328740cac36102f300e401d81c914a1047e0bc811f14021b4c006803d007200fc3d28983174e2d4424f8c2118b214cc50c8a110e921bec3c3411f8006282408f8195177e093c0bcc17913f1093e1b28310832b047c0018a090b9a05e44fc83650cf105e61af8178823f27d408f89f906c605e636a800d007a00e401f87ab1306300c5d38b51049e308462c82ef143228443a487890f1a1be45008533093d047e4fa835b007a00e401d803f1dda34b45088983130a2e9c5a88c291842047c50c80db0df619743a48a051cfa280411186d3032901d62e29178801b003450e8075144a1fec51083551962264c60e800d223101d63f0800d007e00f450e83551dda28440018075140a070c0bc86fb0836286464a8223088a03ba20dc03d007e30845a889a310f905e60068a1d13f2015c36a89fd0f4e331c4c1864516a2509203ac7e1001a00fc01e8a1d06aa3bb450888010eb6000c504803b0f5225f44c18985186a2d446148c211ada28644fa865d00ea015c4fe8cc7177e0a4c78740758df60d94188869d177e07e46638d3913f900360068a110082288401e803f00ea106c62c40758006282436586cf0da228044fc83671bf9003603a800d008200f401f8179184228ec50c41798836288203ac7fd144900360018a09186228140208a210dfe35d49ca89f48007000c512800d0ffa2c6c5068551007600fc00685ab121e2f2c0018a25103a01d450886cf0da228044fc8faf1e76281469289f480eb2c6c5068551007600fc00685ab122e21940018a25103a00e478b89f90dae28047df89cf13e9003650e8b1b141a0034510803f0b3d003640e86cd1422000c512800d0ff61d6c3f790590fe21e2450585290a45001e88482131671000e58d8a0d0aa200ec01f85ab11322614001800599b62872001c03f007a2c6c5068551007616ac4898b511842243c4668bf300ea001c00280031352010451085e70bd22cac3e387cb0e821cfc0bc89ec96572c6c5068551007600fc2d5891316a20104510803d1842243c4668bf313522caa40ecb1b141a154401e803b135200fc40e8a210b56243c4898bf3119a2d4462c86b30c9e2cae04b87c70f96179c2f482b109f205e47d1481d903a010450e481d963628342a8881c96372c6c58eca1d007e00ec6ef85a896371a94031800d162e32ac494883f1bf627d258bc03b007e16a2006c03d007600fc365800d142231644a388990b51003600686f714392c4e9b489f8801b1a943d1800d141a1544365881d903a466a588c6610cbe222a172c6ed0f1e0b943f84a4994922aca584c8cd2395055e149828b02c2055c270807294ab010456a49b391ea135a29cc69f08222dca084c33d0211025e29c8a551c5a025a29cc9b30a712bee2e2844b12ea33b253bc79b0d812966042807291d70d14475834c93670d544d987a894a331240904a4d9c0203ba1e4c0ef087a0f224d9c9b31309272e2ae85d520ee38840d58e16936724ac04b496d887a1642429c6e710a514e60208a50848b1cac3c4824505c20bfa256caf7279e2d52254d32100c90dae3318e0881a7034c25484ad06d62c6a256c4ad01a512a606984a90baa12b65ff8a728953034c55f84a90b96175c4e58a4c895312a44c98041225112a655780d3095225b43e28abf14b21bfc1b389b319660bac03184ad0a7126ce55782eb136529663e285d10b96175c55f8a4d926214e2522c46118b1290650e89e1162128e622589750b31278e95289e2946b118c28c4a318baa10c224ec6df0939274e5df90ca926b10f44c8859691d70d9451948e3826e0e520b8c56b02e23f7430348e1887a044246cc46b11b210e2462c64d061221c2457c79d06022d3a0acc56b032206340ac84eb00c9222e0718596910b0b0c0c680728f7f03bc3d04677a77e1ddc1e691468b0f1bf43a4865d17be1a7224dc82b011e246a168c81b084a)) (q (ReplayFast.packedGroup 6 0x2b5c48c80610dee43d41e2818f06d220fc1868cb315660d1c56080f32156243c32986610cb62d3a030c9190dee28d4030865b0af6111453b87be80c328d45f087e10dee299c0e4891914fa0d7456b8ad1075e015c04c830d184a2b4c3b5864f11920f14108866100c21a448848aa314461b5c6d68ac08d2326745e140618cbe19843cd8b370d220394042859900c20e42108cbe112321f84568805701322b5c6128ad31c6e2b440e48be115ae0ebc48c8a7d06ba1f8402b8099184a2b4c46483cf0c9e1dac17986f713a239f434d8aa3089a111402486d71b5a2b0440b8815104e08443e680f300e6145c4e78173093a21745148dae984b19743a4897e9233246455986ff17c22b5c6128d75158212fc658898d178a3044288918a984b246451acab317c2109c56b4919984a2a8c37f8be115ae2464533836717da2b041d7903f078a063c26c830d022a32545698f73146a2b42612c70914ce2f8456b9069272a2aca5ffc7a317fe2f7a60ac20303292ffe37b90011c56299a5f1c1c91c4d2f863d18a5497bf295456b4bd18e921bec39485250f0d2f26047808b09b52e86a09849e973f196c812869c972b23344874b8783920d744e7930f0245013613b827300992e167ec82c0861f237424f400d861e00325bdc39705ce301a511c5c716e621dc26184450f01130e077811123f1121e22584c3098e149c24380ed21ad205640a882691df1ff45b68a230a520b0226bc8ef09ad1f3631b87cc96e72dcc222806696e715740339161102d2dae077834c883f2ce43ea841e800f1c0430b8bfb000d2d562ae918e969f197c9908b3c895f023c2574659893a19624fbc07113ed2d1e53b93469657111408d4b29967216249794b258b36165c59c8b870229121633284848ec318543b0844728a923be47784b294ef045411c8a7691cf1e1c3c488e70a892c7658d81148ebb11343ae4b1b845a309a19dc0ef067601924efc06d074e0af44ef457b8cb615ea58bc4590589064e1f0819296272a247de8a74961f33c47c5801696031be488449699bf629a20b8c13702e111961868465002d1d763ae86a2858f27a44ec876b13b9090e2af824312d239e20accb0102b2157c63684eb0cd240c492c828b28520b1c91f4b0182b200840b28a5181160c34232c3d9180d05660b2815920ce046c1ec920082b3119408d855f036e06d46be8159206111962af811b011a11940db8d7d206213bc0378165072e072c0f6855f02ca4d6c2c88599036a06dc04e8133069529165798d6b15bd05660b283912402138c718815900e5290622a8bc90395238e32f866111c5283e1a48347043a283a0b4c10b02d247a251dc11f0fcd28a639e873b032928968af804c8bfb071c0e085fd0329288649582d0943b430c57749b380be26ca50cc6a710d928561d68fd294233d0455b4a0f878a45ca506c5230329025e24e81948007000c04b8a449413025c5204a05812e3e8a025c003012e012a440c003012e2202250c003012e1282364c003012e1b22118c097000608c2026c09700060132500c097141d1d4e04b80030ea515a600180970ad11a3604b80030d19002e001809700151f9600187e493fb000c04b8b46885b025c001842c8fdb025c3f64625812e000c31246298006025c31444618006025c23046758006025c33a4237812e000c11b4635812e18d2272c003012e13924fcc003012e486a1cec09700060e7245cc00311710aee04b82ba93eb000c6b7420b8006025c10549ed80063f8a4d4c09720f9268e04b8a289293025c0018c84922f025c00190f6809f000c02749138006025c7ea4909812e000c6b348e98006025c7f2486580063b5241dc003012e46720a2c0970006051241bc003012e3412419c09700063ca2418c0031d1d20be04b8003202915ce00180970ae500ce04b80030065207604b8d929027000c87048118006421a407c0970006407a16cc00305b1202e001809721791f0604b800320391eee001809721b11ee604b800322991b7e0018810801f000c00746a78006203a34fc0031aad1a5e04b80031f2519e600180970d4d16ae001880a8a47000c59244b38006025c587449f8006025c41d449d812e000c41b43638006025c418407d8006025c03e4311812e204a174c0971065017e04b805e84b7025c41741d7812e2ca20cac0971a5d05e60018d9e823f000c7ef41099be6366a060c4630ed100fe36b8c98807b2e548418a7e8077378c5708abd093225643424039950a2b7c57393af15d900361a480c10689001654c8a8f179e2a32001c11f143a0d54001811f143a151c00280390385000e08f8a1d06aa000c504800d144a008c5068551023e287401cd1bf2335000e0068a25023e28740ca8003142a00142e49077223e0422006c11f143a00344fc835f02f2047c50e800504b6070c504800d13f20d7c0018a15007200fc01d90cb0cb628046e881d70079096e08f8b1c83af260c0fc8ba7093a1094371869e807b047c50e803d00721b7c6378dd08077047c50e8a1123c21b6c4c18c03234100360018a1505d6047c50e8a11001a280436c8003142a00ec1aa87a712f62f140eb89f506ca0fc41868fbd13f9068658a891f034100ee08f8a1d001a280436c803b032b06544fa403b823e28740858a090f4a25ec6538b16801b000c50a82330dea0034237803b03ae) (q (ReplayFast.packedGroup 6 0x2fb411f86b5155a01242ae801915c20a6457b804515360c34616893b127a30a44468a2119c2093407980cf043a16f410f89e30699027e0518c2d01ee279400c8ae1014629c411f805305322bdc616835329762b2c04f85d10ae203d46458bc50912011454d830d0fc64ad428c805d00b6203c57786631ff616b228cd2b50fc614441f48641125222ac65e8327075a096c40788d513523c321f4cc370cb103d6244879501ee1a14341842509fe483c43b85330cfa3c4204fc0a314e22b2c14c8af700322b843758045153608fca5d8353185a27945568a770a3203d48bf809f0f2e0c141f48933178a329c6088511232622021f4c0a314e2012400c8ae105322bdc0228a9b047e52ec1a98c2d13ca0c9434286830b5610cc399822115de1d5412d80d71882189204fc01915c2028c538829915ee1bac0228a9b14ee45fc616809f01ef439c49d409f814629c4565829915ee30b400c823f06a62b84a5d804515362ab428c80f713ca1a0c399822115de1d5404f8ce101ae203c623409f90ba218442d8c3518062f14193809f07d21f9a28cc04900322b844e787f310ba216c42f8ad7185e329c49485a30b521904322848b0d09028e5188369187a076c18680a30abe331c59e810b15962ba441f85d505322bdc3818d0726be14645778f7f22ca222a0edc2992775028e61e8369107e1754051855d20ea2bfc08590510a5e0d24060c1b7137d028e14c83e315d21b2c00c8ae115ee2b2c2a8870318962ab200cc0191596028c556829915ee15ec0ed855f0b762ba468380c1061a325457793cf0a3221f41b389a1150e1b5c8d340c1853203045388af7013251247de89a7103e1e122ddc1db018230b414c8af70cb6168c04c8c8d1f79076e0608c2d00322b2c0518aad05320f8c1db863d03b62ba22bdc0191492030605186f7107e030432d921f0af61b0411c8dcd08223a32060c2990032507455e8acb01462ab457b8ae900c61f7c6578cad07c6243c65583cb079e0f3406088cd125212cc2f48c1920e2499a0edc929195640ea00cc0a303b6172c00c8a710cb61bdc2dd87bf0b8e3ba458747bf85322bdc52a8abc8b770a642e58a7107c6214c05181db0b96006437b865b0b8e16ec23d87be8b9715b40edc6f722e229c437b80a303b6018c5b98bec83b71bdc0518aad0b962a1c574829915ee28742ae81db104e03cc9f18a211536216c5fb8bc5162321f45774a1d85320f8c429c62b1579172e37b825f14e20bac1b38bed157a018c213c62b084d028e0518a710b962af4429842516b5214e14c8a1d0dfa028c6168dfd25ca2bdc8a590c31621172e14c8a1d0b961bf40518c2d1bfa4b9457b88530aba112c5af8b11a1524f3c2999300943b287442980a3149329c45248aca94ab357c88d8098943b028c5748acb05322bdc6168a550ba22af431e8929124a24145e2881b10fa109450e4a55814629c456586fd23024b942438a49a4662af2477c5d71cb10a6647787e1149229c414c85cb0ba22af44988e5085330a647174a499f7e23ba51ac3db198123be84982991f9623ba511cb6d179223ba14cca071596008c03085510ffa1c1437b86eb150e2b845748e3f05320262510c049139d281e3fe89ba849b2a1ca5d8357049927fe04583df180d104e32f84130d3524663ce8918939706143d6496381aa037450649618e5a04dc2748167002d246632f8137263112f602484bd05ca2e1a2c2cb25019e1e6c2c286a10fba07e41cc80eb81d61e9a43bc795060a0c1c342800f272d20b630b89ea82df185459c860d25d605bc4164815889639f4346c79b16210d661ac820717b24782329c79b0b2914f63838543098d14d61b29321069111ce1e58ba286e3039c0c58f5e85cb215424f42bd88e61504262426980a20d941728073147e10f4133822b26420dc2133c267057a09a2172c4470a7a131a160cfb50b4e136c0d5813e84231bb417282c080c3084453e8061159e010456b83e30ffa1fc425883db013112c61a8853488ff06140b343e38422281c3d18a5515ae018456784271566084453e820706a20ebc1f18ad312c601a43248d6b1aa6014c4c986cb0dba24fc4558aa312c21a1c1978425019e1a621f1c7a314aa2b5c1d780d3084e2acc23f89af06d22f8c533416b8ba20c347bf855d06d6113c8b2847102d6044431b808b07b20f8a23fc30d1efe084453e835100c22b3c1038ad713a22a8c36e8d530e661d0439f822112fe2b44335847f1582171c25888170f0111fe1d7847f0d19109e2b8865317c22b5c213821106d232cc38185668ca71e8c5608653154629540308acf086a441c56b47cd920a32ac5104653842229f40308acf13a2194c56886d117c208c456b465393fe15c425f8a488423084455980410e0a2b5c6588997125634346fd8a6685a315742e390ed19da187a108cbe115ae084453387050ca62b446588993132e2414655892b0f9a2a8c2eb810505a11f365f08ad70ca62b446588993120a08445338061159e10d42b693548ca72f8456b8061159e27443238653154633bc36787410e7e10d46588993127e24145c082011211194e108870914cd0b461688ac08423036c0308acf0f46084455190b721662f7a108c7a317be036c8598d270aee2b043cb88ed069e0ebc938406197fe01843fe80d2831f028c2e788771eee272c2b3406197c2) (ReplayFast.packedGroup 6 0x100c32791ef13d907861b3834f01ea086412f8571004601842a58ed301321ecc14281e116b9098610c825f0ae2076c61c85da84bf0ebc0ed85d704be2a9c07a802300c2152c8db8ed3154a026432387cb13260c0c439425f83b6175c10c80f50ae2097c13091b71e863cfa130c0f51da60e7c04c425f81ea008c0308ee5120a264c11bced3180a02620edc0f51da603d43fe8099004601848498e2f194a1e6438181da843303d43fe80f51f9631344af403187b60c341b388ed07e600c41a38479198d076e181854b19620ebc72885ef132626343c88a5d14c2035448288cb040607ec75b85690ae907362fc856d0f6106be3ba809e81eb034c07a806121f206ba07ac57100c6357c04c805705d603d20d7c54b19620ebc4c68c73178a232c28892b50bce17a429084b3183205042f741898dba3b8a0a0c0a902ee053a08ccbc51196496a035c6eb144500660c481ce802b0104006c015023229c40068709003100360358015001a151c513941c8033005408c8a710bae0a6457b800d00d61a943818abd00322b840d78acb00f62a6c6af814107c506be08c8a710ada01aa0a0c489035205043f185111f5a43ac2724119801a2af43df842680d7003455e81af1596018c14c83e30a9600645708ae90c8e00543818af7039a2a1ca5d86d1133610bc0358057153606a408c807f0fce0da41868cd880d72af44f28a710a0e036c58389010ed22e0c653846900d608da0e6c00d157a06bc565806305320f8c2a5801915c200543818af70352046403f87e701e60f1414c8af706ce0d1c1869448835f00340318299157a0f8c2a58015035e39443848a70835f2a1c006806305322af41f1854b00322b845748647002a2bdc9dd81af160e40bc5388aef06d21f0a0d7c01915c2081c57486d1001a018c14c8abd07c6152c57b89e5035e24044838bc51706232c5a28c790fce17a4891819f085e08da0d7c0150e06003447785068233269449589a1002a003455e81410c7a175c08c8a708353243c6558bcb1342206c2bb842f0ce905064d087cd134904b60b0839081ef10dc40d40af933e23344d089050aee05dc2f4409fa56a1444259403b8a96206c4808bc5194e232c95a85111f8e17a405782ba802b03dc01d8015061a076a00ac01506d2027c7bb812d0ebe173c085905115fe41d41a481a91e8904b607b8019001a2af44ac8aad15c22b2c59d838d15d211645c4409f81ee00ee2ff8ae9002a2ab40068abd00322b8459d825f1595005607b800d157a0a6401d83e30a9600644ac8aad15c22bdc4f28a7100aa1d8c00a80db0af22404483890b17062d1440f85ff15d2027c25a86470d9e0c04182830703f2082418e8319025a087462c86b108ba1ddc34f8461113e06f41e781cc825b0d9c1a28261078a485207bcaad001a2af400c8ae101ee2a1c36e8499053200ec1f1854b1dc503de07b8a9b061a00641b38141122a17e41f89381025a08620a0c36701ee2a6c186801909320a6401d83e3155a003455e8ae115ee2ba49e786cf076a2b2c0a0810b141d0506556801915c22ba4367829915ee4f3c1b3800d157a00ec1f1854b12b229c402a80db0af22404483870517062d148d292b3096903de0068abd053200ec00c849907c6152c4ac830325e9028e7728abc80772ab40068abd00322b840318d5f01320c0c07a8a8729761b7407b8aef007624f445880a30ada29c41ab8df88147507405140f780322b845568299001a03d454386dd2976357c04c830300c62af44ac8af70cc651241a8839b13f63fb445688b7168a0dd484c826d0e661caa07ac063123e06ba051cae115de12648d1803a813f0a640068abd00322b8457480630c8e0f8c2a591ae808b0c3416981590abe36244f8925922ca2ccc1458960801b003456580f5008a2ba400c8ae10b8e0a642188a870da2028c0298c2d15ee1c0c0ed809f01ee2bbc2568f35188503de18685c70e0610c4029855d02d610546c482d322ca163c0888140813f10c40518c2d1282251c617892b1ea2027a07ac0a3001a2b2c14c8c2d008a2ba457b8c8d10fa1f9c57785c70aba0114051829915ee51241868d690f023dfc40b400d808a2ba400c8ae101ea174455686cf05322bdc2ce8d070146015453889e5039203dc5438705001a08742c990e7128d00361b3859d001a099c63a40f783921b3c4178c8a81eb0a6457b801915c201145748647014629c44f28431150e1b4433b835d01ea24a449288871be22f1441794a710fa1f9c95a87e30d5a2bbc25992c1112251245e2836f061a3fec7bf80a504fe3e1c40e40f5814602ce616863c813f028c0298a87008a2ba400c8ae1241e1094a5d9122808b028c3758c2d14ee03dc05180f500a600645708a87013e1b7455686eb0ba20a6457b8a71057a30b4501834f0d6a52ec0228a9b0166033c34c842501ae27948bf86870c7a1ccc492892f04422f1440f8aef256a1f8c74d8737049b20ec0ca40b3959631f40228a9b061a279408e80f30c7a24a449288ab19562f14195802f0fce14443cb83c518221684784834d1102116411d83ff18ae02ca07ac0a300320f9204fc6eb014629c400c8ae105322bdc4f2823f185a0d4ca5d80451536027c2e3855d17da45fc35a8aad01ea0c9434284250866165c67680cf1322027467080a510ba30d431240f5814629c404f85c70dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247c0dd8ee70e520bfc0f087890dda3ee21a2c7490cba1cac73e87291f724d5a001c06115aa0d542d18a910b0216a44be897b185e30d45e292b507be2b4463c8d35096622441b9864708f61c341a2874b0812000c1828201107a4b0c13f44098cd6365a001c58100c22b542d4897b068a27444be8bc5256a0f7c5688d3506e6191c1aa8eed0bde2b042d18a91061a116423d86cd18f212cc4c18b51179630bc2048871060e1a7c00183ff08022a8c088868517220c842bd440993a21024409869f15663dfc05245ef903a0c1c2f7434588f61c340308ad507be2b441b986cd0b0216a44bd8bc5256a34d463c849f10aa26144958ca712fa30d461787c513a21f9c3f186ad0eae0d145d08ac1105e444a3abc6cd0c8e0d5418282011bae4b0c8388ce90b2713fc4d44345843a16a44bd8bc500c216041ef8ad11a6a31e495a85a315220f141868ba1069a0d1411f929488f70f7c56885810b5225ec5e2887d15a50dce56783df15a216a44bd8bc50b462a442c087e710fa0f14569830d1ff61d2c32e872b1682055c1c892eb0a063d7437d837287bf168c548847b078a0c343ab8593159e0bac32d8cc707be15bc34890268b2716043ab8ac108f60f340308ad50b5225ec5e292b512fa2f2c1aa859323822e7424f8dbd10aa035406d80fa8b2716040308ad50b5225ec5e287570fc62b042d18a9108f60c341e683c5256a26144958ca712fa30bc4e88ab307be331c59f86670cca2b4c2c980a50ee223dc25987631546529402e84f300b61ee43a18a7d291e234a3b1d1930db21a7c3aa820120e2203a3abc47b0b462a4418683c50b522614495897d186a30bc3e2806115aa27443ab8a670216482c784834d14fa274c5df8aa31bc22b3c3b18ab313621af46634763840e41c482b843514011d7e1e692b50c7a429c1f7849d182a092a3abc0611b462b52384c30d198e2cfc333866503960444988834c88f7160460985a88677042c18690750b8611ec9939051069a3c24099833b02c2394a1efc3df022910e640284388cef1f741cc8bdc8b0319dc56b858115b11bde32f8c68846f08dc26a46e987b62d2a363c7db0fa21b1a373c7dd0d8f321c1458b3887bb1fec1ee87f08d6b0c1c2d5467780c219da358c5d303e51a5623e86c68b97295c98282910679164e569883b0fc50f7e0308ad507be161e2e58ad687bf018456a81c30a8e164c56983df15b2376c5e28ca710fa1f9c2d28ad1078a03cc784416f8c2e05ba1efc5a90ff62c9c1ef85868b27164c34a85a307b62a422c9cad90b2616a44bd8bc51ff51a663a5872a8d2b168c34a4697830a007234accc1152119f60d889fe8cef2b542e5c5cb222916065a583db0b0119d632d8cc70dd229da0f9c11512da07ca130c70104c11966071836c8c671d5c07145ff861a256c2fcc9cb072d17be2aa88ce817f0454037844d0b3226448a880bf0721055e148828b02ae005c26e8c1b14b1176e39f81d68b9701841aa8ad484d3174c38382688b77272c1c742479f7a065e1cd830306aa26844cf89a71156307445a881f1a720ca43d3837522920fdc15383f5048e05ec1668197114516a60308cdb15a9168e1b7859380c22b541aa87a90b0f2a444be897b080a2f1456b8fbd15b216063fd87f116ae064c29483c500c22b543fd8eef067a2b0454889d106060d541cd8cdb251225f44bd8985130e30bc61a892b103e34e415383f505de11e43c787330eb61d2c3658acf15a622e47c28805032915ee2bc8ab28adb0c4c4034569a2a222141ca43878dce196c360844b12e21b9c6718233178d07ce08a85910b2a111c0728072818b25f44668bf30f8e16040cc40958afe1fdc39583870aba1cac394809503e6292c22280c50b85146659588ae827b191c62c813d1741004e6588c6100250a161d78ecb18e61dc41424013875e1e44009832f0f2e0c142f485e718e605dc29082848a0f174c40a44b590e61a5a256c7f116720afc416819308f32d8c5ab43dfa5c24b721eec3df07ba005c3a58b570a5a1cb41be87d888bb30640a0443796ae1fc4339852f03250ac655d854b12dd09463e387cb1e960ac427f8a04804f009c015825088634aa42e142158cc21e744ce821511c627da213c599019e1a52134c269145a005a1f9c4cd0bcd0f8e4db824f177d066e4c2892b12f62f140cd43b58b8a44121abcfbd076a0d5c03043b5876a0206031808100d10ed63f183af076a1dac5f18a6a876b0ebc4348e2686af034c3f183af01560b1c14c82d30687071c71342d3813e212465889971256264c45583af050a00241828329057b37ec06f429998f21dc457242859962263446587e7079e14441d7809f093e306441885e902820a1212fc6bb0b2a097c2cb4285a4e2099e183814e84c3084c884425f8a1e187c0c38b48837b06f41e788c8846f16ac47840b79d7a02da0f0c72b1f4e1e320b1c4350dba3e1207ac8cb2395033677c8c4d067a0332055c0ab06d2058c19980f48157058c07a80ab03c2086688f833c83c303d40b18fb70155076e319847d177e0d0c2e140ab82c603d40ed87c70e6602aa0edc571132e24ac31d853302c603d43fe86eb1c5e424c10885da82c703d43fe80f50432097c2b881db0bb61224011806104c20d9c0f0866f0b0e08dc2a585711326263448288cb108215dc2ba8e6902c6179c2f480a909ee) (ReplayFast.packedGroup 6 0x19c212882701e602040348a8114d62884553408194fe29a45108aa480d3004c04c91d1140e068a022c663052206ec4b287308037144c00d40318b22388c28985050e51004e18680310026157c0348f7f04820112034c01300620c34020806906d209bc35d808124024964114408180260104006830d0062157c3d0817102b201a41b4826f0d76087c0408a33069a07c409b8665082e08f42cb82e30f6a1edc712415982e201a4009830d0062157c3d0865b16e6056432f8661026e301c5e4891882b3004c0118041001a00c4186855f0f420204034865f0cc204dc0698159078a0f5c19c8c0f002e01944c68f970b1e039459b87cb1dbe0e6410a417180d24b941b4801300820c34018855f0f42174430e806d126a05c4330865b22f21bf409b86bb090e0f5c121417184de004c034803106d2174430e806d02e20274186855f0f42194c0fa81f1072e35f41a6838f14660afc7f4931e84df004c020800d004632c44c68bc51b96034a0b8c06906d200c42e880130abe1874036893525ca0c343d081590cda04dc378920107ae0ce42d980651f2e163c51f4069806226bc040830d002600c42af87a100d2171c5f6935f21da165c6768171083a1adc5a1852f0986435404e41718062004c0ac8ecf1cf20f5c9cd40698062004c186855f0f42020403486610cb6197c59e8d87275209bc2c4817084df004c18680310abe1e8404080410b32183c59b8edf09720852034c0130082003418680310abe1e8401180d300d2199c332813704de0c34a548c0680d302040098041001a0c34018855f0f42056459e8281078a3a940f8866d00d2414a140c0130082003401190f501a502060098041001a008c069826f1cca0d9c0098041001a0c34018855f0f42056478e84d9068e301c09b841d1d9e0204519426b980e1eb40368185050109960c883c280273b4c009401583da17e40f7401380260052110c86703290156335856c808715741868f7f1ad20442009c221002600c4021806901a600446d7899f124e1f8c75889f301a635244c68997178a24ac43e85d88087088400987c500620c347bf828512fe19ac02a8f6d0086111c8468509102e18c42418265071e0e44148948f208d09961ec83d7028d010e02a80310f8a0a144bf866b0f360c347bf801305a6010c445859104be1e04285850507b20f5c318816b8906051a021c7c505a601547b68031050a25fc335879b061a3dfc00985c70baa18c424180430b32454435d8167072a0f6400b872704c9010e01885d50b8e0c347bf850b0a0a162c021806502d61edc3da878682d70c341a3838b0e59010e519804302ce051e298801680ab00c43e2828512fe19ac3cd830d1efe034c009800302d60b441698e23066e175402a826b0b32187c0c3819100ca0e4407983c5028e1f9a135c031061a3dfc07293a900e647e414582fd0e0a15a413543378062388c1868f7f06ce1edc3da878911ce0afc4fb828b072a02f42cc42d3806226bc2e8870306d24b9420a42d180621f14142897f0f360c347bf822108a2509c4d790690ba220fc972825f07b20f5c00b8541098a1e2c86983a105fd05ae018830d1efe004c3e2816b102e0b42142c73316661f1c4c68bc500620c347bf80d31ff61f9c2d68085078a1c941cb42658a7e14c2110c031184a034c0098cb1075e26347138bc5181e0fb41ab414793422694655892b1f8e248a009c01300621b9453b865b198d004e018830d0dd6004c43c86630b81004e00180d304421f143e38997125626344c988ab00621bac41f83e50ae20dbc13288cb178a1e641d786ad00260a1453f8ac315ba15440a34285840e08045418a5d038a0a12132c0310dd620fc186855d0b8e097c375803117da0f641eb83370d2a16ca110c0310e66088400841fb879e20da095c4590b3d00c6020800d1da6034c0958031015629e44e48d5f00060d44658898d178a232c00981f928be099455a412b9da600c402081fb001a034c05582d302562dd468942d38156159c9fa41fb86de357c0188041001a02ac06984bf157229e44e48003028f32c41d78351131a31cc5e288cb0ee20b4c2f485e70026027c0a384d303f61a7a3b4c9510fcd0a5614a8ab6806301041b3830d00621c143b48bb302051da600680ab1abe2724001836f1da62adc0e680d28dff31e404f41cd875e32c46398e27131a1dd40e38bc505a60fb43f34031801a02ac6af800306ce0c343d183af0f96264c65581cd0b520f6c0188347142e2ac20e6c7e1001a02ac1d786ff06ce31cc713921f03922dd4531865d04461d2467e93e882571bc40e6812a8eaf07041e783f68d5b00a4015832e8d27037c196463381322a622d4c0d315e9133626984cd141906be3d4897b178a00ac1048201040e2c4c2d4897b178a06bc4388647297e2baa0d7c987103e25ec5e2897d186a152c41885570ab2228434f86a7109a06bc54e839b1b4a0ca40e481c701bd06be3f387e3035e522a2d4c97b178a25f4337891f04661bbc05d87e70a221f8c1e2943f0c921dc436088cf0f3a199c332855110620d3424f811121162a3a0f9cb3903e5168e31986208b0f0d5491c42c985fa0b222c0c9a90e8a28540e3895d079e0f34886807c8af70e6497583fd09e6071c0ca447b83ae1a4a1efc33d2609018631d85a10a361282001c06115aa000c2c343738cc6)) (q (ReplayFast.packedGroup 6 0x32e00689bb0ff62bcc3f089e1067a05a41658a85075e1f2c713835117e2264c0e381c11182249c45590570c7614dc24e8363032a22ec82783d5062d031e3a48506812700343fd803998b62bca00fc43d0845005603783db061a008c00a808b00720d3411a82e704760e3c1cb8335030a007a01cc015011e0f6c01185ff05ce024c1a780390216031c88a8c0a818f0034037803902162bcc65c89c714dd00e643d8015801a0c341ed80c707220e64065802303e20b440fa87a104be0054037812f15e62b7c65c8a850f92264c982893f067a169c96a8207007104be006830d00460f6c06581f1002a024c0638391069e0b440fa87a104be151c0f3828701e601bc463826506da041c085812f25b615bc31092d7024a25ec65385a4818f0c3401183db019607c400a8093069e0b440fa87a104be079c14380f300de000c0d687ad030e4b6c909818325ae4c1419e80c70a5215bc097859b095e1094365826b024a070c4bd8ca71f8d09ae0068af315da342c56f425f87b613641b280c7260907c6603828d0b75032e065830d07b601bc1a3834d045607c412b8d47260a4cac19e825f09b507c690981f081970c341ed834d004609ac03780cb24260c341ed81f19eaa396a065c30d07b60d3406587a103e208f435c866503964c1495885291b8e1e2a065c30d07b60d3401180cb047a09ae0f68333072e06c498240cb861a0f6c0118f09180e032c1718297071e061413542e387b63c24186802300da09ae00f867d260901be135830d07b60d3403781ef14ae0b9c7aa829700e201b415a830d07b60d3419b8d47040a1e6c32f8a41002e4c1412fc5290f1501be18683db04d60d3403781ed05ce0e1460340f5a54a4c12037c30d07b60e5c135806f04be0ce407a833d0fed03d6037826b04be061459b814307320c341ed8347069a008c047808b046a0b8c11d801f177e1a441ab86cb0df21204006802300060db46ca87cb0662263407a8aba86af1e2c351850906ae151425185be86af14247d8854486730c341ed834d067221ec19b4339861a0f6c1cb8023066606c43fb4337847a0b1437193050a5e4cac958425f801a061459b814307320c341ed8347069a008c4eb836504560f0c1ef8337022a09842ef825e866f008c00187e112621f2c4c688cb0bd109ae1ed830d004609ac2fc838e84d709ac1ed830d00460a349828bc9022216d445e428d980e0a5c03687ac84d70f6c186802305a20a3413542d1a6d60cca135c06f260a003401180f300060cf46958ac9196224444c9406f801a0f6c186802300062bcc168930500de0ccc14681ed067a0d3456580f31bbe3f1a037c3db061a01bc1a68b7b061a0f6c037834d260a0b445778023028609ac173838f030a007c06580bd001a2bcc18689d7150e0f6c1a6823b15d21b54047821d17920cdc22c84810bf601d44a088cd05010cde006830d07b60d1c1a78af30f5e25f446682811b2a511a140c0230006472c55e426b861a0f6c037930505a2005c297852904d60e3c0c282c5166e0a02135d30505a2005c294852f061a0f6c0378f55058a0a02037c3db061a008c135800d01e64c141688af307b60c34011808f0bfe0b9c1418093069e0cdc5c7948f0f5a01bc0c384f106722b2c82991c1025e43fc55e4339801a2bcc01180030b72042c5298a71157a036c206433780460f6c04785ff05060f0c006802307b6023c2ff82e701260d3c0798af303220854990810b025e43fc56591c115790cce1c78697072d0b4e18384cc85a30b440da930485a30f6c186834d260a4cac0d88dc2825b046c09642858e56055c3944281868e0d3411e8d4704ae1e2a137c00d07122bca121cfc7159509060068af31a862b2a114cdd31b01087e14883d725390856006820b98162bca0dfc00d13c22a64576814d029213320d1c5d3090d063e086816119b605c60068ccc82c325f44c38bf3103e32c43c2817c821b2a6c695863281a71b4c1a3834d069e087477540ab8aba331c186808100ca04dc0b0801707ae0d3411d863724a216f204ccaf70aba29cc2e4830d20ee36540858cc70a5e107404080e300ca46340b0863681030c340f88457069901ae3d485a880cf1b3c086406380f20542024c9fb150501061e5903e802723a42f5400d80c601240098333008200341b4808080c7012400987fd0dd63ebc842909300d5004e069804100250126020804901a6004e006801321f20262024c0631f5e1ff402485c700cd01263fe80631f5e38bc382804900cf3fbc0334063808200340098099180a264c45587a321f216a40408013013201040068405121e018c05581710b9e175c25f944a82e31ff4020800d0156004c04c8835244a44e455a41598046000a040c0ab002602646028997125637ec531404d8e3a013438d406984e6082a033c06700d229aa033c06714ca01a60e480411c520032033c0230006019c23180410b3e0032033c01301322984020839b0392389c00640498026010400680ab00ce012455b85c7106a034ca4580130132063c9d9840511810126020800d0092019c00980990b8e20d402b404981561674009809914f22a7c36b8c051326265c4cc885f11ca24ac40f856714c601248cf81bf0979019e020800d0156004c04c806714f212c455a40678026026403387bd17d5019e009809900820034202885d06d2) (ReplayFast.packedGroup 6 0x20e3fb8193078a020c0c74071801a1c2c19e87f7177e488404380170a62139c0884047808a011c0dd83df001a011402384090cc60a146e784c9012a31441cc807115e607c436287ca80e301146e780b70cc601c436584c9012a008c00180a315961e942a8934e81eb08840a740b7808a011c0dd84091b9e198c04a8023112a1bb47ce822508de290c8698f6d0259028e02280470812198c1428dcf00e21b2c6508c5080e302dc35f4047808a373c26486630e5602540188023008e293c17381ed00e2434c62b86cb0dde028c06187a5018f25f461a8e1f0949030e0068af3153207c43628c0481470cf45df8d1d0fed011e0068663012a00c4581928710f21b2c0238af315be2a642588a84808f354454d8ae1155a2a1c7f5877a808b008c3a780450146011c3be896510f2293c7ba40a3808a1ccc04a80310146030c60580c30f8e264c4218c1d1a5a03d2061c00d15e62a64537839f17c5028e0068023000600c404a8733008a028c08b80c313c22bcc56f8a9915ce2b243e3839f0c8e15446d78e271326263443988c5121e07041858f471f8e03ec23386a710ad030e5fa8a9b15c22b2c57485510d9a191c181924c814700340228b330e66025401880c3021e028c573800d008a2a640188adf0e66032c68183e31509028e0b980230006042c345812b0f3e0c04077812f018e173428e87a512fa2f2c5f987c715c2028c55640c7821a008c0018aff08da0d5428e8bf5018e191c570412f8b92039c694412b8d161e842bf8821177e093c9648cdb17ea0d044be89fd15c1043e00680950e6626ec10580311b5e249c4be80931b4625a407acd8114d5030e06189ba81c300345798a99230e29ba063d24d21f6152c55e40c3801a025459980450f361e743358669018e1c8c39980310efe030c31687f70a620f142388111148e16f407080650286061c2cc85e101961a2c28e8355143636ca070c00d01ca03842f040c7821e18bc0aa87f700ca0f14070818e81871c943228733012a00c400b80c3001a2bcc1f0929d0711030e00680170e4a19a4335873300621f1c4c98c1d07c2044494e901b069e049456f8ae71f1a2a12022cb3302562ccc022879d0cd619a439280851bd1011606380450e660254018802300061c34186930507b628d471f8c330efa030c09781570f8e264c6558c1d0f520d3c1a380f31f8e03d20abc0950e6601149828a351866030c71f877f0efa00c45708ae9143e191c683842504de13040288214825f04bc5708acb15d208a47a3412f8e1a2c343e3899319563d1c07acac31b02454a061c3db061a030c297834d068e005c11e834f06ca3d6c10a83990f9d031e0228733012a00c443d80c701ea290c95887f7036206d41868c51123e0d1c1cc834f19b61f3c4be8ae121ca52ec2ee40f5818e03d2066cacb155a3d1c44c89850ef62b82063c77d1c7d0116006836f166605cc39980950062008c001870d15e62b7c3e38993131a265c65588cb125604bc06386450c8e192c5738045159207c42f480cd0dda2aac880905711e50336006904915910116006803115be2ccc011812f018e191c5738645169a03343be804519e2005a097c00d0046000c2a8812b1591031e59980c702574c142e5847f0679031e006809515e61ccc0118e990602000c3e3899712562634465899319560dbc59981730e1a2b240f885e9028602d41ed8e3f072e1df439280c715ce18ec2d084f508ce23ca063c00d15922bcc011800302561afa04ac74b16621fec804874b07ba008c0c883bd057e0ae423c91d30cd233cc92f403180620f6c018812f0e92102432e872902ae025411186a10df60f0204ac0310e9219743948023123614b498240318cba1d24394812f004600c437c869d0936088a018c65d0e921ca40978fb907261b2c32e87490e5200c47dc80c7099204bc9ab87fb0046000c3d2897d17e623342f38551164100c6063865d0e921ca4264812f0046106c3fd809504d63ee40be8183011e022c106891b051e1e2c36581ad0b9200c20d6c02300061e944be8bf3119a30342f3854b180a2af20c1c749025e1974394817d00460cf43fb818312362de20c1c7f70e9204bc32e872902fa09ac2958d9526b22de20becb4d08120a4400b8bbf067a060a04ac17d0fee0f6c0be87f71a7e1d2432e8729025e20ac34e86a1212e1be404a935882fb1d2432e841b0ff6031c394812f00460cf43168291041a246c0be86f9044505f67dc878b0d961e944be8bf3215e05f2063c00d0cba1d240638a6f035a106c3fd81c91c522bca0d6c65d0e921ca401181ad0a0214947dc84ed0df2104a0d6c00d13c219743a48729099219bc011870d046a2bcc0f881ad123a226c73e8905132e094455d40c7801a278432e87490e521324097866f00461c3412f80c7157609ac143823515e607c448e889b120a265c128c25126a90a1e3a4865d0e52097c37c8023050d09ae37c802304d60a1e2808525082613b2135c5cd0f160b8415a82ff00a2131426384711235097e32e87490e52032c0d6c00d155613240118003159215440d68ae71a322e540f84235825e1d243fd935683e300340118003159215442f341ad858a1b8c05b418389ce14ac218412f8e92190a065c00d0046000c55589bb0ff62bcc06587f7260a41dc54c8abb073e1f2c2a58993120a15d42128b790645))) (q (q (ReplayFast.packedGroup 6 0x11be327929726c1115e327876d177904060808016818b15444be80c50e7636ba229c54b242e1f2a012c6d90049114637782330d2900061828000850b102414244378ff610da21dc5e30c3d10c62f18636885b178c30d401d8bc60072211c5e309e105b62f1816c8837178c31840038c0e000a20ac603000504de09b800282bb057400144118c16000a1fdc60f00050fce309800287e317cc001415f82be000a0b2c16500050f962fb800287c3183400143df8c22000a1eec62700050f5627480028783188c00143b589d6000a1d9c4e300050ec62b5800287431594001439d8abe000a1c9c303073906a62a881a8804f009c4d1400180021fb21c5cfa90ea502be2a580ae871319745e8436d8ac224d2081c0ef0205081637d820486d313ec21d43678a960fca1b0c02912c50d5e0778534868303bc30c43398802236219bc11511150cd663f8880866700b42164331805a27e2191d3c10b510c5e2ce83b48627199499242ff861a256a171c6f50eb10b5e3838a2c84fb0d9413e40758aba01d2168c61523bd05be189816e84ab122412a42c18de616a2048c66701210ad61aa808285630d542d4428fa1ca03b2146cfab0b510a2620883fa84fb042c13e40c1a41603041184287968251b2140c601000509f611983f10f3a4c94077426b8c12000a12fc6d31c82118c4bd8ca7232a444c3ba877705c9094637782330ce64d34629841d0f3a040a127c5070896174c4ba8ced166d090e1aa80ec846b170c2938cc3090108c6085822986ca0d22112c79d0cce08ec332820a8443197c3308110842b07241b086411ae20ff2105c11106990036006910e83e3003432c41ed801a0ac20f5c00d274106d60068a44835b00344964169801a05a2044c00d0111063e0068a08800b0034002418b801a45aa0c1c00d12e505f6006845282c300341914157801a09f20aac00d197104e6006949c825f00345d8412d801a501a095c00d0ac504a60068a2a824b00341b6410f801a2a12086c00d15d903de006880081db003457940e1801a2aaa066c00d0bbd02de0068ac88147003455d4095801a29ba041c00d15cd01c60068ade808f003438540458cc62d0a01cc00d00722bcc0068abb001616a438690f90c6638f495a87e30fce14441e2830d008a01f401984b3112e259c3bc804700ba09fc1d7800d13c21f2c7138993131a265c0e48905125629bc402920b0aea2a147c38812808f003487c8633061a1f9c1e28511256a032c4f0819507621f2c7138993132e07241f68887125629bc31d810b24160fa41a68a850dae08743af40459c5a429a01cc00d15e62aec00585a915920ebc0184033a56a144424e40318a921f2c7138993131a07240e0890519562f1460885770b4a4444011c5110575002e006870d0fc2008c0018031012a011c0388039126200cc04189e115e62b7c5738ac91576002c59d80cb016e1094022881a8107008c0018d2b15c22b2c5748abd019a08546c0870700a204a2005c00d0fc224c4011800313c22bcc56f8ae715922aec05b80cb16762aac383804526aa10bc0058929124e32ac5f988cd172e47b44d981f0801700344f0863b1bf614cc537800b00a2243c4f384c0808b24045e58905194e249c4c98b970c7647b423d4033801a00cc4f08af315be2b9c55d8a850da208c2019c02300064b243d2897d130625ec4c28c2f179623346018b51194e24ac64f804515c22b2c5748abd05022a1c0748f47172e03dc838910106be119c0194045a592354201cc04700e2011404a8031007219a439484c90106008c0018d2b15c22b2c5748551269e3602041c00d0cd21ca427384c90042008c0018af315be2b9c56481f10186191c2a8891d11360a145218873132e0c0492a4039801a01c40238045012a00c401c80a3081230cc1ed823d0ac500e604a80831926003401c4083801a008c0018031012a011c038808301c22bcc56f8ac9075e191c2a887cb132632ac4398e0506062aac31983650e0e01442e982c12609038666d897b194e008c0018031012a011c0388083008a038438380510ba603b408787290cd6038c086410f8e0e043c281853c81db1e6c0768729088e043e27685251db904362e980510046000c2ca8597088e187c0c5813901e634ac12140e19a56033668380cc81970ecc1a140b78e7e36bc4c589272259024e7e385510162440443a889b0bd1020e00684bb15cd01c605b808300e2011c04a80310e1a08fc01180031a56279454d8ae115d20c0c1cd86cd0c8e0d548e187a712fa261c6178c35116a233c328881f258634e42a58559040220c429188931142211c16b8da5039246c2041c00d00e2025457989bb016e024c04180ca816f01c4982821f0679020e0068a99180a265c49583e31bf629ba038c045012a008c038808f010602dc1488c870e561cb43348f6d09d902de0188095008e028e00680871962264c4558c1d01462b7c0f58a9881474b249cf4087801a2bcc54d8ae120322a1a041c3e100e30cf43fb8071032600340238045006211c429585270e161cb43c582b5095d01c619e930500e20cf43fb8047012a00c40c980870106170a043c0450f362efc5f38729051214942574083878a042c0438b8b02c20492038c00d067a1fdc1e287ef008e011404a80310f061c2c03884090106042c0c74087801a2a14537835d01c1) (ReplayFast.packedGroup 6 0x1e408786d1219e469462e85ab112623c416a8b690a3e353a03cc0630c660c3400982d30a9202dc03085a901520034041837107c601e407043718026043439c8737182e0dc2169c061015216a4086902f010509362a5902e8153018c009810d00c209342a58649235a152c2d487390e6e192460b857710e624748e58177062221b4054419f8dda11e406d80948153152c439891d1342179c8e587110152053c0cf87ea849b004c08680610b521ce439b8649182e0b4c05b854910e624a44d092b520e209343f142d380c618cc16983c506f70e8403b42d3802601842d4810d05a626843f342ef979630d417742d387421ce439b8c17120a22ac1698371812a0bbe06d835320be37e401781950cfe20442bc42d3927e192486580e104fa043c1039064828b0e8419d819d07ae08947c54063821a0184009830300c605120cec3dd0782005a031c5a90e721cdc3248c1707a6018c3b8877305a602dc2a48873081e22dc5eb889927ca42ac0eb87c1096606741bd42d387963f341b8406387a616a439c87370c92305c1e582d30976153c2a682ef0fd608044d0899f115622d441c90f306f6017c18888f510da018c6a744bb8b5219247c442d38c92305c16943d38b520f2c13c87130b521ce439b864905dd062613e810f031203841e8c6ed08f10dc686489fb012a09f408742ef982e3e243f588111342065448288ab21e619fc4844145821a192439c806100261cdc1818c17021a16a400682d306de51b402b902d07960e6c17889a1133e26942a7854d219217f409788b5125602541f1837501c209dc13c910d0b560512169c54b10e63e2448e83d107a628942f3416d9bf602520aac1b102d9004e3378155014601843998013073a0f843ee801f02620bbc2cc859505a60a0400181b113690bbe2d4863307960434041926d134e207c1cc839d0962108c2c882ef0b92459c04a42ef8b520f2c086808324da269c40f80b7021203842e98095039236741fc8c4306ba0bbc2998f95021d04c61f087dd073a19bc1b884b1084616440c685a90c6612ec09881331db6015c3778cf889770e64020809489630a04a30800288473f744c7948108290dc62d483e10fba0e641ce85990b2a0b4c1f0839d0006050c31983cb0fce267c45a812c85a73f7484684151f62061476d401f87c21f741cc839d0b5219bc975801f012a03d405b826901c2042416585990b2a423422082810006328c86d81368597331c13ac6670cca038a084c10d01060034084887c84d3174c60f40f587c20e7433785c905a22d542c8908d08820a0407183c1011a32046ca408d8cce42e200fc5a9003e0f141e783cd01ea02344d040f587c20e7408680f500ee08c643e808281eb0c34086887d0462020a046c30d06a6045c1f0839d115637c4904808d016e03d4118ccc70cce199409b81bf980e2f2420a40f5821a1924041800d10fa366c4cf80e110721d8422384c90b321c848a88f18811b0e7460b82d101c201dc041800d0d9e469462e929908c101de66387090cce089433283c1026e119200fd03f0b51004e3378155021a01842d487390e6e1ccc00981bf003e0f343f489a5125602346fd85a9079a1fa44cf88cd134e207c41c89a1012a0b2c00b8633021a305c1868139020e01dc1a7835120a20d2c08780b70456154470d8464811b16a41e687e9133e23344d3881f134a24ac41c89a11be218cc0518c17011a37ec04a830d00ee0d3c1a8810f04a2020c03c80e10ba609a41dd83710fb901e66cd86cf016e469410e823080ef22ac3248001142a0c4412d886d106201dc169887280ef01dc3908275106217ac1338872803f06fc33781550146004c03085a9021a1ce439b8649096204343f1899f119a134403c8633182e179c2f5801f0ab2071c07a401f821a134428b87e32602267c29b88cd107203842f385eb0e42151c2a8814304da02dc16892eb08460e543ce811b08da007a258c1bf096112e60e381c1012d12c603085a9021a1ce460b8c450941129618684a4837f01840868739037e1c442d487730ee2305c2f588cd124e1282252c55d15fe042c57c8cc6837f043438880610b521dcc0068771002618cc39c8737182e050c0df83c5079e20ec24f8149113a06540e383ad02ee12942f3891d124222ac40f8de51b4912961868c170a8e15444188cc7016e07441128c06837f16a460b87e7134a24ac2504149869e0d44128810e802701842d48ff500c216a41e5836f021a1ce439b8649182e22d4466814900261c5c25281be802701842d48c17021a1cdc39c8149107223343248012829323340a441bf8bd206fc7c444a58f2e17941bd40138e42179c13c8557002505263b887730e2217ac0a58149012d018633781550e661fec03080a3164e12b459640618cde04340aa806106b602da030c1590a961fec39c87370c92305c399859d0fe21fbc5058bc9002e14a43c386cb094a020c59d80e10e0e043c030849b07b618ca0dfc633061206fa257ce51012901864a087392596249c48781590aa2305c03044a58ff62d5c5a58bc9036e005c411852901c21e1c0c486ef021d126e466849b09a6179a1c6c467085e0e3224dc8cd119e472c18488e883b7064c10c81da890f08643fb4481959603b45e78abc88ff146c2a8846b11be216407d91010bd111e623a8da713a50d6e3fd835b16ad)) (q (ReplayFast.packedGroup 6 0x30c319830d0a0e038408387dd25d611340de80b7030e118c01f85471842043c093821d045106f62ae906c820f03841f0816f1c0a045405b85c9198e042c9b340c381da01c439983cb01862ce41cd807b06ea084c13682c90df6107a061c3cb01da01c460b87330fba0e641ba850704ee0a940708a370a6e128205fc08501da004c038865b0e661b8c34d8445168d02a60708c17016e464c82b88e880bf072404280ed021a00740098071182e0d4c05f8633020e3a6c0548f71078a030c186824b1342267c041800d115620e432781bd1a8a017a0dec4f3081e427a054c08501da02fc319810d002601c40e48c170e66079401b84fd01522ce42a39301001a196c3718fbb1a29041e05f8633002601c445f8bc5018704341258230817f043400e916707960e6c46088bf116a2f148da4085821a1cec39e801300e215c400e8c170e6638ac1d78cb1132626344558bc5010a043c37d887d0106196c5d5909b040a1a6c0fc820f02e6111419680a5109e096a042ccb1131a2f141a8879103f221f484d8082806f0e641d787dd01d900760868797003a02540e480c30b52041c04280570c6602a41838305021e004c0388c17017e00dc1258083037a07961d583ad00bd06f61ae81c9119206f41e68c8b178a2e0c1f486d708c22f9201bc35d0392305c1d782f3196200dc4c9898d13320f3c42f8bc5103e30dc1f483fd0c6a12ca05fc0570c6602540e485a90496003498040a98e6613cc27e84f90e7603b497587dd07c218fc8b685e6810b007404a81e5010a4e540514085802601c40f2827b01861f1407b823f0b52007404a81c90f2e0c040868733075e0c14183835303ce083c1098085078601cc5d5808311920f141c880bf01520182042c1150e761cf404a81c9182e05cc51482e90a4622941ff8da501ca02144618065195603cc08885a5016d079e37d810d0dee426c34e875d010619843c488c905fa0bec1e28073010a301a0f2c0c3003a004c038873301da041c13d85a9012a072437d81e51602409c34e875d01c2020c97587dd07c22ca41db80b704424d9a0f2c09506a61bec086820f0426045459c87dd25d611345d58427010646ec4534107803a1e5c083411d87e60472083c4af0145032609b80028187056400e8095018618ac05140c3812a030c971827a818707240768e27073e0f4a00ec01300e2043460b87330192028c155815905a6007407680150e7a18cc061830b06120e7c1a184cc803b0c0413d815907b608f43d0811525de05bc0f281e70fba0d341cb83bb020e007211ec65b0cbe19849908347069a0d94619823c85a70c042ae85c91b2a41dc085852f067a064c181834d0c660b9c00a8a57198e4bac226868c8557004c03880c901460c0416982ab0aba172408593670f410b4e06480a3002601c43998506855702dc06480a30b521e5c0098071021a03840c38083049609ee18186328497196c3718a77198d061e74f887c8193004c1f280ed05aa16a40c38071021a1ccc169827b053e0aac15782a50192092c607890086370e846f0424b8f2e1ccc2ba84250ab61e5c2bb808324da269c40f831b1ac503262d487970f2a0c0408683c5079a0f3c828920b02160d3c087834d043a2f1c1828307204e020c006842b1202220c2ba80c9049510ae5e28b83129e31e46108721080e063a169c79709fa13fc1698574881f09b4975838e84f709ec2d48797182e1f9c02f89a1120a4f9213dc5a9182e0f2c1e683cf060e0c143cb87950e8e017c4ab93e5111e148c41d849d120209ec267894f0e410f9616a85a90f2e043460b873d060a0c1c6588993131a265c4828bc512564f9495a87e7214e0f343dd42d585aa1f143cb879516ba0f4e00a863285ab061c1ad80ec830f045c0c3801301da02dc3cb830100e21ccc181863305aa23dc37485a905de0f4c1f289a1120a32ac2d0851b0c0a14ea1f2c7e70fc60f1400682eb0dc6426c5cf869087a70c1c18186330dd216a431d8371816e1e5c494892519562f146088fad00450bbe27e84ff0c76320c40d42d5860618cc05b8f83060e0c1407687970026043460b852305aa0eac15582ef0dd216a2177c2e5117e0bbc1e781c107f10bbe42880fb107624e485542e5978a304401942d5982e017c27e842b05a7320c31d405f80be129a0c3c0b70f8a0c0c31983af006200542d440238f2e02dc01185a48153061c0a1801300e2005421d85a9175600340314079801a31ca031c797128a1f8a030c13707ca197c3d0401380f21e5c03186330026043403085a90e721cdc3248c1701520c1418387e71342267c4d38905195637c441c881f0aee0c7c190831b01ba036c1b0875707ea0fdc18882e9032a0cc404a883b10ae225c7f680fb05421b2c8558721016e134c2678407028a12e40419297184104761ef8072815316a40868797182e0c1418383cf079a02a424e819527ca2f2c493907081531dc43f189a1133e241441c93e505d2065444b852304f6133c5b4407980c618cc009810d00c216a439c87370c92305c0548083001a0b4c2a78549016e01e41e283cd079e0c3416a809503920bbc1a980db10ba267c08e8c7905ca03fa16ac10b241641441a6810f069e087436882071776469203cc01305a615342a7810d0c9201842d480630152020c006824d0e72305c93689a1133e24144558df11072) (q (ReplayFast.packedGroup 6 0x25ec5e287e30f8a033c170811701ce11541cc92eb09e6049c21282cb0532097a170c0cf06aa1ea44bd8bc502661f9c1e287e3130e207c4c2892b194e25f44668c35185e43143e280cd22a21644212830d07220e5c1cc92eb07761f4c2798509013a4724603808f05c24fcc3c581b30d960ffc9c386850d0208241ed83290e221e5c2f34133897627ac22a92eb026616542cc80cd211a1184974850905020dfc1c1813719462f2486d82ed1b8e011c3c542ed86ca1362099c4bb08aa4bac27983990f8a033c25f8117026610948468461050205945e480170a2e0b2c12fc2ed270e0d543d48987103e2614495897b194e2f144c18b5112fa30d461793a50d0a144434082af07b60ca443e8797060e2b147d684c0826712fc093c11706aa1ea44bd8591024e04cc1658c0f078a0d2c10e82ed0f522614495897b194e2f144c18b5112fa30bc64f93a5147a1c642888299256a39b412f84b317ba2b94183876289830aec2d244bf819a454423085908977057c23085990b22039c06644738b5202dc319818b060611ca0c6c18d030a16648468002895f1f741dd92eb22a216348e481670a2a137400b83d903710df61be8af0894f42347f8872e89470e7485f82808937126c2ca8ffb0229126e8a8849b031a0ee404e81f28937347c4f7806d03e5121e8a88460890b0e740c6818508db11842cc4423873a108c2ca446597821a22230c0031fba105222ac9eb0fb9108e1ce84b108461642215d057081f12e431e43ff954a2b0c7028ada87f32b8c50f8aea87e3087409486cf18010df61588ae30c9216a42a387a712fa233c1838c2f0eaa2614495897b194e20e45f9870d022a07440e189e907e20df45448d31040e1cdc3428f1107cb41c4506437d993a0c1c57186490b52070c1ce857113d20df40fc86830d0a1cdc05d8aeb1e22381443b437d822a08ac5718755073a16a40e1879f0f3607dc13683e506fa285c1a643f192d62c5457b43e58c920e7408a81d113d205bc3ee87330e3e13340b989ea87b72aa44ee858081d71a6c35086cb03f203aa1e1c073167216540c687dc84ef0f2c3f58277133e09cc41c8de6876f1b8c65f43a791d60e421cfc43d09090dde1ea828086bb004c08680e100e2028c0b088fb02c50d0e322872a867b1c7c38e877109a90cde0af832d19ca04da196c3b50cd21ca2187d269161635ca185c65b1ca90c265cc8f4a85e71ca477383b300e50bbe5d7863a85d3191c04142d58cb633c2169c3b305010b260af8002855715443f185111f5a4764875830e83471c041c3805103450a9600a8a9a853b4bac1c84297826e1052144c6cf01c10a0e371865b034e0b146e382890f1509de2a583cb0fd6267c46683670935094e0a18394849b0e8466342298cb61b8c58741f1884a156a0b8c0ef03e2528a0b4c5c51b2a11b419b407b8fba235c2cc405f82d241da00ec0e1176a02da009c10d00f6020c327805f0b52056400e801300e2047c0d280ed02e202dc2a8937282e3017c2d48013023e007403d873300e20694076801502e21bec04280bf01de04444eb833d20ee0a0a0b8c0ed0c6630144c9885f073e043c1a8879103f22c0437b80e101de076c04a8171024a336451041db9b2a524483b41a58ff62d842568e6a823f043403d80830c9e017c2d48159003a004c08f80ed06b60546051854b010602dc09792f5053a24a446d863b08c611a41b4411f803a017c2d4807b02b2028c08680830c9e0ebc229407b802601c432d87330dc6426c10b869b058a041c293807a820f277c3c58253178d03660ed848680f7128c67b405f81b2004c03886e30cb6043400e805f00f618cc08f81070a8e26040d2414584d6105428285f0820f047c083890102a226844cf8873119a1c5403886e3028a028a0a8c107120201c437180a30fc61c3c38888751136051669285e7028a025208fc0a3182e02dc2a482ef020e2404492881b02a2047c31d908f0fc614441f4848b0e1e236a083cbc510e21c3c3f1407b820e01ea0f3cbe91bc2369c2db8f0882a3305c51d80b6820f004c03882eb01b3017c05187e1003a004c038810d0e66020c08381e702a2030c11480f701b208f617d823c81b3028c3f0800d021a020c061807103ce08a407682770df603dc3c482fd052e09341cc80d9078a0c3490582839c56025213bc0710df602fa126c3af01b20f1470c423d8df61e22114c3a103ca1bec05f81c1033a0bec107822907e60f7c3ea807304260a0c16442298fba000c97585010f15083e1f881370fba197c5b892ea83831bec05f818302be04dc32f84130d360814287828083071bec20a826b07e60f7c20984ef00e6149417e83a682a318cc009801d00be041c0f3823f021a020c327800d0fc2028c60b8e75079626844cf89a7214a21cc45a881f03061f141cd854f06ea0ddc13b82a504f220442d5889d12ae21ac17b874707f2016c0e0815083cf0434041824d0145041e041805f0146043400e801300e201ec31980c3049a0e841868cc708aa197c1108137020e10541e0819d02724cfa083c061020e3dba030c3a1061a331c22a806101e211940ce91a904d611c452541e5a5ce1f64083c3df25d5030ea3980b6817f19845be40858cbe111434d405f8026043400e808500be02fc041800d10fa2694495899f116a26846f88cab0c9e025407680710e66) (ReplayFast.packedGroup 6 0x25ec5e284090fce168c1e287d50d8d023e1aa80670e9600643d4897b130a2f1449587e7078a1b9c97581270236010c1a68347024a096412b82ee8103071436c81c9221a00cc04f819505b2082474d8d8480cf019c00c808f01321724663907715fe042c297841d0862020409c81ca8133019c0478019012a07246468cc7061a043443e80830cca199c0668111265610c43f383c501e1023e1aa8bb90032023c2e487e7078a331c83b8aff094a4d92047c35500ce00643d4897b178a1f9c1e28cc70132023c8a881b10862145c08080f504c504066d18a6081eb0d543d48985137225ec5e2851112561b6482b8101198e0c341aa87a912f62f143f383c50b2a03d42d88347069a08cc092408f861a0e5c0fa932b180e023c21840998032019c1aa87a912f62f143f187e7078a331c1868985137214444958709053239b49bc86d920ae026407a8101967218f414f84b881eb0d543d4897b178a1f8c9bc86450fce0f144c3881f130a24ac4be88cd185e1f142cc8425082e33a4340866d04120f6c38881f51b8217aa04cc30d22a202641cb81f5180d03c61a384510249033666387090cca0f5c1ec8111262e170a050c4d30d3d02661869151011e0f5c078822516860eec8e485c280cf00643e280670b5202366d1809880cf00641f0801d033a0284046807100ce2694495816d07c22d54073845501ea4baa055c49709263e12033c7e30fce019c00640a187c20a4492f874b07664bb2046c01907c200741e0808d0b2a16642d8908d059227ac97480aa811b00641f080a10b9206f4073845525d61104071808d03b502861f0801d06aa1ea44bd8bc50fce0f140ce83c122a2118400185910b620c346638077267a0204210817080cf0f141128cc6803b128c20a82810b92454484681ac8033006400e8067012f16a41588c9d153a2b8c66d839b12fa06bc0504067803a0064033874b012e02dc319830307360f2c7de8ba3133e39cc1a1409780ce1d2c00e801906aa1ea44be897b130a30d45e28ca71256460c3f187e7293e514c16f9057019a06bc193832b073205fc3ee8b39214e066c14f8096819b0c043cb85f506062cfca2c4067803a006423983550f5225f44bd8985185e30d45e2892b23061f8c3f3942b0a221dc4a4f94530db21d54215406586ca094200ec01907c2019400e85a913d20ac464e8a9d15e22b8c5578acd19b60e6c32486d912f225f44c28bdd249a30bc61a88b516a624ac21285551a721a04100873720e20e4a032c3e100321d2c3ee8ef5031a0ef415c84a70b32164425880cd076a038c33589da803b0f8400c8423019a007407080b700e218cc1cd83cb1f7a04244cf8131116a27ac09680e7028611b200ec01907c2108c06683550f5225f44bd8c2f178a00742cc8425211a118414081b109b651b43f3852f0ce6514c02b84291d2a00f4342401d86aa0f84211858d01ce27aca3682751da219da00cc01907c22ce400e80650b522abc5668cdb12f6329c7028b1915d5019659c83e1003e038405b8551061a2cfc7ab802381060f14657401f96720ee41aa8bb90fce0f14363401d80322ce414f83e1003a16a44f482b115e22b8c5578acd19b6192436c8551030225f44c28305060e23344958c890bce18f40ba84cc803b00640b786150c2e0f8400f80e1016e01c40c5855102120c3466386651fe2029400e8597019a045c9908065028617a448e88cd195621cc493899f08be03a4011401d8596025400e81c91799007e00c83e116720ee414f857106aa1ea45dc897d130a1f8c3f38c35119a24ac1e2801f022e0c341c881430bd217ac3cb85590aa2155c2908ba915422b0c04f905700021a7a00fc35517721f9c1e287a9130a24ac4be88cd124615442f4814317f900768a889910e85006600f874b0fba0e6497583bb017a006407085a9016e01c42a88101019e1664212908d10c6020c7028caf0c8e32b4033801d121e0f3c1e681dd17420c844064101816e1544070830d167e020c7028caf0c8e32b4033801d121e0f3c1e681dd174230d41a88de4803302f420d83550f5225ec6538019155e2b347028f1b15d500661aa87a912f62f143f383c51982049c08d80190b2a1664066908d0a1220244318291070a120c03285310201006666080e30031049e33484e10e510066066801922a226448e4859103724234284880910c60a440b540bd87660cdc001401f824e03842d480b700e2042400f841b061a331c3328667017a16542cc80cd211a3fc452393210a121f74032837f028d02f666386670cca0c34165863901ca02f404a89eb006e40fc1e2834d0476301a00fc12700e212ec4f5801e824f0d543d4897d12f626146178ca71256049c4f48af115c62abc56686490db21d5409990571f8e15440c09193016247ac1f24133824e2bc41aa87a912fa30bc5718aaf0db21d5456689e9130a24ac4bd8ca7186a15c425d845507324bac2798133019e165406681170002464c8389111141904ce57183291bca1e5c54480bb1a322baa093c3550f52261c40f8985125625ec6538bc512fa30bc3e2813308361f8c3f383c5024e16542cc80cd084a423408b82e10fba0e6497584f3088214240a383ff270e0a64736825f04aa1a1434082af06420f6c0c0887d1589051e1868cc70cce072c990834d04761af40a342e1948e331a093c3550f52))))) (q (q (q (ReplayFast.packedGroup 6 0x3ef41e78a8f294e007c24f81170ba6215488985950bde07440714047967e03bc1da839e80870f8421185d3003f3ef4766401d800212242b8801f073a157408a801d0b522b3466d897d12f62614653892b00862bc43a58408803b007c08a879b003a0004244801f006e01c460b839d022a07443cf85470f3615c4009810d0316011c041800d10fa40bc4d0899f060e24fc41c8e0d0e3a1c6c087826d09a608ac0fb852303f223443fc40478002007c08a879b04722c0a01bc39d022a07442a3835503861ea44be897b119a2f146538c110a221f8c7d68f471f8e12cc24f809d11121a7c46e80b108d61aac467401f8f8a007c2d4808d003e0ac4571806b130a24ac4bd8ca712fa00042448571159a00dc2a88f4700862bc41868f1b15d62e5c2338647056201ac4c2892b12fa23344bd85a913d212248f5887101420c1c023869f14e623e40e494412481010e2d48f470aa2233457189e90c9247ac467830700862bac5cb84670d3e148c47c88d10c7610e429d873707f1010e4f486a511f900de1f080472261007e000803705a21714975801f0e960f0c14582ff0086313a022c7e7078a1b9a00fc001006e0b4497585c5003e01c4009810d031601144d0899f127e20e41868cc72646020c0068e0d0e3a043c13683e3072a0bfc8a884710b2a165c5c8816f11c1011643e80832646331a01bc01f00e2305c00080b7008a006420d85510e9601b44d0899f134e32ac8f888cd103e0c3478d80830c8e02840238037012a0be47b88f47079a17ba050c7db16721f542f4828b04a501b63ed874b0fce3fec1e2830d0dce3d5c97583bb0faa1ac407a81f2808b007c05b8071000204340c580451342267c466806d0aa247c4439830701420f341e785e709a613440c740a1808a268408680b700da1544439830723e2269c40f899f107224fc0098c1706de12242b880a1001a1c7438d84d30b56148c44988d10542296c343831d06320fd2050c045134202dc036855123e2267c4668cab09121a942a88c1711fa3d1a036c9a512560f84023816c808b043405b8c170a221f9c3f192b5078a00343b884b3093e0c3466386650cce215402280a50aa2028448780679e8e3f1c22c80f301f619cc1a381170249007e1aa8bb90002007c16892eb0b8a1f9c1e280670d8e011c24d406785a24bac2e2830d198e0e3c0fa81f300da019c3368bef06d9019e0f18ba4803f019c1aa80010912106c3d4897b178a1f9c3f180f1003e011c24d874b0fba4bac1dd80f5888e150c0e784af0b3103c616f87a9130a24ac4bd8bc512fa30d407889cd158e2b0c79592b50ee22b14259849f198e199433380a501421e5c41882010c7a0fac19340a1919a47ac05085e681e30b7c6538bc5119a15447a38f391822127c46e809d23b21a943559379058e47ac2f7409d880e179a04bc6470bdd019e00083e10032011c03385c52322121c2ca406780020d543d4897b178a0c346e58044808f174c134859525d6039c22a404580320f8402292eb0776111c134859922a202740df404587c211540af8390804701f4806401987c21d2c3ee80bd25d50006000839d0032025c2ae85470046038405b86330796015c65780830dde2c72011c39d022a0d540e187a912f62f1465387e71e8e527c22c846321b6522a00cc001022a1e6c00c85a915c62abc36c837d003b0a4c34c401980020454010855d0a8e006407080b7003a0d3c1a8810f09b2040c011401d803201c4000855d016e038408a816f073a151c862801d134232ac7a38d1908b2436c041401d8aba02dc1ce81150f361f8c3f38ffb078a004c0068a771e12069c365877d01e6043c01b8fc7040e17744874019800204541ce83550f5225ec5e287e7078a070c6538fc701e63d1c22c8985125605bc3cf945d069a436c86281ef04561f4c0238dc705dd000600c8067000216a41588c9d153a2b8c035897d130a30d44958d39035e03d4898400180ce006400e804501c201c43198001069e0d441a9810f012a09f42e48aff021641d404184590a5e10c47de86cf0c8e06dc4d08afd0695000607080010c65020613e809480030f2c18185711f9e4f8c7de8057012a26844d289a70b922bfc13e88ab1be224ac40f845901060a9c82b8c3b0d9e191c8bd8001027901160338355008a3f0c54540458032019c00e83550f5225f44bd8985185e2f144958fbd20ae270454986d9019a2a5c0408a5f0b922bfc83a852f008a10c40459165149a1e82040c7a912f62f147de89c1130a24ac82b8987103e25f461a8081060e06bc25b40cd8a221f8c3aa8771081d0076033801901ea007404a93e30c6500761aa801900ce1ea44c3881f130a24ac4bd8bc507c2007406680f51f7a03c452f40f587c22d540de908d096103c68b283e103921d2c19687dd01de04441cc8b3f07ee08541e28d47008d03361aa819d07c2108c2d885af0f5225ec5e2946d0fce0f140d9406780ce16a400c80998f8a0232047ccc70cce0332033c01900ce023c0388099198e3c6c33481da813303842ce809506a607246638f1b00861914334866b01060294367917b191a0c340e4874b0fb614443f392b5093e0f1442a86e7069a0d1c07f92eb0faa049412c82570f1614cc28486410b3224a4067848c811f019c3a580190b3a0d5404785c901321b2c28e82cf1302116a04cc7db0f4e) (ReplayFast.packedGroup 6 0x470c04280a512fa260c4c38c35116a19445a8881f1a72014c0fc80f915e225bc2378457093e01f442585ab114a010c0ff928a81230d545db8001178a329c7de946d152a2a2c32e8e05050e2a3c5258d952685023601b80010eb6007c1aa866f07c20e743ee83991dea1ea44be8983130e023461a88b516a2207c5578a9d27f6327457586d31a7230ec11f86fb0cee07e407c848508c22bc4039814308de115c14f8379093e0754941408d803e00dc1f080010eb61f741cc808d1dea1f5c4bd8bc501220f740ce83c128da34fc2a293c90cba1cac196820d05ce1e2c37d812a81230e7420a8281030a1252046c3550f5225f44c1897b130e30d45a88bc5194e207c3ab8fbd152a2a2c5478d350da63c0c2318d19232e464c3c985550eea1acc15d9299066900de000875b003e0d543b38037089639f437c850716021e6c3ce865f0cc21ea44be8c35084e2ce400387d5056e04943488395248e523c1a4403780020d5400f8037011a026400083550f5225ec5e2875b0fce02441e2865d008b01147fd872b1dce4bac1dd838101390246048803700020d5400f808d0aba16743f392b50fc6144463c887d078a39b424f830d198e390442a91610c8a197c1108985014a076c614892b01fe21a453681210c82123c0694091806e00041aa801f011a15743ad8aa70f5225ec4c28987178a24ac40f87e7256a1f8c2889057078a0c346638c950cbe088480d829903b60d340928a6b04b2071410a83ab1a3502363ad87a912fa25ec61a8bc5194e023404880970cba1d6c3f380451ff60f141cc83b925d60eec28c809d99f63d7437d8690812302343d4897b194e2f143b38aeb13b22a9c56292b50fc601147fd855121d6464c28892eb0faa045424f844d00da19da046c7a912f6329c5e2808d012221f404bcaaf1c0a2b32048cac71c0a2aa2046c7a9130a24ac4bd8ca7178a25f461a8aeb13b22b945538ac5256a1f8c3b8905720e2464c2888d1b093e0a7c1d58b390fba4bac226806d064e2f740fc92ee80db0c1435a406b8aba331a01bc0010eb6007c1aa83e1073a1f741cc92eb089a16640678d9901d607e432f86610eba1bec0b8401f80020e1c3ad8bab204e1b8c32d86c10d7e3f64083401d849600060008159003a007c60b80710c660c0c01b80830c8e1fec005835b164e004c08680b7095a154459688cf10e621bc4f5890f124e22dc4a98b4502e63d1c5cb8053009a1dbc35484b323e61d5440281d680a7052c9f340378002007c01b800b031500de01b88c10002007c00e8633073601c43fd800b0fe22d5c5938a0b00260f142568f71165a02544818b5509b610dc294810f0422483407040378002007c00e863300e230d44fd8437021d007e000800b0002007c00e835502b215c41ad8036803f007c1aa801d0002002c9c387a912fa30d48c1805307362e3418181590ae230d446785871a720ca42ac8557040220c4353884d00861ea4450839b130e207c6d24053a70e056454a86cd0f4e25f402988cf0aa20d6c5474053952e1b343d3897d185e1d544c3881f130a24ac4bd8ca713062d4446681590f2e0c1418387fb06b62c9c54783991e8e3f1c838846f099a17b42f74047840220c435388a1109a3694021c1c70159007e000800b0002036400e8355000205642b887a912f6329c01b801f0042199c9a381c30cce05647a384591b5100de3d4897d186a460c4c2892b12f6329c5618a9315ba41c42a883031a720e6c5978b53065207648888523108e0af200fc11506aa1ea44be8c35003a00040ac87fb16ae10dc3f881930a5e14a418a82110f420ea401e8665014a007c19f8a8e803f0d543d4897d186a460c4c2892b12f6329c617855123d6233c1818a8b152e41c48c990570eaa283200ed2e30003000400e801f0b520ac464e8a9d15c601ac4be8c351a7200dc0d7839c806f32741588a9d073601ac4be8c350652033c2d48d39130a24ac0d783e11e0e165200fc01d0002122400f839d0aba045401b80710c6611cc05b83cb0606015c5d1864701061bd41168878803f0074000801f00e218cc1e580430fce26844d388ab103e27ec8b3810f07c60252021c01f003a18cc1cd83cb060601c400080b700ae3ef481f899f012a22d40968143008611cc5d186470106056c59f40438ba60f842118003082a0f5426d85a703562c1200fc001003a007c02183550ae2011c4d0899f134e22ac60e88b5103e460c3d38d2d00a60c0c1e5839b1a724524454832906ea07540a682cd2362211c447852320e60a8a029ca9314be47843668a75020a2a52023c001003a007c02183550fce3ef4a29804728da2a5436691650f4e25f46178da314be0f8c0b48b131d2a2712023cba51c9a11d486593230226436c69984310222014c7bd40438086000400f85c507c2165400e8047134222ac60e83550f4e033c00083e1232210f400e8d2d1ce22a4c52f91e10d9a038c53a80911529011e0ce83e1232210f42e2859508461f9c1e2844f0792011c8b285b9267a05c2021c001003e0f842e28595082a41d48a8401f86aa007400084890f5225f44bd8c35178a329c00f87e70fc6460ca2982df119a3ef495a8a8f1e8e15448f5809d012e0aaa00fc3550f5225f461a801d12f62f141f091830002329c4c2892b0086260c5a887e728a6011ca4586cd0c8e1d2c19687e70a22)) (q (ReplayFast.packedGroup 6 0x4f941838161066202540cf83531e9d003e35285a900e2000405180b7001e243c4cf8fad215645a43f18fbd0fce144422c87710c660f141b181490ce60c340788857021e045c07d84e5014e2f52007c0b71f06305c6178bcb186a20e446791eb01223f6c183842f086a15cc198806d001e1b7c291869f0d0623c44a6887f0dc20cf41a882f504e2189411380db24d60dc412489131822220a05cd0cb04fa03840b1810e80cb019457180cd0646360405c40cd8002019455f8ae315e227a44be8bcb186a0d54016806b051a1b3405cc0bb15d502a64c28c2912fa30d45e580db004a013a035cc2f00d61d545e58649175a20444678307066215e4190937e813b179c31d840309a212441b4406580ca336a044c54b0fc61f9c95a8fbd0ee20fb404f863d183224a4493890500cf23342bb814123950196032897b178a1f8c4be88cd1796000495a8fbd00ce2ad456e854b0ee202a42bb406792f62f1403292b50002019c55c854b106620da033c97b178a1f8c4be88cd0d921dc447b806706ce2614495897d17963b94a52406792f62f1495a85110fc61dc41b1885710fa19247de87e7078a26144958ca712fa30bc00089c9156e2a34186806718f60724531827d07a22a7c01e90570199019e5588551253e019a032ccdb00ca25ec5e2881901e616744bd8bc500ca00049c3808928da02745728d350d9a27744c2892b20e23ef44c3897d256a31e41b1849f06aa21b442b8e67175a054c07e880b017208242d5842f19d103ce4bd8bc500ca00049c3808928da02745728d35130a24ac653897d17962b1c8e2854908923aa47ed80d3a56a233c1f480b10c82072415d409d930a24ac838830d12f62f144be8c2f10fa1f9c3f192b513b20f1441d809d00d6399c964920b14d502765e287e30ee221f44ec92b50a2241c46538bcb185e2b1414a85490139022655c8ab508322ada032ccdb01a6019456e800112f62f147de87e70fc6144495a8a93078a1dc41bd835512f62f147de8a93061a26144959071194e25f461a89d5158603cc76190ab022e116415d86730012209453f82031015019666d80d312f626145e28c291f7a01941d080010fce0f14044819d047608941898b2316d501964bd86a500ca2b1c5e287e30a224ad45ce802280cb25f45e580a5130a24ac838897b178a3ef46538c2f0c921f9c3f18511256a0f143b8883b06c6215c1aa806501e60c0418692c7151d0196324811701ea01ac36d806514f503d685592c7016203ea079c97b194e03c47338a6481e342ac8b480f308b20d1c3398124813b233c7ed80b1013a0aec69181c901d70fa432040d380022ae455a80d301d6268460e8d2d1aee298c13e8a7881d70e840008fbd0fce2a34071c3c500ed034e66d800115622ad44be897b130a30bc5e28ca712563ef43f18511256a1f9c546877110760d8c1e288f710ae034c18686d90db6529453c84f304664bac1d340d38ee2272435287550c7642bc88984590ce629e4a2f87b926fe016c24583388113023c044827d2196010a044c08901e62cd2035cd6500d503261ef82d2815b028c05b85491ca206a42728435007500b690293e480571d443958729133a4d648a14029805a00a401592228153472c22e809e814b30244e640a1a5ce07941f98bfa813b1ce41728194813308244d44097821a193c0098c1704ed02466178bcb119e530c343408d86060e6c8e38d38810b0c1c19894c30d0901ee1af8c6280d71d540ca40458a964f92021c29b152d00fe37781e0806f30bc5e588cf29862e0200ec54b1fb500661d88296800f2d2c17181930a820842000c001034a000400c80070ea23192003c007021a001c0008019070e020c2d4875b0a0e02540e48c8d10f9006600385a9000200dc3a8865d003218cc181839b07963ef44cf88b5255d006600080370cba01ac00385a9006e0064000801d010619743a880e1016e118c702876919560f144d0804480330e7400c4037800e16a4009810d006e18cc18183cb007e020c0068e750c9e0bc482089a110e6050c26485470bca0f84001403f800e00dc31985a90002196c01f804306a20bac08740438cb61d6c5d590270dc607e4678854500830f2c1cd830313864bc201fc0070b5200dc31983cb07360c0c08680010fce01044d0899f134a025465588b5125604b41ba814304e609e405483e1073a11842cc80e7142500de00385a9021a004c07080010eb60074041800d0c9e00dc43e89a1133e37c441c871b099200fc2ae80070106193c000810f0dae1abc22c830d1b2a294c5ac8125098500fe00385a900020074006810d010603843ad887d134a24ac01b86fb010a076c0b64037821a193c00980b710fa061c4d0899f0a8e15446f8883907c2326401f871b0d96043c2648085017e032200fc303074605ec1944007800e000400f8b611cd61d6c59c82c31601007e0038001003e00dc3fd8b611cd6313459c86150fe9007e003801f008605641aa80010ff62d84735875b16ae2ce430b841f05860afc37b815516c6136c36586fb00f615f42c1858480f703bc8b0817128e1010e000865b000e00dc3fd8bab076d00de3ad8000803f4b8c003c0010eb600dc00f844b1cfa141c580879b00f6001c02b9342803f00dc000875b003e0d542b8808d012227a45578a9d27f6327457586d3073608fc37d80bf1c82) (ReplayFast.packedGroup 6 0x28c03880610c660f2c18190c9012a018c1a8810f123e020c3f3864713422694097893f12560f8c070815720ae1b3c838868501321a02031c0610c660e6c18185a907961c3403180830fce191c4d0899f134e24144558873116a207c01682a7064e153c347406380c2018c3194077801e018438680010f8a01dc4f48abf15c62a7416080630f4a2bac4be8983185e2f2c61a8ba706aa4fec64e858720be0e6c19489ad01aa245c4d48fdb1262012c1f18aae80ef003c0308001246e0f2ca2983cd079e270454683550f5201a44be8a95179630d400cc02d0c8e1b343d4897b178a25f46178c79175a006424f880b00da08243b2406980c21d2c031832d01de2cfc1d083b1000a116486d4063923e015a030c74b066e01841ef83b3017a2dbc1d8406182ce0c3497589ef07220e541d883d90516005c03983d507e60b22020c0c9082a0fcc03940198c8e1b343d4897b178a25f463c8bad249a204c259400f80c2043400080a30b52305c00c854b001e020c006887d012e40bc4cf809d134900ee49580e8801f018400080a30032152c2d4800f0eb6394404a810d204e1b8c2ad81f9084a15d44808bcb1196249c2f3863b09a214cc01d80b705aa09f40878351008218cc186813903cd0066030810d0b5200040518c17001e19bc00c863307960c0c1cd90c9012a018c041805724da030c4d0899f134a0f8c45590a5116a24ac070837520e2415c13c806880c716a404880b700ae07f44bb401980c204342d48001023e028c007866f00ee020c00680190c9e02dc43e85491342267c0c38cad120a20e438d8b7710350186030800f0eb6000403180a1157e2bc466d854b12fa2f2c2ba84250ab62bac64e896e8143018c030800f0eb600040328cdb0a9625f44bd8bcb178a15d40f8946c80cb3f14546406399b6018c0328aeb00c2000455f854b15e227a41b7897d130a25bc04ec92b01d20206466854b0bce019c269806d10d50196030800100c62afc2a580a1001d018e1b78061001e19bc032806301022b946ee80898fce1bfc95a8c1900ce249c4be863d07da1ea2033c54b1796019a040c54b010226844cf89a5120a3074466892b0aea02743d240818fc614443b892b5011212cc3d4840d183225f40a08b0880cb00040318b751c15018e186800f0eb60004371865b0ab60d543d4897b178a1f9c1e28f8b050501860308af100c650fca158197152d018e007806301220062031c36f00c2000455c8af113ba003c563807715ca0d543d48bcf1f0625f44bd898508d2119c2318c35178a24ac5548d3501d20194259849f150622440368cbd04fe3e1c4054061810201843278063001e02945758a952916065ca3640a58f2602863ad855b084a0d545b2408180c2191412680610c9e003c03b8aeb00c2193c007807713b22b1432a86570f2a018c1aa87a923823e0c4be897b186a2f145ce92b50a220cd440582bb07564a6a030c063001e0204050809100322a741aa8c9d27f601843d4839b0df606744be8db505f608bc61a8a731a720d9479140a18102018c56680a10102018c0528aeb159a27a400783550f5225f44c1897b130a2f2c61a8b51194e24ac0168449179e3aa42338aaf00ca2a2436a92cb01d212cc24f806d197a075c4028b6680cb1be43ad80bf00ca0ec4995820f09b61504296878b00060bf408e40a5959a003c03b80a1993a0d549634081801e020404883550f5225ec5e2801928d901861d0800f0eb61bec030879d01de1a6c2218413040a0fcc14040618742003c3ad81830df6024400c91610f42197c110823502ba1e2c17e8edb00e60f7c3ee4019874245841868cc70cbe088409b8061003206741eb933e80c302843ea806081230e8418d822901de0f740898bf88103018c007800101020d543d4897d179602944bd8ca7178a144443e87e3256a2b1414a8771258e2f3c05882bb09660c1406d87e4810300041aa87a912f62f1403b8fbd162e001203bc65b0dc6331c7cd83b080cb1d6c0e086fb017e0ec2031c001157e003c0318ab706aa47343d440638002409c371865b03f20d543d4897d12f630d46538d39151a0c34663831b0a8e0ec45588e891b4d003e03280010146003c2d4810d00e2062c08f80770a96043460b8083001a21f48178d0900c626844cf89a5015e02d4482883912563f6c2ba83bf1bce03a431d842f08f6077c138818e80ef000405180710a9616a460b86a51ca202540c480b7035245a404980771342267c48291f1119a3b9447e4077a56a1f8c28887710159003e03285a9001e020c038810d0002047c05180770f2e153c0618081012a21f44d089a5127e24ac7069071021e245c1f182888103305c0e4835301b621f462189a1133e24fc482885f115618a409180ab009d01de03285a9001e0034041807103160434000811f014601dc1d08081012a02441e0887d205e2684180893f018238340874091821641d42e185cd08b23aac0704081982e036c43e89a1133e241442f88ab012218a421a804e80ef305c05b80c3126e21f465680b11342267c4828cab10723f6c8b48de70e36119c0ef8236801f019400080a3001e151c2a480b7010218cc04783c1027201da040c5a90796015c8648080801f01940c5810d0002047c2d4800f0742029c4cf8fbd0fce038c31940a780e2028c6178bcb186a233c8f580910172))) (q (q (ReplayFast.packedGroup 6 0x457b8a891c864782014c02d1b62000401686a5003215c44f2828f150e52ec13787a708ca1e4c3ca86490c9a192c4be897b06b230bc61a88cd0bba0e640bf8037010e161c0ca825b061a148c46a80d11e1a29c40148acb03860cec6ca847d1eb610c201bc4f70bcd00b601680110e7e3a5c36d803d0ce21ea44de836b033229ea016c001051e52ec3d3808712fa260c4bd8985130e30bc4668c03178a24ac40f8037006241c4016403789fe13e434287930bcd00c60008a87051e1ccc14f87391ac64b0410d8aef078a087402a86630d864864095402d800227944d486c9032900a66538bc50aa21f9c3f18fad08be0b7c01140198002006407680a30072004c0c5802902b2018c4014029800200640768cb1131a2f1401c810d0b5208c4000801901da028c6588993120a3cb404a893f0072043400983af00e200a40708ee5004a0e8405c4029800203b40518cb11326241479680950dda11e4012c0010b5203b401880b6803300040f583550002009c00c87a912fa2fcc65880010f52260c5d3897d186a2f2c61789e5155a256436c802d175a012c0128fdb006e1e54325858706c100661aa800103d6000400c80279a562b8200cc0010f5225f45f9801902b2002c2a58cb10932233c00a804c80331ea44be8bf3004e32c400087a912f62f144be8c351796279457b8ae91a6a4ad400c4027a22a000435287a9130a30a44be8c35179612244f28029004e00ec11f8105009e29c2014c00113ca1bb43d48985125625f45e5897b09121e543cb8fdb00ca0dac23c802914e21b6c054406580022bdc6538bc5159601fc2888b9d01a50136000830315361034008831f0f9d00ee0008af70f5225ec6538bc512fa5074565807f090214448f588cf173a3eb4205833509c9009e00087a912fa30d45d4898318062f2c1478a8729762eb41ac8327013637e43ff882501ba192c7ed8865004e0aa41b0402980021e5c3ca87a912fa30d45e58c2f0052013401d8aee80c7000418183d280a70d4c04a404d985e2f2c5f98bad119e47b47a5808480930004121404582be2ccc19b4043802236c2020c6d10dba020c70480e080774f94035402b8ee21c6200ec5590cf213342f5400f9e622f3a003c3a1033a00161bb841502ca005a000c007000a39ac5b0819102b2000421686e91de9001e0038001014600140ac802b124e03a4487800b021a047c038800f0106191c2a58c1706b602dc3749233172e024c7e3863305760c0c1cd801d05be12d2015c007000a002c086800f0106056400086e904f607b2007c00502b2001c00080a30a9601c43fd800b1696282c7288095001e249c31d853301b210dc05b810f04220d72007c1590a962f2c4668ee50aee472c07080cf02864a4c3cd879d0cce19942544007800a05641aa80070f5225f45e5800f1726152c4c2892b12f600ac56d80e900162b749c38b2f010225ba015c00f06aa001c3d4897b194e25f40028bcb02b201145c9854b00160d6c72b86e9119e0c0c18385f5152a3b941c68178801f000400287e1001e0d6c498400f800e000450883550f5225ec00286e9165e2a32003c355000a056400086a5007600ac00387a9081a25f44bd898501b62f2c4668ca7125629a4074800f158609f45cd4007805600141aa81590ff6002c21b8e3f000e00f43d5897d17962e4c022803d0f5625f461a804300d60122015c001000a00ec0158ab480771f8406c8930805700041aa87a912f600143fd800b1c7e2ae40f48a8c803b0c0c2a58c17025e21c445b89531202014c022804c801f15d42bb8f471f8e18ec2868f110c0a11fa002c001001e001401580a30b52007403880411f7a00ec31940418cba152c3a589a1133e241446685750bce1094264869b0df60aca01dc65d0e961f9c1e2806300ed00762a585a9182e1c34020801d0c66015c7de8303123e267c17488ce803b0dbc186801d133e269401d8064803b0dbc2a592b50a221f9c03288c1124e429c31e863b00660fbc1f4805d003a240408c83ed0af501965e590ef00c901062a58ee51202241c5e58bc5168a249c95a8511214e18f482b88370972191c3678209170100ae1aa8005001e1d2c00087a912fa2f2c0208abf0a9615d421280670cba1a6c37c802a80cf0d543d4897d17962afc2a58575081a03544c2892b01d227a461a8ae3129234e4032cbcb0a9615d421791eb1432019a020c00106aa1ea44bd8bc5000a003c3a5870d008219743f383c500c601dc030806480ef0c34142829c80c7197409a8f5d00571bec015404186aa1ea44bd8bc50fc614443f38985125625f44668c350e1a4ad47de8041156a429c6d1863d013e008c0e383eb18322124366864700c61e5c7e0832880c717a4133924c80c3152c4be897b130a066c5e588cd178a20dc49584770aea179c2888c790806135a020c54b12f6066c5e28089106d0016007800100c601840208057000a18ca020c077012219743a586fb017e3b8407c869b076204d43948213087e08141ea83f302ba1f74020888500d30d0426d40058002003c031806106aa01dc04887a9130a24ac4bd8ca7178a25f461a8bcb153a01a40748a951a6a0012048c3a1192901de3a5832d01dd0016546802d152a27049d68a8f000a44cc23b844908ce1be4259849f00da03e40eb81f92455018e007870d00021f1403b8c170b52) (ReplayFast.packedGroup 6 0x264c339834d1956391204bc73306e6004a01fc647007e26844cf89a71be22fcc40f94a7014e1d5c25983cd0eee4a5c8b9403f8c8e31e495a85110152127c6a98b15145e264c1008df1027a119c40e806d0aaa3a62008c067001201941d78011007e267c056403f80e201945f98405012e18cc01f810c815b002403380110b5201c40328fbd0c6600fc0098d53021e00f637787e7078a069c3398b1b1302089401e403f80ca0dac01f87331aa6247c087403f8cc606ec394802d1f7200fa008c0090b5201c400c8571010602b400840af8026250c08640ad80ca0ebc71e85a900ca31e495a80ad1aa62c54517810f132626641048df1103e0b6c24e889d05ee369493e81c9078a0254186920a815b16a4055c065182e02a639f87410e664ad463c8d35006612e42598195014e0c244cc8533103e0b72053d1ed24d23d2c0eb401d8aa207ea008c0650c66004439a801c814b043c36e804126460382000c001087500e600080388143000426f401580020052037c00100dd02760008264813700040f5409980021aea04bc0010369024e0008d0681230004616408d8002231a043c001283902160008784810300049dd407f800201fa03bc0011edd01ae0008aee80cf000407b4065800203b202dc00114e101660008abc80ab0004574404380022bda01bc001155900be0008aca80530004543402780022a6a00ec303080a0e944c48941133e28bc63c8d7b05b6422c1008ba08023000432380ed182e18cc1818405074a25044cf8c7905b6422c24f807d0966212c44b8011003a1f240be8a2f132626341518873116649dc0bb8fc0803b0e941818741003a3d2c4c692710f2222cc0bb900a802300040768633074a305c008801d0f9205f4517899301a2082449f838a803b1d042ed4011874a0c0c06b92708013000401380010022002488a8ae880130004004800b0c8e1b340ac80110f4e25f44c18987185e30d45a8881f193e387c577801f0eaa1e5c00e83ad038e11bc19383fd040e080401482f6803b00040ac86cd0f4e191c005801f12fa30bc5778755130e207c4c18b511072233461a82a50d9a0e6c69c846f0402007441883bf0e6e096a004c01100122f6c0008e1f15d10026000801100321b343d3897d185e2fcc64f912900021b343d3897b178a260c5a882db18f2329c4be8c35185e015495a84b3005e0024565804310fa154c2aa80370d3d00be36687a712f62f144c18b5105b631e495a849d113a12cc47f849f130e207c4be8c35185e016402d83ad038e36941038e0d22460c9c3a2806d08022f92004c6cd0f4e25ec5e2898316a20b6c63c92b5096621244c3881f12fa30d4617857100120eac10492c31e9e177418390031d35002636687a712f62f144c18b5105b631e495a84b3109225f461a857103ae5104032800901be00ba032c00114e21b343d3897b178a260c5a882db0c8e31e42598849093e26144be857100ca1e5c7e0835922de04f2032c1d7185e233c183806d07160ccc6ca84f908b22112011c001289249b401140558d9a3a5a027c4110e9a02f2026c19d07aa09aa025c00116222ba2021c647119e47ac183800115ee279456582411f5a207201dc7410f920ab434140378002191c36689e5060a08040178587064e2dfc342817f0b2500a641888a080230004008911515c1007e000803680234454000801102b2006400584990052007c36c8aad10522b2c2a887a9006f25ec59782a4803f000401b800b15de1e9c4be897b130e30bc61a881f0d021a0c3aa8201054a000411f89e502b22cbc2a88831159622844148aad08660e6c12d801f1b4900de000800b006e19ec1f382a4806f000400582a500021e9c4bd8159165e154406c8aca80530044000800b002a000454380c723c1008e0008a9b28920232008c00100462bdc5718011155e1dec4be8c2f17e630d47a580bb00022bdc57191ed0db227a4544820724d20c9412d806d075e0c9a008c023091202ec000802313d22b8c57b80190ae22a24146820723c225f46178bf323da3d2c934825b11aa00447864023804600a448f8042805b00ec3c34029804600a4016802a80634154603402d8002336c4bd8985061a2f1449587e7078a3c2c1b280b28057000454d9449048d008e000802315c20ebc3e7800115c2004607b80108047000407b80231b62004639980110cc61cac39482450dda3ee45e981e080470004014805700320e741478a8729762a6c3d3897d185e30d4011802b04de42643ca8499084a0cac01b802c8057000414787a7130e207c4c18c0300ae2a6c00c8733006200b40158aee805b198c0dd82f307f6001a015c00113ca00aa011c001051e1e9c4bd8bc5256a1a9456587e30a22008c13787930c9200b2011c00100ae2a6c14787a712f626144958bc50a221f8c95a8987103e260c60189e50d4a00c401590a7004500ae3d3897b178a14444c2892b0056128201ec1cb262d00de0678b3307f61662016cc11004500a601480bb0f5200b4014803712f900ee7dc8728806f2fcc0d0402d80521ea4000897b178a00b456580010dde3ef43f38a9b078a0c3411989811636082a016c001194e2f142a887e7078a512418682330ce60d3422c8c22805300040148ae115c636c40008ae10d4a0044386802d007a0dac56185510f52066c41b897a805b0004a1a40298052)) (q (ReplayFast.packedGroup 6 0x18cc004810d121a21f2004ce3d0c8e001495a8d350fce31e47fd84b3093e0f141f68003014e15444c9898d132e21cc465892b00da179c31f84cb07d10006002800700a6000400385a9000a0d44033810f001a0f8c0164001800e001400c807100a615742d4834f021641dc2e48d950a5e0024218808b035606dc09f813b18ee0d2c80d8e0f00a2039c11f80e1149600041f8801b0e520432004d0770b5201941a7819d06a2043c72790f90c65001e1aa8005800e0564002801700120b1422c8013016e167c0324013800e002c00b8013003a0014004865b000e382416286e3002e01941d7800b00c61e440fc865b043241dc29c4009802e01941d780070016004c086806302b2020c3278009016e1544438898d0f91002600380170016004c004801d812a271c0324009800e002c00b810d0106193c03283af0026018c0ac800508a645f405180cf0aba00242e48597088a076a00bc00702b2001400b82c508b200743d4897b194e44547a3802e803b00140038017042e1b8c32d81591c1233c44c0801d0f5225f45e58e1f00b6481c02c855d175633dc4ef8073045208e4019401d800a005c32d80071c120b14371800b222a1ea44be8c350cb6005410c802720ee34e40fc8538802f001c0058005003a1ea400b8159005e01ac02a85510c9e007a00bc7a902b201bc00b401d800e002c002801d222a024402a805b02b21ea4035864f003e152c02c8987103e2614614898316a225f461a87970b3a00540138085073630ec69c83c706520ff46a580cf00ea00dc3698457093a12f493c40098df2002200ec0070016056400280150216008488a806b00aa009c014839b0c9e0c0c36a807b003e470c2a580cf00b2172403a801c8013112c00440218216001c005801502b20f8c3d4897d17e630d470f80a100d6009c01b864f07360c0c36983292142033c02c85c9003b34a40ed401792fa30d42029183152e0314547400d810602bc0324007800a005c32d86e3000e01942d4800d075e019c01c8cb121f2003c4c6863319e22f148a5803d0955003e01280a2800f001c00680231a5601643d4840d12fa25ec4c2819b01ba03544668bc51256472c7de90a7029e306404f400d800a005c1c38bab00ce1b8c32d82eb1f162e141624007802e008400680050dc6196c88a8059001e015c01383a10dc6196c003822907ba0072010c00d000a005c695839d00ae196c6638026801b008c0068005002e1b8c32d911500b2003c00b91150056001432d83a11f660674047400d800a005c32d8bab073a08140108043123e0ebc3e787a90e6625f41858405001a2a72010c005002e445433a802a803b059452880210289003e007802e802f007401f8023003a005c04d80570f5225f44bd8985178a329c4959115010201540448d35006a00c4003c0450742059c0268006802f007400b803f80ca16a41d7803900f1005e00b80239a56010a00bc01d00461ea44bd8bc50136445402a80310f5225f44bd8bc5194e26144958d35006a0dbc0448067000a01141c48016806b31e45e5802f010e01fc8b48ea90fc611dc35580d2802f1ea44bd8bc506de0224003c30d02ce001c00b807707b20e42011c023163e1ea2011c70d0f5225f45f9802300c232c4015402380b21014546401d800a007403285a90106019c1a280ae802318cc00880ae803b007401a8aeb00862a241d78022806b00143d4806712f62f141a28e430095008e36a8034803b1ea44be8bf3003a32c4021401d803a1ea44bd8ca7178a0014011911500aa024c017804b1e8e00ac008c30d002100ce072834080471ea44bd8bc512fa001437d844b0446008c025403190fa01aa011c6fb0896088c5f98b1528da1ccc186824f00ce39f413087e7078a08f404c8f33013a28e200ec00500ce0074695804300aa00dc720897d12f630d445a8bc518f234d495a807d112e008c1868011009500b637d865d0e9200b200ec6fb0896171418b8afb166e098488480730a7a097463540118df61d2464a80bf022900360af83fb08c100262ae85c90d1a33b4966400580120194002815900e2305c00c85710016004c0c5806319623a644cc85590aae207c1d7917d0f22081c1048046800b00240328e3d0032002403885a900ce004400286cb00ca0ebc60b8571256a003405b8fbd0fce14443f18633078a025c58a8993132a26344cc893f115632ac4aa881f003a04340c58771107612cc24f88d11296224442a8031021e081c36e8687064e296c3cb8305060e01b438f82a1080226ac8ae4031861a1a94365823f18a608cc3398b1b0dc21994475834d06ae1224018401d8fce0f14352870d0cc63fec7c5801d000500362d48fbd0c66003401e80a4801b1a94365866310f20104094400580ca0ebc60b857101061b4400289a1133e269c4558bf3103e47b49348f4b0f92029c188867b113e2134193832f1b4a0c1c801400581061b440878065182e15c40198fbd0fce1f8c31983c5001a330410f81cd00070454186804f008a0234900839100e606440028003076a0f540344033810631e436886cf00ca0ebc0558065162a266440f89971256038495a810f075e1444019889d07c602540e48da500ba03aa008c067001201941d785a900e2305c00880b7007e38f404180b700ce16a403287e71f7a0f14319830d012e354c58a810f0252) (q (ReplayFast.packedGroup 3 0x12415a8351075e018c0868633021e0d4c3278405012a243c00480e11c0a02dc02f84530145002633783e303460542001c001001605640028019270e0d5402483511962018c08783531326025402f80b70aa221ca000c005000e014c0008007010616a4032800500060d441d7810f21f200440074003822e000400380b7010616a460b8065000a006403885710c8e002407086cf08c60c3c0848351075e043c2cf90f9019618cc10f80031342267c49f88ab195637c45f9803b1a32316418881950f2e15544fa81d3109a1a4a001c7e71ff60f14001400980e2006405b85a9182e0194002848906a20ebc08782d721f2) (ReplayFast.packedGroup 0 0x140008007029100060028001001600540ac800306aa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  intro h26 h32 h44 h46 h47 h48 h56 h58 h59 h61 h64 h90 h91 h119 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3313 u96 96) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z854 26),Z3955,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u1 Z1644 1),(R Z2323 u125 125)⟩,⟨⟨(R u71 Z302 71),Z3506,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1031,Z4042,Z1031,Z1031⟩,Z1795,(R Z2562 u58 58)⟩,⟨⟨Z501,Z3707,Z501,Z501⟩,Z1216,(R u70 Z1935 70),Z2689⟩,⟨⟨(R u70 Z661 70),Z3861,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1459,Z2147,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3975,Z905,Z905⟩,(R u65 Z1685 65),(R Z2381 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3547,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4103,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1825 u44 44),(R Z2592 u122 122)⟩,⟨⟨(R Z552 u44 44),Z3741,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u26 Z1277 26),(R u7 Z1974 7),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3883,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1486 26),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3390,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3997,Z952,Z952⟩,Z1724,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u65 Z403 65),Z3615,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z4123,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1848,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z579,Z3786,Z579,Z579⟩,(R u91 Z1362 91),(R u120 Z2043 120),Z2771⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3911,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R Z1530 u90 90) u96 96),(R Z2221 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3436,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z4020,Z998,Z998⟩,Z1752,(R u121 Z2523 121)⟩,⟨⟨Z448,Z3652,Z448,Z448⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,(R Z2672 u56 56)⟩,⟨⟨Z618,Z3818,Z618,Z618⟩,(R u32 Z1394 32),(R u121 Z2098 121),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z811 1),Z3933,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1578 91),(R Z2275 u112 112),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3320,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z863 26),Z3959,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u1 Z1655 1),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3512,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4047,Z1037,Z1037⟩,Z1799,(R Z2567 u58 58)⟩,⟨⟨Z507,Z3713,Z507,Z507⟩,(R u57 Z1234 57),(R u70 Z1944 70),Z2693⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1466,Z2154,(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3359,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3979,Z925,Z925⟩,Z1696,Z2422⟩,⟨⟨(R u1 Z373 1),Z3564,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4108,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1830,Z2600⟩,⟨⟨Z560,Z3760,Z560,Z560⟩,(R (R u26 Z1292 26) u58 58),(R u71 Z1993 71),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3895,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1491,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3413,Z161,Z161⟩,⟨Z972,Z4003,Z972,Z972⟩,Z1731,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z411 65),Z3619,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z4129,Z1105,Z1105⟩,Z1852,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z590,Z3792,Z590,Z590⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2067 57),(R u120 Z2780 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3917,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1537 32),Z2253,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3443,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z4025,Z1002,Z1002⟩,Z1763,(R u121 Z2531 121)⟩,⟨⟨(R Z468 u90 90),Z3658,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1150 71),Z4156,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1892,Z2677⟩,⟨⟨(R Z627 u69 69),Z3825,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1411 91),(R u121 Z2106 121),Z2804⟩,⟨⟨(R u65 Z826 65),Z3937,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1589 32),(R (R (R Z2299 u46 46) u47 47) u61 61),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3965,Z878,Z878⟩,(R u65 Z1670 65),Z2363⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3519,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4081,Z1045,Z1045⟩,Z1811,Z2573⟩,⟨⟨(R u91 Z516 91),Z3719,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1950 70),Z2703⟩,⟨⟨(R u70 Z679 70),Z3875,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),(R Z2164 u122 122),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3376,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3987,Z931,Z931⟩,Z1704,(R Z2429 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3570,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z4113,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1835,(R Z2616 u59 59)⟩,⟨⟨Z568,Z3773,Z568,Z568⟩,(R u91 Z1349 91),(R Z2005 u119 119),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3899,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1496 32),Z2203,Z3095⟩⟩,⟨⟨⟨Z187,Z3422,Z187,Z187⟩,⟨Z977,Z4009,Z977,Z977⟩,Z1742,(R u57 Z2502 57)⟩,⟨⟨(R u26 Z424 26),Z3632,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1118 7),Z4134,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,Z2651⟩,⟨⟨(R Z602 u5 5),Z3803,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u26 Z1386 26) 32),(R u57 Z2076 57),Z2784⟩,⟨⟨Z792,Z3921,Z792,Z792⟩,Z1549,Z2263,Z3198⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3477,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1008,Z4030,Z1008,Z1008⟩,Z1777,Z2542⟩,⟨⟨(R Z473 u90 90),Z3665,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨Z1164,Z4161,Z1164,Z1164⟩,(R Z1902 u69 69),Z2681⟩,⟨⟨(R Z632 u69 69),Z3837,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1434,Z2117,Z2820⟩,⟨⟨(R u65 Z834 65),Z3941,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1599 32),Z2304,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z896 u90 90),Z3969,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1679 65),(R Z2376 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3531,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4087,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1820 u44 44),Z2583⟩,⟨⟨Z528,Z3733,Z528,Z528⟩,(R u26 Z1271 26),(R u7 Z1962 7),Z2712⟩,⟨⟨(R u7 Z691 7),Z3879,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R Z2168 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3384,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z939 91),Z3993,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1715,(R Z2433 u112 112)⟩,⟨⟨Z391,Z3596,Z391,Z391⟩,⟨(R u70 Z1091 70),Z4118,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1839,Z2624⟩,⟨⟨Z575,Z3780,Z575,Z575⟩,(R u91 Z1354 91),(R u48 Z2022 48),Z2760⟩,⟨⟨Z735,Z3903,Z735,Z735⟩,Z1516,Z2214,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3430,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z4013,Z986,Z986⟩,Z1746,Z2511⟩,⟨⟨Z434,Z3642,Z434,Z434⟩,⟨(R u7 Z1126 7),Z4139,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1876 u5 5),Z2661⟩,⟨⟨Z610,Z3811,Z610,Z610⟩,(R u26 Z1390 26),(R u57 Z2083 57),Z2788⟩,⟨⟨(R u1 Z802 1),Z3927,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1572 91),(R Z2270 u112 112),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3491,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z4037,Z1022,Z1022⟩,Z1784,Z2551⟩,⟨⟨Z487,Z3690,Z487,Z487⟩,(R u120 Z1193 120),(R u6 Z1915 6),(R u120 Z2685 120)⟩,⟨⟨(R u6 Z641 6),Z3854,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),(R (R Z2141 u44 44) u58 58),(R Z2829 u56 56)⟩,⟨⟨Z845,Z3945,Z845,Z845⟩,(R (R u32 Z1611 32) u64 64),Z2311,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z856 26),Z3956,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u1 Z1647 1),(R Z2325 u125 125)⟩,⟨⟨(R u71 Z303 71),Z3508,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4043,Z1032,Z1032⟩,Z1796,(R Z2563 u58 58)⟩,⟨⟨(R u91 Z503 91),Z3708,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 (R u26 Z1223 26) 57),(R u70 Z1938 70),(R u120 Z2690 120)⟩,⟨⟨(R u70 Z664 70),Z3862,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,Z2148,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3351,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z919 u27 27),Z3976,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1687,Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3548,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4104,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1826,(R Z2593 u122 122)⟩,⟨⟨(R Z553 u44 44),Z3756,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u26 Z1283 26),(R u7 Z1977 7),Z2732⟩,⟨⟨(R Z709 u47 47),Z3884,(R Z709 u47 47),(R Z709 u47 47)⟩,(R u26 Z1487 26),(R (R Z2192 u44 44) u47 47),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3408,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,Z3998,Z954,Z954⟩,Z1725,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3616,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4125,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1849,(R Z2643 u119 119)⟩,⟨⟨Z580,Z3787,Z580,Z580⟩,(R u91 Z1365 91),(R u120 Z2049 120),(R Z2776 u56 56)⟩,⟨⟨(R u32 Z751 32),Z3912,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1533 u90 90) u96 96),(R Z2222 u123 123),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3437,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z4021,Z999,Z999⟩,Z1754,(R u121 Z2525 121)⟩,⟨⟨Z451,Z3653,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4152,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,(R u120 Z2674 120)⟩,⟨⟨Z619,Z3821,Z619,Z619⟩,Z1395,(R u121 Z2100 121),(R u120 Z2794 120)⟩,⟨⟨Z814,Z3934,Z814,Z814⟩,(R u91 Z1579 91),Z2276,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3321,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3960,Z868,Z868⟩,(R u1 Z1656 1),Z2360⟩,⟨⟨(R u71 Z311 71),Z3514,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4078,Z1039,Z1039⟩,Z1800,Z2568⟩,⟨⟨(R u91 Z510 91),Z3715,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1235 57),(R u70 Z1946 70),Z2697⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2156,(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3372,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z926 91),Z3980,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1698,Z2424⟩,⟨⟨(R u1 Z376 1),Z3566,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4110,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1832,Z2606⟩,⟨⟨Z561,Z3762,Z561,Z561⟩,(R (R u26 Z1293 26) u58 58),(R u71 Z1997 71),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3896,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u26 Z1492 26) 32),(R (R Z2196 u47 47) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z162,Z3415,Z162,Z162⟩,⟨Z973,Z4004,Z973,Z973⟩,Z1733,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z412 65),Z3620,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z4130,Z1110,Z1110⟩,Z1857,Z2647⟩,⟨⟨Z596,Z3793,Z596,Z596⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2070 57),(R u120 Z2781 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3918,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1538 32),Z2257,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3445,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,Z4026,Z1003,Z1003⟩,Z1769,(R u121 Z2532 121)⟩,⟨⟨Z469,Z3660,Z469,Z469⟩,⟨(R u71 Z1153 71),Z4157,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,(R u120 Z2678 120)⟩,⟨⟨(R Z628 u69 69),Z3830,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,(R u121 Z2107 121),Z2817⟩,⟨⟨(R u65 Z828 65),Z3938,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1590 32),(R (R (R Z2300 u46 46) u47 47) u61 61),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3966,Z884,Z884⟩,(R u65 Z1673 65),Z2365⟩,⟨⟨Z315,Z3521,Z315,Z315⟩,⟨Z1048,Z4083,Z1048,Z1048⟩,Z1812,Z2574⟩,⟨⟨(R u91 Z519 91),Z3721,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 Z1260 121),(R u70 Z1951 70),Z2704⟩,⟨⟨Z682,Z3876,Z682,Z682⟩,(R Z1478 u125 125),Z2165,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3378,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z933 91),Z3988,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1705,(R Z2430 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3589,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1079,Z4114,Z1079,Z1079⟩,Z1836,(R Z2618 u59 59)⟩,⟨⟨Z569,Z3775,Z569,Z569⟩,(R u91 Z1350 91),Z2011,Z2753⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1497 32),Z2205,Z3096⟩⟩,⟨⟨⟨Z188,Z3424,Z188,Z188⟩,⟨Z978,Z4010,Z978,Z978⟩,Z1743,(R u57 Z2503 57)⟩,⟨⟨Z425,Z3633,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4135,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,Z2655⟩,⟨⟨(R Z604 u5 5),Z3805,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 (R u26 Z1387 26) 32),(R u57 Z2078 57),Z2785⟩,⟨⟨(R u1 Z795 1),Z3922,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2264,Z3199⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3479,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,Z4031,Z1013,Z1013⟩,Z1778,Z2545⟩,⟨⟨Z474,Z3666,Z474,Z474⟩,⟨(R u32 Z1168 32),Z4165,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1905,Z2682⟩,⟨⟨Z633,Z3839,Z633,Z633⟩,Z1440,Z2126,Z2821⟩,⟨⟨(R u65 Z835 65),Z3942,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1608 32),Z2306,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z897 u90 90),Z3970,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1681 65),(R Z2377 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3534,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z4088,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1821 u44 44),(R Z2588 u122 122)⟩,⟨⟨Z529,Z3735,Z529,Z529⟩,(R u26 Z1272 26),(R u7 Z1965 7),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3880,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u26 Z1482 26) 32),(R Z2169 u122 122),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3385,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z942 91),Z3994,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1716,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3610,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z4120,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1841,Z2630⟩,⟨⟨Z576,Z3782,Z576,Z576⟩,(R u91 Z1356 91),(R Z2034 u56 56),Z2761⟩,⟨⟨Z739,Z3904,Z739,Z739⟩,Z1517,(R Z2217 u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3432,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z988,Z4014,Z988,Z988⟩,Z1748,(R u121 Z2516 121)⟩,⟨⟨(R u26 Z437 26),Z3644,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u7 Z1127 7),Z4147,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,Z2662⟩,⟨⟨Z612,Z3813,Z612,Z612⟩,(R u26 Z1391 26),Z2086,(R u120 Z2790 120)⟩,⟨⟨(R u1 Z804 1),Z3928,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1573 91),(R Z2271 u112 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3500,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z4038,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1786,Z2554⟩,⟨⟨(R Z495 u27 27),Z3692,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u120 Z1196 120),(R u6 Z1918 6),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z644 6),Z3858,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z2830 u56 56)⟩,⟨⟨(R u26 Z847 26),Z3946,(R u26 Z847 26),(R u26 Z847 26)⟩,(R (R u32 Z1612 32) u64 64),Z2315,(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3318,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z3957,Z858,Z858⟩,(R u1 Z1650 1),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3509,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4045,Z1034,Z1034⟩,Z1797,(R Z2565 u58 58)⟩,⟨⟨Z504,Z3710,Z504,Z504⟩,(R u57 (R u26 Z1225 26) 57),(R u70 Z1940 70),(R u120 Z2691 120)⟩,⟨⟨(R u70 Z667 70),Z3863,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2150,(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨(R Z923 u27 27),Z3977,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1693,Z2420⟩,⟨⟨Z368,Z3550,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4106,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1828,Z2594⟩,⟨⟨Z556,Z3758,Z556,Z556⟩,(R u26 Z1286 26),(R u71 Z1988 71),Z2733⟩,⟨⟨(R u71 Z714 71),Z3885,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1488 26),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3410,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z962,Z4001,Z962,Z962⟩,Z1727,Z2488⟩,⟨⟨(R u65 Z408 65),Z3617,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z4126,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1850,(R Z2644 u123 123)⟩,⟨⟨Z583,Z3789,Z583,Z583⟩,(R (R u91 Z1370 91) u123 123),(R Z2059 u112 112),(R Z2777 u56 56)⟩,⟨⟨(R u48 Z752 48),Z3915,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1534,Z2251,Z3158⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3439,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z4022,Z1000,Z1000⟩,Z1757,(R u121 Z2528 121)⟩,⟨⟨Z454,Z3654,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4153,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1889,Z2675⟩,⟨⟨Z622,Z3823,Z622,Z622⟩,(R u91 Z1409 91),(R u121 Z2102 121),Z2796⟩,⟨⟨(R u65 Z821 65),Z3935,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1584 u96 96),Z2294,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3322,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3961,Z872,Z872⟩,(R u1 Z1659 1),Z2361⟩,⟨⟨(R u71 Z312 71),Z3515,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4079,Z1041,Z1041⟩,Z1805,Z2570⟩,⟨⟨(R u91 Z512 91),Z3716,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1947 70),Z2700⟩,⟨⟨(R u70 Z676 70),Z3873,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1471,Z2158,(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3373,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3981,Z928,Z928⟩,Z1699,Z2425⟩,⟨⟨(R u1 Z377 1),Z3568,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4111,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1833,Z2613⟩,⟨⟨Z562,Z3763,Z562,Z562⟩,(R (R u26 Z1294 26) u58 58),(R u71 Z1999 71),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3897,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 (R u26 Z1493 26) 32),Z2200,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨Z163,Z3417,Z163,Z163⟩,⟨Z975,Z4005,Z975,Z975⟩,Z1736,(R u57 Z2497 57)⟩,⟨⟨Z417,Z3623,Z417,Z417⟩,⟨(R u7 Z1113 7),Z4131,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1860,Z2649⟩,⟨⟨Z599,Z3800,Z599,Z599⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2072 57),(R u120 Z2782 120)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3919,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1543 32),Z2258,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3446,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4027,Z1004,Z1004⟩,Z1774,Z2537⟩,⟨⟨(R Z471 u90 90),Z3661,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R Z1158 u119 119),Z4159,(R Z1158 u119 119),(R Z1158 u119 119)⟩,(R Z1900 u69 69),(R u120 Z2679 120)⟩,⟨⟨(R Z630 u69 69),Z3833,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1427 u90 90) u96 96),(R u121 Z2109 121),Z2818⟩,⟨⟨(R u65 Z830 65),Z3939,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1593 32),(R (R Z2302 u47 47) u61 61),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z892 u90 90),Z3967,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u65 Z1675 65),Z2372⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3522,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1815,Z2579⟩,⟨⟨Z522,Z3722,Z522,Z522⟩,(R u121 Z1261 121),Z1952,Z2706⟩,⟨⟨Z686,Z3877,Z686,Z686⟩,(R Z1479 u125 125),(R Z2166 u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3380,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z935 91),Z3991,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1707,(R Z2431 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3591,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z4116,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,(R Z2620 u59 59)⟩,⟨⟨Z572,Z3776,Z572,Z572⟩,(R u91 Z1351 91),(R u48 Z2013 48),Z2758⟩,⟨⟨(R u71 Z730 71),Z3901,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u26 Z1499 26),Z2209,Z3097⟩⟩,⟨⟨⟨Z189,Z3425,Z189,Z189⟩,⟨Z981,Z4011,Z981,Z981⟩,Z1744,(R u57 Z2505 57)⟩,⟨⟨(R u26 Z431 26),Z3635,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1122 7),Z4137,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),Z2656⟩,⟨⟨Z607,Z3806,Z607,Z607⟩,(R u32 (R u26 Z1388 26) 32),(R u57 Z2080 57),Z2786⟩,⟨⟨(R u1 Z798 1),Z3925,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1560 u27 27),Z2265,Z3200⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3486,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1017,Z4034,Z1017,Z1017⟩,Z1780,Z2547⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,⟨(R u32 Z1174 32),Z4166,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1909 6),Z2683⟩,⟨⟨(R u6 Z635 6),Z3840,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1450 u61 61),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2823⟩,⟨⟨(R u65 Z837 65),Z3943,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u32 Z1609 32) u64 64),Z2307,(R (R Z3261 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3973,Z898,Z898⟩,(R u65 Z1682 65),(R Z2378 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3545,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z4089,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1823 u44 44),(R Z2589 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3737,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u26 Z1274 26),(R u7 Z1968 7),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1483 32),Z2170,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z3995,Z947,Z947⟩,Z1721,(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z4121,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1846,Z2636⟩,⟨⟨Z577,Z3783,Z577,Z577⟩,(R u91 Z1359 91),Z2038,Z2762⟩,⟨⟨(R u32 Z745 32),Z3905,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1528 u90 90) u96 96),(R Z2219 u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3433,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z989,Z4015,Z989,Z989⟩,Z1749,(R u121 Z2519 121)⟩,⟨⟨(R u26 Z440 26),Z3645,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1881,Z2663⟩,⟨⟨Z613,Z3816,Z613,Z613⟩,(R u32 Z1392 32),(R u121 Z2093 121),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z806 1),Z3929,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,(R Z2272 u112 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3501,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z4039,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1789,Z2557⟩,⟨⟨(R Z499 u27 27),Z3696,(R Z499 u27 27),(R Z499 u27 27)⟩,(R u120 Z1202 120),(R u6 Z1921 6),Z2687⟩,⟨⟨(R u6 Z647 6),Z3859,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,Z2144,(R u120 Z2896 120)⟩,⟨⟨Z849,Z3951,Z849,Z849⟩,(R (R u32 Z1613 32) u64 64),Z2317,(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3319,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z860 26),Z3958,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u1 Z1653 1),(R Z2327 u125 125)⟩,⟨⟨(R u71 Z309 71),Z3510,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4046,Z1035,Z1035⟩,Z1798,(R Z2566 u58 58)⟩,⟨⟨(R u91 Z506 91),Z3712,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 (R u26 Z1226 26) 57),(R u70 Z1941 70),(R u120 Z2692 120)⟩,⟨⟨(R u70 Z668 70),Z3864,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1465,Z2152,(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3353,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z924 u27 27),Z3978,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1695,Z2421⟩,⟨⟨(R u1 Z370 1),Z3563,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4107,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1829,Z2595⟩,⟨⟨Z557,Z3759,Z557,Z557⟩,(R (R u26 Z1291 26) u58 58),(R u71 Z1991 71),Z2745⟩,⟨⟨(R u71 Z717 71),Z3886,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1490,(R (R Z2194 u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3412,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z964,Z4002,Z964,Z964⟩,Z1730,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z409 65),Z3618,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z4127,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1851,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z587,Z3791,Z587,Z587⟩,(R (R u91 Z1371 91) u123 123),Z2064,(R Z2779 u56 56)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3916,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1536 32),Z2252,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3441,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z4023,Z1001,Z1001⟩,Z1760,(R u121 Z2529 121)⟩,⟨⟨Z460,Z3656,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4155,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1890,Z2676⟩,⟨⟨Z625,Z3824,Z625,Z625⟩,(R u91 Z1410 91),(R u121 Z2104 121),Z2797⟩,⟨⟨(R u65 Z824 65),Z3936,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1588 32),(R (R (R Z2297 u46 46) u47 47) u61 61),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3323,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3962,Z875,Z875⟩,Z1661,Z2362⟩,⟨⟨(R u71 Z313 71),Z3517,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4080,Z1043,Z1043⟩,Z1806,Z2571⟩,⟨⟨Z513,Z3718,Z513,Z513⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1949 70),Z2701⟩,⟨⟨(R u70 Z677 70),Z3874,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),Z2161,(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3375,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z929 91),Z3982,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1701,Z2427⟩,⟨⟨(R u1 Z379 1),Z3569,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4112,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1834,(R Z2615 u59 59)⟩,⟨⟨Z563,Z3764,Z563,Z563⟩,(R (R u26 Z1295 26) u58 58),(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3898,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 (R u26 Z1494 26) 32),Z2201,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨Z164,Z3418,Z164,Z164⟩,⟨Z976,Z4006,Z976,Z976⟩,Z1741,(R u57 Z2499 57)⟩,⟨⟨Z421,Z3629,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4133,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1864,Z2650⟩,⟨⟨(R Z601 u5 5),Z3801,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u57 Z2074 57),(R u120 Z2783 120)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3920,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1544 32),Z2259,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3462,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1005,Z4029,Z1005,Z1005⟩,Z1775,Z2541⟩,⟨⟨(R Z472 u90 90),Z3663,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1163,Z4160,Z1163,Z1163⟩,(R Z1901 u69 69),(R u120 Z2680 120)⟩,⟨⟨(R Z631 u69 69),Z3835,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,Z2112,Z2819⟩,⟨⟨(R u65 Z832 65),Z3940,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1595 32),Z2303,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z895 u90 90),Z3968,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u65 Z1676 65),Z2374⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3524,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4085,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1818,Z2580⟩,⟨⟨Z527,Z3724,Z527,Z527⟩,(R u26 Z1270 26),Z1958,Z2710⟩,⟨⟨(R u7 Z688 7),Z3878,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1480 u125 125),(R Z2167 u122 122),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z88,Z3382,Z88,Z88⟩,⟨Z937,Z3992,Z937,Z937⟩,Z1710,(R Z2432 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3593,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z4117,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1838,Z2623⟩,⟨⟨Z574,Z3778,Z574,Z574⟩,(R u91 Z1353 91),(R u48 Z2016 48),Z2759⟩,⟨⟨(R u71 Z732 71),Z3902,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u26 Z1500 26),Z2211,Z3098⟩⟩,⟨⟨⟨Z190,Z3427,Z190,Z190⟩,⟨Z982,Z4012,Z982,Z982⟩,Z1745,(R u57 Z2506 57)⟩,⟨⟨(R u26 Z433 26),Z3641,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1124 7),Z4138,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),Z2657⟩,⟨⟨Z609,Z3810,Z609,Z609⟩,(R u26 Z1389 26),(R u57 Z2081 57),Z2787⟩,⟨⟨(R u1 Z800 1),Z3926,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u91 Z1571 91),Z2269,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3488,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z4036,Z1019,Z1019⟩,Z1783,Z2548⟩,⟨⟨Z481,Z3689,Z481,Z481⟩,⟨(R Z1186 u56 56),Z4167,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1912 6),(R u120 Z2684 120)⟩,⟨⟨(R u6 Z638 6),Z3841,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1451 u61 61),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2824⟩,⟨⟨Z840,Z3944,Z840,Z840⟩,(R (R u32 Z1610 32) u64 64),Z2309,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3974,Z902,Z902⟩,(R u65 Z1684 65),(R Z2379 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4102,Z1057,Z1057⟩,(R Z1824 u44 44),(R Z2591 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3739,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u26 Z1275 26),(R u7 Z1971 7),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3882,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1485 32),Z2185,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3388,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3996,Z951,Z951⟩,Z1722,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u65 Z402 65),Z3614,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z4122,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1847,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z578,Z3784,Z578,Z578⟩,(R u91 Z1360 91),(R u120 Z2040 120),Z2770⟩,⟨⟨(R u48 Z746 48),Z3906,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1529 u90 90) u96 96),(R Z2220 u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3434,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z994,Z4018,Z994,Z994⟩,Z1751,(R u121 Z2522 121)⟩,⟨⟨Z443,Z3651,Z443,Z443⟩,⟨(R u7 Z1130 7),Z4150,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,Z2667⟩,⟨⟨Z616,Z3817,Z616,Z616⟩,(R u32 Z1393 32),(R u121 Z2096 121),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z809 1),Z3930,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1576,(R Z2274 u112 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3505,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z4041,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1794,Z2560⟩,⟨⟨(R Z500 u27 27),Z3701,(R Z500 u27 27),(R Z500 u27 27)⟩,(R Z1210 u96 96),(R u6 Z1924 6),Z2688⟩,⟨⟨(R u6 Z650 6),Z3860,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2145,(R u120 Z2899 120)⟩,⟨⟨(R u26 Z850 26),Z3952,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1640,Z2320,(R u120 Z3301 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
