import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136904768684216) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 16912449576) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 14967070923)) (node (node (lf 1433735) (lf 3227927) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 119861129461846) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 122610245099727)) (node (node (lf 87421443301523) (lf 1187973) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 129206375243971) (lf 1908841)) (node (node (lf 6241361941) (lf 16643981319) (lf 6241361941) (lf 6241361941)) (lf 94300641436780481776877592) (lf 1080987069898653840) (lf 7584211047))) (node (node (node (lf 172037) (lf 139104060407996) (lf 172037) (lf 172037)) (node (lf 25841275035683) (lf 12214403126) (lf 25841275035683) (lf 25841275035683)) (lf 4362592311) (lf 53332555767837)) (node (node (lf 1543675923) (lf 3162411) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 136354475212896) (lf 11879686315) (lf 11879686315)) (lf 46734143692867) (lf 123710025212113)) (node (node (lf 31337759301653) (lf 14228168788) (lf 31337759301653) (lf 31337759301653)) (lf 270246767524986916) (lf 6241755205) (lf 1925227)) (node (node (lf 4228128799) (lf 589841) (lf 4228128799) (lf 4228128799)) (lf 1116998273120780440) (lf 50583239688212) (lf 131407411994799))) (node (node (node (lf 40134926082057) (lf 1157561459784024256) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 126456320278586) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 105015911309471) (lf 139103322218709)) (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 47834057990211) (lf 9445746396616225063072)) (node (node (lf 7969714099905612644488) (lf 16912523388) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253966913847318) (lf 5436465223) (lf 130857655943338)) (node (node (lf 8191210140627843104918) (lf 16643981329) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 51682885550102) (lf 132507192107217))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750325256) (lf 14362001480) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691323553) (lf 53332690001999)) (node (node (lf 7822122132367603810436) (lf 3162467) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416622121) (lf 3837283095438648967176) (lf 1892455)) (node (node (lf 102815008776339) (lf 589831) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 1712209) (lf 16980484331)) (node (node (lf 106113677893785) (lf 131951596797976) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 136903762026649) (lf 9445818463007429755056)))) (node (node (node (node (lf 1204357) (lf 8389492828) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 12080185396) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971885) (lf 1810525)) (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 131955757547606) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 1008928926440472734)) (node (node (lf 118208171548823) (lf 1089576) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 129207314768067) (lf 66527500755017)) (node (node (lf 12684861595) (lf 10200743953) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 1745043) (lf 7449960551))) (node (node (node (lf 1220741) (lf 141304224751809) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 123157516910646) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148511) (lf 68725718556701)) (node (node (lf 3422773267) (lf 3309867) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 136354877866086) (lf 11879686309) (lf 11879686309)) (lf 11953868503918561476612) (lf 141302345490593)) (node (node (lf 252215324504653832) (lf 14630821978) (lf 252215324504653832) (lf 252215324504653832)) (lf 270246767524872212) (lf 13758980293) (lf 58830516477995)) (node (node (lf 6375858207) (lf 14362001425) (lf 6375858207) (lf 6375858207)) (lf 33539064487979) (lf 14564368533) (lf 1080995317645164718))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (node (lf 31339370061863) (lf 138550948364346) (lf 31339370061863) (lf 31339370061863)) (lf 1581121) (lf 139103053717709)) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 127007486173379) (lf 7181459523)) (node (node (lf 7969822190145161560200) (lf 10200743943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107859607) (lf 4058707078566841499718) (lf 62129722712109)) (node (node (lf 53330676293663) (lf 10200875032) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026805) (lf 122610110881943) (lf 141303419363505))) (node (node (node (lf 385041) (lf 3244303) (lf 385041) (lf 385041)) (node (lf 32438613270563) (lf 15704342600) (lf 32438613270563) (lf 32438613270563)) (lf 106115557171361) (lf 6376087639)) (node (node (lf 30238247673875) (lf 3195245) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 1663051) (lf 495453140528414758)) (node (node (lf 837756402579759250) (lf 14362001415) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 53331750395977) (lf 139104127639725)) (node (node (lf 7084274890716363292816) (lf 12214255656) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 1117012018962530456) (lf 991336)))) (node (node (node (node (lf 1335431) (lf 68726725247036) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 123157382692916) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9298023808194401697948) (lf 53332555816989)) (node (node (lf 270353) (lf 3277089) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 126458467762266) (lf 7315234859) (lf 7315234859)) (lf 441393450110713923) (lf 53332690051105)) (node (node (lf 118209782210711) (lf 12214902838) (lf 118209782210711) (lf 118209782210711)) (lf 92484965266054652776169490) (lf 1053962173398212802) (lf 66528037642281)) (node (node (lf 14832378013) (lf 12080021521) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 1794243) (lf 7449927759))) (node (node (node (lf 73735) (lf 141303956250849) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 136351656640566) (lf 56628540203047) (lf 56628540203047)) (lf 4228309039) (lf 139103322218715)) (node (node (lf 1220755) (lf 3211577) (lf 1220755) (lf 1220755)) (node (lf 15906218149) (lf 138554169589866) (lf 15906218149) (lf 15906218149)) (lf 954875284410613892) (lf 123709890896033)) (node (node (lf 119307280507029) (lf 15436128358) (lf 119307280507029) (lf 119307280507029)) (lf 103366442524820) (lf 14832771277) (lf 495454789460115498)) (node (node (lf 12819112095) (lf 15033171985) (lf 12819112095) (lf 12819112095)) (lf 270248416591036442) (lf 121510599237829) (lf 62129722695761))) (node (node (node (lf 9887797121271134814212) (lf 3326211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339370061861) (lf 119859653066816) (lf 31339370061861) (lf 31339370061861)) (lf 292768064666468384) (lf 9298167940976811344028)) (node (node (lf 99516071190675) (lf 3342667) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 1035941177349128326) (lf 15906709669)) (node (node (lf 50031738707987) (lf 12080021511) (lf 50031738707987) (lf 50031738707987)) (lf 101167352037526) (lf 16040730831) (lf 68727060930605)) (node (node (lf 87045020344130017658339344) (lf 105563317338136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504365) (lf 999917878962077846) (lf 132507057660081))) (node (node (node (lf 385055) (lf 3178773) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 117661971955796) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 6376054863)) (node (node (lf 47832447000599) (lf 3285391) (lf 47832447000599) (lf 47832447000599)) (lf 91882494582086001678942224) (lf 58829979639883) (lf 131407277777063)) (node (node (lf 2214830107) (lf 15033171975) (lf 2214830107) (lf 2214830107)) (lf 66524816023605) (lf 101553310987325458780586000) (lf 139104396091597)) (node (node (lf 1335331) (lf 14227767336) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 51683221266506) (lf 8121024568)))) (node (node (node (node (lf 1597603) (lf 139104127525053) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 136351522422836) (lf 12148056227) (lf 12148056227)) (lf 1564735) (lf 68725718605901)) (node (node (lf 1319057) (lf 3309861) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 138553095848026) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 436900847076114464)) (node (node (lf 7896026205551422750854) (lf 12885991488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661834773) (lf 7315497035) (lf 16712016103)) (node (node (lf 8117414157133615939732) (lf 12482723857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184537) (lf 51132995510293) (lf 132507192090799))) (node (node (node (lf 1122439) (lf 1157563659344281824) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 116560715481146) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 121510733455517)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 56629748359235) (lf 8302034753247350751392)) (node (node (lf 119307817394325) (lf 16107217008) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 15906611405) (lf 130857723322570)) (node (node (lf 14966579355) (lf 15704342545) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 1761367) (lf 508967238280806448))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 31339370061833) (lf 131954281152576) (lf 31339370061833) (lf 31339370061833)) (lf 106115691421857) (lf 1826911)) (node (node (lf 99516339658901) (lf 3342673) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 40136939708425) (lf 15839592612)) (node (node (lf 102815008792731) (lf 12482723847) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558581) (lf 14966972615) (lf 16175177963)) (node (node (lf 123705863954589) (lf 119856968712216) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860061) (lf 123709622509721) (lf 9445818464107210014896))) (node (node (node (lf 1302673) (lf 3293461) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 128657088397396) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 123710025195727)) (node (node (lf 47832447049751) (lf 1105925) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 113813212455107) (lf 130857454854310)) (node (node (lf 2214830101) (lf 15704342535) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 132506252353743) (lf 9298240007368015970476)) (node (node (lf 6644080675) (lf 15435874344) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 14967087323) (lf 136904835801273))))) (node (node (node (node (node (lf 548883) (lf 1153058409375531192) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 100067638165556) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 14967070875)) (node (node (lf 1695879) (lf 3277079) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 123159664394326) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 1008928926708973774)) (node (node (lf 100615582834835) (lf 10200743941) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 129207314784459) (lf 66528037642343)) (node (node (lf 6241624093) (lf 16644104312) (lf 6241624093) (lf 6241624093)) (lf 94300641405253634983526424) (lf 1761493) (lf 62129856897103))) (node (node (node (lf 303109) (lf 1153060608667254972) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 116560447045686) (lf 30239321546787) (lf 30239321546787)) (lf 4362592303) (lf 68725987057741)) (node (node (lf 1812111379) (lf 3195179) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 138553498501216) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 141302345490653)) (node (node (lf 31338296188951) (lf 14362001413) (lf 31338296188951) (lf 31338296188951)) (lf 270246767524986900) (lf 7315497029) (lf 59930565173323)) (node (node (lf 2080595991) (lf 1187912) (lf 2080595991) (lf 2080595991)) (lf 1116998273120764056) (lf 50583239688212) (lf 1080995317913796814))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981531652230) (lf 128655343566906) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 864796144299262110) (lf 123709890928797)) (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 56630687883331) (lf 7181492323)) (node (node (lf 7969822190145161576596) (lf 1187847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253416822489110) (lf 6376005711) (lf 1941613)) (node (node (lf 1318945) (lf 16644186232) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 51682885550102) (lf 132507192107185))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750308872) (lf 14630469704) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744817) (lf 6510338135)) (node (node (lf 7822230218758660702340) (lf 3228003) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62125695688745) (lf 468414498119122952) (lf 57731273482311)) (node (node (lf 120407194820755) (lf 1105992) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 53331750412361) (lf 15906726093)) (node (node (lf 123705863938201) (lf 136349643374616) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 136904298930329) (lf 811059)))) (node (node (node (node (lf 1335429) (lf 8389492796) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 3277083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 1004422578034032798)) (node (node (lf 118209782161559) (lf 12080021509) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 14832345243) (lf 10201735192) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 1794263) (lf 61030076833839))) (node (node (node (lf 1351813) (lf 141304224686305) (lf 1351813) (lf 1351813)) (node (lf 56628540153895) (lf 126456051843126) (lf 56628540153895) (lf 56628540153895)) (lf 4228341815) (lf 105180088500219139439820828)) (node (node (lf 225194276496244755) (lf 3211569) (lf 225194276496244755) (lf 225194276496244755)) (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 13758931139) (lf 123709890961617)) (node (node (lf 252219172996694024) (lf 15033171973) (lf 252219172996694024) (lf 252219172996694024)) (lf 103916265447589) (lf 14832738507) (lf 495455339820105802)) (node (node (lf 3468267126628559306774) (lf 14362484822) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 33539064487963) (lf 14832804037) (lf 1076488969238724782))) (node (node (node (lf 368657) (lf 3227907) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 12885491776) (lf 26940786663433) (lf 26940786663433)) (lf 35738221944865) (lf 139103053717661)) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 127008023044291) (lf 7181459491)) (node (node (lf 1269787) (lf 10201653272) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 14027448523) (lf 68726792478797)) (node (node (lf 35736342732825) (lf 98966247473176) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 14967038151) (lf 132507191877809))) (node (node (node (lf 647185) (lf 3260687) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 16107044936) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728441) (lf 52232909938719)) (node (node (lf 47830433718291) (lf 3244397) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446957) (lf 58829979623499) (lf 468430992672604198)) (node (node (lf 981871590655615122) (lf 14362402902) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 62127843418185) (lf 16980517101)) (node (node (lf 8264866511433774596240) (lf 12482723880) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714816837451367415836) (lf 1794139) (lf 8121024568)))) (node (node (node (node (lf 1597575) (lf 141304224653533) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 126455917625396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 9298023808194401632412) (lf 51133398294605)) (node (node (lf 401425) (lf 3178789) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 128657491050586) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 53332555735073)) (node (node (lf 6715326495144419672198) (lf 12482723845) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 1679437) (lf 62129453998121)) (node (node (lf 12684861589) (lf 12080783412) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 1794195) (lf 7449927727))) (node (node (node (lf 188423) (lf 141303956250817) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 138550679928886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228309023) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3227961) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 136355548954736) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 123709622460577)) (node (node (lf 101715631349911) (lf 15704342533) (lf 101715631349911) (lf 101715631349911)) (lf 101167217803412) (lf 15906513101) (lf 131407546245323)) (node (node (lf 14966595743) (lf 15033573472) (lf 14966595743) (lf 14966595743)) (lf 279255615845777434) (lf 119311307415701) (lf 62129722499121))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 123158187999296) (lf 26940786647049) (lf 26940786647049)) (lf 292768064398032928) (lf 9298167940976811278492)) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 1035945575395639430) (lf 15637979301)) (node (node (lf 10404224882845128286226) (lf 12080701492) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 13893198023) (lf 13429734148749316948012)) (node (node (lf 87046200935750735069642768) (lf 10201137176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504349) (lf 123709622509781) (lf 141303419314385))) (node (node (node (lf 647199) (lf 3195157) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 119860995244116) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115288670369) (lf 6376054815)) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783085) (lf 58829979607107) (lf 128108608413863)) (node (node (lf 1946378261) (lf 15033491552) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 101553901283135817486237712) (lf 139104396091565)) (node (node (lf 2617548835) (lf 14362001448) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 51683221266458) (lf 141303956185305)))) (node (node (node (node (lf 873787397950718084) (lf 140754468831452) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148121765) (lf 138550545711156) (lf 12148121765) (lf 12148121765)) (lf 35738356244535) (lf 68725718605853)) (node (node (lf 1450129) (lf 3162407) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 126458870415456) (lf 7315234853) (lf 7315234853)) (lf 1630403) (lf 53332622835744)) (node (node (lf 1253401) (lf 589829) (lf 1253401) (lf 1253401)) (lf 33538930286629) (lf 5436448837) (lf 136905372803303)) (node (node (lf 1302559) (lf 12483436602) (lf 1302559) (lf 1302559)) (lf 864792845495992472) (lf 6174711876) (lf 132507192058063))) (node (node (node (lf 1237127) (lf 1157563659344281792) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 117660227125306) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372719) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3178821) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 47834058006599) (lf 9445746397716005191840)) (node (node (lf 119309428007061) (lf 16643981317) (lf 119309428007061) (lf 119309428007061)) (lf 279253966913945638) (lf 8707854109071898132676) (lf 130857723322538)) (node (node (lf 12819095703) (lf 15704662122) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 6308945990) (lf 508967238012370992))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325284) (lf 136352327729216) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197744829) (lf 53332690034775)) (node (node (lf 117108525703317) (lf 3277149) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 44535120453641) (lf 15570862244)) (node (node (lf 120407194837147) (lf 12483354682) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 16040714439) (lf 139104396091627)) (node (node (lf 106113677910169) (lf 123155503644696) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 136903762043033) (lf 8892402629997261095088))) (node (node (node (lf 1433745) (lf 3326229) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 131955623329876) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 123710025195679)) (node (node (lf 84022336846697872777953286) (lf 1089543) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 864788446912544912) (lf 120410416455883) (lf 127558852591782)) (node (node (lf 4093911069) (lf 15704580202) (lf 4093911069) (lf 4093911069)) (lf 66524816023593) (lf 132506252353741) (lf 1957999)) (node (node (lf 2886000675) (lf 15704342568) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 14832853195) (lf 140754200363224))))) (node (node (node (node (node (lf 548899) (lf 2072701) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 14698504347)) (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 126458199326806) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 1008928926708973726)) (node (node (lf 118207768879251) (lf 10201636888) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 129206509461699) (lf 62129454243913)) (node (node (lf 10805813403) (lf 16912449543) (lf 10805813403) (lf 10805813403)) (lf 94300641436780481776779288) (lf 1794261) (lf 7584211023))) (node (node (node (lf 565253) (lf 141304224751857) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 117659958689846) (lf 56627600613411) (lf 56627600613411)) (lf 4362592287) (lf 68725987057693)) (node (node (lf 3422724115) (lf 3244331) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 128658296356966) (lf 12684992683) (lf 12684992683)) (lf 46734412161093) (lf 123710025212065)) (node (node (lf 144128933447761928) (lf 14362386518) (lf 144128933447761928) (lf 144128933447761928)) (lf 252230719546621972) (lf 7315628109) (lf 59930565173291)) (node (node (lf 4228112411) (lf 14227767313) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 14832836821) (lf 1080995317913796782))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 131953878499386) (lf 26940786663461) (lf 26940786663461)) (lf 864796144030826654) (lf 139103322218701)) (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (lf 4058562945784431853606) (lf 56630687948871) (lf 6913024067)) (node (node (lf 7969822186296669536392) (lf 1105937) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 5302214727) (lf 68727060930667)) (node (node (lf 35736342749209) (lf 16912449553) (lf 35736342749209) (lf 35736342749209)) (lf 104466155389082) (lf 14564384967) (lf 141303419363561))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 15033172040) (lf 1400875) (lf 1400875)) (lf 141300197744801) (lf 6510338127)) (node (node (lf 7822230220957683957892) (lf 3309923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446959) (lf 468418346611163144) (lf 56631493189671)) (node (node (lf 120409073901723) (lf 14227767303) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023607) (lf 62127843434569) (lf 15906726061)) (node (node (lf 123708011454621) (lf 138548666662936) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 1117015867454570708) (lf 802866)))) (node (node (node (node (lf 1597573) (lf 8389361724) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 117659824472116) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 53332555817037)) (node (node (lf 1187857) (lf 3178785) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 138552827412566) (lf 3020251173) (lf 3020251173)) (lf 6644359235) (lf 1843297)) (node (node (lf 100615985488019) (lf 12080685108) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 10805813397) (lf 327697) (lf 10805813397) (lf 10805813397)) (lf 106115288719513) (lf 1761475) (lf 7449960527))) (node (node (node (lf 1613957) (lf 141304224686273) (lf 1613957) (lf 1613957)) (node (lf 30239724199971) (lf 128655075131446) (lf 30239724199971) (lf 30239724199971)) (lf 4228341807) (lf 123709890978005)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 131957099724906) (lf 15906250925) (lf 15906250925)) (lf 14295802051) (lf 141302345474265)) (node (node (lf 252219172996677640) (lf 15033475168) (lf 252219172996677640) (lf 252219172996677640)) (lf 101716973625493) (lf 15906480331) (lf 495455339820105770)) (node (node (lf 10805829787) (lf 14630469649) (lf 10805829787) (lf 10805829787)) (lf 279256166205636650) (lf 14832803989) (lf 1974385))) (node (node (node (lf 630801) (lf 3260675) (lf 630801) (lf 630801)) (node (lf 57727649128487) (lf 116561118134336) (lf 57727649128487) (lf 57727649128487)) (lf 292768064666533936) (lf 9298167940976811344076)) (node (node (lf 83418980840616371454885892) (lf 3244363) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040468655) (lf 127008023109831) (lf 13060772241828601151522)) (node (node (lf 50031738724379) (lf 327687) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168998) (lf 14027448519) (lf 68726792478765)) (node (node (lf 53330676293661) (lf 100065759117336) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 14967038103) (lf 141303419347177))) (node (node (node (lf 253959) (lf 3293455) (lf 253959) (lf 253959)) (node (lf 32438747488291) (lf 16643981384) (lf 32438747488291) (lf 32438747488291)) (lf 106115557105825) (lf 6376087631)) (node (node (lf 30238650343447) (lf 3309933) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446953) (lf 50033081278531) (lf 495453140528185382)) (node (node (lf 981886983818403986) (lf 14630469639) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953542185) (lf 62128917192781) (lf 16175177933)) (node (node (lf 8265006124671624773776) (lf 12885426216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187765) (lf 52233044189211) (lf 991288)))) (node (node (node (node (lf 1335443) (lf 141304224653501) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 128654940913716) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 68725718605909)) (node (node (lf 663569) (lf 3195173) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 131956025983066) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 53332622934096)) (node (node (lf 7895918115861830975622) (lf 12483338298) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339638579221) (lf 5436448843) (lf 66527500509225)) (node (node (lf 14832345237) (lf 12214255633) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 981902380739608722) (lf 132507192090855))) (node (node (node (lf 319495) (lf 141303956119745) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 105565599039546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405495) (lf 121510733455565)) (node (node (lf 1237139) (lf 3326265) (lf 1237139) (lf 1237139)) (node (lf 8707709976289488486564) (lf 138554572243056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 43435608825923) (lf 141302345441441)) (node (node (lf 119307817394327) (lf 15704563818) (lf 119307817394327) (lf 119307817394327)) (lf 103366241058964) (lf 14832738501) (lf 131407546245291)) (node (node (lf 10671579287) (lf 15435874321) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 121510330671253) (lf 508967238281003088))) (node (node (node (lf 1417361) (lf 3178761) (lf 1417361) (lf 1417361)) (node (lf 57727649128485) (lf 126456722931776) (lf 57727649128485) (lf 57727649128485)) (lf 292766964886405152) (lf 9298154428528259072156)) (node (node (lf 117108525670547) (lf 3211601) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 44535120453701) (lf 15906414757)) (node (node (lf 10404368998033204142098) (lf 12214255623) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 14966972619) (lf 13429788191944845393964)) (node (node (lf 87046201075363972919820304) (lf 116558433779736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860085) (lf 136903762043093) (lf 141303419117745))) (node (node (node (lf 647215) (lf 3227925) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 123159530176596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197695649) (lf 105784551419033653416149022)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849709) (lf 12175256455500821782594) (lf 131407143297191)) (node (node (lf 4093878299) (lf 15435874311) (lf 4093878299) (lf 4093878299)) (lf 66524279119913) (lf 123709085573325) (lf 16980484301)) (node (node (lf 2885984291) (lf 14630469672) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 50583642390554) (lf 141303956185273)))) (node (node (node (node (lf 1089541) (lf 140754468831420) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 102266795671606) (lf 810742502000967812) (lf 810742502000967812)) (lf 4362592315) (lf 53332555767885)) (node (node (lf 1712273) (lf 3227943) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 128657893703776) (lf 7315365933) (lf 7315365933)) (lf 1663171) (lf 53332488618016)) (node (node (lf 18143619768341) (lf 1089608) (lf 18143619768341) (lf 18143619768341)) (lf 31339638464533) (lf 6241787981) (lf 16712081641)) (node (node (lf 2214846491) (lf 12885426193) (lf 2214846491) (lf 2214846491)) (lf 1116998273120780468) (lf 6174711828) (lf 132507192058031))) (node (node (node (lf 1368199) (lf 1157563659344150720) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 119859250413626) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372703) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3195205) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 56630151028807) (lf 9445746397716005126304)) (node (node (lf 119309428072601) (lf 16644087928) (lf 119309428072601) (lf 119309428072601)) (lf 279253966913945622) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 14966579351) (lf 16107044881) (lf 14966579351) (lf 14966579351)) (lf 104466222637226) (lf 6308945942) (lf 508966138500743216))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 3837138962656239321096) (lf 138551351017536) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115691389089) (lf 6510338139)) (node (node (lf 117110136316053) (lf 3277151) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 57729796874309) (lf 15839297700)) (node (node (lf 102814874558611) (lf 12885426183) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 16040845519) (lf 132507057873101)) (node (node (lf 123705863954585) (lf 126454038577176) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 136904298930389) (lf 9445818464107209818288))) (node (node (node (lf 1695889) (lf 3162391) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 136353669906516) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 123710025162959)) (node (node (lf 84023517438318590189256710) (lf 1187845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1080961229026328720) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 16107044871) (lf 6241394717) (lf 6241394717)) (lf 66524816023577) (lf 1008921229322190992) (lf 62129856929895)) (node (node (lf 3422871587) (lf 16107044904) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 14832853147) (lf 140754200363192))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 68726792364093) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 105565196386356) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 999920078253801626)) (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 128657222615126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 1008928926708908190)) (node (node (lf 100615985504407) (lf 327685) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 129207314800843) (lf 62129454243881)) (node (node (lf 10537361557) (lf 16912539772) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 1745091) (lf 7584210991))) (node (node (node (lf 1122437) (lf 141304224751841) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 119858981978166) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148527) (lf 68725718556749)) (node (node (lf 1812127763) (lf 3260715) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 131956831289446) (lf 15906218155) (lf 15906218155)) (lf 11953832472922519257092) (lf 123710025179297)) (node (node (lf 252219172996694036) (lf 14630469637) (lf 252219172996694036) (lf 252219172996694036)) (lf 270245118056103956) (lf 14027432139) (lf 59930564976683)) (node (node (lf 6375596059) (lf 14228267092) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 14564368581) (lf 1080995317913600174))) (node (node (node (lf 79174032212100) (lf 3195139) (lf 79174032212100) (lf 79174032212100)) (node (lf 31338833174565) (lf 136351925076026) (lf 31338833174565) (lf 31338833174565)) (lf 860289795624386718) (lf 139103322218653)) (node (node (lf 46732801187861) (lf 3227975) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 7969822190145161576584) (lf 1187975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 6375989323) (lf 62129722712141)) (node (node (lf 53328528793625) (lf 16912621692) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 14564384919) (lf 141303419363537))) (node (node (node (lf 253969) (lf 3211535) (lf 253969) (lf 253969)) (node (lf 32438747504683) (lf 15435874376) (lf 32438747504683) (lf 32438747504683)) (lf 106115557171377) (lf 6510338079)) (node (node (lf 1237015) (lf 3178861) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 468418346611146760) (lf 495453140528414790)) (node (node (lf 120409073868947) (lf 14228185172) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 62128917192783) (lf 139104127639757)) (node (node (lf 123708011454617) (lf 12080021544) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 1008925627905638552) (lf 2039929)))) (node (node (node (node (lf 1204359) (lf 68726725247036) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 119858847760436) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 68725987057755)) (node (node (lf 139273) (lf 3211553) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 123159932829786) (lf 4094009387) (lf 4094009387)) (lf 6644392003) (lf 53332690051153)) (node (node (lf 118209782145171) (lf 12214255621) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 1053962173263995074) (lf 66528037642313)) (node (node (lf 12684894365) (lf 1187880) (lf 12684894365) (lf 12684894365)) (lf 136902151184567) (lf 1761427) (lf 7449960495))) (node (node (node (lf 1105927) (lf 141304224555201) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 131953610063926) (lf 56628540137507) (lf 56628540137507)) (lf 4228341791) (lf 123709890977997)) (node (node (lf 10403094675) (lf 3162419) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 136355146301546) (lf 12684992677) (lf 12684992677)) (lf 14295867589) (lf 123709890961569)) (node (node (lf 101715094462613) (lf 15435874309) (lf 101715094462613) (lf 101715094462613)) (lf 103366442524836) (lf 14027432133) (lf 495455339819909162)) (node (node (lf 10805829783) (lf 14630920282) (lf 10805829783) (lf 10805829783)) (lf 279256166205636634) (lf 14295802005) (lf 62129856946225))) (node (node (node (lf 368669) (lf 3293443) (lf 368669) (lf 368669)) (node (lf 57728185999399) (lf 117660629778496) (lf 57728185999399) (lf 57728185999399)) (lf 292768064666533920) (lf 8265136760400524181660)) (node (node (lf 86321931657363) (lf 3260747) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 963883583311200390) (lf 15906709701)) (node (node (lf 50031738740763) (lf 1105960) (lf 50031738740763) (lf 50031738740763)) (lf 104465954168982) (lf 14966989007) (lf 68727060930637)) (node (node (lf 53330676293657) (lf 102264782405656) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 14430036119) (lf 141303419347153))) (node (node (node (lf 385031) (lf 3326223) (lf 385031) (lf 385031)) (node (lf 58827831894059) (lf 16912449608) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 6376087583)) (node (node (lf 47830836387863) (lf 3342701) (lf 47830836387863) (lf 47830836387863)) (lf 91880723694654925561987088) (lf 58829174300739) (lf 495452590436827174)) (node (node (lf 1286173) (lf 14630838362) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 62128917192777) (lf 16175177901)) (node (node (lf 8265006124671624741008) (lf 589864) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557187757) (lf 51133398212635) (lf 8121024568)))) (node (node (node (node (lf 1597587) (lf 141304224522429) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 131953475846196) (lf 11611185315) (lf 11611185315)) (lf 9298023808193998979228) (lf 51133398294557)) (node (node (lf 1187977) (lf 3227941) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 136354072559706) (lf 7315267629) (lf 7315267629)) (lf 1614019) (lf 53332622934048)) (node (node (lf 7896026202252887867526) (lf 12885426181) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33538661834789) (lf 5167996997) (lf 16175145191)) (node (node (lf 14832607389) (lf 12215001142) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 1744981) (lf 132507192090831))) (node (node (node (lf 581639) (lf 141303419248833) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 12482838586) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 139103053766869)) (node (node (lf 1269907) (lf 3277117) (lf 1269907) (lf 1269907)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (lf 47833655337027) (lf 9445746397716005191888)) (node (node (lf 101715631349909) (lf 16107044869) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 15906480325) (lf 130307900137643)) (node (node (lf 12819095707) (lf 15436226662) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 990910679573102740) (lf 508967238281003056))) (node (node (node (lf 1679505) (lf 3326217) (lf 1679505) (lf 1679505)) (node (lf 57728185999397) (lf 128655746220096) (lf 57728185999397) (lf 57728185999397)) (lf 106115691421873) (lf 9298167940976408625308)) (node (node (lf 117110136283283) (lf 3293521) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 57729259987013) (lf 15839592644)) (node (node (lf 87421711769747) (lf 12214919222) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 16040714443) (lf 13429788193594314162220)) (node (node (lf 88521357631641) (lf 117657945423896) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860077) (lf 136904298930391) (lf 9445818464107210014928))) (node (node (node (lf 9961593105864873607174) (lf 3277077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 126458065109076) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 123710025195735)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 12175328513094859710530) (lf 130857454854342)) (node (node (lf 6241361947) (lf 15436144742) (lf 6241361947) (lf 6241361947)) (lf 66524279119897) (lf 132505178595533) (lf 16980484269)) (node (node (lf 3422855203) (lf 15033172008) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 51683154018330) (lf 141303956054201)))) (node (node (node (node (lf 73733) (lf 140754468700348) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 68725987057749)) (node (node (lf 1204243) (lf 3309863) (lf 1204243) (lf 1204243)) (node (lf 3984766962290204688420) (lf 131956428636256) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 1613893) (lf 123710025212121)) (node (node (lf 13745439023113) (lf 14227767301) (lf 13745439023113) (lf 13745439023113)) (lf 33538661720085) (lf 7315529805) (lf 136355549880550)) (node (node (lf 2214846487) (lf 12886089792) (lf 2214846487) (lf 2214846487)) (lf 1116994424628740248) (lf 5704810516) (lf 131407411994831))) (node (node (node (lf 1630343) (lf 1157563658807279808) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 123157785346106) (lf 819750800901554310) (lf 819750800901554310)) (lf 105015911309487) (lf 123709890928845)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (lf 3154468903) (lf 56630687899719) (lf 9445746397715736690848)) (node (node (lf 6789122479188201341064) (lf 16912449541) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252231819058266134) (lf 5436465227) (lf 129758144315562)) (node (node (lf 14966841503) (lf 16107315312) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 5839044630) (lf 141303419363565))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 3837174991453258285064) (lf 14227767368) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197744825) (lf 53332690034719)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 26941189365801) (lf 468418346611163204) (lf 129757942939812)) (node (node (lf 120409073885339) (lf 12886007872) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 8781650092566125297862) (lf 132507057873069)) (node (node (lf 123708011454623) (lf 128653061865496) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 123709622493337) (lf 9445818464106941382832))) (node (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 138552693194836) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 123710025162911)) (node (node (lf 84023517546408279781031942) (lf 1089553) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691421747) (lf 120410282221763) (lf 130857387475110)) (node (node (lf 4093878293) (lf 16107233392) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 1080978823360118928) (lf 7584211051)) (node (node (lf 6644097059) (lf 16643981352) (lf 6644097059) (lf 6644097059)) (lf 106115557138605) (lf 121510733373595) (lf 140754200232120))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11525ffc56f0f692ff617f833c97f7072420f845297f31fa44e14bf781820c8a5fac0c50b3d2fce3c489ba97e31e243744bef8792113a5f6c37106022fae1e4832097d321640284be786be1fb256cc0c50b3921164228ad897cb10641e3847c97c712fc2dd4be187be20325efc0c506452b4613582710be617c40a6815109e613ac56a48cb95a213d2208c8f51195103e208805f081d2d564168bdf167e1dc45aa4bdf903e20743258b72971f15ec5c74b3f880e2cfa5eec5330a5e1b5a5edc58b0b0619525ecc79d04721be25e9cbd317af19143ba881a97a72d6c5e94bd583ca191c35d4bd3903620743238b3e97a32bdc2854bcf8e2629b25d5c4cd17552f3629a84b0979729942eb8a6097931e743ef4bbf813202744d589b30bae1afa5ddcbbb0eea1ddc5df4bc78e022f160158bc3805a1b6a5e0cbbb0ee61dc45dfcae300ca2ef6203881e9777206c40e840515c52ee61b9804102592b8e31e8ae2976f079c0a34bb588060cc25d9c21f04bd2ec620d844e975f0dc43f64bad859a1f5a5d5c79b0ded2ea63a186d6974f08ec1a84ba5843e0cea5d1c2af00c92e0e1cb87fe96930e5c3fe4b4392762d0c5a4812312062e0c5d04b67843e0d425a4cb4312762d241ab80e7004600845d18917105224fc5d2890f17022d9a5d2c35b120d2e8e1b6890696cb176c4004b4992162d0c1ab893b16ca2d241ab8b650e02039c011801f08922e8c4878b5f162a087c5d28937174e241a5a4c917106a24ac3f983570246240c07388fd11f200745a44ba785da09725d2c7f30246240c07388fd11f200744188047028e05140c681b103d92e8e1b0890696cb048c5d28902968b1d0c3dc4b439276048c4818b83168a243c5a188010e02039c011801f16ca0d425a2cba3168a242a5a1c12312062e8c485802300420e445a1890e9693011c0a280dd1692247a5d1cba30246240c1cb8b830ffd2e8e5d387f30246240c1cb80e711fa23e400e8b63123e03745d14ba78246240c1cb8ba590022e0e2f08b829747011c0a24b9b85da098a5c6c1c3028d2e2e2b086bc971312fc3734b5786ee1fb2091c12312762d5c1bf890696af048c5ab4b8790fa23d44464b85879e0eba5acc37d0fd92d1e0128021168d2c6e1f6832e90df0dac3f6485380ee214c437412397362c6c0918b5917152dc61ea83ae96cf244c1808b8c96c315bc34d4b5997122e1a58dcb9b01e2243c0738b5916c22d9c48b838f16352d9e5b881cf170a24aa5b0c90f16e22d845bc890b0046007c3fd8701120e098c011802108960ca25b0cb27122d2d664878b59125620d44138917127e2d844858b150716087c5b34b59921e2e8c3fb8b71039e245c4148b81127e244c5d2890b162a087c5ac4ba3921e2dc40e7891710520e3c49f8b8112262e944858ba310012e960118b0c97471c04011801f162a2d9610f8b6497430d5c3ff4b49804a00845a44b9f892613425cdcb9b17052e761c588009737160c4914b998eda01925cbc403103d2e563ac87da972706fc16a844297231d0c4054b8f8eda1f825b9c77116e52e361ea832697170d5c58dc7fd0e022c6c38c892e9637009400f8b1a97130de44834b87922e20d4419892b126e198c34d856f12352e162ee8b8396c6247a5c0c435069d2dfe16a808a96fb183c34b4b7b8e361fea5bcc38b0ffd2dde1ca87fe96eb1c243f74b738ee60192377c7890ddd221647a888496e3008400f812c96df06fc222488791ee221a5b6c3f3077d2d6641989370046007c4838b5904bd2dae201838708f52da61fc83be96c3008c0108b6096cf008c00f8b63123e1774400870116cb097c4834b63804a00842cf4b6187be0ca25afc38b069d2d761e7880c96b71ddc0324b598e26246a5abc7ed12752d56324881a96a7175c5a8c8350ff52d3e2ea8800969b17543ff4b4b872a1ff25a4c829127e2d1e30f85a2968b008c0108b4385fe0c925a0c387069d2c3e2eb8b0e967f10140324b3d90521ffa59dc6c30f121b9a59cc60f10192cde25e86e6966b15e435e4b33883a113244ec8f311392cc64148b2f871e1ff2596c30106492cae1808b29804600841924b27871e1ffa592c7190ff52c8e3b0881c964312cc2dd4b1f872a20cc3fe48c791e6231a58ec6c30fc92c6e48d84bf09c52c661c38b178806120258ac38b06a12c4e2eb8b118e362c3e41887fa914f23c44534b0d86020f541904b0b85fe0d6c1924b098a6a0192583c3ff00c92bde2958af6960b121c28b84f5094e232c47a88ba96071b6c36c85370ede0192580c6db0db214dc2584afd8ab62bf257fc2830e812bf616c808a95f71df454d4af98b7a276c0788a2895ef14b440d4af581f203dc5784af393b603145084af1845e08c4565cacb000d2bbe05c859c95db082c36e4aeb81e20cf2574c22b0675212642480bf108e001a573c21d0db92b962c9859100352b8e31d806495c30ff43b44adf8e761d04159852d00c9219e433885b80a2212442d4add8efa1ba256dc845017e2b66421800695af142439f4ad5800e014442188f510b12b4e47a884295a3232c47a88d28ed31da43b38064959f0fb41df4acd87be202a565c077108e23dc4334ac990ce01da563c4950e712b1638187ea95871c0c3f44ac186e2287a55ecabd143e2afe1bd89e8957b0da41b289ec95772ae450f837114052ae61af8365140d) (q (ReplayFast.packedGroup 6 0x18c44d9807b00fa1e9c3318b210ded33b636d8ae584322b92675cb1919d3162c4d54ce7839e113a672c7010dcd338e4198b7a99c31c744004c5398a61fa266fc715131d33764048cd9813a026c3a187170fc1335e361878918f1332e3be86e6996b0ddc3f84c87839e1a7261ccc811315308e04d80990832308c61c847e97e7027404d877b0fba321c3ad8bf3136d308e04d809918453226176845498d70bb46124bbf8282262a58ccbbf00a6015c32a85831631316e65586d8989f1c6437c4b19977e271c304880d078e1a7c04e8b190132014c02b8bbf0ca61afc627899f18af20dc41a89bf1996270a627c9ab135e19a458c805300ae2efc32a89c70c1217cc0a58c5717c2264c62d89c3189e1fb262dc38b0b5a0cc262bc44919692efe5df8c5b1386315c63589bf191220b4380898f133e33361bd87f098d7268c62d8c8b1385315e5df8b19135e1a7c04e80990c121afc4d98c6b18ae26fa663c65d16b131ae04e809b198d316e5df8b190d3e027404c8c47137e33344dd8cd70e021c644d189b7131e1b0c3be8cd9136615bc66e87ff137e268c2b7898f0e3226dc3808c6b0f76265c1768c5a99bb20a44cf8cdb85da1eea66cc8270d7d335e58c805300ae1fec40988270c9e16ac36b4cd58e0a2e22635c70118d61ba2666c07d00ae1d8439c849d0a152efe58c807b00a601f402b8bbf199a270c66a87a90e321b5c3fd88270b56193a66ac07b00fa1d843d34ccd977e26fc665c9a319171c3c3f44c578cba320a5dfcbbf0f2a26dc6458c478ed6027404d88250e3a1f825dfc76b163226bc04e809b0132025c02980570c122efc38b86d70fc22094416882b1386267c4d9864f0cba16d434b81cf18ae262a5dfc07b00fa1eaa58cc69f00a6015c665868d0d5a311c4d58bbf0ba617644e1865513162c643f64c47999a270c02b80531996177432a85e31316269c4d786ad0c1219a456c899318d22c5c4c585b900f601e4304838b0b3a311c1fc844318862d7a58bc09b01320e5458b4595802a00642ca4ccd935e19a46664cd38fc60cea57ac33d15ea0cea434c86900ed333666687ec99a31c5c36b4ccd999618246668641134e268c2cd85bb199f135c3f44b1986fa0dac1bb899f132e2c644c94ccd86ae332c356805300ae18244e386550bbe32bc4c5837d133d332e02980570b4a193a664cbe3136d331e3b587dc998b10ac6144cc38e8a2022658c0e70679317604c8097072e17846594c4f86ca0df462e89971316040c06e8c4e95a7001c569888c8d3f32c434f807d00f21a24316868a995b027404d8cac99831e0465fc22b0dd932f63f186e8997715bc65cc7810f6932de4df807d00f61d0c3a289bb0e321ea439c4cb580f601e44cf8445101a0f1c1e783bf133532ce06e81489963160c34f4caf813602646328480995b1f84655c743101132a61ea880c994f1c443f54ca58fd61c444c74ca3886a266a650c833193f32044cf4c9d8132025c0858c9b8722051a64cc77d192f1b0c3734c9585fe0c82649c14b0be531561ce80dd07411a7e62a805700a61a7c648c58b0c9d323e38087e90e3a270a646c5db1705322e4e187e90e16263a644c09d01361f7c40987da990f027404d88250e361f7a642c7190f51320e5ac89a29903073c34b4c7f841631ee062832498f308ac3744b598ade1a5234fc9a70c121a7c3518b5913861ffc3fd8b25136e31ec63c899298fb0bfc3f24c79931e31f44cb839118f131f61ab82ff0456301c4cf839918f131ee1ab8b7917062ddc4cb898b133e263c4d1804118c531de176844c96b3269c62a8b5913261a7c5d7899f18ee2f9c4cb4c778c1231dc63ccad9131531de04c809718e7042c1c6814696b33154351869f18e62d644cb87ed013602641ab8365162e267a5acc099012e2c644cf8c0516b2262c085814698eb014c480810b021e038258cc09b01322c62639cc5500ae014c32b86770ca9315603e80790d121a7c62a4c7182f21a5a637c49f0b3531ae115898e98bb026404b835706fa051c4c54c55934e31744e18c550c1231ac636c98b0fda0dfc4c74c6b8132025c577814098bb01f403c8c5d0d461a2262ecc5d0ffd31a6622899698cb0f1c4064c5d98aa26ac4d386590c12026404b8c5d0d4631944c58141017216744d34c6598ca2b644c94c67897e268a632cb79072e265c622898a98c71c0438c871d136e26fc630c22b18bf0bb41304c5d80fa01e43444c5b871e267a62cc6590b79315e602814898ab19646264c53931e314638a89a2989f026404b8079128e045408c8389029131360738c4b8b7a26aa624c7150fdd311e05c80c50662264a622c0f10b79310e03c8947016a0452620c053120202c40724c3f85da1eda61ec0e716be265a61dc59302d130e61c78996986f198c34a485980a213d42088858986b08ec37f4c3384761bea618c60b0b3930be318881e96c3073c5b04c2d8c3e1672615c7b50ade268a614c3070679309e1c5832e984b15bc3de4c23883210ac23e83f31335308638087e8983f0e1c2404c1d867609142264c1b9366306630f8808982f20ac4114c158e862082609c1cf083a113a608c71b104a1ff2607c94311fa023405e80c315a9303618387e4981703c40954c0985fe301e210833a980b0d5c3f6484791ee211a601c56f18031dfc3da486790ce01da14cc2990526) (ReplayFast.packedGroup 6 0x10a022c0310089004e009808a80230044045400f801e022a00dc97f0035255e4b5801a92a7259c00d494f92be006a4a5c9570035251e4c3801a928b25cc00d48f99306006a47bc97b003523d64b1801a91e7254c00d48f19296006a474c977003523964a7801a91c7256c00d48e192de006a46fc9470035235e4a2801a8103020400d407f80fe006a01fc03f003500f601e801a805f00bc00d48b991f2006a041c083003500ee01d801a80a322e402840079172001a45ac8b91169215e45c885690f722e443d407791be01da427c8df109d233e46f88d690f3237c43c485f91e2217a428c8f110a12136478884c916723c4467486b91e621aa425c8f3109522be47988b2912f23cc44b488191e6220243ac8f310e9228e47b88e8914323dc451489591ee2252439c8f710e51b3647a86cc862323d4188489b91ea228243ec8f5113521b647a887c8d9b2384366486b91c61b32431c8e50d990c46457831080ef21b403b485f90d601da028c86300a1217642e805090a3217c028400790a2001a427c84f000d213642680069097212c00347038e061c245354c6386c2318a578c03515e135fe3f68aa09a0f00fc6834bc1905a2f02421c02310851bbe36186ee9a0b00fc6824cef871a33ba5eac82f17a903f601980fc85e3024c17841d1812207420eac09103a9074e04881d28197008406540cd80420332177c09305dd084e01182128423008c10840ff806603fa07dc03301f508ce01a8232846b00d411a44c7806e131a253c025094d2c160128b04895300942544571812a15c2021c01f008515ce04a8572808b007c02240c9804203226bec8291a5d32761ca8b1a962f20a458b4bcd8bb632725cac71717292e7e01f8b9e89a700b45e644cf807e133a268c03f09a5011e01f84d0807300e40234581813a16022bec09d0af915fe04e857e81c700a407140e180520382072c02901c90bf604d82fc85f7026c17d41e9813207a20f7c09903dd07ae04c81ea95fb00fc57e41138076044a08ac03b0229045e01d8116848700f4121423f807a08fa08cc03b023112c601684b083db02640f64241807a090210ec02b043934b60148d2c987314a461c48438d8a1b1c0038211108623d44494d7b839e0dbc2274d7980c6105a6bbcb5914bd35d626686fe9ae71af435b81e70bd135c63ad881c9adf1f642a887e09adb141c3cf87389ad731144ea4d6986ba2baa6b3c4930df5359610f84b30df5358e39a86d89ac319a45394d5f830a11ea6aec7ed14f9356e3b187390a521b5a6acc1b9077d355e3ae875f00c935563b4881c9aa709ec1de486590ca01da6a8c4fd0e71353e1538286992f12fc64b4d4d8a521b726a5c4e509ce12142544d498c4a351e1f3880c9a8b03041f383229a8706041914d41840a0ef2430c05111be218269fc6690b7534f63a2880a9a77183c5394d398d661f8269bc2ff01e20d7419f4d358c1e330a699c1e508f9211e4238006917f23cc45f42bd857a0aec19d4d3185020ef245ec8d511ee22f2697c3f3103934b6057818701c934ae10383bc9a53183c4044d278c121a5a692c0f113a9348e11786c70dd1348614183bc9a3f1d1453c4d1d83861a6a68dc1df02ca070268cc3c710152b7e1e283bd03122b7a68bc3ed08ed34563b0873a97331dbc5cc48c391ea230a689c30708560eba688c23b06a9343e38487e89a1b03c42df4d0b8fc61b9a599c9f7153e28fc1768b329a1304a409381cf13ee01045324d07899e15342ad87da9a0b110457e4d038c9619240324d018c8a191c0324cff8cc21a6c2a085ba99fb11ac22d834c99f70184031840c972717441a78b9306a133e60df844299ef15bc3be870519eb1d143da4cf186660cbc0c980e099df10f4083834e96032f0c5804ced860e106c19d4b7f807a2dfa656c71d0dbd32ae40d87e1032e0aac2064ca186020bfc50e4c9f8c0e1274286486591ea219261cc4950a192efe180832095cb04742ce46579632195c675863113662b944db866317c6268a32bcc39137e2c6432b862d1366271c6758609177e17844c58ca10ff21fcc3318caf193d32864e38663194232b25dfcc39137e182458c8ceb15ca195c31689b30e3a26dc4d184bf138e027404d8099012e198c65587e11066267c36b85b50b821a5c07381cf177d32de17687bc9873195c4d18ceb163218b44d9860919b9195e4e38ceb15ca26dc34f809d0132014c02b8609134e195c61c86bf0bc6262c4d184bf196e26fc38287810dce1b14363859b0b3a20242528751181d32de04e809b00f601f438e8c838fc21f7c3ac87aa987320c458c86090b36202424f87430dae17ec65b4ae598721c645ca89bf15ca26cc675860919052e5604e809b0f2a2e52572c69f163218c44e3862d134e1c643048ced106a267c480894710122f843a1899315ca1b62676c09d01321afc2f1898b1202251c2ce859b018a127c676899299bb198c5ac4c398e323374675805300ae182467789c70ff633c441888331366195c4cf866317c2264c62e8c3899e718244044cef99d62c64304863113661fec41289bf1907198c6414cdd8e3233bc675805300ae182466e86ad1366195c2f0898b19e220cc4cf8663190133766778cdd19e3015c02a8cef0ef201ec03e87a70dee33ac2dc894700fa133c24986d699bb271c3048cdc99df311c6758b190e32))) (q (q (ReplayFast.packedGroup 6 0xf246bd844d13ae0bb42f08a891c471c743fd4e1f935624941808dcf1c3e2a1a710c35b15d1387e4b489a912462c743f28a850d921b2c38c87fd1bb20d5c1c789d714c228946f3c42b067a0cec07680e9043e089c42586f90df621a43bd84b309e2158c2a440078602165c00389f51bce294470bc41d06da38561e48323075e35ec2278171014606740aa80cb10ea22226f3c9af1252373c5498b1d0b7a2a4438c87fd1bb20e3c4c340078602165c0038907129a379c4f6841d07921f942dd85bd075a0ebc6bd848d0402053c0a68151108a21344388883019603ec1ac83229bcf24244c78dcf13f62c744fc87190ffa37641c789c9188a27a2003c3010b2e001c20e836d07921f945df83230b7616f41d78d7b004608340508037091a05346f340079b86385436186c90d96385c38c8bc50ff61ff42f080070ed6311c70886d7095a12bc2d88823167e0abc1cd821d040630cc37c8e1b8ab6133a003c7210b761c645e287e70b2e00dc2598e130df60b5c3d3853d0b0e16f46e88b431c36001c52c89e1071e38766228a2e9c37027c07b80eb007a08ec4e64e179b861b0c49889b714aa385c553876b0e3a1b5c25787fb167e16c44114e178d86165c3bf85bb0b7a299c361892f12ea26d436586c90e2615bc25d87b5000e1c8c0a885f69c2b387470b876b0e3a1b5c70a8b7b0b62206a70ace1517c6386a70ec7e70b7616f46e8803709662d0c70d87130ade12ec25f8b590d363854308860d033e384c3bd87bb05c60ba44334e1b94963866534891d1346373a70bcaad14b226fc49c8dce9c2b24c44db8a551b9e2a92709c7190ded38463b58dff8e3a1b62371cdff0dc6383e4f38e0d9bde2862704c7110fd137be5048dd58e2a1fa2003c007108a232443884c716b218443068dd5041e2fa2371c6e3151637a44f946e39b4e370c6f789ff0b762ebc3f687e9096627b46d487010dc627e461986f71c12382e4fe8df58e1e27ba6f7cda71b8637ac6fa8de90602165c49d89811bde10741b683c91af60c8c1d783ad177e11340a6815103ea083c17080cb10e2381644d88450d9209d26f7ca5b1bde1b0c36486cb1c09381e06d85b69c0b2aa452d8def060216ec2de84b301ce382c7028e0709662aa437d821f1c1a30cc518835b067538362598aa90df61bdc16b8def127a270c6e789c1130224ec7048ab30f4e14f42c388f9013e211c42288c5098e1c4c2b78b590f6a1844306874917d1381e3808717156629b42b7869b0f76067c1718e069c1712cc6f7893d1386373c4e0898112761064217842b085a28c46888e051c0e1bec37b823d1c121e9c29e88691096027c2c388f89c131dac3cd86d90dae087425782f90afa1f82703c9c1130224ec3808717156629b45ac856f0976184430687b515921d2442d4e058ef61dfc37b87171565380e2b78e0185c61eea6ffca1b1bfb2adc6fdcde9140137e654589f31bd228326fbc9f51beb37a454b4df3885e10b44334df19bd2296a6f7c93d1386373c5574ded93ee37ae5508de986ea1fb26f3c0cb109a21da6f2c71b0ff9378e3ff838f072227426f0c5e11bbf0e443ff4ddd82a22b526edc87f01f537662f08dc09baf21d442e4dd5860218443068be907a20c9c5df80a106e6032a6e9c56f09c9374604a80910d35373e6dc864b0c921da459f881c9b9b14f44324dcb935e004c007801111c137262dd8dc791861a526e2c4a7000e2302461c48d0a8216742cd80bf09aa146c46145998b320c9a6e1c3010fc937061cc87fe9b7f212c4444dbd833e029c0b881529b770e443fe4db99036207c20387689187129c45d88c3108a1b1c2634db789aa1a525c3c19f029a05440e88b8701f536d60e88db390a22242459c1d109ee22cc4484db194ea29cc32d8a709b5f221c5644dad8fda0dc66d6837b06e2279a6d6c9ed06ea281a6d5c7ed1b5336a41b48375140536a64f3835f13d10e9e1d385f29b4f369454786691505369632e86631501368e183833a9b432a843078a9695bf0a0c56f45678ada159c4334d9f81be10041984d9d81e217021b5c36b13d20dfc4e6436b86d60da44e44d9b973201946ccc4af0db9365e16982d70411365611c86fe9b270a0c6ab873a9b23355c39c4d8f93c2277467b89d295f32be45414bf18d862fc26c6c41d0856287a6c5c56f008213926c4ca4114560c1c21583ac9b0f15743d48d85810a1a22342c02b00520cca341c685010e1a0a3e6c7c50f9a1ce26c1c1bd022936060de811895f72bec54e4bd3812e00e25d8c03902912db65b689e906c627225b6c37906c227324c3c9d901e2289a4c1ca810c1e2a0a4abc9571012202c1ea8a110c1e283a4bfc2fd055a0a8439d497b807e00f437f49778dba258e102896292e70d5c1cb838b13c228bc0e78bb092af255c404496f88360d84226496b8e720a9c3a04967839e0de422a4963854608724afc30708360d84574495b958e12bc285873892af28fc3078a3c92a720bc5e9401b9272006a4a7c92512ad252e4908952928f24644a749459222252a4a0c941128d2406496894491f324f447c48f7926a23da47ac91d11e923ce48688f291e3241447848e9926223a2472c90911c9238e48a88e291c324a447048df886a2db246bc90111bd22e647f88d6805f23ec017408b803a22e201cc0270071010e0478042808b023c02240438062) (ReplayFast.packedGroup 6 0x39444948a7513ee001c7498e7c9d33176c3fd87ff0e320e641c88a9b1d2f294c4af8a289d2b09bc1d94e9386ae0dcc3ff85db13b539f655189f7060239f44ed8e7b818a16743048e7a9d231c6438e8e8995361e0454f4e7d8bb61fec3ff871907222a6c71a8a289cf70c8c722c3c7103d24a672880071cf639144944e598c42187442d4e4786023962722cde91cf524a64948a7f15322adc3058ad913ca176c3fd87ff1d0a1c741ab841d079211341768ab492530c041d2892914fa24ec4c089c1152e182c32e87e50be617c40a68151029e13a416f8aaf1c8a1d8440e881b0e7e065c15282d30c9e0a1429a8d77840a1b7216fc48f15a21b2c27584f10e46211c4228be915920f4410782df053d24a61808d770cba199c3328a7312da26b449489af1c8e1c0438c871d1cfa2a4454a8a6315261e042b787b50f761d8414b82ed05c620745288865167e239c28987549c8f1fec2ed89d914c603145dc869115b135de6bb8a731d122a4c72387610e3a206c54a8a631d1f18245ac4e8986023a242ed89d906e60314192820b163a167c548849f1d1b1c6436d4e8b8c3a15a2744c3010ff639f638c8b1d1521379e2ed8dc09aef379c73e8d770c162b6474285db0d2a277c4e9856f1c8e3a1e38e89e09d0b1fec3ff8de31cfe0e644e687191c6a277273fce811c6a287a6bbc9a71242293453c8e471b721c746bb4e7d860210741e4836d075e2efc22783ad089a2ca40a68151041a083c04882ed05c209d445488a510c218342f887e5091e212c4bc897d0e3a391a6f3ce7d1cfe176c6f3835706e61ff44ea89d30e3a182c741cb5913c1379e1808e711652379c30587e50be62b6434b86cb029a05440a7894915a72b4c0e84de786022ca46e88e7112ca29344ea8a5f0fca2c743658a770e322cbc6f38a229cff0c043fd87ff1cfe182c58e8ad91d020e6438c89dc9d031c6452a4e7f949a1c641c78a771c6a288a73ec301083a0f241b68d7b075a11345df8b2901260954176824517e239f42ed89d51292182c5684e7d8ff61c6438e8aa69aef18246bb8a7a9cf727c44fa860b0cba39ec4ff859b0fd21a5426e89ee9cf727d44f8860b1cf627b473f87ff073239f273fc5db1cfb167406289c89cf719744a68907060216e420e83c90fca0ebc1d685f11af605440a78201091e272442385db10fe1ffc07e835707220cf44f44e659cca1faa73cc275114e21da73bcda90fd539d62ea87fa9ce726d44ba88669cd71b647358a529ce31b243f24e6f86022c72736c229044a2b2a735c20b17d939a655b83750fd61c545374def9bde279a733c60d0ad11c2e385870913dd15a62b486949ccb09542264e638db61b5c730c2b10439397e5ee857c9cbb0dd43f54e5b82160d3a72cc3d11caf083c1904e558fd22aa2729c26304c207cc11a4e518b06001a5e8c76117a2340c40d4df994960e3c5104dc9955a15bc5344bd18eee207415782a50dba1cec39f84ad0aae2f426e3c7e50be217cc58e86c50a2a14fc0a684f708222fa2371c7190e3a38942b78aa6800f369c00386e314fe2a645518a1b130a24fc546860b06022e1e6e487e48dc71b8c6fc86e31b4e371c50589e714222864507860b0b7a1fb42f9869706fe0da41bd8b869b8f369c3718df71b8e37b2727c3751afd371e18087e50b7600dc72787ed06ea27c44838dc69c9f00dc53e893b1b8f182c6e34e458ec21ce440d881d15ee3912371cda70dc629c44f98923135225a45408a0d15060c043058e391c8e2a1c3f2859d0b361b243658ad10be217cc34b80c7018a02fc24f884d108a13ac391814f0db622445f4820b03a20f44173829e9c731c7460eca8910f72d6453046e39b4e1b8c7238c1d142a282c5088a0f0c1616742cd85bb0b7a17c42f986950d2e028424284eb029a135408e84a7019221ec4604c1d8602391c6d38c1d1c7229d44b8892b13622a7458e8a9b0ffa0d5c3f285bb0b7a1b2436584b30df6087c72789db018a03ac2ce8323108a185c30983d117d1393e1ab8391073239365148d8d1b4530761808a7313ea1ff41ab8c1d13b203142cf83251c97127c10586da983b0d5c18083910732289c5288d8d079230745df4e398602391c6d38e39163a39265f18a689c8f1d8440d881d0dae14d4722c1970c9d38e66d387e70b7616f42598b431c72384c37d87fb0ffa0b5c2f383911c8708fc720c01904062c0271cc037060238e453b46e39c561c643718e3f94c62f8c54846e38e321b8c54d8e3b97c62992371c3010fce1b8c2dd85bd168638ea71ec0c5186138ee01b84bf14be38e63058dc70fc91b8e38c871d14ee3894553860b16b1001e6d386e3000e2a8c50d8e37951a38c471b8a33188a1fec2f089e49c6f2cbc3fd8a5d0bc210741e48d7b13c938d6215835b1c6708ac6d14e318e322aac717cbe314dd001e6d3800713ce28445078a0d1c5e281c20e85bb0b7a38c44c8895112161fec3fe85e106ae272c50481cf01de12ec34b8453089e1844306829505c2219a718c719142612fc5044e2f9c562cbc5018c451c5b37644e54e2b8e32284c57ccbe31411001e6d383a50602001c4fb8af914a60f241b68e11977e2ccc1058e1095f326cc4968dcf153a2c7454d8719165e376457c4e299bc62892713c2ed06da1132712c71914cd387e1cc8802800f369c00389f31502387c527841d06da)) (q (ReplayFast.packedGroup 6 0xdb41ad80f50cc60c74626c99713162f344d5431d9d8a3b546f140f586b60db41b98ecb0e860d5c768881f078e03d419380b9063a025c04c8997131604fc5e68c4c863b3b145978de31daa16ec5dd891d0e3212fc49840f586e60db41ad802304ae08341078251063a1edc07a8c47137d03d67628de31daa37442ce85bb0c42187472c87e50b7a167c01b848d17d201444478845118203d425381d109aa1a6a768c35b06da0dcc30486571d8a378c76a8b631c713b2e40e881b080a182432b8ae300120074005800d11f624146f3894f1d7f198c5c34ce9943e3b2c3fe8a4f1496198c2dd84bf1d0101b6027806d19d23b4475f4ed78e321c7476b4ed197e63b6275fc06d074a3b440278ce91db22efc1e383c91d7e207a76cc81d078e2efa76bc9390f0224c2768c05300aa195c206881e9d9b1e0452a4ec39d021c743c08a5899d3008c1808ec319d210bc3338ed09d872fcc76186631d992fce76b8bbb17e61d844df877f13753b5e3b0876b126a1dfc49c4ecd90363b0c3048e398b7600dc5c34ce98bd633a433286631c7133a675d8ce90ec21dac764ca570efe2962674c20b06023b3473f86d880db013c036866719d20c045948eb51c8e2efc1e383c9103e207432b8ebf1d922eea76acbbb124a176c4824ce9809e083c011806d0cc6199433383011d6a38e47618ec919d22eea769c63d17793b263a188fb11fe1dac49c8bc71d813b0e40e881b078e101432b832315c603144928de7120938e671c841d1d8d38e675a85eb1c723b0c763c58b149d3b0e1e4844f089a02441768daf0ed625f271cceb5041e083418085eb074a207440d83c70cae18f419183af075a103405f80c502aa016c444888b110e220445380fd067a38e452789d11d92287a71cc20b089e113404882ed05c2091412a8ac904ea2fc44ba897d0e322c0a036c04f06022ca47238ec700da10bc18d8e39177e0c941e380c5103e207430486571d7e2e1c5dd8925120a176c7424e39885e01c403680671c8e3ad41808b29041608347688e391d86207c1e38323075e0eb405f819d0d2e3b3e30e8be91c0b38143f24ec38c12195c7614e39885e0c6c180881d10360f1c32b83af1d9e38e2768c20d063601b40338e471d6a0c04594899f1da23afc3b0876b103e295c52c83c71ce20c8c1d780bf033a212c42e861d0ada1a62768c31b0602207476683c7143e0ebc767c1a306793b1e2f5804f1d763ad41808ec708563b3c6118ed3177e0f1c40f8ed110393b4e594820b041a38e46e88ed1103e0f1c1918ec3177602fc30e88fb17d21f943b088450d9224d2768c6091d8538e6594881d10360f1c202860906462b8c062802d11f624144888de30dbe2e1c2ed8e389d9f10b42f58ebb1d6a0c044cf8d8d1d9e2efc1e3881f1d7e2072767c95d133a2ca476687430ed629642b387b504aa1ee2766c95d1652207440d83c70c120c8c5c380c5149e3b2e4e88ec98bb6378a763c5eb009e3aec75a830116523b1c1e38bbf06460ebc10680bf018a0554444888b110a22340e88ec91d96250c32b884b103639c43b089ba9d972eec1058eb506022ca401688ff10a2187476186dc9d932674428861d0d2d3b1e2f5804f1d76207c40e86090cae3b0c75f4ec592222eea761cbbb0ed624e45ac891c9d831edc3da82e30acd3afe48c8ebd8eee2b8a75dceb506022ca420e83c91af611345df8323075e0eb417682e105ce091410680bf02aa368c444888b114e09d4738884b12aa25244be83911d731c743fe404f809e198c75bc58b13e53abe1e4841d0bd62efc18d8eb91d5d013e4c78909009e10bc75d8eb706ae0c041e4836f075e27240d187ff0bb616f44f94ebb809e10bc484898f1d6e0c6e1e481c9089d013e484898f0fce0c042f5831b009e0a2c1e88ae310363ae45df8327017e031475d826b0ec227ea75dc3b1075a0554215841d111222bc1c24eb987a224244c78301051a0eb45dd841d13d93ac607889c89d5f3ad4180841d07920ebc1d68bbf0646028c757431b9212263c18d86211bb627b45e089fd1bfb2d644f74ddb839a1a5a18dc909131e17ac18d8eb7120e2634180841d07920ebc19380a302aa222c4288e8b13dd0c6e7588357120e2634180831d063637f44f6841d06de0d641d789c90ffe176c4f9859d0b7a39640538dda9d6324244c78eb51d622efc1e48eb7977627b275ac30107a63ace06383229d630c042f58dfd13da10741e48323075e0eb405f8eaf83ea05544448e17912e08426fec909131e2eea6d7c301083a0f241d783ad064611340518155057236ba494c0071c2e24a46fe4ead836611f2755c013001e00f2754c72d0a321cc2730c6db0dae080c7304ea78eb23a82752c7650db93a8e02084e69d431c5c36c4e9f83a21a6274ec7ed14b53a6e4e18bba9c2f001c4948a7f1c2e198c728c5831519385e70b8a009c6f2ad43c08aaa9c2f29fc70b8e369c2b0c0420e8e149c2f175473a87ff0e021c7438c8ab514de2aac2b78e350f0228cc3dd838f05da2972494c585125227c2706c41d07920c0419183af089a35ec22780a302e20b84065887510d124a649089a7060217ac5dd8e171499001e728800713ce286c4948e0c9d271c54504492994162844507860b0cba166c24f8ded0dae1dac4944ded8e3a24a65048b59142d001e49480071bd939f63ca86f6800f) (ReplayFast.packedGroup 6 0xdcc5508f1d14a53cc64d8892b1e5b0c041ea8ca9101614947238f2b8c5605dc1d74e8794ea10745298e8706ea0dcc5508f1d9bb2276a743c41d14a629d44d8892b0fda2a846ec89db11b70c041ea8ca9101614947238d450c5718ac42888da9baf099c2f58301000e0f547438dd713e226344838f2b06ae3c2c6548d4910160ebc1d68623052221744288875112e222c79689ff1e6227241b7835d13da27a459787ff0baa27cc4f78ef302aa068c0ce85c10d3612fc2b78f1c9e6317843ff4f2d86ee3cb2797c01111c93cb61488f2d01960c9c0fa82109e5b00040518211064d3cae483898d06020f546a48bbf19520eb414681f50c463ca670b885c9e4f01c413a4dd78b0a375a790c3270146032a78fc01111f13c566a4830107aa32a440586231c8e3c7c5948bbf06460ebc1d6820d0146374442d885d10c23c5278fc3010cc62ca478f858313513c7e6a48f209e2b3bbc46a8875115201c403981a3033a032c13a87450d3604ac02085729baf17ac18083d5123e269478f8dd706b60db41b98a23149a27546f38a710cc632a46a4880b075e188c78a8f2597d22214791cef302aa068c2de4dd7934a247c2f5830107aa375c6a48ca9075e188c77781a3033a04ac0208a5e9e43199c18083d51952188c77783ae9baf269448f830107aa3c843318e47064632a46a48f190c46375c0654f2193aa17ac5388de71c2a293278fcde914f93a1e1338e871e3515a631185689e3b27f438d89f89e3716144f84f1793f2343c4f74f0b8cc63bee2c189f29d0f099c0038efb1e163c5c215837306ae3a1c6c68dd913993a1e20e8eff1bc61ff42f08f0513a6198c4818989083a10b421783d51952352440586231d0e216c7864e878ea23a1a78bcefb06e6107452689d51bce3c5c5384f19814216f278bc41d149a10ac51189a5123e3bfc216842f07aa32a46a4880b0c463c5442d888f1bd62b2278ac75114f63c4e38e8b2e9e231e245544f0b800e099c7858efa9e1f083c1934f0d911e2b240e885630d353c2e1ba8ef89e13198c781c58315153bee77d841d08563c0c4ce89a5132a0e3c3ff85d51352198c6e84f0787aa0c046a28e47177e2ca4216842f1952202c3118eef07622ca46a2862317d2226c10681230fc93c0e2f58f029e0b17542f089d69e070f545df820d0602391c594842d085e32a46a4880b0c463bbc5f4889b0fca0ec4091c72504e9007e010801f024604a2780c5030af93bfe4ae89651bb2252277ec58b14e13bee3f68ef98b0a29f277bcbbf1c8e3bd61068ad49de7029c2de4eef8602391c19188510146222c0aa4deb83a233fa133c301000e0f546f58cab125626c413380711ddd3bc60d383ae84cf27dc4d989b1125617ac18083d51de20adc779835b06da0dcc5148a5313b61f94654880b075e0eb431386290e861c94132826710a22a7456b888b0e76055439f809f0aae240467780109de726c44958eec9de326c4495830107aa3bbe3f28ca910160eb431386290e4a08041488861115209d2776c30107aa3ad47238ca9075e189c773888517d13b9e1808eb506463a6605f81549bd7001c217842b085a10746f58cab13ee28a4773837313b6294c74c8a289dd719c42de4ee989763b5a773ca5306020f547738bdf13b53b9e4fb8e99936224ac4b88e99165e299454187011d221c7438c8a9f153612fc65486270c523b5c4328be91dcb1d44771c2e90f6d3b5e33885ba9ccb378c4e64e299bce38a26f5cdeb195627da6f5ccab1bd5384613a83b09957187c654404f90ca38445644007800e013c50d89e71cca286476b8caa9dc3285c3c08a129dbf28543bf8a169c57030c0964cab932624341d28bbb140e32ac508837906c2272c5018dbb00da28343318e2a9957264c4868bbb1d7a33ec1e38a07089a0b741768a170ed61c746558edb9ade15f275ec81f1d7a207276bc993121a10745dd8a069ccb286c4c9890d177636b2708cbe90946211a596c6630b79013e003804f154627dc1d28b2d14a60f241b68e111cc93aee54d8789153939964fb8b2d14a60db41e4841d154239945f64b2d936624b45dd4929953e1dfc54e404f800e24a40278a011d7627945968a5d1dab10746bd4b2d96ae2adc062837306020c8c0628373078e2cb476b8ed51db628ca76ec66318893b6e76c820b0b3e127c36d4ed98e3238cc5554ed5871e2cbc380871d0e3229bc55a8aab0ade1e045dc8ed50f753b5e20c842b14660e3c23d81c3177229ba596c373018a2cb276ac1c305ba1202768c20705093aee5008ebb06ea2adc1ad8a3306da29746f38b2f151a198c7184ebb940217ac3f68ab71da2297420e831b1d753b463f68ab70732379c54686631c621ff2027c929009e001a6bdc3c91af501b62ed8dde809f013c0368ed1131e24244ff8bbb06e13b46036804f06ea0db474d8a5a9d3b0c0442d884707a23a72036c04f00da1fb474d4ecb91fe02345dd4e9b927a3a6a036c04f0bd62fcc0364eaf817e1672251c4a30b353a7605383ae99d3127c36e4bf39d3a0c767238eb506022ca420e83c9063611341d783ad177e0c8c170825503ea02fc3f48155130203d6444888b1096229c738827480db3abc4f6404f809e01b41ab835b06da0dcc6748301009e03d418e865717e6206a18ec301009e03d41ad8bf3103a206c2028ae312223b5c59740f586e6)))) (q (q (ReplayFast.packedGroup 6 0x31c606283250416167c24f86db0dba1c043a1876114da300c5574ad39bf637a43f487ed1c160dc2178c2f10cba2b4c2c28a9695a70bc432e8de9115b16144fa42f18602001c2c282f113fe2adc54b88ad18e22aa46e3836d14b620b45598ad30e0e1e0417487bb0ade29b26e3c9c113022adc2cb83011c8e2b4c4168a5b083a0f2418d8e0d075e0eb42268bbf064601d40a68151041a095412280cb17e239e2569c9c1130224ec55b8841156611243838781163a1f946f58ad3155e1b1c36286090c1a2fa44308ded108a23b43aa83c702a23b0421783ae95a71f946f585f31b8e1b1c3628151029e2b4c34c4c7193fe001c638882d14b60f241b68bbf04163a7638b876b0db131c645689ff000e21045598f03089231c454b4deb8c223d626d9c85b17d22b24422878509da1522638c3010fca1b844e08981127616f42dd848d18e20d6c536856f1cce3d7425d869b033e0744446888f10da219407d842d00023a72638c5bb0b7a391c6388bcf0c1a216c44788c517da131c2b78f3f0d352fb60398dea979f1a5c34a819f03a215b46d948ad800e3b5452d882d156627fc1b98e4704ce2a5c4e0893b179e29b443cc597008215bc733885d117e352a178cdfb0b0a2d5c2cb80071bd227d46fa830113fa20b44f68371083a0f245f683af075a11341918293029a054415c82f1019621e44564e1586da38527aec56f16b205f434d4c7186020f4c6a18c7106453d6e2158aea9c1720b4705456b8ad61d1c3da4c15878e30527acc14d0be53d5e18083270196000c0a884f70bed3d563898ea29ea701042714df59bea1fa274fc5671d3d3d460e88f4f90be22427a6c48d0b753d2e11b834c9e9300dc0188dd312c1350e1808d429e831064215841d1452294c707c38d1cb537de32e8df69bdb1d844104d4387a6350a6dac1d10ace1a6a450cac9114209d25fbc4b309c90e063b086dc84cf0c041e98bf68357099439d4125812a024434e404f8b162a2a003c00704ce279c508804f14160494507860f1bda383a092c267000e013c505899112a2242c50889e70bd60e046f686230c4a36d40928a03060e10ac716885b17d2221444d81ab06ce0cf46d180ed01d23cc41118227075e0ecc4228ac9100e09d4364878d09de1caa0d5c307085638b44e585e1035538b61eb880b170b0a441d641ab939610ac31286231322242c5f488850ffe0c1c1ab8399067a281c7988b84824b282c4c88951121637844e58e2d0ffa1ffc38085d5141a28240208f391e82216c42e88751e8e3d2456480ef038e06ac0928ef301993d26380871d142e15bc700c7871c013d1e217842d15913d061eb880b0ea23d0279cc5631e6b12ec2724e2d86ae0e3c1d58a069bdb20345ae83c7140e36d47168f35141a1a5c0e18f391bda280c7a2c3071e870d9c5754f418e3a285a79cc419085611ec1c78a029e6b2d7450385d51cea1ffc1ab838f140610ac6d1822b1e031c645094e2d9c5a281a6dac6631aff160c50643ab883a339a1c0c2671c1d013e4c8890b14220e9430f804f141e19744ab880d0be617c414e851907b20eac02887e511a2123c39184f70a7e1a52027ca1113ce013c6f78a1907020d9c5018d7f1e810e066f78a19009e284430f89911216279c4e5838114060d84503880d10120f5c1ec8de7141a198c2cd85bd0d2e148c07c8db48703286430f899112160ce4406880916ba0f5c1ec8a0707023c0442d88b099cf0f3c673404f94221fb450c8f350c3e3ce402786971e82280c1838ae506793d0630f8b5d1bda281a701c993001e004c00888f2809f28444f387ed14323ce430f880d07b20f5c79a899112a2242c33386651afe280c183833d1b4603a41118227009d35fe5088663141a1994333861f16ba281c4048743101a0f641eb899112a2242c780885b159235fc5978a090e021c747018a169aff1dec3c9878f0f0e284c50a8a170e3635fa79cc9cb0c3e20341ec83d716ba20244c8890b1e722834331859b0b7a1a5c291885111223cfe0cf81d09e732d746f38a069bdb37b45974f35883a281c2158a03071e10b421784190c3e26444a8890b101a20241e383d707b211ec0e18f0110b62b2433286969e031d3c7898a169aff1ce43eb8bab1e0122ce24786970d2a074429f888d11661b2c422426784ce001c79c8d7f06e60dd41ad8267000e3cd45478a291542276c6f08f3b14e93cd66bf837306b6099c0038f351e7e3ccc5138de113b13cfe6bf8375000e099c6d048b38b361a5c34a851b116534ee30f8d3a9b4336846544d7f84ce001c6bf8f3993ee3c1e79989f49aff099c0038f071e7235fc1ea8bbf1c8e082c1068f3d951e26c4495897106020f541d2895719521d0c292861b10ba1f941d786d902a21c6442586c515353ce6547842b083a28a45298f39071e3cec53a8b2f0ffe17546d38a8314ca1c645f18a9a9e7718546544f3987aa2efc10683010646391c5508a8f136224ac4b883a512ae32a4292861b10c222a44768dd71dee39c465387529e0f099c0038f071e663cd42cb8f149e0f3cd479c8f33085626b45138de11e0e276279ccf330fda2a5a79bc7010db13cd66558a731e67183c6544f318346029c0aa46618cc22b2478ec4bb0b7519860d4866115913a1e0d28eee9baf028c1d887e50582048a133c2670bd6001c6eb89f714ea3a1c798837506da) (q (ReplayFast.packedGroup 6 0x214e38088008acf1824654431b889203d41ea826906020e942c285670636214c6548d4912ae188c3078751124e26b44ec8be9110a2fcc1d78f310bc2183c4008a630e32160c548898318e312fc2e04bf38c46183c4d6892710b6223c4b6842f085a36d243cc09501221a62429c3991e66276218dc00704d203d42c288330635159e1ea830106e635241918b29195202ec311860f0b0625b44d689831dee3d343f2431b9e662a5216fc0950acd096638c8aa683f70ec4106827483a317546e340f584d2001c07a8a0103a227c40fd865d0cc63adc4fa41fb905220944fe81fb13ea182c6fe41fb93da107476a830107920eb41d7894d120e17ac75b83c9060216ec77985bd0fca12340d18201108e212c43f888901f60d6477341d181ea3c2c2cb80f5000e09a4500882913da20944fe894d120e3b544e485e10b0a27d40e889e907222f4c4f7856f1c9e3bea0e8c301079210741d78151029a0eb41ac8c07177e0c8c15f81fb051a381207ac269000e21e407a8985138a29fc0e88a5d107e0db412c865d0cce199475a8dae84b30db420e8d7b13ca0f2449f89c5130a0c0438e8e471d6a2efc19183af075a113410680a305c209147678da3170e28cc546839116c907464198ab503a22a6432e860b18e107464198ab505be112449f89c5130a0c0412c89e5073207445e98a6f0ade1c4c5ac8e8b0f761a6c31082e305d2070c42d8f0d085e067c2de8a8d0bb6051c085831b146507464f2893f138a2614180877b0f0a1e1c3bf8ab103a22f4c537856f16b23a2c34d862103863d440cf819d0b7a0ebc1d98a8d07a209942ed88610e82051c4548509020a09d40f8894083a31e1c3c289c5130a10bc432888d03a229ba12cc30106e60314192820b0b3e127c36e86db0e861c0438c8a6f19762aaa07ac829104a03d412c8e0d149a294432e860b0b332d645254259860229ec54a897d126e26f452c865d0c1610741e483ad15a217c41328aad09d21d8439f40f58bd6394407a8e0d149a09643318ec686370d6c19e42598602214c18d835706b6287c5f98a4b0ade1c4c5ac87bb0f6a182412c82510e86208427383c70b312fce4e8895d133a1e143c38bd3149615bc5ac869b0c42070c7a8819f0b7a293c08585db028d0c6e4ae899d122e0c047238eb50636292c2b7871316b21a6c3dd87b50c12396417187431e1a20840ce83c7075d0c6e4e8895d133a245c3c2878706362f4c525856f0d36070c0cf85bd067a293c50f88c98216176c64d4853860210bc216885317e625744ce891714961c4c5ac87bb0c420ba4735485392ba26743c2878110be214c44888c90b16293c2dd81d10fca12342634e6b9cb23c3218dcac910be39644488e9e81eb0c0453d897d126e296420e83c906da0c6c2268323177e0ebc1d68e4705c2028c10680f51dcd07462b7869b1eba0742728c3011daa29340628373064a167c24f820b06460f1c56c86090db637b47408b93963a295a43cc3010b2e16145c98985127e2a6443c8a5d083a0f241b68bbf0646391c1d683af1daa1134106814d02a20b8470248798b0a2e4c54c865d04d2001c4198ab510f227942f0839917a629bc2b78e511c9f16f434d80e7171921e64198ab50cba24fc4e2837304ce391c43c8a6e9c170dcc1338dfb9c8e216a5c9c59704d2001c41488251bf6382c5c98e0d883a34761e48e269727165c41488251c160c041d28a51122e26744e8865d0bc22e4c6c68a1f06b60cf419d8e351c8e087c52a8bd3149615bc3898e0d048a3a0468e87ba9c1b039c1808325177e02e405083d30282032c0e188770d3218344284d1d8ef61be25c9c5e10cba20a41c888010e02393c5e98a4b0ade1eec3da8d1d0e8602e45c98e0d064d2e4e3808391048a3a0437684bf0966293c0858b929c9f17841c88ec3100138361e38e8f1041347668e81489c170c044be893714b210741e4836d089e11341918bbf075e0eb472381cd05c2028c1068e05819638144384dfb800e09a441288291daa294432e8a59133a0dcc723826706022ca452588798e2621e26fbc1c710cd371e38c880085bf198c16f4da197a60522638cb5914dd2fce2b78a4a95a70c041e88f0e85bf162c546426984d20b7c5698a7d19562a82569c2df04d216146d048b38eb21b5a16fc2df1c9e27da16fc2690fda0dd416f82f1995627c216fc7ed06ea09a478383750b2e3c6a134c00704d22a8c4fb8aa106ea1fac3808711153e1dac4168e6a84d3001c1788ad313fe2adc16f835706da0dcc52d882d04d2198c0278df684d32acc53e8269130224ec1808bf3152e182c3f28deb0be217cc757814f11652fce554858b118b2a2c2dd84bf14d9221e36e884992c61cfa134ca7d04d22a5c3058b5914d909a637085eb0b1629f4134831d8c42031c2ce426993c629f44e08981127627fc1808a8b0b7616f43f2848d01ce0c7446288871e622fcc1e8820f07620c9c134884897e739645e7431d8ade2f4c2f28b8d0d350b7e178800715a629f44e0898112762adc4ff83011d6a0c746fb8a970c161f942f885f309d205440a782df155e1d8439f896318de1b7218ec00705e22b4c55b831d0cc6013a5f6c7430db90c764ff8a7d0bd62fcc4168ab3060231c453e89ff0bd60c7475a8e47138224ec5368b590ade396434d888f03a2067c2de804e918b223c4628bed098d) (ReplayFast.packedGroup 6 0xf4c6fac9ff1bea27f2702c49f11bb02e42cf43d39d6e23747838e0517a636d41e98df714da3a6c545858314fa2a2c7938713138226044e1893d12760c0474f8bbb155e2a5c3bf866d0cde39c43f2829f1d6a1b2c2b58df310b621744258ac902a23a5233ace470ce93a6e3348e9b152d3d060628bb89e7f025404987ba8ceb3ad433a4b5b8eea2d6a79ec1e7071a11ea4d7c099013a26bc31886bc9e373c34549893517750f4e6da8df714da3c6c1e98a8a9e4f0dcc1ad89e318e628c21e9c713138624f474f8aaf053e0f4a394c129111e067c0ea43d3938624f474f8aaf0efe15ac5dd8a97060239c44e0898112763c9c2c18a7d0fca1b2c1e983d117d237cc394884502a20eca793c9c3127a2eec54b8e9f155e27044c0893b09e2160c53e83d11e431b2c3f24f1b9b6a37dc5368713138226044e1893d12760c0474f8bbb155e2a5c3bf87e51ce20a7c365856b1e2a0f4c6f98be9108a054478d83b287a70c041e9814d07623c6e39485f69e2b159425d84f10a913c3e25284de9e1b3a7c77dc761005600b436e469f8d3e3bea785c029005a248432085b68d3f026404e869f0d813c1e5598a6b1e070dd46244efd93c2031453d4c7383ce17646394efb8132027435f4ef3924a26ac5dd8a809dcf190440f4ecf806e00cc2df4ecb9d9626b2760c57100a223621e8c5f70be205440a6861315a90a7e1e8820f05d209ac3a4829e9d3f2c8c203895291bb36d474f8eb68ceb217c56488dd0cea216c25286130b353ade7478eb71ca2329c52d4e51883a394275bcab314b229ac38a8ccc9d3f20bc7024e8f86ea0db452d4e51879231da702cab7156a37de1ba8ca69b6b001c07a8e051b6a37dc4198a07142239445ae4e878e3620021d5c379075537de70280f5132225444858a1113ce285c6fb86670cca2824389856f1c0239e64328e6b87ae39ac5f486230e9e2022735c62507b220326fbce0501ea285c5088e6b141115a62b78b590ad21a6c3128df69cd72d64728c61f0c1e282c2c28a0e895312a445f885c9c9f13942598e1287af0f5c70ac75110152b9657285bc9c0b03d40038a1b1b6a20a44128a17140e38145084e1181f616f2702c9e705da2824389856f184a1eec3a1877b0efe1e0450a8a130e76258c38c86d89bfb0de40e784529b6b03d44f38a191baa36d26fdc6c7044a1ba26dac0f5141136ce25f84de97e715b429187b48cc3082c67445ef958e12c2178c6c9109509a625b85ba81eb001c13480f5125626c44fb82f1154617bc4198a53083a19845f98a749af73d3c0e94bf386da0f541808eb519520ebc22786150c4e067477746618b2e0db420e89b112562c347238f2d041608342f58f3c8bdf03d4003826905e22a8c4fb8a9f0bde198453a83d5136224ac1808ca910160ebc1d68e2d0c2a189c31487430e8a0994547885110c22a7456bc88b11522b5c39f85031b5e082c19380bf02aa1f9403881238402048a330cad30cc12cde65485ed860217b41d746618b2e0f544d8892b12e20c04654880b1c5a0ebc1d687430e9e1d140bb862b10ba21840288be902a221d445488d10fca080413a884500ea1b1454d87190db2082c58683731ead17be003826901ea0bc441f8a9f154610ac514838f0bde29d433083d5136224ac4b88ca91016185431386290ea22a3c6f9858b0ce22a0a599c3d5115b0c0464d466181ea09a400382f115460c041ea89f714ea25c449589b11936276c2158a29085a32a440586150c4e18a43a887451be61e140fd8bd314ca1c4c2b28f1d0f762a0c128810b0bb60c9c05c814483f7218445483d5060207ea2f7c00704d203d41788aa313ee17bc3308ca890f31d3c3da46618cc2276c7a08b368cc326c4495897106e61984336861b0c3237ec7a3466186e6165c4d8892b11b517be1348597000e03d4178883f085628a41c7842d153e2a8c1ea89f7136224ac4b883011952202c3a787510e8a2994389831b13b617844008e910e322a6c2c28a8f0b06186c5418df317d212ec2b287911136152436385ef1c210c6e216842f07aa0c041b98e0b1a8a2c341918f470c56217410680bb0aca212c25a8db285e327dc1d28829104a294c1e4836d166503d607a831b05e20c6c07a8ca90c1e22b218dc0f504d2001c18d866110f220cc6558f331c2a293243cccab17e621e43318f331af521e61ea830112ae32a46a4880b075e0eb471688790c46187c69d874304ca217453d88750e8a29e456b873f0a0636bc1058f209b5f12c436e4bf39e660dcc5f983011a920f544ab8c9b161a391c654880b075e0eb453d820d0c461d144308eef11523c9a330c41d0cc232ac5264c9b86e62f7a330c8330cc2198c64d8ca89af73bf45394c9b8c3e3bf469d4bf3934a187c09246618cc22fca43cc9a50c3e21e25f9c41d085a10bc1ea8ca91a92202c311861f123e26944b28a7b0ea221444488db48cc30c041b98d49085a0f54654880b0c46187c307891f134a29ec3a2875110c222a40fdcb0d1d0e07ea18dc0f5100a09a4003831b0cc220fa59bc5851b4d19862cb8661166e3ccc70a89d10bc23c541ab8ce0966f10746c689d10bc20e4467047918f222cda330c59706e619847998f148cc310744ae899d122e160c5258a4f1952188c216842f1c16198218dc31b15a716142c18da6930700040518ad304e9255e0108023064d))) (q (q (ReplayFast.packedGroup 6 0x211273fc42d085e217c1ba83731382260449d835b07aa0c0473f8a7d1952202c1eb8ec50c52189c3a2878510a2218444588831152384430a8ecb064d384605f8e109d970c0412b820d04a209d43dd83b10a823cc42e14ec599520f5c75ac6290c4e37ca73fc85f06ea0dcc4e0898112760f5418085970b0a2a5c654880b07ae186430d8bd517d221443c2889b10ee39fc19380cb0002375a73fc25704a21eec2b28a6c97ab186430d8df290bf0f541808b291c8e217c4d78ca719520ebc4e08a7d0c52189c30a8f24935f26bc6538ca90c2a29f24d7c42d1c8e0c0459483d5194e32a440589c114fa18a4313874503f5217e1ea83010d1a2ca419180b90b0a217c6538ca910160eb41d7898113822a5c3048d430c321d0c3a2826502a216dc5578ef70fca161c25786c50e7e1cec554879f0a15217e18083d506462c341068e471652165c6538ca9101626044e08a971a8618645f48851113621dc5368dd70636032a1e9c151029a032a12cc71514d509566da83a507a60954500898f121227f441382590cb2217c2eb89f30cd227d45dd8ec490bf196441383a517aa27b44d78ba113ea19b4337866913e6160c4f889f3079210744a6898d06020c8c06280bf139201b44f4833d01fa220c42f82e508992f56484898f0cb22f544a9484383ce1aea12cc30104b227b41e488430bc617744e489f11bc70dbc5ef4843904e2e844fe825913da0f2420e8301075e0eb4413894d0d1a0c8c5df844f089a02e40b980a303ea0a340e1819d05ca0a7c4f880c50fca27240e988431bbe22344f4887d0466301a14fc8270c8216dc36086bb0a9e14bc2bf4259904e24244c783011d3e27ec12c85e30bae27244f98b1d188a27e44f48719165d09664138909131e3a7c4fd8301164e27a4215825913e62d4c58e871913f109664138b2713d209645d0833c84b3209c59389e9131e039c07889c903ce0e6401c814684ab0f4c6da825504b20a7c32c83a5104e39fc6f185d71d8a3ad47068a4e9d8b18c440d881f19f60acc2068189031e181c35e854b0afd378e73f88270cb20e944d78ba11d6a209c7628ecb1ca22c9452a8ed91bc636347198a1e9db30c0464d83c716462e4a765ce5114993b162c18e51149d3ad63348e0d14a139fe1808a59079239fc74dc5e30bba3a564f08c9b14f539fe52c88270cb20e944d78a950cd22a2441383c906022c942c18aa714f6326c4f0806d12be28ba4d7c6310d76206c40f818f0566103212cc83504b226bc76c4e6f9c022b224d7c93f138a26142f185dd0bae279453f8675951a39fc53741d5818a0dcc75a81d51771096612c8e6f0bae17742f1883506021a3474d83731d2a0ce42158b29135e2f2c53889a912d23bcc336866f0cea089c6d149af8cb219a44d78eca9d37262c4eb89050cd22eec4ec4e959d3639bc2eb883506023b145128a87165e1c6474a4ec5906a196433489af1e363b143bf8b2f0e021c6477e8bbb1262325c48e4efd94c6325c5484e6f906a2e8441a8b250cb22f54593869f06022ca47658e6f0856368c115893112a539be74d8835164e28b45128b530e3239bc5154ecb8ce619c43348ecb1e363b14215833d1b4600cc07b8227044621a4178c2f10fc93b167628a2684b320d44df893904b2175c544866917762a5212cc65917aa24e44df895284ab0f4c6da825904aa0a7e55a8e0d14b9095612a8e0d122e26744ae829f0bc617742eb89d1149a293c5258e7f808203141b983010fca167c094832504ce391c252848901d63bd214fc29f04a938c6323881e9bf31aec360854f0afd0a7e7068827053e39fc3fd429f904e0c0419c87fb0ffe0d5c7288de31d0237e45f18a4f0b06293464d83c7164639bc52b4255904e0c0452c841d07920db45df8323089a09541228da3145e0a7c2f185dd1df90a7e49c89bf1bbe1fec4f08719018a2a9c53d8bf10b0a2f44556425987a636d412c829f106a3b642f185d713ca2a347188c45165e28ca76ccb27146610ac1ad8ed90ff539161b98c7a853f20d4180829f0cae1a7c2f185dd1316269c7228c9a853f20d4180829f0bd618c45dd85851e36207c40d8bc712421dfc1e3874319361ed4482856103ce178c360429f9d3620d41808f4f1e2a0a7c2eb8a871d2b2c74542429f88920c045938e95053e2c743bf830114ce26d4497897514561c4c2b58e7108560d6c19e8da31d0a03a4111826715a93c567a78e9b106a1124180868d1e2a2cbc59387010bc617747ab877f163a3cfc533892f13ba29dc2b583731ea13d5e5348be315493c561808e950efe3d5c215835b1c6a0cf46d18b2914ce26d44ba8a9101ee03e478a4f57944228ac3898c969e9f3a6c41a83010d1a1c6459787fb16a61ff42f183571652391c7a78bcb150e26a44b48a2513ae1c4c738877f08560cf46d182670ad603a41118ad49e9f0c0441a87190ffa0d5c59487fb0bba178c5978e9b08921a347a6877f1e9e1c4c2b58f3f1eae10ac19e8da3006603dc07c89871e2b089c1118e711e2a2b2a7abc301165227345118f51818a099c70585bd1772223c07781d49e9f0d5c6fc8f5b13a53d365168f0d988a277a74dc8351e1a1d8432b881a9d2b2a9471a8a2c84b320d455a8e9515122d4c2eb87ff071e28bc71a82589d2b0c0441a8939137e3a7c5568b1d154e1c643fe8b2f073228bc62289e087a7) (ReplayFast.packedGroup 6 0xbc442f837313aa252448188531d89217e18083d505e22ca4128885307aa0c0464d89491d89214e3388c9b13ad094618083d505e22754538866911b508d60378073046a107421581fb1d323adc6548ec50c2a19c4128841d09db3b1c5284251906a217c593858b144908d620e842b00e601bc4298373046a26744c489a50636265211ac41d06e60944215841d09da3adc1ea868d1952202c1eb874f046a186c2c2885e90a701bc42980728bdb17b441a8e2890bf29440ea8a2690a710ac20e81fb1d323adc1ea868d1952202c1eb874f1a8608d23d8c8351bb117b64e888351cc913b652681d5144508d6315866d1be501ce037897d126e26f403982350bc617744f08a7b06e613b211ac9bd126e25f411a885f09db0f54654880b0c4e18a4723886111da1d4c1808e71064602fc77b423594f608d41b6837306b629644f08a2f063720d46f042358d1a26f449b811f87aa32a42f68f2c80e70f541808e9b10d501be1ea830100e6178c2ee85d7023e0bc411a89571952202c1eb83ad075e1d3c3a2817710a2222c037837313aa275c30a8f2280df0c041ea895702ee2184454885d161a0c8c10680a304ea01c40378eef10961854538826914bd08d618083d505e208d41b98949120627544eb8e0b13a508d618083d505e22ca411a42f19312326c4d2423587aa202c3a783d71952350c11a8ca90c2a39fa11ac9d512ca247c52f885d1be61c4c02088bf0aca352a08fc3d506023a52039c3d506021a341788e0d023e255c654880b07ae0eb41d787430e9e1d140bb87b110a2218442d8be909da222c45488d506b63a6411a861500e601d413a80710f0e0afc3f28155000602fc36687070dda39bc2b884d50b3d01d610087e480e701cc03a898302a908d6706835b1d3205dc3d88be906021a3411a862b0e0e1e046fd831a8f63019c034806b133a07ec41a8e35164a39ca276c30107aa0c8c586820d041605dc4ab868d1de5047e08f82f084a3257441a8efe823f047c1ab842d085638341ea83011952202c1eb874f0e8a3a6475b81fb04a2186c5ea886117d21e144548853046a37ec13a83b10637054442282578d8a1f92128ce0d08560f5440581fb1d6e3a643a2874f07ae32a408f842d085e095c3148eb510a2218444588a90f0a0d5c706830110a608d46fd82750762055405f8327048e094437685410f75095e70681fb1d6e3a641ab83010d1a18ac0c0817710a608d43c083271bf60ec412b88a0846b0dcc1ab82351d09095e128824704ae0d5c70687850f7615043768ba1046b200441a8e80823f10ac706811f03f726740ea8994823f0f5440587450e9e32a41eb8e0d08563adc74c842d06021a346a18df310a22174430878510ee22744548b0d064607ec1068dd70c2a212c06584ed06361f9424686c50a9208d43d887b304c2047c2df8a5f0b06293c0ea8a249d6f243c0ea89169d3325740ea89549cff0f54654880b07ae1d146a1874f085a07ea178c3d5060225f449b89bd10d632a44058e2d075e0bc442fc36d06b6217a178c1770a4a2184476885d07aa0c0458683230ea6083405182f090d710ac20e885f945e29640eac835164d013e15582fc807309546da885f1e0e37dc49d8981138200e40278e7f03aa0dcc4f185d90bbe29b45458a7d0ce619c4136c3d5060232a440583d70c52189c3a2885110ba216c4458ac90fca0eb41d7826d02aa3cc400185bf097e21aa73fcdf7009e2cda0eacdf7009e270449d83d506021a347968c9b1dda278c33985d91515013e4e0898112760754027837313c617642ef8a8b14fa22363388ec483ab1074216842f13822604346866d0cd22194545888d0bb2174c53689e303aa29f2027c9c1130224ec1ea8301009e3b143388e7e809f270449d868d14fa177c46d89e280733c1c6fb89c3009e3adc7478e990cd200e274ccf071bee196454b858b151619cc3388a971d1e0dcc4f181e71382260449d83d5060232a440583d70c121d3c35c85611df218a4428885b111639bc12b83271d320eba75bc04f1d6e2cde1ea8b369d6f3c1c6fb89c112760f54180868d1e5a26be7788eec809f3c1c6fb89c1130224ec65483d7135e27044c0893b1df23ad4338804e935f2a5c3368bd490bf09541ea83011b6a1a3475b885f1e0e37dc49d8981138226bc654880b07ae0eb41d787430e9e1d140bb885b17d221fc4428efd06e60d6c4f185d915163b2c79149af9bee27044c0893b135e0dcc4f185d90bbe29b45458a7d1c1716ec25d8ec4935f37dc4d785d30bbe29b454589e30e26010470585651e69382e4e089811c163d1a73fcc9b151617644f14e0b938224ec1ea85df13c6382c3a7880a90bf09541ea83011b6a1a34783885f1cfe32a440583d7075a0ebc3a1874f0e8a3b6477ec17706020f544ab8b0d0646329c105820d13823bce42d8be910a2235444d88770db209d4380807100ea0b8c70082bf1dde15c4130861500820f4a73fce7f1db30dd44e18039951600e47934e7f885a0f541808b291c8e329c654880b13822a2c6a1874f0e8a07ec30a858314f9217e6da82551e0e0f54180885f06ea0dcc1ad893b1302270473f8ca910160f5c1d683af0e861d3c3a2826502ee216c5f48aaf10fe221444d8ecb1e621cec2e1873f0aae1f9424682010d9a09d437082b70f513b2e0a781510fca03ec10085c3091a)) (q (ReplayFast.packedGroup 6 0x340058009073223c438e8f6b060e2d4c57589249ee3200c7b7c71d1edb0c4c03a46758052009c33a4f6b8052009c1ab835d06be241449e8f698bc619d27b3c915001a002c004892d1ece23cc79988e11952003400580090c3e16144a54f6780520034005800900563d641998c0511f13d9624384f487d3214445b83e89ec703144ab4f59805200ac7ac4f61805200ac7afc40306693d761ab835f1eb71a144864f59872a0cca7a8c3ed07793d3e16682fc9e7b18242ce417b88a605ec2264f358a3614742cd417d9e5a113c0be81790b393cb60c1817f0b393c9e32d8b589e4b24742b7869c97db00b40158bec9e472d6447a4f1b85021cea78ac7e911f13c4e3f688f89e0f0d9c7194eff8bae3bf641a8b769def1bdc37d879d047d3bce59289309de30bb46fe4eef8c12207a776c2ed1db31e043db4ecb8d7a1fcc35c4ec7810e15fa762c2ed12dd3ade25f8c989d6b19a46224e9b897e34fa74cc149028a06bc0f64e95899e1bfa742c4bf1b1539fe30f8b5c9cdf0bb44724e698c3e2032732c00d0016002438c8e4797c623a271ac4e90be138a60d981ec9c171d943b180649beb0e5c6f8c0dd0661375e1e383349abb12fc6a7c70d0dd5352e25f8d0c9893130c2628aca9847102420580649613207440d840908162c225d1c81d10361b640cb8ba297ab0fec1fe8d0300ca14dc40d4bb1878a0ef45d0c2af0312105a59bc3bf054a0f12595c3bf07860b446a74b0787c6072c22a4add8fc60c8214fc6411036207c159829f00ca14cc35b86c108d206cc0f4429f831e064c14f4ad787162c541a680ad088204524d7c9b30022003c480498387160d324abc3d50645236e1c98b1a914306d408941a983522b2244ec33d05860cfa446c0bb060a0c8a25ac8331e2509b66cf8b0684cf1b0c56e42018da21b4c29d411f840201d46da811f04ce0e94402840f106e10ac20c8de9127a270c518826d13c617642ef81e7071a2f4c53e847f05560bdc20a8197032604fc08381031952185454b831b0af219e46b9431b8022004c01d426d87aa0c0464d8a7d0ba612d2133c0751b6a0e941008805023e103c41b869f08561064133831b146209b44f1431b84ce01d46da83a50402201408f840f106e10ac20c8bd31e06288418d89d28ceb079c0a4431b871a079c23f81490556064c20a426784020f541808c9b040237a449d83d510161d0c1b98267161a391c105831a823f1074215841900ea36d408f867514b620dc44e4675883a10ac20c80751b6a3c0c52588370ce9047e08f8b3304010bc625886de823f080403a8db5023e10746f8842b083220dc44682f10ba637a425aca6d15160dcc1ea830104ce0c8c05d8ca907aa202c72389c1130224ec2928ef71be612d476b411f883a37c403a8db5106e10ac20c811f111b19d44468c49113b28c479e89e2911b0d5c1ba847b03ce278a33aca211e7a274a2b3c029005a16da08fc201023e00a401689210ace16da08fcdb500ea0dcc10083d508320c046a28b0d12ae391c10582f1023e0c6e178837307aa160c36c87011952202c3f58525130227045368a8b1dd237ca08fc8370d3e2e64321811e85e30dcc6ae4201883a10ac03a83011b6a0bc4418831b146629742f68a7f04020f1c33a85e310d7326c4f2467590622c9a100c31b106210ac519841d14ba17b453f893f138a261420c8201164e175c33a45ed8bba2c9a18dc41d060221ac1e3831b10a6178c2f68c9b13a117b62f183c71062308c2f68c9b120917b659f88310e3a1ff42338b8e863721ac418841d08560c0418d88530bba269c4908a23149a2cbc6dc85ec90d720c411a48539062388a2f6c71b080f29e458e8a7685e301d46da82f11cd210746f48a5b080e270c49e895289db12bc66843d3812a023c27389a08637190432286311632248459f8a4c85e30944734426d83ce0e3423f82ab082a064c5d842558af61b0208fc8371732079408f4251905608d63b5881c840328cc52e89e5106e3cf20fdc2f90fb9047e23e87d10d8101d66da8255007227f403a811f0b2e241c4c683d5060232a440583d7075a0ebc30a86270c521d0c3a2826513ea21444308ad713f5047e483898d0d1a21ac08f41f983ea0a3413a411f93e22534483898d07aa0c04654880b07ae0eb41d781770e9e18ac428886110ba054443b88990fca0804108884b161a0c9c24683d30b0604842e089f280eb27f44a68907131a10ac20e89e913da37d40ea85dd0bae27c44f989ef111a382a039c1f9042101be3f5820b1e6d00e612a83011b6a1a3401c806f00e608d403a85e30bba175c08f890306e62ca208fc30107aa0bc408f8373129227544eb89d310a619cc334826c823f0c041ea82f104a20f541808ca90c2a326c4eb86731dd901d608f836d06b63adc0fd811f06da0d6c74c837306360f54180868d1952202c1eb8b370c4e18a43a2885100a2216c5f4888b11b213b4339867115921e1c17187e5075a0ebc03a82bf02aa000c36687070f761bb425f857089db17b4276431b863622744d2899d0f62262218dc91f122e240c18d890e913b1a34435c3d5060232a440583d7166e0ebc3a781770c55047e435811f19522cac1ea8615060226ba08fcb2b023e21ae42f89b5164a20d4728899c90bf1c1c3c08f3e823f1a3408f423580e601bc1ea83010d1a08d42f185dd0bae) (ReplayFast.packedGroup 6 0xa44798007005a00ac25a8cad12322f1e3a18acc97870b5c1204029800e00a4015838b06652e961c681e708ed24c6006800b001223947b0835706ea3d6a161c1df0d710aee16182ba922307f40f9832085770aec226490d86161f92484c69d0a8615ca482c0a115a900762508ad4800f00340058009000e3d7447c4007803a2434014802b0666001c3fc8bc2800f0024005800d003a24344888007060e238c4828941005200ac19a83c717da202a482c02900561a161fc8334804f03c41a04007800e24644888421004e007448683570d0923fe30a880c91f720945bd402792220cf4013833a8acf18542ce402781ce001c48c8029004e003400580090ace070c0a088f1039e24b4789801d121a001c48c891100520034005800900560cd41e388e5089a08ac1768931162224e22b3c01d121a001c48c80290056375c227401d800e246448884211962244417f8ef30ace2414003891911f60074210835900b200a4013833d01ce04fc0e18bef03d923ee003891912220d64006800b00123c4c016802b0ff21b6a470c2ff06b22e9200ec9090362159c4828027005206ec0a0819b000e246477988e1124a2444210892d0cc60bfc1ac88ff11f60034005801d001224745f385e11242239472b8e6506763ba4745822710cd24260038ef311c2159c48280590052009c00481ed023211147bd8141027e022416582d517ce1fdc48e88e11de6003402e84cf0afa2424003891111c22494189800d001600245e3839d0ff21bf43ef88e90036330625f8cc09f0b0bb47bfc56f0f7532c64888ef30ace241417f800712320d6402c8029004e0cf40738cb10281395e1ed8e569b7f0f6c1908293089932c60e181ed03622fbe0d68bee91c3001c48c891106b2159c482800d001600247c288e097df001c48c891106b200340058009089e2fbc1e38f7e91c3001c2b389051de632c40848583124224b4004800d0016009c01481410b16238430581c30336244417f891906b223ec00e84210cba1f94732833d067607fc2f885f317de123c0538dbf02a53e1e30f8be09963001c48c89110ace0d647c38007123224442108ef300b207b42b3890505fe0d64014802719613e1e482800d001600247c2c5db1e253e0e14083c4996332c40a04f81859e1cea7bfc3bf11c53dee16c84449de70034005800911ca244400389191de625047bcc3df08420bfc1ac8321067609147924f778c2a2f82779cbe7104e001c48c89110842003400580090ace24142f188e505fe0d6419d822b1de53d9e113833a9e4b0f7c2264ef585fe0d6420f80f906793ace1078ef49ccb0f747594be7801a002c0048be697df0d6420d8bee992305140a481af02312f9e5f388f88acf003400580090ace2d5c47c467587be2f7a2b3c009001a002c33a894f123a159c4968583124203140038919039e003400580091772239233ac567125a2444006800b001219d44a5858511c22f9632d8c448ceb244407880071232073c1ac80c5024d159e48882ff000e24641ac86751e162f7c33a8f0b018a001c48c8f3d0acd19d648882ff000e24641ac800d001600244a083df17ca177433a4be5800e2464004800b001a25045f2860917c12f96003891907be244417f8359005a00a42db867597be24822b3c00d001600241e383df1282209c40f4007801a002c004802b000e3ddc49e8c9d11e6159c4a083f31052207c30486751e163de456c88f08ceb001c004800b001a159c4a083f31eee24f4414881f122224b433a8f6711e22f942c18f2497cb24b402c800d00160174004864f1dba162c4a74675925a0fcc414881f00160024006805900ba19d44a785d5192119d64148edd120a0e64732891c8acf002c004800d1eee24f44888be51296002c004800d100a19d42b385e111e224b42ea8f259dba24922b3c05900ba159c2c286528ceb003400580090bba19d42c288f10b06238475a892497cb002c004800d0056001c7bb893d193a23cc4888f2511e203147bd892d106a2474016802b178e1b6c006800b00122394020835d05fe1c64474822b17720984191833b03860b745f24f7d845634da7bdc00b001200347bb893d1e4a23c44888edd129e3df47bd88f49efb003400580090cba162c4704f7b8c3e00b4015880916b21d0c65689389e4b002c004800d0056001c7bb893d193a23cc48882ff11f600747bc892d0c3e3c942ed8ebf12493c967bb893d1ef224b41cc800b00120034014802702923d9c0e188331e4a006a7bcc5e30ce93dde003802900562f9c48683ed06693dce3c688649ec32f1c3f54f598146054a5f3cbe7122138561f28e149e4710cc73dc0ed06792456470865d1e4522de42888b6800f24447ac8007001a002c00488f91282002c004800d1ec22f9c47940078012002c0068f591282244473d8007122939963fe86631cc93dc62158f6b860e2baa7b3c029004e00241cc8de7029205140ed8118800f20a47b080069cf7002c004800d1ec223cc48a842b060e3dac7b9800b001200347b088f31e163dac41486751cf623c233ac3990ce93c2e006800b0012252c2ee8f0a9eb324544888f671ee224347ae8f5912793d764888f5d0fd93dd631388089ee3003400580091ed63c4c7b5842b060e003400580091ee23dce2eb85e3124a2bac4784f71906a0c4c215800d001600247b888e50072))))) (q (q (q (ReplayFast.packedGroup 6 0x38419a4ff587c21132652cff5104e270c4158ca4a003165c2dc85e89fff014c198859301c13fde2108aea9feb3fdc7fa89c31346322c3b589be9ffb0a143a04ff986561b6c24b8b009feb1a7c2eb8ff7013a02647fa86bd0cb201e403e8ff90d153fee176837908993fe64d189ab00f601f462387610f4e2f8c4db8e130b22133a7fbc81b1feb18c458c4ca5905e267c4df8ca51fe70dec4c74ff18506235a7f7c333015a33c25cbc82d172d3fb614b844c8f5f1d0c3d78821078e11327f5c63716313fa630c88089fcf23542b94fe58c2a330a7f1c61510113f8632c8be29fbf187c6614fdd8bae1a7a7edcd2b047d3f662c488d684430b8c1108260858b10c43c382e3044e0b127ebccdf0fd13f560a48147015a04627e9c49f1fa32ea44044fcf813a026432c86630d7226ca68bc09b0132345a7e6c4351f96061c5674fcb870e0cc27e4c3f907793f1e50e8cd714853f161a88bed069d3f0e00b80e09f830a0c39f4fbb86660cbc0c98fba9f7f0cbc7dec3f507ee019229bc333065e1b6436d81930a6e3eee15980649f731c3c5334fb7901220343a783d917d13ed62c9859112893ece29c819700c93ec60c2816a9f5f3eac3238d0116e63eb61fd881c9f57207c40d83fd16e53ea63b4840b103d3e9e4cb8011001e004c4a24fa5921a0c244254fa380a223bc3a94fa1816a360a7cfc98b0022004c00788f09f3b0bfc1ac833a9f3715b430e8c369f33073431086969f2f0d341a881bb02293e5605880e29f272a2451d8d1d149d3e467c6833b067a08ac07889dc9f1b2a147198a3a9f170bac4334b09890a16ea003c00716112f560038bd484db001c1364c23800e308a18dc00706352d6e0038b5a9c17001c7054d55800e35526e7c0071b9d2e8e0038ba2853f001c14f4ebd800e3af2755c0071d55366e0038d9a9b73001c6dc4bd1800e2f426c9c0071b252b7e0038ade8103001c0404d91800e364203fc00700fd00ee003803a8107001c041403d800e00f201fc007007d25ee003897a9a07001c6814b99800e2e62680c0071a01355e0038d5699e3001c6784b73800e2dca5aac00716a92eee0038bba92a7001c4a94b3f800e2cfa5e0c00717812b8e0038ae29607001c5814ae7800e2b9a032c00700c91da6003876895c3001c5704f898e0a3ada7c0c5290a153c4e0c481689de7190448ac82b103508d6003803d00763c4c1a880071de620bc48082350036100c03f80811f12111c7c588210c123e347c089149f1f0a8c1424e9f800e3a7a7c6c4031e260cba7c5cf1308060cbc0038f13046a100c04088d705620cc45ad82fd031a11da7c4c0071e26100c46b8b1b06623e2441087611656061c5ad4f89800e02e403f88d70c1206547c0816b07860a8c681859d12953e0600388d704362b8a789cef3105223e411a801b06ae3c4a779c0071de608d42018081103a0ab417e4f6185520bf27aecc8b11f13bce003840311ae3bcc5ad881c9eb70da43f64ef388063cf4240839511f22e5c779881c9e7b100c0c8881e9e27329c4724f0b831a11f277dc19103d5150e0c5816a846b20b420182348353150c0d44ef3800e235c5ad8819032a30141984e9f8ef61e044bd88e89baf001c6eb4e8d83d21af2745c0ef0ce616f23c9c7930dd1375e4178e9e824f03c40934cdb82220d3a2f6c8350bd9332e3d08f1a996306d408a4cad836a05aa5f7c7c10d792f1617d8d06805712fc015493d843e039c1aa466b81de19ac2de4935926a090249cc2c908fd24d616b8f809263039c5b3492d97c623d2490c5790fad24760e781269233187c56c405b8cd216f202cc65d190100b632d85bc8057196c2dd40298c3e166a006c8290ff9002e2ae873880130e340858b80800f00b40158931127a016c00389390ed632b2003c00d0012002c498893d124223a402d8efb126a00b4015877d00521b7c3a180070ffa20a402c4007805600b401486df0e86016c77d8935001a00240058931127a2484474877d000e0e3c02cc8e517ce2462014c931127a248402d8efb126a0034004800b11d21df401488f3000e1c04472891d00b20e441c787f511e2246417687b70f761d0c2b7892d1e16206c492c0c51e7901660058931127a248402c8bed123a003400488e50e02016c77d893511d21df4003835103762fbc496856f124a20a466d8918924b1b0c01487ff178a176c4924bc58376039c006800b0012239447988f1022a0dcc5e24bef904e1ffc2eb85e302292fb616a8240924300b40158e8c80b3016448c805b1df624d4016802b12421b7c3a1800d0012002c474877d11ca2f9e17687070f6d248602d8efb126a0034004800b11d21b0c02c8919126224f401488f3000e1c04472891d06da2f9c120834d06aa0e44478804112420444492c925097e332a490c00d0012002c47880e7124204525f3c91900160024006802911e60db448e8701000e021402e834d06aa0e4407388f1022a2f1602089218b06248409ac0c50251017610f8bf080b3016c0038931127a01640058009071e20a41a6834f0ffe1ff438c8241010a0b2423f8135022a175c0f5405b801600240068931127a00a4479800700b600b402e802b17ce006c5e28bed0e021c6447288e90f0200e461f88e3128e0e3c21a834d0482022416b82cf0dba1de43a083c50c0a142a5f3c009001600344a08931127a) (q (ReplayFast.packedGroup 6 0x2fe45d9821f0df612cc12685e10baa40544c5424d931e027c14c89b713461c4c4df870117660934127807b00f201f45928dc7190620cc1cb899f1c0610847924bb397662fe602989b30cc632925d9cbb30bc217544c58c4513552ece4c7809f053226dc4d18713137e1c0403d807900fa2c946e38c8310660e5c4cf8e030c4710847ce42998e1a268a04fcbf9131e014c4d98cb91316319c2ea89ab18d626dc6e984b3176612b404f8edd132d027e38c86f70ef61bec10f80531366268c65c898b0082165c61988d7013e30ac33189bf096a267c0e78379159a04b434b825f0532188a5d9c98f18ce31ac4db87191ba612cc37b877b0df6268c02989b300f61b6c101823f17662ffc4df4dd3931e319c63589b70baa26ac02989b3134632e44c580411ba626fc33184e3093e40445d9c7190dae32e44c5807b00f201f425a899f17661efc3fe838b159a380a5d9c3790e321b6c10589a300822ecc37c4dd3931e014c4d989a31972362c4c54c6b8baa26ac02989b3134632e44c58041097e374c4d185d5135612fc04e809b0e3a31ac4cf8833096a1f7c4cb877b197d31ae65c898b00a626cc0e786631fe61a5a633c98f18d6371c4db8c6719c226fa633c0531366268c65c898b008215bc2728c67194931ae4c78cb91316268c03d807900fa0d5c80f871d0e3226fc4db8c6b133e0e541c78e03132e03b611582ff00a626cc2b7804104c2097c19f8ea309ca0b8c1068485097a03b2635c05318d626ca80fc0531366268c4c78cb9190626fc2b7901f196e267a80fc07b072a0e3c029898f1972320c4df8db51336407c235845f18561dec3c089b71fb61be2615c053185626ca80fc9a300a626cc5928cbb136d320e04e809b00f601f480f899f10662c94641501f80a626cc1ab898f1346262c02081cf159a264c1c58997203b04ac0788ca4997301ec03c807d18ba17847018cb9137e1c7480d8acd133d406e4198e1e997317844d18053136615bc65b899f0732200438c8cb9136d22de1fc882087d722dc1f5501985061cea80bc01501c930a620d8c289fe7014c4d9807b00f201f430f860f1fe6269a4a1c2ff067d188e02989b3011a23f4311862510a221dc06640ed9286023447e80ed01d22b2a80acd9d1355404e3c287b49ba7374c4df50119b3a265a807c2ff1ad140361b98c4ca017198c2dd5009852e0a7422a50018a4a147c34e4ff38b0a372a7f8c65d0c161a5a7c5c2e110c933ae24c804699931d6c40d4c5398ba262a03ac5df1965014e62989c300fa01e402989a7013201d404e85dd0d7233242dc85850d15332602989a7194b160c4d54c5787be0bfc1914b19991626fa34fc01502d101d602989a70c5a2c62029c07500a6178c675405380a6267c62b869e99470f8c625c6291019014e0298ca31385195e31384a50b35014e04c80750bc6025c65289c70b2e195c04e86b90cb2014c1cb814701ce3324625405380f601e403e8e0300a60e444cb8f79131d014e04c809700a605240a380ad01c933661c888009993026432b809d00ea178c35c8659194a271c224807b00f201f45e68677088a372c30a88ff16ba17cc1e3899b02960efa651cff30fd931b61728f8a987b17c440484e90e861ce203acc6d0b7201f403c809d0132332461e86bd0d16196403a89bf194a271c34f898b0b2e31144cb900113462f8c4db8cd910163fc425a899e987b165c664869f18da16e432b85e880eb31b4664869f0b72165c2f487ad194a271c6368cc90d3e262c04e80990cae1af44d1865917c626dc61e899f00ea31a61ca8c438e321ff203acc6900fa01ec03c8e03013602641c78075194611fa61ec98b134619645f189b700fa01e42cb807b187a380c1b7898f05da01045668719201530f622486590b72262c03d80791886110c6228c3d0b79310e03e80790d1601ec02985930b22310c30180e111ae133c80483330ff20e2c37d8445040e0f12804c07b00f2081410183c5162a11127f8c053078e0f7c1e789931336164c2c8860301c2235c1e1820506693326636898b194a271c2cb807b00f2014c03e8cc90c2a372c62989c3106a20c44cf89bf1fe2265c2228fff132640241e383cf13360efc1de816701c20cd4102859111ad4026210836318ee263a7ffc36305fe3fda7f8cc53138620d44cf898b20123fc44db8fff194a271c418807d00f601e47018835133e0f7c4df898f05da40327ffcc53138620c44df8835133e3fc44db898f05da32944e3898b201201e403d807d199218546e5859707163ffc806cca5138e1c644d180411016402e4d187130e861b6410582629fe332944e38c53138620d44cf8831137e01e403d807d199218546e58c6d0b72165c37087810f52263c38382ed1fe20e2c80587b69fff0f1c7ff500b938e015402987430e8a26ec39d8fff08260ed4621834e9fe3263c4df807b00f201f47018075187e266c3a1874513761cec2c985911fe140261bc898e9fbb086419a4cc9999226fc4188cea9993268c6368ca5138e322c4e18cc9200d3f3e3898b9b80820de45cd4cc98cae1fcc38c8fcf199133ae62989c298db262c65289c7013a026403d807900fa26ac6758c6d1386175c7ee86b9106219dc4df8dcb0c2a401c3808719134626dc4c787810ace166c6fd8ee5094a128460750079fa6166a5d4c49f175140161e7880aa007) (ReplayFast.packedGroup 6 0x3c00988e29da30b441424eab80a63ea440d4e738cc62f8a6a7c22b1a9d39b62a984990a15395e00b8114988f06d462347cf8d761f3c35c4e118e8a28526e9c7170df1318e0af83c2912706fc631487d90fa224a6b3c3e105d6113268bc897042533ae0f386be99bf271c19d833d0fca02840ff8844997317d42f881a71eb132c617c8480995f014c3ec87d705f215ec6808b3f10450d0e215830706850406080807e994b15fc35b4c9585420bea647c0a902a5320e0e482de98eb08f437c4c6b8f122852633c2af0779318e33c8e0298bb0e3c1a64bb78bc60e645db4c53940a0c1c5014c518cb61a52624c35906da27a2623c0b302d131061b1841b19cd0c6e029800f0635246653b8a13153624644ee4c1b9a7629d430a8a8e923b03141b7891c981f0f141038240979f014c0088013001e25025cac1bb15f92dfe16b809780a6025a08fc313023d03d618980f48f4b0d8c7fb47a380a6061c03246518f4602243d2464d8c9a01843284b199ba22f3a4e3c7e31f49270e0628e10937700dc62449578602255a4dbc0351cd926ce1808f62934f24bc739467586de19d24d1c36d1cad13b63b684ec835302540d441238522048a4cfc2cf1da1265e2a98cea932708147c748a1816622824c7c0530022003c00988e89317014c008800f0026251a46bc0b31961026e029800f002600444bd409980a62dfa04bc0111d5501ee5968a8c80f30fcc40f40578856368a029c0531345015600a821919e1014e02989b300aa267c04d80991fae270c38e86d90416015c03c899700f6264c1c5898f012e073c1bc8041013f04ac498825e812f3f5c4e1809b0e3a01ec4c988d7138e014c4d9898b18ba269c03ec61f200d01ee02a899f11ae271c7f98be080f33f5c4e1809b01321c7436c820b11ae271c02a899f00f601e403e80971c060f7c47e4097936e269c04f8c6f012d26de02a899f1fae270c4c7836100a626cc62e898b039e010480e409f80aa267c7eb89c3131e0d8421080531366235c4e3809f100e187c22789a7039e314a47ec3591929015e46b89c71fe601544cf8057131e0de447e898a80af263c38689b711ae271c02989b300aa267c5f0880d078e0f8c47e898b039e015a47ecfd71386235c4e38055133e2f844c9880d078e025c24f8c5d072e269c198808d8172168a02bc08d11fa235c4e3809f01362e544dd874d0e96214443b8fd71386264c4c780990e3a1b6410c809700f6015c020812d025602e40508331019a0e2c2cb823f1ace12c246bc09b188e270c46b87e8937f10844d5c22b1f39256e24b85830961235e04d8c4719be270a125c65d0c1e2d6204dc8d701360154029895b1fd6206c42089ab0e321b642c1824a9357235c02989b3137e15bc04b849f136e1c142c18db31355256e4df89c7188226ec02a8053107e025c46b809b00f601f4607895b0f522c644e185a71649303e2c288d7812e015c252c4970961027632e860b0d29026e4df84a513761d0c02989b31766263a02ac09700a626cc03d805500fa015c60d8c510962026c3a18099094a1b3c4df877913761e9c2b788291cea133c607409b9836027404d88d70e3a20cc3f048d7812e015c62884b11836127c02989b3137e15bc46b89bb1882271c4148dd9131e3d544c54c418e8a027a46bc09718a2015c258807d00f6235c3d4807d1881235e04b805718a212c460d87190db2318c46b4c019052206a46bc71911ae160c6004c63812e015c62885890961303e7098c0e98a3125c04b4c4d9856372a620c58512b530ae32e860f0d29306e7eb89c2981f26dc38289bf0efa1ed2601c0c506ba0c9258bc04106f2098a04bc09700a626cc36b8743013212944df89bb0ade263c3898b16980301f400c8203179b133c37d4b17980226fa125c07d0b12161c26788d704061bea04bc701012e26ac61089c30e3a1c644df898f136e12fc02989b30ade1e043dd84e504961bb2252c7430ec2300a04bc097191e26fa112c7e3180d03b6085838906a102663a1876b1805025e02989b31916270c2c189a70e32263c3808099012e03b41128357094a0d841b3899f13162c5c2ed89c70292266e30f8aee894b0d5c4d3898f0b72014c4d9807b132e31345e683791772267c10c8b1704823f144e38c750c3e0cc467e8cae844b1c0464589c30e3216e42c180ed00a626cc4d389b7131e15bc4cd8997189a0e2c5e680411d4612942508bb904160864131825f1f8a0ba411280e7181e04a25dcccf11fde00547e2499b8b06269c38c89b7131e1c04115899b13160104631825f133e082c58b86dd138e1d0c04f499b931e1c644db822b0e02026404b83970bb605240a380b901ce0cfc1a087e3060e1064375859f1336136468b8c63133d03b64d389b7131e16e404c809700f601e403e8e0318362ee417f822b01da0cfc4c580e70bb631040a04bb9931e01f403d80791c06306c02989b3132e31340628bb90082073c094899f01ce0e3c5c080f51335306e1ad900c9807027c4e34bf98e3a2c7a5d9c71318050a66062835d0645027e04f89a700a6306a127c3cf1d8909361ea880a813f263c04f824d18a2270a126c98f013e0a644db870113461c4c4df824d132e093c6e383911905093e127823b0b0e3f62127c5d50bc201e403e86fb099e005c00c84ad022a2c54731424d931e027c14c89b70e02))) (q (q (ReplayFast.packedGroup 6 0x20dc12a5071887611fa837c4090ee6207264ac7dd058e32526f5c06518a237aa5d4c7b51752137a641cc8308a537760a68ddca0db0b5411f4d8b93ca2ad46c58aa2a0d70e341a95069818a28d44ab8a5ca0cf132c01f506587be113a831c4cd1a0a10fc220809aa0c31b0433e857ea0bf10d41df505d8afe1b0282dc2cb0fb9416611d86ff0aba38ac68881bd063608646cb4e2b8aba06fc16c80108397072c7155057887a02641c3843b06360d4282ac7a10f3e0c6a156c7df0fae0ab417d5053912e2172828c745187d413e26584cd001e00fa826c18f03d1412e009800f0022253a811c7450f6d3e4e030818d0afe1ae27b9c54d099d1ad65e98146851b2f4c0a2813f0d6a1792119c1f3057e0a341194f3785920bf2787c53910523c3c23e819100ca3cd615383bc9e1f14e415680651e0b062c1df4ed58f1e3dca728cf351e1d37ce1c68b809bd703641984d538c2a17d2628c40107fe019243ec3df057611341908dbf048a08ce119887d0421241621086c512092bd63f286c515e930763a0896b133d2fee2c8859311d12df61fd8d529673182c628490587be0d6417f833b067a2f845668dbf064624440c08525120916be15282888b4b0bb44b783cd07960d8416287bb17f60b7a1d3c58320462a2c2c48587129e169420c841d0856293c512838f069a087c1038203047608dc54283a71e6e2fc4543873b0e7e155c25a87a8874f160c2c48587129e16942158a2508321074527902315160e3c1a6823b150a087c2c285ed1b4e2a0c54089a912d2248c3a183a7150e1e2436186ef1bd61cac396854509d609ac6f943a78b0616942158a25083a293c8118a8b0b0a17b46d38a81074e2a344148dce874f1d0c541860f074e203a2d2c5830b4a2a3459c8a4f200a1d0c2c185851672293c2d28a8d16ba0f3c8118a8b0b12161c4a781f1200a2df41838301144a28341c582190dba16bc1994b7d9502186c30c89a912d2248c1d683af0fca38b413281510e4a2174543884b0e7e1cec3628557150a3e0447dc7190dad16a60e78b7c8b4b160c59c8a4f0b0a408c54588fb183a16942d485dd1e0a2a0c6d38a61039e1a6c76a856f141a2a2419888251ca1307647d85831672293c1d2902315161ffc4128c1d141a3e4c4f94c1d8b06408c54585890b0e253c60e89d701ba412610c8332983b1ffc4138a83104a2a245aacef113e523ee2c18b39149e0e948118a8b06ae2d5450683970716275c51289f3183a23ec54188270c820e5c14f9047903e394640d8771184523ee7c68dfd11f60bb45444c1d86ae160c8118a8b0b4a17743fb881f15060f1c6094b5586ae160c59c8a4f20462a2c1e48b55183a17747828c1315052d561ab882516a930762c1902315161fec38e83570b062ce45278b55951239444f94b398b06408c5458c1d16722a0c2ee88350bda1fec5bb8a25141a27cc1d28f6d0e363e3259cc5830b0a2a048118a8b0b12161c4a78b55151a3ccc5068395167208641974b558b0630741d290231516161c4148b551b9e2a24543877f208e0e3c51289f31b463e3410f87191c35411e2c18b551512408c5458829001a1ffc38085a5209130762c1902315160d5c8238a83183a2a344148b55001a373c3ff8a890e022a1c2d2877f2093206c530903f8e862ffa60ec5830b0a408c5458357208e369c81f8a250b061614540902315160d5c8238a830c1e41244198c1c96730f1c59c50498b06408c5458dd913ae0d9c4f950478bba411641a87fe9673160c2c28b391501410e257904184321b7281fc5830b0a2a048118a8b0b1217b45418f33141a40fc7cb834d1bea116c6ec503f8b0616145409023151617b4541860f0b12161c4a78203207b319419743a98fca0ea43965023a0461fa281dcf6d141940e613f8010a06f08ec38f5025a06e10242059024a06f0cd481985ad16b6208281ac3c3036e05aa819c0df066940c61f883ef00c940be36e84af0b5640b6410902b87fa0fec0325029903e206c813c3fd16b540960328b5b1b3131561978c5506693ebe4158faea047160c4f9871514c1386e37c8e1b0df5408621a834ca03f12fc3348a629fdb0a747f6501d86c20c241118c069f6705ac03281b707f609dc1de405380a63eca7ddc0531f753efe0298fbe9f5f014c7d74fab80a63eaa29bc0530a6d375e0298dd6800f014c0034bd580a62f52611c05318452d6e0298b5a9c17014c7054d5580a635526e7c0531b9d2e8e0298ba2853f014c14f4ebd80a63af26cdc0531b3536e60298db897a3014c5e84d9380a6364a56fc05315bd36460298d908023014c008400f80a6003a009c0530025340e0298d029733014c5cc4d0580a63412680c0531a01355e0298d5696e7014c5b94b5580a62d525ddc0531775254e0298952967f014c59f4bc180a62f02571c05315c52c0e0298b0295fb014c57e406580a601923b4c0530ed12b860298ae0a02b0a741f4454387860ef40db8542a023063c6f8426d87120374136500d831205aa7fbc36f11193c7e02980131e3d3fce2108a589fd728a41158a9a9fb30d943f54fd78d761afc298857e9f7b014c7de426d80a637c4199826d1f530abc7d2c19708252fbe3df8bee9e5f014c0098f2e972b014c1a886fb172a1be26acc1bf1ab13e3e16b823e9ec7014c31f864300c93d6639f873905a60a127aac0530022) (ReplayFast.packedGroup 6 0x43b651789fd14b23de450b50bf8c0e0eec39f50a78b0a429a642c71d1909429e22d83450b22421e88584b11c8f018c7ac445b868a43b422d90db214e20841fd83fd00ca14a425590870cb2391a853c34508b61c04853871d0e32164c85f8591221b251447b801b11ca2b0447450bf886a16445fd8947128223dc00d90bf11c9429e1a290a6a203003c78a50a78e02429a723c58b0b26020c72387172225391e4a78e4711e9429e2c985911e2921f6488887c88b74404853858508b543ae5588a331556335c50050e5901a187c53c8d3d14f53d567aa8ca11eda3f1e5218b1d14813d565028a03142a4374509445ba1da116c223834521b52c9e3a28bb291272904340cfc713d5116e880843b21da1b4c1a28f550e3a1c64120910b164e1a0422d88932185116e1c78b15065e2ee4199845b0262377a340c43b0cee1a045e7905721d52c9e38c8241071e1b4c30390c50666162c8618835164e178c87283509eab440424f8701221a44448879114912719e44498f6d1ea944563809106a2271e9c04d510f8e02440488690ed221e1c5c87d5111a0ae19e484c510f88761c04340800f0fd23c7a886d10121da1b4c1a285910b26442447c803d007623cc1a88b57071a23c2885c529092a12c2884d0b5070e14a419990c50c0d441e3f490ce9f1b28947c689f2a20b2a7c54d8a9d14522b044fb510398a20cd2880d0ed068a436c22150ff948e286418083aea1fb29247b68a1aa07740ec51d50fb8fd243e65578a6d1516425c554401f803e240a87bca3b21eb287451b8a4121e7352c4e750f194f229c452f8a771f1229ea877ca4f149629547c48a58a1db021c61c90c8a1d743ac7b68a43146e29045228cf7147d43ae50b8a131412284467b8a149abb08ac6ae50e9987212540414c6b98d6284a873c493099d43960598114a1c72ac43c48aaaa1c300ec7e24ac18456099a55ccab914620d6452d4ab995722b0286fc5910b26020a862c0af218943761838b1ca1b716442c98080a1b301840318412868b16141a250d7946a30fc4f550d5954e27f451789e11efa2a22869c2d5218f09f41044345868a431a868c2d905a21cea73bce77219f27fc52380391431433641b87dca1971d1480250c7803212c43698529218e43260df81b70c0d431e008809905a20822862c18702d10d162c28344a1871c046da8a371476290484b8a42a11f423c50b50c18fd236d45234b7186022dc2847ca13141a28547c48a08868b00648478344a17f0bb43be9022a17b05140a3818d01c942de36186e8a15f29e43618a76a1573fac4fb43458da60d1404480870032005424f8447088642bc8558daf071e018403181690c0e196434086790aba1ce41448209043e300438090b7065e36d485dca37147642e65f18a40a16f33ac82480b92163167c53c90ad97e229da855c345010e022422386d3215642c42ae8739215942d662890b3870e0cba856c019096240dc85650b1810e006400a860702d2018425850af8da6022400c8d6d047612c4856c20900c60a22855c087068a02243698019002a1c0438b84b100c2018c0b486070cb21a042ae8d910512082410f8e5517e242a65348be3150d429e410845b10350d162c28344a12f12fc59d5083872637c2788cf11155d0d161a2871d068a006424f87010da61c5c25885291f82420c32c86810cf2425c45b8bc110420ed4104821f1caa1fc45f88aae8fe30dc43f850979caa425c852ca6f21472f8c5465083868a006425885291f821c5c36987010b16181c84183bb0ef6082410f909f1ca90d162c283449c4b29bc7128ab4a1372a343318aa2a1232a6c3318a849c532a243318a9e868b426c00c80150832127c38086d30e3212c48488bd300c2018c29486590d0219e47e083451afa22dc410881b1c5203941da87f30fea0524104821f15e236043c0909f97e21bb45349085897e2a1a6c0ca5515360f4e4fc8ef113b90d1632c8bd30e32022400a83451b021fe457883d314de38965468ab11f122aaa578d0a115110f4e5e987190fce14f400a87012112389410483b5065e03941e985bd0b76039c5a18351027e42140e180f901ee428c25f84c315e2427a851c71915361b8c34d50a1a13a16ea712c7190e02087c48c85bb1c4a12fc84fcbf114d1389638c8a9b14ee389430f8b5892332a9c5f88aac868b00540708345066a24646c7ca6f151a2f8c5554919883242242de85bb213a246421a908501e2276c6c789de9233246425f8a65149627bc77889d2a13b2a9c25f8a6a868b0ed41048243086a0d145dc84169b030224043909d088a360464e839901ca051284ec435107e377a84dc585093e1c0484886792116426684b87e9156d425e3f48a7d00522a8284acfc1212719442af50918b161b4c00c84b1210614a47e086070ca20eec3788208a11f13ec258508d9516198c550508b9042206c1f98840a1132a0c0148a70a10f181c1db8820a10b28845178a2d145633dc51450838da6006425885290a5e181c2af83bb09a242063798208a0ff0ff4032507d8a5e12c283dc35706be0d447d3451d8a3a18aa83cc15f03260f0a6c8c0650a06364283bc73b0eba355c631cfbd18c541d60dd81b5078941ce0da80b3023138c65558615152133ae0308063082910a641b8cea884f109c2148ac892a720bc71889528f1708a43c586e884ab)) (q (ReplayFast.packedGroup 6 0x14bc03180612216134c36991632186442c5e987190e3a1b4c1ca91a30666162c2c980e1221246943f9813908fe0bf416382c90412436a8d2c395170611c47ea85a5028d45b62f18efca2130e54199849f16be33bc073813122123bf432c8e250b7a42228b1c06121b2468c861c71d0e3219442c58593218613448a18f55234e458c8b691a4a34f1fcc3fc919122a946968aa918907223e828d1c5932339435686a8a16958329a456089eea34345ac53b5177a2ee2a328cfcab50c3e2a7a8b5d16b1555467619a832f072e03820b1c163233a18dc269519d82c614d430486d30e02134c2da862d0fd2291c55b8db5220644ae5ae8a5a9e0736d478150c1901a44445028be1146906ce083831a82c71c040d9881b1042058c38b912b1082100c860512b82c606cc40d8821068a20bc2c28717078e1b4c38084b119f61fa45238ab313fe296c176841d1d8a11345188357069e0ccc1a6903722e1058e0b190869baf39cc5254163836620841a2912b0e2e308452389ff1566058c6eb919b880636d20b1c821078e296c1768585148e058c4b78a30a25706cc40d8821078e1c0438f8bc10f8a1f3439d852904ca308c3f88a471432296c20e90fb86020eb20d9c58b036539565218ab1153a295c4fd83ab13bd231672d8bb8825f0d340978354858743ec72a87e9118906ce1618717036644aa66fc09706360d4a161c1b30586337a8b0c83b0cee181c35b85d922c1337e2c284b10a261b4c24f87010fd224ec4c089c1148e2abc55b8a7d1566116c51890cf060e10ac3148d3d07ae0f1c5f4885d1ce2167c05c8cdf06ae0cda8ccc0b906690b0e2c582c2a133164c8c4505997fe28fa708ca451eda285a23aca431eda2852161c3450da606cc161858508e902ce059803a974b384450b44758e3e1c0484c8475220e0e1c5a0910906661a242ac905922e111d6258852f00c2442c38f919d00c646648cd8b4122260bf46758679174a0d3c2f484750d71426624f870110764264258852f00c2442c38f919b233b311c303867921ce444c11e917b0dfd466e8cc91130cf21adc35e834f027a17a28ccc23d06a90b0e16187170366421a87cc7f121f1465e5248a3f0c3e28e28c9ca41083a29522d2c1bd0b490b0e0d985850585463e5148663144945be2108a34a1f71fa484650878e0243ea2d2c1b50c0d0b0e0438c390da6127c258852f0b4a0b0c842c70121310b0e38082c30b1617a43f48aaf156e2acc8678393065e39de1e38d3c8b4b1c0441d85a4836716140d9849f0e02442c25890870e721cfc3e6852f0f2e40e42d2d191213106ce1a28701210a463c38f8d6d0b0a442c258908722de1ce439f91590a5e1dec7a782650b4a39dc41c847d036606b43034e778b160b0c0ef85e908ee0e4c73b45a5907646442d28abd0fd5169649d8981148e27fc5508ab314b6169451851918cf6181c0d686bca31f46441a2858502c735b4885908722de1cfc6888163037a181a005c50700153b367668a58a10b1c04842918f2322464c8cb849f2131464e6b69193232f12bc6288e76a32b0aac20a5193878e442c8b7873f0cf60994303814b0fd2291c5188307076146462c28169a21612c484387390e7e45a4030801502d2021c3d45085868a463c38f908518a20e1c294834d0de21ce2842cceb21090b0e33d82c2a31f4364842c5850961137e5528a691b92421426f518d95362e24532518b950a31144ee4f0d9e1a2a1a8c4c355012e460c01e427587620ebc16082749b6728845148a250ade36ca6afc1891abd461e1ce813e9f1b28ec5128a4f08363e328c2ca2117c628aa6d9ca211b6628aa8c1c23706a9460653b8a7122ff2f8c52f517d953a099c54d517b9b2e436a785c1931e1537466e889b0a2f3257c51851779506187c538516fa216421c8b480109b2b45bc511497b860e28c204dc09b1b2a25ea8bac23122e703dc4dd5171815a00ea8b7c41b149945b633d9162a2d7187c54d416982d240e42ae8606a2d31ce4169873ea2cf29fc50d8bf513c9459604287a8a2c7181c35c81ad02d1458641d86bd035a07a28afc5571871457651a84211439456e1ea83b0a2b309e439f4163836a058c1aa820700fd455e6da87f1148d3286862833498a732846295155869e0d3401d82370635454e2158a22a2a31e7417b90cca29f29242158a32a29b2a9c5358a89145e352c4f0514ba296451e8a387810efe2a928a5c7bb154e45265358a89192e2ab28a3caa70f122ab28a2c3950661450e33c855ea1f7162c87d514184f61cfa89fc77f227b1d145ff513ba1a209ec89cc73b0e7e141c3d4513783760c6a89aca2d0e8a28ba899cae307f63af2898ca47195228625ddc829177544be52f8a7516b229ea896cb59146d44ae38090faa25318cc032512794c22a0c5438a8519ee2a221a2c5910689449650b8cc31429448e19a832f07120382890c195032e0cd21a2c58506893c0e4f58a051e0628da88fca3b01e2273a1a2c4d30689447622e845f0d7d446e51c8f6d141544664ff8ab320a2296a88bc389066544461ea83cf140d416e16c905aa20320fc5bc50bf949228cc52e8aab214f257c5004c859052379a22dc59b14f90d162c28344876b37b41fd83fd076a0194294873e868b429c0df845b21a20d14380910b0e7215740098c852201429e22d90a7221642fa887cfbd0669) (ReplayFast.packedGroup 6 0x434469851298c5e44a28eec5d90851319e633821ca3b7141c3cb8738a0d710d48354f13886e3c4a8ecc0a10191475e4fb8a9d19ae28a28eacaa914da2a2c8468be2a3a70efc1e182d1050d474653e89ff143228c44f18c7b86b60bfc63d51cf83f601928e6c2af082d472e2b78a60a393296c1ef8a18a30f2f4c8c351c793e62a145438a25045642da895d12b148d47162fe8b36a38729d42b78a5ea3833ef48ce51bf8d6211f204dc585013614d42c884b0a37b27c41158a22a37728545f08a569ebb443c1518f5ca37327e48428f90a36f00fc01d85d0a36b0be481882b4a3670a9439f51b193fa2a9c517822b123146b681883c0a17342e451b51ab88fa1fd423b51a7946e27bc5338a2112be292a8cfce1121fa330c23a409b8b22026a8bdc8351abe1fe435d51138cf219ec00950efa1de295a84aca290c3e288a844d1b3153941ee1f6839520070ef416384789e270bdc23e4ca19e2632827aecfbd077936ce518842114b5360662289d089bf153c2ae87dc86bf3c345164345945a108452b42c3807600f41ab835f06a625120b1c77f0f6d04e62ac855d0dfd026e2c2809b0e32164c0b1871d2216430c04d85850da636bc030858b0e32442c38e859302c604e41a2849f0e020b0c6be881b0fe61fd441380e517a636042d290bd09bd36060f68da1022a137e1a784df08b72a9c8428d808587026c2c286d31b5e14bc03180610b161c64268910b0e3a058c09c8345093e1c0422d82c290b30bfc58e445b8ca2162c2c2845b1c4a42248d58ccd10b205941df8607078e36ca666ca691ce62a7242cc859078e16142c58e25235633346d9c6591a7a2bc2666cdb309bd21661df8d2b0c064254863445b8b16161488691430022431c8d7827d043e34ac1e284170c0620d435e81e708b628245098a0d1396352c501445b88b629e45fa89de88b7469c17f87e5215e1b0c5fa89dc8587164c2c588f517f6253c00d8eb711ed026e2c9907b0e2e333483d8f5d0e2e058c2c282c32216162c2f2910d0962144c83e86d30b260d1424f87010bd63f0404d853d0cf2400c1de82650fd224ec4e089ff14fa2adc22d8ab3155e18a43bf87451dca1cb442c872ea1f31dfc61f50e99fe628ba83dc1630b0a0b0c885858b0bca44342c981390e0241ec0b1858522163f048434d73906e35ca842ca55084228aa161c5930e023c5409c82c31eba1614258852f00c2442c38b859302c6127c3808fc1210a4434889809b0cf21ae40f387e914fa28645fa89e290b31b2442c50858b0a4212844d089151942068cf8a7aa007400c303855f07724202801c6f10aba08241dc86069ebb164c3808f1502c620842c284b10a5e442c38b86d30b263f04845910d013619e430383b904121bcc378914285871b4c2c985850272058c380910b1eba0b0c886900320f723e4479803d00760204041907b0fdd400e0b1858522164434258852f00c601842c584d102720d1438f9003082e20dc6b986792361400e88683bf1a56180c86386b70f8a450a7f0c3df1a790b0e2c5870105853d762c987011e2a16140b1882107e604e488587011f82162c87c4db38c0e42540b291ae99132ab452b8c8913f5364614183c48273161409c4d6d87da420a666c8f51eba006a09cc4d3068a058c6d98701116e164c874907d09621b4c03090030b16364438c87170bca17a48868ccd107604e4472801b1282251c47b82ed027b1dfc811413982721af433c91ac827304e409e9048999b164c6b68ccc9b23058c1a28db321d2162c2c984b100c21b4c45b8d910bca179c38e87f9233a3f8419983c702622d7c8bd4d91a1d21b4c2c98d910ff2178c678413b866a04ec19751b38c3e29e28d6c01104fa46b28d8c011218e365c16487dca35f004411b90c6a35b180c1e2510d82ca19ec30350e982c60d146d98593116e1b4c874871d0e3236bc64e806100c614bc8ce83c7221a430c41f8b7922f7162c712917b21ca42aa8d5ca7722d6166a7f0c5931f821cfc47a88e9129e0ee47f08606a21b164c45b90c30b1613443289143078e443433d8603078a45ec10f90c72353436c143510d8e020f1c2c584d10ca2450c2c986070d6e05941dc87f522aa45ec10f8209221945ee380914722f638945f88d3d154d469e5158267145d45ee5348aa5150e458625f86eca1d31b4c0b183451b66164c45b90e90962018429790032226127c842409b8b161b4c873809aa2271b4c750883b0b261c048b086b7232219e48738ccd0135431e86380108137026c8bd9112999b45a466650e98e0236442c582c29b23058c1a28db30e3e164c36984b100c2400c2978063210e164c3808d910f9a45a43cb9191199b3cbc4c58ccd1e3d400e1f688db2005430e7e0808321631ce48b487a89b6714a47de86d3077a0efc88781670f4609ec13b90e89b0b169408a4c0181123612449c23d0699058e2c2816282d327a468e8a1e82c7430c0b187190e3a1b4c1a2849f0e0236bc269806100c630040b4881b10421fd441383c7081a162c19980b92162224c26f8aa713f229547628a2a89bf441426f8b3b17e236cc84e8a889b6736cc560822b097e27ca858c983043e42c2861c585218546967b68a1313ce272c501822b06ce10ac19d51639eda284c4f38a0712be280a884ca57145a2a944af89faa187058c38c871d0da60d146d784d302d2)))) (q (q (q (ReplayFast.packedGroup 6 0x29ec4fe8b3313c148ee123838f23ea1c0450b8ee11412283425f8c9908ea2bb43a187651c1644a40f2923b1d952bb636e8aed12c61cfc39d85070f5210ec1a650b99b6a40ec51f8663217147c653791f124ff1e0455a5165810e4592939d273238d1a062c28680a4f347d4705929ea4b30e2c7e28115010a10f48a4c2411305416653c905914bd3a5e74b89f6a0b33e2453846818b1641649498e2520b2091c8fa92930e02452493f92790d02451c92c91c7097e3e248848a2d22da34344ef5259948a2ab43619258a4ff428495186c30e8a47ac67b927ea293451c8a49283146e29a436183a98e8a0ea2941d0812292451c1c592ab250628ec54386c307514a0e25f92831932290a941c4bf200a4a0c1c58fc5254a01548b68a56a5571d0c3a286dd150e086425f92a9a5063f128a4d14722914a9e02a8fc4a103428484092a2a54b2c5410f8266a103420466152a3999a2a1a850ca891c52428282cc24725261c0494d858b20b22ad45468a6f14023304519514d897e32fa82cd29320b2091c94d91f5253e382c94e914d0f021d9489487430e024a8c51b90050f6a292c2b081e51d954a8e94e92a321e728ec8798a1ca5471e0494e8701200a4a8c21583070f6a02542b085651d96079452789ed122e25744e8836715e94a8e50f8fb525430e5402a529d872e178c06c81e31b4141669498247253a1e048fa8701253e1d0c8f590590e86401495051eba3d62022950d131072a293c7398a52a53f1b7410d82191eb2141c86d87a924a14a765448a6b1ce62a7a94dd1f5071644c42c985910dba2bb410c929980762c5294bc9f1187e293294acaed162a260c0dd90d108854a4e38e8246a5230d9c7c84f4588563d12947c5e31bbd4a364f98a4f12be2892945c5e317054a260f385e3028e3f540dd847aa50f080c01e5285949647ac5ae528381ce16fa940ca3b146e39cc51f527f93ee2a0c6ae8a28a4fb415c8aa51979b6a465c8604f0788563c1a938ca4d24e228e293dd277238d454e8a98a38a4f327bc5348cd7144149de3c48a86a4eb1e2453c52739712469a938ca2312be27c2937c2a9055e11f2920c775248149b61ad8a18a4d71ddc10b86dca1af435c52252698aae1432933caa724cb2964517895f13f9498e5ad88210dba0abc2065261953a073c4ef525f9446280c56c89cca4bb382c399863302b6181a8f6ccc31549420684091ed22ee46847c49088a4b706c40dd8146a4b33034517525780c214e461d5179a2f22aa290eca7722d6487292aca39237a368e6d18a22a4a74344928c73b13261b720d5c3cf200a0eb43a181aaa44b26d491289a0a1134224558524d94ba2a8c5198a8d249a2792927ca3b17c628da926c1cf024d492e0f286bca4934444405524784f61cea922c1050075067e0cf81d290af215c4605243837a1a22920c63b103548fe281902aa47b1da4410523b8ac21ed291cc283041148de7328866a46b06340c78330a4671d7490d4ead837e3ab2918c2d1077d30ee61d8606935f004c4d7522fa06210dc23e522d802a0382915c593129548a651f83011421489e530866314c9489604a808f135212fc2725223897e3672910d0311fe9487e404824d232d48765208b5d14a947ce0af912923e6063c35e521b8a063f0290cc94b0c3e2402631cc6300c9485e2fd9140a42b2f845054c1386f2304a909cfc11a42140c8185211888210fc78f520f9f7a3fd2906c0910126114a797c00f1e5d41fe7fa8b7d20fd482e61188209feb0efc1de815f1fe9482633286671592216c31283e310193fd613d80648dd700dc01a86ea85cf0b9c7fa4c4b87ce312a796c6291e5a2032903c3f3104548160d69203830a07a21d4c3a91a79480682b834e86fb0dec1be89c8a3ff093450b5157a2ae086c5718deca2af0abc3b082191846140c7ac4247848e1c7a843caad153a37243da5079810e19ec64f4247848e47d43b5907922ae421c36e821b04322b8c7ac8ded0a06308a8fec663149d455e12391fd0ed641e45e0870122ad47f63b58631122947ee314862717d144e6081803a848f091c38f51318da21d8c7dd433781b20cda78ac6c50dcd2bb649a91fb046e44e247cc74315d9091e84387591e2a47d412386dd043608647ac85091842164c47c49779a1e274a123cf15210e1d643d691f50e02308455b8a6d1432291c4ff8aa90e42047c2c58a8b097e47f44bb8a19148e0c041ea89c112761bb41238327226238b440581810a4a3e8a8fecaed161947ee1038934a1f70f5487d51f986ea0dfc4e549778ef625dc39d51f58d9e026a78ac70120f2421c3b18e0b1e2a47d28fbd03120bd3c560af8fbd1e2947d683c90871c161d8c0af87430e02308455b8a1923ea40c478a51f5959a296a78ac5930b220f0c1418f14a3e7181c39b83c29e6b0fbc79a51f197fe2a8a8f7ce2521de2b3484751ed94de47ae52f861f14c947a617f8a091aba279a899d1331035479e220843f0021479645b821b15c5478e7e082830412141c39d82d70f514786304880ca0f341e438f51d181361b728c3c6b708e21ae26f5c3931bd541e68438f1b23b6026c6108f1f20f21b7410c91e0a0f3476c78d8f1f0dba059410589630e7e478c281821d00ca364483c858520ea110421c81b1230e47428f1c2af07853c7e0078f1ea3c316448efc59300fd3c6e3cc8f1a9a63) (ReplayFast.packedGroup 6 0x21ae8c8886b14ee01f454d486b90d646442f58d1300fa24ac4d88a29153e28448cbc42b07aa4baa689c5eb123e269453a8a0b144629ec8a983d524f218941268d131cd53afe5428a8913e61c1c8e3486b98a6464495d886b125e25d453b91a115362a1475f8a12a14f282c5119153201e2752435cc531b6a4b7a248d191232e12445248aab14ba21ac85392ed146526ee5378a331a962792435c49114ba292450d83c9060229fc8cb9191137633644358a00937742fc248d197232212444dd92ed871633640c349bba32e124497689bb148228d45228a1d0f0210844f592658e0e39be115836119a7334c63c49bba322465c24892ed0d1a39bc52a8a59149a245c4ce895d149e287c76683070fca1b1436389ed0e0e08ac1a186ed01f203dc25f84c51376211c80382e311aa189c2b887ba9cdf46448cb849125da39bc5158aa7049e27e2737ce6f06ae2db42f188009cdf164c2c88d8d079e40143a186d924ca113410c8e6ea5db464441892bd25a6444487b895fa57a257c939ca55149e287c4e891b99a96292a4afd2bd16da3e344af8a2b060e46e24afc95f25962bac88491a70fc627a43c4870d24e5257e4e6895f139144462f18397100512468cb91912222336424889cf14724ba651a92e7940a0dbc972c3df018a2fd4725832898d70f7c191449198d61244865cf6d140d12468c89197222233649728c6b2196164c7b68a13142e282c48589511322272c8028b5d0e861d3c3a886290dae1b645f48591093e23cc2cf81f1040a02f4422873f09861b14274849099b3178c66c50cb9eda432a888cc6b18a6444448989991482256451a8a0525ce2872888c5eb22224ba452a8a59149a245c4ce8a1f140e3634975c80d0c52189c70a824d17d2344e442889b1a254ba69748f6d14254ba67b68a0312be279a973c9050fc94b7e58e8a42a197285c8658a14a56f2a948658aa6a4071af4901860698d7465c8c8883125be36ec3fe835725764b9463592b6a5cb29c451d8a4f141a4acc4eb4c6b98d6292c52b92e313d931ae6358a37148627ac971c4bf0e1a2cea635d11118d64b8a95dc7590dae1b64885884898d7444497292bb141228544f38c6b0e1a325a972c9cb06024b72971ca5f141627544f884bf0e1a01042718e4b177d4b7e8c892dea5c3178c3fd52df90621ff43fd85e307354b7658e89dea5b70aa43f05197a32e363a96bc7430f694b463bd87baa32f3e5c9409191232e4b4441f92bd1d2e464403e92cea5a34b4496aca3f1476198c85d52d1a322465c96992d506720e2c40085e702364b3c96b892b13622a0c5298a65153a12fc968900516ba0c3c3a5874d0c522f8c2df88510ce6220c07d52d996ba293a96bd19100f94b5696992cf00fa28a418392d0a5a71d6436b86d92216086c10c8f58a5a32c7454e52cf94ea29c4966ce7314bd4b2e3f286c322114b2610c8b00a58f442c962d16913261cfa961caeb13b54b06304859aa57f29d45268ce713a93cc61cb88009c3f20d42f18e1e9a270c1c68987e5075a3cc4091823106854af61c587fca5770c046f14aeb88362baa95cca4d13aa36545118a7115d70c1c1b18aea9e5738b47955293949a36549498a22a56f290453b8a5514264acc4ee52b59452257c4fb521d8c3e43027cbd21d155533c61578064830f164c2c88f97250e33c2057c0af030e0382959c3010ce94ac650d8b5d140d4abe5778330a55b430452452ab951a4a8e84d8e2e9e0f28cc5008f0713c94a5e56c89cea5270d8c673529196ba2932941c5390a621f826c7d09b1b1d49e64068a7ea3231614056c247015a46444138631185e490440d876116b649c60c4818f193e181c2a586bca32302b4123858b0dc5452e0878fc48dc72eec38e87010dc6384491d87811b6a27ac51b8a3f1f0a28d2371cbbb0e3a47d43808ed32322428492c89f91536295437182ed229549668a392a30d8649ca8c8c761253d3af675e924118453b4e8fa838b0b261644870821900aa412436e80d916b530ee61786311da62cfc57b8533232230ea92bce73141148ee6da8a40a1e7209c3188c2f1036308c29685332322495a81dc827153d1a06412906f15c6411a056c5850d0202b450992930d02347e7b68a40815b4a4c3408aab14822a9c12387011a3e2a948a38745207627e461f8a551dfe45b44ee80ad14560c1c2159290815b45b477f839500aa3f1492c80ad1cee0cc281dcaab0e8a1c0454d87b51e8715bc5334d1fa5261a0452082471a3e28ac183842b2076162c4fc8a8524f24a747a189dca0771a041238a9b23421b8c2c58c371509347e123929325352cce1ad837313992bb668f92968d03162c2c28681252643f4340824717a64a4c38090b915da43cc64c92711c2240ec3c08b331eda27ac50e914d146d43ce91d8f6d21e628da91dcc53234a281264cc8350bc6079c1cc8fd7010e3f52576d2930d0242e48fa8aed0e02446c708903b16663db44f58a37146a1e041b683df171230fc3a186dd04162b72599ca051dc2279c5038a09121625444c89111083a40145ae84bf1a161d443a786290fca21742df8dfb0d8a0ebc053884a95db091c91d8835251e2ccc1c791f50e02446c81d92831eda27ac51b89cf097e03141b98c9b19320c941e38a4304162bb47528e0b03ca11ec240843b05f94a0e1808a370f0212fc6854b33948a)) (q (ReplayFast.packedGroup 6 0x1a04967871d215242541c5898324ae0902854d1e91519425638e909514a601f452e50958fc64ad46c6871d00fa24fc4e2898514662804262836115e93e5e505925d0d8921ae11980ad10d62a6c5428a411426300467c8b2d01ce2d7c6f1cc0d145531663408f9690d721ac1198659217521ae11980ad259e378c6008cf910d631645068a8913061e0410f86e91e571c145304c598466300467c90a716be039c62c486ba51a21ac73991a69c9327b49348a1e90e321c40644de38466378c3408db49bc7300467c86590d8a378c5af80e71c9201ec5514e4996be039c2de91e89bc74aac3f28307143e42545ae46c59422286c30f92b0815b02b415b8aa9148e49f433d86791e3e091c3628dc30d862abc7b6883705ee1d643cc87d88d8b0adc1238a4714fa2aa46e186c30d8a1b1c5578fc714b610741e483011302270449d8ab7200a2d7429286291c5a47ca15bc0ad0cb249f498482b72175103631888270ec2206a15bc6790cf6196415b840d1eda2a1432c8313261a277462284b5145510363618f6d06264c3425a871d25760d7a15bc7e30cf2196418982b70c62209c617881b078e0acc67d840d031e49747248a7714aa378c4ee85e320b9392641386c31e5615fc36085e3261e1d847244f2b8ec242ba15bc7e30cf219ec34685eb1e5642a449789b5131e295455582b723262d7480286270c5238b487d88611152048a854c65906261b0c7b6871d257642a2989c6a91fa94c464828c06a6134c2405686591b86493a987c301149e378c4eb530d906a079c1cc85e317a63f540a4814702060c6c07282f708763c2a795c301149a269448f8a7f07922d7420e90050a4a3caa985c9930e754c266e18a40a5b3003c00992d8a603003c009801111e94b66008894a8efb1df453c527d815a196407a90baa4bb1c7498051e9900a45dc96c40ad846602b455491e924ba0c4c867525d8d862abc18992baa3e72fa442e8845112e02fc191832706da08428f4c2331b86291a7dbc3d71f6d3b5e0c58ed6876b1d841da416d802a05b214fc827053d061e2c58186a29700548a54819903235f27d8c7ad1f613f361fb8fcc97a316145e84bd7905641bc680904692a720bc4a98bd7167d241601a8904918700dc461517b8fc647a27d9c05f23e53b5e0f2917a82db3ecc0b6429f8bba0a7a262c4c51dad400e1c3927c9f2710dc8014f0f832a3e4a40cc8191e1d00e61898038a36b19ec92e507b886e41ea8adc06323693d760318f5ca133164484c478b8d861e2a657c837195d3ec637091469ecb0c048ad4f3d88ca3cf255cc31315712ed61c38bb48a2f145c7b24fa1835a3ec22e6c5cd1f413e0624a8f8080a70acc0294bf397e6129a96ac0910126115292cc7610db1476e0e48696a2af1dac40d50f58eb2476a248c0a304e908ce248823323223f1e3b086d717834b1c36c4b558ec2455c36c42338b162d548c8823307222f0492b8fc5020630ee2c8803a978330ec248882725a908ce5aa919104660e5c5e0925717f52f062488bc1187620a441392f924b136262c88b008467314c7e38bc1187612444148d8d21ea29545098a2b079200e47ce88fd0466362287acc5321ea2c7454350f5987612444138c53163a33325aac58b092230ec413919116aa43d496ad30925a943d61c590f4a61330ec24888271b6943d62f3880096ab124461d882721ea124461d882710522f046c68e1d2612293c5418b5513ad4c262488c3b104e20a4985830726124b7696e89dca617209c514866323094c2657580f1165a294a8c5d18b1455387654489e11c523872938c21b0db149a63838cd698772f04248919118764c2459792bd1b7649a440d881f0b26162c1598cfb081a06247088c9f010e0224221811506aa36d410f8a4113d6290c879c70717e130ee31890f3185e206c1598c3b19f649c420653099782124475e8f54a60f0e642f352698c7618f45ad8ba2978312448c88825178233243189306978312445e08681104a49a43188c2f103633ec5b9818f03121af42bc8c9ea60320949805297a52e2812934c491104a46449838bc1104a206c40f8b730ee216440c48607193e49a4044854b05594c1e31d863d15c62dcc40e82ab1db54c161cd87fc9db73b6c3f053038bce1fea87aca3f21ea28ea980d2410ed62e8a692cd2514e14bfe38386eca5fb28d45668a04a1d72aac97c90eaa5f72aac53790eb0e1a2802435c86b14a512462c58490a3db47b455352f9a5f21c3438289fca5f329ac977c70713dd21ae95a8a9a89234644248886b25de4bde41a8b4aa5eb14b436b52f3947229dc53889d5144646f40788342a5df4bbc6c752f18b2616444a752efa322124443592df072a495c03e85930b222402976c70713ed4bae63292aea5bf4b3c53b5257843214da87aca1d1dba273a85cc5350dad429e92b8a1090d712448c8886b165e20d425a90b89ad32d64533486b892246444358e1f1ad229245468a1b146627941ae8f709ad3464470f8c53214e35a48c88e1f21ea464470f8c53234949e696f8a129ad3464470f8c53257635a4853ca711476289450689d707aa0a626b4cc531f8e464470f8c53214e284c51589dd085635a2853d1911c3e429c629927925bf2c7450a5279a322387c1ea9279139a326c4f45279a322387c2158d6925b921ae6c7919110d628e4689c07d147d) (ReplayFast.packedGroup 6 0x477c22242df89560b7a172c0430fce002c11882e48bdf42ac013c02713b5131e1cb84c19f7a3efc198821b01b20192172c59105bf164c5fd89010cc624b2118c2190506478c3b2876318c508b61c585930b22061c116871d24ae4382116c83f25362d2207fcebd07f203ac07f822d102618f48f291a2845b0fe445b8b5b0eea1ddc0af8c6316d22cac13e8445037e021c64f40ff81d60fe41c58ed324ae0cbc8f28b5b02be2caa075c76123ca026e36e809b0db1010e0218a0d149e03ac546917717c103ae0218a71141a293c54289691352248c3f3800b074a497442b80eb08420bfc1ac822d150e1b0c738890d1cca3e746df8231045e212c452885d04e63aa2075c04324ba2a243f3800b150a215c5068a4f150603ac1168a8701fe0b9453087051efd03fe5388a4f24ba2a24512887b0cca199c4b489a912462b2443488811d5e03fc48e89d7072229843828bf11676087c25c834d06a2211c21f8441063607c486f422d8ec21644116895f22762b8a075d25d15122a0c5428a7112d226a449187e70016182430e8621045a2a1c07586670cca1a3c3488c6d05be2b2421187b9182a114216fc68f1352248c72c87490f7103ae49189a912d229c454186210c3a0b7c2608a610e0a03aa260c1c923961a6a16fca610d861c143c8422d8ec216446f68593247e430a021cac70086284c52a87e7001608b416f877b24ba451c3b087390e76140c13d8ae3205908b654d822d05bf1a04555422da4ba2a9c11684c70ca21d842c88593218617ec281902c845b198c7cc89b512ea24bc21082ff06b23bd47ce833d0b763e6c6df80f710ba0b7c11682e510962b6c225c4850b350b7e4da892f10ba16ec4ba89a705be130467f869510962b6c2258910898f198c7cc89b512ea24bc2f78aa50b763e6c45d88c718da131c21189c30b363abc5ac8b8716122be61818dc49387270c56dc609089a114c1e38693168a20824e1c36d13f1231e0e48f430d3522ee25d8a66898f16ec7cc89b512ea24bc4d38c6d10d21d2444088c70f72270c2b7859f1612131a2f7c7610e760a0c5fd40438fce002c02185ef0ef61e043c48a9f153a1d6487a8f1b0e721cec57c89ae8bdf1f9c005804310ae2b1c2f78a5d1d8601f22f7cac7008617bc30f8f871dc221ae38e90068bdf1f9c005804310ae1dec93f871d21c6356c6c387590bdd215e3bd925d228e1d8439c873b221609ec1418ae689132cdc14340eb8ade31b43dd40438086375c5294043a14e21ac02180458e0a4bba021cac7008624ac4b889b113ee0db453284bf17c62e247748e510dda19cc3f18229134648da021cac710d639cc0228ecf16c60c7442a89ef01d648941b682ed1bf61874244804315b6167a42ac4c31e29010e42a8be90086083c13144898912129c66688c1060a268c02840eb93de37ec7678b630b363abc24488ba808b3b3c5b180c506de073c56c891d17ea04b430e80eb091239cc0228dfb1b8901160228857094d22ee42288bb17e533366e28dfb13dd122626184890dcd21ae5638ccd0e0221ac5088de3142d21ae6668ac710d63e1c4fb870d14c933365638ccd1422285c38e8de3a4ba01f450d4ccd999a2a7c38e92bb14ca325c54e4ccd999a2b1a435c86b1b1d361e38e88b299bf0bfc1ac931118f93336666886ba4ba38a44354ccd9f0e363a563cac714ed31664f8836d144646f46044c0fa48240aa57cc59309192b1e9668a7492bf41fc90d8593129d24e60e4869a90d72f8c53546c5981e0d52353c3591dea3e7419e91750b751a068d08be0891b1424141807e83570e5441a81d520ae02b61a686a71272337a03dc2330cb242ec1d481ab015a295455590050e8601ec55392b713f24a541278a2a8357209c75e40ad846619e432c807b03562f8c5278a8d15120f3c8028d3d0e8602b454341ab94d629bc52583cf200a34f43a18a69015b4a7c88590b080f720c438e911125a6257a005d1d5015a06ac5dd83a900162a6c53b916b155600a460c849f0e861b5c38e929f23d9002e0d58bbb0466196485280ad035601ec24682331b0e2eec60086c30d0245dc54388090e86002c8589251158e1cec28189931b5d1a0696f82330cb238ec1198d87180219645f18ccd00fa47ac8fa874324a1123605681ab00f60ea424686c317761c743409177200d1a0638e92d31999123634090ae875308cc32c848d142501ee03d8a9b14ee29045098bbb15561b1425a8aa700fa4a6c552914707511b166f18a4080f708cc32c86c521762eec5fc886b15f22a8c55a927f00f6039c58a821f0dd21c1c5004af98466361c5dd8c01072a4b7c57c8a83151245dc60c880d19861d0c1e38a8726160cba57cd2df177608cc32c8e3b1c5e01f2435c86b181a2892435c2330cb22f8c371cc0d14411b161198659091b2be450641ab84661964056886b035625d454d8a77125e26d45428a4114aa284c62c8aa7180233e459685bb1f363e64073848d16be28ac07b89f9203a3b1442583cb10b906ae11986590356493a340c71d25a506ae43586c30fc608cc0568681180233e436281ab0dc62d545438a9d165a039c5af92ca835708cc6c38659107e4b3c8548e7f0356294c52e8e73250939fe95e8e2fa536420471241ab8d861f8c6c68e2f153a06ac5514e2f9cfe38ba362ca0b0d8a28543718fc68d0308cc6008cf91f2e))) (q (q (ReplayFast.packedGroup 6 0x1abe02186af0c6644a470592168d5f164c2c886af02be181470590c28d5f010c09885910962164c0728c2f0c0e141c2bf86910d5e3dec22290d121b639dc705818f0d72178c4dd46af9b22483c59b83c50e6e2b9a348c6af23ce10fc34888f50036252c474894f1282251c4638e9f1c0612fc382839107be342c7978c9b11e11abe6c885a580764622072c043185e12340b280e50b4a3d0c35781b124e638947cb90c920f23c3c2938eca8d5f05942c9811703821abc8869079221613fc296807f1aee0f127a1c043185e12340728087010a1ea40b2859123be26ee141873b07861d0c1e3880b151a26ec5554d4d8b2205942c98d9100fd16960218c2f091a03940b285a51a9a06c49398e251f2e3d0c8644f978c1218cc8948be1101a164c070908f078e3c5610d83349a9b30bc24681650b26045c0e081d90b220f1459b807f22520194102910d0a5a3532787c165221a41e488592f48b4b021c04287a902623c540ec8e0b248e0192072c0870086178c0ee8f1517a6169492d81bb072e0504787859301c9169602185e303ba05940e08b37225216947a1c6b90a4e41e278ac087010a1ea4098857f0d7218cc8948e0b248d12360b2808508821b141e28b370b260efc08391290b22361403f848d040e41e44c18061082d30be4138631185e44cc03c83fd205614cc57b86bd0d6e44342f181e89e0f2aac7838a489e1b282c60c8a109da703141934ec3a4ea29da75ec8f511ca23dc4748de312893aa649989791372219a40cc829103201e2480c10b0722240472d4e9794ea275453f9293147139fe8ce815f1cef48c41e14e598a6239463f087d7059a0bea717ca9b13ee1c348eb4e298e1a2fc270eca7714f227c45118a5f1bc71c3466b4dd7818a04b233ac2ff0ce933fe5f08a0299ab435c3da856f1d2d0f4e54d8a5523260f4a666d2671489327e1cb8b64990f0cf4662916e98db29344ea836314452cae5958a56987730ec58a4c5d946e3e144f54c3b81322d7a021c58b008530b697c8aa713f21c4c5334c1594f227c466b8a2297fb01040954bf394aa2fc452b4b2b953a2ab45348b6113bd2c661ac836113cd2bd61ac8bfc95c735a45534adb96b22b045334ac793fa270e66b8aac925b28b450f8a2f21f227a248ec2b3082d240604c8350918f00ec01e835081ff15bc6434043808624045fc80ff00861f9c005890117762a3489389f301d604c4512920f098e10644eb8367118d240607f8043177645dc54287e70016283448084b5123a27cc496870d14c124b693d8a8492032eec5468a891202330c543490181d604c45129221083227cc1ad88c6910320cc59740ff808603fc5fc804301fe0e543f3800b07da0cc464e8219177624b4878804317761f9c00580ff193a08641ca83ed066224b44e180b9120230b454f8a9d13ee22047f590f293874a8c555492d81720fb40988ff5087210dc86f8bcf135e30b496c40ff808624b407f49b5953628444afca9d10b228a2496c8330e3a1ff498387fa923b1c7495d444b9cbe1f8207fc0ff00862eec3f3800b1202112c53d8a7913e21c1c5f8821f237a10d462e4901954e2a9455591a11985112e0218bbb01fe112c5088a9f153a2164514888180862eec5518a9d0fce002c21a838f069a164c2c889011cee34aa225c66316c63b3c5f18a6f0c3e4394892859d06322e1a07fc7e70016010c07580ff14ee247c4d28a0b14f627c451191bd0f020d6c38382ff067610cc21889431bf645cc37640ff80861f9c0058bbb01d603fc49789751536284c51591a1212208b617f8b8681ff1f9c0058043026240c47fa87e70016010c21b8439083203ac07f8a11125625c44d88a2913ee26bc17f835b0a7a2bd2098c131045903fe021844901fe198c30f8e7316c616745968c19141229ac06380c50ea22c62172c15f1c1508b63b1850321be42c2098c763243503fe0218bbb254503ae21a838f0b22164c5c0834d007634ac90983f11c15010e0988a7101fe2a348bb80eb150e2a143618a4f150625a44d48923008608b41728a25121a3064651874b0e9a21744f9822b203a1bbc225884a845b449c54640ff8fce002c07f804281d704c43f3800b008603ac527822d144a27cc1b08421118e220497848c7950a08ac54487810e0e32f419d48818506220483b8797002205941e192331f7922ee220810d16bd22063cc828120ed1a462c98591007a4a622f7c06100be1de216fc219247104c63f3800b008603fc16f81310e3a0b9442b85ef00320864581806122420fdc0af8c63077e09f422280870a1a43222f7c8570bde1a4242bc05f04362c0a348cfbd00ca057c8e945ef8eda1b5c2f786908f233ef47df8331043602bc8e945ef8eda17ba348c4ab245517be36b84ab0b26250490c900685cb1c741c592570716164c61d8fc482630b7c3f3800b008603fc41f813105ca116c2f78a4d14f629e44f88a7f0d1f1d14340c70721f117be172868114a628a42108b6d0bdd1a0617286631c3a116c3408c451e1a49a44e44681946644d460c42e5872e3894878914705ca2a6c54f8a9d14ca17ee3618cd485cb187c975413196f24af438085931c4a42842f3859102620b9482c8a7682630e2c54d8a9d12024a94098904885cb198c30f8cc31ead0b7e3f3800b008603fc11682e50e3a361c3ac8f1b0db2086416f920f0b22) (ReplayFast.packedGroup 6 0x111e37c855b0df5045e08b90270dad103694386fa80f7162c03d43a98bae214a179c6c30e590b965558a5d1466286c5008b1901150ade5278d81143d08ce2f7891c822f0bcc36d40e38842022e17f8ae880f7010c3f3808b01c60adc03d8bf90751038e04580e317f2038c0458233087210d421b804310621c7408b840d0af219e422382e51ade1dbc5cc912903ca2fba206c40d25b1111e2bc86790fbe0be423091290d7910367cf904b2602380c7d38f2f01e203141ae89468467022c071823305ee010c418871d171e48bc0f28b991a721fea119c08b0466038c02188310e3a4aec3d585790cf20b945c78d6f206234cc5cc42e590620be489486bd08e61ff2119c08b01c6010c418871d1c3e08cc2bd903105ca37fc179c96307790b962bd90310ede2e643e8912903ca057c785819884671f7c3eb82f90eda2e64894903103ca057c7ca8198846329dc5268c59141506361e391e0826312fc2df40e38086022c418871d01c604c433c867b046223cc0c682331ef60b2c1688b8f0fb21dbc63142338466057c0578b991eba01942bd8bad171d08ce1df83c51f7a0b1c5c74231808604cc04541ab8032398a098c0e301161c740218831026206ac0448579088a164c09982310c5e18cc89486af260908c635e920503d2063c1df41ab8086022c09880e3026606ac47982310c5e18cc89485930d5d08c64188593046239fc10c8591010108c67de83f70af63a320d5c133031b1c74418930482671c7441892e082631c740218831010e02143fd81311e1e1eac31986ab17321f5a098cd870b22353488584d32191038e045804310624a3c07186590cf219ec056843f0b9a4262071c043011620c4947871d1f5e123407180890af20ab42ab92030c6644a45cc87e101cb0aa458140e38086022c7d7848d0e3a20c495e92bb251e038c21f91e70026003c47b898f26023cbc38690972095038e2c98115213102b6825930117c6263a045c0430fce022c15b823300f619e433d83a90356010c3f382b700f60ea41ca8835046619ec33c8659022e015461680ad228e471c7ab9185188a462c66b89c8815b02b407180e50596434424081e51c15039623d847903ca0b341638e0b0e75038e22387a912fe11e2056cc5107fe140c3b18f588117010c07286790cf6022c41a80ad01c61a943178633225204c4007898f1f4e23a408b86af120904c6179922e81c7010c045883501ca19e433d80ad0cb2038c098907b022e451c616908f238e461447a918a826319ec33c9113001e00448259301131e006c7c488f6822f0e640f385e317a63f52071c043011620d4098903101c632741ca907b04363d841988065031a1202071c043011604c481880e50cf219ec0568bd3022e180409890310cf2164c85880e30c06382c0f28198822f20d41cc9288815b20d40ea8435071e02b2045c08b0bf20392075c27b1c161cfa045c04305ca039433d8659022e03ac0459147185a46c48e3918523162f8c560408b8262022c118920f21b61112075c11700860b94072867b0cf203ac2c885930b9a42648f38d76822f010c17280e50cf6178c08b8bd3185a04cc71291b121de10345c18397262510368478acd1fc244d47bc89fa85cb209c607881e8267178c33d86791bbe0e443548147063610fc7a590da822f010c072867b081a04c426380eb011716442c986030c02022c57f8f7b1b2103ae02180e50cf619e42c985910c061a42072c0eb008603945e981170c5e04cc21a8c9911e20e5402a87908267010c8168117808603945e980eb0b26045c21a8c9905ca4a844784117808603940758651185e04cc021859317a6326408b8d1b05ca1b1405788f1072a4122478c8f1120a2a1453b89f91426299c4ee8b33129f03140788947808204a2482d08f11eb0bfc58e8a8714d2352c4ef48f1944a28ac5178a211f1228b2172c59117f63ed447a894f1a9623c2099c593071e04cc1a68b810b2201fc103907485330bfc14c40eb8086039447482e50a0e04c40758bd31932488421c843711e7412c7d39301131e352c7cf42e58b22164c86182e50c0d23a609886332252382c13d913b228217fc8d646af84364702045c8f31282251447a801b011623a44a7894711721c143c084bf18fa241437640e580861abc07291290c5e16442c985fd1fea09dc10b83c300a636ba816d1c522513d0e61f8a4a81cb010c61786af01ca164c7a18ff5205a1114869821925f647bc87691350e8a2a9449989b914ae337c50a502d808630bc2c98ff50b22134432891e7205a057c30283b7228615d40328217224636bc3a191eea05b164c61786072216152c27d902d00be09dc10b83c31b5e470448e502d80ca1de436b86dd1d9608140c783c29feb16445fd88f711ea006c4a78fb10bf53d0e2c884d10b261abc32880e5008630bc0998d770d8a057c3028f43077a09dc13e8065002215d48a14f438b220f1c7a18feb882e473448e8f9780c636ba7a1c2191b1247d436e874310164bea362c607166e0f14885827d040a004436e84fb0ef104ce2c884d10b26010c099815f0c0a169436291430aea01942588277042e0ef415986dc8d8b45548c4839111ad16962c890df0b4904ce2c980430c0e2cdc1e291a904fa081410380110d8a36241a6854b022a04cc7654d7791ee23d400d88e91f12253a4ddc7051675)) (q (ReplayFast.packedGroup 6 0x9c3e486af017202bc92681270cb2181c6d24127856e3064511812714e11abe19a910f078e3a5c60c86ae979339d458047c98b660cd488783c70f910ab6156883117910ab638d803d04322f6400c8b1f160239d47b984cf0f360ab25e4c03d04323a843b6876b0e861c6c92b839707160d5c5818019163e1efc6e9821f1602037c19a910f078e39343e4c80b0d5d00f638d803d182620c48af8bc9173a0e2c3e48e131ba6132c24984c9047a179c5e986d721e2075c5cc47c9982620c401e87bf0f912f2601e91e9099600f48f4849318261c6c36b8743104a12cc8af8831181e3a1c1cb840d17922a345418d29150147a638d8ef6981f304c418871b007a457c2f387f7104a005c36b8ef717a62e643df84b301b2374c11f8085023204fc0e185912346369c607869723d5457e2c3803c9a1b275c5418c81149d304e01e871b257a126c77b4bcd8c2a401a5e4cd3f144e22ee68689d88827297430a8a4c807b1c6c8af803d257a3bdc7b984cf03de08fc22341ef975a2f2201ed15f0e3600f442b8b1f104a20c42c480b1016a07bc5cc80650dae14bc20991e90f361e745e64413973a0e2c2f38331242622ec20941ef8e3600f42c4806103de438c3df84b10dad1abe4f28a0114ba304c52441ef9062209438d803d0b12164c8d1864d22be02dc05a80b1163e12cc8fd921303de06641fb920306660e2c3575213872e35dc81652038c9a07bc0cc832b0bce371a357ce97200e1aba8fdd15f010e133a5e6c23f179947be04482faa3db438c3cd90a0a2bf1c6c2c7803ca19310841a04c1180b227523e4c71b0dae1e743cd8857092612ac00986fb17a6019411f8b9d071648d43e4858d23d91f2608391ee804f438c3cd871b0df62dfc73e885715061f240138a2907164af411d8c110f7e1b5c8af90c9095647b45e9806503af041c0eb91ef81b204fa864c49f15460e2c463810d16be169c53a859b0c12432460d51ed8b0e179a013d0e30e3627dc58f8a530df6087c3ce833908420d8411f9257072e009a8f5c21f15060ce438d8b1f14a6124c36b89f70eda0d8421083411c9a03c426389da8f931fec4188b9d145220041cb89db150603c41ca8a5308420d5c3df87c90682087c36b86fb0926341a8f4c6f90fb62eb411f4783845612f43c186ec97ab19045ea51e59452197451351e3843e301a8f0c42115e9477e08590bca3af23242328e5aa3a317746ef51cb843601928e2c2031c3547061058328a35312e425e8acaa347306c54c8aa30c1629fa8d0c81d10360fec680503b8c12182c81d881aa33b1b243a9519586063c843a95193878e23fa8bbc5ef0a19099e5598aa904ce2aba8bac81b0a661b028b9c5510aba1afa56ac0a502fe2b528b7c0df07162e7419983310da6065c2db516b872a367a8a1cbd32023037c1cb85e12022052289dc2fb058e0b2c1de42cd889602241668e5f0fad112e6b7844aa267100c414881ca24f209c40e881b0c8a308a833c10520ce1bfa158c3311f7e037c1588064a24b0f7c63b51239c161b7410d82191eb214ac0325113848e160c03d44a9a0f212a2888cc8b144135ee3828a6c844f05ec3dd8541044d2bb65768a7a833b06740b88d7aa21b1d2c3a6885ca1f327b41bf89d09eeb1d3c7ba50f583a6114a113c2ed044e35ec22950f3893e1c0436f50f1802639fa576caed14fd43b6890919c8edf1dbc3ed50e38e2e1bda870ca5514ce3e144fc4abf94522afc19e4fb787ae47ec7db50c3840e08fa388c85d17d2212c38880f7113942a60aa83b0990705ec64150a785460a1a82bc2eb0e921eda775c10720ad16fe01b80330b7e25a2771c7491dc51c46432884501ee3baa387c70f0e2227ba852c1cf13a5049e09389d4957f28fc514841b14a50d961b28abe87970f2c42d50a18e32123235ac7f30d6942663b091d124b10ace23c847f20623144159818f082942561768a009c9b393451f4bef94d636dc5f75081a38629ea75bca7114f6297c75b8a76a0ff2a6c5328be3150541ee2ce8a7485b708dc16d4abb95722aec50c4127839e0d8c09350798a42146c34a507799f6208282cca15142e34f450d4ea584363a9282bc389069d210e2ef8842912b2254564502d97a604fa813c2170db13fd623d919508fd3ee63f48fb595863ee25eacbd5103d3e5655a8a01187e2972612ca11142e3094504449989321bda746cab51d1a29627abc3c908993c3e1b689c89e1728a49618a3e9d1b27845178a9f18822912742c7071d0939fe267848c9c4b2c04731821d00c612c26efc8270ff5362651b8a450e2627aa6c0c7a10e8135e65268a5f16c227526bbd23503d9353604284889a7320cc38d8b7b1a674c1c3fe4d1b97b2004264cc2a1050d318e3a18ea0985f29742108a32981f16ec5124bfb8ab2157437b4bef8b762a22244c48907892eb616682c90df12bf616782d30df125fe13d875f0e752416535877f14d123de26786f691eb01846bc48f38aae154c61a48f184ee0f0a474c5910b2600f23efc48d01322bf437c479185b21e9a362c4cf0c051abe84d85bb151900f601e803f0df51aa616987a68d4b0a644ed4691905201e2301c6fb0dee0b5c3d345f994f61dfc53c448d8df62dfc37b440d8b1601ec38c840d088e01ec38c848c881b164c03d87190b22133c2068b008bdf155c2a986f6891b164c2c892871b11) (ReplayFast.packedGroup 6 0x1fd410c88e50b1a126c6d38f8f185a116c8a3892d15e22b045f191c68563038445b88b907f22d6c3ba80df05621a143fb85438daa16da070c8b9104e1a741fc881310f6150c0708d0305460cbc78587f50dbd0386876820505462394070819506621fd424b86d681c3038403283310a6a1fd436b487b8c6e103234ec3f9072e37c41978331081a0364068887b0546019434e881d0a72207a34ec3f9072e0cc406c8df1081a034443d832f040a0a8c414869d128202141438769116e182441380b920f60fe41cb833101b237c420680d110f60cbc10282a310521a744a08085050e1da445b8609104e231c6d38900928305ac73b8445077d2396041808100fe003a463c397066203446f8840d0bb61634041807f200521ee1fc88e48d3b0e5c1fc8df1081a209c414832f0662034434e8da7104a036405c84c104322d6c46388b70956182436b871920fe46047e285a301ce2fbc2de887a92030fe41cb83310172209441386950b3a4202472d0351f91166632e859891730fe440e881f16462d6c3bb818b224208648e948879c36126c37d479394c2274c6228a20866f2d6c36883368cc32c5c3308ea28d3b2f4c6bb431b8812207211ad0790b3502b63f18303060a212c4db879310d101e6031821c807f1d84443402f9a02208a009c00f1bd23c7a007c0ad13160c6c0178e0318763e9c2108011001e004c472801b007e3cbc1b080791f1e263c113c781012f1c1c6694079863600bc7018c3b1f4e3cbc03c904b0022003c00988e500361c0438c898f19824c02017c235135e00bc4138bcf015a262c008800f0026239400d831b012e3cbc176836d1ef225141aa84191e4900be056898b046a26bc008800f0026239418d80971e5e00bc4a2919907223e7c4a2839106da006c176835508323c942268941078e207c14f860915b2252a017c0ad13163cbc1b68011001e004c472801b05da01e48258235135e22e4017842105fe3a7c34e8f9f0bc61fec38088e31b9619a4603805b01f2089c2dd48e38b0a103234ec0ad1316108403c900f209502b603c904b015a08d44d78011001e004c01f9045071e0e647d38f9f2602352c850898e815b0044009800f007e428403c904b046a26bc2ee80ac846b4c0403c904b046a39cc4c742358022004c007803f214101e6008800f002600fc85080790bae26bc0088013001e160c4a5807b1b96182c2ed8f9f2602239400d80ff13161a744a082351c7a380a34ec01300f2175c008800f0b06239400d89af260215bc03d8c4c8d0f182c34e40798026003c008858b1b9600fc18d85d10b06252c47286871202262c41a8de71dfe3e7c70180c51eda238c2b3859d1282182403c49018026003c00888e500360c6c2c1894b012e3af44a28b1523120d444808e0308320d5c7cf8f2f018a3df417687f5089a3c942ce83c71dde250275ecebd1ef9334e1158cd29efb004c00780110b16372c01f831b0ba21a1c2c1894b1bbe2f345e74ebd801e004400988e500363a7c3808719131e3cbc6a7c3611a4f08ac112c22518f1239698080130022003c4728ebd001e00440098583209600fc8f6898f097e349c7d38f7d1316353c115836104493af60088013001e00fc8f6919d1b0e349c0098011001e3af28cec0110026003c4a5803f23da01ec6e58f7d233a380c8db8bcf0c2a31ba8dbc71d104a1dac8db84b10a5e018c72851b78dbe1ff4195881c9efb1c747be8b1f1c0546ce305859a9efb3df48cec3130022004c8d94f7d906637647cf800f0022004c2c1904b1e5e349c7d3803f1efa47b44c74d27896a46dc6938fab906217747114d27a33a3e7c4c589af039e003c0088013236e160c825831b012e2c54701836f23d6198c8f4894106aa110c6938faaa3d726bc4c5919d1f3e073c18d8097162a380c1b78825179e47a61aa841920c946de00880130636025c58a91b38e3a3892056c5b900f6372c33480aca33b0e448ccc0130022003c4634c5786b2315a8cac0db03c60502801c687236d37a63f68de9232a262a6f4c0130022003c47280130022003c6f483691c06400c4a251958fda0dec7974d71905a35c28bbc1970ca9457e29785350d794576504859713a6103471e8a62a1e3030c2ce4d77872e232472d81b11aed3e3e7098f8b9f1e1bea785c535066a44842da864e9def1adc35f819103d1125602981970dba14d424a91b300c9354e47f88090b360a740bf852317d221440288877118223bc6a98f0b01920c6477b919d0fc93c2e00184a69aa7166c29184a10ea63bdc06480a501461f943918d529def166c2918eaf232a21122a3c0030146354c2f9854709ed3a5e51089cd145203fc3058e878b06288a726c697039e28d21e5c3cd0795369632e8a989b1b32044ea48f79e16294a24cc4990bde23da609c59111d208ec70d4c0fa33204b2605c9e514022a8c52e8a33151a29bc0e783630082302a5ecc4931ded2d1e0e78987968e328c40486970d3a0494229851f20121974332866717d225b47c589f480b3016454c47c987860ef40db8f7a8d5f288c5388d2500b629ca15bcd8d22b90ab64c38a80824f288c6928340807b289c2108a50804f1c6c01e801904323a8415690e30f7e1fec01385dd1601009e15690e30e3600f492b838b0032086475087bf17921fec3b587590eda45dc5818743072e0d5c89086db163e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac5e9813f032637cc20a4c219402079c2bc86c10d7a27bc2ec85df0cf227cc4f889f50c2a166c6678d3e8ee3079c838930d002615e435e855d1962334c3b88c21195d32c63b5930e880b1014658530f9046115c26f530d83ce10f466986450ee2206a838c2f720e13b1e67c84431d8e1ae260bc641182d42663b0838121323c2a7c5cf8b0ded37f620e8dfca6170d9c5745309880649ee4178822a24f039c9524eab9d56231c02991268ecf1d9c93d530787320032982c8010ffa175c41f53018bb60e5c38c810b01da109c8988fc5040e496c9188098a5f727d497ac77f1f093a5e5138e97143d4b2e57489f4a59300649644007a596102c5ad80070db942968528a4aa5e31b5c977c4ab00c917be96285ef1f014b864139127256a102c5ad52df8e322bc296ccc8114b14b4e2598c9f15120e5c92b882901c2427470986fb05ae3f1c301808708862d7c7c742cd859a4b3e15482faa59b112c16682faa597207440f8b5b0da24482017c21b005d4b0e06c92b6a57720ac6808e51104615ec61152b787120cc2785cf0b1041448e45c87611d562c8c003819722454ad640e881f0eee3402958c0d300fd4aae3bb9270a547398c7c78e250992439a950c0af06613e163898f84a53f1c4c61f529b872e4a662f18dc6a52b039c02d52939d3629c2946c65d0d354a262498f8ea50b472c1974dff8eb237fa93ec47b09020b2c17e527b8ec22c8c40d819700ca0abc24a8dae8ecf1d9c40d927595ee49ce29a803ea4cf1b5c36c92c512c649767c085570e75494614186d724623e047e040cd825604b405080cc8357111c37d8e1b21ce06aa927c019002a4a1c37886d88f331e5c3cc8012a49b209c9474d338e3234cc592524b904e206a923c1b1035e0d52920c9e1145e48fe75a8a88854f021c1535237941e3f8c5055233a3462032918c73b0aae1cfa6bac79f1ae948ae2c6858b0a5b1cec3a0852d0a1513662c784d89f0710fc7c152218bc20e5c06e8144a4372d7c90cc0870112110a330c2ed0e2632dc3a18660a42f10346d35213942232045034f359e6a2842901c3c3077a06dc22251fb952a29ac74d8aa6a3db293c5258be314a947ae74d8a54a3d303fc54a51d796b2274a8dbca4b16b2294a8ceca0f15b227628ccca6322fb2d6454a514994be29cc53a8f2714e140f653a865d14e53cd65ac8a089ad32a44553865d1ad13a461df8f350316019206ac0d500fd300e17f8c029cf3199c73c4cad80c223d465683be9b3329d4539908118552dde1c59257112a3f145ce85c702292c5e7f18a76912b0e2c7e2808503764522082c7130e3204143fc85db0baa276c020889514a60de45cd8c5f04162ee485548958bb6276c38c8465145242ac1b3825f0416327402b8a3e88cb176c3fc85d500aa1c642e38fc4844b48d40f541058e322f4c3898e91044a0e545bb81051452475c232821f06a233f41978331043216348b844658e320e548a5917d2262119410c84d98b1a01fa232cbb91b3242d2082ca9b0e2637ec1898bd3136225c4115878318f21f8c26c82e305d204144ed804106ce097c7918895042504161ca8b3d0b0601ec8d18a7515de2ddc1ca8da1028a07840ed846501ce04140b58343159e28fa26cca9b04561bb41ca8b3d1546160c03d91a314ea40f4105825d09b2166a112ce910e322a6c3898a5305da2c5c51490ab06c2089258bca530e322f4c6bb838b13b62c5c1058583177100762b3859b0cae030c05e801ca2570a0c1e150ed906e492a83dc4592099412e8958ab6a08b1b6436b821b095e019281ac77f13bd400e82a8739199613f40094ffd93b2016c4eb4fc981121e7c7fe4e7b8a5a39b473d4fa794e629fc8408c2b14e93e7e21c83bc8f431e7c3d080129da33b441688f7d8872004a7b7ca990cd22a32797d25b01313c7e37c84470f4d3bbe2c98ebd8b2201fa74fca270c1628a2041c829169502063bf8ab280ff01fc0418081002539ee39986f69c0740c421c847c9bd30e642ed88029b97178c5884d6594fa185454b479d8f3a1e6c0094d558bd21aea669c82f167e11ea660ca4114aa28ac57589dc989b203455b45a9952a2a244f08a9f156a196c2d44c3b85420bf2213c3891cb50af618387b50f6e159415e84271cf62b225f7c203047d2f3e7f18a4c974727b438a8a4a935f183c40487230be1263e3a18fe29317016c528494b806600d44a1895492832884511807b144e0274514883514563a6c51289411bce3bfc51989cd140625160628566813b15bc04e4169945628bc3c0882702d224b45168a211f12250475f4169904e0ff450e8a2b145e1e0415b8a1f0e0227a40b48c3f128a280a4a0c5d7104e1ffc3fd870114561c7451789e90f0225045018395143e30fc4a2c743224d250641383fd143a3dbc3fd43fda3422d6c32383fd103d138e3898c5f1aca138a496c76110361b5c480c535174523962eb8dde918f207c3238d548efb1df453d445b872a2cf2153c0890889038647180e1002a22e441383f908b6231c1538ded0ec2005c05883310fea134c36b48c7816e0382153c3f90786474c02f8063054e193c45b487b87160cc222dc58901c10ac6692805a81c3116c07088b70eee1d841fc82b111721a7405791d30032015410c87f51601116e34e83f901c222dc3b082b1081a1d0c45c88251052209c19886850716) (q (ReplayFast.packedGroup 6 0x1d0c3b18cf31d8d06462eb81911062209c2c58583185a14c418b89d113c227744f289c90f020bb43db87430e8a41344ef43178b16160c2988c2d20762ad452e8a1b14de280418b820f17350c5e2c58ef70b0614c481d8a9914fe29bc50d80c5185a29745008041039616743098aab156a1e044e2893f17d221844768bb1062e1b0c3aa8be6976327144c28a5d0832108c2128dcd0b06162c2c7858d09b2011c2e8811117624552826c58b0b1e163482684d8a07730b42c584d90b06163c2c6903b14f6293453b89f10f0230fc3a18745209a29e281dc58b0b0613640f8903b018a421c52884130b39421e2c5858309b207c481d8c2d0b1e16345f086151c622a544fa8781187e1d0c3a28a93209b0a0c7e0873b2462265c28587a905b232b42e8503b985a26444a8890b1426281c50b8a0f141628244f3861505da0074787c7511db114c62988ef79dee274478789ca9def3bdc1b9836f13d93bde503837913cd2ec60098357068e14c48d7827d176116965d083c483d3272c7b689ce8323175c3fd858d1dee1744088908703221c747eb85a503d106462eb87ff06ae160c2c581910d6e1aec2bc9205209a207c1df8531a1fa40ec86b911b0c2a276430a8a0f256628f20c8c5d70ff6160c2c5819103d21afc29880070ca9064630486470322062c0cb86bf077e15e486bd0c121f93bde023854d010e3bda843c5d1068e1ffa834ca4d20c32b644e8503b949a27448348a069f63279450d8e9795b229fa6acc4d9207248aa63dc15907892d9e4ec8afb94e6283c5138c7b13e92b6e98a8a78800f498c380871909b2160c0038e970eee2d6c3ba90610b164c4c56d84b30896451c3a18b3b210d2b6e2258e970eea1ddc5ad90610b02162c2c692630a1e1b443a187190ca213642c180070e022b6c41487f5102a4c4c6848afb1b6a451c26c908721ae35648d7855f0b9a2d9c5f84afba2ba451c5ff91b095b73a5c3bb8b5b0eea41843a184d90b06001c2c587190e02498c22587ff2452182457d838f136a3ec48d88adb24bd3ec632e919d20792bee2c1858b26262bec8ae903b1f6229ec56c8a169f633ec45ff4afb953e294c57d8be713ed48a674b877716b61dd4830874309b2160c003858b0e321c04931844b20524c4c7088fb124522ffc8ae5229953a48a458e50618896209c680881f031e418435d4e9789b2160c003858d1d2e209c925881d0c8a34041578dae800f015410c87f5000d3a5e2c1858b0b1a1c64931928d10361ffc30484d30dba082c74b838f1afa314c20392dd15b249e274bc7190e02112c9898e97153e276c5298a65173627da74bc44b22ba40ec74b8a4d15b2281a946c5830b161c643809263089620a43fa93131a12457481d8e972622293281dd32113a93a5e74b903aa2bb457452f503b88962a5453d8a1720762b6274bc1cf1f6215bc7c2928d13e934262c1858b26262a7c4ed8a5314ea2a745328a1113ee1b0c062836f19ae3a5c18b8419069e039c684431785da0dbc3f28b9b062e1132990c9e1013a2762931c44b0ec24c7438c858300f64c843b3882909b216342c7932322160e044b192310e76142c3d480610a56021416c816b1b22498a991c58d09b21d8401f8fc112b6134c67d8deca643160c98e91230fea4c7e02a84d8a63b160c424c7610dae49647e3910b01c22122989d31314ed1a1e2b781cf0d0d4c6e54a89e1263338f450b53178f76135459d51d78c1638f44f0865d23ad4c564ef8a931c7a2852989c9dd15222a6c71e8a129ab305646ac83bf03761742988ca5114a6182c6638a58a43b2974526921d14a50a7e22585dd053e1ffa987ca7514be29cc53b802b14e14c366d38be29abb35745064d83869e0d346c1801504814b2e3228b3ea5072a145f88a86a42727bc4f98be313f1425e50489ef149628844df8a66a007021c04287aa9e6f294420e8a3c821b27ec4f7909713e500ee086803a9e2f19749094e918b2a3e2a72cd2cb1521209654286691521112e412871d0ed6112c3fe881b103a065c15584671cb20192480c9011035112e3b5871d104a1f843fd881b0d564a0c76d42cd88960b3436c4ccf93ce3e145044c2585da1eb45048713184932961e58ac896d7082c5cd45a59fae01840c88ca4880b079c41b8480831b0d3c5b581af0449040e0c6810308090b0e40685f3078e052c1e04103831a27dc6d48371086a0d5c4f383771392396c4f9810313ea37cc073802c820706344f3837713920dc46d483571b6a27ac21a82c302060d3a161c18d1b520dc44f38db513d610d41ab8ccf20be0ef40b282c31e2e3a4413b85a49d23224c1a6823b050d333e0c689f706e236d44f583c707e628042c28cce88df1f6c23787d699a712bc29d4ccf9cd227c2658c4ad0db9122629c80531d210b0e6908591058510166da89ea831b279c1b883571b520ddc0c6882f140220dc7b689eb080a27240f38caf078e40c41f88cef1be60d34081848902d60d343f385851dde16441019037160112261e28207059e09042448b91200532be23b877105420ef23b8cf37069906364e481e713ce0634202847f08f60aac79b834d080b10d47b689ea831b27240f38771031a1014680418d9392079c3b8860913ce28040c6847b086a32a44f5418d940227240c68770984323fc4fa477183ce41c43b88c21002610f4083847b08fe) (ReplayFast.packedGroup 6 0x283c54889f51793289c62480e29753331c0b445cb813a294208bc68d107e371c1ab871916024a1c37d84b3189e1dec08b8a4b14b227b42b787131751045e38c8b01250e313c3bd8ac11092111c3c885cb152a46cc708849f022d172e38c8b01250e313c3bd868d179202742e54bc993de28841768421089a36d41e38d59146d2b0653d88a1949a228452f49c3944247945ac431782d2001c2c1858b190a0e645b283170e321a348d18d68862f001c5b586e107322d94380858b190a05a434685832346176c2c784d917a642f408485cd062e090c00983a90dc246c44e1865d1b4a298c67b8a9293872d645608a2087530a0c1d445cd8d1a36d47088a37198e28f20b4cb6b000e176c2c1858b0b1e13640c886e102d2379c1cc883516ca28445e98db512be42f451f8109062e0a0c009824307530824368923082d330840b481910b060ea42258a9f25f227f4413876713850ea60b485830b1617341d48bc9142d173650885cd14a530860b48b6b145e0ea45144b6b800e2f4c5b5416983221b8400387ad18422f4c5b58a2902d2160c511858b144e28cc30a8cf399fe287a610cc210672160c3d6819125f2001c2ed8cf3104e1ffc3b3835707fa314c5c98cad1a131eb46038f6d045627aa679c3390dc2284452990ab0c4530866108190995b1b8450389e71dc2349a610c7ad25f21b846108a0713ce3b8458c8d269843162c26c858d0b061eb417f8f6d132e27b451a822b06b62c7419d8a570832364469081891fd5265e17f83390dc2312421082e506760f7c8de822b184106464cb8191195a2394413844b07fa1c6468f4cad9e0223920c8c00717a62dac4cb81910b06162c2c7858d09b232b45078a131436282c30a880d1b9a4302656c5830b1632b44f689f113ea3ddc5004cad800e2f4c5b585830b1e163426c8d09195a33cc50f8a3314560db48928419056e1c646ac8b01239a08140c483c499e7001c6848cad0b06162c67985831eda001c5e98b6b0b16163c2c684d91c4629345288a5d146a464c6ac4e2386b6001c5e98b6b0b06163c2c684d905da3de487e8b671b9b0f1c6acc71916024a1c10287c9189d34262c1858b1b9633ce53b8a55155638c45f04cad8b06162c5e4ca9514b229ec5d8cf7715692dae2ed85830b1e0e448ef49978322160c2c58a111536294c4cb85cda34617324cbc00713ee265c1c88a291422294c1b685830b1e163426c844b153e0bb438c931d16024a1c1028c4f088e2d9c3c88db5078e0ef451f4b678842113256dc2a72455265e00387558bb6371a0c8c0071bce0e6441a8b650e322a6a003c5830b1e163426c8113000e06444ed8a75142203143aa8a9b13ee0dcc38c8b01250e081437d85c50ff62004414846b08be2a8c1de8957147d1d5608981910b0629d450889db018a001c2c58db5147e1d548d1859c8eab2064931843512bd06462c585830322001c0898755207a2b6c89747558b16160c0c88755000e044c4cb89d915b22b6e30491a31052207c40d8775167d265e2c585830322475c3aaca17141e282c04e8a08800f064408985830b16001c5038a171396283c5088a0b0d0e2822003c58b0b06044c0c8800723463e9c7d88be120c1001e93185830322001c8ae858b0eaa29344e88e3d14a11d563aa8a9513c238f453d47558eaa17e4450cf8513e11d563aa80c5139240d47c247558b3a2b6c30592fa8b973e144fa40078322044c2c1858b0b1a294c4ed8a65153e169455189f70e26001c5b58b00800f498c0898a6503222a7c4fb8713000e1c643fc8d088b4b306c5f041918226160c2c5844b234606442d285cb14a617365f08aa28b97112c8d185cb149a275481e8c808b97112c2d291a30b962b644f245cb889616948d18be120d116968d189cb141e3c5c50841918226162c2c1844b23461c740c88a0b200e286a0c8c1130b16160c22591a303223a5c4f241918b16160c08984b51066163438e8bc9032217142c792870df6112c8d184d91b6a401c52f8a77147246f44f8870d17e229e43ac9250832320cc711411383222d4c38e819112a6175c0c888350b4a1ffc5a981d50e32044a2d2c08703be19fc7eb41138b16160c2c7858d022616942e88997008e153488e86bf0d6e11a40f28fa10c12134c32a83bf0a721b74962919e8b4b162c2c1858f09b2196433e8013062e3d546ac8d9704162d9c87e911b0c2a1b442f884e9258914c6675846922ee417218bc27d086e0f1480683bc8323175c2c1858b0b1e163426c81910b9a19fc33e8317161e239440087550a610c5e38e81910cfa19fc2eb85a5000e0c5a2d2c1910cfa19fc2e590a0862f004c2e686590b06162c2c7858d09b214c42d283170eab0e6c8f391888b4b162c2c784d91ab238ac6c8900d1a410c5e298827d062e08243aa90d31a550c5e298820b250e0d448758b67062e0f1c1e1814b0be6104c30a83df14150c5e875880d11fe41642098c5914ed06462eb85830b16163c2c684d903220c5c1cd87ff1062209c29888a10ba2265c023854d010e02242ad82a704862bfc5d882090b4a480a5d8c9630eaa0efc7d0816b1e0a1ae23aac8f50ea9228608988a1037641d41df8d91195a258c3aac2331b5d0c5e0c885d70e320e6c400419183221c640c884d90476175c2c58b0f11ca30cc22386f90b9e34443ef906305b21e440d890fd24ce))) (q (q (ReplayFast.packedGroup 6 0x3c3a189f71832161452f4733a22228ba381c761156e28cc3f68369140112662c28761001e1d0c24c8f0d143512663b087590d1243f400787610d121d0c90f40119f7200420c3cac31555003e2c2800e80232a9c38187e8801f003c3b087590d121d943b18743030e004455a8ab3148a47fc177c9fd06f60dfc52c8deb13c100462c5800f0022091c3b0868d0d12382c0b7874305de2adc49d89c1148e29f45548a8b0f0235ec4ff849907ae1ed426290070c4e3b02300c2e30f6d12665458781130212fc5f1873304521bb2177c0111f71061e2c5800f00221d6424c82ef030e2a2c5628a8485df29f45628a76830f1d0c3ac87611c1605bc344800f0022061c01a84990d1a1fb455b893b1382291c5548781200a18043998be31eea0f5c42d88ab11aa0bbc262857085df1ed43dc870705dd1cce4e0893b0ce619c44328fb68c0308a44ff4187801e00443ac818709332acc55387030fd5061e0c38011001e2aa465389f8830f003c34484990e861d84344800f0e6618043b28763200a2b141268a5b14320e1c6f581868e672b1455b460189322b1402b8a3089332b1452344479472454c6d140119dde111c28387330932162c00882390c01126622387330a0e16147778019001e1d9489486891c161d8c3b0875903b219ec2c58e9504062c04380857f0d7a1ae441d85e91bd6441a223ceef002a1d64007876522521a242c5844709321d044c9899f0c02021c33c86071942445437c460180323a5224cceef0f3e46d4008444784fe3602007c5931d7a12643448e0b02b6161403d87190c0a003c3cf8c1d088d12663b291290b0a162c03d87190c02181c39984988c0319ec33c8601001f003c563d0391b011a264718b3d0d1219ec33c8e0b02be004c5d787631cee40c41e38f83158e1d843ac8c09156a286c5198a5d157242545b34baf9922436a344cbaf167a382c3a1880b02be0f1c8958ccd037e437c2c58688999b0f1c1df4c919b2238ac57f4c098e861cdc68c83c2975f2b1c3b08e0b0ec62adc50d815f1dde44ac8188baf14b92cf65638e0b02be1d8c3b087430b0a10347778d9122560f1c81881970326063c303858b0a0e479c604880b151a426c2de80e7073a2cf2604ce0b02be3bbc89581970c0e141c3b087590b0a10343b19031107615fc7d94b3d9016302c2f28142958f382c0af87631f7a44ac77748f987261302401c3c72381096612c89fc8d3b19742f9411785963d8200dc117154e29ac00d807b152a1a742ed85e319222a2234ecfeb0d3a28bc1c88b3d022e006c03d8a9514d649345538fd709111a767f58117154e0ce4401882921d223e450b869d1999200e08b8aa7158e200c1ab8397073227f46048a58958f1c047f5801b022e2a9c5c18767158d3fae08b801b00f62a5453d8ab50c2a046c4de897d126e354a7ebc10b07222f4c8a58d7721793eb65e98f689aa7354c2ce4e07906a379a47cc2ff1c4227f200dc01b11f2045c55385e114d60e6440087b1153e47d454a802b176132460158a9e96171c0464b48f994d6045c55388f9156a161454a801b190a122674d8a888037122450b801b022e296451789fd154e08ac7d648f997a616242448a17003628bc2f08b0b017216dc6488609073229641ef881111f223f2585c489142e006c5e985890bc22c2c2db8c910c120e647034b0b81b6006c08b8aa709124be451789fd142e46c470586dd04162c2a648c58319213eb67f98f9c9c0f2f8452c4489803604665e99221072e178465981af0b12160c08c401b8b12122450b8fa70b0e086400d448989122ec62c18a8889130c4c7d685890bc20e444008701022e3f5c7088435069a087c48c8bb11c1612247034fd794d6045c55384bf062616242f0839110021c0452c8fd7249a2ad459d8acd155a1d0c5d88e109faf2a9c5358a9f0b0a00ac54a4fb18b0e01fa7d6c5e10722200408b8583151247d454a866915e13e9e06e91169f430e6478bc5e110012ec61c881170b0e2ec2604c22b1812285a5d8c07f050648c439d87a923ce3d2a08bcbb1142e4a6c5d88f17153e3e9c7d687f3022e3e8441f41179f4e285c78b81171512238c8058a95252a4b4a7d6cbb1142e0e5c6e34fa7942e0e5c7d64bb197620e647d38fad8bc2371a7d3cbb11f433c5c414883514f62a7c55a8f558e3201f25d8c11714b21c647aa8a7b081a2a547d085e31bbe2ec27d0ca9514f61c641898a9f0c16166c24f85951cc53d5652c8313022e17846e38391145e0bfc6e3835723c61c640d54f179e2e0e446214f17822e3902780c55515fd3bee38c8dbb1c832c9438c85e116921d569518e410355163e1cc8dc686430f7c19041918032132c7c741179d8e176c370858f0b16160c2c684d90eaa0e5c1cc8b25022e0642763c39102162e9c26c47df837e1f7a74bc58500f5388e06e8e988ad312ec2b44dcd8f3a1bf26b4d24925f9356607889429a4f120423c81b11df5347e6da8cff948628fc5228a3513d64bd451b4c21950e277c76e8a2c9753132c37b4777a052340c3bb8fac958f112c5634b93904e0ff22e5ca0705fe2e4a118c007190a1eb40b48b6b0bb6160c2c5858f0b1a136408b909704621eb426c858d0b1e162c2c180070bb62dac0b48c85022e172c5d4860b18412ea62c58169000e321426c858d0b1e160c2ed8b6b0f5a045c2e58ba91843) (ReplayFast.packedGroup 6 0x1d843a18c2d01162aac93f8f94831f283c7b68a3c8117022c3ac87631c16003c0c982b3031e07a406987431ad1063e2ee86430b0e160c2c4807f030a063c35c857f0a96154457f418f8506063c0c48159077a1a2c7158f00831f3644648855523cd06160c7818522550ace0f487590ec2022c0c9800f01a61d0c41f8de10b060acc61685a9158a3b345258bff14a507a63ac87631c16022c0c980d30eca17b40f485831b6a4a0491d419381161d8406987651c161d8c3ac874303262ad45558a0124fe43f43838f9503d30e3c21a91f7206206143b884768327003c0698743246e022c06987651c161d8c3ac8743185a064c53d8a77223627c452f8781187e2ffc5268a75071e20d40f2903124f9064e3ac8c2d01161d8400787430932064c7f181e885cb006c4f041e9952a27d454889d90f02178c61f81d514a1064e3a187590ec2382c007808b185a12640698763018a3f8c54a89f51522298c0c983730f0216e45f18957187e19642ca8a51175e10d476b91f683272dac540413f93a6276c2c98e82811704fc1728761001e034c70587630eb21d0c0c981e9184a48dc0458b171521022e0f48c25106a20243048c1d15ca175c2f182ef1666022c4a04193827e1d84069819303d3286c5558a33179e28020c9c759185a04fc00780d30e86064c5088a9b14522f3c4fb41939a522a545488cbb14c504fe1728761001e034c3b18759083226ac0c9813f191640c46908bae827f064c09f89ab08320b94069800f1c161d843ac883503ca07a43b287630eb240c4690847d1cc60bf47a782c722161d020c9c13f1356106417280d3001e1d9470587630ec21d643a18193206214c48d58185077d14c617e82c707790ace59e8a8c8327106464e81931916079493e91ab0ff20bf4044857f11aa1b020c9cc9d078e45dc0c7819308fe1fe415991a3101a3c1a159c5310d82153c35d4193985a0b7417e8089010a15fc0c986c11d96175c3454193a4763b64708413f8eb230b45e989ab08320b94069800f0eca382c3b187610e86006c0f08399027e1e8c64e82b308f60b740c98f691db248ea64ec8351917468c6da85cd147d1e8e1cc903108ee49f417e82c70fe60f043d18da0827f0b941cc8e0b03c22f4c4d584190ec2003c06987650ec61d6470f8b650c9a468c6459031027e11dc69682fd058e46b2645d153200e43f20f4d153229e314c8d281e9140a251451e49ab8eb21d8c70582e5184a003c0b787610e8626aa612c8350c86177460ec1e51bf126ae61689ab156a47c455549ab983a27dc4d589ee983b30b460e8a951a522a7a60ecc1d151e25c449589b1153628a453284310866202430c8c2510b61e0c5644c2585d23b6260ec9ab1a52298a4d5c8090c1e2a4473989978b062a02172c7610e861d6400780d3185a265c17290e9210a1e0461289ed143e292c115858322c2293a172c2e51356295450389ed143e2f3e17f8e2093572f3c5538a1713fa26ac5174bcf979e27a47768a2a979f2c645668cad1425265e6168c1d179e0b946458997140627a46249124932f322c58c88090b22265c6564c8b94a2104c4044bcf985e421401e8bcf184b1e042108be713d1307655a801b142e27845178a590cea29ea604cf2b15092ebe71284971cc52dde5518a5d039e27925b6cbff1e8516a62d48a5892af283c4ab8a3c967b2ad45558a01154629bc74289e4958b2b3461289e691d3462c8c285bd17c603c44e9413f833241cc09f473796da27444f68367143d1cce10c82df15be434c121454384320822223ca7f257e28e2069ce0b0ec6111c7de84c70a860e2c898833101a62dda2a1c733088e1d8c2638fbd001e382c3b087590e861cdc26c88e90a860bbc562878115ca1c1c5f38f95179e2942572ca0113e23f8c4fa4ac5955629dc71888088a87037c32185dd0a86443a474c4470ec63ef4399873709b2131c00787610e8623a4561c5891f6123a624c8c0a8e6f0a0c10c8d2121a6480a399c4470ec6131c7de8761001e1d9470587590e8645ac1ca8c9d246a0154198811701a61e8c41a807f07860efc39b87351da2015424d84d90d06157c2b08da72346126453f8aa3151a27945728698888f382c223916b0e65235630488091e0d1cce2238e0b0ec21d64399838b22de44c42ee883f0ff91cce3a18733228630b41e98e8d0f0233548d343d387a62a9a455c2ed1bf91cce06f87430c8617742db90bf0daa3464819459393b619744ec44478ec2003c3b28e0b0ec61d643a1844722621ff42c98c511bd620d419880d316ee12647834593888e4c142c98a8d15562a6474d8a6e8b27111c3fe883f1002178c982859316ee034c68c83308e072a544fa89d914a21a267e78a628b2730b497988090c2a164c718444786ae0e541c590bf101216442238615152a27d43838592888f46f42234593952a27d47768a508b2338c453b41178902045c23d4499a3462022177d2411529003e00782ef09321614021449985de126438c8591072a495c474459185de161438c858b0ec21d64007883f1df64c0a177c4990d12382c3b187030b160bbc2c9859100fe086411d90b522423eec10483890e6e1cd46c28e9524320d520c3cab5030e2ada177c00f0932162c3ac87650ec647543f687e91f6a0bba381c703001e1d0c3998aa118323be2399c7590fda1ccc1b489fd1916)) (q (ReplayFast.packedGroup 6 0x28d459e844b1802002c10a8cff0e321d842c29266980328d400585e1042a28145d78c0114912ebe18f8be0842b085408c8bae9803209c5924baf842a28742c28a3d0b062eba196c5dd065a086c36a8f630b6d2f6657686d894871c647e7820b18b5107e20f81c508a5183618f8bd88b5b2d3c61b8a3a89530adc77844718bba371a10ac00b03da273c10a80270952177451b8a45147e15bc24f89eb1b123a8a0f6c38b0bc2378406e8fa71bea2f4c0a282af202232cc083806508e207b441390d8842b0e2c00585ad0bc2378406e82150b6d06ee1c5834d162a06ec72b45cd871608ec2e645ad8c1a002a10acac30b5a2b14198833319fa205c10a8fa48c1b0e2c2c18ac3158a17361a68b150b8306ec08a44a98e322e7218fc9eb00161c642e68a39063e12a42f68a350b82273c2ee8b11148a138c51b45c1863e12a4005871919b112a618f8a1d0952209c41a8a49146a17045028f7913d517062e68a390b0628ec50e85cd1472046488f805b0b8112a600585cd14720c7c2ee8b24863f0c7c52285cd147228fc2258c0114910c7e2e68a39147e12a418f860d0b81184698e81aa8953173451c86110b810c7e18f8a350b9a28e460e8a49105237644e78a3f177628f432e86091b72290c4f587ad1226266451b8d890ade010475184e5090a2ecc3a484a8983b173451c8a3f1803183c2e0c585147915a650e911f147628fc33189cf122626644ac8a0518a60d7444e85c11c2a15a218fca37147e173451c856f18020c7c2f0893900161eb46c48c5d0ade27ac65b87430f0e1dec489899912b22b2442d87191b8e313c36c828b072e0fae101821c863f28fc4e7856f0f5a244c4cc89eb1b1232dc1bc804105da073c0968fcf12ce402418f880707d530063d68a3f0f0a362462e45cd8b9a182c4718a3c9273199c49c4b778e323f1a2e6ca3f16ee20d40058c690b992dde51b800b147e17340138a45146a27ac38c929b139e138e1bc804109c6392c7e745cd80161c642e646e58bc620d46e045cd947e17340b48a3a8b9b17342f186e5146a20d45978a05139e031450e80f1140a0d7451b894713d51b962e685e3139e1b94524871188962914502836f0b7228dc00589eb1b12010417681ab043e09822e6c5b9140a002c489899912b2377c52486290c4e173451a8b7719b2287415b8c5318020d64190821f03e6386c77a84831b7e1c425bbcddf146a2924372d2e7139d17360058131906a2c92005c131001628d451b8c1d00f628f451c8a410dca18543058a49147e1734413838b19151b963728a450262002c51a8a37183a01ec51e8a4116ee28fc0158a3b18c2255e2ed895698c303fc4e74b77826228dc60e807b147a28e45208c6107162ddc1e388ff1492209c645c7ff1d36175c51d4b77826231841c586e5148a002c51a8a37183a01ec51e8a41184e082c10c89eb1f8a3f3c4e7810b16ed3186098800b146a307450285cd167b2f8452446e58262307403d8a3d1472112c38e8a490c2a1b9451f883119b24af494b46e5983a01ec51e8a390dca197459e46e5983a28e403d8a3d0896292430a800b218104c60058c1d147201ec51e8131147e182c63086e5148a112c95646e582621b9451f4c61826228fc51b8c1d147201ec51e865d013a2cf45224131946e307403d8a3d148204c45bbce9b147504c650e800b146a04c44f583610bc629044298a4518c22ddc5024c61801628d409889eb0bc6214c52282ed143a0d84520822b146e1c3460e8a39122626644ac8c8d104e29243c08c071e1e1bb4185830919463dd45f484b9108904c65208a1d001628d451b89cf06c643dc2eb8853148a1c144f5804118c1002e51b8a411916291438e84b5143a002c5a98e1f1476447c098400b9916291460e807b147a28e42258a490c2a28fc00589cf17f22e6a648c20b1805322e5208a37191628ec25f8c1d00f634fc51e4c8b946e322c51f8eff02d1322e60e8a3900f6027451e4c2584163f3a60ec585147a28dc5208e9b0b0628ea609c5e12035300650e8a35056e3e72498c5c112621bba5ecc0ff146d2f3e6008cf91b052ebe51d911f00b52e6e56c8a0480170e64520868d0fce2e6c38e901b16ca28dc2f08a3b00164c325cdca450dcb1b9451c807b147a182c32e912c8dcb29042c1868d25010cfe3f186e5067d173603d8a41147228f42258b9b147e182c2e64b9b93d6281451c844b148a209c9478767139e290c51b870705da1e0498b8bf496ef314c6844b6783ce0e3423f4b3d8c16009c38e90bb193e2c7c72689ce917b129c45e8572962f4094576c21915852b96705904495ab13542cd4ac584762b0a4d5caa30ade2ad24abcec71fad25065618bae91d316e447448d586b22d9a3fcc02115a91e8e33185c08efb0db4892477180322f620b5c58b1825035e0b08d4c80ff035c03f415d82ba01fa0abc15700fd05860b0807e821f043c03f40cf819e01fa068c0d100fd059e0b3807e816f02dc03f40b1816201fa05ac0b500fd005e00b816a802b00540b54115802a045232dca770efa2bb22d4cab5140229745cd8a6e8b2727d430a89f08b13104c528457f9c1648c20c3c1872461154610c84d88a9f182c8ed418781161d643b081868a63196c2b78f270d36183c5bb44999536122653282fd9d362a0a159c48914d507a65488a631ce62a02045c1e90eb2) (ReplayFast.packedGroup 6 0x3b2481a800d15621e143c38687071628b41a289fb05da359c583841f1d5218644718a928d0f351c3bf8475153a2d4476490350d0e3b7a595c425038a4192343c77f001a2ac46a38acd0e861b64482820b1f9e27ea23ac77f13f640d4482871300821dfc6e48905228e1dec727400d9a8e238c006847523a224a43438d4d0cba1dfc5954687a28e351c23a800d1d921dfc3bd8f1706ae0e441cb8a2d1dbe0bfc6308c0688eb17e44718d4d1a8e11d430689290c1619745ac890488eb238c6a685f9001a3b243bf8475104e24a49308ff088eb40d44718d4d0bf21dfc6a387fd0d0e2a1c3348c21153a2a1c23a838b1e9911d61fe84749843182c6108ad907163b7a343cd470ff6003476488e31a9a175c4948687120900364718d4d0efe351c414800d01062cbc1cc8edf206a354c2fc8d5d150e2d4c6b4ce3d125135763348f4c9aa7351c4148b2f001a0e6447191d11cea369c1af4c9d886a20625eac5dd104e1ffc3208bd51dce0a7c2db8c9d2055353654a877f152508961728a95153e2a240c6cbe5145d045e0c68117087a08926a3c719228d34b62ee8efc88cb0e5c2f090111c45064638c8190849711942ea8d2d049629ec2b38d470e65092e2ea85db1a5a092c52f8d4d13a5346605c8d189a9b38f42b38a091a8f02e48c9887a88cb347c2ed85d7027e34b44fa8a9514c61c4c2b78ea3093e2dac68f84651fa134b65b585d50bae29d468f8465200d347e2ea85d7081a306a68cc3c710f5344e3ca873a822f100c08b832e9a130db417084231e4912460658001092133fe73186db0dae080c3df8c4e99fb340c2048d0304360cd4681821b0c962d6c2da86dc90271ddc67e8d030c6e204c10d8f0b0db933f63bb88b70ed6210266ac9e914423e1450f4cad80c61dd4573447188e2286465689e688e30e6c67e8cd5139633fc50589cb14063b742388a1099ff280c078859700b610345074cfd9412284c4e58a031a9633560038a0c995b281c5018e931fb1305638c84e29193284c4f38a170e0e32b2399ca9526320b922c9c583199a327c38085d71706209c1cb8e0700364a6c94e8bd300f6164c39990bf182a022c2c684d904320cbc86c8dae8e670e5c0858b5f01da48647974593a53601ec2eb8c9f0e022e0c413839700361ccc0858b5f088203b446493011f8a106400a820703860f0c1e3859315564a945584593901a164c2c482ed08a11cce03d857f182a43aa2bfc4d904320a0c3998d970afe1ea260ad1470d02164c2c4859105da335430a8c1499f32fc453c4cd5a0462a4a340ccd5143e27a45158a2d226a1a0266accd5210a1084724834499ab451c404874514ae2a9493289fa95b713641418adb15bd33363468168995b281c5098a03163232b265dd1630015329e16c91369943280c5048d5d13cd327609b9174992318545ae4767a2461d9a645ca7714f2297c3828eb696672ccc4e58367140531a672181aa98c3087c627401d8c2a007262ed2c91f15316e4ec80c514e530761158cec980309941e14baf97a631ca5cdc5d703a9292630a8d52828b034489c8144816302d40588144948b186c6a34a3f9ec6210a51ec67d0cfe004a51dc79d01321bf251cc7d91ade1eaa4e7cdb50015248641b879d1242273a51ac38f1701287641b867d0cfe273e3ce801305ee1f624acc3091e411c4621d843d002516b606e85e11bc240444188e988ad320dc628847b08f2079418fc2f900c908b61f68fcd070e10d45c0834d01660f041678207214e2c6a059c0b3036a0052059c0b3036a005a10acb95069905ae3a18822801708b450e8569148a002c51b831f1d8e273c0b589eb0e322d4c2718a3482d7002c38c8a3f045a287410a816b147908562b48a45146e085404e8a38863f28dc2b48a45063e28ec60e8959045a28ec50e928f139e16b4524800b0e32254c970871092b3209c524821514720c7c00589138e32401a388c711146916b610a8a39045a28740058719165e4af4974422d80161c642d6822d12262d2a116c215147208b44e7831f1735244e1168913223e28ec2d68835165a28fa489c5ad16a628fc2b48a45001608b451b856f042a273c19c89eb03223624020891325922fdc7c74913842a2c04105822d139e28e46018a048b5b08b44e78a37146a15a4522800b09c627aa116c569148a0c7c1168a05193e0e5c51d8801146e178c60e422d8b5a2924983822d0b5a292430683130ad24c7468f460d8bc6377a116c215147228ec2d68a4906720c7c005891312b2390447188271b4e08b451f45ad842a28e45d78e1f1a2515a62b485ad19c6002a2d6c00b042a16b42f185db1a7215a62258a49063e15a400545ad939e16b451a82151472002c38d8b1f140a031418f85a3093e12d436d8c91143916b62258a49063e002c2248569804e430210ac569146a0854502860d089616b259ec5dd162118362b48a3500161c643068a3f23a22cf2306ca45180215a451a860d139d2ebe5d78a34967b085450285ad863e2cf22b4cc01139e002c2b48829177628f438c8b51165e39d451f8a1d17ca28ea2b4cc5b148a002c38c8b51147e0c7c51b85690ade0e3c2d64b518bba2d422b4cc5b149228dc5228c01042a160c2b44c5b80161c646008215140a20cc25a8de51cea28740d58357223e087c4a14c1d99ba28fa600c00b0bc2163c10a8a05063e)))) (q (q (q (ReplayFast.packedGroup 6 0x16c545407382460f543d68e15101a0934292806f0c36008c430889906021f9401c8072824701c42cb83d5101a09342928e1500de0c4c0fc8123004607d41ba8db51a861a3431541f583f2048c1ea880d1c2a34f40fa41f9874a0c4c04d87ad219d01c6037809b03f224ec3d68a7d1f6e226c4428c4b17be0f54126830100720b04038832683f32f7c3d68e1507aa34f44068123007207d616081771eca07e40fa8e1711490b06011824d07aa0b04406412387aa203412685251c2a34f40378301177e0c9c1bb802103022144430888b10ee22a42488071817e1f94038842d085e048c8544071a1f62dc4038812297bf0f5404d87ad101a09342928e151a7a01bc18085eb11fe186c6b2891f10a2218443b88a900722f7c5df832706ee12425efc3d5101a186c12682c18a4a01bc1808bc083f30f5418083af1eca0b040fc4bc18d4a1f92565c5831ac91f7e4c0893b15951a9614d905300e516265fd87de8137026c7b6435d8626432a04dc0f51f56026a099ca51096a289a038c07102a9026e1ea83a506ba01ec0998589178232ac3528a9f1a7a093454e874311f64b1c04d46a5906612d46218a2907321a925e0c58902660d7453a83d5049a1d0c03d83a511f61c6436c820b177e0d5c6218833258e43922c4c133106a0d7403d8d69188504ce1ae8133100a0c4c1d2921d149a01ec37083d506020e94740858914b2093469e874314ae2f0447d4589906237946e5835717be27421aec133100a0d742c48ca886bb33841ae8d671ad30d5c1c78b0d04161c6436d8b0100324a226b3c35d106a310a68ec3990bc61ffa1aec13300de0f54180835d14e62a445288ce11a3a276464d89f49a3b20d44938a73251e387c513871d232e2a52670c805234632a21aec13306020c4c1d28f3b149a29dc88d871d096a288c7998a751c3e27541ae8b1d161a29e41b7c20b1bfd04ce566836f0f5a0c0420e8e2d17c214940378b7102ee04cc59488a790c223b43a990fb0e4a370a099c36f08920c4c1ab836d026627c477b85e119c104ce655836d08920c4c77b813313ed0dbe5f0841d16e205dc566852521f60c04716806f07aa229c01080a310c221745f48899115221d44428d1d177e0dbc0658c9102aa01c409187e49a3b07d4108841d06260e9468e8e10914f0c8c193836d004607d4794406f80de2674049809107aa1074228406f914e269403789c11eda20cc6b3871d096a39d4609899513523dc44c44d6781ea20cc2f689951bb20d744c4406f9ace09343a1806e9acf0dd44c6406f80de2c32453cca90c3e18544d889ad114e27046b380c51312178c4298f6c9acf165c03d83d506020c8c1ab8d67253226226b3c3731319229e4c68615049a1f9c034806700920f541808375023e0c8c87d8b71017e05543f2888b114e048a290c5230a4220425f6c0ed17da396a6b0c389015d35766658012848f1c5c123465f9fba13622a7c65f0a9d354e428885d1116212c2438cb89a9b042c6a3cd1109b106ce44981b3069d346600c892899bb27945198a8d01e2016c2068a98994b29ec6618a788e671ccc54f4c619ac229c25c3c9ed143e38cc52a48678e0e1e2c771886695f349643b089630dae497439f48f98b362d8c7cd8b091d5e2be45c348498e3221222bfcde71066176c1cc8dc711f201842bf4ae7a2822b9a610c8ff1a32159a604c0b910f52cc60e7837902552ac61ca883e9487371c0138ce3073524162c38ac3050624a491889048ecf209c5e887669373077c7014973836e00524afc8351b6924a639d873f0aae142a482c8f50f1d227e2e58a5485ab0ef43e4920305aa1be23c7c3bd088210fc009478d92be2a6a3bfcc09238d07ae4148395080611e424081b11e7a07aa343c71317ee1bda2e6c3911e2d163e1cc8b6480ef295c5348a9d01fe277a006c00d05ca238c6a68077145e48fc0068345156a351c472892911c635342c785f90c161974172801b25b2020c98d458f801a0d1455a88e31a9a351c47289290cba01dc5178aad0f1a1e3c172801b137a24dc4be8e75169e20a41ab839b1d920384482800b1cce0c1c4b98f23194901de00680771a8e00341a28ab51662238c6a682e50bf2163c95e88271252182c32e92d88b1f3b7c0068345156a238c6a685f905ca35a441383fd1c210d161a285f91a8e10345e68d4c88eb1734561441f998a002a1a2c00d00ef451c4718d4d0ef6384c25985831a7e2a22006cd47001a01dc1a285f91e2e17843fd83990b1e20fa1a2c77f1a8e11d4543841f10021dfc0068ab108ea2a1c03b841f0d0e27ec1cc83911d920d143be46879a8e3cc476f458f80ee351c70f8ec90efe451c3bd929b189e336476f821f145a0d147ce44758efe27ec03b800d1562451c6a38c9f0bb63b1c76f8a2d1ef2163c764441f8b2e01dc3bf800d0bc62414494908919b901de3bf89fb1a8e451c3bf8475153a1a1c97b8ec9206a26e44bc87850f0e1b841bc841f06722e742eb8905150e1c4c0208e8b05da01dc44f8e52883f351c3bf8475153a1a1c97b8ec9145a25e449989b9001a2ac481a841f0bf20d1480e83791ace10346a6801d14d11a1e20f85f90efe003455886870c2a10345494687a06a3b7c20f8ad90bf1107e3bf8d47228e11d454e89fb16a2107c7649035001a2ac45218904883f351c3bf8475153a1774400835716a2) (ReplayFast.packedGroup 6 0x55440d8b23167e14ac939415588062072049ca9508962a5a048c8d109ed01ae36d8493160101a63b58b3f182d019e26c82030db1013631f8254801f263400781551381012e20190b280932f4c2f08465023220a45bc400f80ce01a4025806b0092013400789a701222714225885f1379024604889bd00ce01a4025806b00920134007885f134d0246049899d1066019c034804b00d60124026800f134e0244123899113421c349128de70b0626247a089a4848f024c5fc899c8127003c22480931322091c1ab837906c226244ca89a117a616b44d2807b135a23fc1b0899506f226241ab806700d2012c0358049009a003c4d383c7184e3a6c4d48bed040603b2123c0931322003c96a920d078e0f3c20c8999048e083e61389830406090404482cf0f1d08361c58536824b197434c408f90663792007c00f134205544e0808f137a00343898f3e811f05544e087190896009c4e28991041a04940478dcb167a26744c492e5134904960aa89c1024a0836013899106ae0db462188331339049622589c5024a009c4c8844b138a338c4ce83df25a905566ea89a0812b49bc10e408f8e36023c0488e1f167a26246eb89a481270f7c1b692d4801f083c4e28155001e024c04a820d0fd22702106c39525ee2004092c9b11ba204943318d1f1351025614280951381024e4ce809304190a1638a89a0848f10844ca40938126083c4e2800f02aa009c4de89b1133a26845e98247134a2b94232806113120de407f92d5241a183c1e78419135a483c4cc424782aa083c4e2800f0126268401389bd1362267430f80ff131220fc5a44095801e009c19989bc812726740aa809306ae0de440085e31311024e007899d02aa083c4e292d5241a0f1c1e78419084226646908995158621ec66c80af077d003e123820f138a055400783c717221b62007c285058226f412381550126025400786d90ef62d12007c24702aa1b640078e7b0e810a164c8820f138a05540498091064e1be414282b886671c4c4d04327848e05546b1428582aa2bf41238207047e0a1413d905f064e1e7c39a8b7f0dbe05840ac92ee864f1bdc1938e0b02ba05642648012864f1b7c39c84930a52059c7364285840e0a143b286d88583091c75342b9933a0f7c1b68454849b1d64689424792c60554123824d116626f2126c99112c6091c0aa8093012a37dc4e088fb1cc21d0c37c877b0f71091e36a82470e7e161488542478e761cfc3cf8f80841f0554496820f133a20a441689c11c1226f2107c155030208364e0837b0fd907e692c92ab0ec21b5c96285292216340c905418183021d8436b925901c22d542f74181a4b22be430882031ddd05de1528d0082ab1c644e0870102aa39744c841558e321c040bb871913820dfc0aa898882ef1fbc4e0415582aa1c644e0835706f60da44ce8995226233bc0c086f1047608f40bb801306660cc410d83ed18a2069614284fd0e79060637f905506a105de378823b047a034400985050e7105564d087010966023c04a84e48247136424d84cf0aa625ac7e4411f8ce219b454040cb92121a5a039c1df0d621e64866407187261012037c1230136032c12683d5101a1494039829b004601c4037830114b6107487d8b7102ee218447687e505361c943a940cb80e2048c0658073004601bc1ea824d101a0a6c2928155114e01cc011824d07aa2034292806f0196048c0aa809b0602047c5e04155813601c455983d5100a0c0418983a502de18940bb8d4315420ebc1ab883703ce10647fa40cb80e2026c0658ab316ae2782065c073013601bc1ea83010196048c0aa89e30416326c1b9888d1a8a06040d288110c323be454b41a58e861b620c0c9810046082c75982571ce22aa47538aae82ab026c4ff812387aa203409181811a8605520c0c31302050556180806f00e6008c1ea880d049a14945e0412380e6093414d83d5101a1494011807100de0dd46a182c11f45032e38081231cba032c4e441238136278c4ff809b00e6091c54b870100de0f5418083731a8a223438b812314da2aa429086190082204428f8155097a13820aac09b00e6091c18083d5152e01bc1b98d45111a048c30c88110e96083c0118981041a1c5c55482571096229413a814f108e29b402087011e8e26dc3ef90fb05720982091c98100463acc38b82571551032e3808cb480e70c041ea832700422efc038806f049a20342928181019621447d1888b10ee048c1bb87e50e4a0eb41d881a5014601cc0aa412380de01c41ea880d049a14941808327004206040658fa30136048c51887e5085607e2091c09b07aa2efc21683850246278a216c09b07aa2efc1b689fe870b046c19c83d5101a09342928301064e00840c0806f0196216c45880711f462efc1c282c1849a026c18087e5023e07e639290fa81970c041ea8327101a06041268bbf01360a4471683b1034a028c06586151da6055444488af058210ac20e81f885830f545df812186260482065c3d5177e0c4c09080ca83eb20dc5b340cb86020f54193824d05220ec40518e2d101a06045df809b085610740fa80cb10e622c40fcc11f070907d604d83d5177e048e1b989fe82430dd4081407391fe032a038c09b00de0f54180824d101a34f470a852500e2165c09185eb0c3601cc5df8327004221444308877115212441bb81211596)) (q (ReplayFast.packedGroup 6 0x34389913c82672b443f381331bb227644a38a911662289c3f38a630266352c4cb4b318fce17b40994ad18fce2a3c4a381e90b0604ce0998ad1152104ce5318a97166204cc1ca805509b22d125a7c307085639625a2c39500aa27643708a81097e352c9548a2696630e646f387ff1502178c986413394c62a5c4fa870d089227645988a81097e352c5138133071e2a543c0818f2042087c3764b31800e2a5a57eca63144e27646a5800715012b4654b89478e322d2c5978c43073227645138a0f128e39d454081ab043e34da4a3c71916962cbc62183570732251c5078a2705fe27645398d33032231fc5804947941e276438c89f516a22d4c5318c5b055a251a565c19508160cc2080c1dd02020502564d1c50db1267e4cf873d0de22f0a558cb3f24f500ce3b5882d09da1c5c59f80690065292651089d314ca310452549c79cae01fa4e2caab153627744fc83ab14a9045e225838b1052045a4c5c8291bb11e9607887a5131527062ea81d115622c922d4c5a913c926f61418ac2936f0e5c4d3446597a611924d8c12f0b6d26b610f8cec934f03744d349a981ba0e244d3d0491585269604480851cfd26864eb8a4f16c229821cdc39b169d267642385f2933316dc681926b158526565b988231a060be469349919586160c11d88868afb394476d91ef0af926365308713151106364f08a89031a2a524c4c9dd15222f9451549859496281c4f6870d004e29524bdc97b14c92606530870d150925f653289f70e262a7a4bdc70d15351dbe4f38a090e26285a072c05f01ca1dba4bcd1cb216925d68208ac292e32e7c36b469f97561e7463a80128103003404043b7836e06241db869e92db060c315408181022aba4b5c74d0e9615524b4cda913fe49b451842d180260264168854292cb086446d49619dba2a3a245cda71c7d02468d18cc3101220342f985f10ea21d3c0ba848b0a8a014404846d58dfe1b524aeccc1150925462728a608dd300ac52545918dd22a04506894513ad0a4e616895121a9098653b859115b227741cc8aab14ee2a442b380b91f59097e115804106ce097c1308d23052600724aaca85151225463c0833e929b1bac2aa494b93aa29c46a58a5e929303c47ff805b141d2426308855491f3006c61688f90f022424496c4211151242652789ed229a292a454c7811152353c4f948a991521e0493248f997a62a145488a55210a27e41b082ed00b6234607381470386114a454c8a913e922ee5068a0f1d362822459c6c3194122c652a8f7913f122be4f989f513f222a674d89ee8fbf2a145488eb513b91ba6334901f11750cfe11586e91a461bb43f188e9124629844eb836706763c8c19f843101d22182018c031138d003e00787de8d4b003c35248a7801e3e8a452c031001e354a433c031001e219a446c03111f11476007851c90e700c40078a488797003c1e548698062003c73c4865801e00c475948618062003c8d442bd801e00c415e401d8062003c00e47f98062003c3fc40ad801e00c4056419d8062003c0ce485f8062320a42ec00f1f6d216e007910c8d4f003c35348518062003c8f9484f80623712426c00f19bd0fa600783e89097003c0189208908f00c40078ddc908b00c40078ed49023003c80a41a9806206a23f7c00f1cd50f46018800f07a118ae007862a8f2f00c442747538062213239ac031108d1bfe018884a8dd700c442246df8062003c56446d58062003c4344611801e00c443245ef801e21422e0c00f10c1014600780508b7f003c42e45ad801e216a2aac00f17d1154e00789b68a5700c40078ad08a4347f452944fd8136002a272cedd13a5138638e8b99208912463868b88885f28045198ae9155510b65068a4f17c22a32202ca0914de2f8452543d59f8214ac68c43af86a217041a6437585ca2a245f28a9e866725ec52343278e82155429642c19f8645c20a1c0d1248a050a0abc0d1066103561638c3a806f2a5430a8a7a806b03540ab819880673b6c41182f91a0500c64a68031130200cc38a896080670dd4018c5bf006200cc1c58b6a806725540188357058200c41ca895d06ae00d401990c8806300c42c5896c806300c44ba8dc70bae25c438c8b6512922d3c4b28961006e00c44ba8e3d12a2009c4be8713129900de01889750e322d3c6e385d712ca25c4305803112ea3d244be844b011e009c4c2895d17c22542018c03112c21c344a640319d9e25a419380310dc200d401b86eb0d8625e404586ed0ef61e044be871d161e0b345fc8e750dae1b6488589630e7900c60188981066600c41bac7e9130100c6018894d1d9e25a43708035006e0dd44be871d0dde25e404588b31bfe258c39d873f0f2e162c7c04375806a00dc1d74031929a00d401b8031130a112c1ea4031929a00d401b8031080a3b3c4b486e10c1e187c4b6837512c900c64a68035006e00c4202c97110620f564be83af8f024bfa018cecf12d21b84018896d00f60dd68898ecf12d2175401a8033169e2e741ab839512aa43244ae40318cba00c438e837512f900c64a68ecf12d200c40198c9f12920ebc1ca8b3112b90ebe7678969070b495c26c437596b225821b4c00f0c1e34a440685f10be60a7428c81751f450cce3848960864f260468789608583252c4a842b994a62a7c4fb90ab18bd0a1604280870f1e480a123c75b105a) (ReplayFast.packedGroup 6 0x1e8c1898efd14ba0de40e58a01156a29741768a6f0e0a24fc2d48dfb1f2a1eec14d851f1a2e16fa095c379025204ac62f80bd038a154a3d1c593000d1e1650d8ad9081a468a344c2cf218519261018240809f013c23d4601957a1fb22bfc76d2171122e0138db488d7062405940bf817e031c4a6431791c6369a156cb6d17fe27ba0b6c6491a0618dc815816d11e1083e3c3860083db08ac12d41e9a19a15e42bd89b9002506460f68118831f127c27341338f0a1b7a036c24b220100f60c7806d007a29444148835013e2a3c4198a95153227d453181330ade1c4c0f483170322083c549800d19e906461568719013e04cc18b8b6513b207a40c88b0104162bea18bc09f055a1c6401e8a5103d204cc0c88b010416289c53983950732283c60189d8855b07a401e8a5115220ab41ca839915f90ab60c7809f00da00f45288829153220d45478833152a298c5488cf7152607a40998317041f15fc98f41e980da00f452888330266063c4148a99071e10d41258dc7062e0fb4107418f80da00f45288835151e063c3328a6310662a542b7800b10522a6449389f50e263804434418f813e01b401e8a51106a2a3c5318829234620cc8be413380da00f452888351b4e20a404f91a3151e20cc8cc409f80da00f45288835151e027c38c858303d1027e036803d14a220a4419883514c62a3c54a8a991f42027c3fb85d5150207a4099925713ea2c9c5498ae50802037c43d82ad1f1e12cc3d1413380da00f45288835151e027c2ea81e9035602ae2d38e60813f01b401e8a51106a20a44198a63153220044fa839508be11ac0c789471a422b0a04bcadf158500f60368093153227d404b803d152a1c744188a8f013e009c5078cff093e3de451385cd005229ca04fc03d152a1c7404b89f51522027c64f8b65141e0e445e4409f80da00f454a883109162a0201ec09713ea024c54c844900da249c3d682ed107e00f404f8a910e0e02ac1b68a0f14c6164c4db8a8114e63c3c7748be30ce612fc32b8f2d0dda15541148610807b112403680930f5a20fc04b877b0f022a4438c929b0df23364507821f144e00f47ce40ab889201b404987ad107e025c04f8a9102660e445318593150212fc376821f015610641a640ab81262a644fa82ed089201b43d6883f013e2a4404b813314c6164c54084911e1e12fc3768229043e1f8c42a8dfb0d1a046c49387bb187e3c94226845302f6147c2b28a0f078e06742aa8b1510f61bac07380b90155027e04b89f501262a6438c929b19b2283c7bc8a26812f01b404989f513b20de404b8831152a027c54887810e0e0bb454c89271bf62f9c3dd8ee5160e1d3c2aa85c111321a245958f25084618442b28a628d1301b44188a9504261a22099ca910f0227d43838a27007a08ac65e8e58813f27d4036809710622a544ec871909c6298a04bc093089201b441f809f0266009c507809711931c744c84133813e04cc4ec476792c6319a099ca91012604cc50789f5089236d40058bc90e062a4c361878914c61c345c489968e07022c4824133889201b4049883f0e3a2a3c0e789f506f204cc5138961132d04ce4fa838b24ae3f14531811f81ce2ff204fc9f513b20de4547844900da024c41f81cf14e6468c54c8f87141e009c54881330416298c020870d023e0e2c04f411f81262a644fa8379039e112408f41338e3a024c54c8449041a047e01e8986815b468c5f0409793b2289c7ff8996812701b4224809701c23cdc4138a8f0fce024c4fa8ef113b201245318f8508961f9c049800d0f022124548409780da209c54787e7012627d404b844b0fce024c006878115221c6457c40979f0a298a036c13300da1c0c54880ad0e062a4408f89d900da025c5408d4b14c5025e04b8a950e3a04cc528806d023e2a643fd89d906c6108473a85d71a3e29cc5a38a8e812f04cc5288703152201b408f89d906c610843c0809713e91c0e08f89d900da04cc52887190e062a045318949004e1d9c54a47038e32047c4ec813314a21f9c531870301261d9e27189f48e0704cc59285d7151e1c6473a8a7314c6047c4ec8a511532468c7c38a0f004e47a208fc11f15a22a4208fca6313ea04cc528806d08421c341158f9d141e2d24646871d11522a52056c6e114a227d41b0833908962d3c4df800b01c22322036c06d144e02b45488719257a06ac11d8940815b01b454089f50fce02b454c809314c61c4c0998a51097e1e047c28b3b151e1d9c549406d944e02b454c8a630fce024c4fa813314a201b44ec811f0716310c5a68c251771047e50780ad1532289c036813314a21f9c04989f5023e0b36706800a823f27640568a9914c61f9c049813314a22e4c8148a8f0c1203fa056ca27023e02b4036824b16f2001a056ca27023e04cc056838b16f2310c0f48a8f251617745dc820b0e0502b6513811f14c62a044fa8a950e2604cc5288805124e283c0c7836d159a2f847f08743152624142ca8a7323463ba44a0928f0e32276462d8c6b15222fd474584a10159047e38e8dbb257a276450782cd151e3eac5878a6315023a2c5408a73141e04cc52889f5124e2b345f08ca30a4a2d14684896b1662047c3084b458f5a249c54988a71bfe0a2c2ca821c966334244b58f1d0c210b3638e813314a21a34566874305992b4659285db1df5251e5498a8f152a))) (q (q (ReplayFast.packedGroup 6 0x72c30f89130396187c404865d0be21464406829d0be605d4137829f004a121c02888c1094e2d646db8c2b154e0da426e8b3a853f00a40e5426f8396187c2cd871d0c3e3f4a0b9c0a302e6054a125cf8b0dee1bec103879f16fe31947cf4213840e14b20e5c1cb04960e6410988331d71084e2cb8a9f04260882125c59704de00f403d81cb049628441ca87191b8e179c68f900684df09bc1098a9e84df072c1258bf91421092e2cb8221128a276a110c40d0079072e0e58a1114a6165c20685970b49072e5298a650b2e20140e580270e322a7c4fb883f169209bc4ed8c2500d5072e2cb807b007a084c60d8a5303960e2c97541cb953e1c7454d82210b2e276c03d803d183629944958a2906c627dc05ec0410396195c2b3859b101220345ae80bd053a229445383091639088664f831720fd084e1108a11042618545f08a52844320143d68213107e088464684891df62a6a110c7ad0426294c532892b13b627dc4be8c1515363a24049421384262f3438c8a9b02d21222109c61510121d0c40683c70442084c47d849f11ba4512110c3950c2a20243a1880d078e165c11085db09122a6c38c88fb259249c40ab84ab1bd508865328dc70b2e01ec60d859d15361c144fb87ad1d1237ec772859700f600f460d892b0cae166c4068cc3094205fc2df85550dfe10442a342138b2e01ec5478a650c2a2a6c38289db125617ac3d68e891d362a0c2ce8af3072a27dc12f81051452092c40040939bf63b9400e402f80b2209c3d1835d11922384478829f0016209c346802f14123aac4718a69007a024c53386c30dc62de495e8bcb0e02449c02d4093904e238c01e87a30d1a1c6459288e5257a2f2c3348792805f1e8c01788e30126001c4e58a0d1d36284c60a89e6805f1e8c41388e3007a00bc5bc838b0bae01546218fc51772039c105805b1ffa3f3c4f9402f904e238c01e87a3005e1ff43ff87010bae084c005841d0892310c454895c842728943348c43230900be4138eab08960034005841d0f460d5c0178a2d1446273448789e90e260bb402081cb187e1d243a385c10b5a1eec22988991f9e15940e2821304421b7a017c7e706ae002c22588271d5600346148b43083a0c1c19d88e3007a11243d187e503fe0af44ef89d5139239c43898c3f1dc615ac01742bd8016209c755830711c611243d289090e320af48844909889600344728ebf09c627ca15ec3570016112c4138eab001a30a407487e71686238c01e83071ce21f94365873508921c0438c82bd20ae15ac017840691e323841ae88c900160164413844b142e23c447285d70ffe2de41ab8a2f13fa1c6460e8aa691e3112c17288e3007a2a243348c45145e4b7c95e48e191920164005844b1ed923265c9805890d3175c949435d80b22e4c02c895306b91c9e38c8b510ea90f4694a834e87632c74533435d91c61e8c4e88a4b104e112c01e835d1d560ec450f87850e32239475a8a4e87632de495e85d71d023a6c527426fa57a3172017c7430016211c017872704de0f442fa866f0cda185c484402f8016209c1d883b3078e0adc0178c268fef13cc275826b12990d760058a0708960d723d1c8270bc61ffc1cc924d08964a2c1fe8b2519751e1652b8a59143e295493489ec8aa71dec37b44e78c2e16740b985f2885f20fc3fd40e3854e14b202cc05909ce297407185530e3210bc94d8cd9143606ac5198c2f11c110be2a980e3085e139c7d58ab50e3229743c28a6e885f10343fb84e700b22a342a9871901c629747b785bb09661bec10f842f146633747ce929b143510be53784e7085e2ad42a9871901c61e8c52e47f789ce10bc55a8a6f0aa61c640718a5d185e1e8e66c87859402138c4f2442f81c6154c6e5802700b21c640d58e61093e459a071c0e30b0a10ba2d4d2951f8910be01e80e309ce10bc02c8c0b151a29bc55185a90a62232455a40e389ce01642178c0b13ca038c53f85e7173a1e12217c4e701c610bc5198dbb0b9a20fc53f85a9004e33fc24f840d2346166a2d4c0591b1d10be2d4842f140116a627380e3154601645468a6f169220fc0138e73155510be2738a5d06c2038c02c8a1b05fe10bc55591e3035510be50d82ff09ce29741b0842106721b8421744e789ce154e5378aab00b2238c7b790a289cf01645468a6f0e32139c5198a010aa62d4497b8e1f14fe286c599894f13c9154e2738a330e32238c01e8059151a2a8c2d48d391826154a2d4c059151a29bc55184e714661c64471803d156a1e8c7d0855397ca2792273c71911c60e3c59784b5106a2ad438c880114de139c2f087a289cf1c6440080591322179a071c0590e32363a02cc4e700b2009c00384e700b2009c38e8b0f1546176c5bd8cff093e162c01e91b30b0629fa02cca0109ce1c7455580590bb6327c5b2901b14360d5c1c88a5d01c628ca02cc4e70e3a2c3c4f2805910662c7c73a8a1b14fe01ec8d18ad880b32794273871d161e297402c8583008501662c184e70e3a2c3c55191a300b1139e5378ab50b06154c2738aa300f616a2273c5530e32139c2ed8b65164a0e6441f44e7956a29bc50087130aa62a8c4d589e50082362c27384b3093e384c47d877b207d1e8e55185a9a34636945ac4553956a29bc2c989e50aa61c645a98a5d09c628022a9c58314fe29bc5558e370b2627942eb8a010082) (ReplayFast.packedGroup 6 0x178405580851b6a06ac0058e61047e10e425790311a41063e1cc8a29231e02ac0428a2f08961c6c51980270126288c6da800b0b0a289c3078a4303561a5c730823f040620340e185b10b662c0c1e38159033102ae0558a2f0fea063c5118093146600bc5dd8a291d3e270a22dc5e708b5063e2c180ab145e28843fe87f50dc628a42b78399139a1c644f48713008206ac0c78e6082d728bc4f48a210e2628cc01788291b9e28a40068719164a39d40d58e610b6212bc5ff8b3f02d51ff60558a2f0fea34b4514856f073227341ca89e90e26010438c925717ee3e2a3fac0ab0d0f2884517871907322734306c9e909c6287a2f0ca29073228bc4f489cd0e322884020856f0d0e1dec66a40ab8f3a112c519809314461c6c1cc8027148602ac6e9439987321c64217860d1406178450f87b1145228ac4358a208c1b046421745e1889218341cc87f5085e178438e8dc7145e28ac04f882714510e6621785e107322002306ca210c1a28a421787fd145621ae739858314491ff621785e11649183621785e11706280c6ec8a1f0ff61c6404f442f94461034049802f146647944358a20873316141cb8a030732287c3068a33085e027c2c38ccd0356269411f8bc7159110be1cc860d0ffa1784217460d8c1a16143fe8a2f073228a41cb87e715f2020466a486b900a00bc2cb886b081a3a7a435c44b145e20140178b591451209e50f89e90f020bb43838f7f14411ff62258a330126288c2f08a2720363c5c3fd8397106228a43078cf28f4b2adc519886f13c91e8e3b58e9d0e2e086c95d437d86fa43e20d0c44d0342115213ac61b0c321e0442a8dfb07ae1554423889b08221bac2fb830f163a09d427b88070a7e1ed23bec7a30efa2aa23d1ca9b136e01ec5338a771522024c305865d1556112c5ac8aa68efb1fb43d287a314ee2aac049877c8f4b2a6c3d18a770ffa2a44305865d0f4a2aa42258ae28ffb1e8c03d877c8f4b0dec4fc47a3936e1df64fc837b1551027e04f802e8d030be4701461385fe227224ecb5b01b626621a2c0d916050bbe27586130be10ace1c3857b0af21c442b442618126293452a80b114a6292c73981d58b06293a058c313100a00dc04f80b103aa3db400585850e06160c87741d59f5600da058c0371f56027c50f89ed06b6295411582ff006e0c4c4028f6d0676002c20c85850162022c56181d38506348447a8d188163295c58e8a54813f00dc7d583df0d1a0c4c40280b103aa3db40058585013e1c0c1a282b31fc224cc4fd836d05da1c1c05e8ed90e9e09843dd8c891e4a186c21284230bde3aa444588910cda14fc0e985f71fee054a159c03703aa3eac2c282b3013d0bae0e28425089d0ace2c182b283ab02c401b8fab0626201455389f90136002c2c28703068a2a943a28c2d187d02c601b8fab0b0a02c455389f9210a1df2058c0371f563db40058c49062620140588a2f13d21e04383868f187e28b43a18ac30506346439d88f50f9102c61ef8421109a24dc63b8906806f024c526807b14ee075462c8093149a27c4539831305de1c0438e803722362f4c3c0868f187e0bac53c87430bc6164c1c885950162125c24e8ae685df024c5398cd905d7024c1898a5f1d36044c53841d581262f8452640bd85d63c3a049c59703aa02f41ca81cb106a310c03d803d22da3bfc3d188af25ee1c0447f82ef15122a14530892313ae1e0404942ef878e165c0ea81cb017a0e5441a8c4300f600f48b686690ace3024474425f81420cf205ec5970442097c05e8719179902f60ea85970f46072c03d8c2d007a02f42f183970b2623e45108a2b1d36289212fc1cb03aa097c94d82ee84bf07542cb825f0716015477742ef8b2e01ec12fc03d1842075205ec59700f600f43d180bd13da27445258a1f14aa245c766825e817b1e8c2cb807b007a0bbc39b86150d0227f44f08a6b126e28bc05e8aa68d03165c03d803d0c2a07543d18681085a3244005442d8116090a177c2ef0f2610b4542892d14491e8e0ea8597004e01ec01e861510d51d560ca86c08b4b077408381468b23004c2bc867d23b90dbe291859a84c3330c8dd41d583961a340b481d50eaa00f42cb81cb0e4e098442985e306de10b633488e886df09840e588530bc6165c0ea8727141a28944f98a8513ae0bfc11589811c8a0dbc94142618b2e07543aa872704c230b4216426183aa1d542cb872704c110b601e8615100a072c4f9842d106a34745128a850b222552202c01b21a909865e9803d0c2a20140e585a504c22b6474d805b0ffa10140738bb684c3072c2cb88051456098445845a58f4a28220eac755007a169438c87a303aa28243ffca0d0f4b3a6c50941d58396169438c87a30eaa00f43d287fd0bc607547bb87928ffb275c4e98e9b13b91e964a2803c8f4733340e545a583961a340b485a48caf1c4c82845a58396195c66c85a48f27292c8f58a4e8b4b1d5401e86150b4a282450686690b36202424f874311f62f8c50945a58b4a00f23aac59708191c9e38c87548dc71c645a987270caf20d459745a5928a3ddc4e8424389b20a0c16f873b05ae090a14fc21920920a7c36e4547815e44aa296c97307850da65108a6721ba29a21b1c5bb16c6230c59c435da5b20b9215ecb5d001509be5ac8a61111a28220e5c597039609bc01e8f5500f50a7e24f808c84df)) (q (ReplayFast.packedGroup 6 0x44ac1e3809f104d02ce2ee86b8813f2e4402c406d80da161404f40ad923a074a00fc65d0be217cc02d801f0d2e1a540b88dbd0a2a22142aa409f80da2b0c04f8059193a0384225802f00da05b40598ad30b0608b406a8283030e02b468a40d580b2112c017800d211e112c8778c2d15e20ab406a90e102d604341c88f8506da0bb4114834d14d2246c3dd84191dc6217a156ca9d15362a0c361918c82d74384156810d0e863e14176882113a60f1c4b340d5985a246484f90e08167027c017806d00b2160c3418207040608ec0b68019089640a4059902f0ca2134440a87750f1e1604287855e813f027c1c78b81204210d40368ac3040e34ac1e2907507e20052059c06d01162b0c141816a813f10bc402806d013e022c4828ac3016608646ff409f81aa10bc036809f185a173403b8aa7154a44fc5334077807a17343078805107e3784347807715591a3e2c18c2d167622bc877868f11b9173654f8a53153a2a6c34789f6813f0354217803d00da1c742e6809f1d762a745328a9b0e06175417e470395361b0c4ed8a6514a624ac5ce8ef7142227dc1ef8d0912f60bac7fb8dfb10f9027e0368583007a1974307806d0e3a173406a842f013e0e2c92b8fc501ce00b4686409f885e00f4307809f17c209822fcc97d13ee414452945a99a52202c50883df14a5035621780d48933330c534442f80da08b638c899081ab01b42f685dd100a02c44298c2d01aa281c7708a1713ce1c0c1768ba50f6d035603685dd10a617b4616838b136e02cc0068ac30432412419788270b061d0c56b88af043e246461f8bf2816701b404589bd158605ac2a140ad885e1ea204fc8bb142501b6206849900b2024c04f80d500da02b4505406d81aa02cc206806d0b2a0e2c44a92a701df395c05a40ad80b2112405880ac81ab02cc24c809f081a03bc036859501aa009c3ca897f022708746ff40d580b2024c53d871913aa27c42718a5e8167126402c809f08921034077806d012629c463080b301aa1c6466c883f1b75035638d8b211cf902ce1c8849900b210340368595012629c42d4803c813f1034077806d0b2a126402c8093149a0e3c810809f011624d204fc40d01de01b42ca849900b2024c526838f1702027c89c849b19de4154709409f893201640498a4d071e2e048108435081a03bc036859511ae417c7c183c5078e090404780b501aa395c0d7847f106a48ca036c49900b2024c206806d149a10d400480b3000d01b624c80590126112403685d70cae027c1c58593263d027e2248a0b013e3b1c089406d8892126402c8093081a468c90a8499081a0e2c0368027045a176c209c5c7254d08b624c840d00da1c745ce406d80da0162077c49900b2024c4f8840d01de08b422484130bae17e432bc09310622c445bc80b1141517e60498a5f14f229ec2fc86568827016404991a3207a024c53a844912ae3632116c49900b203bc0498a79081a29345cd838f2042468c10f8cc314f622040478701215903be206849911ca01640498a7114f227c401e88e101de282c1168907082629ec1768a5f0e8a1c4c0b140ef881a00f424c80590126318447288e114e229e418980ef14f61d1456684130dc6322a077c40d007a126402c809310624a3c52f89d500b6103401e80590c36024c4f8891f01ce03bc4848a35082524265988acc91c3024c5388ca511c24854483c83114be29e401392bd14ee3b0c58548e580b2024c63091a3194a23845f08a0b004e4602470c093096a293224cc40d007a2014017890711c229d4472849891c3241c4848a71081a20140178db111c245fc53b4909920e2424402802f01c2103401e860b1b4e09ba472c40d11c9243e206859492131034402802f01c2112c399442f887e10ba399c73314f5241e0708b6a91f3293453d8a7501ff297c07f89d4876b0ed436b48f18c162d6402d8a6091d3130c42748e58b2e024c02c88e181c21c645b58595128114b629683bc91bb42745d848c98016291a275c4f309d62532461cd310e7e1cec90185570f1d23061ee8322916316b47f348a9a2161ce212fc0a504bd22761c48c2325864a1244cc3050dfd21e62b688789123100c6b8488d870e0d32325c4d9050648c20b6c64b02d906e66908d910372062400a487d90c21b9a437c4d904760a0c6ba878e8d5b1ab445b486b84f63402413cfbd0ffb12bc4ba47f59fba2b0a343c38916d202bc342460d87be3e7417f887c8bc30e340d944a9886e3df2235c0b9205902ce5a08fcd01662b3a22dc1e70bbe2f4c659439b8c22217201ec03d152e27d41cd87e8885f0b4c16b8f83077a11ac1aa439b8e2a298a1ccc6c70dfd0d2e3ce8dd2831f0d2c5ca416b8e7e1cec8b2855716fd04c67b689e6815702ac2178a21026228945158e9b0b0a00f2098c583085d02ae38c8a21015628bc1cc89cd02621832055c13101560e64225871b1466024c013839b144504c60558131105228cc0498e86826302ac1cc87191696001a055c0ab005e024c5118b3d0bba04c434340ab831e1eb40558a3308b61c642f0808302d5116e1cc8a2309522eec74f845b0732497a254ca2314520e644e684a901c210345018e9f15b112a650f89e9073212a44e640ab8126288c0c787ad0bc228a44f4871914422c9c51680ab22d62b92055c9e9031e28a43d68093144628845938a2d0e32) (ReplayFast.packedGroup 6 0x24c47c40b389d617c2056c0ff016602b402c844b01c2049c00d87750a6a08c440d40ff8bb6214c2c940b381fe01840598127898e014c01b806d01563214093889f00a6112c616801b006e003403680ab02d2438454d4169936a05c47c282ff163a29a2093c037098e014c03680ab13f627e442c89e681ff176c2c1840d00da02ac059844b01c22d6c6be84d90dba1b5c80b820504161c042968bd3078e3a641ab812701fe23f44f34127806e01b405585cb1d0103fe00d805300da02ac17681ed11aa284a071ca77215e31e44f840b380b202b6049806d0b06014c53b91bd13e2297c029809314ee1c3401b8cf880a702cc056874300a61c6403688fb095a160c56481ab134a08fa056c71900a602cc0368ac30b06221c11c8e61095e169c3fd8801015a40c422f8fda815b1c6402980b30b06221c73085a70ff612bc036868901fe02b407182d5205620fa07fc58500a502b605980ad007a112c02c80e30b5102b601e844b00b2014c38c80e31f4220cc73a806d015634a405689da81c701b401b8053167a2f5405987190dc633340d586891cc212b456189a5159208cc90140b380a6038c059811281c71d0c38c8bd8816701b405580e300a60464696873701c22cf401b800d0bba016418983a51012182430c861b02d203fc09387191b8e161c5ec8e1b065a087c36d84af0ef2202c14580b3122e0fa2059c421068203c417289c905da02ca0b4c05301c62cf401b85870e322fec2c186c481671ee42298561038602ca093c05301c634b459e8037001a03fc52789f31512263461f40ff8b06014a071c0e100b201b402981190156038c8b58395011e238c01e80ff1a52276c4e080ac81ff1d0c38c904481c7038402c8053006e009c00680ff01c6044e2c2803c81ff2a742fc8a9e81c717ac02980e100b201b40138119138200dc0368317031a34a43a2835e81ab27245f289f2815b0c5c6228a82813f1a5434b856f214902464d08a8880a7014c049805901c200bc04888290e3234cc6f480068123014c0498059089600bc206803d0122294c52c80d50b310246029809300b2112c017806d015600dc00680e1081a00f41d287e70e660244305865d015a05c2048c05301260164070806d02d21c9a029c03700a6024402c802f089629d453d800d114102464028053149a00dc53c840d0122468c6618a7b004e4852048c06d0156103401e809f10a6014c5268091006e29e40068a7b0e8a30fc4f8409193e20244505802714f61c4c52f409180a629340368f790155014e01b8a79081a00f403680ab0122112c013805914160bfc0298a75207a26bc3f2405380a62c4c048c053011620d42eb8b248117297c8408a7513e229ec3898037001a29e489f805925ae35f2029c06d015629c420689f1006e29e452f805301c2009c02c8a7b18c22c9c53a916d1ad5014e0368726806f014c045803701fe1c6404885930b1a2c042a88006812300dc0368053081a1c64071890f0121027e01780930bae027a07fc7950eb222a46c3403780da02ac045802f0126014c53b89f1237a00dc21680ff149a10841b08127044e178c4298a7a81ff00bc04986e5129500de029808b005e024c346840d00da282c01b86e502d21aba04fc5e3056229c2048c23f110d022e07f86e1011601640498053013e064c048877b0f021cec80c8a7b04f62fe4089409181160164049805300da03fc8de86e1123e103401e903d02d60614380871d0dda024453d418580a6027c07f86e1032601b4121858f000d05ae049930e81ff022c02c809300a6027c53a840d234600f40368a770e32092c07f879f1a5220342548743078e348447d84d921cd03fe38c8c4f1ab61a24736874081c70a046658e7b1b01027e04580590126014c5268a75123e103401e91a30e4201b405583a5207a34a44068be1078e0f841f18a0b013e165453885f30be22f940a5851913aa0efc73b8555072e111444284110662066c0688153090603dc27b85450b85027e04580590126014c20691a3149a2f84505809f004e01b4216409f80b2024c5268be1141629d441f8a7b191a03fa045c09f0116136204fc7611afa03842258053081a00f403680ab013e182441083c701aa10841128b19089a0bb44fb860b13e10356526860b14a5027e04f80530ec235f4070844b081a00f403680ab074a1f9c39991b71e6a02b617f835923c231f46038b4303fe17cc2f880a70346123c37f888902e623040a9409f80a6485a045c053081a01b400c828301162b843b48d212256062c0ac869101a9022e029840d05060f5440d859501c2112c118873280a7022c2c2803d158634846c881890296014c056876915a6027c7e040ad80a6022c5618d910b0a34840a583c7007a160c02c8b911f820c5c04fc4e90bed014e0458ac31b2216146908189002a06b402981b90bba2f5435c86bb106a027c7de85330a4e3f0204fcd911a420624056408b9586027c2c383bb0b0a25cc030892901c612a40b5879f011505ae2c180e30b0a027c4b984a90316061401e85870776052c57f832709d2152c0598da70bed038e04f83bb0b0a161c0db806d01ab3dec071409f8b0a027c5618283225605ac68c8fc1203243449188529095223d422580d482e3333c503416b958644ac5708743078e202c02c40538506014c1ea40d591f61ea204fc0e11586))))) (q (q (q (ReplayFast.packedGroup 6 0x4140e8871914ea024c02c844b09c62a7a082c05313ee0124532804114a60de4003800b017625ec54f8e0d1f9e28441058105041a0ae2058c06f14210126029809b00a6043422582e514a627dc17689db000e002c1cb8bd3083a01242ed8d7701560c1c1b088d1157d01260038053021a112c4ed80b1072e012454188490e32238c92b803d00b634fc07384b30c06486c7c740b180a601244ed810d14ca01ec01e8a9b13ee112c1728489020a327a024c10d00a6276c02480b0821b014c4ed8059012629d404d80e180a6119206ac0071156002a05dc44b00b2160c0498053000e002c5268a7500f634ec5ae40b180a6026e00389ce811700bc00384fc80a7001c005802f0126014c045809b1415022e029802f012627c4003800b149a0f3c20e808b017627541bc80b100a600bc04989f1149a022c05d89d506f2175c003800b083a009c32b925514ed02ee2c988312515022e029802f012627c448f8a4d000e002c538808b06c20de405589d519b24a3c380883114f64a6c03d8a77007a318405d408b805e024c02989f1000e002c52683cf083a022c01380b08117014c0178093149a27c404580ab01aa0e2c538807b254e4a5401e40d5805e024c003800b079e107406a928e8117014c0178093000e002c52683cf083a022c94580d5906202c663b8a7a81170ce495c406d800e002c05583071f2233147588f8c80a73eac2ee8007001601b40458f6d00a63844098876f0b0a0bb44858007001600bc1e7841d007a19a422683571b8e02ec50940538116001c005806d083a177406a80b100a603840558b9d0e3216148fd40e185ca001c7b5800a81ab26dc2dc8007001617744e480d510022e741ab8f710155035638c8585115d02c64db8007001600bc1e7841d0bba0bb40588b9d0e021c642c2803d0cd211341bc890313ba02ee13a8b5c8163001c005802f079e3b14055408b8116001c005802f013635fa045c007001600bc03683cf083a26dc2c189f315123fec4eb406d8b0a00f452585dd03aa001c0058669219626dc4e88e9b188a3a045ce80aa80a70b941bc89fc806f0af4003c06d015600dc029800701162a144f9822b13024a0a045c0d5021a20cc00380b101c2016418b809300da02ac029808b13f227c46ec89ef24462722045c0d5021a20cc00380b101c2016418b80930116014c03680ab06b605c44978a771bb2299c4ee804101e204a46ce8269017612ec1ad82ff12863c8c30982230da905c6045806d0156038402c809305fe00dc0b88b1d14f105c606a810d106600dc6ec817113be4b8c4e9417180da02ac115808b06b63562086c0b100a601b401b8171021a2a6c976910482e3001c029808b062601b4202410d8162038402c8171021a05a63078112821b02c40708059006e001c18b8b590931038606a80b100da02ac04582ff00a6001c01b844b11c61a444148819001a00f43048da7083208943bf900f25ba1f943c68dd906c642ba06ac06d01160354029803714ae295413080590896392452c40b181c216140298007030a2094017808b016203845a8810d006e01b4055871d001a05a20c2c03d00a600bc04580b101c22d44086806d01560bfc1898007006e1c7445782930fca19a43618a8681c30434017809300a601b4055800701c10436045802f0126014c058806d01560bfc01b87b1080d022e06a806d011600bc049810d140e293408c80d5021a27440298a55000e293c03691b901550436045802f0126014c01b806d01561b940868a151426282c5a8870119ae279a086c02f0126014c0368007015634b4070c94b14ed022e045805300da001c01b80e117f228544598a1281c3022c225805901260354526858501aa294c0298a55000e293c374803c811703540038053006e43bc01b800700a6022c070908e8117022c0864171812600dc2068a7902e229ca045c059012606142c2808a830b00dc003805300b20c5c049800d00da02ac6cc811902d322bc3ef8c2d067d049e10290a6821b001c0298037211d03560038053006e0354017806d00b2112c4718225001a1dfc036844901aa016401780070896238c112810d006e00340298a9b185a4382086c0d500b200bc07080370896001c029908f11c6001c03680ab0842369c3f382ff1f3a2bd41178b430d4d035603680ab0842035408682ff06b22ca4426860c821b01b40558421000e014c5098a0d13ce2c648bd8ae881ab05a401b805301aa0034616810c81ab01b40558169136e001c7d581850b0a01b40298169006e3eac71789b7000e00f406a8989150903560298fab00da00dc71789b7000e02ac06a802b24ee049a0c2c95114c9035638680d51c5d05a6049800700a610346309180821b161403680ab0842001c0298037136e1f7c737810c824f014c0368007006e02ac4db91c7055a3b742728127192e2772093c9b713bd038e06f84e0815b26044f940078b06014c01b806d02d2049c05680e301260164070800681c705a40718583011505c653d8d3514e905a6071858300a600dc03680ab005e2d4c049870114f229dc66b89f081c7160c029803700da02ac071802f0bae024c4298a77215e27c47618c2d18f1038e056858300a600dc03680e3024f112c02c81cb1c39038e206803d00a600dc03680ab001a03fc070847105fe30b407189b51c7a4b7207fc0592346) (q (ReplayFast.packedGroup 6 0x1c00683950e32495c5614007804e044c003800b150a003400d80271a5a2a6c016802f154e012402c860f1e4d002e2c18026800f009c003800b006e0e9a024c02700360034414840319fa207a01bc02d0b72003400d80271a5a0c5c5f1402f801a2fe400d4027801a006c01780370092112c419802700b2323403d816a809300dc0248059012600bc8408a7518560882024c00d00360e540418403066e44ca01bc00d00360e5401b809300b2020c201832f0da244ca01bc00d00362fe4017908114f6006c006803700b2020c0f5870105ba1ef43a19132806f00bc6cc802f005a420453d89d514ea247c006801b072a001c00587ef0b160c5c53885e70d3620040e389f10e02010479c8e010c2100be006801b000e002c0178eff22da024c4ea89f1006e02ac8a983071a4a0d9c19e40378036003441a80b1003600bc049800d1dfa00b403d8a7710d200f200dc007013600bc01b80930035010e027847e806f003401b800712be002a01bc00d006e1c645978e750356087c0558c4306ae001c02b800a806f3a5c01b868d013500de021809b009200dc003801b8016006c0174049801a20d4003800b1bb239d42f68c530e3a4692021c03d005a010c04587fe808700f401682fd153500de049802f013500b6003800b006e00b452f8093005e36d201bc00d005a297c049805908060e540178a65177600f430592ae805b00b42c18a60805b0034003800b005a29940178d2d006d00b6006802d071e1a34003800b008620a44c58e19022e282418083b1001a20a4621404380860124006802d071e023c2dc800700163db423a8a0880930034003800b1bb206444af404380b2003401684b514d630b44f78a6712361e0442a8dfb10f23b940898663000e002c307899c806f01bc504402d801a001c005802d131601640378119141100b605589ef13a603c41b38007083d006e0378a0a801b014c04d8053000e002c016800d0896016403680930121003601b800d0086006c016804900da01ec01e80770c16228203bc02d00da01ec01e80370086006c0248053000e002c3f38077193e45246d387930efa1a544788b591b9215b45a18a61163a402c2cd830d061e23a203bc02d0e0201b403d803d006e010c00d804900a6001c005807714ce297c534836912ae298433192a501ce23c203bc02d00da01ec01e80430036331c024406d81c2010e04f805900a600b403b80bb062e00dc1898049000e002c03680d5138a39540218985015a24c425f89d3075627ba021c02d006e027c03b80bb00a601b40038e550e3a002c4e28789020a010c84f821f162a260c0dd80e3041a235c90c887b24863ea486c850d0c0d01de04f8059012600dc016804900a6001c0058c2d0cb620fc06980770baa2d345bc835701560adc183833b0f0a08ac62089c880ef034c029809f107e00b40038059012600dc616865b00da0e2c03b92bd179e4642069c02d00a6001c1e9409f962e00dc225800d11c6027a01bc0d3006e00b407780ff24c601b207fc059021a024c63640ef805a00dc03d803d01a6012402980ef089601648d1809318222932077c38b005a00dc03d80d300a60154953889501fe498c0774037962e048c0948007001600b42ea8b4d16f20d5c15b8b870b0a00dc01e4129805a014c41f80bb024700b40698e97020b0164024803d005a001c0058053062e27143078d0d0056484c4e983ab149501b600382b70e6e01b206ac007005a0d5c1c580bb056e01b2069c053000e002c4db840d020a00b44db80490896006c0698a770f022b02069c007009200b44db80d3081a112c00d803d0cba0e5c3058b59053e17c48d384e91c8e2272048c07b149a468c5ae402d812200b406a87190ef6112c00680070aa62ea437c84cd0b16084c09140d5805a02442258719193e238c58b809f809200f432e80531582182c09f809f25b102c61c58c42805b001c0168a4f0122112c54489f3009202c44eb819114c23e145bb800c8163293c024844b01aa2a22048c02d0092014c0038059012602c453883170322009c04840b18e32009c058403780b201243078036821b01640498053000e002c6ca8446816301640498053000e002c41f87fb1cea347c948402d80a6001c005802d11c602c4082c0592346024c94840b1805a112c471803d0092198c0588a7b0c160d72058c02d0162238c01e80490cc635e4305809e816316e477d802d00a616e4225801b072e238c01e80490cc602c469f805b0966039c08281c30d6a3a42082c69b0d2e182c8e140b1805a0e5c225800711c600f45e9884900b6039c58a8b5f1a7e08f490c84430966496c3f98602805b238c00381910092014c005803d005a02c40138719030201647468531149102c600381910b7211d2016c007032216e423a802d007a01242dc8053000e002c05580f113a2277c013837501622c5c02c40b1879e1d14307880e805b00f401680498092014c50889f714a602c454f800705990126003800b020a0e2c055830700a627dc52980b1153e01241bc810d182a2992086d0ab180d02c608680bb000e002c029844b00b2009c058410d8896014c02c8049000e002c082811b150623dc1c580b0820b014c0868a9b020a2a0c18b8e3a821b014c003800b021a122c54f410d8e32014c52989f70092138c532410580a6294c02489f714ca) (ReplayFast.packedGroup 6 0x26c2218364816701f4045801f01fe1d0c00481d101660ce404d861f071a0c66975859d101a0c64041433980120fcc40e8821105a182417280ad113a09ba059c07d011603fc30580b311be052c34e40b380fa022c00f811b01aa03bc04d874510e501f600f80ff01aa03bc3a1807d02260ce46b6808305fe0c0c18280b10012074419f882101361d3430780b2867f007c19c811301fe0f1c1f9809b0c1e06da19cc8c903960c041c689a7010509b604880ff01aa03bc6a4896b012609a4375407d803e1d0c03e8317067e09b46b6808308ea0bfc058426d9192072c1368301010501f600f807d1192072c180838d010637c467e858318a2026c04884c706c901f6304801f01aa03bc6b6808305fe0c0c18280b10012074403e88df01361d34059407d803e35b404182ff016200240e886091925007e3a1807d0162072c17f808307da007c1ad860919fa026c1b2833909c21d0c03e81cb01620bfc041801f06b633f404d8365067244841b1874300fa072c05882ff0106007c1ad8cfd01360d9419c860907da018c29a904109a2474a19cc33f0672019410d915b04ee443c658807e86b7007c08980d5089201f405881cb05fe020c3a188b7013603fc307874b060e03bc1ad880d02ea2042221c7010e2e110a193c01d0125007e03e80b105fe020c0e58743003e22dc19344e1888a13460a5835b8d3a03fa193c2ff01060fb403d835b0cbe0c9a1adc08b01fe266c04d401f80f601f405881cb05fe020c082836707da0c1c07f80d50e8618241ad8155015a1d24242801f0122197c26c81952459121619b8285245a3f721adc35b00b20c9a232c22b0b3a166c377880d090a1fe2193c09103a2311203ec32701360d9403e8464898f13b4027833f096b3a6c049407d870e1d0c03e8d9f1586410c4bc407d813603fc045805509b2074425a871700f912d602a84d909330244245c04f09132f8c0494465864e026c07f84650c1e187c2444465864e020c03d80ff01aa119456c84898226022a23ac435067e0ce481891f700ca0ef41518277196200f2232c3050606026c3a680ef0cba02ce0598a4501350c9e3a1832711920c040418387080620843048cfd255e022a193c0ff07e6237c410814b0c121a741f98821064e237a22dcad90115112e21a83bd20423e4c23c8d2b1931111e1728064888b0f0c73b81268887335c027442f810a049c11f442d802e0b9220fc687177110364169206880f207440d82e5167d10161b9807a87e3188487843d581fe03bc048900b1f32130c4a643d38602020c07f80ef103a308c40d860905ca19741cb4155905a05521d8c0e3190203fa1d5c56301250e8e04183a1826204121cfc35708990e7620e83010a560eb21cbc39709e617c21cbc7e50be60c3442342598e1e09621cacb170dae125c26980b510423fe41a7436581aa1d14056403792b22c7418584eb006d0d8630a8c3c804b1b2c364859d0b360bbc2f980a300490d2e1b280b106c2041204cc09906950e4658e804e842b08ec10a438f803213621c5c6251bb50dd63838eec84cf10d4133418f868e063a0ebc38903ad03ae02f80ea86d317ac34543638bd6194a1afc5eb0ca90d762f5864e802b17ac00a40178bd6005a1adc5eb0c990d662f58594868317ac28541678bd6144201ec16700790cfe31a803c867318e401e43378c7a00f2199c5ff0079056e0ad803c82bf057c01e416582ca00f2196c60500790c9e2fe803c862f18dc01e42fd89fe00f2172c63b00790b7633d803c85ab19e401e42cd8cee00f215ec63300790ae6318803c856f18bc01e42b18c5a00f2156c50700790a7e27d803c8527142401e428d8a0600f2142ceef0079008601088a4850310c47b3427580322b22133c38d195d09860cb8f048497146c45e40bf804202fa121c38917d908fe7cf8284838f0fe40e340238046219211ec7070f050096012884e84671c442f042318726116a117c0230d4908b61c392008453177c8ca42278eca49c2112c49320f906c60d8907a8207040c08242218c0e00f2109cd0f141108363ed87d705ee027a0f6c06f0105001e0038f1083d7001c3d241d5800e2aea0e9c00712d10746003908c8397001c199400f800e003a0e3c007102506ee003904a8373001c6aa41b7800e31320d3c0072421064e00391788323001c6d9418d800e47220c4c0071ae5061e0038ab8830b001c87f4181800e31520b8c007219d05ae003908a829b001c146413f800e40da098c0071d1d04a60038f088247001c2f24119800e0e8208bc00707450436003883a820b001c4ff40ff800e2a82077c0071275038e0038a5a81c3001c42040d5800e2aba069c007073902ee003839e8163001c51840ad800e2aca055c0071071027e003883c8137001c55b4093800e29b2048c0071515023e00385e88117001c53e4083800e286203dc00713c501de003871e809f001c5544049800e01245508ab7009e01b632e80598b1600f2029c111174d013e0038a7d0c3e376c49d87210f5a2024406869507c2147c4534049800e2a8455b8a7d0c3e1eb4545908d1bb639a4003861f12760f84805802920f21a5426a8541116100de2f885f5034e323a017c00714623034523402d800e1fac1334027800e4464557401b892e1b72006c0071276291c5578151029a13aa005c007188a2a2a003c01b004e))) (q (q (ReplayFast.packedGroup 6 0x466c41040cb9d360242019c8c900420354002803280732d64049403399fa020c58e804f006600e4082402181aa0084060c04f000e1b0c0498583014b0244248810480a303d404140218042026c06a874300a21ddc07084ed0e2e40ac36b85ab1041014658b808301c603fc07788c90792014430483170cba0e72028c0e311922c5c04183c90e86206c0708e9d0e2e082c4c888fd0161012e04980ff01de02441348e67108d008607f816906ca038c3a1802117c2020a010c093100a027c06a80fb020a013c003870d0d862e2400fc5830121001606a801f009601ec0828005014a030407180ff039e03bc028841d084623240e3802101361d34425869680a30c4c2cb80e306f203fc0e780ef024a23240e3802101361d143a6880d07c616fc028887511b2033402080ca824b03fc0e780ef20020492060c04b00f6007c071810501fe03bc29280c111921074092c379039e40247788ce7089e0f3406440c180961494052800500f6007c071810506f203fc06a80ef038e026c3a688070c4a03042aa40fb9d4213b438b80fa8183038c0e7844f05d6108c308866507561a6a052c005020a007c07180ff009601ec0e787e301aa03bc3a180831b6a0c0c18288c9004202943048125009e03040bfc3c707be208404d4125814a020c17f80b1003e36d4464800501fe096c0b4809a81830de43c4844f05d6108c8048455024a03042df85550dfe226c308827309de1cc2092c12d04a60ca2052c0d501fe007c071804b00f6073c0028db511920084041810501de0294092809b0eee03843d6817f07b60f74064417f86f2073c22784230d2e40240d488a30ead049604180c397c2038a052c07b01c603fc0e780ff15a61a62010c7430a26147c292874b013640ac4108125062d0016025807b003e038c082837901fe073c06a808b000a020c6da80c52012008429285230b45008605287ad01fe038c7c380ef0192188401040a581fe038c7c3809b11921d0c056816b0e921d1c3048020800b007c3f180d50e8600141b280ad01c2026c3a4874702fd0016045874304da086400287170dae127c07f859b0c160a12014c4d903a100163d6804b011601ec00f80e3020a0de407f81cf01de0014227829d2002114c170802907e20322014c61f10963202002c04f04da086c189804b0116041400f80e301fe01ec06a80ef0e86106420e88c90052001404d4029916e2da4304814b03161a742234005884210743a5861f0052167406180a512d6216c18888bf000a07f471484a684db012c045807b003e038c082837901fe073c3a18ea10126010414d826d013633a4014429b889e0f1c6074297878e4b04410426d81c6106420e8191083e2322094c337088d046e0e3807d87f20cc419780af0889012e025808b0b06024407f807d0096022c094801f0126046c5f1804f04b623241808b170105096e3bb80e1039b1c5c4c8411b81fe01f4025808b0252026c4d4808306060c14136407d8096022c00f80e301aa02c40e582ff06120c2c04181c701361d343a580930b0601f207dc21b0af901f607f80ef012207441c585bf04d21bfa025c0ff00fa012c30580588097012c04d807d003e038c06a874306de03ec14582970536046c3a480ad0e86166c24f8cd10b36127c2ce87431fda0d5c18a808320824abc1fc82430395046e20c81911cb6042c2138357020a0d5410f83eb0b3643cc12d40fb8136046c07187e301fe1d0c19f8021010603ec3d680e102ff22e41e988c881f703bc3ab80c911da23bc47588a3039a233c45a859d0b363e64065817f0cce1994250844f08a21b7c01882e10705008604d80ff01de1d0c1808303060a00843d680fa8043232407f80e102d62074815802105c90cfe04d80e301fe03bc3a18419083a0644464810b084e0d5404180fb0f5a03840b5881d07f640ac1f585350db907265f8804e81f70c74064404b80fa007c07180ff01aa1d0c1b2874d0e96187c5f08805013e03fc30f80d5010603ec027804b020a02c4184846481f71c5c42b8bab1cbe3942010c31d0b3a00842cd407d823601f407d8083003e035404d81d1012203fc3a185bd067e22dc0e48609186d0cfe07380ff0672026c0e8859701c61f8c3a188c9039610741c48f99067e1eb43a480e107a50cfe07180ef01920a5c14e812317a62e3422841c98b76150445b88b90c1203842cd8ad50f5a2c2412540fb83a2024400f80e301fe03540778f990392234c473831906721d5c07d85bb0a8215cc26a8ad50b3e1a4c18a900881f7074404880ff12720c1418182ff01de16f407d887f0e6a09a404943398a4a0dba18cc7490e8e15520e4c2ff03a2007c071809101fe3e64182830301de1bac18c83db052e0ce421281c908a10ce643680fb16590c6618088c9013603bc3a180b30192149425140c980a223bc3ab40b38f5a0c4c0e880ff02d61824137407d83a2007c07180ff01aa03bc3a6874b071617bc43b8f870c3e0e2c08d808300fa02c418580c90b3901f630f804b87120c6200fc01f00fa02cc46481cb0096026c04580ff0c3e0c04041838d25d5012e0e588c90602020c04580ff176a012c05c821918620a12059c01f0e8602cc05882ff0106236c1f6839312ca13040ab806106722084217842d08890ce605980b105fe020c00f839307da1d0c4b28157098212ac36b810501aa) (ReplayFast.packedGroup 6 0xcc01b809b000a1d0c1f9882f103900de006808b00660e94058800501aa03bc3a183650e9a185408280a302de25ac442844302ea077c490803682eb0354058800d00660e9404583650e9a1854082816f01de25ac4428443014600143a181751242066c4ac820d00f6073c04886690be617c40a987231219073e4908805143a073a106c08b01de0c9a0e7c439106e47742ec857b0d7609841af417581aa02c41d2861501de00de01b804e82df02c40b780d5009e0834082416f82de0d9400280a3106e00cc3a187171242077c0ba868100c905d6051800506ca1d0c38b892103be021441b8ea119a22fbc255915f143a386a080c365000a20dc06a80ef0e861dec003871712421f643eb819b05f215ec422806502de25aa051c00d011603541b28033074a038c1a5819101c618543a680b101de1d0c051880d009e0f8c668896b12b2127c44285a104be13ac65c40a38e9a02c407780e3101a0f8c4b58885006d00ce019809b0202072c464800d016203540e787e50d921b2c39287170856022c077874307660eb40ba88070dae25ac24f86eb014616820e7c0d503960e420cfd30b00f506762218104806723240588033000a10ac3a18101106e101c0e580d501de06740bc829d1709067600683390115040601981010009066636580be82f339c43f286cb0e4a211c1d940f192222142034c06f013500ce46480330106370c46480e30066020c1e480b10836072c06a8725075900ce464874300d203c47508033020903c60e580050d1a035405687490e8e39c405888c901c6106c0e580ef020a0d2c176901d01e101a605888c901c6106c0e580050d1a03540778105069601a405687490e8e0bb419d82231ce203c6643896f02f6114c1e58555111e1bac074819e80d3041410c80e311920034045800500661e8c04d83cf11fe0a12019c19301c500363a1800d01e200cc5768ea0806703c400680690066072c576818107ea0fdc6cd403380d200cc02740f181aa1d0c0028069001a3bcc04d80e3010606340ea80f082b7127c66840f181620bfc3a680ef0e8610843118c570642082c0f98ea1009e113c57481790422225c42d400d80d2038c05880050e860d9404d86410322056c0b084af001a308c5618219030100363a1806906ca026c0028641015a064405880e302b6058425780810126020c0ea862315ea03543a180050c821d2434681131586160c41081f101220f1c81580f10cd2113c22682bb030a1ecc0ce800d097615220b0c5b701722c5c36e882101060754401415b8c82174c2ef809100f62bac80788c9116e020a034c00500d204061b28953013501a63a18069000a334406a804f0162040403d823110b2020a080c01f19a2058404940fb8166026a034c0050e8612bc034809b020203ec05885df00f6174c048809302b63a840b0cd4b009d056e2ef807b0ba602442d885b3095e02c4369816105f201940f281990da602c407881cf1242016c0ad4161906e35bc3f086b308fa120425483571ee22322080c0050e86058408080c08487106423e847903ce02ea0e7c04f016203546f18104820312b441b87171d4224840ef81cf0c863d8c2da904505f2409c5e98481020202ea0e7c92103be021441b86bb0d823ab450e87cb1ee62fbc37e4161800a12bc034809b01f740c462880b383da2322046cc39044101b604880299d6a01ea012c38924ae090a010c4b109a641da002c00501fe1d0c010808b039e04140368083004a232405980292082086424f8ea106ca02b4040809b01263e14071808d1ebd032638b87710dad00a60028021011601b40418025119202cc06480ad005200e407f40c9800a008404581cf00da020c01288c90e861c5c36b849f0b3602ce07f80ef0e86182430f809b1042100c071841d02c1009603680830042022c07f8743004a182430f88b7013500960e78743004a1c5c36b849f0042166c045402580da020c3a18021000a03541b280ad013622e445b80e10c1202cc07f865d01161f945ac8024816722dc07f805905ca0cdc048897900ca2cb4058821b01e2236c03d406d8042022c3a180f5119201b41b280ad013605ac06480590165032630480fa80db0354002802101ea2324082826d01fe01b4082826d011603fc3f2872304e6149431080c884e717c402c426d811603fc19c831d04da03263d680ef0e86182430f809b019210344d180e284db03fc077809103a238e20b0c8050e86182429286211036208407083c70f5a0eb414880c8806704140588191045600ca0acc16102090306082804f0162083406a40338162038c1a5833a804303543a1803301360d9401081590181083666b81618e1a024a0accea111922b0c10c8db4804300cc04d836500421d0c0e784ed0e2e3a84818812502ba2eac2548e5f02b208340b0869e82b33a8438b9027040a346c0328159078108367c5820d02c302140b08127078108363ce820d209d05762768717024a05748188ea104da10e421b879d17de37347b98d0708c61f5a136c7170dae3a8413690e71a823e2a136c0890f36094e5f786f882bb40c47508717086a269413a8127078205840ae879d1cfe0194871854d01c9073e00281c7872203520d4c4910125049625686d6806700843a1803307e61ddc410882d0c120c5c05680fb81fe033632e8038806700cc46480210e86)) (q (ReplayFast.packedGroup 6 0x1404181750c8201a20bac083011605bc4648743000a05d4558806882eb3bcc675416f8146001441b903107de18fc51f80148203165c04880a3001a00143a1810101060acc6288189106e0adc29a866919a200cc5c787d705ee1eaa080c091014600340028101119240c40b7807b124a00520b7c57b106e08cc0f3804f0d7a024c74d82b682030c4c1e3800d0e22028c0028837074a0c040b7810100f6079c1c68b6720e20be40098415020e357c0e0416f878e20dc59f857b0c8a1af40f3807b0203326c08240e98e2211f2051c00512a6001404d80a30e2e013c074800d08760bdc0fa88370e8604040ba81368203003404d80a30e2e013c08280e90202001421d82f703ea01ec446808302de18242c1845a820304040ccc09301aa1b0c078c491012103a60498005147a024407480131d360b52074ce9b05b9028e0068743000a20dc07887110136028c074801305ee07d43f0817585661a840b7c083002a04ee03788c881e315e42ae87d681d3013c16e867f006d028e41b89210b12077c0de8b411a22025436c40338e2e122a018c8371046026c464803100661c42018c8c9106e208c04d8031002600ce2bc90ed12f207b2018c83703be11ec1c381ec802b00140068743086a0054018905f077a057c019806504ee0a12019c43500620ef482f80c1106e018c2bd80e9050e004c69582d506aa1adc2e388d6806310d481880a3078a00c402c88d6806315ec41b834f06aa119c234813701e21af200ac743001a001400a90310af610340188083013620dc03d8033022a04dc51e86b70ba62514045413785ee0b5c3ee4115a06215ec21a883720420d5423482550b921af2019d0310af60244334803322a2122a019c031010601ec0828373206215ec41b81370d7a070c0ef846908da00cc08a8b80826f40c421a883701e2119c5c08d83037a047e38b892081e315ec5c787dd09be1c5c3d540a3a06215ec1f78435106e03a414380a3040e0ebc1aa8469022a06f435e40e985ee0b4c3ee40a387de0a1c51e82070d7a11a48104015800a003421a883720be0ef400a82f905ee0a1c695844b06aa11cc0da88d7002628f459a4015886a20dc23e81e503be005400b80b6811b013c01bc4b5012100ce0828435106e07a4009879b04820d5408f8092806310d441b838707da2c6c23c821b04320bdc1438f50801b00143a180b1001a00cc01b803112a6026c1b28101011a0fb409b80a301d203c2051c2b7057a0c7c05140f1826e03c44908105009e08ac06a80930e1a42da09bc19d01a903a61f6883703ce0e4c06384a908f502360188005006600dc4a9809b06ca20dc058874301060bfc0e9808d056e0af4818806505f2028c38b804f020a08ac121833a814720dc6b787e1095246fa046c0b1010600dc01880050066254c04d810101aa0d94006808b0e86023420c80a301d20a6403d40f1906e0b740ef8059037103a641b81e7018e03a400982dd01821af42bd903081d3024c0f3883705ee48bc2bd8255171e45442ec8701009e325c04840c78af20b5435e40a3806e02c40468433086210640418031000a00cc4a9809b06ca20dc06a80ef078e0f9c4b586110a7a028c0f38f13002603060b283be814720dc051801303be02ec23d40a385ee02ec23c408d8e8600140198031006e254c04d836503a602c404182ff01aa003404580ef01460f9c19d896b1ce20cf4073808d00f6300c07481f30dd5023605880d503ce041406084431242059416e808c81470bfc4a9809b0e961d341918c7d0d920662046c439038100c6058803101060bfc0ea80370322038c06a8033001a022c00280ef0e86023404d82b91f5e05fc05687490e8e0cec7388e6501e1023604182ff01c603bc3a6874b031a188c62b8e711222031c4284031806e00cc00280310c120adc15e8fbd00ca086c19a80b902dd00c63a18005006600dc051809b06ca023401880b9066a3f7410d820d088902363a18005006600dc051809b06ca00347de8137011a035429484ab027600f410c854325923a8410f8701039104ee1e28221050a2dbc10c90d2826f3ef42bd8265077204dc2948221050a0b7416a8219040e431a09bc0d519a214ec027800709d21b0c39840318e86001401980370146026c1b280d5001a022c07781750c52216c018808da0820a12018c0d50062125c09b8e77077e0a9c5b7808c826f0eec0af803d02ca08647ee922d1a5609dc863832f027604dc032857705aa1ae2018c0b101de0ef411f83c3054e0b4401e848300622c74027871719a2124c51d41758e86001401980370146026c1b2816f02ea0ef411f83c3054e0b44106c15f007a019417e857b030f12ac29d417582de1d0c0028033006e028c04d836504ca05d47508cd1040a11140af92ef007905d601b809b01c60354006808b016203bc0ba416f8e86001401980370146026c1b280e301aa003404580b101de05bc10d82b51d4209940bac04f000e1b0c58e880d06120c2c1f1896b0b421cc420886eb09de145a051c2b9116d00de019800d011602c4002868d01aa03bc3a180370136028c0718175015a06440c38083039f22dc3048d010c8a086c577910e830f25643a3874905fe061c3118af50fca39c473280bf063216b419286eb111e08bc12280f301d243d20bac033006e026c7d7800482df0a8417a92028147) (ReplayFast.packedGroup 6 0x15ec668895b006106d63ce8c75002615e496787da82f3011c048412f8e863a8404a800d002a1d0c157812f02f2032c66841798e86003400a8095025e024415781cd0116026c0438085024e04dc10c8285008f18540234137810e103c09b8416825f073438b8bab00d204bc6684137834e31ea097c95b21b223d425581a72592035a08fc32b069d032e38b879d21c631d487384c9178902563a18033122a0012019c015000a1d0c01985790196001404a8d0101aa013c3618faf1192047c2048dc30105047e0028251012904561778396812b00140198579002a1d0c04a80cb81121e6c38b87db01ca0bea04ac00501aa013c003809481470e2426040958d8602540e48090812b0254049805901de026c3a6808b0c121eb4439801d8d861f9400e859b03fa2fc426b86ee812b0ac42c18036806700143a180330d461a8404a82b11ec6024c2c180a90122028c1b440a98e2e4b6c75040a381aa013c003900316161f5a04ac00500661a8435186590c1200540068743012a0b3451e905b0146340417a87dd05a60b5c1aa834d0216040426c40a38e86416c00a809b03760b0c1698c94808f035400a80e3001a028c04d40338066011c04ac09501360244304801501c6003400280d501460adc0b78be1101a2d7404183c71192086c0d3910f065e358459b40a381de19a45ae88c9034e2f84041880d078e0f8c4b58885058617cc2f887230fca02a40a9819b0cd6004c03d82cf071204bc19840958116024400a80e3000a0354077882b057234041fe828b119219a420e8bd701060c041778178808f00cc00680050e860254051804719a21634269404780260444680882b0f56032c3ee86ab0ba2126c02340cb85564ad2051c00d000a03540428069009e1b0c3228d010c1220ac1fe88c90116370c2ce80830172308c78a4095801a00cc0458609002a001406a809b012a05bc051801300d2013c00381bb034e032c085807b0e9a03bc04981050e1a37ec00e41018a86045a065c355046e1362051c0050e86003400a8033012a05bc04d860901c6021408880a301960d7c29a81bb034e0d5432486dc8197182406540a3801a04440198005002a026c30480e30146032e0ec818b0382069c5ae88c881471c5c04a816f0afe0d7a04ac06300be2f6a019c609002a00143a182b10c82190c31f8f6317b600ca034c7170d3d00ce04880930136038c74d8be1009e020c10d8ea08063334487390e2802b001404a808b002a00c40348005012a022c00a8f6305f200341588743012219a4019810101d101a600280950116005404982b1036a013c06580318c7e190c3208bda802b025404580a3000a20dc00687431086005408a806908761c4422c84610af243342ab8cd3006101a6002809501161d0c77980950116160c09b8005022a077c04a808b014620dc42180151192003408f801305ee11e403483870105047e09b8743000a04540ef811f012a022c051883710860054464800d011201a4041838721663f2c3248219138e0d4a09bc0d50e86001408a81df023e013c36180950116028c41b809308da04dc35b87e1219a174c380877b03d32e240484137800a025404585790b06040208ac0950116028c00288371086005400687430d7a1aec2bc85d3020220dc35e85790e2215ec23e82f7006102560518005106e00343a18095022a208c04d81370d7a0acc2bc80830e2211ec1ab838d00f600544d988c8826f02543a18005106e045441180a3001a07940ef81e7002a232408f813708761c44230845d147215e4866855700d2020c197820112f104de2cb81e901060acc09b818883d320dc4118068822b00140068609022a191432381e903ce01ec56c8979010507a600281151a020be40068609012a20dc60f848101060e340bacad900f503a641b87e11ade1ac407441158c1202540028837001a1d0c08a81b50e2e248438881df08f60e341c3807b15b2020a08ac095000a00343a18093022a2f4c639807b03d20be40b78175128a026a0f4c10501262f4c639807b008220dc0ba80c506e601a4464843508fa070c096417581060e1c2a8832e822b035402786c30122045408281750ef612420bac83703f63a6c0b7c2b7057a019208ac8370af615e4358871108fa0be40328e9b057902560518005001a1d0c0ba8095022a4b2c04d816f07de0ffc059416f832e4b2c3048065056e2f4c639807b013605bc1c381d5928a020a0b7c0650af62f4c6398597106e05bc21a8459082a104c35f416f97a631cc03d859715b204da08ac74302dd025600681750b2e028c00288370e86075408a869f087a077c08886bd168234442c6857b012a0bc208ac1d5000a20dc0068743022a10ec22b8a38822b07540068175000a20dc3a181150fae1f642bc82f708ce06c666d8012822b1d0c002800d0b2e05d409b8105078e400c0d882f705ae07d408a807b115a23220d8c1750146003400280131c1e06c20eac175078e165c0518005001a1d0c38b810517a631cc03d8015119206c438888ad026f20dc04183870566231444681370c9106c641b85790d7a1adc0d884690b8e0d3a0bac743000a04040438175012206d40278007039306a408241b5800a15e441b87430f361c5c3eb417581aa1b0c08f804e82df065c38b8ea10afe33c2080c1010e86022c0b787fd18a105be045816f1192)))) (q (q (q (ReplayFast.packedGroup 6 0x20405680ef0e26009407182ed00b61eec27385bf1f9e34fc43a84db09aa098c2cf836d23b10096417881a8047006c040802101221d0c002800d06ca026c04980230dba1b5c1058701020a02b44a980e3004a0ae4410920b205605c2012c2ed0f763f3c69f807b09b62274131836d0105008e2cb84a4803b1d0c006801b06ca022400280ad0136008401280910b2e03540408031003a006411d8023005a049c7cb8288805b150c0b84023847604e447983590572088441083b9205608242ba8200803b024c05681050e261d1c3a1801d234200b44178285096e016c071866909ce0bb43dd8ad509b61354304859f116e0284041802306da098a00ec0930e86007436e820b020a02b44a980e324323f3c0b8807b07120f44142401d919204142cb80ad0e86254c071921905da107424b801d016a20841a783c7073d00c605680250b2e09d436c86d70062254c90c839502e100c624b84d3096222dc03c402d9a7e0a12012c091012603547c4804e80430354002800d00360d9404d8021005a02242cb80ad0e8e1d0c01880bf01ca127c012808300ce042c078cbf500f5019e33e8d47092e019a012c08101aa4c2445b80f101c623246a3802481e30414049810b00f6165c0569309116e038c6128fef0692208461185af0956082408740e58126041405687430dba1b5c10580771a8e039c085807b008203c404193091f9e038a05fcd01017e49ac26c40bf8c1231ba018c38f020a006c0498005004219f400680d506ca026c01685970e86019c01880bf0de20394073810b068e043c03d80550082020c078c3730269039633e85d106a217644a99219022e1ab48d040bf98661362033c0770dae442c258852f212500b625984cd015a024c4dd804e8043006c056800d0e860084016806700ee1bcc2e7835480cf024c25989710dae041424f87131a9a0252019c893036100b6010801b000a00341b2809b0e86024c082895301c600cc03b802d00f6042c0338354805b003400d804f015a008406a80ef00820de43898b3b097a12e4016893d025500961d2841d004900ce002800d00360d9404d802112a6353426c823b186a0d343d382d30201008600d800d06ca026c04080d5015a1d1c20c81a70e221e440718021006200960278093015a26ec25e80ef020a0bb403b8171004a01ec1bc845302f607144334031986a1362010c74309661c4407181a7119210642cb80ad012626ec02784cb020a0bb4010810b068e043c03d805506f23d5c04140218b2e106438881a7119202b425980931376013c26581050e26038c018849f00661bcc05f80ed004102fe0828093012b3d4c03d403380ce1be2018c093015a041417684b31376013c36e86d704161bcc1a88357089a0f2404183891f9e01ea00ec0ad01c604141768d0109a61b7410d8083079204c4226401b81aa1d0c0028031001a001c00a801d0066039400d4033803a1d0c00280d50062001c02786c30af2025401986d90dba1f140498105017e160c07840bf81260224361910b0dce325c2598091147a157a019c743000a0054019803101aa245404d874d0e9602540448007009e049c05f8ac3050a13640458615012206ec4068669078e324c1e140bf84161b0c0f88219020a020c0c68131017e022c2c180d781e2024a05fc6c306521b9c05f84b9012502560ac804e80bb3ddc045401d8e8600540198005001a035448a809b0e9a00c4003804f012a006c2bc801d0e021b6451c82a91ca100762bc891501361b0c02e86b701261b0c0f480ef00b2160c2ec808b00f6185400e405d8cfa02445c4809280371d0c0068031009e035402e801a812b013c044812e80bb004c0df81bd06aa087c5f887010c921b6200dc031000a003400380d5009e1b0c019801501c61d0c04a882b0136039400981d9023e1c043e9809302f2232400d907500ba0d5200dc12700361b7406b820706aa041c92383550d7204442d3808e823f026c06a86c30db2049c0e488c9085e41d4157811f026d07260e480e283b3038c0d381d881cb20ac04d804f0d86038c072843f03b323240e4c17901250396415809b009e1b0c071809302f223240e48091097e339441586d901ca0b4c16b81d90f1d039636b8497105603942bd87d509622b0c13e82da81cb1b643ed80e5058e0b2489d81d9878a0d341958ba0812b00c40068007009e00cc00a80d50e86206c04d8095025f04bc04986c301c605e446480a50393136413e9183046e3d2c085810082f30f3c082849101220e9c01a8058825f021421f82cb05b223243ec806f01261c040418c9705a213640484095800e035402780ef0026066c0498095034e2324082870d16761e2c6fd8861061e2c7204ac04f01aa0254380810500ba0d5408892e30121025651c92cf0db100d647f808a80631d0c002800d002a025438b8c63036a00c442b809b025e02140938087020a020c098820b0f1e2c344644031801a1c5c4c88743000a003400a871718c606d40188cd1006a021c01981790dea491c873867f0b8a1ae20bcc08b0e8600140068015012a1c5c63181b5010e026c37d8c3300ce05e41424047844a334201ac743000a003400a80950e2e318c0da857b00ca076401887c7010e04bc04d803319a2256c0488275043a4b0c01a808b0372011c16e4035824a00d2018c717036a021404382fb0fb6) (ReplayFast.packedGroup 6 0x1fb41bd921321221c24913417786fa1fb2065ccd10e2e0a1411d9027040a30cc37c80cb1a0a07620b9c0a91d3a36b40b3c219050905362cd85f10d2a121c27884dd049504c62ce81730be5047637588710b3d03c610a828481c3411c83781288153038401580ad00a602a407f40e181e2014c070877b0ec2206c59181970e761ce41528af700c90456382809281e300ac02980ff010202b4054c0e3020a3e1404940a187f22072029c053014202a2074c0d50d86003407780e90fca185c186830f022902a6078805310560354054915681431d6c41580a081e303c46d6410b94821c2451b40f197ae014a050c81b01420ae2052c6c3005d02865eb875b10563ebc591881b014a33ec0508d00814b20ac6648177118d028615792310e7e12541a0404b80960242029c021014a014c050802b00420294029810b01221d8408e808301e20ff43b08d01102e09ec46140f181161d846f6902b0262127c0f480f082631d8403b86d6823b0fe445b886b1185042e02780931d3605e4050c0771f8d014e0528021005602b407180a1021604141768171020a1d8408e910b036245a439c879f0026232420e83c7081225bc7ac80b1073e014a08ec76120821362085c02103b604c4885811d0832042c0c841318ec23f0426c411d82f21d841c0803f12c648c408e86450b1a0d0208ec761010605fc07140a1814a1d8401580e30042028420c8191083a23240bc835916fa34046f688b7205632b488584ab0e7202d41aa86f107d64962050c08b012602443b080ad039e3f1c3808171020a448c17680a11a7e016c07381310b36167c30480b91bda0f1c228844d023a0d5c0a6807a826304141768761093e13548208ea5196e1eec3308d010ef61ebc03d925302620d2a050c8c9057200740b3920b078e102c204828d1eb2028416e896f044202c462383b71a21073e3b081791a7e073c04181ed0b3618240bfc17f1c4e04120f6c761093e135c26a838112c6041439d82ed25a106c602c88211a02191426c801922b209e40d841db87f2076c56d84d905061f220f4c5d9221612ac39c916921623f049228a3d0ab617420edc3f910dd061e0af8064830b0b7400941798ec2059c080828d2055059e15c882082630e2444e81b3069e19143ba8575227213e40c34125815a09643f480ac8217136411d8d11069a042c08b40a58056059c071404b9d1601ea015c2590fd1008658b813102f2160c010813101fe012c0898bd101c20494027809300560242025c5830262038c05288c9083a2c5c04183c90602035401081d1030a0eb413582710096044a052c131012600843bb80e1024a013c003858301aa1b0c05241d9a0ea0d520e2c303113105b65048b751425049638b876b024a3a742768021162e096c81588211a0605b415482a309b21d9c11f8d07054e28ea0dfc79710c505e601081619b6a232201ec03d02ca1e6209ac1d116b100860bc802082632c5c6d640218b062c5c0df80e3015a020c0988021119104c60898091162e020c056809301c6058432081350bbe0414098871305da071402780770f0212fc0118f8906ea1bb407380d50e86087c1da8354838b2b0c4c8823b038a05fc817844d0da610644d841358122024c0b08b17026a013c0e4ce9b022506fe58b81be838b1b3c24e41bf84b21fc20b0c16102f319043b5891482c32c5c0bc808301c606fc0c881d3016207140b088c9004202b20b0c5df0c8237b43b0902b095e05820e2c2ff0b0602b406a80810676087c006809301223e2402788870e0230fc08241bf82f206442c18b17010602c403d900f012106c6918834082f32c5c6d5406d80da02c20b3c081015a00340acc10502734a7c049413786962af4071404d83ce177c02641359586045c099c23b075d0456390800d01de1cac3fb872c81d3045413582f2815302a409a88c90266013c68087731d3a1c5c105821b05520abc082808301d20c04071813117d502a6099804f1a021dcc320882b1d3a1c5c6688217015208947c541359a021dcc41591a082671b0c3f28d010ee620ac8d08d0111920c0418d8082811f01946f58331011e1d52039c2b702de314417c875f00e61202097c28d0e7d04ae91a8b98807b057c0938d930079049e1498738823f09ec8a084a9066646b2088d15f096100060008152821f0ab4080cfc1050903963c38132803b1e7c00e40bf85ca05aa050cac7002501e62b2901280cf03fc0e8869a8063057c016d12b0509009617f8cc30c5239c44ac85bd1c2a03dc4a640238cd231c200ec2ad0e71006e0ed879c801b1d0c002800d00360d9404d801d0116008c2c1804f0102035405680910bf6024a011c95301c6190404080ad020a024c410871305da2b0c58b81131322006404187bb1c1a1584464902f20560804479816680433834082401d803603540568021012200740278f89012500763a18005001a006c1b2809b0042007404980ad020a1c4c0118645004a254c41080e305da00b41428019099e1b740568081208230d41028cfb0f220f14196853b0ac21eea016d0e70c061b4c142823b186a1aa41044025800a006c1b2809b0046191404080210e860414048809301aa02b43a38749004a1b7424f89530cd202b438980ef01c60bb402d87bb09ce0c642cf8d3f04d2028426d86eb0d961f940fe81f704b9009610580910cd2)) (q (ReplayFast.packedGroup 6 0x47e02c8717011203ee1428887047631a206bc11f0fda026c0778083009e035c071884d016204a43ac8039021e069c07d40d78fda013c08f815f01aa001c361810500b2035a0afc7590072043c25480fb9b220a1205fc0fb16ea02fa057c759015d030e3f680ff02d6026c307808302be030c07f809b02ce0054694416b8fda03fc041809b0226022c30f816b018501f603e808a82d71fb404d80ff0226022c0af816702d505ce4b58fe90aa9059e12689631d4d057e0af87ed0136020c07f808b0c3e030c04580ff013605ac07f809b0c3e03bc6258c19101a0f940b3404981c60124006880882d7005460c41678f5a1c841b788a682c3185456c887282bf1fb40adc04f02ab160c0a8c09103a212220a7c2131425042e037810b0fd505363e386b8829710d41de4129801a2b32093c06f0135047e3f680e0800b00141af4049800a012208ec00503d5046e00281ba823300140db410d800a23d2080c005021902ae00280aa813f001404f409b800a026a07ec00513c903ee0028aaa81d7001450040e1800a03ea057c8370f321f5c3ec8579015d02fe0028a6e817300746ae40af85ee004a03ec00501fe39a404d403f86020bfc4648009016100f603d8373020900e60af8d570079008600e8127099e30d4142400f82421fb2002c00512a600e458b80050072100c0078ded004204a410d9098804300140078021048e02b404580eb01fd003e01080ff020a003406a800f007e03f2007c021011603fc305807d1192035408280b9016203bc32e80af015a03846068151029e1b2436585f10a5613c4162800e815f008405c807d0396071c0028039080620b43b580c9104501f6010808b01fe00e445c8101015e052c07080bf00f90386305869c815f00142018b69088a117c58d4021807200ac0108005112200fc05c876b015e27dc4fd89e913e227ac1838b1d2366056c4fc40af81723d6c05740c98192134c66840af8fd21c545104021800a22444168020807300140578247007102be070816101c203fc06a8101015a041400680ae82030014416876b020103866d580b98172046400283870236001441680e1172e0554565853906b9046e0028403105a420c6cf89948233047405c8083000a20b43b5810111920c0408d80d502320e4208ec0b9000a20b43b581011e05046e002882d1646332493a8b3e82331dac002882d0e2e240466841019a5e001205cc02b015a041407f8119005604040028bb50172100c6f68b170c1216740454119801a02bc06a4101805600e406a800d01fe041407ec0ad015f2ecc049403f800a20b4203877316e604a45de4039805603fc0568039011605c407580ae807300ac0b8802b01fe00fc32e8761015a05ac304803881d7027404940cb8726078406c8148817f00141c984c10eea02fa057c761000a032c09482e501d500fe18b80051bda2cfc257828d007d00ce388803280fb001420188b900fa117c1df80af02be3d745ad812902d503ae08f82ad01d503a638881b2819700141f98031247902a68fc8102814f0dac3f640a18a520d02029c25707321f92010d04707f202845b9912103161112002c02100a6001406580a7015203fc045860b0cba166c2f8849f09d200fa054cdad014f001489180cb004203a4045805301fe182c32e80a9014e07e471a87cc814f032c01080e90116014c07f860b0cba029c1fc859d076202e495b807a81d3029c05480050eb61fa43f6870103f21b5c1be88b70a6a028a053c0cb00a6008407481d3020203bc07180ff011602c4041865d0c160bfc56c91e118fa38e460381ff0be217cc24780a703461d4c44180fc820336ac074c005019602a43ad80530042448c30080ff0116197430585f109d21f3436b849f2365032e00280a900a6008407480cb1b6a05cc46440f581ea2322065c75b224607e43e6828d2216482c75280ca81d31d6c01e80e901ef0a3408040e9a05600b2065c33700c900160a680d50152014c0108005011603fc07180ef019619743058119010603dc027800701d22c742a7819681ef053402980ff0042022c065860b01ee02a208cc08b01fe182c32e80d50232013c00386c301d21a74464814b07f230043964119811603fc30580f78ed631bc66840cb829a02a40298021000a038c06588c91b6a232406a80f7009e001c361872d04e209ac08c80f7009e022c07f87e5061e046c02c83d48237187411a411980b2074207bc1671d39032e07b814d01aa02a40298021000a022c07f80ef0232020c065804f000e0164361809103a22c745f184c50b761cac2618b05038a166c466861d09e9032e02c80ca823303dc05480210ed60fe445b82e50146121207bc14d00a604644648db5029a0354010808b0232072c73888c9015202c40c8805301c603bc3b58313020a04dc0c9901d1852334402c849f012207440be8c4501ee047208cc0a9029a02c4010808b01c6046404181d30c460bfc082822b009e05e43f241198152053406a80b1033a014c0bf8119023505360b980a90f5a00840d881cf0fd21fb45d1837b13f6182c32e814c839f014c52987ed06f627da0d8ca4d0fda0dec4f841978be204c427981c5111105fe3b588b7066e0b94032821b068a1a12065c76b01963a720bcc76b1d3a3344105849f052e2b720b9c05902e6014c0bc852123d905e60b980530fd2) (ReplayFast.packedGroup 6 0x224c02181c3012615bc0334049899244e2004c00902e10096007804f01fe00940458085007f003c04d80830276000c0e9800f001200f601f8104804b003c0aa4003800a003c056808301de026c01e802500de0e9402480910cd2000c0458fe501aa01ac05882ff18960002035c00f0cd202ba001c025001e0124048810500de00f400280ad010603bc04d80930e263854522800306ca035403c816302e60b8c308806b00ba02c417f80f908660cf2035c0910cd601ea001c00f0136020c0488a45000a02b470a80930cd20e94370872100d602c417f87e5000620242f8874309d23f04561400381de026c30c8ac30aaa07c444286cd000612dc24785c30bee03e40a9406b886a01b44c887a10de22b0c14181d88093003c0378025007a01ac00280ad0106026c2c1808b00920d947f14049813604141d280ef009202c417f828118960004336866f017d000639086150dc23f8c3a787510b8217bc3f28361111617cc2f887a1091e066c00088628093026c2c1808b0c2a2ebc0ba40419fc6022a012c005001e02b404180ef013602a406a805901220414024808b01263ba402082ff0502009433980b28083003c04980050092022c05681050e2601ac01e80a900de035404d868d010603bc22480b100a2010403d4049801e041403580050152020406a868d015a03bc04d859701261c4c661813d05d2012469e40b381de02fc04d40259986189c0124041818a0104661813d0c52189c17485ad0e5204b2054c03d00de025e05d9031012e043c05c84a90181025e05d90310062382a01ec005001e02b404180ef0136013c054808b0166024409388c9007a3f94334861501aa3f8c08c87430e9e1d441f385f1015e155427480b1082242c417f853d04ae13da01ec00f0106001405680b3024e2324048804f0126025c0488093015a12fc3828781020a02ec01e8cbf016102ee3b180f6807b40c401e827b029502ce00780a901160014056804f010601bc082809300b202cc04d82ff04560a04625833b086602ea05fc0470dbd02ee04d861501de04647f183e50e9e155411e86108167022c04d80b10012047a057c09b0c2a04641e38c9320bd02a600785830122003c02781c90125008e3c084bf00461bb4073821f045641ac05840979f120352037c00f01c101ae00780ff00de022c035808583a2026c30f800504de02b2037c00f01fe0014056809300d607445ac8169013501b621a809680d7001400780ad012603fc2b7809b1856016202ec38d158a4082028c38d2042013611d8284809315ac4b6400f801e37ba023ce151eea312c2d64011800a004201ec18723ed0016002803d074600141b8803d800a040c01e803fa3f21014041403d800a074c01e8047000a00fc1b883a2807f0124002803d03a6040c041837300f60d5c38b804d119208cc6f982150f3600fa026c0510093001401e81d3024202a41ab8db5140a08cc8108df30f3608ec01fd1390992438a01ec005007e020c01e803f010600141d08049007e0244002835703a601745e9804d009e040c049870d097e01ac59d80d480d7022c04180ef01361eb4037816102be2322026c83703ce41c42ef804d0b4a052400980db0af245cc5cc91ce80bb012401f81d109310126002804900ba020c1d08083000a074c5d7803c80bb053c002804906e2074c5d7837712ee2772024c005007e020c01e803f010600140e980ff0136160c045861f0092002407a403f829e048400240158c1e29d2002c015000a017406b401581ae001401f8167002901763f6805c802b1fb404d808b002a3f8a02ec09b010601740714047906e079c1c69071008e021c11940478e2e1e7400986f921c615e411d84c90fae44e45cc80cf205900160428047007e001406b80c317a6034c03680af03ba01aa057c4ed0e2e177c7ea81e3173201948138ac2810b073401f40478186035c01f8005008e073403681df039a01ae042871717a601ac5f781aa80d7177c38b8b03017e06f41144047818620dc01f84ed000a1c5c06b80af008e01ac818815d1732190c0f28f130176004c3e88bfb21d901b63f6806c80d700fc00280c301ae011c38b89910fda02cc08e40478f3a1c5c37b80470ab20da2023c5df03ce20dc2148a3f017e15e404c926e800b00fc06180050b06011c03580c9022e042c23887ed016203ec04d410b8882336a07dc0e300f619d404540c9818600fc2c1804700d61fb4041810b119101ae33f87170bb2077408484d90ba201ac5e982030282374c80b8195029a1aea023c71717561e74009848d1a362ea45d68717008e1db42588e62808f1c5c02387da817f1c5c75080fb0f9d001601f80d70186160c05f80050fda022c03d81d501350016064876d0cfe021438b8bab0b1a1764214800509621f0438882530db5032633f81df106e1c5c5d585d9000a1aec38880c8817f160c41b87171756004c2468d1b03de0894731403f81ae1fb4041804f007e038c01b809b0b06017201fc0d70fda023406187ed009e020c04d80bf01ae160c045803f023f251403d403f807e2c7406a87591e36164421c80058cfe077c41b85d90212477435d81c10af6062c00240bb890211f421a80ba817f02fc070410b8116026c4d9807a81f7190c58140bf82da042c05f40d781ae016438b8113023e021407d411f82261c5c08f8d1b0509))) (q (q (ReplayFast.packedGroup 6 0x44c027805101aa003404d80ff014a005402c8091009e00f408580fd01260adc0048be280a30054053877b0226041402c8091009e02a4028809301621c348a640a9802a0542053c113008d026e00a80251832022a047c02500aa189c31485ac80e7038c64888c880e30054012800d2009014605a8071021600f441b807300b2014405480ac80ab005407740258136005601280a7002a009402a8176802b005404787e904b213b406487010166301404f40b381662e640704055802a026401280b5018a03ec02a82c11701030e04c80b5086a031407d80f101862e0444980751ec245c41438477078206b400b40cb850a08ec06e40c380c6020c06140a180b213643258019021e02847e0402b99961e846a88012804b009401540038196000a087d041000501ce03980028147028c001410d911a000a085c2b30005040e4b2800281fb25e400140fb9f96000a07cc9a9000503de32f800281eb050c00140f1a166000a076c22d000503ae572800281cb4ac400140e1a08a000a06fd2c90005037616f8002800b00141f440dba262000a06ccd6d0005035e0c0800281a7412400140d1a16a000a067cc510005015602a800281933ef400140c79fde000a062cfcd0005030e7df80028183495c00140bf9b3e000a05ac387000502ce06f8002815f0cbc001409f8662000a04cc3ed0005020e10d800280eb086400140698712000a029c3930005009600a80690fd2009402980750c01014e00180150fd21c040298082810f000c06e84ed1f7a1fd203ac0030e2e0e2405185370eda01d40da408380d2020c3b68c05098100e601c828480eb11047754039800600e4141912b1f7a1d7409740698056000c00a83ed07261304198896501a212ac3b68cd1011d005600a802a80cf000c628928480cb000c0f3822724ae176406581431c164bc202fc2b705aa0a7c1104049a18a311c816403f8ec60072019c00312f2017c6f5402781121e7c0d2401b8006079c03a40158fda005455e8003002a023c3f68357004e0dac00d823103ce1c5c029925700661e6c3ce803f0af61db42bf8cd1031212ac0de80d1205900fe00181e70ad2019465380d9205900ce38b8837006615ec3b687d68067000c38b92570ad241b46e9401b800600543f6836b17a6023c1ab802700ba048c06587e90e02014c92b8b9900ca33445ee84ab01a2055c0a4801b08dd009e00187ed011e0d5c38b8384802b000c04787ed06ae00541be80270e2e014c92b8bd3006606cc04c818f03ba075c8168b9900ca03442558cd08067000c38b92570f3648648718049069d009e001808f0fda00541ab802706fa1c5c0298bd301062e6409580d9029226a409140278006005404787ed06fa03b411d84d8802b000c04787ed06ae005441b82b30066021c38b8053007e01945cc857f0fae06243cd80670f39005604780690fda0d5c0438717004e027c057806b002a1974059843d0f3a401c8718b2114e102ce001871724ae2d0405a84970936395c66890e3035e1efc3e1847e810f000c04787ed06ae367c276897880d3023c3f68357006700cc0438068815f03ac1bf80fc815b1e646ab87dc8153000c038803d106e0bdc17c80a902de01940dc805108da004c14f92a1044101c600182b3106e079c83880a90d7a0adc0b78c5105f201c2054c2d50309027e4fb837f13b5023e01287e8810b04cc56140218006016401082850f42493c00c904105ba491c0884083813e4b3203fcdeb000501be4ba800280db08c4001406b80061c5c964828480cf06f4116402780060e1c5e98717004e03a45d5812280bb000c2768c510e2e014c03280df0fe9005630a8014809b000c1c380f0803b000c00e8711009a2232029c8570005014641b81df05ba06e2023c0030eb21ce4142910b2081010e00181e7072617640a3403f8006018402f81e50802023a007c003095e12b4369800e807b000c41b838700c2079415e8569018e1c42013c003070e495c0658b9912f21b5c2558144804b1c2c533871513f1008e0018387175e4c7a008c003070e017c200923524f9003e03f9102801319640c440058626000e001800f01060e84002800f015a002401280108013003c00180e30106026c00486e1016206443064011800a000c080800f015a026c0c680e3010603bc0048105004605c41768011011601f45668be11eee011c0d084550e86182407281c301721eec16e8b8a8023002400181131322161c5628ac324720a0c1d486d10f1e004439f4025820a1c4c0494023801e026c00180050102009a008c10d06810026007808300060e840078005015a013c004808b00220454007809b0006038c0278005015a02f40488781031a020c0778ca31eea16fc42a81c50fca1b1c42840118116026c00180e301063ddc02c4009801e0014056804f0012160c04881150b2e020c04d868d00222914089401181360014056800301c6020c566874f17c202f43c0818d01de18ac2df866910aa07141918f1900a50026008809b000606340ad807c8007000c007803d001e00fc04880050012000c0e9817100ba0144035808a8013003c001803d000a003c02780250006074c056809b03ce024c3828009012204140b8802304ce0f1c81880bb06ca202a004c0050006074c0078008804b000c0e98025001e03fc0028357015a02ac01f8171086a) (ReplayFast.packedGroup 6 0x104408280930e261ed410790230aca13d436f872b0d961bfc079834304923312008c0070002009400a800b00aa002400180811a7a0f641eb88090b2e024c0828bb30e2614743da400d800200540038003001200340718105010204e2006c001000e003400980c30021004e000800d000e00540048003020a0044040828500ea08ec104827d1e3e1c0400780b52041004600a80251192041400880b500d2038c03d841d079e00f2008c003004a00540088041001a03e42c180848023000c01280151192011400380010006005400488c902260414040805901261c4c5ff8079041e03fc008801500120154012808b00960e6a008c00d016a00cc67780e903ce0184024805e801f30fc071400b8002005406a400380020094003801506c9000600a8025001a01540048003074a041400780e305da004404880130cd2005c0588191026e05ec17380190116002c30a8f750f4217cc2f780010336222c185815280330054004800f01c6005c0c88137020a0bb422683c701ae01d45614017802a009400980170116263c00a8025001a015400b8013011618540018011012219a400780e3074a00641f083e30036144c01585ef0336222c098401b802a002404980170006041405184a500f6309436e4019802a009401a8012802f001c001804f158604fc06e40138006004c3b18e0b019200c2009c00d000602e40b280bb019200b2008c00d002a0094007800300b213642c180dd0506022c11d82392326480a007c025002a000c04c800f0122004405880130cd2005c0458615188a01ec0298aef013d005e00a8013002202c400780910052000a009c00d012e000a008c00d001e000c04c80cb016a031421a905f1702348405b8017020e235a007c003013213642c180f70206151a001c009004a00544648105001e02c4001824f01c5000e00a80251192003c05881cb0022004c00d808b01261f9400e81e700a6000c048805b0ace039c2354003802a232400780b10026004400d808b0126072c3f2801d17a617640018e0b0031007600a8025006e01542158615020a1c8403d83670ace166c02b825f0942088c0df4019802a00340078011002602c400d801d17a617640f380530086000c08487a100ce008400c8075021e02bc269910b0a5e461c39e827f14790086006806302121e8407a90670a02267a00ec009002a003408280930e262f4c06f86d71f16127c25980390129006e00a806d00f63ad400f4013802a003c05888c9020a016404881131e8a01ec00987630eca01fa009c01500a6022c142810f1c0a034a008c0250012005407f80110c1e0332008c025002a002407f80930226022c30f80590269003e0038025002a2324008800f01c604041e7801300363244045401b804a0054464800f008d004e012800d02262e44010400f802a00340088bd3001e008c048801b00261e7c02d80e701d9004e00a800d0046024400d8669011600740098b211869004e0068007016a036c013871101d203b40868893018e004c0418f6103be00ec4cf84770a02033a013c089004e03f406880cf132603ec39e850501c900765e680248037003405a801d01b60132007c00d016a006c01785830266036c007806e8023001c00a8025119202ac00880e3079e01f40048015004a03fc049856f1856044a008c007002a0034004809301fe004407e803f00a20274045405181fa382c257806e804f0034031802680530364014404f93220032022d00501c500de370800d802a0024027803701620414115800d026e01140718781197a301a01bc015020a00940038015001200dc1b2804f0f0200345f380e2806f005401b80510126013c02e84d901223a6c142405d800e01d406f813f247100de004802500aa0054027800d01c6024c3828051017a022c3c088c902360f3c20e90050c4e18a401b855501222f8c25f86710ce6342c3768611057e0eb2028c0150126013c2c181c90121011e07183cf083a03e403d8105007b00540048ffb01c500de0038025002a0d943a18059014201ca006c009002a00dc058804f01261c143c08105045600348b08090801b001c00a8025001a01dc2c18bcd011500e60298064806f00540048093009e1e0401b80d5007217ec0484039800e02d403b80c109b100de003800d00ee00bc0038015004a022c30a8077200d00be05a80bf01d500360038077022600ba004c125000f005401280070e2e00240458bcd001900be06f8284801b002403580068017005401283610115002600a80070e2e160c04881130012038c334800d0162002c03d8087026e221c4d688c8801b0734003400980ba001e00a804f000e00dc00a8025000e0024045800d005e1d64050400d801a3f8a017c015004a001c004808b0c2a046c00a8007011a005401280070012013c01c80d5001a1b0c69480ff004600ba01cc015020a001c00488c9009e00e400a802500aa1c8404586150f5a03fc32e8d2902320a7404983d91cce229a01cc0230162072c5e98015045610ac0cf804301ce0d0a004c015000e013c2c18015006d001e00a8059009e0414003819900720022003c015001200e4003400980aa009400a80590122013c3d688c90012038c1e7841d0226022c0388721020a00f43bd880d200a189c31488a71c5a1f8c0d4403d802a232400480e30226011c0384009802a)) (q (ReplayFast.packedGroup 3 0x414389800f000601540058025001200540088d2901fe01b400683a50892024c08287131a7a330c0c18619000a0a5409e400d802a01ec082800d016223247a2801e80230004003801500060024040801102b2038a008c015001204140088713002500460038001002a009402a800b0012000c089808b00220e9422480811a7a330c7ef8f750306001414782950e5e1cb436487b90a7e232c2b84013800e000400a8055004a002400581130116004408283a50892020469e8cc31eea060c77280048023001c0008015004a0024001800b00aa003405880811192072c40483d71a7a0f64008808b011e39c4313885d0b7e) (ReplayFast.packedGroup 0 0x540018025002201040008007002a000c00480810126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h44 h58 h59 h61 h63 h64 h84 h100 h105 h114 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3102 u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),(R Z4046 u84 84),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,(R u105 Z2313 105)⟩,⟨⟨(R u71 Z309 71),Z3425,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4123,Z1045,Z1045⟩,Z1639,Z2419⟩,⟨⟨Z501,Z3902,Z501,Z501⟩,(R u57 Z1223 57),Z1884,Z2647⟩,⟨⟨(R u6 Z651 6),Z3973,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1398,(R Z2063 u100 100),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z899,(R Z4065 u100 100),Z899,Z899⟩,(R u63 Z1541 63),Z2342⟩,⟨⟨(R u1 Z370 1),Z3517,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4144,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1695,Z2463⟩,⟨⟨Z530,Z3918,Z530,Z530⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1923 6),Z2700⟩,⟨⟨(R u7 Z694 7),(R Z3991 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1426 u84 84),(R (R (R Z2142 u41 41) u58 58) u170 170),Z2845⟩⟩,⟨⟨⟨Z161,(R Z3315 u127 127),Z161,Z161⟩,⟨(R Z947 u84 84),Z4084,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1572,Z2367⟩,⟨⟨Z433,Z3641,Z433,Z433⟩,(R u7 Z1124 7),Z1757,Z2487⟩,⟨⟨Z575,Z3936,Z575,Z575⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1965 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z735,Z4009,Z735,Z735⟩,(R Z1478 u125 125),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2888⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z976 u148 148),(R Z4103 u100 100),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1621,Z2387⟩,⟨⟨Z469,Z3765,Z469,Z469⟩,Z1168,(R Z1822 u164 164),Z2594⟩,⟨⟨Z618,(R Z3955 u100 100),Z618,Z618⟩,Z1380,Z2011,(R u114 Z2784 114)⟩,⟨⟨Z777,Z4028,Z777,Z777⟩,Z1496,Z2265,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z4051 u100 100),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1525,Z2329⟩,⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z4128,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),(R Z2433 u127 127)⟩,⟨⟨Z507,(R Z3906 u84 84),Z507,Z507⟩,(R u57 Z1231 57),Z1895,Z2655⟩,⟨⟨(R u70 Z667 70),Z3979,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R u121 (R u105 Z2100 105) 121),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3303,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z4069,Z905,Z905⟩,Z1546,Z2348⟩,⟨⟨(R u1 Z385 1),Z3524,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z4155,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1718 u50 50),Z2471⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3922,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1938 70),Z2719⟩,⟨⟨(R u7 Z706 7),Z3995,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1433,(R u105 Z2147 105),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3320,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z956,Z4088,Z956,Z956⟩,Z1587,Z2372⟩,⟨⟨Z442,Z3651,Z442,Z442⟩,(R u71 Z1142 71),Z1784,(R u57 Z2505 57)⟩,⟨⟨Z579,Z3943,Z579,Z579⟩,Z1356,(R Z1979 u167 167),Z2757⟩,⟨⟨Z749,(R Z4015 u84 84),Z749,Z749⟩,Z1482,Z2203,Z2894⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3385,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1009,(R Z4108 u100 100),Z1009,Z1009⟩,Z1625,(R u63 Z2394 63)⟩,⟨⟨Z477,Z3811,Z477,Z477⟩,Z1176,Z1852,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3959,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,Z2022,Z2788⟩,⟨⟨Z786,(R Z4033 u84 84),Z786,Z786⟩,Z1502,(R Z2273 u100 100),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z868 u50 50),Z4055,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1530,Z2333⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3472,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4134,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1661 u41 41) u161 161),Z2439⟩,⟨⟨Z519,Z3910,Z519,Z519⟩,Z1237,(R Z1904 u69 69),Z2665⟩,⟨⟨(R u70 Z674 70),Z3983,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,(R u121 (R u105 Z2107 105) 121),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3307,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,Z4074,Z916,Z916⟩,(R u63 Z1552 63),Z2358⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3582,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1102 70),Z4160,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1741 u100 100),Z2476⟩,⟨⟨Z557,Z3928,Z557,Z557⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1946 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z720 71),Z3999,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1453 u61 61) u157 157),Z2154,Z2871⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3327,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z962,Z4093,Z962,Z962⟩,(R (R Z1611 u64 64) u160 160),Z2378⟩,⟨⟨Z450,Z3670,Z450,Z450⟩,(R u71 Z1150 71),(R Z1795 u100 100),(R u114 Z2580 114)⟩,⟨⟨Z599,Z3947,Z599,Z599⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1994 71),Z2768⟩,⟨⟨Z760,Z4019,Z760,Z760⟩,Z1486,(R Z2221 u123 123),Z2901⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3412,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4113,Z1022,Z1022⟩,Z1629,(R u63 Z2399 63)⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,Z1186,Z1866,Z2627⟩,⟨⟨(R u6 Z635 6),Z3963,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1388,Z2033,Z2793⟩,⟨⟨Z792,(R Z4037 u84 84),Z792,Z792⟩,Z1510,(R (R (R Z2297 u41 41) u61 61) u173 173),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3204,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z880 114),Z4060,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1534,Z2337⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3495,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4138,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z526,Z3914,Z526,Z526⟩,Z1275,(R u6 Z1915 6),(R u114 Z2675 114)⟩,⟨⟨Z682,Z3987,Z682,Z682⟩,Z1420,Z2135,Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3311 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4079,Z937,Z937⟩,Z1563,Z2362⟩,⟨⟨Z421,Z3613,Z421,Z421⟩,(R u7 Z1113 7),Z1749,Z2483⟩,⟨⟨Z566,Z3932,Z566,Z566⟩,Z1322,(R u70 Z1951 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4005,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,Z2170,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z968,Z4098,Z968,Z968⟩,Z1616,Z2382⟩,⟨⟨Z459,Z3696,Z459,Z459⟩,(R u71 Z1156 71),Z1803,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z609,Z3951,Z609,Z609⟩,Z1376,(R u71 Z2002 71),(R u114 Z2780 114)⟩,⟨⟨Z769,Z4023,Z769,Z769⟩,Z1491,Z2256,Z2907⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3418,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z4118,Z1037,Z1037⟩,Z1635,Z2410⟩,⟨⟨Z493,Z3896,Z493,Z493⟩,Z1204,Z1879,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3969,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,Z2045,Z2803⟩,⟨⟨(R u1 Z802 1),(R Z4042 u84 84),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R u105 Z2303 105),Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3104 u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z4048,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,(R u105 Z2315 105)⟩,⟨⟨(R u71 Z310 71),Z3427,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4124,Z1048,Z1048⟩,Z1640,(R Z2429 u127 127)⟩,⟨⟨Z503,Z3903,Z503,Z503⟩,(R u57 Z1225 57),Z1886,Z2652⟩,⟨⟨(R u6 Z653 6),Z3974,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1399,(R u121 (R u105 Z2093 105) 121),Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z4066,Z900,Z900⟩,(R u63 Z1543 63),Z2343⟩,⟨⟨(R u1 Z373 1),Z3519,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4145,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,Z2464⟩,⟨⟨Z533,Z3919,Z533,Z533⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1924 6),Z2706⟩,⟨⟨(R u7 Z697 7),(R Z3992 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1427 u84 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2853 u127 127)⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨(R Z949 u84 84),Z4085,(R Z949 u84 84),(R Z949 u84 84)⟩,(R Z1584 u127 127),Z2368⟩,⟨⟨Z434,Z3642,Z434,Z434⟩,(R u7 Z1127 7),Z1760,(R u57 Z2499 57)⟩,⟨⟨Z576,Z3940,Z576,Z576⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1967 7),Z2753⟩,⟨⟨Z739,Z4010,Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2196 u41 41) u59 59) u171 171),Z2889⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z977 u148 148),(R Z4104 u100 100),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1622,(R u63 Z2388 63)⟩,⟨⟨Z471,Z3769,Z471,Z471⟩,Z1170,(R (R Z1823 u44 44) u164 164),Z2597⟩,⟨⟨Z619,(R Z3956 u100 100),Z619,Z619⟩,Z1381,Z2016,(R u114 Z2785 114)⟩,⟨⟨Z778,Z4029,Z778,Z778⟩,Z1497,Z2268,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z4052,Z845,Z845⟩,Z1526,Z2330⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3446,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z4129,Z1057,Z1057⟩,(R u1 Z1653 1),(R Z2434 u127 127)⟩,⟨⟨Z510,Z3907,Z510,Z510⟩,(R u57 Z1232 57),(R Z1900 u69 69),Z2656⟩,⟨⟨(R u70 Z668 70),Z3980,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,(R u121 (R u105 Z2102 105) 121),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3304,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z907,Z4071,Z907,Z907⟩,(R u63 Z1547 63),Z2351⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3546,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,⟨(R u70 Z1097 70),Z4156,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u114 Z1725 114),Z2472⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3923,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1306,(R u70 Z1940 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z709 u143 143),Z3996,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1434,(R u105 Z2148 105),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3321,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,(R Z4090 u100 100),Z957,Z957⟩,Z1601,Z2374⟩,⟨⟨Z443,Z3661,Z443,Z443⟩,(R u71 Z1144 71),Z1786,(R u57 Z2506 57)⟩,⟨⟨Z580,Z3944,Z580,Z580⟩,Z1365,(R u71 Z1988 71),Z2761⟩,⟨⟨Z751,Z4016,Z751,Z751⟩,Z1483,(R u105 Z2207 105),Z2895⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3386,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,(R Z4109 u100 100),Z1013,Z1013⟩,Z1626,Z2395⟩,⟨⟨Z478,Z3813,Z478,Z478⟩,Z1178,Z1860,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3960,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,Z2023,(R u114 Z2790 114)⟩,⟨⟨Z787,(R Z4034 u84 84),Z787,Z787⟩,Z1506,Z2276,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3198,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z870 u50 50),Z4057,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1531,Z2334⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3488,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4135,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2450⟩,⟨⟨Z521,Z3911,Z521,Z521⟩,Z1269,Z1905,Z2666⟩,⟨⟨(R u70 Z676 70),Z3984,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R u121 (R u105 Z2109 105) 121),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3308,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z4075,Z921,Z921⟩,(R u63 Z1553 63),Z2359⟩,⟨⟨(R u65 Z405 65),Z3583,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4162,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2479⟩,⟨⟨Z559,Z3929,Z559,Z559⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1947 70),Z2729⟩,⟨⟨(R u71 Z721 71),Z4000,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1454 u61 61) u157 157),Z2158,Z2875⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3328,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z4094,Z963,Z963⟩,(R (R Z1612 u64 64) u160 160),Z2379⟩,⟨⟨Z453,Z3689,Z453,Z453⟩,(R u71 Z1152 71),(R Z1796 u100 100),(R u114 Z2583 114)⟩,⟨⟨(R Z601 u5 5),Z3948,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1373 u123 123),(R u71 Z1997 71),(R Z2776 u50 50)⟩,⟨⟨Z761,(R Z4020 u100 100),Z761,Z761⟩,Z1487,Z2250,Z2902⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3413,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4114,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1630,(R u63 Z2401 63)⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,Z1191,Z1869,Z2630⟩,⟨⟨(R u6 Z638 6),Z3964,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,Z2034,Z2794⟩,⟨⟨(R u1 Z795 1),(R Z4038 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3205 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z889 114),Z4061,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1535,Z2339⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3498,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z4141,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u105 (R u65 Z1681 65) 105),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z527,(R Z3915 u100 100),Z527,Z527⟩,Z1280,(R u6 Z1918 6),Z2678⟩,⟨⟨Z686,Z3988,Z686,Z686⟩,(R Z1422 u84 84),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3312 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z4080,Z939,Z939⟩,Z1565,Z2363⟩,⟨⟨Z424,Z3632,Z424,Z424⟩,(R u7 Z1116 7),Z1751,Z2484⟩,⟨⟨Z569,Z3933,Z569,Z569⟩,(R (R Z1344 u59 59) u155 155),Z1952,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4006,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u148 148),Z4099,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1617,Z2383⟩,⟨⟨Z460,Z3746,Z460,Z460⟩,Z1158,Z1806,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z610,Z3952,Z610,Z610⟩,Z1377,(R u71 Z2003 71),Z2781⟩,⟨⟨Z771,Z4024,Z771,Z771⟩,Z1492,Z2259,Z2908⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3420,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z4119,Z1039,Z1039⟩,Z1636,Z2412⟩,⟨⟨Z495,Z3897,Z495,Z495⟩,(R Z1210 u84 84),Z1880,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3970,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1393,Z2051,Z2806⟩,⟨⟨(R u1 Z804 1),(R Z4043 u84 84),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R u105 Z2307 105),(R (R Z3099 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3158,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z4049,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,(R u105 Z2320 105)⟩,⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4126,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R Z2431 u127 127)⟩,⟨⟨Z504,Z3904,Z504,Z504⟩,(R u57 Z1226 57),Z1890,Z2653⟩,⟨⟨(R u70 Z661 70),Z3975,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1400,(R u121 (R u105 Z2096 105) 121),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3301,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z4067,Z902,Z902⟩,(R u63 Z1544 63),Z2345⟩,⟨⟨(R u1 Z376 1),Z3521,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z4153,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1704,Z2465⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3920,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1925 6),Z2707⟩,⟨⟨(R u7 Z700 7),Z3993,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,(R u105 Z2144 105),(R Z2854 u127 127)⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨Z952,Z4086,Z952,Z952⟩,(R Z1585 u127 127),Z2369⟩,⟨⟨Z437,Z3644,Z437,Z437⟩,(R Z1132 u151 151),Z1763,(R u57 Z2502 57)⟩,⟨⟨Z577,Z3941,Z577,Z577⟩,Z1353,(R u7 Z1971 7),Z2755⟩,⟨⟨Z745,Z4011,Z745,Z745⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2198 105),Z2890⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,(R Z4105 u100 100),Z1004,Z1004⟩,Z1623,(R u63 Z2390 63)⟩,⟨⟨Z472,Z3773,Z472,Z472⟩,Z1172,(R (R Z1824 u44 44) u164 164),Z2610⟩,⟨⟨Z622,Z3957,Z622,Z622⟩,Z1382,Z2017,(R u114 Z2786 114)⟩,⟨⟨Z781,Z4030,Z781,Z781⟩,Z1499,(R Z2270 u100 100),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z4053,Z847,Z847⟩,Z1528,Z2331⟩,⟨⟨Z315,Z3469,Z315,Z315⟩,⟨(R u6 Z1063 6),Z4130,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1656 1),Z2435⟩,⟨⟨Z512,Z3908,Z512,Z512⟩,(R u57 Z1234 57),(R Z1901 u69 69),Z2657⟩,⟨⟨(R u70 Z670 70),(R Z3981 u84 84),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1407,(R u121 (R u105 Z2104 105) 121),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3305,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z909,Z4072,Z909,Z909⟩,(R u63 Z1549 63),Z2356⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z4158,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u114 Z1727 114),Z2473⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3924,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1309,(R u70 Z1941 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z714 71),Z3997,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1450 u61 61) u157 157),(R u105 Z2150 105),Z2859⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3323,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z958,Z4091,Z958,Z958⟩,(R (R Z1609 u64 64) u160 160),Z2376⟩,⟨⟨Z446,Z3665,Z446,Z446⟩,(R u71 Z1146 71),Z1789,(R Z2511 u50 50)⟩,⟨⟨Z590,(R Z3945 u84 84),Z590,Z590⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1991 71),Z2762⟩,⟨⟨Z755,Z4017,Z755,Z755⟩,Z1484,(R u105 Z2209 105),Z2896⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3388,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1015,(R Z4110 u100 100),Z1015,Z1015⟩,Z1627,(R u63 Z2396 63)⟩,⟨⟨Z480,Z3816,Z480,Z480⟩,Z1181,Z1863,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z631 u69 69),Z3961,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1386,Z2025,(R u114 Z2791 114)⟩,⟨⟨Z789,(R Z4035 u84 84),Z789,Z789⟩,Z1508,Z2280,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z4058,Z876,Z876⟩,Z1532,Z2335⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3489,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4136,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z522,Z3912,Z522,Z522⟩,Z1272,(R u6 Z1909 6),Z2667⟩,⟨⟨(R u70 Z677 70),Z3985,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,(R u105 Z2112 105),Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3309,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z4077,Z924,Z924⟩,Z1561,Z2360⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3587,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1105,Z4163,Z1105,Z1105⟩,Z1747,Z2480⟩,⟨⟨Z560,Z3930,Z560,Z560⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1949 70),Z2730⟩,⟨⟨(R u71 Z723 71),Z4003,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,Z2161,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3351,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z964,Z4096,Z964,Z964⟩,(R (R Z1613 u64 64) u160 160),Z2380⟩,⟨⟨Z454,Z3690,Z454,Z454⟩,(R u71 Z1153 71),Z1800,(R u114 Z2586 114)⟩,⟨⟨(R Z602 u5 5),Z3949,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1999 71),(R Z2778 u50 50)⟩,⟨⟨Z763,Z4021,Z763,Z763⟩,Z1488,Z2252,Z2905⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3415,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4115,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1632,Z2404⟩,⟨⟨Z487,Z3866,Z487,Z487⟩,Z1193,(R Z1874 u5 5),Z2639⟩,⟨⟨(R u6 Z641 6),Z3967,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1390,Z2039,(R u114 Z2796 114)⟩,⟨⟨(R u1 Z798 1),(R Z4039 u84 84),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R (R (R Z2301 u41 41) u61 61) u173 173),Z3096⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3206 u122 122) u125 125),Z35,Z35⟩,⟨(R Z892 u84 84),Z4063,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u63 Z1538 63),Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3501,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z4142,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u105 (R u65 Z1684 65) 105),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z528,(R Z3916 u100 100),Z528,Z528⟩,Z1283,(R u6 Z1920 6),(R u114 Z2684 114)⟩,⟨⟨(R u7 Z688 7),Z3989,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1423 u84 84),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3313 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z4081,Z942,Z942⟩,Z1566,Z2365⟩,⟨⟨Z425,Z3633,Z425,Z425⟩,(R u7 Z1118 7),Z1752,Z2485⟩,⟨⟨Z572,Z3934,Z572,Z572⟩,(R (R Z1345 u59 59) u155 155),Z1958,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z730 71),Z4007,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z974 u148 148),Z4100,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1619,(R u63 Z2385 63)⟩,⟨⟨Z463,Z3754,Z463,Z463⟩,Z1163,Z1811,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z612,Z3953,Z612,Z612⟩,Z1378,(R u71 Z2004 71),Z2782⟩,⟨⟨Z772,Z4026,Z772,Z772⟩,Z1493,Z2261,Z2909⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3422,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z4120,Z1041,Z1041⟩,Z1637,Z2413⟩,⟨⟨Z496,Z3900,Z496,Z496⟩,(R Z1212 u84 84),Z1881,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3971,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1394,(R Z2059 u100 100),Z2807⟩,⟨⟨(R u1 Z806 1),(R Z4044 u84 84),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,(R u105 Z2309 105),(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3178,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z4050,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4127,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),(R Z2432 u127 127)⟩,⟨⟨Z506,(R Z3905 u84 84),Z506,Z506⟩,(R u57 Z1229 57),Z1892,Z2654⟩,⟨⟨(R u70 Z664 70),Z3976,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R u121 (R u105 Z2098 105) 121),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3302,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z903,Z4068,Z903,Z903⟩,Z1545,Z2346⟩,⟨⟨(R u1 Z379 1),Z3522,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z4154,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1716 u50 50),Z2468⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3921,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1935 70),Z2710⟩,⟨⟨(R u7 Z701 7),Z3994,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,(R u105 Z2145 105),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3319,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z953,Z4087,Z953,Z953⟩,(R Z1586 u127 127),Z2371⟩,⟨⟨Z440,Z3645,Z440,Z440⟩,(R u71 Z1139 71),Z1769,(R u57 Z2503 57)⟩,⟨⟨Z578,Z3942,Z578,Z578⟩,Z1354,(R u7 Z1973 7),Z2756⟩,⟨⟨Z746,Z4012,Z746,Z746⟩,Z1481,(R u105 Z2200 105),Z2893⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3384,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1006,(R Z4107 u100 100),Z1006,Z1006⟩,Z1624,(R u63 Z2392 63)⟩,⟨⟨Z474,Z3810,Z474,Z474⟩,Z1174,(R (R Z1825 u44 44) u164 164),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z625,Z3958,Z625,Z625⟩,Z1383,Z2019,Z2787⟩,⟨⟨Z784,(R Z4032 u84 84),Z784,Z784⟩,Z1500,(R Z2271 u100 100),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z4054,Z856,Z856⟩,Z1529,Z2332⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3470,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z4132,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1659 1),Z2437⟩,⟨⟨Z516,Z3909,Z516,Z516⟩,(R u57 Z1235 57),(R Z1903 u69 69),Z2664⟩,⟨⟨(R u70 Z673 70),(R Z3982 u84 84),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1408,(R u121 (R u105 Z2106 105) 121),(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z88,Z3306,Z88,Z88⟩,⟨Z913,Z4073,Z913,Z913⟩,(R u63 Z1550 63),Z2357⟩,⟨⟨(R u65 Z399 65),Z3553,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z4159,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u114 Z1736 114),Z2474⟩,⟨⟨Z556,Z3927,Z556,Z556⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1944 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z717 71),Z3998,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1451 u61 61) u157 157),(R u105 Z2152 105),Z2863⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3325,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z960,Z4092,Z960,Z960⟩,(R (R Z1610 u64 64) u160 160),Z2377⟩,⟨⟨Z448,Z3666,Z448,Z448⟩,(R u71 Z1148 71),(R Z1794 u100 100),(R u114 Z2579 114)⟩,⟨⟨Z596,(R Z3946 u84 84),Z596,Z596⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1993 71),Z2767⟩,⟨⟨Z758,Z4018,Z758,Z758⟩,Z1485,(R u105 Z2211 105),Z2899⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3390,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1019,(R Z4111 u100 100),Z1019,Z1019⟩,Z1628,(R u63 Z2398 63)⟩,⟨⟨Z481,Z3817,Z481,Z481⟩,Z1184,Z1864,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z633,Z3962,Z633,Z633⟩,Z1387,Z2028,(R u114 Z2792 114)⟩,⟨⟨Z790,(R (R Z4036 u84 84) u100 100),Z790,Z790⟩,Z1509,Z2285,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3200,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z878 114),Z4059,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1533,Z2336⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3491,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4137,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u105 (R u65 Z1675 65) 105),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z524,Z3913,Z524,Z524⟩,Z1274,(R u6 Z1912 6),(R u114 Z2674 114)⟩,⟨⟨(R u70 Z679 70),Z3986,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,Z2117,Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3310,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R Z4078 u100 100),Z935,Z935⟩,Z1562,Z2361⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3602,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1110,Z4165,Z1110,Z1110⟩,Z1748,Z2482⟩,⟨⟨Z565,Z3931,Z565,Z565⟩,(R Z1321 u122 122),(R u70 Z1950 70),Z2736⟩,⟨⟨(R u71 Z726 71),Z4004,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R Z2169 u122 122),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3359,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z966,Z4097,Z966,Z966⟩,Z1615,Z2381⟩,⟨⟨Z457,Z3694,Z457,Z457⟩,(R u71 Z1155 71),Z1802,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z607,Z3950,Z607,Z607⟩,Z1375,(R u71 Z2000 71),(R Z2779 u50 50)⟩,⟨⟨Z766,Z4022,Z766,Z766⟩,Z1490,Z2255,Z2906⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3417,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z4117,Z1035,Z1035⟩,Z1634,Z2409⟩,⟨⟨Z490,Z3868,Z490,Z490⟩,Z1198,(R Z1875 u5 5),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3968,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1391,Z2040,(R u114 Z2797 114)⟩,⟨⟨(R u1 Z800 1),(R Z4040 u84 84),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,(R (R (R Z2302 u41 41) u61 61) u173 173),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z4064,Z898,Z898⟩,Z1540,Z2341⟩,⟨⟨Z368,Z3505,Z368,Z368⟩,⟨(R Z1079 u150 150),Z4143,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1693,Z2462⟩,⟨⟨Z529,Z3917,Z529,Z529⟩,Z1286,(R u6 Z1921 6),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨(R u7 Z691 7),Z3990,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1425 u84 84),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3314 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u84 84),Z4082,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1571,Z2366⟩,⟨⟨Z431,Z3635,Z431,Z431⟩,(R u7 Z1122 7),Z1754,Z2486⟩,⟨⟨Z574,Z3935,Z574,Z574⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1962 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4008,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2887⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z975 u148 148),(R Z4102 u100 100),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1620,Z2386⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,Z1164,(R (R Z1820 u44 44) u164 164),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z616,Z3954,Z616,Z616⟩,Z1379,Z2005,Z2783⟩,⟨⟨Z775,Z4027,Z775,Z775⟩,Z1494,Z2262,Z2910⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4121,Z1043,Z1043⟩,Z1638,Z2415⟩,⟨⟨Z500,Z3901,Z500,Z500⟩,(R u57 Z1220 57),Z1883,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3972,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,(R Z2060 u100 100),(R u63 Z2808 63)⟩,⟨⟨(R u1 Z808 1),(R Z4045 u84 84),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1518,Z2311,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
