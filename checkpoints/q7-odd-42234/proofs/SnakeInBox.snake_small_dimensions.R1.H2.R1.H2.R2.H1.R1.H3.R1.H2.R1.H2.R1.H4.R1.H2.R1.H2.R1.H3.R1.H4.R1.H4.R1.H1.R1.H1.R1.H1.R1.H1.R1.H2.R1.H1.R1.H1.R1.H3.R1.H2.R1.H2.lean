import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2473894 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 132507192107241) (lf 548871) (lf 548871)) (node (lf 819750800901554310) (lf 15302008932) (lf 819750800901554310) (lf 819750800901554310)) (lf 860289795624386718) (lf 68725718605853)) (node (node (lf 1187857) (lf 16980353213) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (lf 1026937276495052932) (lf 53332622835744)) (node (node (lf 2066179465188917542920) (lf 3162419) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 1499191) (lf 136355548954736) (lf 1499191) (lf 1499191)) (lf 7315628109) (lf 128108608413863)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 50583239802900) (lf 62129722662957))) (node (node (node (lf 73733) (lf 141303419314385) (lf 73733) (lf 73733)) (node (lf 468405150793646116) (lf 14227767320) (lf 468405150793646116) (lf 468405150793646116)) (lf 106115691323553) (lf 121510733455517)) (node (node (lf 3025491222364862709779) (lf 1157563658807279808) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 16040452263) (lf 15301640264) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 123709890896033)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 6376005711) (lf 8121032807)) (node (node (lf 864779649745649808) (lf 12214919222) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187741) (lf 51682885648454) (lf 139104396091621))) (node (node (node (lf 237585) (lf 991288) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 119858847760436) (lf 102815948431523) (lf 102815948431523)) (lf 9445602263833815416992) (lf 53332690001999)) (node (node (lf 83418980840616371656237060) (lf 3162383) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132504104607917) (lf 123159664394326) (lf 132504104607917) (lf 132504104607917)) (lf 468418346611163144) (lf 7181459523)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 8120639541) (lf 1712209) (lf 1117024664621465828)) (node (node (lf 93469629776035) (lf 15301927012) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697948) (lf 136904298930389) (lf 62129856929839))) (node (node (node (lf 647185) (lf 1925307) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 126456051843126) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 123710025162959)) (node (node (lf 47832447049751) (lf 3211553) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834789) (lf 128657893703776) (lf 33538661834789) (lf 33538661834789)) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 1080987069898670224) (lf 495454789460115498)) (node (node (lf 1026919682161262724) (lf 12215001142) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 4228341815) (lf 14967087323) (lf 131407411994831)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363561) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3825524773) (lf 15704662122) (lf 3825524773) (lf 3825524773)) (lf 292768064666533936) (lf 68725987057741)) (node (node (lf 663569) (lf 141304224751841) (lf 663569) (lf 663569)) (node (lf 3154468903) (lf 119859653066816) (lf 3154468903) (lf 3154468903)) (lf 43435608825923) (lf 141302345490653)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (lf 279253966913945622) (lf 14832738507) (lf 127558852591782)) (node (node (lf 53328528793625) (lf 16644087928) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860077) (lf 121510599237829) (lf 68726792429613))) (node (node (node (lf 1220741) (lf 9445818464107210014896) (lf 1220741) (lf 1220741)) (node (lf 468405150793629704) (lf 15301640216) (lf 468405150793629704) (lf 468405150793629704)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 84672462880915) (lf 3195139) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719405) (lf 16643981384) (lf 3288719405) (lf 3288719405)) (lf 963883583311200390) (lf 8302034753247350751392)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 4058707078566841499718) (lf 7584161893)) (node (node (lf 1335331) (lf 12886007872) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 423386199232135190) (lf 139104396091565))) (node (node (node (lf 1286289) (lf 141303956185273) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 6510338079)) (node (node (lf 117110136348821) (lf 3293455) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564863632) (lf 131955757547606) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 50033081278531) (lf 59930162520133)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 53331750395977) (lf 136355549880548)) (node (node (lf 6778298403) (lf 15704580202) (lf 6778298403) (lf 6778298403)) (lf 1564735) (lf 136354476007636) (lf 7584210991))) (node (node (node (lf 647215) (lf 68726792364093) (lf 647215) (lf 647215)) (node (lf 3984766962290204688420) (lf 138550679928886) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 55530505183301) (lf 1008928926708973774)) (node (node (lf 100615985488019) (lf 3227941) (lf 100615985488019) (lf 100615985488019)) (node (lf 252230719546621972) (lf 126459138850916) (lf 252230719546621972) (lf 252230719546621972)) (lf 1053955576194228418) (lf 129757741613220)) (node (node (lf 6375596055) (lf 14228168788) (lf 6375596055) (lf 6375596055)) (lf 279256166205636634) (lf 5704933443) (lf 1941613)) (node (node (lf 3691307043) (lf 12886089792) (lf 3691307043) (lf 3691307043)) (lf 4228309023) (lf 14967070875) (lf 1080995317913600174)))) (node (node (node (node (lf 1204359) (lf 141303419363505) (lf 1204359) (lf 1204359)) (node (lf 3288653833) (lf 16644186232) (lf 3288653833) (lf 3288653833)) (lf 292766964886405152) (lf 105180088500219139439820828)) (node (node (lf 1204243) (lf 141304224555201) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 128655746220096) (lf 11879702699) (lf 11879702699)) (lf 56630151028807) (lf 123710025179297)) (node (node (lf 32437673615379) (lf 3342661) (lf 32437673615379) (lf 32437673615379)) (lf 105015777091751) (lf 15906513101) (lf 62129454243941)) (node (node (lf 53330676293657) (lf 1187847) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311925) (lf 120960776315076) (lf 110016824881924623227781164))) (node (node (node (lf 73735) (lf 9445818463007429755056) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 16643981336) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 8265136760400524181660)) (node (node (lf 46732801122323) (lf 3293443) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362477613) (lf 123159530176596) (lf 4362477613) (lf 4362477613)) (lf 44535120453701) (lf 9445746396616225063072)) (node (node (lf 2214830107) (lf 3162467) (lf 2214830107) (lf 2214830107)) (lf 66524816023607) (lf 16040730831) (lf 66528037642313)) (node (node (lf 2886000675) (lf 14228185172) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 122609976533143) (lf 9298240007368016167084))) (node (node (node (lf 1417349) (lf 140754200363192) (lf 1417349) (lf 1417349)) (node (lf 1053944579064422562) (lf 102266795671606) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644392003) (lf 6376087631)) (node (node (lf 1237015) (lf 3162391) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 125358956118106) (lf 3557187603) (lf 3557187603)) (lf 12175256455500821782594) (lf 486445941139456068)) (node (node (lf 12684894365) (lf 1089560) (lf 12684894365) (lf 12684894365)) (lf 136902151184567) (lf 101553310987325458780586000) (lf 59930565173323)) (node (node (lf 55528894341157) (lf 16644104312) (lf 55528894341157) (lf 55528894341157)) (lf 4362592315) (lf 51133398212635) (lf 7449960495))) (node (node (node (lf 1695889) (lf 68726725247036) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 117660227125306) (lf 15906218155) (lf 15906218155)) (lf 97926681079912863791333380) (lf 1004422578034032798)) (node (node (lf 819742003734659206) (lf 3309863) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447573) (lf 138553766936676) (lf 103916265447573) (lf 103916265447573)) (lf 5167996997) (lf 495453140528414790)) (node (node (lf 10805829783) (lf 14630821978) (lf 10805829783) (lf 10805829783)) (lf 12819341499) (lf 5839151123) (lf 62129722712109)) (node (node (lf 6912663591) (lf 14228267092) (lf 6912663591) (lf 6912663591)) (lf 106115691372719) (lf 53332555817045) (lf 62129722695761)))) (node (node (node (node (lf 1597587) (lf 132507057856689) (lf 1597587) (lf 1597587)) (node (lf 3288637449) (lf 12214255640) (lf 3288637449) (lf 3288637449)) (lf 141300197744829) (lf 139103322218715)) (node (node (lf 5570207763) (lf 141303419248833) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 14227767368) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 123709890961617)) (node (node (lf 10404368998033204142098) (lf 3342663) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168998) (lf 8707854109071898132676) (lf 66528037642343)) (node (node (lf 106113677910173) (lf 1105944) (lf 106113677910173) (lf 106113677910173)) (lf 68723570810909) (lf 990910679573102740) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 6577340466) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 105565196386356) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 1826911)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191824) (lf 131955623329876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 468418346611163204) (lf 6778806307)) (node (node (lf 2214830101) (lf 3342701) (lf 2214830101) (lf 2214830101)) (lf 4362543157) (lf 14966972615) (lf 132506789404901)) (node (node (lf 3615787041520735256611) (lf 14630838362) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100905971885) (lf 122060220711062) (lf 1957999))) (node (node (node (lf 1679533) (lf 2072811) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 117659958689846) (lf 4094009387) (lf 4094009387)) (lf 13624729795) (lf 105784551419033653416149022)) (node (node (lf 47830836387863) (lf 3195163) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 136354072559706) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 486445941139210276)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 136352328261814) (lf 132506252353743) (lf 495455339820105802)) (node (node (lf 125906229436579) (lf 1187864) (lf 125906229436579) (lf 125906229436579)) (lf 4362592303) (lf 423388948615217178) (lf 132507192090831))) (node (node (node (lf 1433759) (lf 17249050845) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 126456320278586) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 53332555735073)) (node (node (lf 18143619768341) (lf 3260715) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366442524820) (lf 138553901154406) (lf 103366442524820) (lf 103366442524820)) (lf 6241787981) (lf 495453140528185382)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 51132995625029) (lf 68726792478797)) (node (node (lf 100617059360931) (lf 14630920282) (lf 100617059360931) (lf 100617059360931)) (lf 864796144299327662) (lf 51133398294605) (lf 4169459615997977296944))))) (node (node (node (node (node (lf 286739) (lf 141303419363565) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 15435874321) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1581121) (lf 53332555767885)) (node (node (lf 139273) (lf 141304224653533) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 12885491776) (lf 3288719403) (lf 3288719403)) (lf 8412670172895966150788) (lf 53332488618016)) (node (node (lf 144128933447761928) (lf 3277107) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 31339772698647) (lf 138554572243056) (lf 31339772698647) (lf 31339772698647)) (lf 3984911095072614334532) (lf 131407143297191)) (node (node (lf 8191210140627843104918) (lf 16107044869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 46734747664404) (lf 68727060930637))) (node (node (node (lf 172037) (lf 141303419314353) (lf 172037) (lf 172037)) (node (lf 468400752076029960) (lf 14362001432) (lf 468400752076029960) (lf 468400752076029960)) (lf 141300197744817) (lf 123709890928845)) (node (node (lf 10134659219) (lf 1157561459784024256) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 15435874376) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 141302345441489)) (node (node (lf 120407060603027) (lf 3178833) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 5302214727) (lf 7047274569)) (node (node (lf 1008894837821505680) (lf 12482723847) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139101174472891) (lf 51682885648406) (lf 132507057823949))) (node (node (node (lf 368657) (lf 8121024568) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 123157382692916) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 6510338135)) (node (node (lf 99516339626131) (lf 3211535) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912544912) (lf 125358687682646) (lf 864788446912544912) (lf 864788446912544912)) (lf 468418346611146760) (lf 7181459491)) (node (node (lf 6241624093) (lf 57349) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 53331750412361) (lf 131957033582820)) (node (node (lf 1351717) (lf 15435874311) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 123159866687700) (lf 7584211047))) (node (node (node (lf 385031) (lf 1794235) (lf 385031) (lf 385031)) (node (lf 4094009381) (lf 128655075131446) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 123710025162911)) (node (node (lf 84022336846697872777953286) (lf 3244321) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661834773) (lf 131956428636256) (lf 33538661834773) (lf 33538661834773)) (lf 129206509461699) (lf 129757943210180)) (node (node (lf 2080595991) (lf 589829) (lf 2080595991) (lf 2080595991)) (lf 33539064422427) (lf 1080987069898653840) (lf 15906726091)) (node (node (lf 1026919682631049348) (lf 12482723857) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4228341807) (lf 14832853195) (lf 131407411994799)))) (node (node (node (node (lf 1204357) (lf 132507192074449) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 16107044881) (lf 2617548809) (lf 2617548809)) (lf 292768064666533920) (lf 68725987057693)) (node (node (lf 1319057) (lf 141304224751809) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 123158187999296) (lf 4228243499) (lf 4228243499)) (lf 47833655337027) (lf 123710025212065)) (node (node (lf 252219172996677640) (lf 3178821) (lf 252219172996677640) (lf 252219172996677640)) (lf 252231819058266134) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 35736342732825) (lf 16912449541) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 121510599237781) (lf 110016382146554406048989228))) (node (node (node (lf 1351813) (lf 8892402629997261095088) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 15435874328) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 139103322218653)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 16912449608) (lf 62125695688749) (lf 62125695688749)) (lf 1035941177349128326) (lf 9445746397716005191840)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136309) (lf 14027448523) (lf 66527500738633)) (node (node (lf 2617548835) (lf 589831) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 122610110881991) (lf 139104127590605))) (node (node (node (lf 1417361) (lf 141303956054201) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 131953475846196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644342851) (lf 52232909938767)) (node (node (lf 810733704834072708) (lf 3178773) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 136353804124246) (lf 3691421747) (lf 3691421747)) (lf 58829174300739) (lf 59930162520101)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 8120639513) (lf 62127843418185) (lf 1925227)) (node (node (lf 3557138469) (lf 16107044871) (lf 3557138469) (lf 3557138469)) (lf 35738356244535) (lf 1794139) (lf 7449960551))) (node (node (node (lf 9961593105864873607174) (lf 8389492828) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 105565599039546) (lf 11879686315) (lf 11879686315)) (lf 55531042054213) (lf 1008928926708973726)) (node (node (lf 118208171532435) (lf 3309861) (lf 118208171532435) (lf 118208171532435)) (node (lf 270245118056103956) (lf 128658162139236) (lf 270245118056103956) (lf 270245118056103956)) (lf 1053962173398221003) (lf 1062977070777794724)) (node (node (lf 6375858207) (lf 14362001413) (lf 6375858207) (lf 6375858207)) (lf 279256166205571098) (lf 5704933395) (lf 62129722712165)) (node (node (lf 6912532515) (lf 589841) (lf 6912532515) (lf 6912532515)) (lf 106115691405495) (lf 14698504347) (lf 1080995317645164718)))) (node (node (node (node (lf 1335431) (lf 132507191877809) (lf 1335431) (lf 1335431)) (node (lf 7046832167) (lf 16912449553) (lf 7046832167) (lf 7046832167)) (lf 106115691421881) (lf 105181121517887267174711324)) (node (node (lf 1543675923) (lf 141303956250849) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 131954281152576) (lf 11879702695) (lf 11879702695)) (lf 56630687899719) (lf 141302345490641)) (node (node (lf 50031738740763) (lf 3162439) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091735) (lf 14832738501) (lf 66527500755045)) (node (node (lf 87045020344130017658339344) (lf 1105937) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311917) (lf 120960776315028) (lf 132507057873125))) (node (node (node (lf 188423) (lf 811091) (lf 188423) (lf 188423)) (node (lf 32438747488291) (lf 16912449560) (lf 32438747488291) (lf 32438747488291)) (lf 141300197695665) (lf 9298167940976811278492)) (node (node (lf 29139004497941) (lf 3326211) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583703085) (lf 125358553464916) (lf 7583703085) (lf 7583703085)) (lf 57729259987013) (lf 6913040483)) (node (node (lf 1946378261) (lf 3228003) (lf 1946378261) (lf 1946378261)) (lf 3825655833) (lf 13893198023) (lf 8121098345)) (node (node (lf 3422871587) (lf 14362001415) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 122060287959238) (lf 9298240007368015970476))) (node (node (node (lf 1679493) (lf 140754200232120) (lf 1679493) (lf 1679493)) (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (lf 3615931174303144902723) (lf 6376087583)) (node (node (lf 30238247673875) (lf 3211543) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 126458467762266) (lf 3959873587) (lf 3959873587)) (lf 12175328513094859710530) (lf 486445941139456036)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 101553901283135817486237712) (lf 59930565173291)) (node (node (lf 88255274414894044026257412) (lf 16912449543) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356211759) (lf 50033349713947) (lf 7449927759))) (node (node (node (lf 1302663) (lf 68726725247036) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 119859250413626) (lf 11879686309) (lf 11879686309)) (lf 97926681115943859833552900) (lf 1843297)) (node (node (lf 963857191810515078) (lf 3162411) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973625493) (lf 128658296356966) (lf 101716973625493) (lf 101716973625493)) (lf 6241755211) (lf 495453140528414758)) (node (node (lf 12819112095) (lf 15033171973) (lf 12819112095) (lf 12819112095)) (lf 12819325099) (lf 6107586627) (lf 68726792478821)) (node (node (lf 56628540137507) (lf 14362001425) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372703) (lf 53332555817037) (lf 62129722499121)))) (node (node (node (node (lf 1597603) (lf 141303419347153) (lf 1597603) (lf 1597603)) (node (lf 7046832165) (lf 12482723864) (lf 7046832165) (lf 7046832165)) (lf 106115691389105) (lf 123709890977949)) (node (node (lf 1812127763) (lf 1157563659344281824) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 14362001480) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 141302345474265)) (node (node (lf 87421711769747) (lf 3162443) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168982) (lf 1695823) (lf 62129454243913)) (node (node (lf 123705863954589) (lf 12080021511) (lf 123705863954589) (lf 123705863954589)) (lf 95507501207548606221221916) (lf 1761367) (lf 139104127639781))) (node (node (node (lf 1368199) (lf 2039929) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 12080185396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 53332690034775)) (node (node (lf 83417800140907063963435012) (lf 3260685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 136353669906516) (lf 106114751783085) (lf 106114751783085)) (lf 360328107062231048) (lf 7181492323)) (node (node (lf 4093911069) (lf 3285391) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 16040714439) (lf 136904835916005)) (node (node (lf 11208532131) (lf 15033171975) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 123709622509781) (lf 62129856929895))) (node (node (node (lf 918828892453732484) (lf 2072795) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 119858981978166) (lf 7315234859) (lf 7315234859)) (lf 111063963566275) (lf 123710025195735)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 138553095848026) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136352328261812) (lf 132506252353741) (lf 495455339820105770)) (node (node (lf 125906229502117) (lf 12080021521) (lf 125906229502117) (lf 125906229502117)) (lf 4362592287) (lf 414381199000682522) (lf 132507192090799))) (node (node (node (lf 1695903) (lf 17249050813) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 53332622934096)) (node (node (lf 13745439023113) (lf 3309867) (lf 13745439023113) (lf 13745439023113)) (node (lf 101167217803412) (lf 131957099724906) (lf 101167217803412) (lf 101167217803412)) (lf 7315529805) (lf 495452590436827174)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 51132995624981) (lf 68726792478765)) (node (node (lf 127005338427555) (lf 15033171985) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299327646) (lf 68725718605909) (lf 508967238280806448))))) (node (node (node (node (node (lf 548883) (lf 132507192107217) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 15436226662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738221944865) (lf 68725987057749)) (node (node (lf 270353) (lf 1153060608667254972) (lf 270353) (lf 270353)) (node (lf 3288719399) (lf 116561118134336) (lf 3288719399) (lf 3288719399)) (lf 1026937276964839556) (lf 123710025212121)) (node (node (lf 252219172996694036) (lf 3277117) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 30239992635415) (lf 138555109113976) (lf 30239992635415) (lf 30239992635415)) (lf 14027432139) (lf 130857454854342)) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 414377900465750036) (lf 68727060930605))) (node (node (node (lf 303109) (lf 132506789224625) (lf 303109) (lf 303109)) (node (lf 468405150122541064) (lf 14630469656) (lf 468405150122541064) (lf 468405150122541064)) (lf 106115557171377) (lf 139103322218709)) (node (node (lf 10403094675) (lf 3162371) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 15704342600) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 123709622460577)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558581) (lf 6375989319) (lf 66528037642341)) (node (node (lf 1008911880453079184) (lf 12483354682) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 103916399665325) (lf 47834259308566) (lf 132507057823917))) (node (node (node (lf 630801) (lf 8121024568) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 53332690001951)) (node (node (lf 117108525670547) (lf 3244303) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328720) (lf 126458199326806) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1663051) (lf 106993846205060452603936802)) (node (node (lf 3394471143134332141588) (lf 1105925) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 4362543129) (lf 62127843434569) (lf 136355080093924)) (node (node (lf 3020202019) (lf 15436144742) (lf 3020202019) (lf 3020202019)) (lf 9298010295745849426076) (lf 136354006221012) (lf 62129856897103))) (node (node (node (lf 385055) (lf 138554170359994) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 131953610063926) (lf 7315234853) (lf 7315234853)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 270246767524986916) (lf 136354475212896) (lf 270246767524986916) (lf 270246767524986916)) (lf 129207314768067) (lf 129757943210148)) (node (node (lf 4228112411) (lf 1089608) (lf 4228112411) (lf 4228112411)) (lf 32439015923739) (lf 5839167571) (lf 15906726059)) (node (node (lf 1368103) (lf 12483436602) (lf 1368103) (lf 1368103)) (lf 4228341791) (lf 14832853147) (lf 1080995317913796814)))) (node (node (node (node (lf 1335429) (lf 132507192074417) (lf 1335429) (lf 1335429)) (node (lf 7046750245) (lf 16107315312) (lf 7046750245) (lf 7046750245)) (lf 292768064666468384) (lf 68725718556749)) (node (node (lf 1450129) (lf 141304224686305) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 125357211287616) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 123710025179345)) (node (node (lf 1269787) (lf 3195205) (lf 1269787) (lf 1269787)) (lf 279253966913847318) (lf 14027432133) (lf 130857387475110)) (node (node (lf 53328528777241) (lf 16912523388) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977645) (lf 119311307415701) (lf 110016824881924623630434348))) (node (node (node (lf 1613957) (lf 9445818464107209818288) (lf 1613957) (lf 1613957)) (node (lf 32438747504683) (lf 15704342552) (lf 32438747504683) (lf 32438747504683)) (lf 141300197728433) (lf 139103053717709)) (node (node (lf 29138736029715) (lf 3227907) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362477615) (lf 117661971955796) (lf 4362477615) (lf 4362477615)) (lf 1035945575395639430) (lf 9445746397716005126304)) (node (node (lf 981886983952629915) (lf 3277151) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362543159) (lf 14027448519) (lf 8121032805)) (node (node (lf 2885984291) (lf 1105992) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 122610110881943) (lf 139104127590573))) (node (node (node (lf 1679505) (lf 136904835801273) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 136351522422836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570617411) (lf 6376087639)) (node (node (lf 954848892909928580) (lf 3227925) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (lf 58829979639883) (lf 59930430971973)) (node (node (lf 14832345243) (lf 1187973) (lf 14832345243) (lf 14832345243)) (lf 106115288719541) (lf 62128917192781) (lf 61030211084363)) (node (node (lf 6778363941) (lf 16107233392) (lf 6778363941) (lf 6778363941)) (lf 35738356244527) (lf 52233044189211) (lf 61030076833839))) (node (node (node (lf 1302673) (lf 8389492796) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 12482838586) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 1008928926708908190)) (node (node (lf 118209782145171) (lf 3162407) (lf 118209782145171) (lf 118209782145171)) (node (lf 270246767524872212) (lf 131956697071716) (lf 270246767524872212) (lf 270246767524872212)) (lf 1679437) (lf 1892455)) (node (node (lf 3468267126628559306774) (lf 14362386518) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 270248416591036442) (lf 6107619411) (lf 68727060930667)) (node (node (lf 3691372583) (lf 1187912) (lf 3691372583) (lf 3691372583)) (lf 106115691405487) (lf 999920078253801626) (lf 1076488969238724782)))) (node (node (node (node (lf 1597575) (lf 141303419347177) (lf 1597575) (lf 1597575)) (node (lf 7046897703) (lf 16912621692) (lf 7046897703) (lf 7046897703)) (lf 106115691421873) (lf 123709890978005)) (node (node (lf 1812111379) (lf 141303956250817) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 136352327729216) (lf 12819243183) (lf 12819243183)) (lf 56630151012419) (lf 123710025113761)) (node (node (lf 50031738707987) (lf 3211591) (lf 50031738707987) (lf 50031738707987)) (lf 101717107859607) (lf 15906480325) (lf 57731273498697)) (node (node (lf 87046200935750735069642768) (lf 1187975) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311901) (lf 118761551593620) (lf 139104396091627))) (node (node (node (lf 319495) (lf 811059) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 100067638165556) (lf 58827831894059) (lf 58827831894059)) (lf 141300197695649) (lf 9298154428528259072156)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 126458065109076) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453641) (lf 7181475939)) (node (node (lf 4093878299) (lf 3309923) (lf 4093878299) (lf 4093878299)) (lf 8120639543) (lf 14966972619) (lf 7584161865)) (node (node (lf 6644097059) (lf 14362402902) (lf 6644097059) (lf 6644097059)) (lf 139101174472877) (lf 122060287959190) (lf 9298226494919463764140))) (node (node (node (lf 1417373) (lf 136904768684216) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 12214403126) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 6376054863)) (node (node (lf 47830433718291) (lf 3277079) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405347) (lf 128657491050586) (lf 3691405347) (lf 3691405347)) (lf 113813212455107) (lf 468429893160960036)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 105565532897460) (lf 101553901350691461298487312) (lf 59930564976683)) (node (node (lf 99517413499043) (lf 16912539772) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211743) (lf 423388948615282762) (lf 7449927727))) (node (node (node (lf 1433735) (lf 68726725247036) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 123157785346106) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 53332690051153)) (node (node (lf 963870385950048390) (lf 3195179) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103915996881045) (lf 131956831289446) (lf 103915996881045) (lf 103915996881045)) (lf 7315497035) (lf 4058752127208773959718)) (node (node (lf 14966595743) (lf 15033475168) (lf 14966595743) (lf 14966595743)) (lf 12819325083) (lf 6107586579) (lf 59930565189709)) (node (node (lf 56628540203047) (lf 14362484822) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 68725987057755) (lf 508967238281003088)))) (node (node (node (node (lf 873787397950718084) (lf 141303419347121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7046897701) (lf 12885426200) (lf 7046897701) (lf 7046897701)) (lf 106115691389089) (lf 121510733455565)) (node (node (lf 5570224147) (lf 1157563659344281792) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 14630469704) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 123709890961569)) (node (node (lf 102815008792731) (lf 3244363) (lf 102815008792731) (lf 102815008792731)) (lf 101167352037526) (lf 5436465227) (lf 7584161895)) (node (node (lf 123708011454623) (lf 12080701492) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187765) (lf 52232641470487) (lf 130307900350669))) (node (node (node (lf 1630343) (lf 991336) (lf 1630343) (lf 1630343)) (node (lf 96218878664867) (lf 116560312827956) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595480224) (lf 53332690034767)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 138552693194836) (lf 132503030849709) (lf 132503030849709)) (lf 3837283095438648967176) (lf 6913024067)) (node (node (lf 6241394717) (lf 3252619) (lf 6241394717) (lf 6241394717)) (lf 66524816023605) (lf 16040845519) (lf 136905372803303)) (node (node (lf 11476967587) (lf 15033491552) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 136903762043093) (lf 7584211051))) (node (node (node (lf 253969) (lf 2072763) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 123157516910646) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 123710025195727)) (node (node (lf 30238650327059) (lf 3277083) (lf 30238650327059) (lf 30238650327059)) (node (lf 92484965266054652776169490) (lf 125359358771296) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129206375243971) (lf 130307766132901)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 1008921229322190992) (lf 495455339819909162)) (node (node (lf 810742502000967812) (lf 12080783412) (lf 810742502000967812) (lf 810742502000967812)) (lf 34638576148527) (lf 423388398255423514) (lf 132507192058063))) (node (node (node (lf 1695919) (lf 16980484317) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 131953878499386) (lf 15906349229) (lf 15906349229)) (lf 954875284410613892) (lf 53332622934048)) (node (node (lf 31338296188951) (lf 3211569) (lf 31338296188951) (lf 31338296188951)) (node (lf 103366241058964) (lf 136355146301546) (lf 103366241058964) (lf 103366241058964)) (lf 6241755205) (lf 131407277777095)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 46734814781461) (lf 68727060930661)) (node (node (lf 127005875298467) (lf 15033573472) (lf 127005875298467) (lf 127005875298467)) (lf 864796144299262110) (lf 51133398294557) (lf 508967238012370992))))) (node (node (node (node (node (lf 548899) (lf 132507192107185) (lf 548899) (lf 548899)) (node (lf 3288653861) (lf 15704342545) (lf 3288653861) (lf 3288653861)) (lf 2398355985748246003744) (lf 53332555767837)) (node (node (lf 401425) (lf 141304224751857) (lf 401425) (lf 401425)) (node (lf 4228259887) (lf 117660629778496) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 123710025212113)) (node (node (lf 252215324504653832) (lf 3309885) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913945638) (lf 13758980293) (lf 130857454854310)) (node (node (lf 35736342749209) (lf 16643981317) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 50583239688212) (lf 68726792429645))) (node (node (node (lf 565253) (lf 9445818464107210014928) (lf 565253) (lf 565253)) (node (lf 468405150793646088) (lf 15033171992) (lf 468405150793646088) (lf 468405150793646088)) (lf 106115557171361) (lf 123709890928797)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 16107044936) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 9445746397716005191888)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (lf 3825655861) (lf 7449862223) (lf 62129454227529)) (node (node (lf 1008911880453062800) (lf 12885426183) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 103916399665309) (lf 51682885550102) (lf 139104396091597))) (node (node (node (lf 9887797121271134814212) (lf 141303956185305) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 126455917625396) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 6510338127)) (node (node (lf 117110136283283) (lf 3260687) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080969475564880016) (lf 128657222615126) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 58829979623499) (lf 1876069)) (node (node (lf 10805813403) (lf 1089543) (lf 10805813403) (lf 10805813403)) (lf 8120705081) (lf 62128917192783) (lf 136355549880550)) (node (node (lf 3557072931) (lf 15704342535) (lf 3557072931) (lf 3557072931)) (lf 9298023808193998979228) (lf 136354476007638) (lf 7584211023))) (node (node (node (lf 647199) (lf 2072701) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 136351656640566) (lf 7315365933) (lf 7315365933)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 84023517546408279781031942) (lf 3195173) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 270246767524986900) (lf 138553498501216) (lf 270246767524986900) (lf 270246767524986900)) (lf 981897982156300482) (lf 127558718357668)) (node (node (lf 6375596059) (lf 14227767301) (lf 6375596059) (lf 6375596059)) (lf 279256166205636650) (lf 6107603027) (lf 1071986469458493610)) (node (node (lf 3154436131) (lf 12885426193) (lf 3154436131) (lf 3154436131)) (lf 4228309039) (lf 14967070923) (lf 1080995317913796782)))) (node (node (node (node (lf 1597573) (lf 141303419363537) (lf 1597573) (lf 1597573)) (node (lf 3825606695) (lf 16643981329) (lf 3825606695) (lf 3825606695)) (lf 292768064398032928) (lf 68725718556701)) (node (node (lf 1712273) (lf 141304224686273) (lf 1712273) (lf 1712273)) (node (lf 4058562945784431853606) (lf 126456722931776) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 47834058006599) (lf 141302345490649)) (node (node (lf 50031738724379) (lf 3227973) (lf 50031738724379) (lf 50031738724379)) (lf 279253416822489110) (lf 14832771277) (lf 1908841)) (node (node (lf 53330676293661) (lf 139271) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977629) (lf 121510330671253) (lf 110016824868412175078228012))) (node (node (node (lf 1105927) (lf 9445818464106941382832) (lf 1105927) (lf 1105927)) (node (lf 58826892337187) (lf 16107044888) (lf 58826892337187) (lf 58826892337187)) (lf 141300197728417) (lf 139103053717661)) (node (node (lf 46730922074131) (lf 3260675) (lf 46730922074131) (lf 46730922074131)) (node (lf 7583703087) (lf 119860995244116) (lf 7583703087) (lf 7583703087)) (lf 1035945575865442438) (lf 9445746397715736690848)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 14966989007) (lf 7047258185)) (node (node (lf 6644080675) (lf 14227767303) (lf 6644080675) (lf 6644080675)) (lf 106115557138605) (lf 119311441649815) (lf 9298240007368016167116))) (node (node (node (lf 1286277) (lf 140754200363224) (lf 1286277) (lf 1286277)) (node (lf 1053944578930204834) (lf 138550545711156) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644359235) (lf 52232909938719)) (node (node (lf 954862087049461892) (lf 3277077) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557187619) (lf 123159932829786) (lf 3557187619) (lf 3557187619)) (lf 58829979607107) (lf 59930162274341)) (node (node (lf 10805813397) (lf 196613) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 62128917192777) (lf 61030211084331)) (node (node (lf 6778429477) (lf 16643981319) (lf 6778429477) (lf 6778429477)) (lf 35738356244511) (lf 51133398278171) (lf 7449960527))) (node (node (node (lf 1433745) (lf 8389361724) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 116560715481146) (lf 12684992683) (lf 12684992683)) (lf 97926090784102505085681668) (lf 1008928926440472734)) (node (node (lf 118209782210711) (lf 3227943) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447589) (lf 136354743648356) (lf 103916265447589) (lf 103916265447589)) (lf 5436448843) (lf 56631493189671)) (node (node (lf 10805829787) (lf 14630469637) (lf 10805829787) (lf 10805829787)) (lf 279255615845777434) (lf 5839151171) (lf 62129722712141)) (node (node (lf 6912598055) (lf 14227767313) (lf 6912598055) (lf 6912598055)) (lf 106115691405471) (lf 1810525) (lf 1974385)))) (node (node (node (node (lf 1335443) (lf 132507057856721) (lf 1335443) (lf 1335443)) (node (lf 3825606693) (lf 12080021528) (lf 3825606693) (lf 3825606693)) (lf 106115691421857) (lf 123709890977997)) (node (node (lf 3422724115) (lf 141303956119745) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 138551351017536) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 141302345490593)) (node (node (lf 10404224882845128286226) (lf 3227975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 15906611405) (lf 7047274597)) (node (node (lf 87046201075363972919820304) (lf 196615) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570810925) (lf 120960574849172) (lf 132507057873101))) (node (node (node (lf 581639) (lf 679987) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 102266661453876) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 9298167940976408625308)) (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583834161) (lf 128657088397396) (lf 7583834161) (lf 7583834161)) (lf 57729796874309) (lf 6778806339)) (node (node (lf 6241361947) (lf 3309933) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 16040714443) (lf 8121032777)) (node (node (lf 6644129827) (lf 14630469639) (lf 6644129827) (lf 6644129827)) (lf 139101174472861) (lf 118761685827734) (lf 9298240007367613317292))) (node (node (node (lf 1679517) (lf 1153058409375531192) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 116560447045686) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 6376054815)) (node (node (lf 30238650343447) (lf 3162395) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 131956025983066) (lf 3691405331) (lf 3691405331)) (lf 120410416455883) (lf 486444291670442020)) (node (node (lf 14832345237) (lf 12214255621) (lf 14832345237) (lf 14832345237)) (lf 136351858475188) (lf 132505178595533) (lf 58830516477995)) (node (node (lf 125905692565667) (lf 196625) (lf 125905692565667) (lf 125905692565667)) (lf 4362592311) (lf 423388948615282714) (lf 132507192090855))) (node (node (node (lf 1695879) (lf 17249050861) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 125356808634426) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 53332690051105)) (node (node (lf 963870386419851398) (lf 3244331) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 103366442524836) (lf 136354877866086) (lf 103366442524836) (lf 103366442524836)) (lf 5436448837) (lf 468430992672604198)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 1744981) (lf 59930565189677)) (node (node (lf 88859811120685952352403462) (lf 14630469649) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309471) (lf 53332555816989) (lf 508967238281003056)))) (node (node (node (node (lf 1089541) (lf 132507057660081) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 589848) (lf 7046733833) (lf 7046733833)) (lf 141300197744825) (lf 139103053766869)) (node (node (lf 3422773267) (lf 1157563659344150720) (lf 3422773267) (lf 3422773267)) (node (lf 12819226791) (lf 15033172040) (lf 12819226791) (lf 12819226791)) (lf 98531217821735768159698950) (lf 141302345474257)) (node (node (lf 120407194837147) (lf 3260747) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 5436465223) (lf 66527500755017)) (node (node (lf 123708011454621) (lf 12214255623) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187757) (lf 47834326425623) (lf 130307900350637))) (node (node (node (lf 4899151881) (lf 8121024568) (lf 4899151881) (lf 4899151881)) (node (lf 102816082665643) (lf 117659824472116) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 6510338139)) (node (node (lf 83418980840616371454885892) (lf 3326221) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132504104607919) (lf 119861129461846) (lf 132504104607919) (lf 132504104607919)) (lf 468414498119122952) (lf 6913024035)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 8781650092566125297862) (lf 136905372803301)) (node (node (lf 11476983971) (lf 15301640199) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 136904298930391) (lf 62129856929871))) (node (node (node (lf 385041) (lf 1925339) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 125356540198966) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 123710025195679)) (node (node (lf 47832446984211) (lf 3178785) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 126458870415456) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 2214846491) (lf 12885426181) (lf 2214846491) (lf 2214846491)) (lf 33539064487979) (lf 1080978823360118928) (lf 486447590205374506)) (node (node (lf 1026915284114751620) (lf 12214255633) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 34638576148511) (lf 122610379350219) (lf 132507192058031))) (node (node (node (lf 927837191354318982) (lf 16980484285) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026932878448541828) (lf 436900847076114464)) (node (node (lf 18143619751945) (lf 3309873) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163456660) (lf 138554169589866) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 131407277777063)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 50583239802948) (lf 62129722662989)) (node (node (lf 127005875364007) (lf 15301640209) (lf 127005875364007) (lf 127005875364007)) (lf 864796144030826654) (lf 68725718605901) (lf 508966138500743216))))))
set_option maxRecDepth 524288 in
private def p2473894 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9436848a9928222a263bc54f18eb1ef43fa4b25964a01aa639c86d142931c624385a498df0c8c4224c6d8f6a20aa635c26304ba1042634c0db0615319e2a787f498cb0b2c1844c638ec21d6c27a84d098c320f45084c5f81660b9a62ec0b71771316e3e586f298b30dec2054c57867a0b3462ac37b05c9314e45a804698a30cac4204c4f8f7a2832626c565189702dc2c04b1f914e2c7a624c3c906f210f2623c4930b4131164188a0c98870e444374c418fda20b261fc0b705cd30f623586d0987708c411b85d70baa043c08a84cf098e2c7258cc0b7039e0cfc174491b96321342241c93f12350f0622b850709050efe1e08055077d2fce2ad8bf297270edc5c94c398a2214343714c378fbe07ec3834c35833e18ac3554c338e6a2aa2605c4a7181530c608f85ec985f144c23e4c2d894a30ac38285b90fbe1f74077807e9857006c25287050e121f7c1004c2995ba16fc5614c27953e16fc54d4c258a26120a60ccc190e6a1ca45504c238fbe20ba610c08b011e27d44fe85bf0d5d306660c8aec983f1c3c015802d12ca1cbc3738978983b0cfc60dc03f021530663978aa6982f1c5c3978aa2982b216c31f8ad898270ecc17c4c118cc21a9a607c3cb0815303619e884098171f743824c098ed21b8a603c97f0ee625da602c7c317d1300e0f2831c980310144a74bff8c8616825c8c70f0e7a1cfc5c84bed856e08a25f5c6bb0e322fa624986f097570d0c4204405880a261c1a5840517552346468893f11bd2f461c08368978b0d244204b9b804e008c5cd4b69873a0bda5b2c337108110160688b6501b6255c20280fd16d22fb25ddc38706d12ebe2a7868096d30d145f5440581a22d9406d8957175e10145dd895f16d2254c1a88be516f2256a5b4cb6501b6255c0688baf080a2eec4af835116d12eee5e6819117d225ca202c957179a2eec5ee8953004a0084427870f04520094011840505d92eee5ba895e975f255c5d78973112e22244af898b1776254c5ae834f03ca2f125d7c95717a2212c5e6819112be222c5f2898b12b62ffc4a98b5d03ca2eba5e8c957179a06444af888b06a2262c5f2895b17fe254c5e8885497ff00945aa4bd18e1e00940108b5d173b07941124b6592d603445b28b9d17a22f3e1918852973b2f3c2df85bd12e6259c5ce834512bd2e76013802317392f3e1918027004216dc5e7885496cb25ac5b28bd18b7e25cc2de8967004e008c2c386050be2262c42d896e96cb03444b58bd1109e1c3c2db8487004e00845b24bf988aa12aa5e8c96b01a2009c0118bf912be225c445889512e6262c4c18bff0b7a2f425ffc9630a9e009c01085b7090e12ea5fcc96b004600845fc85bf12e62ff60c8810a97f70d3c42a4bf992d6034401180210b6e121c4b1810b032225cc4498983004e008439a84be97ef1e8c02d4bf58f2620aa5f9c7a310612f4e3d38bd297e31f0c5f7c6b30de12fb61918b69067e254a5b4c027004a00845ae81e510a21c3c1118b6912f61cec39e896312ee260c26187f30db12da6013802116d12fae4af8897112a25cc4c186430d02153c4b14be98b822efc4b34be78d661f0c38886f297cb0fac18d4be3853e01fa5f0c5f50cf92f7e39e884e97bb0d3c4294bdb83ca2d725ecc35310a52f5e38f884297ab196c2da4bd38f52016a5e8cb9b12cd2f3e387848716c91bee3e586fa91af24fc46b4bcd804600840854bcb83020ffa46cc94111b12ebe44a8983004a00845d782249793135422d4bc787660d3421d4bbb804a008c5dd4bc5804a00845df89670b82215438782249787124c5e0c6b30ded2efe013802317712ef623d805a97770e441764bb98aca160a5dbc34f06352ed61c0886e976711d42c84bb18f5a016a5d7c73512c52eb60de824a975721044c34ba98b7e2e9e44b884e974b16f442a4ba38b7a214a5d0c02700462d8a5cfc35310a12e76445898b173718142c34b99869a0c6a5cbc6670b712e562df8b5697270ed402d4b9192ee2e244bd4b8f9116214a5c6c6bb17171f2c3784b898d66009c01286d4970f17d44374b8589221bc25c1c3d108112e062e0884e91df24f44774b7f91162df61a8885096f70b341744b79859a2dde012802305d12dd61a8885296e71cec42745278932168429386f096e3121c2d04b6f86a62db644a8850922f24f448b4b6b8d7620e25b4c963092612fa5b3c34d16bd2d9625f896296c7159c2c14b618ace259a5afc3b308812d761a7831c96b716fc5acc73d16af224c42748f991ba24ec47c4b55859a0e1c1724b5388d61b525a8c6b30da52d3e23d858d05fa0ec45a6c3af00b52d2e2b38838969316f42da4b4785960b9c20580f906112d1614182389687246c49f890a96831b9c37285150f4a016a59fc6e70dca145423e4b398a762ce259ec6b50ed61d6a59dc6b50ee61d6259cc2a300fd2cde35a8760966b1eec56f4b338b46289c06d8a5c83eb038406f81f49663289c05b8a4283eb07cc0fa8b0d961a0022597c0ab0b012cb605582e89657036c1844b2983e20c1a593c1dd0dd12c964618b23808e22ae45588b696431eec3794b1f914a002258ec009008e229449f88b4963724fc4524b17962e230258cc91b162f24fc4914b158efa2c4e1c8886c962311ac54f4b0f89c2116a586c06b115225044614b0b918601aa584c719107d2c1e19a834714a5) (ReplayFast.packedGroup 6 0x35ae3b6886a9ac303441844d5d88f21b8c37e845a9ab3070c3694d538ada33ca58dc0091636237a680cd531a0201c4036866f0c2a19c26a9cd011ac2354c6b58ba31421354e6b08d5d1ab2285468085ef0646354c6bc8a109af71c3c41f4d79811e023441f886b0e1e1da441887331419354e4f085bd109e1c3c6a985b7090e35cc500873f0e7628345028d778f8635d60f886f89ae71c3c435877d141a1cf45028c9f8d66327a6a9c5bd109e0c8c4f080d11aa61c3c39f873b141a28143e181f1061620d43794d7180da265405180f09ac301c40368d609adf153c3e187f49ad735744f08841066e27626aecd59142a17bc038806d1aba28446b583231a2e27a46b08d6d811a022c68484409ad735744208a109ad31da44354d6793ca35961c3886e9ac71ccc41f4d5d9a0201c403685bd1aba214c6b0c6890bc219b26afc3eb13c935766ac8a150bde0d441a789e9188627726adc84f10aa0d444504d599a0201c4036861f0c4a19b26abc7bb1aab1aec3784d5380da2654026894d01e20064051847f0b29353e0558d4e9aa3031c17e4d4f88ba16526a6c1cf16a1340602680491a0217843184d4b839e1b526a4ca111a8f1c8441e4883811e0234417888310553516047808d110e1cf44174c7998f228026a1c5ef1a7d35062d683209a7f34844f64d3d832219f269dc1c31a6302dc1744d2583e21bca690c54f0cf5340668089f10bde1a14344865b13f234845088853109e34c469289dc9a7302dc69bc46b0b0d34d60e78b5313d934ce16588389a4b159c6924d3186462f745ec89e113b227a46988a0113da00fc6834d318ace34be67789ec9a5b073c1724d2b856e1022694c46b0db1349e0e786d89a4327c4680865b13f2159c69089dd0bde349662589d89a431a246908d2513c22104046808b06460cc45af89e89a4b2d9c5e2c9e9178a2762691c049129a03b40664b67811a022c5b34d219a02013402486370cb618d2680c07100da19bc3428d009a3f11742bf4d1d8aca33ba68dc70f114d34662b28c469a2f0d244ec4d019a0234565088d1393b20d2c4204d1199e62782684c37910dd34064fa89f10c7217bc68086891a122762687c1cf05d134266848c4d13b9343601f81cf17d9342e24989ec9a1315945ee89e119e62762683c70f0e761cfc5028a0d1a0b07c4681c2b7044d3406038806d0cdd33fe1a889e899fb0d2c67b4cfb8e6e27b267cc5650b4533de39b884299eb02ac05b82f913b933ce06d85a299e30adc3fb4cef88d615fa676c0d1176e2782675c37905c933a63b986d299cf15942bf48a79412229435a88a699c71ad467148a7914e2834671c76b0da5229e4528a090d6a1b4c504808f011a01c4037876919c6211c4534c45914a282435a884b109a31143694ce586a22782671c773188a221c50a4407880e2762670c56519bf11ac2c14cdd8e5620f263fcc7f1419336e321867a99af15942c04c858e1e1cf466d4407880e321266ac1fd0e1932560fe8708990b282445286b5191e1b4a640c5670be216025d7c191175d101e50487730ed628545068407110e223c5088bc513d1101e203876914121dcc50a876b141a023c046807100de0134024894d188a20b444287ed10b6162c39e86fd0c6203342e28685014616e2203ca09080e28446428773142a325463c8c80992b101c50883790156229464a4c85880e28444528c84992b27741a182ec990b282435a8c790da532061d989e90692210a203c8a514121ad420389f519021b5c64a8a08880f0de45048cd5080e1da43b58c84880f229450486b519ae101c4fe4cd786f233544528a090d6a335c44589e90322190c34086d30dae12dc4f64cd7914a282435a8cd70da61c3c4284cdb940a33662498b8a99af0de4055832305e20bb44ee4cd59412323450a4cd38aca18142c044078b8227b44f8846b0dad08661a2810b0432101a668c191007e0d140854ccf8fea153c4f64ccd85a60c22665c2070fed33261bc8cc7869e0bda662c54f0ffd330e389883c99830f241f0843d0746279265fc70f107932f61a6844099771cb441e4cb988d21b4265bc461091612fa65ac56f163d32ce5088c978e5a325a658c3cb061132be42d8670995b166c2e24cab93fa32a6302886a994f22344424ca58bde11742cb4ca3832232861e8840a993f07c437b4c97992e2762452c8a513b1326e2b4856b163922964528c9b1421327635a877508da1b4264dc72d192f0d2c42248a594121ad445289ed0e5e325a64cc73d110e214264bc6d1192b1da43b9876b142a32166428a0c9927160c648c0ab05f5323e39789ec988b023c04687690ed63112646c77310d9229645289ec991726444a48081015e02d458e4c8983220422642c08f011a01c403788871062229e416873d0fd9229623589f113b200fc2e089fd08c211a464089f50d9e073c4ee81c9039a070c50486b5114a229c4f08c8518e60bdc50a83a913ca321e1698838990b0d4c642819113d131ce43688b586f20bda453c06d132a0d3c17d82f7018e0de40798bb718e601bc03683a907660ff2452c9d90b8227f44fa81c31322252404085710ada00244fc88a5114e22d4023818d190a0bdc1bc886d10b62852642c323069e2784641c0db021132062de89ed08d627c263fc72713d931f61eb830698f70c8c4204c798e5627b2392c6b50ed6)) (q (ReplayFast.packedGroup 6 0x363e014802d0b2d346e16682e4990b0d24642861f13e2308430c89fd1a3628143218d1913d932166e18a0d0bde0d246108d1b1b7e18544fe8c850e7e2854047808d0c8635a441888951b1e27a2642c9ed140a023c046806f009601c40268a010d66217c50487b50fda32144154dcb8ee621aa6e4c1e50ded371e15b87fe9b8b1f0c3784dc39b7e27b461083490c2a27f42f78d3e9b7f28546108d1b140a012402685ef13e218dc2b28dbf13b227b42498dc3141a1c6c3e186f10d7a1afc2bf858110d6119c3c28c8a9b8715946778a01011e023403780710e7e3706418882f0f261fb26dfc893141a0d242f78d6b1b712fd6047808d0fae2fd268dcd1b10be0d2269fc6431a41346e1a48a091a361c3c39d873d140228344f686b50ed634fc30f8c3d13e134fe3b58db71429346e68d8c210bde213c69f8893112a27f44f486431b1d34fe5048d1b1a7e28545068dbd8eda36de2f7886a9a7f30841a485ef0c3227f44278887141a190c69f4d1b9a3630842f78db70d3627f44ec8dbf112a27a43218d3c9b6f36f46db8dbf809a012c6de87b3141a01bc03887e90e0a30842cd899500e227b425484550dc6280439388a69b6f28542f78db69b7b36f46c98a01191e229a5b8c56516e136f661083490c3e27c468d85650c3227f403780710fd2190c5b887049a371cec68d8a0098430d2442d8c209ae71eec3ac4d678322102a610cc211a2628444fa8049009a16f42df8636984317bc1a48a15184227744318d6698ff22545ef4c21869231fc30a89fd1a26284468089f50b6a30842f78d7913b216544f08d7307c235fe43189e49ae716cc4f08a151ae635fc6cac89517b135fe4f089e903220cbc43189e50702102a6b9ca15090e28346b9832306a627a40c882b7081d35ce42a82fb1ae61b7c5004c7f9a02344c5088a15011e022c024804d0bde35fc31b4c2193ea344c50883491a0217bc63f86730c2a16fc61085b5112e348c4f48a150096012462189dd069e0be443183c298ff28544fa8d1314220d246808049009a17bc31b85bd0b6631fc6ca4dbb8e7e21526cacd951429352e35987171a9536564f48863176a279263fc5bd06a2214c44a8a0d10aa31fc5028a0d1b2a1aec6dcc85f141131fe39d8c7e9b6f21ac6dac08f011a1da441688310fae1ce45048773140136ce35d87cb1a4936c61f083089b3f1eec3784ce5859a325e1bd8d2c98ff369c5004c4586862112620c77d1879220e0c8868286933404047808b009201341a488830c6218d4357888d1b3e3112441cc411422220c64b8a0098f332fc5084795811e02343dc87cb105a1e545044c4198fe31e431289fd110628041a4885910fa213c504870f188228343b587bd199d3106047808d00de01c45ef8c409983023404583c91982339421f4cc1811a022c6604daf8d6620e26d5c2b7082136a615b8cc49a871c445f84c7f98f218944fe89f90c7e221c6a18a0c98f3220c50083491a02023c0458049009a17bc50a86330d5e31e46d48899112627a468b8a1098f3340404783490116012402686330d5e220c6d58c7f18f2284263fca01112631fa63ccdab110631e26d6c08f011a1da43b9882b0fae28226d5cd01011e0d240458049009a18cc3578a15110628042f7883f1422224c6d4ca0d1b4f1df44354da5807e08926cbcd690dc935fe3578893112e35fc4f44d9593da121c50287c30e361bc26bfcd7f14192f1639d87069107340404783490116012402688830c661abc5e28a11112e27a44498a0d142a17bc6bfcbb51ad635244f24bc58692220c02680491a02023c04586330d5e365c44c8bc49a9321845044c45941a36545084883988a33fc5088d491afe2834441888f0e1e27a46d1c347108936862b68c469aff27b467f873114213526622834913f23404047808b0bde1abc4fe8d7f1a9228326cec63f1a4135fe047808d1afd33fe1a48d01011e022c6c98a0d10b228246ce870f0e7627b450286bb0f76367c4fe854f1b42214c50689ed0a9e1cec502870f1b321ff44f082b719fd368644589e9056e1ff26cfc8890d5d36761a48879109d366e38d8be89b331c3c6924c45988a216403780710fd1365e5068d9593da1cc6398883c9a9318fc69f4c45988a1f5c5028d491b271e84047808d110e364639f8830988b1e844fc808f011a17bc62287391062223c44689e913fa18fc6c7c67d1b1b06444ec4c4580de01c43f643499a0201240268c450ce61a6c1a489f5184216ec5088635066f276419b884099eb35ec4184349869228440268049188a170431a89d913e227e42b685ef0c9a31344ee8d1113b217bc1a78cd7110233d25afc08d01160d4c5af434993f219341a44d8b8d6a1b4a6c3c835060d360618481f5060d2316462806a86930d244204b678e721b8a1a4cc4513f217bc6c0862513e227b42b6857f0b4212cc41e433786920cdc1a189e913c22d9c4ee4d818646311434d85ef142a35b44ec834913d131164fc8049009a18c431989fd0bde361c50885bd13da27d42b6863b1b0231146c4cc4714093116443808f011a351439e87d710a220c43d08a010e5e31126c0c63b1b01361e4ec89fd0bde18fc4f68bab13ba02340458d210cfa28340c889e9111e0ecc220832319ed36162b685a29b071ee44164d819a4228326bfc7a1105935f61f08ccc9af301b44ca80c701e1) (ReplayFast.packedGroup 6 0x3a061e883e114a5101e2038a009cff370c73ec7730da139ee35a86d09cdb39b457d877315d9377e0158dde9cf3153c73bc03f098139d6334853d0cda01e40bf87eb0dfa16da739c0790cdd19ae015802905f519a6335807b0cd139c60bf80f2966b2cd45704e6f868a0cb450c4e6d8eda1df45754e6b9312284402d4e6994fe29344e08aee9ccf2b742fa8ad09ccb297c4e08a349cc7289406d8a5a981f2afc2fa8ac0933b2674607886a9cc316540ab85909cbf03b418d4c0f90da0e1c52185f5148126f600b89bc93ab3594435877d1489274602b8128939b00f401d870c9393167c18549a5837a26924e2c323069e28bc5328191181d27060e78b54937b031c4dcc2fb05f209e40ef49b588fe16424cec99d10d526c616683391a5926b61e5832d08111396272845a935306441a28410934b09b40ee49a185a60f2c1968b28933b29d42fa8a72933307345a8401d930a00724cac96d1349264e4b489a0931b25844ce497192b226624a6c98d132925164ba8992928326244a2493f9302250249ec965127d24ee4aa893c926b254449d493392fa24d2498c979126524be4ae8930923f25c44974909929a247a481c94b121100be4a3802e80ff007c4814015802a01fa009c01300fd0046008807e803b273400e49a5936a00724d0c9b1003926764d4801c9333268400e499593aa00724c9c9bd003925164e8801c9283272400e493f935a007249ec99d003924ee4cc801c926b271400e493393820072498c9a5003924be4dc801c923f265400e49099326007203ac075003901ce039801c807b00f400e403b80760072017c02f0039240e4a2801c80ef01dc00e403980720072023c909008d0026484800880d724bc03548b1925e22c245dc93b117522ce49d88b2915f24ec45749019276247a464c93d119122b649e88ac91d324f447448cd927a233247ac94111e9239e4a088e68d8b24fc36248bf927e22fa479c93f11e523b649f88ec8d8b24c436248c992661b12463c9350d890b7648182dc917f240416e406b919201aa45dc8c700d5011e45f8046917322e402348b39176011a004c8b3001122c64588008915f22bc00448ad915a002272ec6b516952d3e0168b4e968f0ca45a34ddb8e2a376a683c32d1a0d30b600a8c2c9857005461541f5806607d272dc84115c937ce01e8df297d71eec5f546fb8d761bea6a6c7171a9930d64488c3481cb00cc07242b9810e0ae20c9c0850325065e0428196832b02140ca40bd804602f205fc023017d074e01281d281cf00cc07340e38066038a0fbc03503ed126e01b849a893f00dc24f449d806e1272238c02708e111ce01384728aa302242a840c1804603022aac0890aa9154e04485528177008c05d4ddd86a62da25afc88b16bd30be0478ddc97eb1ce45fa4bf9807a2fe2612c02d185d2d160168c248ac3023c2b044a9807a12a2256c03d095912be01e84ae895700f42554481805a12022b1c08f0ac51576047855c8abf023c2af40cb8052032a067c029019d033601480cc858b023416242c3811a0b0a163c08d058d0b2604682c88343022c0d041a5811606920d3c08b034d095612a8b448347022c0d14b39807a2ce2078c03901e103ce01c80f281ef00e407b40f5807203d2100c03b040111f6016847c83c700ac0f1420580760812101c03b040511fe016847e890b00b424241df8056077a0f0c02b03c1077601581dc9c23022c7084dbf8a0e36fa1e0c02d078131c6186830903ca20dc638870a9cb3064419d840a9caf01641e34e55894e1c32729c5c50d4d39460cf84408a6320a429888309c9f0ca45954e4d88aa1c22725c1e5090e1c22724c64d155d38ee0a3843a9187210455d48b79c7e1f3c03588c3128222dc71d877b0ef2011a723c55b0d591e663cb879900b52306460806a9c8b09c41254e4389263552720c4c1098611142394e3f8c1638f61cc886e9c7721b44358399072e18240234e3981660e641734e3782820b9a45ec047125e22f271ac64d1c6715b42d04e318eda21b2717c5f5155d14464148511105d2fc62498bf09c5b0b2c06d8329061538ae24385b29c53067c21e4e278d662aca454c8a9001122ae02388ab11f911be023846f1172243e49e890e850f0a1c14283069c4b02ac1734e23906e33ca486c92512822432710c76b156d387e2fa886a9c3b070c1724e1b8bde19f270cc0db144107ce0f986bf0de5385e28587b2962f2c5c0354e1588ba1b52709c76d156d38460b781470345383e2498a989c1b0de44364e0b8efa21b2704cde7156d381e25085b29c0b138c22d4bf78ada2aba3d8c7a517ed1ebe3d780590f61244e49f89129c071ca46784e0185a60f841b44dff83fa0c821fdc17d03022d221fcc3fb00f20fe26fec71f107937ee06d85a49bf320d43784df795c629d45c1c2b7170537d60838105032200fc54f4df3895214b429d882a9be318bc316805a9bdf18a4315805a9bdb1904340851f0b4110a62148419063137ae02b8059077937a60c083fc9bcf153c3dd871b1bcb1db43fa4de385f60bdc0aa80cc9bc329ec1c08a90967f2cfc6efc02d0dcd3776288855c9bb71acc61e4dd985a60f2c1834be380762f8a6ebc029005a16526eaca6f14da29cc6e9c56719dd374639f86ea9b9f0b341658a509b9b16f42c94dc38d661ad457948c1927e23026dfc45709d1))) (q (q (ReplayFast.packedGroup 6 0x3c9642c8aa49e47216457d4f2190b22bca78ec73b0e093c6e3d08f198e7e1b9248ac9131e2a2454786ca4d1ddb28ec48cc737107912760048b1f1232232c24e8d210bee17cc77681cb18a5245648a8ed7159524567578f0d1dfa3c2c76b82cd0aee261c4e7891507a20ce41bd8e5905ce0da41b38d1b0812043c08a81ad03960ab405e88cb11e62c7c360823a922b20cc77f86bb0d821b0c57b8a951dfe0b342d085a3090e03447908f191e36121c57b870903ca245464a8a67064e0c1a48ac48715ee1c2438282a11dfe216450789cf130e3c7458087e90a3614dc78f8941012222a458f8915093a1cd42a78d210fea17dc2f9877118a53c6e387873916022aa42a786810ffa05841578f1a9e43121c77f8859141e273c4c383c907ca0f841f18a671bfe3c6478d87090e0a07fc78e87e90a3614dc46288ad0122250478fc47908b53c763d087dd0dca1b8c0ee847b058215744184f1b941e273c4c3870f0e722c045548d210a9e123c2fb85f30fea2c2c3b88b229e331ee43de87050e722c0278bc52d0ab9244e757891315e22b745228ac315a20b342b68ed715de20e478b8a8d07a20dec72c8a289e2f27fc4df897710b22bac35d86c10d862ba45148cf30b42168c52f80d501b20d44456885115421c3c39e848f15da23143de8f018a9e2e8615787fc92270d744898ba11e023c565278f139dae2c12780cf011e232b2c76b8a3e9e033c04787ccbb14993c067808f0d9e0e3c2e76b8ad89e130f941f18b249e0f0b34782c56d10713c0e7588a889e031ad476b8eff90b22bf277ecae51daf0d044204ba18aee3abc5d08acd12d627cc4d98abf147e2b0475881cf059a216456386b5107215d42b98ed714b20f8419383070612346c17481e9070a0e0c4568b1f1172232c2f980bd01f219f276bc6b5150e073c4f9896b06a22144511870f067e3b5c54d48ab844a22ac1144ef795920d4475e8ac4974315dc5d0896f136e290456d8eb1039e0b3442c8ad50d6a20e42b785711dee296c1f08327060e0c2468d82e903d2036c1c28efb817a3be645788ce9def1ad454481cf13ee25bc1a88851144a2a743878ef3867e3b5e01f8ce30da6346c11282290eea1ddc1c288ab850a22ac15c4ebd8e7a214275dc85306a228725d0c56d1dae3af47798a4f13a6284c4c582cd039e20e42d186b70d722e842fb85f31d7628ca779c3c90ada3bdc4a9899b13b63bcc41c85a10b460b6416982db146a3bec456891d1dfa175433d85d70a4613bc0878ef91172134c7688a389dfb254c4cd8efb115a276c2fb85f31df222e451c8ed11de13bee2458a3a9da307341be82b104623b4277cc0d113b6266c4a9885906a2292418e8a1703ca036451d848b091e22b446288b905521f4411a828e9def15b41668839039e1ae435b856d174217dc2f985a10b463b8c01b8c011d761ad47774ebd8ada3af44a9899b13b6293c7798ef71072168c16980d1146a0c6c1918351142e28e406c81910d0237b4205840f06fa0ab4460867d09f2050c6294ef787c20f4451a8a3906a2168c068831a9deb1cf45234ef38d6a3bc642c8a489dc3045458e4ebd859a15b40e78ee110722e8635a86b90d6e1acc2b685a10b46175c2ea80371802045475e8ba09dc30b342b688390be617dc0e7856d0d6e1ae477089d31426262c51985a31d770cfc06a8ebb1a353b8635a856d1d62168c0688ee50d6a3b847778cf31dcd3bbe42c8a2c9ddb0b342fb85f318a60e0c1758d1b01263bae19f80bc9dd3153c2604ee790b2298a772c85915213b8e04480850d013b861a8831a9daf2b9c76b8a429dbf1ad441c49f993f200540088013123d3b762d0890b921619ea76dc47100122442485c44f0a3e16042bf80b1096213dc4854dd5859a20e2489c91314ea29bc53b8a730be23752768c77704d1244e7578913147a290c52289531336276c5208a3f0be2159c2bf85d70baa11ac2368465021e04542d085231db620e416c88ad1da2247445c871709a61ddc4cc4edb8d661ae47684913859a244c5598aad157a2abc2b688390d6a3b3642c8ab69743148c76884d30e5e11a427a86d892270b347578ba112ee26fc56e8ac315a217c42b688390afe335c2ea844b016213c42d08ecd0a46242e238890b12262c7c35f849c9d9b1684764c4b10cf52e8676485671d5e3b345d08ed995ce3b5e16688390d6a3b5642c8ae091a305840878115032623440714ed3832622cc4724ba18be2159c1668839174215fc66b85d50d661adc35c846b01623b442d049018326134c48088e49da300dc291849d1d9f002448c4ecd8ace2b042f88ecb8afe11ac54d4ec9859a2b6c55f856510723b1e35a8ec590b22b52761c2cd10720ba468d86b70d7202e40588383163e314c760c60308da15fa75fc4d31d7b22b448e4ebb87062c7275cc8411d6f0d1c1a08a389d6b2104759c335068228d2758c37b13613abe7568acf0c9a2b02756c63f0c862afa60acc1515c93aae16983069d53165422a85b69d4f0f2c752c38108113a8e3948a929d4315342a38b249d3f03241d882f89d3b036c2d34e9b866a0d2c50c4e9994c61dcc52f4e9782ea068a74ac7b100b63a4e23d86e89d230a7415081c09d1f07ec3864e8d8b8e164a745c5390a6a116a744c03d007216da743ca2f1456379c50f4e8596662b0262dc6bb18b53a0e57085f515a9) (ReplayFast.packedGroup 6 0x1b9462b8a8a981b3034489863f1e1629027b4c6c11ecf15cc41c4f65859a1aec41c85750ae63d4c37987cd118a22b411b81c703713d4e0f78f529ebb0dec1734c578386315a606c913181a351e5728a43068220fc39b8a9e981b244c0048f151e1a30346a38ad9141e273c4c382cd1dfe2dac5548ef98ae615d435d87cb059a1c8c62d86f103de07ac24888ad19fe2c7c46283e506d20e141c18c531aab17cc2a4433d867a20fa2a4c5490cf530366aa8ef907a230341bd8f5d06721e8468d81c30dc93be66aa8f651bbe3b5c5088aa9152a3bfc7b38b010f7a1cd42a787f50cf61da42f78ef90dc53d9e6ef87a118161b8c7af847b10622e4c1608df111093d9676b8af69ec71b9c3718f6184f607727afcc390ab93d767948b009eab0d0441f48d191a2164a7a7c5911df3221423d8b929aab1c3c6aa8f550e723d3c3638577107a3b8c4c38a3115522c0401f854f0f7a19ec77c87f50bee17cc4888771008d3d6e1c18f5983960b927aac70f1e5720f457b4f118452089c0d581f69df319ec2f98e409aab1c3c42c89a9907a2bf2489c0090b7a213c429873f0e76244c5738a4f16062be479b8a6906a22a5c519837b056e26a2489c5bd109e1cec39f870f122618e42d984871df218fc5718adf10b21f0c6aa8ae09df32b5c56987c310b2355456a49138b7a213c39d873f0e1e214c4898a431496291c51d87c30a9e1ff415b8a3910b20d445248db3146933fe2ba857302262c32489c2cd0b7a213c39d873f10a6375c48985ef19fe37c412988591e2219ec77c8ad70a9e2a72788c32306ba2b7c79b8a5d06a22a2c1bd8df69df30c8c1668b770e7e1c3c2de85771dc619ec33e89151e2220cc2ba85731ea21f2c62d86f1006a121c2db80d11eaa0c24795837b0322063c1738d1b017a06ac77c4f2b9eae153c7958a649eaf2a0c1a88a549eab147c01a83e507c63d4e58581eb11513d4657d854f15493c4641c85d50bae2dac35e84ef0a3a043c2698edd8906314a48ac73b0e7e12742a78af4922716f44298323109e3734468c59101561b6c17383791109002675789130d8e00244688abd15b62b9c52789d313162b342f882cd1217159476e883891a3245478889151d5e242c51e8a43149a29042b285f10b4621042eb867d06960cd41a388d092173abc48a8f0b1dfa0b34363856d1072168476b80371576261c4854f4f907a2b62485c5f1121524567578915155a25ac4f989b3157e28fc5608567059a17c47a78859158e20e42c0857f0d821b0c61d85d50bae19f405c80b7016211744578b1f098e1d4408986e711ca314c0e1819307060ac41344f4f8e7e2b246908a9a922b3abc48a8f469e9b29747a5ce811d553d2622e81c30dcd3d1e2e1884e9e63006c0dd8b3e922b245451e8f311e8b15942d049158e7624545578a9d1a322b4a48ac73b0ada245456f8f43988e2a7a48ac56d059a1b1c48a85a10b4630042b6803709262a642f8890b1071245639d873f156a127457a85f11a4100264898eaf122a002456d8ae7149e2b342b68f3e9e833cdc5344f3f9e663cf45348cf314653cf65be8f3b952e0f4479cc37b1cb228ca79bc3e1064e3cd60f88eaa9e671cec57c8f1b988e2aaa004ceaf0012290c5208a3f0ada3c6c51c83d10b42168c79889db1336254c4288323142e28ec0c880d9091e19f4207840b0bee17cc12f82ad16493cc639d8a47092628ea78dcf1b16fa28d46798a169e371cec5238e85988e28ea004ceaf06ba0b340048acf158215b47428a8b06f60ce468d8df703863c6a742c85915c22dac56f873b16fa3a12794c2b70672102224ec73b15450026757849d157e002454383d106f639645114009936627cc4b582cd0aee21645638f290aea15cc0048ac50e762df44288a590646288c1f08309060e2a6c77dc0d703ca07a477d4009859a00245be8a5907c23cbe1938b2880131f2c4d9896b0d8e1c3c39f8c5b15922a6c0f5854f001219ec3fe89110be608447204f29936627cc4b58b6b10722b1436086c30e762144191835114462a6c52c8f2787c20c2418380d701a6079477dc1ed115a1c1c38488c50f72121c26685430a5112761668577093a3bec54483d106723c1e1bd82e706d239642058131012a057c08c80bd119a236a77dc85915aa3bec4198f0715a61cec428832306a2296c7318db09e0f1f2c78386f10e462a72783c49315393bee5b585a315a61cec42883511cc512762b682cd0aee12741e8833906f620e468d82e70b42168c1b48e59004a071c0498037089e043c77d449d9e0e3c9c35d86c10d863ca439d8ddf109e214424e87a11b263c6c371847908f616244428b9304f20d540ee81bb192a1c1c796c53b095112763a5856d093a1682795c3511525127639d8ddf0ada15dc01b84871e3a1c2415087e90a3614dc78f85a31dc63004795849d152628bc1a88cf314c93cae04880df01aa00ec0fe8a189e533c1c35d897d140a2a3c7948af50f421cfc371847b109e2e4c2c488849e531aec2b685770f7a16842d18aa30d7625ec4e18a030d861b042b687350a9e123c3fa849d0ea204542ee4f278ada3c9c79187a11b261cfc3718ddf08f63ca45ef8589110a21645c98a909e533c846238f249e4f15b42d085a31dc600dc2438c011e4a1cd42a7848f092634843408f210bee17cc0b08f1d0f721ff415782b31649)) (q (ReplayFast.packedGroup 6 0x21427d6c5691f571b0441c4fa98aca20e27d3c2cd070a02e417349138012244c7d2c85b1e253e8e0ba843c9f430054008803a9f3f1d6c27a87609ec31b9c37181bb1ec13e763c98f3c9f371e7c3744f99807e130a79ec7390dc936c63bf854d0fe930160e78d1a922700242e5885b157a3cf448986390c862b342de8b4910a603441668f07152e0d446d88a6892273cf44898c0515e13cfe58187c315f1301655e82cd1f322b347838a971e7e20cc6028b7d14d20f8418480db14653016387873f0e762c0c5558c0515f13c1e16683d11e0d3e662de8f7710a61c3c39f873b16062aac57c854f1e6e1f0c53487fd06a20adc54b491392263cf619f8a3292273ac454b81cf059a346c1748379070a0e0c79e818512260f241f0843b06a229a2489c91314653cf64c58a130cfa1a0427c8923808e24ac3094913859a061407f80f9061229a479e83510e1e11041538228801300244898a4f12463c3277ec73714753afe13c81dc924728f45218a410be2159c31f8923148a15fc22e8ed90dc61e8475f4ed98e7e3afe51d8d211495248e31f89db1336254c75f82db05b217c42b3857f0bae175433d846508da11ac1b2810f06c2147458f892318a6154c0e68781056609a275fc63f1336254c2f88567107215fc35b86b90d6a175c2ea867b08da045428e8ebe9227244c76c8efc9f2f1f5c3824ed98012244c5588acf0ace3e2c76c4f9595163e4e4d08a5c9f2308d41b74f8b867e289a76ccae7059a3b6456e8a27016e3e2a7c7c73b0e7e3e3656f87c315c53e2e17481c310b22b845b58adf0e763e263738f8788ba160a7c2c5f11f07159c625491380123b5c4894f5b8c0e180c5914ecd859a3d6a2bec8330afa1b52489c913157a2b6c2f88567189628ca763c1c70396326a489c2cd12262aec4c389cf141e2b642b385f10c7e20e42eb85d5021e0aa608a81131dfe114461d86c3098e13343a888a9163e314c585838303960aa41344913859a244c31f86490c8e2abc7638ad11f063b347624f8393ee26dc4b782cd10a20c8c5128a9d016e0ba41738c1d038e072c1c286771896161c777846718a53b364fb89b712de1c3c39d8ad3153a1aec5c58c5b107212342b58f529227244c5578ec715a23b347624f818bde3482766c9f7136e25bc1668a25153a0cfc05b82e905ce070c0e381cb070a3b346298eef16d6160c569845d1eff1cec3734eef8ad215ac58f4ecd8c061522763cec7039e2a7458dc72f16a5244e4898b1b1d9a159c2f88c4b1ddd3c9e39f8a2e9df7213c75d8a2914321cec79b8a2a9ceb3bd479b8a52963739d458d8323067e21445108a29143e1cfc2f88ef99a4228ba58dc2cd1ed22ddc77c85670be220e42eb8c4b0cfa1b0c08781150226265c58d81929df30b345bb8ee31ed22acc4d78a8514422a6477c883916d61b0c55a873b16fa3c9c52b4ef9935e3b8c16685751df22ad439d8b7d14ae0f841848efb1d553bd6546873b151d39d616683d106f60ce472c836708122ddc0438a21132e159c2f88c3a9227244c73a833f1442287c779c5671d8717c46774e75839e0b3473a8833059a0ba45bb8ecd016e275c4cb8ec29ceb20e42b38ecc92273ac40e782cd0d6a20e42b3896713de288454c872f1de522ae68d8385070622aa004c009122639d45738add14863bd47bd8ae49deb16f44298f771daa1c3c19185bd059a073c35a8d469ceb244c0048e75148a293c5208ef51de13df63968da29deb3bd47874f739ed220e47a0c57511593bd631f89db1336254c2de88531eee0c8c7a081c91dea28e41a88a17146a0b4c1f083091d563da406880d701a607c40f688ad0b6e291c462848717be13343e785291476153c5254f419eee1c3c2de86b519c61b54525845d0e7a16445238a3b0bde3b245c54ef587a21c3c1918a170322103c15b82071496316c77a4e75922600247a08e751ee63dee1a08f708f1b1e3402389389ceb39d47b9caf110b22baa73acf7b1cea1c3c3978f251ee53dee31f8f219d8a2b6a73ac1cf059a3dec73a8b0515f216f45ef885315562c0c191854f0cf617bc5968dcc9ceb3bfc79081cf059a16f47bb8bdf1cea214a24fc445093d39d619185bd05d202ac6e685950c5a11fc00d84551d5216cc0bf8e750cda1c3403e831504013dee7588f371ef62c1454b8a690b7a2dd27bdceff0d66073c16685bd1ef6214a7b6c23703713ace759883e9e83244c0048f6d15e23d04387872d1ee73ddc5824f419d622a5c0e78ce316063d5458285bd17be214c57c83511e813db61668f6d1ee618fc5688ad90d6a073c2de8f7710a61c3c7bdc3231a8d3de63b58c769ee73db47b9870f1eee2bbc3978aa89eef16f44274f759406270c5924f739eda3dcc0e78ce31d621ad416688390daa11247bb82e901323dd27bbc323067e2e8c5184f75839e1ad436a80270da61ddc3ba87690e960b341ae8d471a3616f41bc8385131228444e78a0f152a2c0444288b90c5e37c445682c1035208dc0dc81e103d209fc533825100f20fc40d1843c9ee72b4457785bd1542214c19182cd1ee62ba45ef8aed0a9e1ef43fe82b7151a0d4452f8a2907c23aac18482070d0203e41744f7393fe26fc4bb82cd1df22daa7b8c72d107d3dbe0e78d469edb3d547b5c72d0e6e2a82644c03f1911351e36a8d4f05d1303605585949227244c6068d4698af) (q (ReplayFast.packedGroup 6 0x3c045254fc78fa2217c5244ed99db22df272dc3d114720f8451a835107c60f941e4860513b6266c4a9886f10d60de41c4838b0876061464d8b231616191c33e4c9b8f0e1e0c522901f149524064ed899b12a6291451d88df9f8e11ac3c381c9193615fa105c4510cfa19ec0c9851d11be24043618b1e81cf039c19f8a2701ce0cfc10580091c5f058c51249018afe19f433d84f7120112ee3028e2e81cf082c00480e70976396c7fa8ab1059a0e1c68d8ecd05ce27040e181c701562b74819cacf13f625cc4dd82cd070e0d744ce8d650ed214042f7860111723734560856d10720da437281150e7622b435e8ade9feb40c456744bb959e0f841e88a5d151612ec1a8903115622df442985bd1d5e2b0454f856d1fea1cec6238adea06317ec6b244bb870e346c0e382cd05ce3b345728c05159e27ec4b989bb06ba26746b285010c0222f447d89371fee402c7b48d630f15039e105800901ce058c4208ad902c612ec2bb901a82d722e4487816a81cf12ec81881630aee26dc4fb80e7144940c60b1884115b11b3638786e48977244c55781638bea359204dc163013604620b5c16b1616150c24784bb0b421304366844908e512ee2a1848f097505ae0b58641161540be35987170da940960b290029fef025404c836d10720a2c809420b9fee172c004820b204940b64fd897320570b341c38d6510da140476690299e4e04dc1b450259f1627ec4b98a2720430b341c38d6510da14047668e391e4f1844459892884173fdc004820b059a0e1c793902106460d0419f902506d20d9c2e582cd070e359471f886d0c12096c518899710a6113680b8ee3129e1132813c013128140963218a31202e214a810cf270b9638fc806901b9c7e0b341c38d6510da18247668e2516ee346c173836906ce071c04a8ee3164622e445e901a9c4b35942f782cd070e190c5bb902113e638946e6502381a20422810ce3f11a9406e8018925119a23ec810500d8b960b341c38d6510da1824766900d20362ddc68d82e706d20d9c5918c531166071c04a9003124a23cc467902180ca019c0b1815f017a08ec3b68681021200fc2a9501b9aca19dc46a8bcd129d3c9e6f68f26889b314c45988b911ae233c80380bd02320bac0b181c70b4e168c22688ac9e4f27bc4b385cb059a0e1c5108e3f1aca0da4304900302c6057c084803f1531235632482cd070e3594304900306d11526304854884173fdc004820b203640841f0833f064628641e889971d76214480b8a1f0c86253c4eb83d107c60f941c38d651c7e21b43048f2716462352793c7890f0a3c9c5145021841637b619f8a2081c7234c4708b0b03261a046f6851f0ae2038c2d3501f8e7e2df280ec7cb15ed406e0048ff7041640661a09015867e28c277bc1cb05d523564708b0b03261bd62a186808cf3150c585420b8416403a10fc0ab1b99082e1e883e10416279c4f789df06a2214c2de89f30c863b8a105c3d107c20f242e5901501ce00cc0188035134e267c0848351030a10fc42882a70e1e089a073c387059a0b9c0568e3901563b3468d8b7707a20f8c1f083e51aca21b4304900320160db45bb8e390c12314c460864711e622cc46a85ef038e404c11d8839116e1db43aa856f089a039c29486790a860424105821f0dea2a646e68ef714b140562e59014a02f16f45115015870e346c0e382cd05ce3b345bb83e307ca359471f886d0c12400c62988b311e6233c05e809910720db4809c753047500860118021080a041a77bcef7150d1416282855ca01f359471f85ef0c12403a808c5931575403e80682cd16ee3b341c382e701562c8c1f183e510822aec4e78b0b0b2e11745548543146202b401f900b091212ea806c841141d402e68d8ecd2013071c58e50078ae2026c2d1500588f21642801c2cd1d9a0b9c459809511ba0462800c16706d13ffe42f8ae09ff70b341c38fa71d9a35941b4860d1ff6235c6294ffd81720baa7fdc2cd1f4e0b9c05881189fef00244898f8b1fed3fe62478fee9fef0b341c38c3f144d3fd64e08adc9fe71e147f8c2b30fed3fbe32a85a09fdb1e243c38b1c9fd73aec50c49138c0a3592231c8c108c62c2a004c0091226216c5274fe98d6a29227f3ca4b0f86291a7f2ca490f7a292a7f1c0b502153f86298855c88c7314c23188a89fbf1ae435b88a89fbb190c67c49138012244c42d8ae69f9f2b7c3e58ae09f132b8c3de8ae09227244c7e78a331f122a5c7eac3d11cb13e265d58b05016e0cfc1668f8905cd3f4e2b4856b11513e2605b833f06f20e145bd81cf15e23f547e98f8914d13f662b28cf29f13073c5788fd70386262c50989d315563f647c44fdb9e3a129459f4fd99d8e180c23385869faf1cec79a8af89fa70d445be870f0e7e1cec5558b0315f2153c3e18c1d1fa61ff27eac3c907c229a41a8843b030a30745554b7b867e02dc5bd4f5b83d2230458588c5115a314c7ad84629fa7061415384409fa306fc1244fcf90b6002272cc37b1cb13f367e581fd0b7219947d04fcb83fa129c7d04fc98106021c1144fc788d61cbc2bf8fc590662d4a7e1c44b10713f062b580b10b01118e2b484630afd3efe25886809f7b1f0c54748f9823223e411d4fbb951a3bd439f87c315253ee657687bd15d53ede54887bd15253ed635a8ac69f670d4450c4fb19dc63b4c33e4faf8e7e) (ReplayFast.packedGroup 6 0xf8c0719017129e164c75080ab05ce0bac10e82170ffa1f1c3e1907481c70f8c1f083e501c53a860448ea081c73b8c071894f164541f62bb83231f660f8480d507b86da071c11d50798bde18242c9894f01563bdc59150778a9e24545505075a02e21541c38d651c7e21b430487850efa253c7ba873b145141ce42f8af2a0e325dc39d897aa0c3172c1058009112a15dc4918387059a0cfc71f8b5516ee0b9c7668d65203621b40e380ab015a17bc30483e507c63734771900318a60db44799013047620e43b689cb159215bc80550598b7a3cee39d88549247082c004892320b22af479d8895160628cc4c58a1313a60b3419f80b702060ba40e181cf20c22bc422e86e90dce1da4387873b155635bc57c506981d20c6a82cc88b110e216c82c906f150a2a2431f85f11a422a0a82cc2cd15722b5c4e5898314162a4c31f85670be20f441bd836718763c8a82bcb6b15213f6e39d8fda92470b342bb892320b2274c4c58adb20ae2a5c1e8837b0672346c1738ecd06ce0da47ea8409038e043c08a82ad20d1415e491905915b6082c0048a33112a2c0c31f898b14260b3419f81031d9a415c555506d867e040c835cecd164541662bb820b0012222c443905920d641b4837c3d11e530dec794506d91162872835c2cd15ae272c4c18a9307a20dec19c840b08120b9c68d836906ce3b340c782ad012a071c834c0bd119623cc58f8f6904754166004820b110e222c7ea8a890c7e2a4c4f3833f1d9a040c1668b771506415e39a9056a01b1a046aa8fa583122c92491c20b0aee00242e5885b1e0e2a5c44a8a330b960cfc0818ecd201a2c0c4c58a130aee3e9482c85bd159a248c5555059a0b217bc555803f0a9e348426086390c86419e24385b3159941662c8845d1556403e2a78f98a01b2c0c3de885f15fd248e321854f1a42248c3fa4ef7859a0e0c77b4fa596061cd45554c5f8b7a2d242d980ed18af16f46e685911db2032c22a85ed00ae217c29984e885531e4c371420b9dae082c80c8ae50552244c55d42a995ca0aa40b18ad8855338fc2bb900f2019082e004820b15ce2b941a0883f0e1e1cb43998add15c61e844478c568417416476b8b0505520ce419f820b10b6317a105cabb139e261c166885b15b2159c2f88839209a17542eb8fc10226082a154d0591dae2aec50789cf130e2c141668fa71f4a317c56c85670be220e42ea82a90bad41963b486e8a0c7026c1b450618b0e160c3018ec6a0b3416476b8c15160941667d28ed720b22c1282fc7390f421b9282cd059146141362fb904ca0bb2c8c6298b0b163e1f1c2648528a0b72bf435a8aeea0b300247ea8a95111e2c0419f8ecd02062b645078987059a30cc5549057867e15dc01f854f1aaa3e6433d88b908ba17bc48785971c8241560558d0e9e0f0ce478350538a9e348409e868092471404491505187c22caa827c54b0ede1fd2826c10f0bad412e16682eb017a001408a84d30bb9412639a8f98a08f00fc25f504582f602a2821c19311762392820c68109f219f281fc1ff0e1940ee06881069e1b113c2d04f0b83f20c6276cc149014a032a24fc03f0982127c2614e37806e00c477489aa92030b344804c5f8c7e3c2a480c3851c6d23d658588f50475132e24384c088a30dec1b44103859a0e1462f40f98b9216d2073c089010a1a0a004c00901ce290c07c8a3d020629042fa89011e19040e073800901f228f44ed899b12a6290c2e58451120218243058ed9020628d416983e1206a2c8c62988d711e6285c19983091d56035c069809b03d207b41b4836f163e2c2c434823b0d821f3c2658758a06b0e244368f0184b60d9a081ca3d13b6266c4a98a171e022144429870f0b7a28fc51d803f206e40ec59188b9119a40f481a8b0b01b206240b68103200e02fa81ac70f206a292c2a78ba18f922e8281ac70f206940f61f283e3161540ee1c4886d0f121e14522873f149540de2a18fc7891e1302780c32306a2237c51c490193b6254c437886b176a0de41c4838b1472240450b8f01147e19f433d8185031213ec5918fc7206e28d481cc2d306662caa81bc9db13362df43878a3b1a42150c5258b0b206b1cfc39e8a45148e1acc2498ff583de1bda7e3c3c907c210ec1a88a349e032ed451c85bd1eee214c1918351146a0f8475581f1148e2f7c39d89d5149524064808a169db317bc31c86430cee28fc2de8b491b9a214c06880ab0646041450b4e5b8f122662480c6390c8628fc2de8b4910a6034419188df14720d446be8a3491bf0f44231445181ce3c3207cc9db12a6290c1ae860501f2290431f8567133a21bc2eb85d504ce13d41c58361008e20e449084510ea2134c28e867a81f3290c30280f91dda293450b8333146a21bc435890106f20e241c588de88c70e046b340f9948621045268e5b0c0a276c4cd895310de21ac1bc83890716285c231867d0cf613ec62988df146a0b4c1848eab01f207a4777858091bf254c4ed86050cf613ec59189250cfa06145da8a3913360d4421d83f107e6326c28d8ed9148a275446f8552993727740088015002624ea231ca431082293450b860510de0e2c1c48e5b13b6266c4a986490c8e240451a82d306123aac06981e903da118a480ca430c8e19243028bb5147221ac437838b0712276c4cd895319362c8c5858fc712022df451d870f0e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd45078987080619cc42c8afd0f7a09a482787570b7628c455d833f020600fc05b906d183a041c4708161032d1d5e42c8afd0f7a413c42d8ad9059a3da450789cf130e42f47358abb0ace20e436190b70706314c7848757163e04541b74e6b9422262431290a31e9e1da43d587ad0fea39ac2a090bf829e1ac285eca111312216c56c885915fa283c4e789870a8a13343fa87691e9e2aec2b3838321771b0c41c4f4f8c4a3d3a85ad05d216a2aa285ccaef039e338c82e8efea16b1cd450789cf130e0b3442c885b15fa2b643de856d10723da413486c3209e42cc85b8f0918a62c7c08a90b506dd42de1668385021e0db485ac7570bb942ce2a2848f099a14a2853c79b005600b43744d019a02429a858c029005a25a431285989a03022c0478d010d6142be5808aa7215b0d0467b50ab945e02dc55c50a98ace0b3405881150141429e045808f0d5d429642d8abea14718942c950a1806e00cc2d2509f90b627da84ec229044a0a1415c509b808e249a1c1c5dd0baa045408785f9163909a61c181cb056608c43b882689ffb0b341c28ffca13311b43bf8d26a12f1ad484ac76b0da142462b6892d90b62b5a45dd0132122368a32cc8bb161624b432c85671646119c847c5f90afd368e8478da32126358c54a509387a242326d1cb0115262a9c39b8da2a123224483a508f86820ce454a508d86f634aa845ca851d622aca844c0b71a1d421e05b8582a0eb2c14581905d8682358a809c009000241748099075112a28e45219081142d421624986f110661682841c73d10a942061a288dea0eb417400089db1336254c5218a4b20ea19243238a3b0e6a153c5d0907f918241f6838907b18a618243c1886aa0f7182c83cc38b10dd41d682e80011496290c51d87350a9e41e43fa876d20e941e65258a4314761ef483ad075149141de2a78d210a921a043058fa4a0eb34842fa885f148111ce239890f117141c61c4906b8f0a21b2665cbe70efa332c5a850618ef621b282ec0010012293c809888b110e292c51c8a43056e28ec39a854f0ffa1ef4778504b8e761b92819c3450322103a809c001149a2464809502d8d7e07ac37950258b22406e22b850708fd404e0008a3a9f17122c2d04f0d892612e2783c54d09fe1fd262fc5670afd248e36088ac9243122c226420b8156165a000c009041600044b989fb12462b9c490889515160f4462f8ab106720e1c1668fa71aca0da420585fb0c1a057c8014c5f8aee0ce41e8838713f625cc1668eb115ba0b9c5aa8ecd205602ac0e181c70b9640ca490c0010012082c4918ae715c6317c4908ab1070e359443685fb0eda3ffc5674df7836e404a490cf8b124215dc1c3902d1aca173616685cd06d124862bb838713f625cc4dd82cd1aca21b481a836906ce1da43c1876d0efa04dc79388b9117a011c56e8c53022a173c46688fb124220e40db823b163e01a435e8adf0e761b940e18b55067e412a62fcc5f1bed3bde1c38ea1859a23526fbc001041600244918ae7059a0e1c55888d5144d05ae45e88fb070e0b340b54c5f8012082c000892315ce317c6fb8d649c5f1e0c3fa4df79bee289a712c86d0eda3ffa6fbc9fb12e626ec19f8df70ca218042ff906b207937de19f857713f625cc8104c5f841615dc004800112462b8c573838713f625cc4dd8d6510da1e0c3c28a9f144e2e161f183e5070e0b3419f906d1c722d54173903d1e4e22e40e380ad0a8a22b4244905c92470d74445888715160dec19c8df68003248c105800900022e1444a891302c63c1c5424b85870e3594436860509762ae43b6885f156d250e23e86e891ab0cfc61f46778c0a039a0b5cb55204a41ea000c923041600042bb816b02c63c1c50e46758fa62e120b5c577067e05ac0b1901a82d70f444d389e712be0cfc2bb8387059a0b9c6b280ab0bde3734541816b150d11362b785a082d73594304838710da00fc1f183e5067e38fc766906d02d5038e07185928003082c4918009112a000431f867515ae289431f89f7136e25bc323833f1c7e113446a46758c7e225433b8943145e19d41938e248ceb3ecc33a8d6498af000c04a8ef7047519d63219017131e265c4eb86470c920e1c16685ef0c12182c33a85930156315c17382eb042e1ff262bc3870f921f0c585885510da1e143be90711645250e3219017132e250c6b24c0f97f216525e6c023004a0baa4c7c70f10a9250e30589d70c8e41e481e46778c7e0cfc7128d6507c20cfc32186470c7217bc3048677179a250c4c7899f18be26ca4c7d06d2079250e4ef8c5f13e5245e5a48dcd0146315a071c5ef1ac90006491820b0002038c717449b8926169a226c35d1aca38fc4ce86090bea1e144b789f71e11038e1c382cd067e38fc1738b771aca02ac05685ef0c1217d46e689b713ee303c805856f1e1a20e2000c20b00122254201857712460e1c2e590611aca38fc4368609145e1e143be907d01c600dc4a1898f000200c445c890f135611cc2a787350979038e1c3886d0efa1e143b68d650c1217bc71f85cb0aee0b34071901b06d20d9c226859301560bac012821d0412085c0e38ea10f861be437987fd0d7a02242a3854f1172245c456900709353a862f7859301560bac0e3802510aa3a8483b87fc9d431f2411d88fb117a217c50340e3870e21b43c28d650bde182471f82cd07ca) (ReplayFast.packedGroup 6 0x216482b50a5a1262a12455c2cd1156424c54348ab911222ac7bb4fd7a1262a227ddc64d20de2a22735c5c117172ae432cc8d5145d167644b859d0cb22e2c57881cf1cd62b3444b8639059a214c519832305d202ac05b8abd0b663d966e685950c463c8e22a847e9dcb2e845854e6b8c9a2b6c44b865917162bc45ba8a69064e073c16682e9015624b455e80b7146524b630a85928cb3262c50989d30b8216fc5198abd08972b342258aaa8b3b0b34339892d0b3a17042df8659183239ac6148a2316322ab2735c6590b3a17043268e6b067e3d92735ce6b059a2ddc67190bd216a28a4559844b154119662ce85bf0b820b343398fbb067e3b9418083e116ee3c8c6138aad13e626cc85286510ca619640f68eaa9f77288c3268f6590b62892772c8590b3a16fc2e08897059a3b945568a59214a2b1c2b38b7d0e763cce5b58ac49dcb225c3268e6b1dca1ef45be870f0e76216c54e8e4315a5167644b8b751e663d9419382cd112e2dd47998f6507c216745bb8fbb06123aac068803302d207b47eb909f8e52338a7ebc6390ce627fc561885b16922a845688ab30ca219627ddc85921853d9652f88590e52338c531459d859a195c32a864d1dca0f845bb83091d5600cc2ce80df03da07a441c8e6b0d6a1b044ff8b0c9e67225c5e7889716e618e45ba82cd16ee3c8c79983e106123aac06881f10b6a2b12799c859112e2dd4531899f14aa277c52c8ee50e6a2ea432886530e763d945304f238cae1954326909f1cd63b941f083091d5600cc2ce80df03da07a4462892310713b9642d8a5a925b3b942df8ac90c9a24b2772c89716ea29941938ee515da073c51782cd05d202ac05b90a315713b9644b863910b22bec42d8ad70c9a213c564870f0e7616cc57a88d1890e2e32134c757202609a44688ea9960641bc54b48d1843641bc4af89e7134e23442e085bf143a2a145438a83089700fc2b280b7067e0b3441c8583020e0ba40818ecd08ce112c06a900891a3086c83788d1151a1ca46718ee49ceb1aac358852f0abd234683788890d8e234473a884e91a3222436382cd0602213c429870f06462ddc8498ecd13ce269c75d8ef51eae3eec01f902d11562a1405b8c1d020e216c42c816115122a447b485671eca13341c148ab8c4a234210dc889059a2a4c1e8837b06723ac45768d1b05ce102410d82071156170485548ab909e1cec57a8c5b1e4509a63ab9013115609a47998af11d5217042df8a33157a2b346708aaa9d533ccc57881cf112e0b345ba8a6907c20c9c17483090156034451980b701b62af45668dcd0b2a3aa4311847e9e67225c5c585c10b7e28cc55e8acd0aca3ccc6798b7d14d12e2e5ba8a6907c20c9c7eb884e84d30b345c58c1910b242cc2e085bf218e1ef41348ce3216e25dc55089bf14522acc827833f020622e45618fad0aca33e441c80d50d8622b2863caeb145a2c6455b50b390b2225c1668b752166430c3de826919c642dc4bb8aa1158626fc5148a5f209e0cfc08183e106123aac62980d101a607a458f8bd51ed22b42861c89716ea2bac5318a2d039e0c9c17480ab016e428c55b50b396ea100c16690b319c6297c1f083270612036c77d4ce3839e338a859cb75059a298c1f0832720eb0c2406d8a2c9c1f0cfc6984ce1816e338267fc5bf195d2e2e42d88590d8e225c1669075171633fc2e085bf155a42945638ac51b47159c5b54cff88060b345ba8da30f7a09a47078f370e3a2dac35d8c5b205a267c52a895713be296c33a8f7303de413c7b288b919fe0f941c283689c1f1ef41668aa3140625ec4e18ad314c21cd48278f6907c20c9c1848eab1df6034c0f4810316392e2e83a8859112e100c166867321662df45ba870f0b82431c3de90c316d61aec5c585651c1d430e85b8aa312f628ac55a904f067e430a863caa51cd6368457950b3859a368c3de90c707c20c9c79b83091d562ddc5518a0313862b4c06f80e12165431e52a8a6121231cd4721507590b2225c16686730e762df44278ba910a20c8c5bb8ecd20ea309c8528ac713e626cc52c8a230e6a3da43de83e106123aac081904f01a607a458e5075859a225c39d885106462ddc42785c116fa2164201867320ea1ef48488735209e42dc86383e106123aac01980df01c2398c859c1ed03d23da48598b0ca18f0b345bb8a1914ae430e05b810320da33e460e88e101b2065a848c3231eae414450f50759cd63d3e5318d531459368e5798f3714c522ae44b84031606260c5058aa710b22bec6d18ac9175216fc3878a2f10a60cfc01f835114ca3cdc57a873b15da073c35a88ab08d21b526d1c85915f60b348488da31dbe2bb26d1c8972122216457d8b6b15ea1cec5be8a6519e628ba61ac6630cc23e8245dc0ab0b051d5e6d188bb215e41d480987570c7241744c48a111552430c5658c351e9e2aea7c8cecd1f4e42645914f4fa02a1cd450789cf130e0b3442c885b15fa2b643de86510ca6159c7d6883904d23e9c361904f1e122c8c45c88ad161604547c846599d9a196261ac6250b763d3c61a86a721461644065850d218b006423f50c38c9a216c56c50c18ed61fd285ec031006a26fc0e78224a17302dc60e50b78112021c3fe46599f4e19627a7c5bb1e9e30d45d8c7ab176142d67e481cf13fd39ae42c885b15a91d5e809905d15521cd485a8acb2172)) (q (ReplayFast.packedGroup 6 0x7de1e883e10792018c8098ed7131228445828abb14ce2a5444686250b2607dc5c983b70ab61ac4213831b0467028c06541f7911a22140fb8bd284130b0441641f7829e10f440f86b0836f06b412b823a81cb123c2d04069907e070c366406381ca0b3480986731cd2018c03481f7036e17042df8209129e0cfc5bb4209859a0e1c1048529067e265c5108a23143e1fc432b864d046514a6166838704121d5c1c382cd1aca17ec46a8a230cae3fea0dbc1b706720c9c29441b791ea06dc6b28b79070e17ec1668ea8836f2de40db88f5938227fc3f98a0316e6225c84989e68fe71c743e190b6836f19cc0db41f780d2018c1c382cd0ce607dc2e085bf04121fcc19f8a21132e253c3f8908a8fe70b341c3820916ee1d5c3f88387059a23544cb908a8fe3195446a8a228eaf0b341c3820914422ab4326902083ef01a40fb83d107c20e1c6b2886d0bf61db43ab83d11522217c5444757912e08745ba86c590be298a0fbc1f707a20f84294c33f0a51173642f8a9083ef018c0fb8068843b2a244648a5a83ef0f841e881f7216a430c1c386731aca21b4838878312020872294ca1d112e3faa227ca851192295a10ecf270ca23c22034c0631396260c5058069043a17045178ab9067e113a10eca0b1306272c10e9019089f0e1c6b2886d0c1a183c76688bd126e113c4e0878a889f0b347d682e70162402a10ec21d067e28ba10ec6731416260c0dbc3871aca17348154069870e0b3473590aa80c70e1c16680690b8216fc0b58209036e2f346b2886d20e20d9c1b487830eda04dc45988dd00c60cfc5108a230bf641b2031c2cd070e2f3409b88bd11f622e45aa82e7038e025411d806500c6400c45685fb0b9e2ab47c58a98836f0b341c38209036e0cfc4cb894f1442288c7e38a1e836f0b341c3820916ee06da104c9d711aa27ba0dbc38710da1e0c8388d65138224040db8d650bf642ca0dbca21135e259c54c88b91e121cd401f890f0a8a39020b5c387059a2e2a034c387059a19cc7b9906f02d62f346b2886d20e20d9c1b487690f061df43b681370a5222cc45e8b2318a6082446e88fb124a0c9c85a821d0bf601a40db823b1dde01943e482891072046400280b10d8a1c7437c8ee50aa212c42c141b7838e06dc175857b107101a6033806918ae046210ed06f064e42d409b852918a60b34339844f1e4e1c743e1902d043914a602e805f00c2279c0fb89ff112e3cdc5b98f7484130b341c382e716aa071c0e18137179a19cc45988bd1646233c47d89250476019403487c9055e0a2480185fb0eae082438787fd044e00fc2a842098dca213c44b8a8c82d73dcc0b5832307c60f848378387059a359443690710f061df43b690b5218607dc10486011f7622f462987c711f6263c227902d04760db410ec1150b9e2c7c35e8838841341bc1f0838710da1df40fb90c3216a1db43c190711aca05ac1f183e5043a183c7eb88b3117a237447d87c7064641bc166898f089e40b411d836d023202c41758209042e1be428f87fc843b41bc0fb90c3216a0c8c16686731e4e050409b898f089e1f0c175902d06da087447a444f867e0c8c2278efa843b085c104821d064641bc3e387fd0a3e1be45e7844f90aa225c77a416b87c241bc0b581f793ce23244ef416b870e21b43b687831aca17bc838906f07c2430c85a83e3059a19cc4808f09116622e445e87c7119e23bc47d8b5505ce05ac0e380ab1fee17ec45680bd0ae613245c28839089e1af429481f70fe21fcc11380fb0b4a2a646e68a8711922962861c9571192257a85ac9a71192267a859c3871aca21b4838876d12021e0c1f1816a9ee70e1c16686731396260c50590ab1aca21b481a836706d23dcc80cc339064e40627b9c1370a0222f449b88b9070e0b344e08b5505ce1e2c0e380950ea622b47b98fad1e4d42ae1f083d12033299454988c9912e2dd2119c565070e0b346b2886d20e2183c306877d0eda22cc45c8b2311ba2c2c41c836706d208cc08c809b000a169424988c8a00323545184ea9a0023fea734c0e5070e0b348098673203242bc82e8ea91aca21b4838836706d21da43c1876d202a39a2836c09b19f13aa682e90151d513f1e2b285a1091e422a754d05d1d5216ec5548acb14621cd401f906d0a8a3f1a836ca0f139e40f45078987070e28c4836878310d940660728387059a404c33990af21563594436907106ce0da43b487830eda4064734c137059a0e1c5e6835d16aa0b9c6b181c3038e283c7348b2318a622cc49288f3119e1b9411d870f00ca01a41578ba10512400c2a882270bf600fc3ab50aba0320f8c1c382cd16ee0b9c76680ab1ac635944368a0f0bde24043c1876d02d617ec80850a590be2b62845cd6520e23f5e307860d1e113eee2ff86011e113e4642f8afc9d533aa46b18d650bf62aea754c3e31d9a0b345bb83871ac635944368a0f1576183c306876d02d5234e2f785928eaf045408780bc8b3b01ec07942698e6e2a9a10dc33b187d03963ab901304d21674754821b01ca16fc42d8fbb20de2a1a455c52b0abd039610d888910b62f3c7dd88891fae194432988ab214a422c84982cd16ee279c4d38a8d039e1ca47c882e911a640f405b80b101ca3aec1848a52a14b0b34852837b05ce02ac85150a5951a415e82a90a29157222445590a50ace424c5b98a8f059a) (q (ReplayFast.packedGroup 6 0x34005800f0056002462889891bba24ec4ac896508d60b2c4a58947003e0c9c0e7872f16a6343c69386b90d6e02e40588fec98a30024014802b18a225541ce82fca27b0804386513b8f9e230289bc83f005a00ac38786e6a26b025408b4c5198a22562835c39720d50fa61f4912181ae0c226c7cd8f12e9446601680290c3e165a004c95922320024007800d001625044a6800d0016003c8908c51127543562de8dd68013002c006800f223225344ac90d500122572898c3e1223b0b4c59540099116448400450d5801a002c0079121127625741f082d3226244dc006800b001e448449d888b10b2260442790d5223a24ca897c00f001a002c670c5bf12da338449a50b1801e003400589930b8242c288cc95d12b244bc89a8955065644644c4432b92b20cac42051398c1a21aa89ac00f001a002c8989135221144de2df896d165624d289ac2df07c2018c007800d001624d4898913522620b4c5d48b2b12d944d639f89c112f144ce16f8062a2630ca44a8512f92ba003c006800b12ea44bc49d8d8f1ac944be014800f001a002c015911905f644b663d8940a2570a24460512985f6104c17e5127888e1342892c0e10b45241645989050735448e05b8efaa23300a40159118a23b07c488e8306a24300a4015911f87660bf2195c3230656446a88ec323064e446e3358954a2330d4c17d5117852e0b1209ec40f0276102209cd117081604f409c8cd6a22f050c09f8cd6a22b153c49e51138c763482865c00f001a002c8654d8f801e003400585ef0c0a363c4c9510fa21e21aa888cb531279443e41c86c90afd44360e486d2a21720f44a0510990822502883c3331e6944162df9103912e2f62880c487097d43fe38290fd8e121f7c10050fb807e24f287cc3811c1543ae15b9032a133073c4a58947003e42648758b52a1ef1adc35c8b1ea1eb003c006800b0e7a352c49950f3801e003400588971126258458a801ca1e30adc877c7c30fed43b619f8934a1d71adc35c8b1ca1d31ab442386a8a1cf332c4a650e580f6157a871c2b7135943862e08dd6a1bf124c6ab50dd8c9a33ca86dc64d1a31436624990d78c9a168286ac00f001a002c387873b0e7a25e4671801ca1a712a438650d1892639e2867c77d003943363028bb4a19711ac49e50c988da119458e50c78c0a21ba861c789072621d285ac5bb0b2542ce0e88d8aa1571e7c3ce805aa117015c02a87b4a0db0de417e502b8926408639186f6a03f124c6fd5019892e1264586423987720eec02d41b1851206c411c500b87220ce40e78ffaa0071ca473d5001872a062c2084ffb8da63fde41a82e49fd705d40d04fd7869e2d7418c80a307ee03ca7e3c9fd002600444a24fbb872e3e2e3c4886c9ee71ae416788389e6f0d3c18c4ccb8f861c446654f138b7a16ca77fc5bb0b213bee1c382e69dcb05dc078428d86120a341854ea98ade122c2d24e6b815a0b441734e6987220cec17682e5016602b441a82cf0da61b543c3878908c22c7266fc895203d2ef62c9859502b22ef25a6ce9f16992c8635d8b2099831b7436f851883ef004c00a803881c733040718ef703ed087623e86ea81c707dc80980e3198208742dd8ed71552337c5654e418fae1c1a66fc33f070e0b3408182e7015a35941c3867310da3b3450789cf130e1404793900b1e1215b42448fee81c7038c660ca1f198233dc5184cc1868228c2608c029005a1662602c5591821230e2db86cd8a722fe2071c33f03ee0e1c16682e70156038c10ec33f118507de0319013043a07da225c8d51465087610e889307c229a41e88a97089e2af44c58a1313a628cc5ba85bf0895113e2e08b74843b0f44166821d06f2113c36688d514391b361bc889319821b3446a89508d9b0de45c988590d9a15dc46a90c7171728a450f86b5039e2c6a366c8930e7e21442128bf2889f087444983d107c20b3472083d1179a0de444990b1089e3a0475d884f067e1cfc6028a8c889f224c6808b930ab61ac42138852843b0f441f082cd089e08742df86cd12c227a450e8a87150602dc2b28b8b19be2a325c5c8930f421cfc44286991bde20c413986e48d9b16fc44983c919821b345c5897912a225b4670cce112c92e2e4498e6917162212734c89310b2216c3668bd3033e10ec1a88a5f14b6397453146cd8e7e1b3210ec89307a20b3410e8e811d76213c19f80b70e7e343c546421d91262f7c1e883e1059a2dd4530885b10b208746d18a62889f224c2278e418b8216fc52b8a85155a216c5be8859155e1cf455b856d1bbf2dac55a444f91263404858844f214618944428bd3109e053c47ac8170d6107de031901303ee23d4789837907a20b3476b898914222a545c98ddf20022aea6efc7a7059a16ec77f885b159628c456c856d067e2dac57b8c57180a2bba62bc47b16cd2f3e0448083098627aa5e6c6250c5218641a4896917262a1247acf1307a20f241668ed7152a2f3447a8aba979b22343128eff155222143b487a115de073c35a872f0da52e2e34e843d058237ba5c2c45d04152de63268ac283ef0f441e48063059a404c0fb8ed7160a2a5447a8379200123d651880b7067e23d46878aee91eb284442d8ad90ace216457e86cd0e722dac57b47f18ab61ac23abc45508f91b3644687a1110a377c6f782c1087a1a844184529858210f212bc5670bad) (ReplayFast.packedGroup 6 0x300a014c00d0016003c0149172a2eb1564413511583220412670c48d097d00a60158979005225a4007800d001619ac49d911512ea45d44a6888919c2214a8bad11512ea0034005800f0cd624ec4b0917b112645d400e517b805225a488a8975001a002c007866b127644be0158979225e214a8bac02b162a25e2016c60500594456006800b001e19ac49d802912d2258449a893d032242e2879c0d1020900b689f8837189500a64b0800f001a002c8ba90d512da24d401490f312ea0644321802d110e25346c7867ca1e70034005800f0cd624ec2bb802b12f242c4879894c805b003c006800b003a25848ba893521aa25b40c88643222a1a02014c00f0016003449a88530b8243544b689750c86064433e802d005245e62f78596a2ef19342d15175801e002c006917398a225028b7c63f1a7943b631f867ca1cf15b431d85a2a14f253488c891f20cb15b431d85a09eff00ac4bc800f001a002c44590e69ba318146734d9f801a002c00783230cd643b449d4d6791162142628c02b197625e24c0c5650b49014e101807901e500ae016802b18a226240298981130a1e846e84981801e002c0068c5113123dfc4998053214e2604016802b0f76359c375876920ca21444458d9ea0cb00ac0168d670dd61da402990a71302003c005800d18a226247bf89330f7600241a88d9fa2da25826b3cc5113123dfc02990a71302003c005800d12661eec004802d00561c3c6b3835112c20adc83287f69acf003462889891efe367c8af896500120c746b3817d01a2003c006800b127624d4079833f22dd457e14f82029eff00b40158f7e9b3f457c4b08053214e2604016802b1b3e1bac3b4800f0016003449991718f7645b615b871d0fed43ee007800d001643ec0838109016e064485889749b3f014c8538981001e002c00689330d76457c4b08c511312359c49d80090e1e259419c917104060c8449a803f22da03bc4b684931b3d45b6007800b001a24d4068916d01e545c64b0800d0016003c6b3893b06722594387800900f2459c19080d1126a03cc8b7c03f22db43544b4916b816e041a8b3c1e518b5457e029800918a22624027800d00160d4444583190636214c428873b040601e4149843f22bb03cc2df81a280a70034005800f18a226246b3893b005a00ac8ae8063125e014c374515d80160034007894d18a226246b3893b001200b40158cdf1ba2258489bc7691625446e15082029acf0024014802b069e0bea029c05100a6218442e87b298a344dc1918341223530460ce86a8835706cc0d582e492b30b5c2b588388aab147c2aa45218d0614842a9432b88be2c72004c00f001a002c004832b12810026004896112b20f5c007800b001a31444aa8029005624d417e83791822459c8ae89950b7e359c4ba515da2ba00244b0895907ae003c005800d18a22554014802b05f624d4608884d22ce252c4a3802d003e036c32a865712ca307c01f86e712f20c3418481e903da0b5c4628cb711594576004896112b20f5c007800b001a31444aa8029005624d417e83791822459c205819112ea16fc2e0896d1fb225a2608cc5112aa00a401582fd06f22564005800d001e457c169892f22d625344378c5112aa2564005800d001e457c169892f22d625342f78c1112d217ec48f800f001600344ac82d322b945ae014802b07520bf28b4c0db0619457e004896112b20f5c8af916798a22554191866aa2cb17ec4375163910e2f7a8afc95922be0c1a8b0c5670bf616028afc00912c2003c006800b22be24d40c88975221231444aa800912c22564014802b05fa0de420481f1056e25f45ac8984a2bf31444aa800912c200a4015906da0da102a628cc5112a14576431892ea2b707b45924d77892635da8acc7c30df1455e15b854f0ff93d661c68f58a2ab097420451538c0a310a6b0cd610b6945461c883d705960c941728307040e452a8a7c5fb188545360f68306a2970e442045009839640228a4c6150b2d3146007800d001631445d5894098a32564004896107ae314289fc391187d190632086f498a300244b0800b001a003c89f894d072231444ba819112b20c94205513f8016003c006913f132a2594628897521aa25a405b800912c2451e0c88c1ca27f31444ba8959001e0034005913f1326446448f91438ada18ec679513f92b2036c004896103220c9405b810498a32564165800912c20c9489f90b1187e00246288960a27f2564165800912c20c94007800d001625341c891430b8244fa8a1c00912c2002c006800f129a450c8a2c5ef1885450e0048961072225641658325005a00a42cc913f987e25a27f6c35510a53146007800d00160e441bd894d10ba24ba004c00f001a002c0048c511d5321744a64c51801a002c007800918a226244ac8fed13260034005800f0056377449d90e11bae24d419489750b7a25b44b282cb183e00fc32180db1296251c00f810707d20c2c14690370b463aa404c81e916193fb6006800b001e00ac0048c511312377449d89591fda25e449a80b7227e25d444b8965005a00ac60f86e7001e0034005803f06520b2c39d893303e2307411382e7060e31260c282a7189145060f88e2ca27f0034005800f18a226247f68979228244fc49e51418012003c006800b0c7e218c48f513f8c0a00b4015886b1a421da46e889849fdb)))) (q (q (ReplayFast.packedGroup 6 0x5548c3518d85ee462e1d283a700b5462617d82f70dca1b9c0aa8515230f09f402d518590d621bc3c1838b18a5460e151840100f61fa28c0c76b187945fe2de8590a2fb145c0ac805a9e8315cc7a051778bda218c0b78147025144be442912d8b2e1b8417e4ff79fee1b5265cc7871971066644a91190876066402d5119912a44461608438a213152433d867d0a8604ec59250fb93c2004c008801512e1438630a90b4a1ab009c01286d8a197256416a88aca163011c49c878aa15705f407850a7818e03240954fcd93b2004c00a801112693f2e1658325060d180e2a6860319b5063e0c786070cf93e860be80f29eff05540654e9594763a266238a3e9be32d34183830903e2036c5154b4d958a3cd4538444d888a1132004c009169908e60048238986b002461a41f7801207da5d8c009176137be00490aa977b00245de4de380123f2a6ebc0091f41367e0048fcc9a1b002474a4075801201d2039c00900e500e6004803880ef002403b403b801200ea661c0091d1100f6004803c939b00244e64c1f801237c23d8c0090f612f4e0048dee8f3300243cc4b938012378a5a8c00917a52d060048b92964f00245a0499980122c9a02dc00900b511be41c886b1c7e1124304860508dd262628a847e92fb1c6c86f497988fe165a4b2c50709cd1c660a58128889f002401d803912f20c744b2888b12822244227871912e125161368248871f00241c747198012251400e8073007600e401e807500ee216c42c891f0cda24fc3f485b90e1a265449987191612439c1818c5a92f325944458941089e00741918d6292cb0024227801d00ea01dc4b2832306a6250442c87e9139a2c24499496592ca113c1d9800900ea0bdc4bac27305892596004803b007225e418e800912ea01cc03a896492f300244ba807300ea0d344b24947876610744a34975889e00741d9843906460d4c6b1894092db053c21e496590ba10024a5c1530345113e22783532259113e004890910b6247c44783b300e600ec01c807512960b044b2888510ba37c442c892f089e264c17b82f9064224fc2b381df02ae25c402d82d30a261b8c39c8b6b126525963d0895183be0bda4a5c88f076621742278438928f053c17c444f863a10021c7c7b90f862734499438d83be0bf20e8c565203d00a65a889990051041606c86570b4503ee3ea86f280a30734014c1c91639007e06d8104801f02dc628400d81de0c6a005c897089d00264a88d9f001e003400580290012007c897402b8f120e4c436401f8052367c01589790012003c006800b1bae00ac4bc801f03a2002c007800d1986264c6cf8051071a253488c891f1082262486a90b112da25d415890e701f6307c114401f8016003c0068cc313260e3c4be8d9f1efe01444a691090016003c0068993005625e48588975003e00743948d0d1279007e0c8802b12f2073c86a896d1296251c00f873d21f6259460f80d9007e30748be9037044a08a40598469050a2c924c2c17701e50146014838f12fa0b7c2018051005625e460f900a80a300ac4bc800f001a002c3b4877d0ee6261449f87d700120144007835b21aa1cf47cb870703fe41961618df29eff002c007800d005625e400480291b3e375e4c683511ee22502661cd9f016e375c661858298a31cbc6284dd7805625e40e7883705d1330e01590cb12f10e361c681d105d925a6249906492c315b486c495583ca0344190438f801e0034005802b12f2330c4aa800f001a002c6eb89610052367c004834f12760e3c49a495592aa25d44b4896d005625e4007800d00161c5c6eb8961005200244c98f7f069e24ec0e789650926429c007800b001a00240148935069e24ec01589791296251c00f8e6892ab00ac4bc800f001a002c4aa899321c2330a4aac02b12f2003c006800b0052002488881cf12a94446007800b001a00ac4bc87170d6644428b9c0d922e505b608983cf02d945ce3278cf8a1eb0ac40e68220a1331c5c249846b208d25a6014802b12f20024007800d001643d46eb80291b3e0034005800f1276258449a835b21aa25a41c7c0b7005625e40e78d4d205e0bb41748267071e4262670c03f19c1255687a8954a2bb1804437512f92aa0d3c88450f5869e330a84cc02b12f2252c00f84ff08ca45cc6294f7f805625e4007800d0016330a6ebc02b12f200a4004800f001a002c1a88cc399862502687c0ef064125761cc80b305d9013e149843e8053367c007800d0016013c3878029108a2502335c56d22ed00a602789650052367c004800f001a002c335893b1a1e3dfc4c990d51bae211c84c90f517ca00044ae50f580120144006800b01e60c5c03c8171040610fc39e82c4a13300240058319063a0fcc0794f7f801a002c007866b127600ac4bc846b0e1e003c006800b21ea3144693801d017202c43c090989b1f14b42554d0f801e002c006866b1276002444b844f225e25a2628c1cf1a1e20d45a9404f805231444c48b6d0016003400780291ace2534004866b127600ac4bc8d9f003a27044978be507d601447bf897d063207fc162804f112e363c6d3404f809e002c42b843f02e245727bfcf7f10a145f60158979039e003c006800b1a4e1b5481787690d6a25f449f87d71f2e1c1c24381e5097208842a082a7105545ee23086b70da945ce4a3801f05a20b3c58f4c0381a2) (ReplayFast.packedGroup 6 0x27c44f68cb3080e478c50287cb14121f0c50686b318da27644fa8c8f0f72023c046803f08d630f43b484bf105a20ac2438847066e01b403885b310be19b28f1ccb313b2323c20387b9066e27f44f6803f08d63e6425f854f090e283439e870498db101c65987b9066e27f432189d913da31b45d789f1141a4264502873d0e0a121c8ed4c6d996627b419b89fd13b20644321859b0f6a101c64287b908061b1c1a2803f0e5e2ebc5068c6d140a124c8f0c10b170a12fa636cc85011e0234037806d00e21cf44178c6d0e0a12a422a801910c203cc2c883fd10960c6a8efc0f32325477642c88a0a3b7190c7a251d984c2099c20851d78a0213ec34146f58c8e1bd2203cc8f080d362e35986f2805b0cec0164407907a28442038a050d661ed44ec86f303ca475c42e8d8b1429475e19b89fd080601bc03689e507fa3f5479b89dca3ab18fc2f8867c880f1ed419b89fd0d8e012c7be8a11080e28546d6886b1626380c436860513ba28341bc838113e20d3c84182f705f227942de81df03763f5a6d6c77d141a1cf46d651d18ee61ad464686d31b330de40e182f69b170cdc4fe806f00da01c44308863141227e42fa8dca9aff01bc036804b00920f0c1fe82f7063235160dd81de880f1b1c3da8f7d1422100c037806d0096216442e89e507fa35141a7831903fa077c4dc82f7080e21ec4294d45866e404a3dac9e1065a35fc6808a050f6a3dc450848a58f02314a3dacc8f1afe1ed44528a0d10b2380c3b58a08914b023c0468d450e7a221c8b187d71062229450487691b1535fe3da89e1065a1ee47b88a110f2a28146a28a0d1a271ef442c8a088f2b1f0c50688870f291ed64f0832d066e100c047808d142a1ed46bf877d0ee628345048d13105620b4387889f0e7a28144f686b303e236643e987d507ae2644040894918fa0c3437b82d505ae123445689d901ae23126ccc73d1b3228126bfca1500de01b419b89fd00e2387c4fc8d7f10d935e63de8e028f6b2854363804b009a35e43da4db5855a23026bcc769066e27f4036806f00e2387c68ac85f13f1344e3dc87d7140a34063598cad8e2e34921a4c45909550cde4f68d15069227946da8d0107a2224c5068337142a0e0415b8c4f08110d266da8349189f0d144ec434981160d240478cad13e2344c50885c10d5201b403891d1069232b44f88d1314220cdc50a8c4f1b6a01bc03680711b9a02ac8eb89e123aa0d2465689f11b9a45fc68088930b820cdc0258071009a031c6bc85b710c22fe422a87b3121211fc0ec904aa3af32b44f88d01112628342e08337142a2184504876d162627741a788550e1e33c28eacc9b23a70e448e7c2cb05cd313e68088611412344c5088893189d36d668089e9112e284444c87311419362600b81289a0332b44f88d010b8234521a4ccad13e218541a44d2f872a3446307886e99ff1834233857e99db1cec4284cad9a5e166c038806d011e022c6c48d110d5a19c431c8ced141a0cdc50a8d010aca27640468cf30b4227842438cad13da311c5028db50e7a21b44188f971afe33fc66f89e89a2315dc6c48d011a5e166c64285c499db34bc6c48d010b3615dc2e287ef066e28546978d890aca2764047808d0116321435689ed0c72311c5028ced13d234441a9885108821cec1bc91d29a2315946888d5f80e201bc0368c9b011a022c1a880631abe10fa676c9d90aca27b431c8c47140a01c4036806f19da326c19d80b7056e00fc6288b1314021cec8e74ced880618e42cd89d900de01b48ea83fd19e633b42d151d580e201b48e8c8630ce136e619782cb238d36266898a111126283444b89e91b72281415b8337142a27641a2806d00de01c46c485fb13f235fc8e891d39c1628028e8c337142a1cec4f6803f10da473e4f687350ed21b940e182289b730cdc50a8d131422225c4f48893141a01b403780711b1217ec4fc87c30e3a0adc6dc87f69aff0e046bf4db9942a1db46dc51cd816e0bb28d3c1d905f936266c48a0d112634526c4c9ed1a5e159419b8a150e6233bc5088a011b12472a8cec73517db00fc1a28bec9b133214423873b233a3622697c9d9066e2854047808b00de01b403889f51842344c50885bf234e1aa4449865b141a27e42fd85671a5e28042b385fb23961c3c39d89ed140a1f0c8b0857f205a3fcc233845f1915472e8d0857e9813117460451c9870221b268bc39308110cde19b88891422223468b4cad8aee32b28e3c3d71655471615b8345081133fe500846b0ed2282445286b50dad0cde047808b238a1ab4680806d00e20cdc67f8a10a38b18641a44d17912227a45068d171ac5470e17d80a3172547060c4867ca37f098420451bd830e102a8ddc78710d546e62ff886aa36f07ac456509ba136154a8dac9250aa546ce2fd8d6aa3631df436851af8bf621aa636c08f011a012c0268d4518d946b63028d6aa3031c9c8c051ab8ed232a28d4c0ab0215469e2df8d00a34b11ac2fd857ea3470b2c1668d5f13c1079e15781e7044d0a3e1f387c9055e07b414742dd915e0b728d0c45d233f3024435519d811e022c31c86430d5227f28cdca15199628325d6c3eb069a01548cc8149029e0ddc21b886105222eb417b5199869a0be28cbc38114a1272641b89c8a32b29446d98a7aa3270c748af831aa323055c612918f803203328c3c2fb05ee)) (q (ReplayFast.packedGroup 6 0x27a40ec8b5f0406464c50a8d230c0a0be42148d6c98db1c3c3988a110092280439d859b184245fc453833713fa27c4502854f18da27844ec834f007e3e64233845f1a0e070c0ec8229044a464c15981eb01a2322c0834d079726470c00b919298db0124500873b140a1c3c0f889d9007e341c11289e903862d7c3748a150ed21e52453c9f1140a01bc0368071193631b46b888a713b135c6038806f00da326c636833713fa27844ec80b7183a00fc0c8810713d203441a88be5000227926a4c795142921d61bc88749a171cfc5b74cfb8e6a31da655c0b706520b9a3cac79513e20cdc6554ccf8702438a635c0d10b4d26461c3886c8f2b26443ca8cfb14211e564c88c6b140a1c3c0248a0113da1cd4506879513c2337c4f48ccf13930cdc4fe806f00da01c42de89d913ea0d140c886430cfa237c6304795932231ac502870f060235244e481e50e12121c68585bd0f2a27624e4c30113923526642833713fa18e432189f51b9a35c45a449c99a1616f44ec89f50666272474e4d0b932231ac5028049140227b439a8a0d0e1e333e6e08f3a98d71c8c4f64c618bea279443189f8932331840248a01066e27f44ec8d0b0b7a27d46a48a050e7635fc243870903ca36ec23c899113c20ccc32189c9939233ca4c8c04914021cec38287b90e12079419b89fd13da276401f8577192a24240488ccf0c86283466f89e903220d14589810b0cfa089463589909b7701245008d0b1a92281439d8d7f090e1c143dc870913da0cdc4fe806f0dce06ec1008dbb18ce28326bfcd0b1a9228142de89f5066e27f44f689d9007e35fc5068643097e11748cd8dbb8092280439d86e313b201bc036807119be27a46dd880310a20d3c5898c9a9b770d140248a010e761b9c0e189ed007e2e743834d7f866e27f44f68e7913b135262de89f5066e27f44f689d9007e124c6bf8049140227b42de89f50926023c046873f1a9227a444a8cdf105e27843dc8d749a9327b44ec8c85066e27f41a28191092600fc8f04d0b809228046a48f3b140a342c6dd8a0c9a170cdc4fe89ed13b200fc642854f1f32130422e8d0b22fe27d26a4c9d9009228044f6806f00da01c41918d490e7e1cec5068a051b8e27a41a9835119362784453c1f105960cdc4fe854f007e089c112830b1f32130415781c7088a12444534dc7866e36a44fe4d49866e27f44f68dc1141a153c6a48dc713d135261a983371b82283480989e5199e1ef46a44ccf866e333c4fe4dc180922804047808d00de01c46e489e9112a2dcc6e04dc9866e27f419189ed13b200fc0c88b1313ba0d3c4f08dad990a042c08480ab01b637344fa4d5f837a077a68ac0ab05fd344e1e58ccc9967005c0dd8b92936b0b2c1854991866e27f404089490c12182c45988cf017d229e4c880811292035c0698b0c8f6b006c25447959d3a27d2203c7c70fe9022e1c48f8a809332cc3ca89f1190a101c4f486c70092013404589b50b2634d44f6840713d222545068727066e27f42a787b5111628546d68c850f2a27c44ec88a713ea45fc675c45d1f31229e4ec888b142a2254506833713fa264404089490c86319c3e387c910da331412f907681171ed44f6840713d233ac5af8353142a36b40458895114e1c9c506408b811a022c7068440914f1e544f885bd13ea229c20389e919d62d7c50a833713fa190c4f6806f00da01c444a8a0d1a42217c2fa89f899d71e544f885bd13ea27643da89ed080e27a4046808b00de01b40388c9b1a2a121c6e481cf0e5e0cfc4538d131abe278406d82cb06160794384884d19d611026e4c9ed080e27a419b89fd111622544238a15141a1c146d687270f72319a68ac79513e216f44fa833713fa190c4f6840713d201bc03680711b92222c44a8a15141a348439385f51a2a229a6e4c33713fa27643da89ed0e5e00fc4538d131aff3ba45064d13811e023439e87d7105d1ed64f6879513e2321420389e90d8e0234045806f00da012c0248071009a281435987150f6a344c4fa8d7f114e27646e4801908fe165c0638c9b10c221648f183c506a211026e4ca051a2627d44f6849300da03cc8d1808d011601bc0368353087e11041ce84011b922d728d1cd1300da03cc4fa833713b201c43378c85011a022c0378049009a326c065859708fe115c8f1835117ca10fc09491a30bda20e42b689f8a3c728148a089e0a3373a744f050c58596393a6bfc6c7080e27a43ca89f10f6a3214024804d136a164c69acbd9019526d600c89b49a273214024804d1b9a16f48bf8bd908fe323e00c80ca8f6b101c4f4888b112a466a3cac33713fa1e5450287b5142a36b465447b58f2a281420389e900de01b4038888b16be326c647873d0f6a2142647c40713d2222c038806f00da2d7c64d808d01161ed422083a300c62792636c33f13b11ed619183510f691e56038806f00da101c4f48c6d142a2d7c64d888b0f2a1acc64788510e1e34d2647c3511a022782636c40713d20cdc4fe806f00da01c46658605141a22546b6832306a60d4464d87b593c2276416590888f2b1acc20389e9011e02343dc87c3141a2254416882f0ed21c3c61e89ec880f32cc3da8c6d13ea321420384030d8e0cdc0248c8f1b9a16f486280cb069e2f743ca8a052106283468988a08f2b0d3c3e58795141221846bf50c5990a45fc02690c4991f) (q (ReplayFast.packedGroup 6 0x3432009c049002500460248010802b012400a4c1f8092307a3d8c0490f612f4e0248bd28f3301243cc4c2d809230b25a8c04916a12d060248b40969f01245a74b2780922c9a59cc0491671016e024805aa45b099c482522b8092188430e805a99d31ad46745229867639aa913c27b05f9409e0248015204d489629c853d19a9488e3b98ddaa443012460f87b2a43f0f5c549521d94ba07c456f4331866220fa287c6ab0d5e143c2af518b8092462a90dc279243305641e152178c0a372a72dc049063a1c2472d8706a42b16d4909c0a301e148461eb83e1152e3774540520f8922150c260520d85420802905c0490c46189c02d5209802e2d741a780a31371481e02480130022005449752058c86311a810c1f12041480e299845909cd480600c80f29df705dc77d481b8d56206c35451ff829e06828fec76d149147ee39c8706a3f3053c35451f790de0d842eb50438302410a8fac6bb0eb147ce1c982b5081147c62a58469097147be47481d2a3db23cc62951359ada0c1c1848839012606d458f41678bb617540b39134a3d70b0422051e9809220a441382c10ab62f4c5a08884a3cf03ac039509b8ed215044134cd78c0a190c68c856519ce335c2d0886b10de336c236813f09321e2484d45058a5614128f2c3e105a60c3a8f1d013146d47866658a4aa38f05fc0c0831aa34709ac161519b80921a540cf8799105946062df85b2a27f07fc38351158a722422865c7cb149142ce24990498f962fba821c65d193540663e58d009cfb1ad473e500389262fba7e8c4931f971c545f74f8b946e0b4c51a4dd794fa29dc6eb8a789eeb073c53b4f5980aa18da7a9ca7d0efa29da77dc0a702513ba619783cb08c507de024801103ed3b9625d8ab10bf62b3a763c0b70676445273fc04900260054008894c9cb705f459c4e4d85420cda6fbc0ef0b690cde02483369baf1df46a640e385be038a6e4c76b2005000616f80009b830cbc8e34dad8e9639fa6c6c77721651f9e024814900b51f963f2807d0fcd0e0e2b383829adb20d48654c858e4e319a620c72718810146012805098c300dc80c4c57859a3bea627c0251d8d2fd601a8f5297c70b348914b5f810a410a50ac97b1ee9284619d913e94130ce47ac4a058f46315a500c7171cb527f635a918093e316ec85149ed84b637da4f4c2991fa10d262998348928b06f44a249e5814e3b924f0c0490026004400a893293bb33bc52a498d8092004c008801513192616053898493b301240088015002627324e4c17f064124260248be2866f004c6eb406d957a3f74566404d87c23aaa024c04913d9012e00b81d9172501260248a01066e27f402589e91b822d7c48c8a110e7e1b940e18909009a278403689dd069e2764453c1910f2b0d1401f808f8212300c112406d809627a4036833b13b1023630280718aca472a037c0ab183901b602589e91ada28541c88919142237045af804914021cfc37281c3066e27f4037806d00e2346c6308c42809b27244f88795009627a448c8a11065a37045af8909011a023c0248a010e7e20ac3dc88a708ba15fc02688331a4a28124e4c04b13d22464508832d066e27f44ec8191007e36b23cac04b13d20cb41eb833713fa35b450a879510d2363420549099ada285419b89fd139218144f8806d00de01c42fa89f910c6279448490129393012c4f48c4f0e4601345024909923228440248a011b822d7c39f86e503b235b450a8c85009627a445384791212031c4e48592809b35b450a833713fa012c4f48c4310de0de41ca89d9032201324a4c2f9010302ac2c3404d810225246b68a150f2a01245008dc117ea28243bd87791166233c48c8a1113ba2d7c39f86e503b2229c037804d007e042c08480ab01260be405f834f0aee08046c9ce4d08f935b60248a011b82364c5088d6d1079371e0f88fca9adb01245008dc11b261cdc5084d498c7e31e62fa8d20941b21ec45047eb8c7e17c433d404b914e0124500833713fa01bc0258071009a35b43f5847d1b8e1da45af8c790db628343d98a090fd2153c4458f77095235226e3cd6d00922804047808d1b821cfc44a88309b83229c22e833713fa28342a7904913b11fae3f588a708aa35b40248a01066e27f403780710ed22d7c63c8a0d14121fa42a78d499e3a35223f5c33713fa35b4037806d00e21fac44a888b141a28542a787950eda282442f8d919afe27e23f5c01b009228046b688a700de012c0388d911b82371c3f5873b10a21b941a981dc9b8f115c00d806f00961d9c43082489b830cdc4fe8d6d1b2228342a780491402229c22a845d00de01c43f48f1d140a1c6c261803f13b136460248a01011e02346c84dbba0f63c226bfc63f0bea19ea6b8c2e505da0b4405e4d6d923228426a4ca050e3628343dd87f49a4702dc19482e898eb00fc1a28228914f229c0248a01066e27f4371876916be31e45068a090a9e1cd463a4c8b89521c2263acc75141927d60dd8708914f0124500870f114e27d465f8a110e7e1cec5068a0509260cdc4fe854f0f861ff426082110df131e60248a010ed21e6c6a448a7914e28340248a010e7e31e2636c83518f9308600b80ca96bf012450087690f423522453c59b18421cc4508917f0092280439d870f114e31b45af833313b12d7e19189f10092280419b89fd00de27844ec83451a0e) (ReplayFast.packedGroup 6 0x20b444f83f126054d8e12281c0a6c33724581535f95fe1dac581535d95d22bac6d98a5ea6a326a49a8535ba0263acc53f5359a49e0bdc0ad8323015621142c18abaa6af3acc031ca7f00c629329aac89910594d4e3b691c8a6a3006c240847d0dbe141c9a6d34d269f06040bc85eca69b004c484829b03814d0653b8a79199629f299dc149025126a603d886300fa10041fe89a926761b7c23d9323267a4d04332865d2697217c9a3c70f26954d0642f807b00fa100499e83fd002e1c3c9a093470e8e002c9a5d01314da29c453c930b14f54d269988a4aa68f01f403d83fd0e1e1cfc99f855911321ab48bb8421268b14dc4165343a0262a029a0c07b00fa100499e93410e8e245e48b8f12a6831c3c39f93410bda14cc2d985bb267d4d0676c90e1267f20f48098a7ea67b01f403d801710be07f40e09225049a015409485ed0a6614dc66a533b80f6218c03e840107fa26a400d801708ba1c3c23f80570a0e143409485ed10be216c332865d0a7a489499a92f908ba1c3c20d8895105a214c20a858d26730be499bd013146e3dd498953358e1e4bfa5ddc2cd17754cce73689911a4e29da998ca4725a328fc524897d147526a600d92d113514cbe53c8a8f1e52291a996c2b70f7649aa993c6bb0de54a7656f8a79151e4a74523531f94fa2a4c5258ae31cb228ba98ccab90aca2b22965cab70d762ad24d4d2cb0dbe218c03e807b0036117420083fd263226a44a1835100b24c7c31c86650cba217c12681c103ca216c39f870f264e0bdc809932b94da29c453c9329a47a311a993d2e706f24abc92b80ab25c24c942c18e310aca2b1a992cab71e57316c55a49a990c64b2c03d807d08021b7c4d4885f1e554c8e9279321869a0bda91eca710aca29ba795c01b08fa48f4795531f80f64c7600d80170bda4c6e094805708f94c6636f807d0036217c0fe847d1e57070402c824c9353218c96586df00361c3c39c847d00b201f442f824d0382079442f8f2b18b626a298bc6d110d64b169628ab2a62b070c989d2d70daa4c3297ad2f526234c34987d2d726114c365758ac315d22a84985c49317194c2636a8dad039e292297fc83d25fd4c1e41e930595fa2bbc73e8b048837107c20d882ca6074c0457e8aef19d22c12980ce9b10894bfe57e8aef1b5a2c1297dd2d725f5407680e8afca5fb2bac3e58ae89d6f3adc42252fb8daa20f457752f9a5f24b9e55592e716054be696b92f79cda4bdc3688aeb15862ba44be8aa0a5ef2bd457d8aed15924b7482452f595e22be46a58a4ea5e72b343218ae6a58f4b1c56152f195be190c56252ef9592190c57152ed98b61be455292eb89262b1a974d0eb14554b9e5668aff12fa2be2972cac925c74b742d052e195ea316c57d52df95562b346238af8a5bb2bd42498aa6a5b72bac62d8ae8a5b32c0c57f909515e14b5e6e18aeb0d762ba296ac83d16094b4e55d92c315c94b4626b847ca59f2b2c3218ae4a59b2bac5508c7715b94b2e00d8480a593332c56f52c78c862b72962c60515b94b0e302857ea58329545328a6314c2379c52e52bf9486293c5258a49235a28f295ec70103814aee286847ca573097c79352b789f23c9a95ad1ff0d514ace2af86a909d245da958caf90bf62b4a957c05700b20f121efc1cf067208921eec3dd07be2c2a3e6c1ef0f9a1bca3f8c8990fe14ab628685130d614aae1f8843ea34720b414891a2a553339c2bf8567157d4a9e07585b898131fd460484b89dc3043c77052a5853e080273cca33160639e457352a3870e38c2950c5951cc2032a94fc68f0d12164294ece5914554a6e2d88320a53302dc5358c57152d4a5e252803ca52b0e4420552938e1a1f743ef8012a52303bc1f98320a503129c1f983f125014a3e252870ca51b1ac4330855ea517157c3585289852a20b2943cf1f0dbe470a93cc1fd192a1c3429e92871bfe05fc0fb92791d2207643a452878a7a06041518012a2ab455415882289fc7062c7f1528581da16e2941c3f312120d341f881f706394a06009926ea4ff0c5c93c870ca4fb02bc028527b8fc61f840fb52798fba1f7c0fb5277905e209c13b82c291d3074c47488b8a4eb1ec4415527386f22e1a938c76d19e149be25284a7002200f2936c1510341265600a801100262652935c76d0fed49a60ff8de30b71499e26a853f0a1a116a932c1570199155625f85550985498e931815724160332931d25d019a498602d847b0b21497602b814f24b9497e1e1805702a2056492ec55f0d51496e5c980cd00aa077a92cc52d0951495e0ec82faa4ab076c8c386e8a4a70a4c162513b8fa244ea928c5fb0bb5493e1d883af00b549366e6917f02aa145402d4d8190721af46c04feb8d623fac353524b84de09325f0c19117c149263b48c66a48f1704922c89710a5490e68482f686bf20e41af875aa48344cc51f4247848e004a91fc07d1d22434a91ec1fd0e8d48ee41086aaa4730e841cf805a875b0eb41d5805aa46f131c592523586b20bda796c7071e5a1c22919c3eb063148c6249864d153946fe13391bea2ab098c8aa522f865a0b540f48c7c83331cb43908ae8809301240cc517d809245f28c3c049230d4636024918ca31301248c440098092002211cc049047130d60248c34976301245d84def809237ba5dec0491779378e0248de29b3f01246cf4d0d8092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43a29e0c70f277f20f49c3cabb14fe2bf45658af7149a0b349c353bd8e1a16cc97b873f277716fc9dcd34326f74c148998a7b14da29e453e93159bce29d2982ca4b148e28ec5218de714914bde3878f15107a2aec53f8a311dee29321e0c863078149fe0f8902a8e4b227c41687408783216c1e0936713524c1493f87250802460c03e829f262a4bdc32d93a927154bde9b387250e92100403e866f08ba1d0c2de935f0e1e4a5c9dc92cca52f164c90980c7252e16da392d36708ba0fc497b937b00161c929bdc45d0e1e4dec2c6930706a24d7c96681c305f64ee29bdc45d26f60d445ba841926be1c3c96681c305ee4ee680993b79eea28da9d5caa115d62b7467d8aeca5ef4bdc0058748a74716ec9bc52f787e24d9c22e870f27464b5c9d592f725cd4ece368930ca75b028c8c953aba6f216f43a053a387e24d9c9d0901b0bda4bfc99d93a7066e1c0437f853f0a1a158a9d0c45d26f71c3c98352ffa76617b293fd30526ce0f2422e870f24fe4bfc200807d05460a7c14a93152762196c9d5937b22064c4499c50cba196291a9bdd36725fe100403e82a3053e4c5493f865b27594ce65348a4f159a431451952ffa4fe4c149b389a908ba1c3c1f892ff0cba00540088e7f126239f449f52ff87824c1493f800b07e24d9c22e870f20364bfc44c93390d5a45dc21080110fba4d5299cc80b0ab2276299ac34d137149fe98283c126ce26a493f840100fa0a8c14a937d105a225499a858d27454cd69b38401053e0a8c3a285930e1a115401e80c7274149fe98283c126ce26a422e870f24fe4cd42c6937b0cde14f4297841b260e1cf444a882d082a4ce29bdc3f10cca16f4008928319363f345d59026a66b4dec99a93b5912a2dd29d7c665002a0044661537b8e1e1cf4983527fa6ce49fc39e88952036457c5ba85ed0b1a4e9a93fd36724fe406c2f6933b1d1949fe1f8845d0e1e49fc97f53798b6a16cc0fb936181da128401e527fa4de49fc2dc530587824d9c22e870f07fa0fe403e82a3053e4c549d793050cb64ea43a485c10e1a4b5c9bd859316ba031c079530580fa19bc3a188a108ba1c3c98285bd17ba4de4578936115fd4de69b6937920261ad453d53058e1e4c129d9d33b0b254c1622e870d0b624c129d7c3c126ce0ff498a8295054601f41fc83c908ba1c3c9cf865b27624ebc39e889317ba4c445408af1152e3ac452753af87824d9c1fe82a3052a4c541e4807d273e196c14f93aea7631a34347882ca75f01f49d6c45d0e1e4eac97f539f88ba1c3c9be866f273220b444f8dcd0e7a02ac5fc85b701a208649ceca97146637d61a28df484334db46d68de126ca36b45488ae1145a064410c536780f64d9a98ac3c1135201f403c82a3053e0a546df85ed2676164c9ce939f262a17042dd874127574ea438653159b7e17b499d859308ba1c3c3a48dcd108e21347088441029604a400c847f09524abc386931505f54e7e99d83f9274e4e7a9d4c45509514e9e6e6884d274b0c7405380f2a73f117438787410e1a115401e80a7260b0c741919304a73b0f0403c933b0b260a5414f82a300fa1174387939f274617049aa850d273a11fa9d1d37d105a106c423841905f24e868098a7714fe3dee7bd8a36a73f0f0403c933b0b260a5414f82a300fa117438793990b8216ec9cf939d88aa4e729cfc07d09524e7638692fea7372bfc3e58af8a7334df44168847113d4e564be8ac2a6fb14342ae47258cba1c9299bc1e104fd0f0643183c08e4b00540089027127e24c4392801ca66707c45905095a12a20f482d5305907e4c121e0c85b078205e44e843c1a6fa0f042f6818107fa10044d4939506a24e1422e870f0902121400a80590cca197429e933725b2077c999938d06f20bdc8f152d995e22bfc35a92d8a66f0d4438788950e7a20b40ef841505ee4cda9cbc2cd1f514e560c0870f272a005424053958cba20f455d8aef15fa2c1490b8ae4a727223c4165095907a2bbc57e909516014cee052933aa7230b4c9c3c56516d54b4e55d8b0515961594969537da70e4df29c7c853083a1ac29c6ce6d10d94df69be829f05464e2e3868742a69b01e403e934d0b5a19ba9c3d38710b60a8c14a9385135220b424288951126212402c937f03be0bdc016d01314de29ac5408a75146e00b450d538995ee332c5805387a6fa0a7c151870d0e1e117442d92fe93a31204242801913a14e162868484a7070a54151924f083214344165381a2ee1aa29bfc05700b20f0a9bec455090126a643189a8a6f74b649bcce6d0da221b49bbca8d07222912981c1d504fd26a64d4936700260a6c48493030dbe07029baccf114d54dce529932d14c54dc657a8a65145e4504564536f8b5612a25f5caab15fe2be45668beb16054d9e0c081790bda217c6df530390be4c0a9a8c2b715194d361f883131142214a981d303135236fc03c93510036005c22e847f0956015c02c850d025217b49a6874503860a5415180790e1e4c4c00b865b0b7a37342db81c310b61c3c3a181e3105a0bcc44a80f126ce4d949b6ca7726d72a3456e9369a10228a29b3caab152e2b9c4538a32a6cb4b5c36a5303935236fc15180790036005c22e870f08fe015c286934d0252070c2f6885b1d1e12a432d93030e7a4b349afce6d26be2bc2966c6d9259a2bb2981c85b0e92070c14a82a30e1e) (ReplayFast.packedGroup 6 0x104e3a08725067a144c79193c10b1216cc30f922b0b1e18542f7847f0036104c9be92fb04a2108c8c1913c88472dd499a842308324cda9bec3fd07f2228403d88530fd20c449c5441384a21cf48af937d058222544298bd908264cda9bec3fd07f205f45ae91dfa02629ec53b8dcb15011d0619e93c10e1e117430f93068e4b0cf42898f23278216242d9861f245618542f7845d00fa01e4151829f05360a549be93fd0032006c38687250e82477c97dd35f10d64b9a8efc89504111d061fc8743105a21248ef47258e1e1d0439292fb0412070c9e553fd867a4fee289847ea7f301f420053f7950229a454b89a115f14f9e5778b0523622c029e0c33d0a2612129c7c88b16e94e261609392a6f720f45f5cabb19ce2b2a19ec85f067926a68c582fc88372bbc9c48b04867b218c19e43c192e224fc00e933312650cf642d833d27820f0436f89a9083611e423d8beb0e7e1cec9bd840100fa01d46df855f095635449f393f50cde170444b938ea7eb37342de80a30b6d4f9e39d92ff1e264f8e2e09346a6f71cec1f8800900164d1c2de93af26f12fae1e0841b08f611e419e93c10dbe26a43878beb26f6100403a8d51107a29fc57e93e716094dee36f847b208700249f84beb8782106c23d8479067a4f0436f89a90e1e1ce45f5840100fa01d425590431aa24d6c32d937a9aa3493c6a85043a782100403e8dbf25fe17b42c680a7225216e49bd4beb87821ce419e93c10e1e410c5f593d480130d3400482f6a797106413f504387821ce438793e327a92c265528af3158e4f2c516441b867a0f0436f870f1612106c39f873b20864fd49dc865b1d654fd622e835305ee0de489480ab27e6196c9e3d3c725ce160c43693a7a63215949d353f3a7624e449d2caff14d236cc57c539190de181455b8e311571410e9e0840100fa2fe46df85ed267644a48218eb3a7223acc51f53919b9e44cc9c1ca7b247a2dac53c4eb3946e28d45248a3d2722291a20dcb09067a0f049d2841b1d664e0a9e8c65b27a94e0e38793569d671c3c39c935b0cb63acc9c3441b87820cf458493a52782100403e829f05464fcc3a393c11612100403e82a3067a0f0436f870f27060bdc191841b26fa196c9e853f38e1e1ce4386845526de12a42d88bd527db4b5441e8afd15522c0457293d98eda33ea9d2d3c1080201f46df86df0bda4cec89493d91b7e17b43878bf920864dee75993cea32b465453c504393ca16e2584c33d07e24f041e086df13522c2439f873b27d64e949bd93df20864d1a9efc3511a0d4dee1f8865b0cca39fc941937aa74b1cec101873f0fca0d442f693a50bda4f7c9b085bf23263bec2d7805727d3158c29f4b09867a4f0422e870f16122fac9f493ed27e1410e32e90432266481a9f8c70f27ad4fbe3f489d8a7db1c3c1e0833d16124f045f5873927a94fa6941865d25a720f49694beb87e21c3c3328011107a409a584c33d07e24f041e086df0e1e4f6c58493d927da4f3c9f48beaa7db1c3c99f88991ca614342ac801508f94f66387873927ad2c261e086df27820cf44d493db07e24f649f1870f16114fae283845708f92c269f48af9160a2c0c5278a3306862c229f4c83d27d14d862da93610b654fa653f8afd27cf2c049518a4ca7cb03b401c85c908aa16ca9f1c3c10dbe4f0419e89a927b60fc438793df267e156444c86ad0842067c20e9355232614dc9f0cefb0bd94f7e0fb93dd97f216e29edd323069a141c17d933b0bd94f669e086df0e1e1ce493785b9062e0c4c9de93d7907a018a5a6cb4d14b14ec65718adf15c24ccc52e5399a49e0bf219ec85b27324f041fe807d13520a5414d829f05460f0436f833d08f211ec03a934d0b264dbc2f480a90b5a1c3433793b10b821d1a9a6c0c7018a0efc13f805a867b4e6431c93c107fa0a7c1fc83c10dbe0f2422e833d0e7e1cec9a693d9265e4cc65409133149d4cbe9eb92410aca4b8c2d09331265e124c8998a6ca483490453853d996ba0d3c06882fb05ee02ac1bc93bf157a2b345558d1915f14efe9df93d7956e29bc542935315714efe2c18cf910da4c649d3c76d158d4d3614f83f90cb64d345ae93b8867b4f041fe829f054601f438793a7067a4ea438693be867b4e9c9cc93c107fa0a54151807d0cb64df444f882d0cb61c3c80992bf14d60cf453f53a7a7324f041fe8295053e0a8c03e83c10dbe1c3c9d393a90e1a4f5641e93cea7a7030c05453cb8926411a9d3c3f90cb64df444f882d274e4ef68e1831ca74f0f24387832327954e669e083fd00fa36fc4d48295053e0a8c1fc83c107921c3c2f6885b26764ef42c98479274e01d4053831d06464e649d4870d27a321149e7cafd15522b2c9858af6804300844a753998e1e43849cc93cb908a4f2a9e6ca7b0eda29f29e5ca9515ca2c048758a30a79348f45388a5114da29e480f8a1aa78f2adc5568a99156a25f455c53c5a47a29c46798a1aa7872a1c5418a8f12fa2a4a9e0c07b1b7e4d3a9dec3f907821b7c4d483fd00fa0a8c14f8dbf0bda4cec9de8019014e0c749e093a90e1a4f0c4a18b5d268e2134424850d0d4d4f0e19186df0e1e4f0c17e937f08f94f0e41f938688a30b3422853c18dbe16d4426847d26fe0bf41ad53bd87fa01f46df85ed26760a7c15186df00ea45dc094845508ee052c38682fd277a4f0439f93470abe)) (q (ReplayFast.packedGroup 6 0x227653d9133149117aea23833d0dbe217c948927908f61d1c44e85630bd648fc99e946f1d1948fe6df866f27de17b40ff923f014f029c01c45eb9bfe510416393ef04a201dc190934d0e021bfc05485eb0bd214fa44ed447067a1b7c42f929124f211ec3a3870f27b6227432e933d00ee51bc05385ed28b214cc386831505f63adc03151fda3fa292a44ec89d24f21d1c38793ef0abe07fca47858d289e0c6417e832306f2211453f8b0117062a529edd447067a1b7c42f929124f211ec3a3845d0e1e37fca2082c727de094432e807706360c849a683230e021bfc05485eb0a7e15044228aa91f3228c293cc7470e1e528ca5093d7069a2e649ed82fb0cde14e493c946ea94311f4286805727d61d1c38794a11df617b432e93ef03fe0c64191834d107e018aa50d44129424fbc32e831b0b8a10d435454a388fa1174387889d26fe4b4c23e850d00ae4fac3a394a11df617b432e93a927de07fc386829d038251bc17e944ea94351049f7865d1ca5527e8098a74a523511c948873910be1c3c03d8dbf257a12ac5cb93d4a93b2a0453a860514dd525e62d92eb94f20f4454752bd82fe525a948c85f067a511c95e847b0dbe527494886df0e1e4bac9f6545794ba190c52c52eb80f611ec2af92eb169e4d5a948c7470012515c948866701de1c042dc54578e8e01ec03c87e90e1e4ea4031945701d231bc18d549d90be52663879498a9370f5c5355499907a29fc57e8b0516024d4c54a549782ee17b295ec07b1b7e01e436f845d0e1e1d1c23e80590a1a093495e94972932199c96954998e1e01e402c824d0e8e17b4093817700e6070438085b925a5525e3a3865f25d617b4093817700e6070438085b90b8952561bc8e30a57b01e402c824d0e1e2274a4992d30cce17b4093817700e64af42dc54938cbe17b40b786aca9230aec13f4fbd9f7a2a4aa47c59323fe1ac2975c65f182112e65798aa51ea24bac25c548d95be2fa454f548b958a52266798a2aa90f2b1c145ccf3145909863fe82610fe908ee1b68369051608eaa42c39114d551fe52a8a5d14b2153ca3f4e3b829638eaa41ca7114b22a1c1e58b4ca90329546238a60a8ff29547868a60a8fb2ad4a3dcaad188e2a62a3ccae116422b7a4b6c15512d951de77189faa8eb2684533547395821814556546da8da295aa38c6d926a21fda747c2d314cd27364ec8e8f13994f169e28a50a8df028c01c546d87962a12a35c60515bd516e559945b157951a65668abd149e3174519546794fa35945255465824e01caa31c77d1321518644e86ad02de0682a2fca5f19962992a2ecccb1525516e55c8ccb15694b2656e92c915c5516629b8dbea8af33544e65381939a3a3c9c0865f0cba004aa2aca6b07ae2942a29c38706d951462db80a31985513e1ad8318a88f217ca234f8ba6760bf26e7cdcf1f1551360f88a66a8970c6c18c803903f207daa24c3e114ad511e42d93a0a88b2aac57c8be91599510e3ef82bf26a951060ff8320a87f2a041f08a68a87b29dc53d93b70d6a1b52a1dc5ed0d5205bc97f54398b762f52a1bca7707a22a32a1ad2d70da23a64a158dad10d2380453d543395020f4454b543194f60f44548542f839e293a5a2c615168950b600b81dea8574bec4378dcb1bc10cf6431833ca8532bd45538ac914ca4c6480f8a2ea84f509ca11d4230f861ef457954278ffa2bd4a12caa71592390c57d542395ea1f2c57d542186a60be2a0fc65d0a7d504678994110b6d507639f847ea8370a6c14a827ea7cf20f45778afd0d6a4f9aa06c83d2819506657e8aa916022b9458294178f7a50563b68c66a8272b1c3218ae0a82319940fb4fb59f6a2b0aa07cafd15ee36cc533540d95fa2c046b58b04a81705f40fb540994c61db4532433d90be0cf2a03d01314a228dc53c8a712282286a9e6c5891849104e8099206867b0cf42f08412a77b1c3c9ea53bb8c36016a8c1ca9b15822b1c5628de7159142aea0093cd10d51c9655e85651599104e20986df067a17bc22e87250032115423c885b21564ef439d918327764f2c6739240a7774eec2d95183a216460c1fc9405869e341a86fc86f15fe2aac5668af921be2c0a9dec85b0dbe1c3c9de93f0a80335949feca4b1ad629229dec5ef2216457c68492d4a2bf033417e50ab8e4a0cf400c885b082611e422a86df0a261c3c39c873f22be4f5485585b8a3070334894515fa306186c02d801b22be17bc9de94010d3a1a6434d93d50e8216e40be831307fa0b0422083791e2b21bc78a53bda7aa16e418993bca30718dca01910b82ae056417e472588261b7c19e85130bde4ff430a858f0b12187c8c1910b0e761c941fc935b225212ac2d993468e4b1b7c39293f9a02629ec5408d6b14f91c960048724a6b701ec9fc510b8c2a163c36f870f22160fe4894935aa217163c36f870f27ae48ac17d85e505fa0c4418980a904de07048855183867a4ff42c784130c2a1b7c38787390e7e500c8c1912907f1460e30a94030a2600248c15403a02629fc856ca37215a29b28c1c6150c3e16248c194018b664f528c1c4ab00f614b48c153ff94e2036c50d53fd984a0cf29e5ca6f226628f2209c85f08254f060be938b82f202a4039537d870e0e0451c52fb94ee2ed45464413867a17842095289a49e0bfa8c1c3fd113e1d0615192888e4b0fe4211c8a117b9) (ReplayFast.packedGroup 6 0x38442f654198f8634029c0cccb14ed4ad69d292b31b5a4d725a2c24f0902167422e870f168a1704a0c873d203611fc286943b256a19749d4938128ff1cf442f935f0e1e51c644e943d1cf651ae8998a44a7df07fc18c53818b8224b442f943b0cba197c9f7935f018e440c9c080750f723a440e186d928e22bb2a0cc24f090217042ce8b4508ba1c3c9fc941d1126406c02b850d0d624ad442f885325ae3fac1a9843126aa1ee49889444a7f316743a144818b3a12026ebcdcf265e4a246eb4e879a8a4dfc17b459d90b616725a7cf2914a5237e25c8af5151e438c53044b9a76212e45c68c5b11be4b7456448df83e251fa2cec24f0e761cfc36f88df08f616749e6858f169e3a1a9f1d01323294cbe6e78af9149e29a4a1f8f2ea51344cc5238a17146a424e0f8833307c20c1a743c6150e7e17bc42f93f8969f1c3c5a7835325112d3e30a85ef11422f74429832310be4c042f08f130b6a4fdc24380d128462d3c53c8d7514a12d3e6be92c08b3b237c127873b067a16745a7885f2126164c9f18e87265e3b64a3585eca56b196ca1d4e87a126164c055873b0e7e1c3c9a388971db250e431c941928464e9492092b5070e3a1aa1cc5ed0d4e14ac6df53e38e76002c1a893470636397c99780ef1db217b4332944aa56b373c9208e8722660b9c1938a509d0f28ec8428a46969f167446f824f0e761cfc387885f21262d3c9d28e872659424e39d85bd27c52d3e127873f0e76237c2ce885f067a1c3c95a8b4f1142214c191943915022c0c54b9093149d50e6809932d94f229f4535932d14f54cbe1a485e71e252d3ea1c80ef169d4ad639f873b0fca4d1c256859308f61cfc76c92b528e617b4a0f865f23fe1ac4424831b0146512a95acdbf0bce01ec29592b49d0f44cc5238a39134228d22cec8df08f6093c36f859d12870d4c92782f68b3b237c127873b0e7e1b7c19e859d1d0e217c997873b0b2603244a1946128d7199c3329213095616da4a1c73f08f651cc39d870f28d6250aa39c55f00f614bc97f546b88f6164c064805b018e1cec39f86df0e1e3fac42492e728320bdc1379423078207040f292e127be316c3b68cf1151d4f7e5488a6313422bca743c33d049e1b7c39f873b11be1674387834910be36fc03d85350a563c4c743932f8b1a213417d4e878b2603240d086a91287228497388530646520c9d8919525824acc74082d316563a1a2cecbb7069e0bec2c680c710be2f74450859d257a2d3c079459d90be179c1a48dbf0b66167246fc24f0e761cfc36f833d128630949f5805700b2143442f88df255e4cbca3593b927be1cec39f8eb2a8d71cfc1a883190636494c77d8437087217b444b8e96a65f1cec39f932f1d664ee49efc5bf0cb65182997c73f0e761c3c9ef884d06320c6c0f28efb0bda18e42d6932ea7bf1cfc39d93df28c2196c9dc53df8e7e1cec3879347278e0c6418d81e51df617b431c932fa6624cbca4b889ca78f21247f548df8a1a309439d873f0dbe1b1c22e870f11be0d4c17b82fb06f24f7c9e3910527e54f1e05593c6a8c34f842da48df80ae1c3c9bf82f7064621241a7884d1fd64e949d8919525824acc74388df1b663bd26ebcdd7146d513e5748a8f1d62291aa0cca6d14f2506453e5447a6e2292a999d33315495066538897d14f5500e9a68ab4a7b751cc56653bd96061814571534da8d62be2127c24f269a187c612534d849e144c2f794470dbe1c3c612858f0c2a20f453f8b0520264e6499ecbb5152942b680990aca63b21bc9be8a37188629aa98dd37d290a28da980d2e7257f21bc4358de10eda29f495ccbb51525093e42d824ea5230b341b35279907a503a5f5cafd171a2bda127c70f10be511c127873917d632fca074beba88e093c39c929110be1b7c19e8beb24f22d3ca01944710be4a445f5833d0dbe093c39c9279169e11ec9918cbf14fe2c145728a95210228c2959ca7b15fe2b845489081145949e6387847d24f2196c33284ab267e015c683834d0b924dfc2db80ed22bd49e623e805727d64c742f68efb0b720c84255807d040544d653683d115052faea23824f0e7222ae42f93bc8bd70cdc0fb831e849f4a4442f9447067a17ac4558beb049d35462da8c6f8a7212aa5f5cb4f0e1e4c04a0c4b4f8cb616ec97f8dbf0a6616ca127c8ab0dbe11f45a7870f27da1d1c23e805900ae4fac387865b0bda4cec77d931b0b72005c38086fd24de093c152935705f6109417e4b4f8a1a015c9f586df0e1e4dfc5a789cd18de4cc480992bf14a245445354b4f8cb651842f648ab97d61c3c9f6874708f6526436f870f226a29fc57e8b05160244cc3de876d149a1fd46a888ab0a82250432e80131b7e4ea45a78e91270144d623d9357249e31be63782f6915711ec6a88b4f249e4bfc45592b30a561aa421a82f697d711f427686df08ba1c3c41e8987139e283c53f8afd160a2aec5808beb14ce2b2c03182d307c2183c2b28e3120e20de462988b91f5a160c055913506460bfa91fc0ab05f922ae35388ab25fd273653f8b0516022a546678a668bd74a4442f94470bd627343a35043a3fe1aaa4e6c6df067a410c0768039267a36fc9f78e91139a16c42d792ff2639410ea208d9f064117ae42f9447067a1b7c948927908f6410c2f54e8d94fa44cc52544f98eda38c46b587bd0fee1fd40a184f92571))) (q (q (ReplayFast.packedGroup 6 0x1f42af865b0c721c3c39d92e71a6a4d647089297069e2edc17d82f701a202ac1bc93bea52f528c38791951d020e0494b884917254a5e35881851cde102a708d2e7269244cc9964d358cb618e44a1873b24824d249e591330aca29b46238a7889f34e7c03c807d0036117423c84f90cde16f403c870f0e8634d40ff93ef1e6e0d449694d35a52e51c227cd39f00fa11d42af847900f2117469a8849112e19cc9af85770b961d0ca3f8e110e1e4e346f091d112ee27fc27c8aec9a6b170469a86b0a73f18e49cf93b327864f8c25cc70f27a212e422e92d926be31dc1a78d98a7c719943338014a7a3006c39d820309723cdc9a353c3a73e115400d801908f24f0c9d98743227a39c45db948498ef4d7c809889d1d1a29b463b8a74a787199c2de9410a76714f43f453a1909a0be4a42539f8cba197c00a5387957a2bc458c8a32a6b34f0c548535794ba181452b531795fe2aac57894df15cd4c46a508ae08973115400d913d08ba1c3c9d284b926be4b5c98b44b98e1e4ec422e84b915ea127455a934d1a414c2696b93b2a5a74d7c97a8af125a62bb297acd271cf62922969caeb148a52bc5465095954a292455b800f14592ee691c949100b5254611f805a8433216c10c48ab857e10f2404d24f06a644644a84219a99a217c43188ab0bd21cfc00d8019067a11743878bb90432121402b805926fe077c8af90132879086619e94cd0032006c2f4885f1156218c5dc873d0e7e117438782190b7a39c495a8bb725e908662f4833d299a006400d845710be22ac4318bb90e7a1cfc22e870f0b2602ac95a909517ba3cdc5db88091046080c95e807d273e0864a195095a6860866a26821897731cf439f870f112a425424290b3109a01640ef8b9325a527369ae89cd1b5a2ee456352d380ae4abc74b843aa1672dd45ec93a5202629ec5368a7914ee488c53750958e1e42542de884d0b1a39c44dc831b280d42564298b7506a6217c9f148ab90b6533442f833d0bd2218c455496d95fe2aac57c930b159922ae39e865b1126197c39f801b00321174387896d0d2234d424280570342440c5ba88aa9a6b00642c9814f1a6a06824b6c73d0cb6224c39f845d0e1e25b49c284850d62016442681df1ce22e4c18d88aba74a373c455496d912619cc22e85cb0aee17042c986b1104a25b4387873d0e7e4c3496b8b910da21b54132909517ba4e94a1a8dad28561e1c09b8a071e4d42569869311285d25b64b68d34939b42cc55b48aba5ae4c245598fa9158517a6a6685e91156217c22e9095139a115c42d801b10c617b400c845508ba1c3c36f847925a616e49f292bd1f164d5a97bd24f1f160bf408f80cc939b217c4e6870f08ba216c9f349cd88ae218c2f6801922ee115423c8477139a01ec95e855f172e171435449cd8dbe3e2c9f848aba99a17a419e88ab10b6217c22e870f139a4c1a93cc7732391273622b801b10be218c2f680190e1e1b7c39c933f139a3e2e38c8f8a9157216c455885f274148ee91d86a891570cf4a6680190036115c22a85e910be218c36f84790e72216c2f69177115616e495e871926760bf497b48ab8bda1c3c45589cd80f24af4101927891571c3c38c933b05fa4e1c75b94b31132209421e45e990b6218ca66833d10be4f44a71885f0e1e4fb423b84790dbe17a422b801908ba1c3c32e865b0cbe00544559359139a07fc9ebd3130641273641e89cca6b34f5c9cc80cd107a053c9ac8abb0aca2b2aa26d437286639f4a1853d1a99a218c42f93a10e1e1b7c23c84770e724f44a70883d14fe2bf457b901318b64c8ca265279864249e2634ca5718d22882a71c45d212b1c3c84a54e1907a29fc5828abb152a433457254df8f7a3212a6eca3907ae28d2a6dc1cf14795366149827ea92308fca4854d794ce0f5c54a54d5839e33a2a69cfd9143942ce5568a9921662ad2a68cac31a322acaa67c52f0a7a20b2a66c8630195532e5798aa5158e508c5f454c994c62b1c7ec8a2ca98f487462d54c594c60f5c54851b7a36e22e2a61c7bd0fed530629c853d0e1952fe12781fb002552f612081c0a9770b2c84f8a64a9732a949028ae09247248c46254b78f7a33c2a5ac7bd1605487e90f8a64a967226472954b1951e0f5c53052d38e1e4b4a9ded3bd157152be1c88e309b572bec6d58a90a95b36cc53454ab91261d0aa54ca8d0ee62a42a53c2b7294b1ef493554a3909a2e4aa50c605156d526600981f9049d40665628ac7203229629b1cab5156e406452b52cd8cbe17b25a2c4930df1093e9b180128197216c2ce824f168a032c39e92cd292d51c69af9470a92f217ca42d013113a3a3453b909f146d4b3639e845d0e1e4b329fcccfb15d54b3642f935f09020d4c6cc8aab16062bfc63b8ae69b334e346cc92cca6274af40794481a6be1204708caf116062a5c6bc8afe89034d7c9b68e7b2565032e5a2824f0902167419e845d0e1e4fe4a0e901b00ae144c98992af0196211c42693f51c2210ea9fac85f256a404c18c8a7922ce29ea065c593290a518433284ab27ea032aa42c85f290a523e98893a4a90b032c76c8017014617b419082031ce701f47395313a83a11743879485112a0d4c429858d0b7a0bec0e1885f2625521602c845d26fe52142c6884d05f1521642f870f290a2f7495a548590be1c3c42482f71a8a3cdc95a4e119d2e) (ReplayFast.packedGroup 6 0x4c0e1219302a79f0214043840ea377404c53b514984ea0b0a83cc60f20f11e5e3ed82bf07da466c21e44df8f2e032c26f51278c8e19245858b230c163b761ca886e9abf07bc3ea8d8a89bf1e5c26f86170a31345e01b80350ded0ac61588d169a230e646884beb8c1246ea4a0c26d1abd098e6e58ce91b5a323459d84fd04c6050c2918edd224d0e8e1d18884828f05bc0a381a086bf0d7c71841118e8e218c65f8a7f10b6217c17f870f281e45249fc834d24aa044474f922b27ce016c68681d92326250477d84db1e3e17b42d8931282231c3c17f885f10b632fc4318a7f281e45249fc834d15522bdc57e87cb0d762c1450789cf130e2aec9e78ae50c0a40b43e68beb264e21bc654907b091a12440f2837907121de445c831d05f22c8c62988ad01a202ac5858eef05b6044405053cf997e216c17f870f10be218c53f940f22924fe41a6925511324fd49e78e11069a196c02586ad2326067c076805b1282136c8bb53f995522bdc42f8afd0d76218c53f885b160a283c4e78987152a0e041e887cd17d61244518803f068a4554205818703162c2c591877910d945265828a4d20260e1c1669148a7eb22641a6855b104a1564927928308714fce941831aa4ab016492a53f1a3922a4a9f6ca790f9629ea9f3c0c70b2d4f9657d8ae11ea21fd29eac643150d4eee307860d18a54dee36e879d230d4cfe35e86f0a04f0324813514994620cfc46a82e7157602ac8a44197832e042a948c38725214c961a0834b142d4c1e0c58b2485ff1b6c17f52d5a3be2aaa943c493188e1bdc2b2939ea3bf2a643028a9ea1bf2aac2498acca0c30fdc1fa8012a04f48ac2cb4f598bde21ba78acaff1aae2c0a217c6a7085e1aa2759c011204d384630b93ba91570fb44554c77812602ea31bc39720c117861cb886e8b3b171c2c8452983b626a227cc0591eb112e65708db314b9120657b8abb15522b2c9678d18867b0c9c1658d30843309e41e340cb8e1e117410c851305fe032c39d873d270a11fc2c7861f0c2a006c42f8863067a31dc1a989b8867b218c42f84808197216c17f84b904321174387885f10c6178c06593070bde1174387847926f611542dc87390bde13e423c87390dbe1154289870f23224a1c9cc8359062a1c343dc883d16022c1454a927115f90bfe8ef82190a26121442d85290432144c8ef932510c6167422a801b00321b7c25c833d05fe217c70886370bc23c54759924f22bd3c5644b835116ea0c6434e804f0405384630d910b1c21178638785ef00b618dc2f0915f06f2437a2f0c3bf1d661784190831910922134079807b02e2143a2f0c5e104050bfe8c085b30c6e21340ab815905fe217c708452990b608642f7870f10be503442f91df10c6167436f84b904320cf438793d50a26006422a85b325aa17bc99f852906f2493c78a533f8a264cfc88586368a53186c34e869b0a52016a96ad2d50bde4c74684910b22bd4f8e5628ac714b207c4993533da67a29fa9ebcab10a9e2a629e8c6a108794e7e0f88a56a70f29246218a90a5f34c9c37c849315494ad62ac941ea3bf4e7c10c861f0972144c22e870f23be4e1c7918f1310be4be28efd39f0432185430f858f0b1212e428985ef08ba1c3c39f941d1e46006c789885f10c64f448ef89b9069e4ad29e8c89516ea3654a0353c3a96237c29dfd31d26854e863b98a8ca73f1d149c3c47929994e1639d8484a64b1cfc2425317956a295c0f89324a62b2bd453281f125c14bde55093f915b94ae619f8b54a27b2acc84f8a3c9f172a945798d19156d34d65368a6f1a3229e25cbc86b1ea61df495c49d1887a212421b49cd94da2a8c52a89a11505237e57387e594ea2ed454545e9853a0a6438645e18532536227cce8d266235ac44e44b98bc2086619e94cd0032006c22b84550bd2217c42d82190bda218c27c89cd1a6a12e44e8807b00f24af43f4870f0e8631dc5db913c8973115422b801908ba1c3c36f873b08ee38443f28f8b25ee01e408f92bd22be2e5c5db837925ce12e446f92ef25e229ec98a8a6c9a6b218c2f6917721d24604286855f270a01ec03e86df0e763e2c10193d71d65273627c84570036218c00c917708aa11e423a89cd1a6942ce094933b0e3201541c64d358e8634d403d8079257a1fa489e8bb7292d34d62f6933b0e324e8497f49cd8b8251cc35444f988ae006c43185ed003245dc22a845d0e1e1cfc39e84f913a212149c28079023e4af402c8203172e077c1908809139a4dfc8af948e939b1c3c39f873d112a34d41a982fb0156273271dca81159a29a455e8d9985a63ea24e6c9cd274934d638792af087621348594943a70e293a404c893292513e639e873f08ae006c43185ed003245dc22e870f08ea13e4404894300f24af410183212569250e39e873f0bda1c3c094933b0e324bfc02a838d109a4fd2404c73f112a202476c8593109a38ec21d843f04ea016a27cc5c1247508664318219299a217c2f4801b00320cf427c8d3512861174242805900ae1c3c0ef8d9926fe457ca424d99a52e4d7ca3883531b314a5e9af93171605250e38786df0e7611dc7088943280a4e949d8919527e637841c08a93151e379c5414e118e764ee269ac4f90036006469a845d090a01643a181df00ae38449bf915f28fd384638794712946440a69ac4f9273e006422e86df08ee)) (q (ReplayFast.packedGroup 6 0x1cfc26b8895102a29e45748af315f249e454748158222135c423873f25ae1c3c40a8aff15564e6c5c68be920cd205626b8815019604444498895108e1cfca9785910bde50aa26bc1110e7e1c3c26b88d114f22ba45798af920261dcc8e4935b151d234690b81110e7e4b5c3878b0915fe4e6ca2288d11e252c2638781110e7e135c90b94df25ae172c6c594852a3e29ec5708675158e190c2498a07138e25fc5168b0908d2280483d8c530b4e357c06c88c0aa3f172c387811109ae1cfc90b94df25ae362ca4287730f96547ca9e91c917d22a1aa9ec7cb0e1e044439f84d7242e537c96b8d8b295a547a004c0090c3a17b4989812902f22edaa8fcbe914e1362e2de8f13090e2e3453d901317ba36546c554df94ee4d748098bdd0b7a4c3290bc4d702221cfca6f8ae915be2bcc55a921715f1537e088873f09ae4b5c38794df209254bc5558af1274a4d0c1a7951eaa5f044439f94f8a9bf135c088873f25ae1c3ca6f952f150154ee68c8accaa5f54bca9aca69220e28caa97caf115562af41a8951f2025537e088873f09ae1c3ca6f952f12ee26fc4ff8aeb14ee2b7496292fd26ba404c1a89531995221bc1bc82f901561de4654877b20f6314c2c0902d1ddd54be38781110e7e135ca6f952f154a485c54f552f8e1e044439f84d729be4b5ca9c8a7b20260d4c516910714c6547e683951983862d4a883c3e1220d537e5378ab7156652b6809935b86a647425f7c52717de2a9455091df1b952fbe5f7930f95864b1c68c4bef88d62fbc5638ae119cb190c68c4bef8ee64c22293caad153254aca9744d78222135c30a85c10d4e164440b80ca89af044439f870f2a3e044439f84d70e1e149c5f785bf23022f742438853064641249878a8115e22a5c6728a4ea61f52b4987935aa95b2e345754befa95a2b345558af109264e6c5f754ada95a2a945418a6d24f22a82a56d30d209211aca9c8b08a8732a1c8e48a70a0932af45428a6f156e49e4559452782221cfc38785272302121c824535b954a2a0c93c8a6ca0934d748248d8baa3229ea293d5352871135e088873f0e1e149c26b8d8b15d22bcc55a8ac515462be43b9910508d6349c5234d8b89ae0444339873f0e1e4d6ca56835116ea0c642df8c2903ca54cc6c554ad89ae044439f85270e1e50e48829181090e537ca568afea9bf537ca3f930f2a6d537e96b92fd0de14c3e235930ea8ff2adc5598a3d0ee63532a1cd53327c54d6e26b81110e7e149c339870f26b62dd42df8c2718522b34563953915594d6e08885270e7e1c3c9ad947f0b7e46045ea84ab02fa446600c80f089af044439f85270e1e135ca8f45278c2a17042c991030b223b64a1c44d78b36044439f870f223251fca9881110e7e1c3c26b94df12c627ac5528a9914da2a8450f87730a4d537e39f870f2a5d4ad653b8dd51489135e2ac859b02221ee4a6f861709ae43a48bb92b5003212b288cd51f2a6a54c41a8953b154a2a64536856516d60b3418d83191476470c6a283af223154ee96b8be9092654ac97e856508d616940688bb7261d5126a248a6eaa7311ac6d6547fa5ae54e454d8acd158e2ab4a3f8ac2aa734b5ca9c95352a3d54e61f883f31cfe004c0088015132624f4498947f127d54d696b953517d254de5528db314a954d6a9687cb0926408453155338f962b1aa98caff15564e6c721552fa5ae2fa2a6fc11126b6002c2ac873f0e1e54ac2b292fd2a5a11ac67785ef0d5a067c20b805b29be4c3aa96c7cb154954ae3e58ab6aa532a0454b9527934229a2a8fd2d715e6547c57c552597d22732a91ca851342295aa90c27304f210f2a8fcae9156a51fc551551d83b61ba29bad37514f9546e57a8a9313422992a8cca911342298a83ad075158d545e5708191145923e613c814b00b5057e204840b0506057c47c551594ae28d46258a18aa2729143598a46aa2309c4126550f9ad62bcaa86d3bd25aa4f6ca01897d29f535ce35d8d72972f2e5c97d50cf8022004c86789309b4f2bd457494031b4d542e98c8c8714c951d6a3a8af6aa132ad49a6941eaa0f29bc9cf95059d56295aa81c34113815406501944d13d553fe0098015126153f62cb89b905f6075491554fba6222bfaa7bca9715ce29a456694f714655346a688ae8a65329c49948a6ca9f350aca4e92c526221dcc8e48a85242e2a2aa7bc191003d53d60cf86aca9e74df443654f195e22d4c55e502780aa409aa07caab25aa503aa77c67d0fc953b656693db150e2ed453854eb976a29d2a74c1610329081614c81bf040911be0bf866e85c321b4170846ea9cf053c0a882f8a9cb286c50e8bb51465538e55c8ccb157953865648ccb15993e8e0c08fa28a4f159435988391cf6149c0828c5b05b611945fa519b857e1f6c8cd54df869a016417c9323019a028c0ea9192a9b3159452b54cd8f520ed44424fc7802a3f1aa51d23907da10f2a50c0170199525e47981b088a30f44228549394e20b3451f549194ea0b34521548f9536190c54f4263958e25ac4f98262a90b258c4f58aa504c71f2c1318b8ca8ff1dcc61e54719b962bcaa26c089010627cc24984c0a87b124c74e4dbb811636ea26fc55b09bd50d67dd8c529a2b070c68a541f94f250465da8a8ea81f29b45da8a82a81b310c51e5407868a328a9fcc7d309321bc29fac3f707ea3aca088c1110e89) (q (ReplayFast.packedGroup 6 0x17bc90b5571965e0be2ab7d55b14dd3ce679c956da63a2a0279cd31d152e50cc79c5217aab6485cab5cacd25e6558668c8aaaaaaf17bc0049557282217bc42895612acf29bc5408a7714da488c42f8a7aaac35584ab35569952e39645275567aa6a2ed45299565a20e2872ab1d46d2a0d55861a7943aaabf313450d555d865e118a90bd445219a485aaadcabd2ab32ed4542541194f2504457c4ce594aa339452c55578bde555c1a9943aaaaf00244285555870e34b28f1d1e314ed552e8098a6e9b172b7454f86b31b154b7e97992deaa8f29dc51b909f14f554de5228e031471002642d8008a9ff03b48c9549586f62d1aa39d01314f150ee8dd91e3a026478c5378a6d1a72286a9a5ca7714f629ac15b876b2985384e5708d798ed635e248ac32d18f90026a7f81110012384c17f936115be245426b8af915ea1c3c42f8af328463792968d4732875384e0048e13148e135c004913314f1384e26b800915f229e457a81110e1e217c57994230eda384ca7f8cf1151e441451592d114c20b4c1f09546a5a344141a9804b232654dc051949505f1384e57c876d0e1e2b7c3fa854f1545369e6d38af89aaf0c9c19f8a1882d7384caa54009801205ac08884d70e1e4b448c0885f090e3a346ab889ca5a3002426b885f277105ae08894ff05fe00240b59361269505ae00484d72662135c004885f284605ac968870f248244cc5368e4314f505ae525816b14f934d6809924114ea190c69a5263819616427e5d2d71f96498c3784fcb99962a9ca118fcaa8532aac9f38fcaa72b508ca148aeb15da4e545505429a9c2332c55392dd1f9544aea1493bd252e332c9624303a61e332c5598aa114be2b0c931856507c2124c52f89ff137e25dc7fc83028caf124c6238ff90cae44aaa92c6b31ba950a69af886b252d4f9e3e18b02a603332ca1452638f862bb28bbcaab20062b325f8ca8115ce2cd65198a97149e0f0ea198e5887832c0c5788aab17e22b32094d52527c500260888b3529fe0bfc9b090270012135c387885f24c64f9c2c8884d108e495402d83c10bda45dc09483c300f60bdc2b08cc08783142c37481d909b60f028bbd1770bda04a403c8179058a10fa931c70f00120444a7f84d7166a0bfc42f85ef245649541a9930124c63c4a004cb3502220d3ca7f82ff204e4954915805b22fe4f9c00483c305ee07648c9803909b64c4a004c34f24aa48ac9f3917f204e016ca9b81d90dd2142c0045537869e464c079950d80f20fcca12c2031e6d4d8630a85c10b21497e2b28dfa966b1c3c42f8b35274a217c59a8aff0d76135c58187c3022253fca1282ff0e1e0d3ca028a330096076c8c980ed129a497c57386f1090e543454b943321d52cd6a12885f0222135c3878b3502d305a4882918124c7121c9318d5727be29ea0b4d2632a6e508c93181691bce4ec20b4d26314f6271ca7d8ae114c62ed44378f5107c20b4c0f8838b061e3aac37c87fd1a421a0c0b4833309220abc5af526395f636cc5324b3582225094a7f84d7069e501402581db232603b459a925f869e44142df936124be498c17c4b3589ae217ca118111069e1c3ca858b352a6f2a948ef8d6a966b1c3c26b811129fe217c1a794252846542c025919301da00e4a0281db05fe54dc3b6886d10d60de42f782f9019a05242f683492a1a379c59a55378e1e29eca7d8ae1145a2ed47a8803f1522132ca86c34f0b66116c42384e109b64a0c02d924f29ce10eaa85ca7d15f6260c4e58a0b15724ef4a988ae2a84b217c26b92e710be0444a7f82ff09ae1c3c2e594252a6e508ca8593e3092625f455b8a630aca37ec516550b94fa2bec35d950aa84b508ca12950d153229b454d8aa50aca1aec1afc76d06bd5436a129423069e5434aaa8a7112d626cc5568ac70d760d7c2b58569171a40b46b9904f115a124448e84d0aaab124ca6580d112fa260455b54cb869e532aa86c7690eda1ba455b8ac703b24e9c2499287a50e464aa12d4232849532e0259192a5c74b8ca8694caaaa72d740f28b20aa1b54346b554cba9962b1c41994b8a5c72b2498c92ef25c555465588aad2a9f190c8424d81a8de26e213ac27304ea0bf2181cd810b4a0c0c37c512b8f8629dc4ff89bf12ee2a34a1b838123922ed46fc87850f06183c62986f922560d9aaa6d287176d552e6788a84a9ff135c3a14b3595162cd46785381802253fa648c1c319214c3e9c08a7c99af335c550930f1565335ea7094e31996260c5058cd715c5135e42f84d6aa93513c53c5547866637c28dbc493007e0cfc6a682251d9a040c26084fb236d55167348a1aa0730f8481c5543906e0b4c9028a5caa83373c41c49b1950e26c451f553f947a3ac4542553da13228744d08a18aa5f0cfc69652b9947a536c95c8a20aa3f0cfc68d551994b2441c5114d1588d62d4c68a8582a9bf546417b544b837600eaa22ca8323be2ed293cd2791582124c5e081e516ba4a1e06885a4a4f3485c1c09205218e2ab290bca8519ca2a1a833ca7114de29b46728a74902b1fbc40a896313d62a7c54c8cd71535205635988151b172b0493f8a5c902b1c3c5c88cb9102a4f6c93f9356902b41ec04586b3102a192433e928702c229640f891e4902b1acc68b8d5f102a124c24889f316492c26941944a91a3404ca4e931c902b345c81086f113be1f4c59244d78222) (ReplayFast.packedGroup 6 0x1b8a070c071242e07440708a7914d629f452887c307ae318638e892583e20cb432bcd871a490386004809b00e2485c0e886730cae2a3c5498a8512be279c4d38a8714a63ef42b282d310721af435f871d03e2479437c80e101be124c24c8c611152472c15789250c1a15443fe465780e2485c0e8885f26fa54e4a3f91c928120b4c32b41d18012224ca33885f279204a6a338129151e2a145438a53143a07445414129a8ce39bca4194290aca04a453082d3278504a632b93df139a20d43e58723025150a6a918ab4a42f026c0049429242e286c5378a6b146e0cec1c880b718ba3d241765217a42e54f4aa1d133147154f690b885f22664d4aa9cd3a723914d4e5259353149151fe579935315e94df655c9353156d485e038809b0012224c428832310be50a49be9216a8532ab45388a87147e55e4511537da6fa2a0c9ca8a90a6fb4df45368a7b272b124c3918b8ca6fb4df49ca856526fa50a496a8a3b1492432ca36c7231c8550a650b82cd26014e5654c8a3d1442124c391803f097e3d2468d5341a77e0cbc50b530196d628b2891c273106101c60388f0d95f22346ab58abc80e313e40388a7514e2190c99540718012026c4688071069e397e2e188549baf2ed45434b6d95622ab45428a9907020f443219205106e55bc83d8549206a397a038c85f16da01c45608a5d0aca0b4c6eb40718c0a01c26ebcb6b15c12db65588a852ade17bc5b691c9021a1da44d8c5ed27d61b8a32bc8390d764f7a1e0c1d9167d01c65da860500e22a1a181d285144d026e04d83030782460424385bf15e22be40048b5728510f061818abd15f22bc404d80090cae2c0c38883c08caf2b345788af911263c345554303813600244d883030b7e195c44b910510ae0d446eb465793624d0432b8a8d1f97472442f8e6c8caf0c0c04d9181090e26c442f865715ea2ad45518af30e4e54e232bc7171f950c0e4d8809b0012195c44b912315d22df45508aed0e3629dc52f82d30605448e8918ab50136195c551846b158a2ad444b8009145631745cf8a46a247026c32b889700122df44d893008caf26c4891939515d22bb4561856515421c6c32b539593624d044d8939515ea43e454753959362217c9ca5467869e2142891d45b1363026c0049467064651fc4d8835106a62ea46e7946d14ee29148918a28a8db373ca9e954328da555451f49b18136224c00489b10b7e213aa84c171034126c604d946728fe54241a789b114ee550e51b8a1b29c629b24d8d4672a120d3c04d947f136254fe574953d948e28aca718aa29363519ca84834f26fa026ca3f89b1151a28a452292d5859a086a4d8d4672a120d3c9be89b128ce542404d834f28fe0c8c449800925aa285c84c8a3aaa134f24a3383232a122a3c5308ac507960b4c5958a2aaa135424a8cca8d1342297aa84c09b28ce5464a3f946d05a654f452a547f956a54241a9885f28fd542653788930012213c55985bf25920d3ca9f54e3867e003aa36c6b31f514b569be82cd25a9519e04d800928754a161e59284a877224c42853bf864a0ca450e52d5987e287c7868a22a5932a14510946d14ae2ab4942c2d3065e2caa814d035205149e6542946d2aba295a90bca79156a2a3c52395791455400e38d8aa09b4f4b24573409ba006026c6d34c41988220cc677509b93aa519a801c09b10be44aa4a1d4e31565026e4a1809b09f2400c53a901315160d3c7c950038136250c8018a9726862a041a79526a007026c4a1900306460d3c824906314ee2944680885f27d9418e3028bb51d023cd45295049aac629ba59acc8714b9026e04d8b350b362b9c56f8ab115ba002442a885f184e2b8423587151b592cd604d8adf15ba1acc53a8ab11582159459a8dd514852cd64a1809b15ba2b7c3598ae715622b042b28a9f0e2a29d441c92792a85026e04d894320922cd454050498136250c801c8f917a3181498e48f990be412204dc943013613e6a848af88137250c27c809b10be4b5c11685ed069216e48e181c3209253e45788aab0e2a2d4a116cc9f05f20bec9bf88f8831f09e402d409b9286172c5e88a811316274c5098abd15e22b349798a9728661acc2b288391d8201b42d082d305b20b6c0c780d1092e12645348bb716ba22bc456829f11ba22e41fe809b06fa05741b5822d11892f464a185cb17a2527496286050c161824542838123921e2472fc96713de314c46b8a8527b6190c1e893db25aa51f4249883720c6169a5e8c943242e419a5b6c60526ae2a14a3682d317a1250e72f8b6d06460d444a18ae715ba29d44e08a429287373caa589430c0a50ea786c6b308d61c548018f0d0da21ee484d4b6d80122db272fc00916dd327e0528149019913e6aab88950bde327c27c88de993f17bca0844f9aae6555c44a85ef001213e42d98855090e397c53b93bf069e294438b8c9e9cbf404c00484f910aa555c44a85ef069e397a79cc71719d1397e42f942b15e21c5c9d244f9aace555c44a85ef09f23ce4abb44f9aaae22542f784f925f62bc227cd557112a13e490c95731096397c9428aab0e2a217c9d25285aaae2254aad85ef176a4a12abdc8372ae14a1654192230b99397e17c8157019a006494280ed1cbe12ac5ae829f00f60ff2aadd557112a17bcaad5573aaae2254ab95579859a2842abbca4f2aeb2ed451c5573a0ce))))) (q (q (q (ReplayFast.packedGroup 6 0x294aa64c07110b639cc6f48639299253fc5db80d12a4e01b45735527976e034467c8dd6a9ff55ac6eb8fa905a6294c9ab8bb4a993290c52786052aed3e4642d8b6d8b962db455e4a0391320afc3c987db105115a60708a7f15762b2c2b28af71f223752070d4ff0c72549c2b4932b0cba197c31c8a0301c244cc4f08ac5156a225c31c82bf14563f64530835119be0fc496b919b087d038642d82df0d661aec07094c9226540a6359883320522b0aa64d32919be217ca644a0390b6280a814cc471541280e41a865d0cbe19cc2e590292a7a25ec50189e1151e2be414092eb176a4724306860f206a4a4445e88fb13d954f62e586390ce640a435d953caa975584566553d90be2b1c68c8aa4a653542c5614569aa7a53fc31c932910b615a2a97cac313fa2b1a95ccaad15721f0c6cd8a988ad30b34a9382df0ad2038495c8fa915994ae6899838705be15a407082cd25723ea41668a231586337c6558a58a5730e1c16693972a5e288a070cabd27962ab495c8ab319be03822b4c2cd0ce6172c814939713e625ac4d98a87159a2ed41e8837b0c1a183c41c856b0ad215ec81a836705d622e40d688ac84372a3410d8a28a0530b3454289ef12ce2af41bd8bb507a2472428090289e3720cc78d5411a82229c2417c82f185e20a2a9ecac5156a15946ea8a78aa63004400a9530aa73004400a8013127954c600989928f771eec55b5527a9fe18e4000932a9baf219c9ed8dd6a9ff01c457b94ff1f231aec7c854ff80e22aec53f939715950b8601282e080531c5c01448b78fa222da9a3c73b268d46168389184a78f21349e354cd802e53fa9d7c667275d49463398000a49b159c92851b7a2fa49325d6c3a71759442639791b6a1ab3b8c8844029a1aa00a29e3c351278d3fbe24c8fee96130d34584525d82ae4972670c72319c1433e00a90cea3371a5c8cd4d5f8e2e357a9d3c577274d1f3635d87cca3e31c9c8f851e9913247a26cfc1ff1b3d4e263d49388a8a70b34a29524d84fa4932910c5172441378e0ff8de2a683100c9a0536f911e5332609c34d1825464629c936e92cb163c8c8445788ae25928bec27d22f93c1e7838470882302140438410aa1f025411d407190b601c272cd135153e2a0c51d8e59143d542e68c8aa0a63f4c7c53e548b95be2bd45798c85154550a696b8838a823311c5365301a60228aaa02d28515854fb6a458a60a6874d0c53c537395160c0c52e535399e6294a98fca9307a24c7a9a5c71d1b654d0e53b8a7d0e224d2a642c76b19094c16538955f146d3f867f088309c3311ac536409b9c322ab2038c00900e2026c8c085bf1752121c42788550b6a224c19180d1260a0d3c42f9423268635f45348a6514c21c749b9534394f229f452881f1265b1c7437c530580e2002404d85bf109e224c5d4885f26623a349828a790e3a4cb2982d13326a628e20b4ca6b162628da04dc09b02d20d441a992a390be51cc8098a7b14da4fb452886bb26093c3657c89b1274905a604d802d069e217c0b4879595f22aac39193a482d300b404d834f10be1e54191816909f11e56a088a6c82d305a4a148a8a82d341243029342813701c404d800910aa214478693c90f2a225442f816915f22c0c5558aff0e364e94aa9940529fe16bc01c81db2546385e3718e1708b505a600488510f2a225442f816928063826a878af482d3026c038800910a21e5444a885f1e1a4f24704816915c62b84a0294ff03b635ac71885ef06f20be464f80cd0bda015c9f587b30dc53826038809b001221443ca88951e1a4f24a118169280a464c4d894ff03b600e4a858e090c0a35ac7a887f50ed21b8c951d3eb08ee493c02d82f90292055c2f64e099c122a620b4c851112a05a44d8c7230e3a2a9a3cacf0d13622a0457c8ae7152e28cc55581910f2a549c57c49b18012026c78692a314ea2a2c5da91c90bde1da411689b0a8533e4c56f52a39e1a217c9518a7914d6286c536819128221e563ca9404a82329e43919194a5474a8c30294111e1a217c95192b30c0a1f2c5da895f13ce269c54187232a614d0e9ef86bb0f962ed45418a53260b1c8c692479583861c8c3ca52a394de2ac4542908114413c369a1800910a200b444a885f1e1a4c14a148a7515c64a8c57054298c0a42aa786c009005a214444a8a6f156228f41c3844b90be4e42038c00900e2112c7869383912e2e7a8c1ca6f156a2ab45108a57273e036c8f24f0d9e1a4e0ca14885f2305548e6b5948390be2b1aa14c00901364e0c9e1808d15be2b8c54f871b10be4b8a684c8391a1255ea9e1cab515724f0c54c4cb58ae232d29e4c1d923114f0e3e1871b2aa14e0e004807116de112a69ac5130dc5112e03880090136112c5be889719be34d29becd211545112e2258a81159a293c5348a33242f0ca48984e4f9b9e4a226c3cd87148d112e6e7885f08962ab45388a59147e288c1c38caa8897373c9c18dcf0896291c5308a2b07c2393a225c0e10aca373c2258d8796d62922225c3870896235450c444b8aca0f84727930083a32b14564871d27c5038651e8a57289243145104071801201c40708abd159a15940e8844b10be4b9a225cacd15f2224ca338aab14d2407c51941d181c22a5c5408a4f06f60b342258abc81c301c404d8009242e0744070834f28ce2154116869b0bda4fac42f92551c2e) (ReplayFast.packedGroup 6 0x216c70442ff90c6217c038863910b6418c016885b10be01b443180710cce19941a894cd27722c24a2f85ad0b6221542f382ff08b54b9e90390fb1f9a441c4f051e395f254d454051e1a02652748f1493f857e0fc48f0493daa562ad2499c93d127e24cca858970a0c726c49d893a525824b9c98b504992fe271c5038b249f2725dc4df89ff1649348e28b87b29277070c8174935932624c44b8893529c224ea27cca4f14d20b2c5278a691a4628ca016c86300e218e442d802d09f23e4ca3d90489f2754a47c98a6b1516294c50e833320c53e4ea948f930c0a4c7ca724f939f2629d298fc19129dd49e65588a21157a49e4537402da63e00b442d806d10c601c43338665069e217caaa92d71a0e070ca2f85ad10aa1c3ca7c94f1281d55561a7873f279221542d69192805b216c431802caaa34d8c559554b9062209c14b82c2aa4f549c55044b995be1c8c25c553d9a7a287aa93caa32a5a340452a55238e46316aa8dca3b2a171c8c6d954e185962c62a65cabd1466293c57894e3155553263b98a48a97303bc0fb549f90de21b4a7d87732589522e52f8a551d32376aa44ca1f145a488c5145375816e042a508c2cb14214c7e98f88632912218ca4592e89f2b4dd43fa854f1f294ba656f8a8f25d64ba2a45c863263e27344d8885b10be4e949d891951bce4f7aa44d51b14f9520e1848d7d293551ee5428a21065e295a72cce5914d951769d78a90a88b511456e531f90b6218c038806d28ba16b442f8e0929964c7aa2ec85b1142218c038863917ba5172650c19106f63282a2fd47b16b94c7ea2f949f263e508c4d8901328ff455c536547b92122edaa2fd01314d5517698f901314ea29ac5368baf143526c64d88af50e6a2a8a973d315274a1814973512b95fe293c84f8b029c1338248959423291551165718a9f13fa2b82a08c191068a4f6e01f8108a67f4cfc57953c3951e316c54853af95c22bec5528baf14594d36332866700264eba99fcaf50ed6380a999c32518c94ca652f8a630ed62992973cd2126662a8a971c27d078d4ae601c803b0639220e2a78882a3c310fc21c8151034546ae359871529bd466e44a8b7ca19b3d7c4185067917240a641c857f08ca35b27e5ca5f258e3e467ec8a289db71c5c8e84e8595d22a348b88aea9c1338245764e3b85ae22b2704cae915ba2bc45508de715d5375e6bc8ab69b171c443938aa299cb2ba4576871d26b9335e1fb80e9176d2fbe02b80550f652db602a81db164d2cd63b6917092db45a451349438dd2032c37248f9859e3b6a468c73f23951a4624b933e8bd71cfc15445118c0e137e0c6867c84c7291c52291e1149d01b641d886300d90236038865f0cba013c31c808d04c62ad45628a610aca5222131c85b04c61206a708ac284c707d44a185652052321a0fad45f14d10236038865f0cba013c1a9889703ea2ad456289e10aca137c96b808c83eb01c432f865d009e098c0fa404f86a6225c464928306321a4402785ea84c701c432e885b06a6225c32f85cb09022b34561899515361c5413184df857e1f6c8cd8441249e137c288448180e218e42404527a49e1102240c5270d66542a0fac353112e54c415f81f511924a0c348843e83eb2acc54c8aad0c72295c24987150d66259c4f78c870cea15bc5e081f50b4d04a60388639265605d4240885b11a22a3c57c812910be51fa468c0710c7223e435d812912da234468c948292db20cca3d48f980e218e409492b911a234645438acd15920e04718948291a32a9c5558a83070238c42b4c85f154904a6449873f10be04a2240c481151e15a442d8af8902b4b5c643456995d247243b99072890305d442d8481150e2b3456191c90ee6520a240c48110be4b5a240c48100e218e42b48d1915563f2c2cfd45d151915a624080710c72172c4498527069e519c387885f1a0e070c994896d16a65212240c85b11f101b6240856916da01b4419883510b6167c56f8ab5158a4d3457c910f1ba232a4574845d0ed21b8c39f885f1c11167e2b48b6d00da1aec419948310be52e20bac0710c72375c523406d80da2ad45628a790aca216c57c808d02ea2bd442f8af328460d7a0bac85b15f22ad444a8cdf16fa2ba43878aa308d636b4839408daa4e29e2036c0710c723a14995885b02ea167c0468ae716064f9c03680d116ba079438e86f2811b216c40a93c310b601c431c856511a23d0c971808c91a3216c66b459f90b623440ba885b0b3e205656493db2a45167e03881750c724f0c293c565188e0c3e6438a5482eb419c44a885b00e218e4187817519be2df4387885f17de552a0bac07102ea19bc29e852f061e225442d8d0b0a4e2b045668ac3102a46ac41345279a160c3c2b28d8b190e33920bac30f112a216c1a98071030205fc0ba8bb708760de42938acd27b621ba293ce3b0aca431c59a430f912a0c3c66f8b7d0e1e217c293430f80e218e4a3e944914ae0b4c556885f156e4e7c37d859f061d3a1603886391baf28fc51e85651d092db6a648f91106601c431c94111f22216c03888330c722db46eb90cd15162a5c9029444a5c71c3c42f92e325cd433635d8fff219a3c6a6ebcdd715993e4603885691f222b7c55a8ac514f2291c2b28e731bd23f740688bb72a4f321c53054c990b613e27c8cf9100e218e49954f918ad253247c854ffa696)) (q (ReplayFast.packedGroup 6 0x31c65138ac101b62a2c1eb8c70ab5b218cad6420d8fae2b843b986b51cf61b5c106830ca08b3cf460581d905e6557c82280110fbe5604ae0504581d641142da56338e0e20acac08200ac63230c5fc807b24251f160f884910f8a1be2b17ca5d0c7e296ab11c5b70b6605fcb115627ac4e484ab16c17f242558a62de8c6f2c52230ab15c5ef22fd3d7619d8f5c918716f44618b48ac5316f4b11962780f605fcb12cbf91e25588e90980f10b260064316847e98df165495080a3003222965a48c6f0b6d1dfe3bf88a4834b05c40d256218b825672b0fc1db00b5587644382971fc222144288273084a0b0a87ac01b16bf06ec79644df8dc6211c44242ab891a124458641938bee137a0b0c54f20a61a040b08b5f03262384591878105561ffa1e9c64501be22b446283d303da0ab487a813d1171586e5598ad10be22b72b0ccee515b62b9c2f88abcac2f29145688f8515b9585687b86c10f15584e7b982cf21761e2ab08c37922c932466488582986311f4254858d216927662f68c31024627640fd955eac1f29c45288a371c5a286ab06c53309d14c1e204840b055a4c1a5e4cbc90029582e3be8e1e96432c0457b8b2115f9581eb0496070b0158262b38565157d581e77285f115b50f3615683cd20655816064834f17f60bec17c86df02b21662b01c3531d3d0a5e866807d052e3d7c41350cd8a624332b00c27b00b557fe5288991146957f608895b722fe013a619cc33160157ee0f2870aab9319942d5955688e7572423955dfabbe2aeaafcca53143a0b4caf4416b82d62ae2afbc1db0dc957c63b495f11d3157d63bc877b117157ce1a58a1ca2731e0c89c55f183b21b92af7c6b5151957b600a95a082d705ac55e55eb83fa32544248318abd32cac5435373a6e62b02af3d2c914dd57963d2882aa7771ce438250c3a0e24eec8c24d6d837e080209cc1390aca3b048618465116622e44678d6d06122cac06f80ba84db09b412555e3856a1dc43fb4981806e00cc4c089b29fe31dc47f855dbabb629eaaf0c191143d007e00f8a20abbf2aa42358aee96232ac45888adcabbb2a0c4fe8a8cabb729b44fe8a76a24b0b4c88746458c8a4492aecc37d1645575e39d952c878b10e421f9239249e09f40a883c4abab1cac5744ea39d462a32ae9c6b5190d3d367a68a74a7af4f5c55c55d19a322b02ae7d445156157363be8a4ea44f45f49135405a80a2a32ae5c1d90dd1007e0c8832f003d572627e84f70cf5571e57f86b515e12ff652e8a1917fa294aae2c1db1f35570e5608fd115b957067af882a91cf239c58555bf83ae1b92389c7130e3e2a82adecaf3158e49fc552556995ce55a454055bb8a6636fc3718bef28f556e65818cf1152d56de36d80caab6b2bf45778773160956ce065885b0f5d56ae22c8704a66f2c0cad58a9284a3094499b508d952e2a048468a4ea0d341a403948d38156234aad8c5ef1b9556be359927eab5b2b04181ca5d060629d2ad5ca2f14ca2b8c7748a7ca80b28a452f940514ed56a60558106ab4f1ebc06555a5a4fe124c4198dfaa1a31c7486855a388f23d8aad0c4a92a59567e59f8f6303ba016423e559d9112213aacdca6b14fa29ec9388a80ab3329b439a8a7cab2f14cc22c952ca70b013c9c280caa4b7496c4dc412982522a12347c8510d1e2152acac7690dc64d7aac9ca7d1d562992ac8ca9715562b9c5d78a32ab1f4d44204558d986e004aac5c7691e79562654b83d714d1561e29c853d0e094e1628a9384ab0b21ac437877d26ed560e22a8f62ab030a5c14987068d1b1a34349884eaaff0a6414e8706aafb1a14344884ea25744ac578557795da28bca718aa6aae7129c8c04c6998d22ab2aaecce92ab955ae55387bd1549559e25487049caf015c72b4b39aa5a242459c8706aac70a8c3f455618952555aaafc03b007a1c22587c4a3161d32ae6558a269f973f2c559555d9a522a92aadca450596297aaabc7090e0a0a843f44d1d8c0a3472a9acae3148654d4570555595721ef455b5535a13e2b72a96c7091c9a1c12299c5370a661c12a7dc7070a761c22038d52d1545013e036804f0cb6218c0385317a62e28caa69c6bb0eb54cae5788b03152e35e457f52e389b614620bacaf9152e29a45279341011904a654394d314a503865f792e2811b0b2c594404f80da20ec027886301c201c409481750c72342c046932aa9e3305ca788aa0a12b425457554f18e462ba2a77c699109d4e8674c94c507ae4e82a6ccfcd270254e4a9894e31935528e24985a49f17006c7b1404f80da20ec43180e100e204a432e865f02ea013c03886391362460c42f942327c615947c594811b664fb215dc2bb2945531e17c805b2917053c22054898e86213aa42d1d1261951ee74286e30a16016aa38d4d914b1503e9858a62a80702dc06d93b9807e041a98fd2cb17d22a62240c481158932ae1658caaa62f28ac5178ccb1451167e2cf8a8ea54729644be8a54a44733c454151e18e362e32831d35f10d53a16373827b0dc538260fa8a608bcf076c17e42ffa6be3a14576406d90be218c01685cb05fe216c2f3806d23c22dbc38791e3262e3824a0194fb0c0a531a704d35d28e24d74a459489290a488c8838a7a80db00b417f806d112a218c03886670cca0d445ba893f0b5a0cdc18e45e7805a0bfc4318cdf1a164a8a17fc85f05fe) (q (ReplayFast.packedGroup 6 0x1cf44498b9516de31c440289f50e7a224ca338b6f172a43fc638c4a924b201f463848058e7a224ca33880521fd58fe52b8aad2c13026c3358aae9b3336645664bf797ee5824556545598d2335e700964098d3295c52f8a6314aa49d441748058e7a3e5c44988510646213c2e09467172a007c5b780170e0a1c243ee8e4d03ca06fc4028d5d18d2218c66b8e819d02515266bd63f22d2335ab20ca771502323453d563fa2d249d2af8c65f0bda1a740c152759d3229a28b4ceab27fe0c32634c01f0e7a224c42785c116de214400b8d5d172a519c191886522d202ac64f80cd28b20f2463495f124e958f65688adb0ee62b52af8d6090b061604a4d95f10bf60c34b1bce63157d31a690c8c6924ea57b68b0858329372aac2358af0a4eb295c04d830c98d320dcb048c68a4332b44557921195aa20bc54e516985fa26a41d28eac9abb357417e83b904723ab62ad954a9abb0bc4404c0cd02ae2212402c73d11262144191884f0b82519c5ca801f16de1da4402880910ba216c5a8862b03361ab431c8d5d14ae2ab45108bf719e535766ae8f4b14be298c4178a549abb29dc5368a7b105f1ad4408c46b0e5e1b42404c769002e422c8af837910da28cc534921122d22b32093c46b255103ae52d83d71511007e39e80eb0036076479e882f2776200c427801f0b822cfa00fc82f27761cf407593c9069e006c0ec8f3d1006357442787a10f261e8cb068b270ed20c8c88586e716de204440481270156327ca7b801f0c7217b4756401f825232a452b801f1559049e17e89a906f249e465481269abb3ddc59f48098b1a0bf44d48379101120be6ae8893105d357639e80eb03b230dc00d8b6f167e3ddc92c84a918e31f7493b482f81d6076479e87a30f421da439e93c9069e0c8c593801b16de200c8fd81e5167e032417e89a906f23d34404c86d024d03ae39e80eb1012224ca4d882f17f631c478e84a50b8531c6404889301d6200c6ae482f81d620bc25280eb105e1154404873d0dc61da444384872936224c5b7927510c631c4af6921898e3202439e80eb105e1154371880323f6224c6388a5ca43329a490c8accabdb32a493c5275a4ea2b345608e1f157d20be39e882e97ef58245fb549b901203ac39e8b6d140a11e402d86e31cc2032442590278b2e45f417c480981d61cf45b79467109e2144615882f090e115437386e305e61ec440485c10b2e409c2f78eaf21fa16842d3856d1cc543f65118ac11a7a2a1a404c0eb0e7a519c417885108aa1b9c37187b10f421da417782f30bd6128c22c8487109e30ac2e190fd0e0e1f7c40295ed03362024a4d96369013186c404563790ca2b6c08e8db702b5526e2e58865023a056c2f78e35159a2ab4b0491caa1fb03ac39e9467105e30ac42884550dc61e843b4848706462dbc0f290fd10c649d45668aad157e58249e9c5fb239549d671a8a5b155e2894b048dfaa4bf2a5c2fd8a84a43328cc92f8abca1fb308c66bca5314d2322e8e48a5098473d2c07bca1b14e248f46fd40eb8e7a03ac07b9467105e496425489d9040253ea4ecd581184520be87e93ba824f28cc54b9407150103de075873d2abe03dc03d8079024e4f4c07482011915049e07b807900f6221c075873d2abe2db43d8805b0dc6141c2548f970e12080466b812710c903de075873d2abe2db45b781a7105e03dc3d886e3275237cc4b6c07d058520be38394fb0fbe00420d3d3bb0fba575a07bc73d2abe030c02b888701d61c0c0d3834f040203dc03e957f0152048409184e710ca1e4c3b341a78186015c443873d16da2dbc79d82f92316052c90c84a9232201f429985ed058621943c98df281d71cf4aaf8c0b034e03aca96801116723934ac0957f12da1e843d887930f46030cb068b95105e276442585af05f2052c05449d98e7a2e540618e4d1bc607945b79083064649d406889e50b62516443289d90bde526cb1b563b9afa29aab1cc3d70619526e18691e5293558de5298a69176a2942a2cc3a706ed49d605485b5024619b24b6c82b1052224c7af40eb8e7a302c5b68b6f00f203ac161896d208a4f4c7af9274834f1cf4aaf8b6f0e0e1c243ef926f01d62d7482293d30f621b8c0d3845d28b14f4e08d93d2a08b198c2df85b4834f1cf43718c0b16da2dbc7af954b110e069c8229082834f03ac2de884b0b5611f402b81a703060494116545981d60fe41fd818102f2217443185b5015216fcb0c945915622b9c56796358ace472aa2cc0ab0b0e2a1455792a7a2de28824b6c0eb0e0608044b692a69abb1f5c39e86e328b21f7c3ee8455002a1c241008bfb1aba30b4077896d83022eda408d3bb0fba1cf43848e4d1f2e2b04408896d14ba0d3ca3381fd1932200c37194591aba1174573834f15824ae40748bb727822ac467385ef269e3b929e0c58d278135766ae85c2824f03a40938bb701524d3c061851300b525b639e8b6f15161c240f2896c98e30794560873d16de2a2c4b6c32d07ae25b2408c84f11262fec52e8855144e2b0406d835315160f5c191880310220c340f2820d0dc61c2422a8df2841b213c449916315ce2fec52e8855144e2b0406d835315160f5c4fd89bb12e60c8c56e8c710f721f5c1068ae10ee61ad44358759245e2cac0158c8d028613f422382d7163931c6427889310aa0d4c5fd8a5d064631c2ae0d3fb0b29) (ReplayFast.packedGroup 6 0x2b9c1068c2b1b9a45fc063845d198630dc54f898908fe1cbc02c850d058620ac3eb8e7d15c1030639e8b6f01ea17bc07b8c2f0b7a09d45ff8e63018216f47e540c18bea16f40608a1d14a62a1c544833301b6218cb1d40c18bea39bc0608a1914b642044318a508183182430585bd0aee0b7c0109017153600fc06042b1807e0644084922f09823e6424f80d3088a3b3a060c191247e042a010c3d70c8600847718e23132e287c91782b1124222e462988cd115a32d406082d701be401c0504e239c463702731ca3315ce2a5c5348acd15560644197803f19052ffe07b85bd0e7a2dbc07a85ef185e007c731801b21fe077c24384a300b209ec2ae96330fae3f2c8768a33152e29a4566832f17fe0f5c41b8b2aa1db16f47e585f513b216f47e58863280a4acc3b98c8d2872465c32185a71d3a4ffc1c08a1c9cc73cb46a281bb04e609ec6f990fe84eb03dc2de801f0e7a09d44258e6305ea09e44dc8d451e9b006c7964e638e7a2dbc07a85ef01ee30bc2de82751096007c17d80ab1cc60de47a68fcb951629745138ac12b5a036c3358ace9e9b17d42de89d910c6217ca02886d0ee64aca4ecca5b144a2a2419789d89cc728cc54b8a69065e53da13ac0f5003e1cf45b7885105e2398c13a89891e8b006c6dac45521fd09d66da805904ea3f82731d17901ed36d6aa5850d1fc256041614c2f803e1cf45b78c99110e0e341dc82f110fe08e4aa5850d0b2d0e3644388850f522d443d380c90b2e0e3400d847e93b32a7455f8a251512398c64440f78bde03d400f873d16de36d407b8b1710b63264443885d10b2586c1918c0b13b222141bc8c2f0be228945448ca314e530be5428a21194629ba4ecce810ed22d44617812f13b249dc3dc8f45150a259c4f789af14ae29bc5578ab72a620b4c2f986b502ba1d641838ed1099a456a7a2c5f124213b2e9b98a749b6b03d400f8add1562297458b885b10ba21645678a7515c236661698e5c8aab1ddc02389270aa931a658b8c990646007c42e885b0e7a03d45b78ecb18d22ac45678567184531a66348a21145228946e98a1e98d306446da86799d0245bc4db896f14b62b444fb8a73153a0b4c397846b0afe3aac91783e91f323f4c0f68678962f1cf407a8b6f162e31a4b0c8cd701ea586400f873d16de3664765ca8d150a2a242b38cef1505366607a9619003e36645148a251c3e2ed43b98a1b10c228b26ccce6f01ea58640c88d992c5e19f26ccc1911b3236d68768aae9b330f5c6aec1911a3b2e6c697886b0cfa1a0c073840f09f6476431f86470c92314c4db8db499af28cc54b8c8ba2de2b6a634cb170e7a2dbc07a801f10c6217ca7c8a131316274c5198a9714d22af45788a812b8e0cbc91782d310723d2c1f48fd303da2c2c555949b0a8600fc39784c2962f1cf45b780f5003e1fbc5588add15ce31a443188110c1a297453a82d3144e2a2c1978add13f626ec7a683e903da2a7c588803f0e5e12fc26185550a3e2c5a634c73d16de03d4573801f15ba58644084c2395622c442bf48118fca04a66e5812882bf2ed44358a750ee604a64308ae081ef03d400f80f710c62174b0c812915822ac45888ce6825303dc431801f10ba03d4b0c8bf7025204e65618ecb155904a639e8b6f003e03dc431885d0252057c50c80f52c32007c5fb82df07ae265c4eb894f144228a45198e6f19ce04e42c0415f952e2a345428a871a3a2a0a094c0f710c6217407a96190e7a2dbc757815f1a7a04a20afc0f501ee218c5fb8eaf10222b0207bc0f5003e1cf45b7815f01ed20466798a5c82bf3a045fb885b02be201656085651561057e3928bf70b9648f4a388837100a2a145568ab307020cb42b891c9176a0d9c3b987890c1648bc0af8368900b1594a7640f781ea007c39e8b6f0b86458c10694ed1f9603dc2438f9718d2190c9e295d3290d03de8ed927881eb007c39e8b6f11262e54a33884f10a217044028019003603dc07a885d10b621646ae95e70ed2486440890ff090e1a32408cac315363ed4408468d8c9a3d1207ac73d172a224ca338805003643fc24388510646213c2e08b6f01ea1f5c38381e504025604414876910be21845fb95e91846322c52940f5803e1cf4449884f0b82519c634873d1126213c2e08b6f28ce201400d90ff0d1a218c5ca801f07f203dc2518459003203d442883231b321f7c00a95f1021a047c66b837922bd366687f84870e0e0794611468d8e7a2e544499467003e21441918b6f1b32007c449873d172a519c42785c1100a006c87f8487088619cc6348bf72bd258fc346945518511a363468a9d154a17ec6e554559bf63d143268a248d1b11ac4ac8cff2552183c2fd89b713ee58f402886d681ef201439e889328ce006c87f84a3090e2e5400c80f510a20c8c42785c10ce6007c5b782ef05e6077c13a827b105220c43ef87d70d1a1a643528015110a03dc4318bf728aa57a65198a691bf62b32a2acbf728aa58fcaf48c291bf628a2af4d5e9157e398c2d255e98bf6049c6e58aa4a8ab295c52f8a55234a296a6cccd9914be1ad45314d999f6a20d46cc8c7120ea370435a8a289b3353141eb95ee98e357a450e40f787f23a040c1810d18e2571ca2a91972bf203da638ce8118e251546cc919794a6465c5344d9981ee3664afcc3812bf131c65428abd14ae29bc1c08cd6900b)))) (q (q (ReplayFast.packedGroup 6 0x3f2e46185ea9eb7230c2ca479595f21e5443095289e971654771c5131b993a1e5738e870b7a215477183551856165400f93fa9dc71cf45ffc323146602ac77180f516de2b9c54b819117fd3b8e534832314660d5444a8f77159a036c9dc8aaa9d9f121c74e4e878ce6398a73ec1590c6937d628685130d5936d62d8817f2a5903fe2f880ff1b3a2a82668c0b50b0103fe2f8856719de1fbc60c85f10ace287c31f867d0cf6064c0c8854d0a8e2a0c1a980ff14aa16040558cd09b3f0d4c79b8b9903fa127a07fc9ab13d6258c19981890be2159c2bf858108ca02bc07f80510452089415982af1eb5334660982f92c222aaa65ac02100760d3c6344c2f8a9e1ca47cc4b9d955e2b6cb0c8c4096773c74357d20d0e11054e35386af02a606824a4c21f021504fe31289f11efe2212002c56722ca21ac2bf8267027e13fc62988b3008e233c48889391676001405d82e31292585441c4005800a025c88784709677159c2bf84ff08d6117c3c589490176025c04a88390ea249324a4c57f09fe3f04b098b1e91bf37342ca847b0c6523663e1871b2a9d20464b08a5a8bc756dc9b044ef9b6e164222ccf1d094a1cec7ed81bb2b3d082e2e0892c82bf01543194129807603d400f873d16de04a44088adc82531cf45b7801f007604a443180f510c2082c433815f2c7a21aa0afc63f1b96057c33e420b951a28a48b78ad082531164010834f0e7a2dbc191803b01ea007c3f28129143a2ed450d4129825218fc5448bb514e504a6433886f2856465c3eb870703ca3d2c07bc67d032229aa010c03b01ea1cf45b78c9901ee04a446f8021060618fc544820b14e5008642f873d16de00ec64c8021003e04a407a80f711be55bc324864709de2bc4555949b15fe2364540943313a6284c69b857f0bc620dc585823506cd23661bc89488e330dfcaec45e391b228cc540943313a6262c2e580af016a04642bf88371fa608dc1b744ef8252116642f873d16de00ec00f942a841700ec5da412981ee326401d80f5003e218c430820b02522b9a105c20b10d60c0e31f8ada841718fcb1e40f780421cf401d80f516de03dc5588a85026334f451040f799321cf401d80f516de03dc0988a8b29d604a607a801f15ba00ec094415faa2e2a42098c73d16de007c07a803b193203dc0988587015621bc1bc82f8826304c42358a8d1a7a28a2098d53d150503de5738a971a7a28ca010d0830b7a1cf464c803b01ea007c5b782df04163abc01080f715162b9c5608acf176a29d42b689bd0cd616840688487176e32541fb92b91372565c2c6845a81ef1cf45b780f50076420c2de820b1d5e43f439e82df16de007c07a803b210632642de820b00423abc07b89e7134e2a5c50e8a8d15062a2401f872f0a9219f40c98cb70cd6034406a80fd063a01445ce40f78e7a007c07a803b210632642de820b1d5e19f40c88a291466287c512872f0ada19f42d084871d923e5c73e9516804300845458add02be2b9a010ceaf0aee276487e8eaf0ada0c0c73780f70baa175c33e867b09de04c40c8802114310c0e2b69353143908461818a8a8417420c39e8c99007603d400f8b6f041608443ee87df0fae116400d8015137a16f44dc80ab0b16218c6cf940519a2372c95944598b7a26f4aaf8f2d03fa43d49218e62842326f42de82110e0e1c14a25919109520bdc03d82fb10c61c642c585ec842316f400d87050e0e115425182110cde26f4a7e858b10c642cc2f64211937a16f403c82011b3e162ca7e420ba10616f439e820b2b5614ccab3420b803e406c262873d193203d45b787b90fae218c59d80ab0bc6165a01dc0f5003e1cf45b785ef01822fec1a78c99042216f44de8c2f00f632d4431885f1b3e131401d87b9167636fc105403b8e0e1c140fe845900752cee9598cd116764db2668ca3315ce2a5c6688aaa9b3f4c4c9a78bb6996b03041a7801f042226f4617873d193203d45b78cb51cb60fdc0fe803b137203244328f970fae1e6422c8767128227a413782f6996b0d3c79b8bb703fa03444dc80ab196a367c2fa939c9b3f2a2c6fa8a26996b28946fa8a88986f2b0456685f5157d30be060834f003e08444de873d17f616f4079945f063a1f740fe803b09461c12108c0f501820d3c64c961910c61cf45fd801f16de30bc10885ad0cce367c18e4c2f8e7a03d42f780c1069e3264b0c886316de08b400f85ed10be14cc617831d03fa496c00c960d00b23a1a617c34f003e1cf424f958d03fa05f479b449f9372028c92d4211869e39cc6f48f37176e07f46c080191ce108363218e2281ef28cc5738a6915b6450c56640c18bde03dc617873d16de03048418323041a127c5198a9714d206441088dcd01562ffe60d8aaa842306441eb8acd01b6103c08482110619127e2f780f70182083430586090bea2ffc106908306461cf45b7857705be32d42c98591093e031c6da955e893f420c1918c2f01ea007c39e8b6f003630dc79681e510c650142c8898908fe016428682c310561f5c4318e8122d2127c8cb8c8c996b296c55f802115112ffe2f780f7018208342fa873d16de03d4617801f185637348bf80c7019211746618c371312406c23f8c0b00b21434ac682c310561f5c5ff8ad1153a58f4741872f1cf52ffe431866728c1127e959827590c62b52106c73d16de03d4617801f15ba) (ReplayFast.packedGroup 6 0x29842df884f0e1e1cfc4a689718d763b9a4a6ca650b7e29846e288e99112214c191884f0e1e2954530894d14be1cfc53287c310ba29444b88a3506a6294c50c8cf117da40b4773895713be2e0c1bf837d0ede23a24b8c88910ba2944427873f226525365308a55091a121c4a6888910a62164531884f06461c3c4ef899f06a6294c50c803f0b6616dc33180f101222d4c64e8fe300a1253651a94e3143124d6444948892631cd46818e4b097d24be2df959c84370dec758821b1565202e444880b29dd1eee3dd8ab8923f0d4c5c749038a2a1642396c47f0b29195e2358a1e889f0d3c17c4413945a2b546a98a62871f026c335433794c627f452f43359536287c6798a5483ef2a843b58aa481f73884559407f8e5a535201ec77910d500be0f8804c803b20d416782d1115a2fd407d88c4802b2f4c442401380220cd4759401180260054008801d129a00bc4c681f700fe326ca2f90fb089e265442d89f90c9a388c7e6401d805e26340fb807f1936517c87d83d70026004400a8413003a00f41968337071e2cec4f086138f861c7432b438f866e07dc03f8c9b28be43ec22789950026004400a8413003a1c3c39d89e11aee54e219bc02f131a004c00880150826007449890cf071e380a03fc02f131a004c0088015082607dc19b807f12e20ce400e82b720de24bc19083c922963aa203fcfcd005e26341eb844f218a2652017c07f005e3f1c44b884f089e265403f802f1f8e004c0088015082600f4881924506a243ec7e680db2a7256944f095d729b219ac48f936102c3217cad9407f805e3f1c0098015002200f42e08161109a01fcaeb925b29b1058600a80130022557c03fc44f132a004c00a8011005e3f1c2e089930aca54e44f0804f21b227e2017d539089e26540098011002a104c00e802f11b22782017c161007e004c00880150826007401e95d712621c9c2a7844f132a240c03f802f0c860e3c81b8f9908d209843fe90530d020abc7d24161802600540088413003a00f4aeb89310e4e153c2278995120601fc321838f02c2019c24791f120a61bd48ab82611da5058622789950c86004c00a8011126a00f4aeb8413003a0e3c0098011002a104c00e89310e4e153c2278995120601fc017915704c236c43fa90530cf6058486788b30cd624a430949358026004400a8413003a00f4aeb89310e4e153c2278995120601fc017856508d6190c1c78ff91d823e647ee915702c1113e0098011002a104c00e803d1f56264c63685bf2a723f347e3854f126a1c3c22795d7126211ac7cc444f98da16fc7e38013002a00447d58993009e27e42f88fcd2a72104c00e8883131a325c4a6844f1f0a326a64bc01518da16fc00980111f56104c00e8fc72a72153c0278d90926b24d463685bf1f8e3f34a9c8013002a00447d589930826007464b804f13f2159c2f88883131a359c73f8cef23964e0249acc6d0b7e3f1c0098011002a104c00e95390a9e3f347d58993109a24d44c68191192e013c4fc8cc38be21a0a64bc01100260054aaf493598da213464b8011002600547d583532b3e24d264bc013002a004495c8c6d1f9a004c00a80111f56264c0fb833716ba326c05b85bf1f8e54e41a89147131931b600a80110026330a32bc1f10cad31461968bc383e224ce6368d24882754e44998011002600547d58995007a31449c081a713c2124c20990fb1786263481081f1065a31b2628c41321f60044009801512663eac4ca95af13c21cf401e83370e1124ce00a8013002224cc4988bc3131a104c87d832d18a2247c0278863196a24bc64d8dcf192d314600a8013002224cc498899308d6159c7438013002a00442098c51129a21744978fd3193603d49734fd3882643ec1698bc3131a0cb400a8013002224cc64b893098a3004c00a80111326159c49991a5126124ce0098015002200f40d38c510bd6104c00a8013002224ca628c013002a00444c9803d034e013c4fc8bc318a239fc2fd85671a3d314639f88870f421b8c23e850d00b2552a5e1c0150026004420990fb18a2326c1a980211fa61cfca9c8931178626547d5925a9787278438781f117853f4e6288b6f19353a1e7e38cd78be215fa628d539002600540088c5113260b7c66b893129c63f3266bc013002a335a628cfcd0022004c00a8fab132a104c87d803d2282278439e90fe882707dc00a8013066e00445ae8c9b18a2225466f893116fa1c3c39e953913c2073c359841316a6264a209c1f7066e0d445f28b5d0016104a628c1f7066e2d7464d8013002a0044481807f005e26347e68c511d0e224c2e09539109e1c3c39f8931039e3f4c42e8e691cfd3f4e4c6801500260044758892e9d0f3f344c68fc703220044009801503ee0cdc5ae8c9b06763a1c4a6832110ba0ff27d5c5bd19853a1e19083c92529314600980150022264c0fb833716ba326c7e680b7131a0cec00980150022264c0fb833716ba326ca9c8c512702335e39f959e96130054009801125710c9619291d2866b210419a8cd713190cd600a801300223b5c19a8c9b161225c266bc34710812fc62b78faa8bbf16442ef845a962f40dc4908b0c8f2b1e545ff886317e2013c5738a33157a2c5c58188a116e62aac578949b185d2ffe573961919ad1e5653487951fa61cf48418e8717fe164a7e9ca9714660f5c57390eb1605)) (q (ReplayFast.packedGroup 6 0x7b65468aa103da2f7442e8a4520de29da0f6ca29151a0d1401f82b714be0d541eb82df10ba29dc16984c107d215140f64ea594522bb4a768a8d068a0adc4308a77286e3a92a77cb13148953b65468aed056e2bac7dc926a927f01e449f54eb86362f1c0b887c4a9b321bc2eb8379021a0dda216c82b085a209aa63c4790dd147ae5e983b5876a47aa955c885082a533a872c2bf2555195e32b8a2080a7014c8c94fa19e6e3e845ae43fd9bd20ff487286a8994f189465346af8d5e1c12819c3d1206552261998b28a8c30ecc8aac8911109239e068955283db00fc4ff89bf17da089c917915503a607b447354558c8628fa708c9e52b7638442f6544b90aa21442df88a08783006c1e0480985ea2022a1cd5e1150550ae23b805aa84b1cec97252659a7a2a4a64cc3b316a22064a4582f890173264443873f0f421b9442e88851bd6202cb0e4c99910e1cfc42887a10dc62df464c9279219a30ac2128c2511090a5e14b8d5184e60b0a051d2650032028c6a89450a80b1e8468588870e7e2db49e293fba19a0a5c161401583b600529e2c88d17a6552c442855b04714e760618072a7031eb4afb4c998e7a1e84372888716fa2dbc8f48b950fbe325c7c5480b8e7a1e8437286e3110e2e5407a8c9906aa3e2c0fe959f03ba115413c8273277622144058830a6e73d8c59d959f09464ea28abc73522ad4db639a8cf0a6a70344335491594ae4e7c48a534f9032110299eca992627258455652e788aa2cea78cc7931e314ae621d8441052a0b12951c1c3011d4a8629c817f002502fe084810b012602fa7c5d4fb0e123cb49d48f8a8fb71f643ed8012a4f3170c5b9527782e605c41905261945e299492dcec11591473652091af147939563f08e54967b31bc22e902e923b0e448e6446d894e561c789446580f601f41fe42558d66119423680270ace2f9c3e18d431072345c0d982570baa42dc04f8523115a23dc48e84d30ed6530c59e8c3b04a94936b058aa0a48b2a9c5558aa119962a8a5cecad7173a2b42921caa71ba62bb291fca431a7a28e2910cad7154e258457a5211ac2e28a2906c88315ad47d66908ad6a3e32ac431f8aaea3b7053402d507f8b82443c2c99005018b03140394e938c9241fa63acab1155e4f5c6bf47638dc61da41a793c91266464c5fd946701e601cc2df85bd0b5e013c22d8877098a1d8c63a804f1d253e3e8d78ab49d273a4c5698e1f15f13a4e7498ca9259654ac3ac8ab69d274e6c8fa8afe98eb2ac456791af15cd24ce1a7919300f205f4a1244298e6a1cec214884d0b7a289c01f893315160d145f68d030386341c90e4933944e1cec3f784e514ba48741998225038637740268a7489cb21342de804b0e76013c42394cd1a0e54348c9807303b61b7c2d7845b0f8a139479b9253087d1f16a7381a289cb0fac94183f109c613544ba88650472531a214c73b0e6a3e3c499835317b21f1452e84e503ca0c7418c842925060bdc17c81d90dbe51bc2508e8b0b65139639d8353299a2b7c7c794790df24dec2438c7503b21b7ca86807308b613942d984e30cd931d66838e9326451f1656f8735205a0b7c36389fb137607c43e28d25106a31d415782b3144e00fc199822507d2239c0e94c7595be31d41998a2698eb07c4113803f144d24ce7c7873b15be1cd43f78a8b056e31d452e921d065a24ca63aca8b17ba0d3c5138c750386283417b432b8ace45842bf8cff016a02bc19551d3913253d27b3c85f24061d9a35ec6bd1ecd464620b926ca2f34cf45825163802607ec12387e3054930463318c10a2bf07ec7488706a2b712948a0c5b30cc236d2890c0590482462c1bb4db58b6e36d42d9510fa416498287fc0130cc616d40b886a8a1f7164c9139220a1db1b9437181db08f6016a867c0c90c4e164a862ce9127661fa429d85b2a17f1ef451650b384f6077a81bd5872a59401e512866b14453f6e31f8a9e9fa72b7431f8ad09f9b2b4456b8b9d15393f1e3f1801287df0fbc0094fab95b619345664fa58e0e53ec3f44ed394b617c452e407791162e7a03ac7bd160101ce039807700ea004a760c64d1aa53ace91c83ef08793aa63ef87dd00253a1e2e286aa986b30d42dc4e7f8b7616ca725ca79151e29849428a2a9c43288c54d8aad29c62b0a704c86f160937163948adc9b631ca45684d918e522bc25f0cad7159228bc5718b030c762f82135c26b05890f76064805a850f0b4c3fa87f70a8a0a1c1ee9121161535de2558bf900324a826b3d0bf1fd5326ea7381a0992f06ec1004c6d951a33745414b4f8bea20cc43587510ba927e63b491ae93c319ac5444995806600d44da899e93271cf4899494d809e296c52a8a6114ae1fbc3f58a5d129a382449a85bf21b629624a6ca57009e296c3f58a5d14c2258452c894d220a29a450c8a3512e302dc8b047eb8a9e1faa474c88912e2216c52d885914c623a452b85c10c4a428c429898d85e20e32474ca5512e2297c53087170d66436c52c85bf11d22e324b8c88912e21cfc3d08b6d0dca21445e982ef110925c642d8a5b14c225c41a9910514aa491c52c90db14ad25c65308a650f8622244b8885914c6263452b8a5512fa25340e8498d9eee4a8a4b8c85d14a2298453287c31d021c3c52a8b4f12e228d43788be9090e29642df894d14ae428c2d985b7018e198c078494d9112) (q (ReplayFast.packedGroup 6 0xd4449f801310b62dd42de866910b2217441b883301821cf4387880b08ba162480d8801110a0de41db8b41034613b423a850d095a14fc3dc880d087e0f249848b912a024c3436a93b704ca0da41b381ad102e15b454e8be915a5205e55f89b30ae63b82400c8170f4e2004791853e91eb221c72c80c10e7a3c0c2de8bdd18de230c07680ef1eea04fe31289f1027e47fc47a4f759cb23c0c2de8887101603045ee885d10a60c8c38788371066404c51b8a771eea351a781c8871cb2217442d80c10e7a1c3c4058f03069e2f744de88590b823e840f28053278606ec66383792a7a15b45128a73280e2b3aa9ecac518b62b1a781c85d10b6202c4ec856d15a229047818a72a37703645fa4e59910e030439e880b0e1e217472c885b23764844b1488590b7a214c1919519090e2634a9e8a61171a298aa9ece81106e54f45748ad315462a3c53c8adf14562bcc31f81912066102c76882ad06fe0fa437acd550dea28524c6c80b0c4a26344f8553d9d0220dc59455198b6616dcb11817f24261652908ca8714b22b144d08a709cb3216c060873d1016221c72c91bb242228fca14c35317b20ecc17c838d8b160e32908c0c10e7a202c2de8d952c5146ee419856d153a296c93f8ad29cb3216442d80c10e7a202c16f96291cb2414652c856d14b5396642d80c10e7a1c3c72c8ac51f6736cc5634e598ada2a7451295a515a5386640580c10e7a0b2c42c9428966729dca8c8ae893b354f45614815ab5a2a821e9ce591565051651a8a571432538c52a40c190b6221c42781450b7a170475788510646216442e880b102a0d3c1a98fbf13b20f4c80c80c121f90f4e2b68b330ada3a041e98a53143229540c8920514c2030433e43d387a6450c50d43d38ada0b4c679894f132e275c50f8a1d0e5e0c249178ff9124235541e949d993b22b3a40ac85b110e213c0a285bd0b823abc428880b102a0d447d98e191f7f2b0c52f8a291aa62b427d9ca41147e28d46a98a169c33202c42c8887109e05142de885b0b823abc428881506a238644198fb50d6a0a2a70cc80b110e213c0a285bd10b61704428881506a221746e7832310b238647df8a549c33373c70c8f752a623eca70ccdcf1c322a6c7dfc72f039e3ece36a86d305d211743b480ab0b2e307c31682c11fc138666e79051144a28b42b68ede971715b4ae94815910e213c0a285c10b7a202c42c885d10b63abc5c5881523752e2e8098a710ada29ca40ad0132b3a28dc5358f7514e229d450d8a6d2a62064436a8fbf0b410516443884f10a20c8c42c885d10b6202c0a285bf17160d3c1a98cb52aa219e665a8ec30cf229dc40a8a5e8cf332d47618e190cf2286270cc8151c323eca33cca5314ba17c433c4fb3902a155453a48158ace2052761ca2514e6296c66bd10715a52e2e443884f028a16fc428885910ba216c4058b8b106e062c66b8ad1144a2c645574cd7864620dc5bb88330ace27bc4d78ab3156e29bc54c8a2129b63964397803f06a23ecc6c686d5044a040c23481e91e8222e25c5cb8b06a2373c7d98cd715663b7c55b4cd79eae3b0c5148a270cae335a761cec315ba3e145224ec3a9c2290c7618a3a9eaf2b445208a2529c22aba5c5d2111cb22e2c54e8a41144a03a458c4e59947a557c5424b8b97162a7c51394e314852e2e7618e588aab159c66b418b9482159c51e4145ab5e221c428832310b2202c84a8145142e2e2c51041459016216c5fb95af1c42221c428832310b2425442e800f028a100c1a88dcf031641442aa8a5e9c43388451f4555946a538c52b418b9542574c7ab4145901621744438851064656bc0078145154256ac51d4145901621744438851064656bc00781452ade29120a2c88710a20c8cad7880b10ba003caa081451d6228f20a2c80b10ba221c4288323109e216c5fb95af001e5504397803f10b242542e187ef29c611ac4ed895314821554087837f016a17f40c581448aab1ad433988392a9e1dd42aa400f946e29bc53b800f14d956be42d8bf7110e213c2e1885110b22174405834f01ea23a496b8c8714e229dc53695af14f133665118a2d143e33645154f9195863e4452f428b8516298aad9c07b00f21fb2ad6ca3b14da56ae7588a82ab3b3fa435a800114f555be5469567859a086aaafceb114dd553e35a872f01d230f451e5541943a28e4a718a84aa7b28fc5388eb1150d54e654483d114e554c63978a6c815302a4039552ba5ae55027f4cfe9148954a624395fa9cbb2b8472e8acea423484455940e9859a29bca718a1a807303a401c523f8c7e48faa86c1cf0da5397672e8ab09f6728d452f8fb31632295aa02cb2915a54f366e78daea19b2b143268ad296f32de4568480b8e7e221c42790cd10161cfc3d086e504e61b8c443940510a2077414b801b084a4f3444250cd90161cfc3d086e504e61b8c44385c117a62214a028851084a0774aa5801b2575202e3d0873f110e20c4414880b00f20a8c150885b0dc61b940e1885d280a21444278323219a2e542e0869917ee4aec442801906f203cc1908dcf05ca285c5208a3f21ba28d2405c7a1110e1cfc298882910622164a02884f0fda43342e08699101553f6150829310510a5e86682970dc953de38c8b0aa9eb1dac6784ea5947627f451e41ed8b6e1d2460c8ea515e222244298aed090e07b2a76d2ad1e45) (ReplayFast.packedGroup 6 0x16fc5c98a99150a288455881c3114d04fe060873d10162174aa4885d110e03a4029807101821cf4387880b07a616f44298c6f0646117446180ed01de216409f83cd25ae081a1e6ca4514ee28a45468ca115b9081e36a93b7039e285c51c8a491486316c103903280a72174059885b01821cf41e6805314e629e486c8a7080a70f3403880b310b6030439e8053155e2ad486c8aac80a70f3442d880b00a6125c5688a891d62290224bc3cd00a6030439e880b289e202c05983cd00a643644ec4053910e03a4059885b01821cf4387880b069e2f744de85c110b23e8475781e500a606ec6638379092e311ca9e449794562a3ca038ade879b03a403880c10e7a1c3c4058aa3153220541a789bd10b23e848b38aa481d302cc42d80c10e7a125c5308a2b01d22b148668cf281d3125c060873d110e03a40388ab510b22bcc48a8a8f14c2217453c82d310b62b4c51583331546202c57480b30b7a214c4c68adf0c7e064476883cd07d2413437a449781d22174059885b01821cf4387880b092e216448a849914aa23a4531962f188e2e3490884870b7a546224cc0e9092e2454060873d10ba273442e80c10e7a202c42c870f0932206248ac887101650a240cc1f125ae33641998819092601345384819a5ae408224cc0c10e7a202c24b885925ae16f4a8c84872041125e42e807114ae2884537939f0666512475540e990ba02cc060873d01d2291c70c8a60843749fc51f40e981d21acc6e780b3107103a603880c10e7a202c5508ae91566297c51496292b4a2b0a066ccef147501c606680c10e7a01c4059880b10ba2164a9540cd8182086c059888706a60ecc64c888505f217bc5974071843615dc42d880b06a22064256891500e20ecc60982f729ce50b40664071922a2064060873d1016216496b885d0436221c1a885770166216c387807103ca0c6493b841712961264442961b01d21da436884971cb9245642d857704362064060880b122a0ecc42e88590e7a4b5c059893b093101c6a9f857725ae01c449dd61b107203a62bb94910be203a2038d2d700e21bca48ac8870182086c1a8891510322dd42bb873d110a24ec0ab85c3299a033249dc21b06a2221c0608915110a17bc40c885910ba02cc42d873d1016304c24c407180e233bc97e491590fe4d3a40cc21b06a20304443891516a221fc40c8e50922b221c10d8b7506a21e342df885b01821cf44428b410ab6245487290e911ea0fcc955867091eb0c6c18c88f51ce124562158417033a4d5418d831901e60a8447ac01704051e3634e91ea8c5b18a45a04499a5ae1262074ca9d01d2290224cc839292215fc95a84978aee11ac32b8a9d1f0a28ea1c6c2bf2725086e42d821b15062a7450f838d153e3f6c2f88d3c871b030410d8a83143e0d1442d8a9d0e7a2a8c4058aa113d6258c4d580b3110e19cc42e8a6d226a20541c68c2717ba3cd452a438d8d66435c41c8499092e0b6c16c88ad020a357c462421b8aee086c1c6862d10b62174060873d15a611ac2bb8ec3069e19e649d8d068c5b15dc10d838d08d6030439e870f101618b41a78d07038621649b2462d8c5a086c42e80b301821cf4387880b110e3a0448a86790b7e23a442c885306461e345158f3514351e363c68c8714f11e3688391948cf32174060873d0cf2294c547956514d519e610d885d10b615dc4058e6f10b219e2316c57704360e3442d80c10e7a202c3c6862d11ea245642c92d691eb030442e873d01661c3c474885919b2321c53c901f14e11e362bb80c10e7a1c3c405834f1a0e216496b94df077235149048fa08c5b3abc77995d115bd0e3642e80c10e7a202c5468b33110e202c42d80c10e7a1c3c514803f071a2de4a68438d8b3628a41a2834f17ba341c61481c30f19086e2bb880b043629145468a2906722174ab3800e8437030439e821b148e538c515421b8aee550410d8a1701821c3c059838d1336276c42c8a49193a0d1401f846b0b063f8c670927c871b11ac817421b88d6352a059c21b0ace02cc060885b0e7a2174761421b8166030439e885b071a202440586310c5a2a1410d81c329b6205e1a983b305ed18b641b891484370e34060873d10b62024059939f14ae2004387862d06663692059c0c10e7a216c1c68801101618c45fb870f110e18b401f80b30436062c1a78bdd1a0e16fc0e18fc5150a2ac41a2878d8322023a10dc85b071a0304400880b0c6220cc38781cf16a60e34059880b106e2a1442e821b14dd02ce42d838d110e2fdc31680c10e7a202c318883706a253341da818b067e2ddc40b885b071a2abc4d789ef0182202c31881cf067e1cf44048801106e20cc38787ef10ce353436a82e505d211a413380b310ba29bc41b88330f1a22e47a081eb1ed9205e41b8b1890132b4c2b38ab490032a742b38a988c632b442b38ab28c5b28842b38a24895b016402a863126dd0ed66098c9910122e4a1c6c80b110e396447a8b75076a304c1d9838c876b216c47a8e59110e2dd42de885906a22174060873d0e1e202c4008ac5158e54cc1da83f30632079499343b591ea39641a8800b110e030439e84ad0c5a2d041da936f0b2e221402d881929150ed660f894b076918b63d3862d110a165c7bf8017275920062b6856f0ae22b4454e896f148228944db89f714e62b4c0e79108895b396447a800b110e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x49403940cf81da01ca052c0a500e502460488072803300640954017802e033a3ddc017025503c600b80f081e7005c079416b956a1eec0b5494d96062a5c5f68aaa914f2884512916514651e6e92f8a88892f189c85a814f092d1d8e31d854f22261a042fa9372887f258456042c5a06e2a9a061cad715a62a7446c8abe811b02343c9879b0ed226c40618af927ce56e20b4ca41226629ca061c861011a030c3b48168811b1e4c6f7808d02ea030c1a8800b10c20b142de8e610db62152162d01328e64a2c74641758f36030c3c9817510c24cc20bac85f01861da48e6808d01861e7c6f7879d0f261da44d8817515722ad49e58a990f8633c46338a8515620d4444b819f24724ae20bac85f0ed205d48d78a2482eb1da442f80c3016e46bc19f886126c9054650f8a270ec63be2046c15102ea1e6c42f80c31bde1e743c98769058a10fc79791cd011a3e3c569408d887e3cbc44b886b0bde27642df92611aae02344a642c582a21e6c06182c5087f293c57c8dc714d10b163c989b102a2217c0618769058a290c56f8dc714b90b1670f8ad715a635bc54e41518f36217c0618793133a05444308b2e82a305444ce81750186217c3cd8793175221849204151933a05d4061885f0f3e37bc3ce879b0f261da443083c9265e0544597819f2572274442682c500fa157c7ca86b082a34cbc1bc8e7d02a24eb421f884d114e586443791e2914f229c358852f0d554eb64d882a7058a01f403c855f275a1ac487485bf0ce14eb6a3990ef1d194cbe44b8b2fac32404c5978a74a4835124a1f8dcf2512202c9208a3714e643c62fd8c4c933b05d43cd885f018637bc3ce87930ed23cbc430899d265d3cbe44b86270b8227660cf8e7482eb1e6c3b48793018626c40ba88611d0105d60ba89d9151e28e45298dc785963cba4ecc9d915ea292c6e38a6493b327648788a6093b34d0458989d9148d4e4e5818a4b145e29945498a1115714dde544856715094dce5738a97032228ca911cc6724452f865f08a92a6cb290462b8a72a69f4fb4a4085a3188e036c50f53478c4e41fa984ce6f143a0ccc52952e983b2070294cca8f150e28745299183a03e2a0a4e6c6a910961ab2061c8611bde030cb0189cc9f2b17bc43591e2939b030c6f7879b0f2627341a7960526f617044508850939b1da48c189b1247e4cdc3e18f95139948fe9748af4a30f0adc81951838b82433a3b1ca270c7e2892061c79b10be37bc3ce87930ed248fc9bd918710a21b848c1924f112e0be406187632532478a8c1d23f2896460c971cacd15f22b6c4b08aaaa30748fca2591830ec6030c70682f8a56b2b5c5128a892563467454e51839362460c43585fb256a4ac291fc32306a60d3c9fb886b255648fc2fd8ad70e3a4ad291fd39f247d4ad656b90f115114aae9588ab4852b110414a843aa53358644355261a4c22b5a946c991251913e627c8abca51b32a451e4d9b8f864bcc6cd4f1ba5e62be49f38d9b959a2aac78d8d9aa51729b453a88d914e149f615787f68247048c0395269a7924e7417c523f94de5124a8252378c7e175a908c63f04ad15e6419886b0af21b42904c67325dd44261748583089a402214ac29512e943962fa8c42a1af15b45b5508d8e1e390a81bc96115913f1657d88611d193dbe16586b3064e1c5c7b74fa182262c9258ec5d70baa04cc2238b1c9eff0eec17c4f758d6a5432798d3731e623e2a7b6cb031e0721747464ef387220b92768cc43064a087e2f7821e9d57006c2528b3a9ce32ce4a7d95871ce13a9694083f30e1240dc738c31724d139761d884369cb3060459c4e51809e2154adb85e31ca2218c63793469ca3013c42a95b70b223866915885b10a6386439f88a1075e076c17b4e19809e178ca5542e18ee64b5c5f489eb14764c247dd82e119d1379e24790769bbf121c6a14561a45603242c6805b161e15849714da59d521c2a0b4d4f302d10ed61da8a19146a0cec5294d9d81b626d26a5c86f270e372c9bb494b888210e40b9894a99b31ad46ea4cc394ca0cdc52a4ca193fa29b264ec4a50e0932660aa827905ea0ef25e8cab917872a148ab8a98972729545a9d62f1a412cce6f38ad4965f19cc8098e8d14da2c666ce8a7293ef03444da49d98dda28e47f38bc2937b310c544498d9dca310a49dd619142e290491f8a42922b29bc50d8a6d29c629da474c07b033a198c28748a7a55e109c73e928a8b3f167c54b48878bf64c7242bd08d160520663c290ee902b205450e8339142d205619f83451471202e50b913314351e36255852d00f6054a37aca85143a4a6451c44ad944a2abc520833d14b512665258ea51489125e94686aa87a7377c55b43cd8a9e064466143b5a6824efc51c420795ae28bc7c28a4a827f1ff42588b8c81d31cf444985bf01ea0d5442b40c1952e2a145e88a8a8167133491b40719592288c5d78ac080a7202c060873d016604fc42e885925ae014c53c8dd5148d014e42d80e9110e014c5ba80710b7a170475780c10e7a217442c880b25ae04fc05982071476375453642079d12081ca928c471585081e6238a7080e301c442e8a6f027e202c55980c1147a1cf455a80b32a4904fe074805306a2221c5ba885b0182202c48a83b319322214663878d095a351490483b480a703a403880c10e7a1c3c4438053027e0d3c5ee94cd0b7a) (ReplayFast.packedGroup 6 0x2c242888a7d00a655b2288c95914ea14445364b0992b229d4536814f14de013c539863f0fd6243453e495994f229443468a6b14da03dc50d832f12b216fc3208a7d0e3600fc682495994a229b40a78a6f14f2013c539856714e24ffca51468d81ee1a3453e814f009e29cc5378053150217ec2b38a1b1a162562366c1c306791a3653c8a6d0d9a29c4249814f14de013c3468a728d9b29e4536814f14de013c539856701ee144453a8897220a16fc51b8b7514360cfc05b8dcf007e383c0838b6b0386034453d85b70b6a05d436686e88a23053c537804f0fd629ca0a7c0f714f237a40a7800b06a2337c53a8a7d14da153c94585bd20ad053e07b85110b82190453e8a6b14f2300c0468a6d029e29c424b894312c229ca24bc1c3233a286a0a7ca6d14d6410c288849711120efc07b8c03011a37a42e0864114fa286c637847b08f2230c7978ff701de053c3728457838646720a7c85f0b82190442486df058e482c88790b5029e1aa43308b0908ae091c7488766858f090c13f81c105260b1a821c0f70a2237a42e0864114f20d3c5fd960514da178c539896114e2443c02c81db24aa3cbc66382fb08f2230c137858f00e603bc0e08c9b03f21aa43309206980729e407b85110b82190453e84970f8622245408a6b056e1c749358a7a892f144407b8de90b82213c2f18a7314da214c5ee8a790c8229f438e8a6b0f86410cacd896114e231bc23d84790dbe230c24b805b1fee0c545abc2430381190639f8b568a2329ac6f480f70a220d3c320873f18062fea811c4791fed144653585110c8329f453c8a6d0e464bfc53a4511946e29b453a805315024c6c32085bd14361444538464180a62a0498d8a3714d60ce45368a75143600fc0c8851114e231bc81188c28a2329ac0c8833912b6278c4d186430cfa182c304864108160f6c2884ff7819e230a6f4cde914fa3fdc5358a51065a29e438e81f114da286c01f8d029fef3fdc53c8de914fa1c7452881f114da419c8828a710f862d12833cde914fa29e453a90670b7a4a2a833c0f71fee0d4c5368de914fa29d42a79057971e39445408d7f14e53fde7fb8a7514f237a453e8a1b0e3a29b4945854f0b7a33ac6374ff794f2294451b8a1b064e07c42e08a6d2b4a29c47e5cc6f13ee230a6f4ca511bd22254535832d1d0229e40f880f714da1c8c8b4919520ce3f2a6f4c0f70e7e29e45288f7714e2286cad28a6c9807170453a85bd14e2190c53c8a6d0926168453d885f12d229ca2d0c5a718061bea288c33b16264a548ec83d916490bb64418a6c81ef29e453b82ed14a203dc53886b324fe29b2176c0f714e229dc53c85110d66256c4f182ed001629d4a788a1b14da190c6f4409d8b4202742d342ed81ee29c453c851114ee1acc4ad89e305da170453a8a1b14da190c38a8de9892624d633a85a10b4e248404ecbc1013a46ea176c0f714e224d453c9057112629d4176932f14e50bb649a8a790a2203dc82b889300a62a04176834f17f6135c6a7ce731bd223d2176ca6b14ee1c5c51b93b726360ce47fb8d4f05d9415e0298a6b150229dc4ad89e313462f744278a37276e286c3878e6914d903de49a80531502144453b895b13c6268c2de905714e64c3c9da8a6b01ee224c5ee8a6d29e228dc9db954481ef2a0453a85f50c7e03da987ca7714f21c5c53c8a5103e214442de8a77261e03442db848717814c3e49a8a790a2229440f885bd261e22545ec88531b9e0c8c185530f94f229440f88a6b1d020cb4186506781a20c3282bc51114ee24d40298a8114f21acc38b885f14f61dccad8917f08ba1b42814c85b14e524d653c930f150224d453a8511205221649a150298b8229dc4649103146e373c5c7832320ad24d653c930f150229f43e18a770e22216453d876b18ce29b2288c04f14e6144453a8a6f0be2159c53b8cef14d914460278a7314f214445378a6d21b629c48828887922a28da288c51114a2013c53c8a7314de29b486d8a710b7e221c98789351501221e029889315022f74443451194f2013c5398a7714de286c28885670d66256c4f189a3269e4eb40299029150229ac2fd886b1a5e00ac3c39066a75b29dca0c8a7ca69f0c0453c8567279940a6882934e92b3312c51b451194ea29e4359895b134618fc2f885672052256446d82570a22470408b534f94e2436c5364e5190be3942945c67325154cbe4b48a6c8ddf20d4377830a827f013c53c8a73146e29bc0298a7d10b2286c53d8a6d0e3a0adc3e1813f260f02dc5b1504388064c1c53a88890c4a1704429884f0b22428c36d847b110a05549e3852f8abe01ec2979042a60f29e453e871d25ff1f0ca3f47818e4e1e040e68d28a57b05c4909490d8ace17c42bf8a6d08d629dc39f8b6f01ef03dc50d455388e224342a952419ea621aa8e0c649238100160029160a3c737bc87649238b762f5432d8615257a4bfa3e0c6e521da076c06485930c5e48ac43247bf8eba1d7c3e087bf124547360ce86aca06f05fc93d4f9580723e3e08d80a89e5f157c29686610b650aee311920b0d121a2c15d4e8995ce153c5814b1d80462c7273ec345260d371e7448a4689cb44142724d6f8aee581a597c86729f126762cd934e923b190c2d342ff90ce0bfa095c83b01c504963908db2818f0cec48e4073818e01ca090c12100e5046e08d807281db)) (q (ReplayFast.packedGroup 6 0xc2c0f28e4129aa29ea5abc7ef16ad300e69f8a7490e33d2407b8c0301ea29f42e0887106a629ac444885916e629ec6bc8a769e9303dc60180f514fa21c41a98a6b15023d2439d95991fee1da4814879f296e29ea814c87106a6300c07b80f515023d2439d8ff7201e1b9c23d85c1219e016a807c5c105e6076c370920b0b313fde37290ed03b607649a34d978e7646740e18d969e9304fc5cb43d587aa336e0c3840e980721c41a98a6b01ee300c53e805302522a02601ca1b14ea0bb609f82ec90e3300c43880f710a616f4538802114da29f453a854f027e336a438cc03143621c407b8a6d004229f453a854f027e3d244458b570e763d4e5d28cdb14e13d2653a8a6b1dc73a048754b57827e2d5a601c0f7004204fc2e08f3b10a622245ab4871827e03dc1a7802118063b8c2c68bdd1e763d24663837910f62a047a988709e9303dc1a78c030042566450d845d14fa070c7a48a6d14fa002c8ce8a6a9e93286c536900f14e93b8e07b834f1436300c0108ee30b8229b453e8a750a9e1174acc8f989dc70d3c17d82f904f23cec0ef801b034a3b8c23f4c0381ee0d3c536802114fa04fc60185c10b7a29d469f8a709d231dac67d4de9869e0c645ae817d240106961a781fd0349300e07b834f004204fc5ee8f3b0b2221e45abd241150111169b0920b10ca07545ab41a586322d740a7c17d01e504fe0d2813f14de17040a7844517ba222454080f717f61cec53b8b5914fa1df438785ef0b221174436837916131b640e18cc6888b2c242224b2d9bc60c82584c0f7027e29bc0d285c116b229f44448b7310b2551a222c13f14de06940a7800b150203dc2e08b59146e29ac53e8b1514ee03dc39d813f14de06940a7800b14d6286c2e08b5914fa1444536414f834a29440a78889112e2a04535844522a228da222c1a5029e222407b813f14de17045ac8445219e2c2439d91e32b76248c4324b0981ee04fc53781a50b822d6422285ef2b32286c8bf845d14a2053c44b8a6b065a222454089e3134629dc7a9901b124629cc30085ff0da21b6441a86b700a2034ca41444594e229440d2814f112e29ac09f8a6f0b820cb45368a1b27fe00fc3358a732b5224b20a7ca5101ee04fc53781a50b822d642f7885314da0c8c0a78a1b064a4ffc1cbc03f2b52164a192c5c1220645fc8678feb0a1a3cba0a7c0f7027e29bc0d285c110a60c8c5b985ef146e373c9db814f165a42d20a7c13f14de06942e080f716e629dc51b93b714a22d6453e814f14e203dc09f8a6f034a1704427885306462dcc53b870f16b219cc4ad89e31ea63fec1cb814327fe0c9427e8d26864b19ac79341a5827e29bc07b844514fa00ec0d283250b7a2c22192c1a514a2111453e8053150204fc53780f7007628dc39e85ef109e164c44a80ab064a29aa584c053150203dc39e8b0914f6300c7204b0981ee2c246018f8a961328dc53b87730d6a54c4a8641a594ea111453e8053150217d453980f700761cf409f8a6f0bde06942de89170cce4d34754913e834b04fc537844514fa03dc39e919b14d629d401d8a370bde06942cb80ab1436451c53641a581ee111453e873d027e29bc8cd85ef007629d40298a810bea29cc42f83bf16123e2c0fe8de908f21634748812302b606940544e9188f211ec39e919b0f622c9c02d829704e6212c6f981a726ce41a26f4c0f7027e29bc2228a7d0e7a466c53585ef14ea00ec5368a370b2602ac8a38a1a96132a0498d9640888b29d4222860b0bee11ce8148a80888b04fc5848a81143629d442d8a730c7e216453d87ef12b6278c53695990a9e00fc7cc84c1088a33ec3b5877108e52c2653a8a6d27b229ec53a85f51611379e42f87ae9a0b29449ff8a7114ea190c50d895b13c6268c51b8dcf06520a342d3906b1bcd300e0f2960e8d1b06ec0ee413f8aee04fc33985f12052527209fc13f01ee29d407a8a6d0d1a225c1a98ced2b3229dc6018a8110b20ecc53d86b529bd300e53a868d112e03dc09f835319da03d453e85fb14e6217caed468d94da03dc53a813f01ea29f45358c030d1a29da601c0f7027e29d453680f514fa11ac60180f701ea29f442c8dc914f5300e5408dc90bf629ec584c85f14e51a3639d8a1b0a230d1401f89311e92467224bc0af0b0504fe2bb80f7146e04fc39d8914829f2a0484f885914f504fe51b8a7501ee04fc53885bf125e456c54085fb14e6196c5ea957301a22ea4535814f14a23a04999414f81ee033c07781fd2b1a1c1cacc87b924f6566a09fc13f14d6225c5be8a37143602dc52880db146e0ca49dc8a6c827f286c2bb813f1502003e0298a7d146e0cec2cd8a6d01ee003cacc803f056e3e2c0f28226827f286c063ca3718ba031c22e81c30dce4eda07bc5110d1a29ac536814f009e29cc5378a7901ee17ec2f88a8114ea04fc444834f180503de07b8a7d0d1a29ac536849714ea220c50d44978a2229b40a7804f14e629bc53c8b09069e125c1bc916515022224601c85312c216fc53844978a222c2407b8a7d0d1a29ac5368497198d2c263468a6b029e28dc09f890d98862a0207bc511029e013c5398a6f01ee014c39f8a810bf6243453a8893172a519c9824959989a28da486c14f009e29cc53789590c7e24324acc14f14de013c5398053150217ec346931c8a231a340a78a6f009e29cc4ac8a750be2) (ReplayFast.packedGroup 6 0x2bca7eec34f0041135e50d886724ea036c43184d69ea725642c3890d1cda1cf45b78fdd258a3d4a7eece6d1c3a18c22c3ce6d1fba1cf42c34fdda0ae3f72833d105143649fc457505790ce39b4005927512b22ba444a8aeb20ae286cad288aea0af3ddc821c70f1b6540a63118dcc9fbb2434433804f2c7a17ec318895915d222bc86d8ac3220a3d4e6258a6e9d3320e416a832a9c3b013c65a8d0590c6300e809800e96cb0b049054b1991323aa48ba8c028b0f2c645d38959121a39b407a8a6f1436219c77b858710c643c4b1e4b5786a22f9258cce6d1132219c3b48ca11a0a129c6018b650b5e2c6442795b4963339b43b488991a0a129c6018ca116ca2c645ab4b6590ce067425290452b6a25645b29281030637fc69cc0ed1a6f51944324d0590ce1da47368ca1230256d42dc8b5701de32547548c9d019d328644c86610cc6300a5b2c86716ca49d2601cea900260afc4144b5790ce49d45b289589633129425380ef2b1a033a53dc2d5217528de51b8adc94eb29cc5758789209129ce3bd87731f2529c648c88ae946f1dcc5704a1b958e1dcc561495b90e22192486cab70ee62aca457caa50ee62a822d2c3f107e6004a26bc66b2c79012650d8959068a52a44ad92751436256419f8a6f069656d4191935f0ed222545be93b51d7a29ac79b8bb701a2012448688af1a8a135c49f839d1a0e1dcc2de8af3158e1694552404980b20ebc0248a3689af286c4ac834b2b6a4d7c19f895b24ea22545be8aa106463af45748a6f0ed229ac5db80d11e6e4ed448688af1a8a24fc1ce8d070b7a23d426b8ac294df53245224a6b87e20fcc00983eb112a3af453593b49437256c93a832326be1da4519833f068a0d2c5278a972b6a008444a8bdd14364a0c1f983eb14d728dc5358cc722524c8c68384150aae162c2c693450a3129ae0ef8d4516ba03cc2de804f10c928de44a802100b20ebc1609323197a07543e291930016127a50dca33068a2a5c9af834b2b6a225419f8a4f0646286c1d791109437256c93a8a33069656d419f8a4f176e034479b935f068a2a5c44a946715562f74191802115f224344578d45127e0e748e185bd159a169647a84d78926135c2d2856d2c79256e4ad83331465256e1998958921b002c79b8d451a0d22be486895906660d2c74c88af2b692566516877314512436519834b066656d493a88af9e6e351466348879132493c21d8439033e0b0402d4871873a2eb41a683eb17ca0c642398377053206fc1368b6888e711cc0bb87ba88e7029c0bb801885db16ec25385b2827f396c18c40f78ed22212007c58714fa03dc536800f143604fc176873b1752144453542ed94da161c53e8a770e4e21c4537846b05da2944007813f0b7e11cc8d88a8111122f74443413f8b0e29f453a813f121a2a044578a7310be35ac53d48af8b0e29f453688710fd629ba007ca6d0b0e29f409f8a71180621c45378a6d247a04fc07b800f11122a046778a77018f1cec8e5400f90e229bc53882ed14a2161c53e80f71436031c540885914f6328453b873b16fa519c0078a6a818f21c45378a6d14e20bb491e8a51027e03dc6778a770e762df4a3380c714d511ce41a82ed14a221c407b847314ee1cec58c8a7516ae29cc4578a71125e16fc5d4915b15022fec40a931b167e387451b48af81ee11cc53b873b10e229bc50d8833027e256c4d188af14f621644ac48af8c9a1b0436188330cd6036406a88af0b02175c46e80b5022d2d5e4388a6f08e629dc07b873b106604fc42d8958963311cc53b80f70e7620cc4388a6f027e24344acd1cb150124362c38a7d14da04fc42d8b18910f21c44434473906629b4438890d14dd0bb6176895910e229bc07b8a6d0e7629dc235870f0b0e29f44198567236211ca4acc87114de03dc1768a6d0e7629dc486c46b027e15fa176c2ed121a2d5c5cf490d90e229bc50d890d14e204fc4ac4b57921a4ffc53882ed10e229bc44b8fdd14e924364868a7705da286c4388a6f027e29b45ab8d39146d2d5e2c38a7d10e229bc09f807718822a02486c2ed175229d42c38a7d01ee29b42a7887114360c047559599007e24341e084cb167524364388b3f0386286c537833d146d0bb61768a81121a286c5368a6b0b0e29f428880f6921b161c53e887114de04fc53b8c4114d90bb61768a7127fe216c3358a7285db24bc53a8a6b0b0e0bb453e46cd912a49e22c3ca1b0b0e29b222cc4591789161e4868a6b10e229bc07b873d16de28dc05b813f0b0e34dc22e8a7719be1b9c3668a50921b014c540813f01ee100c094931c90e32d5c5358871146e3414029890c9a7f17045ac4d0596ae29ac07b8d050e763d4c53a96211a7d3d4e53e8b5714d60bb61768a1a9a0b21c49db8d0516ae29ac69fc871146e243609f890c9a0b286c5ab8a6b00a629f48ce8a6c96af21c451b8b5700a6216453e8a7b1a0a427c53b4d05943603dc5ab888b10b629cc39d8ba716fa3ddc53a8a51228629c25abcd3f14fa03dc5ab873b174e29d409f8a6d1a0a153c1a88f52974f17045d34d059a7e2d5c5408a6d14fa29d42a78a1b007e566407b873b10e234147a4c5bd08da132c6da4d3f81ee2d5c39d8871146e225466f8ebd1eee29447c5832327fe07944da4b5790e228dc54080f714ee2d5c53e873d112a21448cd8f772a620c8c5288dcf27fe))) (q (q (ReplayFast.packedGroup 6 0x219276ec5bf219e440c5a4950921d13a6662d8ab698c331845298a6114c650248b84c6198c252c41eb94ff29893186a11886b0eda2a446308af29cdb218456a4df7801e4cc489980a09bb309c41bb430b86160c240f894b09a972b1c562934b14b1332602d920b0d4e14342c84c6b907252ec1658a6285470a8ca054c07a23212aa10dca35043628ea53ac19d0025157e61c855e93ab4c7c55a49598bf62ed2491cd57142e0ccc51a432b8bf60caa48bc3c10d5d1cc651280b7155d15e60f88dd88143098c5228a4b0e521df44ed899b12a60d7404594f310da27541c58a750e62245c6e795ff2026225c4298a1714760c8c0508a3d218611ac2bc8958814317bc1ae917f1b9a29bc22e901b015620cc35c86b70db2248c9b285ff1dc2014406980a08e6329345258731147529d6522877d1e1e16f42df928d1485245e522877d001e53cc4ea83510bde29c452185f5251a290448b85bd0cca4d342d293ee94e316fc4644a379d1a003c998946b0efa44cc4a9899b13b628fc394901329e6002c51e8a171476286e2b2846b218625663688583015e43da49aca45172a2fec67242e18052466c9da870f0e7a16f4986802923361cf496b870f02020b8457986d31a9a21b40e18cc914910b86014919b0e7a4ed42de800b0e1e0d4417091d129aa291a170c35105c224d48e894d5147d24d63e58fd085c31f2c54f8a9b23a20b82014c10114be298c49a80291a7e298438b895914b22454a6a8a3492b334fc50d8a6080532254014873d173e295451a872f29a900a653080290e2a295249aca5f14c6040449a895906aa28dc094802994c2295452e86b5133e277c53786d1197221ac52c945708c2182c0148571188d28de69f86b514aa28dc537c6d110d629ae22e962a946f29849858a5894371f2c7218a5492b324d452f810114c6294c80591d1146924d652f872f14a9243670f8a5a915f040458947138ada193c06c85a2893717ec0024101820222ba242c6631bed040626b886700921c4cada40498936286c43380492c7a0404242893505c652a476e890c926b135c2f785f51b9a45fc51b9631118658b48c0490d90ce040493a8f5303e20b8ca548959065e44444868aeb0f1234049d087d50fa6412406b830c921b135ca7881010ee64d72242c867009258f448685fb020249d4603856712b233bc4ff84d725ae26fc575877b1d31040617194a914e224d453783910936286c5358f5309ae4b5c8888e6d12b20cec6358a3711263dbc23f848511863ddc6a580d101de1c3c3308013007e19d41408f59025e189c53a8dcd030e02ac0804f59991e3d646e64f6f80ae156c2898fea9a973c4c22a878c98d729c449a8a6f10ce0124b1e82e321ca52a2538c867009258f424d8a1b05c652a42de85bf12b228dc772916e94d724d45378867009258f424d8a1b05c652a426b8c6f229e243249ac867009258f417194a91cda2f744498a370c7e17d469e89588def16f41a78c6e8c9716f45fd8c6e80931da4736849b1436135c0278049172a161e06593608093126c50d84d7009e0b8ca548867146e01242c38d4b1185161e43382e30936286c26b804f0b7a012451b94a90b2a02ac4ac81911835126e433849b1ede49d224dc587146e190c24d8a6f069e3d4c24984d725ae301c4ac85a1140e2bac38a89348b0f126c5378f5309260b8ca5484d725ae4444736886711262f744ac804929e2170401f890d009e58f47f185870c96193c7fa8a748b0f34647a9449b9ea6135ca78849b006a25642c3930b15d5161e17194a9180e1dcc0e78a071cd1126e26b94f11ea6124c96b86f685c73d4c4338a712b6a161c171849b14de22bc83385bd0b82286c51b849324a2003c535927506a20fac635831a94d73d4c457886714e256d417190670b7a29ac50d5067893629bc4338a712b6a0b8c73688951ea6135c5ba804924ea07c48338fcb1435419e4338a712b6a39b444a8b7524ea22bc7b7cf5314d7135c96b927e893722bc4ac8f531cda219c53895b505c6245450d84930b0e126c74e9274922b16f46ca449b90ce29c4ada835305c6161c73688951ea61da45ee8a6b063616f4068849b14350b8e4338a712b6a0b8c486835309ae013cb1e85670bf64b5c68442e394de219c53895b509ae013cb1e890d25ae159c2fd886f10720b8c8b0458790ce29c4ada84d7122a2434027963d0c7e193451b8a1b0b0e44144578a6f29c6256248ac86714e256d47a984d725ae419c51b85870016170493a8f6f1229419e4338a712b6a39b444a84d70ed218fc321963d14363ddc2de80cb20af36546374e3d8c0238f27a9c4d720ad1c4e389883c922b419c53744d792b2219c48a927514e256d4736873d228e52a45b78a6f0596012426b890d21123d4a26bce6d10ce29c4ada8d3f122a1cf45b7889520263ddc26b800ea28f219c48a9275228e4544537514790ce39b453881292b6944463c3877915d543c618b870ca12b198433180129def335464e80cf21e1352e0688c8912b1245648a8e6d1dee3f74537873d10ce28dc928800f2336352c2fa88632c7924567368ef71fba29bc69f909529520e4448a50959cda34fc4338f530ee6012484a4ef790ce29c4ada4915921a219c4ac8ef7122a218c8b2963ca1e31c2c0ff8c34a17703b41bb47138e265752834c8290a621fb282bcae90ee6) (ReplayFast.packedGroup 6 0x26ec1998735050e41c45914f538b7e16f442f8ee49dfb16f42df8ee500da00ec6824df79dca218c007806d23be404c65a8df699fb16fc2de8cfd0c0a16f42df8ee500da477c7ee8df795721cd49eb885f262255546f24dad86f2113a67ecd051dc933de1d9829505ed315e19c82ad07b2452a5decaed11922ef458148c98b822324549885d1d62003a5decafb191a2bb24ccd133001d167e2de88671332167c802946f0b2526662de85b50b6e14e44cc88c30e762dcc72c88a1208a004ca208856933316f42da85911cc224ecabe863300b2145c4cc493b8b7a1cec637459f8b3e16547308c8f28dd167e2f78479019e167c5de8a9112762a4a5decc4301d1167e23c80cf1fda219c2cf88a092771b1ca7f8ef48b3f11e42f7957d0b3e3c4a49ac2fb03b62ef417c4003817a000ca8748039ec61b9c37181bb10062f1226fc4df108b307c1dc893489bf137c5d880c9077644b226fc93b143a21142c886e905ea137c54a8cfd1505211649d80c908f608e402d888503b64e0417b870f064621244228a949277164c2cb847b04722a0c17c88850646212c67b8a94926b307c0ed82fd183e076c3178bb10b1e1ba22f0c5f50bc1155652a915714a50cc602c87ab13310ac67608a3e81d303a41988a4c81d328d451c93410aaa24ec51f893505622904074885f1fc903a60748d0493eb218c00742b194720d542aa8a35268224ec51f893529ba285c2e582b11496014c84180e9149e16f45218ee51aba28f2158ca3f14761bb44a9899b0fde1f1c4fa85bd1e760bfc1588a4293eb172c51f8a3b0dda254c4cd8a3d03160ac452185bf1e76214c5228889234a293a158c7350a9e0ac249dca17146a28e406d866b1482218c689800e8aab28ec2aa8a47142e28d4ad28a3f1276290c2df86411fce24d249dca17147228d44fa8a3d009e29049a081910be2220c5258053149e537468e455593ea013c5208a3d146a291c1aa8a17148a28ecad2846b147e24ec2df8555148524ee027885510a61d0c4498053127527d651a8a392682291c0f88a171476569451f85bd18de230c06894dd06190cc651c8a351dfa0cc249aca3518ae29244fa8487126a291c0f886fa926b315c5248a17147224d45258a3b1af22914632c73b0a21315e1aa8a1729ba28e462b8935149643ac52185bf1e76214c52295371112573262bca3514724d04a6e8a47146a07c418388611b9d27d651a8a4913ea546c52349f594920d5451c8935149635e4522873b16763aac5d289f5167d24d61aa8a17146a28e49a094dd00a603a48418a4f148616f40c88a3d2026181400788631a391f8e078807b10ae2fe22cfc0cf076a215c06887e30b3e293a3f1c0d10fc621843969575001d1f8e24387e31476292c52491e1148d215e1aa8f3a8fc71f8c630921e8fc721ac63294088e5b21842f4cd65001d167eac48c6514d10bfe2df81ed0e5a0bfc34486230c4e2d2478982331e46165217fd17f05fe115485a81ed08fe015c610946f11864114937872d012213b460c917f08ba22242cf8a4b148a293c0508dc9001e2184524459f912e205482285bf17aa42d405588890b3e37dc85a80ab22fe117449a459f912e22246f1832107920fd442b844598ae003a17fc1ed216a02ac8bf845d0e5a222444b85bf230216dc78786610cc605540099213088a36d44d88263262e0bfc5788b03266237244308afe85ff167c3f182ff10c217a23f1cdad162a3f122f4c00f059a3d742cf44459db202ac40a8743207e17a43f1956306ee44ac222800e8e5b16fc39691810b6e198c7a98515242640a27a9c72d2302198c33080130b7e3ddc38781ed14e21d0c76e86270c4a3c3c2ca845d207e1f8c9694f0f991e3084a284edd8b7e45fc85a91ff0d624ab4797472d8b7e214c1918f7703da3b74055872d14e212143a191ff094e1c0428780130b620c841e483f5001e3c3ca76917e9e1f189422288569dbb16fc7b2472d8b7e214c1918f770e1e07b4055872d08ba11544b28f231312015c27692ad0a1a161c6108feb0122109c4428df7126b21849af92d925ea27fc4df8977148a556c5688aeb05ce0e647b4900905d11cb605585bf10a60c8c0f68c6f0b22398425384a50c4a30841aa946f11d22d2400982bb001e4cc4222cc57014107b62df81ed1eee214c1928bdd0c46482c31287430a2a3c8c25287010b2a01cc17994bd088914562df91810b6e198c164d21322321cb20f6c5bf03da46042db86610cc61a2400990b524260d3c5fd874303fe4fbc151870c83db22242df910303da2fec60c82c90a2a17bc76e88610b7e222488182df26be24d496b8a6f26553b7600793f7176a167a28ad17f2c6242d2164c5bf03da21548ad84a7059245fc85a847f05e601cc28683f9a2be43fa164c5bf22b621541918bfb1112433c88185ef0c2a1a24311920b169211fc06884730b2a0bc41798073242a0fec890800f1d02111443281e5058e1da41648b97152d0b2618691c914d107b644485bf219e07b494f859526c216445a4847307f212143a182ed094a1c0400982c900e60fd422243f9a6c216fc8678b4908e648541fd87430593482c44484a50e0201cc890844483db1c3c44485bf22061174791845500b2188c2868515216a161c0398edd0cc2198c2d884ab28be1c0416483f910c2093c9af81c30db207b21fcc3f922c6)) (q (ReplayFast.packedGroup 6 0x1c43de878115c22e9c7db90bf109a3f9244ec3db030e4a52426c7bd043e2bfc1c8807116264e343b486e508ae55aa3c0d0bf2ad61cd401f87808f0b1cd4159878519891e063de8f512ad601c4a1187b909820f362438704843f01c442d821f079a58847c490290c7e1ef4a2e43cd90b640a4aaa821f1f6e1ef41e688891f12545c8ea43cda17e216c81495550ace1ef40388851079a2b1c3268ac71c2a0d3c14543cd80e2213c10f8fb710b640a42df8f89079a55aa10fc85b20521ef4038888b00ee2df47f290bf043e55543c08ac717523e147c447818ace1934145421f80e2222c5be885b205258847bb8eaf1e9e2b1a038c071217e28ba038cd470f0221340388fb71116216c814821f0f7a2324563864d141a0d44005885d14fa2272506c28b158d232642680711f6e351c8338780843f508c6a38781109a01c47db873b1f722bec35a821f0b7a4e3c48f8c6b1fc9087ea11884d0e76216c8148d470f0201c47db821f1f722bec35a888b11920d4453e8fe510ba375400748c9a846213439d885b2052351c3c080711f6e3fd410fc00b05fe299486e8ac880e3351c3c0884d10b640a4a11873b1f72414c3de8a2f00e222242e082ff159219346798a6511922f747f24071a0a61ef451783452ad600fc6a38781109a216c8148f890c7e06445068a65041a01c4085821f0cf9283682987bd1f12283456490530fa21ef44e58a0b145e213442d9029284655ac01f83450cd6036406a80d10c7e260c6a3873b1f721c3c58b81c91ee608945ed8fe4941b414c3de8a2f2ad63e2401f8d470f0221343878f030b7a06441a2840317ba0d3c50692a305ed414ea118d470f02213439d8fb920a62b8444485c105fe214c563832310ba003c7588fe517ba28b48988a62a0a7100c426885b0ce6414a6a3c84d10b640a4a11873b0ace15b4aaa8d47158e0bfc7c4905320cf16f448f8e1590ba22726a3c84d10b640a42b395550ada20dc41994230e763ee438787bd145e2b242de8e151fca073c19f8d469c2b213442d902928461cec2b395550ada2b2417f8f890c7e28bc2de8a0b139615cc2ba88331f721c3c48f92650bde17dc2f9917f00a23852814cad70f7a2b523c0d5550f0240a48338a2ca05355543c0884d20523f9442e800f05a620d4a11873b1f7255ac235870f0f7a29941a78c9199221b52833d4230e763ee45528afb106a213438794e31fca217400782d314c60d3c68a837907663edca1891c48f035554a11873b1f72213442d906715f6271c4bf8a0715aa2a94516846b10721e042c186b70d7202bc456857f016a17e445c5067a8461cec76f8fb8a0a72b5431f945ca0535554a11873b109a0b7cabb885d0f7a2272806c5f124853fd65178ad715c62b247e8d14314c93d965538aa5154207dc7ba8a3a99c72b8456e8ce31485336e06c816c94fb53ac67b83f30f89213642687bd19b63d944318a7c9f8b53546748a4b038637727b2c84d0f7a508c39d8fb9296a4d7c387835d1d1a47249ad8a92909b508c39d8cdb1f724d7c3d7870f15f62bfc4268ae10b0e55545168863001e2a942358a0712fe271c01f8a1b158e196c8809180909b2bec66d87c70f92508c39d8aff154a281c4bf89c70f5e032c9af86731ea221ac2f7931122fe2b1c2c88643109a211c85f93af1f6e21b41bc868120ee061412992b899b7508c39d935f19b63d9457f8a2d15aa387c570886b0bf62adc00582ff14c63b045634f659eca52d231dc63b20a640327b2ccdb28461cec9af870f1f721ef45538ad71eca535473d8a4b08d6440c2e08ab89ecb4d7c70f8f889ebb17048814cdba8461cec66d94b51f6e508c39d8fb90e1e336c9af8f5d145e2a9c56b8345007e402c3e887cf145e282c4c189cb10d600ac8d786010bfe22cc59188cf1616061c05f4f5da8461cec3de8cdb9f724d7c57d8aff15aa2a4415b87c70f9221ac01586010bfe41241ed90bf068a336a7acca890bea2a5a7a9c6b50da653540e18cc71fc93bf62e0858710a93b6e1a78eda9d5716fc8c085b70cc644626fbc73b1d55313e3dc9423094a3c725ceccfd173a0632614c73b0dc52e762de8863001e16fc433886f10d60de43b4885f257e50049af8df7089e13944b286e2831b2e7456b85bd155e33f46b5818d15a92e762de8c29189e2ae48b08b9d040d313e2de8c291a922a646278a1e9b5b02ac6d64c4f9f0a458451d8b9d81561a0eb08844e831b33f42df815118522b5c54e87350a9e3e646148cfd0b7e054456b8a9d0a9e1a0c0c688831512219c2de8b9d136e039c22e84671dfa29044308c4b067e313c5aa800e9dfb33f4272919e96872d0c2694c298b7e2b8c72e876d15c230a442f8ace985316fc5718e5d0eda2b8451385bd156230a45218b3110c2111619f8444985316f42df8ab10ace2b8c72e876d15c2166c3be8c2919fa21840078bb5151613948e54e5d99fa21aa6fbc3511bee01ec07793f29bef0d4403687c51bee16949f780129bef0d44431807d0cca129c2dc91c312ea37dc87885370bda327c77d83b1089d37de1a888631b3e397439d95bb27c133f62de85bf10ce3bf49de8f5326221db43de8df719fa3b94431800f23be1cd46788a8b06a217bc80985bd0b7e01b443395cf10da1cecadd83792b920be464f85ec9bef3b94431800f23be4d5c6fb86050c1e183451389fb12e6) (q (ReplayFast.packedGroup 6 0x14041668001107219cc2e7861099a7100c665c2df102910361e882df06ba3ca4746406980d2279c0438085070e0f442064069999627bc0348a0f226622546698b55039e27fc39f8cdf1eee277c4f9913113ad334e000800b13be0ca44eb4069808a010402f8061008601740348f9319ba27aa034c34113221da40348b549997332c05b89d699970e1c16682e7194b0cfc4eb4c6b88923f0a27ec4ff09fa21ca627c58f0b1224d231ec7390221151e2a3863d0cf530f6442912f01922ec2292c5230a4a17520b3c8b311722374456844702cd2f6e13c815500b52ef65bc8f9096ff4a144fa4a079b4e3f4c503863f0606332c5694b25876633dc17b87c500f225d258bc5a51b3d283655c8d6b156d281e56b863f15c5242e5178a9314ca4a1456448ff9c922ab247cca531e6a2a3a301c71d0f9a3fc4592444d99ce2efc301844d1f8223e448542b9a3ce3e3a142c73d1c8106ae14287870f1222e445e88ff05720e4473581ab115927167b08f8a928f45946d6916091e302ac22748c983220d1408448b786a62282426cf3b003e31fc1aa47bd8b7a31fc82b42c98b7a3c4c2db817f059110662ad84188b530674759456183aa070220cc6231fd50fe644b9012879b01f403c8670853f036406a8b0c8347222c1a983b3087211040b98947034508be1a2803f0e6a06442a7810b1f32220c0e2c0ab194906e65488aa515c2220c516407191422dca035c06b145e09d4581885b205206e4532925b00d609d45818071125e3e2442d9029038a55542f8863f145e499403b8206838b01ac13a8b0310b640a4038892f1f1218fc0dc8a6515f61f3c3e88a2f1416260c4e58f77174a222c19183551f6e2174ab5800f1aaa0b4c4e283e929ed06e60dc806b04ea2c0c517885b205201c45bf8fb7053e58848b78f88837301ac038827516060a7cb108f8910b640a42f985f70bde06e47f28a2f16fe3edc0c881c515923734037956a838b01ac13a8b0310b640a457d87cf0fa228bc50589831396508c3dc856d1c6a041424388c11e3a314c7dc8c191b1906e603582751606216c8148071053e58847c4863f16fe2bec3e787d1145e282c4c189cb10ba2fec00785bd24ca2b24ab585f70be615b4335810501a2035449088c116162d744548c5303ca1b0c11782d9038a06e214fc07100d609d45818b7f10b640a45179555053e519c4448f890be218fc932429f80d63db413ac06b053e3a3413a955500d628bc14f8fe5016e218c8b09028853f09d4aaa806b284601c43dc83cd07f22f140f2829f1f6e10644319029088b159c9e94419945e2994197921f2b250a7e3dc942300e20fe45e283cd04ea4e0c1a98f892792080403c9581053e1f1421b837927210fe67dc82752aaa01acab5846b15f61ad4433935f08310f360358275079a219c9af83f88833306436843f995f63ee435a95552ad6306461e43cd80e209d443394230f723c741e684552b2a1b8c5f7918f1c1a113a1e6c06b04ea01c4433834f079a512c98c8ac928461ee478e84870952553413a955500e2119443193d320510f36a118071069e4f245fd946704ea555403593831f120f341fc942108322e6406785c287f302aca378b991d4a334c56443cd989e170a13ac86700d6508c03887b904ea3edc5d383f915924bbc2228353079a29940d296030ac23c748c490ed03b6121c3708d230b4e165c068807309464fca2b0c06b088a508c1fc807104ea3edc5d38353079a29940d2885510ce2bec3d7935f1f724cd460c8f5300e63f141d7856110c90f360358a2f15924bbca1180710f720f3474e444580d601c4a118a2f04ea3edc5d383f915924bbc7f2844514ca16a43de84870b4e03445f28e8c8f7b01ac57d94230f723c747dc8c1929a911163dc8329088916a651787b906460d44532844581b626d4a9485a687f301c413a8fb7174e3e240358afb145e282c4c189cb174a0c8c1a8835314ca3f9416583e9116d09d6433806b284601c43dc840304ea3f942228855109e22842d48ac9193a433c17f8f1d1fee443c253900f21f63a142af858f07f201ca3c0d15f002516a6035840304ea3f94038844517f6487c532942310aa0c8c51787b901b61e04814856d0c9a0c34a9485a88f03218c038844500d609d47f28bfb14ca2154191859f9afa003a222c2751fca100c433806b145e01c42de85c115923e24450820d28ce299213ac40310ce01ac13a85bd0b822f841eac863133109d6201806b00e2508c42a899910c640a4433884f11420e4416f87b906aa2ef478e8bc5090e07f42cf821f9c6a2b22035c07128461ef43c08ae107aa4e0c7db82752aaa42fc50389c70f8e1f243768345043e0c045fd85bf2ad62b1c39a803f0aca041415b806b11e23c4210fc0710f7a1e0457083d527063edc53189c712fe281c10f8aff217e09d4aaa94c5245e0d1466791f3001e218c814832b15490f5613a95550f7a42fc10f8aff1fca02dc1ea85fb15aa218c22243d58f7a087c57f93870f7a1e04570821f15fe508c44b83d516e6418a1eac7bd0f022b8485f8fe504ea55542df8c4d158d09d63de8275043e2bfc83187bd00e2508c3c08ae1174e09d47db90bf043e2bfc6cb956a84eb01c43de878115c2170442a8323174e3edc85f821f15fe1f1c3e4884d069e298ca6282b723e6102480083d5209237842ff8274909b) (ReplayFast.packedGroup 6 0x22f44598c53126e24a405e88391dde184205ec2650d961d4c3c5406580ca000204cc5cd018242bc00080030b9a03040348387059a026405e80651462046451881c3039e2bbc46a8abb067e0b9c0558aa91cd638e407184ed025621cc2f785ff216a2b6456590110b2e11e4618814115fa13a437287b1272a2bdc64a8123259a56820a0c7931285046606083870006070c0e78aef059a235419f82e7015639ac71c85cd00d2299c071811915b217fc439812b8ed21b9208ccabb21c244c456540e39576073c57781cb139e19cc01281c32012038c56c8f2721c221cc5658bf12161038e35e8f6915ee3e7457e40658ce6000c4c88265070e21bc28080250b9a01a4166950302560d045dd82e7120242c4071857b00c902f63878f55018228c4060800302322b643878069070e0b340e7833f15de38e47358739017a2aa457b84fd0bfe00fc43984fb0282124425e41418182000c08c82cd070e073c5778ad900d20cfc71c8e6b017a17fc4398779039600944e781c70e722bdc35e88ad11ee08ec08988a9155200fc387903d17ea244c9488283044d046631e81cf15dd02f64e78025039e402457787390d7a2bda04cc099023203044e7851b000600942e68069070e2644437850104ca02f456c86011e121adc0a04119800600942e680c100d20e1c4c8886f0a02099405e8119132e289422586010283073c85841198e1e311205ec63d10be040204cc55900f6226400181c301820e1c1ae80bd132221bc3b485ef0a62209c16087d90a7a14dc29d810123a60264375805b08ee394c08c85ed1b12029c2dc4119870e219c5d588a6817b03041c382cd146202f446a8aba817b030400182cd0ab222640e181cf15de026432e853d0cc22b644138acb0ada561c32c40998ab2226404c85310dd60b0423d920b23a6016a04cc7a50f62482c8e940658b9e3c9a001c2cd070e0bac0118d1b0b9a01a44c8886f0a02050400186c7013202f445990b111ba233c1f2834310721d4c1b3836d02ca0254032811887cb03041c390151a35038e4c880c1059a20e40718753252102f616690350182038a04cc2cd070e0bac43781411322346c06080690af602641f2877b04b640d41b681650b9e046446d88cd017a0d0c8528afc87cb02642bd81410a02008c45988cf1dd5000e166838705d621bc0a080231a36000c2bd80991dd60e1c43789910a0201a416688cb119e235c459825b206a0db41f285cf0231000e166838705d621bc0a089910a02008c68d80c100d220e40018343015a273c57790f72869000e166899102021d2c1c382eb1a360304001834115dd01968b280bc80070e1c4378141132214040118069059a3eec7b988b3117a237446788fb000608ec2fd8d11070e21bc4c882cd0af602c441c811902ca4a445dd806513d917363f79132889701a41c3899110de1804afa850100d20e1c166844b0b9a20e2225c6c30ef6112a586c6b31585196657b865915fa20e43c986b315dd196656c86591595244e4e7898716191ed641388290e0e1c142ac95810f6a08023cdc0c115b2540c56846b78182261c4e7806925222eec11a810f1f41196686b8af688973da43a9844a8b9b173c7a081ad28a5112e770836c881b561c72c40c1818244ca144c2df2a8503060608001081a0a24225857d1519112e00080c1081a0a2444985c113820cfc1938ebb14a50a2600080c11a7e17040348387059a0b7c0058d5716aa0b9c0e180ab125a27042be8ad1089626fc7328e0107c20a24948457d8b821902225c6bd1ed22ba478c8af28513002c6ab82e7012a04cc0e38b77201222b42ff88f710e61de40db8289060d058e5448cdf14b50196032811881830e1c0b180c10afa112c2e689130cb23894571465995ba337c6558a5c8b9b058c363857d070e219c2e6444b8afa03040b1838710ce2ac422586c70b9b217ca4f444b870e26443b4804f15661cec37281c31a360c8c6768895089515f60608163009e0b7c44b857d0b9a2acc39d8b7d17523cc22e6cb810afb03040b1804f0b9a518c2be8897059a0e1c428873d0cb117360608163009e15f444b8ced070e0b3446a8a288afb0e1c166832306a22d5417389c1038602dc6698a288183058c206886705be0d740608a85009e0e1c166857d152638c42e6457d91263af41918c3f1439058e206886702c61e6c6b241638afa058c1c38cdd0d6e0c8c1a88b55038627046918cd38e761b9c59f801b25cd1ade0b18cdd112e0e1c6768d2328c63af41c38ab919a6260c4e585fb0d6d348e8b28ab299bb2abc1c382cd19b9058e1c382cd02c62abc66ec8d5144915f643396191ac9058e2be840d059a0b7c1ae9031150a2acc55a93cb0e7e337c52b816315622ea45108bf706522dac5aa8ab70ee7070c78c457d870e219c2be897b156a270c56992ab10121ade43987730f0e1e240348387059a37547b986b70d963b8411d8ffd23d915f61c382cd0d6620e46698aaf039e1c5c2be82ea99a7159c5c0c38705be536c6f68d1a881b3ac4206492b91262e02206c40d0fde310c1e88bbb026e2c4c2808769059a40d4034838710ce334c5bb8b5505ce22f40e189370f161d2c0808f3d125615dc2bd804f16d64aaa495cb13081a1fbc16683d1206a310c2808069177604dc6698b77117a24dc3c592910ea6011c495861198860f445dd81371626))))) (q (q (q (ReplayFast.packedGroup 6 0x218c79d85bf137626bc42d89d30c0a17a21f2c1e313863cec2df89bb0e76265c5d289af13560f940f189c31f0a266c00f873513950f960f189c30e762e9479d85bf135e26ec2f881e3138638dc4e58053010e00844e989a71886266a0f1c1e30e4626aa0f1c1e313660f9420886ed006a00dc68b86bb0d66271c4df808d0df21ee43e189cb0e7e2e5414b8d0b1eee1b8c37293eb134a1d9a208c411139e112c20884bd907a273a208c411137e00d401b84bd1781104620881e3136600d401b84d913961cfc5ca9013001e1bec43089c689b300d401b84fc882300d401b84d913a6014c20844d9806a00dc26c85070bde078c4d986ed0bea18144db89af2bfa13b226cc035006e1364283c9bb1126104227ec7c3265913660f189b30dda13644db804f0b7a13b4afe88491c3113b60f189b30b7a00d40198ba517f60c8c1a9899f2c72269a26cc63f132e00d44d587231a42316c4e589c7112a21844d39081134512f638a89aa842b01042fa8e1f10de17542eb826709ea04d485841e3842a078a225c71f1355085610a83e5939e37f44d54215842a1bb401a803706860f94208c9cb0f861be438d89aa87cb24ac027434b932a266a1a1c9bb0c86088e01980370b4d085601a80370e1e085411143419c6e26ea10ac215139e1cfc4e5870f006a00dc8ac42a98b362602111cbc1137d0856376883b0222078e4db856d2141078616a8e3a83972a2c571921d1a0506b6a2a8a4281cf2b5c0298ad8810b1b9c22a8b3e80ff277452f40618f422d04653405f8c461fc202ec8450b2e11ec11c82fc808b1eaca30404180820aa4507404387664c82020c05d00be010c0308041008a01fc50a80851426014c3f98a0a810b0214505805d00be010c0308041008a01fc3f98a14810b06b44f3805d00be010c0308041008a01fc50a808501ce276c4f58723179e540422e87bd13ae42e44f740e7835a279c685805d00be010c0308041008a01fc50a8f930e2e06b44f3889513d651345ec910519fa039c4fd41ad868613644ed807f08224f3c1bc83810792278c1a58141998e113c79b8bb70376080c499946f05320ddc4318149003102261a79188810f225475e4083894a3aaa03fc34100fe283c021804500ba017c0308041039501fe021804500ba017c030804106823e4c03f81c3010607847e4408380860184022805f008201740a0904906823e4c043808901061c3c39e8a0b00d61dac3fc40838646010c022805d00be018402083411f26020c39482151416078c01089da810701fc0e180870106088c0f28083011206b43844341828227ac1548a0f0682282c0358735216d0d061548a0f003e276c1f284fd0552283c1a083e5803e276c191833919da22544f3434180a6284c225801f13b6014c5098c7f13ce0e4420842a9923227aa141cbc7038f54840ee407f80860184022805f008201740a090490506276c1548a0f038e284c03f89ff0552283c14189db0682358c50587390dce0f9422e8bce838f0a0c4ed82a9141e4174505834100860184022805f0082017482f81c6855312f450980531416050415444bd82820a0c4ed804300c2011402f804100ba41240418085097a13644f38ca50a42141c39e88951eee13b2283c141010e0224283452193b614844fd81410b9a1cf42bd89ea8b9b05044ed804300c2011402f804100ba412425e84d913ce14844fd89f30cee27bc65280870112275c2e685070106021464182e08b9b27cc4ed852113f6050426c89e713ae32944f58f8b03ca15ec8cd8d9d13bd15ee0218061008a017c020805d20924f64505452180860184022805f008201740a09049097a3294043808909fa141e505806b0ff513f604180851a7e13b64eb937513dd13661c88339082112f6030805f00ba01140208769209629ca141c283141e05041548a0b00a604a450942a980860184022805f0082017482487ef00d6021c04487fb216e1da43b5870f0dca27fa141c043008a017402f80610082072c65f8c7b2311072e65d8f9282832164509814103960a0c15484bd107a283a25ec35327062154225c9fb28ee039c3218cfd13e50aa61f282a9141d0f9639b89ea86970f5c4ef42a990b2284c0e581290552282a141c9e705060d0e1a289d68507279c42c8a1308220e0443089e28397072c14189da85531cd44f541cb8396276c030805f00ba011402080431f3a3e4c0a081e303ca39020f1c1cf010e020c11181e18e5e27aa0e5c14100c2017c02e80450082010c4d283431f2607840f181bb00b209ec0e58a0b0fae3d9c38541cb90b2284c0a0808701121df439481cb0e0d087e3c9821f05510d0e4d289db02820d0c1a582a914150d2e4ed89a506860504043808920ba283c6148f610ed21c1c3dc87fa86871b840a0821f0507218489989e2843f1f5c42f87670a0e480c7cb414190b2284c0a08cbf141d0506021804500ba017c030804102823e4c387808701121cf4505877d0ffd072e3dc87f8838f3dc47c941ad899627aa0b2c4a50e1a16cc81b85b682831cec38781410e76283c1a589d68283210c507412b849213643b341198caa194455f40e3843e2b5a05ecadb1c6a2b32034c5210cf9019603286010bfe22f2032c86f10d60e543c388bc80070194060809913220e1c43785010006099401285cd00d20b344e78a9507a24a445dd81ad026e) (ReplayFast.packedGroup 6 0xc5405448ef80aa57941398b268fff587c99147f38192547402d476598163aa489f80128bcb11ec28c452b846a08dc14f452384f6006c0ef427d8d761f0c37885231ae50446138827b022211e413e82fd00e6217c0e0805905ee163421a865f0cba004c4d881f90cb6079419194230a562d348b492f914c104469b081111d0914ae13d827104fa016442f847905fa0bdc039858d06464ba40f284350cbe197400981f91d0226c441f8353164110d630a85e509d214ac03d86a70d5210d48ff45e58c2a4b4203ac06b00e90dd60a187f280eb01d457e43739f2a378a1b8c86b20f609863bd87790b9904ee130885d14fe19cc60a8ad9130e1d6c7cf876115521dc426784cd02760b6469085f70ba21fe41b742618ce6305436086c3155204ee56c87ef15ca30cc2a78de5160a0984827898710ba29fc46d824d099a0dc42fb904d106e15d433f87ab02761ffc1b443718b9a1fe435b82db06dd09362ee85d9117a17dc2f4412d91de196208dc4a7094a046c03980c913da076448486e70dd201e43808def25d20dcca88411b894e1294126837116721cec08d80cf0b5e24d42ca835908f61b7c9cc411b894a09341b880a906ea046c2cb814d0bca04b208dc24d094e129423d811b12850dc68f3938a849b129c0ec925712120bf402e9129064601e41fd837126fe250c8858597049a4ba40fe8358849b442c02a824d0eca1b94387883f13d628c24f6c0730b1a24240be81810b692426009890905364ba24a1c05b03b60bf44d4805d04de09f487689430dfa3d9c43249eb952a0d1425384a50792015406483e50b262b942d7819102360764836411b8152052c08d82fd0dbe2ce24f3ca8d041a2b72322cacf041a2a222f0ca1f144e253c2fa856d0c8a38fc2f08d551f61278e5698a9d09263a7451249df8f1619624eece4b1589276e27e8a9a93af28fc2b68a4093a7389c55a49cb961a2b120f0cbf703c22afc51f8a230bf6312a12ec9b11396511a113ce4f001d07ce0f8803f0666089411381f304ba0caa4e7cac51592272e3e18064938f1adc2e649c394422ab480f8a98937f2bb40298af09377036c6dc866b148126de32a85cc93671f0c62849af947e29044b08a3a84371aec10d49ab959a2aacad28a328ddf352c56443e7958a2b4c7608a2a83c319349188dfb144901960f886f303e61be44198835133a25ac54d8a2306660c1c1f486ef07ce034c155403180620782020c04100c9244e0208912934f01048584167806201040b3460380620104301444d806211324d1c041256d126e018804109350a7e0188041053d267e0208031143506ae0188041035518ee01880410c751efe02080310f7d02ce020803101650276020809c933700c40208b1c800b00c40208004932f00c402091088e33010438c477f80821dfa4cac03100823a4a4c0c04100624022155c03100820aaa143c04100620a1a195c03100820caa00ec041006200724bcc03100824322495c031008239f2494c0412185246602095f4920b01040188dba9203010448248f7808200c489348db8062010477048cb806243da462c031008244ea460c041245922f60188f40917301048c248b380624352028c03100820142458c031008239a2456c04120f90e0e0188041070522a6018804120ed229e0188eee908700c47ef47ff8062010481e47f9808200c478447f380823c9a3ecc03111611eae01888a88f1700c445646b780622c7a33bc03100822c2a32cc0310082231232ac0410062230231ec0411165184602088bc808f010402345e9808222e22e7c041164517360208c528b4f01045fa457b8062010461d4521a7aa2a2a283c0c1001d13f6541820d143d13b682890d889b31cfc25fc7b121d912f63918be885bb00c416e444b8ece14247b34411820221aa0a7c31d029e0c621eed20b07ba25e21efc3df0b210f9690590b487bf3dbc23f434b96ba053c79b43439d1e29fa1a0ca8f151a3ce454842a99caa3f1a13bd18f28dd09ae148826a84472b5c2fd8ab883c7110413b92b8806f076c62786e8806b031408d815a80673f8444282c1183d00c601889cf00661cdc4d54033897a00c64d58035006626cc01880370446193432189b713764d8422e84bf0e6a078a111c033044626ca0f1c033136600d40f189c3139634fc1a14035806626cc15489ae806700c401b8033137e26ac397834b07be269c4cb834503c6270c1a089ab006626fc3978035006216f45ef8d0313950f7e4d58033137e00c401b872f07be16f41a543df868226ac01989bf0e5e265c5ec899b067e42f21a0c3df00a60d044e543df93a60d044e58033137e0f9444a89a7006626fc0f189c30252266c01a803107bd0f9639789aa868300cc4df8729068200cc4df8031006e224c44488971396274c4d38729162a266c0f689ab069726bc23584be8067078c4e1873b07ca0d2c1a889ab134e104442580331376224c44484852282272c4e98e711bc61cd438383210f7249ec678876d138d00ce1f2834b06a2269c4cb803100662322208c3e506960d444d3834f1336078c4e189970e7600cc5b98f770b7e26bc76389ba8697267c1f2832306960f941a989a7064600d4019963887cb00d401983e5136e218c4d1841123ca267a208c1e3138610444cd801f07ca26dc79d8b9d10b6274a208c1e313861cec5d283e5136e)) (q (ReplayFast.packedGroup 6 0x3ae08c808f1512222c44a8897153a2b3c56b8adb01d6212c2de8abf0186200c9e493d915aa478c1d880c9089e58dc59d84871239200e08c808f1512222c44b8acf112a2b6c54e8ad702d24f6473640eb8232023c54488971116225454e8adb10aa0d4c0b488610959023e08c8163144a0d14047889315ae03ac56987c30e3a0adc56d896f205a45b43fe8ff320021e0c2e6861111d6200c44e914b07b219542a28a9c900704644498ad70d8e074c95840eb8232023c4498ad7144a1cec2888a9c811f058c56d84030232228439f808f01d6007c5208803166611e489b81a78e7e007c79e89a5043e21940d38b5f03fa11b43b290611a1d069e00f8f3d134a077413c8273034e0fdc85d41a78e7e069c3b28df281d7023c512816301d62b6c520913715a60464567816301d6100c809800f10c22b5435d87cb11421cfc3718a9d007e1c8c5f48abf1186191606888c881d72b4c201811902c6228439f8acf03220d1468e8a5b01d6191455f85bd03e20d144d0830d001e034443085b715aa121c37d4d1d869e4f248c98a9d17b303449ed408f944a0d1456784030232058c4508191155e586456d9153148232d45698d1d03862a7401f872317b20d3c0474bd982c62b6c1a2819108062f6268ec73f02c62b6c201808917b303ac68e4b33944a296c6dc8ed1157d058e08c8889159e20ec07381630c27014c272c85900d5058e8ab8a9c8233058c08c8b3315a613945998ad3144a04643098abf2b4a2a72309c61315ae1cfc0b18a8902322b6c4278a25065e0f5c7bb85bf19fa2abc6ae8ace8c27058c5448b3315a60464512832f07ae184a599ca250232058c544873b16662afc54e8bd915b626ec094851115ad2f6608c8a2502c62a245998abf065e2174898800e96671cec5128163151220ec54e8b330a22039a599c16316e616fc567873b1eee2abc54e8a2515122b6cb0c9153148204a490644e58dda2a241968d9f10ba003a08cca5b02322b6c02984e515a61ceca33885d02d113962728abf1076046456d80e7153a1cd42498b8d1d89139652d811915b62a7441d80e702c62a2451284e5069e33b45d184571a0d1396520811915b6058c544883b01ce1394398d06f001d139608c885d15b5046652d81631512046456b84e5031a2dcc5ee8ad3166a39b40b444e594b604640b184e5069e2f7467680c3159e170468381c32569139652d811915ae058c5448a4102d252bc736411982c62a2439f9467144a29042728acf0afa2e5454e8aaf17ee2afc0829579001e2afc5fb8aaf1482058c544896f162634bc7368c5704c2039408c865481cb315c13080e50ca9139639f8163151219cc5898769052d12b656a8acf15ae01ac39a941482c7139456b873f144a100c0b18d3b15a620ec54e84ad2b4a3ddc55f44e59a762b4c41d8a9d095a289427283531eba2e8c56790d1157d13962728a41144a0cfc69d8ad30e62296c0f8883b153a12b4ad285c11f962afa398c83b001612b2272c83b0fde2b3c5128d3b15a61c740618a9d095a3ddc49d854f19d512b62568d9d15a512b654e8ad90dda28942568b9f17b2342c398910509ca296c1998b331b3e003a599cacf15b2342c56b885d10c22ccc56d4d9f85a60f84a02473186a6012c51286ed17ee2afc249901f250e296a256ca9d15b21c8c2018a25095a2afc24995a514b6058c1a88ad70f8605a491981e50df112b656c84ad001e404c5d4873f02d112b656c8a9d0e4612b45388a5b03e2316c73644ad95b22b3c42e961915b612b466f818d16e912b654e872314b6290419381f1144a1cc425695a5007e041c0e18abf01a2367c31c85b9090e21845c68ad49b3f316c6908ad51e322b5a6cecad91a771cec5cf8b7d144a296c5208d3b1eee2afc6cbcf8b03ca38b269dc73b173e2df467683231b2e290452d82cb144a2abc93c8df71a762cfa6cbca41144a1cec5d38ba9153a1cc4b1b93b89b1b055c7bf4b5f96be1b9210fc739043d362e35186a5052936264f487670dfe446a6b9c057184311ec1988c210b2d358e5a0915480671e844478a050e722d0403080329a971e9c442412d825a3c42059c235046202ca6a3c2370d6d348e52a8a1f153e3ba45414d17a40201ca66ed1ff02e605c418d4cd395f22b7c5159081151d29f6029834f111629f24f0c0db1b82278265dcb8f064644c245bc5bd20b222dc5b9430b81a20c2a655d6271185329651c919d147525364a68a329913004c1fa8ed9165a03140aa824506ed2cb67878233165a12aa641c34f03b64632629c861001d31462da8b5d176e16dc0c09114989f17044498bdc987f033c8c94c3b80e624cc9004bf58a262fc679182c8926f37348bf80ab21e6230a3c7c611126e1e3a5efc66d2c49057e02c815e979f01cc2c94bbb9142519c7314baf80fa01e4ad04bab8cda2d225c0c9e714512d367bb8ba511160d52591ca23150e2ebc54d4b1f86aa2e9258ec8db0bad2c5617a8596961b08dc46d4b0b96a2221460f82c1129529ce6c5871715e9286e50f8727145d25b62528f1e8abb552c7f0896d0ab928562da925d0465284e54d87351591283e5178ac91fa22b5a505ca2b15a6450c53049ff950628e4391801f151d27be4f78a9e93f72a6c3918ac493e72a7c39a8ae293df1c8c56f49ed943229546448a5293d728ec39a8a4a9287213c44987949213) (q (ReplayFast.packedGroup 6 0x51ec70b85ed130a4cec03d807927e612bc1008fa48a430d4ca1082fb22fa1b842cb41ab8e7606aa0a0c2a302824b1a196ccb52025050675789f525de1ca4a0994ad0173050475740b1816202e44e34169820247220a0c863001e05a4a2b85210282219c45090130252212a0b4c16910be504a0b4c52110c6003c1c0863902d2002497886bb0f96000c64681ad258e0d3c9e4948f232624cc39184bd24022e3481687cd12d62b040488649055505a6431800f0282219c4508fdd000206b20a0ceaf13ea05040b49467202505a60b4879b2826515c2908141065a1edc425c9a125e11ede72081e500991e6e3cd945702d21edc0d6812925e236cc391948e8f6f1e6ca2b91510a411e6e0a0946709433414757416982d212842908785a392003a250c4a115c61db41518ae0894348243b68643158e0a8e42f8eae828318e40a08eaf0c860a8c90484a10eda1df456392c70e76218400444a1a412190c38785211b522a6a151ceaf0c721cf40d5c863001105060a0816990c63aba0a0c5210c72003c75780090e7a1cec97790f915b9046654f95c315bd039e2508e04811f05040d5800f011e2b4441d816901ce2b6c1518a89023229040e782cd06723bca08cc0eb159e05a456b82a3151206ac00780f515a604645578c4f1342296a08cc16915ae03ac56780f515a62a7408c81ab011e2b44761834f23550a8e0b48ad7023203ac567808f15a20a8c5578785148244141a980f517ee2b4c54e86b31a291e160d5800f107605a40738adb070e0b340478ad11a5a0cfc51242a39076039c56d81ab001e03ac567808f15a23d740058a4114b60e1c3c241698fde03ac56781690f6e0a8c7ae879a8f6f023c568877d0ed63c820b4c1ab02d11e6e51281ab001e023c5688a892a720d146bc8ad510b21eda151ca25054606ac3f78169001e03ac56791050f362a24a9c8889068a1ede56d83811a550a8e1518abe8f3706ac3f78169001e03ac56785bf220a2f745448a5b1cde0adc6788ea700d6216456d42a3811e2b445578a9d0356003c4b7899f15b6216490c41198356003c0758acf011e2b444b782a302322b6c3cd93831eba4414512870f155e2afc54e87b715ae1df44cf48478f9249f23dbc08f15a203ac56782a30f363d745578a9d220a2afc51280f521322b4a3cdc11915b606ac007808f0f36290208cc2a3011e2b4441d80e707660462151c3790356003c41d8a890546296c3db90e301cd1ede54482a314b60cb40d5800f05a654e41bc80eb159e0efc6958ad701ea5012151c3790356023c3db83bf0546212c79b82791a891ede0d59539151220ec42380e6854706ac2328a8906f203ac567808f077e4dfc1a7884b1282326413c89b91a8a006c5ae84e705461edc4498bdd0b7e0d2a3dbc08f15a22b6c56b87b71b621df43b3806b19e1212e54481ab2a7203ac567879d15ae211e695834514491e761a780f5189e341a3c2c1cf05960c9c17245a9a6aa15642ad85a9002506ae430885d01d62b3c047963d035629043c28a891eba48623c2c1ab1482023c5688ad510ba58f456d80eb159e1e1456980f515ae0a160358e02835721740478ad515b62b44a6a8141811e211c568411990b2290484f8ad481d719cc08c800f2026289441d80eb01ce2b6c08c800f028242045444141811e2b4441d80eb01ce2b6c56b812915a61c5c3598049155e19cc4b78915153a2afc757803f092619d404eccb70139046641d80eb01ce2b6c56b8049155e1e740d58a41025224541ce8abf0232296c1f58140835703ac56b8a9d144a00fc0478ad10e5e20ec0738adb12de073c19f884b22f60894114895d03ca06ac6a6828515a5212e0478ad1153a1cbc41d80e715b6535456a479d907603ac0738adb011e2b44544879d14822184b1e900b108f1cbc54e479d907603ac0738adb15ae04a45698e6d0f0b023c56887cb1db6340452d40eb953a153c0478ad101d62b6c3be8db100922abc339896f0f3a3abc6338ba10f8e1e144548a248f3b153c0478ad10efa36c42de8a25007e21ac2f785910cf3117426140eb811e2b4442c8ad50ed633ec54e40498092216441d80e700a6023c5688ad500d6321454e404995b615dc3399619011e2b4402480eb15ad0126339867915b615dcb0c8a5b011e2b4454e8f5718d22b4c7618ddb10c2012233cc6730aee211c512808f15a21e741a8884b010e2a74569846b29c619e4520484b811e3f323cec6730aee1e744238adb2c322a244de8bb51482003c1a7884b0042108e0c6842290970d3c0478ad115a61c5c8e88e6c908f20ec0738a25011e2b4454e880388d630ba3cec08f15a220ec55f8a9d08d61cbc3ce80e7212e3b123cec08f15a211ac6e88ada895b45fc6558dcc8233166c3398eaf13c503ae6208a9c811f03ac08c808f1512222c44b8acf112a2b5c56d8a9d0a9e1cd44308ad500d63792075c119011e2a2444b8acf01d6191c54e889515ae153c007888b15b625bc39a8ba1132903ae0618119011e2a2444b8acf153a222cb0c889523e9030e08c808f151222540758861001e030c8998a4081d704640478a89112e22544458adb095a2a72061c119011e2a2444b8acf112a222c075873b0186212442389350192289454e8ad7001e335c52d87ff18a2219402c879d08f603bc374917f03b217bc2848d211b1218e479b83f126f1) (ReplayFast.packedGroup 6 0xb221b9c02d146e218489542658cd6023a075c8612b8d00ee4308a80805b099401d802d01d615f4581873b152e0dcc555402d84ca1cec0758a97155600b458183738a2228ca016c03b04ca03d4016873b1f163d8422e946884cb00b4132885f25c5099657c803b005a2b345558aff04ca15f4392804f1f56311a132c02d21be2aac8f08b02807700b45668aab25e600ec57c826510c24e6c391908484cb00b401d8af921be03ac7318a33159a2b9c1329433123a0344ab4834f2792464a01dc37301d64dcc0168a3315562b9c9798863286619f4340956900763a221b9c0eb26e600b457392f30cfa023c075802d1cc62b3413285ef06e62eec1a793c900764d4c8c94373811e0dcc075802d1cc628cc5668aab15ce099454b8a4f1faa2a041e183d51f161d8c0fe8f611606163423c866b034e03443d8812101510f56047802d159a15b496f43c3811e00b456680eb0ada0dcc7318aab04ca213c45083c321b22be21e1d0051f16069c2c981fd018a1ec21b9c0eb005a398c519826515ce2a5c5668abd0b862fec3db40eb805a0f0c57c837307862be401680eb1f560f5439f84f9157a002c7ae825d14d113e61e18aab15f200b40758fab2a750f5644b83c315f200b45be8648878700b45668aab0e760f0c53483d5174e4e0c55e8a4f1246500c51943d5805a2b3457383c314d203ac047914314650f0e39d835116fa337c44b8b0315561cd4573873b10aa3a240168a330b8600fc1ea83c30cf21cec61485971bde03244e243c38e7616242c58c2922fa113c4e240eb955603ac0ba8ae704ca28cc1e18e8910be0f56581873515fe33ec675959487870f0c57c80eb02ea0994519802d159a337c5b78a691b2e293a1e1c0eb02ea00b41b9c2c719be1922163cd9b16050996016873f0e763c6c58141758bc62e9a075c02d159a2aac55e804f0e7603ac44b938310a22df45278a330646500c53440eb81d6293c016852081d700b402786cd07a900b60ba873f005a007c0758cdf18fe37dc2de8b3f038613e2075c175005a007c5198a4f0e7e2e5457380eb07862a5a075c1750e7e2e54519802d003e293c57380eb04ca2af4b0c8f8284cb05d4016873f181616f44a18db50eca129407783fb034e37fc19087b1018a0dca016c1750e7e2e545738a33005a22545b78f77149e2af402796191f060122016ca3302ea1cfc5ca8a9726e609941a282c7005a16f45fd8a4f10c6003ca198c58858f05d439f8b9515ce2aac163864b11860344a0842c782ea1cfc5ca8ae72c32322a132cb95128616f40278bfe82eb2aac58182c702ea1be4573804f04c91be65818aab0e6a05d45738e89146600fc73c84c3090e117478e8c290f72492237bcae704cb58641818d2082eb2c0c5558a3302ea1cec5d48511152d05d61638abd15562be479f8a330b7e1b1c01f817505be440c54b83451fc62c0c54b82b715561c6c4c5894d205a56e43fe826509f647bc2f445a7868a041c0848d03015e061c2d3417594662aac01f82c7157a293c19f80b720760b1c55e85bf1466013c0478567149e02dc7c385b7090e2aac5818af90e363cfc16386f91e2a07c40ba8a690dd229c40e1894c858f0b1c37b9105174e002c527893b0e7629a449188c315f207c44fb46f796062aac39a8ae71d121bdc5198ceb22fe17bc69083030c7206aa3f1c7351f3229ac69046f78fc62c0c55582c70e6a2e941a883530dee21849d247e395563a2458185bd058e1cd439d88b720b211b46da8351090e1bdc430806b18111bde58187350b7a089c2368db5090e39e2163c5bd16062aac54b82c715ce22845b98f3f22ad0b1e3f1873b058e4fdc4308f0c858f1f8c39d82c7077e408c49d43bf8b7a433c1a7910f187e11e492a42c7952e28cc1a28b03056e16f416390cf03b2443c663805919060de4a198408858f1bdc2de84850fc62a5c5818a4f127611ec36f8f2f058e373466e86a90cc241bca4c8a80858f1f8c49d86df0db616f437b88530bc61cec387868924163c4c243884b077e0b1c432484b95f2218478a46f78b7a12143f1873b10920d3c37b8edd0dbe230c9059331062a52f23f1ca970b7a2c0c5d28f771096006c3f18485069e293c46486890cc23734644800f28663ca2464cba5069e16f42428b491e260c5446486f71aee11ec296895d2416016c8fc83e492bb075cadf8271038123261768707142a49ec86281d707c91f8e4258ba50b7a22745a48f1301e201ec0b8855f139a482c74295bf0fc6163c913489d9eee2e9434486610cc612b4009957f03f64ba41aa484b9eee2e942de884b0d1219843318dcd200a01cca2880c509561034596835490972e945a4884b069e568c067484b9e26121c5a480d1174a0c8c54b85bd14d25624425915b28de42d41f29333149e489c7fb484b96062aac57c8f3f0e3637e418447b7949e3134b0c83c390c60f0c0074299853235b23cdc1bb040519264d58a68894303c488c8d80844b293ca17833f04490a8e5838840835b1e8c69a414180b6493c0ab82f8813302e415181411d5e01b439d8099094206b2290c06d0e7612861a98e5e81333abc431800f013202e20a0c1410546387475742a38546504c05c84a106a614840438d0b29e24bc46d982e08a43128415180b910ce18e47578141095f218c1a981ab10aa4f24b0190ed0a4201cc2c5858d1d0a)))) (q (q (ReplayFast.packedGroup 6 0x2de4679409d90b6023c42c800f00a61b1c04e8f5d270644141a983b30e1e2fdc11280fb05a6205c52b8a552652070c6944225a20a4e0c88183530d8e222402980430e86082e67b81a50d3a42cca3040fb8e1e1b1c07d8a9b1f6a345455640fb8c9a3b7c145409d8d8e216c0478859001e014c04e82ff0b82002c6e780fb142e28fc65d8a3481f7014c07d856d10721ad45318cbb145903ee563909f15910276363805310b2027455c8ab7153203ec39386b529b61b4a04ec85900a602745168a2f0cae286c84b409d80a6216404e8aa71476427c55240bd96d62a8a04ec85b011e159c029885908d6421c3638499149101be42d8a1d1506003c4448053011e027442c80bd151a137c9bb820b14a601bc39d892f21ba2a1a105cbdd28ce16fc77a90d9150d05b6a338916802b1da400788db002a1d5411a83830bb6194c32885fd136d0056007888906da0dbc1bc8e81002a331a099c5f908ce152c263850281d7133c26380ea817b21645488053011e2a4c36380bd2bba2a12075c231138d02f6444885915221ad4363805305fe17045438bdd0ada321c529409d801e28e4029828880df2a445498a5326962a3a01dc5fd0b0204cc2eb402d80de2af4075808f0ace00b4a4d8a330076421c527403b955601bc075803b005a05b47ee809d1832082c0e180bd14e2253205ec03b02da00b41a7806f157a03ac0478567293602f2105c03b005a01bc075808f069e2af42b3949b192505b601d834f155601bc55e80eb011e159c016949b15e22be43598715192103ae016806f299601bc027803b1fba2c0c0168abd29362bc442f8dc915fd02f60d288bb137100ee01d8a69146602f42df8acd01b609945198a69066600ec05e85bf159a036c431859e817b00b4578806f157a29a451994e1149e02f4027885f196a4a5a05ec02d15e22aac0378abd011e58646e9409d8dee2c0a01dca69005a01bc55e949b15562bc4519809d152e0cbc01d8af9009e023c2b380bd05ae00fc8178ce11fc6423c02840bd805a01bc55e804f011e159c5788daf15f100ee5348a33013a2a5cac48aab00de2af4016949b15e2262c05e8a4f196a2c0c9958d9101d6023c01d81658ace0cbc169914d04160594329818701ae05b2105c7c70a8a321c8ce86cb0fe905962b386771696125c42140eb805a01bc65a885f265502f65348a33013a562454b80bd10c6525400740bd805a01bc55e8a33016e526c5b1808e813b2aac0168af1013a2c0c393806f157a526c01f94e1149e440c74484c2813b01bc55e802d15e23654a708a4e80df00b455580eb0b7a027405e806f095a04243ca86230a2a121c57c8af114d21acc810410997ea1ef2075c09d14d200b4578806f15f21acc93f8acc813b00b4578806f15f202f404e8ae7189e50bc55580eb159a40bc22e9361011e3eac6d040eb817a0274573802d15e201bc627942f0b822cf457c409d813a2b342de80bd276a2a5c5198aab007e03ac31c8645169103ae51980bd013a2b342de93b5152e19cc1a2937300de386c49b409d805a2bc40378af90d6628cc4c5859b0c862aac86f87150cea00fc04e406f805a2bc4037872f155501be05e8d3f0e7a28cc0168af1021229a48cd8fdd152e4dcc527942f1d622a040b285bd01d62aac36a845d00de16520b2c10914d202f47ee8a4f005a2bc439e919b152e3ac4540816501d700b40754165946602f469f8ae7021229a439e919b26e600b47ee8af1285e293c9798aab0daa117460e80ab1c36165a084c0bd0e7a0c040b28b6f0212293a0b2c0bd1a7e1cf44a185bd1cc504260168af1039e28cc05e873d112a3ddc555803f14662b3406d82cb05be0ccc180810904520b946249338817b02f42de802d02ca0bfc3ca8a97160600b46c885bd14662bc455582ff11422fb45ee942e82cb02f4163820b06a22e940b292810e020c620b2c02d058e02f4105830306a22e942de8b7514662aac17f8b031b222bc42d985b702fe0f0caf580cf044a004c33681ff0bbe0594ad34225807e53040f2822487870fc487883d50b490c0e1a882ff0b7a314407787c5060616cc1e183f121e24a0c1eac7e127650f0e2de80ef060616ccb018351174a2dd49f795eb0026033c74584752646493c02d827313a10c0e9408de31e6d082e01680bd05fe2aac7448b031b2216f4519820b06a60c0c1b9c5b30b6e05fc250420b94d24cc44318a4f059600b4578942f14660ccc1054303890e39da105cb03005a02f455582ff15ce0ba418180ab1f02373205eca33005a2bc456680bd06e6002c7ae8a69149e50bc49180db05960ba4055820b04c90dce581802d1b220b1c5198a97068a0f0c1b981a5069e26e40398aab1bd200fc0f28d0287872b34519802d14d24cac06d866b10be2b6a05ed2f316065644566883b078601d442f82c710762b341e180750f722b9c016808f0cd20f545348351017a439c24380d119aa2f94601933527e601cc27cc4e324ce4fa21eacacd011e28cc8a18ae687872c0c0168af10e5228cc573898b15563a241648b0315e21ca45738c6710be4d7a164c08f0ada1ff47fc82b3055e18ea163c02d248a0b1c5818a33005a4b8c17f8ae71d12281c3f142c7805a2bc45818af90e223cfc1638da705fe45da163caf9005a19cc16385bd05921d0c6ad42c995f219cc1638b03005a2bc4256861d1bbe) (ReplayFast.packedGroup 6 0x159c201860510d6104443785d50bae13d43a5813504ce0c3c6e989631546184435989071072321c165839a866b059c192808f05ae181419b8334867b29546e98a5e866f225439e886b08221da43eb8e41104e53f42828201037e1d9a19ac63f065f18148068d2124990c960b3860510be104216bc1670c0a0c9416b808e864b15dc437804f10c64c6c65a8b9685af1814208874b10de21ac13385670c7e17542eb84f5026a0c3c6e98a83176a0b5c007430f954225dc69089a685af1814163c86108210a2e437835d06c2507c6d792fa850f19f40c8849a83cf217c04741d1912a3eba0b3c1670aee079c5218353050e2b8c0e8808f009e0a2c402885f15c21db41638e5d1e750b1e14381d1011e15dc42f95ce85170744047885f050e51142bb81d1011e013c0b381e714860d4c39d8f3b0b8633f48e541d1850e0744571428782ce079c52183530aee342c010828683cf079c4b88a2683cf0a2c047416782ce290c54581e70517218c28341e78aee26320b3ca8b153e15dc43381e702ce007c39d8ae3114205b451384570109059e0f38577009e023c0e885671dca2b7c5458a9f12e6289c145834f1a1233fc8b0857f10d634bc4378bb50d7e02bc133816685172b7c2bb8a27009e023c77286c7153e25cc52e832f051300fc7f1856719fe45842bf886b10de2ed4057826702ce269c16a8b6a83cf15dc0f38287809e023c77285670aee308a0f3c57715ba2a2c65a8ae303a21df404788630f0907463f781d115162a7c4b98a2713e6079c56f8f8d0369079e2b385fb19de319456e41d183a217ec2b38b310b0107462fd886b0efa2b743b4886f06f2159c0e88c2908ba22eca1041d386a22e7479d41d18aee013c5678a9f0ace17ec6778add15be1c6c51389730b961fbc7c6896115821604598835303e610a452e818d10a906d68168ff30655058e2fd87ef136218fc9be863f0bf6159c3e18d21143e15fc2c0902d22723fcc057899a80df2a940f98af2802b00b4029888900de100c099828b058e005431285c10b22164c6b3850d0a5d005600788890ce6005451d885910b62a94047880102c62a8c35d830f17ba519c613870f11ce19aa0b1c88910b2216c400808f154a19cc6bc8aa10e762dcc4979467184e193419a4015802a28f40b18a450e4e11ac84b8ef082c7005450b8a3d12a6216c0b181b510b224bc2df8a490e1e1cec523803f171a121c24684910b6e03442d341b5942e28fc4b08c65148d0056444885b002a2f741a785bf036a012c67691931a0e03440e1919d200d06d6444885910b62f742df8bf7080606d46eb8ab2836b22245ee85bf10b254bc44494670e1e2f742df834f10b2216c047805300d638d43a181a5137202ac2c1846b09624d443fe40159112216442d808f001e100c00a885110a61c3c2df8bf7259206d4169883903a607444f08fb483a7100c67689b313b906d652c83370c9a33b4a40401590b2014c035800f07a20c8c00a8a6314ae28644ab8735056e35e401f8fe319e21dc43b786110b9e1ff420788eb233a15140c381d303ce19da00ac32310b2216c047805300d6003c1e882d3060e344c60080151832074406981b515d62adc2358164836b3da4af1904f036a35e455941b58806159c4fe883926a206d409e89c683a328b451089fd14510056191800f00a621640358d1318020f44169830710b6023c2018289107206d40e88a2d14423da439a8cf11fe2413c00a41d1801e2164169885b080627840e8873b050e4f7a0e8c05300d624bc28881d0850f0c8c007805310b201ac68980d31802216c04782d31ed20a2441c86c30f56100c387873b050e578c827801507a50a2642d808f00a62fdc144873b125d0b1e145806f0266003c016888900a6292c553885910b62bec04782c715720b5c49785bf10a62f741918a651b3226fc39d857915e90b5e0298a2f10b6023c2b38afb159219346798a65069e519c387942515da11ac35a8c90858f222442d80530c4a17041928bdd24c10a2e099802d001e014c89942658b7e4c4a099c85d005901be016885d00dd03ee2f78c4c80df00b44448053001e01bc42d808f013a03ec09985bf14e2214c6e7832304ca29145148aa112ee297c17f83e1156618c405b828a84cb22242df88530646003c04e80fb14e2373c497885b011e2164029873b04ca0a241e982c714c62dac53042c787c2361c2df9301016e2ca44bd8aa30517160c22f84670612034406985b50c7200ec4c0833c8513159c55b8a5710124d2c55c42658c4a12b2099c02d00de027442d808f10b2014c099856d17ee2b0cb10800b0e761bba099c02d001e01bc04e80fb026609945228a291586485c52f426580a6216410586ef10b6023c112c64d1339082e39d8ba71e6104ce016800f00de027407d885b10b222240298b7d001604cc39d820b158e524c799420b8e761c3c047806b0c9a275411282cd04162a945b5849c8417082c86c8a2a844b3a54523420b859a0cfc5bb864d04160354854420b816e00ec62e8467132d04ce005802d01f6216c0478859148a28a44df8aa112ee2b0c5bc8aeb15660b3405b833f19f203541748fa7272e1b044c0876f026503ee42d808f1112014c7ae9103220a0d4c5fb822515422b0c07d90d90086082c574422586a6440c444805319ee1a740cf8bb128c103ee52f8a291586)) (q (ReplayFast.packedGroup 6 0x70c222808f10c6217c0078e811216051416990750eda4724638414594aa28648ce8a52824f15dc027808f17ee4f4a057c0270aee001407a804f011e159c2fd88d10aee009c00280f5009e023c4498145024e2e7c1a99105015e03d40b3879c824f0514002802701ea15dc0ab85bf024e1e741a781678f362d741a5849e824f001401380f50b7e15dc027808f0bf6159c093416380b23ab20abc0050aee009c07a804f011e224c5ee91af004e001407a8577009e023c2fd856710ce0404430800f22ca4bec8929196815f02bc8d74145804e001407a8577009e023c2fd8079028a1f6c20841458aee009c00280f5009e023c449814506a6365415f815713f220b20abc6a50ab6149a0a2c07900fa009c00280f5112605142df8bdd02ae18e48c08c070b69055e2bb804f011e17ec2b384110bae2184145800e828b01e403e80270aee05140ab834f28be03cc24f4157800a009c2bb80f5009e023c8d78005004e03d42bb804f015f023c2fd85670aee2e442c0857f177a195c364846b0f1202bc05a883914aa0b544bc41458aee009c00280f5009e023c2fd85671126519c093c12710c2003c5da9298824f53c4a93812726b903360ab86b081431984ab94027819a0284013808f0bf61cb420840cd8142023c2fd8567004e0332050c0a1028a00140138577009e218c39e800f02ce217c08094f2828b0514050c027014244cc0078863011e17ec16340a18aee219c0b18565031628fc43180a1001d058e50b8a3b149629143be89531832219c2bb8cef0bf6023c431800f0142267c7104145804e058c20181d303c20d7404785fb0ace1fbc8d7916504ce081c0a28953148a285c3c38cd112010516208874b0aee34441128d33028908964bb89a7041713fc2bf4207800a074c04791af22ca099c3b480270bf610440b18897040e54fc35986bf12ee2a841958a28840f2d6439e87d70b7e1ed20f0c08f0bf6159c0078d65019b033452241d3804e15dc002804f10c62d6400785bf10be04046e789911fd23ea451f41638aee00140e98163011e013c431800f01d20d5489989932875074e01380050b7e074c0f085fb011e218c007913301d1078643385772b0a4e4a0e9c8931fd9031e6b59386804f074c00285bf018e009c037c18d10ad009e00281d30b7e081c04780c70c82089c4308275136217ec2b39315004e21ac6b5940900de28b20e9c0c7040e023c2b3857703a608940f08577018e074c51f8a59158a288c16581f113f6383c3b9953c83c315dc063820703a6082c4d881e08417031c103857703a6082a0f0ca59158a15dc0f089ce8417023c2fd820b189a0c3a105c3251475031e103808f018e1cec1058287147628fc192c961148d0a1e063873b0416081c0478287061f288c50f896114550a1e4b8808e8417031c39f8207011e00142bb886714e22054143914f0dea21841054287818e1cfc39d870f040e023c4a98a3b142e292c5238fe70369031e103808f0bf600140b380c7172a0a1c9fe886126390a1e0028b9502ce44cc0078861050d0b7639a9270850f453c105ca9323662a42063c00502ce081c04785fb0ace031c51d8a3f0c9a339c435845d0ed230a46238a46818f031c04742078aee0014027886310be003c0c6931b040e03044a98a3b149228e451f8a1707a22ed48e48565020a18343bd8ff91255081e0028577009e1cec0c68863001e16fc32d85b3172a021474691331016070c65241d38e763cc20c6c73b1752082c0b3c89716f9058e2e580c7147228fc50b89bb1469031e063914f1439031e2fd914f189a2a1a013c02700461612038c8db05b9001603880c702ce18140028cdf02c6404c163800e82c7059c2bb8071018e00148cd873d009e023c31f856719be0d44302803b1a1215fc435886f0baa2d3c27886c904ce0c3a002c0710fde059c0028163011e18fc3028b9b050d058e0b3860510c601265da800e800b01c40b38577000a3874024400582ce159c063860510de0de40028a39069e55c2002c1670c0a257c03887ef1f0a0012038c1670aee1814038809902c6063402781d30d8e0c9410341d38aee013c0e943259a422a6c2268a3a831b06340b3873b00e20264063886702c628dc43181d3865e023a0c6c57700e2219c0c688a11e8d0636063857700e20d4472f416380e2031c0b388670c0a21ac4378379089e02ac2c08d6f10be4e9a038c0c70aee058c038804f069e219c0c68bfb17ba1d0c450804b1a0e076c36e86df12b60d3c61f893317f6218407385a50cda3cdc2d983491b1101c60638167064a074c047818d00e20cba0e9c1d3018d0c9606381670c7e01240e9c85f03a60404654816683a72e74038416382c6031c0b38605064a0634038841110c2426c007407190ce074c038432590c6217c85541638aee013c047816702c62a9c0b38577009e023c31f86051a42081a16bd1c10ca9031e2bb8167018e0124431800f009e0cb42bb82d702ce031c024885f009e1cec431800f10ce18144378379070e4ff443592bf2b2a0d4c17c845d0101031e16b81670c0a159c06381670c0a21ac31f85670baa13d443782670bae04d416b86c7064a0cd40138447008e24442388d211d9235fc57a8215096e2e3219ac1670ace4b0a192c56705ae059c302857f0e7e18148d042d782ce181416b8325011e0cd419e81670c7e) (q (ReplayFast.packedGroup 6 0x29a400a888b10b22974531806b213e297c39d8b731eee3e2c7b0858908f6319c5a080f683cf020c13a8a651eba29740f38a6900ee216439d82b594c64ca467d41e784ea29940418f5d14ba153c50c83530e6a00fc0f3873b2792132c35741e784ea29940418f5d14ba297c3be828d1c3e079a146ca6527b2298a145cf5d14ba0d4c39a85bd20b22e3c52f8a690efa387c04791d10d89020e13a828b002a001452b85c1025a020c17f80a10e763cec0098355219e3fdc8f1900f21f6457c039412d94aa00540028a5710ce2994146873b14be1df40968de70b0d04b650c8a590e6a00fc52982b726121bb48288cf11ff204143e4812c851b286452c801514a60adc984828d14b61934288919d0cd6248452f900101aa01443be91b8851b00540028a57143200fc529930926c21174498428b84ea0a260f98a6910b201ac532855514b907ce0f98a5c84eb014c7548a69000a295c13a802902520a1e69f822284eb014c534800514ae34fc39e801f140a3c748fd8f1711de1a3479e876900a629a40028a571a7e007c52e9013001e218c48641f383e62992112c00514ad088e8098c52840f295c0028a6900a6299400a8a5d14aa153c1038ed32c5e19ea103ca57000a216c53441f394aa294c0028a5703c308bc50c41d38f42417c39c81db278906d66d18aba832b0d1caf9416d96c222f20b3c1670bfe17ec4b385ce82cf25bc557860d0b9d055e30085ff0f861a4481690710b9a236c47984830d6e177416d8b6b0476134c434851d0fe90516165828c818f131c2fc85d481870d342ad85590b4a221a057d38917a5021621b881d087500f6304803c804f00744338001001e2a0c013808f15163d64430801d15162a3c391895f15224f0c35d81ef0cea21bc1cc8e1f04c20b5c50e4027803a00044fa401d85be00745418815003a2a3c01380850b8244cc007886115222a4c38e8b8d090e4d642db8a1d01a200fc16f810711a6031a013c01d010a15f454681cf004e0d0200ec01d004f0304629401d915e02142be83910ce60b7c0579133001e218c061886104ea0074a57897f06720adc38e802721de1e0c06387fd1b56452c30083db07b218f42f4904911ba2394328851d032a40b445e85dd2452045a00ec085015e15f4899800f05be218c430914501860e445178afb102a0074093c18707b6102a00ec2c50d76260c6e680ab154e26c41738b8d0cea123400e40af810a15f457a80c1001e218413a8af30eda26c46784085800a013c55a8085015e001454281450e7e049c1114145800a2abc542812715722e5499e4127800a0b7c3f78b352796218455b40af800a2acc0278aaf010a17fc3008ab5150a0e444b382df29b6305c19c8a01153218f446788b11ae102160028c43150901fe52480b71459009e15a8818800b15dc013807f06a6001444b808519da013c0479105015e4e0c3879165024e2b245628a9b12d6288c3e181b4824f0de42bb8027000a01fc8828353112e0214676804f17ee023c326916111e22672042c005004e01fc9c19105015e15dc042897715da2b0c5148565024e013c431938510be003c13a8aeb2072297c58b81a5161e02441af86c30d821adc4944127804e00148828ac31542219c047896115d2023c56185652bda2ef405581a526690216002802700fe44140578085011e17ec2bb8bf7235e1df46778aa6810b01fc42f8027000a4e0c3878353020255740e18c7280ff02bc002808500fe16fc093808f10c62f540078c1910be051408080d1015e009c2bb955d0386470c191834f1afa330a0a2c10123922a32093c5fb015e0214093407f810a02bc2bb815715da2a9c235807f04464aa203fc0af02ae0214576807f10c6003c42f8c19020205120abc07f010a055c5468167010a218c007885f02d1055e3be91af011e218c04280af183201fc007885f028b009c1a791c923a22a4209cc0930611049e2088861172d01fe0428577024e023c5fb85fb027201fc33580db1452195c954412790c6003c0938085028a297c87c8a52828b218c0078127010a05145468a1d1506257c543877d0e4e267a0a2c863001e049c04282d323921df45148dc11585049e05780df945e2a4c532926116fe2b22042c0af004e15dc09381570e760f0459d848701be28bc5328085263237ec5644085815e0014013873b0aee0f0459d808503b6219c0a2808f044658d206fc027024e055c39d857710ce02bc1e08b3b010a076c00280df028a05b4047418b93ca479c9378b392afe0dda0a2c5bf0e76217c5ea865b1c21037e09381570e76009c2bb83c1167602140e180df150e2a6c8ce8a2281bf049c01381570e7615dc1e08b3b010a070c98485650316023c431885f001e3a040a282d31072520c5df907512521b0c36080df0d6d062e093815702db1cec2224157815e26c40ab4127804e0d3c09388670aee02bc002816d0e763cec347869b02ce1cec1a7886310be08b4add85ec82db15dc0278167811e251c0134127804e15dc00281270e1e1cec027808f02ae0d3c5ee804b0b7e24cc8c9920128de1a0a0abc577009e023c0578157143a2a0c5298a8f12be3ef40f94157815e15dc027808f261217ec3638157145e2a9c4c18a6505122bd20abc577009e023c2fd80af18c221844ac800e824f00140138577015e213c42894670b7e0c8c093816d010a) (ReplayFast.packedGroup 6 0x140988ab08707217401680f5000a2adc4318a8514e20d44919961903ca35ac55c919b010e1c3c79540f590c621741c3802d000a2ab455b808f07060e6c51e887101ea497c55c82b715321db439a94c28737218c42e802d17ee001447f838707062ab455b8863011e21740168005153228843358863011e00b4300800512ce034406c80e516ae497a072c0e516250e0e0028aad141a0e0ca0680f591262a6455b80f528ce2ad449e908c870f00b400288ff17ee58645068383188628f4094947c870700145428cdf08210d2e5428ab915622a644418a20869300140994347890e4b747898ac88683003c53f433d899e131c4e34337863a32cc8c943358b9e46d2197d0410b9904e604b8138865b0b443c543258a9a38ba18bc1d925d20bdc5b4924a861f0d345cc843701de1f1216bc4a71b490b561a6831885570aac37842c7928a3cf2162d18b056b11ec58a86e8851b16ec887428b86b20be2144c07306b50a1e4148693105509d644c8e471ac508be0538320844b22641128b410c52156c3d386ad085620b2112c899044608945a8881f1c5108962ad889923d2358c41293d084472264057888523a62d42103c3ed07dd07d63c385ce808b016c5e9804483e7218443841ed869a169421b87c502e24fca0f3cbb3179d078632a8928811f023c56c883d0e6e2a720e2c17506ed063629984ea82eb55fc1254111a79201cc8134109862e396a07bc05d0b1a1ba2041c45d208d00a60148a6900a6299400a80f7044500a607b82070106298443381f50052217c0418a6101ee28641038109022217bc2568a5914be357c500895714b641442ff86011fde04144db41098106298407b886703ea2954103802910be296c08484ed14b1042608484ac8223020c53080f714a6219c0fa820700522ed462940f78106298450c8a550e46063452c8493022228d407b8a5d11b24dc4823845d0bd6503a07bc111146a020c10380f714aa063452c8a6914c200740ba88108223020c1038a551432063452c8a6109261c8c01f811114ca1cfc2be8b6f14ba515c5299309032219f45fe81c5208d0446041820714aa063452c8a610fde258446c808f14ba17042f18863219e3fdc088910e831b03dc0c6873f14ca079c43081e114a64c248cb8e811a550786103808303ce02340c681e10e7e299425685ef14aa0d4c7ae803714ba48ac5a941e783c2020c530818d0e7e29943e180f714d250248b692c1220a294a0f0c0f714d2063439f8a650106081c25685ef044e21846b58a62831b020c10384ad0bde16f452a884f174a06341aa83f9174e22540078a5d14ca218c5a9418d840e020c09688c301a212b44b2847b174a0c8c50c835314a606340ed82fd13520de45288e811706102c5328191172a29720c6c207241627b452e412d974a16f4637859505e61b9a07bc05314ca020c53087c30e3a081c52a80f7025a12b44198be914b104b6433801514aa081c0418a6101ee12b452c9457188d03de433801514ba014c53282070bde187c5a94083943229540c68a6501061cec52f80f714ae001400a880314b903de041873b14aa063453280f714a604b450c82ff045e2972041c18d025a020c03d81e703e6089452b85bd03c2297433181ed208a433c7fb855f02e2478c88790fb139a163c74241e1844a295c52a818d14ca03dc0f08a52844b29540c68a65000a005452e854f143203dc52982b70e6a00fc2888cc5233a130c3678a5e83e7063453280f714a604b450c8ba510aa295c2df800514ba29a442e8ee283cf286452a803f01ee4c240968a3506aa2e9442a8a570b7e02dc5fe418d81ee04b4029873d14d200140948b1f14ad03de041812d031a297450c8a55007e03dc445889514d2299400287350a9e295c2de828b0986130422e84870b2a398478740f7825a03dc029873d14d23ddc11240f7825a020c03c807b01ee297c39d8f77173e116452b800514d221643f440f7825a299452a80f70516295c00289fd1dce29a207bc083025a063452e8a55143228d4a718a57124629942a780f71382003c4318d7f14b506365d485bf112e1cf4474412d810601ec0f38015000a295c69f85c114ca04b40ce9103112e2e9c2878a3512460634387817b0302266452f877d039e3fec1bc8fa304d60dda0f3c2750fde07cc53481e7050e1cec144807701ed079e52b9471051a216c76981e72a290a3652e885d14a63b8c50c428783e629a413a82238fde297452a8859056907ce13a8a5d010607cc52f87290efa29540ae895718ce387c3e387c9011e195443188ad14a107ce0028a5704ea1fbc0f98a5d0e7629549ec8a630446580c8f1422384ea297452a93d90446298a13aca5d28ae020c03c8a6500a61cf45348129000a295c809800f10c6296c2fa8275109a3e2c33e8f61040206ec43781850b1216345938379023a056a13aca6500a629a4094800514ae0a1c014408384ea29940418a57000a29a400a885b14ba3b4c5c941e78b86247a041c08304ea299452a81e7146a03dc1628a5f0efa0a3452e82d508ba0b1a16ac7350efa349a163c5c109dd0a3613a808314aa079c07b8923146a0b1452f89c1001e218414642c584ea020c52a81e714ca1cd450c803f0e76063452e854f1e9209d45328a5503ce020c0c68a5d0a9e286439d8735007e3e2c33c8f6081ef28d45328a550e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac43585ef079a0f0c30085ff05be0d741ed83ed1c4628ba1f6c26306ba218416f885d005a020c69f8f5d00d621ac2ff860107b6306467843db95222a341ed8c8c879b217401683cd0106098c7ae8d3f0b82028443090050e762f3cac3889d2ac10f3670680a104c6020c7ae8d3f05fe0f345e58861276617041f6817b214e164a1f6c08304c6170405083770532164438694c127510f6e4af8a931d463fcc480418d8ff6103c2a0818503190f1e31c864d0787020c1318f5d1a7e21840358391150e2b245098cf08723020c1318d3f0b8202845a48f1305fe433c4f2873b221e046c7fb83a51bb1098e42e802d0142020c430802904c6580c1a9808710c6023c1718e1f15c2289c4f9802d23a20e3c45b8adc85c71da4171873b21d9098e42e802d10c204a4035839104c60e6e431808e87232b841cd8ae284c7172c041885d005a04a44308391116e098a1c8c861014202645078e1f0eda104c563438f8132354c56041f383e630da15cc0c505710d262de81a717e216521a3c67b0cfa153ca1c416d96462b22041c34910c2020c0b6802d002a014c5588ab900d62f0a0b6c86701062a144308ab710c605b4b0c8d6b157232d4a06416d814200a40418a8510c2218c047834702da32d432088af147905b60418a8502da218455b806b24e22ae20b6c16d147a04a455c8735153105b60418a8501424544014408390c22adc4b38863011e0284014838315320e3c0298cb50e7a30ac0168a3d05960e4455891f12c32020c3978ab32b3e06a470f886f0ef61de41cc85e9169e05b441c408387060e3c029802d0722218cb0c80a10e7a2ac45108cb518562a644308ab7011e372c559959f167e06ec70f87090ed2121c0418c2887230e0c5ad838f8706218455b8ab9071e225c2df910516e644f21c7ca9915622ae439a8861156e505c0994383814200a455688632c110d1e00a80050b7e0e3c55642d785324a941bb41f383e619aa162c51712050aae435802c83e7170406d85e1142d074628b85090ecd06fe70f8da6834f16f47a5418d8b821aa2050c863014104660ac83c68143028409940f59536455c56440e595c22b7c56086bb291902e605c802d00a601ac9e192db25c22f9c99f40b9805a014c53989bf20062ba2050c08f01ea028405c80e506a20fac9198be503e6079408c81d110c226c40c681bf034e16f40778c6f08f648e41bb87bb037305240a68dcc834f0264a9e92e10ada53642fa9478831b03941a880f5023202e40e880a117ca48cc43089b103ca07cc101807d00f2023c0c685bd17be31ba0c6c0d10cd654f2072c0e50233028405c80f510c204640988263011d04c696b810115ba2b7c38b8a6e823304040478e1f1f9e0462072c861014202e407a80e5136206340708af515e6505c55140e1811e06342fa80e103722bea070c867011e26c40c685f5171a121c0d385bd026203842db41a793622e343349359166a0d1a0c6cae315162b8459a8ade81cb028405c808f01ea1cfc0728fcf15c22a7c56f818d0b7a10fa0c6cadf0d76289c54f8a8b12e62fec40a8a430722315c4f78127245240b415540e5811e17d407a873f017203942de812d17f6230c070c0d101c228e450b941114750396047863f0bea1cfc05080b901ca0d3c9e4919301a2439c87e40e58172023c2fa838301c3310c01340b98142219c04780f501c21cec43082c507863f740728f8b03fa3d8423c81a70ed21e943d880c5024202e448480a90bea042443a81c4817302e457040e581ea1cec4308a05031a0b5c3b2896d1a1e069c0fe87a5236e03b40e240b99516290c1c88a27153e25cc05c8ac10ada21bc082860101c90f0e433808f114201aca338f7717c20f0c2fa8e83073727cc9388a8a858b03d44308351010e2f9482c80d10cd62b045648ac71536284ca0b40e18142023c070839b06a2021c162439b811e02841cd80e107ab387c4368a4307222a2a16bc73d01ea2e941fb83f506220b5c00842c590c254d4131c5f5082103861cd80a1069e3f7460c886100d64f948e893aa814303d441d85c10016098c1628d3f01422a341cd8aed01c20d3c4c78cf110c201d2070ca8d073653ba050c0f50016219c69f85c10e763cec5fd886100d602847c581ff03fa0c447b0847901c2164c2f783c31526310c52543c387861cd46b58aa481c33b6407080c504321b92070ce4501c20dda10cc9a504320dda1e1c3c31ad62a421e1ccf1188647f2050c0f50b821cec5fd84850142456c8a08e711912378c1f2832112ba033a162c0f50016170400e83c30c8226c41628a391fce292c43082b723fa1fda162c0f50b82190400589b1069e218403583d5241641fc0ec9257231a0bdc23d82c522fe1da47eb81e525c233c49e143d580b2320a1e1c0f5001600741318867011e29146278ae9248a0bfc4b0848084c71b1c43080f5011e0f0c96b800b003a04041318c4f148e305c51d8a6f147e275c86c426381ea002c43083c3003a1b1c2e0886704c50f0e2e08d3f07861b1c08084110bde1644436845d06f22c2497a43d39a7e0bfa1e1c6c718310e6e4308100870726bc523426384c61d0c5fd42dd890e38ca07ac86101e904c6211802c81eb2174016886301ea0e0c20181310b7e0b741c3c00511262d645ee801d14790b760028a99156e2ae4aaa82dc826300b4002961923e2) (ReplayFast.packedGroup 6 0x218c5fb89c315690396072806f0142004443081330316292410d8a468317014c016801100de21846ee8d0b16de070c96b81010e1e1b4c986413380220394029802d013200c403780a100522a1c5478a83287a2872072c85d10c62184008806f005a026403580a1005201961f389b100c902e60de826c80630394431808f00222fdc430806f0062370c3638403014200a49b190190c9a3c1400280b9060a168a072c031002201bc43080a12032218401886c700de0284a9380e5092600c438a886100de370c00880a100522e34ade40e5806221840378af301ca35e457a40e5802201bc56280310d8e2184050802901ca170444988530646549c51580db0cd6023c30a839681cb01bc0088ac5014200a456f820d145500c6099886100de00c403589b1031500c6050886100620404201802902be00442be818d10c60284037803102be2184080857d0972004404780e514162b12072c06f0afa028443084b900221c8c4b4953301c906364ed8a9e82bf001400883828063057c018818b90c6028401483d7002201bc49283e681cb100c03780a10022218401493e301ca083427e8a2d1c8628aa0afc00500de218441d8075127a4bf42be8fcf0233387c1cd4031800a0284014806f00222184435886d02860e4c08c8863127a2abc4b38ab7155a4b2c3ac85ff099e3c1401885e8823321b41c9886b02860de42f78b130e1e219c0508029080600440af81190b8202640c5885105f222840968b811585062e008806f014200a419189fb07ae26747118837165228aa08cc70f0232213a0afc06f002221841ae90cb148e292451f89530d76534c3ac8a3b09e6124c2e694970df504660378119200a26c45e791a7025b032426c4119802201bc43080a100522b0c6728a291126279a008c06f10c20284008811900a600b4080812d26ba1c3c4358b9510c6399a096c01100de53c4430811900de014c008802d025a040496b8a6e825b2184008811900a600b4002806f01424b5c014893d156a32b4559411990ba0044037802d000a516c00882ff00220e6c430802d020201bc0df40f1805a5864002834a81070cf42ea401190ba00b400280a1002201bc55a939f153201bc0028ab50e46218474c40118b7a020c80285ef08f2165473080a1191e2174016886301e2429c90a8e8b0cda0044905823f074a076c1bb8d69283503c6041847900de16f47308595191e04b4431885d200a006c430807907f603c45a4904502f60462078c07900f6218c73084d910ba165443080a113ca05c40bf80f1023318cc0af82c504961ba417a837681e3482c287884924a9020e03780a101060464078807b02fe12ac78941198b7a2292041c0830b7a01bc43080a102320344a3791e70b2a164c0c580550c4218bc0ac8627011e00b45ef807d04960ddc1e483ff2c0606347bb841f1749063603780a110c200a4387873f2762387c8fe82cb1aae0c220c5c11928de069c02d8529023251bc0d388630b7a164c2f7859500de02840c5870f0e7e1b7c36d885d005a237c0c6801d01d1063603780a1005a21840358029177242547898487055606343b68d7515e5063657d8b8d15e9062e2de8ba5169a0d545d388de823316f403788a4810716f40378083014a029c7ad40838372218c23987bb02f62d22037c0a10106063403787690232062c39d8c290dca11ec23c89a503e616f41588377040256fc3f391db0b25080608c818d00de1da40c580830e761b944d280a1185211e40f982b106ee21747bb886302420802158c46d07f62ce2100c5bd08e602945a488df0d12164a0f9cb5f1f162ebc100418b80de21840c5411980de218408c818b820204ca08cc06f0ed20634041873b18521b9423d847917b609e40ee9239075a2d7c08c8dcc80df21740168e0d03e61cec0c680a1061a2cecac18083014200a4037885d005a218c0478e1f03160b5c2de8262831707cc39d80a1061a2cec041886100de218c158818d1f163e94a7d807903162eaa16bc30d010607cc050802900de21740168863011e387c0c682d704c63b6409088de861b020c050802900de21740168863011e387c0c68a43064e0b2c1c781e504c60c1c2de83c906190e3e04181f30e760284430806f10c60ac47a68fa529f601e433680f116910c3604181f30e760284014886100de217401688630562023c70f818d053206ec13183770dca3b645f788de85630634158808f00a600b403783d48563023c029802d03e6020c39d806f112a3ddc05080291c3e098e1c78a2683e70e6c1318053005a21ac2e5806f04c6014c016818d0bea290c05080290e7a020c5898a8b112a31fc7bb8eaf03e5098e430806b00de063460c8f6504c6319c671426394962bec7ba8aec80df028404185c1031a01bc4318861010600542e0818d014200a41e982630e1e248c047830d0562285a186c2cb10d617bc18692f508ba41542cc430d811e2de45618d531451098e05080830b82063442a8ba706a90636041886110ba00b4131830d031a0e6a186c76902021cec7fb418d8b960284014826301063d74984885d1a7e218403585c1005a0b7c1ae886b0bde17fc30083cd07220f0c1e3873b1e7640147fb8f2d201e0794373847b0f6621b4129818d12be24020c6c3d7061a036c51782b703190f1e430885d0106098c7ae8d3f014200a41e385cb005a)) (q (ReplayFast.packedGroup 6 0x2b8403581a7005a1db44f987f6834f2b8442d808f1af215b456e8511184d063600e91dd10a1055e0018a42828b00745134107869e01044d88011001e041c54980e5145e2a9c0c8803f19460de49518cc6820f0d3c0838a83008200740a28ba517461d0c26f88a0828b2a1402787eb011d041e0838131143e1f0c8ab41318022461c00741078082019600e8011001e2a3c56f8af5230e28aa020c01d0022003c029802d00821cfc0328a8f15be4bac08380291dd228aa083c005156a16f400e801117f64a72032c053005a0194020873f0022003c5d2801d020e404a032c005003a0044032800e8083014c0168005003a0044007804100cb2a14558804f09762ed2020c053005a00740208a8f15be28ac0089081001d010602980df00ca53c4008800f005a0074020943707a244d43598b89151632e433a8904808300742de94f10022003c01681310e96217c628808f01de4dac5c4808b008217d431f8b87176a53945418d5f0267470445940418022003c3598a6f0f0e022c5c4808f003a2a2c3f28d5f070201042f7860111f645fc2e6845d17be1b5428d81b70caa044c1b541318022003c00e813102024b5c53793691519041e1a7806580ca00a206fc01d00df00446014027802a0044283401d8022003c00a8005003a009c0608a3c804f007400a80050022003c542838107a228841a2806f003a00540028a85004e28841a285bf0022003c1e88129070e541c55a4027803a00540028a85004e0d145104027802a001400e8011001e2a141c083d1004e04a40374027803a0054002802700520d3c556804f066e4d4c0474027803a00540028011004e003a037cd2b1571009e18092c8803b00442e080271a7e224c4298323003a313c0148e8100de02b6008800f00520b4c6f8401d804e005469f801d0022003c51c91c9002a009c69f801d148e224c51d857d0b82214c191884f0ed204042c380ad011e258451f40278b820054008800f01be009c083913302663a344f594a71492217c15b89530b360044007801507020f4404789d70c9a10241918f3b028a291a099c1070022003c01383d101be170409980e502ae00a45fd873b0bc648820abca2f0022447400741338022003c00a838107a2170415b813317f61c3c39d85e3011e19342b68409068a253c515814582ae2ed2099c011001e00541c090e30051041e06f85c1028a041c04785e302662fec0c68ac8828b00447468011001e005401380c113d628fc40a8015294e02b452441078b9600440078015004e0e041e880df028a041c56491c5144505162e58011002a219c984818d028a2b220c6c011001e00a400a8ccf004f0634013808e831b037c2e08011001e178c0998a87226628e45fd8a1d02bf40e401441338b82178c42a936108f61854802892d0022196c42f8434804f2a0c06f85c10022005443385cb02662a1c0139309028b02b443240278b8200544338011090a041c51c80270e7645046f1886505522f12083c5c1002a219c00890cf221e0164797810710c904ce3638011001e19342b69543143a25846798ef517f600a206fc01505fe306406f8133150e257c5418a8d0efa211c50e814502bd062e9a98bb6828b0044007856d1ff238d4335848b0289057e00a8a8d0efa023c9b0845d10be39ec548413381be04cc008800f002a0e041e891c90efa563a06fc2ff0b820054433801115262b2406f8e8d069e2fec3a181a5137201cc66e8de903fe057c0478de71df9057e008800f0b8200543358bb501a217bc5db81e707f904ce09980e5152504ce2e0832310aa1d0c60c82ff0022003c0998a8712be2a34aa19309143a06944dc8073088600543be88470b82057c43585ef0b221fdc22e82170db1057e008800f107601d43e3885f011e19ac2b68145853e0b6435c883882670044007801507020d147058a2881cb0d1451740ad815a16fc008800f05fe0394867910f00b23cbc08391e32b8a00a439d88c305a60c2a083c5bf219e443c0ed8485069e2fec79d937b19360efc01b824303821aa40fc909481cb0044007801522664c6c51c8b83149502b6008800f002a16fc69f8b950afa224c00e870f00de00a442f8bdd011e285c5239513148a4c6c4a98a3b147228041e88bb50cea17fc050d1bd125501be69f8011001e005418083e1095a17bca0f8011001e0b4c433948929c901960298011060212b42f794e500930044883800e80630124008c0a100522184037801100622b140f889fb2a7900c6008806510ba00b404c803100de0284014832701ca25ec5518a2b007e036c0838e9d124202b42478327059626d41f4814503d2277a072c86101ca28b49ca8a1e81cb028401481f11c5a00c2032c86300de0054018801d01ca2e9c38788610266019496b81012a1a2ba2032c06f002204cc8668015006200740728ba710c20284014873f00d60192099c08f00de0054018801d01ca2e9c387801110c2028401481330ada3eca099c06f002a00c400e80e5174e1c3c05080290022218409992d71b6656f2099c08f00de0054018801d01ca2e9c050802905960b7c00888610e7e097441c864d0d762b1a072c15f002900c601880e5143a01bc5478011150e02840148863011e15b48c140e581ca0054002806f10c2028401481331492291c51e9043174d04ce00a800500de028400880291eba) (ReplayFast.packedGroup 6 0x6ec04780dfa4e6331a056c02d003a010466f8aa71362166c551896306a219cc008800f0f8644cc51d8e9f0d2240b41928ff30ffe016423d806d011e48ac42f8597095e2a949768e732aa6079418b8c3a80db190c008800f0ada17d458e4065800628ea020c029143e036c19980110b3d00c646d8160803f000c51e401d803a01bc078802d003a007c0328041013200c416f80df0022003c056812919a64acc03694f113fe27ec2d084932102287a036c01f006203c401680650082007409480ad00224acc070800f19a61f2c0ab806d25da47440f2930d16ba3cdc6f4812d01122614232844f08de486c9bf84e90bd90386387873f29090196078802d000a00c400f801d0022003c4d8816b1142019407085bd17462f7419180291d023cd2070c065003a03c4450801f002200b40028031136205ac056834f01c2519c6a7800880cb007c03240f18022003c078802905a64c2400f8053003a3a0418381f1247d03c6029801f003a004491f80df0062216c047863f02a2007c02989b100d603c426f810701ea15b44b492e50262287a0a8c03100a601ac42d815081e300c4035834f0b96007c96b801d00221bcc37881e5090e2d7479b846502fa19b478980f3036d00c600f8031009e023c06f801d01e2014c0169619000a4a9c54240f1803e00c4027801d10b203c2018c85902ca05b4008800f003e16f45d18bdd06463a0447c885f0062023a0b6c01f003a2284020816590be055e01680df011e007c008800f003a026466985f521fa25a450f9081150502b60088e81261202b2094c011003e0c8c1a780411d0202b2072c011001e00a4169822b128222d41b3401f8252184c00f812900a6039442d815702a3037c047863f003a2f442f88151068e49920b0c24d0be617620abc73b002221642de8f7710ee1f02072c01f0252014c06f8157152628bc0c88aa702c2039401f885b011e18fc93285ef129105860ab812900a62ae406f885b201a023a0abc12910b204a402980df003a216c047863f1832488c0fb854f0ffa4d443b5945c81671d6c0598758803f007c543812900a62b2406f8a9b09ca455a094c01f01be00740168129013206fc0b6412982ae1cec0948011005a00740b28b970bde058442f8b2e82c31cec0b0917e82cb004406f808f0bea2e5a0abc12902ad00c601680df0bea00c20abc02d000a0074008800f1142213c7bb8cfd2ab1051642d802c803f06fc00f814510be037c008800f10b64d7c035802d1832488c9f8401f828a004406f801d001e007c42f873b10b600b44509467266e348c9ec92b2828b004406f801d001e023c0a28157037e216401693370ec6348a0abc145011e004406f801d001e0d3c7ee8859005a22842fa8ced26d62ed4b058a92828b166c06f8157028a0d3c7ee81a5137201ac055816500d6037c0c58a8d15da455c550418b983201ac06f8643003a062c9d78191031a039460d8aa6831b1dac911418b81be2a445498e91150505160ab80df0c86166c7df81bf0052023c2b680df0c86166c6799487143a05145174157811e15b406f8643003e01ac0ab802919e6059650e8a2f22ae287a0abc01f0e76062c00884651c6a121caab41458fde1dac14240df831a037c1a7801d00223b2c0a2801d14862a2c0ab8ae300221cc20a2c011001e06341a7802905a60074545815715c605141a281cb034e2a7c4f98c6502c9072e90e8c7c834f16f40c6834f0052069c016801d0022055c5718a8b153e27cc42c8ae100d635e46788add0ed210a43e041a78022003c00e8a8b02ae2b8c15b8145068a3a9a0abc1a700820044007801d00a600b40ab81bf80a604a6094802c834f014c00e802d0022003c0c68ac104220d3c0ab418d803a0044007818d037e2b040d38ae300a600b4809809902523d0c66941a7834e00746e28a8b0022003c15b8add037e2b041e88145068a3ac4108840914860de42278cc7038608840f28b5d1bd2053ca3741a7803a06fc5608011001e2a2c1e88145068a25cc36381a715be072c5718f8d056e1c748b687fd0812103c09e91bf09f60e040c3878f0d764fe430141cb803a069c56f81bf15820634029802d01323d0a0d3c01d0022003c0e581a715c5072e39d801d151605142888a9e837f00745458145037e2a7c0e590590e762ac4002802d00a6144457141cb803a05140df8a9f007e2a2c1a28011001e01044f78ae320de467452181c3085202240e541bf8022003c00e8a8b07a205141a2897315ba06fc56f87171abe01045718f8d056e350c8b687fd081e04f43bf851f030e19520dfc01d0022003c54583d1028a0d140df8a4306f6102415b8ae300a61cf40168ba5000a2ac20b2cadd0022003c1e88d7915c22a7c4b98ab11622217c0b241bf803a00845718add037e2ac458880051b923b5401641bf803a00845718add15162e8c45088591c2506e639d8f2d1bd23e2a0dbc9b91876464a0c6c01d031a2b7c419814515160d144b98011001e06dc57182b70e3a0f447c686f10de645b43fe8409081e07bc28f84fb0e32061c33b41b7803a063456f8a9f13de0104560856d0926023c5c68ffe831b0074008800f031a069e0109012831b00745458ae3028a0d14008800f031a1c3c39d8add034e21640168381170505960b2808e834f2b8c570806b29e9063600e8a8b15c60adc0a28855031a))) (q (q (ReplayFast.packedGroup 6 0x19f48e081850caa1734129805b08f645fc37481d105ea09ac4a2829b13a1021e01080410dda01243a180ad005a0014005801f01c2023c00e8f5d00ee2b8c2fa89830d8e005401f87230022003c70f920f205a15240c991c1010e07bc1f187cd0de6269c41a9034810f196432a88bd04c2085203bc0050042010437680490e86002c00f80e1011e02b400e8f5d005a31e4214401f8042010437680490e8602b400e800b000a3d7403b802d002a00fc391801e80ef010401086ed00921d0c056802d00ee236400e800b000a3d742cd809909261c8c04340ad800a002c00e888b013b0ecc04dc845187901de376801d001600147ae80211f1a166c020872301324212024c0410e461bb4010801d001600147ae835300ee2e9401680990092026c7c690848137010402488d900820124249801d001600147ae8077005a0d4c5d280990e460084043d08501c6217c0354049803a002c0028f5d00ee00b41a98ba50132010400a803f0e46008400fcac912d62b043e1854f1742483c7f988a8802b008400e800b000a3d741a98041145e289c00f801511b2405c42a401f8dda216c00f8048802b008402086ed0e8628bc00e800b000a3d74513894f0f861c8c01688d91446021c05e808f002a387a043c021000a002c070931680df34842fa808e80a700448fb800e8093008400e800b000a3d741a9804110b2222c03b81a317461c3c1538ac91582153ca134027803a002c0028f5d14f90086013802100a60014020801d001624547ae8a27240a288a013c027009200860138005003a002c1a98021122a00440078a2b20722b12029c833000a0104013801d00162454029927f1445014e41b8011001e424c013c02700a600b400e800b1a16001442f82e0804f00740058d9516de1c3c0028f5d00a600b448a83530042342c020808f00de20cc2b6896b158a2b0c5608c37004e405a037c01d000a002c48a83530042023c7ae8053005a0264685806f14562b7c5628cf3005206dc0a781bb01bd01be00e8005001624541a98021011e2dbc3878f5d00a600b404c80411a160044007801f12d62b0c56089cb190e41340148839036e280465c82d905b6053c2e681e50d6e12345e0401f811e258402040158f0640b40784005802a00740058353003e001401680531116013e59281a2803f010400a801d00160d4c4b38ab11442007c0298d0b16de008401689d315661c3c0278ab51dca009e33a8cb91402357c008800f20f6173c8e08676803f00549eb8ab90016007400f802d00ee068c38782a709ca1ff200fc01518ea2ae400a8ab10082217c9ec8ab6802b00740058011001e005488280051442007c014944905a6026c1998308803f0054002800b003a28849c1870f220a225c1a98011001e007c0108ced15722acc58b877d0a36211c013885f23a22ada013c967155a023c335886d01b20e2c1c486550cee059c45c401f80160054002801d220601040278ab504ca023a005c01100de00540058005003d002e0138011001e002c69f901280170044746801d00160c8c923806e801702b4005406592962212005c0651832021c00e80110182002c42d8859013a4e3c0478ce3005203d484f8ac7228628b207ac029010e023c008800f147e2e2c524400b81820044007802d1382300c0438a3f003a0044007800b005240e450b40c180ca29140088998810f019400e80270b7a31fc17f806e80cb0074032801107f2003a032c01d004e1cec5be8f771f1607940148ced06460044026800e804f00440078027009e0194043857d2025021e032801d112a021c060884e810f009c0278011001e0304043861520250306013804f015b004400785c12025021e013804f10b6164c2c880cb1312217c8458c8e80cb019442f802680cb009c42d802d0022003c03280c126910196013804f0b7a01943a195b718dd0196013801d009e00445d28351044d009e013867300dd009e013806f010e0194008801f801e007c00a40878b7e007444b8011001e3ddc00584ad18de373c3118bf508f250749444027811e01040438027147e275c3268dc6810f023c020843f15bd0196002801500dd0106008800f00ca010454c8005002a404a032c01d00822a64002802d10b6023c0298aa7002a2a7c03b8065093a03fa032c01d00822a64002802d00ee1c3c1d98353002a2a7c0298aa710b6023c7ed85f110021f0c2bf957b0baa151c12a8c6b09e23c1c5b58b428083010454d85bd12c600740328a9f010e24541a9891f154e2e94016870f015a2a8c92287c3017a40b419280e1011e03c62fa8011001e41c483d85e9170e22f42eb83610d7a236a070c5bd003a0d4c72840bd8c7218fc0d5808e815b010454d801d010e0d4c5d2870f122a01942de891f005a2a9c54f88b701c22a82043c011001e28ec000806580822a6c00e8011001e0054882806480830074008800f00822a7c00a8f5d00c9010600e804106a219cc008800f010e216c792808f14fa15b451d82cd017a28ec00e8053154e222c676909f1541021e056802d003a01041a88087154e19cc2cd8011001e44cc51d808915423064070c77d1c3e47442b4808e811300741a88e9f010e1cec0dc87ff011243b40ff847b12ea409c285811105ea3c7c25181ec815b166c016801d00820d4418086730022003c056924505c2404c0db885f029e) (ReplayFast.packedGroup 6 0x23a14fc61f011d0a6e26d808e8517199c04742898cbe023a142c65d011d09b632d808e84d7186c04742658c32023a131c617011d097630a808e84ab1994047424d90b6023a121c01b094a1aba09dc85b0275089e00d8b5e844317d45da403b8ace00ea10dc4050a55085e3278cda842b015c20c421180ae2762106cf2f0ac5080622a8c30818f13dc2a940b18ace031a011c02301610096012898083ef22448f541f3a12a4e8a0f7c34d27e507b63cf95f683a3115495d417382e646420e5c5ed011d06fe6c785b8837720ac41382bf015906e6001806c800b001480e41b7800a0a220dac005051506ae00281b4834f0014967413b800a04ea0d2c005068503e600280f8834700144894199800a416a0c6c0051865062e002917882db0014743416b800a38220b3c0052bbd059600295b482bf00149fa4157800a51d20a8c00529ad0516002859c82630014a59412d800a106a094c0052469018e00280628223001460a4107800a0d6207fc00506b503d60028ae481e300144c340e5800a2a52071c005114503860028afc81bf00141ab40cb800a299a060c005160102f6002889a815b001444f4099800a2c12046c0051551022600285c6810f00145654077800a1712038c0050b9101be0028aba80db0014526406b800a28c2029c0050e8d013e0028af680830014577402d800a1d22014c0050e89009e42f808e80431e1c70f401f80e657045e7401d83323ada00ac00514ce321c53f4011800a20fc590400f813e133c2638070801700144c38a7f15fa0454087833c801300146798aca800b003c014801d000a009c42c802d00de023c005801f1eba098c008800f005200840138859001200b4037808f008217d48a18ef88023008400e8005004e21640058f5d005a01bc047801f00822b046a48ac8801f0074002802710b200b400a806f011e002c00f80211eba022400780111592582c56140118016001400a801f009e1ee40d2801d06a6009c7ae8089137201cc0378669011e008471a866b090e034427c93f2801f013c002800b002a007c0d2801d06a63d7404489b900e6110c037808f004225cc5718a2715822b743e387c9001e19ac35c829e801f0054002800b0022007c0d2801d1eba2b04037808f0ada289c027802115c61f243e3808912e60d4c4dc80730886003c41c866b05b20a7a027c0050016005400f81a5003a0d4c0138f5d008202244dc80730886008460c8859005a01bc047804f12e62b8c5138ac115ba15b4335877d1ff2035406c88470cee0a7c421910c809f009c00a80050016007c0108041003a3d740448c1910b200b4037804f00a6153c3be8ac3145225dc1644053809e01bc047801d000a009c42c802d0bea002c00a801f034a0d4c7ae8089137201cc22180210012260c5648aed0ada1e243c3805310721ae4036404f80de023c01388591c3e00b2013c027011a00a40438011003e010403b802100d601bc047800f1832013c9af8c6715922bec5c58aec809f002c0028021003a3d741a9804e811b021c03b802100de023c00e888b005a4d7c70f408780de0044056886480ef002c0028011002a007c00e8f5d001e289c56080770112057a03bc01d001600147ae8ae1003e2b0456e8077004e00a203bc06f011e00445c5800e804f01bc008802710c901be00580050022005400f8021003a3d741a9800f10b600b40378ae3144e2b0442f8ae113e640e4014808923a201da037c85f0042007c0378ac9145e002c0028015003a3d740048353010e1cec04493c90d5e3b3c01440878042007442d800b15f600b41a98c1923a22bb2037c01d10b600b400280410016005400f80211eba01bc42f960300d60b8c0448c1918cd01be03780410a9e002c00a8021003a0d4c42f806b00ee1cec9e486af090e1cd46044077803a216c016800b000a3d7400a84d725ed01be42f885b005a1df40208727004201ac6334015802a01bc04740158082007400580051eba005456f802115ea153c03b8ae90e4e021c016885900d643045794087802a01dc574802115ea007400580051eba582c56f4077802a007c562801d001600147ae8adf0082008457a80ad005a17d4889406f802a008457a801d001600147ae8adf0082216c01693d920e5007e010801d001600141a98ba5003e01bc070874280df0054010801f15ea007400580051eba2b7c2de891f005a00240378040803f007400580050b7a0d4c48f8ba5004200440079059060600a41a4837307c2032437e84a50e0201cc07281c103aa016c162801f10ca0744024d0250ecd007e002800b0b7a00741a9905900220084181834901920dcc2528073174a1c04007802907c203940e081d500b60b14915926280130084002801d00160d4c008800f0c72007c02485bd174a3c4c5a4891f0c7e02f40478009094a1c04181885f1b0200a43d783e1019645fc91580e50ac1007e002863900922d240688011001e002c00e8f5d002a2b7c00f8021060600a451383331af9012600e800b000a3d7404c81451d5d007e00e800b000a3d741a99059015a026401640158042007400580051eba010437680490e8602b40168015013202f42148ae2802b008402086ed00921d0c002808700d602343e987d50f7202b4016800b003e0384047801d1eba01dc57185f5130600441a985bd126a032400a85490326)) (q (ReplayFast.packedGroup 6 0x3c404b8267010502fe04d82b50471025e0728047194501a6072857701ea0384078809710d217d4305806b032202fc0238068817f039407a81910676102c1e880b587360d0204bc06b01c203942bb80f501e2064415682df008e21bc1ca8069811a1dec3bc85e9119a00fc05f4047868a039201bc00b01c200dc035809705d6049c07280f5032203c402383d107b20d0442e80b501321dec47b867c808f0b7c2bb80e5068a03d40c880f106d60d0442e80b501321db43bd886f072a17a402388cd124e02fc01f806886d703d40c880f123ae0daa093c06b006e039400580f501e21404093834107a20dae1a2819123b243ac231840b06fe020a093c50100d600dc072834501ea0384078885d01321dec434860b024e17321a9cf3d140a1ce41c7412781ca0644205812707b2195432383530d010bae0369013068221741c142ad80da043e62180e4816b1de41694097806e01bc04b806d202603d4072915306d5025e037883501c2025c19280c101321dc43b7810e812f002c020806f01ea20dc3b480970e721b8c22e80b52586026205ac83701ea0e242bf40978fde01bc035803701ca0d1407a8191106e002c07880970816099c8eb840f055a02d41758082816b181447b8d3c812f013c00582df00de00dc07280f500d6038407883d10682217404c83d707a220dc3bc86052586160405a809704c2246445f890f000e06cca918470871f076c2ae43898be20932087c85d021e0d021c3c2cd06a10dce3b8876f0b990dae1a082d390ba0262041c04712721e4201bc037034a0e6c0708403006e032c0d282cb10ba026407a85f50ef20b4c078808310de04d4460430f8e1e1ce41b542d186560232041c37301e901964b0808c806f038403280990ef620dc07a80f1061e17bc01b806d059a0b3c168834101060e6a01bc30f00ca0264192800b008203843b4834d070e00dc74f90ed02821c3c39c82ab009e0bfc8b39232870f17bc04c8837106a3424037430f80ca0264192800b008203d41c1806d061e0de41d7924f07620e14863806e870b11ec58a8d0c8707038404c877b106e03d407882cd059e0b441a0839b0bea020e31f80831c7a0262187c06501320c94005804101c20d348cc82f703b20c3c49f8383070a51bc1c38bad05fd0e1e3ff8477231e40140a280ef0b5e2f221c2c34d17ca0bfa1c1c769069a03c41cd834105b60b641c187ff069251bc03981ef066e155c3ee8739104d0d2623b918f053640140a28a0508b616bc8c9430f801601041a682f703b246640328099064a03840788769061e0bfc1a082db05b20d241c1c12f273a098422186b686930d3417b919901ea1ffc1a4806f0c0a55ea1a4c1d900e643b414d882119810c3e8cc834d07d62f945d6946f0ffe11dc8c786e3028a208c1874065906e002c02080f501c21da442e8341059a01b41d98111049a0194442888f018201d409d87550691019602181db03b2304c1a683b310f221146c6814100ca463c289946f0dc60cdc18e873924a50dce41b923680171b1c0b2800b06a10dae6d9804e86cb0fd40ff80ff06310d8e44783a286c30d6c3ef913e86b70a2c12a801286b3073c58d808c869f3ac407242518ace0932005c0e10eea1ddc36381650016094435a834b969609321a3c33f00d5094612880e085d7181c66842518d6a043e41b80f501e2044412685f10685002e363832702ca03843b4806f0016223c42e834105d6221460f82c1021e0694166806d069a0192087c6c7064e002c0378165111e1da407082eb110a307c16085ef10ba0d0412681110eee1dd435a80f501e2043c0368065069a032c1f08251069620e43aa834e84a30f841a3410f8d8e0c9c0b2800b111e1da407082eb110a17bc037885d0682093408887770eea03c41ac810f01e221741a083850bd20b7c4478885183e0b0412680e10d6a09441268237117a20e2128c0e104a2133459b425181e217341a080e10d8e1fe41b7811502261954140825103520cf459b4359911e1da44428c1f058221741a0824d0eee1dd435a80f1039e0b94191843907920d5a175c85d06820de444083b300da0b3403786b5011a073c39786d5170a0baa1abc8390ae60da4586836680171b1c0b2800b04990d5603680cb076a473a1a9c5430119002e363816500160d4642e8340801703941e880f501c21ddc3ba80f100160d1e31f87cf0fa21d3c3a6810f0bee173c33b81130bba20dc1b7400b81ca0f4407a863f01c21ddc3ba86b501e2002c3b0834b046e17dc0b0836506c60d1c046400b81ca0f4407a863f01c21ddc35a80f10eaa0d3c826800b0ba20dbc16d82d90679002e07a863f01ca0f441a7835d0bae002c41c434f906e174c1b7434b8ec2175411b85730061043e3e787d10e9a1764089810f136d0d261b285dc868f1dd43bb85e90b9e1ad41b383690eaa08d411b811311b622f433b84610912114a005c34105b2002a1a1c343099e17521a1c83904ae0b6446d42698e6609a2193c0e101821dac020432581c21db4060430d8a6a0b22185c06f010e03d42f88ce6860b2dac027413f83fa04fa10bc187042d0426189810885db198417643038b9619c217fc5cb10c90b8e2e5863485c3172c3dd40198b96006216bc5cb09d50b262e584e6811f519404741238246023a158c4e1011d0aae30e808e85531884047411f823e) (q (ReplayFast.packedGroup 6 0x25e0e98107045a01ac5b393eb01ca39bc065834107960694612830901b6021c17f826d0395009606580010ed20a2c01280e503760b2c04b8a050e723cf40188b6d03b239bc03983e5036a021c8c5806b01b60d040d28cb0812f0b2c0dd8025051602340658001009e025c0d2835b03b60764905806b2b4a021c2dd9005179d0d6e09483a5074e343204bc025012e013a165c0e10ed20004065828b004a06ec1aa809901ca01b41da80cb05961da41eb8ef303863cf4594804e86ab329c42e824d037a428c64c815520be2c9c821804e83770094072828b0196000419280990c4a06ec802859108f60d5411c8bcf03b204a21aac025064a0264194c0c101ca01b442e906f068106ee2dd808700d64a141a84025851600043b48025064a026431288911ac622141d983b7184100961458001004a06ec02b8059221d06ee0128769051606ec065806b0b2a02ac3f9806d05960ca437481c305d100963b4828b03762d9c04680cb000203842dd808700d60d5465380990ef20db41c18ca7013220dc2b6856f0ae209742cb80ab004a1fcc0364025865238e401282e886ab16ec043835b0ada093404c8355070720cc2dd8087140a49fc027435b80d616ec043835b140a0db680f804e86c30a5c04c41bb851600043b4847b00c202640dd8355019601ac2dd8087011a0d8479e95a5009d0d8603585bb010e16242c6847b01961b7c1b082c100b6067c0ad86df0196036c1c18b190cd6047a1b0c8990a6220c4352843d0882081c1919131068106ee14580010ed20d841b681ba871322641608825241634340cf86b08707013c065950b01c10db623c88990e723cf458c819d06da189c90590ed0582037c220436d9632067403c88990d561ac47d18ca11026496464b870a86c30004145847b06b7018404c8355a472493c14bc1b906810a2e000876902ca06641938625194e217412681a5006e358c2ad8f05010e16eca8c8591085e14e484a8bf90fbe0e3201bc24d194e032c01b81bd8b7602060438ec100d500de312888d0b2602ac01b8047842a08e201bc37906a9002e7828086800f00e419040018016010407a8769000e01bc023800100da06f401b95cb03b2117479e8325018201d404c808d22ae0394040911e80d31ce47a286e2806f001c03781bd006e0c940608099022201a407a40378016001c0378047000201b401b81bd0ed2010439c86e308ba0db41ad87390dc6302c6df82ff06c20a5c1b881d1184a064c145808f03950dc6357952d01de07ba14bc739015a0a5a1b6c0410ed21ce4371845d037a317c126435b99ce021a0dec0f50c0a17c41268098806f001c03780f5037a00dc30282d2806f002c02080470ed20d6c39c86e308ba001c2bf806e800300041a0803706b70c941694037801600dc0038001068201bc0de835a86c3090c1b08c2c86b701bc07a836d0a02181c1ad436d80de0dae625806a86b71fbc07887690bde181404c808306c62824072433188ee0cc2175c0e1056b06ac0274097819605440f88096808f011c1a080e1009e001c037803716d606f62b3839a8377013c06582eb01c1025e06580e51cde0c1a023c0e1006e001c0378047009e368c1264047800a001c037803701ea038404c808d009e03c4391860506e22dac81688a6800f00dc005804101c21da4023800701320c9404b83410376013c00282b5011a1c3c0de9013010e36cc065834d05fe3a7c1a4c7ff08f60aacae58597069230fa19dc0cb05d736cc391808c856b013c80990ed1d3e0c8c156834d01950ab61f08b28837b51b402741bb9e7a0d040dd81d9202506ee39c8031140a0d040dd8087202643b4039924f1d3e4664191806b2262032a0ddc73900621b8c0de87651a6e06ea0dec73918163d7c01886af2026064c15c90ec83771ce43b280cf00f202a42c682ff06b616d204bc00701320c94023800b00821da404b8a050e723cf491c8031031a302c1038f5f037a0ab40dd8764837b3cf439c95bf037a563402d811d06ed0ab63578193037701e407680b906ed064e75481bb24dd063650287390062063439c86e31e7a064c9d490f50d5d064e03e87dd192e1c1a0c6d2391e7a1ce41f58baf044e02e41bb80ed02423aa4ad0805b277614b44774097800e00dc0708005012e0e6a0b0c08702771aec093c4bd0119025e027809901ea03c431f8b6b0d7a15d40468723205a1adc130819300d500c623c86e2800f217402380e10016010407a8341024e013c01980c100ea093431f80070ede1dc409d87550061001e00580410ed203840238097024e013c019807501821dc43b782ad08ba0d04126818d01ea023407884cf0d8215cc003863f0a9e1dc45d084530912058482681130caa0dca156c041006603d4126863f0682018c02085970066030407a95cb028a01cc221896d098a00c607880310275049e093824c84b725f404341278682002c01b80f501c201ac31f87cb0d76219c0788b6b0ae615d40c9808d1aaa049c041826704b61d842e9836c824f03c409d8d4706e502fe4b08086812f002c03580f5053e18fc60f82530bde219c078808d1a4235540c9808280d334840464047808e01aa018c2370061011e03480990016010407a8769024e01b442e8845017e0d04071804701ca0f440c8840b06fe475c04b412780d2026407280f510ba3f541a040978fde) (ReplayFast.packedGroup 6 0xfc420a906882e70a0c0128127000222643b48173104e20a42ac82bf084a082e006801282e71da400080250aee049c11f83792b6605cc150820b00d63a841a04173812e009400087690026005c0b9428384060de42bb8097000200943b4873900d6005c1a081730b4a3a8411fc89900da0d340618d0705aa08b43cd4173868201ac1bc88990ab2474c3568173084e10ac18d93551df614dc0e58ea100da0ecc17f4203812e000444c876902ca2d0413a855b033a05cc215822510623aa401441278aee025c00080fb0ab204c43b4800101f601ec1018087015e013c0028126815f00042ac88990ed21f7405788270e720592101c0e103321aec0df804e831f056439c8f3d035a063a07dc0870406159407d4203800201bc10183b3249e0ec41d781650c460e12101c06f047e0d04000806d040618940da420380da01bc11f83410ed2000401280970406358c0da4227844e3afa101c5a51132156c95786ad044a080c0ce8ea8847f000491c8623002d080e2d28899080608945a08bcd0fda156c13a822d084e0c6207dc577010e025c01280010ed203ec03683b30186493c0b281311132098c289864d16ce06ec5f98827057e1fb207dc08704060d0403580fb002d080e1bc82cd11aa01aa04bc001004a1da404b820302c908be2d2843c84072264101909507e20afc1178d630ab620c4a218028840701ac42e8341049a010444c82030b4a0c0c0ce817f178e0c6c0368323059a073c1728d3106f2329c037420380d621741a088990ab214f40579461110a01b41bc81cf2a3d025e00080250ed2025c10180a5913242541f882bf045e358c442855b014a08b42d68319084e1fc2117c68b110210f2101c899049a021c2b68639037647a411f86e30dca169418193a9033a56cc64a8282812f000404c82030e72013c117802511321da404b82d10459025e012809904061ce4027822f012e000413683f100d60b5403682a50bde0aec7c1806e857709b415d82fe812f025c1adc08d01c21aec169c4bd010d08be0468001212a021c117801312c20a12117c9610511080e01287690002226411f8099040608bc00982bf10620b460618687054b01b400b824180060d0211fc5590a7a209a117c04f0512198c053420391322c64206819d02fe2e646ff81c70dc906ee39c8202837322644428099068206ec0dc85a483770d0444c8885013206ec00981b98ab2474c3ff81b8837722640ce843b069a06e200bc017073502962ad889906360c842128427045a06ec35640178ed20d8c01281650002005c91c855b06c602540368099113201ac052820b045a425435385bb12e201ba116c2bf054220b2105d2390ab60fac44c92330642109c3f885ad0d59029691c855b010e15b432680a52886080e105804e814b0254036806b067e48e42ad889904061ab40c2819d084e10ac05280f317c9080e91c83eb113206ec2128be511ea05fc0dfc739163106ee2ad8bf3105a533c39c87ec823b013c053c065010d005e00080250ed20d8c0b2809500da0fac44c806b01c2005c21e819f033a029c1708377048209140dd40a787d6226421c8323087a06740cf8185014a029c9aa855b00b608fc1bb82a50032079418a869510521ce4027808d0d7640ac0df8086814f01f4726829d06420ddc00c80a6814b0fac44c85a900261f74101832117b2023200bc001004a1da41b18165012a02641f580e101e20b0415f80a5025e246400b81dd04961b9479e8377104a080c8e98321212a261200bc0a5033e0afc04a83eb01e206a445e822d002604741bb815b0172005c37286e90b1a0e22116c55923a618e49129095009e021c105cc470119029604a806d057e0b041f5889900b6156c05281bb06ee0b840bd91cc837701ac05c8d0d0dd201bc22e9306814b07741258f3d0dd20ddc1018477045d02561f58899069a0e745d68b69087610e417c81db03b2067415f824b06ee0e6c00c80a4804b0254012839a82bb156414286ac826b1b041164025812a0b4c07080cb004a01bc2b3877b14f601ac03780f105a104062c0806e812f0c9400088990202038407887690f72001439c8b191052209c0ae82c10ab6231402d812f04c10256070820b01321de43bd81a50682009403780cb01e20f8406d820b013205940dd81a50682009406580e1012e0d6c41c86c10d861d4c39c83e100de03c43b4836f06ce04d443486e304c2117435b80950b090d6e04b80e1060b069418240978416059404b80010376009403787690aca021c136835b06db0694065804f05160d021adc8990e722d9c58c819d1bea090c23e42cb823e072a145d09300d5082e1a080cb07c209340d2802500de0384078820b01b6099c780420b804a01bc12685670a02082a0ddc34101960c9404c802500de093407080c1034a03c40dd422d8d86008a0ddc3e10ede1dc406dc5671f5a20e4361875311b60dba04bc09700da0d0406d81b58006026206dc24d004a01bc2b38341012e01b46ea834101ca025c036837b01960f2c0d280e10ea60d9a04bc1a5004a01bc04b816503320d2a04bc0cb068203941e581a5004a01bc000867301c203c4737809701821dc43b782b7060e07a47d69483135a04f420787190b9a238435b80d329d1025e1a0809702ae039204bc76900021ce40728e6f06820094065806b012e090c04380db1a25))))) (q (q (q (ReplayFast.packedGroup 6 0x28e00080970ab2005c3b48165015e013c05182850cc2029a057c07d0fba1ce441588ef0585028e0b2809700fa01ec012800101c21da402780a304ba482c0538e7f03e6121cadf870f1719028e00080e1002e025c02780a30d36023435d80990ef603c403780af0ace20e486d8087024e0cac0354127836638ac37d40af802e17bc05740a38bde01ec2ac80a3031602341cd80f101321dec03785ef0fde126c06dc5670d7620e4195857f0366316c25986fa8147097405385bb02a5025e2f78017004a00043b480970d121a1434380a304ba1894311920b02ca0b5c04680db029a021c0938302829b1ce48918f3c824f038402780052b66423441340db8132039407090950cc60af407d882d1062013c002829d05421c3c35d86f11886121c0368f1f0b6e4ba406740a38002025c34386850d1218e42f78017004a0384078876900de036c13690950cc6159c3a0812717a618a412982bd105a3aa414e82a1009e1aec18c80a3043a0102051c18301fe028c0a641278ed21d0400b80990316536414e91a281b70384000801701ca025c31c812700de021c2b285ef01e206ec5e980db04a601040cc821d8eea08720ddc0e100de005c072809f0131049e2f782650375045e86d808c812f025c093822301b60264043806f0bde005c07280e1013e045a0ddc099022f2ed405a409f8aca03c43268bb510de0e5413088d70bae17543a88839013e045c8b9806a81b701bc043801701ca000407080f104ca2f4c315885d04a60d0432683d1037601b416680b101b506ee03780870aca076c0dd8b268447025c0378127010e15942f7800101c203c40b28041033209943ba87770c9a087642e83430681049e04b8001024e05940dcc06f04ca159c2f781b582ce15fa093c097004a00043b48127036a06e439c8b67185a30920dcc01301de2f4c44687ed037220b434c8484837309cc9ee86e8836b009400080e100f203ec02786bb0c522f4c13285ef10ba0d040378567030b01bc6ea858100da02ac0a6c2390bcd049e012809700de005c00080e10132049c0b9814d01f6013c002806b0ef603c40468723205a0caa0c1d2e901fd05360008769004a005c04b812702e602642f780e500f203bc0c1814d05c6144c0c5815f06421e6c374414d8bde05320c1c02501de025c0008017013217bc0728185029b066c0a6818302be2ed41a041858e72049c0b981ad05c5049e2f7805900aa0b8c057c39b0315025e2f78017004a00043b4825d0c4a189c9058165012e16ec73f8485015e03ee39c8764815f12ac5fc94c70b2a076c6474097810e023404c80e512c2310c027806d03b63cf204acb6727524eea00bc02500021da404b809500de005c3128165015e03ec31386230ffe16ec2da8e7f090a08cc0df8c0e81f702bc000809500de005c90582c1004a18940b2825d0ed2021c2b6864d037603ec08540af8002025403780172416023412e809711321da42ac80af0412013c29d8e7f017d005e04a806f012e00040128769002e049c0c283f10b4a105c2108559194e4d540b285370bca06e20c2c001024e06740cf8899012a01bc04b808d030a4dbc112824d1d523324027818f8b7602fa0c2c001024e067444c809500de025c3b48165037e06142dd85b30d4e40142ac84aa830b06140008127033a226400b8341004a063c00982bf087206d41a6806c831f06143b4800102ca049c0ce81bf012a01bc00b8341004a01f40da806d069a4c848cc879b03b2345c18f418581c21da40008165024e06740df804f0d76025403780971132023421581850d4e20c49aa85bb0e1e1ee45f48086830b1da40008165024e06740df809500de025c2ac86a501f6401425585b2824f025403780970002226400b80250ed21ab435582750ab216ec0b280fb11321ab42ac85a50ab610f415f81b8812b025c0008899004a1da40938095110a02640c286ad0186156403685a508760c8c035801717c60d020c2c1270ed2000444c8095110a0594012819f033a005c1a081bf030a0fc42d28421083a41a42ac93550a6e06d403682f719821ffa0c2c577047e226444281b4812b049c2bb80970002226401285ef012a09945e986290c56159c16081850d4201ac111818f08720d3403680b70201063e0ce8ea900d615dc1f8841d1f0601b460980430ffe52843cd849f06390616000809517a60b041328567004a17bc0938899197a05661b5806c8217226441885310d4208ba04ac5ef024e15dc04b8001113200943b48165012a02bc39c8b190b4a067421d834d00d601b40858c4d010d042e0ce8739113203bc6168dff184a071c375409582ca049c00080250ed202340ac806b02160b040b9818500da025417f418592e20262085c08d00d600fc2bb8899031e02dc19f81b506820fac21e81850215063e036834d197a0bdc0ec91990d3a028a0acc0e1009e1aec0438159031e1ee425e418f913208244b0817384c609ac02d41599132156c2ac86a10b4a10f4160805b12c209aa093c001004a1da409381730c5a02640ac839f075e0a5a0acc1590c5a17bc02d818f04c5080e4b8806c831f159c0c783eb05fd063e0358577189608fa0b9c0010c5a05943b4818e824f00940938577012e000444c876904060a0c0b9876507e6067407786ad173237fc616855b038e08720b9c28300022264012876902e6) (ReplayFast.packedGroup 6 0x467407240db97a6036c37481c303b601b442e806b16f60d0206dc2650ace17bc68f401b803651841988d6281430cfc8b54097890e129c060808d23c2013a041c00701820c9c1928099004a00043b4808301b6025c029870f090e12943808321063216c42d780cf049a159c09e80ff0142572a09ec06b0aee22441a6850f00da109c05b88850bde040204bc08d090e1b8c22e8735012d047e9f7820a81b7020c0038001004a0c9404c83270ed2023406d80e5023e01ac0128007009e030404180e101e200fc1a28735171a1244246801112aa169a08fc769000200940038327064a026404180e10182036c072808d0e6a01ac01f806b068a1bb415b830101e2047c7f180ef06e6004c47682811e21036e448824d10ba159c035834101b6047c077801303fe4fbc16a832300da02dc166858305d211740e186e8823f16e419081ff2129036e126856700a61b9437181c301b607bc5bd806c81b71174077801301b60d342c180b700d9036e7858319187e0a4c23b8b410871020e0038001004a01d407080c10ede0c9c1e485a52ac6039404180db009e023406091e1092203c415b806b068a103c09e81870c05036e38690f119aa40fc61a40838ed216940608487011a1cd40728083014311740468097a08e01aa04ac24d01562d8a041c08d01821ba40e1800fa33a01aa003c025000203843b480170106001c04a804701321dec04b800f016a028403740b58b7642d424290050b6647fc25585590d51028600387690002009400b8083012a011c07080990ef601ac3bc804f01ca036c08f80f1016a0e041e883450141047e0708025002e03940418007009e02543b48001008e026403580db02a61bec08f80b482a71244046411f971a0e041e883450426102206dc0990ef601ac2fd80f101b60232007c0470132013c072830101c203c431c909504da001408b806f0356159c2fd914f0316095c2ea83f5001e53640d98291053a4c9c3878286822f09b433090950cc616ec85a8591200a2fe4a2881f905fe093c0ec8c88813f013c68c808c812f001c070804f000a0582023c0e1009e2234442824d022e011c037809f111a0934070888510ba045c023806f06820de4072806b023e025c356855b04724b540364097911a1a9493680792b66025a08fc48524da1aaa023c88d009e029c2dd8047200a1e3208bc24d009e045c04680bf011f19840474117911a093442e8341110a01bc0d582cd00da08e41dd855b02c6023438790db18b6021c0f290950e8235047f5409f822e021a04ac007000205943b48083111a221400b888d008203940148163075a08e41a08eb100d9023e44688850b7616445fc804793e205542dd888d0b6e011c1194035a29e01ba003c017000e05940f980350e7201643b48001004a088c041808f00f62d9c1008455090a12a2047c7690002009400b8083000e059439c81f3044600d402a8b6d03ae039404c815300f202e403d8b671b7e023c0368ccb0386038404f8b550681023e03d80310072023c69c80a9039606dc17f815f0635023e144817b081a086417f403583e61da40008025002e001c0b28739044601e405c8153010602545b3808f140a016c0bc819b192a00d2047c7690002009400b800702ca1ce40f9822300f6039404c815300f202e404a8b671b7e020c0708179192a027c17f82890396047ca15808e813f01bc1cd83f70bf60ddc04f817b02ee16e4043417980f636fc381817907ee06ec1bb417985fe0a240e5811f1df605e4190422783a22d9a01ac0310069089603d80ef0cc616e410086aa812b1ce4111807900f60b0c414882b0d46121404a42239d5244fc00985591aa220aa0f9c0072b1605920ddc1770641054e00381650ed2054c79e41839d521d5c9dd4153800e05940128083002e00043b4873916ce060c60580fb01de198c24285b902a608020c1cb6704f21ce4057807b1b7e060c23b845500b61c240a5868d23160bfc14481ca830709e45b380af01461ce403d90f508fa00e40a9d37f1cae057c177831a815f1ce475493bb227e4ea4251906481471ce450280311e7a09e45ed805b07ca43d45d78f950586004c75485591055001e0128083002e00043b4888d110a028c057806f10ba09340a9818304720ee42ad8215140a06ec0f982f10b2e11d49d4821d000e058a10ec0131d5240fa003c07924960b0c41686ff03824f0400341f385f6337435691c7060506ee1dc82ef1a8a053c0ef418380021da4057806f049a009400b8083111a2214051885d02a6021c2b6834103061ce4113905e830701b41668181833220e20a9c5bb090a004c75480fb03fe4a3c1ef40af81061da4000888d110a005c05783ab04f20ee41a0905f00da0d3c02040af8aee1da40418001111a005c4428379015e156c1d68239068201b41668ccb1a5a010439c905f16ce1a346c940af8ed2020c000888d004a02bc41688311d521bfc93b86ad03022722057c7690002005c4468083110a028c012954b0586203403c874103fe02bc657929b207d02be93686ac814701f42ac87dd012f45244164083802e00043b485ef012e1564051862504ca01bc2b38083015e06d2041c0010146013c132801701ca17bc5e9862500de02342b3825310ce1fbc07881530e4601ac1a2803f1fc6020c27d84ff0985054e0468cef00dd049e2b380b10685)) (q (ReplayFast.packedGroup 6 0x18940bc888d014627c42dd8485003a47fc3d080fb011e1aaa00ec85d006e0074072806d00823ac41a0401d806e189405185bb0b2205e40a8848513e222341ef91ff08aa1ac42ac821d0039028e0bc885902a2189401b81850f42329c0518eb9008d061601b885d10b206040368087068206641668f050499060601b8eb882f300dc194803704d23ada0bbca471492049451a4151806e05dc0a8817900da01ac0658b4701c905e601b806d01ca0dec1a84177806e3ad20b1c081019505867608086806f00dc09ec13d10810566286820c806f216401b862501ea03940358191053e17bc31f867d01e900de07280370165038e02080c11af20382059c0750182000404dd36d011900de035803700020384072813d111a2174126834107a2026c1bc823907720eec43f855b042a0e142dd808d0332021c3358e35091e122c10d84090eb60a9c6c1409b911a329c04d87a901232d443d380c907ba148c17e405d98323de201bc0f501ca04f4035805d006e030400080e501c601d404d8e03008100de07a80e500d604f401b805d86f20ea46518340806f00dc020808d01ea03940358191027a01740558c1a80bb0234000859705fa11740e1872f0db100de04680f501ca01ac0c88037027a21741a0803f2352164c04483d1049a1e8404680f500d6064400080e101e201742cb91a70dbe11e487682b9012204bc07d804f000a1aec205872320661d6412f8c5b03d60cf201bc85901c2056402080e5006e35e40604037819602cc12681bd219e2d4401b41118e5e0232059c0f501c2032c07283d702b2066400080f1027a01ac0c8885d049a04440d2834107d2102c1be837f01662314197415990b203840ac80cb01ca04f41eb816100d6058c0bb80871b8221740d24177819616ec42e81a51ac1058e035863902c6388c0434163908a27c42dd9095019240140318bb121da01cc0f281fb0e1e00420b0c0e5027a03d442e80e30682026c1bc8ca300d5056606580e5027a1e841aa885d034a31f40f8804f061e0d4c03490ed020e21ec934413d832a04f20a9cf6b1079053614d8072827b03941a2806a826b31b4072412783fa053a075c74b000203c43ac80eb0eb503de5a5806e81e7049c11894d281b706d403740bb800220ba050c0a10c4a06e2050c0bb10ba0d04050804f17a61ea482f87390386076c139827900da042c16680e51996315205dc0a1009e2f4c3d48625111a02ec82f873916ce075c0a681d10d5d02ee42e82650c4a02ea066c82f011902ee0378567034a1d2c0c040a18d760994312806f0ace20e45e987a910ba0234312806f17a61d2c0008341059a01b41dc8ddb0082025e0ed86e912ca0bf2049c04f0e96000435d808d012617bc13286250c522f4c03785671bb6010442e81850681024e446936f0126025c5a887a7076e067c1c3806d10ba069465e80c3069a0afc8e98e9f212a009204bd46106c601b4166834081270234035888d0f961aec3a5809310ba1e841a08d6328c222142ad806d06f21c8c19f8be9055a021c06580a5085e16ec750806e812b117473d4093811a010438a87cb0e96000435d8be90da2021c22e8eff02cd020e35d800a80770e741bb82e10735009602d82f900ee033200dd4e70f61003e2a28406800f0e7c1d0910e80031da40708001004a001c1938325018202643b8876f001e01bc31280c110ba0d0401d8083003601ec04985912146401423d8d6301ca1194837806d00e603cc6ff4093811a189404a806d20de03946b98d628037020c04686250182024c04a806d20de03946b1805700b211ec00d86e8812b01ac312946101ee115c07240938106189406085912146401423d93a91ac60394837806d00e607f466a80630fd1020e31280c105da16ec4f884850026164480281ff08f6358c072806320de01b2031c073219e4ba411e910e8077023442e8341049a038431280c101e2013c38d818f0b22428c802847b1ac603945c680a7090e1234a2881a911b6114403680530f81003e00380e10182020c043800f009e25f4046400f800e0c9404c824d0002001c1928099001e18a402c805701061da4012832700c6021c046856501c203043b787711ff200ec374845d012500ee0e180870c9a01d42b280c101e21cd400d80e5056e19ac3fe803b0bd2467471a88cd096a12c41148583067231da00dc5a50036011434681dd21a60c843f4807901e5003e0038083010e1da40008327064a02640468565012a1ba40e1800f1ac617bc5e981db02b1003e00780c0812b001c0418087004a0c9c192809900c602342b280c101c211749d495570dbe3fe4049c85d01260d02031c769004a001c193832500020264041808701c2025c42e808d0ed202843748063038603040ed809481430d04046851b0182117436f80938aca1dbc3b880f1049a38d424580db0bd21fe446680a100da010c2c1866b01ca02ac04982fd01761e2c1bc919d035e0b641ab40db8bfa15fa050c2cd107204d42c14097811a1b940e1885d00c603049c0809597a65184007c00f01c9020e0708001004a001c19383250132020c04b866100fa1da406d80a108ba094404a806d210e01aa04ac5b9011a01ac2bb845d0182518442e80e508ae470c18a813d012a0bf209ec239249611dc0e080ce8143023406087690dd2070c2dc80d100d600fc050806d28c2) (q (ReplayFast.packedGroup 6 0x238c0cb405d803a010c1d9803300161e84a30809717a5010e00e80330016093442e88590086189402e80611ac6061406080c7176203c403680e1068202340358087025e15b47fc833f059a3c1436086c31d9a19ac38980d5043604d202ec0330016010c3128d728087010c0c2806d00ba0614037806b016e17bc126856702010176021818500da01940058033003a037c02e8bb1033e0074019889110fe078a032c24d030a21741a082cd10b20bac00e80330016061402e8bb1033e22443d6887f2572084403b8065087a494c88b83210b5e1c32032c3f106264a0484a85b880bb01bc035801d0066224442e8341059a22141bc88d4808700cc00e800b10b2010c07080930142417c39c936f00d243d40ee404380ba037c021800b0f420074019889110ba18b45e981f70582067435084390e821002021c01d00662244005885d00ba373c49187a1049a21644428d6306f2010c034817700ca2adc03f82e680cb01942b38b6b14562a8c39b8c4480d300cc00e800b0f42358c2ad8891110a1ce4a218831212a10ac13a405d801600cc00e87a1264a01743168bd3058235ec085405d801600cc00e87a1264a093442c8891110a358c2ad8043014a09d42158cf48087156c03b81310fe2067421594cf0605002e019805d10b209340a980e1033201a4060808f10ba010c06581a52696013c058800a80870074312946101e6010c1a6827b0105023e0a98859049a066442e806f0ace005402e815300d2007442c8c19033200040208d59008501a6019805d10b2054c0708001008201a4066806e810742cc6a2814e80d300741d98625194e4dbc048406594ae049455a405d80ca216402e806d00820664019862510ba0d040e78859000201ac19f82cd05d22e1436b406590b20174020819900de0d64036405da64a01747b88a2880bb01745228f6b188901769928f70806721640418069003a00cc04e888f030a0732019c24d014603840cc8041000203d402e808300d200cc065885d034a0d04032832300d60444047883881d7034c028408f87c203e4078808d011e03aa07cc7cf099a1d62075c5730aea1b4c73d81c908d21eac46d836f061208d40c8406990b20934051806f0ace03d42f8885d0682038401980cb01e218fc03480c101f2321c08a81130d821b0c2ea857b099a0a3c0d14069814600cc42e81a505d603ac00e80830766223c3d08069110903e62f8921081d721640518199014601bc01981b2814700cc023406980d230945b34083838e21740514033803a0704019824d18260d340558065010601bc64080f481070704019801d069a010c1d9888f02a61e840ed8885028232fc0d64065803a0ecc4478e9f161500ce0e0801d03a209340e380eb010e020c0198065009d020e0e081d1049a071c07587a101062d9c22e830a8107071c12680eb00da21741a082cd10b20384041804e81d700740e081d110ba071c1a0806d10b2038400b824d01f200cc027800500d60cfc35d80eb0aea3752075c6bb02061d6c11b80ea81f3071c0e081d1049a01b442e8341059a216407080f90569071e42e90ac81f3007444780fb20be0fcc0778dff03ba071c02a8e9701f1074642e81d120263dec53b41d190b201b402081990382007442c81cf002e044436941c1830a030407a88590002070407041cd81c2000407a80c1038333ec04641bd9fb201aa049c01d012603820ddc2070879017602e8040818f16ec063405d8182017404641b5a31e30fa0d7c479024506ae044896d09aa066e2d2811e818f007444886250b22084423d80c683070074a3080450766224488f91a70dba1abc25385ab0abe1ab209ac6b7067a0dcc3df4045803a22441d98043069a076c14a819f008903ce2dd89f10c4a0074a30804301920b14b0040c79762358a059c2ed0b762852058c5bb0c4a0074a3082c50b2211fc2529518813b027400e40479d362102011c7d723f5007642c813d0166008c00e8047049a01bc07a863f018e013c00280b106a1031e037856701ea17c43d08d1f16cd011e02381ba811f1ad43bb808e808f04d4126804701661fbc011801d1efa2b745598aeb0be220f42b3857f0baa19ec22384cd096e031a047c1cd0da5011e126863f0046023c41e402390b206bc07080b30142000400e806f036a008c027808d1bb601043d080468163159c07086bb000203c407988390bfa0b6416d80ea804706bc42e834101660384050801d036a223412681bd05be06ac011834f00821e8482f8b670306221413c822503360ef2011c1af01ca0dec166801d00de159c1e880b3010e193466c80410f422d9c22e80f70d861b042c18367016208c401141bd835e02cc03681d30377010400e806f01c2000406641af835e3ae20dbca790e3e29b20d7c0b302a632fc3d081ae836b2164151801d00de02cc07081b510ba4c241268567036e0c120dcc6bb002906de44687a1014222141bc885d0682417c0e981c31a3601b20dac2a30332007403781b390ba06941a541afa7024f120d5cdeb1a9506a613685b2820b01bc0438565020902ce42c80b28323035c33b418f8512004a0c3c0c104d220f406040b3830a02cc0724105820a01aa0c2c26910790606167832c82f328ec5eb8a4682a312542648452806f1f64463401d90ba060401b801d0147404c1a0408f95ba1cac54f401d82a2) (ReplayFast.packedGroup 6 0x18e00185bb219e443c02c87ff075e076c44c87b10582531c13f82052732018c3f99095164e163c6028a75247500c6001834d1d3e1ffc3d8805908f6572c61f8031016e13740738d890b4a0b52059c003069a3a7c9e487ff187e464c1559005053616bc78f40ab80060d3474f87b10691023e039939881070b6c35b40798a02269a036c639026100d644c80030b76433c24280350b4a0fc43308c0526f2332431181d5264500d600180c3069a16ec86782d5110e01641628cc9045a4252008c2df0005001e2ff86010b9a236c003400380f2040401a8002800f23cc11d4003811e01e400380830006030403680f1012e023439a906b1c7a218419280e1001e530c08b82af0caa021c389806a800f01e4041808f018e004406b8003012e001c0378861064a46ba003c00300f203040468735012e16ec1768861000e081c19280e101560c0406f800300f2030404b8d6b298617bc15390b5086e10e434b80b281570bb410385bb000e01e404b80cb090a004c0ff83211b6e16ec85a900502260914a3740a18e6a35aca5282b3015638c2008c00300f203040368097002201bc0668341011e46cc081408f80f2042a008c0790006030402787c30022021c047813b01c1023e03c808e802301e4001804f0182020c38e8861014207c400840a1800601e4060809701ae028c041886101c2032c0298dbd07d616ec00380030b22044c23d89a50dca09c4050408380f2020a05cc04d068102ae827837480f33b5c776403da3920d02001c003006b4c941a3806c80670e2c8ae400d8f961aec7d68c63046e1e2a001c003001a00cc08840038222003400180c7022a00d2019c841006500d6420809700de005c8d74033812e01b401a80e4801b00cc0068079022100ce01980c700061ce4055803d07ee03fc09f831b1ec611e401c403d8066031c001803d001a02ac1b2873910c2281475480130e0e4eec2ac81fd094623bc7b1817500b602bc09080c50ed202a4084837706f23ae443680968157031c0018111022a02da019c0c7007a0444001800d006601e40ce807b1132281439c8f8b022a02dc0fe8eb3031a3d8c40393a90e0900ce01e8899018e000c502800d0e7201a40199239031a1ec4313819f115604b4009881f2b0e474a03cc84102c500ce0638003007a044439c8069016d00360638003022200f40198079015602e407f800d01d2210406580f7012d00361fb800c81ef03940358a1100dd02e6063803d0006044403c884100da04941a040ab818e1ce46058ea9002654b4ac68c9d2b02031c39c80ab0f4611f47b140ab818e1ce4113882a80f31ce450285bb22b602ac03c86630b6a05f40b891e7022a03dc05c81d724160f9402d80b702aa044a07bc7391e7a043c40d40ab8e7216ec8ad8c0b1d52004c59c958d022a02dc05587b10f4a03141f240ab8e7255fcac0870729fa3cf441581dd04f21a7c0894033818e000c088803d00662104037806b0406025a019c8990e72302c50280331d52004c07d8b390e0e0afca7e80df015500ce2dd88990e72067433186ab0b6a482c087817d2a41000e001884100da00cc072886101ee025a019c11110820474420806d012e0444019806f12e201aa019c0c7007a044400188991082013c03680f1012e16ec003886101c2000400280330bde189c90581190f620b0412986bb10e6534c3ac83990456131c267827f0bd206040e186df181a0ba2019c5bb000e017c44c8c050b22004c103847b057e00cc4a8811280bf198c0ce88990b76017c3558b651d6504b6220843d07d6037a001c00301050496037809717c601aa08cd20b0582189c3d88031106214c434384ab1cfd043e3138b2680cb16ec2c8847b200a42d405a866100162fe4164810e800705e40018064821f1e4c3ed8767048e5142049c739043e1e4c50182c680cb024c5eb806480d31e4c034403d908203d408880970bea01b4063803d021e03d404b8115002e387a08bc2612372173208ac21f134a3e7207cc00110d500f6420809700da404c1a0803d01f2039201ec84120260d0402780f500da03c404b808d0e4621840708017000a1aec9938637007a525c3ad403d9c7e00f431b85cc8007000c0db883e82270ddc76c90b482232104085c09700da0e6c120410390c20382080c09701ca01b404180f990c203de0008b1281af210407a80d70682025c079c11910c20002063c8410082044406340d780da0336001809680cf019c0c483350cfd031e42080c701c22104020806d29aa025a063c8611082020a005c00b022d02f60058192816f002c17f40b18016062a056c00b02d502ae00583c4814b002c0b240a3801604b2050c00b0f65027600580bc8133002c056409780160262049c00b15f1024630888fb18b606c43ad408f90c2020e005836080ff1e240fa40618b761e64313819f0742018440d40778b7606a2014c02900d322643ed88271052156402e406580162aaa030c8990f2e4252019c19f0065017615f8012808b17ec62f404384da16d2019c3a1037500760d681408017002c00e8033008601740c283b300d601145e9887d012d011602e8185003a00cc005885901c22244021885d008a0694126809d00de159c0658b6b009e0d0486e8087011a00fc19983e10ce6100ca308bb1025e067c108818301560c2406b80d301e203dc36086c30f16)))) (q (q (ReplayFast.packedGroup 6 0x10440234091808e025c30085ff012104761cd800681f3218400240298c0a03e2003c01b008e025c01480e5009e010435983410e2e28046af806b000e021c09591c9176a1e1c30082170b9e4fe433b40078036011c027802901ca04741a0803b0702001c03791650257006c01480db81ca02ae06d8340800f006c072806b00821d2c1a085bb004e02c404b8047068a28041e883810d6617bc30085ff0b2217a422e902f0156072449588bd02a2001a08ec01b00520394023801b068203c607a822101b7009c01dc01b006b011c00091c8805303c406d801b01e200ec099811d0036013c0208717005200d409580e0826703c409980db808e006c03785670bf6036a099c01b01e2047400d803b00d60d04027803501960694849403b808e006c078804101ea17d409e886100360d04078804f0fde00ec033c0cb034a0a2a01dc01b01ea013c035801b008e025c0208717068218fc2fa86b300ce387c43787890f0e0de41c5818b0bd2357c81686f1038622f4292902f1d9200ea033c01b012e011c1a0863f0bea01043e987d500ce1e2401d8133170d019e70f80468077006c023809700821e243c3907b00ce00ea09ec01b008e372c070412b9b66032a078c39b00360db400d8047009e010438b8131004e03360b580e0812f006c0784047812e006e0238153003605c409e401b803603340a9883d04d228140a6870f01de31ec09540ef819203ba0b8c01b024604c40a0818f009609dc5f2416f8f6206fa081c12302620fac0a0818f031601fc5f293ef020625d4a37824b086e0ddc0b780188237048c39c80ff140a016c064818d028202cc1218175023604840b841a9831e012c0da413f8b7605e4146407f80b2047c09f40618262007201dc07f0ced00a6030805f0051000e01d800283471fcc001401f803e000a0cbc2d50005065618b80028187030c0014193ab8a000a08dc11b000506463ff8002831f4664001418da34e000a0c5d321000506260f68002830b221c001418383de000a0c0d1e3000505f69ce800280e701cc0014179a19e000a0bbc3c1000505c6a2c800280230044480416ba3a2000a0b2d37b0005058e99a800282bb4e64001415b9352000a094c129000505569918002829f493c001404b8096000a0a6d18b000505168e1800282832eb4001413fa31a000a09dce9f000504d65cc800282630d3400140c98192000a097c2f1000504b617e800282570be40014125874a000a091c39d0005047e0ed800282230754001410383b2000a00dc01b030903ee00181271d3e1ffc23d859700e60a6c78f84a30b4a07bc9f789852542072a07bc2ed0335017603e87e1025500ce045886b006617fc2e7401b808e21040ca8003019a2104191801b1132030c00e805d02a61ce407f802500b61ec40d6882702621f7407b8ea880bb006c02e8152810b1e64081401d800600d40cd807b0fba129c33080fb19aa044200dc0cd10820c8c08f8153022602dc001873901fe00743d887a300360ec40a092692332021464f83f3081a565c0e5411f8006033442083231d3e054c50287fe82330a140c74077913216ec12e8077180a2fe42c8411784aa381a066c0cd1079045600194b903dd04260168108813302649fd40df800611ec927847901921634039805b03b24c0c17b8433086239d2060c0032b961b8c37495c52416165c2c880730fe60bcc17a84dd1b16330204ec003013a0d3406087ff0556079c2cb81ab00e502a639c86e327d602a206bc003069a035c1f9843a81071ce41368243010602a40e581230f610076001873901fe0d3400e80030e721b8c9f583c101be035c8cc8c9f0396561c33780f782fe07ba06bc0030e721b8c9278c3908ee10b43ee80d71d51037e001834d18163a9408f40a98e721b8c07f8899037e0a240ce80df1bea016a044c003140a493c39c80ff00b603248d380f70552165c2c98479024602240548c0b0b5e0dc2089c73901fe087c4f480228223127c087c003069a0c745cc85b907e6378a041c899048658342ad850b0d5a067458c40078c0217fc2e68083000d042e00187d70b760bb486784850f320874252801f048e112c024410980060d3409f8ea51732047c06787e11939040e001834d1d3e1f5c44c80c3024e510c10493350492016c03984dd0ecd040600181010206188c927410380061f5c44c85bb0202482c160820926061a1c00f84a50b65040600187d70b760bb485a859120361d9c14c870d251e3c8c039850d1822091a07fcb6d0005037e0b982890595035e01c81ee8167000c605837081570f3c8de405780a602ca02ac0df0156035a012c00300ae01540cf83b1004901760018899069a030c74f87b10ffe11ec31195cb0b2e146403984d50dd2169417a843b0872067402e40f781ee03bc3d880ff011f000c23d84790dbe023a07fc00304ba1ba42cb87f300e6156c14d8cc081ef000c12e819f076203240ad8597234e06ba077c4bf000503a60018899069a015c0cf826b110e05742d240df8006030c1a68e9f04ba1ec43ff847b2b9614640a6859681af000c1a68e9f0ffe11ec1558144819b1c8439b8aa280d3000c1a680c300960cdc6838c3f01de02dc3c980690fb61b7c9aa80e700b9031e001826d069a030c19b8d07009630fc0ed817323a61ffc77d80c58536072a060c003069a01541d894e72571) (ReplayFast.packedGroup 6 0x2dc0918207038a0484076816e802b0024001800510c2024a005c001000a000c39c800902ee018407f8173004e020a004c01b008e000403780f5001246bc00d800500061ce407f8017043e008c43089e88013006c023800100de009c0144003803600040b3801b008e0004037804500360234020800100de009c05d80e08003006c00180050e7203fc00a813f010e00042b6864d0016032c004806a8017000400180050e7203fc00a920b027e002c502805b01de165c23c8f2d03fa3e5405787930dc2056c05b40158036011c00580f50006001439c80ff0002387c3b480988003006c023800b01ca0054000839b00790056002800310c2044a005c01b000a000c502873901fe03bc044814f031e032c005813f0101002e00d800500061ce40778a05029e063c065808900d6058400280030e7203bc502814f031a063c04480ff00b6302c12180b31ebe0ae405e8793023602da001c0470036000c00a800b0082218401040158036007400580050056021c00a801926a637fa00cc00503fa0fdc71a84872525005600d80470082002c43080e12b62006c005886100020384020808d0e5e00bc00d80410016000c00e802b010e0234002872f10c2038400a80010062010c2b6864d019200d401f810d028e00640bd85dd0076163422a86a924761aac40787048087006c023800502be1f74251870d062205aa01fc01b00020384020872f06ee08ac01f8095007500fe00d819900021d7c070403b8c9a131416e845a806b011c097816a806301cc00d8041005f02542cb402b80360014001801500160bb42dd848502be05e47548013034207fc81f913f251e0c842d8801f247652fc088920a8043038404681070e5e05aa001c01b002a002c0358899003a000c043864d0ada008467980ca8043048c002813107d6062c09384390582077a001c015000a002c03082ed0b76017c103801302f2008400f82450005008625291190b6d00761cd800a802b006c02380f501e6002e00d806b0682002c00e80e50042032c0d280150036011c07283d1070200142dd91c902d22ed41b387690fae17bc11580488043006c02380970682007407283d1070201ac020808d0042021c01780270cd638d406c8bb5091e00ac2ff892a805f05a4023402180360014005801d01ca0d040858034803b006c1a0806b003a032c0d283e1066600845958086804300740058899004202dc2dd8179000a1e6408040218b7609b412e8043216a4af4355401d80160014098801d0276049c0b180730042021405b40218186001412e802107e2169408c87dd09460ac429f4021800a04c400e8135030a2614900817f0189005694280868017006c023834100d603d4005908101c9002e00d80f5068201ac0208015019606940058047012e0ccc1f08307199a2fac045907b03d2034c2e685e9117a232c643400b8036011c03580cb06820694020800b004e03840cc808d0e5e2fac023833307c241ec41c8ce91cf6333422480ea802b006c0238097080603d41a0806b008200143f78131002a021c09381a702c601cc0468443007e1cbc01780270bea15b4010904d011619f46c285cf01fa035447e8051213900be00d804700821cbc09880cc802b0014098813b033601ec3ee84a719aa058c99d8073002a02dc3cc80e709c611d43b3894102a9005612a81170562162c0e5400b8036009c05240058036011c02a800500de00bc00091ae800f048c09881410351001600d804f005e038400286bb011a0b4c023801b000e015401780011c3e03d40188015027e016409287a5023e056c09481a312ca002c05a4031808e006c0038055009e00bc0008e1f01ea018c053402f90c2005600d804700aa00bc03785fb0162006c02a8015010e00bc04f40158036011c02a802f00de159c003804f0062038400086bb1c3e03d403480148063006c0038055005e0d0402780310036011c04b874b00de17ec36387ef01ea18fc70f80ad04ce02341c58d55134d00c60348066805f006c1a08007009e01b401780e507a200ec03c8087003603940ab80310b76019424287da80db006c02a804f011a02fc00d8005005e039400387930f720d0402a80310b7604fc02c811f298e0194094826f0ece3d9c0364065800e1e4c09f811f298e3e6c02c85bb00aa1214032858f025a09bc225876700db0c342d94031808e006c078402f80360154027802f0036029a017c01b068201540038031019600bc0354055803601dc027806d06b6218402a406d803603e402ac01b0682015407283d100ee021c003804f00da00ec03cc01b008e025c1c086c70fde1d2c04684bd106a2ed48e4903506d204dc03c406d8036009c0024055803601dc043805500de1594027802701c2000405c80f50372006c03b808700de1594003804f01d2030c0c8808d04c601b462340558036001c1a0804f00aa019a03bc39b0036036c1cd801b00ee001c027802701c2000405c80f5018e0cea05cc01b008e32a40374077803601dc07a80b900d500be00d8333005e013a05cc01b008e001c02a804f017221840708001000a21ac02380970d760d74201860b0c1221b43ad8259002102e600d80cb0666013c0f880b8813f193404f806e8123011c04b860d0c1e173a003c047003601040278a010e2e0474003801b06ba013c02086b310c2038400080050122)) (q (ReplayFast.packedGroup 5 0x2c0208131183205aa005c00700360382004c007008e000400d8324800f2184001804700360d0400380cb0012333c072400980360d0400380cb034a002c013800900de159c04688390036011c00a809707c217ec2b380170d8e1d2c035833322c215fc026813908be07a401b40098036000400b806b1d82021c09f8059023e064c3cf815d12ca037a003c04700360d04006801b000a002c0048007010e009c00987e10cd603440c14013803600140038087004e1934037801f00262dc466a4013800a0004098801702ca00642d28183032e4fbc0a28013023e25d40ce80391b1210dc26e814e8033005c03e8019032205540a78945031e1d9c271817c803f011c2fd85652396005a003c0050262005c0cd804b00fa1f8433084a7021e3bdc00386df0289002600280010262005c00480f7024e059404780c08017000c00d800b008d0066002805900b9005e430801b008e000c020877d002e01bc8d78026802f011c001801b0682010400b80030002011c00d8027011a01043be8c190032003c42380030036011c04b80410efa021c1a0806b0cd6036401986768033000c00d804700020014013802d00821df460c81090486006407a85bb05da007c43585ef0b2211740ac86d91822070c3c0401da392039200cc0032c16011a00bd0f901c9005637680058002011c001801b009e1f0c00280e5002a0d04430832522d90056023801b000a0036072838107a201ac00d8003238a0392005c08d01ea153c6bf8026800f033c0738114800b006c001804f011a1c6c00380cb000a36cc07040058006006c00380cb009e023438d87c303e200145a28086800b000400d80470146023400280530312002c222806e8017006c0238003027e352407a40078036000c046804f0f86002c07080072122021a003c047003600040518131000a002c1928e1f01ea02dc003807f027d002e000801b000a028c02980090002006c023806f0bf6159c02991ca801304c409d8180800b006c001804f011a1c6c3e1802701c21aec0028d2501950016001801b004e0384046804f04b6000400d80470006025c051804f011a009c07083250e3609f435d87c300ae001c037834106be15ac83c8929227241c441b8483001a17a2001c1870003006c023800500061ce4000806f088a006c00480e5073602aa004c01b002a032c000806f0016021c004864d0379002600d801501960004037800b010e15940048899000a000c39c80ff02e602a43d8819f02da01ac31c8cf2802b002c0048899000a000c39c80010262030c0bb80250f6206fc0ce80d68017002400280030e7203fc0008c0b00c2090c0bb800b002a) (q (ReplayFast.packedGroup 4 0x160038001003600240018075000a026c07240058006001439a800e800b0004003801b008e025c005800300120034037800506ba100c03a8e311ad646b489c81430022096412f875d0eb61b043fd851d12361542007c001000e006c04b80470006002c006806f000a0d7420180751c6235ac89c81431fe60042006c0970002001c00d8009008e000c005808d0e6a01d463385770141001600080070036011c00180090016025c00280cb00ea0d040d2886b20e238c41c5800d00de02447d6860d125217a4241808d0e6a1fd4423926b0a8a134433b87590d861e2c06e91e5041e35f2006c001000e011c00d800b012e000c00480751c620e2c838886b0aee023467d873513461fd2002c007003600040048003000a039403a809a800b001c000800500260034081800e80270e6c007400d80360034072800700360004071400f800e02dc004804700360d0400e80090036000c1a08013002a00640468735001e211c00d8003012e011c037810503c10066002813103360954253810f0b66012c0a280cf023e01c4158817303963bec0a4814b031d005600080070036000c0048075011a1cd400a801799e2039200ac001000e0014098813b03220164155847b01f604fc0cd809d00fa07f40ca40138012011c00d8341003a003600d80470002) (ReplayFast.packedGroup 1 0x70002006c004800300ea023439a8017012e002c023800300360014006835d0806023439a8e311ad6050c2ff801104be5292006c007016e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473894 : (runProg 6 (evenMask 217) (s2473894,get4 s2473894 0) p2473894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h20 h44 h58 h59 h61 h63 h64 h76 h84 h100 h122 h123 h125 h127 h191
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473894 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z2886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z945 u84 84),Z4002,(R Z945 u84 84),(R Z945 u84 84)⟩,(R Z1586 u127 127),Z2339⟩,⟨⟨Z315,(R u125 Z3194 125),Z315,Z315⟩,⟨Z1110,Z4088,Z1110,Z1110⟩,(R Z1743 u100 100),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z548 u140 140),Z3553,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨Z1322,Z4162,Z1322,Z1322⟩,(R u6 Z1925 6),Z2630⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2902,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R u20 Z973 20) u148 148),(R Z4021 u76 76),(R (R u20 Z973 20) u148 148),(R (R u20 Z973 20) u148 148)⟩,Z1621,Z2362⟩,⟨⟨(R Z391 u137 137),(R Z3314 u127 127),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u71 Z1155 71),(R Z4106 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,Z2476⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1967 7),(R u20 Z2656 20)⟩,⟨⟨(R Z786 u76 76),Z3950,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1510,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2790⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z4054,Z1035,Z1035⟩,Z1639,Z2387⟩,⟨⟨Z447,Z3382,Z447,Z447⟩,⟨Z1204,Z4124,Z1204,Z1204⟩,(R (R Z1824 u44 44) u164 164),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z651 6),Z3868,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u20 Z1390 20),Z2011,(R Z2694 u100 100)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3966,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1530,Z2261,Z2810⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 (R u121 Z3149 121) 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z4071,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,Z2413⟩,⟨⟨Z493,Z3470,Z493,Z493⟩,⟨Z1274,Z4142,Z1274,Z1274⟩,Z1889,Z2586⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,(R Z2062 u100 100),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z895 u84 84),Z3986,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u63 Z1547 63),(R u125 Z2305 125),Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2890,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u20 Z953 20),Z4006,(R u20 Z953 20),(R u20 Z953 20)⟩,(R (R Z1609 u64 64) u160 160),Z2343⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3302,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1122 7),Z4093,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1747,Z2464⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3613,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1940 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z746,Z3934,Z746,Z746⟩,Z1490,Z2154,Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R u20 Z977 20) u148 148),(R Z4025 u76 76),(R (R u20 Z977 20) u148 148),(R (R u20 Z977 20) u148 148)⟩,Z1626,Z2369⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3319,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u20 Z1164 20),(R Z4110 u100 100),(R u20 Z1164 20),(R u20 Z1164 20)⟩,(R Z1794 u100 100),Z2483⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1378,(R Z1979 u167 167),(R u20 Z2660 20)⟩,⟨⟨Z792,Z3954,Z792,Z792⟩,Z1514,(R (R Z2196 u59 59) u171 171),Z2794⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3096,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),(R u63 Z2392 63)⟩,⟨⟨Z466,Z3388,Z466,Z466⟩,⟨(R Z1215 u84 84),Z4128,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1863,Z2547⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,Z2022,(R (R Z2699 u84 84) u100 100)⟩,⟨⟨(R u20 Z849 20),Z3970,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1534,(R (R Z2275 u76 76) u100 100),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3178,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1079 u150 150),Z4075,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1705,(R Z2429 u127 127)⟩,⟨⟨Z512,Z3491,Z512,Z512⟩,⟨(R (R Z1293 u58 58) u154 154),Z4147,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R Z1901 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3918,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2072 57),Z2753⟩,⟨⟨(R u20 Z900 20),Z3990,(R u20 Z900 20),(R u20 Z900 20)⟩,(R u63 Z1553 63),(R u125 Z2318 125),(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2894,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z957 20),Z4010,(R u20 Z957 20),(R u20 Z957 20)⟩,(R (R Z1613 u64 64) u160 160),Z2351⟩,⟨⟨Z368,Z3306,Z368,Z368⟩,⟨(R u71 Z1139 71),Z4097,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1752,Z2468⟩,⟨⟨Z592,Z3641,Z592,Z592⟩,Z1353,(R u70 Z1947 70),Z2648⟩,⟨⟨Z758,Z3940,Z758,Z758⟩,Z1494,(R (R Z2164 u105 105) u122 122),Z2779⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,(R Z4029 u76 76),Z1013,Z1013⟩,Z1630,Z2377⟩,⟨⟨Z431,Z3325,Z431,Z431⟩,⟨(R u20 Z1174 20),Z4115,(R u20 Z1174 20),(R u20 Z1174 20)⟩,Z1800,Z2487⟩,⟨⟨(R u6 Z635 6),Z3765,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1382,(R u71 Z1994 71),Z2664⟩,⟨⟨(R u1 Z804 1),Z3958,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,Z2214,Z2801⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3100 u122 122) u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1056 u69 69),Z4063,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1659 1),(R u63 Z2396 63)⟩,⟨⟨Z474,Z3422,Z474,Z474⟩,⟨(R u57 Z1226 57),Z4133,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1874 u5 5),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),(R Z3904 u76 76),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1408,Z2033,Z2706⟩,⟨⟨Z863,Z3974,Z863,Z863⟩,(R u63 Z1538 63),Z2285,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4080,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1716,(R Z2434 u127 127)⟩,⟨⟨(R Z521 u76 76),Z3505,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1307,Z4151,Z1307,Z1307⟩,(R u6 Z1912 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3922,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u125 Z1458 125),(R u57 Z2080 57),Z2757⟩,⟨⟨(R u20 Z907 20),Z3994,(R u20 Z907 20),(R u20 Z907 20)⟩,Z1565,Z2330,Z2871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2898,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z963 20),(R Z4017 u76 76),(R u20 Z963 20),(R u20 Z963 20)⟩,Z1617,Z2358⟩,⟨⟨(R u1 Z377 1),Z3310,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1148 71),(R Z4102 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2472⟩,⟨⟨(R Z602 u5 5),Z3651,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1370 u89 89) u123 123),Z1952,Z2652⟩,⟨⟨Z768,(R Z3944 u76 76),Z768,Z768⟩,Z1500,(R Z2169 u122 122),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),Z4050,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,Z2382⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨Z1187,Z4119,Z1187,Z1187⟩,(R (R Z1820 u44 44) u164 164),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z644 6),Z3817,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u20 Z1386 20),(R u71 Z2002 71),Z2674⟩,⟨⟨(R Z814 u145 145),Z3962,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1525,(R (R Z2222 u105 105) u123 123),Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 (R u121 Z3136 121) 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),Z4067,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1679 65),Z2404⟩,⟨⟨Z481,Z3443,Z481,Z481⟩,⟨(R u57 Z1234 57),Z4137,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1426 u76 76) u84 84),Z2045,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z880,(R Z3980 u76 76),Z880,Z880⟩,(R u63 Z1543 63),(R (R Z2300 u61 61) u173 173),Z2835⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u125 Z3187 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4084,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,Z2450⟩,⟨⟨Z528,Z3522,Z528,Z528⟩,⟨(R (R Z1318 u89 89) u122 122),Z4156,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1920 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2122,Z2761⟩,⟨⟨Z935,Z3998,Z935,Z935⟩,(R Z1582 u127 127),Z2334,(R Z2882 u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2887,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z947 u84 84),Z4003,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1587,Z2340⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3198,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1113 7),(R Z4090 u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1744,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3559,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,⟨Z1330,Z4163,Z1330,Z1330⟩,(R Z1926 u166 166),Z2639⟩,⟨⟨Z735,Z3931,Z735,Z735⟩,Z1486,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2903,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R u20 Z974 20) u148 148),(R Z4022 u76 76),(R (R u20 Z974 20) u148 148),(R (R u20 Z974 20) u148 148)⟩,Z1622,Z2366⟩,⟨⟨(R u65 Z396 65),(R Z3315 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),(R Z4107 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,Z2478⟩,⟨⟨Z613,Z3689,Z613,Z613⟩,Z1375,(R u7 Z1971 7),(R u20 Z2657 20)⟩,⟨⟨(R Z787 u76 76),Z3951,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1511,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2791⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z4055,Z1037,Z1037⟩,Z1640,(R u63 Z2388 63)⟩,⟨⟨Z453,Z3384,Z453,Z453⟩,⟨(R Z1210 u84 84),Z4125,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R (R Z1825 u44 44) u164 164),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z653 6),Z3895,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,Z2016,(R (R Z2696 u84 84) u100 100)⟩,⟨⟨Z845,Z3967,Z845,Z845⟩,Z1531,(R (R Z2271 u76 76) u100 100),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u125 (R u121 Z3150 121) 125),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1074 6),Z4072,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,Z2415⟩,⟨⟨Z495,Z3471,Z495,Z495⟩,⟨Z1275,Z4143,Z1275,Z1275⟩,Z1890,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z697 7),(R Z3915 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1436,(R Z2063 u100 100),(R u125 Z2734 125)⟩,⟨⟨(R Z897 u84 84),Z3987,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u63 Z1549 63),(R u125 Z2310 125),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2891,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z954 20),Z4007,(R u20 Z954 20),(R u20 Z954 20)⟩,(R (R Z1610 u64 64) u160 160),Z2345⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3303,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),Z4094,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1748,Z2465⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3632,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨Z751,Z3935,Z751,Z751⟩,Z1491,Z2156,Z2776⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,(R Z4026 u76 76),Z1004,Z1004⟩,Z1627,Z2371⟩,⟨⟨Z421,Z3320,Z421,Z421⟩,⟨Z1167,(R Z4111 u100 100),Z1167,Z1167⟩,(R Z1795 u100 100),Z2484⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1379,(R u71 Z1988 71),Z2661⟩,⟨⟨(R u1 Z795 1),(R Z3955 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2201,Z2796⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3097,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z4059,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1650 1),Z2393⟩,⟨⟨(R Z468 u76 76),Z3412,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1220 57),Z4129,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1864,Z2548⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u20 Z1395 20),Z2023,Z2700⟩,⟨⟨(R u20 Z856 20),Z3971,(R u20 Z856 20),(R u20 Z856 20)⟩,Z1535,Z2276,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4077,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1707,(R Z2431 u127 127)⟩,⟨⟨Z513,Z3495,Z513,Z513⟩,⟨(R (R Z1294 u58 58) u154 154),Z4148,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R Z1902 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3919,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2074 57),Z2754⟩,⟨⟨(R u20 Z902 20),(R Z3991 u100 100),(R u20 Z902 20),(R u20 Z902 20)⟩,Z1561,(R u125 Z2322 125),(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2895,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z958 20),Z4011,(R u20 Z958 20),(R u20 Z958 20)⟩,Z1614,Z2354⟩,⟨⟨(R u1 Z370 1),Z3307,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),Z4098,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1754,Z2469⟩,⟨⟨Z596,Z3642,Z596,Z596⟩,Z1354,(R u70 Z1949 70),Z2649⟩,⟨⟨Z760,Z3941,Z760,Z760⟩,Z1496,(R (R Z2166 u105 105) u122 122),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1015,(R Z4030 u76 76),Z1015,Z1015⟩,Z1631,Z2379⟩,⟨⟨Z433,Z3327,Z433,Z433⟩,⟨(R u20 Z1176 20),Z4116,(R u20 Z1176 20),(R u20 Z1176 20)⟩,Z1802,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3769,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u20 Z1383 20),(R u71 Z1997 71),(R u20 Z2665 20)⟩,⟨⟨(R u1 Z806 1),Z3959,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,(R (R Z2217 u105 105) u123 123),Z2803⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3101 u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1057,Z4064,Z1057,Z1057⟩,(R Z1661 u161 161),(R u63 Z2398 63)⟩,⟨⟨Z477,Z3424,Z477,Z477⟩,⟨(R u57 Z1229 57),Z4134,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1875 u5 5),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,Z2034,Z2707⟩,⟨⟨Z870,Z3975,Z870,Z870⟩,Z1539,Z2294,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4081,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1718,Z2435⟩,⟨⟨(R Z522 u76 76),Z3517,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1309,Z4153,Z1309,Z1309⟩,(R u6 Z1914 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z3923,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u125 Z1469 125),(R u57 Z2081 57),Z2758⟩,⟨⟨Z913,Z3995,Z913,Z913⟩,Z1566,Z2331,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2899,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z964 20),(R Z4018 u76 76),(R u20 Z964 20),(R u20 Z964 20)⟩,Z1618,Z2359⟩,⟨⟨(R u1 Z379 1),(R Z3311 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1150 71),(R Z4103 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1768,Z2473⟩,⟨⟨Z607,Z3661,Z607,Z607⟩,(R (R Z1371 u89 89) u123 123),Z1958,Z2653⟩,⟨⟨Z769,Z3947,Z769,Z769⟩,Z1502,Z2170,Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4051 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,Z2383⟩,⟨⟨Z442,Z3376,Z442,Z442⟩,⟨Z1191,Z4120,Z1191,Z1191⟩,(R (R Z1821 u44 44) u164 164),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z647 6),Z3823,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,(R u71 Z2003 71),Z2675⟩,⟨⟨(R u65 Z821 65),Z3963,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2250,Z2807⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u125 (R u121 Z3137 121) 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),Z4068,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1687 u105 105) u113 113),Z2409⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,⟨(R u57 Z1235 57),Z4138,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,Z2579⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,(R (R Z1427 u76 76) u84 84),Z2051,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z889,Z3983,Z889,Z889⟩,(R u63 Z1544 63),(R (R Z2301 u61 61) u173 173),Z2836⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u125 Z3188 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4085,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z529,Z3524,Z529,Z529⟩,⟨(R (R Z1319 u89 89) u122 122),Z4158,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1921 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2124,Z2762⟩,⟨⟨Z937,Z3999,Z937,Z937⟩,(R Z1583 u127 127),Z2335,(R (R Z2883 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2888,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z950,Z4004,Z950,Z950⟩,Z1601,Z2341⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3210 u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1116 7),Z4091,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1745 u100 100),Z2462⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3602,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1336,Z4165,Z1336,Z1336⟩,(R u70 Z1935 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z739,Z3932,Z739,Z739⟩,Z1487,(R (R Z2142 u58 58) u170 170),Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2904,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R u20 Z975 20) u148 148),(R Z4023 u76 76),(R (R u20 Z975 20) u148 148),(R (R u20 Z975 20) u148 148)⟩,Z1624,Z2367⟩,⟨⟨(R u65 Z399 65),Z3317,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,(R Z4108 u100 100),Z1158,Z1158⟩,Z1786,Z2479⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,Z1376,(R u7 Z1976 7),Z2658⟩,⟨⟨(R Z790 u76 76),Z3952,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1512,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2792⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z4056,Z1041,Z1041⟩,(R u1 Z1644 1),Z2389⟩,⟨⟨Z454,Z3385,Z454,Z454⟩,⟨(R Z1212 u84 84),Z4126,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1852,Z2511⟩,⟨⟨(R Z656 u142 142),Z3896,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u20 Z1392 20),Z2017,(R (R Z2697 u84 84) u100 100)⟩,⟨⟨(R u20 Z846 20),Z3968,(R u20 Z846 20),(R u20 Z846 20)⟩,Z1532,(R (R Z2273 u76 76) u100 100),Z2812⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R u125 Z3155 125) u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),Z4073,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1701,Z2419⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,⟨(R (R Z1291 u58 58) u154 154),Z4144,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1895,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z700 7),(R Z3916 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1445,(R u57 Z2067 57),(R u125 Z2735 125)⟩,⟨⟨Z898,Z3988,Z898,Z898⟩,(R u63 Z1550 63),(R u125 Z2312 125),(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2892,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z955 20),Z4008,(R u20 Z955 20),(R u20 Z955 20)⟩,(R (R Z1611 u64 64) u160 160),Z2346⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3304,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z4095,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,Z2466⟩,⟨⟨Z580,Z3633,Z580,Z580⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z752,Z3936,Z752,Z752⟩,Z1492,Z2158,Z2777⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2909,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1006,(R Z4027 u76 76),Z1006,Z1006⟩,Z1628,Z2372⟩,⟨⟨Z424,Z3321,Z424,Z424⟩,⟨(R u20 Z1168 20),Z4113,(R u20 Z1168 20),(R u20 Z1168 20)⟩,(R Z1796 u100 100),Z2485⟩,⟨⟨(R Z630 u69 69),Z3754,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u20 Z1380 20),(R u71 Z1991 71),(R u20 Z2662 20)⟩,⟨⟨(R u1 Z798 1),(R Z3956 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2203,Z2797⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3098,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),Z4060,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1655 1),(R u63 Z2394 63)⟩,⟨⟨(R Z469 u76 76),Z3415,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1223 57),Z4130,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1866,Z2553⟩,⟨⟨(R u70 Z668 70),Z3902,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1402,Z2025,Z2703⟩,⟨⟨(R u20 Z858 20),Z3972,(R u20 Z858 20),(R u20 Z858 20)⟩,Z1536,Z2280,Z2819⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),(R Z4078 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R Z2432 u127 127)⟩,⟨⟨Z516,Z3498,Z516,Z516⟩,⟨(R (R Z1295 u58 58) u154 154),Z4149,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1905,Z2594⟩,⟨⟨(R Z709 u143 143),Z3920,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2076 57),Z2755⟩,⟨⟨(R u20 Z903 20),(R Z3992 u100 100),(R u20 Z903 20),(R u20 Z903 20)⟩,Z1562,(R Z2324 u105 105),(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2896,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z960 20),Z4012,(R u20 Z960 20),(R u20 Z960 20)⟩,Z1615,Z2356⟩,⟨⟨(R u1 Z373 1),Z3308,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),Z4099,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1758,Z2470⟩,⟨⟨Z599,Z3644,Z599,Z599⟩,Z1356,(R u70 Z1950 70),Z2650⟩,⟨⟨Z761,Z3942,Z761,Z761⟩,Z1497,(R (R Z2167 u105 105) u122 122),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,Z4048,Z1019,Z1019⟩,Z1632,Z2380⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨Z1178,Z4117,Z1178,Z1178⟩,Z1806,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),Z3773,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u20 Z1384 20),(R u71 Z1999 71),(R u20 Z2666 20)⟩,⟨⟨(R u1 Z808 1),Z3960,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1522,(R (R Z2219 u105 105) u123 123),Z2804⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3102 u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),(R Z4065 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),(R u63 Z2399 63)⟩,⟨⟨Z478,Z3427,Z478,Z478⟩,⟨(R u57 Z1231 57),Z4135,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1879,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1422 u76 76) u84 84),Z2035,Z2710⟩,⟨⟨Z876,Z3976,Z876,Z876⟩,Z1540,(R (R Z2297 u61 61) u173 173),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4082,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,Z2437⟩,⟨⟨(R Z524 u76 76),Z3519,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1312,Z4154,Z1312,Z1312⟩,(R u6 Z1915 6),(R Z2617 u179 179)⟩,⟨⟨(R u71 Z721 71),Z3924,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u125 Z1470 125),(R u57 Z2083 57),Z2759⟩,⟨⟨Z916,Z3996,Z916,Z916⟩,Z1571,Z2332,(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u20 Z966 20),(R Z4019 u76 76),(R u20 Z966 20),(R u20 Z966 20)⟩,Z1619,Z2360⟩,⟨⟨(R u1 Z383 1),(R Z3312 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1152 71),(R Z4104 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1769,Z2474⟩,⟨⟨Z609,Z3665,Z609,Z609⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1962 7),(R u20 Z2654 20)⟩,⟨⟨Z775,Z3948,Z775,Z775⟩,Z1508,Z2183,Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1031,Z4052,Z1031,Z1031⟩,Z1637,Z2384⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨Z1193,Z4121,Z1193,Z1193⟩,(R Z1822 u164 164),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z648 6),Z3854,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1388,(R u71 Z2004 71),Z2678⟩,⟨⟨(R u65 Z824 65),Z3964,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2252,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 (R u121 Z3138 121) 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4069,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,Z2410⟩,⟨⟨Z486,Z3446,Z486,Z486⟩,⟨Z1237,Z4140,Z1237,Z1237⟩,Z1884,Z2580⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,Z1428,(R Z2059 u100 100),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z892 u84 84),Z3984,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1545,(R (R Z2302 u61 61) u173 173),Z2838⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u125 Z3192 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4086,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1741 u100 100),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z533,Z3546,Z533,Z533⟩,⟨(R (R Z1320 u89 89) u122 122),Z4159,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2626⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,Z2126,Z2764⟩,⟨⟨Z939,Z4000,Z939,Z939⟩,(R Z1584 u127 127),Z2336,(R (R Z2884 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2889,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z952 20),Z4005,(R u20 Z952 20),(R u20 Z952 20)⟩,(R Z1608 u160 160),Z2342⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3301,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1118 7),Z4092,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,Z2463⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3603,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1938 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z745,Z3933,Z745,Z745⟩,Z1488,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2906,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R u20 Z976 20) u148 148),(R Z4024 u76 76),(R (R u20 Z976 20) u148 148),(R (R u20 Z976 20) u148 148)⟩,Z1625,Z2368⟩,⟨⟨(R u65 Z405 65),Z3318,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,(R Z4109 u100 100),Z1163,Z1163⟩,Z1789,Z2482⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,(R u20 Z1377 20),(R u7 Z1978 7),Z2659⟩,⟨⟨(R Z791 u76 76),Z3953,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1513,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2793⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3095,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4057,Z1043,Z1043⟩,(R u1 Z1647 1),(R u63 Z2390 63)⟩,⟨⟨Z457,Z3386,Z457,Z457⟩,⟨(R Z1214 u84 84),Z4127,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1860,Z2541⟩,⟨⟨(R u70 Z661 70),Z3897,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u20 Z1393 20),Z2019,(R (R Z2698 u84 84) u100 100)⟩,⟨⟨(R u20 Z847 20),Z3969,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1533,(R (R Z2274 u76 76) u100 100),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3158,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),Z4074,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1704,Z2421⟩,⟨⟨Z500,Z3489,Z500,Z500⟩,⟨(R (R Z1292 u58 58) u154 154),Z4145,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R Z1900 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3917,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2070 57),(R Z2749 u113 113)⟩,⟨⟨(R u20 Z899 20),Z3989,(R u20 Z899 20),(R u20 Z899 20)⟩,(R u63 Z1552 63),(R u125 Z2316 125),(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2893,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z956 20),Z4009,(R u20 Z956 20),(R u20 Z956 20)⟩,(R (R Z1612 u64 64) u160 160),Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3305,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1132 u151 151),Z4096,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1751,Z2467⟩,⟨⟨Z590,Z3635,Z590,Z590⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1946 70),Z2647⟩,⟨⟨Z755,Z3939,Z755,Z755⟩,Z1493,Z2161,Z2778⟩⟩,⟨⟨⟨Z88,Z2910,Z88,Z88⟩,⟨Z1011,(R Z4028 u76 76),Z1011,Z1011⟩,Z1629,Z2374⟩,⟨⟨Z425,Z3323,Z425,Z425⟩,⟨(R u20 Z1170 20),Z4114,(R u20 Z1170 20),(R u20 Z1170 20)⟩,(R Z1797 u100 100),Z2486⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,Z1381,(R u71 Z1993 71),(R u20 Z2663 20)⟩,⟨⟨(R u1 Z802 1),Z3957,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1518,Z2205,Z2800⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3099 u122 122) u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1055 u69 69),Z4061,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1656 1),Z2395⟩,⟨⟨(R Z471 u76 76),Z3417,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1225 57),Z4132,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1869,Z2560⟩,⟨⟨(R u70 Z670 70),(R Z3903 u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,Z2028,Z2704⟩,⟨⟨(R u20 Z860 20),Z3973,(R u20 Z860 20),(R u20 Z860 20)⟩,Z1537,Z2283,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4079,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1715,(R Z2433 u127 127)⟩,⟨⟨Z519,Z3501,Z519,Z519⟩,⟨Z1306,Z4150,Z1306,Z1306⟩,(R u6 Z1909 6),Z2610⟩,⟨⟨(R u71 Z714 71),Z3921,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2078 57),Z2756⟩,⟨⟨(R u20 Z905 20),Z3993,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1563,Z2329,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2897,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z962 20),(R Z4016 u76 76),(R u20 Z962 20),(R u20 Z962 20)⟩,Z1616,Z2357⟩,⟨⟨(R u1 Z376 1),Z3309,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1146 71),Z4100,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2471⟩,⟨⟨(R Z601 u5 5),Z3645,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R u70 Z1951 70),(R u20 Z2651 20)⟩,⟨⟨Z763,(R Z3943 u76 76),Z763,Z763⟩,Z1499,(R (R Z2168 u105 105) u122 122),Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,Z4049,Z1022,Z1022⟩,Z1634,Z2381⟩,⟨⟨Z437,Z3373,Z437,Z437⟩,⟨(R u20 Z1181 20),Z4118,(R u20 Z1181 20),(R u20 Z1181 20)⟩,Z1811,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z642 6),Z3816,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,(R u71 Z2000 71),(R u20 Z2667 20)⟩,⟨⟨(R u1 Z811 1),Z3961,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1523,(R (R Z2220 u105 105) u123 123),Z2805⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3104 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4066,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),(R u63 Z2401 63)⟩,⟨⟨Z480,Z3441,Z480,Z480⟩,⟨(R u57 Z1232 57),Z4136,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1880,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3909,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1425 u76 76) u84 84),Z2040,Z2719⟩,⟨⟨Z878,(R Z3979 u76 76),Z878,Z878⟩,(R u63 Z1541 63),(R (R Z2299 u61 61) u173 173),Z2833⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u125 Z3186 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z4083,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,Z2439⟩,⟨⟨(R Z525 u76 76),Z3521,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4155,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1918 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1475 u89 89),Z2117,Z2760⟩,⟨⟨Z924,Z3997,Z924,Z924⟩,Z1572,Z2333,(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2901,Z35,Z35⟩,⟨(R u20 Z967 20),(R (R Z4020 u76 76) u100 100),(R u20 Z967 20),(R u20 Z967 20)⟩,Z1620,Z2361⟩,⟨⟨(R u1 Z385 1),(R Z3313 u127 127),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1153 71),(R Z4105 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1772,Z2475⟩,⟨⟨Z610,Z3666,Z610,Z610⟩,(R Z1373 u123 123),(R u7 Z1965 7),Z2655⟩,⟨⟨Z781,Z3949,Z781,Z781⟩,Z1509,Z2185,Z2786⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1032,Z4053,Z1032,Z1032⟩,Z1638,(R u63 Z2385 63)⟩,⟨⟨Z446,Z3380,Z446,Z446⟩,⟨Z1198,Z4123,Z1198,Z1198⟩,(R (R Z1823 u44 44) u164 164),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u20 Z1389 20),Z2005,Z2684⟩,⟨⟨(R u65 Z830 65),Z3965,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,Z2255,Z2809⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 (R u121 Z3148 121) 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),Z4070,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,Z2412⟩,⟨⟨Z490,Z3469,Z490,Z490⟩,⟨Z1269,Z4141,Z1269,Z1269⟩,Z1886,Z2583⟩,⟨⟨(R u7 Z688 7),Z3913,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1433,(R Z2060 u100 100),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z894 u84 84),Z3985,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1546,Z2304,Z2839⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u125 Z3193 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,(R Z1742 u100 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z538,Z3550,Z538,Z538⟩,⟨(R Z1321 u122 122),Z4160,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),Z2627⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2765⟩,⟨⟨Z942,Z4001,Z942,Z942⟩,(R Z1585 u127 127),Z2337,(R (R Z2885 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473894 ok2473894)
