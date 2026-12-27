import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192090831) (lf 286739) (lf 286739)) (node (lf 89464347790445215167578120) (lf 3309933) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115288670369) (lf 1794139)) (node (node (lf 117110136348821) (lf 141303956054201) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 15638077639) (lf 53332690018337)) (node (node (lf 981871590655615122) (lf 3244303) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 126458870415456) (lf 103915996881045) (lf 103915996881045)) (lf 6375989319) (lf 61029808365639)) (node (node (lf 1008911880453062808) (lf 3342661) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723839311925) (lf 972894631594852500) (lf 13355938164155175485482))) (node (node (node (lf 147339658756124) (lf 13577312605488510992464) (lf 147339658756124) (lf 147339658756124)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 999919527894007962)) (node (node (lf 86871620378770) (lf 17181941948) (lf 86871620378770) (lf 86871620378770)) (node (lf 62125695688745) (lf 2031736) (lf 62125695688745) (lf 62125695688745)) (lf 1663051) (lf 1153045214564843680)) (node (node (lf 10805813397) (lf 3162395) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 138554169589866) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192783) (lf 9076870068535266394278)) (node (node (lf 1351717) (lf 3277139) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 122610110881943) (lf 68726792478821))) (node (node (node (lf 5570207763) (lf 141303419117745) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 105563317338136) (lf 129205167038635) (lf 129205167038635)) (lf 1459221260487139394) (lf 105180088500219139439820828)) (node (node (lf 119307280507029) (lf 141303956250849) (lf 119307280507029) (lf 119307280507029)) (node (lf 864788446912544936) (lf 123158187999296) (lf 864788446912544936) (lf 864788446912544936)) (lf 129207314800843) (lf 15369789635)) (node (node (lf 12819112095) (lf 3162411) (lf 12819112095) (lf 12819112095)) (lf 1116998273120665752) (lf 6107603027) (lf 13282196226605860044900)) (node (node (lf 125905692598437) (lf 3359067) (lf 125905692598437) (lf 125905692598437)) (lf 4362592303) (lf 66526963769431) (lf 132507057873069))) (node (node (node (lf 29138736029715) (lf 1728691) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 1468229558850871362) (lf 123710025195727)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (node (lf 837768498751226002) (lf 119861129461846) (lf 837768498751226002) (lf 837768498751226002)) (lf 100344827939109294114947140) (lf 130307766132963)) (node (node (lf 10625612834976808796184) (lf 3359035) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 7010609527555859234970) (lf 14698569923) (lf 136904835899561)) (node (node (lf 127005338427555) (lf 3342691) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568160) (lf 136904298930391) (lf 9298240007368015970476)))) (node (node (node (node (lf 1335443) (lf 131407411994831) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 3375473) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545776) (lf 52232909905995)) (node (node (lf 954862087519248530) (lf 1121531562716496056) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 136351522422836) (lf 11879702699) (lf 11879702699)) (lf 15637995657) (lf 12986944728738332016672)) (node (node (lf 2214830107) (lf 3490067) (lf 2214830107) (lf 2214830107)) (node (lf 846776247694688404) (lf 138553498501216) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448519) (lf 13208364209366475784230)) (node (node (lf 2886000675) (lf 3342663) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 118761551593620) (lf 130307900137643))) (node (node (node (lf 13691617436) (lf 141303419363565) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034123400) (lf 3375485) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 53332555816989)) (node (node (lf 1253401) (lf 901214) (lf 1253401) (lf 1253401)) (node (lf 11215908654132681343016) (lf 117660227125306) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 58829979639883) (lf 6913040483)) (node (node (lf 1302559) (lf 3178785) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 14027448525) (lf 9076870067985174806694)) (node (node (lf 29140078370853) (lf 3473749) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 135804653068439) (lf 68726792478765))) (node (node (node (lf 82814444134824463330082835) (lf 9445818464107209818288) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 123155503644696) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 53332690001999)) (node (node (lf 101715631349909) (lf 1157563659344281824) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080969475564863656) (lf 131954281152576) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1053962173398221003) (lf 15504007331)) (node (node (lf 14966579355) (lf 3309867) (lf 14966579355) (lf 14966579355)) (lf 34638576115755) (lf 5839151171) (lf 15638257893)) (node (node (lf 1026915284316102818) (lf 3277149) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 11732417495893935505438) (lf 53332287332377) (lf 139104127639757))) (node (node (node (lf 46732801155093) (lf 16577781975) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 126455112319016) (lf 15906218155) (lf 15906218155)) (lf 14430101703) (lf 122610245099727)) (node (node (lf 10404368998033204142098) (lf 3383707) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 128657222615126) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432133) (lf 130307766132933)) (node (node (lf 123705863954589) (lf 3522875) (lf 123705863954589) (lf 123705863954589)) (lf 846779546229620890) (lf 48933972369429) (lf 16175145129)) (node (node (lf 126455515504802) (lf 3457381) (lf 126455515504802) (lf 126455515504802)) (lf 106115691421857) (lf 136903762043033) (lf 62129856929895)))) (node (node (node (node (lf 1122313) (lf 1080995317913600174) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 3482023) (lf 101716168335497) (lf 101716168335497)) (lf 9445602263833815416992) (lf 122610245066955)) (node (node (lf 47830836387863) (lf 208915598770268) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 1736788) (lf 11745452199) (lf 11745452199)) (lf 15637979273) (lf 123710025179297)) (node (node (lf 4093911069) (lf 3277077) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542169) (lf 136354743648356) (lf 35737953542169) (lf 35737953542169)) (lf 14966972619) (lf 128108608413863)) (node (node (lf 11476967587) (lf 3293515) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 52232641470535) (lf 1071986469458690250))) (node (node (node (lf 148439304618014) (lf 141303419363537) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831877675) (lf 3473789) (lf 58827831877675) (lf 58827831877675)) (lf 8338874188302428700867) (lf 68725718605853)) (node (node (lf 48930482233365) (lf 7382745150) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030849709) (lf 126456320278586) (lf 132503030849709) (lf 132503030849709)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 6375612447) (lf 3227941) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 132506252353743) (lf 57731273498665)) (node (node (lf 10773348923201055662114) (lf 3408215) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298023808194401697948) (lf 9076798002144061571222) (lf 68727060930637))) (node (node (node (lf 14161191059) (lf 811059) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064422562) (lf 131951596797976) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15369609413) (lf 6510338079)) (node (node (lf 101715631349897) (lf 1157561459784024256) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 119860995244116) (lf 3557187603) (lf 3557187603)) (lf 5167996997) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 3375413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584825526706189451290) (lf 102157552558725185994768402) (lf 132506789404841)) (node (node (lf 1368103) (lf 3375457) (lf 1368103) (lf 1368103)) (lf 105565935583390) (lf 12691792317210438565912) (lf 132507057823917))) (node (node (node (lf 99516071190675) (lf 8121024568) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 138549740404776) (lf 12684992677) (lf 12684992677)) (lf 127008023044291) (lf 1008928926708908190)) (node (node (lf 102814874558611) (lf 3178765) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 123159932829786) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 1062977070778040516)) (node (node (lf 106113677893785) (lf 3350935) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 12544200349672429731908) (lf 61030211084363)) (node (node (lf 31339370061863) (lf 3424615) (lf 31339370061863) (lf 31339370061863)) (lf 141300197744817) (lf 16711885013) (lf 7584210991)))) (node (node (node (node (lf 11275534473) (lf 62129856946281) (lf 11275534473) (lf 11275534473)) (node (lf 101716168319113) (lf 3424627) (lf 101716168319113) (lf 101716168319113)) (lf 5033746499) (lf 122060489244874)) (node (node (lf 87421443301523) (lf 1711436585126035516) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 1867876) (lf 16040452263) (lf 16040452263)) (lf 1044949476048404616) (lf 141302345375905)) (node (node (lf 6241624093) (lf 3408153) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119897) (lf 136354877866086) (lf 66524279119897) (lf 66524279119897)) (lf 16040845519) (lf 135805726941351)) (node (node (lf 12013854883) (lf 3211601) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 12617969311018801217558) (lf 1071985919098699946))) (node (node (node (lf 13825851550) (lf 141303419347153) (lf 13825851550) (lf 13825851550)) (node (lf 102816082665643) (lf 92369177608216) (lf 102816082665643) (lf 102816082665643)) (lf 55531042021443) (lf 68725987057741)) (node (node (lf 84628054252200188107194376) (lf 141304224751809) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751766697) (lf 138550948364346) (lf 106114751766697) (lf 106114751766697)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 4228112407) (lf 3309863) (lf 4228112407) (lf 4228112407)) (lf 864792845361676440) (lf 16175079633) (lf 66528037642341)) (node (node (lf 99517413499043) (lf 3539287) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 1777753) (lf 110016382146554406048989228))) (node (node (node (lf 12013756563) (lf 2023635) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 1376296) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 6376054863)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170915) (lf 128657088397396) (lf 12148170915) (lf 12148170915)) (lf 6241787981) (lf 13134568226422340206628)) (node (node (lf 35736342732825) (lf 3506485) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 14295916691) (lf 136905372803301)) (node (node (lf 1324114368627269666) (lf 3514795) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738356260921) (lf 14564384981) (lf 139104127590573))) (node (node (node (lf 117110136283283) (lf 141303956299993) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 14564253893) (lf 53332690051161)) (node (node (lf 120407194820755) (lf 3293453) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517816152213) (lf 131956025983066) (lf 99517816152213) (lf 99517816152213)) (lf 7449747535) (lf 1062977070777794724)) (node (node (lf 864779649745649816) (lf 3522881) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570860077) (lf 119311307530389) (lf 58830516477995)) (node (node (lf 57728185999397) (lf 3359083) (lf 57728185999397) (lf 57728185999397)) (lf 141300197728441) (lf 15101272217) (lf 7449927759))))) (node (node (node (node (node (lf 548883) (lf 132507192090799) (lf 548883) (lf 548883)) (node (lf 89464347826477860678582280) (lf 3342701) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197695649) (lf 52233044189259)) (node (node (lf 810733705035423890) (lf 1153058410315186392) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (lf 14027382921) (lf 12986944728738600517712)) (node (node (lf 981886983952629915) (lf 3260687) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571364) (lf 128657893703776) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449731143) (lf 61029808365607)) (node (node (lf 1335331) (lf 3162439) (lf 1335331) (lf 1335331)) (lf 68723839311917) (lf 118761551708308) (lf 131407546245323))) (node (node (node (lf 1417373) (lf 13577312605488510992432) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 3449251) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 53332555817045)) (node (node (lf 117657945956498) (lf 16980476092) (lf 117657945956498) (lf 117657945956498)) (node (lf 62125695672361) (lf 2064508) (lf 62125695672361) (lf 62125695672361)) (lf 50032947060803) (lf 9445746397715736690848)) (node (node (lf 12684894365) (lf 3195163) (lf 12684894365) (lf 12684894365)) (node (lf 11511308769138242289688) (lf 136355548954736) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 62128917192781) (lf 8781695141208057757862)) (node (node (lf 29139809902627) (lf 3375445) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472885) (lf 135804250415255) (lf 59930565189709))) (node (node (node (lf 1812127763) (lf 9445818464107210014928) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 116558433779736) (lf 102816082649251) (lf 102816082649251)) (lf 13758931139) (lf 1826911)) (node (node (lf 119307817394327) (lf 141303956250817) (lf 119307817394327) (lf 119307817394327)) (node (lf 1080961229026328744) (lf 125357211287616) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 129207314768067) (lf 15369789603)) (node (node (lf 14966595743) (lf 3195179) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 5704933443) (lf 13282196226605860044840)) (node (node (lf 125906229469349) (lf 3391835) (lf 125906229469349) (lf 125906229469349)) (lf 4362592287) (lf 53332287348761) (lf 139104127639781))) (node (node (node (lf 29139004465171) (lf 135255098540210) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686315) (lf 119858042454056) (lf 11879686315) (lf 11879686315)) (lf 13893165251) (lf 123710025195679)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 128108474425541)) (node (node (lf 10625756950164884652056) (lf 3391803) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 855787295844221098) (lf 14698569875) (lf 15638241449)) (node (node (lf 95668787273890) (lf 3375461) (lf 95668787273890) (lf 95668787273890)) (lf 11806208975238511067168) (lf 123709622509721) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597587) (lf 131407411994799) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 3408241) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545760) (lf 12765570287955625001034)) (node (node (lf 954862087519273109) (lf 9445854497302006923448) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702695) (lf 138550545711156) (lf 11879702695) (lf 11879702695)) (lf 14564335813) (lf 12986944727638820388896)) (node (node (lf 1946378261) (lf 3178773) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 126459138850916) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966989007) (lf 135805726957799)) (node (node (lf 6644097059) (lf 3162443) (lf 6644097059) (lf 6644097059)) (lf 95507501207548606221221916) (lf 1761367) (lf 131407411962059))) (node (node (node (lf 385055) (lf 132507192107217) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 3391869) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161600707) (lf 51133398294605)) (node (node (lf 18143619768341) (lf 901182) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124826914795126824) (lf 119859250413626) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 58829979607107) (lf 7181475939)) (node (node (lf 2214846491) (lf 3211553) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 132505178595533) (lf 1908841)) (node (node (lf 55528357437477) (lf 3490133) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 135804116066455) (lf 68727060930661))) (node (node (node (lf 10134659219) (lf 9445818464106941382832) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 125354526933016) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 6510338135)) (node (node (lf 119307817394325) (lf 1157563659344281792) (lf 119307817394325) (lf 119307817394325)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (lf 1053962173398212802) (lf 15772442819)) (node (node (lf 12819095703) (lf 3178801) (lf 12819095703) (lf 12819095703)) (lf 34638576115739) (lf 5839151123) (lf 128108608659625)) (node (node (lf 1026919682362613922) (lf 3342685) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115691405487) (lf 66526426865689) (lf 139104127639725))) (node (node (node (lf 46732801187861) (lf 136356019618006) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 128654135607336) (lf 11879686309) (lf 11879686309)) (lf 15503843527) (lf 122610245099679)) (node (node (lf 87421711769747) (lf 3211529) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782356) (lf 131955757547606) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 130307766132901)) (node (node (lf 106113677910169) (lf 3277117) (lf 106113677910169) (lf 106113677910169)) (lf 855786745484361882) (lf 51132995624981) (lf 16712016041)) (node (node (lf 1384489) (lf 3506533) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 15101272277) (lf 7584211051)))) (node (node (node (node (lf 17716936713) (lf 1080995317645164718) (lf 17716936713) (lf 17716936713)) (node (lf 128105521160359) (lf 3506545) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 122610245066907)) (node (node (lf 1252017190694215698) (lf 208915598770236) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819226795) (lf 1753174) (lf 12819226795) (lf 12819226795)) (lf 15638143185) (lf 141302345490641)) (node (node (lf 6241394717) (lf 3162391) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023605) (lf 138553766936676) (lf 66524816023605) (lf 66524816023605)) (lf 16040714443) (lf 131407143526599)) (node (node (lf 12013838499) (lf 3342667) (lf 12013838499) (lf 12013838499)) (lf 139101174472891) (lf 52232641470487) (lf 1071986469458690218))) (node (node (node (lf 1433759) (lf 141303419363505) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 3506557) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 53332555767885)) (node (node (lf 84628054144109948558278664) (lf 7382745150) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106114751783081) (lf 128655343566906) (lf 106114751783081) (lf 106114751783081)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 2080595991) (lf 3309861) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 15101206733) (lf 66528037642343)) (node (node (lf 95119098552483) (lf 3424599) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 9076770979996205891734) (lf 68727060930605))) (node (node (node (lf 10403111059) (lf 679987) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 136349643374616) (lf 3020251173) (lf 3020251173)) (lf 15369674949) (lf 6376087639)) (node (node (lf 6789122479188201341064) (lf 3162371) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 123159530176596) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 59930430972003)) (node (node (lf 1318945) (lf 3391797) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 14430150867) (lf 16712016103)) (node (node (lf 56627600613411) (lf 3408225) (lf 56627600613411) (lf 56627600613411)) (lf 105565935485086) (lf 12691900403601495457816) (lf 139104396091597))) (node (node (node (lf 117108257235091) (lf 8120893496) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 1474612) (lf 15906218149) (lf 15906218149)) (lf 127008023109831) (lf 1008928926440472734)) (node (node (lf 120407060603027) (lf 3195149) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973740181) (lf 125358956118106) (lf 101716973740181) (lf 101716973740181)) (lf 5436465227) (lf 1062977070778040484)) (node (node (lf 123705863938201) (lf 3375425) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 12544200349672429731860) (lf 59930565173291)) (node (node (lf 31339370061861) (lf 3457383) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744801) (lf 14564368537) (lf 7449960551)))) (node (node (node (node (lf 368669) (lf 62129856946257) (lf 368669) (lf 368669)) (node (lf 128104447385737) (lf 3473779) (lf 128104447385737) (lf 128104447385737)) (lf 5570617411) (lf 122060489244826)) (node (node (lf 118207768879251) (lf 141304224653501) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 1884262) (lf 16040583343) (lf 16040583343)) (lf 1044953874094915720) (lf 1153045214564909264)) (node (node (lf 10805813403) (lf 3424537) (lf 10805813403) (lf 10805813403)) (node (lf 35737953443865) (lf 138553901154406) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 131407143297191)) (node (node (lf 15235080355) (lf 3244369) (lf 15235080355) (lf 15235080355)) (lf 139100906021037) (lf 119311441748167) (lf 1941613))) (node (node (node (lf 1204243) (lf 141303419347121) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 98966247473176) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 141304224686305) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 116561118134336) (lf 132503030833321) (lf 132503030833321)) (lf 129207314784459) (lf 106993846205060452603936802)) (node (node (lf 6375858207) (lf 3326247) (lf 6375858207) (lf 6375858207)) (lf 1116998273120764072) (lf 1080987069898670284) (lf 62129454227497)) (node (node (lf 125905692565667) (lf 3178841) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244527) (lf 53332287348821) (lf 132507057873125))) (node (node (node (lf 14161240211) (lf 2023603) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 102265856147496) (lf 7315267629) (lf 7315267629)) (lf 56630687883331) (lf 6376054815)) (node (node (lf 7969822190145161576584) (lf 3227907) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12148170899) (lf 131955623329876) (lf 12148170899) (lf 12148170899)) (lf 7315529805) (lf 13134550210374361710628)) (node (node (lf 53328528777241) (lf 3522869) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 14698602707) (lf 16175145189)) (node (node (lf 96218610196643) (lf 3539297) (lf 96218610196643) (lf 96218610196643)) (lf 35738356228129) (lf 136903762043093) (lf 9298240007368016167116))) (node (node (node (lf 99516339658901) (lf 141303956299961) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 117659824472116) (lf 4228259887) (lf 4228259887)) (lf 15637995717) (lf 53332690051153)) (node (node (lf 120409073901723) (lf 3326221) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447589) (lf 136354072559706) (lf 103916265447589) (lf 103916265447589)) (lf 5302214727) (lf 1892455)) (node (node (lf 1008894837821505688) (lf 3547567) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860061) (lf 117112149942421) (lf 13355938164705535475786)) (node (node (lf 57727112224777) (lf 3391851) (lf 57727112224777) (lf 57727112224777)) (lf 106115557105825) (lf 136904298930329) (lf 7449927727))))) (node (node (node (node (node (lf 548899) (lf 132507192058063) (lf 548899) (lf 548899)) (node (lf 89464347826477860678565896) (lf 3285391) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197630113) (lf 52233044189211)) (node (node (lf 954848893111279762) (lf 1153058410315186360) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468967) (lf 128654940913716) (lf 7449468967) (lf 7449468967)) (lf 15638143175) (lf 12986944728738600517664)) (node (node (lf 981886983818403986) (lf 3293455) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163571348) (lf 131956428636256) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449862223) (lf 13208364209916567371846)) (node (node (lf 2885984291) (lf 3211591) (lf 2885984291) (lf 2885984291)) (lf 68723839311901) (lf 972894631594852500) (lf 131407546245291))) (node (node (node (lf 1679517) (lf 13577312605488510795824) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 3187075) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161584323) (lf 53332555817037)) (node (node (lf 117658348617879) (lf 140754468831420) (lf 117658348617879) (lf 117658348617879)) (node (lf 62126769446957) (lf 105565599039546) (lf 62126769446957) (lf 62126769446957)) (lf 58829040083011) (lf 1153045214162190496)) (node (node (lf 12684861589) (lf 3244315) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703145) (lf 138554572243056) (lf 106115288703145) (lf 106115288703145)) (lf 1513262256791076940) (lf 9076843046387410583718)) (node (node (lf 55528088969251) (lf 3391829) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472877) (lf 135804653068487) (lf 59930565189677))) (node (node (node (lf 3422773267) (lf 9445818464107210014896) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 117657945423896) (lf 129204361715875) (lf 129204361715875)) (lf 14295802051) (lf 53332690034775)) (node (node (lf 101715094462601) (lf 141303956119745) (lf 101715094462601) (lf 101715094462601)) (node (lf 1080969475564880044) (lf 126456722931776) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 981897982156300482) (lf 15772475619)) (node (node (lf 10671579287) (lf 3244331) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 5704933395) (lf 132506789404901)) (node (node (lf 125906229502117) (lf 3440987) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 66526426882073) (lf 130307900350669))) (node (node (node (lf 46732801122323) (lf 16712130791) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 123156577386536) (lf 11611234469) (lf 11611234469)) (lf 14430036163) (lf 123710025162959)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 125358687682646) (lf 33538661834789) (lf 33538661834789)) (lf 13758980293) (lf 130307497681061)) (node (node (lf 10625756967207516225564) (lf 3440955) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 855787295844221082) (lf 8043744303020015894674) (lf 16712081641)) (node (node (lf 126455112851618) (lf 3391845) (lf 126455112851618) (lf 126455112851618)) (lf 11806208974138999439392) (lf 16711885015) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597603) (lf 1080995317913796814) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 3441009) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 12765570287955625000986)) (node (node (lf 1237015) (lf 1153058409375531192) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 1523770) (lf 12819243183) (lf 12819243183)) (lf 15638077637) (lf 123710025179345)) (node (node (lf 6241361947) (lf 3195157) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 128658162139236) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 131407277777063)) (node (node (lf 6644129827) (lf 3195211) (lf 6644129827) (lf 6644129827)) (lf 106115557187765) (lf 52232775721043) (lf 131407411765419))) (node (node (node (lf 647199) (lf 141303419363561) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 3416479) (lf 1400875) (lf 1400875)) (lf 15235342531) (lf 68725718605909)) (node (node (lf 18143619751945) (lf 770110) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124835161333678124) (lf 123157785346106) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 12175256455500821782594) (lf 6778806339)) (node (node (lf 2214846487) (lf 3277089) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 15101206735) (lf 62129454243941)) (node (node (lf 55528894308389) (lf 3539285) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 9076798002144061571270) (lf 62129722662989))) (node (node (node (lf 10403094675) (lf 9445818463007429755056) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 126454038577176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 53332690001951)) (node (node (lf 101715094446217) (lf 1157563659344150720) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959857203) (lf 138551351017536) (lf 3959857203) (lf 3959857203)) (lf 1679437) (lf 15772442787)) (node (node (lf 14966579351) (lf 3211569) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051498) (lf 6107586627) (lf 136905372803303)) (node (node (lf 1026919682631049378) (lf 3318163) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691405471) (lf 66526963769369) (lf 139104396091621))) (node (node (node (lf 10182981046451145187346) (lf 2039929) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685025453) (lf 131952670539816) (lf 12685025453) (lf 12685025453)) (lf 15503909063) (lf 1008928926708973774)) (node (node (lf 102815008792731) (lf 3227913) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363446580124630417428) (lf 136353804124246) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480325) (lf 128108474179749)) (node (node (lf 123705863954585) (lf 3277119) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 51133264076869) (lf 9150666052579048063144)) (node (node (lf 31338833174565) (lf 3359079) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744825) (lf 136904298930389) (lf 7584211047)))) (node (node (node (node (lf 17717067785) (lf 1076488969238724782) (lf 17717067785) (lf 17717067785)) (node (lf 97318121808009) (lf 3359091) (lf 97318121808009) (lf 97318121808009)) (lf 5033730115) (lf 122610245001371)) (node (node (lf 10256777031044749778962) (lf 208915598639164) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040452267) (lf 1785946) (lf 16040452267) (lf 16040452267)) (lf 1044953874766020804) (lf 123710025113761)) (node (node (lf 4093878293) (lf 3227927) (lf 4093878293) (lf 4093878293)) (node (lf 31339638497305) (lf 128658296356966) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 127008828350631)) (node (node (lf 15235063971) (lf 3457357) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 12617996333166656897094) (lf 1071986469458493610))) (node (node (node (lf 1695903) (lf 141303419347177) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 3539325) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 68725987057749)) (node (node (lf 84628054252200188107210772) (lf 141304224751857) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030849705) (lf 131953878499386) (lf 132503030849705) (lf 132503030849705)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 4228112411) (lf 3211559) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 16174948557) (lf 62129454243881)) (node (node (lf 99517145063587) (lf 3473751) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 9076798002144061472918) (lf 68726792429645))) (node (node (node (lf 12013723795) (lf 203416228479026) (lf 12013723795) (lf 12013723795)) (node (lf 4094009387) (lf 138548666662936) (lf 4094009387) (lf 4094009387)) (lf 125908377247941) (lf 6376087631)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840787) (lf 125358553464916) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 59930162520101)) (node (node (lf 35736342749209) (lf 3424565) (lf 35736342749209) (lf 35736342749209)) (lf 103916399648939) (lf 14698586323) (lf 136904835915945)) (node (node (lf 56628003282983) (lf 3440993) (lf 56628003282983) (lf 56628003282983)) (lf 105015844126878) (lf 12691900407449987498008) (lf 139104396091565))) (node (node (node (lf 99516339626131) (lf 66527433523256) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 1035945575865442498) (lf 1004422578034032798)) (node (node (lf 120409073885339) (lf 3244301) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996995749) (lf 126458467762266) (lf 103915996995749) (lf 103915996995749)) (lf 5436465223) (lf 1044961022799544484)) (node (node (lf 123708011454621) (lf 3408193) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504349) (lf 12544182333624451366932) (lf 61030076801099)) (node (node (lf 26940786647049) (lf 3178857) (lf 26940786647049) (lf 26940786647049)) (lf 106115557171377) (lf 136903762026649) (lf 7449960527)))) (node (node (node (node (lf 630813) (lf 62129856946225) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 3506547) (lf 101716705222793) (lf 101716705222793)) (lf 6644359235) (lf 122060489179290)) (node (node (lf 118208171548823) (lf 17181941996) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 1917034) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874766020744) (lf 1013431976446263456)) (node (node (lf 10537361557) (lf 3490073) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023593) (lf 131957099724906) (lf 66524816023593) (lf 66524816023593)) (lf 1712209) (lf 135805189808295)) (node (node (lf 15235113123) (lf 3342673) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 122610110881991) (lf 62129722712165))) (node (node (node (lf 1543675923) (lf 132507057660081) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 1245208) (lf 102815948431523) (lf 102815948431523)) (lf 1459212463857246274) (lf 68725718556749)) (node (node (lf 84122774184073) (lf 141304224686273) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607917) (lf 117660629778496) (lf 132504104607917) (lf 132504104607917)) (lf 120410416439491) (lf 15504023779)) (node (node (lf 10805829787) (lf 3424553) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764056) (lf 1728595) (lf 66527500738601)) (node (node (lf 125906229436579) (lf 3227993) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244511) (lf 66526426882133) (lf 139104396091627))) (node (node (node (lf 7748434236364146507923) (lf 1859795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 105564391079976) (lf 4094009381) (lf 4094009381)) (lf 56630687948871) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161560200) (lf 3326211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 136353669906516) (lf 12550824099) (lf 12550824099)) (lf 6241755205) (lf 13134568224772871192612)) (node (node (lf 53330676293661) (lf 3227961) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 14430134467) (lf 132506789388457)) (node (node (lf 127004935774371) (lf 3195235) (lf 127004935774371) (lf 127004935774371)) (lf 35738222010401) (lf 119311441764505) (lf 9298240007368016167084))) (node (node (node (lf 117108525703317) (lf 136905775325369) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 119858847760436) (lf 7449485359) (lf 7449485359)) (lf 13356277897) (lf 53332690051105)) (node (node (lf 120409073868947) (lf 3162383) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 138553095848026) (lf 103916265447573) (lf 103916265447573)) (lf 6375989323) (lf 61029942616163)) (node (node (lf 1008911880453079196) (lf 3178821) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738221977645) (lf 119311307415701) (lf 13355938164705535475754)) (node (node (lf 89462576903014139050622984) (lf 3441003) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728433) (lf 16711884953) (lf 110620845065368920025317422))))) (node (node (node (node (node (lf 141841429446674) (lf 132507192058031) (lf 141841429446674) (lf 141841429446674)) (node (lf 97318121824421) (lf 3309935) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 51133398278171)) (node (node (lf 954862087250813074) (lf 1153058410315055288) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449600047) (lf 131953475846196) (lf 7449600047) (lf 7449600047)) (lf 14564253833) (lf 12986944728738600452128)) (node (node (lf 1286173) (lf 3326223) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 136354475212896) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027448523) (lf 13208364209916567371814)) (node (node (lf 6644080675) (lf 3227975) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 117112082825364) (lf 130307900334251))) (node (node (node (lf 1679533) (lf 13577312605488242360368) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 3219847) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235326147) (lf 68725987057755)) (node (node (lf 117658348609682) (lf 7449862207) (lf 117658348609682) (lf 117658348609682)) (node (lf 62126769446953) (lf 116560715481146) (lf 62126769446953) (lf 62126769446953)) (lf 58829979623499) (lf 1859683)) (node (node (lf 846764701413228692) (lf 3277083) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115288703129) (lf 138555109113976) (lf 106115288703129) (lf 106115288703129)) (lf 1513271052884099148) (lf 9076870068535266164902)) (node (node (lf 55528894275619) (lf 3424597) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472861) (lf 122609976533143) (lf 68726792478797))) (node (node (node (lf 5570256915) (lf 8892402629997261095088) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 119856968712216) (lf 129205167055019) (lf 129205167055019)) (lf 15369543875) (lf 6510338139)) (node (node (lf 88520954912905) (lf 141303419248833) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080969475564880040) (lf 128655746220096) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1053955576194228418) (lf 15504007363)) (node (node (lf 12819095707) (lf 3260715) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 6107619411) (lf 136904835916005)) (node (node (lf 810742502202319010) (lf 3490139) (lf 810742502202319010) (lf 810742502202319010)) (lf 4228341791) (lf 66526963769429) (lf 130307900350637))) (node (node (node (lf 29139004497941) (lf 16712130775) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 125355600674856) (lf 12684992683) (lf 12684992683)) (lf 15503777987) (lf 123710025162911)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286613) (lf 126458199326806) (lf 33538930286613) (lf 33538930286613)) (lf 15906480331) (lf 125909316706469)) (node (node (lf 106113677910173) (lf 3506491) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844155546) (lf 1744981) (lf 136905372803241)) (node (node (lf 126455515512999) (lf 3424613) (lf 126455515512999) (lf 126455515512999)) (lf 106115691421881) (lf 14564384921) (lf 1957999)))) (node (node (node (node (lf 13020446866) (lf 1080995317913796782) (lf 13020446866) (lf 13020446866)) (node (lf 101716705222823) (lf 3457393) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933327044768) (lf 12765570287405265141786)) (node (node (lf 47830433718291) (lf 2072701) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 1572928) (lf 16040468655) (lf 16040468655)) (lf 15638143173) (lf 141302345490649)) (node (node (lf 2214830101) (lf 3227925) (lf 2214830101) (lf 2214830101)) (node (lf 35737953542185) (lf 131956697071716) (lf 35737953542185) (lf 35737953542185)) (lf 13893198023) (lf 135805324288167)) (node (node (lf 11208532131) (lf 3260747) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 52232775721031) (lf 129207851638955))) (node (node (node (lf 647215) (lf 132507192074417) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 3441021) (lf 32438613270563) (lf 32438613270563)) (lf 14161633475) (lf 68725718605901)) (node (node (lf 31338296188949) (lf 7382745150) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751783085) (lf 125356808634426) (lf 106114751783085) (lf 106114751783085)) (lf 12175328513094859710530) (lf 6778806307)) (node (node (lf 4228128799) (lf 3195173) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 16174948559) (lf 66527500755045)) (node (node (lf 55528894341157) (lf 3359063) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 8191327264458147414166) (lf 62129722662957))) (node (node (node (lf 12013707411) (lf 811091) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 128653061865496) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14295867589) (lf 6510338127)) (node (node (lf 119309428007061) (lf 1157563658807279808) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 117661971955796) (lf 3557187619) (lf 3557187619)) (lf 5436448843) (lf 8634112179769926238370)) (node (node (lf 14966841503) (lf 3309873) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051482) (lf 6107586579) (lf 16175145191)) (node (node (lf 1026919682631073957) (lf 3342687) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 105565935583406) (lf 12691900407449987498068) (lf 132507057823949))) (node (node (node (lf 86321931657363) (lf 8121024600) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 136350717116456) (lf 15906250925) (lf 15906250925)) (lf 127007486173379) (lf 1008928926708973726)) (node (node (lf 120407194837147) (lf 3293449) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 138552827412566) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1062963875027697860) (lf 130307497435301)) (node (node (lf 123708011454623) (lf 3309887) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026805) (lf 51133264076821) (lf 1925227)) (node (node (lf 57727112241189) (lf 3408231) (lf 57727112241189) (lf 57727112241189)) (lf 106115691323553) (lf 123709622493337) (lf 7584211023)))) (node (node (node (node (lf 11342651529) (lf 1974385) (lf 11342651529) (lf 11342651529)) (node (lf 128104984289445) (lf 3391859) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 120410684874907)) (node (node (lf 1252047977422446610) (lf 1711436585126035516) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819226791) (lf 1835104) (lf 12819226791) (lf 12819226791)) (lf 972891882010476680) (lf 141302345490593)) (node (node (lf 6241361941) (lf 3277079) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119913) (lf 131956831289446) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 135805726941383)) (node (node (lf 11476983971) (lf 3178833) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 12617996333166656897046) (lf 1062978719843958954))) (node (node (node (lf 1695919) (lf 132507057856721) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 3383707) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505150531) (lf 53332555767837)) (node (node (lf 84628054252200188107210760) (lf 141304224751841) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607919) (lf 136351925076026) (lf 132504104607919) (lf 132504104607919)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 6375596059) (lf 3227943) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 132506252353741) (lf 66527500754985)) (node (node (lf 125905424130211) (lf 3490135) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 9076798001593970114710) (lf 68726792429613))) (node (node (node (lf 14161207443) (lf 2023651) (lf 14161207443) (lf 14161207443)) (node (lf 7315234859) (lf 98967321215016) (lf 7315234859) (lf 7315234859)) (lf 1026937276964839618) (lf 6376087583)) (node (node (lf 7969822190145161576596) (lf 3195139) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 13134568226422340206660)) (node (node (lf 53330676293663) (lf 3473717) (lf 53330676293663) (lf 53330676293663)) (lf 103916399648923) (lf 14295916739) (lf 15638257833)) (node (node (lf 1324083581899038754) (lf 3490145) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1581121) (lf 123709622509781) (lf 139104127590605))) (node (node (node (lf 117108525670547) (lf 141303956300009) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 105565196386356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027382981) (lf 1843297)) (node (node (lf 102815008776339) (lf 3260685) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996995733) (lf 128657491050586) (lf 103915996995733) (lf 103915996995733)) (lf 6376005711) (lf 1062975421309026468)) (node (node (lf 123708011454617) (lf 3440961) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860085) (lf 12544200348022960848916) (lf 61030076801067)) (node (node (lf 57727649128485) (lf 3309929) (lf 57727649128485) (lf 57727649128485)) (lf 106115557171361) (lf 16711950553) (lf 7449960495)))) (node (node (node (node (lf 630829) (lf 62129856913489) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 3539315) (lf 128105521225897) (lf 128105521225897)) (lf 6644392003) (lf 120410617757850)) (node (node (lf 118208171532435) (lf 140754468831420) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 1966192) (lf 1450033) (lf 1450033)) (lf 1044953874766004360) (lf 1153045214564909216)) (node (node (lf 12684861595) (lf 3522841) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023577) (lf 136355146301546) (lf 66524816023577) (lf 66524816023577)) (lf 53331750412365) (lf 9076870068535266394310)) (node (node (lf 8338730055520019054755) (lf 3227987) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138605) (lf 135804653084887) (lf 68727060930667))) (node (node (node (lf 1812111379) (lf 141303419314353) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 102264782405656) (lf 129204227498147) (lf 129204227498147)) (lf 1459221259950268482) (lf 68725718556701)) (node (node (lf 101715094462613) (lf 141304224555201) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607913) (lf 119859653066816) (lf 132504104607913) (lf 132504104607913)) (lf 129206509461699) (lf 15772459235)) (node (node (lf 10805829783) (lf 3457321) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 5839167571) (lf 66528037642281)) (node (node (lf 99517413531813) (lf 3277145) (lf 99517413531813) (lf 99517413531813)) (lf 4362592315) (lf 48934106603545) (lf 132507057873101))) (node (node (node (lf 1220629) (lf 1859763) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 1468220762757849154) (lf 123710025195735)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 138552693194836) (lf 12550824083) (lf 12550824083)) (lf 7315628109) (lf 13134568226422339960868)) (node (node (lf 53330676293657) (lf 3277113) (lf 53330676293657) (lf 53330676293657)) (lf 102816351084699) (lf 14430134419) (lf 16712016101)) (node (node (lf 127005338443943) (lf 3309923) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568176) (lf 15101272279) (lf 8855504637150434525356))) (node (node (node (lf 117110136316053) (lf 141303956185273) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (lf 14564335815) (lf 53332690018385)) (node (node (lf 837756402579759250) (lf 3211535) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973625493) (lf 125359358771296) (lf 101716973625493) (lf 101716973625493)) (lf 7449731147) (lf 61029942616135)) (node (node (lf 1008911880453079192) (lf 3195205) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35738221977629) (lf 118761551708356) (lf 13355929156955920744490)) (node (node (lf 89464347826477860678582308) (lf 3457387) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728417) (lf 9150593986187843240088) (lf 132507192090855))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x345e63f88969a2b3424470c8e113cd344e397886e9a231cf44374d0f8c6a2242686c8bb11491e8e35587a308761b5a685c74d116a2212684c7a11125341e45487e70e3d2e0e355879d0e721b5a46bca2711ad236646c843917052dc65b880309a0b1e043be84d50959340e03382ea987301a461c4d018fe61c1a67fc313059a0dbc1744cfd8a7e192c2ca4cfb8eae1c7a478c8f1004133e61dc88aa99ef0c4c4394cf58a7e33ce034857299e316e44374cef863221ca46ac3b906c5234e46a88d2969b2d344d34ced87022252675c06905d533a636b8c35969a279a503c55b18691ff601887fd120a27345034ce7877e22ba4c5ca2513150ec621184e508ad0ebe1d88023075d1f5645e87d499cb1aa43558b190ffe2c7a641c5371905338e02a80a097f30e9c5fc4ce189d613a43784cdf900e07843904cdd99ba1f5c44e4cdd98662272658c4731961336e434800d08e21c7c66cc725100e078a66bc5e50bee2b8a66ac8071095334644e87d70fb23342669c6bd0de91f5644e87d50fa633460148ccf874e2282666c5130a0e212a665c33102ee036a664c5f90d45331e1d18304998b11ac38f4c198bba3062661c71f1983190c65f4ba9900e2ea265fc7e7115132f615f84089977111c37a4cb9909a0a3c4214cb7836a32d60ed8226996711ac658c8050e3d32be3cd86f0995b005c06d4cab88a61622654c32f110d329e3f688b2994b17f44444ca3877e312a4d9ca23136532862fe888c97032e042ca49af946e26ba64fcbbb13c525b601883c9120628144b64c9d83861d743794c9b8bd6160a64cc1c30eba1afc3dd86f29227244c512892898d313dc6344c9788da1272604c3251811325616b838d0605273e19282bf080d241e4e788df8062237c4834c9386ee0d3a648c64b18e531862ad8c60934b269451689d2991f03f41b54c8d8f9e00a2645c3a3114124f6511893c99131dac4444c8799022252642c4530de1320e3e7884c98bf1f4c62f4c8191c2255263fc8e1134d31f63f686a90e0931ee35487ed0e5a1c1a63cc7fb115531de236871e98eb191c639c7ed115131c614b803898df1d344414c6d92a625d2635c68918d313e44544c678ff222a2632c329110d254e516895298c7177c2d84c618cbe16c24f2ca2d13c9317e3ea8028923b276448e4c5d90ce2ed262dc7651105316622986f498af1fcc3844c55889e15fa490ca251241314e0a783d298a322b428288aa989f00c407488ff1247289c4914c4d8772312e32588ac9893130c30f4c47877222b2622c7ef1151310e15f840e98830e641b24c3f8ca622b261ec7f1115530ee22a8028987314fc2ba493f86e22252471c8e3127d30de42a8951146e285261ac66909821882224c4490afd30ce3ec8028986311942d94c2f8eaa30b6199888498571fe432788a89853190c4544c27945a28aa612c8670bc2308e46288829843176c4434c1f8ff622ca60ecbb50bb614542d94c1b8652221260cc5530b65305e2f28882982b20644484c138ed62fb2608c76b17d5303e32388ac981b300c38f4c0b8c8622b2604c2bf0821301e2aa861a980b1c84601c7e711553006261862097ff22e45fec76b1109256e473895a97f717845e14bf9874a00a2472c8e513552fde45c888693d327a450889a897eb0bb45f9c9ab17e327644ac4bef945a26925f6c8670bca22225f5c32d11112fa65c2895697cf1ac45f2c7f30e092f8e3f688aa97c3111c0074bdf8c4e22525eec6a90db52f6e2f68882926f288449b4961869a23a6474896097b3165428188a897af11b45e24bd58eb6114c24f4bd38e8e220a5e8c5f111052f3e3f388b2979b0ca45e5c8c311092f262368724978f24044c3ca21130d2f162a985d90b652f0e4608882978321a423687530bca1c9442e85b2977f249c4a3ca05128d2ef6166837705d12eee51b89ec97731aa436c4bb7873e00a25dac5530bb616c25d9c6f50de613b43e880289763145c5cf4baf84921e625d6c6ab0f3a1df25d5c1dd0eaa1c925d4c80500712e9e4328862974b1aac3d0877a97471aac3d08b590ef62e8651489f9946e27e25cfc29b00712e7635587809737139c13480289733090c1b54b978fd22c025cac4e70c3d2e4e273889c972321841ab861a971f1b0c4314b8d949201a453f49f3942227ca5a8cb51000d2e2e02f857297130d940a7861a970f03f430d4b8591c627a25c0cb81135d2e0e46b8006970323a44d14b63800e06bc5b14b7f873a2d7a5bec2dd16f70b7c0074b798f261e6413a8b7789ce00a25bac5e70b652dce14b819e96e323fc5b7c02111b223ca5b6c7e90e0d234e469800696d71b2c261879696d31b2c5b3c6cd001d2d960038b638042234c51288f096c323f4512899696bf1f2c3e4802896bb0b5c1c6836496b71eac5acc38111252d5e23685ac96ab118c5a9c4bd08612d4601888d7144e23fa5a7c8ff00612d3644888e191c228ba5a5c42708461e425a4c1dd0e492d1e3998870968b1ce44384b43836a0c1a5a0c07f0b092cfe399886e967b070c37a4b3b95061ccc5434b3986262a3a59bca8f166b0c7452c4b3388a615fa598c30d06062a3c1898a72965f2cbc5888b190e5a2c8a597cb2f16161ccc5874b2f8e5e1ce458b4b2d95ca170457f4b2b96562cb456785c115a52cb62e385bd15c52cae56e8aed0b762c1a594c11d0051) (q (ReplayFast.packedGroup 6 0x1aea4c6ca271319250e5138942925f289c497490d944e24324a0ca251281267e511899e938728b450b49c1945a270a4b1ca2d12c5265651b899492f728dc4e0496992f625a248fc97b123d01264ec8048938f27644e349b793b226da270ca1109c1215650f88549343287442a499f943221524caca1510a9242650d88548d77277435d490593c21aea481c9df0d7515464d0855091f7267c2a844e1932a1382024c909009100c6482803091ef240c018402191f6008247ac8f50041237647b8020800f237400348db91b6001a74bc7330e561cdc5368e958386114c37a885d0d821b0c00780790b0d2ebe3668bae9af31cb46bc4c9f8d52327a6b1c0591ac5315e3588c5699430cdc6504de58e923792616c7611859387e19b8e1e98830b5c6204d618e62358266fc6c919bd2eae3648baa9d271d7c5f64e2d84ca38b21e8c86707a138c645c8e309d230ca464a4e09864a38225ebc86917ad371e2728dc69d1f1d844444e8d836a06fc1264e8b84c60b12744c15f06220f82743c027076d3a163f588aa9d07130430c4e8189821e5a73fc529092d39f633486189cf70e4c4504e798c9622c273bc4730e5139d60b884109ce71464285884a9ce3130436288090f2127fe50889fe9cdf11b42ef84949cdb082c24c4e6b802e0372734cc290c31399e0e08028996321a46584e658ca622a263bc86918ed398e3c4861e92ab288c4aa4e618fba211a72fc86910c539360e086f293f728b44fd4c2f8236102a47fc865185d23ce72787f5006223fc51388f31c9a1ea43d380209cbb114437c4e5b82920d9272cc0610169395e3df87c1005139565af889e9ca709041b148fd91fa00c2728c2690499393e31d838911293936449889107120e1c31c80209c9719444564e4980ce0e241754e47822e0baa47cc021139a23e2722c86106c9390e07b800e9c831e7c4494e3f8c4e2b4271ec84509d6212a71dc143081d38e643385e9110d37de6fb88209c6f191c6924e3582ea103246bc8d7000d38ce02f82ea92ff289c4bf4e318726227a650c76b194138be026811d011138b60c881cc9c57005c0694e2995ae2b6c6488ad29c4f06640cb83629c4b217c35f86c3049a0d8a711c7e708b21c7a710ccbf0e41387e00b85fd01b5387631388909c371fb456b4e199a362b4a70bc5330d3938563f988a896c3149c5b080309c27365c5684e1184920d8a707c8590b5d38364338c889c17219c4444e09838632526d1c2df1b45381e32185ac9c0b11942d64e038ab6218a700c13d023605ea6ffc767110928263d58df893db28244f64dfd8a8e2b426fdc8c70a72212a6fcc8231bef224c6138a0a9beb11443784c8d86d60d8c08f8b788fbb1f4464647db8fb6009c3ee4d6380b6358a4c1ca25130537ce39d8d369be322ac6f7c3bf151d37b601280230fbd37ae2aa88a1180e37a630c82751bcf047c5c980289bcb1af45dac46b0e490f460a5814f17690f3e1e88033079d044651789d50c76225408886849bc7196c4564de1852a0932324c6490d1213d42ca4ddf804a009c1d64ddd8b7634d26edc307060604940424dd995660dc45634a17942e21526ebc1b70de537563ac86f89ba709b41d64dd1859a2a326e7c5530bb6160a5f4c1ad17d235826e6c14b0b6d372e30d861d085e131a6e4c6a90d562c5247eca2511f92fa65f482e89b8f108c2634c9f8e0a327c36b4dc5824a317a69fc8551a7e16526e1c0310126240c50289169b830b3417449e98ae227a436d4dbf815634aa6dec7a1112136ee17f86f49b7331fc2b849a79446269a6dbcb4d0ae136d64108a2b1415279e51189e69237288c48d4db3918631926d8c78f0c4135e63d58c7d1af222426cec5d91b3936be2ef86a29b5b01e41824dab8f1e0daa6d4c05901fd369e434800b08e202842db4da58662101a515ca2d1455368e0298364936b165438289f3136931be4328c6e9a8f21946a34da18ea622226cfc1dd0e4136762a9886916ad366e35f88629b331d1c3904a2b945622426cbc6471151283e5088a0e9b2b194c6924d938e921bc26c8c2db10c5363e3ad8c849b1b154c2d64bf18d7a070c3a586f4935726ac5f882ea9b171e746c24d89801200342b24d878eb621326c2c6ab0db1240648080309b071d1437849d793b2275a6c0c79f11212dae5d0877c86bf21842618b6b06be18826bfcd7b0d0935f61bb88949af726bc4e84c2190ce30826bccbbb145135de42887069aeb28d44ad82e8941328dc5044d7390261e426b8c2d706c935be3428d6d912a35ae61389d29ad3037c3064d6580be35926b3c079061134ee2e68d3a86770cec03f83409acb10cc2c24d639a82218a6b0c1ad1771357e2e3886e9abb311c1b24d5b8eca35664338c169aaf32fc3c84d55997e1e626a9c79b0dad2f1e5e380309aa311b43a985e50939353e2e38b3e9a9b17246a5c15f0d09352603482ec93e3288c4f84d478ea6220a6a2c5cb10e5350e1df88ac9a83002400586ce9a7f26c45168a169a7b10b421384989a770c7c4394d3986da22525c0cb811a552f760d68bdc9a6f0a9c4114d358a7e15c2699c19510c534c62b180fe9a5f0cb44424d2d8c961a0a695c53f0ae534a63f58d27877e22aa692c7eb1151348e3ef88a29a430efc60749798d9e218a473c8e712f1347e3f58d1a9a3b1f9c68dc64b1151346629f86350ae6) (ReplayFast.packedGroup 6 0x1d643794f1b9e2e2c0c70a8f1b1601189677b86251e4e3caa79ac2a7061e0f7a797c3351119189677b8f2b0c4a2a5269fc0e900da243c492462594b2328c69f86251e371d1c4328bd08c4b18943588ac51a4a1f5458b4d3f9e3622b2312c547059a159c69f89c3132a268422c89b113a625444e38597115a22a431287e703423ccc7978f351e733cdc3f68b1d1e2e2b2279bcac51e2e2c5279ac7cd08a63752797cd250fe63cbc58b4f338d7a1d1c432871e9e5f1f343ac86f30d7a1f545624e37800e38dc5848a8b164e2bbc7998a709c6f3cbc53f8a7d14f63c7c78b8a850faa38dc5434f2f9dee3cbc795c8ad11520efc55e8f1715d234943f98aeb1e562b9a797cef71e5d3cce18b85c110e53cbe7978a6514de170477c88729e63151c54a4f2f915a0efc797831710e621c45d585c10e561cdc582845316021f3435e86f09e5f22a45658f231a4a1fcc5918b191e571f343a289b78d7a3212003ca990686001c4db8f2b14ae2a2466e8d109e5b0f1c1e28b709e5729647748aa09e473c5c58f4ee9862e3ba24dbcef715262a544db8aa30b723c8c793c5c31e4d3ca66a38ac49e4f0d0c45688a91d8a3c6c51e87f3025a3c964328a9a9e47350c5608f17160622a469287f3160a31bc58049b7952e26dc5394f21915234943f98a870e9a2a0a78fcca314ed3c760728b64936f26dc52c4f199a4a29b24dbc9b7189504b62fa812c936f06b416685470ace3c744ca89a11a7e27444a889b7138e288c2cb862582720f14454850311ee23f4488892d0c4a183434280e11e31189616686290c4a23c41b982ef1b8200f418a806c9e3b2a8c3558f1b9bde3c5c54e4f19868e058418a8dc09e030f144548503178e11824c1c3b9026513d620e84f50ae615c403284d713052aae16689c282673bdc456412d866a221a003cef7000e2ab45538aaf14ea2aac55486230a8216ec0968bef138215c4695860d0c1610e40358065026626bc4e888ad11521a1409784ff050e271678080e6826716542cb8f190266270c07382cf11b62492096caa7155a16ec55585410c4626c44e985950b2e1a0c34288ad115213d4096828711be23dc4c4899d124e3c7430689c5134e15c478d843b0fda149a78ec12d008604240734f1b954e2aac2a08aad0c4615c421c8460800f001c5394f198d521abc27d4007800e2a4278bc89d11423c561d38b5e800f001c54c4983887e25f44c188d30d6a1182788c3c51b85001e54a8a59000e2a4c2dd8a96800f3bdc5498007152d3c265c98431122713b444e40078a820b343118f111362274c2ca85970d061a1427a812d1e120c3c18a89130c1a27144d38007133d244e09680e101ca058448980929e1313d40d685411e2a1ab43578007134626b44bd895b0c1a182c6e080e101ca133c78440078d5e1ab43548d2b00ca001a78ac1ad0a820b344cf89a110aa2714472895b0c1a182c6958a231b820384267806906e63c4e0b088dd12593c463118541059a2fbc4a989c1138615c46958a230c1a182c35486ad0d5e1aac21d806b00d2019407184fb0b2a26bc4e886830d0a13cc4c7c161095e263c49644fb89f6001e230800713113c3e319843b0ae13c3649581609dff1ab477f4f0b94923c145234f0986e62d92783c92902c13c162a086230d061a1463488f7125a0584084810f0c1a15cc781c9a713893c064918b4e9dff1abc5a84efd931a12ba77dcefb063a0c4c52b4efb94ba0c5c53b4ef994b20c5c5394a2386de288a77bcef515e2194c5714ef58c8e192c5704ef384761e52778cb070c4e2bea777c50b0a2a1272776c00f085a16ca775c24919193ba64398871165a1cf453285c114c11486291852116e13b9e245848f108d3b9604083a106093b8e52c832114793b8654e87a115313b7e3ee80291dbb115437b4edb852a0a640cf4ed983c21ca276bc2491cae1e4a76ace570f213b4e22285869da300dc2888ecf8f3228641254ecd8e9e1c7a765c5150a2210c2764c14d01493b1e28a84749a031ac46804ec5951a3b0e6f788ac9d832a7c75fcd2515393af63f4877a9d77052407f4eb99b921e8436b4eb78d561b5a74fce9f163a1e845874eb58a32204c759c0330ce53ac6366866f85b2218a336c66f006a19b2757c82d106a1e42756c5570d96218a755c44f092d34666d38d189d5305340534ea78d8e1c7a5cbcb9716053a9639d873f16213a8e16c8863032a0c0a750ca59063628f274fc79f0f562c3274eca99146e29ca6d3cda715c617145244e9b85b615644314e99858609bc745c2630f25369e2e085cd1489035e03f80d6945b002416d8a2c9a332c1c57685c314a5337653f8a7b0b822a2266dc3770f5628dc63ecc8111252fa63c88a190fc9285e0c88a1697571cfc4384a37835a2ef2516c079144f0c1c1828271039128962f88da094470b341878a21835a0ba250fc4c3086128762f88a1b8ebe222250cc79104d21e6250bc265038d28560d58bb894231cc45f44a058d8e336a4f0c5bb1a31277e45f8cdc93bb15746d349d98e5a31f24e6c865175525c61448e8a804325c4010400792e2001a49dc971127500c64e68030932327344c848ef939a23ba47bca0511ed237650288dc931f28144c748fb944223ea46dca2111b526f651089bc92bb28844ae4931944224c248aca211229243e510890e91db288447646bb944e))) (q (ReplayFast.packedGroup 6 0x3eee18b8aa09f63179c23685b29f57037c30d428584fa0a140ff44358a8610d42b84fa9883a3e9e78c8fa38b8e2a8278cc87315413c066348682883b0b3452c8f19061e0c545478ccf083a190c3258fa31f7a3eac44e441d859a29647dd83151f7a22747d88fa713c626bc45683c71f5216ec29f8595132a1c0420e8f009f53333c3ea8b5f1f521fac5498e3914a13ef60d68fa29f77333c18a889d1152190c3258fa3035a3eae7d389e316be3ea435589950a7a37a27d3c79b199e3e9c36c86ab16be2a727d4cae91c72293a78cca591f523c647d58fbb0c86229c16688a106da37044a888e9069e037c30e8b9317f13eee44e87d5199e2d7c7604fab94b23ea478c82cd1d86190c32588a71f562594450836d069e037c30d855b15253ee62f28d469f5725547d54f19835a3c647d8889c9e3306b476186430c96227478c87c30f9a37a42ad8aeb0fd62ba278ccf1915c93ede3f68ac49f6b03a45df82369f672b0c5f287590fda2b227d8cccf19a21f545af8faf961e1fac5864fad958e1fac5644fa99152190c3258fa91be23e8c1668fab12a222746678b5f1bd214f42ad89950d562ba27d5cdc106da22827d4ca59035a3e8c6f84e39866a38e20fbc82103ee20927d3c73b0e621f545288b171f4b17f46a34fa399a22a627d0c5e5093d3e7e3ac88849f3b150c35b899e9f3701a47448c6d05d53e66366823f0f253e5e29f85969f2b14fc4cf4f93859a0dd47bfc06b05d537ae0038f7f1bd62a8a7c8c2eb02160d3a26ac77d09aa1e027a8c6f50de2063c7a84f8f9246250c11b8351007e03a27c6c943169d3c8e35e87bb1e453e2e22985869f131af4791c7450de537ae6f58f229f0305843434f239f02190c3258acf1e33156c6f44deb8aaa3c646f58317061e2b2c7918de90faa190c7c54deb913a3e243218dea9f133c641a188ad077e3e247c68f6519a23c5c3ea8b0d1a4a2c3a7c6cf230faa3e2e6928b229f13228444e82750aaa2b2c1d681250b0616e44394f87835a1b7a78cc5551bd2190c45683bf14ba3c5c3ea8f1914d53dfe0038aa31efe2a427c2c281189d37a6450889d1bd2186a7c1cd43157534fe01f8d3e9f03350c55d87d515b6349478b8ad89eff0d0c7bd4f7d8a22371a7bdc8a1113a09d42aa8deb1ef204940148b930c3e013475d4f798aaa3dde2f88582800f001c5394f738ffe1c7a003c007152d18963fb88aa868f1d1c3ac8b010fda2c12003c625000e29647b983469eeb18dc3198b6e9e8f0b347a34f7394b20c5c7b8ca911edf171c439434795463d8c1a34f69882e10fa795c8670bd2220c44387470eb20cd457a8af90fda37c2785c45913b10d1e54a8aa1115222b41df83c5078e0b341a18867152215043118f2b068e3cfc2dc85e914963c2c78d89d513a6293c4cf89c10eea182a1a3c6230a820b3418a806914fa268c4d6897b12b618341a382ea9e57219c0d685e5110e0c345fa8f2b14792fd60348bf514f93d2e43385e51c6d3d262a1854511a53cfe4438a8f19e70cd451e4be595861d1c5624a7d8b9233ca312ca971e7e001c3128a81151629f43238be5150a3c5c790cd4314ed2f9652b8be515121cf46b2cef910e1153e2a788da97cb191c7908f6a8c4b3cfc0038be51aca189479b8b1315e62c343238f171a862b0a79bc3171ec918967b186251e6e2c9c7a58b1a9e6f350c7a48d431e6e3d2e2ed8d468c4b2a8c6a18f490df63dac3b286249acb2f945388a6314d6191c78b8d4314b92f9652c8f3f000e2a8c16685531e963da4321864715e62bec35581ad0bb6219c7b585ad110e1cac22c830d1aca27bc5f28f6d9b3a2bd27b5c5db10ce220a7b4cf4b1a86349445487f30bb23da46a38d5b162d3da65658f678faa2c8a7b2c73d10e13d2e2ec8f4b0e561cf439b8b0b1b3a2f5c7a7814d0d8e1b24338800f1dde026c00c4f4b862e21c26b2c9e512a61b6c6b282ec9e7f001c79f8f4b0c863d945328b0714fe0c5c6ce8f6116013d967a58f638c8e2a527b0c73710e13d7e35b854d13853d760b0868a9eb307540e98b509e97001c7a58f59163622a43f687f3164a2c8435f87bb1b1d3d663a48f589e973d2c37d88ad115218941df87f30faa3c6c5634f4b9a863d2a7adc1a118b13d6635e88a90fce31da7abc6bd1e9f36745eb8c770a3205343384f4b9e9622a43f38f4f1eab1af463b4f538dea1bc47a8c273038d3d3e56287d50c493d3615383de9e971d243ad86249e933c8c5654f4786e606a41744f3f800e176c79cc8671c6f1d7c44140e38a9e15340718b5089e7267c305860d1c2a1acc26784f301c2262e257898b11e1189645688a9077e3ce469287f3162d001e0038625154638dc5958f3f15da29847a28a7a9e7f29cc77b8e3716563cfc78d8a95152e3d1c70a8a6b1e8a2c7a7a3c54711521f9c7a386bd1522188c76087cd10861bc428e84330d0626942b84f47963229a47a2c31710e53d0e4eb86829e7f1cac79f8e151e363d064378b1e9e7f1cac3a48f3d90de2c6271bca9314e63c6c77b8e370b72351c79d85bb160638545804f3b95ae385456c4e37952a38dc54b4f2b866a3b1271bcf1b1dee38dc70a8a9c9e371f0c44e4e378a8e3bdc54d8d470bfa3c6c4d88bef147a38dc5484f1b9536151c2ca8459197e3cca71bc0690c4615ca312c0071c6e2a8c5398ef70c4a3c6c6a18ac09e4f) (q (ReplayFast.packedGroup 6 0xb341758f47127a23dc0188901169e24444968939129e27dc4768b6f1f1e01b40b0863900821a2c4cf85210d620ab400980428ef30ddc4aa8dc103460b341758f47077e0f141e38d7d1c9e224c31c855111e22dbc46e8941125624440b0806d008223f44cf864f0da60d444b389d718d51b4e3b982368cfb18044b28a2f0882255c4a8895911c624743698d7d0c720ddc4498e4f0c0219f445486010e06319c3f78a91153e2a6c2f88c6e8e070f141e388f7169e249c381467d878a0f1c166864f0c9619f447b8b4f124e245c5b7825706a203a47e08e588da71804220895711c625445178d7d0c720ddc4498e4f12ca0efc1e283c71fee1b4c7fa88a90e0735f431c83771126393c1e283c7059a2dbc47981a904ae1edc12d835101d2011c0008003132a1aec37e870303fd1b4e1e283c7059a0ddc321864f169e2a445b7825706a2037c6034441945e1b4a002c377059a0014517895505d6017c6e081a1146e180478c877910e2110439b873f020e21c439588ee9207114c37c48ef95322a7c54d86bd17651de62dc8add162215543a0c4530b0911061bb8a2f12aa37040d18a37059a0bac7a38a3313ae28a44748a31078a0f1c22086390cf215445b788f111520d445a789410a3f1fd411b44418b9a0efc1e283c708822dbc4958b4f02c2193c6348686888317341df83c5078e0b341bb84411152138428f87f50d0e3e3c78644e191ee2d3c4888f8f00da010401f899f0eee0d42220c5cd078a0f1c16683770c9e19fc47b88df169e24444c08f8f00da1e9c0018041007e11044cf83510ef21382101c7f3055a010e3a081d9040500161e283c7059a0ddc6be8e4f0c7200144aa8dc11e8e0bac51b81a311f2237402f891111de16e433c89030b9a01b400180410086267a481cadd11f715542c1404390e21cdc021890291df0b341bb82eb00be28dc4398add162215547c54005800a3c642e68aa08da725946be86391c9e0f141e382cd06ee37047a3855103462dbc47c8351169e25243278237008723cc4544005808600122a5c5b91665010e6be863906ee224c72786010086170455041fd9b823d1c0d18b648087192c4b283bf078a0f1c1668ff71fea2dbc7a3825712a20d444d780e90a96010c2cb418b889a15fa002c9651afa18e41bb88931c9e0f141e38601059a001478c8679115223cc0c5835104ae2dbc47c8b4f129228043f782370f72063461b8a36831722a41df83c5078e0b341bb855112ae254447189950da606a43db825b031603a4000800311f6319c481890511de24ec0ec81fc91f700c4480890311da1c0c0fe418b924a249c476893711ee319c0fe818b03b11b4e5b788f911ba24d44a68b4f1402249c63387ef01d20ab43dc8001035a1b4c0ec81fe8aa30b347a382eb11ba00fc49380e8800b3c644b28d7d0c720ddc4498e4f078a0f1c1668679115223cc47d835104ae23e446e8949046e0004002855091f70f141e3804701d2249449388ed126e23ec47b88dd000a319c0d48f4704b607644ab88e303f93fd64ea892b1fea2d3a7fbc9d5124e248447b89290c9e3fd663481610d113e8e0978684883b001c20e8fa3152d3fce1668a2f145225544cf88e9069e0d340c68777046e006c0d480e91fe301941774fef98a23fae166837711ee23f44938feb1afa224c31e863f11e225867a3825712c225427f5c2cd145e28a44aa88e91fd60d3a7f6c6bd10d23ec46588c77013a201c01c4fa38c020b341bb86351afa28bc514895511d20d3c1a688ab115a312c14086430ca2193c7d18fef0b7217247f68a6111ee156c43389270b5a3fac236830d14d2222c3f6876514d93fb6517860106ee3fc41878fed14793fc61408955059a37047a382eb1fd6068c2b48927133e251c3bb82369fdf18d46be8a29115a193c32888ab06ee0b34474834d05020d3c5178955134e18047f088f7169e249c074806b05de15cc0c28fc49fdb3f8c5474fe980d60bba7d1c64f0ca23e8c5378ef91edd3e8e3008fa31fd13fae1668f9305d601940744fe98c6a35f45178955134e0b341bb8b4f12463f84074806b05de15cc0d18fc49fc3151403285729fb718d46be8a2f134e28cc4eb8955059a0ddc6e08f931e8e0bac0d180651fb510760038fe1083a2a5a5ecc65917b13f9e281859489eb1964633441d94b237bc7f38315083a16ec7f18a3c883b3f9c18a86351afa0ddc51e8a291466275c7808a2f136625544d382cd09ea06b417780651fc6192c29f841d0b2d13d67f1864b0a7e1a0c2ca84f513293f9e31a8d7d1466275c5178955134e0f141e382cd06ee37047c98f4705d6068c03280691fb616ec7f2ca3d1bde3f8e71c8a929fc3296454b8fdf9f763e9a7eec68511521a0c0a984f90816103c47e826d12520ed408381609fb710d4780c64f1e0110d647e8435169d001e0038a729fb321943944fd78d562a127eaca870fda2a0a7e9ca850fd62a1a7e8c74f18ed10d6478843511ad3f3e23685b69f9b1abc35688d69f97192c7cb4007800e2a5a7e4c6bd0d7e2c043f98b02800f001c5514fc79eea29f47e2c5430a8a235a7e1c5e50b613f0602180969f7f10cc37a4fbd8d7e1bca788cb2517c62c6a6f5c197049510761e38f1083fb004c0fe40079bd610740034f9b86de3e6a71bc5fd1c6d3ea64d58d2a883b10747d48fbd1df229ba7decfa9083a) (ReplayFast.packedGroup 6 0x1449d8567000a27da62cc56706ee3d9416688ad000a2a543138d7d145e25545de82eb0342017c62c4ff9942e1bca7f6c6291fd93fde1df836f1d112f762bf8b3308662f745884f0d9e1a2a5a7fac6cd10c53fb6070860c9e1b3c345504fe5895e183a786cf0d15453e1635e8f849fbf052402e4fdd9f22187a786cf0d14b13ec60a4861e9f0314847c04f0d9e1a22b40038fb11fb70c5c5d54fc189421e427c8c11d009a020a786cf0d15413db6079800e9e1b3c347c88aa30b72191c0038a590c860c5c43887370e7e3ec47e08f6d1ded3f0616683430aaa3f04603858312a2037c08e88e9069e0db44518c5f153d3f062aa857f0b06301c30c805f023a013407f842309ca0bac01a836d098e3eee5af88a29f632a7c45e8dee86eb0b341ba4f919e8a2962786cf0d152d3e163a48c769c8f1f0c451437586ea391a7aec4df16dd3d5e5a78f2b928608da789c8691f613c3652c8fdf1521340e16683751a053c1e1668f9a9dff14847ae4ee986f2224c12b834c9c7f0f1c1e28b4e931f1edc50a44a3877e128a003c00714e5258645683c5078e225444886831e020de426d8b70926b17cc59944cf945e28a44bd860d0c1603941a584ff1dfe267a251c37102be0f82056c0ab0d09010e251860a800f29640218007152e303c54a4007952e02b418a830f062e0c3402182cd000e133c7898935152a189c6be8a2f12c216e47868887111a151c432899f15361d7c4c5c6a9153125866be8a3313ae0f141e383b9111e0d0c7ee8dee926b3eec05644cf899e1d046be8a2f145228cc4bd89d7152a191c4548a910c8e269c1e382cd0a82267c305860d09fe1dd420f80e1126a16e42dd8f0c926b15c4342868309ae263a3a0c6351c7d133e1e283c7059a2b7457d8ef10a82191c6be8a2f145228cc4cf897b13ae182c30688a909fe1dd420f80e111be23dc4c9892d095e05842678686815b29640568a9689e7114c66940ad8086001c4c580ad1276303c2798afb0e82256c51a89608e83303c49d8a3715e61d0449a8a468e83303c6258f2b15c113ce7b2887310e22bcc2e0872b0e6e2b847ab8af4815b02b44ad8a351afa189c54a40ad93163e141df83c5078e0b341bb8dc11e8e0bac0d18a950c4e191c6be8a2f145228cc4bd89d70e8224140308ee90b7202c43438c690a422d3c05688d70a9a13ca3a0cd7d1466275c02f8f070b723cfc74e88590e813c1e780868511fa043c7834f8593160b341bb8a950c4e35f451789551b820bac51b81a100be31645504f558aa61612774c6471e021a0c5a78b6f11ae133c2a6860a98b321cc438872b1eaa21742a98c591dd13d562dc87411531262e16683771316303c56886351afa28a4474834d115622b462882810ca23faa4c5ca91077e0f141e382cd06ee18d46be8a2f145228cc4aa897b13ae3e4c7a382eb00d22a5432385411152182c4cf84ff0eea107c4c584cf0d0e39660b08c2191fa24a24e4c9c915a22b743238f6515aa21cc43888a916561cac39b87e71eaa2b5a4e4c3c5078e0b341bb86351fb635f42e38a2f14522bec4aa897b0c8e15046e082eb1152182c4cf81a300ca13fc20f8b508aa304d42a8404380862a5a3bcc2cd06ee35f444984df0ef210740868117069e0bac4aa8964883b190446e89c88087107430080070086396452f85551f0a22b4186864b14c23be46108a6e9f0b22b449d82cd06ee19443278f91145e28a44aa88e905d60d3c1a688ab007e3e127c8c64b14c2190c6be867910e629bc43385db1ed615fc23d8d8c9cb32a4472c830d062e0c544568f138c962a843448f0d910e219c5494e59927627da635c8ad11df23bc49dc2cd06ee24ea4fbc601059a0ddc4b08a2f1452255447482eb069e22b401f865101d2249448788f300d926062e68cee92c323bc456493b9c9e28bc514895511d23e4249ac8f3115924167278c811c9123ce3278651059a0ddc4778a2f1452255447482eb069e0d3445580611f0923be327865106ee35f444986390ef22dbc47c8b4f140222ac16683770fee0a043f8834d0f7225944aa8a368ef30b344b0470395ba0c5c7b28ad510e621c42e68b2b0e561cdc39f8a430ab62b5c7f68ada8087010c52c451f9466275c3424043883a001c021851f15220c541868def147a17d40968fe3111a219454d864b11521fb435bc765153d19f65b782ad169d147e003841d1f76010a270c8f709c22444000806c88831fcc58c420383520bba021c0050086080c1bb82cd12aa0bac02f85b9152215542c284531d39080e2dc860112ca28bc2208d7d12ae254433c88e3115218043818c670fde02b654f8c6f1535010e300867d00860ddc166895505d601847248dc1034628dc7a3893d10da0f141e38779146228a451989ff11d2275c25288a9015a154447883511282147c47e40ad91520efc1e283c7059a0ddc31c8f010d0a1a0c0188b4f015a148449c894f13ee080c7c744a5878a0f1c16683770c9e229c4808b4f11b62dbc7c784a50f4e1adc3bd477986ee0b344aa8e49146e3d1c1e283c71afa224c31c88f111f223f4500864f115223cc3f787b8808725541bb82cd05d621b430087791466275c021863b021e1a143258fe48d13176c2fa8a4480871de451989d7145223a44aa8f47077e0f141e38043055b193c7808c690c723c4c344404386ee25546e081a3146e)))) (q (q (ReplayFast.packedGroup 6 0x29ca476cf910b0d207e3a489b68eeb147c6be46d381be0d422e9c453012b154c2ec857e807b00f404a45518bba160a290cc2102c512960c686d2883f25541754005800a2a5a156c1ad1fe23f32117c5fd1435080e47c894906ee0b342a8401b98a222ac0d181370502001e5a787eb1e55001652c8fb5000a001c290801b181e0ddc45686510c9e2a4431a8d7d115608061668a2911d20d34140834f145e255401888f7169e25244938ff30a8a3f1407481a31fd107e63af86f283e732046be401b803637ba0d4c31519d5006e461801b035213e45488647153e0b341bb8d7d145e255451488e9146227fc50789a7114e193c1e283c71c7e2404491820103e6019403580e906a207e43d982a3045e20947e288db0cfe267c20b857083f30b346be8a2911d20ddc1e3806b0c9e38fc491864700ca03a41a883c511ee24b45178a3313ae28c44ff83bf094a3bfc0c68569133d07ce17781f903e6068c7e285730cfe209c54f4201859a0ddc3238bbd05d63d1c7c981a300ca12920eccc8105d506a61668315120a191c1bb81a91afa28bc5188a2912aa27fc4748bbd05d63d1c51241a9859a0c5448288a70c9e18e431a867b202e2b6a00dc377127633cc479801b0c4e28a445482cd145e28cc4eb897b11d20efc1e283c710da06a478285410b723fb4267899f0c1634fc635841f0eea007c77e8e3e835322a44aa83bf078a0f1c1668adb1a4a1fbc2e9401b91e628cc4eb8a29115223a45178955127a0efc1e283c706ee0b34156801b003e06a410184f9152201944a38e3f11be240472c8923133a23b449b868701d2004c29383510fda0a8c40f822f03b208024a3c7ef153d13e631a8a90855b23cc51989d711520b341bb8a2f12aa251c54882ad003a01ac17781a3035a13e471f8f010b7231aa27cc9a712fe3f144cf8f690aed0ab645482cd06ee25541df83c5078e0ab42dc8d3f035a0bbc0328569133e3f344958e3f02c213e434342ad855a39643424d3f98d63e0454f49478c76251a635c7ef0ff22c3c7928a1a928f18e431a8f2d0fde2b6a479c3771afa393c479493b86ee0b3418a893b145e25541758069152124ee1668315120a0ddc6be88f3912618e431a8adb0f661a266228f2c8aa32ef42a890148a433ed41bb82cd0ace148476186470ca237bc34488f3127631ac5178a2912aa23a41758d3f069d23ce1878a8e91df154c2aa8ef68d130b3418a89050c8e23ca33ecac51c2a2b1a290c0051f6a001c2908647152a230c2aa88ef128e2a7c32786510c8e0f5c1bb82cd0cfa35f45178a2912aa23a41a7834d11561fc43f5803111ee2524493868901d2006c085823703460bba344c001007e080c11b467d8c961a2432786510c7218ec33c858300be22ac1bb87f1169e404c4498a2f146625544eb82030cf9404e3d98b6e928f192c344855519e62a7c4a38d7d145e279c80987ab1526219c50e8a98a027192c54983731d262a6c6b08a989e870a8c3d98822928f19ec31d8639114e193c71f8f2d1e86404a477c6510c8e230c1bb82cd062a241454f901b11de28bc514895511d20bac5de8f47069e0d3403081a301d2249c4a388ab0fe21fac11b501b862a0b344828377203635f45178a31145225544ff88e905d62ef47a380610346191c252501b914e0b3418a89050c9e18e433d90179c7e3cb48028f4385461ecc4ab8a0f1049289603081a3094914867a188a90fda00147da8521000e289467989668ba723dc71f89bf128626342e990171cb1174e34386850a46174c2a3899f0c16107c2574f43800e00144618a9e944b230c18a8a9f19b63d0c18a82cd120a22b445487ed1e4a289280ccd7d1ad61a0a7adc6271af93d0e461887f1d822a5454c86bf0c4e35f451789551eb62ef2290c005000e14847a1501780360b34087810905de40561a881a3046d404e31c858300be080c5b74f4399e6230c54f88a90fda259e1b98a9a8a4300147da80071186180429088a90fce0c5454f8cdb0fda3b045498a9915361afc7ff4521915222b42e18a9f1a4a1fbc29089552025148618a8bbd03463d1c1bb82cd05d60f141e389051c7e14848028f8f0c723d0c4b35013878a0f1c1668315120a0ddc5178d7d112623f431c87b311e128962f88a251436404c66d87ed1615404e1bb82cd162e2c3c6338a111c7e1ed43db8b6e9f6b3ed452c4f0786223c1a7dac005000e3ed455150118bd2382a807c3351b4321946d0500d83a231ea800c53f0b293ffe3a98c769f6b0b3445c88b51f6a3ffc80083bf06de0c3c15383df12ee25d44aa896305d637047a3834f115a22ac628810b034604dc32387f10fd63e3c5a74da18bfa36827c0cb4f11ee3dd44968f809f6b18041668a9f1d86190c328864b201a0efc1b7830f054e22ac1ef87f10fd625dc4ba895512c63d1c1758dc1069e0d3401f810b03463ed2806cabd10ce37c43f68abd158a156c805c5e516ad40266a18acca00f25ec4e85005862a340c7a38b6ea0070efc79ac36f1e6940061a18abf0c8e3b127ffcaf91a422b227fec33906e53fee284853a9f633aec30f437390ca2892101c2cd06e6080a7d3c05f1eed3c362f88b3298b3373c7c88c0693ef143c26349c99f621862002c00515411c0e3dd86f0800b2a5c77c8a591e1a3dbc4fb8005181e1c0c568400593923e9c00249f79e1a31643238a950ace) (q (ReplayFast.packedGroup 6 0x1a9432181750d76255c4ad8b85146a22a444987e70f36210c424872b0e9e0af44388b1900522f7475585530aae3b1a35dc3151d391a265858e151619175604b88f30baa2a42317c30d062e102c0bb8a528bab14e446380e50032173e0bb86a48b27224c3cd84e1918e14e43ad849d0d4a2134421851702de133e15b8038886b025c55187d51bdd0ab60d48951055a14fc81142ad932a1aa46728b1904a71d3c421420388aa360a100c7cd113907f632a88a883f714e435241f78a6e1a92071c8c70fba05d407141f58a8218320c6c5390d35061e15e884881cb14e45ea40e3881a20f435240b79176228204bc00714b1010e2e58cee805f06141298236805b1ce4533401b830e06c2003c01b11e63cac0218a9f012e17dc003830d061e0c540168377059a00bc0d6873b0f56224c5178a2913ce255447486d9069e3f6c6288137055a2d3a017c007061a0c3c18a802d10da0ddc1668677005e28bc51489a711d20d341a78fdb1156314409b87eb0fda08045a788fd0ca618142a089bb133e063435d841703e900be003830f061a0c540168d7d144a18f431f8b6f005e196c32c8f4c805f02dc547402d86ee0b347ed88ab18a200b40d6873b0f56224c5178a2913ce255447486d905de0d341a7818d0d5a04dc01f8b50805b28f454887ed1e4a133c7d98888800f038c1bb82cd005a001c07180e512e625446df802e81cb35f43168fea805f038c6be8cdb06ee224c3cd862d059a06a45de82eb034215ac80e81370cb60d3c4b2899f0d4e22ac05b8ac31f661bca016c02d005e19547f740e386ee0b3433b8c5101c6001e5178a2912aa23a45de8f47069a0d3c7ed88ab034604dc00340e3a03e1de204bc5f700862a7c04b80e301c907d62ea857081cb229c1e2886d06ee0b3433b8cdb01ca28bc5188a2912aa283c47481a91f262ef41758f47034601940fa81fb03ee1ec43cf8f2d0caa080a0fdc9a7078a0f1c6348e3f11fa10d446b89bb1f3a17543298f8e83eb0b341bb895505d601947a38f930c5a18f41018f9d03f9039632183771afa224c80a862d0f3e19646f788c51b16231434f816f152a2a4c54c8a9d10ce31842ad86bf19c6218a04bc043012e038e18a8a3d0c8637bc4628d8a812f010c45383bf078a0f1c54f886d06ee0b3433b8cdb1522038c5178955177a0bac02f88fb152a19543298e3f11fa23dc49489bb122e07d48028e490f620594072809683eb37c405bca3d118a3f8a04bc91b00c2025c2e780b681cb07ec0fa8df881c70efc54888a7078a190c1bb82cd0cee35f44498a250f621e7c071810706ea045c089810d12ae25444ac89f311d224741a880e50cb238fc4a18237030606340c489950a7a16442c685930b0615fc38480b51e4a28f403984cf1586113400744cf918a04b2072ca9310ce373c62e8d8d0096020c4458dee81c7107432a8f2c808717dc0214063923e26e2021c8ad153e1a2402188a90fde0b341bb8a2f12aa279c1e283c7169e18bc0d6873b0f560ab436c404391521fbc3f68d2500860c541e283c71a860ddc07187ab145e279c39d81ad0db21ab44278f8712aa0b341778a2912f623a45a78063121a263426780e509ba3f92031c9e70e7606b436c86ad1f0e255416682ef169e25fc7e6806309c2007c21e48198d66267a344c37711261eac317c0431a8631cc071cf25062a0c3479f8889118a2f92021c3c5078e0ddc1668689145e28a44aa88e912f62ef41758f47115234940d187ef169e250c11b8351021600fc5b78f8f11ae18bc07180428d130ddc449879f0f6235f45128689078a0f1c1668375021a255c4a888e311d20d4445487ef103a20647ab81a3031207fa812c26d0585408e2ef8aeca04317ac56e501f8cae19546be8a250c5e18c45b78f4ca03b3f6c7f74feb86ee0b34474834f1fb6314409b8fea8adf17e452940938a7e01942b78092a02b35f4512863f0c7a3cb27f8ca2912f6182a794c9691469039607280e100d9006e00d8a589b1705dc34f4ceb862233aa00dcff1059a23cc7948d8b202a2c9456683bf06de0c3c00d50158bee40526dfc3bf1b7d405645b83430c86405280dc3bf17c5405e5f18af4a02b1a7c44e88a10246404e13a83ac9b17362c551488b918a05dc19a86a30902222a7a6cb4f1c7e30f26c5c5f71b150d164f1834513f22eb26c5c8c51e99241e39d8d8a8cbb241c32e4f4d8c863d325e9c86517a53da63f988aa9e533fc44799013201217dc7b48d43116e22a43f68f28a0273fc44798a9f20262a8a6c5c1ad1b15404e46285f71a8e3c5c7fcc8a91a4a1fb458a4ff3918a277e66789de9fe33cac52c4fed917e3c5a7f4c6670cca00e200dc01b1b7d3f6e1e28c3c98671f5c6194fb58aa6160a7c0cd4315953da66a18ac880931504166806501ca01227a6c69b0a662fe44504f2b953e3f6c5504f058cbe1a7a3d6c43b0f5a3e1a77fc79d0dad3bf62c487d70fb201f4014401b92ee25d44aa89631e8e37041a7801b069936fe1b78f4c9ad72b146ce8abc9a7f288c5794c818bd615545994b578bbe2d5a635c8650e9a2222610c63b06f62252512c3790f671ecc44949b79366269c6df8f96815b269c4d989d71a5602b47cb49478d0635ac448493b8eb61afc64240938126165a1f1c31b02be0f8a496c7af1045074e35a81d30e0d241636287c30e923fe43c948f3800a) (ReplayFast.packedGroup 6 0x2962340c681112a19e44394681946a239c439868107c142a64558c51025e09f45a750a785b61b1442d82d9001e0b5c15684e7084610a438f872903c62fc4852c7510fc9428e29c88c70d49280e0108a030f713e7603c8081020126962aa8f9d180d05762dd806b02ba269469545238a4618cc696415d82ba18dc3424f45893e3d1424d4fc780a2021a475c125010502e618380511bb50056034815f21320df405c8fc711d60052850c5f301a9427e27284c4a13b09b41624b6584ca092a50ac30506120cb40e4490d90d21ca2142c65b078622c20eac43b087224320d5c6a9035628540ea8284942b2ee450a8b649eb3024432d8596850b3d645a781ff04b62dba0eac1d5050a1c1a84dcf3f114106ae0d58b65834a2d9281bc53f0aea06b484c843905da0bc442882d1206e1b6446d826111e942660d382cf05d9425e2fb8d46a12b1d9c44650938ece2f0a0f9c1f317794246362880b2061423e3298d42a11b1edc1c18892a11717c483150898e762db21bec37d035e0bc2033c38900ce0bc2843cef7115142162058407107e232283dc54720f5420e14f8846816b057c05a50818fce1e4a806d00d044141fe31a8cf510a629f283ec3c316e141ee3298596a0f3151c3228596a0ef18d469a507591722212839c619026314643c8412f825e04c44565071854e0e046fc506f984e25d2836c16f0d3941ae3b186f8a0d31a2c27b8526a0cf0e6418450658c5a2252831c8b518dd41862a0862d0ae5417e4608c6e84b30df4174825907bd417631a8d7c9eab17747aa505b8b4e125a82cc9310361415e1238798a0ab0a6c1e9505387020f7a7bfc37f1efd41463aa8888a09f22b4628865c99eb0e040348635209d26ae03485bf135633d2827c2eb12aa28bc676504d91861d94446504b918a41262fb888c975b1fac5d6504783c61c823d9c7f511f90e1e1c387b2a08b1afc37b50438aaa161a820c647115a18341dc80df06c940fe2358498997b22f465e503d8b7a21ca1f3c30707ce0c227d1c415095925ae3268fa2871723744b5838aa0770a3c1614e4b878e392a81cc5bd1a55043e81b83e10226043c695503782320454695503582ee17e434f5033917e2282818c2470f2540be3218ec498cb1ffc7e8401391d6004a357c8c518c91ab635686af11a540b619b8886a057338c2d950298fda37e2813c8c120471d9480f4c7d98fa0baa810c8c5203f17dc441501d89363fec24f50158b76057c67a9005934a1a127f7c7530e413fae0358fe5887610e45b24fe3932a28a27dac80905593e76288861e9f1f192c76248998f6e0e0c44c45d78bae3ed26c2c1af1b093dee3e387c500513dce1978f5780fe0c127a6c02500461f8a7a3c765093d3d16215850908e92d4622d845d16a13cfe1d483ab00513cae7bd88a11d9f22741cd839d1d5713b40144dbf81ea187a6c1ca2f112535e629c849c99cb108423a4cdb8b7e33d264bc26906d131ee42d836506d6099c1db4c6786ca099c1b54c61827a1a725eecd7106d20a4c7284bd583861bca5b6c381061e06b44dc4b638e761aac3f586d713e737cc4f6c9e5141526e64f389550db225ce42882e892cb050c0bc443d89a210f248fc1c30f8e1f141818307123b049401449178d5e0b3c4cf490d834e2d8a445c6c51ee520761c3867b8f6e224a141c6af059e270a12ec7ab0d521cb43f688a905061c1464f8d7913de27c426e89e5184e28345dc88931042046412e802118d219ec4ce852485071fb4455828311521cb435487ab1116283450589e7184e2ee436b88911126137408c825d1039222e3f688a90a0222ac141813b0e5a1aa43d5882111fa237c4cb898911161b5c5c28a311122136433d85249117140420984d708be192c292481d96de164a141c7ed0e5a1eac141827b18f627b44114779864e325235dc1450141175636385cf8d92003a2c9c50102762d3a2b7c06105a20baa2b4c76309c3005c24d44358d622db220bc6eb0dda13ba156c85f1d9d0396227809481c710d4447809711e60d0c07183af118e039420b82ad0bf22072156c5d516220ddc16683150ef228dc4ad82ac882f17542b78377059a105c81040e58ad22a6455080e5086a038c2708317012e23cc1a1888f075e231c29c875b10e221cc39b85bd0b9e00645268c971489138618b843501c60d0c44783af06ee0b342708a2f12aa0bac02f8cab152103961a18435111e038c1d78377059a02a400c80e50352256c51a859281cb025c47980a900321aec0728adc907b195463346bb812e23cc0548019062a14e43ad80e5093a21c443987370b8a2b5c2368ace8b270ddc04b859311e5038e35d80e2855b28d429c88930f360ab235dcaa10bab16e47a2441780d206a44a8895912b6239451a8d7d112618f43cd83bf1596231c36885b90a72177c3ad8aed108614fc3f38575132a22a420b843f0cb225fc71f40e381c62a642b4cf371541038e2ea8aa11bde0c5c21a83770772025c16688f309c228bc4aa8bbd05d621cc2b4899f0d4e06843ad80e30de513864798097118e14e41bb88930f361a940bb801909c1175647986bb0ba920765298f3714951de618a85eb0ef11aee2f58a908c5f1ffc39045d59bde025c47988c70772175435d8a990c5e3d9455046bb91e6025c21a80a9062a006435d877995ba3d9456a46bb8a720c5446383770d36))) (q (ReplayFast.packedGroup 6 0x29a2909cb070c462bea908c2610715483e3a7880508d61c8a906c8610aae1564905c307241306d400752078b7a21ba887c6ab221d481613881cca4070c442b7520184e60c228ffc4ed0b0d47f60e18bd50dea13b486d51fb8b4e3b228fcc859166547de2af80a0a3eb23046ad51f384ea09cc18551f1894641bc88c51ef8c6a36f28f6c753093212542fe8018a3d72d7c3c951e98b5a16dc2f380a0a3cf158401484b70c3147961ce839b06a600a425d861ca3c72a6c54b8aa11a9e2a7a8f0c04b0141396e0a78e5aa3bf216c42f87251d4e477614c81e2a3b7002c0048457004e07328ecc7970f220a5412551d781460542496c2a5125947563c887950d9a474e149824aa17342e444e51d191723c5a8e7c273005141464329050a12b0ccc46190949fbf217c42e814d1fbd473628784290989472e00684bf0499472625d802901de186a8e3c8650eaa1c828e2c7571791470e16e800ea383177c34f51bf8e5e357a8c3c145230d46f634f88390d3946de0a791b6a3771d1439051b98e921c828dbc1470c3546d607a8368a2eb1da48ba438387060a941ef51b3802e17fa8d8c769109946be04f800e928f212c422851d0f36251a8d6c21d003146ae19b8e6aa353026400751a784ba2a1a8d2c2630581468e4db8684a343349c53a519f83ba089a8cec5e10b59466e2dd8a2aa333145463851978fe62a125b9c4c3097603d407e802916e6003a8cac97b115a22a4305828709fe1ff28c9c5390bee1a6a8c8c5bb0c8a1a0a8c7c53f231b3f8c448518b955e06b452d4e9d9d3a29628c4c30f14b1461e02980fe8e831d04569862d15e1461623e848309dd460e28384e30a7546061d88618a2ff17240af900514f902d60348311016945f609283b6a2f711d48bcc49b093a13a422b5177802e08aa8bac0170451422614c80389ddb33d45224eb9a11229a2071c2e301c5001e0f5800696c71e745b14d8587ae3e3a002c2e30009203e3b78eb88f4b1e946c2472790ae3bb2391c7270e4520364068037101d024e034809281c707ac07149b78b7e26da04bc2e3012d439e35590e699eb0c4467a42038f9e080a3d6c73b0f5913ee20c84fa9da314647684eed90ba3bb24c7c731131d3b663648ed8a1c71b34871443d882a10f2252c257094937ae1488dea96cb06445b246bb80a61aea8b9c49b0a12127a662ccc5007145c62e38874a2df071c37b516d8c6a37728b5cc03108d45a600481bd1bb5459e16e8862a2cb30847965163831e1c928b0c0090105457e2f3849e815b28bc0568a32a2bb1d645e64b4d8c6a2d328adc37718f945663218c46a2af01fc8aac32b060d454e1bb8892a2a3373c0258c5ca29f06640f1514d8e8e2194444514b91863cba8a4c1910391451e1cc88a2a28b17cc2c1514384921e4a6c1c07f06112db61c08b6d1b0545060048088a27f0cac2f9807f1cd544f61f083e504f60aaa33dc009031e376a1bcc3790cf544ee4778cbea273002c04151378ea61c7a89ac5f518d528ae325853f0c6a28ac2ca5133878622b283fc31120fd3f2e2dd8fcaa263063c0e44f65863a3d92897c22b0452063c0e6512d8f7a2272895c8ad0272165a515ca2b136130564d38a2f115230544375129870a449e31f8894a24b1d1c44251238772300a890c56110c5447e03482f09fcf14147f34bd9935e2f625c3c563170d44760de830898f30f0463c511b98fe418288cc3711125445e042830889ef13dc2828820a22b130c30c5113854e0f92888c0fd06d1443e3d086d8a21b1ed4448510b819e022a674c7ab19d136de3cf8db6a21318b44485107a0de0f82882c6710b61440e2138456a20303f430f50ff9416309c6c050fd9c4e078a87dc05700aa218a87cc557031532be2198caf112143de3cd88468e4f215c39350f581b6037402580a6a1e701fc2c150f183ba0892428c6db10a20bb2877c49d19ca127a876c0311272075a875c2bf108942963a590a4a1d30e6416b8362a1cf1e743bd50e580160212871c2490f2d436e1838303024a436a870c2d70606437e1ca83970051437616c86c3060e0c0c37986f5024a13b486dc2750051247e39586bf0de61bd448f90d985b2435e16d8be08a07192c45485950a06118286ac73910dd2dce366878304e62dcc6464c3d84f630f23d8c75517d50dee44888950f620dec47850d3865a0cbc00c50d180321262867c32919e6336c53950cd85360f5401a8810a197154c86550c98d7e1b148648a98a197176c2bf50c984ba2a6a863c5630a9f1584007454d8a9a153a862c2d71ead430e434846d17ae3f4475390c18136173a85fc5390e9e21a423685df1cde430485f90c308ae0ec427690c5218e00e4333869d027e16d2863c8050cca146a862c8070e4e0a2c42350c38e9e11b42ef90bf10d2154c5eb8d9d029a199401c8cdf001e012c2c150c18e9e11b42ef8539217e127443486bd1f0a32c439288070072199c2da809d013e00640ee800ea17f21a42ae8ea70b5a201c7f450bd9382182c0fa88ad09fe04d401f810b050e23dc4808b4f124e236c7e680e705a6270a307c60f0c1604d408689c4a177228444e839d18bd42e65af83ab114142de4f3895512e61b6a85ac5390bd61a6a859c1df0e4142c646190b10816059c01450b191860af420450af8d821b0c00750ad9b3a2f5c0a680a0a1571ccc39f8a9b17e2) (q (ReplayFast.packedGroup 6 0xb1c36186ed25ef1d8466e42c78772302c1635035865a490a6e4c32d06050b1e16e821325ba155497a89a506a6228c07a835d006e00d400483b90c3212cc28784c10052363424784910ed6160c16381950372218c041887707a640d497b8ff91b914bde1f592f725f32bbc3258b08a5ef0fbc12e92f1a5e22b921f7cb010c962b9a1f5caeb0c962c12163c037006a09dc16383eb07de3a4487a8082a5eb1b245d352dd84261d7c96e52e796022b9c68f8b14a5cb2c5c70a8b1ca5bb084c0068457076213a423d875322b22cb26e4cb17163a1fcc4584db79b922c343588b0a99bb079c0cf4b9796421b7e70a8b1a8427084c22982130d860b741dc84330e561b7c33485110cc2438c9798749172e14f49764a099b6e2c8a36fc2130d860ee4219872b25ba1b7c247847b091a1d2459684c119ba14f45048b97972e4b665928aef16424b5e68f8b08972f2cac96f92e71156312c5cb4db7963e2b746db8b0699bb0b749764b2da1c6203428d46df8dda1b0c16e80370ab6218c30d886906ba067c3b181e684271b7c4d292f70c2a141c247821314131a6c34e83f325ad084e36f8555134a0d741a992f70c2a12cc07a802925f2130445182dd07721cac596876d042606cc13b829f0572282466e92d91515337666e8aeb18962c12596c75725ca0ee497d92f5115a2cb497ecaed0c962c1a596cef9168a2cb297ad2fb07721cac97a52fb94da2c3c5918f37150d4be601b80351b3a1db41e981b3057209da97bc6df0aaa4bba66ec86f10e23374596831304ba2b12972c6c903724b9297ac86f1d0a2c7a36fd1590dbd4bce451889d07262342971c25d16011b7e21983b1001a115c013848f25de156c29e885d21c613a416e872b25ba187496d835d06a61f9c40687570e1a067c0d081cf0dbe1a6c34e83f311951b7e59586df1c332c9459390d516251b7e59583b925be4b9c36f92e31c311b7e74f88ad0dbe4bc63258afea5c727ac47292e2a5df456430c52ed90d6218a975c63515fd4ba6181830906560212971c5750ae2017c31a8305061a4b8a973c86f16454b960cf870f8e1e218a971caff168a2c1a970d2e125c6290c2e18ad2a5c716ec2df8a48a5c32b8c56785c914894b7e5718acf15d62ba46dbc6351b6d4b7638884b3245d1c4630e83531145087e388819e842706d410989a5089e0d7407a90e10052087c13b4213836a0b741d891810c3a21741ae83030426067a96dc6190aaa115c274847b0a354b665928acd16260c4c5a24a0995122c6458f8b1116462c9c56583810fd2282296bc4b305ba003400492d50c360d741a980f51146232c43b875f0ed6218c0ca883ea5ab155422b875f245e232a969c39d00514b4633181410d394b3e43485b2a59b03d42ad861b259719ac01c52c9805212ec76a52c785ae1e4c3df8e57236b437c8da52c5852e0f4a961c14500a6029a960cb1b0c5a2bd295fc72f10e144562b09114a57b070c192830a83ef231c0fb52bb89d21a9295cc2bf0ea208a2833c2d720cd4ade2aa89a5256b371c30f52b39a6a15c42a08ae0a563110c24c84e308614abe0148bb724a94ab60da919e999314e466452ab947a171454952a98bd62cca953c863254b0b64951c2db001d4a8642f8306a4fb1af40ee927ca53f48842ee90f2a53b06fc185529b813a00e27aac07f1ea94a6635e874b0e413c760708f1ca4d311b49345297852e078a94ac3b10931430e3a790c2a4631af49185293920e1e744f9529194ca1cfc582528f86ee454c794834ea51b03ec01c528b86ee3902944c68f0afd4a1e1598220a50b0674728528388e2003a940c38107c149fe8448724a4fb1d2c3924b9f8a32053c5cf527b9016202401c52799096210c13782c0a4ef24c447a527588e600e2939c73f14d13eae7d5834ea4e3006424e526f8452089c13582c4a4db00a422a857ea4d709ac16152698eae1c8a933c5ef0b0549960de8306882f0c1c1828a27082e2eda931c4690b69472633191c8a4c3200c92fc2b5108d49760cc81930449496e30f8619029219ca92cc28b0585495e3ca8791033a092a3d9c7f70f65495603d83049c1f0e648a3830500f6317a1ecc5c10c6a383c44a903d07b2312a707c6350c9628cc4eb903d18960f6c34245b59c1e16d241fc037006a00a408084c1107e0b1c3ed8276907f20fc41a8276976f0e845db425b84b6186a7aec555180e096e30c80f5097600a2089c38112ee28bc82983e116b233b412d90a902263d72929c85d0f3228646f552518ac6003a927c5fd195149361ef8c6d05d1492e4618d5a9b1b219c2ed8d8c9ca70e6c7295249947a0c7c54749658d4a259434d507590ca1d4c83a524790ba155c2ac8453001e49160db86f487c70a9c1f15243836a0c0a920c8a1113a1f4c79f523f8032125a91ec245007148ee77b8d42a47321840dc83a906113b7691c83a907563b7291cd2351866228a91bc369028e040291ac86101020c22919c391071e00a2918c749198948be451922d873a0e6c014522b914222741ce8c329dbb21740148c331db948a642e8baf0f262dfc13a84e70fc9489e181833b0611489645d90baa447298439e8ae4a443154c549521f915631443fe521d847a0d8a90dc30d060e3be290cc801100600e25b4cb690f221e5c14a88010071485e42e885716ad485690a8a670e6e2c2a90ac72f0e7a) (ReplayFast.packedGroup 6 0x4f6c331865f091e12443b48aa110e24f6418690f527bf05dc76253dd82ee428a9edd3c90e56123c248876927b24f6c8799326a7b74f6422b83b1004a187c5508ebb230e21c4026830d01b14f6655093d79dc621c29eacb0714a6172456e53d3967229ca9e7d3cf15414f46247848d0d354f3e68c886ea7974f2c54c53cd90de2a829e5ca9d1dc23ada9e4d3bf23014f1e55c83bf15994f163f98d26a7872acc1df8ac6a78306b454553bf8c324c5c01a8dc69e83279c4078f40a77b2b648b88b02a7074e0c44a8dbd1bb14eee9dd87ed0fd62c529ddcb170fe62c729dcc32906094ede330851aa71f36dc5178a3113ce27fc36b8b0d161e3af458541cb85ae072a5a5c293051a09da1aec427084615843cb931b16960d74310814f271d4ed643485aca76721a49d8cb7d10c54ebe07e800e83970b740e54ed185ae3b429d6d31b04821e4c3cb84c110254eae2e58a3ca753438c00753a785260f3401c53a5829600e29d1ca9d0fe62a6a9d0ca9d0f3e2a7a9cfc7e920e14e760a78038a737218c75892a299a322e466853998fce24321f3c3e7176e02149cbc32706054af65db92bca72b067c0075393954e025c53c53918b9616f4522538f8a3200e29c6caa91a362ab2740c23f00721b34740536191e64d84554538b9d62003a9c4c37706e229da9c3c05d001d4e1677d8ea115954e0e557893f15854e065db8304a6ff23cc4378ab6a6fb4bec4488a2f13ce1b5c54c4effa5f63bfa9bdd1590c4138e645c8e38a6f321bc58852ef93d623944378add1a6a2bb27d8ca691f622c2a77fc9e5184e224477f4ed1a1be0c22109d1591da24bbc1099377a22a4dd65c3800ea68b1d943a988129da345649778ed10dc64c6c1099115265e003c2b18e8300714cbe0a3800f0ac6186a98bc555268a186a768c21325de3b4498b8555091e160c9879159180d0fa646283e8a3ab2c449978b269da30ec498a93750072431c30c8ed10a32440c01391d4a6eb0a6c77991d4a6e7228c9b8c39b073a4dbe2288028a5df084c97783b918162e1c2a7936d970e4d3430c536b80721444880c56322014da66e788670bb6012c2d9528b956e2c7c5938b2325162a226b3c2db1acd4d9e5399365812e2a329b1c2cd251d4d4e2db85ad0bd21aea977d35307aa00dc6e38213218e4bba9b0cc4b15594d7e55887ed15694d765db8308a6b72ae404b8a8aa6b32aa404b8a7aa6af3c1c52a535580ea01729a9c0351b8e4c529a8c2cd06de0d3a9a7cac71ed22b129a6c423001d4d2e8c58a74a6932acc5548aad1a3e2ad28cbd19715054d1e55a915b150d4d169879343891e160a9a0c32b06094cfe330803896732ce4550533d90ee218a99dd0c70c314ce67b78aac87d30fa43525337823e461a987c04d261d28265958add164e2bb429f8a08a66b014c35d930f01b94cce96c83eb04ba0fba77fcb1316423bfc5924e9f9d3e224a998c5b30ce5381e70388aca65f2c6412e8b22a6532b7c6af8b08907f2b7c9038aee8883009401383b28427084c2209317007220fc994532d95860e04540532b837209da994c213088215546e392eea62f053c0a38c06a62705d401452fb9d3e4bec589483f8d9a4c6a220c213107e110436186ed260a00e407d814f0c3a371c12487930e921d6c409530585ba0a5c97fc243033d110641f8213001a10cc22b83b109d2123c23d915908814bee590879d16491c4692488708883438c16e83b90e22187430c80fb06ba217442c855b007231c414d83cb033e3b640d084410ed61d94968d2fb260a4b447d88a68a5a309747b48b1c9f632c5c58a8b631589110639592ff088221bc3b48b2b11961a6a220d2ff1b6e4c5c36d886f13c62eec4568fb10882163c56c8be715ad3ec65308f65157920fe0068009107e21743718457076200947d88618907f084c246847b091e20fc37687490eb64c4c6e3931b00724b440a7931b0072052c1dc85b5264521d677c8874a64f23cc6b28ab6a64b0ee4991c8ad11560fac3f683eea6432adc5538043147d4c6e14d82930f254c4e1dc931318164c6a98fcd65263b29bc55b800715114c6e30e80ef007231c4149819f10c2186241fc00d08ae0ec498a8025001203fc41f5319918e212298bcad515ca110622085bd25fd0f8e47383e2a6274c4c98ac14f028e1872989c009007231c407f82930c3e21840cf5311a61a23cc5578ab104ba2ad2987c11d01fd4c364798ab8a6170b34649530981b2036c0908088a60714fc549421384264c0601a803707a94bae5fc88a2a5b72aa429f8aa699bb123c23d85ac934b4bac56a483f8772302c30e4213806e0b7410992db134a0d7441f86c30dda1d743a28cdc907f084c3b2883e9eaf36dc36d880f150a06b4535483fa2b220fa699c3271ead20fe10992db134a0d4c45180f506ba155400483b90e561864259850f0982144c2838029091e1d3c3b48d330d36231c41f81b9260e4bfa699c0292602228c16e83b90b064c0c15e886b1a6609da981c8cd109209ac97f9303260f3bec438530596423da458d530380fe438468c830d10e94c0601a8009077216d42c180a100fe359497fcb1f1ed22c6297dd2fb11551106455886f08822c7a97dcb0d0fe62c2a96dc2130eb6456496d52dd963e385458c52db801a0ec489192da858f0b04466884884270b7401b821325ba26942aa835d25ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4f44352865f024621ac1d982670f2e18449cd54478982198430c5445a72a48f400753958f2642249ca506d8cc641b2a1ccb2b10de2adc58c8b2320362b2aa0ec34d026a03a29c8cad315c629fc61c8a4894a74e445768add0b7e294a9c8d391159e1714521423786a20d3c13f8236a80729ec53c907714fd4f8e1c08aa4985f047c61753cd8236103207fc0ff0236123c246869ca7932c0c21a8b00a77f218476d90c6a69301d49ae532182e20352630cae30c6a2b3a158c2b1279a318442e85550ac622744518457091a0ec4012848f09224efc01a803328864d243c888d110260e8c1fc83ff0eae022406e88f3264229d29a4d3cd18c2158c2aa848d0762115c012848f277e510c2ad82b10e562cac9a487571ff221bc97e53bf98c2155422b8027004a0ec42b1885d277e1e443cb943d23b14efe63085550762158c22b802501fe187432182b11d814c5e01c8ed9001d31869e682b1262e00d44e48dc70976228c5fc848f091a2274468866318c2186a98bd3cd05624efc9e493e3262e3fb43219403280f22a44568def26bd500e9e693e3277e4f2498b889d0d1e23ec9f884bb0cc250e29f1d3bf27924f341d886190c863fb476253c9a77e4f3415893c9091e11ec9f1844f113a4bac46853e3876250bc30c53c9a77e39c4a039317091e11eca0e8672a77f4f349e493bf0cc2197c6e3861f27e24f8c22b9403004a03fc4358d62a7c74f8c347889ca807115c0128027091e12443ab8da901fe461c004889d114622fc34b83ad01aa4fce1a08a26a77f4f2432182b11ff24efc9e682b108ae0ec423d8025091e1d5c30f9187259e4d2644e88a311a20e8c9a453cda8064fcc42e85550ac6115c24683b1004a009c24787910f2e4764a1e93cd2887198ca0b54418c6a2c02a1fc325060d4f362ad85550e564f32a1ec0ff247a146430e540995aa502456f543b8f220a543cb543980721b1440593ed0f2608ec9fb8582a8530c6451e53f385624fcc3ab9429286f190ca1ac8a928672a6c3f68a9ea86332fc3c9542f88ae0ec401280270c3e27248c38ebb0012476442b85b31d6a19cca16c795006e092aa15c1db033d50a6158940327e61d5c8c0844f091e4fbaa13ca970b822a4aa12cb2515de2c6c6488b08a84706cc0cf50a1a1420364198817c867700cc409833aa7df18642608583262e4fbca10c0331025507e3d59152a7e7500c158876d091e501c227872b263e1b142c1939b00f2020438593f2a83b1b147388869276a19ac01c927b0f261ca411d8deaa80f1b1473884570762009c3cb89c9247a4762a01c2b108661caca0185550ab6158c22b848d076211ec012848f280e1d5c99892e5282f187434e813d01fd501e2b1855b0aaa2164395876d282e190c99886630cc200e4a0390c6a82f187407f813d0d3a4cc2a01c2b1282e500a9dfc48f277d506e0df8302a833232c350813d02f1505e3ab94159536504e55194119532503e12e8a9ea81b0974564540ba2a629faa04cadb04ba2b5a972c6431ff33fe497252e395fe4b8c5825403891e500c9dfd3bf256e4f842c15407997e3b62a02c5131b8d500e39584570762009401386190c3e4fc44e48ebb1b5200240e48aa1243621c29a4c8f326914cfe331933ea7eb18749e5c6431d814dfe4498a2f13ce4f2a998cb2b264f21bc50442b1a6fe0ac47578769264d3abe42e8555225a0ec47575327a6fe11ec24782b1225a228c41688bb264e113c79f932b91e62a32993c4570762009401386190c3e27243c892571d76014c42b803726610ac69bf82b110ba15542ad84570762009c3c887971d5e4764400923d264e198c9e853278fce4c4e454882f9526192c54b42b185624dfc3959313139212ec1d88769091e4fd4417878d27f24c9c9958582a7f305bc851532b810201e45db80292656003a9fad37f2626272424784bb0ed20ec4395833b180e160c33193f5264d4fa61bb8350a6274dfc90c937f091a11ec24782b127d2113c98b858327e213049f693f90f26215c9fe8673118e428c0c39312a7fb16cc9fdc04b001d4fe62c193f109824fe49f6c6cd247a1e4a9f4c4570762009401386190c3e1e443ca8ebb00a6215c366824b0b6600dc15b93190ce50ac63b482b0858f272425d80330676301c0a6866300ba4fb4163433b81de03e49f942b1a6fe1d3c23d8491091e0ac49f487e713920ec43c58583067630a430d811d009a461c09e85b501b621ac9cd8082a7d30ac49bf848d091e4fa422793fd0b054fa601984570762009c30c8663058d0ac69bf921926fe1d3c24782132806113c2c193f109824fec366878f27d200e40f2802905620a72a01c3b1205e1862a00cab71a4e2b2a9ffcabd1a362b029fec72b27de198c9fa88f3260e2ada9fdc793247a4fe69fb823b00714fde9ed8028a7eb020403c93f3a7da00a29f8c61927c2187a9f7c61b165201349f6cf99001d4fae9878308a7d3009422b858327b701dc0074dd19ba229ca9bfc72b27b615542ad856308ae12341d8848f09221d3c3b4937f113a22ec9e653e7963e2c1c58c8aed27bf192c70a53d99a862b129e7cae916064f0c625537f804e00949bf86431d522a849e693d910e20c349ef80daa79b2cac9e6537f8c3a03fc8c38035006604f440a869d16560b1c9bf93cf27cb0c9c06d53e3a56e23ec9f0c149261d4f6e39593c90c86) (q (ReplayFast.packedGroup 6 0x1b6c43792ef15ba2c9c31a8b06a6f32cac9bc53fda87a01648a38213082e4404219872b001e438c998855b27f9519e309836aa87b016410984170e560ac4a17caa1285b2a44a0bd20715254ff69e58618a7df03ec331861ca79b4bfc0ed8038a7171fac54f52ffa5fe00e298bc859262e4efc01c511785ae0e343bc9116a68b0164109841722024d129bec7912876204a9a2c6ed05ae114486f8ed106c635c45948441847a003a20bc2d709ca0ec486f86ed06c635c476880fd165208f49a6405980b2105c44e88b708821dac9954441882e51cc02c88a307563cfc2728da90752227445c88b7116a21fc219876b08824cf49f89467254111063b5885d0ab611047608b63152d105e02c8753082d4cce47993cd27fe2abc52d8a75154a1fac9494b6387d6192c5728a61157a2d8c574441780b21d9420b4eb3806e3aca357c6190c3e272475a8ebb0ce60024a168d62882f01643b586af28e6105c98852d184ba2aba20bc48f082e15542c19471082e113c02c848f0aaa160c040802900f211ec35793ef25a2219c75893fca5a3003c75a8f9890ef025c54046af80b21d9402c876b26ce105c22780590bda23ec1098081005221dc1948bb7118a1abc204885b04d60c0a43bc059082e17b447d807901021554879848d12ca21dc9c5947088831d4c3b2943b1ae61e448ec87970ac64d1401a943c882f105c02c876b0eca4d9a20bc05928e61d4c3b587650922123c22b802508f60ec439584170882215c42e86190c3e50bc6b18eba888310cc0138025076211041948da925a20c1418193f1039206442ad879715324ccc7fc52d186da4b4497d937f15454b461948d7328761e5c42c855b0ac62d94a368dda8883009c012844128d607240c887971b6e2a8c968937d1bde4d2220bc05928e61d4c3b58765091e115c01380250762123410984170882505ca3581950391105e3b5848f0652231435793d110b2216c9f8861f082e002475d54178762115c013802508820b24a3581c90322063c00487972886505c4068661053a00e2a39c75f00b13cd654f8a591e6a2a3aa38c55527e24adc6e3946f806a4c3a6b9d43b047635caa36c32919520ffc87a906d01b551ae6d4945f0612158c9f85469961629a45628a231505519e0ca8a26a8cb282c4115463a8822b5a630cc6115dd5186592863516095106a208b1aa8bf0c24181832f010936a6430861f139236a2a2ecbef1a69516e55c8b1b164a406c566545998e62ad2a2bc895271229d46768aa4a8a74e249f18a748b3f167c43142b18ab6197c30c405985620164a2988a2a8ab350c7db88a8a8a71cac3b184510eb63cfc5fc93072639514604b944b9a4e29da02cc2b10eb60162a22cb01155a4f1456053e58cc21a6a99bc5ef21e541de5908ae9160641dc56c5171a77a1fcc56b917116013a6645693c30fe64c8202cce9900b24cdc15853978f3e208a99bc7490ec64eec9cb93e5288a30a499b932aa88b156c246847b091e197c34e85b502ea4fae8c3861aa7cb4e5c3b188cb27ca4cac9cb874925ca4cde2ad847b091e1bb466e885b0c364cdc9f553e58cbe4f429cbc76315421144376944526ce2edc9f280a7014a01549cb53e588a61d243b193bb26264d9c248848f289605dc9f2544b8e565126529886ea88b1d2422984330e56232c99892e527a14ffe55a8097150d4f36559809715094e36029800e9d330ac43ad8e98a6bf21644e4534995722ab431a8aa6a6432ac41df8ac49d33016415884531d3141b60a681450c393a6601a8dc70866123c24687491d3241b44e492df954614f42ad8b2b25be42169dd90739a362a5a74cc48d006a371c219872b1392232c2ad85a926610166158875b00b13a069ff8d2727190166158874900b139f604b8a728b53198c30e813d0d410ece03e8582867700a407fc07d24cd01661d982b10dda1b8c109876308a239f407f88c906763a0402c823b898241ca02cc21305621b8c37683b30ec639f407f88c908a20cec740847b091e016432186730476216c2d98ce301365124007423b8ce6218c2d49445007250ec30a805d047600a49a4806f02420cfc842423b84760abe157827680b30ac43b18491091e1b8c109861b28a24b0c987886b10c601646d48c2f26424e2c19f4e8190c2158c928944f006e13040988e810f221e5ca1e861d05864f3219dc03500660cec4098e99081a059c0a180290c363e6492840ff9cfa1234247906d26be50dc07f5449997e4fb207fd44705621b8c30d945101fe21ac02c8862a6bf39f4246848f20da0ac437686e310c2158c928944f0982198407f861c9cfb0ac4229872b28962a84a26855b26be130473e535f8562114439584530ec6512c550944d28920ecc37686e328a2190ca2988f326be22a2a29d2a506060c241a0807b00e200a401c823b2729514622894490ab611ec24786ed0dc6186c66e85b510b6014ca22544fa47a4e52a26cb2b10dd512e465902f27a104c62608130a873192c5544fb79f6e2b2298fc26d07690ece1d982b10e561d8c2288bb7263d4e6e38088a8a103047c6d443b385621d241d7844111960ac437686e30e56123c23d8453273650e4a249337254a19a4321855b10c651142d480392876185402e8125076622a41339080a66f156c30d93370b6951262ad8035067619ac30d539b8562123424783af0dc6) (ReplayFast.packedGroup 6 0x18541b2870710b63aba5b3c75b16cd3ec6092805c86ab0d54a184f418c3e34561ac879696cf1b8c34481f70e16087c02c8213091e1234228922d04764df430a8b670e0f0b743834b6784763abc42d836b0482091c0148391259a048c09288cb0d4a003c33986ed829a0172344c1f7043e016410986190c36096c26082410d121b6e5be83628d13090407d8b87172209c45b3939483ef4b9c3b481f700b24c5c38584170e56228c3218393260e4b720fbd2e70ed21bb420b8059043e4c5c7be861f01ea2724973870b25b20b746db821308661cac247848d03ee0d8c7138a17047a067497f80290cd2198422786db16564de47d88f4110de28bc58f8b0723de2b720fbc64308660db40fb8689260e2c7c68a8b2683ef3df430f835901ea272432182dd001210cc1c781cf0052113c04481f722e24b720fbc36d0c86218c0cd81f7263219a401c82b7197e0a7298ccdb70db62cac9bc8fb110de345458f41f78c8607dc1fd8cbf26314c5e385805925b20b74376821f042610cc39592df047a0d8c1b6839b15322a8c68a8a9ca5cf016410f8213082e1c2c37692d925ca0b7439592df047a0d8c1cd838f23aa486e9e988708ddb1d6c37651718c860b74435921b056245c445446ed80b2087c96c870b0ec61bb296fc6190c36139407a80288ddb1b8c376845125ca0b7430c861b1b8e03d401b802903ce110296cc21f00b24db496acf7d0e1f4404007470b80b2084c3878e7121221c2c16e824920ef00e407d836a9eaf0e6c451470b8e1e1d2402c86c5043e084c24793750c863abc42d870b1aae1e4c27283b10c2a09040148583024a0d92757c00f16d70b7c431470f8e9e087c02c821316d64adc07e870f001d38c628a85190e511c3e36482dd256e03d42278029047a0d8c138870f08812dae3a4821f00b2105c219872b08ae0ec401387572202272430c81cf001e2dac5b1c2dd16c52dae334866125e64cc25b1c6c925fe27ae0f08038888308f40cf421f80b215542b189eb07624ea44f5821f0ed61d943a9855b00b210cc2208e31113a22dc9dd8a9716c622a2596ca9f120e2962220c72b0866156c2aa821f13d61d9459692d90ac61d4c00792fb082e115c013876b039e11ec1d8848d00b2084c22080fb25ca1872220c44106da4dfa596c56313d6155410f87530eca003c4068457004e105c3b581cf004a11ec1d8848d10c2016410993ef276e110401c83b7048623141b5861327a127ae3af821e90934b9c58b444190c221741b28e270c262cb497f42e58f3e2dac720421f8ab6155402c872b0882087c17288491d5e4894595886f27cd21d653f8a7b232e346a424c0590aaa11041d885632752087c220876d00b20b942aa847b076212342b184170426003c979880d27de4edc53380391c5a085c106829c85cb155422083b10ac601649d4821300b2110410f88750aaa115c01384170ed2073c2ad848f004a11ec1d8848d0a7a10cc395925105ca4fbc42442e59b6e2cac9bc86db1f623d5c4f189eb132a239483b940305ca34527d8d3c114e12126430885d1f620edc46393e5109121d610f8555088211ec1d8848d0ac6156c02c821308661cac3b6800f2752203499893ef276e00e4533824303b6085c14e421f8aaa110422b802708f60ec42468059082e1d3c3ab81cf10ea228c97993ef0ac6217400793170cc2087a43ac4410aaa115c01384170eae073c3a7848f08f60ec4246856300b2084c21993a90ac6218442e800f285e4c5c550872b0aaa156c998855b0aaa1cac330869d0d36232c0bb8a5310e9110624787490881444ea308ada843f444c430885d0c3a146c1ac821ea227218442e870d0a32067c1ac861c9f634fbc430885d06ca389c30992ff0d3620b49db4df393f61df25ccc3811c81299e430885d279911062aa805908a248bc371805904261cac3ad84410ac6003c2198a6721c64b7a533c4330ab62cac4308a671dd64c9a220c563001e1d6c228886100b2084c22086610cc6184c5cc803888831234430805904261a7434d92d507fe05d42204b1d963a2b1c8898a6a94cf2184a0286170e0f09241b54417891e105a36fc4551da1110690e8028882f084c02c84170aaa160c03c808105ae113c86f802908820d8a20bc48f082d167e2ad859f0c31033e18480cf0605105e02c8213082e44048a384330e564d1422b848d08f6009401386df0eca1dac3a98707001e438c7d8836d071a36dc97d8a670dae2e144f28a3114163a7c5388b1b164a2c8456687e91be53ec616b83630322517a77fc63515b1299e6db92fb16162c4c5878a6715862c344d287e9054e3bfca324707a202451c16b93ef001e438c6db880d276e00e4121836306da0e3416493bb1f620a740e88707154627bc6138e9e8dbf4d1422b8027004a11ec02c8213082e44048a382d708661b7c3a78757287a232400790e3285e4ff41c6836304860b0c204840d064e05ea9fec72b05924cc42ad93b50cd24ff2a17c6c9006a00cc07d935f10220dac0cb8728a7fb0b5c364803903c2090c14e836b0e16184c43153bda12200e236fd34500b2451c109841722020b5c219872b287a4ff43b4800f21c650bc2ad86191392190c334803904860d8c1b6838d0d124ef436f8d159a2a203a9decb1f158e29ac18e93bc909300e497f8edb05162122977cb031a362ba236dd3791656))) (q (ReplayFast.packedGroup 6 0x445a9e0cdf11519445e9dd91171519391601a86631b950a861f382a118660e7407a875b0f864eec45493790c860ee4722861aa76f1a2469394450c962af29d1c63f0c7a23c22d7c55b0cbe177c2d743e787ce2a825a0c5f316814e76575920715b5197656b920715cd18562dc8b2b168234621f3d39d07ce1d6c370872b0ec64e8c546872b10e23b8c186886f28661b842dc8b410e56180445588a91be22a441e283c70cba13c430a86eb0f8a3dec5db92af80f60c2a30ac6bf0c2a1bdc9be92a5038a12ec95753a38c022a8c546886f10e216e47718b411ff24de41e283c7153a2a7c54d93a1152213dc32e4b418aaa2d0232ecd5f0b7a197227bc4f70a0228344f88be6a73b0f9c3ad876326cd4e562db84850b6136462b18d90a71f15549bfc0810b0d4b361bb82cd0699445e4558a5901c629ca374c555266d1b86374805887cf0a841f38f7b0f8e1f143ad86e101ea445c6aed23319f2190c6ae878909860da48e1c6ed2385445e07a88cb286a190c12d861d19f221842ad87830f12048c64693452649357630f88611ab933e612d861d10c21e241b4459f8fda2a6a1f3d2cd0eb60a8437586e90dc21cac3b183e719f22a821f3c2d707ce1f8401284e72202167c88b43e7871a0b5c013802304d24b9437683e7079a0f2c2aa81e708824dfa67cc2d7271e1f8401284e709d6167c9e5861d19f218642ad944ca71f0b5c1ca826905460d8a2cfc5550afe218c2cf886aa6f34eec45552cd8e561d8c96652e5871e4b561348362a59b359455052cb9192104267cc8cb0d3617e4a0c482d898e4402150c059054233e435f86f7228e227441686152596391c1ce8029097644049d452cb84e2391a416c6bf0eba20b450b879299f333e410f92ca99f31d8c15080590dee451c3ad93bb101a285c96681bb031e227497988a3117e0e7416480290a6613bc2598cf920894b3637b9147038e09c4451528d879a44461e58038a08b0b741b5829d25191bb616f91108c2b158496a42a185421afc3ad90450262185498d939c8c2b04c49be84c30c2a184425d87070dda4b32822c2a10d7e1d6c82285610ac64ea42608617218e092438387932636204a822c0590eb60a8482286bf170e4b940dd825aa5cb016400792d5898610c43c8851726f90b968718249033e13043c9829910250a863ad82e505414b2e5c390ae85431d6c97282a100b21bdc0de90c7037a2e1c0e2861b0c3203d401484b7001d37e6232843085431d8c15045938ac2186c30c80f5096e00a2150c75b05420b9685792e5170d0a863ad82a300b20a8407d86f7142e4b5416e836a85474eec67c42a1a6f21cac02c875b271e071c16e8183142e4eec1a1836306da4e5458c8a6f16462c9c58f8e410f3e1ac45178df905ca27c415182a1046a4b2c7fc88ab1286164a9cac72b1ac94e3e50b93bb101a09ac13881bb19f20d8c43082df03ca0a749bfc03916ab2d54007537980b21bda9b6c69b07fe1a729a2c6a109261a7a96aca1725aa071a998c327255d4c9e430836aa063200c8185319898220043c8470f87961c3a98bc7fb11f94bde25e8038a5cf35c41b4829304994b7e0c38028a5bb06f400752d984e20eda96ac27106cd4b2e58c8be7163d48761948a26a2e3158401c80fb0c4133764338cdc9f0f437c16b945e9f03219c8ce4eff8986003a542ca8519da2b1a20bced105ae099420b4ebb9172227275bc2950522243274cc6692595376628c88109b57198c01c4c2f85ae218a5bdc4f9152d2da677f8b0296cf0b5c1c6832916cd29ae5358eb7150929ae75b8f8714d52d9e1b1828908111c3e15b840c847730bc75d405980b2108c2b0823b0c311c2e55b92fd1f011b8e5908ac71606293c5428dd927863a22344ce99115108ee02c8423084e07dc11d93ca882f437c1b142c7888600a2157c38f04720aba11dc0590846109c0fb874f043f190c109d3a3115107de2b089c9047650ec01c405983ee087c02c84330e56105c109836d058e186430d936d25be2e442508dc706b24bd41cd82710eca00dc34492fb15464e3c74f46898dc64bda163c059043e07dc10984171efa187c1ab92d525ea190c1638ff88427105c0fb821f00b2084c344936d25be0b7490e46899efa2724321876525aa0b7471383630486067401c85150a323f647fc4417843e01643858417170e186430d825b172203ec13884c1001e1b34a2744178e16016410992dd082e0e741cd802909ca1c3a20bc70b0426016496e870f0d12084c02c92dd043e105c272861506aa0ec4919848f0b062dec0928c7b10c51c2e02c82131c224dd410980591c2245c438746898ebe07da163c76503ef07dc10f805904261a2496e82c71b564b62163c21300b207dc34492dd1b5607dc10f823b0e160b1c10980590d124b7496642c78ed22da4109805903ee1a2496e8b67043e123416352dda1c6185438342c7858e36ae387835590be18546d542c79e8213941d8922d1e821854321835506d60904123878d00520e44092800f058e4daa5b4c1f700b2084c5b48e1185ba38425b4c68903ee016410992dd10be0d8c1b28e5b0f1e03f45b452dd8d1207dc02c82130c8645c46ab52d99e821394376cf410c2a1c1c5bd836b0482091c0148125001e1bb49b552cda6fa45c630a8b7b06c92d9e3ad81f716ce087c371823b0d121c2c02c821326fa) (q (ReplayFast.packedGroup 6 0x2cac503855b0a76187c30d83b120b5486e2ad81ed22ab026c0074f058662005c45f81770bf24d14782866321e945162f9857ea057347c55e45af8b5e2a827b2c8a328f53aae2aa91449b4f1fb49e04d638c8651522d7c21b0e56486a2d2c07d11f515b656283131505086e550947b0542061c3b6872b0ada0e8c81985af1ac6228c6f6821b1b4e21ba10dc32504363254181830b05b636a416c8085269a025210dc72b043633c42d24d63874640cc1928017114637b46b18eab0ef20c0c18582db1b520b6403f800f23060ec427384290fbe125c15c9343019607a414b84069d5706fc437802909da18526b1cded002e0c942c585e7253e16943bc83031b524a948c183b10852125a2d2c55b037e06d401484eb09da139c24b861f0c3211942d28d63001d16bea3d856d074640cc15081870eda1cac4518b5f1eca51342d783250ab63aac731c3a306060c2c16c8e629d57156c19281b510de16e47318cc710b64a9470284650cd640aa731c3a311461f245af87cb0dd201d477f93f08dd303d47318df88b5f0c941d1801711462d7c03d8171024e037471585e7258515b6a3d81870b5e15b446890b9277642e44508399279e1a249db9439288915b6395856d0dd21c422b6c2a10e5616bc0c3876d28f615b4a24465d9eda186a2b6c72b065617e400b8b9b0ada36dc7558f3f28023cfc29983991736005c2fc84971e1613bc3cd889b0cba51b476385611b524fc48aa4f0b896612dc23a4eab91461e6c78581bf1d561972785d3bb06060b5c9e0465d834206fc36c802913c614cc5dd8497273a3c2c32e456d96be01642b688a2973717e4195807b02e639aa2b6d0b91e7e226c299856c8b5f51ec15081870eda16bca3d818711a242e49dd855b185237a218fc31f10e116be2ad865f0c362e6c37484d508f61aec2d74b9b8ab6197c30d82b107622e6c2ad85df0cbe381430d82b103da12ec79f86790f962d7c59480f324120c22a41c1bf00512e6e9dd88ab27820ee4874914701ea2e6aa40d2f918e54a1e0ed9286a8ff061c54f547d8492067aa3dc18705425052a3ccc73164951de5878ac320362abaa3ac12102460c12702c85b1c0a4a92a39ca3f148224fc52a546d8a661a6aa35caeb04ba2bbaa32c04100d9229645e88a5082205c462f54618be643caa27c7bf20f9512e0e4819503223e8a41ac8a1106a228a220c2dd088150f616e8368a8630a4c1b2542f859a2652a0cc27321b534c630c8d310c3948fe3488177247d500e29f8a90a7db00240425343864a06fc11041878ed2061a6a0cd4116d54c5e1b7831307bd459655682cd14fd3c867908a7491c348cc2c8437986f245923d2c7a511c220724ccc7c113313086327865118424594478931711554c1e1ca81bf05ae0c0a96fc89122a64d22969c81d11e146d636693190072200c9f65149918e3022894caad1afa29fa893c33102ee1042886c6cb09862862846c0f519f2048c350507d8976438a7d1cdf909761e5a775c0f50c4137e616b91b5005126661ca82bb048206fc13b45279332149a6b2c0fd05be2e1c503836b0cd6091c01c4d5d8d9a0b747754b41a1c6384425d923288370f0420d47058ff211743824187830e2a82293cb4f0a4e055c343498f8f6a0f244708d0e906f263c470908c830f061ca0141ed8d96130c6fc418783da061c6a98b410f8220d441b8e571aca3d94479872b1f4635749834fa394ea3cdc52d4d5d81ea35727b2c555271e02049a14d658bd61a9409088fa96831cac0c38d650e5601645a093d69aa71efc25d8b9d8a6a113c2774a1f8aaa15fa2c0c58100e701cc00749f991e62aba4c3c5911ca64b4a33ccf3f1145061e52c8a91030e1cac2c7cd5f152d061e33c81ed0a72163c4b7830d063a061c3318661151e231c29c88a9115a1f9c1dc898702ea133c20741878a72163c45487e7030e2a3a4c3ce5725bd261686f82d70b230d941b180f50b2125be39588708b1f1efc02c858e8cf32964395867912132a5c407cd5f15211e063658a1e8cf3500c321872b0a723d9443785b9151e231c34d41878a72231c33c87c1030d19e601481752689164612080288b1f1efc2b6c4bb09dd0e261c491268a0318e488644d58aaa17ac2bf445f8e5610cc6a98058887709948a4441ba25241f20f6c1ed15390f2621d87b50dad07b60f68a9a869313f47d141ed85421caca018a5910e20c740f687d5151d07b670a831d0fe636dc30083c913de2f9c4378f6903da278c5c289f906910f2630089e5184e21bc551880f131e36f468484dd0cf215b408c841c869314042c7834904fe2e7426a841908be12b44c689848693140409d8031120225bc4c383c90836117c484841906921e020f6cd0103da443c551441b8a02164420d845ea8070a8454c540189da01629fec8c7199305dc664413d827a046c0bc53e78a72177c34d53e5835a443a9e6c465001d4bae18e831f1471445e25d92ea8dc301e482143e7a79a391a150c3e70eb60a8488b86e116322c8c3f68763156e50047f693fd11e51b863b186e107ce445c3e186bf0dee0a8439593e527ce4ff61d18e46a7cf3fb499553e58f86228c98393cd84e21f0c35f81bd1e7e12ec8ec51e3a89629d288bd1170eb60a841f386e1279a30cc1d5938f11424f4445f91e315214f469dd93c0a79b4eec45183a32781445e3ad82a10ec6) (ReplayFast.packedGroup 6 0xefc20f41d595622b5c5808ac5150633d452640b38166075454d8aa3123224ac968896910ee0cdc54f825d296d25a6186832f12d22a42495d2e3161124661948333262107560ea8a9a8a8b0b348c741d581660754a40941101672a6c54b80b315450596783833714a902ce495855b02ca02cc4d589190c6a151453949ab861a0cbc5488a8d12d318d4547893f146a239c2518a3c925702cca5d441f862201a4089c41f022505960b28a9692332a9c56a8abb14f20b341df861b01be324c94789690f6a1edc51a8c211a8505960f28bed02c907560f28bec82cb52e4059c1e511864edc059830d06660cd454b8d59268a2a8c31a8bf481674edc46183d703ca22342dc8bcb13562c2457f8ad3155a2c0453f8ae322ca0ddc354853f1556267c4ca8919136228bc4d18951225218fc31e85fd14924e440348f5903520bbc53281a1035e075415f822b16de023c008892b02ca02ca4d5c9ab179707944618867110926ae0f288c3111a4edc5e588590c3618644d58c610bfa3804a5f8aa29357230c44689ab0bfa0afc7008ccd0822103c08f8147076a31c41388222979707945e554bf8c6a4d1415f8c4d081d4ede46181e5179a0ca442c888d0c361864a6094bf276d5306a5e939d297f2edc25d84e70a6a12cc421884d051e2052a5ec04d023a02129dbd39d01964c3c0a3840aa6af0cdc4444b8b8596214c5c583049e3f22a46258a2f0ff60f0c4d389b3122e3f845a8859499eb0b3467a4bbf9e3e0b345df4f1f9e3e29ea2a2c30d0c024d5c2a28ab9154a515c1c08a2f134e255483f8a3f066e37448c582e88a8b4d5c18688f3066e52dc3548544a6af2a9c9a2833729793e4e63f907e9ddb2b349e39356977f2efc57792f9159a405452a4bbfa8ae28bc4cf853f1dda2af22a2cdef0a8a29545668f07151515166f78dd128ae4e245178a2912aa267c47485451ed2392c455834d069e29cc9db87fb005e3e4c5df54bd95be290c55d8a7928ae41bc7fb54bb952e52e65468def18962a4a9a5cacf19462aea5facdd1268a23cc96d8a7526962fd451f49ab9ba222342fe94b916122b4c5568a7f14ca2b8c5248377295a26aaa5ccdd1268a23cc96d8a5b14ea4d2c51f94ad17e94d164798aa699bb047c0918dcb0c3a141c35041e5830e1d7c0c38cdd03ca52e445b88a1113a09d466783ad02464d12667c8a1199e2fe45c984eb0b5234c2a5cc1870ed6079499554b795862abc5408ad515fe292c1df8f06a7d723cc55841e5830e1dac0f28a9aa72b22dc450889d1e7e139c27585a928f507960c38cdd2966079454f94b5297252dc433855b272a179430c85ad0852143c263802527d552e645b85f7114251b479f54b59172322aa58c27323e652c418141e5830e3374a5981e52172474445b94b5296f2a3454b901b157a3edc6f78e78a96b2ad41f59454a96722d492054b1809e0212a57c76b012d337666e8a9aa95b0c5451e54ab9cfa29d243bd3ff26b64b4412e8876a9530a5c0f45421806a5082a51cab915be2c2452a8acd15164f1c783466f8d8619baa4bc5550bda15fa8b4d475081533760c3875f29451e2e16c916883cb156c0c388670bca16b423284691c0a4e5466e8eb110c61864a4b81e527f61e2c3c7921d079e0a7416494a784d609b418454a3a9462a8aa40d481164927865758adb13c22c12a51d4a328214b469688ab4961b2c3c5868aff1a3e2b92a52cb0f15fe324457254a38eca061aa50c18f001d527e2de8adaa31f18d48c74f959f2a2bb26a4cabb14ee3524520549d8a26131aa4dcb0302be293aa4cce470c3609c408f8028a92f4e54a4b809f00712efe5df80e8a92f07b40075495952e2a445398a7d147952467bd87832921524e8e48618a92303bc30e548f82e61a72a46c0530c353af63588ebca917130450c54898282052c06d54878c361a748c381730d75521619281b506154e061929380a8ff0ae4203547b804a34c2a26c6bf2631512672b9318a8730c5c51b538395be16f457751ef959e2b8c8f78aee96d32da45905349a7064d244d28b690f42446455d91ef15815006198840ea7e34e2444941f78d96130c0fb53b7977a29ca6d8c85d01fa36c4376539d90b60c127b2c6851ec91e062b08780a01b2bbc6308abd127e2aa27b2cac1127e2ab2755c07d1d553c1600b83310bce4c225bfc555114222741cc8f3f09da139c150d3f12085061e150818715310c7e5bf88a0830f061c550421b8b06416c50f41878e56086c0c3831f201a3c147b285eb11f6135482dcf91256d0c7e395947b0436061c18f900da85221c218fc72b14763d943958fed063e29da7b2c76d10dd3c1653c8a3b0b9621ba678c5cd0b962b4a503c6af001d1db653f85cd14751abe12086ec8b5f0a440cb81e888bf053433943a598e62c8a0c3caa115361cac67882a1030e1db4a3d85af28fe0e943578a070d523c1419880171a262cac22f8a1e940f1aa47828331002e1cac54b8d5f1522025422fc44f08be1f7c4f182b904e62eec80646af8e5633c40c382a10eda51ec2d786af00b23c143958a1f28991abe02c8f050e562a5c04a880e874b1cac67882a1030e1db4a3d85af1e0a281c1c98bf9074a0e9c78a84bb00b213bc240852926fa215c42e86af0c3e461c2d94a078542061c3b6947b0b5e3c1419880171eca1f245af81711a26037406d807d023a)))) (q (q (ReplayFast.packedGroup 6 0x80645a82009b7322d43b38db892fb13ac29d46b39a862af231bc0b3154110fe15c81c10c9905865838b270c6a0ddc35a86b30d5214fc44a8a2f1466269c4eb916d00d63f84469892912fa058426b843e80d701ac31b85729ecf3d9c97e8c728f5f3c3c3d78b6f1eea01ac2b947af8f5e06bc5dc4f67960e2bb429f868b1ece2c9a85ec54121790dee512837aa143005c8505247863a2eaa91fc677000948a63b19246a073205c81c51e3917649024efc8bf13bd06ae39881aa802b0c4400a45038b82140a374c6e9005142862f990a0a3bf4fbca21508d8046423248fc1c3123d472e34a923ea38b0b5c9734145828a4cd28dcc2492451383e16b8e0e96e71e245b951939186464a0aec63702b9148e2dd852297bb0b5c5ee400785c6001a8cec66329212d9e1e58b6696ab431c5aa4417804e105a8c8c14f265d456e4339352a25b0b7497f40b58b9202d286ec00d23bd427e3119190a1030b348ad4e0590c23812837c5ef0b49412e15c9342a0731bec9dd41ed8ac207b281ac55926d13ef616693e89f374dac5c34ed785b240d25abc86916ad341635e91b899bb162c94f4ccf8aaa187a666c8692389328e3668ed6869313441a44c9390ba4efa648c2d924c9307e01b91ca84071af41014a7d86ae4202211c423213d1a2e16686351fc635f2326c33122ed058629f8a7d0d061a2c326816094ff01ac31b90388d131f0c7de41578c9a055c34245438782307a170c7bb289906a601f82368167079405981a90d1229fc2a182e107ce156c43385e51112186486991830762127a170c1e5016606a43448a7f0a86156c4338a7f0bca16c4444861923060b841d88fa1018a305e35d861a85c3219c35f87c303f2380c02a819305c129fe45b8de910b2407a2a1c0b30d1247440d4854287cf1afc3e183e70de5299619b85fd1112215c42c8a650f861bc437984512931299619b85fd1112216430c918314c921de27387de8d131a2405988b903524f42371d3951142227413a8ccf1bbe33741d64689835202cc3448cd127a11a2605981e51bd22164442889d114209d42b0855b035237b43ef8b9309da13ac698803508ea1a246ef832f065a4342344c335066643422a1cc93151906a605981a903ab22d489641a981661f54a5988b50352228444e8ddf18be048c08f86a10a62372a0d4c0b3296622d40d48a8d194223ca0d4c0b3116a079410088b5113a37a44508c5f0fa621642b0811f110a115c30e8dcb199a143c28391ad093105965488a73152e3e6c51e40b383ca02cc0d488670ab605942f08c25110623040ea93d10d7e381443141d58352156c43381650bc216c405981e511062304612919d27a21afc431805505c2064c37a8477290d0596344816506520ccc995416583aa233c55181e5016606a4433868903aa22043718165065e0c342a18a9a8dc74454371454395222a3443b8ca30c6a128c2a148779bde4d3a251c93f20de128a0eac1a910ce079460b41658352219c0f285e51106233c0d4855b10ce17942d684650166079434486e303aa2ae456f8b09159a2a2c98693c702c91b8e2ad85b10d7e1eec43186f300aa064c00741d58d122a6c30081d5066e4caa0eacdd1152207543718aad10ee2922371c5c90a8628fa344c1a91d2602ca324d01b038608ac11382b303d1150e52093c5149d07560ea8543155a29fc52445438c6a515c5178a31145228cc51a89a713fe275c4738f010d121b8c32886b10fe6478c2a18aa520fe28fa2a1c8ab285e0f142a18b4f131a3f141198d048353079432481a90652412c648504989ce1bc2648ca9319224b8a80dc1bd21b9324632493b7035131fe5568c91156930e6a318a4d1afa31fc66d41a98c9202cc80d8aa303522a340f288c51cfa215619990488353079442a81a91525215648c86bf0f76513437885f70a723394894927083532a3454d8a911ba229cc29f81e5123223141bb8a3d153a16fc03486b110aa26544ad89a303520bbc61c8a59034210cc61688570de9406e80d8a92a5a34b44580501ba0364b8e54b92d1a866346a8d5c5fd2355406e32480b303ca4a3c80d8a9aa51f1afc3dd86f1265644a64619095057e122c426501ba0362ab455493df1565406e0f280b30c92406c2fe914aa03723cc4618c2d057e0ccc42b88590c32186c6668e011b8e1044378811f0fb93efe2fd841e9f5317ec197888c99eb01a42df89a712aa30e467a82f08c931924783ca8d151e2a6c80d8a9e8c932fd4a5d441f866e22321deca3d07770efc20f42a586de0b3429f85bb02be01a41888f0719d63ea41de83bb12a225644a989af13ae25d432483e5169e0a947ba4f598d623f8a797d43b16ca1e5a6dcc3371109328ea228b02992737bc9914bbf9b722a9a427d2e11b72328c4278a7fa2ca21da427c6351e5e2efc35f87bb109e1bc42198c9290ef4e24560887714fd3cbe31a8bbf0d624f3a651ca491482328c5224db9a6962b4a6acc32f045d33d60d08fbe992736e4a2b4c61824e05040bf4c21866e08ba059c0b315452fd62fb818c979731fc4494919918a17ec79740b381662f2c462891903ca17dc446832906664d9a5e5cbcb16162464a3b4bcb97962a6a20fc371059a107a5e5c919281d29961d884950852143c23a49aba7e21eac54f496988b2147424a4919816624640c6c8c1031924662fb80b290ef) (q (ReplayFast.packedGroup 6 0x29cc0abc64b0c6a16ec6769015145e28cc4d389b313ae3f847e581571b85149e4368093002641cc551828584024eec3e186bf0ebe4dcc378415d98ce0932055c7590155056e07a836a82730cdc50d401394e6149c63f8013157a149c5608fb71a3502d60ad868480272a4c29392d1152e27cc54880b50c961fb40ae828514b20c3c15381ad0a7e1cb42dd89e7134e24f44aa87ad206e1ebc1028069002502d654889f30a4e04e44da864b0fda2992031c5bb016a018c7cb4a6582ba0a124daca65136a07ac2dd80151479299681c8d1a93e7149c54f49b58ed64a7c532491b93e6358200ac9a71236255400a41398a4e04e4496ca831502469c54541398a4e21b40498343027250922a1c5fd0a471dac9ab445d898645c2142c6a90b7614fc39689b508ba275450685230a860a1447e892d11e104e649588cf281204e463fd4a5161504e631a813915ce0fbc5628b17202a33b43d58a4d145e328475c4139827251aa293c86d0126149c1d2c8b5217504e62dd863518fe312c4b58139074a2752652c2df1cb6319c8be805c98ff31fc27a8c4b1a360a1c4b6452794e62a8c5498a910a7e149c5618aff25e226942dd917f19da292c5178a33134e26cc4eb916d0b2a1a0c21987650bfa25a2293c53f102e32945808ac528c616ec6768a2f1452269c48b8bd91fc2312c1e08526994b329454b4caf915a22a41dc87e71ab932965478c7f8c9616ec31a853f1e3e33b261cc6cb22412ff63b28ca491b3130477594488a4f192c2dd86350a7e33b45178a33134e275c787916d11b2149a5c5c0fb0c352abe2618249001d2aae2fb875f111924e649c8a9b296a504a4f1d46b15c927660f788c513b217dc4c594aa93b307bc0598661187107be05981ef156229d449c864328b124e605986610eca225e46085f70a72223486990ee90ab17dc50d47a390b232a2385d40d1585024e0498aa08e1318d45f78c27195e45b2381c1c3203618fe1158227051607a2055c6bf0e05024e04980ab07d118de517896081572a6c31b8a9301564b8a0a1c48b0de102ae54994b515461d94548814301663acc1ea86730a32142c28a88c30652190c5e6884f111a39cc421885b057a4c342dc90d1015613b41b691690051050e54888c3296a0ca4059814f0286102c1b68a93154602cc3218765118622342dc930d01572a5c31a8895145e28cc4d389b313ae34ac7cb8685015628f231bc0b30c8629d463f8c73150d12b611889b087d340bc05943a593663f2a11dd437016508ce1968bfc84632fbc61389c31a722e2a0f7c0b302c3190c76140938c6e190c0358add16322adc0b086630cc200e40c38f7501261aa43588b11163e0e9446382b70f76200c4224093830e0b34576853f1632190c3008aab1f2a26544f789fd145e278c04989df16221f545918b2f0fda276438288b308b638fc4c681ef1fda2c7a0f7d0e70f4612b2049c6630cc200e43218b27074a0ddc29f8aab13620b344ca895113de09e446382b70a7237ec42687e710061e6c4598b1f112e1df41e3863d0c7e08c411988f911ea3cb449c891508ba1c14049870905de07bc0eb416180d62adc58c8aed15ba18dc59583e90d4e1aa43588b11163e08ec1eb81610f861f54098911726f90fa60358ab715ba2c647b3823b8e1601ae31b864300d6198c330823b10aa2ac401c86a90d622abc55983e928b1329e45b8f1a90ab198442a88c50bee30e404b898b86661dac44648558c864f6432186610cc65154358898b0d661eec6a18ac68d67075401c43e98f76075211dc63700d6198432183e915624f6446286b3163633448e88ebb0faa40cc13a823a8d672b5c573853f18722ac41bb82cd132a28a458b9153115222541c48387115a137c3f78f2c883f1d9c20f43e98c6e01ac33086630c860fa496d80390d6630e4a2c46b385c61acc45b889d114209d41d68123116e07eca2c46b3a8b22a9455c82e303aa1e6c5ac8a2f1ba2267a1f4c63700d6190c35988b7113a228413a885519a247443ea823b97f221dc27684eb0cc217dc35283e907ee2234443876b10b2472c30f8475001608ea42ac855194d32e619c888c994f37bc6538a9e90ab22dc45082e3113a09d41d6812303f717dc0fd46b38c6e01ac33186610c861acc65c94af118a215404b4cb98d6630e69868765134317dc29c9095003243ba359cf830d6614fc16682e32012265451493f100721e6ca2a81d591821d9429c8cb880d718dc321806b03aa2ac461c89a127b130e60ea8ae715ae2ac41718b1b27d64a7c61c41d58c860b8c35486b103aa358c5578ab311521fb455a8759251d358e0ea8d630c864b9c0ea92e31ac70b8c63fc76511e6213e4618333057e39cc339814f1c7507565468d630d52213c10081d51b6d213e1718bbf11e61d9c94f82e3296e213c77649a199a247446db406b8c6e190c63f8b0115ae2b9c55885bb0a7e0b3497f8aab133e26844e98a2f11ca01ac988944112c22c6a988d1d10faa2c5468f8b16a5ff2ac432193d898ff18dc3218f7525fe31fc973cc7315d531fe97f8c7f26224bfc32192e723a22a7c81c88a8a5cf5204973932f98e62c12988d2ff0c8631cc56d52ffa5fe2a32986c3350bfa413297fc7d515222a4c54b8aa325cf14fc345529f8bfa005c3b58eef0ce605340a18e1ea4cb0c4451e4f75a05e18da776ceed1611) (ReplayFast.packedGroup 6 0x2786a1b9114931f09d41db48d98bca1ebe3b58882863f0c7c44e42e1866e17a470641d98ab60b7416f800f098607dc6df8b5e83571f0c917413190b22212009c0131525024e0ec8894802706ac009832910da024c16b838d060a04c44618b671d220b843d788d906d24c34a5e48d99d1a10ea3d7c32905ae0e341828e91261a1d94a5e8bcd06d2215c42c88d9087506ae54d87af03562a6a46cc767109e236412d861b0f8203ec818803883572a4454b813105c2004c3ea886d01262a8c54c864b13c2230c3b28a73169a2214186853f0b7613d4354863519e6433c52c8069134626a45f789a70e62312c5c08bbb132a2e1447189d30222263c4b5845b05a206aa5a6c85b10ae18d42dd8d1b0fce251c15e92c9004a313447049e191860afc3b38333109e221442c885b04b6009c3e0838f0b2221141dc87e71cf10d7ea04892b0b762c2c58b8b1b28c61eac5a68d2a82630b841af8131002621b4049844b917239ea1afc2e100264744a12835da8222a6a170c01310da024c4f08e91071a06f40e2835f0eb24574461885716ce0b848e2893d01fa1f3c378844b001d0b860e281bd05c202ac3dd835d001e2d4401c4c3989822d06863861e93c3004c1af886d012627843ac86bf05c202ac3dd90310de630e450b87f9088e48cc3768039001e0f345a04c398eb244a21afc35f21092c764d38cda86bf38a454d886d0126004c3809233264a164416f88611c221afc1af8db08e0330e4380435f802621b4049932307720d7c5a08d630e0d0d7e00986bf163a4c8c1dc886d01261c04919859105960b7c6db879b06be003a6dbc64b0b76463c9cd8a2a9b634cbc007864309860d7c3108d6381ea3dea380d0c70e0134e619a822e98731f1483e4b1d80263344a40435f89860d7c75a8790940f070c6e4401380262a4a1aec44b06ba2612009c01313c32a6c3d7ca9727be2a721aacac729362c72142c9e1164904c649593bb1a35004e4368093002604c414282d70d9a092461c92c7100200e407d8369289e437a142c01310da024c16b828510ae1ebc4f98eb310da024c00982d7050a215c3d78f9b13e6053c1aa910093e703f442e8db118fe1882142c01302620a14436809305ae30e46b18a070016158c07e8f9b0f4634e46db89f3232235c26dbd0e1097644025c0c53f1701358e4368093002604c461c82d7065a266450385631f362d446e490e10f7e12ec7a04b5181fa158c16b8d391ac60c0472d8b509ac703f42b1805d1d922e1a69cc07101320172503c86d0126004c0988c3905ae1ebc0078859140d30e64018247258d281e2618013026221b404989c900720f4ca24802513091ebe61c800e82630a14436809300260b5c098885710ba1b2c36686e9119e003c07e8233249e1e8c3d789f31b6235c47598e5b07a527ce07e82d721be0bf425d805d1d9218823d7c85d21c212eca1b86208f4710ec0e482710dd91ba61cc8a07228e1f243744131850a21b4049801305ae04c400482490f5e233c4f9819f0f46079c14b829919191e8e436809305ae37241968395072e376c5bc8eb50bfa1e8c12d49f390da024c009828502621ebc4958249036a06e4a258df909ce34745d747af8492002416b839921d23b5c1b480f516be517c9d6944a826321b4049801305ae1ebc69c813106060c2419794bd06d235c4120824707a627cc8c84131a1be0e5425d89f3001e158c07e8b950c4204c49be4d3990da024c16b8d39039210ec1398271275a0d8a69cc86d01260b5c0df89f3001e158c07e8b9516a204c4339937d1cb631fe25d90de972b2e543f24b518ac6096a4f9c4c30ac227cc3f284ed222a2724765867293e715842618d728f5f0b5c1cc90b90f5e0c0c43d8863187249423d7c2d70f5e072413993ad1ca51ebe0df91470f92431c37442e5804a0b923d6c6f30dea13b47c382e580461f82142c86d0126004c16b828505ca1d643d787ad13e6217436086c3215e03f45328c670fa207141ca919116963e6a532c2d7170e03f476491c505fa01724f9c9b513e600340de8bb3004a0e5c07a8df91ae2090c1e98035098e4c524f9c9b50ff224f24dac023038a2eca49ed0df005203d48e247ad8f5e004c14282e50eb221b4049901b127a1fe436087ad08a214d40e190d11d8e4dd249ec2d721be438418281c5297a47123fcc7cf1be91ebe172886d0126004c1a387cf0eb237d442b8d588f5b4384396c7cf08a23752172c285152e192c760428590da024c00982d70d7e0a143ac80ab0f7640c437981bd08a2261486f835d07a6396c9ba4285802621b404982d7050a0b9442c8701264a26121a3c32f068d1c0635f87c5097635ca293c761065a47f21a3c2d721be438418281c500f600a2172d0c71b350a1635f82d7037a092417287c702af1f146fc403b8dee016437940139526004c548803b15062c042dd8ac50a7e21b40498347050a2c6ca318ced14522f64625828702ad0d1e68d8b008077004c436809320e600ec3f387ed068e1fcc7e48b0516061eec17086f320621e443c9803904ca03ec55792c90ac60b7c5c58e5b029a3ec201dc86d0126004c83982851522149c5668a770b761f9c29f86d10c961fec3f98fb71f662b1c35f87bb05c202ac81887910f261c2401c8433136204a4557916d0b2a00ec4d1870116a20b3c4ca4527952241cc29387f90ff6))) (q (q (ReplayFast.packedGroup 6 0x1e6c3e3949319f221641b6885511260c3451a88e711563f547db8c7ba0a62a7c533c2a714b1087e04583b926f2022c1dc86bf043e4c6c7bd80f514ce302c30d4b55a38638ea533c033006e431c0db8a66843f1c0435f801301160ee4765821f15461d7c1e980350cc603ec40986db0f361f1ca498cf910b20db442a830d112628bc4558fd519ea2a4a36dc6631e75087e2fb8017066e52241e98037043d056e39a90708117022c0ad9414843f17dc3b580171f7e0cdc877869921e9056e00988b703360c7c9e5408b802617dc3af8ecb043e022c00c8cb90db600dc8778693170e056a36dc08b043e004c765875f16aa079c63d80390cc22e1c36d4b559ac6004a045c21f0ebe2d5401980a51bae158c16f80fd00ba022c71d4dd7a15e00cc01b8dd7001e076c0db912c9baf111c73d94370b252d56009821f1d961d7c6b18c7b007219845c390af16aa375c0db82e51c8a1bd47138451088200a26ebcdd716a93916172898e96ab2f845aa4c7b9d961d7c2fb866301f62e1c051815102d231ec44186991c8a4fbc2288f0b0929358e1ac80390cc2358a1acc6631c7d087e0098ecb0ebe17dc7ba821f1ece00dc7c1815b00160b7c07e8e3b18ce0dac1db8025098e0d620add0af1f260b74121836306d6056c07a898f0de53e0e01b86bf048e3e0c14c8f871f26323e16f8c8e9f0f3e1c7084f9397c23d4a7c1c2470d7e323416f8f829f0f0b740ad912c9f07091c35f8d5d0f324d347a94f678bee1d7c765821f03ce3d9c01c8e370cc221645c386db288e00e27b3c1e70ebe17dc45b821f007219845c386db1ac713046b146dba15e3e1c36d8f67088e11443778f83001d3d9e37a8f53142e3d9a36dc6f10de6111c50b86da9f0f3e1c37a86f105ca4b627c3c44708a22df4007815b0de63e0e22087e082b7285c0ad92d8843f198c71f816d043d3dd63af80130bee005c7df83371eea00cc87a8697170e029c9844f75a4de07a40db8e27213a08aa1acc24306b22d02098c8c10d42186420081309ecf0b741b14353a1be0d4c273861c9ecb0b5c6b8836301ea03f421d945e9e8309cc7c34f3b81f62e1c9f78e450c362abc42e87929e7308e4993861a9e5b216430d4f1f806600dc14a908906d60d8c11280f525b13bb6146884a84732e1c12182390b26003a775c8b7063d3b2e45b922a96ef39ec5bb86f09d93500c54949e393c62b9a75cca4d14a209745254d63a22a2e1c9d48d630c391c2e3858ac49d1b04bc1f04e7b8dea09cc378421f81f6087c9f74cf5952233d451e4e3f88ba03ec5c38707001d1176019803508b9087e34e84e31c89066e45b88a1113a39ec1ce922d09d62e4c350869b27de17ec0bc40138026066c0598643043e492ca1a4d4180d20bba0cdc0130336190c6a0821f24963fe26ffc3f91c75066e00985e51a82087c433855b1b6e16b42d88335261a02742348465291a00e4406800f0796090c16e836310ce156c443886307fa066c8224d5585be03f401c805d1c7604948854d418026087c6ff8d410c86219c2ad8dc9001e3a6436584c3048e35526ffc5e510ce156c2d684651b924dd26a0c66b0cd244446b24d2b8666230c6ff43e983d208a210fc21f07d119f631a947302be3d9211dc76713c1087e11d876500261794433855b1112087c16b90d3065e218c33e8db108d211946a0872d8ab60b5c4318dc9001e03f44f9866b23f600e402e82fd1c7519f619782d70bca219c2ad866f0d8236dc00786690cd603f401c8e3b21be0bec396421f8476004c2f288670eca222433e83391a5638fc10f85e510ce1d94444855b230216c42d680c508d211947d08535098e186271fc3a50eca1794433855b1b7e19a43358e3f1ca6003c3608e79888e3d4a729c6c322cd38fe2ad82df01fa026c01c805d00de1f7471d92d92202371c6ea4e3ba8620da26dfc5b10b5a026c23290af22ce003a695c0130bca219c11d8765111219f419c855b1a5637246df86431c7e38ec0074e3f8d96130c74c880320ad36fe2ad9181243616c263fc84d10860a3c1604bbb98fe1e525cbc6351b7d19f65dd801310ce08ec3b385e517d627846ad88b51b6e2a5c3218b971e7638a433e4bbb8026219c11d87670bca156c4f08dc91776190c3358c311c77311c6b24c31801e02846184e298c6a29cc6df8a3c97772eec9ba49a5912a224c5b487a11349383615a82289b930b747fa4dbf9f2633b26a0c21f1b6d34ae43380ab1b36111c5be4c4d893a126c274853a85c30cbc808423b85c208ea60bc643280d278619b901085c3004c2f282e1119e27840098c4d1a8250dc433855b0b62305c54c8867249e34aa6a0c2e1119e004c43387ae802b172400a4c4d85c2233c79c801285c3278400988670ab631346a085e513c2004c43382e1279636de2ad8c170b6136c624d842722f10b864f08c4d0026156c1708a992796219c2d68465001e36c469583991d4536c61978d2ba77633ce5398a9d151e2a7c9498a5885c30b84009479d95322a743ce8a9e989b31342f28012811704940454c4d8026219c4f08c4d0d821b0c00793cb0ab652342d84c4d8026179400989e10ab6219c43182dd05be4f2c433855b001e16b421486189777156c2d685b108521aec31049e193c21b2c366800f286e2e1a5a8c271039d2d3613981ce93c3004c433855b13c2459c433855b1d5d) (ReplayFast.packedGroup 6 0x2e4416e835b0772022c43283b7079a03ec4678883110a0c345fa8bbb16ce1c8423c81dd031e065c2fe8cd306d24bec5aa836d11262a7c51a88e71d0a0d525fac08b10ca0edc07d83cd05ba09241b49315119e022c43288830976437c2fe8a8f15222a8c7148a9697232e445d8c75301152e460e5808b10ca0edc8638b8a876f1b6c6388bb10e410d6e4d0808b0ea6072c045835b076e2eec432872118e20f3407d8b9097770a6c4084b918116072c1ad82dd076e07740cb8369073207bc5b5ca9916a72a74596d38b19e50ede16e91e50492228c1b480f516bd0d6e432838f0a9e2194431835b0c350e3e2b18b6a8397022c0e5874d170e0edc2ad85d5196233e41c743b783962e1c045874d10ca175465983b687ef201466243b7970e022c3a68865076e230c1c782dd19be00e407d8365110a0cd41fb91d6876f0e945c3808b0e9a21941c782dd19be24f401c87ff01f6319c1b2836b03220edc557c0251b950ede1db8701065e29ae051818102a11c065fe8dda871f2e1c045874d10ca003c2b086190c3603ec1ac86da8397022c0e58b87071e156c5fa861a8b2711ac8f6450f88de2d4a1c7c5d5011508e616b8ba6839f22e447f41cb8e02022c4328b87089626840e58035006e2e445dd800f039e1f6c11c875308d633145da838f139a1f9ca508e2708663a441b692fb25de2a8c58689a5145e279c5968a6b150e1cec52b438f976a389c91984ef0a1a142438f4239806e219428982a30966143c3aa923321fa3f620e7cbbb170e022c4328747176a528471386f508a248ca0e5c70108962e1c0458865039621842b08593001e08e43ed875316ce24f438d8811051e324c14a8f3906c6185c1c69233071e46140e78333045108e604581cb0ac221945c38593001e1c0422588610a7a1d1c35981ef16ce24f469c80f508b22044649829503760d8c014836d08a22a7c378879b25c208e45518e41145e269c5bd9494847308e456c459383962e1c0458e3f13b2153a0e5c701170e022c30c861b01f631ec01c81cb16fa0abe97a800e84732c0c5748a2b1641072e11c844b10ca164c214838f16ce2abc1b1874703961f6c1574c7b8e022e1c88a825b071e38440074701811631ec3804cf985ba4bd263dc55b170e186c2ea8bf590ca218c16e928322b51c06045893901161c044328037006a1d4c662880910052eee01b80350ac24bdc30c4b91970e202488a8d5d001d1c060458b870baa1c024f9ce3f27791c063808b87119e022c43289f30ea622145b3846716fa003c431893d1022324c79c823901ea0d8c17d92d896cf1c9438f829910212abe432875503be1c924f9cb87011638fc88a800f13b335744058038934324e4045498788ce43724c2cadb0fd62b6249ec72103c2065c83b470181161c0449cc6c70d924dd2380c08b10ca1c04401ca9f0f5b2a5c54987819a3e2a72380c70110c2261c3e484bb1146345430e470190c6096c5c887cb11451b6e39290890e3d1ace3a386bd25ba1eb2357c00f0d2b119c223878086b310a400742a38a26143c38f421f9c8e4dc437841ef8c3a372c2729048831b23043b38fbe8167009c12d408b802601ac8fa801300d6197c059819b282a156c32f85e110ce36fc6db406b802621b4045806b03de27644628329155624e2045c013011606349868765134219848c9418d8026022c46285f71316063416b8e91071a0ca45b3926b15561044182843b02ee52f41b4418d8026022c46285f7031a0f341e580390cc20876296869a831b022c225818d282907e675c8a54831b004c04588c50bee262c3af89191106006442d818d0cc2198c87785330d2a48cc2068363051200e20c6c5f7118a1d7c441885b10ae262ca3692331e5a0d8c07a8a1700524b940fc408b802617dc04588c10eca14e410f821d112e19840c6421f86b2198c0a086a2843b087c00985f701161d94460888310b6223491285390d5e2fd4330866321de0a8c3b2821d0072212c42682951e9a263c1b146af91822fd433086630d661f7407a81fb02460d9210fc01301161d944608539043e2fd43318359a0aa3bb41e9421f802617dc04587651182223429c835917ea1984877821f054732e406881fa843f1d9410e80391006212a045c08b043e0a8c0098eeb0e021b6c49e90df0fca008c3578f40927b12ec9f7910120aa0f4c5d78293001e1b2c3cc46db85ae1b6c36686cb001e03f44f986610cc600e482a8293177638ea380c6bf0e021b6c3e38df9048e1e249f783d28db74c6c9d686db1f460f4c2b18aaf27dd087e10f808b127a3d941cc9414927b087c04580130bee1d7c765898518f6215c49e8d630a66114424f8cf90031358e16b90df25aa1f8249ec6f30de206f40e28451127933e69dd8c7b10b2215c3af8347004a11445bb8e688efb1ac43be4cf58e6a34da63dc75f05ae004c6ac885518f600242b180fd18ce299263dc0131d960b5c8578863218e06f43d649858e0226125aacb251d0a2c8236dd31b275a0f4c331825a843f022c00982d70bee304442b85270ed60cb444688b72829022e04583b926f2004c10f8eeb2829087e04583b900263b2c10f8f1126f21afc1dc86db05360a4c98d87990f361f1c7bd84c301ea2d541b688ad1126190c51a825b11ce216445588551faa3edc1868c7a8db71c041dc83d3006a198c07d88130db6)) (q (ReplayFast.packedGroup 6 0xd5c1d2808b0e9a0b7c36286c90d8e217c42e80b310ca175407e8691006e201c7598e3b105a16743918c710c2516762d3859d00ba0bf4444482d996620b2359c6bd10ba219423685e51b6216cc44480c50031153e045845d06af022c3a9835701160b7c36286c90d8e217c05988650d6619a42a7800f0b3a49d407e88831bfe2222359c6b301160b7c36486c701663acc7cd800e8d67022c3a982df016619841ab88c50cbe022c36486c710ba219448c88851106306c0528d55001d0d5e045875306ad0e3e5c9910086af022c05983570d6614541c746b381160b7c36286c90d8e217c059854f006e003c07e869187a605722a7c54f18e22eec391454f8a9e00e4391800f0c270a44647454f9bb20a54647800e86af022c43280b305be072c33086c50d921b1c42f85f71106222445b800f007203f48808e3b1efa131c24f90d319650b7e05986430116219416f874d04860d5c0a7861310c2153c863461381660d5c331808b05be1d34098866b109e053c07d803310ca184c3ff8707208d184e045813105be0d5c01980b30cc619ac07d814f0e9a213c309886522ce1a36019868c8c271d34432800d03c6119c392446f99be00e21c7c46d0ce50b7e059835701f6053c1c78707218e02cc1ab814f01f60e3c383808b10ca11bc6cd82df0d5d11be05983570262053c07d838f0e0e112c321846f001e0b7c4708c6709762e546ab446f871e130c4e48356871f02cc1ab814f01160e3c01980351022219416e846e871f1acc045435781161d4c059808b10ca090c01c83b703360d5c430946686af022c67c808b10ca02cc12183b70072066c64783530db604c400789f3085223141ab840d0d22220a1abc08b10ca187c1ab8862826302cc321808b10ca04c43a68243071e0b7466f8039029e153e65f893c871f022c09890c704720e94059838f01f624e4007854f085227222a7c08b016604c4432874d19850e3e432874d04860edc1c7800f0072066c647438f90ca1d34121800b007227cc40383531182072c42542438a2a146438f41318166022c4328131071e0b7497a8613048600cc0a78707102211be3a9893c871f022c432838f0a9e022c432846f071e04c453e80fb001e3124359c7530d6529f604580b310ca0e3c4318bb110ca003c4f986db116e10a44508a7d0c3d11be09880b30116219423788610c262abc1218033029e0dac383819710223fba121c8650072090c1b58753076d2abe863846f811633e4045875308dd27ce33992830db511be23781310166022c43286b313e619cc36d83b71aca4a0a4f9c6b3011608e405980fb1272003c4ecc4c3139124e60a6814f19491c0644888950f564cb2359c46f026202cc045886516ce1acc0198eb303360edc64792828d67022c09880b3007203ec0a784670d1b2df40aec15d06d511be04581310166219433183b71b5611bc40582470f32323c77f446fa79602ca1a9c28f05161c820e5c68d0d26220a0cdc291052a1c82098c08b10ca02cc28c8515226d02ce04589390396022c43280b303361d3446088050a620a8c42586a10d3618742fd81310279066e04581cb03361d4c46283530115066e045875308de0034004808b039602cc3808037006a066c4328bb503ba063c1e98e2713b21acc72286f293b321942fb846b0a5a22248bc869d01a20062237c08b0166431c0e587010336219423787470fb6016428793b088df072c04580b3218e00dc4328bb50546188407e800f08de1c7c28681e310ca17dc24e821111111c065aa84c1267502ce0e5808b01661176460874d06a50fde12087c10f2502ce0e5808b01660d6e462909686a7219480f40b381161d4c1a982dd0166022c432835b07ee2d8c01980fb10220da40cb872087ef0b740c781910e422eec1b1435b811621940e5835301662d9c2fb88890012066c1ad83f721be0e5c17d90d30a662d8c8ef8dc7093d0fde43282dd07ee2d445b18033102224f41dc88ab16a63eba1fbc2dd03ba471c408828f1db62eec10c8f1e86b7072c2fb800d0012066c04586b31c8a1bcc37892d908ee048c34e435381161d4c059808b10ca2d9c5c3825b88ce003a059c08b0ea6022c0e580b306a6096c891824905ba21941a983b701f60da40a0871f0e4246e40c78cd30bee0d5623b869c86a738fc4ec425b972202ce04587530396066c0458865218e02cc12d8353076e2e1c4f9800f0f8e130c01c880b17d10d4e0458865218e117475741cb811624e404583550e9a21945fa8cdf039600d41fb41cb86b6022c43283550e9a2fd466f82dd03960ee41db83cd01f630146068701155e437c1ca83530a6a0b0468a8cf38e36211a557c2dd00120da40c88aaf28bd1c06004832d036a1c02606c74d10ca3032602cbf503960d541d282dd011621943a683b7079a03ec1ad83b919e60da40cb8c049a2b21946024cf39b9632ce0128e8686b72fd41aa808b0e9a072c1dc88650ffe09245aa87210f2607743dd835b0ab6324e41788ac98f72dec5514bf581160d543a68865218e2fd440282a30e3e188423793ae97eb0d540e5808b10ca1d345c583b686ab022c49c835503960ee40458753011600dc01a8865180633125aac4c116a92e4616e92f501152d564048bae969b08f41b449a188de10c21aac9a101161d4c1aa435b811608e45c5803916c62d3484843558396) (ReplayFast.packedGroup 6 0xacc1144e19811a026400785d508ce4ac424c85610a6a386289bc0c1055a1d5c2d18331002e4ab4061830b210e00e404c814b001e17542038467040e1c92894c46b224314a424c511781820ab488887570662005c95680c30bce17cc2fc85fd088613b400782db2166015c0298cc7060a0ec43ab85b906da0e3488b822903be0f5420788c917523b9a88bc08d057e187c70c5111a57a11445f84e199c321b3c51789b32222445c86a8afb15da41e4583511795f22c1483c8aeaa2232bcc57f907915c9442e4d392b2a1432c6c5898d13164d1b3e3a08894855b005c19880c119d2179c2f985fd0d9e0ab418583a321f933a63b18648855b0cc42fe80c10be6179c3678ce9055a4282674c85f2542331c0e190fc8d9f030c0608331002e0afc3b491750c9a063c0e1909d176e0e8415685351a7a003c36790b31cae486442342ad836a070c2f385f3018217f4885800f055a110c88890fc855b06d4885800f0bce030419880170746331c43080a7029633a410b82ad2561444600b87690a6a0ab424c510b8386179c2f980c10bfa0cc400b82db198e43f43b48535055a06d40e18499088613b400782db198e43f415f884704520a640f450fd965e278ca04920723a943463a0862315f942862f392c3037e03040618bb7024e00a284ec3e9210f00dc01982b3045231c42034f9b8662005c735849d093605c42748ea9976e4a7401442ad8662005c156809b08d2119404e800f196f32dc01c42ad8662005c15682290c9a063c2d5c1e9006e00cc86842ad86620afc1598f9b07fa1014a4291ab1cd616ac2fc886105b60b5c754800f0852118c30c88131dee0ab47604f9b8b460cc400b8d2f0b560b6c16c863f014e0bd40a5816b081516ae15f8331198e372c59791d513c6481ca048d3307f644fa2d1c331002e4e742d1822907fa0fec6508e6b0bce21ac198939d002e168c11483fb1cd6179c2fc80d3227e0acc15f885b060e06d49c0885723fa21642d580390132427400745ab88d63e1c39187e70a32186484345a38662216c18381b5273a0e349c08cc710ae216400b82070b5646ac73585f90b46077c38c871d2562003c85983d50072103c29488c9093213b477345ab8662216c1838207036a4e749c0801702ee05ac1ff8ca10b5603642f3886b002e0cc442d9381060e06d4103817702d64e741ff85ab01b2179c1d090a110ae47f4650839f071a37ac0ef87190e3a00e45bc8e3d1f3614a486ed3cb0a3516ae00b80c30b56077c38e80390a5212722d5c1e9006e0a6471e8c4d0b56434623a90cf8016029a2d1c331002e46ac0698e6b0b4621aa859c099215f05ac715509d88ce4ac26c9c6bd1b2542161948ee4a0fb17c48fc5077916e2272824d2291665342e4328d0aa08f0b5c18290e10102473a822c8a11052228a821c8651a0940e6546915314e540b60cc885b10c2217c5da872110161e0c4e480389cbf1af472f501f846a1dfa809c66910d211b45b34e8b957a16f455d47c18f823a2c422500b838a1bca804c74b17a91486116877c825704ac08485208f4f1e9c3d488f4864329741908a409feb2b642de8ae89fdf06f401d4fe18d7a4a9a7ecc16b28011f463e888469fab1af43a2871e99e333c452185c7149115b62b688729d0721647414fcb81d206141a8437b944a4e8c1bd4fc9832e078a7dfc64d1f67063c0f44fb181d20d427d7cb011a262bfa513c6c9144d3c7e0de90c69d4b09941264b0f8d9207745da402d805a2c8c78f8b0e805b3a940168a6e9f2b002c7ca4fab86e23eaa7d0c6bd23753e6e1d891831f0e46cc24a4f9588ca47a27c9c0170e05399e7338bb29f0f460c94a4f838e8e1af436d4f758d8a1d5442543b58812103c9198bb704ea048c1da4f678c6a515a7b2caa5285e29da647c757191d36ae4508dab11390a2641d82890f253d7620680c908113d5e90a887089c317cc2704f4183be3cee00b82249e733bec4394f2d8fba363a795c01721dd3c7e39e8a6c9e230cfc2034f0b867a088a77fc76324893bb6a148a729d3f1d2435e8e7a995b0cc46564e3f8aaa451471f4ba18ef62e8474f44dd8cf23cfc90044d789ba135c3414eb988ce10c2757c3f907fe43d2743c757044539a61fb8f5c9c7f155430d8f912085389e3e58f569b1717bc6c54dff857606fc1154df98d8606ec3794ddb986600a445182710de5375e15d822b04e6211a6e5c32b23f936fe205931f081d36ae6f690129b4b03e430d4d65a49221ca6b1c2b9080e082413b4d55a8162ab268fc4e71145345603c8c488a1f1b1c287803899d305ac6d24cc383be4a62652c4670929323e0ef872298930b5c768839504ca0da2606c4291d4d3016363886297eb2e4487a4be999ca31325cac30f147104e62fa8138972305f4090858296ff1fa46fb4b698e7633a25aac5f118212d4e2fa902c955f0cb49834a7da8d22ac24f9cf2b143d27b62aa8b7f11423cac47585868f5f17c43d7493d8ebe2f4249cc9ed1041213e16d8ba69097202c859482d90ca402a371c8b711051a4645b86e28c270a8c21486da8b431e6c37892fa8b3b202c3cc454f865e36821abcae916d22e0216fc08b01660b7c36386c90d8a0d5c07d814f0d190d5e04583570e9a0b7c364885d016621942a7859d118634ac5e688851106175430986690b423552309c6731d66078c907459d8a9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264656816b0662005c23d876b19423abc2028ed707d111ee05d8099195a054c00b833101b201c403f805f1996109c21a8649085910d61988017057e14bc114864d093a063c231800e885b2cac156cf9b165e0ab2213cb2b0e561d8c3b48f9b055b21bc5958add15f62bb490990d10c8a4012060c0bb0132005c19880d900fe332c0608eef0e561d8c3b487570ed616aa060c099195a05ac00b833101b201c46658673058e4f3400b8331013232b40b582c7199603640388b7f01820ab2163c1b5250e00e2156c0170662026406c81e580e2003a060c673001a157439392cf0b66219c33881870c7e4ac4a4140bb813232b40b5801706620364038807f16fe332c1d18e19001e03040f280bb005206fc15c864d0eae1dac16381870ce1079623284630ce5030600b833101320364038807f16fe386400783a3195a05ac66580c108ce118c01c82b3041a07948ba82971979083600991e7030e06fc31f41e58132005c19880d900e201fc5bf8e19001e32b423283a3199607941f98ef71caa3b020f2c099195a005c19880d900e201fc5bf8e19001e05ac2318039056610b4215846508ce0e8c7ae88b910d6079417c886283cb005c198809901b201c403f8b7f1c32003c2328ccb195a05ac231803905663bdc216842904420a6414887991d81030600b833101320364038807f16fe386400783a3199616d405d8029037e412c974877910be0ae4326875703ca1da40f48299052247ac88b40bb8886126c24b87690a5225f445140998662005c06082ad0b461dac0c3809919ba026c04e8b7f041a0e8c70c800f08ca157423d8e0523d2331c1818857017606fc10b8029080e110c2138435092d11ee06082ad0b461dac0c3809919ba2dfc106809b1c32003c23283a3013a005c16380390ce20acc45f9126858f00dc28581e9092e412c163420d841a11ec213c099013a026c15685a30ed6061c0608b7f02020cc400b848d101a0acc14b8221209606d4014800f088612e423284270861203601c83d508d20e3416b836904820924014800f088639fa246c09d01360cc42ae800f036a4a1c3bc83d488f7083406085a30ed60ab404c876319ba027404d87690e560cc400b87db1f2a003c87e81b5091a11ec1d89287007250248ea880d0a36199483c4f9581822dfc04c82ad0b461dac0c38017001a11942ae8427086a125c2218bb7005206fc8258b4b03d12dfe198807b0d4f05c47354435891a10c427185070991109e04c855d08ca027415685a30ed6061c060801710ae217c2138f95092e142c638904b0ce214cc998420d8b461dac15680990ec6337404e809b030e1da439580c10662005c83690fd001a11942ae84970a3a44dc01280270a6614a42718101007210c415988570d963e545ae92fb049e190c1068e6b080e0db4180822103a21a9c3678a2f13e22dfc21a8d5f27922c1221acb23163210d458f4b7f95ae2b6c5bf8ad88d4f4ca4593420d90be1a9c395815301764a8418281a1041a0db414e87e7227e279461386d90d9e2c4a89fc9d3141620848898687160944de0608331226e39ac0b88ea8a26f0cc403d80bb018543f6952800f036a4a1c01c8469092e14a45db8302a0db026404e809b055a0cc400b906d017605c487e80391d52110c00781b5250d43f601b90fd001a110c0f4904b005143f6952920aa0db026466e85a30ec61dac156809d0ed21cac0608331002e39ac03d80c308864fec0da9287007250248ea906d20f3357c495506d8cca385a04cc331013201fc6bfd20d28c1026615685a30ed6061c3b487630e5603040468331002e026487a815302ee2cac6bf886f15b935fe5958f9b10de2bec57692130c8a35fc83c40998b461dac3b18769055a03041988017006a02640b58e6b00f643f423d848108ea10a40a580c3029a1cac34e906d09de16ac5af91179dee3b0287ec14b01861dac3b487630e56023487e93fb0886125c28e853309c641b45959116a1fb052c061814d0ed61d8c3b48e1721f9445e7cd886f222d434684e90d10ae5445e56e8afb15da41e46bd909ea1fb1cac70c85aaa13b150429f8ae09f372c1c58290d515fd38660da82d907464ba22d5d4091256357c8ea45a3855a030419880170b4600d404e816b0c9244fc2d5800d22f516ae06083310b4605ac735807b013a0ab400b8649006a43bc0a5863f037e0c0401489cf09d6228ca0a45a3855a030419880171c3239ac2d18f9b19d205c460885ab007211a428480a7093e002416d8cc70c7e07a40df822900520afc22790fc8b5703047cd82ad0662005c159864d045206d42d5809b2799386615680c10662005c03f807100f602ec65a93fb1c32126c23280a6996b00340da901b196a00e4053846922f138669fd8443176e00a415c909c855b030419880170eae4ab48a282ad007211ac7cd849d093601fc03893fb0a1a111c6d88c77014d0ab63ab8331002e4ab40608099029605ac0078e6b08ce01ec24e849b09d2030e5db947f0051030619880170b7217f42fc80c10be6179c1568757255a44440618035226e0db41d18bb7222e3862061c01706620ab43ab91450182168c06185e70be617e42fe803908d6456c5db915d0616081c392885f270145765db8757228a00e42359111014e002c16d8cc708ae104424c852f1191456e1568757002e445c894514583be) (q (ReplayFast.packedGroup 6 0xcc495c864d03ba02ec0b58029039a032ca508467088e12640678fd90822052c09280d2819f20e46c940cb866201bc85940bb804a009c29a81cd08a21f74679849881330cc400b8099084e033c3ab9145255a083401480bb057e4ae432680c1007205ac069807106ae119ca5040c18a6a44a440284ed108d02ee05d85f3084e08340148099019e005c1988757228a17e406082db00e242cc01c91111c5614a423591291f0e13b4065822904b60e346f582930f2a4372149c017019e109c10680290eae0cc48a280c100e242cc01c91290866444405d85f90bfa0a4c2f985e70b7220245048b0d050b435454f425b8662030403882db0609032e1fd83048183109c1068029019e0cc400b8757255a030412d8427041a00a40678331002e1d5c95691450132003c21690af0176032c02f8427041a00a400b80cf0eae1264275851d0be617e45f88f8705260cc42fe86c71d7211ec42c85611d4e1c943f382850602081c9654285817616e42fe85f3052617e47cd820d019e0cc400b8757255a179c3268c9506060a7c8ec836d25f60a144128a0d1416269c61390d10d9e2b7a149c427041a00a40678331002e1d5c956914507d20ffc038800f08ce110c24c420d819e1d5c20240cf884e02ec2f385f30bf217f404c8331002e0ab4163820d091e124c24280cf1d5200a403880cb20963864a5480c2819f0e8c19880cf198e521416d800f1a3e11ea067c18707460cc403880cb1c32003c06782b3080e0a6c1498ef71d821b2c8f540cf80e2386400780cb030e0e8c19881e9019e19b421a8c9506060884082885f10c205441f88f08886b061c77b80351026009c10b8407079a3b045af84b924ad033e0388e19001e032c1d18331007212c423d80cf042e10d4203447b90be21842184435877200e43368ef7179e146a106c2ad084e02ec2f385f30bfa0cc400b820d05720acc01483ff00e2386400783e9088634f424c842b25da0be431f43ff874602641988017198e38aca4282db02d610d2106c2ad058e109c05d85e70be617e41988017045219340da83ff198e0d7c42f82db001e0a641488eb323d6083488b43ff8c9a06d4198801704520ab41d180bb0196421c0f443e9874613ac45142c787460cc415f88a4855b02ec2fe85e70be617e42dc80990662005c156805f19d238ac0a982c705b60ffc23d82bf22ea0fa4182447b802e0cc467480bb0bfa2cbc2fc85f30b550b1e04c8331055a017c7158153002e33a405d85f30bfa179c2fc85b9058e0ffe3958769030e21bc7cd8b2315ba2bec5938b1115da1eac90986450a3e3872163c09906620ab402f8e2b02d6109c7548017058e06d41ff8229056610d6007842d888610b401c43ff81320cc4156805f1c5605ac2138ea9002e003c22183ff18e210b6231912087ff003c05d85fd0bf2026419882ad00be38ac163820707d2054c2138ea9002e33a42f985e70b7210241af88c905323acc1ab8535108e10ac214879b0c322a8477b90a10e82224451989d70d0a3eba1f4c2ad00be0b1c1038099066238ac2138ea9002e33a41ff835f053238f4a0a42c781320cc4715830b07f61932156c331002e33a404c801706620ab40a980d300e202ec2fe85b9058e11642d1842706620afc3b4917506ae193400694a0858f02ec2f385f30bf217f42dc82c6855b02ec2f385f30bf217f42dc8331002e0ab422c8ce9058f0b1c5768ae71a262b92163c2c715ba2c9c58392fd0c6a2e02163c2c715aa344c56b42c790de3ebc29f8cfd13622fbc2b994630c6a1cbc58942ad884e0fa416380370176179c2f985f90bfa16e4198801719d20ab2213c099066201ec0b88e2a87d30cc400b8ce9006602ec2f385f30bf217f42dc82ad855a0d7c15f8b2f0b550d7e19880171f7e08a2163c0bb0bce17cc2fc85fd0b720cc400b82c700e200e46748ea905660d7c156c769030e0ab21afc673045242241af8535108e13b424c435f855a3e1c5c3947a858f02ec2fe835f058e061c01c8099002e0cc406982b3210e0c0432642c78176179c2f985f90bfa16e416387630ed20ab2163c01706620b1c05d85e70be617e42fe85b906ae192415643578662005c6ff835700510d7e00b8331058e02ec2f385f30bf217f42dc80cb19d23aa41af82ad0ed20d5a1afc5f90bce19cc2f985fd002e061c1ab8f8726750d5e00b853509320306221800e81770264198801701b2332c5bf8cad00be01fc038815302d602ec06083e9058e10d41ab842d06be004c0c38426885b0fa404c8cad02d6005c1988757228a00e21afc35f084f43bc24d8c4d09d237fc014435f8ec61da43b5842c86af026400b833101b201c40608cad02d60fa416384350176054c03f805f1996003c21584290c320d5c3b5842686af02646568017066203640388ccb16fe01fc05d80c107d205ac1638435001e119c21584290c3200e4159845900be43bc31f82290c9206fc8448291005213ac29a87951dee278c495940906be16ec70a8356886b4f342da43e981820264931847b0176005c198809901b201c403f8b7f19960fa40098187165610d424682b9005214a424f84510b474754597886e891b11ec04c801719960cc406c807f0026061c0388b7f045219340c7800f038606fc86384631b624ac4014447b96fe005c3ab846b093a14a40148405837e0ae432643e9806e) (ReplayFast.packedGroup 6 0x12346358cd70e9a21945e6845d055e31ac6858373091a18fc2dc82e30c9a2fbc4d389d3145e044434286831122225426d826102624034170867d12c20e2a098c74d10ca2f34075845d055e31ac6858373091a18fc4d38a2f112a09841b685b9134625ec16b82df060a0d64170859b02621b3c2a0860b095236f43b88ac3083622ba2cdc74d10ca222c362859b04711b3ea4d8ac686b3269c5178bef13a62b940bf91ef00f601c457485d506b119363a68865179a11741578c6b1a160dcc246863f0b72192432682d705be434402f83050a9e0db46b6817e8c9b2af46a18aa88c931794635463f8bca2bba246c54f09190d6644587ff19460d6476a448d88ba2a5c3a68865179a2a3c075845d055e342c1b9858b1d9218fc51e42f3877235c2157c2af10ca0cb4685845d15462d545bd42af874a422c5518649091a189c54a83a50c9231ac2aa85830afe01e41798445055d12363a6848c8c9317c41d2c3a508fe1794831447f874a16ac3268aa30e9a21945e68a8f0e9a0b8451e845d07aa03ac0af8a9103b22a542e485410d0a274c61389c11122182c3cd864908fd19363a68865179a11741d282e105be19345478ea10a3d19362d584f91545192636287ff1f810e961d2854f147918a656a8dbd15b10e9631482df01d60e9422e83d50e9a21945e684931dee16ac547863f9526057c05492e10d0a27444e98c2713aa269c54c8a9115462f6478788990836312a314c45d0e9a21945e694ba8b57117454b45a38ca640022c8c36906c6051c82a452987720d8c25844938926427456744e98fce4f02258cdef151911fe7708aa282632bcc57e87a115ed03ae3a6886501d606f47c481311faa20a444185f710ca04c47ea874d01d6406c35e800d037a3e244148d5b11061eec3f387cf05260cbc37a8bcd152e12c423f94bd1152190c30e8ef4896315f423fced1278104c622c847f118204c223fc6bd0e9a03ac0de86f510ca11e4441413181d606f47c487cf0f9a1e6c3a6901b065e0c3435e8bb305b2219466f8bcd110220a47d081971f0a04c404085831da20d864778ec482631af44329231152e11fc09880ed1dee311c1b0447fa5c216445478aa323e228f2075c0eb10ca1d3423f4493a13a37f223fc44708ce2fc4274417f948a2b8c6a58abc81d71d34432817f110617dc432874d0d7a003c16d852702fe13a44428883096226d45e687f9005211e4235847f0156334c17d8529007249e407587e70b46124c0a58da31d01168e2b191c50b4514a61a98cd489d31af4294417f8d7a1d344da84e90e9a1af4432800f05b6149c0bf852999b23f520bfc8c10e9a1af4432800f05b6218c2b184b100b601445e685290a9e05fc09383970b473bdc76245298d7a21940078e9b05b6218c2b184b100b60144293803303c614a22c8caa9154e28ac55c4529918221946ac92e1116a0f5477b86bd0e9a1c844148f890de210cc23c848d18d60bec093815315221a1488589d489d31f746fa802889631d3435e8865001e32c425884e908da1b6a28fca97151e2a8c51e84a315190d861cb836089d31af416d85270066078a258c74d0d7a21945e4449385b603ac9aa448d90ca220c4608a96890b1d9c5f543fba1024f8c63e43f398ce45f41b242c59d8a190c62c81d99ec62a5a04fc1d91469020e2ed886707f622dc3b5888913c2027c04184532195076647384348107432c3b589e110ce176c5f583fb07e6020c4338bc508d2317445b81d90ce205241e8844f088a22e4162847ba45a2df41b242c5982e31720ecc643089e22e42ed855311f60ffc3358f911efa501c0ec922d0b2238ec1e940838ed6278443385db17d611141fd88b907e6154c23d8d8d08fa020c0118dcf22a223ac9fd91e100660b1492e88a310c61b346f6408388f645442ed85530106160a23dc5db0aa60534230d1e10b0510d654b8a73147a2a3c7fb8a8c885b016450f442785ba2d32202d41b00510ffe7ee88fa87f7219c3d743f38ece22d47b5409fa15a2f5c6ce804b013e23ec3388eef0a32084493443f1835a1cec3d589b887d3230c62d40b58c5202d21eac74115fa2c243118ade86af199493141138702044a163cf7300fe3cfc156c44f0b110a4e15184c68007237c4c4853f1f2e16546e1800308c1092e21f936e819f005c1989145049617cc2f385f9019d092ea448038819f033c00b8331228a00e40b5824b0572193413884108497005c19891450072051c0a780bb04962174362861b222d092e04c8293002e0cc48a282c700720f341258147029e02ec15688590e3a1c647c387990c42445a156c0990526005c19891450072052c0b580d3028e053c1dc80bb07aa0ab42338ea71f0e1f9c1ab43d58772022402888ad236e3bda1abc61d1dee22ca163c229044e0ae40e64293887e4a3414942ad8072032c0074293802e096c05d8331228a0f540b5814b029e051c069800f00de00a422886bd1b262ddc7bd861d222d033e05d80170662451404c83f107e608a432680392912052c2fe85f90be6034c46480cf039a1af410680cb2942096e2338447093108360148c331be9033e01181c1011201448ed804f09321c5438e88628177005c198914501320afc95c864d03ba00e40b580bb004609cc13282711ac61044a44814b118e17cc2f380d30112002c1dc9191026502ee00b8099057e))) (q (ReplayFast.packedGroup 6 0x5fe55f8d3f14c503de1718ac3157606b429f8c371a91037e1948bf680e313b42bf405387320b5c57b88b7117222d40ca800901be1bec0bf841700e2156403c8053060a2854869887f1102009c2c28d1501ee2fa4099c03707a501c60bf841707722bdc2b28195117222dc03882d707321374a5e8051009638ec179813307a6396c7e142f390ce04ca0bfc0df0df606540048af7116a22e445b807105ae0e6450380190dc20bcc71d8d7102fe1f0c35f86e91b364cf443c86e48dd30144182887f11021b961e986f1006a2fa2179c2f303291b8616b81950012219c2af8d9b02fe0bce0788c33228d05fe16b839906d21b848e240df8aca065457b88b5117222dc03882d7073205fc433855f10c61ba437286bd1b362b145268ad716022bd49dd815f0b92188c323868513a627040fa88b101be0bca374c17f05ae065400480710732014c26e94bd00ea0da437091c516be451a370c269228d13760ca800905ae0e6450a802709b9014e20b81950abe219c2b28af7117222dc16b83991ace176c04183d108760f4c1b4803700a644120bfc56515ee22dc3708ae702fe260c20b43e39d0a2ba20bfc071148a2bdc45c8abd0aca2b8445a8aeb116e2b8c77b819505ae0e6450386e50d7a29849708acf109e188c02d817f1ae2276c1dc83e28dc31b84372c19515ee0b5c1cc855900f20c1444085828dc30e6416b80710aca1b9418294bd0dc235c2372caf7032a1594372800b10f62a6c38a83b91fc2016c62046e58aca105c370c3b90e2915960ca800b00120b7c2aa8b8722021b843748f7c882f065400482d70732310402684171429065657b88b5117201c416b8399228e1c9c2b28195060a0214a5e8ded06d238ec6b887870492003c1dc82df07a6396c0a586e510f2218c2ae8a2c8dcb1b94516ca930e2b30fc54a46e590ce15742d8419595ee159439382df228e22d445c807105ae0e6419690d310fe220443d81950612517ca5e8025004637b41b48e3b0e2a1e1412481e310c61c84007855d084a3d120cac2d7073209cc21d81c921d20da42c88bcf001a06540a380251bda0f4c3cc80370989159657b82d70732159418288810dc915968a387d90f860e6416b872705be2bdc45a88b900e252f41b48e3b1ae247141dc800d0f16065c43d83d3171e052c2b28bc126f11b96038839905ae281c00c914715ee0c14833887f10f606f437786e5001e218c215849a8e4f451c57b83990e4e30cc3eb8081208e419c44086ef0b111c9e393914715ee22d416b839917ea17c451680290fbe02041248a14945b2bdc03884ed09d6287c5e48019145a21fc24f4c5981022d7a5facaf70e4e451c45a88b9116e0b5c1cc90e906d2051c5fa8305208e3e742768c178be2287a5fac2d706d2051c869887f110221ec2c883d3258a00dc4be8aaf10ba154c39090ee955f15fc2c184ed16511c9e8a38af7116a22e445b807105ae0e6401380230f9609a4557904721d20da45e7801910fe220443d80fb0d76155450f83d310c600dc2ea8be927963172038c39911420b5c1cc832f060a01c418190c505be01ec5e78191001e099401488b711721c9c77b8bf5006609345af84b90d96355a5fac2d7020238ec1e98d708e4f0b5c197830500e201ec86282df10ce17a400782d70aba218c39386cb013a04048e24bcf85ae0e645e74a2d85ae0e641818305145a10ec0408bcfa46e43a25e4c2d707320cb476b941b060a411c03c80810f922f740808033028e09348744b7f8be215fa5a6c5db08da1d4c6ce8b139dde3132586cac91a4a22a456386c51f6d2c264bd904095fb21fc440849e95ef0e6445046eb8dd64aba576c7ab1c39135e26b857095b317ac6bc4aab8fd233d2307c74b0d7a1c9220cc5470ca6183c2ca8419095d098e131822494cb14e43b4849c94570afc3b48dfa941b1d942a18865108128262f883e8931317dc4c449e3a0fa28724c4c7651af1258603e817301a923ae3298c72915f1d243914111865a0442452c8cf1f7121062fa80170a46328419b885917ea00d401990ef108245d47d9822a9133177c23685b4912f21a423691791b621094753872516ae0a647f4481398be02042eb480d8bce005c195809d013632d400747a390d2169c0a686da8f2b191c8bf4779887242f44544771a4d6101a3a0c46d1aa23ffc2868b668e3b219435e8f330e334774392471590be437c7688b2906d238ec3c392848d9f006424f467d9e263f4404e8ba88c9b216c42b832523f919266258aa88c7f43bc777869a8c53219c43285f70ebe14e44608897155600dc19490d324f2145c24e45aba442160a2cdc8c50bee262a26dc557089a161a23fc325260d0d6663a8a9a855f17b447d4261911e044419682af08ba03ac3a68865179a11fc2d5826106b22a62130c32f065a0c3437d864311de191c3258d9d1ad62b8452284a315520b5c11c92f50d8a1b1c0078261072a29921acc5ab02220cb4447847f065e0abc3a68865179a0d645478a3d1526057c2e1868513a6309c6de848d915a22a47628a9d07721f9c16b86c51aba0e2e7568e9b001d0d66088832d111e11fc197846d206a42b2130c7a31acd0446324845d105e0442098c64715f904460758d0b06e61d344328c6b0b720abc22e8bcd091a04445698abb15be2b3c1708a4302be1a144e98c27127e18a42cd8aa68223) (q (ReplayFast.packedGroup 6 0xbb61be82ed21320bc4168837f1fc936c62128e5e9b473fc44484d79987e2baa099c035026510de46b843716dd35b616b836897eb2174396c7930a261e5a2afc8091ced0f2e1e5886705ae00dc1238e3b06c60a6c35d855f06120c146b58dc910c61cb40e48bf50d96176c0138ef305be13126b5c85d0aba156c60ec7930f32139c262472d806e0b5c6e488630b6607245fa86cb0e5a009c2628ef28abf0b5c71d8867009a52f42a98ead1b92003a1e5c3cb10ce0b5c6a5843b04920c2421288630d96003c9fd804d06ca157c01c814f1f85157e01a83d28797219c16b8e91071a0ca421d830506c61c4c1b483cb007252f435d8553183910962af84249acf356c9704d638702447a6abc86107da0ca41fc83351f220d926a4c85d05fa160a0ffc2a70e7607fa586cd49115250d458687e71ffd352e1b48363028e0f4a6a4ca9514e628f42a0917e9a7f362497a48d990ce23620c5c5ed24da160c0c593da9a7b0e4c1b14d1fa8f22c6a68bd11b221130062b08c009a2b0924a1e47fb8ff60f144554d0b8c4e3fc470e4cfd88a63bfa131c1b304c6508a67ac467088a1252679ca510b8a2baa678c03903c248f4405829c99d31b240f08edb0e413366363847119af4ed43328cbda59e1e8c9da4ca18e92328265ac13f0d39328602585b917922cca61dc6f30de2071461d4c5d8102160a5e4c5590aae003c0de84f2809716e45298bc910d2012c42e855d0abe003c5508c5d0e9206f43c5927d1f0a1bcc1868019093a20ac63588710e7e28e42e58a5e98eb1fac5274c5d809616e45298bc9154221a442e855d0abe003c62e87570e564f5a635ca510b962b6a62ed1790e4a077400c4c43917e322a025ca5310d22f242dc85b3276a053402580a0986f33c49ea404b94a621a42dc8bc90b664ed40a6800b009630dc16d8c4298b700e40f18e3098874ed4321886910c61b147604c3798361d3c5d48be922f21c8c00c821104164a8260dc6bd0e922fa25fac27303912fa612186da93431d2c4d040b990c202e25e4c46d14a52e3e36284e7239a2f22579caff0c8e2bca57bd0610c5a345a4eec85b06051c4e1e683628c9b4e9c8e9417b813205ea10bc217082105ee0bd8c8a85f321a47e7417b8eae22f45c7878502f621a43268a53040e2a82142ca950c462a5a103c285153105ee45e83a30f0a0c940bd820705f23a8c389885f05b64a949418b67006a090c4ee471387460c9475188bd198e218c36393fb27963f3a17cc32510ba21842af91fd198e37b4042420787460c943628b5f040e01d417c830310c606d4212c55d001d0be65af820700ea1b1445f832510c20b6417c92831cc61c7c0ec8cbe849f053c6e642078d8a212c5af83a3064a0c2c182948505ae0b6c0079283084a1c940b3820715ed05ee45f83a3064a093c3628b5f109605ec1858305290a0b5c16d800f084a059c093814701de101c77b82071c4105ee12786c510962d7c45f8325023a01d4090817b10c20b6416b82f9001e028c731866d1dee109462381508857435454c44258d8a00e43098fb482f7093c5af80750d8a05ec45f8785171e17fc45e83a3064a0c0c43181b5001e1094215871f0e4a2024105853b093d093e0bd88bd07461e14192824f0e26268635e91fc8e2743645f8424f9bda52c43ef417b89da139c127817b10be21844d092a482f7093c3e48b0f09d613b401288bf0f0a2e3c2ff83a3064a331c18194bd17ba05ec10a849e849f1e145c787c909d6139c2768027004a22fc2ff88bd07460c9424f849508ce4a946638303297a02140da820b042a01445f48bdd10c6187c12787131dee311c14e4be98072272488b4b8f90ca1d545e74785864a2e3c20284ed09ce2fd43c283a317d20c0a5e7c8b918351e165c7840509da2fd45f88325179e07740da86c9033e088c3ed8785186e21643ab8720986f15fc3ab8227090e1c8a111c751057e088a5fac0790ab2161a5e7cb8f080a13b42738bce97d306d45e7c00f0d8e155c75c4405864a3b945db8404971f0b6416d800f088a0b6c16c885f001e21845e08be90eae2e3c5f887db057e216c16d82d910be003c4308325176e119c75c871f0c2620a45e74be98eae2e3c42d82db05b2217c0078861064a1f542228bf117ea1f7c1398be897eb218442f8bc097d31f7c15c822303be119c75c871f054620420bdc0352602101c20488bf02f52f3e208814107692e3e5c782d910b6218403c86c5001e11142338eb917931e0c38f4bc189ce3ae25c7c6c50eae2f245e7885b10962e3c8ff8bc0979f47fc9c04bc990c215642ab9209287d2f0619291f3257a4e043f287ff214d2e3e1928f15198e521443082db1da6003a57bc127028e101a271c7ff0d8a1efc42384e30f212b3e077861e94cb38b41124a6382ee17e46564a2d95ba18b457d4a078a721a82470c8bf17f2102a457c6bf098200dc01a88091ce211aca45879924623dec3e288af10b2216c6f588e101ea4dea4edc46b1d9918be362862e9307323c01c48b19e763c2a43cc081005120362fc801714c91e1e0b6869c8e4f1194406441391ae3f1420985748e070cac00b87630386372c80d870321ae334a143c8a9050e22b2374c33118851b963b18c848dc3399454944dd86522314446448d8ca6365424644178ebe278c2298f0d0b1221746dd42f38b8a21ca0cac5e10dc5) (ReplayFast.packedGroup 6 0x22c43282df010a0c6c45b85fb17a6221c65483351b550c6e0428063017a022c43282df201e153c2a184b106360b249ff431b80c602f404587530ab620b4359901285933a149e74085810a02f416f84b100c6086e0b28a9e83df21943d841659d0a2a72042c0850ac602f40458ebb117223fc4508de900322fe45c984ed09d627246a888ff0b26425c3394085817a022c3a98063017a022c43285d504360b7c0428cd11d7637b46d488630ac2003c45c88a117f213ac47f8c8b16a233a40b280390b524caa0b2c035048651ea042c0bd0116175410d886505be02143a38165186636a46ed88a30de6218c78f8dde82cb02f404580850e8e175410d886505be0b24248800d02ca090c5da86910c3218740cc94a10ab6047408f84b106124d820b2c0bd0436021404584910aca1d1c43285d505920b7c2e7861903de2184077803919d206f4258831b02c9173e05e82df205d159604584fd916e425a248c7470baa219400790c70c3e272430c811f17d2090c450847109210b2603180bd01161d1c43288b30592431c30f89c90c32047c12188a1092322dc33942c98e8e21940db8b0f03ba273477f91c708fa20441a98224810b018c05e808b0baa086c16f80851b5622dc1648ded1146047c30e861f0ab61584759800f1bb2254499942c9817a0b7c03180851b5622dc04585d504364ccc03180bd01161d5416f8da910ca380c4318491218e2c3c0ee8811238d021610d8063017a022c43282df0b9e02146d482c90aca13f22e7c0251bda19e2164c21b017a022c43282df1b520b2427ec00f0ac23012164c21b017a0b7c6d480850032022c97a923900520b2445088a3060a13b42758afc8593086c164449180663acc69842c9817a022c16f8da910ca1b2470182c911362a4c84b80bd05be12c46258a96859302f404582df1b5221943648e0320ee52ea10dc063017a022c43282df0922228c75d84fd0436009425b8ddf010a003c95282c90acb0cb45a142c980c602f4045886509fa086c25984b7001e1b24248907711460b7c75d8ddf254a380c97a86170c2200941e78a6b0072066c0f084e9059113f605e8bb08923018c05e808b10ca139c10d87550e8e1f7c6f68275114222dc43f94b11172018c05e82df2665086e10d8c0d0b9e0a4a1c7c4711d4d086e2898811293a00cc2ea861282fb04941388301075902f605e8c1728e23de205ec44b017a2b1c1c788b71582018c564902b089602f456380630aca020c2ed90cb1b9e05f403e89ed165a2b0a05eca9d017a018c54f417d8aaa086a05ec5f1071e22dc22585650aaa018c2bf88fb256e03d407d8f9102fa27b405e8e1f165a2a6207ec49101b502f62b2838f116e15542bf92b701fa03ec47d8f91089603d40be89ed09fa1fac05e9293153102f647d85650aaa15fc95b8f91017a02fc1c788b701f6112c07a817d21ea020c52c44fd8fd62a0427e8a570106029c70f49ed88aa30cc917438f85be27cc45085f5245a0e3c4f641e7852e079a1f8c30f16b60e041f88a2e8e171c2c56649af884a218442e9379115609243f38d6b026632324cac97520050c6e18d8a41172a28ea18dc31b062a0c4452e431b94ee0c6c52b42c9853a067c13582c892b303b41b5495183ba471a472c55d001a002c43385e508ca16b42d9814d1861065647288b30106018c04588671c621d844f08195182617944a886bf0f861a2437882191e5e11448e68b1292a3018c9e848e5810622cc4338e310ec227844a888e5152125464338761032a2a5a472c0530106022c54a80630c46191c58648b583ba3332459c6bd08da3ccc4e684251321104e16d92830e3108065668abb1ece2b02031c76500c503de781860a811f2bd42a08ad680d73cc45494063840222d477987bd18be42ec92088a106da0e9c459806b110a220c18685b917a2179481185fd13f22acc0318a7b000a2aa2031c0f711e629d496d8aa723162ab451f864b00c601a4047809105e225444ac89af132a2f64472828720020b3c2098b4e81ef29dc52e8abd154a0b3407b4ab39e161aac0028ab297a322d45e8806b9de6317c45a88a1024637141d390bb0f7a01aa459cef318be22d445081231b8a0e9c85d87bd1b7201ae432886709623c9c03581fb11653c9e42c8f769e2b3f7c2ea4db9916a408c7798c5f116a22841d390bb096222141868db9110649042f881659ba22a3c0b28a8c9e173f5c54048b390ce3bdc4598a9d0fe63c92784cae70ca62bd2510ca731532288452c4ef3916a22724c8c5e50ea611b44168519197913f69498a72869313f411a8949132200c432b83488ff31d6c3fc4ed791e6296a757c5f90d3938662fc93dc8e331c6438f4e0b85b238622f0c8671c1622142f088ce8dd71bac7bd4ea99582349c5564b13962631342d685b5006a47da751c5e50ebe35442368f850a1a31326fec75f1ab2215c42d87d91b9a0eac6fe4e819b1219ba73fc8b720ee22841d58c329cef0ca483a4e718d86071a731c2c1108d395603a800e8fb31f648054e3d9b12394a718c8b9185938b642b885b0a4d38864338425185d386616b82db269a47626fec32f24a937d635f87bb1e4d0b0e2058411051a0b0a6e6c75f0419370e2bf8dc70c39145628a814d007136f621185130f252fd612486bf0de22fd421190e29b77047c383437f801a0024a50870d0de5)))) (q (q (ReplayFast.packedGroup 6 0x3ce079808b154103ce55085551e19013e640804e80bb19bc007404f8f762a7c0278aa102360c34079804f00ba1f0c3dd80b31ef61e6c0a28ab115ae2c6c573853f0b7a3cf439f8a69123e2cec2b69153063205d45178a4d134e26cc2fc8cad1cd6023402f85990aea11642198568828b180439986770f36079c0a2883e83cf1fb43998a31141e2cfc41088a90b72294c28e8643291d05163998145154e481c55441458f36224451281450c7a2a420a2c733020e2a4c903841c823f208441287350551046e3dd811b153d03ce0798f7a8237046c08f40f38ab60ac432f80f30c36130c7b6411f80ba2a6a08dc04f168e2a82079c04f00ba1f1c0598f7b0f8a1f0c3dd86bf0ab60ac432f944723921e2430d80391652047c08d91c11196051442d824506aa079c0de80f283cf067c9ae81e724b23c421aac1b7285509168e088cb2662178c07983311cd503ce98e8ef901e505162ad865f0c3619bc63186bb0bc616b434e8483028a0c34198931d01e74ffc043ce7d1756296a02ec7bb009e02cc35f805d190203cc26087890f06091404382a18ab61592043c03903c2341442d819f037a06dc043424581e61e0c02e87c71ef61afc0b4866323922164682818f0e92334c38f847708f21a72079c05d0f8e02cc35f80f3048a1e646f582a1006a19847419230854300e49af8d04848b20248ce803881e709142ce405d99020172052c55509861134150405d8d5e1f1c2b194471ef603cc027861f0f061f0c3dd80b30f8a1e6c35f874901e6158c30d86630072197c321835510b60ebc03a805d014a4cc476243af875e1c8c0ef8086875f11645518a9315222a842de90011362309c81c43558072158c4318cc305b6021e98e939326b23be481e404f8f8e02cc7bd87c30d7e021c004856301e6186c0c5808b10ca213c4319097009e231434b83af024d021e3e386bf010e003c2b0911509864cfc0c5808b10ca1d1c0cd859c810f02cc7bd87c506aa021c16c81bd21b60cbc19483cf0916022c04082ae891706f416c86bf10ca2e9c3a38ce91c06264405188ff02d205421aac7c701663dec3e286bf165203bc157808b10ca1d1c81688630c2e1a7c40492531769021e7bd86bf010e21642aa808b0e8e264430e84c10f063664799848b0bee063c01c8cd302d20d524c8c6630cc2184434fc039247a1672043c7c71ef6187ca2391c90f0600e4245808b20de021c157448b83c2410a043cf0d010d02ce0598f7b01ea122c32181568917122c5a0412f825e3962245c707173e2eba0abc4c30f122df4623836a81673dec07a93770e0e0ee430d855b19263dec07a93771a2a1f0c3dd8c0701661f1491988cb0246055c35f908d0d3e16e424585f91dfe4e1478c41579ef603d43e387c521be055c68a878913221884600925093233dec07a87c521be345416b8e3b1cb630e401c41578d7e055c7d1498f8a7e16f45ec4985888e32924a8c1771d5d23fe01c8809198922ce2ef8356905b214c2e38572851b0a3493547b18066352a38dcfeb05e11bb60458a1f0c26113c9164691a01e233a309c5f5010a23ec03e8fba8bab219489245a98ea63c4c209809b81361752174cc8705d10e861d084068637020c2d4420f8c261d9c18d85ed1182223418d8337065a083a324c5f12129151670a854517cd184e04284eb2829173e13691768b53176c4338f6b1112164e19988ce8a8b190c22c8d8c89d70c6c2f8809e853b217c6d685d482932ea439140f9947a29cc1888a8e813f0c6c2a2875510ca02140f7905111060ccc04f80f90292233c107c2af20b6525a0a4c807100a164a07cc09f0eaa2194441808520a20ccc07c88cf10620524108871b093905263aa831b013e2194441808520a20ccc07c88cf106233d44198ba90e4a05242aa886309d6003c2bf847d24b905263aa831b013e2194441808520a20ccc467883119ea2ea42aa8643029e05247628cf90d1903e604f831b0eaa219444181ef0a8a0abca4b88c11f2250149fa409f86364144199808503de1d5443288830a8a155414e85a90072164c20987210e3e07741078467001e03e404f86631b85027e0078883010a2a8c46785cf08ee211c3cd8f4d131e394437684b1013e35549f886488b9f003c2aa8585009e218a2d4c46b0e46084424e852d0a5e233a2c9c59300710a7618d875510ca220c8288333061a07bc2a28555010a00dc0ef8c8f24d2471c42f85d50b9e2a8c4678eb3056a2e1c1e785a9053a11f453245cf8aaa0abca4b8f91256916a62c2805f1f220fcc6e88a99279e29cc3d083fa8b271754364885f20a20ccc07c84eb0c86053c0ae8ec48a8b17d419b90508637022c18d845d866e3682209c99118ed0c6e0458865063634ac16f808b0826117418d875510ca02145fd94a3013e4d2222ec08508260c6c04582df08ba52dca519349145e28a49e786ab0f4215145df859315c62af45cb8a7a8b27269c29f899f1eca459483f864b1e4115165218a3f149228ec2a28a448637104c16f808506364bec2d48aa30b9e37442c993c100d23eb418883fa8b5316a452845cf95762a9c4c28d268b5331d451f8d271481164e53b8fd32341159632f8b5686370ccc2b288c50635159647f808a89d7158c6d2449196b20e049328d748827022c0f785f701160444196831b9826200a05ec85f05b2104a042c063017a) (q (ReplayFast.packedGroup 6 0x24f2162c6c1001d08ee2ed886704761214695876717f60b122e7c6450c5a02b457643ad8bea22220bec5f50b4a0cdc0428613143e23ec5af817d075a01642e748978c8e501a282c50504fa23f21eed2a506110b9e2f28867182200647dc8d510ea611b424d8b13112e1a4c2a98f80822b04541ee82e72421247e76e81bd00f12266333809d113123661e18de2915f1fc4440c3c1115521f632185a7273222a236ccfcd0db21b5c0d38436909f2a64425c739153d2106222857e907f1b1c36493fa904b3dec61d469f8d3e00a23bacf2925991db62ec8b328d5f1e145ea469f9bf201ca34bc5ef0b0643e4039469580f2218a348d30d10811a363b78ba08cdf0634506463d8ace359a2b0c86d01c5157639a939e831701e40c543ff8622358a147c55507fd0a2614782888ab3390c34645578aba33621d2c1110749143e2b0850e820b329c0424089a3a2021203cc5570111003e03c800e81e303c4007406f80de003a02dc05b001d015602a800e80a3014400740898ab2003a026c04d001d015e02b800e8017002c044410180160402051c00b0145002600481048c2b002408040a180120282053c009014d17865218a4720ca29522ccc4690bce16d22b6c1530d3915965a388710e6e29b21d0c3250741158e03e8caa89f301f42f78caa80bb004c3dd805d076913ce3f683bd8dc22a5212ccae1148a345c0348a7a830704c468f405d8f86017405987bb03060ccc7494183919e236202ec0b30ec227840f5805d1ef61f0c3dd879b0da230942f0830d077a218421281831546096412484f3135d09665398dd10962514c27c8893092228bc51a895511ce09641f083df036224bc85443bd81661d843e187bb184a278443388e50a96516c02e80b310ce1d844f088e50a96056c3dd8c250779152e5be8d9a877b29cc25884f9151a0ef4548415b816648a478640b38f76004c02e815b0a9602cc3af932310ce1794749888307da4cac1fc8e11084a158a059c75f118a17dc61288830166405c61f8be315cd152e00987bb0a9617dc2f281448a97152c3af83b902b601743dd856326ce216c7bd87c50d7e48cc70883651ea603c45f045638ebe1afc50d888307f223149958e111b3639e45be454b8ebe152c1dc815b00ba004c7bd87bb0d7e21642b18c250bca3a4c212888307f23844995456390b234e47e3875f1b123d4c223800f00b6100c2fb814488071d7c50d888308060fe4093454b82b61d7c83e85f108a63c3469c855300323d1227ccfb71155056e3dd87c300ba1e6c54f8aa314e62a6c54787ed02b62962279c3b91b7614a223ac00d08e9122e076870688c743ec051445d80fa17d406a40759d422a3a02ec0750d7e01743e290df00261eec1548e21076b2a54a1a83af8ca62a4a1aac69d11021a82189c04f05b72f8c54d42a985ae1afc12481bd1c224c146a540758d7e017416b85270f8a0d1c86f87c71ef61eec84283291d2251d43c583050dde03cc03a8b29118a003c1b483650f120ee432682a910b2118c21842a98f1630bc212932280bb01743e187bb05521d7c16d88cf03da221216dc1ed10a90aa602e80130f761d7c1948885118a3a4c0a2428d90aa233a0f6c3291e0d02969608ad680bb216c0098f7b0f8a1eec05290db10b651d4716886700ba2edc07988c5028b3bdca1a40f388220a34205405d90ce12c402e80b390ce013a052c86700261eec19484b1009e01766d38ab11e124f62027cd7915f1004e7bd80b3009e01dc05280f3002615549c7808100ba1bbc2c1885b10fa0c1a079c0a500ee1afc43287471b2203cc194901b0d5d03ce0598077014a219435f8d910e8e1f0c3dd804f119e220c2588695001e06f4669847918063cca065c3b90815029603b87bb009e02cc3e38f7b0f8a032c55080f30b7205142c580a510b607b461b9331153e2a5c9e085c71c3507b604085aa814b1afc70192a5088e07b202ec6bf0aaa029474d805c819701dc02780cb028a03ce0798aa0828b2cac229861481e701dc3dd86bf10e60c3454f886f0e561cfc855901b14b2111c00782db23f9032e2ad86bf0196130c88a84711d323adc2ce40cb8d7e21a4701866f254501de059804f26561f1c06580f30f8a1f0c8528077036e13ca03bc0b3019602942aa8f7b001e01dc7c540cb81962a84059804f26561eec3e1804f01e60ac43cd8145152e17941548aa2856341442c98bd2855313e4970882f112228cc4eb8a2f15222a4c8d18a3c828b032c07987c30f76013c0598145048b4c740f3c6911f49051606580f308ba2a8208dc84b11fd032e53987c3154602cc546804f10da032c61b942910e5032e3e287c70f8603cc436804f11e642943dd80cb0b722cac00b8f8508da202462640cb81e61f0c02788f302361f143e390a50f3602cc96f8a3313ae3dec4398313151e2a5c5bd8fdb1e02392c189830d0152041c45780171cb245143ba8039105e032c04e8f0482371eec54f40f38f861eec02780b31ef61f14079811b153e21b40a28c37167e29346778a82828b2a6c0a2873310da23243cd824517c60ee40f3830d066223cc99c9392848b1fb439994531bee2cfc454867f1d51079e3cd8171076a102c14f836d2051051639993288237046c2aa814515062cfc2dc83b30ed905162aa8eab028a152c59f414596022604526411b960a2a1c4c08eab14a1) (ReplayFast.packedGroup 6 0x344189808b090a5052189c0d1153e425c2cf8a950bee2ebc44142978e4a065c38c41ed86c616446a582970e41075606881ed0bee3ea40ea8533212e220c189941510b64d9c775922d0fbe09a4294937886270344059824514e63b2c9b241ed83aa14cc2fb888d061a034484b88831972215c42d88672136151424280b301161f840f6831304d209d446a45458f361f6c3f2802304e609a413a83090a5215141b185911a960da49828a19006601345b981008a8b2a34a2d870b0a8a44620eac5f70d3617dc6a3943701a31d9446085391746034401384ed18fd03465d186290b3217dc3b288c1111a14e40fd869b01a205b40b98eef131200e421081d50fba115a5d1c8c10a7217dc3b2888d0b323d1c06886a48c5316642fb87651182223429c902310b218a42c280cd1e8d18a6460902310b21d947b58a0d0b3217dc44685390c52262406692668c7f00dc01986748c53339401b851724f1166629c88c10eca17dc00c8989093e10845a1859908ae28347b5863e8b3323043b285f70eb218a465c4245848a159c2cc8aab17462a545d8ca8f05be349c5464ba38ace1d7c8078d391232022c4338af11dea3fe220bd45115190ac60458742848b2a8c1228ba315222a744f18337190217f420b8a9f0ebe24645558a59152a2a3c539855d15361af41584ba3972a2b4a122caab0cee2e541228e128b332aac551862d0b322e8c5d7c8670dc12e8e54f85fd0a4634e436c4599955617f43af86bd229a0ac62cc86e0848b17f4436808b05be153c1588244973f2e7c54b459990ca11b43a08b67018a090c2cc4ba1952e021454a8b9f9556365a5cad07d090a2e5469c88ce972f0cb47474b95890a278c4678329066600642844b8790ca2e1c6824b89a00251744d84b878be22ccc2298079031e334a59dc00f0609289e42f86c90d8e003c51349eb90ba109438f872108e627aa256c62d095a41ea555caab153d2afe36386c9001d05561e181552501206e3258d2d0d0a206c4db8a2f1a1d2aae3f58a9c94cf0dbc92649f5957e189c56649ef8ffe1e4a4dcce55270d262e4c58e3b0c36187c2888038931703ec5c44967806e076c896494d8fd6439a322c3a30c4b03cc18140d7864e035a26dc3c10c4907f654088fd0f6607f21f9cf9107e50c1e26d8306835301b400081a88a13114c3af85f1093e126c2848644927f30fc32984b1195e3b022d4c75318ee21742d444db89b64a92162c6c30589234e01387d722dd21366b28aa08f4b21a478985e7013a306c9da477b8d92218a3bac8f305be2a323a1c6d9152a18b454846d9951e296454d8a9d274243fc55546d78c6223d22aec79f0ab919be14d93a48a8b0dc451a88e7153e299c1ef441585b234fa1f2c62d127d0d26a568a7284f7025c53b41a58eea35f204fc41f1dc22a6454e809f034a28342f68a9b212a006452c87310fe614e44c48f4708b210cc64f41a5918627844618a9b034a1cc452c85f1131506960d2820f8c9229620d2ca97153617c4826832914e60d244f293e4813f2a6454e86ab083e3b8404f866f041e006419c81a5152e098454d87650be20d244f2827b0dae10cc7a2857e869327bc2a28742834b296400c81a5151d09ee4f286d70866432a0d2ca0d15361aac3f988371a4e09ec4f789e513f6443c36b877b0efa38547b481a504fe0d2213dcbe708b22622107c66f061a027c547841f147a2a7454c88171dc207ac3b3832d14e609ec54b88c1141a083c7b58a9b152a1fcc370427b87021aac0af87a516b228bc5188a3513ce25544dc89ff11ce1b5c90181a71d1244f41f2894b129a09ec4a088d30db21054681901e8e874f7c549466f953a1d942f883731112223454d88670cdd027e54c809f0e86296439889668e87027c3958a9d0be20dcc609888d153619be54988c10fe641ca04fc41f153219bc2f8809f1ab631bc1098643216a20ba04fcee1065a29cc5478b59146a239c1c08a3d153a205c460887b152e3a2404f93df1c2a2a4c3218db703b1027e1e083c303d62a7454c886d15361d0c04f89f5152a1ecc47e84a9174519be19c8a590e62098454d441f9dc217d454c8a9d0d564c34547841f0cde0c3419b832f14b229cc1c08b59035a28bc4f389550dba0bc4219805f0b1119be9868765226a404454d866f0e62296220fc765261a2a3c20f88c1152e21345fe901115264f7c792484d866e0cbc4268a58883f17d420f888d167629641978a9b0e6221365b68a728e4f1d9429c85f7109a22348d6863e81b7119423480170b721c9c06c80db03ca05b465b4b5187863a325a4d10711292d0e012853712c91386232844509c12d0646382bf0a7246c259dc5f518dd2cb607d8b5c961f2ea463887228b6721a458685b2844706d4111409b90d22c3496785ad013a026c5f44b0d90d221745a4842495fb2ea4423465b8cb644aa570c2bd00512ace548910915291f0631787c11bd52a0632b913294d705dc46386e894cb0e048324a578e12274a512c8650bca3ee423688c51626006419990508bf717ec3714a0d8bda417a4fcc6431b391d1e3a385f108a6126c24f846b0c8927ce2f68c2293db3ac400749e18be2351a4e6c18f038d26be3a9855b082526462fd8ca88cb31964622493d88da156c32f93b4925f1afc3af8c848eb31d645e1464588a625f429d8c850df2009c7384485a0fa))) (q (q (ReplayFast.packedGroup 6 0x12944e1430f830a06c4676810d05c60d0c0f593ff173200bc01587f101d2181467342a985d60bbc1878185153e23e45ad82a8882f1aa420ac6071385100e02f82ef034200ec37c86bf28e10f9e3aa818d123226aa00dc6d500350f263a8818681af17cc06b43b59b3a2f5c0a680a086ab1bc473d87e086271d240c342ff810230ca154c93303610a368638125159e130c9c3423981f6198c6034181801a1b34189414584e22472098c08f020a0514467818104723ee40989434847306040a28ef704721d4ca1a42398302051477b8239286909762fe8682847306040a28ef7011e3b1476088651dee1b146178415197e1b1446a871f0e42119c02d81e31c76091c1cb8b788303023c0a288cf020a022c16f88650ea6153c46a8fb9079e2ec43f38aab0d8a261c3908ba708c6065c0f092530f2623fc25d86170c221f940a880230301051654f8145020a153c1738019011e1d4c84b88d510ca17dc11c87e715561b14390825d05be261c1e78ba708c6078492988ff0762185c308849f0d32054212ec23915561f9c0a281050a9e0b9c047875310ca2a8c548849315261b143908a9504ba1eac54c425d8d8a194c316893f1d8a368c0f184a1048e167211cc145020a153c173808f03332ec41de41838f6a30d41e44145820a5052047c105011e23141ad8c8b2829023e08281450ea6022ca5a940912560f5409881990ede060c54f808f18e62c2a047c08b04ba1eac0478a6915ea22446d18a2912f6079e30687ab112228bc4d388a9115a0a1c3f78135169e26340f384d1087212ba0f3cb690aee00fc7e64199820a05143a9808b296a3fe4098c92b15e60aa4323813104ba2bd20a2c32917da0664432808b0289066608294b5282a0ca45f68803020a23543628329111217f42dc94b517da4c4c3f3871f0e42116433d921d130e017c77b83d515222e0454941058ebe0144082819906523a4c0f38239051a0ac62fb84dc847301440cc83291d26079c08282b083cf1d7c0cc80510652406c749804f020a2aac04586bd06b6453438e845908f2168497781e7164a4b5c57741e795262a5c8cd8a90833301440f3804f020a091400c8051033208e4158c35b222d06660288199118a041455581d911510aa657c864716090a3677b8ff883333d2c1da410580a2066408281e781160b7c0f38a8c820b014408281998d7e1d7c194901b033202cc37986f1038a11442238e0b176e167c01441998ebe0ca480d88d5229a1c7423384790c52364a082c19900a2403c43286bf0ebe28940f38a8d020a38f47bd8f530e3a111c23c854b01e2220c8a68d570805079e4798545212d06663af816181660412028c16100a2013c3af8a730672025c54682df0332041402e8865051a1752082c6bf02090666027816100a20ce40cc85f7229a0aa20b0c16115562ec40b0804f00a200640f3823905530bfc1548aa305622be217fcaa30e862b6a154caa30c5a1b6454f423990ce1d7c35e874083cf079c1d78a9483cf05847604199919e3d2c88b41618ebe013c02880190d7e066443288d502c2233c7518883110a0aa40f38a8d047238f438e846708f20a8c02d86f10dea3dec17d8e3b06ca049c0a088fe85531afc0098fef130d079e77b8ec282c31d7c0cc88d510ca1afc0f382a9037a1bcc6748f7b11fe05a40b084e91e6505863af86bf037a1bd4546886510aa11dc0b0835485531d7c0f3819911aa1afc4c3871d08da2a4c258871485471afc17f8e551ef61bca0f3c75f00a200642fb82430332219435f823921be0aa438e846700b6079a121c53308a2127a0f3c8d521be38ec1b281e30772300c68241998d7e02cc3af86f30de207140de819908a200a422381331e0e437c0788d708333022c211937c80a3013c3af82450d7e01442a780b301161bcc3788451088e0d1c1898f2f16ca00dc2114051809e091435f875f07ce21940f380510a5a090c151846b1012146a028c3e7009e16a443282450d7e1d7c0288d991ea24d9c35f82df1c7a108c82b81e280a30f9c3af804f048a16a40f3819908ce219435f85fd0fce202c01c816d082e0b7c2a58d8900a23d4c8d4847d01a9066643286bf0e3a1c947998f8303320dfc8ce8d3e8b53091435f875f10ce3d2c46785a908da2264404927e87cf013c12286bf0ebe02cc04581058fb21bca027c75f009e04141f38ba10d7e1a243e187d9942e1bc46de87968d0737742dd84330d0625a480043e78ebe22dc7f981d4820b013c0828774809f1d7c029804f07ce0212027c0530ebe26240278857179e0b2655593c0809f1d7c3ec8dcd0756013c02986f5088e4a94181832909620c2472a89891bfa006473f88a110f63a047519378809f0b24a5a8e7f0ebe014c4c48dfd0032013c43385e508ca2c4a164c0530ebe1f644c481bd1b9a0eac9528e55277206f40298e7f009e219c2128862809f12c4164804e93131afc34487c31e5e1bc42118451088e00dc5b28312930f022c8638ba68e3706b4187838119da2db41748a2f0f6e0b4416789550e3642da209c7530aa6104a46ac98725491c2e2a988670796352461741bb837600a22f4c6c51c72154c2f48867063e4ecc6e484711b1a306438c814d10fe2e4462d80dd212201f45af46298f8a3dec5db859f9caa4ee22ccc0730b05151646288f286271e4c3cb8513098907560ea9077212e) (ReplayFast.packedGroup 6 0x2374488806d06323e2c56e406192a60b341bb82ef184e225408b8dc1004201842b58041040201b418c8aa08403309c1bb889522a6137c4b182cd1216244449088dd04ae3ba41a883c70c0e03a2030c953059a0ddc1778c27112a045c8a984df1b8200844e182010632018458886ad25a508061668c2722a63b843b7895306ee0bbc1008a98850741940364201984e0ddc44a811722a6137c4b182cd103a0a0c46e88f9124e24444a481a9046e18b41004349953e006e010896312a6309c1bb888f059a0b8c1a1881722a6225472083870f36137c3d583490ace0e24318801b1b820bbc46e88f9122225240d48319062a4a2c588837b14dd006e1c48963184e0ddc40b8e41070e22548a984df0c6223e44a483e50c0e24cc16689c3000e006a1c4c3490ace309c1bb889522a6137c1c3895305c60e241e281eb062e23cc1ba83e78cee10721e2c38907ce309c8a987ab06ee22541c38e4112c610521c4c34305c6223c6138021102e454c3cd87ab06924a2c588931d06f71afc3724349984e008420b881715ba0dec4a0892107120d241bb889522a6258c4a982cd000e100c1e282ee882f0d24613881722a61eac1c383771c8222544b183e7000e1056201810d1f7a0f940c290591289100e61391530f560ddc44a84df070e39044b182cd11ba23e40bf8927126625244e181b107ca011c0c2941c8403309c1c48377112a454c4b182cd0ad601944e180e9026a08021f3cc2706ee22548a984df070e39044b18953059a37041778319022e237447c8927122225240d483c58ad601944e18201078a0f1c2528fb084034b34985820109490d2661383770042205c44a915309be0e1c720896312a60b3430090650c6228b446e88f911ea24444a4800704f637041778319035109ee6138377112a18c48a984df12c60b3413d8348805f00bc96643e586ee0b341a78fbd04fe00ba1a4c17f1385083e613837722a6225431887a709be258c1bb82cd041e09ec4e1420f8d721ea410743118eba43aa154c75d1205083e4b18f5f0ee6083a13dc6070a9a06147de420f9e3a0d420bfc25f24ee006a052c3331d1d00864a98377059a02940bf85ed04f60bac02f82a902fe00844628311041e0b8c6168e7c862305fc01088c5014a083c2f68311110e0ccc04b4311841e223c432941484f705fc01088c5014a083c2f6888f061a221c4329415118a1212010c20f014a05fc2f6802112a6309c1bb82e31592454c72087ab0f362b1c56190f90d7e09ec18680970ec23a3c379885901f206dc2cc427b85c62ef40d086f30ec209ea107c021151e05fc05285ed12a60ddc16682e3212a4c3410782eb00be3a742f68759055321642c1420f85c60d2452c417f952e05fc052802112c6309c1bb888f059a393c8a988950f36137c10786d10552068412f8dd51bea23e4499800503d619240d889f5030a1b4c95b42a9841e0ddc05289531b820c344f1420f9532309c1bb8bdf152a0ddc0bf80a512a60b342aa820f1f4e0bba107c0a5004206b41078a8e82ff309c0bf941f153d080601580e882ff2a644478b95014b254c6138377059a0b8c052808b10ca05fc1008a910552417457f86bd22a61e6c01d81a105de34e45c642a9840205fc613941f0622230c6138201283e0c4436880a501160ddc44782a90d8a2692188c88f222635f2154c0a50116309ca0f82a90da208044328377111e0d0c8a989a50f361ffc3e0879285531d3454f420182fe02941ad808a82ff0294045802112a6309c1bb888f059a0b8c1a18201157605fca0f8ac90e9a23042fb888d061a0bac51b806914ba0f9c520417f8116219437d8953184e0ddc5618be50d7a454c3cd86f3034237041868854814b2a545488c2706ee4192010c963184e0b345ac83bf19da1e6c966930b045a0aa401086d11dc20294187817f15ae022c354841515a105fe1668c2719da2d643cd8963077e4b3411682a900421b4477080a512a6288c985810d09be3ba4171834302fe1804188841d0cee3b5a188c3bf12c6309c5ac80210da23b840bf82cd0aaa3eac3cd92cd045a0aa4187895306ee1d9c18885f11112160c1868e3286231d9c2aa8377059a215c43387932432198c2f8858300be1a441f2417f859a309c6768b590f36258c1df92cd045a0aa401086d11dc20c3c98583d712a60ddc0bf831110ae21643c987971002108c2bf85870bea017c1f2d26505d505fe3688953059a0b8c1a1817f082e29f2188c2a906861d9c11d923b11822f6a052c3d712a6309c1bb82cd0ace41746759065014a022c187c6c513dd02964a98c2706ee223c0bf8af1031a1782010c2a9102e309c6768963077e4c2c0868b5909be1e6c1668ee912a6223c1878bbd11f2068450087b90ede3b847c480210ace022c7b480a48043309c5ac82a9102e0b344b183bf1dd233b426f930b021a254c18788f914021ee45de92cd0ee624cc0c281b103d600844e58c2719da258c1df930b021a2d6426f82cd000a270c33b86070c810c3e8c48c2719da2d643cd82a9061e0c4418682cd12a60ddc1a18767147a06345488a99152e0eb42fa8f5b10b22a542018582861f0c444478567231228f40c68c7a8553309c6768963077e4c2c0868b5909be4b341668ee912a60ddc154803f11f223d447889331292243c4908a9f16b60c3c6e0831100da0f942b580e90056)) (q (ReplayFast.packedGroup 6 0x9bc54d94150fda111c0c382db152a0c4c25b80251b510b6e548862d10de36d41fe851d08ca12520c3ca9b0f362a4443681870dd62a545598a9d0a823d62137d2a510c2217c46a87490fca110c5e040fd864e02640bb85f9111e4a9416c82d710b6218442f826f080e0ee4980929705b6111c21094150e52235433780fc85b72a7c44782db08ce3a7c75c87290f061f6a2b0c18b152202641938aa30746160454b8177117e478c2b0418ba54a21842f9818a8b0315ac04c8d5f0adf1cac39b88d5153515ae04c8a588ac3227c208c41104de0b0a0c5c07f03150c4e223885f06261bc400983548a8b05dc04c8327117e428c322453d8d7a23543fc89b52661146e2368757161a2d5a04dc75708da179c04d44df8d8a26ba26ec753201e2892268c7e71f0912964008d5c890b0c941a7875d03862edc3e78e5c88c7114c1628584883b0db41a7441791821afc02e80ab108614c42118790882b217436186c10b01100e3a486bd10d211b463b8725092a334c0c7850d084a32f21feca9107cf16f454943e58b2a2e044d8862b13ca2fbc4a9903687bb431c7b6938687ab1cac3788b2e879309241208e4301da12e401443c782d646a465643c587fa08a411581dd24090e26212838788da1e921bdc85d084a063c37943758a6239cc34d43518b0e11542268f3f07b90c5615f8314869f1d8c0e1830310be0d2665d92a48647005c198817714c643d40a68d8a862b0cc48ba42ef86ca0aa607880288507097c99b427b8eba320a12fd157036a01e212bc6471ff1083e3a489e1170e20a440f420197523e120d8c66723c106a63dd830e831711142c241858d7e402a0bfd2a50809045e3628c64821b41a434240ff864a3252074c6bf00260c4c642406d857200a2030c5eb10b23152023cc550051010607a898a805f1bcc0db81c1031500ae07f87dc803710cc2c440058bd6428a000c00106f6309c1bb801b112a254c171923f1df6001403682568003309c1bb8021003622544a981eb00022ce41ba4001984e454c1bb889509be018412f8963059a23740bf89270001006e00d802f008201844b18c2706ee454c44a825f09be011c07492cd030a00ac0f581ad14061dcc0308c2722a60ddc44a84df04be23c416682e3041e270c4798f4907cd00ae613915306ee225426f806104be23d4166817f04f600ac4e140e980c2309c8a98377112a137c12f8041005e011c46e895f1222008405483d712a60b34071817f06460bac4e1856b28c9011e010801b1646258c4a98377111e0b341718343020e18ec0868375160e0d3c18688c702ee0ee46df402f87ae258c4a98c2706ee0b3444a8349005e18ec0868375069e0ee418a402f984e454c1bb889509be018412f8963059a237449381a9000a07ac0bf80019386045c0158001030a0d341a883c701d100ae0308c2722a6097c1bb889509be23e44a488f5126223744938963059a06c46848237008e03a40158135005d06a60308c2722a60ddc44a84df04be23c41a4804112c60b341718677118e05dc036817f0402270c77c86e907724b3498581850c0e3d2420e404180c2006c010896312a6309c1bb82cd00822c8c528800722a6225408b8319008639242b7825f09be237447a81a908390106141837b000a07ac0208117184e0ddc447889507aa159c00281eb22a6137c030825f12c6254c1668a4715e20c64724856f11ba23d40d4c2ef124e24c4684838880830a0c1bd8005184e0ddc44a91530f3601840d0860100821b441c382a9000a07ac613915306ee225426f806104be258c4a982cd15a6290c0d48e4f063215bc3d388dd1262249c1c4c1b11c963f2a020c60106f6309c1bb8283112a454c770876f008206a41c3c635008629220d4c95306ee290c18c856f05dd0106613828322a63b843b7860106f600140f58377112a137c030825f12c6254c166856728520bac1ba88dd11f205fc4888949138606a402082ef984e454c1bb889509be018412f801b12c6254c16683191c92237447c841d1406249c4a481a7046e392c074428380422a8433b8953184e0ddc44a806d2852095e1ba8201859a01846138377112a454c26f817f1386097c33b895305d615ac08b841c80db0184613915304be0ddc44a84df0036258c4a982cd2872158418b930b05d60dd450182570ad601b208bc061184e454c12f8377112a137c13d86d680db181c20e406192a60b341bb82ef1b82006c4b18c2722a6225426f811700c21b44100806d11ba280c493891106f60c644e18773069a0d4409a803f050603a21bdc0211541095e61391530042258c16689c301c61dcc966406d92a60b341bb82ef184e225408b91531b8200844b182571dd20d4409a803f00da18b46a080e9124a25741c383bf06f50e1e4a982cd06ee309c44a89631dd201b431a83b90692370467f831585c60e1c77c406d92a60b341bb82ef12c6309c8a9825706a200fc77481350772225408b83491b820b8c18a8cff06323be4036890b124203a45ef8387952e2a3c5359428862b008418a8adc86f7038c19143158692309c8a9879b00c200843d4893b163d08060308953059a0ddc1778c27112a045c8a9879b0692370401089630ad6010410087a904ae3ba41a881350c0e03a4492890f00da0c6418a8b1f15ba2bec53786bf07923212100c0410ad614f408b84df00be) (ReplayFast.packedGroup 6 0x3c9407b84f300c6219442c8857010a2d7c6b940f780ba2a8c0318a9f1e4a219c27980850976389c01440b591d62a5202ec85900ba06340ab80b508462dfa05ac0f7152e219c0c1805d016a2a7c04f8a9310ae075468e8ed483ab063402e80b5153e060c04f81d5151a07ec12380390492090407b8a9702ae2a54313885b01da08c444a836d06ca1934547838114e6020450a423181ee2a5c0ab8a950c4e219c035805d10b62164514897b208204947bb41fb90b6215c3cb87991cae448c4ac921883ab03dc0c1805d016a2a7c04f8867105e350c547864910b6215c4799085197e3b520abc0f7152e219c5498d1d02ae060c02e80b5153e027c07b8867105e216c42b87930f2212ec26181d500523e64132826704822a340fd830911e6192476241fb951a003c0398a7311e6008432489750869075602e80b5153e060c04f885702ae1e442618793031a03dc43381fb03aa2a320fdc85b10ae39a4124845f27b60f720abc18d0306017405a8a9f013e03dc433882f10b2395c92d81d5151a03d40ab41d581ee219c41780b5153e017442d8d43151e192484288f2831b017405a8a9f0306027c42c88571002063498c948b0982187c2f88aae831b017405a8a9f0306027c40084f11e4a2a6435480f7152e219c4178a9310ae2a540358627031a3b543c881070f3622448c68a2912f6312c143860d0696011409a89c4831b03dc54b8a950c4e219c035805d016a2a7c0c1809f100213c454c882f1526216c42b84a1097e12d43058da3138e1ed45198c4b112a0ee41bc836d151a0fdc25282ee830741f402e40f780ba41f407b80b5153e230402e85ed10b2027c72b8583024207ea07bc0b5153e2304433886503061c9a05ac05d111e3c9440b907d282501764338a931e4a21940458a9500ba02464758a9e80bb219c432808b15262a543298a910c5a124c792809114e6017454c86a901ee13d40c68a970d1622b414380b512da196c6bd896a831b2a4c54880f701162a544608183147a01a468b879b0e4d060e0c6930d01a103de3b285bb0b7e2a5c51e88c1031a4c340ea405d8eca219c432808b15222a54316849310ce2a4c54a86531e4a219442b8e651c2a1f9c54e80ab00ba105c2198791152e377425080f681231d94433886501162a4c54a8653152218b442d885701222a3c6a18a8d0462060c54c87f90a4e0d1c0688a3d152e295c6a642318b7616fc54b8a3d11823ea20c1cf2501222a3c433886501162a4454a849301972a4c05ac4f50ca618b473288ad1c2a0a1c54088df132602d45c0900117121de44d840b58d52194c31686ff08b6060c2578da30c161edc4e38a33083502463b2886710ca022c5498a950ca62a4431684931e4a0f5c461930d05620ca451e8a970c7a13d40658a990d5208c425688ad050e274c04880b50d0a25b44db86368197230c3b2832910b6215c3fc89b5176e00a445693b90242032a156c3fd10e50a2e43c8c9a82371d5c362811a84df1b1c36491ae846f0c941a741e78e6e2c5a0e9c5e70cfa11b450290c1259d071601b93010ee1047ea4f8aea81fb1364292405780ae29845d58aea80af40f44388a5f0e7e2b6a018c03100ae21c2070d46101af155454a40578132296439587370e7a015a018c0d70be600c206bc0fd01ae34cc01840d7976e00c403f82ac806315ac04c8031152e2a442e38d5f1a221cac39b80578e7e2a6454d853d153d00c607e81770bf2015c01880e11a6500c602b856b01ae231c54f873f01fa2a440188a95282e05dc2fc8e17176e151449e81c5282900c60f3856b1522015c06b88c7153e1cfc07e85f90a8a2a8c19380990c5a19543298657152600c454c94150f56485c5ab846d113222442128a2f13ce047c18181a1037244c4887890d24f62a7208fc0570bf205dc070ce17176d00c602b856b01ae231c54f873f01fa17e42a28aa30cee0f5c0e2836d176e0e3444a84cd08a22a345178a311452100c4f88a0f11d22a6c3fd87ed11be00c45a781d31e8626744a4894f16de149408f80e1104e1e7c0f88d77046d07162fc8177064e0c0c0e28e172661079e2b58a9101ae231c54f873f01fa17e42a28aa3285a09bc54a854103cd09be06b88c7153e17e449e8c731535079e0f38a9e80af15ac06b88c7153e1cfc07e85f90a8a2a8c3218057152250b432f8a950a82079e31681871532079c5db88a908a21fb42018a9a83cf0c9c1818305038a06f4998842503ca114436084650862128425c93a11b45061e31685410f56368c4488a2912f634940f340d78bf205dc0c390a3153d015e0bb8cdd00fe035c0a690cf24ce029c02b4187902e061c19385f902ee02641378bb70a661a92137c41101e60b0c2058b4b029e00e428586a4830f03f42fc817701320c9c3518cc90a662edc31240fd8ad6062c54880990ade163c0bb85f9214617e40bb80990ac215ac2b780fd030e23543a48a9904de1c340c5886110be34441fe8e0510fa3c4a137ca9f013223543a48a990f564a9423382d910b6218442f83270e52078c148929705161e4c2038a9d06da2edc35587eb0d1a110c2508eb8830f2a6c54f85f903161fb443783fd1852381207ec5f902ee223c952886110be026419380fd176e0e7c17a82f70886139c13780dd0862505424486f481fb1e6c54f85f9111e062c95282d705960264193886d01fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1438e872510520dfa032c753015a2a5c2b380650d6626bc7ff8a950fce365a032c7530df602b454b888f0ace20bc0658ec502620b7c5498a99153e2a5424985bb15da1eac5178d0b14e6466c0328d1681971bec2b3863500820e945498a991d8a16ec29f82df152a167c2d1845911163b840fd8d0b14e6345c517806580ca245c27d40ad808202b4119825d152e159c06582df152a191c05682e301d61dac0208333065a3b04362811b110a22241e688a9195e1f9c38f8467090e2df472183c506c90976075888f04ba5054196ca970ace032c16f8a950c8e1dac31a9095057e230c2dc8cbf128d097605680410467150c22540cb81d62a5c4478567151a032c1198647152a022c26f84ea8467179411990951d8908ce26e943481972a5c056905d145e269c2b3802113a626c4171876b0c6a20bc764949504ba2a4a056c0eb0ace2a5c02085430196022c27586c5135e20bc97080ad074a29ca056ca93147a18d454f80ad1531032e020854301d61dac54b8567152a032c695833317da4b8451e8a9f1532173c54940cb80821dac4478a731a5e233c54a804101d61dac2b383a517d616e42f28a8f153615040658a9881d72a5c2b38635008230841198d2b089613f40758a950c8e28f453985c902be0cb420e8d6e81d7022c0758a7289fb01046958a8e88970b8c22d8a9684670104610888f152e112c467823308b738a4547444b808230843b58a97111e02d42dc85e5105e50d435e844b153d0d3e1a78bf108a22eda225c635147a2a4c384845b1a350d1602088c31f3d086e55188b700c6010427e85f70dc6221c3af876b0436264419a8a9f153229cc52c8a8f00c6025c5468eeb20ee2aac54d879b1235086e55188b7008217dc443830d0dc61dac3af84fd00c6168406f8fed15562a6c10d844b151a374454f8a9d0f3a29cc54c8a591ac20d14508421b80c616847f6821a8b4322dc02085f7110e1b8c3b580630672014c85c82c8800716ec2cf8e65050e196c7f3800289bb1374452459f93622fbc69a87790ae516765408287169d166665786948b2b31a45b041cb80822d346ce8d510ea6072a2c7c347001d16161998581808217c464443e98d8a0104a4b855502ba511c9d884210db50a86150808a816b1d7c2c0804107d2029405a458180824082176c06913d226b44ad82ec85230a447e4456f85ce2fb48698ea28ad740942054561966e015a16cc2d9223915664618041185a23ca009c013125d15467f691d10faa4bcc16b8f170f862d7c3e48ee5010210141f69067087643a229ec37900fa14f22a2c07322aa036229ecfbb01ca2fe2293c07d09b114966ce886908da19ac5f4417b874605ec45145218d7e1f0c378845517f2391a285c01721e1001ea138007024a4aa4619885d0af625bc37840078b72001c285922111461714619807d209228e2285d2a9284d001ea1380072552509c723885d0aaa48842bd86f7016e1714619807d148e293c6ca8cf2800f509c9548861244201e448f88a3016e17140c88c3300fa047451d8369000e28fa27bc453082a363a27ac6c31e5913ce42e858289b30cc435344d388d614bc24e44cd844e09ac11444bf8e5e2b92257c32f17f9128e251864f0ca218e431d8b70895b010450444a5919e278224ac6c51c221c6403c846727611226020833317fd117e0208337075902b63d580ad1121116e4e9881a889b39ec378849f089a33843f0444d8de2127c24d87c51ff5108e0b691a901a9106e8b08586882f3f446ce8bd70e9e20143d14411902634321eec6430c3a3bda1d9c14f23310e7e2298f4516650c1e2fa832f060d0b1e2f8818b058d0de62a9855086971afc412434785b21dea193c83f0b050c4e0078582860f01fc8798c9100f10bde45c833885eb0ecc5af42ef83da092413487de85b701fc1958d7e851b1b1c75c425f8fa62e7212ac86104bd07c603f832b03860c1a0ebc4550519062602085ed0eb1060e01187d104d62eca09dc14d19c504662f9858881fb1ccc07e87ed09ee22a207ec7330fda0b6c692811913fe27ec5188a0b10de2244410867f01f90466399818317c604ec4808937169e1fb475e877d023228bc51889f1141e34044388823031207c40eb41199126224408c825509a62dba16dc73303061fb44cb88a911fa04ec7b441838d621fb47428c3d04fe060c9cb42c38d821b0c0f242b1a4523e2a146c7cf0df1099e0da80fe8473292c2e28ae48463437c71d419d9a262a620c6c8ab15362a74290852882bb08c407d803302ba3a64603415d833a003407d8033047206340ae42398472067441788a904263b043f3826590b6217c2338ecc846306742aa89d883f73b84448419d81f6301c0ce8b7d0aaa053c0a681fb139106765be80fb0aaa2e2c0a7836b0ab20674118804110c508c62aa80351716053c4e484c7004a03ec2ac92b70b0e15fc2dc8231165a01fc42642318be645820fdc0fb06ca319c25d8707051a00a20eac555089a152c95b418d829e301a0c1cdf3141505f677c8aa082af45542d840b5972a041202ec67918b223ea020cf2500ba2a8c0318a9f0fda010454680b5011237c207bca8d011237bc0318a73086a05f479a40b580ba2a8c031886715262a543298865286901067928867152601745518063153e03dc05a839d10b6216402040f780ba2a8c0318a9f10ce) (q (ReplayFast.packedGroup 6 0x4bac19040ed83860d248fe40eb85864a82073c75b08a617ac29c90490d9d03460ae807d1cae354c8da92190052443403940cb866239d2062c4071076102a059cced145225ec45683c3050e0e042ce890112461534306805501260b440734077805e00ec020807710ba2184548869511de3b0c54680ab995e084a03bc03b152200bc03b882f1d862a34171888f0b0615fc2228b7d188e0fca03bc02f05c6223c020876b1106233c11d88e516fa01dc1dc813307a202ac6058db6815719c423085b080ef154c1f98582805f2a3c03b80d1005e0d7203bc02f00ee17b44479415012f0104849402f80ee025c01780ab153500be3b0815b0d7e00ba055c07703122a7c1c080770312025c0208139153a1ac455582e301f21e7c5cc8d27145e28c451a8a3d151a25544ff88e7240605540568ebd1d8222bc54a84ab095218243018b4f231a0b3c46b40218042265204bc0770312025c54680ad01562a6a056c5ed0082525c2aa81d521f2394c9d740ab80ee06242f68097151a0b8c020888f21f22df454f8a590fda1cd42ae9071153a1e6c35f8695049206043c98cb30b2101de01d8a9080b7002c8aa404580b6268a01dc88f0ace011402085f7015a286c3ac8105016a03140558a9501160a840cc86bd00821f9c555929900ee082401d40ab911e01142fb80ad016a01043ac8567018a041454f85430ebe180431680b311ca032ca2b88911b021e6c54280ab0a95032e02280410bee02b43ac8567020a150c44780b5018a02cc4728a9f0ebe18b45398a2f12aa032c2588b7d146227fc4d38541151e28f403483ff0aee068421986f508061be435f879b155639140c640cb915a22ac32187ed0a362a6a059ca73147a18b45478a65145e2c7454940ad808a0104813888f0ace01142fb80c514e6223c2b380450bee031405680b328a62a3402093650a4628f454f82cd00d20eec56187ab01f231f2059c88f0ace01142fb80c5015a23142cd936501d902b6022856706860b7c05680b301960f5c07540eda12e24b2075ca95153e2a641d7862d0f562244514854100b5032e4478567008a17dc05680b3018a0b7c54a862d0082032c54f8701145e269c5398523152a2a4c3168cdb1479032e0228567015a02cc16f8a95153e2a4c54c8653030e2962062c041182204c2059c041204d02b602291f5111e159c02280b3282a1dac2cd80ad0bee01047dc846d013616cc28d8557161a1aec34986650cce2df44318e6f0072440c6598e3a8167223c2b38045015a02cca0a85f700821d4c236835b0d662fb42ab8b67067245e406283568167223c2b38045015a01041ae875308da0d6c3628bed18ee1c9419c880911324222056c5f7008230448fa813081572fd421240a388b247b202dc97b115a016c45440658c8e25ec45682871856183409a896c80b70a1c305860d026a13fc4b64055807e042c0734045952e159c032808b152a191c02a8ec300b62a5c05680650196205c2b3808b152a191c2a08635151a028c5178a29146625ec4eb88a9115a0a1c54c860b0c1a2a6c27f81350d522d3c4cf8923008a039c00e81090b2a1a1a051c055015a0194065856701162a5483280a3008203ac2578a728147159c032808b152a2a5c832836d00b618d40fd80550c8e112c53988ad195e0b5c1dc852906ca0904a5e8a1480ab016c2b380650116078c3368a97015a032c3b28a950c8e18d40208bcd11864c3447992e1151a22a445687e70772251c15e82b701462244832879b06da210c02a85350a5e100485880388147159c2a0819680ab22440fd879b1c22210c29a852f005200e4076815106ca028c02a405b952e02b403280cb0eca159c0458a95111e010402d80b5179a230c2ac8345151a16e432385410c6a22a445687e70772251c15e82b708020fd471287f9005202ac3cd8e1d1a2e28a402f897b1ad2049a055c1431085016e54b80ad00ca032c3b2856701162a543238161089629cc02d8ec5115222b410982d70fce0ee405580b30d7e06146468ee7048e0b0202dc56701162a5432380411436010476288ad042632bc16b83b9015637d46cd844705f6016c1b2416181961d942b3808b152a191c0208d5902c1078e54b80ad00ca032c3b2856701162a5432381e304660b840b0c161042509665398ced151d08ce44785e503c602d474980ad06722a5c032856701162a5432380411d8a191c16b8213195e10946cd41e3952e02b403281e304662a5c056806503c6032c2f280411b6601d42b3808b152a191c4478635147a2a3c28f85c902be35346b789d306da309c1e581fa84672a5c05680650196492c22d41e381961d9498682e115362a6431a8a7314b22a3c398871a81d70e0454740cb8ace04141ae4065911e0194065924b09b9032e3a980ad111e159c020882f01963b0409886c526560b7c075846b08ce22a465787e70e42307412381e281d71b1468340cb819601943a980ad152e159c31a8041074a4c3447992e1151a0b7c24980eb111607ec0cbca2f134e5252075c45908d6119c075879b1dc2424431787ff03c61b140cb8c1c81d7466c12c40cb80ca1d4c056888f0ace010408286bd016a0e94925882f11521f9c38f872108f23d42032c753015a2a5c2b3804100ca041435e80cb105e2a4c76285bb0e120b7c4d88a951152388c2d140cb8d7a1d4c0208f4b08da) (ReplayFast.packedGroup 6 0x2a7c0088a5915321cec54b8003147a021455581430f3a0a1469b8a7314260b9c4eb882f1a99014600a801100a2004400f8aa3000600643a3802f8be2247c599401f80762a4444784a4802b00440018063154600ec5488261095a3ff2008c003147a0104008801f152e00544178a930b8600bc54f8063022234ac5518a73151e00ec1c0815f152235bc3138a950aaa3e3c0ae8067041e13aa033c75500823dd4362888b27621084287402f803e2a5c00a8a93105e00443aa8041102e00bc55181cf00ce16042f88f8f01061b1408d80350122119c5be85988123313410887248107007c00a87ac80cf007c54b8011005e2a8c0e78a8f002a2a4c0338a7300ef014c6c24067952200440178aa3039e2a3c00a8a93003e20bc54b8003147a405414282df054a2a32017c81700762a44447801f008216042c987ae802b005454f8063154600ec54885db2092018c551803b1522004408b809e802b007c0088755102e0c6c548803b154600540e78a8e802b007c0088755102e0c6c548803b15460654001801505ce29ca00ac01f00221d5440b831b05c60f5c548803b1546065454c801f152e00443aa81eb000628f42f2846d002a2c349da897713aa190c21a8d4d05be0a1200fc011043600ec54885ed003e154c209832717ad007e00887550082086c01d8a9113e617b40f78a73000628f45479051061a283454f802f15322d6c51a88e702aa2a4c4578659169e086c008803b1522283454f85ed03de29cc3aa804113e62a3c0178a9916b6019c55590c9000628f43f3871f08ce471c0ee807927623b146e88a930cb20e04517895524063f3400f858d133d019e3aa804113e60ef49e083e909d5007e10d80110eaa010401d8a9113e62a3c2f681ef14e60e040018a3d141a2a7c0178a9916b628bc4aa92031f9a26344bf8a29115e2a4c828830d146a239c4bd8a3113fe26cc4f387ab00ee124403386dd177a0b3c2198437087a135400f8383129a106454a4077843600443aa804100762a444f98a8f0bda07bc5398381000628f45068a9f005e2a645ad8a2f12aa480c7e68943115e2a4c51889ff035e069c46b8549133e0b2c6e882cd046a2eb454e90c907d22a5449f8694805f086c01d8a910bda4122008c041002201dc54b821b0bda025c4479415014a2e5c0178a7280ef00442c28011000601040418b550be229cc04880771545024654986771536018c06880911529034603185f1105e000c2aa8085051e23ec2608f910c3619cc0ae94068107004404180110bb62a8c001804116aa01dc53940b3905e50d2008c003147a2a44045803b152a086c2a08a97050a004454780b30f2a29ca059ca9101162a5401d821b00222a5c55180630043014c44b4011952200ec2448aa28007034453980b3151e403c020800301a229cc0598a8f0042230c008887f0bea2fdc50e941481a3004400183070a9e1d94163941481670084008887f00061604010801110fe000c0208a1d14b2004454c80b315460fc435b4011800617d40208011111102ce010887f14b22a640318a9f116e2a5c00185f51b422a6c3f6891b0f360d642168a948043000c2fa8041025a2d4c6548883151e296453987651c6e2a7c54c814307e22a8c18f80030bea010471b8a99195229cc5a98a59035a04b454788830eca2a7c1538887061a0082001ca9100762a8c0318a9f04362a5c001808b00270d6454a40039b420c341978a73066e2964548803b1546018c10d8335002607640278a99035a0a1454a8a9f01522a3c153802114e62964548803b1546018c0278a990286150454f821b152e01041ac8caf0df61b143a98719000611b45494021951e29cc54684b11ba2299a009ca9100760cdc10d832f0ee9004619b8a59066a2a3c1978a73008217d444180111546004c01080d0815b1f74098402191822a7c1f88a99004202b4546401380222a8c2fa833714b20cd4547832f14e602cc54f83f11532041c12285631ef5004602085fb002603dc1978a73066a2a3c19b8a59008217d444180631532050c54f85fb03b204e400887e70fda2a6c362872105221e4a008c0410bf617d44418063065e29cc19a8a8f066e296454c814303b204e454a88a30dc201041b68063153e0cdc52c873b065e29cc0d685fb066a2a3c18683792196017c21982f1216e255c4bb8b8511c6400c0088a8c82872a7c54e8aab252504e644d832f008217d419a833705ea1f2442e886100f204e4177932a81ef17d407b84531df903de2fa80b3066e041a068c0410bea220c19a85550b4a160c2bf80131546233c06890f90fba115434f40d1866e0cbc20f80d12655004e2fa85550b060cdc197830d0082021430982f506da07dc0398dc91ba203dc0098c6d144104e6031888f04362a5c020888311722a3c6a18a8d02721bb454a413986b22a7a083c105190a114c20a4011951e018c54f82a7152a2a5c1ac804103d61cec48381ff040a2a740e880110d8a17a439087e7077902ce0318aa300762a4409c8a590bea2a54020914b075a220c547830d065e23045398a9703b2189c12c8a2f145225544bd8143016606b454c40b3834606840318aa3151e37d454e82130d7a2ecc0838d4311521fd4059414387020ba40f982f110a60b3c306860b1152042c27f80b282731d9c22f413595362cfc0ce8485153d04c62f984f681f3))) (q (ReplayFast.packedGroup 6 0x68464287cd0fba018c035885b0106021c044836500b301645514089823a0ac202ccaa11dda0162043c0830e921af4642806b009e4aa442d80070fba018c2298bf100a21db46698e9f1c7e0ac43218eb327b604841268467115a14a406282bf081a0824414872281071d2435e8c8500d6216c3ee8203000e01442298bf1009e2ccc2f98e9f19a60ac49ed84671d72020c58784c9029e38fa041d301183e020a035c7490d7a321400387dd00a201ac2338085a7b60ac2035c0070e92114c66986bd190a3f54307882b1cd9018e09282b0800f1d240278b330be617c4954845319a6001c101806b037a06440c980630107161c03bcf91028a0da203ac6431c7e3bda031c8f300c501ae3a486bd190a001c3ee804f08a64dfc7a9406597523e82003c7490d7a013c3b68b330be232140328c3308a6161c040817d0f861f5c2f9801900d24aa4669806b11a248ac003406b81020cfc9ed8193142e04840a28f9106d20714263806787ba3b02032c7490d7a013c229806500ce4dfc4124069809e4aa422987490d7a321412d8eb90a0e25f2033c74908a6334c0de804f0d7a3214172858716ee3ae400740658e921af40278b330be600642298e9f19a632144e68f53142e00340c9806505ca106a032c7490d7a013c59985f12552114c64280e900ca1c8c2358c1c80cb2024431897d0e2e1262027c453009e162442c922908a63a7c3a48cd31792273468285eb2275018e55b8a75147e2604556405980ba3bc454481f3156d013e42c922908a63a7c3a48cd31792273468286bd190a15e402784530fba20ac03e86ce809f15e442c922908a61d246698bc9142e154c43086bd190a018c77e87d7009e00647c8901d02fa01641b589df000f4c740038f3880c715e4914874908a62f242a988590d7a01942268019019a08bc03140658af21d245e492290d7a321403380b513c6019419c80cd019202fc22e8f7a80cf114c74f922910b21d246698bc9139a341481d805f1bca01e443086bd190a1e6c0be805900ca1f147bd8cf1028a01f4090848b067e37449ad840707f629ca032c57910b248a42298e9f0e92334c5e489cd1a0a37942a9855500f21af4642881105ca0d5431f91610486031c70b406382fa2a8402ed42710e501662bc922908a63a7c3a48cd3179227346828de500f21af464283b70536016424f801900fa13d47bd881080b3051c02f817d142e1e6c670882b0a7605141b48dd1079e40cc9ad931d010e4d1a029c32501d901463618cfc808b06dc3a5919e8083053465a403b80f215fc2c1844f27ed00be03c83128043005c1128f4103ba00e40398422803f1af435781f12491005615f87ff09c61014132817e80270afc2048c0921d605045d44011a54a0e2a001c015005e2a8c0318a9f04362a5c0098015153600bc5518063153e1fb40108a99003e004452c8003008202240428a8f0be2287c227805d14e60ce448d88890f360162017c021002a2a6c020888f2826409c010801f002a2a6c4479413013e2a640088a590e62000c51e8041152e17c43b28a0911122a3c03a8339106e31e40af802f151a1c2c16b8a93105e3ab401d85c30d521a146b789d513a60e144f88c270e0a140446c8b70807701043138a950aaa27b42c1402f8946350a010c01f002a00440018021003201043af8a1d0be2114c05a839f09360ce42a9846508c64a9a010c01f0006004400c888f0436018c0178508803f0044548803b1546018c0828a9100762a8c0318a9f002a022c54a8a9b003e23ac549401f9532179400a8a9100762a8c031821b152e022c54a801f07ae008400880031d42005454d86a914b22a4401d8aa300c62a7c39a8a3d04362a5c2e4808b050a2a542a08a73292a06b4176401f952200ec55180150116086c1428a97152a150454d80110006010454780df292a268c4798064802b007c00a801100061d4c5f68339008a018c1308aa2808b000c00f80110ea600545f6833900ce15ba00fc01500061d4c9258a24802b005410d803b152228341ad8066802b005400f8aa300a2205c4178a9300222a44764805307ae022454a8285011e004400188f3008a5252029ca91152e000c51e8a8f1d8a014c16f8a73050a4052028c01f154620bc02880531cee3b12028caa30022000c027c37305ee278200fc015102e20bc00880410076007c548875306e6278419483f907da4cac24a8ec0802b2a5c417801500222a7c0318aa304c200ec54888f3151a057454a806b041e2a7c0318aa30c4e098401d8a91002a04a437d809f0ede12b48ca8a2904b100560288077152200ec55188b91f7201dc548803b1546014400a8e7714e500565498077152200ec10d882f000628f454b85c900a22a8c0448285152a005454f801114b252b466d89a9135a2fbc5c2895b13a6427c28e8069009e2a62034c0690a821cec0d6885107ca10cc051407780a2005454f8003002201041ad8753144a0dcc4f08a9715260ca41fc83ed14e64d9424a878080a300540288067843600ec5488a9f0006004400c80410ea6072c1b98a93067223542468a950aaa0abc55f886280a300540088a8f0006006454b801f1546014454881cb06e62a4c03b833880a3014400a801f15462a3c00a80410ea6019c36288ff006e202c1a9819b076e1b6c7ff8cf123d61e643c984671d662e3c863865c80cf) (q (ReplayFast.packedGroup 6 0xa3a07ec8490aca03de1718317031901de171800708a6057c09c81550fd201dc2c3858901ae17ac1914077800e04e40af84530672277c954885d00f2458417286f700ea285c0128023038e064c03b819c80eb03dc2298763167a001c2e99229255201d207bc0fd2452174c07b80c705623bb409642b1a452174c07b92a9032e21cc91485d325520cf207ec0070ba603dc914837f25520ac47c8833d27763fe432192f907de0fac17880fd1cca2ba203ac0751ff10cf60af833d02a90dfe3b18e9481ef1d8c003801701ed0dce946836486e3236c4cd436985de0bc21b3c16f17510226463808886bb231c170816f140d0d6e29882df0d410d5e1b2886105e10d56387803886a714e46c34351885227da1a7c64305e10d3630590070d090d061828309038606520cdcb7d007211bc0cd834080b305c402c43498e961af440381df056a1c8c42384770de109fe15d87d081a709fc06943458d7a1d2c72640978eba070c64e80970df10d06177836a867f0abc72f433d839e349219cc1cf1c2903a66b68e3b01d10cde01980e905090cd63a781d286670b9c1658038865f177443485b71f2211c42c7432d85ee4f8417d43299efa371ca3782f0864f17cc62a43239b2e0622128c7490d7a11b48b18db081cf0a5412840ad81ce13e405642818de21bdc3b18a16845f44a401c41cd9dda29ac0be41b38a823f8c8324149966a04b2032cc7100c9029e55e81870b7207fca1385c5000e14e4520880d002e0b6c24f844f004200a40b9822f0d3a053428a80a7056a07341404021901a11ac00b853919ea0aec01082730366211c0398423175103b60ef814880271d4400940a38bb203b200fc74b003d021e0518086814b247c05240fd8f3e03f205ec85b017908ee434823a8643180433a40098c02002218dc6010c29040630081008627180426243078c02132a081c60102050bee30f8a9485ef186454a42f18c362a52177d3af15290bb67b68a9485d712f454a40ef81de2a5207ac0f5152903ee07d8a9485d312dc54a42e78cd62a52170c66315290b7e3308a9485bb197c54a42d189822a52165c66915290b1e2598a94858b130c54a42c389762a5215ed0c715290abe2ad8a9481b70cac06d4013864a004a154c5f306450a9e1fc83c4819f1d5c06742a5911e26920e8d2a503a103b60c580ec802b1da400a42a18a4a3d3a0e9c09b03a5011e2f5804685371d74733428f800e0e7a142c7130f6103063a780c084971d8c12540bb8eae02ea061c32501850a063ab8f4084f7009c62442778be6149a130c74f09a50976019896684b721644f542598d7a289a122c7491309090640289da84771b142af42398bd6385a11ac763087d08ce3a4825a845f17bc4b0421b8d863bfa033c32b00cd04de11c813684330ff409641858f8e061210bc6c911690856434838e8423213c096420f98d60552102c6bd201107fe745818682874e0c0a141f7a52206220c6cef9031907ce223856883e3187454a41ef8c422a520f1c4530be648a42bf41d9a2aa2dd20eacaa316f622420e8c0291caa4d749c081c88007000c9e9417d800605f2016c0030059073e00192fc8397000c9f941c580060f520dec0031161012e001804a8363000c65041ad800630da0d3c00314a5068e0019226833b000c98e419980064bca071c00301c5065e0018d18832b000c1a041918006232a0c6c00314dd06260018b06830f000c5654181800623420b0c0030bfd057e0018b1e82bb000c19e415b80060cfa0aac0031645053e00188c8828f000c466414380062c9a0a0c003165504ee001886a8273000c58c413780062c42098c003165d04b60018aa0824317642c1411b9532344c54d41118ed23caa085c769002e17e487741078006492455041058a661262043c793010e1e4207bc5f3073d03ce2b5840e81db4a94702846502762f12074c1911d49037e10b80f281a73e3411a40d18a32143434e404f8d9a013a066cc271c39032641e859c818f0b1405240b5857609da052c58706a21154377867881471b348a1409f86e21a044564097858a1b9c36f409180fe4d02047c38d05ae0c241828325039100ee03c8841007500be03c8841005d022e4228693108d022615f827a810f091c12083c9007212d460f82a880db22fc5fc88e1081205d40364085864a0d3a041cd9d17ae06c42eb406b80fe0a0c430926680d301e4224802e80cf070c075870280c70cac3b18f92807f0dbc166897712ea25544b182eb069a4d441408137007e042c6274059866201bc069404f85ba51f2003c7490d7a3214003805100b23dec04287490d7a321402c87bb009e114c75c878300d10166003805108a62fc43a486bd009e2ccc2f992a90eda01ac1588f9100b24f6c5bb806680b3016435e804f166617cc229800717e23a7c03582b11f22014475c913900d2018c6f0851317760d9a02cc0590772001c2298bf100a21d2435e806b0562013c59985f31f224aa43b690cd00d24f6c5bb83dd115901a6003874908a6334c233806904161c8a02cc7490d7a013c59985f308a6001c5f88e9f05623e442f892a90eda334c0d0808316ee083466780588107001c3a486bd190a114c03582b100a2013c59985f12552334c172806327b60484450806911a2086410a840680d7001c2298bf10e921af40278b330be617c4954876d19a6) (ReplayFast.packedGroup 6 0x123c99181e10e45063e9bc8d9d031b0f8c1f5417d81ae0604605889d114209d417b8de705e105c69529243001d05ae42f86cd0d962cea0b2c861248601e20afc2c30f2d055607a815519460bba0aac2c50d961e420a6c6c91b3d03f62f9827701361d5c00b817701fa298a0a2c54d1032236a027c1b703ba013a097d43b21c600e415e82e105ed031616890e3018901be362880900dd01160bb85f90089049e3c883f7058600a207ed0f5029a052c11c802905520a9ca3f40dd8cca11cc11d93b503ba1092022c0171cd632b402293fb08ce07ca067c0170ec6457a065ce4705ee0b0c5fc40c5857a02ee168808d85be0bda02cc2c305ed01463f391ea8017016454d80c5025a3bb4028817d00b22a6c04d882f1526509c3ab800b06da023454f8a9714e60c6400183d7046a1af40038a9100b62a8c63d8c15115235bc53f87f10fde04ba02dc3a704190166005812d011a2a7c7768051152e000c3f680591532016c98940598df62a5c09686d1282a2fe46a78a9101ca033a005c12d011a2a7c7768051152e05f4005809b15361ccc4078059086602540054059811a04b4776817d0016026c0288a97153e000c54d87ed00b6505454c873300b101b615782f680b3016429e8a9d0f3a3b045c18d130cfe24e202cc12d1dda014454b800b02fa026c54d808d00b22a7a02dc5d300b3353c548400b800604b4776800b02e205ac0be8017061a016411a8763049600a403680fc80b304b477680510175002e096808d153e3bb402880cb15361fb49898059025a3bb40be801700060c342f38cad01ba002c04a914100b5002e186812d1dda05f400b85e701ba000c656808d0196049ca0a8059153e0514014947f0772002c29e81648017002c22b4145889e110c8a09154824f032c02c812d1dda05f400b8003061a1d8c125908701fa179c6569173253503f6096808d153e2a6c7768051019f20bc63940cb80b202340968eed00a22a5c0be801700060c343ab809b1526031411a824b0d7a011400380292252083407e814f019e102a062c12d1dda01440be809b0177509c046820680b304b40468a9f1dda014454b817d000609dc54885c700b210aa037c2d10f2101660968eed00a22a5c001817d04ee2a442e3808d153e005c1868b3f153601140968eed00a22a5c001817d04ee023400b809b152603f4119806f00b24b0c093408d825a3bb4028817d002e29cc001830d057e1da418a822b031e05140af87dd0dde05c404680c5019652a441c903f017502360968eed00a205f40a281e314e60c34001815f0f9a1e6c0ea8a2f13661f740b88a910ed20c5400b82bf0456063c0aa81251cd638ac2f3808d26062a4c417859682bf078c11a815f0ed20c5400b82bf0456063c0aa8a970622211c45e851d0a5e14d45518c7b017600a4a548171080e04941c88e6b151a179c4179018828b000c0be812d1dda057c18680510ed20c5400b82bf0456063c0aa8a99028a44ba0afc3150ed20afc14c835f100a02ea0a2c0170ed2375c29780bb028a2a6a0aaca97002e04b42dc94270b8e2a442708544828b344c09640df80022a32036d145045d0146096815f0a5a055406f817d002e000c2fc8ccb02ee0c34028806d0136027454d803905660512036c051025a05540be8003061a037c0af853300da17e400b817701ba332c549818d032650543b181f3044e06dc9fd4193802e17e4665817721ea053496180dd0eae20fc39187250fce216473282f0831b05f400b85f9061a000c0bb90f5152604b40aa8a9f02be14cc06e8481099a089c014807d1522481c1088733036e2a6c23383c680a305f4001830d025a055406f815f0a6601b429680170bf2332c0bb819300720274028818d08ea07a2028c17d002e000c2fc8ccb025a057c296830d02ee055406f853300da064c01c809d00a21d5c0ee849b078e1114223819d8432081a028c17d002e000c2fc8ccb025a057c296830d02ee055406f853300da064c01c809d153e2a6c0f494150e660144a164193802e00cc0ef81db21ea50540ce915482bf3bb40aa80df02fa005c00185f9199605dc186815f032600cc15981df03b643d42078a9b22aa22fca09819d88ca07ca0c9c0170bf2332c0bb8951029a3fa487a418d8bf205dc00b809b03ba119c1e390f482bf17e400b81771996057c54d809b008243d20afc5f9002e05dc06e81450572057ca09876304861274113849f005206dc210806e82bf22fc35241458452103c3b188bf2825037e2fc830d02fa005c001817701ba332c0a590f501362a6c0af8145093a125c4a887630cca3fa4a098c71056622fc95d80de828b05f4001830d0a6614b401c82b318e2037e11482210ec60514a0988bf01bd057e0be80170bf20c3400181771996052c87a809b1536119423485a722aa00e463882b3250e08a40db8481282622fc35141559dda05f400181cd27fa20341d98314827303d417d40fd95222a7c2e08d4f10de1ce454c8a9b0cee460c28e817d1dda005c001830d008a055409c80fc82ab17042c58677011a4b0c4178f971366275484f82bd05f504e600b844700b2092a07ec763002e451435e867701fa21646c9897d006a143466240fd802e01143b186bd0cee460c11a828d00b2338401440f78a8e170473282870cb6140c7f38bc680ef01d403b80f70032001c07e85eb12de)))) (q (q (ReplayFast.packedGroup 6 0x2fc44c88b31e262d8c21241c9a28e37b41cc82d701d209cc19b802910ee14cc276806d1cde0c6c3ab81c8820b04140e2c12d153e2a6439c80ee820b04b40828009152604c40cbd207152104168a3812d001204145648ac303fe4352082c105153e491c52c41059bda0e6416b8009020a020c833828f01d206d40148877152608bc17784ed057a0a32082c75705ae0cac9a0801706064ab4074827303ca2ca423384430209062616e82af00da0bc416180f50051061e07a8d14825f1afc3e180c5114604bc161922c80db0b7403640ef800621c204acc33113603d41ab4083a7da52f45ee4051857a0da2012c5d300b90026012800906c200940048083030e2a340c483bf181e065c0418187004a2a341df8c0b012a11142ec8583014a0394178930f009a2ca40778d270d9a08fc02841978106061c0128a8d0012073c6a140838012009406380828123191c54b408381060094817408383b6025422285d90b06009405280e505e24c3c0268b2901de1b3411f84e923d500960128009010604b42a9818c810704b404881c50c8e076c2ec8009004a303c45483b90fce0784041819683c303941098ec1082e2f5c86186c70d7611ea0c6c00300b902460048025031a020c0ed85d901220252041c5f3064e160c916807d0105076e0049427004a07360018872831b0c7c0c087bd031a228a0e2c009152d063609b922c831721dc0cc41558d9612e43c8413785860bec092c15501f6486205bc75103ba1c8a039c1db1481009e0138b45026e21ca013ca8714a233cc67740238afe111422780231f220712004c0270bde002445d85390d4a05cc62f889c8013009c05b800906f20254222807300fa039401485530bde06345af86cd047e1e5c3c9872d06260b746ce82f128424c3a004c027016e0de404a844500e601f407285530bde04940528009039904960148b7d245a08f4142836305ba04cc26382f6816f04b401385ef004a002c0c580b7024a12c40f985ef004a499c193857f00fa00a42228fbb04e201cc6e988710e5604c4285802c824b063406b8079024a48820c6c32705ea48ba0c5c02500164aa4003845309f230cc42e818a816f009c2f780b70476029205bc0b70566035a05bc0270bde499c193857f00fa48b40c68445114609a45be80731a960a1401b8dc70551009e2f58027117614e44b286a5024602da013c12d0bd6009401385d70ba63e440e6802300163b143218d9d026221c20e6c5d3012a11140728553038a12c476089f926f107169168b7d031a325c451418b838a21c2013c025004e062c2f58197096206de61f8a92832f008c2c185ab00f204963298cae80473e4401181250736458401d40239f763454011803a804f062c2f5802501ae15fc2c184451f220bec17882d10c860b8401c8ec5004e2df471d418b8bd60094159818a8327359438881370e7233ca0c5c0d70afe02462c18f910419009e06b922d036e2e4c76788ed05f500960128f3f03b2009479f8399012242e4013818101ca097c13b82c2804f0244012839909620eac1d48027008e30fc91040279e7e0e6406b82c3065a009a048c0251e7e04b40e6809101ca065c439417990d20d1a052c0d70562160a048c0251e7e0eac1d4844f0bd6011c299806901ae2594006889b09de0c1c288803502f208e2013c0d70b0e064c4894025804e062c03f8091004a029409681cd11461ef4090c02d10e1031e25882a6804f00947dd808111461ef485c81810bd6031c2c14025804e062c6c1807f03c20094048843b19ba518406b8529044d009e013812104110ae673288a90c8e2b8a104c02703c20ae40128083208a20d406385830b0e111423c92a506120c140ca81b504121c8c09d8978818f218403c80c724690ae60f081811141083617d8f7d05e107862f5820d005e160c2c49239089e478c691411d957e105a013c081004e020e45081e11145009e040802701ca00a42ec8095005e1114952811d050a104404193d0850b08f421382850635047604a80e5005217642a982dd0562109c17b86bb1166371a012c8a1004a0602013c02702390ace1178a92823b02040f18a970962047462f88a283c7078c8a340278bd6009c15891e304750ac606b832d065215fa013d2250bd600bc0408027008e035c1179220804f00349528027047a109c1428d4b063600dc06b84c705534f2c17b42a7981e2a5a147c30903720c240df81ca84ef12c4113423b84762b1c55e8d95159108ee11d8ae915d634a4554423b8ca630fc6a193c31b2a2ad2046c2eb011908be3298ec084570bfc0524227981e30fc571422180d200a2106c91f255104862a9812083e7488461f80d6818f0c140da8194804b1f3448f8679014a031c4518025004e0c0476f41e9981e2b020f1c8a103c3317c0c041db947e423c52241d980fe113c08c41d585d2003a081c103270d073608382db038f052459b8186836f035c0c98f9105f60bc427292888327035c2c185870d1e139417b418d8fbe00a42c18125114505f623685df10d2201c3a78539042a323c76c825b093a076400c411d981e035c0be811d17f20e4c1d388ad1156312c32182f705e2139416191870afe161c9dd832f0319047608e88ac831f1114146411d981e190c32588a301ae0bc417b818f1f761f2c16882c50f0603bc08e82ed155e00e42c3812108f2) (q (ReplayFast.packedGroup 6 0x22643a783351752096a04ad0bf012a04b2059c1a710e502560d38058812300245514011806206b2004c009002101de54c805b8e5e2a6a004c7d500110046008812c804717ac24f401180ee05ac54f8181012a23cc54681810046024402d8010812b008c059809100ee00440c0800902f63b04321864b15260abc2f382f105ee38bc8c184d90496033a02dc0950331008e0088091004601dc0c0932b0d7e016a059c09100ee004406b893481232a7c0658091002202cc0bd4091812201dc0c0800b02f6095c04d805c8123004435f807700b7002411a876300b501de0c080911dc601dc0f440cb8302078454b40b38c8e22a43f3890506b101de008807700120e8c11588a280ef00440c080090166062c003807710e902ce008818100121f0c35f818b0166114c14087930fce3ad415c80d7019502ce00880090e921482048c011001202441d182368123060404888030302024400880b30d7e1f0c004874b068a016e02d8e4683d306b443941e386a204e20f0c6471d7d062e2e980108123060400885d30121061e2688d9682f7060454b413b9b2e2c0a008ca9f15320044004813b168905ae0188008827700c400541019dc62d12008ca9f00223b8c05e40a58a82188c5844011953e060400881ad085502460d68058804700241c980231f76061c15e402380120e4c4518fbb02720b14168878916fa4a3469e4011830200442dc9427031602440808023014904060c08b9e81ff29442e68b04812306040089427031604040b581810121004607f813b002202942ec818110050046008805882d7035c2c585d9020216aca1a8f91069d04ee0f08058802300241d1832502d6062c0b2817b1f7604ec0408eb11da600420f0c0090316060415c8227114e05eca1a418b8012028e072840510b6028a048c091286904063ab86c5054103fe0c0800907260164192855108fe03fc13382d702ca331c0c580e9066e003c772817b02024eec61482f68047154c2ec858b004616aa0e9c85b16fa119c67d41cf801621c20e6c9f91d81072604d820e808b0cc4022410585ba04120e3c83f09e5060600489df0302002c0e2c0bd153d06066218008817b2d1454c40a18d764fec13d91c480ab348431186470a822a046078287115201541ed87fd09fe0d3202cc00b10e5002602c80a10012060405e8def03d206866908a96830304b40058131818e21ca05ec059014202f42588c0f155902f60988181017906365488a99152e46fc54d4059825a028400480c7039a04c405e81811d8a028409880bd152e1ef4321864b15260abc02c867883031ef48a340c98c66135a05ec0bd025901563118647181e0324540892300aa274c34283db10e501562a08bef00a902f60508009017a031e0d08a90817b02f405080c7026221cc6b2830d1c1e000a05ec0a1017a06840e440bd953a073405e818102621f3454d87f303e502f60c081cd02621f343a28205017a028441791471d8902f605e833e830306040964055938215cc02a81f4830307240e281810b8e04c47b78d65061a000c7078ec48303060432381c4830306040e280091522171c08d41818302071409882af031a071c083875103a506360048f70830302844174131825a04c405081811e3607140e482111abd04c60968131014206349dd818124564f020e2c0a1152d04c60c680a1001204c20d5cabb0b8e2b02098c1311211063616480a1030248ac0c641a18b8e2a5a0c6c0a10332063405080091bda06845b581cd013606b20c6c0a1030248ac05081ab228e06320d5cded038a0686050839903c505269908ab11506487c455827d262d04ce18e8f60824716f406e40bf861a002c8fe81c68143028405f85391176228444e8c5f024640bc350412f81f60b8417840dd897e2a6a05fd225014304b405f81ab01ba028478386bf0f86177c7c2874908da21a420188090d12155c0f0845106263cba050c0bf0356028406e93d08143177c7c2874908da1af4434872519ae2d9c212837b006a22cc0508c3302e6034206ec0bf02661f0c0a4914701ba508482a81cf025e391c35f922d073a1144469831b0e0d04ce0d585df017e0684104800b0266071a104ca9f03b606860d585df017e1d24201855708a22df491681a083b72d1c54d413385ae0e64004876300ce070c1a094bd188235b471d813318a625c42d78039044a052c2da847d04362f7437c41a18e9211b435e886903420a5c0f641cf8d7e1f0c3b1821e835702fc0d5800b020e019c0e341ab835604b206ec6bf0f861e4c06e8280835700241564149817e1f0c6c980dd88a206aa04ad22b153a3a1469283b90c86025205fc12d017e073c06e81490006041c59b8b9b01362d7c7db81f28293037405f81cf153e002c083814903b6026c5af8a9b0fda07ce8a393c083c30abc16e85ac81bb02fc0e788710bbe1cac098802d08da1b1406e8b0d1979073e0e7812c83b7041c5cd8148839f2a64549884b240e0722087cf7f17e6043a0e4c009152104161578b5681df11b46478fe90a3502fe1648105017e0724096813101dd07265b581a188da177c28d82170eae199c7f485570b66323c5be938d052a41541b540bf8f3a002408280bf277604c454f812d153a2a64742839905ae0ee4874822d15361df44fe89e717722d1c0d08b30817f0e6416b91471bda072483383030106) (ReplayFast.packedGroup 6 0x177c29c88c721461a6c0ba8fe90fba0adc1a9402b805604b201fc6430ad900ae0e380c503a600ac01f81c700ca03ec17087450d7a04bc0f88859057a10bc3fc82930f76013c020403f807e01ba046c1df1c1901be3a286bd011a2164120806e811b14e45d487450d7a023400c82330ff206a40c1802901ea04e408282f0811b2ea404680390692323c3dd87dd0f9e078a046d20f05be02340ee8050807f00fc0b682e10a723aba037c85908de0af201fcba900ca1d1435e85390bf20914037803f10b21fe40c181a90052523c09c810585be131a01fc6bd048200fa037c5f90a721d14406801708d6127c01c81df06920ad437781bc80cb0d744638745175201940ba806e80cb231c3a28ba900ca01be3ee8843108a14dc5704065918e0e441ad8354807f1d1435e8065033500ae06281d3038e00ac082800703f900ae06281d3038e055c0e0806f026e03b4058819106de350c69388d9059a314401f931707c21414494802b05e6044a015c0ed0cee02a401581630212050c087406f8382074c0628157038e514c037807d838e001c059402b8406035c2f7802b0b063e2434b807d037501be05487450cee14e400385f9019e1eec0378041069200e41708786819f033c000897510e607fc7fa83bf262e0f8469387f718a20a7c09587e721ee4d8a067c0cf154d07060e981050189055e08281e903f1033e81e8aa8818b04b453981f303a6071c0fa80c5041a055c43982130b72033c0d34157957621cc09985b9034e297c067c5390eb6042c406801705be145c121948f04fe00a2062ca9b038e074c0f98157018a2a4443880430e6e28f42ef875b0a720abc16e948f14b2203400b80cf08d211941218dc7005207bc0e080fb05de00e4361825c818b055c0f981d304120314106cae7207a2b5a062c1d3038e055c0fa820903e61eec062821b041a084a10dcabb10e604cc0d3810b14bd084e438903d0e6e2982106c7bb018a02cc085c5390215082609282dd055e0bc20fac1d303e607d40fc4157825a055c0f981d3038e14e43ad81f90412042481e80ec841307f4a2981c7151a00044ba88730b72069c0ff83bf1a86349c1ef86430fce0a7ca478e6083fb29e481e8a7a83f321cc70c81a682af024453981f528a6074c2c58677041a055c43882130002085c4ba8b15158a4c8426d81fc82af07d4a2981d30b1607cc33b81c70412177c15782dd154e07e402188570d821b0c0ab8a3e841b07d4a2988170ede21c41068213000225d410b8ac516a2052210bc73714b1084e5528ab10266296a106c1f503e6071c35f945303a6177c16e858b0cee07e4104c4b1153600044ba87fb151e07f65a8904e83f314e455380430ff228fca47829a83eb074c46382dd27cd07ce0e980ad038d07a600381c6828305040d682af066906a60d48a171e45074e0e9812c83c304940f782c505a22df41b941d3952e3dc4096805d0ba6071e010812c801300240fc41b780120b920a1c0090285064600493c682bb00247a64159801206420a7c0091641051e004814e827b00240a3413780122b3208fc0091515044e0048a548213002456f40ff80122c6a076c00915dd034e00487e2817b002453840b180122ae204ac11301624a02010c0211531009e3df813680434afc0028a9a803b17ac51593f92431001605e8a9f02b2007400280950042009c02e402181a6025406b812f17521d4401085eb0a72029c16f803903be0ad46478cd502ba08a423e928881a7025401085eb0a7212c460580a781ae1a7409e82f0810f06bc02e40418d8a1ffc3c9874f0a72047c42382892349007600e8005153e025401381e900b9009e3a884171b3a11b45eb826f01da0cca00ec121003a06bc04a401d80ba02540c58120800b001454c401b8bb2009a002c159012a21cc0029427013603fc0d79426800b2a7c0ac8095033219dc00288730b7221c4395809102b207ac53980950ace14e40538cf5070206dc5ac8a2f146a279c4aa88e700362a0400e8a9d0ffe021c72b86e10df60104829827d243d010636286fb077212c41e081d31aba03c43fe8c8d00f24f6c9c384f1048e010401c401d96b228a45408381145e255451a88e712f628c44ff86ab03c224a44a58109227a00742538163174a1dfc05887f70fea420484c82ab01a6414a0dbc09110e21cac002815910e6029c2dc809519ea1e6c77087a10ffe021e54081b700121b1437d83b909620f040e980870dc21ff41b2879109e232cc189400590e21cac4398159012a001407ed4270b72009e15081c717ad001604a800501fa009c077c0ef1982367207ec0fd012907a60028a9e81fb0cc407e4005800a02520ccc7510bd614e467a8217033203ba0d7c41717ae17640e3415983d22a6200dc1af06fa25cc02f801b0db904264a589bb11e244f43188159021217442a386530c19078654081e083d321c439e8a5883c31ecc44081fc80471d3c29c8022804317ac29c80d70ea2005c010849f089e0cea0e4c3b91c6906665eb91af1751001600283671455062e3a785eb1c324fe400c8ba904c2133c6fd411f8a72094a04ac12d012a047c0c0c0092829047e0058a9914e60254439811f168a072479b8a6c823f21cc04a8b45023d0256096800b02620254096412581ea395c092409595320254005817b80b621c204ac12d012a01640b5c2190197))) (q (q (ReplayFast.packedGroup 6 0x2dc003802100ae001405b809d013d015e02b8001000a02dc03381b110e502760008005007e02740028007016f00840e240a7837e0742020c001057a06d405c4021800200140208021013900de00086bd136900860108005019601041564033806e00cc19040a3800214e42fc80670656005c6ff849f09da034a039c0010a721d3c2fc832b002e2034956826108ce02ec0f284228083000405180210a7200143a780070bd633d495280b7008201cc0ae80a700320654011844f2832034a053c001014e09cc13a8d82814f00040ec802880e700040028021014602dc05385390e9e17ac67a92a50962031400c819500462b6412c844f08da02f4423871710c6488443985c500e502f600085390e9e17ac67a92a5019e00043a780bd0515031629c874f22d6000403f85390e9e17ac67a92a5294e499c05ec2c10056216466f40a7800214e43a785eb19ea4a9406b8c5d00564cdc2bf804703720654053844f0346436c170826d15f9010605e80c50081033e136826b0345031600087ff0d8a14e43a785eb19ea1efc72b8c5d10b218bc120831324a502f600085eb01ae317472b8040816f001401080a327821f9c030c0010a721d3c2f58cf5254a00ac36481dd016e053442c80610afe0a2c23e826281772ea492f80388117000429c874f0bd633d4952828301ae029c2c18c5d00560b8455f800b008e07745d4819f057609a404540b38a721d3c2f58cf50ffe00ac00086c5254a07740a681b510b201840cf823f051502c62f58539216a259435281690641028e0008005004200c404a809d809621ca037c00114560d9c8a4403d8e9e01bc01e817d1fd10256000818b0f0a2d02010c0950042027204fc4e91f0902760028873028206ac0d08a8c804300040108095810e0012022c00108a601fc08c40058122000404f8045000a02c458b809510e602740338089014502c6000809f008a001405880b3077e2f8c4388e970e6e29b4033820f10e502ce5a38ab481632d1c564409f953601142588005013e00045478c9902662962051cad70b96293204fcf69153902565588ac52642027c580407d8002070c835405989de07542c3404590e2011454d8733153d01260f38a6c808b00044388005090a010e52c8737153500fe0188000805700042f5802e80430044439400b800206fc0da8220800b05ec54c4003814600060968a730002002c10c805880030124002800b0002000c01081cf0e7e00fc0588a58801700040018021000e001604a812c800304b4005802b012a00140218001000e015a015c02b008601f404a402b812a0014022802a8087002c021809501520012058c8690a3611b43338c1a815328f46a280071521010e04a80050d7a21a401581770bc622643a48f8508da034436d402b8016017400580a9012a001435e804311e621a40008147000e1d247c2846d0fce1c9445582990772056c148914f01e638041b5802a815302540028043000221c40fb8387030e0aba04ac00b012902765d58b4714d102560ed8048812704bc05d8038811317ac824404980022a7a021c00b10e6002c01085b92092031a000c00b000100fe54780c719ed00ae5538d45147d000600081f3055a04b2000c1c700021d140e9802b0cce032c01ec5390bbe11b428d9270805708040e34001825a00ac00081d3038e02b40fe80ad007e00f41f38cf6807f07fc439402b83a6071c01580ad0a72010c01f8a908087177c3338786805729cc0e981c7005600f401fcd45147900f60568a9080572a6c0e381d30056000401e821710e100f6056875b0a7207ac406845908d200e413c803d153602445488541151e299454e8a2f0d6227c44cf8c57059e20f454090ec807b1eec930400183a6071c00080ad00ca083403280ad1522084c463808916820afc51592330fba1f9c0e488aa800304b4000811f151a025407f803f006a00ac0e981c7015a042402180a90226199c2ef816d013a21c439b80bd002e0f3c06a8e2f02a1000654680950056074ca29800114ee0efc0e385390eb602b453c90651a4e28d43f3919711ce1eec84183de80032a3404a803f025200ac0e9887328a619dc0e38817015a0124000803d0b16194c6a181fe800300044ba82cd28a62b5c5629321029218b40d98d270eee069201ec873059a1fec41e88f7137e17443169065012628bc01e8a3280df05bc463853900dd025601f81d3038e02b404a40a981da14e40218c3f0226038c2fc811101790256439816f118e14e410c806f8cce36ba01fc03f025900f63fd803d1201012605485cb012900f64de891506ee0b3401e85d1009206cc35a8144807f074c0e380ad007e07f4037803f03a6071c056802b016617e405481c7015a1d6c29c8677019e031405840cf838e21cc06f8a8d28a607fc4ba80cf077e414c3dd9219210501be01f81d3038e02b40fc403f83a6071c05685390056177c032806f023e29d453c8a7728a618b41df8d43007e2d2204ac00112ea0b3455d8a43077e0252037c1c703a601942ef802b151a01bc062c2cd015a1d6c29c80ff026e0644084836f0a82031498b83e1053e054c34e86431c2a053c3dd9219011503164bb899f10e21bf4693406f83a600ac0e38065151a0b34056945310e201bc3218d4311522b1455d86fd036501be03285df0a721a740a9800112ea12c41f08a8e80cb) (ReplayFast.packedGroup 6 0x14617e8000809b0c24000403d860a000201cc2d7000100de1ca8000806b0e5c0004031871a0002015c1b9000100760e18000803706d40004011864a0002002c001000600fc00280110bf214e400d80010eb6019c35e8037048a1fe486f802900f60b64078801d0ffe471200ec0010d7a1fe486f875b006e00748e2401b80ce010c00d401d80021eec35f9031030a398a00dc001000a019c01f8017966e21c2008c001007e00140338b37008a04c2002c01d000a004401f8b370036032c438803110e500460008011003a17e403f8017000a00fc00e80030e9e000403f85f905ae076499b84f321be3b4442c843b03d9005e001802b0b56194c0554011800a004401f8b3710e5004600e8005007e00440b58016806300c42de92228063297c39e8ad4803b00fc0028b37026200fc59b801b013e017200dc03f002f2cdc7ab401181c20002002c091000a00f400e804d02350016002803f0072006c2a08a990e5e016c04d8a970c8e004477080cd1a162a744d884ab01ee2a4a008c8170ede509c4398055151d00160028090801b000416b812500620af417d8093058608c2002c00100060b5c00682830656005c3b4801d0bf214e45cd880d1bfe127c0148421076200d4036810b1d8e004402892c3036a0364181805f06da00047708769002e17e429c849f0866007400182d7050600f4002804d01ba14fc5e58574809b000400e800305ae0a0c00280cf024500f6437800100060b5c14180cf043100d600087690656005c6ff8b9b005200740c481250022042a018c001024a00c2006c0010ed20cac00b8dff007e0b6c09e800305ae0d0c063801b001a046c04d808d255a09346a5836d054a28bc514882f13662a4c54b88ad050e14fc4c7865b07b225b2006c0010006049401880010006049416b82bd001a35b471d8d7118a60f4c0f7814b0f1a1e3c1628789006a049a01cc00105b62422018c2491a2a1b3486f87bf02bd006e00082db15210036000800321be14d400181250f7e0b0c4218cc103dd001656b872f15a9000e0028003166e001400181070002019c00f800d0036067200fc2db0001006e04d8001001a019c0c040158e6649ca008c2df058e07c2001c003000a00fc77140038002003400a80030132012c04e82068007000400280030022003454f8015003e2a6407792ab21a90056001800d000a005400d800103860c340188763046e02443c580b91522014c1b68bb70d821afc95084510a6601349dd805f00fa1e6c27382fb15ee22a42dc864326d9006e0068180802b000c00680890301004603580008007000400180850022509c006820680230004001800d002a0044103401580021d5c2368b0d0bb20a8455f8582801b001400a800d00362cdc083801d80021d445cd80731cae028a00dc015001a001459b8107013652ea00ac001000a02ec00d800d002a28ac3f38ba90dc20d7200ac001001a015c00d8005061a00c454b801502c200e43ff801c8073001454b8091152218d454c9427102e3b840fd8a2f1466269c4eb8a8d153a28f435580af231e2a4a00ec001057e1d442718bb700720074233888b0e46082c4ee401d80020afc3a884e3176e1b1400e8057007a3b3431784830416211c1858e551cad00f60008bb7014e277201cc001057e1d442718bb70d8a015c95c808d1bfe09846f580390052059c604803d08ce1e4c22b8839093d00f624e8839061d00d64dc8000802b000400e82bf0ea21e1400a8035176e10140bf829d0026216c2338265088a20c4392849901ce082c05a8879061500d600080790a6a113c42387e71b2e016200dc001000a02ec006803d00350086402852b108d006e000800501320244006805715320c3400e8425057e1d44434846d022e006c008802110be4a9463b8cb10db61f9c1278c2905f204fc1d089cf01860db422182a5051a28c425082e913fe2e9409d402180020014548846d0122015c186801d084a0afc3a88869004200d4031814b235e04fc13783a1199a030c87292b1041650fa01ac001057e00d4120920f23c24a849c0820b0181008621282f90c86045c23687511dc2008403182e71a2e22a402f87e71e2a3f42031cba91305008608b8ee1084a00d4402852f059608544238d1702ba017c081401d80020774111400d800200140068b37020e12c4010801d00c6086408d401d803a0002010c001000a041c59b830d00e2178c05e875d038603ac5ea8bb302e6008445640bd800a01c459b8107017a046c0838b37019f0004406876901b502f600085e3050609547aa885b254a1084703407180e206340008005020e018c59b40718002001400ec10705b62cda006c001000a02ec00080cf017a1214006803f15362a64397801d0067069c437401d857e231c29c8a2b0ed217ac00e83750d3600cc40a400d8002121406780bd007e00340d3811a801b035c00085eb168200ac038800d02fd033e0008005017602f4062c8c714561f9c454864327cd02f600080050176000e0008003284e04d204cc0990001000e0008005017600040018134815f214c16a82d3105a3c3c2b880af08720dc408640038002001400180bb80623b8a001c0010006004201ec0cb007902de00085eb0e9e14e467a92a5023a066406583b50395027e2a98334813b0214000405780021d1435e80528043190c8de4005800a)) (q (ReplayFast.packedGroup 5 0xcc00b80290261005e0198009007e008400b80750029005e01f8033000a000c00b80f9015a0092010c03300121cac002800300720084046403f80660024002800300be00540568ee3004900ce03b800990e200240148005020d00a6001800500be3b8a010c03500aa02ba00fc0052755005e00e875d012e075c3ee805500e1002600280090042007c01480170566005c01481cd0011007e00293d70012000c02180d7007200c400880a300fa007c05a82e9031d000606b8003000a21a405c80a117ae0394363806b000100a60148017153e2a6400281008053000c01c80090066005c00281930d8a00e40188011014601f4042801f017a02ac03480b50afa12e40aa87170861009e0588307009a11044148055008e00a42bd84ee802f005c021400d8006003401340178012001400b8021809621ba00bc009012a03040d780088027000c018800500721d4403e82bf010a0084009928d118e005c1b240338d8a21a42a9809f0155009e01c80d7004e04940358089087601b2004c00500123b8c7ab40098086001401f8009006501060018005002200c4020812503c245640294009807e2a44002886f035a172c0628008807f00fc021c0050e2100fe0018039014601f443785b900d1007e03d808e802f380402b400d81ae000c0028039001a01cc013812500d601f4014836500aa3182002c03f000a000c01c80490086005c395801f008a1af403c8560808b005c0028210802f005c0cb8066802f011401f80030072027400b4067952601260228005007e000c01c85e30136012443486bd017e1cac44c8f8508da0e24128927b1db637640ac821d16cd01260028067017e005600a8048817f00fc00b806780ce026a022c043008a1af400f803f000a000c01c89090e5601e405f8f7103ed0306a13886e8137010c04d80c0808b010c00280c101360112060c03f01810116a138206803f011401f801f01832cdc0028120814300e406b88628087028401f8b3710e2010c050c067000a0602000c0a10001020e0418000817b059400040bb81d2000204bc097000102e60bc8000816b05c400040af86820002055c38b000101a6034800080cf019c000402f805e0002047c08f0001004e0098000814f268400040a384ce000204fc34700010276141800081330a8c000409384b20002046c34b0001003e00780008097012c00040899ada0002042c78500010206102800080ff06c4000407d880a000203dc47f000101e66e5800080e7266400040719da20002036c1a3000101ae86f800080c74384000405f9c12000202dcbf10001016664a800080af273c000405581020002029cb5d0001) (ReplayFast.packedGroup 4 0x25a024400280011dc600540548001000e0004004802d000a006400a872b000600e400581950126105c00685eb0a72008c67a844f00d6018c01e80550af6003c0158046801b0004002800b01f20172005c001001200b40028015012a3b8c0434007800a00540258ee310e5000600580070006007400a808100b613b40388005000201ac223800d036e020a006c003003a0054040805b09da01c401c80a700121cac0278098800f001c00a400b8002084400440018006000402f8015000a01fc6b240018016001400a800100963592005c003002a00045488031000a012c037800b0c5a15040018039068621cc54b80a50c8e268c51489d10d0a03248309065022a2242005c011000201040018031000a00e402c803d297a02ea000c001002600540028107001a21cc2dc8017016e002c004872b002a14e467a8013000a000c01c802f00c21b2400d81dd100a009a005c013002a0014001806b006e00d42278b430016162401d806100a207744198e86802f0054004872b01f900360098005001a2a3c69d8a3c801b00540598a968003004c00a800d0002004c0028107002a022c02e40138026005600a8005020e005c00f8872802f005c5484015800a005c00480330006017c00a802100ca069c01488728043)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  intro h27 h58 h59 h61 h63 h64 h91 h100 h110 h122 h125 h127 h188 h191
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z974,Z3816,Z974,Z974⟩,Z1630,Z2276⟩,⟨⟨Z466,Z3097,Z466,Z466⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1831 100),Z2442⟩,⟨⟨(R Z628 u69 69),Z3385,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4141,Z1312,Z1312⟩,(R u7 Z1976 7),Z2606⟩,⟨⟨(R Z791 u72 72),Z3641,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1494,(R Z2165 u110 110),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2880 u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z998,Z3854,Z998,Z998⟩,(R u65 Z1670 65),(R Z2328 u125 125)⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1170,(R (R Z4074 u27 27) u91 91),Z1170,Z1170⟩,Z1852,(R Z2485 u110 110)⟩,⟨⟨(R u70 Z670 70),Z3441,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4160,Z1395,Z1395⟩,Z2019,Z2642⟩,⟨⟨Z845,Z3703,Z845,Z845⟩,Z1519,Z2203,Z2758⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2905,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z4019,Z1039,Z1039⟩,(R (R Z1717 u2 2) u36 36),Z2351⟩,⟨⟨Z557,Z3307,Z557,Z557⟩,⟨(R Z1210 u72 72),Z4094,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1892,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z720 71),Z3517,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u91 91),(R u57 Z2070 57),(R Z2668 u36 36)⟩,⟨⟨Z884,Z3733,Z884,Z884⟩,(R u63 Z1543 63),Z2229,Z2783⟩⟩,⟨⟨⟨Z424,(R u121 Z2944 121),Z424,Z424⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1769 u3 3) u36 36),Z2410⟩,⟨⟨Z590,Z3333,Z590,Z590⟩,⟨(R Z1263 u91 91),Z4123,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1926,Z2568⟩,⟨⟨(R Z760 u8 8),Z3589,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1475,(R u121 Z2107 121),Z2688⟩,⟨⟨Z937,Z3774,Z937,Z937⟩,(R Z1610 u64 64),Z2255,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2844,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z3826,Z979,Z979⟩,Z1635,Z2287⟩,⟨⟨(R Z472 u66 66),(R Z3102 u122 122),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1139 71),Z4060,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1835 100),(R Z2460 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3408,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1320 u122 122),Z4145,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1991 71),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z804 1),Z3651,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R (R Z2169 u110 110) u122 122),Z2736⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2887,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1002,Z3873,Z1002,Z1002⟩,(R u65 Z1679 65),Z2333⟩,⟨⟨Z527,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z527,Z527⟩,⟨(R Z1184 u8 8),Z4080,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1866,(R u57 Z2490 57)⟩,⟨⟨Z686,Z3469,Z686,Z686⟩,Z1414,(R u100 Z2038 100),Z2646⟩,⟨⟨Z856,Z3712,Z856,Z856⟩,Z1525,Z2215,Z2762⟩⟩,⟨⟨⟨Z391,Z2909,Z391,Z391⟩,⟨Z1048,Z4024,Z1048,Z1048⟩,Z1724,Z2387⟩,⟨⟨Z565,(R Z3311 u127 127),Z565,Z565⟩,⟨(R Z1215 u72 72),Z4098,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R Z1902 u69 69),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z727 71),Z3524,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1439,(R u57 Z2078 57),(R u100 Z2676 100)⟩,⟨⟨(R Z894 u66 66),Z3746,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1555 u27 27),Z2236,Z2787⟩⟩,⟨⟨⟨Z437,(R u121 Z3039 121),Z437,Z437⟩,⟨(R u70 Z1093 70),Z4042,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1777 100),Z2419⟩,⟨⟨(R Z602 u5 5),Z3341,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4127,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1944 70),Z2579⟩,⟨⟨Z769,Z3596,Z769,Z769⟩,(R Z1479 u125 125),Z2121,(R u100 Z2692 100)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3780,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1616,Z2259,Z2807⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z2856 u127 127),Z141,Z141⟩,⟨Z985,Z3830,Z985,Z985⟩,Z1639,Z2313⟩,⟨⟨Z481,(R (R (R Z3179 u58 58) u61 61) u64 64),Z481,Z481⟩,⟨(R u71 Z1148 71),(R (R Z4066 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1841 100),Z2468⟩,⟨⟨(R u6 Z647 6),Z3417,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1387,Z4150,Z1387,Z1387⟩,(R u71 Z1999 71),Z2630⟩,⟨⟨(R u65 Z824 65),Z3668,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,Z2181,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2893,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1013,Z3877,Z1013,Z1013⟩,Z1687,Z2339⟩,⟨⟨Z540,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z540,Z540⟩,⟨Z1193,Z4084,Z1193,Z1193⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z695 7),Z3491,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,Z2045,Z2651⟩,⟨⟨(R Z868 u2 2),Z3718,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1530,Z2219,Z2767⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u57 Z2927 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1056 u69 69),Z4028,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1731 100),(R u63 Z2392 63)⟩,⟨⟨Z570,(R Z3315 u127 127),Z570,Z570⟩,⟨(R u57 Z1226 57),Z4114,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1912 6),Z2541⟩,⟨⟨Z735,Z3563,Z735,Z735⟩,(R Z1453 u61 61),Z2086,Z2680⟩,⟨⟨Z898,Z3758,Z898,Z898⟩,(R (R Z1583 u91 91) u127 127),(R Z2245 u36 36),Z2792⟩⟩,⟨⟨⟨Z450,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z450,Z450⟩,⟨(R u70 Z1100 70),Z4046,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1786,(R Z2432 u127 127)⟩,⟨⟨Z612,Z3372,Z612,Z612⟩,⟨(R Z1295 u58 58),Z4132,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1958,(R Z2588 u122 122)⟩,⟨⟨Z777,Z3613,Z777,Z777⟩,Z1485,(R Z2138 u58 58),Z2703⟩,⟨⟨Z956,Z3787,Z956,Z956⟩,Z1622,(R u100 Z2263 100),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2860,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z991,Z3837,Z991,Z991⟩,(R u1 Z1653 1),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨Z501,(R (R Z3184 u58 58) u64 64),Z501,Z501⟩,⟨(R u71 Z1155 71),(R (R Z4070 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1848 100),Z2481⟩,⟨⟨(R u6 Z653 6),Z3433,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1391,Z4155,Z1391,Z1391⟩,(R u71 Z2004 71),Z2638⟩,⟨⟨(R u65 Z832 65),Z3690,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,(R Z2194 u59 59),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2899,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1032,Z4015,Z1032,Z1032⟩,Z1701,Z2343⟩,⟨⟨Z553,Z3303,Z553,Z553⟩,⟨Z1200,Z4088,Z1200,Z1200⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z703 7),Z3505,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u91 91),(R u100 Z2054 100),Z2658⟩,⟨⟨Z876,Z3724,Z876,Z876⟩,Z1534,Z2223,Z2776⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u121 Z2937 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),(R (R Z4033 u27 27) u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,(R u63 Z2399 63)⟩,⟨⟨Z577,Z3320,Z577,Z577⟩,⟨(R u121 Z1251 121),Z4118,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1920 6),(R Z2563 u58 58)⟩,⟨⟨Z751,Z3569,Z751,Z751⟩,Z1462,(R u121 Z2100 121),Z2684⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3763,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1588,(R u100 Z2251 100),Z2797⟩⟩,⟨⟨⟨Z457,Z3084,Z457,Z457⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,(R u100 Z1827 100),Z2436⟩,⟨⟨Z619,Z3378,Z619,Z619⟩,⟨Z1303,Z4136,Z1303,Z1303⟩,(R u7 Z1968 7),(R Z2593 u122 122)⟩,⟨⟨(R Z786 u72 72),Z3619,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1490,Z2147,Z2719⟩,⟨⟨Z966,Z3801,Z966,Z966⟩,Z1626,(R u100 Z2267 100),(R u63 Z2823 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2836,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,Z3817,Z976,Z976⟩,Z1632,Z2278⟩,⟨⟨(R Z468 u66 66),(R Z3099 u122 122),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1127 7),Z4057,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1832 100),(R Z2456 u64 64)⟩,⟨⟨(R Z630 u69 69),Z3386,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1317 u122 122),Z4142,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1977 7),Z2607⟩,⟨⟨Z792,Z3642,Z792,Z792⟩,Z1496,(R (R Z2166 u110 110) u122 122),Z2729⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2881 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z3861,Z999,Z999⟩,(R u65 Z1673 65),Z2330⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1176,(R (R Z4075 u27 27) u91 91),Z1176,Z1176⟩,Z1857,Z2486⟩,⟨⟨(R u70 Z673 70),Z3443,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1400 u27 27),Z4162,(R Z1400 u27 27),(R Z1400 u27 27)⟩,Z2025,Z2643⟩,⟨⟨Z847,Z3707,Z847,Z847⟩,Z1520,Z2206,Z2759⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2906,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4021,Z1041,Z1041⟩,(R u100 Z1720 100),Z2382⟩,⟨⟨Z560,Z3308,Z560,Z560⟩,⟨(R Z1212 u72 72),Z4095,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1895,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z721 71),Z3519,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R u57 Z2072 57),(R Z2672 u36 36)⟩,⟨⟨Z886,Z3735,Z886,Z886⟩,(R u63 Z1544 63),Z2230,Z2784⟩⟩,⟨⟨⟨Z427,(R (R (R u121 Z2945 121) u122 122) u125 125),Z427,Z427⟩,⟨(R u70 Z1086 70),Z4039,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1773 100),Z2412⟩,⟨⟨Z596,Z3335,Z596,Z596⟩,⟨Z1269,Z4124,Z1269,Z1269⟩,(R u70 Z1935 70),Z2570⟩,⟨⟨(R Z761 u8 8),Z3591,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1476 u125 125),(R u121 Z2109 121),(R u100 Z2689 100)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3775,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1612 u64 64),Z2256,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z3827,Z980,Z980⟩,Z1636,(R Z2297 u61 61)⟩,⟨⟨(R Z473 u66 66),Z3103,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1142 71),Z4061,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1836 100),(R Z2461 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3412,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),Z4147,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1993 71),Z2625⟩,⟨⟨(R u1 Z808 1),Z3661,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1502,Z2170,Z2738⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2888,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3874,Z1003,Z1003⟩,(R u65 Z1681 65),Z2334⟩,⟨⟨Z528,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z528,Z528⟩,⟨(R Z1186 u8 8),Z4081,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1869,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z688 7),Z3470,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,Z2040,Z2647⟩,⟨⟨Z858,Z3713,Z858,Z858⟩,Z1526,Z2216,Z2764⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2910,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z4025,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,(R u63 Z2388 63)⟩,⟨⟨Z566,(R Z3312 u127 127),Z566,Z566⟩,⟨Z1216,Z4099,Z1216,Z1216⟩,(R Z1904 u69 69),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z729 71),Z3545,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1440,(R u57 Z2080 57),Z2677⟩,⟨⟨(R Z895 u66 66),Z3749,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1562,Z2239,Z2788⟩⟩,⟨⟨⟨Z440,(R (R Z3050 u91 91) u127 127),Z440,Z440⟩,⟨(R u70 Z1095 70),Z4043,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1778 100),Z2421⟩,⟨⟨Z607,Z3352,Z607,Z607⟩,⟨(R Z1292 u58 58),Z4128,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2580⟩,⟨⟨Z771,Z3602,Z771,Z771⟩,(R Z1480 u125 125),Z2124,(R u100 Z2693 100)⟩,⟨⟨Z951,Z3782,Z951,Z951⟩,Z1618,(R u100 Z2260 100),(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R Z2857 u127 127),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z986,Z3831,Z986,Z986⟩,(R u1 Z1644 1),Z2315⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1150 71),(R (R Z4067 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1842 100),Z2469⟩,⟨⟨(R u6 Z648 6),Z3422,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1388,Z4151,Z1388,Z1388⟩,(R u71 Z2000 71),Z2632⟩,⟨⟨(R u65 Z826 65),Z3670,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1511,Z2183,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2894,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3878,Z1022,Z1022⟩,Z1693,Z2340⟩,⟨⟨Z549,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z549,Z549⟩,⟨Z1194,Z4085,Z1194,Z1194⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z697 7),Z3495,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1419,(R u100 Z2048 100),Z2652⟩,⟨⟨Z872,Z3719,Z872,Z872⟩,Z1531,Z2220,Z2768⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z2928 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z4029,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1733 100),(R u63 Z2394 63)⟩,⟨⟨Z574,Z3317,Z574,Z574⟩,⟨(R u57 Z1234 57),Z4115,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),Z2542⟩,⟨⟨Z739,Z3564,Z739,Z739⟩,Z1457,(R u121 Z2093 121),(R u100 Z2681 100)⟩,⟨⟨Z902,Z3759,Z902,Z902⟩,(R (R Z1585 u91 91) u127 127),(R Z2247 u36 36),Z2793⟩⟩,⟨⟨⟨Z451,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z451,Z451⟩,⟨(R u70 Z1102 70),(R (R Z4048 u27 27) u91 91),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1789,(R Z2433 u127 127)⟩,⟨⟨Z613,Z3373,Z613,Z613⟩,⟨Z1298,Z4133,Z1298,Z1298⟩,(R u7 Z1962 7),(R Z2589 u122 122)⟩,⟨⟨Z778,Z3614,Z778,Z778⟩,Z1486,(R Z2140 u58 58),Z2707⟩,⟨⟨Z962,Z3789,Z962,Z962⟩,Z1623,(R u100 Z2264 100),(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2862,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z993,Z3839,Z993,Z993⟩,(R u1 Z1655 1),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨Z504,Z3199,Z504,Z504⟩,⟨(R u71 Z1156 71),(R (R Z4071 u27 27) u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1849 100),(R Z2482 u110 110)⟩,⟨⟨(R u70 Z661 70),Z3434,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1392,Z4156,Z1392,Z1392⟩,Z2005,Z2639⟩,⟨⟨(R u65 Z834 65),Z3691,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1516,Z2198,Z2753⟩⟩,⟨⟨⟨Z368,Z2900,Z368,Z368⟩,⟨Z1034,Z4016,Z1034,Z1034⟩,Z1710,Z2345⟩,⟨⟨Z554,Z3304,Z554,Z554⟩,⟨Z1202,Z4091,Z1202,Z1202⟩,Z1886,Z2511⟩,⟨⟨(R u7 Z706 7),Z3506,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u91 91),(R Z2061 u72 72),Z2660⟩,⟨⟨Z878,Z3725,Z878,Z878⟩,Z1536,Z2224,Z2780⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u121 Z2938 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),Z4034,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1760,(R u63 Z2401 63)⟩,⟨⟨Z578,Z3321,Z578,Z578⟩,⟨(R u121 Z1252 121),Z4119,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1921 6),(R Z2565 u58 58)⟩,⟨⟨Z752,Z3570,Z752,Z752⟩,Z1466,(R u121 Z2102 121),(R u100 Z2685 100)⟩,⟨⟨Z925,Z3764,Z925,Z925⟩,Z1593,Z2252,Z2800⟩⟩,⟨⟨⟨Z459,Z3085,Z459,Z459⟩,⟨(R u7 Z1118 7),Z4053,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1828 100),Z2437⟩,⟨⟨Z622,Z3380,Z622,Z622⟩,⟨Z1306,Z4137,Z1306,Z1306⟩,(R u7 Z1971 7),Z2594⟩,⟨⟨(R Z787 u72 72),Z3620,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1491,Z2152,(R Z2721 u61 61)⟩,⟨⟨Z967,Z3803,Z967,Z967⟩,Z1627,Z2268,(R u63 Z2824 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2838,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z977,Z3823,Z977,Z977⟩,Z1633,Z2280⟩,⟨⟨(R Z469 u66 66),(R Z3100 u122 122),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1129 7),Z4058,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1833 100),(R Z2458 u64 64)⟩,⟨⟨(R Z631 u69 69),Z3388,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1318 u122 122),Z4143,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1978 7),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3644,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1497,(R Z2167 u122 122),Z2730⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2883 u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z3866,Z1000,Z1000⟩,(R u65 Z1675 65),Z2331⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R Z3210 u110 110) u122 122),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1178,Z4077,Z1178,Z1178⟩,Z1858,(R Z2487 u110 110)⟩,⟨⟨(R u70 Z676 70),Z3445,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1412,Z4163,Z1412,Z1412⟩,(R (R Z2033 u8 8) u36 36),Z2644⟩,⟨⟨Z849,Z3708,Z849,Z849⟩,Z1522,Z2213,Z2760⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2907,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z4022,Z1043,Z1043⟩,(R u100 Z1721 100),Z2383⟩,⟨⟨Z561,Z3309,Z561,Z561⟩,⟨(R Z1213 u72 72),Z4096,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1900 u69 69),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z723 71),Z3521,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,(R u57 Z2074 57),Z2674⟩,⟨⟨Z889,Z3737,Z889,Z889⟩,(R u63 Z1549 63),Z2233,Z2785⟩⟩,⟨⟨⟨Z431,(R u121 Z3027 121),Z431,Z431⟩,⟨(R u70 Z1089 70),Z4040,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1774 100),Z2413⟩,⟨⟨Z599,Z3337,Z599,Z599⟩,⟨Z1274,Z4125,Z1274,Z1274⟩,(R u70 Z1938 70),Z2574⟩,⟨⟨(R Z763 u8 8),Z3593,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1477 u125 125),Z2112,(R u100 Z2690 100)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3776,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1613 u64 64),(R u100 Z2257 100),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2853 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,Z3828,Z981,Z981⟩,Z1637,(R Z2299 u61 61)⟩,⟨⟨Z474,(R Z3104 u122 122),Z474,Z474⟩,⟨(R u71 Z1144 71),(R (R Z4063 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1837 100),Z2466⟩,⟨⟨(R u6 Z642 6),Z3413,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4148,Z1375,Z1375⟩,(R u71 Z1994 71),Z2627⟩,⟨⟨(R u1 Z811 1),Z3663,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1508,Z2171,Z2742⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2890,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3875,Z1004,Z1004⟩,(R u65 Z1682 65),Z2335⟩,⟨⟨Z538,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z538,Z538⟩,⟨(R Z1187 u8 8),Z4082,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1874 u5 5),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z691 7),Z3472,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,(R u100 Z2042 100),Z2648⟩,⟨⟨Z860,Z3715,Z860,Z860⟩,Z1528,Z2217,Z2765⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2911,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z4026,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,Z2389⟩,⟨⟨Z567,(R Z3313 u127 127),Z567,Z567⟩,⟨(R u57 Z1223 57),Z4100,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1905,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z730 71),Z3546,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1450 u61 61),(R u57 Z2081 57),Z2678⟩,⟨⟨(R Z896 u66 66),Z3756,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1563,Z2242,Z2790⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3052,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1097 70),Z4044,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1780 100),(R Z2429 u127 127)⟩,⟨⟨Z609,Z3353,Z609,Z609⟩,⟨(R Z1293 u58 58),Z4129,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1950 70),Z2583⟩,⟨⟨Z772,Z3610,Z772,Z772⟩,Z1481,Z2128,Z2695⟩,⟨⟨Z953,Z3784,Z953,Z953⟩,Z1620,Z2261,(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R Z2858 u127 127),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z989,Z3833,Z989,Z989⟩,(R u1 Z1647 1),Z2317⟩,⟨⟨(R Z496 u3 3),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1152 71),(R (R Z4068 u27 27) u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1846 100),Z2470⟩,⟨⟨(R u6 Z650 6),Z3425,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1389,Z4153,Z1389,Z1389⟩,(R u71 Z2002 71),Z2636⟩,⟨⟨(R u65 Z828 65),Z3675,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,(R Z2191 u59 59),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2896,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3879,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,Z2341⟩,⟨⟨Z550,Z3301,Z550,Z550⟩,⟨Z1196,Z4086,Z1196,Z1196⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z700 7),Z3500,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,(R u100 Z2049 100),Z2654⟩,⟨⟨Z873,Z3721,Z873,Z873⟩,Z1532,Z2221,Z2770⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1065 6),Z4030,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1736,(R u63 Z2396 63)⟩,⟨⟨Z575,Z3318,Z575,Z575⟩,⟨(R u57 Z1235 57),Z4116,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),Z2548⟩,⟨⟨Z745,Z3566,Z745,Z745⟩,Z1459,(R u121 Z2096 121),Z2682⟩,⟨⟨Z905,Z3760,Z905,Z905⟩,(R (R Z1586 u91 91) u127 127),(R Z2248 u36 36),Z2794⟩⟩,⟨⟨⟨Z453,(R (R (R Z3078 u58 58) u64 64) u188 188),Z453,Z453⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1798 u67 67),(R Z2434 u127 127)⟩,⟨⟨Z616,Z3375,Z616,Z616⟩,⟨Z1300,Z4134,Z1300,Z1300⟩,(R u7 Z1965 7),(R Z2591 u122 122)⟩,⟨⟨Z781,Z3615,Z781,Z781⟩,Z1487,(R Z2141 u58 58),Z2712⟩,⟨⟨Z963,Z3793,Z963,Z963⟩,Z1624,Z2265,(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2863,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z3840,Z994,Z994⟩,(R u1 Z1656 1),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z507,(R (R (R Z3205 u110 110) u122 122) u125 125),Z507,Z507⟩,⟨Z1158,(R (R Z4072 u27 27) u91 91),Z1158,Z1158⟩,(R u100 Z1850 100),(R Z2483 u110 110)⟩,⟨⟨(R u70 Z664 70),Z3437,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1393,Z4158,Z1393,Z1393⟩,Z2011,Z2640⟩,⟨⟨(R u65 Z837 65),Z3696,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,Z2201,Z2754⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2901,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,(R (R Z4017 u27 27) u91 91),Z1035,Z1035⟩,(R (R Z1715 u2 2) u36 36),Z2346⟩,⟨⟨Z555,Z3305,Z555,Z555⟩,⟨Z1204,Z4092,Z1204,Z1204⟩,Z1889,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z714 71),Z3510,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1424 u91 91),Z2064,Z2662⟩,⟨⟨Z880,Z3727,Z880,Z880⟩,Z1537,Z2226,Z2781⟩⟩,⟨⟨⟨Z417,(R u121 Z2942 121),Z417,Z417⟩,⟨(R u6 Z1074 6),Z4035,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1763,Z2404⟩,⟨⟨Z579,Z3327,Z579,Z579⟩,⟨(R u121 Z1260 121),Z4120,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1923 6),(R Z2566 u58 58)⟩,⟨⟨Z755,Z3583,Z755,Z755⟩,Z1468,(R u121 Z2104 121),Z2686⟩,⟨⟨Z928,Z3767,Z928,Z928⟩,Z1599,Z2253,Z2801⟩⟩,⟨⟨⟨Z460,Z3088,Z460,Z460⟩,⟨(R u7 Z1120 7),Z4054,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1829 100),Z2439⟩,⟨⟨Z625,Z3382,Z625,Z625⟩,⟨Z1307,Z4138,Z1307,Z1307⟩,(R u7 Z1973 7),Z2595⟩,⟨⟨(R Z789 u72 72),Z3632,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1492,Z2158,(R Z2722 u61 61)⟩,⟨⟨Z972,Z3805,Z972,Z972⟩,Z1628,(R u100 Z2269 100),Z2829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2839,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z978,Z3824,Z978,Z978⟩,Z1634,Z2283⟩,⟨⟨(R Z471 u66 66),(R Z3101 u122 122),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1130 7),Z4059,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1834 100),(R Z2459 u64 64)⟩,⟨⟨Z633,Z3390,Z633,Z633⟩,⟨(R Z1319 u122 122),Z4144,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1988 71),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3645,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,(R (R Z2168 u110 110) u122 122),Z2733⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2884 u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z3868,Z1001,Z1001⟩,(R u65 Z1676 65),Z2332⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u63 Z3231 63),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1181,Z4079,Z1181,Z1181⟩,Z1860,Z2488⟩,⟨⟨(R Z682 u110 110),Z3446,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1413,Z4165,Z1413,Z1413⟩,(R (R Z2034 u8 8) u36 36),Z2645⟩,⟨⟨Z854,Z3710,Z854,Z854⟩,Z1523,Z2214,Z2761⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2908,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z4023,Z1045,Z1045⟩,(R u100 Z1722 100),(R u63 Z2385 63)⟩,⟨⟨Z564,Z3310,Z564,Z564⟩,⟨(R Z1214 u72 72),Z4097,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R Z1901 u69 69),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z726 71),Z3522,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R u57 Z2076 57),Z2675⟩,⟨⟨(R Z892 u66 66),Z3739,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u63 Z1550 63),Z2235,Z2786⟩⟩,⟨⟨⟨Z433,(R u121 Z3028 121),Z433,Z433⟩,⟨(R u70 Z1091 70),Z4041,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1775 100),Z2415⟩,⟨⟨(R Z601 u5 5),Z3339,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1281,Z4126,Z1281,Z1281⟩,(R u70 Z1941 70),Z2577⟩,⟨⟨Z768,Z3595,Z768,Z768⟩,(R Z1478 u125 125),Z2117,Z2691⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3778,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1614,(R u100 Z2258 100),Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2854 u127 127),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z982,Z3829,Z982,Z982⟩,Z1638,(R Z2302 u61 61)⟩,⟨⟨Z478,Z3158,Z478,Z478⟩,⟨(R u71 Z1146 71),(R (R Z4064 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1839 100),Z2467⟩,⟨⟨(R u6 Z644 6),Z3415,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1386,Z4149,Z1386,Z1386⟩,(R u71 Z1997 71),Z2629⟩,⟨⟨(R u65 Z821 65),Z3666,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,Z2175,Z2745⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2892,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z3876,Z1009,Z1009⟩,(R u65 Z1684 65),Z2337⟩,⟨⟨Z539,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z539,Z539⟩,⟨Z1191,Z4083,Z1191,Z1191⟩,(R Z1875 u5 5),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z694 7),Z3489,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,(R u100 Z2043 100),Z2649⟩,⟨⟨Z863,Z3716,Z863,Z863⟩,Z1529,Z2218,Z2766⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u57 Z2926 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z4027,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1730 100),(R u63 Z2390 63)⟩,⟨⟨Z569,(R Z3314 u127 127),Z569,Z569⟩,⟨(R u57 Z1225 57),Z4113,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1909 6),Z2537⟩,⟨⟨(R u71 Z732 71),Z3550,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u61 61),(R u57 Z2083 57),(R u100 Z2679 100)⟩,⟨⟨(R Z897 u66 66),Z3757,(R Z897 u66 66),(R Z897 u66 66)⟩,(R (R Z1582 u91 91) u127 127),(R Z2244 u36 36),Z2791⟩⟩,⟨⟨⟨Z448,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z448,Z448⟩,⟨(R u70 Z1099 70),Z4045,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1784,(R Z2431 u127 127)⟩,⟨⟨Z610,Z3357,Z610,Z610⟩,⟨(R Z1294 u58 58),Z4130,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1952 u110 110),Z2586⟩,⟨⟨Z775,Z3611,Z775,Z775⟩,Z1482,Z2130,Z2700⟩,⟨⟨Z955,Z3786,Z955,Z955⟩,Z1621,Z2262,(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2859,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z990,Z3835,Z990,Z990⟩,(R u1 Z1650 1),Z2320⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R (R Z3183 u58 58) u61 61),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1153 71),(R (R Z4069 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1847 100),Z2471⟩,⟨⟨(R u6 Z651 6),Z3427,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1390,Z4154,Z1390,Z1390⟩,(R u71 Z2003 71),Z2637⟩,⟨⟨(R u65 Z830 65),Z3689,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R Z2193 u59 59),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2897,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3881,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1699,Z2342⟩,⟨⟨Z552,Z3302,Z552,Z552⟩,⟨Z1198,Z4087,Z1198,Z1198⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z701 7),Z3501,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,Z2051,Z2656⟩,⟨⟨Z875,Z3722,Z875,Z875⟩,Z1533,Z2222,Z2771⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u121 Z2936 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1067 6),Z4032,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1744 u66 66),(R u63 Z2398 63)⟩,⟨⟨Z576,Z3319,Z576,Z576⟩,⟨(R u121 Z1249 121),Z4117,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),(R Z2562 u58 58)⟩,⟨⟨Z749,Z3568,Z749,Z749⟩,Z1460,(R u121 Z2098 121),(R u100 Z2683 100)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3762,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1587,Z2250,Z2796⟩⟩,⟨⟨⟨Z454,Z3083,Z454,Z454⟩,⟨Z1105,Z4050,Z1105,Z1105⟩,(R u100 Z1826 100),Z2435⟩,⟨⟨Z618,Z3376,Z618,Z618⟩,⟨Z1301,Z4135,Z1301,Z1301⟩,(R u7 Z1967 7),(R Z2592 u122 122)⟩,⟨⟨Z784,Z3616,Z784,Z784⟩,Z1488,(R Z2142 u58 58),Z2713⟩,⟨⟨Z964,Z3799,Z964,Z964⟩,Z1625,(R u100 Z2266 100),(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2865,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,Z3841,Z995,Z995⟩,(R u1 Z1659 1),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨Z513,(R (R Z3206 u122 122) u125 125),Z513,Z513⟩,⟨Z1163,(R (R Z4073 u27 27) u91 91),Z1163,Z1163⟩,(R u100 Z1851 100),(R Z2484 u110 110)⟩,⟨⟨(R u70 Z667 70),Z3439,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1394,Z4159,Z1394,Z1394⟩,Z2013,Z2641⟩,⟨⟨Z840,Z3701,Z840,Z840⟩,Z1518,Z2202,Z2755⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2903,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z4018,Z1037,Z1037⟩,(R (R Z1716 u2 2) u36 36),Z2348⟩,⟨⟨Z556,Z3306,Z556,Z556⟩,⟨Z1207,Z4093,Z1207,Z1207⟩,Z1890,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z717 71),Z3512,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1425 u91 91),(R u57 Z2067 57),Z2665⟩,⟨⟨Z882,Z3729,Z882,Z882⟩,(R u63 Z1538 63),Z2227,Z2782⟩⟩,⟨⟨⟨Z421,(R u121 Z2943 121),Z421,Z421⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1768 u3 3) u36 36),Z2409⟩,⟨⟨Z580,Z3328,Z580,Z580⟩,⟨(R u121 Z1261 121),Z4121,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1925 6),(R Z2567 u58 58)⟩,⟨⟨Z758,Z3585,Z758,Z758⟩,Z1471,(R u121 Z2106 121),(R u100 Z2687 100)⟩,⟨⟨Z931,Z3773,Z931,Z931⟩,(R Z1609 u64 64),(R u100 Z2254 100),Z2802⟩⟩,⟨⟨⟨Z463,Z3096,Z463,Z463⟩,⟨(R u7 Z1124 7),Z4055,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1830 100),Z2440⟩,⟨⟨(R Z627 u69 69),Z3384,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1309,Z4140,Z1309,Z1309⟩,(R u7 Z1974 7),Z2600⟩,⟨⟨(R Z790 u72 72),Z3633,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1493,(R (R Z2164 u110 110) u122 122),(R Z2725 u61 61)⟩,⟨⟨Z973,Z3806,Z973,Z973⟩,Z1629,Z2272,Z2833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
